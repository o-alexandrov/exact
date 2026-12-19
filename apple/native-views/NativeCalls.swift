import Foundation

import struct ExactModules.CallContext

extension ExactSDKHost: ModuleServiceLifetime {}

@MainActor func activateNativeModules(_ view: SessionView) {
  view.pumpAppModules(activated: true)
}

extension SessionView {
  @MainActor func pumpAppModules(activated: Bool = false) {
    guard let session else { return }
    exact_app_modules_take(
      session, Unmanaged.passUnretained(self).toOpaque(), activated,
      { raw, ticket, sessionID, generation, owner, gesture, name, size, bytes, length in
        guard let raw, let name, let bytes else { return }
        let target = String(decoding: UnsafeBufferPointer(start: name, count: size), as: UTF8.self)
        let arguments = Data(bytes: bytes, count: length)
        let view = Unmanaged<SessionView>.fromOpaque(raw).takeUnretainedValue()
        MainActor.assumeIsolated {
          let context = CallContext(
            sessionId: sessionID, generation: generation, owner: owner, requestId: ticket,
            origin: gesture ? .userGesture : .app, userActivation: gesture,
            foreground: view.window != nil)
          view.startNativeRequest(context, target, arguments)
        }
      },
      { raw, ticket in
        guard let raw else { return }
        let view = Unmanaged<SessionView>.fromOpaque(raw).takeUnretainedValue()
        MainActor.assumeIsolated {
          if let host = AppModuleHost.attached(to: view) {
            host.requests.removeValue(forKey: ticket)?.cancel()
            Task { @MainActor [weak host] in host?.services?.retire(ticket) }
          }
        }
      })
  }

  @MainActor private func startNativeRequest(
    _ context: CallContext, _ target: String, _ arguments: Data
  ) {
    guard let session else { return }
    let host = AppModuleHost.owned(by: self)
    let id = context.requestId
    if let (tag, command) = appModuleCommand(target) {
      var args = (try? JSONSerialization.jsonObject(with: arguments) as? [String: Any]) ?? [:]
      let identifier = args.removeValue(forKey: "target") as? String ?? ""
      host.commands.append(
        (id, host.capture(tag: tag, id: identifier, command: command, args: args)))
      return
    }
    let services = host.services as? ExactSDKHost ?? ExactSDKHost(anchor: self)
    host.services = services
    let live: () -> Bool = { [weak self, weak host] in
      guard let self, let host, self.session == session, AppModuleHost.attached(to: self) === host
      else { return false }
      return exact_app_modules_live(session, id)
    }
    services.begin(context, live: live)
    host.requests[id] = Task { @MainActor [weak self, weak host] in
      defer { services.retire(id) }
      guard let host, !Task.isCancelled else { return }
      // The engine may have retired a scheduled call before its cancellation
      // reaches this actor. Check again before starting any provider work.
      guard live() else {
        host.requests.removeValue(forKey: id)
        return
      }
      if target == "exact/http.fetch" {
        let result = await performNativeHttpFetch(arguments)
        guard !Task.isCancelled, let self, self.session == session,
          AppModuleHost.attached(to: self) === host,
          host.requests.removeValue(forKey: id) != nil
        else { return }
        let accepted = (result ?? Data()).withUnsafeBytes { bytes in
          exact_app_modules_reply(
            session, id, result != nil, bytes.bindMemory(to: UInt8.self).baseAddress, bytes.count)
        }
        if accepted { self.take() } else { self.pumpAppModules() }
        return
      }
      let result = try? await invokeAppModule(host, target, context, arguments) {
        [weak self] sample in
        guard let self, !Task.isCancelled, self.session == session,
          AppModuleHost.attached(to: self) === host
        else { return false }
        let accepted = sample.withUnsafeBytes { bytes in
          exact_app_modules_publish(
            session, id, bytes.bindMemory(to: UInt8.self).baseAddress, bytes.count)
        }
        if accepted { self.take() }
        return accepted
      }
      guard !Task.isCancelled, let self, self.session == session,
        AppModuleHost.attached(to: self) === host,
        host.requests.removeValue(forKey: id) != nil
      else { return }
      let accepted = (result ?? Data()).withUnsafeBytes { bytes in
        exact_app_modules_reply(
          session, id, result != nil, bytes.bindMemory(to: UInt8.self).baseAddress, bytes.count)
      }
      if accepted { self.take() } else { self.pumpAppModules() }
    }
  }
}

@MainActor
func completeModuleCommands(_ view: SessionView, _ accepted: Bool) {
  guard let host = AppModuleHost.attached(to: view) else { return }
  host.applied(accepted)
  guard let session = view.session, !host.commands.isEmpty else { return }
  let commands = host.commands
  host.commands.removeAll()
  var changed = false
  for (ticket, apply) in commands {
    guard exact_app_modules_live(session, ticket) else { continue }
    let success = accepted && apply()
    let unit: StaticString = "null"
    if exact_app_modules_reply(session, ticket, success, unit.utf8Start, unit.utf8CodeUnitCount) {
      changed = true
    }
  }
  if changed {
    DispatchQueue.main.async { [weak view] in view?.take() }
  }
}

private func isLocalDevHost(_ host: String) -> Bool {
  host == "127.0.0.1" || host == "localhost" || host.hasSuffix(".local")
    || host.hasPrefix("192.168.") || host.hasPrefix("10.") || host.hasPrefix("172.")
}

private final class LocalDevTrustDelegate: NSObject, URLSessionDelegate {
  func urlSession(
    _ session: URLSession, didReceive challenge: URLAuthenticationChallenge
  ) async -> (URLSession.AuthChallengeDisposition, URLCredential?) {
    if isLocalDevHost(challenge.protectionSpace.host),
      let trust = challenge.protectionSpace.serverTrust
    {
      return (.useCredential, URLCredential(trust: trust))
    }
    return (.performDefaultHandling, nil)
  }
}

private let localDevSession: URLSession = {
  let cfg = URLSessionConfiguration.default
  cfg.httpCookieAcceptPolicy = .always
  cfg.httpShouldSetCookies = true
  return URLSession(configuration: cfg, delegate: LocalDevTrustDelegate(), delegateQueue: nil)
}()

private func configuredLocalApiHostAndPort() -> (String, Int)? {
  if let configured = Bundle.main.object(forInfoDictionaryKey: "ExactLocalApiHost") as? String,
    !configured.isEmpty
  {
    let parts = configured.split(separator: ":", maxSplits: 1)
    let port = parts.count > 1 ? (Int(parts[1]) ?? 1111) : 1111
    return (String(parts[0]), port)
  }
  return nil
}

private func localApiHostAndPort() -> (String, Int) {
  if let configured = configuredLocalApiHostAndPort() {
    return configured
  }
  #if targetEnvironment(simulator)
    return ("127.0.0.1", 1111)
  #else
    return ("o-max.local", 1111)
  #endif
}

private func performNativeHttpFetch(_ arguments: Data) async -> Data? {
  guard let obj = (try? JSONSerialization.jsonObject(with: arguments)) as? [String: Any],
    let urlStr = obj["url"] as? String,
    let url = URL(string: urlStr)
  else { return nil }
  var effectiveUrl = url
  var session = URLSession.shared
  let host = url.host ?? ""
  let isLoopbackOnDevice: Bool = {
    #if targetEnvironment(simulator)
      return false
    #else
      return host == "localhost" || host == "127.0.0.1"
    #endif
  }()
  let isSearchHost = host.hasPrefix("search.")
  let shouldRouteToLocalApi =
    isLoopbackOnDevice
    || (!isSearchHost && url.path.hasPrefix("/v1/")
      && (configuredLocalApiHostAndPort() != nil
        || url.path == "/v1/session/login-as" || url.path == "/v1/session"))
  if shouldRouteToLocalApi {
    if var comps = URLComponents(url: url, resolvingAgainstBaseURL: false) {
      let (localHost, localPort) = localApiHostAndPort()
      comps.scheme = "https"
      comps.host = localHost
      comps.port = localPort
      if let local = comps.url {
        effectiveUrl = local
        session = localDevSession
      }
    }
  } else if isLocalDevHost(host) {
    session = localDevSession
  }
  var req = URLRequest(url: effectiveUrl)
  req.httpMethod = (obj["method"] as? String) ?? "GET"
  req.httpShouldHandleCookies = true
  if let headers = obj["headers"] as? [[Any]] {
    for pair in headers where pair.count >= 2 {
      if let k = pair[0] as? String, let v = pair[1] as? String {
        req.setValue(v, forHTTPHeaderField: k)
      }
    }
  }
  if let body = obj["body"] as? String {
    req.httpBody = body.data(using: .utf8)
  }
  do {
    let (data, resp) = try await session.data(for: req)
    let http = resp as? HTTPURLResponse
    let status = http?.statusCode ?? 200
    let statusText = HTTPURLResponse.localizedString(forStatusCode: status)
    var outHeaders: [[String]] = []
    if let all = http?.allHeaderFields {
      for (k, v) in all {
        let key = String(describing: k)
        let val = String(describing: v)
        if key.lowercased() == "set-cookie" {
          for cookie in HTTPCookie.cookies(withResponseHeaderFields: ["Set-Cookie": val], for: effectiveUrl) {
            outHeaders.append(["set-cookie", "\(cookie.name)=\(cookie.value); Path=\(cookie.path)"])
          }
        } else {
          outHeaders.append([key, val])
        }
      }
    }
    let payload: [String: Any] = [
      "status": status,
      "statusText": statusText,
      "url": http?.url?.absoluteString ?? urlStr,
      "headers": outHeaders,
      "body": String(decoding: data, as: UTF8.self),
    ]
    return try? JSONSerialization.data(withJSONObject: payload)
  } catch {
    return nil
  }
}
