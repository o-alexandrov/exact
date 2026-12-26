extension ExactMacAppDelegate {
  /// Reads the colours of a shaped line from left to right in both appearances.
  @MainActor func exerciseWindow() {
    applicationDidFinishLaunching(Notification(name: NSApplication.didFinishLaunchingNotification))
    guard let window, let host = sessionView, macCoreOffMain == expectsWorker else {
      fatalError("wrong session")
    }
    func find(_ name: String) -> UInt32? { host.testIds.first { $0.value == name }?.key }
    func arrive(_ stage: String) {
      let limit = Date().addingTimeInterval(8)
      while find("stage").flatMap({ host.snapshot?.text($0) }) != stage {
        if Date() > limit { fatalError("\(stage) did not arrive") }
        _ = RunLoop.main.run(mode: .default, before: Date().addingTimeInterval(0.05))
      }
      window.layoutIfNeeded()
    }
    /// The opaque colours of the line, with each channel as 0 or 1.
    func inks() -> [[Int]] {
      guard let view = host.views[find("runs")!] as? MacGlyphTextView else {
        fatalError("expected a shaped line")
      }
      window.displayIfNeeded()
      guard let image = view.layer?.contents else { fatalError("the line drew nothing") }
      let bitmap = NSBitmapImageRep(cgImage: image as! CGImage)
      var found: [[Int]] = []
      for x in 0..<bitmap.pixelsWide {
        for y in 0..<bitmap.pixelsHigh {
          guard let color = bitmap.colorAt(x: x, y: y), color.alphaComponent > 0.98 else {
            continue
          }
          let channels = [color.redComponent, color.greenComponent, color.blueComponent]
          guard channels.allSatisfy({ $0 < 0.24 || $0 > 0.78 }) else { continue }
          let ink = channels.map { $0 > 0.78 ? 1 : 0 }
          if found.last != ink { found.append(ink) }
        }
      }
      return found
    }
    let black = [0, 0, 0]
    let white = [1, 1, 1]
    func check(_ look: NSAppearance.Name, _ expected: [[Int]], _ label: String) {
      window.appearance = NSAppearance(named: look)
      let found = inks()
      if found != expected { fatalError("\(label): \(found), wanted \(expected)") }
    }
    arrive("Stage 0")
    check(.aqua, [black, [0, 0, 1], black], "light")
    check(.darkAqua, [white, [1, 1, 0], [0, 1, 0], white], "dark")
    guard host.performAccessiblePress(find("advance")!) else { fatalError("no press") }
    arrive("Stage 1")
    check(.darkAqua, [white, [1, 1, 0], [1, 0, 0], white], "a new dark ink")
    check(.aqua, [black, [0, 0, 1], black], "light again")
  }
}
