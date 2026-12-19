import UIKit

// UIKit can open the returning bar before the Back revision arrives. Resolve the menu
// immediately, but hold a selection until the same visit owns the scene again.
@MainActor
struct BarPop {
  private static let token = NSObject()
  private static let key = UnsafeRawPointer(Unmanaged.passUnretained(token).toOpaque())
  private weak var controller: UIViewController?
  private let from, to: UInt64

  init?(_ host: SessionView, _ controller: UIViewController) {
    guard let nav = controller.navigationController, let entries = host.popStack(nav)?.1,
      let top = entries.last, let previous = entries.dropLast().last,
      host.controllers[previous.visit] === controller
    else { return nil }
    (self.controller, from, to) = (controller, top.visit, previous.visit)
  }

  func select(_ host: SessionView, _ action: @escaping @MainActor (SessionView) -> Void) {
    guard let controller, let nav = controller.navigationController,
      nav.topViewController === controller, host.controllers[to] === controller,
      let entries = host.popStack(nav)?.1, let top = entries.last?.visit,
      top == to || (top == from && entries.dropLast().last?.visit == to)
    else { return }
    if top == to && host.acknowledgement == nil { return action(host) }
    let retry: @MainActor (SessionView) -> Void = { select($0, action) }
    objc_setAssociatedObject(host, Self.key, retry, .OBJC_ASSOCIATION_RETAIN_NONATOMIC)
  }

  static func settle(_ host: SessionView, _ accepted: Bool) {
    guard let retry = objc_getAssociatedObject(host, key) as? @MainActor (SessionView) -> Void
    else { return }
    objc_setAssociatedObject(host, key, nil, .OBJC_ASSOCIATION_RETAIN_NONATOMIC)
    if accepted { retry(host) }
  }
}

private func menuTarget(_ scene: Snapshot?, _ id: UInt32) -> UInt32? {
  let binding: ExactSceneInvocation? = scene?.row(id, .invocation)
  return binding?.command == 6 ? binding?.target : nil
}

// Read the current checkmarks when UIKit opens the menu. A change to a
// collection does not replace the bar button or interrupt its presentation.
@MainActor
func barMenu(_ host: SessionView, _ id: UInt32, _ item: UIBarButtonItem) -> UIMenu? {
  guard menuTarget(host.snapshot, id) != nil else { return nil }
  let deferred = UIDeferredMenuElement.uncached { [weak host, weak item] complete in
    complete(barMenuElements(host, id, item))
  }
  return UIMenu(children: [deferred])
}

@MainActor
func barMenuElements(_ host: SessionView?, _ id: UInt32, _ item: UIBarButtonItem?)
  -> [UIMenuElement]
{
  guard let host, let item, let window = host.window,
    let (controller, button) = host.sharingBarItem(id, in: window), button === item,
    let snapshot = host.snapshot, let parent = snapshot.node(id),
    let target = menuTarget(snapshot, id), let menu = snapshot.node(target)
  else { return [] }
  let pop = snapshot.inert(menu.node) ? BarPop(host, controller) : nil
  let opening = snapshot.header
  return menuElements(host, snapshot, menu, pop: pop) { [weak host, weak item] live in
    guard let host, let item, item.isEnabled, let window = host.window,
      live.header.session == opening.session, live.header.generation == opening.generation,
      host.sharingBarItem(id, in: window)?.1 === item
    else { return false }
    return live.acceptsTarget(id, generation: parent.generation) && menuTarget(live, id) == target
  }
}

// A page button whose popovertarget toggles a role="menu" popover opens it as the platform's menu, built from
// the popover's rows when UIKit opens it, as a bar item's does. SceneControl (a plain UIControl) asks for it in
// contextMenuInteraction(_:configurationForMenuAtLocation:); a UIButton takes it as its menu.
@MainActor
func bindButtonMenu(_ host: SessionView, _ view: UIView, _ node: ExactSceneNode?) {
  guard let control = view as? UIControl else { return }
  guard let node, let scene = host.snapshot, let target = menuTarget(scene, node.node),
    scene.role(target) == .menu
  else {
    if let control = control as? SceneControl, control.menuProvider != nil {
      control.menuProvider = nil
      control.isContextMenuInteractionEnabled = false
      control.showsMenuAsPrimaryAction = false
    } else if let button = control as? UIButton, button.menu != nil {
      button.menu = nil
      button.showsMenuAsPrimaryAction = false
    }
    return
  }
  let (id, generation) = (node.node, node.generation)
  let deferred = { [weak host, weak control] () -> UIMenu in
    UIMenu(children: [
      UIDeferredMenuElement.uncached { complete in
        guard let host, let control, control.tag == Int(id), let snapshot = host.snapshot,
          let parent = snapshot.node(id), parent.generation == generation,
          let target = menuTarget(snapshot, id), let menu = snapshot.node(target)
        else { return complete([]) }
        let session = snapshot.header.session
        complete(
          menuElements(host, snapshot, menu) { live in
            live.header.session == session && live.acceptsTarget(id, generation: generation)
              && menuTarget(live, id) == target
          })
      }
    ])
  }
  if let control = control as? SceneControl {
    control.menuProvider = deferred
    control.isContextMenuInteractionEnabled = true
    control.showsMenuAsPrimaryAction = true
  } else if let button = control as? UIButton {
    button.menu = deferred()
    button.showsMenuAsPrimaryAction = true
  }
}

@MainActor
func menuElements(
  _ host: SessionView, _ snapshot: Snapshot, _ menu: ExactSceneNode,
  allowsGroup: Bool = true, pop: BarPop? = nil, valid: @escaping @MainActor (Snapshot) -> Bool
) -> [UIMenuElement] {
  snapshot.children(menu.node).compactMap { child -> UIMenuElement? in
    guard let row = snapshot.node(child),
      let part: ExactSceneDialogPart = snapshot.row(child, .dialogpart),
      part.owner == menu.node, part.part == 4
    else { return nil }
    func menuState(_ scene: Snapshot) -> UInt32 {
      let role: ExactSceneAuthored? = scene.row(child, .authored)
      return (role?.state ?? 0) & (SceneState.displayNone | SceneState.checked)
    }
    let state = menuState(snapshot)
    if state & SceneState.displayNone != 0 { return nil }
    let enabled =
      row.flags & SceneFlag.disabled == 0 && (row.flags | menu.flags) & SceneFlag.authoredInert == 0
      && (pop != nil || snapshot.acceptsTarget(child, generation: row.generation))
    let title = snapshot.name(child)
    let image = menuSymbol(host, snapshot, child)
    @MainActor func current(_ live: Snapshot) -> Bool {
      guard let owner: ExactSceneDialogPart = live.row(child, .dialogpart),
        owner.owner == menu.node, owner.part == 4, owner.style == part.style,
        live.node(menu.node)?.generation == menu.generation,
        live.parent(child) == Int64(menu.node),
        live.acceptsTarget(child, generation: row.generation),
        let node = live.node(child), node.flags & SceneFlag.disabled == 0
      else { return false }
      return menuState(live) == state && live.name(child) == title
    }
    if let binding: ExactSceneInvocation = snapshot.row(child, .invocation), binding.command == 6 {
      guard allowsGroup, let inner = snapshot.node(binding.target)
      else { return nil }
      // A link nests its group. A bar can own sibling popovers in the same visit.
      let owner = snapshot.parent(menu.node)
      let groupOwner = snapshot.parent(inner.node)
      guard groupOwner == Int64(menu.node) || (owner >= 0 && groupOwner == owner)
      else { return nil }
      let items =
        enabled
        ? menuElements(host, snapshot, inner, allowsGroup: false, pop: pop) { live in
          valid(live) && current(live) && live.parent(menu.node) == owner
            && live.parent(inner.node) == groupOwner && menuTarget(live, child) == inner.node
        } : []
      return UIMenu(title: title, image: image, children: items)
    }
    var attributes: UIMenuElement.Attributes = enabled ? [] : .disabled
    if part.style == 2 { attributes.insert(.destructive) }
    let checked = state & SceneState.checked != 0
    @MainActor func deliver(_ host: SessionView) {
      guard let live = host.snapshot, valid(live), current(live),
        (live.row(child, .invocation) as ExactSceneInvocation?)?.command != 6,
        let target = live.nativeTarget(child)
      else { return }
      host.nativeInput(target, .activate)
    }
    return UIAction(title: title, image: image, attributes: attributes, state: checked ? .on : .off)
    {
      [weak host] _ in
      guard enabled, let host else { return }
      if let pop { return pop.select(host, deliver) }
      deliver(host)
    }
  }
}
