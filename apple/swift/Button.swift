import UIKit

final class SceneButton: SceneButtonBase {
  weak var host: SessionView?
  var slop = UIEdgeInsets.zero
  private var pressedScaleActive = false
  override var isHighlighted: Bool {
    didSet {
      guard isHighlighted != oldValue else { return }
      // Native UIButton.Configuration glass styles animate their own press swell.
      guard configuration == nil else { return }
      let active = isHighlighted && isEnabled
      guard active != pressedScaleActive else { return }
      pressedScaleActive = active
      let target = active ? CGAffineTransform(scaleX: 0.96, y: 0.96) : .identity
      UIView.animate(
        withDuration: active ? 0.12 : 0.22,
        delay: 0,
        usingSpringWithDamping: 0.82,
        initialSpringVelocity: 0,
        options: [.allowUserInteraction, .beginFromCurrentState]
      ) {
        self.transform = target
      }
    }
  }
  override func tintColorDidChange() {
    super.tintColorDidChange()
    if configurationUpdateHandler != nil { setNeedsUpdateConfiguration() }
  }
  override func point(inside point: CGPoint, with event: UIEvent?) -> Bool {
    bounds.inset(by: slop).contains(point)
  }
  override func contextMenuInteraction(
    _ interaction: UIContextMenuInteraction,
    previewForHighlightingMenuWithConfiguration configuration: UIContextMenuConfiguration
  ) -> UITargetedPreview? {
    menu == nil
      ? super.contextMenuInteraction(interaction, previewForHighlightingMenuWithConfiguration: configuration)
      : invokerPreview()
  }
  override func contextMenuInteraction(
    _ interaction: UIContextMenuInteraction,
    previewForDismissingMenuWithConfiguration configuration: UIContextMenuConfiguration
  ) -> UITargetedPreview? {
    menu == nil
      ? super.contextMenuInteraction(interaction, previewForDismissingMenuWithConfiguration: configuration)
      : invokerPreview()
  }
}
extension SessionView {
  func resetRecycledButton(_ view: UIView) {
    guard let button = view as? SceneButton else { return }
    button.slop = .zero
    button.layer.removeAllAnimations()
    button.transform = .identity
    button.tintAdjustmentMode = .automatic
    button.adjustsImageWhenDisabled = true
    if button.image(for: .normal) != nil {
      button.setImage(nil, for: .normal)
      button.setPreferredSymbolConfiguration(nil, forImageIn: .normal)
    }
    if button.configuration != nil { button.configuration = nil }
    if let label = button.titleLabel {
      clearAttributedForTypography(self, label)
      button.setTitle(nil, for: .normal)
      label.textAlignment = .natural
      label.numberOfLines = 1
      label.lineBreakMode = .byTruncatingMiddle
    }
  }
  func buttonFace(
    _ id: UInt32, symbolSource: ((Snapshot, inout [UInt32]) -> (UInt32, UIImage)?)? = nil
  ) {
    guard let snapshot = snapshot, let button = views[id] as? SceneButton else { return }
    var ids = snapshot.subtree([id])
    // Resolve the symbol before the title so the two fonts stay independent.
    if let symbolSource {
      if let (node, image) = symbolSource(snapshot, &ids) {
        button.setImage(image, for: .normal)
        button.setPreferredSymbolConfiguration(
          UIImage.SymbolConfiguration(font: platformFont(node)), forImageIn: .normal)
      } else if button.image(for: .normal) != nil {
        button.setImage(nil, for: .normal)
        button.setPreferredSymbolConfiguration(nil, forImageIn: .normal)
      }
    }
    let slop: ExactSceneSlop? = snapshot.row(id, .slop)
    button.slop =
      slop.map {
        UIEdgeInsets(
          top: -CGFloat($0.top), left: -CGFloat($0.left), bottom: -CGFloat($0.bottom),
          right: -CGFloat($0.right))
      } ?? .zero
    // A configured button owns its title label. Clearing its attributed
    // text here can erase the foreground that UIKit chose for the fill.
    guard button.configuration == nil && !usesButtonMaterialStyle(self, id) else { return }
    if let label = button.titleLabel { clearAttributedForTypography(self, label) }
    let caption = snapshot.buttonCaption(ids)
    button.setAttributedTitle(nil, for: .normal)
    button.setTitle(caption.title, for: .normal)
    let titleNode = caption.first ?? id
    let size = snapshot.font(titleNode)
    let body = UIFont.preferredFont(forTextStyle: .body, compatibleWith: traitCollection)
    button.titleLabel?.adjustsFontForContentSizeCategory = size == nil
    button.titleLabel?.font = size.map { body.withSize(CGFloat($0)) } ?? body
    let ink = snapshot.buttonTitleInk(caption.first, button: id)
    let fg = ink.map { packedControlColour($0.light, $0.dark) }
    button.setTitleColor(fg, for: .normal)
    #if TEXT_STYLES
      if textStyle(titleNode) != nil {
        let resolved = platformFont(titleNode)
        button.titleLabel?.font = resolved
        if let label = button.titleLabel {
          styleText(label, titleNode)
          if let attr = label.attributedText, attr.length > 0 {
            let styled = NSMutableAttributedString(attributedString: attr)
            if let fg {
              styled.addAttribute(
                .foregroundColor, value: fg, range: NSRange(location: 0, length: styled.length))
            }
            button.setAttributedTitle(styled, for: .normal)
          } else {
            button.titleLabel?.font = resolved
          }
        }
      }
    #endif
  }
}
@inline(__always)
private func clearAttributedForTypography<T: UIView>(_: T, _: UILabel) {}
@MainActor @inline(__always)
private func usesButtonMaterialStyle<T: UIView>(_: T, _: UInt32) -> Bool { false }
