extension Snapshot {
  /// Visits the texts that a shaped paragraph shows, each with its UTF-8 range in the paragraph.
  func visitGlyphTexts(_ id: UInt32, _ visit: (UInt32, Range<Int>) -> Void) {
    var offset = 0
    var stack = Array(children(id).reversed())
    while let child = stack.popLast() {
      guard node(child)?.kind == SceneKind.text.rawValue, !displayNone(child) else { continue }
      let nested = children(child)
      if !nested.isEmpty {
        stack.append(contentsOf: nested.reversed())
        continue
      }
      let start = offset
      offset += text(child).utf8.count
      if offset > start { visit(child, start..<offset) }
    }
  }
}

extension [ExglWire.Ink] {
  /// Neighbours in the same colours stay one part, so an underline runs through them.
  mutating func add(_ bytes: Range<Int>, _ light: UInt32, _ dark: UInt32) {
    var start = bytes.lowerBound
    if let last, last.bytes.upperBound == start, (last.light, last.dark) == (light, dark) {
      start = last.bytes.lowerBound
      removeLast()
    }
    append(.init(bytes: start..<bytes.upperBound, light: light, dark: dark))
  }
}
