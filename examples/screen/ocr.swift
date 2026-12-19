// OCR helper for screen_ctgov.py --ocr (macOS Vision). Build: swiftc -O ocr.swift -o ocr
// Usage: ocr page1.png page2.png ...   prints the recognized text of each image in order.
import AppKit
import Foundation
import Vision

for path in CommandLine.arguments.dropFirst() {
  guard let img = NSImage(contentsOfFile: path),
    let cg = img.cgImage(forProposedRect: nil, context: nil, hints: nil)
  else { continue }
  let req = VNRecognizeTextRequest()
  req.recognitionLevel = .accurate
  req.usesLanguageCorrection = true
  try? VNImageRequestHandler(cgImage: cg, options: [:]).perform([req])
  for o in req.results ?? [] {
    if let c = o.topCandidates(1).first { print(c.string) }
  }
}
