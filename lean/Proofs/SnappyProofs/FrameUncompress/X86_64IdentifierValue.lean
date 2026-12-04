import SnappyProofs.FrameUncompress.X86_64Streams

namespace Snappy.FrameUncompress.X86_64

open X86
open EthLib.Base.ByteOrder
open EthLib.Networking.Snappy (streamIdentifier)

private theorem sixFields (a b c d e f : UInt8) :
    ofLE #v[a, b, c, d] = 0x50614e73 ∧ ofLE #v[e, f] = 0x5970 ↔
      [a, b, c, d, e, f] = streamIdentifier.drop 4 := by
  change _ ↔ [a, b, c, d, e, f] = [0x73, 0x4e, 0x61, 0x50, 0x70, 0x59]
  constructor
  · rintro ⟨head, tail⟩
    rw [ofLE_eq_foldr] at head tail
    change a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat)) = 0x50614e73 at head
    change e.toNat + 256 * f.toNat = 0x5970 at tail
    have ha : a.toNat < 256 := a.toBitVec.isLt
    have hb : b.toNat < 256 := b.toBitVec.isLt
    have hc : c.toNat < 256 := c.toBitVec.isLt
    have hd : d.toNat < 256 := d.toBitVec.isLt
    have he : e.toNat < 256 := e.toBitVec.isLt
    have hf : f.toNat < 256 := f.toBitVec.isLt
    rw [show a = (0x73 : UInt8) from UInt8.toNat_inj.mp (by change a.toNat = 115; omega),
      show b = (0x4e : UInt8) from UInt8.toNat_inj.mp (by change b.toNat = 78; omega),
      show c = (0x61 : UInt8) from UInt8.toNat_inj.mp (by change c.toNat = 97; omega),
      show d = (0x50 : UInt8) from UInt8.toNat_inj.mp (by change d.toNat = 80; omega),
      show e = (0x70 : UInt8) from UInt8.toNat_inj.mp (by change e.toNat = 112; omega),
      show f = (0x59 : UInt8) from UInt8.toNat_inj.mp (by change f.toNat = 89; omega)]
  · intro exactBytes
    simp only [List.cons.injEq, and_true] at exactBytes
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := exactBytes
    decide +kernel

theorem identifierFields {bytes : List UInt8} (six : bytes.length = 6) :
    ofLE (bytes.take 4).toArray.toVector = 0x50614e73 ∧ ofLE (bytes.drop 4).toArray.toVector = 0x5970 ↔
      bytes = streamIdentifier.drop 4 := by
  rcases bytes with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, tail⟩⟩⟩⟩⟩⟩⟩
  all_goals first | exact sixFields a b c d e f | simp only [List.length_cons, List.length_nil] at six; omega

set_option maxRecDepth 24000 in
theorem identifierValue {start : Invocation} (entry : Entry start) {s : Cpu} {offset width : Nat}
    (cells : CellFrame start s.mem) (addr : s.regs.rsi = start.place.data + BitVec.ofNat 64 offset)
    (span : s.regs.rax.toNat = width) (fits : offset + width ≤ start.place.bytes.size) :
    validIdentifier s ↔ width = 6 ∧ inputPart start.place offset width = streamIdentifier.drop 4 := by
  have value : s.regs.rax = 6#64 ↔ width = 6 :=
    ⟨fun h => span.symm.trans (congrArg BitVec.toNat h), fun h => BitVec.eq_of_toNat_eq (span.trans h)⟩
  unfold validIdentifier
  rw [value]
  by_cases size : width = 6
  · rw [size] at fits ⊢
    have first := inputPartRead entry cells (offset := offset) (width := 4) (by omega) (by decide)
    have tail := inputPartRead entry cells (offset := offset + 4) (width := 2) (by omega) (by decide)
    have firstPart : inputPart start.place offset 4 = (inputPart start.place offset 6).take 4 := by
      simp [inputPart, List.take_take]
    have tailPart : inputPart start.place (offset + 4) 2 = (inputPart start.place offset 6).drop 4 :=
      (dataTail (p := start.place) (offset := offset) (n := 6)).symm
    rw [firstPart] at first
    rw [tailPart] at tail
    rw [addr, BitVec.add_assoc, ← show BitVec.ofNat 64 (offset + 4) = BitVec.ofNat 64 offset + 4#64 from
      BitVec.ofNat_add offset 4]
    have word {a b : Val} : a = b ↔ a.toNat = b.toNat := ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
    rw [and_iff_right rfl, and_iff_right rfl, word, word]
    change (s.mem.readN (start.place.data + BitVec.ofNat 64 offset) 4).toNat = 0x50614e73 ∧
      (s.mem.readN (start.place.data + BitVec.ofNat 64 (offset + 4)) 2).toNat = 0x5970 ↔ _
    rw [first, tail]
    exact identifierFields (inputPartLength fits)
  · simp [size]

end Snappy.FrameUncompress.X86_64
