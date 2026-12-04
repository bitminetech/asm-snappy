import SnappyProofs.ReadLength.RISCV64Entry
import SnappyProofs.ReadLength.RISCV64Decode

noncomputable section

namespace Snappy.ReadLength.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 SnappyProofs.RISCV64Scalar

inductive Encoding where
  | compressed (word : BitVec 16)
  | base (word : BitVec 32)
  deriving DecidableEq

def Encoding.width : Encoding → Nat
  | .compressed _ => 2
  | .base _ => 4

def Encoding.bytes : Encoding → List UInt8
  | .compressed v => [UInt8.ofBitVec (v.setWidth 8), UInt8.ofBitVec ((v >>> 8).setWidth 8)]
  | .base v => [UInt8.ofBitVec (v.setWidth 8), UInt8.ofBitVec ((v >>> 8).setWidth 8),
    UInt8.ofBitVec ((v >>> 16).setWidth 8), UInt8.ofBitVec ((v >>> 24).setWidth 8)]

def encodingSites : List (Nat × Encoding) := [
  (0, .compressed 0x6110#16), (2, .compressed 0x6514#16), (4, .compressed 0x4701#16),
  (6, .compressed 0x4781#16), (8, .compressed 0x4801#16), (10, .base 0x02d87e63#32),
  (14, .base 0x010602b3#32), (18, .base 0x0002c883#32), (22, .compressed 0x0805#16),
  (24, .compressed 0x42f1#16), (26, .base 0x00579563#32), (30, .compressed 0x42c1#16),
  (32, .base 0x0258f363#32), (36, .base 0x07f8f293#32), (40, .base 0x00f292b3#32),
  (44, .base 0x00576733#32), (48, .base 0x08000313#32), (52, .base 0x0068e463#32),
  (56, .compressed 0x079d#16), (58, .compressed 0xbfc1#16), (60, .compressed 0xe198#16),
  (62, .base 0x0105b423#32), (66, .compressed 0x4501#16), (68, .compressed 0x8082#16),
  (70, .compressed 0x4509#16), (72, .compressed 0x8082#16)
]

theorem encodingImage : encodingSites.map (fun (_, code) => code.bytes) = Image.riscv64Instructions := by
  decide +kernel

theorem siteBytes : ∀ pair ∈ encodingSites,
    (Image.riscv64Instructions.flatten.drop pair.1).take pair.2.width = pair.2.bytes := by
  decide +kernel

theorem siteFits : ∀ pair ∈ encodingSites, pair.1 + pair.2.width ≤ 74 := by
  decide +kernel

private theorem siteWidth (code : Encoding) : code.bytes.length = code.width := by cases code <;> rfl

theorem byteAt {p : Placement} {memory : Memory} (image : placedImage p memory)
    {pair : Nat × Encoding} (site : pair ∈ encodingSites) {i : Nat} {b : UInt8}
    (used : pair.2.bytes[i]? = some b) :
    memory.read8 (p.codeBase + BitVec.ofNat 64 pair.1 + BitVec.ofNat 64 i) = b.toBitVec := by
  have inRange : i < pair.2.width := by
    have used := List.getElem?_eq_some_iff.mp used
    rw [← siteWidth]
    exact used.1
  have selected := congrArg (fun bytes : List UInt8 => bytes[i]?) (siteBytes pair site)
  change ((Image.riscv64Instructions.flatten.drop pair.1).take pair.2.width)[i]? =
    pair.2.bytes[i]? at selected
  rw [used, List.getElem?_take_of_lt inRange, List.getElem?_drop] at selected
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact image (pair.1 + i) b selected

abbrev ReviewedSite := Nat × Encoding × instruction

def reviewedSites : List ReviewedSite :=
  (encodingSites.zip instructions).map (fun ((offset, word), ins) => (offset, word, ins))

def Encoding.decodeWord : Encoding → SailM instruction
  | .compressed word => encdec_compressed_backwards word
  | .base word => encdec_backwards word

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
/-- Every reviewed site's selected decode comes from the actual Sail decoder. -/
theorem decodeReviewed (m : Machine) (profile : Profile m) {site : ReviewedSite}
    (chosen : site ∈ reviewedSites) :
    (site.2.1.decodeWord).run m = .ok site.2.2 m := by
  simp only [reviewedSites, encodingSites, instructions, List.zip_cons_cons, List.zip_nil_left,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at chosen
  rcases chosen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact decodeSite0 m profile
  · exact decodeSite1 m profile
  · exact decodeSite2 m profile
  · exact decodeSite3 m profile
  · exact decodeSite4 m profile
  · exact decodeSite5 m profile
  · exact decodeSite6 m profile
  · exact decodeSite7 m profile
  · exact decodeSite8 m profile
  · exact decodeSite9 m profile
  · exact decodeSite10 m profile
  · exact decodeSite11 m profile
  · exact decodeSite12 m profile
  · exact decodeSite13 m profile
  · exact decodeSite14 m profile
  · exact decodeSite15 m profile
  · exact decodeSite16 m profile
  · exact decodeSite17 m profile
  · exact decodeSite18 m profile
  · exact decodeSite19 m profile
  · exact decodeSite20 m profile
  · exact decodeSite21 m profile
  · exact decodeSite22 m profile
  · exact decodeSite23 m profile
  · exact decodeSite24 m profile
  · exact decodeSite25 m profile

theorem reviewedEncoding {site : ReviewedSite} (chosen : site ∈ reviewedSites) :
    (site.1, site.2.1) ∈ encodingSites := by
  obtain ⟨⟨⟨offset, encoding⟩, ins⟩, h, rfl⟩ := List.mem_map.mp chosen
  exact (List.of_mem_zip h).1

end Snappy.ReadLength.RISCV64
