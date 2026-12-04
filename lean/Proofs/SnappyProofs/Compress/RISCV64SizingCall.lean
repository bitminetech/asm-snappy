import SnappyProofs.Compress.RISCV64ExecutionPath
import SnappyProofs.Compress.RISCV64Prologue

noncomputable section

set_option maxRecDepth 3000

namespace Snappy.Compress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.GetUncompressedLength.RISCV64 (byteOffsetNat)
open Snappy.ReadLength.RISCV64 (Event Region containsOffset separatedPoint pcEven_offset)
open SnappyProofs.ARM64Memory

local notation "SizeSite" => Snappy.CompressSize.RISCV64.Site

theorem sizeListed {start : Invocation} {raw : Encoder.Image} :
    start.place.sizeCode ∈ start.place.executable raw := by
  simp [Placement.executable]

theorem sizeCodeValid {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) :
    start.place.sizeCode.valid := entry.valid _ (List.mem_append_left _ sizeListed)

theorem sizeOffset {row : SizeSite} (member : row ∈ Snappy.CompressSize.RISCV64.sites) :
    row.offset + row.encoding.bytes.length ≤ 62 := by
  have checked : ∀ site ∈ Snappy.CompressSize.RISCV64.sites, site.offset + site.encoding.bytes.length ≤ 62 := by
    decide +kernel
  exact checked row member

theorem sizeSiteEven {row : SizeSite} (member : row ∈ Snappy.CompressSize.RISCV64.sites) :
    row.offset % 2 = 0 := by
  have checked : ∀ site ∈ Snappy.CompressSize.RISCV64.sites, site.offset % 2 = 0 := by decide +kernel
  exact checked row member

theorem sizeBaseEven {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) :
    (sizeBase start.place.code).toNat % 2 = 0 := by
  unfold sizeBase
  rw [BitVec.sub_eq_add_neg, BitVec.toNat_add,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod]
  have even := entry.alignment.1
  change (start.place.code.toNat % 2 + 0) % 2 = 0
  omega

theorem sizeStillLoaded {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    (cur : Cursor start) (row : SizeSite) (member : row ∈ Snappy.CompressSize.RISCV64.sites) :
    Snappy.CompressSize.RISCV64.LoadedSite cur.memory
      (sizeBase start.place.code + BitVec.ofNat 64 row.offset) row := by
  have prior := entry.sizeLoaded row member
  have width := sizeOffset member
  have byte (n : Nat) (limit : row.offset + n + 1 ≤ 64) :
      cur.memory.cells (sizeBase start.place.code + BitVec.ofNat 64 row.offset + BitVec.ofNat 64 n) =
        start.memory.cells (sizeBase start.place.code + BitVec.ofNat 64 row.offset + BitVec.ofNat 64 n) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact cursorExecutable entry cur sizeListed (containsOffset (sizeCodeValid entry) limit (by decide))
  change (match row.encoding with
    | .compressed word => cur.memory.read16 _ = word
    | .base word => cur.memory.read32 _ = word)
  change (match row.encoding with
    | .compressed word => start.memory.read16 _ = word
    | .base word => start.memory.read32 _ = word) at prior
  cases encoding : row.encoding with
  | compressed word =>
    rw [encoding] at prior width
    change row.offset + 2 ≤ 62 at width
    exact (show cur.memory.read16 _ = start.memory.read16 _ by
      simp only [Arm64.Memory.read16, Arm64.Memory.read8, byte 0 (by omega), byte 1 (by omega)]).trans prior
  | base word =>
    rw [encoding] at prior width
    change row.offset + 4 ≤ 62 at width
    exact (show cur.memory.read32 _ = start.memory.read32 _ by
      simp only [Arm64.Memory.read32, Arm64.Memory.read8, byte 0 (by omega), byte 1 (by omega),
        byte 2 (by omega), byte 3 (by omega)]).trans prior

theorem stackSlotAligned {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    {offset : Nat} (small : offset < 112) (aligned : offset % 8 = 0) :
    (start.place.stackAt offset).toNat % 8 = 0 := by
  unfold Placement.stackAt
  change (start.place.stack.base + BitVec.ofNat 64 offset).toNat % 8 = 0
  rw [byteOffsetNat (stackValid entry) small, Nat.add_mod, aligned]
  have base := entry.alignment.2.1
  change (start.place.stackBase.toNat % 8 + 0) % 8 = 0
  omega

theorem sizeWordAddress {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) :
    Readable start.place (start.place.input.base + 16) 8 ∧
      (start.place.input.base + 16).toNat % 8 = 0 := by
  have valid := entry.valid start.place.input (by simp)
  have minSize : 24 ≤ start.place.input.size := by
    have ⟨a, _, b, c, _⟩ := entry.inputGeometric
    omega
  have rangeBase : start.place.header.base.toNat + 24 ≤ 2 ^ 64 := by
    change start.place.input.base.toNat + 24 ≤ 2 ^ 64
    have upper : start.place.input.base.toNat + start.place.input.size ≤ 2 ^ 64 := valid
    omega
  have headerValid : start.place.header.valid := rangeBase
  constructor
  · exact .inl (.inl (containsOffset headerValid (by decide : 16 + 8 ≤ 24) (by decide)))
  · change (start.place.header.base + BitVec.ofNat 64 16).toNat % 8 = 0
    rw [byteOffsetNat headerValid (by decide : 16 < 24)]
    change (start.place.input.base.toNat + 16) % 8 = 0
    have aligned := entry.alignment.2.2.1
    omega

theorem sizeStackSeparate {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) :
    Snappy.CompressSize.RISCV64.CodeOutputDisjoint (sizeBase start.place.code) (start.place.stackAt 80) := by
  intro address visible i small same
  obtain ⟨offset, inside, rfl⟩ := visible
  apply (entry.fixed (start.place.stackAt 80 + BitVec.ofNat 64 i) ?_).2 start.place.sizeCode sizeListed
  · rw [← same]
    exact containsOffset (sizeCodeValid entry) (by change offset + 1 ≤ 64; omega) (by decide)
  · exact (Cursor.stackByte entry (stackWithin entry (by decide : 80 + 8 ≤ 112) (by decide)) i small).2

theorem sizeEntry {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    (pc : cur.cpu.pc = sizeBase start.place.code) (input : cur.cpu.reg 10 = start.place.input.base)
    (output : cur.cpu.reg 11 = start.place.stackAt 80) (link : cur.cpu.reg 1 = start.place.code + 64) :
    Snappy.CompressSize.RISCV64.SizingEntry cur.machine cur.cpu cur.memory := by
  let curProfile := cursorProfile entry cur
  have profile : Snappy.CompressSize.RISCV64.DecodeProfile cur.machine :=
    ⟨curProfile.misaValue, curProfile.privilege, curProfile.security⟩
  have ⟨loadable, loadAlign⟩ := sizeWordAddress entry
  have count : Snappy.CompressSize.RISCV64.countAddress cur.cpu = start.place.input.base + 16 := by
    unfold Snappy.CompressSize.RISCV64.countAddress
    rw [input]
  have countGrant := entry.grants.read _ cur.memory _ 8
    (cur.system.trans (SystemRegistersAgree.setNextPC cur.machine (cur.cpu.advance 2).pc))
    cur.permissions loadable (.inr ⟨.inr (.inr rfl), loadAlign⟩)
  have stepAlign (row : SizeSite) (member : row ∈ Snappy.CompressSize.RISCV64.sites) :
      (sizeBase start.place.code + BitVec.ofNat 64 row.offset).toNat % 2 = 0 := by
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod,
      sizeBaseEven entry, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64),
      sizeSiteEven member]
  refine ⟨cur.registers, cur.ram, profile, entry.bare.after cur.system, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pc]
    refine ⟨sizeStillLoaded entry cur, ?_, ?_⟩
    · intro row member
      apply pcEven_offset (sizeBaseEven entry)
      rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), sizeSiteEven member]
    · intro state stable row member
      have bound := sizeOffset member
      have width : 2 ≤ row.encoding.bytes.length := by
        cases row.encoding <;> first | exact (by decide : 2 ≤ 2) | exact (by decide : 2 ≤ 4)
      exact entry.grants.fetch state cur.memory start.place.sizeCode (cur.system.trans stable)
        sizeListed _
        (containsOffset (sizeCodeValid entry) (by change row.offset + 2 ≤ 64; omega) (by decide))
        (stepAlign row member)
  · rw [← count] at countGrant
    exact ⟨countGrant.bare, countGrant.data, countGrant.physical, countGrant.ordinary, countGrant.accessible⟩
  · intro later cpu stable same
    have address : Snappy.CompressSize.RISCV64.outputAddress cpu = start.place.stackAt 80 := same.trans output
    have seeded := cur.system.trans (stable.trans (SystemRegistersAgree.setNextPC later (cpu.advance 4).pc))
    have store := entry.grants.write _ cur.memory _ 8 seeded cur.permissions
      (.inl (stackWithin entry (by decide : 80 + 8 ≤ 112) (by decide)))
      (.inr ⟨.inr (.inr rfl), stackSlotAligned entry (by decide : 80 < 112) (by decide)⟩)
    rw [← address] at store
    exact ⟨store.bare, store.data, store.physical, store.ordinary, store.accessible⟩
  · simpa only [pc, Snappy.CompressSize.RISCV64.outputAddress, output] using sizeStackSeparate entry
  · have low : (start.place.code + 64#64).toNat % 2 = 0 := by
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod]
      have aligned := entry.alignment.1
      change (start.place.code.toNat % 2 + 0) % 2 = 0
      omega
    have current : cur.cpu.reg 1#5 = start.place.code + 64#64 := link
    change (cur.cpu.reg 1#5).getLsbD 0 = false
    rw [current]
    simp only [BitVec.getLsbD, Nat.testBit_zero, low]; rfl

theorem inputWord {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    (offset : Nat) (fits : offset + 8 ≤ 24) :
    cur.memory.read64 (start.place.input.base + BitVec.ofNat 64 offset) =
      start.memory.read64 (start.place.input.base + BitVec.ofNat 64 offset) := by
  have minSize : 24 ≤ start.place.input.size := by
    have ⟨a, _, b, c, _⟩ := entry.inputGeometric
    omega
  apply read64_eq_of_cells
  intro i small
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply cur.cells
  intro conflict
  exact (entry.fixed _ conflict).1
    (containsOffset (entry.valid start.place.input (by simp)) (by omega) (by decide))

theorem sizeRowsLocated {memory : Memory} {cpu : CPU} {row : SizeSite}
    (found : row ∈ Snappy.CompressSize.RISCV64.linkedSites memory cpu) :
    Size.atOffset row.offset = some row := by
  have member : row ∈ Snappy.CompressSize.RISCV64.sites := by
    unfold Snappy.CompressSize.RISCV64.linkedSites at found
    rcases List.mem_append.mp found with front | tail
    · exact List.mem_of_mem_take front
    split at tail
    · exact List.mem_of_mem_drop tail
    · rcases List.mem_append.mp tail with early | done
      · rcases List.mem_append.mp early with arithmetic | store
        · exact List.mem_of_mem_drop (List.mem_of_mem_take arithmetic)
        · exact List.mem_of_mem_drop (List.mem_of_mem_take store)
      · exact List.mem_of_mem_drop (List.mem_of_mem_take done)
  simp only [Snappy.CompressSize.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem sizing {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    (pc : cur.cpu.pc = sizeBase start.place.code) (input : cur.cpu.reg 10 = start.place.input.base)
    (output : cur.cpu.reg 11 = start.place.stackAt 80) (link : cur.cpu.reg 1 = start.place.code + 64)
    (accepted : start.place.bytes.length < 2 ^ 32) :
    ∃ after : Cursor start,
      Path raw start.place ((Snappy.CompressSize.RISCV64.linkedSites cur.memory cur.cpu).map (Size.event start.place))
        cur.machine after.machine ∧
      after.cpu.pc = start.place.code + 64 ∧
      (∀ r : Reg, r ≠ 5 → r ≠ 6 → r ≠ 10 → r ≠ 12 → after.cpu.reg r = cur.cpu.reg r) ∧
      after.cpu.reg 10 = 0 ∧
      after.memory = cur.memory.write64 (start.place.stackAt 80)
        (BitVec.ofNat 64 (start.place.bytes.length / 6 + start.place.bytes.length + 56)) := by
  let count := Snappy.CompressSize.RISCV64.countWord cur.memory cur.cpu
  have word : count.toNat = start.place.bytes.length := by
    change (cur.memory.read64 (cur.cpu.reg 10 + 16)).toNat = _
    rw [input]
    exact (congrArg BitVec.toNat (inputWord entry cur 16 (by decide))).trans entry.inputHeader.2.2
  have fits : ¬2 ^ 32 ≤ count.toNat := by rw [word]; omega
  have value : count / 6 + count + 56 =
      BitVec.ofNat 64 (start.place.bytes.length / 6 + start.place.bytes.length + 56) := by
    rw [← word, BitVec.ofNat_add, BitVec.ofNat_add]
    have modWord : BitVec.ofNat 64 count.toNat = count := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have quotient : BitVec.ofNat 64 (count.toNat / 6) = count / 6 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_udiv]
      change (count.toNat / 6) % (2 ^ 64) = count.toNat / 6
      have limit := count.isLt
      exact Nat.mod_eq_of_lt (by omega)
    rw [quotient, modWord]
    rfl
  obtain ⟨m, ran, reference, returned, preserved, footprint, system, cpu, registers, ram⟩ :=
    Snappy.CompressSize.RISCV64.run_fetched_call_with_view cur.machine cur.cpu cur.memory
      (sizeEntry entry cur pc input output link)
  have storeMemory : Snappy.CompressSize.RISCV64.resultMemory cur.memory cur.cpu =
      cur.memory.write64 (start.place.stackAt 80)
        (BitVec.ofNat 64 (start.place.bytes.length / 6 + start.place.bytes.length + 56)) := by
    unfold Snappy.CompressSize.RISCV64.resultMemory
    dsimp only
    change (if 2 ^ 32 ≤ count.toNat then cur.memory else cur.memory.write64 (cur.cpu.reg 11) _) = _
    rw [ite_eq_right fits, output, value]
  rw [storeMemory] at ram
  have frame : ∀ a : Nat, (a < (start.place.stackAt 80).toNat ∨ (start.place.stackAt 80).toNat + 8 ≤ a) →
      m.mem.get? a = cur.machine.mem.get? a := by
    intro a outside
    apply footprint a
    change ∀ i < 8, a ≠ (cur.cpu.reg 11).toNat + i
    rw [output]
    intro i inside
    omega
  let after := cur.write64
    (Cursor.stackByte entry (stackWithin entry (by decide : 80 + 8 ≤ 112) (by decide))) registers system ram frame
  rw [pc] at ran
  refine ⟨after, .sizing ran fun _ => sizeRowsLocated, ?_, ?_, ?_, rfl⟩
  · exact (Option.some.inj (registers.pc.symm.trans returned)).trans link
  · intro r a b c d
    exact Option.some.inj ((registers.gprs r).symm.trans (preserved r a b c d))
  · change cpu.reg 10 = 0
    have status : readGpr m 10 = some 0 := by
      unfold Snappy.CompressSize.RISCV64.ReferenceResult at reference
      change (match SnappyReference.compressSize count.toNat with | .error _ => _ | .ok _ => _) at reference
      rw [Snappy.CompressSize.reference_machine_size count (by rw [word]; exact accepted)] at reference
      exact reference.1
    exact Option.some.inj ((registers.gprs 10).symm.trans status)

end Snappy.Compress.RISCV64
