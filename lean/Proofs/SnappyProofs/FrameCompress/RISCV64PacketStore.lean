import SnappyProofs.FrameCompress.RISCV64Store
import SnappyProofs.FrameCompress.RISCV64Linear

noncomputable section

set_option maxRecDepth 15000

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event)

inductive PacketWord
  | compressedHeader | compressedChecksum | rawHeader | rawChecksum

def PacketWord.offset : PacketWord → Nat
  | .compressedHeader => 234
  | .compressedChecksum => 264
  | .rawHeader => 328
  | .rawChecksum => 358

def PacketWord.reg : PacketWord → Reg
  | .compressedHeader | .rawHeader => 5
  | .compressedChecksum | .rawChecksum => 29

def storeByteTrace (base address : Addr) (offset : Nat) : Event :=
  Snappy.ReadLength.RISCV64.site base offset 4 [⟨.write, address, 1⟩]

def storePlainTrace (base : Addr) (offset width : Nat) : Event :=
  Snappy.ReadLength.RISCV64.site base offset width

def packetWordTrace (base target : Addr) (word : PacketWord) : List Event :=
  let k := word.offset
  [storeByteTrace base target k, storePlainTrace base (k + 4) 4,
   storeByteTrace base (target + 1#64) (k + 8), storePlainTrace base (k + 12) 4,
   storeByteTrace base (target + 2#64) (k + 16), storePlainTrace base (k + 20) 4,
   storeByteTrace base (target + 3#64) (k + 24), storePlainTrace base (k + 28) 2]

def wordByte (value : Addr) (index : Nat) : BitVec 8 := (value >>> (8 * index)).setWidth 8

def packetWordMemory (m : Memory) (target value : Addr) : Memory :=
  (((m.write8 target (wordByte value 0)).write8 (target + 1#64) (wordByte value 1)).write8
    (target + 2#64) (wordByte value 2)).write8 (target + 3#64) (wordByte value 3)

private theorem firstRow (word : PacketWord) :
    (reviewed word.offset).2.1.bytes.length = 4 ∧
      (reviewed word.offset).2.2 = .STORE (0, .Regidx word.reg, .Regidx 22, 1) := by
  cases word <;> exact ⟨rfl, rfl⟩

private theorem firstOffset (word : PacketWord) : (reviewed word.offset).1 = word.offset := by
  cases word <;> rfl

private theorem firstLocated (word : PacketWord) : siteAt (reviewed word.offset).1 = some (reviewed word.offset) := by
  cases word <;> rfl

private theorem shiftRow (word : PacketWord) (i : Fin 3) :
    Linear (word.offset + 4 + 8 * i.val) [.srli 6 word.reg (BitVec.ofNat 6 (8 * (i.val + 1)))] := by
  have checked : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by have bound := i.isLt; omega
  rcases checked with eq | eq | eq
  · have same : i = 0 := Fin.eq_of_val_eq eq
    subst i
    cases word
    · exact .step (reviewed 238) rfl rfl rfl rfl (.stop _)
    · exact .step (reviewed 268) rfl rfl rfl rfl (.stop _)
    · exact .step (reviewed 332) rfl rfl rfl rfl (.stop _)
    · exact .step (reviewed 362) rfl rfl rfl rfl (.stop _)
  · have same : i = 1 := Fin.eq_of_val_eq eq
    subst i
    cases word
    · exact .step (reviewed 246) rfl rfl rfl rfl (.stop _)
    · exact .step (reviewed 276) rfl rfl rfl rfl (.stop _)
    · exact .step (reviewed 340) rfl rfl rfl rfl (.stop _)
    · exact .step (reviewed 370) rfl rfl rfl rfl (.stop _)
  · have same : i = 2 := Fin.eq_of_val_eq eq
    subst i
    cases word
    · exact .step (reviewed 254) rfl rfl rfl rfl (.stop _)
    · exact .step (reviewed 284) rfl rfl rfl rfl (.stop _)
    · exact .step (reviewed 348) rfl rfl rfl rfl (.stop _)
    · exact .step (reviewed 378) rfl rfl rfl rfl (.stop _)

private theorem finalRow (word : PacketWord) : Linear (word.offset + 28) [.cAddImm 22 4] := by
  cases word
  · exact .step (reviewed 262) rfl rfl rfl rfl (.stop _)
  · exact .step (reviewed 292) rfl rfl rfl rfl (.stop _)
  · exact .step (reviewed 356) rfl rfl rfl rfl (.stop _)
  · exact .step (reviewed 386) rfl rfl rfl rfl (.stop _)

private theorem storeIndexRow (word : PacketWord) (i : Fin 3) :
    let offset := word.offset + 8 + 8 * i.val
    let row := reviewed offset
    siteAt row.1 = some row ∧ row.1 = offset ∧
      row.2.1.bytes.length = 4 ∧ row.2.2 = .STORE (BitVec.ofNat 12 (i.val + 1), .Regidx 6, .Regidx 22, 1) := by
  have checked : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by have bound := i.isLt; omega
  rcases checked with eq | eq | eq
  · have same : i = 0 := Fin.eq_of_val_eq eq
    subst i
    cases word <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · have same : i = 1 := Fin.eq_of_val_eq eq
    subst i
    cases word <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · have same : i = 2 := Fin.eq_of_val_eq eq
    subst i
    cases word <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem pcPlus {p next : Addr} {offset width : Nat} (atSite : next = p + BitVec.ofNat 64 offset) :
    next + BitVec.ofNat 64 width = p + BitVec.ofNat 64 (offset + width) := by
  rw [atSite, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

private theorem shiftValue (i : Fin 3) :
    (BitVec.ofNat 6 (8 * (i.val + 1))).toNat = 8 * (i.val + 1) := by
  have limit := i.isLt
  exact Nat.mod_eq_of_lt (by omega)

private theorem storeByteIndex {s : Invocation} {image : Encoder.Image} (entry : Entry image s)
    (cur : Cursor s) (word : PacketWord) (i : Fin 3) {dest value : Addr}
    (pc : cur.cpu.pc = s.place.code + BitVec.ofNat 64 (word.offset + 4 + 8 * i.val))
    (base : cur.cpu.reg 22 = dest) (reg : cur.cpu.reg word.reg = value)
    (owns : Writable s.place (dest + BitVec.ofNat 64 (i.val + 1)) 1) :
    ∃ after : Cursor s,
      Path s.place.code
        [storePlainTrace s.place.code (word.offset + 4 + 8 * i.val) 4,
         storeByteTrace s.place.code (dest + BitVec.ofNat 64 (i.val + 1)) (word.offset + 8 + 8 * i.val)]
        cur.machine after.machine ∧ after.cpu.pc = s.place.code + BitVec.ofNat 64 (word.offset + 12 + 8 * i.val) ∧
      (∀ r : Reg, r ≠ 6 → after.cpu.reg r = cur.cpu.reg r) ∧
      after.memory = cur.memory.write8 (dest + BitVec.ofNat 64 (i.val + 1)) (wordByte value (i.val + 1)) := by
  obtain ⟨shift, shifted, view, memory⟩ := (shiftRow word i).replay entry cur pc
  have newPC : shift.cpu.pc = s.place.code + BitVec.ofNat 64 (word.offset + 8 + 8 * i.val) := by
    rw [view]
    change cur.cpu.pc + BitVec.ofNat 64 4 = _
    rw [pcPlus pc]
    congr 2 <;> omega
  have other (r : Reg) (unchanged : r ≠ 6#5) : shift.cpu.reg r = cur.cpu.reg r := by
    rw [view]
    simp [sequence, Operation.apply, Operation.width, Operation.destination, CPU.advance, CPU.reg, CPU.put, unchanged]
  have source : shift.cpu.reg 6 = value >>> (8 * (i.val + 1)) := by
    rw [view]
    change cur.cpu.reg word.reg >>> (BitVec.ofNat 6 (8 * (i.val + 1))).toNat = _
    rw [reg, shiftValue]
  have address : shift.cpu.reg 22 + (BitVec.ofNat 12 (i.val + 1)).signExtend 64 =
      dest + BitVec.ofNat 64 (i.val + 1) := by
    rw [other 22 (by decide), base]
    have small := i.isLt
    have immediate : ∀ j : Fin 3, (BitVec.ofNat 12 (j.val + 1)).signExtend 64 = BitVec.ofNat 64 (j.val + 1) := by
      decide +kernel
    rw [immediate i]
  obtain ⟨after, emitted, stored, storedMem⟩ := storeRow entry shift
    (site := reviewed (word.offset + 8 + 8 * i.val)) .byte 22 6
    (BitVec.ofNat 12 (i.val + 1)) (storeIndexRow word i).1 (storeIndexRow word i).2.1 newPC
    (storeIndexRow word i).2.2 address owns (.inl rfl)
    (fun j bound => by
      have zero : j = 0 := by
        change j < 1 at bound
        omega
      subst j
      simpa using owns)
  refine ⟨after, ?_, ?_, ?_, ?_⟩
  · exact shifted.append (.step emitted (.done _))
  · rw [stored]
    change shift.cpu.pc + BitVec.ofNat 64 4 = _
    rw [pcPlus newPC]
    congr 2 <;> omega
  · intro r unchanged
    rw [stored]
    exact other r unchanged
  · change after.memory = writeByteList shift.memory (storeBytes (n := 1)
      (dest + BitVec.ofNat 64 (i.val + 1)) ((shift.cpu.reg 6).setWidth 8)) at storedMem
    rw [storedMem, writeByteList_store_one, memory, source]
    rfl

private theorem packetReg (word : PacketWord) : word.reg ≠ 6#5 := by
  cases word <;> decide

theorem store_packet_word {s : Invocation} {image : Encoder.Image} (entry : Entry image s)
    (cur : Cursor s) (word : PacketWord) {dest value : Addr}
    (pc : cur.cpu.pc = s.place.code + BitVec.ofNat 64 word.offset)
    (base : cur.cpu.reg 22 = dest) (reg : cur.cpu.reg word.reg = value)
    (owns : ∀ i < 4, Writable s.place (dest + BitVec.ofNat 64 i) 1) :
    ∃ after : Cursor s, Path s.place.code (packetWordTrace s.place.code dest word) cur.machine after.machine ∧
      after.cpu.pc = s.place.code + BitVec.ofNat 64 (word.offset + 30) ∧
      after.cpu.reg 22 = dest + 4#64 ∧
      (∀ r : Reg, r ≠ 6#5 → r ≠ 22#5 → after.cpu.reg r = cur.cpu.reg r) ∧
      after.memory = packetWordMemory cur.memory dest value := by
  have owned : Writable s.place dest 1 := by simpa using owns 0 (by decide)
  obtain ⟨first, wrote, firstCPU, firstMem⟩ := storeRow entry cur (site := reviewed word.offset)
    .byte 22 word.reg 0 (firstLocated word) (firstOffset word) pc (firstRow word)
    (by simpa using base) owned (.inl rfl)
    (fun i bound => by
      have zero : i = 0 := by
        change i < 1 at bound
        omega
      subst i
      simpa using owned)
  have pc4 : first.cpu.pc = s.place.code + BitVec.ofNat 64 (word.offset + 4) := by
    rw [firstCPU]
    exact pcPlus pc
  obtain ⟨second, step1, pc12, gpr1, mem1⟩ := storeByteIndex entry first word 0 (dest := dest) (value := value)
    pc4 (firstCPU.symm ▸ base) (firstCPU.symm ▸ reg) (owns 1 (by decide))
  obtain ⟨third, step2, pc20, gpr2, mem2⟩ := storeByteIndex entry second word 1 (dest := dest) (value := value)
    (by exact pc12) ((gpr1 22 (by decide)).trans (firstCPU.symm ▸ base))
    ((gpr1 word.reg (packetReg word)).trans (firstCPU.symm ▸ reg)) (owns 2 (by decide))
  obtain ⟨fourth, step3, pc28, gpr3, mem3⟩ := storeByteIndex entry third word 2 (dest := dest) (value := value)
    (by exact pc20) ((gpr2 22 (by decide)).trans ((gpr1 22 (by decide)).trans (firstCPU.symm ▸ base)))
    ((gpr2 word.reg (packetReg word)).trans
      ((gpr1 word.reg (packetReg word)).trans (firstCPU.symm ▸ reg))) (owns 3 (by decide))
  obtain ⟨after, stepped, afterCPU, afterMem⟩ := (finalRow word).replay entry fourth pc28
  have carried (r : Reg) (r6 : r ≠ 6#5) : fourth.cpu.reg r = cur.cpu.reg r := by
    rw [gpr3 r r6, gpr2 r r6, gpr1 r r6, firstCPU]
    rfl
  refine ⟨after, .step wrote (step1.append (step2.append (step3.append stepped))), ?_, ?_, ?_, ?_⟩
  · rw [afterCPU]
    change fourth.cpu.pc + BitVec.ofNat 64 2 = _
    exact pcPlus pc28
  · rw [afterCPU]
    change fourth.cpu.reg 22 + 4#64 = _
    rw [carried 22 (by decide), base]
  · intro r r6 r22
    rw [afterCPU]
    by_cases zero : r = 0#5
    · subst r
      simp [CPU.reg]
    · simpa [sequence, Operation.apply, Operation.width, Operation.destination, CPU.reg, CPU.put, CPU.advance, r22, zero]
        using carried r r6
  · change first.memory = writeByteList cur.memory (storeBytes (n := 1) dest
      ((cur.cpu.reg word.reg).setWidth 8)) at firstMem
    rw [afterMem, mem3, mem2, mem1, firstMem, writeByteList_store_one, reg]
    rfl

end Snappy.FrameCompress.RISCV64
