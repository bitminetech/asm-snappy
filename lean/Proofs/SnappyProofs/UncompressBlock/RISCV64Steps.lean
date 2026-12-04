import SnappyProofs.UncompressBlock.RISCV64Live
import SnappyProofs.UncompressBlock.RISCV64Scoped

noncomputable section

namespace Snappy.UncompressBlock.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.ReadLength.RISCV64 (Access expands seeded loadRun storeRun afterWrite afterWriteView)

def exactSite (offset : Nat) : Site :=
  (siteAt offset).getD (0, .compressed 0, .C_LI (0, .Regidx 0))

structure AtEncoding (offset width : Nat) (ins : instruction) : Prop where
  located : siteAt offset = some (exactSite offset)
  offsetExact : (exactSite offset).1 = offset
  sized : (exactSite offset).2.1.bytes.length = width
  exact : (exactSite offset).2.2 = ins

theorem AtEncoding.retired {call : Invocation} {current : View} {final : RegisterMachine}
    {offset width : Nat} {ins : instruction} (encoding : AtEncoding offset width ins)
    (entry : Entry call) (live : Live call current)
    (pc : current.registers.pc = call.place.code + BitVec.ofNat 64 offset)
    (step : (retireScalar width ins).run current.machine = .ok true final) :
    Retirement call.place.code (observed current.registers (exactSite offset)) current.machine final := by
  have selected : siteAt (exactSite offset).1 = some (exactSite offset) := by
    rw [encoding.offsetExact]
    exact encoding.located
  apply live.retired entry selected
  · rw [encoding.offsetExact]
    exact pc
  · rw [encoding.sized, encoding.exact]
    exact step

theorem afterWrite_silent (machine : RegisterMachine) (registers : CPU) (width : Nat) (dest : Reg) (value : Addr) :
    (afterWrite machine registers width dest value).sailOutput = machine.sailOutput := by
  unfold afterWrite writeGpr
  split <;> rfl

theorem replay_load {call : Invocation} {current : View} {offset width : Nat}
    {ins : instruction} (kind : Width) (base dest : Reg) (displacement : BitVec 12)
    (encoding : AtEncoding offset width ins) (entry : Entry call) (live : Live call current)
    (pc : current.registers.pc = call.place.code + BitVec.ofNat 64 offset)
    (expanded : expands ins (.LOAD (displacement, .Regidx base, .Regidx dest, kind == .byte, kind.bytes)) width)
    (readable : PermittedRead call.place (current.registers.reg base + displacement.signExtend 64) kind.bytes)
    (alignment : kind.bytes = 1 ∨ kind.bytes = 8 ∧
      (current.registers.reg base + displacement.signExtend 64).toNat % 8 = 0)
    (observes : dataOperations current.registers.reg ins =
      [⟨.read, current.registers.reg base + displacement.signExtend 64, kind.bytes⟩]) :
    let value := kind.load current.memory (current.registers.reg base + displacement.signExtend 64)
    let final := afterWrite current.machine current.registers width dest value
    let next := afterWriteView current.registers width dest value
    ScopedPath call.place [observed current.registers (exactSite offset)] current.machine final ∧
      Live call ⟨final, next, current.memory⟩ := by
  have system := live.system.trans (SystemRegistersAgree.setNextPC current.machine
    (current.registers.pc + BitVec.ofNat 64 width))
  have grant := entry.grants.read (seeded current.machine current.registers width) current.memory _
    kind.bytes system live.permissions readable alignment
  obtain ⟨⟨middle, retired, endPC⟩, registers, _, memory, stable⟩ := loadRun current.machine current.registers
    current.memory live.registers live.ram kind base dest displacement ins width expanded grant
  subst middle
  refine ⟨ScopedPath.singleton entry (encoding.retired entry live pc retired) ?_ (afterWrite_silent _ _ _ _ _),
    live.readOnly registers stable memory⟩
  rw [encoding.exact, observes]
  intro op inside
  obtain rfl := List.mem_singleton.mp inside
  exact readable

theorem replay_store_byte {call : Invocation} {current : View} {offset : Nat}
    (base source : Reg) (displacement : BitVec 12)
    (encoding : AtEncoding offset 4 (.STORE (displacement, .Regidx source, .Regidx base, 1)))
    (entry : Entry call) (live : Live call current)
    (pc : current.registers.pc = call.place.code + BitVec.ofNat 64 offset)
    (owned : PermittedWrite call.place (current.registers.reg base + displacement.signExtend 64) 1) :
    ∃ final, ScopedPath call.place [observed current.registers (exactSite offset)] current.machine final ∧
      Live call ⟨final, current.registers.advance 4,
        current.memory.write8 (current.registers.reg base + displacement.signExtend 64)
          ((current.registers.reg source).setWidth 8)⟩ := by
  have system := live.system.trans (SystemRegistersAgree.setNextPC current.machine (current.registers.pc + 4#64))
  have grant := entry.grants.write (seeded current.machine current.registers 4) current.memory _
    system live.permissions owned
  obtain ⟨final, ⟨middle, retired, endPC⟩, registers, ram, stable, frame⟩ := storeRun current.machine current.registers
    current.memory live.registers live.ram .byte base source displacement _ 4 (.inl ⟨rfl, rfl⟩) grant
  subst middle
  let nextPC := current.registers.pc + 4#64
  let seed := seeded current.machine current.registers 4
  let patch := putByteList seed (storeBytes (n := 1) (current.registers.reg base + displacement.signExtend 64)
    ((current.registers.reg source).setWidth 8))
  have raw := execute_STORE_RAM_exact seed current.registers base source displacement .byte grant.bare
    (live.registers.next nextPC) grant.data grant.physical grant.ordinary
  have next : patch.regs.get? .nextPC = some nextPC := by
    simp [patch, seed, seeded, nextPC, setNextPC]
  have exactStep := run_retireScalar current.machine patch current.registers live.registers 4
    (.STORE (displacement, .Regidx source, .Regidx base, 1)) nextPC raw next
  have finalExact := (EStateM.Result.ok.inj (retired.symm.trans exactStep)).2
  have silent : final.sailOutput = current.machine.sailOutput := by
    rw [finalExact]
    rfl
  refine ⟨final, ScopedPath.singleton entry (encoding.retired entry live pc retired) ?_ silent,
    live.wroteByte owned registers stable ram frame⟩
  rw [encoding.exact]
  intro op inside
  obtain rfl := List.mem_singleton.mp inside
  exact owned

end Snappy.UncompressBlock.RISCV64
