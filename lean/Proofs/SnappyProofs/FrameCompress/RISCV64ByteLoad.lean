import SnappyProofs.FrameCompress.RISCV64Store

noncomputable section

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.Crc32c.RISCV64 (Site)
open Snappy.ReadLength.RISCV64 (Event)

theorem byteLoad {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start) (cur : Cursor start)
    {site : Site} {offset : Nat} (base dst : Reg) (imm : BitVec 12)
    (found : siteAt site.1 = some site) (siteOffset : site.1 = offset)
    (pc : cur.cpu.pc = start.place.code + BitVec.ofNat 64 offset)
    (form : site.2.1.bytes.length = 4 ∧ site.2.2 = .LOAD (imm, .Regidx base, .Regidx dst, true, 1))
    {address : Addr} (addr : cur.cpu.reg base + imm.signExtend 64 = address)
    (owned : Readable start.place address 1) :
    ∃ finish : Cursor start,
      Retires start.place.code (Snappy.ReadLength.RISCV64.site start.place.code offset 4 [⟨.read,address,1⟩])
        cur.machine finish.machine ∧
      finish.cpu = (cur.cpu.put dst ((cur.memory.read8 address).zeroExtend 64)).advance 4 ∧ finish.memory = cur.memory := by
  let seed := setNextPC cur.machine (cur.cpu.advance 4).pc
  have state := cur.system.trans (SystemRegistersAgree.setNextPC cur.machine (cur.cpu.advance 4).pc)
  have authority := entry.grants.read seed cur.memory address 1 state cur.permissions owned (.inl rfl)
  rw [← addr] at authority
  have place : cur.cpu.pc = start.place.code + BitVec.ofNat 64 site.1 := by rwa [siteOffset]
  have executed : RegisterRetires cur.machine site.2.1.bytes.length site.2.2
      ((cur.cpu.put dst ((cur.memory.read8 address).zeroExtend 64)).advance 4) := by
    rw [form.1, form.2, ← addr]
    apply retire_register_write cur.machine cur.cpu cur.registers
    exact execute_LOAD_RAM seed cur.cpu cur.memory base dst imm .byte authority.bare
      (cur.registers.next (cur.cpu.advance 4).pc) cur.ram authority.data authority.physical authority.ordinary authority.accessible
  obtain ⟨finish, retired, cpu, mem⟩ := advanceRegister entry cur found place executed
  have event : wrapperObserved cur.cpu site =
      Snappy.ReadLength.RISCV64.site start.place.code offset 4 [⟨.read,address,1⟩] := by
    unfold wrapperObserved Snappy.ReadLength.RISCV64.site
    rw [pc, form.1, form.2]
    change _ ++ ([⟨.read, cur.cpu.reg base + imm.signExtend 64, 1⟩] : Event) = _
    rw [addr]
  exact ⟨finish, event ▸ retired, cpu, mem⟩

end Snappy.FrameCompress.RISCV64
