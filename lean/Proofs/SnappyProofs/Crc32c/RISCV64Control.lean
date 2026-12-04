import SnappyProofs.Crc32c.RISCV64Replay
import SnappyProofs.ReadLength.RISCV64Guards
import SnappyProofs.ReadLength.RISCV64Transfer

noncomputable section

namespace Snappy.Crc32c.RISCV64

open LeanRV64D LeanRV64D.Functions
open SnappyProofs.RISCV64Scalar

private theorem decodedOne {m after : RegisterMachine} {size : Nat} {i : instruction}
    (path : Snappy.ReadLength.RISCV64.DecodedPath [(size, i)] m after) :
    (retireScalar size i).run m = .ok true after := by
  obtain ⟨next, ran, equality⟩ := path
  change next = after at equality
  exact equality ▸ ran

theorem fetch_one {entry m after : RegisterMachine} {s : CPU} {memory : Memory} {base : Addr}
    (code : CallCode entry memory base) (profile : DecodeProfile entry) (bare : BareMachine entry)
    (view : RegistersAgree m s) (same : SystemRegistersAgree entry m) (ram : RAMAgrees memory m)
    (site : Site) (registered : site ∈ sites) (wherePC : s.pc = base + BitVec.ofNat 64 site.offset)
    (executes : (retireScalar site.encoding.bytes.length site.instruction).run m = .ok true after) :
    FetchedRun base m [site] after := by
  have pc : m.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset) :=
    view.pc.trans (congrArg some wherePC)
  have retired := fetch_step code profile bare same ram registered pc executes
  exact FetchedRun.step pc retired (FetchedRun.done base after)

def guardView (s : CPU) : CPU :=
  Snappy.ReadLength.RISCV64.branchView s 12 13 34 .BGEU

theorem guard_result (s : CPU) :
    (guardView s).pc =
      if (s.reg 13).toNat ≤ (s.reg 12).toNat then s.pc + 34#64 else s.pc + 4#64 := by
  simp [guardView, Snappy.ReadLength.RISCV64.branchView,
    Snappy.ReadLength.RISCV64.afterBranchView, branchTaken]

theorem fetch_guard {entry m : RegisterMachine} {s : CPU} {memory : Memory} {base : Addr}
    (code : CallCode entry memory base) (profile : DecodeProfile entry) (bare : BareMachine entry)
    (view : RegistersAgree m s) (same : SystemRegistersAgree entry m) (ram : RAMAgrees memory m)
    (wherePC : s.pc = base + 22#64)
    (target : Sail.BitVec.access (base + 56#64) 0 = 0#1) :
    ∃ after, FetchedRun base m [slot ⟨8, by decide⟩] after ∧ RegistersAgree after (guardView s) ∧
      after.mem = m.mem ∧ SystemRegistersAgree m after := by
  have aligned : Sail.BitVec.access (s.pc + (34 : BitVec 13).signExtend 64) 0 = 0#1 := by
    rw [wherePC, BitVec.add_assoc]
    exact target
  obtain ⟨after, ran, projected, memoryEq, system⟩ := Snappy.ReadLength.RISCV64.branchRun
    view 12 13 34 .BGEU aligned (profile.after same).misaValue
  exact ⟨after, fetch_one code profile bare view same ram (slot ⟨8, by decide⟩) (slot_mem _)
    wherePC (decodedOne ran), projected, memoryEq, system⟩

def jumpView (s : CPU) : CPU := {s with pc := s.pc + (-32#64)}

private theorem jump_decoded {m : RegisterMachine} {s : CPU} (view : RegistersAgree m s)
    (misa : m.regs.get? .misa = some 0x800000000014112d)
    (aligned : Sail.BitVec.access (s.pc + (-32#64)) 0 = 0#1) :
    (retireScalar 2 (.C_J (-16))).run m =
      .ok true (Snappy.ReadLength.RISCV64.afterJump m s (jumpView s).pc) := by
  let next := s.pc + BitVec.ofNat 64 2
  let target := (jumpView s).pc
  let seeded := setNextPC m next
  have link : seeded.regs.get? .nextPC = some next := by simp [seeded, setNextPC]
  have feature := SystemRegistersAgree.setNextPC m next .misa (by unfold IsSystemRegister; decide +kernel)
  have action := Snappy.ReadLength.RISCV64.run_JAL_zero seeded s (view.next next) (-32) next
    0x800000000014112d link aligned (feature.trans misa) (by decide +kernel)
  have nextPC : (setNextPC seeded target).regs.get? .nextPC = some target := by simp [setNextPC]
  have expansion : (executeSupported (.C_J (-16))).run seeded =
      .ok (.ExecuteAs (.JAL (-32, .Regidx 0))) seeded := rfl
  exact run_retireScalar_expanded _ _ _ view 2 _ _ target expansion action nextPC

theorem fetch_jump {entry m : RegisterMachine} {s : CPU} {memory : Memory} {base : Addr}
    (code : CallCode entry memory base) (profile : DecodeProfile entry) (bare : BareMachine entry)
    (view : RegistersAgree m s) (same : SystemRegistersAgree entry m) (ram : RAMAgrees memory m)
    (wherePC : s.pc = base + 54#64)
    (target : Sail.BitVec.access (base + 22#64) 0 = 0#1) :
    ∃ after, FetchedRun base m [slot ⟨18, by decide⟩] after ∧ RegistersAgree after (jumpView s) ∧
      after.mem = m.mem ∧ SystemRegistersAgree m after := by
  have aligned : Sail.BitVec.access (s.pc + (-32#64)) 0 = 0#1 := by
    rw [wherePC, BitVec.add_assoc]
    exact target
  let after := Snappy.ReadLength.RISCV64.afterJump m s (jumpView s).pc
  have retired := jump_decoded view (profile.after same).misaValue aligned
  have projected := Snappy.ReadLength.RISCV64.afterJump_agrees view (jumpView s).pc
  obtain ⟨held, system⟩ := Snappy.ReadLength.RISCV64.afterJump_keeps m s (jumpView s).pc
  exact ⟨after, fetch_one code profile bare view same ram (slot ⟨18, by decide⟩) (slot_mem _)
    wherePC retired, projected, held, system⟩

def returnView (s : CPU) : CPU := {s with pc := Snappy.ReadLength.RISCV64.returnTarget s}

theorem fetch_return {entry m : RegisterMachine} {s : CPU} {memory : Memory} {base : Addr}
    (code : CallCode entry memory base) (profile : DecodeProfile entry) (bare : BareMachine entry)
    (view : RegistersAgree m s) (same : SystemRegistersAgree entry m) (ram : RAMAgrees memory m)
    (wherePC : s.pc = base + 96#64) :
    ∃ after, FetchedRun base m [slot ⟨31, by decide⟩] after ∧ RegistersAgree after (returnView s) ∧
      after.mem = m.mem ∧ SystemRegistersAgree m after := by
  let target := Snappy.ReadLength.RISCV64.returnTarget s
  let after := Snappy.ReadLength.RISCV64.afterJump m s target
  have current := profile.after same
  have rd := Snappy.ReadLength.RISCV64.returnRun view current.misaValue current.privilege current.security
  have projected := Snappy.ReadLength.RISCV64.afterJump_agrees view target
  obtain ⟨held, system⟩ := Snappy.ReadLength.RISCV64.afterJump_keeps m s target
  exact ⟨after, fetch_one code profile bare view same ram (slot ⟨31, by decide⟩) (slot_mem _)
    wherePC (decodedOne rd), projected, held, system⟩

end Snappy.Crc32c.RISCV64
