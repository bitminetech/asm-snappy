import SnappyProofs.CompressBlock.X86_64TableProbe
import SnappyProofs.CompressBlock.X86_64MatchSetup
import SnappyProofs.CompressBlock.X86_64CandidateTable

namespace Snappy.CompressBlock.X86_64

open X86

def previousSlotLea : Instr :=
  ⟨.lea .q .r11 {base := some .r14, disp := (-1)}, 4⟩

def previousSlotReady (s : Cpu) : Cpu :=
  { s with regs := s.regs.set .r11 (s.regs.r14 - 1), rip := s.rip + 4#64 }

set_option linter.unusedSimpArgs false in
private theorem previousSlotLea_eval (s : Cpu) (live : s.ms = none) :
    step previousSlotLea s = previousSlotReady s := by
  have offset : s.regs.r14 + 18446744073709551615#64 = s.regs.r14 - 1#64 := by bv_omega
  simp [previousSlotLea, previousSlotReady, step, Cpu.stopped, live, Op.lockIllegal,
    Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Scale.toVal, Regs.get, Value.writeView, Value.trunc_q, offset]

set_option maxRecDepth 32768 in
theorem refresh_previous_slot {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 503#64) (live : s.ms = none) :
    ∃ t trace, Prefix base s t 2 trace ∧ t.rip = base + 512#64 ∧ t.ms = none ∧
      t.regs = s.regs.set .r11 (s.regs.r14 - 1) ∧
      t.mem = s.mem.writeSize .w (slotAddress s .rax) (Value.trunc .w (s.regs.r14 - 1)) ∧
      DataTrace (fun _ => False) (ContainsByte (slotAddress s .rax) 2) trace := by
  let lea : Site := ⟨503, [0x4d, 0x8d, 0x5e, 0xff], previousSlotLea⟩
  let write : Site := ⟨507, [0x66, 0x44, 0x89, 0x1c, 0x46], writeSlotInstr .rax .r11 5⟩
  let a := previousSlotReady s
  let t := afterWriteSlot a .rax .r11 5
  have i0 : siteAt lea.offset = some lea := by decide +kernel
  have i1 : siteAt write.offset = some write := by decide +kernel
  have aPC : a.rip = base + 507#64 := by change s.rip + 4#64 = _; rw [pc, BitVec.add_assoc]; rfl
  have tPC : t.rip = base + 512#64 := by change a.rip + 5#64 = _; rw [aPC, BitVec.add_assoc]; rfl
  have compute : step lea.instruction s = a := previousSlotLea_eval s live
  have aLive : a.ms = none := by change s.ms = none; exact live
  have tLive : t.ms = none := by change a.ms = none; exact aLive
  have aImage : ImageLoaded base a.mem := by change ImageLoaded base s.mem; exact image
  have leaFits : lea.offset < 2 ^ 64 := by change 503 < 2 ^ 64; decide
  have storeFits : write.offset < 2 ^ 64 := by change 507 < 2 ^ 64; decide
  have atLea : fetch base s = some lea := fetched_at (site := lea) i0 image pc leaFits
  have atStore : fetch base a = some write := fetched_at (site := write) i1 aImage aPC storeFits
  have p0 : Retirement base lea s a := ⟨atLea, compute, live, aLive⟩
  have stored : step write.instruction a = t := writeSlot_eval a .rax .r11 5 aLive
  have p1 : Retirement base write a t := ⟨atStore, stored, aLive, tLive⟩
  have leaNe : lea.instruction.op ≠ .ret := fun h => Op.noConfusion h
  have storeNe : write.instruction.op ≠ .ret := fun h => Op.noConfusion h
  have path := (Prefix.one p0 leaNe).append (Prefix.one p1 storeNe)
  exact ⟨t, _, path, tPC, tLive, rfl, rfl,
    (DataTrace.observation (DataTrace.empty _ _)).append
      (writeSlot_observed (site := write) (s := a) (t := t) (index := .rax) (source := .r11) (n := 5) rfl)⟩

def refreshPredecessor (s : Cpu) : Val :=
  Value.writeView .d s.regs.rdi (Value.zext .w (s.mem.readSize .w (slotAddress s .rax)))

theorem refreshPredecessor_value (s : Cpu) :
    refreshPredecessor s = tableRead s.mem s.regs.rsi s.regs.rax.toNat := by
  rw [refreshPredecessor, addressed_entry]
  change Value.trunc .d (Value.trunc .w (tableRead s.mem s.regs.rsi s.regs.rax.toNat)) = _
  have fits : (tableRead s.mem s.regs.rsi s.regs.rax.toNat).toNat < 2 ^ Size.w.bits :=
    readN_fits s.mem (tableEntry s.regs.rsi s.regs.rax.toNat) 2
  apply BitVec.eq_of_toNat_eq
  rw [truncateNat, truncateNat, Nat.mod_eq_of_lt fits]
  exact Nat.mod_eq_of_lt (by change _ < 2 ^ 16 at fits; change _ < 2 ^ 32; omega)

theorem refresh_current_slot {s : Cpu} {base : Val} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 526#64) (live : s.ms = none) :
    ∃ t trace, Prefix base s t 2 trace ∧ t.rip = base + 535#64 ∧ t.ms = none ∧
      t.regs = s.regs.set .rdi (refreshPredecessor s) ∧
      t.mem = s.mem.writeSize .w (slotAddress s .rax) (Value.trunc .w s.regs.r14) ∧
      DataTrace (ContainsByte (slotAddress s .rax) 2) (ContainsByte (slotAddress s .rax) 2) trace := by
  let read : Site := ⟨526, [0x0f, 0xb7, 0x3c, 0x46], readSlotInstr .rax 4⟩
  let write : Site := ⟨530, [0x66, 0x44, 0x89, 0x34, 0x46], writeSlotInstr .rax .r14 5⟩
  let a := afterReadSlot s .rax 4
  let t := afterWriteSlot a .rax .r14 5
  have i0 : siteAt read.offset = some read := by decide +kernel
  have i1 : siteAt write.offset = some write := by decide +kernel
  have aPC : a.rip = base + 530#64 := by change s.rip + 4#64 = _; rw [pc, BitVec.add_assoc]; rfl
  have tPC : t.rip = base + 535#64 := by change a.rip + 5#64 = _; rw [aPC, BitVec.add_assoc]; rfl
  have p0 := prefix_endpoint (s := s) (m := a) (site := read) i0 image pc (by decide)
    live live (readSlot_eval s .rax 4 live) (fun bad => Op.noConfusion bad)
  have p1 := prefix_endpoint (s := a) (m := t) (site := write) i1 image aPC (by decide)
    live live (writeSlot_eval a .rax .r14 5 live) (fun bad => Op.noConfusion bad)
  refine ⟨t, _, p0.append p1, tPC, live, rfl, rfl, ?_⟩
  have loaded := readSlot_observed (site := read) (s := s) (t := a) (index := .rax) (n := 4) rfl
  have stored := writeSlot_observed (site := write) (s := a) (t := t) (index := .rax) (source := .r14) (n := 5) rfl
  exact (loaded.weaken (fun _ inside => inside) (fun _ bad => bad.elim)).append
    (stored.weaken (fun _ bad => bad.elim) (fun _ inside => inside))

end Snappy.CompressBlock.X86_64
