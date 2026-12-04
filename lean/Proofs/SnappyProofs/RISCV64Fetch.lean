import SnappyProofs.RISCV64Memory
import LeanRV64D.Fetch
import LeanRV64D.DecodeExt

/-! Actual Sail instruction fetch and scalar retirement over the granted RAM
granules. The fetch-granule correspondence is adapted from asm-crypto. -/

noncomputable section

namespace SnappyProofs.RISCV64Scalar

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail

set_option linter.unusedSimpArgs false

theorem fetchBytes_RAM (m : Memory) (s : RegisterMachine) (start a : Addr) (n : Nat)
    (positive : 0 < n) (bare : BareMachine s)
    (ram : PhysicalRAM s a n (.InstructionFetch ()))
    (ordinary : (within_mmio_readable (.Physaddr a) n).run s = .ok false s)
    (agree : RAMAgrees m s) (executable : m.canExec a n = true) :
    (fetch_bytes start a n).run s = .ok (.FetchBytes_Success (readValue m a n)) s := by
  have addr := translateAddr_bare s a (.InstructionFetch ()) (Or.inr (Or.inr rfl)) bare
  have read := mem_read_RAM m s a n (.InstructionFetch ()) positive bare ram ordinary agree
    (mapped_of_exec m a n executable)
  simp only [EStateM.run] at addr read
  simp [fetch_bytes, ext_fetch_check_pc, SailME.run, PreSailME.run, ExceptT.run,
    ExceptT.mk, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, addr, read]

/-- Sail reads one aligned word under Ziccif. At a halfword boundary, it reads
a second halfword precisely when the first one encodes a 32-bit instruction. -/
def instructionBits (m : Memory) (pc : Addr) : FetchResult :=
  if isRVC (m.read16 pc) then .F_RVC (m.read16 pc) else .F_Base (m.read32 pc)

private theorem ziccif (s : RegisterMachine) :
    (currentlyEnabled .Ext_Ziccif).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

theorem fetch_of_granules (s : RegisterMachine) (m : Memory) (pc : Addr)
    (regPC : s.regs.get? .PC = some pc)
    (halfAligned : Sail.BitVec.access pc 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (word : is_aligned_vaddr (.Virtaddr pc) 4 = true →
      (fetch_bytes pc pc 4).run s = .ok (.FetchBytes_Success (m.read32 pc)) s)
    (low : is_aligned_vaddr (.Virtaddr pc) 4 = false →
      (fetch_bytes pc pc 2).run s = .ok (.FetchBytes_Success (m.read16 pc)) s)
    (high : is_aligned_vaddr (.Virtaddr pc) 4 = false → isRVC (m.read16 pc) = false →
      (fetch_bytes pc (pc + 2#64) 2).run s =
        .ok (.FetchBytes_Success (m.read16 (pc + 2#64))) s) :
    (fetch ()).run s = .ok (instructionBits m pc) s := by
  have readPC := run_readRegister s .PC pc regPC
  have wordFetch := ziccif s
  have upper : Sail.BitVec.addInt pc 2 = pc + 2#64 := rfl
  have group (a b c d : BitVec 8) :
      (a.append b).append (c.append d) = ((a.append b).append c).append d :=
    BitVec.append_assoc'
  have joined : BitVec.append (m.read16 (pc + 2#64)) (m.read16 pc) = m.read32 pc := by
    simp only [Arm64.Memory.read32, Arm64.Memory.read16, BitVec.add_zero, BitVec.add_assoc]
    apply group
  have first : Sail.BitVec.extractLsb (m.read32 pc) 15 0 = m.read16 pc := by
    rw [← joined]
    exact BitVec.extractLsb'_append_eq_right
  cases aligned : is_aligned_vaddr (.Virtaddr pc) 4 with
  | true =>
    specialize word aligned
    simp only [EStateM.run] at readPC compressed wordFetch word
    cases short : isRVC (m.read16 pc) <;> simp [fetch, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, get_config_rvfi, ext_fetch_check_pc, readPC, halfAligned,
      compressed, wordFetch, aligned, word, first, short, instructionBits, Functions.not]
  | false =>
    specialize low aligned
    cases short : isRVC (m.read16 pc) with
    | false => specialize high aligned short
               simp only [EStateM.run] at readPC compressed wordFetch low high
               simp [fetch, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
                 ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
                 MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
                 pure, EStateM.pure, get_config_rvfi, ext_fetch_check_pc, readPC, halfAligned,
                 compressed, wordFetch, aligned, low, upper, high, short,
                 instructionBits, Functions.not]
               exact joined
    | true => simp only [EStateM.run] at readPC compressed wordFetch low
              simp [fetch, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
                ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
                MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
                pure, EStateM.pure, get_config_rvfi, ext_fetch_check_pc, readPC, halfAligned,
                compressed, wordFetch, aligned, low, short, instructionBits, Functions.not]

/-- The executable mapping and protection metadata for one physical fetch.
On a four-byte-aligned PC the granule is four bytes even for a compressed opcode. -/
structure FetchGrant (m : Memory) (s : RegisterMachine) (a : Addr) (n : Nat) : Prop where
  physical : PhysicalRAM s a n (.InstructionFetch ())
  ordinary : (within_mmio_readable (.Physaddr a) n).run s = .ok false s
  executable : m.canExec a n = true

structure FetchGrants (m : Memory) (s : RegisterMachine) (pc : Addr) : Prop where
  aligned : is_aligned_vaddr (.Virtaddr pc) 4 = true → FetchGrant m s pc 4
  lower : is_aligned_vaddr (.Virtaddr pc) 4 = false → FetchGrant m s pc 2
  upper : is_aligned_vaddr (.Virtaddr pc) 4 = false → isRVC (m.read16 pc) = false →
    FetchGrant m s (pc + 2#64) 2

theorem fetch_RAM (s : RegisterMachine) (m : Memory) (pc : Addr)
    (regPC : s.regs.get? .PC = some pc) (halfAligned : Sail.BitVec.access pc 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (bare : BareMachine s) (agree : RAMAgrees m s) (grants : FetchGrants m s pc) :
    (fetch ()).run s = .ok (instructionBits m pc) s := by
  apply fetch_of_granules s m pc regPC halfAligned compressed
  · intro aligned
    have g := grants.aligned aligned
    simpa only [readValue_four, Nat.reduceMul, BitVec.setWidth_eq] using fetchBytes_RAM m s pc pc 4 (by decide) bare
      g.physical g.ordinary agree g.executable
  · intro unaligned
    have g := grants.lower unaligned
    simpa only [readValue_two, Nat.reduceMul, BitVec.setWidth_eq] using fetchBytes_RAM m s pc pc 2 (by decide) bare
      g.physical g.ordinary agree g.executable
  · intro unaligned long
    have g := grants.upper unaligned long
    simpa only [readValue_two, Nat.reduceMul, BitVec.setWidth_eq] using fetchBytes_RAM m s pc (pc + 2#64) 2 (by decide) bare
      g.physical g.ordinary agree g.executable

private def observeRetirement (width : Nat) (i : instruction) : SailM (Option instruction) :=
  retireScalar width i >>= fun retired => pure (if retired then some i else none)

private def retireFetchedCase : FetchResult → SailM (Option instruction)
  | .F_RVC bits =>
    currentlyEnabled .Ext_Zca >>= fun enabled =>
      if enabled then ext_decode_compressed bits >>= observeRetirement 2 else pure none
  | .F_Base bits => ext_decode bits >>= observeRetirement 4
  | _ => pure none

/-- One scalar retirement using Sail's actual fetch, decoder, and original
instruction handlers. The opt-in profile excludes interrupts and external hooks. -/
def retireFetched : SailM (Option instruction) :=
  fetch () >>= retireFetchedCase

theorem retireFetched_compressed (m m' : RegisterMachine) (encoding : BitVec 16) (i : instruction)
    (fetches : (fetch ()).run m = .ok (.F_RVC encoding) m)
    (enabled : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (decodes : (ext_decode_compressed encoding).run m = .ok i m)
    (retires : (retireScalar 2 i).run m = .ok true m') :
    retireFetched.run m = .ok (some i) m' := by
  rw [retireFetched, run_bind_ok _ _ _ _ _ fetches]
  change ((currentlyEnabled .Ext_Zca) >>= fun enabled =>
    if enabled then ext_decode_compressed encoding >>= observeRetirement 2 else pure none).run m = _
  rw [run_bind_ok _ _ _ _ _ enabled]
  change ((ext_decode_compressed encoding) >>= observeRetirement 2).run m = _
  rw [run_bind_ok _ _ _ _ _ decodes, observeRetirement, run_bind_ok _ _ _ _ _ retires]
  try rfl

theorem retireFetched_base (m m' : RegisterMachine) (encoding : BitVec 32) (i : instruction)
    (fetches : (fetch ()).run m = .ok (.F_Base encoding) m)
    (decodes : (ext_decode encoding).run m = .ok i m)
    (retires : (retireScalar 4 i).run m = .ok true m') :
    retireFetched.run m = .ok (some i) m' := by
  rw [retireFetched, run_bind_ok _ _ _ _ _ fetches]
  change ((ext_decode encoding) >>= observeRetirement 4).run m = _
  rw [run_bind_ok _ _ _ _ _ decodes, observeRetirement, run_bind_ok _ _ _ _ _ retires]
  try rfl

end SnappyProofs.RISCV64Scalar
