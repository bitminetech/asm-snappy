import SnappyProofs.Crc32c.ARM64Trace

namespace Snappy.Crc32c.ARM64

open Arm64

def scratch (index : BitVec 5) : Prop :=
  index = 0 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 ∨ index = 6

instance (index : BitVec 5) : Decidable (scratch index) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _))

/-- The caller's preserved register, stack, vector and platform state. -/
def callerView (s : State) : State :=
  { s with
    regs := ⟨fun i => if scratch i then 0 else s.regs.read i⟩
    pc := 0
    pstate := .zero
    status := .Running
    mem := .empty }

@[simp] theorem callerView_advancePC (s : State) : callerView s.advancePC = callerView s := rfl

@[simp] theorem callerView_setPC (s : State) (pc : Addr) :
    callerView (s.setPC pc) = callerView s := rfl

@[simp] theorem callerView_setPState (s : State) (flags : PState) :
    callerView (s.setPState flags) = callerView s := rfl

@[simp] theorem callerView_setMem (s : State) (m : Memory) :
    callerView (s.setMem m) = callerView s := rfl

theorem callerView_gpr (s : State) (index : BitVec 5) (value : Addr) (allowed : scratch index) :
    callerView (s.writeReg64 (.gpr index) value) = callerView s := by
  unfold callerView
  congr 1
  apply RegFile.ext
  funext i
  by_cases inside : scratch i
  · simp only [inside, ite_true]
  · have different : i ≠ index := by
      intro same
      exact inside (same.symm ▸ allowed)
    have valid : index ≠ 31#5 := by
      intro same
      subst index
      exact (by decide : ¬scratch 31#5) allowed
    simp [inside, valid, different, State.writeReg64, RegFile.read, RegFile.write]

@[simp] theorem callerView_write0 (s : State) (value : Addr) :
    callerView (s.writeReg64 .x0 value) = callerView s :=
  callerView_gpr s 0 value (by decide)

@[simp] theorem callerView_write2 (s : State) (value : Addr) :
    callerView (s.writeReg64 .x2 value) = callerView s :=
  callerView_gpr s 2 value (by decide)

@[simp] theorem callerView_write3 (s : State) (value : Addr) :
    callerView (s.writeReg64 .x3 value) = callerView s :=
  callerView_gpr s 3 value (by decide)

@[simp] theorem callerView_write4 (s : State) (value : Addr) :
    callerView (s.writeReg64 .x4 value) = callerView s :=
  callerView_gpr s 4 value (by decide)

@[simp] theorem callerView_write5 (s : State) (value : Addr) :
    callerView (s.writeReg64 .x5 value) = callerView s :=
  callerView_gpr s 5 value (by decide)

@[simp] theorem callerView_write6 (s : State) (value : Addr) :
    callerView (s.writeReg64 .x6 value) = callerView s :=
  callerView_gpr s 6 value (by decide)

end Snappy.Crc32c.ARM64
