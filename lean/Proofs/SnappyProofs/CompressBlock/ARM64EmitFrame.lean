import SnappyProofs.CompressBlock.ARM64ABI

namespace Snappy.CompressBlock.ARM64

open Arm64

/-- Only these working GPRs can change during literal or copy emission. -/
def emitClobber (i : BitVec 5) : Bool := i == 0 || i == 5 || i == 16 || i == 17

abbrev EmitFrame := PreservesRegisters emitClobber

theorem EmitFrame.saved {s t : State} (preserved : EmitFrame s t)
    (i : BitVec 5) (noChange : emitClobber i = false) :
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  simp [State.readReg64, RegFile.read, preserved.registers i noChange]

abbrev EmitStep (base : Addr) (s t : State) := FetchedStep base s t ∧ EmitFrame s t

theorem emitAt {base : Addr} {s : State} {index : Fin Image.arm64Words.length} {inst : Instr}
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * index.val))
    (decoded : decode Image.arm64Words[index] = some inst)
    (preserves : permittedFor emitClobber inst = true := by decide +kernel) :
    EmitStep base s ((program base).evalInst inst s) :=
  ⟨fetchedAt loaded running pc decoded, permitted_abi base s inst preserves⟩

/-- A linked path whose instructions preserve the live search
registers while writing bytes to the output cursor. -/
inductive EmitSteps (base : Addr) : State → State → Prop where
  | refl (s : State) : EmitSteps base s s
  | step {s m t : State} (first : EmitStep base s m) (rest : EmitSteps base m t) :
      EmitSteps base s t

theorem EmitSteps.append {base : Addr} {a b c : State} :
    EmitSteps base a b → EmitSteps base b c → EmitSteps base a c
  | .refl _, tail => tail
  | .step first rest, tail => .step first (rest.append tail)

theorem EmitSteps.fetched {base : Addr} {s t : State} (steps : EmitSteps base s t) :
    FetchedSteps base s t := by
  induction steps with
  | refl => exact .refl _
  | step first _ rest => exact .step first.1 rest

theorem EmitSteps.frame {base : Addr} {s t : State} (steps : EmitSteps base s t) :
    EmitFrame s t := by
  induction steps with
  | refl => exact PreservesRegisters.refl _ _
  | step first _ rest => exact first.2.trans rest

abbrev CountedEmitSteps (base : Addr) := CountedPath (EmitStep base)
abbrev EmitWithin (base : Addr) := PathWithin (EmitStep base)

theorem CountedEmitSteps.emit {base : Addr} {s t : State} {n : Nat}
    (steps : CountedEmitSteps base s t n) : EmitSteps base s t := by
  induction steps with
  | refl => exact .refl _
  | step first _ rest => exact .step first rest

theorem CountedEmitSteps.counted {base : Addr} {s t : State} {n : Nat}
    (steps : CountedEmitSteps base s t n) : CountedSteps base s t n :=
  steps.map (fun first => first.1)

theorem EmitWithin.emit {base : Addr} {s t : State} {limit : Nat}
    (steps : EmitWithin base s t limit) : EmitSteps base s t := by
  obtain ⟨n, run, _⟩ := steps
  exact CountedEmitSteps.emit run

theorem EmitWithin.counted {base : Addr} {s t : State} {n : Nat}
    (steps : EmitWithin base s t n) : Within base s t n :=
  steps.map (fun first => first.1)

end Snappy.CompressBlock.ARM64
