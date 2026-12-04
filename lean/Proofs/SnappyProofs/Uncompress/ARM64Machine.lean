import SnappyProofs.Uncompress.ARM64Image
import SnappyProofs.GetUncompressedLength.ARM64
import SnappyProofs.UncompressBlock.ARM64Complete
import SnappyProofs.ReadLength.ARM64Contract

namespace Snappy.Uncompress.ARM64

open Arm64

/-- Code bytes are fetched from the active state's memory. The linker metadata
in these hook-free programs does not change execution of local calls. -/
theorem transport_step {leftBase rightBase : Addr} {fromWords toWords : List (BitVec 32)}
    {s t : State} (step : Step (.ofWords leftBase fromWords [] noSyscalls) s t) :
    Step (.ofWords rightBase toWords [] noSyscalls) s t := by
  cases step with
  | exec running loaded => exact .exec running loaded
  | halt_unmapped running unmapped nohook => exact .halt_unmapped running unmapped nohook
  | extern _ hook _ _ => cases hook
  | extern_fault _ hook _ => cases hook

theorem transport_steps {leftBase rightBase : Addr} {fromWords toWords : List (BitVec 32)}
    {s t : State} (steps : Steps (.ofWords leftBase fromWords [] noSyscalls) s t) :
    Steps (.ofWords rightBase toWords [] noSyscalls) s t := by
  induction steps with
  | refl state => exact .refl state
  | step first _ tail => exact .step (transport_step first) tail

abbrev Access := Snappy.UncompressBlock.ARM64.Access
abbrev AccessKind := Snappy.UncompressBlock.ARM64.AccessKind

def instructionAccess (state : State) (instruction : Instr) : List Access :=
  match instruction with
  | .stp width _ _ mode =>
    let n := if width == .W32 then 4 else 8
    let base := (evalAddrMode state mode).1
    [⟨.fetch, state.pc, 4⟩, ⟨.write, base, n⟩, ⟨.write, base + BitVec.ofNat 64 n, n⟩]
  | _ => Snappy.UncompressBlock.ARM64.instructionAccess state instruction

/-- A wrapper segment is a contiguous sequence of actual executable reads and
retired instructions from the recorded wrapper image. -/
inductive WrapperSteps (base : Addr) : Nat → List Access → State → State → Prop where
  | rest (s : State) : WrapperSteps base 0 [] s s
  | take {s t : State} {n : Nat} {events : List Access} {instruction : Instr}
      (site : Fin Image.arm64Words.length)
      (pc : s.pc = base + BitVec.ofNat 64 (4 * site.val))
      (decodedHere : decoded site = some instruction)
      (image : Loaded base s.mem)
      (running : s.status = .Running)
      (tail : WrapperSteps base n events ((program base).evalInst instruction s) t) :
      WrapperSteps base (n + 1) (instructionAccess s instruction ++ events) s t

theorem WrapperSteps.takeAs {base : Addr} {s v t : State} {n : Nat} {events : List Access}
    {instruction : Instr} (site : Fin Image.arm64Words.length)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * site.val)) (decode : decoded site = some instruction)
    (image : Loaded base s.mem) (running : s.status = .Running)
    (effect : (program base).evalInst instruction s = v) (tail : WrapperSteps base n events v t) :
    WrapperSteps base (n + 1) (instructionAccess s instruction ++ events) s t :=
  .take site pc decode image running (effect.symm ▸ tail)

theorem WrapperSteps.oneAs {base : Addr} {s t : State} {instruction : Instr}
    (site : Fin Image.arm64Words.length)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * site.val)) (decode : decoded site = some instruction)
    (image : Loaded base s.mem) (running : s.status = .Running)
    (effect : (program base).evalInst instruction s = t) :
    WrapperSteps base 1 (instructionAccess s instruction) s t := by
  simpa only [List.append_nil] using takeAs site pc decode image running effect (.rest t)

theorem WrapperSteps.actual {base : Addr} {n : Nat} {events : List Access} {s t : State}
    (steps : WrapperSteps base n events s t) : Steps (program base) s t := by
  induction steps with
  | rest state => exact .refl state
  | take site pc decodedHere image running _ tail =>
    exact .step (stepAt image running site pc decodedHere) tail

theorem WrapperSteps.append {base : Addr} {n m : Nat} {a b : List Access} {s t u : State}
    (first : WrapperSteps base n a s t) (second : WrapperSteps base m b t u) :
    WrapperSteps base (n + m) (a ++ b) s u := by
  induction first with
  | rest state => simpa only [Nat.zero_add, List.nil_append] using second
  | take site pc decodedHere image running _ ih =>
    simpa only [Nat.succ_add, List.append_assoc] using
      WrapperSteps.take site pc decodedHere image running (ih second)

end Snappy.Uncompress.ARM64
