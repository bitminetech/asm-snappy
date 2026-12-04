import SnappyProofs.Compress.ARM64Image

namespace Snappy.Compress.ARM64

open Arm64

inductive AccessKind where
  | fetch
  | read
  | write
  deriving DecidableEq, Repr

structure Access where
  kind : AccessKind
  base : Addr
  bytes : Nat
  deriving DecidableEq, Repr

def instructionAccess (state : State) (instruction : Instr) : List Access :=
  ⟨.fetch, state.pc, 4⟩ :: match instruction with
  | .ldr _ size _ _ address => [⟨.read, (evalAddrMode state address).1, size.bytes⟩]
  | .str size _ address => [⟨.write, (evalAddrMode state address).1, size.bytes⟩]
  | .ldp width signed _ _ address =>
    let width := if signed || width == .W32 then 4 else 8
    let base := (evalAddrMode state address).1
    [⟨.read, base, width⟩, ⟨.read, base + BitVec.ofNat 64 width, width⟩]
  | .stp width _ _ address =>
    let width := if width == .W32 then 4 else 8
    let base := (evalAddrMode state address).1
    [⟨.write, base, width⟩, ⟨.write, base + BitVec.ofNat 64 width, width⟩]
  | _ => []

theorem transport_step {leftBase rightBase : Addr} {fromWords toWords : List (BitVec 32)}
    {s t : State} (step : Step (.ofWords leftBase fromWords [] noSyscalls) s t) :
    Step (.ofWords rightBase toWords [] noSyscalls) s t := by
  cases step with
  | exec running loaded => exact .exec running loaded
  | halt_unmapped running unmapped nohook => exact .halt_unmapped running unmapped nohook
  | extern _ hook _ _ => cases hook
  | extern_fault _ hook _ => cases hook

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

end Snappy.Compress.ARM64
