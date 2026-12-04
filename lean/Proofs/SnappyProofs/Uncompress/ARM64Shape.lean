import SnappyProofs.Uncompress.ARM64WrapperAccess

namespace Snappy.Uncompress.ARM64

open Arm64
open Snappy.GetUncompressedLength.ARM64 (stackBase)

structure WrapperAddresses where
  stack : Addr
  frame : Addr
  input : Addr
  output : Addr

def WrapperAddresses.register (view : WrapperAddresses) (site : Nat) (reg : Reg) : Addr :=
  if reg = .sp then (if site = 0 then view.stack else view.frame)
  else if reg = .x0 then view.input else view.output

def nominalEvent (base : Addr) (addresses : WrapperAddresses) (site : Nat) : List Access :=
  ⟨.fetch, base + BitVec.ofNat 64 (4 * site), 4⟩ ::
  (memoryOperands site).map fun op =>
    ⟨op.kind, addresses.register site op.register + op.offset, op.width⟩

def nominalTrace (base : Addr) (addresses : WrapperAddresses) (sites : List Nat) : List Access :=
  sites.flatMap (nominalEvent base addresses)

theorem eventMatches {base : Addr} {site : Fin Image.arm64Words.length} {s : State} {inst : Instr}
    (code : decoded site = some inst) (pc : s.pc = base + BitVec.ofNat 64 (4 * site.val))
    (view : WrapperAddresses)
    (same : ∀ op ∈ memoryOperands site.val, s.readReg64 op.register = view.register site.val op.register) :
    instructionAccess s inst = nominalEvent base view site.val := by
  rw [wrapper_access code]
  unfold wrapperEvent nominalEvent
  rw [pc]
  congr 1
  apply List.map_congr_left
  intro op member
  unfold Operand.access
  rw [same op member]

/-- A canonical wrapper segment supplies its distinct static sites alongside
the actual retired path and its data-address projection. -/
def Shaped (base : Addr) (view : WrapperAddresses) (sites : List Nat)
    (s t : State) : Prop := WrapperSteps base sites.length (nominalTrace base view sites) s t

theorem Shaped.one {base : Addr} {view : WrapperAddresses} {s t : State} {inst : Instr}
    (site : Fin Image.arm64Words.length)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * site.val)) (code : decoded site = some inst)
    (image : Loaded base s.mem) (running : s.status = .Running)
    (effect : (program base).evalInst inst s = t)
    (same : ∀ op ∈ memoryOperands site.val, s.readReg64 op.register = view.register site.val op.register) :
    Shaped base view [site.val] s t := by
  have row := WrapperSteps.oneAs site pc code image running effect
  rw [eventMatches code pc view same] at row
  simpa only [Shaped, nominalTrace, List.length_cons, List.length_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil] using row

theorem Shaped.append {base : Addr} {view : WrapperAddresses} {head tail : List Nat} {s t u : State}
    (left : Shaped base view head s t) (right : Shaped base view tail t u) :
    Shaped base view (head ++ tail) s u := by
  unfold Shaped nominalTrace at left right ⊢
  rw [List.length_append, List.flatMap_append]
  exact left.append right

end Snappy.Uncompress.ARM64
