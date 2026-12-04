import SnappyReference.Block
import SnappyProofs.ReadLength.PublicPreamble

namespace Snappy.ReadLength.RISCV64

abbrev Addr := BitVec 64

inductive AccessKind where
  | fetch | read | write
  deriving DecidableEq, Repr

structure Access where
  kind : AccessKind
  address : Addr
  size : Nat
  deriving DecidableEq, Repr

abbrev Event := List Access

/-- Sail's Ziccif fetch reads four bytes at a word boundary. At a halfword
boundary it fetches the second halfword only for a 32-bit opcode. -/
def instructionFetch (pc : Addr) (size : Nat) : Event :=
  if pc.toNat % 4 = 0 then [⟨.fetch, pc, 4⟩]
  else if size = 2 then [⟨.fetch, pc, 2⟩]
  else [⟨.fetch, pc, 2⟩, ⟨.fetch, pc + 2#64, 2⟩]

def site (base : Addr) (offset size : Nat) (data : List Access := []) : Event :=
  instructionFetch (base + BitVec.ofNat 64 offset) size ++ data

def sites (base : Addr) (offsets : List (Nat × Nat)) : List Event :=
  offsets.map fun (index, width) => site base index width

def prologue (base descriptor : Addr) : List Event := [
  site base 0 2 [⟨.read, descriptor, 8⟩],
  site base 2 2 [⟨.read, descriptor + 8#64, 8⟩],
  site base 4 2, site base 6 2, site base 8 2
]

def loopGroup (base source : Addr) (offset : Nat) (last : Bool) (byte : Option UInt8) : List Event :=
  site base 10 4 ::
  match byte with
  | none => []
  | some byte =>
    [site base 14 4, site base 18 4 [⟨.read, source + BitVec.ofNat 64 offset, 1⟩]] ++
    sites base [(22, 2), (24, 2), (26, 4)] ++
    (if last then sites base [(30, 2), (32, 4)] else []) ++
    if last = true ∧ 16 ≤ byte.toNat then [] else
      sites base [(36, 4), (40, 4), (44, 4), (48, 4), (52, 4)] ++
      if byte.toNat < 128 then [] else sites base [(56, 2), (58, 2)]

/-- Event addresses and instruction count depend only on the bytes in the
length preamble and the public placement of the input. -/
def loopSchedule (base source : Addr) : Nat → Nat → List UInt8 → List Event
  | 0, _, _ => []
  | fuel + 1, offset, [] => loopGroup base source offset (fuel == 0) none
  | fuel + 1, offset, byte :: rest =>
    loopGroup base source offset (fuel == 0) (some byte) ++
    if (fuel = 0 ∧ 16 ≤ byte.toNat) then [] else
      if byte.toNat < 128 then [] else loopSchedule base source fuel (offset + 1) rest

def epilogue (base output : Addr) (success : Bool) : List Event :=
  if success then [
    site base 60 2 [⟨.write, output, 8⟩],
    site base 62 4 [⟨.write, output + 8#64, 8⟩],
    site base 66 2, site base 68 2
  ] else [site base 70 2, site base 72 2]

def expectedTrace (base descriptor source output : Addr) (input : List UInt8) : List Event :=
  prologue base descriptor ++ loopSchedule base source 5 0 input ++
    epilogue base output (SnappyReference.readLength input).isSome

theorem loopSchedule_take (base source : Addr) (fuel offset : Nat) (bytes : List UInt8) :
    loopSchedule base source fuel offset (bytes.take fuel) =
      loopSchedule base source fuel offset bytes := by
  induction fuel generalizing offset bytes with
  | zero => rfl
  | succ fuel ih =>
    cases bytes with
    | nil => rfl
    | cons byte tail =>
      simp only [List.take_succ_cons, loopSchedule, ih]

theorem expectedTrace_public {base descriptor source output : Addr} {a b : List UInt8}
    (preamble : a.take 5 = b.take 5) :
    expectedTrace base descriptor source output a = expectedTrace base descriptor source output b := by
  have outcome : SnappyReference.readLength a = SnappyReference.readLength b := by
    rw [← Snappy.ReadLength.reference_take_five a, ← Snappy.ReadLength.reference_take_five b, preamble]
  unfold expectedTrace
  rw [outcome, ← loopSchedule_take _ _ 5 0 a, ← loopSchedule_take _ _ 5 0 b, preamble]

end Snappy.ReadLength.RISCV64
