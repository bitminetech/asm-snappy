import SnappyModels.ReadLengthARM64

namespace Snappy.ReadLength.ARM64

/-- A resolved memory access made by an instruction, in address and byte count. -/
structure Access where
  base : Addr
  bytes : Nat
  deriving DecidableEq, Repr

/-- The observation of one machine retirement. The instruction word comes
from the indexed bytes of the loaded function image. -/
structure Event where
  pc : Addr
  word : BitVec 32
  reads : List Access := []
  writes : List Access := []
  stack : Addr
  deriving DecidableEq, Repr

def site (base : Addr) (i : Nat) (stack : Addr) (reads writes : List Access := []) : Event :=
  ⟨base + BitVec.ofNat 64 (4 * i), Image.arm64Words[i]?.getD 0, reads, writes, stack⟩

def sites (base stack : Addr) (indices : List Nat) : List Event :=
  indices.map (fun i => site base i stack)

def pairAccess (address : Addr) : List Access :=
  [⟨address, 8⟩, ⟨address + 8#64, 8⟩]

def prologue (base stack descriptor : Addr) : List Event :=
  site base 0 stack (pairAccess descriptor) :: sites base stack [1, 2, 3]

def groupSchedule (base stack source : Addr) (offset shift : Nat) (byte : Option UInt8) : List Event :=
  sites base stack [4, 5] ++
    match byte with
    | none => []
    | some data =>
      [site base 6 stack [⟨source + BitVec.ofNat 64 offset, 1⟩]] ++
      (if shift = 28 then sites base stack [7, 8, 9, 10, 11] else sites base stack [7, 8, 9]) ++
      (if shift = 28 ∧ 16 ≤ data.toNat then []
       else sites base stack [12, 13, 14, 15, 16] ++
         if data.toNat < 128 then [] else sites base stack [17, 18])

def loopSchedule (base stack source : Addr) : Nat → Nat → List UInt8 → List Event
  | 0, _, _ => []
  | _ + 1, offset, [] => groupSchedule base stack source offset (7 * offset) none
  | fuel + 1, offset, byte :: rest =>
    groupSchedule base stack source offset (7 * offset) (some byte) ++
      if (offset = 4 ∧ 16 ≤ byte.toNat) ∨ byte.toNat < 128 then []
      else loopSchedule base stack source fuel (offset + 1) rest

def epilogue (base stack output : Addr) (ok : Bool) : List Event :=
  if ok then site base 19 stack [] (pairAccess output) :: sites base stack [20, 21]
  else sites base stack [22, 23]

end Snappy.ReadLength.ARM64
