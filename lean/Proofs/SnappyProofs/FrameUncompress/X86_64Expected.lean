import SnappyProofs.FrameUncompress.X86_64Entry
import SnappyProofs.UncompressBlock.X86_64Expected
import SnappyReference.Frame

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access Region)
open Snappy.UncompressBlock.X86_64 (ByteView)

def ReferenceAt (start : Invocation) (cpu : Cpu) : Prop :=
  let p := start.place
  cpu.mem.readSize .q p.output = start.cpu.mem.readSize .q p.output ∧
  match SnappyReference.frameUncompress p.bytes p.length p.capacity with
  | .ok (bytes, consumed) => cpu.regs.rax = 0#64 ∧ bytes.size = p.length ∧
      cpu.mem.readSize .q p.consumed = BitVec.ofNat 64 consumed ∧
      cpu.mem.readSize .q (p.output + 8#64) = 24#64 ∧
      cpu.mem.readSize .q (p.output + 16#64) = BitVec.ofNat 64 p.length ∧
      ByteView cpu.mem (p.output + 24#64) bytes
  | .error reason => cpu.regs.rax = BitVec.ofNat 64 reason.status

def AccessByte (operation : Access) (a : Val) : Prop :=
  ∃ offset < operation.width, a = operation.address + BitVec.ofNat 64 offset

def Within (regions : List Region) (a : Val) : Prop := ∃ region ∈ regions, region.contains a 1

def Owned (p : Placement) (earlier : List (List Access)) (operation : Access) : Prop :=
  ∀ a, AccessByte operation a →
    match operation.kind with
    | .fetch => Within p.codeRegions a
    | .write => Within p.mutable a
    | .read => Within p.borrowed a ∨ (⟨p.output, 8⟩ : Region).contains a 1 ∨
        (p.scratch.contains a 1 ∨ p.outputBytes.contains a 1) ∧
          ∃ row ∈ earlier, ∃ written ∈ row, written.kind = .write ∧ AccessByte written a

def AllowedForeign (p : Placement) (operation : Access) : Prop :=
  ∀ a, AccessByte operation a → ¬Within p.mutable a ∧
    (operation.kind = .write → ¬Within (p.codeRegions ++ p.borrowed) a)

def Conflict (a b : Access) : Prop :=
  ∃ address, AccessByte a address ∧ AccessByte b address ∧ (a.kind = .write ∨ b.kind = .write)

def Footprint (start finish : Invocation) (trace : List (List Access)) : Prop :=
  (∀ earlier row later, trace = earlier ++ row :: later → ∀ operation ∈ row, Owned start.place earlier operation ∧
    ∀ foreignOperation, AllowedForeign start.place foreignOperation → ¬Conflict operation foreignOperation) ∧
  ∀ a, ¬Within start.place.mutable a → finish.cpu.mem.read a = start.cpu.mem.read a

structure ABI (start finish : Invocation) : Prop where
  stack : finish.cpu.regs.rsp = start.cpu.regs.rsp + 8#64
  rbx : finish.cpu.regs.rbx = start.cpu.regs.rbx
  rbp : finish.cpu.regs.rbp = start.cpu.regs.rbp
  r12 : finish.cpu.regs.r12 = start.cpu.regs.r12
  r13 : finish.cpu.regs.r13 = start.cpu.regs.r13
  r14 : finish.cpu.regs.r14 = start.cpu.regs.r14
  r15 : finish.cpu.regs.r15 = start.cpu.regs.r15
  direction : finish.cpu.flags.df = start.cpu.flags.df

structure Effects (start finish : Invocation) : Prop where
  authority : finish.grants = start.grants
  xmm : finish.cpu.xmm = start.cpu.xmm
  mmx : finish.cpu.mmx = start.cpu.mmx
  mxcsr : finish.cpu.mxcsr = start.cpu.mxcsr
  fsBase : finish.cpu.fsBase = start.cpu.fsBase
  gsBase : finish.cpu.gsBase = start.cpu.gsBase

/-- The framed input determines packet choices and the CRC table addresses. -/
structure PublicEq (left right : Invocation) : Prop where
  placement : left.place = right.place
  returnPC : returnAddress left = returnAddress right

def OutcomeEq (left right : Invocation) : Prop :=
  left.cpu.regs.rax = right.cpu.regs.rax ∧ left.cpu.rip = right.cpu.rip ∧
  (left.cpu.regs.rax = 0#64 →
    left.cpu.mem.readSize .q left.place.consumed = right.cpu.mem.readSize .q right.place.consumed ∧
    left.cpu.mem.readSize .q (left.place.output + 8#64) = right.cpu.mem.readSize .q (right.place.output + 8#64) ∧
    left.cpu.mem.readSize .q (left.place.output + 16#64) = right.cpu.mem.readSize .q (right.place.output + 16#64) ∧
    ∀ i < left.place.length, left.cpu.mem.read (left.place.output + 24#64 + BitVec.ofNat 64 i) =
      right.cpu.mem.read (right.place.output + 24#64 + BitVec.ofNat 64 i))

def expected : SnappyProofs.CoreContract Invocation (List (List Access)) where
  entry := Entry
  runs := Runs
  bound start := 72 + 780 * start.place.bytes.size + 19 * start.place.length
  reference start finish := ReferenceAt start finish.cpu
  footprint := Footprint
  abi := ABI
  effects := Effects
  publicEq := PublicEq
  protectedEq := PublicEq
  sameOutcome := OutcomeEq

end Snappy.FrameUncompress.X86_64
