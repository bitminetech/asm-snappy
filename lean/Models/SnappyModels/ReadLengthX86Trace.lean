import SnappyModels.ReadLengthX86

namespace Snappy.ReadLength.X86_64
open X86

inductive AccessKind where
  | fetch | read | write
  deriving DecidableEq, Repr

structure Access where
  kind : AccessKind
  address : Val
  width : Nat
  deriving DecidableEq, Repr

def instrAccesses (instr : Instr) (width : Nat) (s : Cpu) : List Access :=
  let next := s.rip + BitVec.ofNat 64 instr.len
  ⟨.fetch, s.rip, width⟩ ::
    match instr.op with
    | .mov width (.mem a) _ => [⟨.write, a.addr s next, width.bytes⟩]
    | .mov width _ (.mem a) => [⟨.read, a.addr s next, width.bytes⟩]
    | .movx _ _ width _ (.mem a) => [⟨.read, a.addr s next, width.bytes⟩]
    | .ret => [⟨.read, s.regs.rsp, 8⟩]
    | _ => []

def Site.accesses (site : Site) (s : Cpu) : List Access :=
  instrAccesses site.instruction site.bytes.length s

/-- System V nonvolatiles and the modeled environment left intact by this
leaf. The public descriptor and output address registers are also intact. -/
def frameView (s : Cpu) :=
  (s.regs.rbx, s.regs.rbp, s.regs.r12, s.regs.r13, s.regs.r14, s.regs.r15,
    s.regs.rdi, s.regs.rsi, s.flags.df, s.xmm, s.mmx, s.mxcsr, s.fsBase, s.gsBase)

/-- Actual machine-byte retirement, carrying the exact resolved accesses. -/
structure Retirement (base : Val) (event : List Access) (s t : Cpu) : Prop where
  executed : ∃ site, fetch base s = some site ∧ X86.step site.instruction s = t ∧
     event = site.accesses s ∧ s.ms = none ∧ t.ms = none

inductive Path (base : Val) : List (List Access) → Cpu → Cpu → Prop where
  | refl (s : Cpu) : Path base [] s s
  | step {event : List Access} {trace : List (List Access)} {s t u : Cpu} :
      Retirement base event s t → Path base trace t u → Path base (event :: trace) s u

theorem joinPath {base : Val} {a b : List (List Access)} {s t u : Cpu}
    (head : Path base a s t) (tail : Path base b t u) : Path base (a ++ b) s u := by
  induction head with
  | refl => exact tail
  | step retired _ ih => exact .step retired (ih tail)

theorem retire_at {site : Site} {base : Val} {s : Cpu}
    (located : siteAt site.offset = some site) (image : ImageLoaded base s.mem)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) (within : site.offset < 2 ^ 64)
    (running : s.ms = none) (retired : (X86.step site.instruction s).ms = none) :
    Retirement base (site.accesses s) s (X86.step site.instruction s) :=
  ⟨site, fetched_at located image pc within, rfl, rfl, running, retired⟩

end Snappy.ReadLength.X86_64
