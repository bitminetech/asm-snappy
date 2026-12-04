import SnappyProofs.FrameUncompress.ARM64Entry

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (Region)
open Snappy.UncompressBlock.ARM64 (Access AccessKind)

def CodePC (s : Invocation) (pc : Addr) : Prop :=
  ∃ code ∈ codeRegions s, code.contains ⟨pc, 1⟩

def crcPC (code pc : Addr) : Bool :=
  decide ((crcBase code).toNat ≤ pc.toNat ∧ pc.toNat < (crcBase code).toNat + 80)

def crcAccess (event : Snappy.Crc32c.ARM64.Event) : List Access :=
  ⟨.fetch, event.pc, 4⟩ ::
    (event.reads.map (fun a => ⟨.read, a.addr, a.size⟩) ++
      event.writes.map (fun a => ⟨.write, a.addr, a.size⟩))

def nativeAccess (s : State) (instruction : Instr) : List Access :=
  match instruction with
  | .stp width _ _ operand =>
    let n := if width == .W32 then 4 else 8
    let start := (evalAddrMode s operand).1
    [⟨.fetch, s.pc, 4⟩, ⟨.write, start, n⟩, ⟨.write, start + BitVec.ofNat 64 n, n⟩]
  | _ => Snappy.UncompressBlock.ARM64.instructionAccess s instruction

def observeAccess (code : Addr) (s : State) (instruction : Instr) : List Access :=
  if crcPC code s.pc then crcAccess (Snappy.Crc32c.ARM64.observed (crcBase code) s)
  else nativeAccess s instruction

/-- Retire through the four linked symbols using the active state's fetch
permissions and code bytes. Each step records its architectural access addresses. -/
inductive ActualPath (s : Invocation) : Nat → List Access → State → State → Prop where
  | stop (cpu : State) : ActualPath s 0 [] cpu cpu
  | step {before finish : State} {n : Nat} {events : List Access} {instruction : Instr}
      (site : CodePC s before.pc) (running : before.status = .Running)
      (fetch : (program s.code).fetchMem before.mem before.pc = some instruction)
      (tail : ActualPath s n events ((program s.code).evalInst instruction before) finish) :
      ActualPath s (n + 1) (observeAccess s.code before instruction ++ events) before finish

theorem ActualPath.append {s : Invocation} {n m : Nat} {xs ys : List Access}
    {first middle last : State} (head : ActualPath s n xs first middle)
    (tail : ActualPath s m ys middle last) :
    ActualPath s (n + m) (xs ++ ys) first last := by
  induction head with
  | stop _ => simpa only [Nat.zero_add, List.nil_append] using tail
  | step site running fetched _ ih =>
    simpa only [Nat.succ_add, List.append_assoc] using ActualPath.step site running fetched (ih tail)

theorem ActualPath.machine {s : Invocation} {n : Nat} {events : List Access}
    {first last : State} (path : ActualPath s n events first last) :
    Steps (program s.code) first last := by
  induction path with
  | stop _ => exact .refl _
  | step _ running fetched _ rest => exact .step (.exec running fetched) rest

theorem ActualPath.deterministic {s : Invocation} {first left right : State}
    {n m : Nat} {xs ys : List Access} (a : ActualPath s n xs first left)
    (b : ActualPath s m ys first right) (retA : ¬CodePC s left.pc) (retB : ¬CodePC s right.pc) :
    left = right ∧ n = m ∧ xs = ys := by
  induction a generalizing m ys right with
  | stop cpu =>
    cases b with
    | stop => exact ⟨rfl, rfl, rfl⟩
    | step site _ _ _ => exact False.elim (retA site)
  | @step cpu _ n xs instruction site running fetch tail ih =>
    cases b with
    | stop => exact False.elim (retB site)
    | step _ _ other remaining =>
      have same := Option.some.inj (fetch.symm.trans other)
      subst_vars
      obtain ⟨finish, count, trace⟩ := ih remaining retA retB
      exact ⟨finish, congrArg (· + 1) count, by rw [trace]⟩

def Runs (s finish : Invocation) (steps : Nat) (trace : List Access) : Prop :=
  finish = {s with cpu := finish.cpu} ∧ finish.cpu.status = .Running ∧
    finish.cpu.pc = s.cpu.readReg64 .lr ∧ ActualPath s steps trace s.cpu finish.cpu

theorem terminalOutside {s : Invocation} (entry : Entry s) :
    ¬CodePC s (s.cpu.readReg64 .lr) := by
  rintro ⟨region, member, pc⟩
  exact entry.outsideReturn region member pc

theorem Runs.deterministic {s a b : Invocation} {n m : Nat} {xs ys : List Access} (entry : Entry s)
    (left : Runs s a n xs) (right : Runs s b m ys) : a = b ∧ n = m ∧ xs = ys := by
  have outA : ¬CodePC s a.cpu.pc := by rw [left.2.2.1]; exact terminalOutside entry
  have outB : ¬CodePC s b.cpu.pc := by rw [right.2.2.1]; exact terminalOutside entry
  obtain ⟨cpu, count, trace⟩ := left.2.2.2.deterministic right.2.2.2 outA outB
  exact ⟨left.1.trans ((congrArg (fun state : State => {s with cpu := state}) cpu).trans right.1.symm),
    count, trace⟩

private def accessIsFetch (event : Access) : Bool := event.kind == .fetch

def fetchCount (trace : List Access) : Nat := trace.countP accessIsFetch

private theorem observationCount (base : Addr) (s : State) (op : Instr) : fetchCount (observeAccess base s op) = 1 := by
  unfold observeAccess
  split
  · have reads (events : List Snappy.Crc32c.ARM64.Access) :
        fetchCount (events.map fun a => (⟨.read, a.addr, a.size⟩ : Access)) = 0 := by
      induction events <;> simp [fetchCount, accessIsFetch, *]
    have writes (events : List Snappy.Crc32c.ARM64.Access) :
        fetchCount (events.map fun a => (⟨.write, a.addr, a.size⟩ : Access)) = 0 := by
      induction events <;> simp [fetchCount, accessIsFetch, *]
    unfold crcAccess
    simp only [fetchCount, List.countP_cons, List.countP_append, accessIsFetch]
    change fetchCount _ + fetchCount _ + 1 = 1
    rw [reads, writes]
  · cases op <;> rfl

theorem ActualPath.fetch_count {origin : Invocation} {first last : State} {steps : Nat} {trace : List Access}
    (path : ActualPath origin steps trace first last) : fetchCount trace = steps := by
  induction path with
  | stop => rfl
  | step _ _ _ _ ih =>
    simp only [fetchCount, List.countP_append] at ih ⊢
    rw [show List.countP accessIsFetch (observeAccess _ _ _) = 1 from observationCount _ _ _, ih, Nat.add_comm]

end Snappy.FrameUncompress.ARM64
