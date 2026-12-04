import SnappyProofs.Uncompress.X86_64ReaderTrace
import SnappyProofs.UncompressBlock.X86_64StepMemory

namespace Snappy.Uncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access CallState Site)
open Snappy.UncompressBlock.X86_64 (eraseMemory erase_mem_eq)

private def normalized (site : Site) : Snappy.UncompressBlock.X86_64.Site :=
  ⟨site.offset, site.bytes, site.instruction⟩

private def observation (access : Snappy.UncompressBlock.X86_64.Access) : Access :=
  ⟨match access.kind with
    | .fetch => .fetch
    | .read => .read
    | .write => .write, access.address, access.width⟩

private theorem access_agrees (site : Site) (cpu : Cpu) :
    ((normalized site).accesses cpu).map observation = site.accesses cpu := by
  obtain ⟨offset, bytes, ⟨op, width⟩⟩ := site
  cases op <;> try rfl
  case mov size dest src =>
    cases dest <;> cases src <;> rfl
  case movx kind dstWidth srcWidth dst src =>
    cases src <;> rfl

private theorem reader_admitted :
    ∀ site ∈ Snappy.ReadLength.X86_64.sites, Snappy.UncompressBlock.X86_64.admitted site.instruction = true := by
  decide +kernel

private theorem fetched_site {base : Val} {cpu : Cpu} {site : Site}
    (fetched : Snappy.ReadLength.X86_64.fetch base cpu = some site) :
    Snappy.ReadLength.X86_64.siteAt (cpu.rip - base).toNat = some site := by
  unfold Snappy.ReadLength.X86_64.fetch at fetched
  cases selected : Snappy.ReadLength.X86_64.siteAt (cpu.rip - base).toNat with
  | none => rw [selected] at fetched; cases fetched
  | some decoded =>
    rw [selected] at fetched
    simp [guard] at fetched
    split at fetched
    · exact congrArg some (Option.some.inj fetched)
    · contradiction

private theorem read_shared_prefix (left right : Mem) (addr : Val) {written : List (Val × BitVec 8)}
    (same : left.read addr = right.read addr) :
    (⟨written ++ left.bytes⟩ : Mem).read addr = (⟨written ++ right.bytes⟩ : Mem).read addr := by
  unfold Mem.read at *
  simp only [List.find?_append]
  cases written.find? (fun op => op.1 == addr) <;> simp_all

private def EqOn (addresses : Val → Prop) (left right : Mem) : Prop :=
  ∀ address, addresses address → left.read address = right.read address

private def TraceRead (addresses : Val → Prop) (events : List (List Access)) : Prop :=
  ∀ row ∈ events, ∀ access ∈ row, access.kind = .read →
    ∀ lane < access.width, addresses (access.address + BitVec.ofNat 64 lane)

set_option maxHeartbeats 2600000 in
private theorem scalar_pair {base : Val} {addresses : Val → Prop} {trace : List (List Access)}
    {left right leftFinal rightFinal : Cpu}
    (first : Snappy.ReadLength.X86_64.Path base trace left leftFinal)
    (second : Snappy.ReadLength.X86_64.Path base trace right rightFinal)
    (cpu : eraseMemory left = eraseMemory right) (memory : EqOn addresses left.mem right.mem)
    (reads : TraceRead addresses trace) :
    eraseMemory leftFinal = eraseMemory rightFinal := by
  induction first generalizing right rightFinal with
  | refl =>
    cases second
    exact cpu
  | @step event trace left middle leftFinal lnext _ ih =>
    cases second with
    | @step _ _ right other rightFinal rnext remaining =>
      obtain ⟨a, la, fa, rfl, live, _⟩ := lnext.executed
      obtain ⟨b, rb, fb, _, _, _⟩ := rnext.executed
      have equalPC := congrArg Cpu.rip cpu
      change left.rip = right.rip at equalPC
      have rightFetched := fetched_site rb
      rw [← equalPC, fetched_site la] at rightFetched
      have siteEq := Option.some.inj rightFetched
      subst b
      have location := fetched_site la
      have known := List.mem_of_find?_eq_some location
      have chosenReads : Snappy.UncompressBlock.X86_64.SameReadBytes (normalized a) left right.mem := by
        intro access listed reading lane within
        have covered : observation access ∈ a.accesses left := by
          rw [← access_agrees]
          exact List.mem_map.mpr ⟨access, listed, rfl⟩
        have publicRead := reads (a.accesses left) List.mem_cons_self (observation access) covered
        have isRead : (observation access).kind = .read := by simp [observation, reading]
        exact memory _ (publicRead isRead lane within)
      obtain ⟨erased, written, wa, wb⟩ := Snappy.UncompressBlock.X86_64.step_same_reads_admitted
        (normalized a) left right.mem (reader_admitted a known) live chosenReads
      have target : right = {left with mem := right.mem} := erase_mem_eq cpu
      have midA : eraseMemory middle = eraseMemory other := by
        rw [← fa, ← fb, target]
        exact erased
      have midMemory : EqOn addresses middle.mem other.mem := by
        intro address authorized
        have histA : middle.mem.bytes = written ++ left.mem.bytes := fa ▸ wa
        have histB : other.mem.bytes = written ++ right.mem.bytes := (target ▸ fb) ▸ wb
        have x := read_shared_prefix left.mem right.mem address (written := written) (memory _ authorized)
        cases midMemA : middle.mem
        cases midMemB : other.mem
        simp only [midMemA, midMemB] at histA histB
        simpa [midMemA, midMemB, histA, histB] using x
      exact ih remaining midA midMemory (fun row present => reads row (List.mem_cons_of_mem _ present))

theorem reader_public_cpu {left right : Invocation} {lf rf : CallState} {lc rc : Nat} {lt rt}
    (verified : SnappyProofs.Equal Snappy.ReadLength.X86_64.contract)
    (leftEntry : Entry left) (rightEntry : Entry right)
    (same : Snappy.ReadLength.X86_64.publicEq (readerStart left) (readerStart right))
    (leftRun : ReadTransition left lf lc lt) (rightRun : ReadTransition right rf rc rt)
    (cpu : eraseMemory (readerStart left).cpu = eraseMemory (readerStart right).cpu)
    (memory : ∀ address, ReaderLanes (readerStart left) address →
      (readerStart left).cpu.mem.read address = (readerStart right).cpu.mem.read address) :
    eraseMemory lf.cpu = eraseMemory rf.cpu := by
  obtain ⟨_, trace⟩ := verified.publicTrace (entryForReader leftEntry) (entryForReader rightEntry)
    same leftRun.live rightRun.live
  have second := rightRun.live.2.2.2.2.2
  rw [← trace, ← same.1] at second
  have schedule := reader_trace_exact (entryForReader leftEntry) leftRun.live
  apply scalar_pair leftRun.live.2.2.2.2.2 second cpu memory
  rw [schedule]
  intro row present access within read lane fits
  exact expected_read_lanes present within read fits

end Snappy.Uncompress.X86_64
