import SnappyProofs.FrameUncompress.ARM64Callees
import SnappyProofs.FrameUncompress.ARM64WrapperTrace
import SnappyProofs.FrameUncompress.ARM64EntryPrefix
import SnappyProofs.ReadLength.ARM64Access

namespace Snappy.FrameUncompress.ARM64

open Arm64
open Snappy.ReadLength.ARM64 (Region containsOffset)
open Snappy.UncompressBlock.ARM64 (Access)

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

theorem notCRC {s : Invocation} {pc : Addr} {region : Region}
    (apart : region.disjoint (checksumRegion s)) (here : region.contains ⟨pc, 1⟩) :
    crcPC s.code pc = false := by
  unfold crcPC
  apply decide_eq_false
  rintro ⟨lo, hi⟩
  have there : (checksumRegion s).contains ⟨pc, 1⟩ := by
    change (crcBase s.code).toNat ≤ pc.toNat ∧ pc.toNat + 1 ≤ (crcBase s.code).toNat + 80
    exact ⟨lo, by omega⟩
  exact regionPointDisjoint apart here there

theorem readerApartCRC {s : Invocation} (entry : Entry s) :
    (readerRegion s).disjoint (checksumRegion s) := by
  have all := entry.codeSeparate
  change [wrapperRegion s, readerRegion s, blockRegion s, checksumRegion s].Pairwise Region.disjoint at all
  exact (List.pairwise_cons.mp (List.pairwise_cons.mp all).2).1 _ (by simp)

theorem blockApartCRC {s : Invocation} (entry : Entry s) :
    (blockRegion s).disjoint (checksumRegion s) := by
  have all := entry.codeSeparate
  change [wrapperRegion s, readerRegion s, blockRegion s, checksumRegion s].Pairwise Region.disjoint at all
  apply (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp all).2).2).1
  simp

def readerAccess (event : Snappy.ReadLength.ARM64.Event) : List Access :=
  ⟨.fetch, event.pc, 4⟩ ::
    (event.reads.map (fun a => ⟨.read, a.base, a.bytes⟩) ++
      event.writes.map (fun a => ⟨.write, a.base, a.bytes⟩))

private def readerSupported : Instr → Bool
  | .str .. => false
  | _ => true

private theorem readerProjection (s : State) (instruction : Instr) (e : Snappy.ReadLength.ARM64.Event)
    (supported : readerSupported instruction = true) (pc : e.pc = s.pc)
    (read : e.reads = Snappy.ReadLength.ARM64.decodedReads s instruction)
    (write : e.writes = Snappy.ReadLength.ARM64.decodedWrites s instruction) :
    readerAccess e = nativeAccess s instruction := by
  unfold readerAccess
  rw [pc, read, write]
  cases instruction <;> try rfl
  case str => cases supported
  case ldp width signed _ _ _ => cases width <;> cases signed <;> rfl
  case stp width _ _ _ => cases width <;> rfl

theorem readerPath {s : Invocation} (entry : Entry s) {events : List Snappy.ReadLength.ARM64.Event}
    {first finish : State} (trace : Snappy.ReadLength.ARM64.Path (readerBase s.code) events first finish) :
    ActualPath s events.length (events.flatMap readerAccess) first finish := by
  induction trace with
  | refl cpu => exact .stop cpu
  | @step event trail before mid _ retired _ tail =>
    obtain ⟨observed, observedFetch, eventPC, _, reads, writes⟩ := retired.traceMatches
    obtain ⟨index, instruction, pc, fetched, decoded, effect, _⟩ := retired.instruction
    have same := Option.some.inj (observedFetch.symm.trans fetched)
    subst observed
    have valid : ∀ index : Fin Snappy.ReadLength.Image.arm64Words.length,
        (decode Snappy.ReadLength.Image.arm64Words[index]).any readerSupported = true := by decide +kernel
    have supported := valid index
    rw [decoded] at supported
    have data := readerProjection before instruction event supported eventPC reads writes
    have metadata := readerOrdinary index
    rw [decoded] at metadata
    have ordinaryStep := ordinaryEval metadata (Snappy.ReadLength.ARM64.program (readerBase s.code)) (program s.code) before
    have site : (readerRegion s).contains ⟨before.pc, 1⟩ := by
      rw [pc]
      apply containsOffset (entry.valid _ (by simp [readerRegion, codeRegions])) (i := 4 * index.val)
      · have bound : index.val < 24 := index.isLt
        change 4 * index.val + 1 ≤ 96
        omega
      · decide
    have localPC : CodePC s before.pc := ⟨readerRegion s, by simp [codeRegions], site⟩
    have running : before.status = .Running := by cases retired.actual <;> assumption
    have wrapperNoCRC : crcPC s.code before.pc = false := notCRC (readerApartCRC entry) site
    rw [effect, ordinaryStep] at tail
    simpa only [List.length_cons, List.flatMap_cons, data, observeAccess, wrapperNoCRC, Bool.false_eq_true, ite_false] using
      ActualPath.step localPC running fetched tail

private def blockSupported : Instr → Bool
  | .stp .. => false
  | _ => true

private theorem blockProjection (s : State) (instruction : Instr)
    (supported : blockSupported instruction = true) :
    nativeAccess s instruction = Snappy.UncompressBlock.ARM64.instructionAccess s instruction := by
  cases instruction <;> try rfl
  case stp => cases supported

theorem blockPath {s : Invocation} (entry : Entry s) {count : Nat} {events : List Access} {first finish : State}
    (trace : Snappy.UncompressBlock.ARM64.TracedSteps (blockBase s.code) count events first finish) :
    ActualPath s count events first finish := by
  induction trace with
  | done cpu => exact .stop cpu
  | @step before _ instruction _ _ position running fetched _ tail =>
    obtain ⟨index, fit, pc, decoded⟩ := position
    have admissible : ∀ i : Fin 95, (Snappy.UncompressBlock.ARM64.decoded i.val).any blockSupported = true := by
      decide +kernel
    have supported := admissible ⟨index, fit⟩
    change (Snappy.UncompressBlock.ARM64.decoded index).any blockSupported = true at supported
    rw [decoded] at supported
    have metadata := blockOrdinary ⟨index, fit⟩
    change ordinary (Snappy.UncompressBlock.ARM64.decoded index) = true at metadata
    rw [decoded] at metadata
    have ordinaryStep := ordinaryEval metadata (Snappy.UncompressBlock.ARM64.program (blockBase s.code))
      (program s.code) before
    have site : (blockRegion s).contains ⟨before.pc, 1⟩ := by
      rw [pc]
      apply containsOffset (entry.valid _ (by simp [blockRegion, codeRegions])) (i := 4 * index)
      · change 4 * index + 1 ≤ 380
        omega
      · decide
    have localPC : CodePC s before.pc := ⟨blockRegion s, by simp [codeRegions], site⟩
    have wrapperNoCRC : crcPC s.code before.pc = false := notCRC (blockApartCRC entry) site
    rw [ordinaryStep] at tail
    simpa only [observeAccess, wrapperNoCRC, Bool.false_eq_true, ite_false, blockProjection _ _ supported] using
      ActualPath.step localPC running fetched tail

namespace Checksum

open Snappy.Crc32c.ARM64

private theorem knownPC {s : Invocation} (entry : Snappy.FrameUncompress.ARM64.Entry s)
    {initial : State} (pc : initial.pc = crcBase s.code) {before : State}
    (owned : EventWithin initial (observed (crcBase s.code) before)) :
    (checksumRegion s).contains ⟨before.pc, 1⟩ := by
  have first : Snappy.Crc32c.ARM64.Region before.pc 4 before.pc :=
    ⟨0, by decide, by change before.pc = before.pc + 0#64; rw [BitVec.add_zero]⟩
  have points := owned.code before.pc first
  obtain ⟨offset, fits, location⟩ := points
  rw [pc] at location
  rw [location]
  exact containsOffset (entry.valid _ (by simp [checksumRegion, codeRegions])) (i := offset)
    (by change offset + 1 ≤ 80; omega) (by decide)

private theorem knownCRC {s : Invocation} {pc : Addr} (owned : (checksumRegion s).contains ⟨pc, 1⟩) :
    crcPC s.code pc = true := by
  change (crcBase s.code).toNat ≤ pc.toNat ∧ pc.toNat + 1 ≤ (crcBase s.code).toNat + 80 at owned
  exact decide_eq_true ⟨owned.1, by have := owned.2; omega⟩

private theorem liveSource {base : Addr} {before after : State}
    (actual : Step (Snappy.Crc32c.ARM64.program base) before after) : before.status = .Running := by
  cases actual <;> assumption

private theorem liveRunStart {base : Addr} {before after : State} {events : List Event}
    (path : Run base events before after) : before.status = .Running := by
  cases path with
  | last _ actual => exact liveSource actual
  | next _ actual _ => exact liveSource actual

private theorem crcOne {s : Invocation} {before after : State}
    (site : (checksumRegion s).contains ⟨before.pc, 1⟩)
    (step : Step (Snappy.Crc32c.ARM64.program (crcBase s.code)) before after) (next : after.status = .Running) :
    ActualPath s 1 (crcAccess (observed (crcBase s.code) before)) before after := by
  cases step with
  | @exec instruction running fetched =>
    have localPC : CodePC s before.pc := ⟨checksumRegion s, by simp [codeRegions], site⟩
    have projection := ActualPath.step localPC running fetched (ActualPath.stop (s := s) _)
    change ActualPath s 1 (crcAccess (observed (crcBase s.code) before)) before
      ((program s.code).evalInst instruction before)
    simpa only [List.append_nil, Nat.zero_add, observeAccess, knownCRC site, ite_true] using projection
  | halt_unmapped _ _ _ => cases next
  | extern _ hook _ _ => cases hook
  | extern_fault _ hook _ => cases hook

theorem checksumPath {s : Invocation} (entry : Snappy.FrameUncompress.ARM64.Entry s)
    {initial first finish : State} (pc : initial.pc = crcBase s.code) {events : List Event}
    (path : Run (crcBase s.code) events first finish) (running : finish.status = .Running)
    (footprint : ∀ event ∈ events, EventWithin initial event) :
    ActualPath s events.length (events.flatMap crcAccess) first finish := by
  induction path with
  | @last before after _ actual =>
    have thisEvent := footprint (observed (crcBase s.code) before) (by simp)
    have one := crcOne (knownPC entry pc thisEvent) actual running
    simpa only [List.length_cons, List.length_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil] using one
  | @next before middle final trail _ actual rest ih =>
    have thisEvent := footprint (observed (crcBase s.code) before) (by simp)
    have head := crcOne (knownPC entry pc thisEvent) actual (liveRunStart rest)
    have tail := ih running (fun event occurrence => footprint event (List.mem_cons_of_mem _ occurrence))
    simpa only [List.length_cons, List.flatMap_cons, Nat.add_comm 1] using head.append tail

end Checksum

end Snappy.FrameUncompress.ARM64
