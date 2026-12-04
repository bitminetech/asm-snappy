import SnappyProofs.Compress.X86_64ChunkScope
import SnappyProofs.Compress.X86_64Prelude
import SnappyProofs.Compress.ARM64Reference

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (Access Extent ContainsByte spanBytes spanBytes_eq_of_reads)
open EthLib.Networking.Encoding.Varint

def prefixBytes (p : Placement) : List UInt8 := encodeAux p.input.size 5

theorem prefix_length (p : Placement) : (prefixBytes p).length ≤ 5 :=
  EthLib.Networking.Proofs.Encoding.Varint.length_encodeAux_le _ _

def producedBytes (p : Placement) (elements : List UInt8) : List UInt8 :=
  prefixBytes p ++ elements

def inputPrefix (p : Placement) (position : Nat) : ByteArray :=
  (p.input.toList.take position).toByteArray

theorem inputPrefix_next {s : Invocation} {position length : Nat} :
    inputPrefix s.place position ++ chunkBytes s position length = inputPrefix s.place (position + length) := by
  unfold inputPrefix chunkBytes
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp only [ByteArray.data_append, Array.toList_append, List.toList_data_toByteArray]
  have front : (s.place.input.toList.take (position + length)).take position =
      s.place.input.toList.take position := by
    rw [List.take_take, Nat.min_eq_left (by omega : position ≤ position + length)]
  rw [List.take_drop, ← front, List.take_append_drop]

theorem inputPrefix_end (p : Placement) : inputPrefix p p.input.size = p.input := by
  unfold inputPrefix
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [List.toList_data_toByteArray, EthLib.Base.toList_eq_data_toList]
  have len : p.input.data.toList.length = p.input.size := by
    rw [Array.length_toList, ByteArray.size_data]
  rw [← len, List.take_length]

def Changed (p : Placement) (n : Nat) (a : Val) : Prop :=
  p.workingStack.contains a ∨ p.table.contains a ∨ ContainsByte p.body n a

theorem Changed.mono {p : Placement} {a : Val} {n m : Nat} (fits : n ≤ m) :
    Changed p n a → Changed p m a := by
  rintro (stack | table | output)
  · exact .inl stack
  · exact .inr (.inl table)
  · exact .inr (.inr (output.widen fits))

theorem Changed.writable {s : Invocation} {n : Nat} {a : Val}
    (scratch : 32776 ≤ s.place.scratchCapacity) (capacity : 24 + n ≤ s.place.outputCapacity) :
    Changed s.place n a → Writable s a := by
  rintro (stack | table | body)
  · exact writable_work stack
  · exact writable_table scratch table
  · exact writable_output (by decide : 8 ≤ 24) capacity body

theorem Entry.borrowed_unchanged {s : Invocation} (entry : Entry s) {region : Extent}
    (borrowed : region ∈ s.place.borrowed) {address : Val} {n : Nat}
    (scratch : 32776 ≤ s.place.scratchCapacity) (capacity : 24 + n ≤ s.place.outputCapacity)
    (hit : region.contains address) : ¬Changed s.place n address := by
  rintro (stack | table | output)
  · exact entry.work_disjoint borrowed _ stack hit
  · exact entry.separatedScratch region (by simp [borrowed]) _
      (table_in_workspace scratch table) hit
  · exact entry.separatedTarget region borrowed _
      (body_extent (written := 0) (by simpa using capacity) (by simpa [Placement.bodyAt, Placement.body] using output)) hit

theorem Entry.output_away_from_work {s : Invocation} (entry : Entry s) {a : Val}
    (scratch : 32776 ≤ s.place.scratchCapacity) (inside : s.place.output.contains a) :
    ¬s.place.workingStack.contains a ∧ ¬s.place.table.contains a :=
  ⟨fun touched => entry.separatedStack s.place.output (by simp) _ (stack_work_contains touched) inside,
    fun touched => entry.separatedScratch s.place.output (by simp) _ (table_in_workspace scratch touched) inside⟩

structure LoopState (s : Invocation) (cpu : Cpu) (position : Nat) (elements : List UInt8) : Prop where
  pc : cpu.rip = s.place.code + 150#64
  live : cpu.ms = none
  regs : LoopRegs s.place cpu position
  cursor : cpu.mem.readSize .q s.place.localBase = s.place.bodyAt (producedBytes s.place elements).length
  contents : spanBytes cpu.mem s.place.body (producedBytes s.place elements).length = producedBytes s.place elements
  young : Chunks (inputPrefix s.place position) elements
  processed : position ≤ s.place.input.size
  bound : (producedBytes s.place elements).length ≤
    if position < s.place.input.size then intermediateBudget position else SnappyReference.blockBound s.place.input.size
  capacity : 24 + (producedBytes s.place elements).length ≤ s.place.outputCapacity
  memory : ∀ a, ¬Changed s.place (producedBytes s.place elements).length a →
    cpu.mem.read a = (savedMemory s).read a

theorem LoopState.source_data {s : Invocation} {cpu : Cpu} {position : Nat} {elements : List UInt8}
    (state : LoopState s cpu position elements) (entry : Entry s) (scratch : 32776 ≤ s.place.scratchCapacity) :
    ∀ i b, s.place.input.toList[i]? = some b →
      cpu.mem.read (s.place.source + BitVec.ofNat 64 i) = b.toBitVec := by
  intro i b known
  have size : s.place.input.toList.length = s.place.input.size := by
    rw [EthLib.Base.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]
  have inside : s.place.payload.contains (s.place.source + BitVec.ofNat 64 i) :=
    ⟨i, by have index := (List.getElem?_eq_some_iff.mp known).choose; rw [size] at index; exact index, rfl⟩
  have borrowed : s.place.payload ∈ s.place.borrowed := by simp [Placement.borrowed]
  rw [state.memory _ (entry.borrowed_unchanged borrowed scratch state.capacity inside),
    saved_outside entry (fun stack => entry.separatedStack s.place.payload (by simp [borrowed]) _ stack inside)]
  exact entry.data i b known

theorem LoopState.image {s : Invocation} {cpu : Cpu} {position : Nat} {elements : List UInt8}
    (state : LoopState s cpu position elements) (entry : Entry s) (scratch : 32776 ≤ s.place.scratchCapacity) :
    ImageLoaded s.place.code cpu.mem := by
  have inBorrowed : s.place.wrapper ∈ s.place.borrowed := by simp [Placement.borrowed, Placement.codeRegions]
  apply reads_stay_wrapper entry.wrapperImage
  intro a belongs
  rw [state.memory _ (entry.borrowed_unchanged inBorrowed scratch state.capacity belongs),
    saved_outside entry (fun stack => entry.separatedStack s.place.wrapper (by simp [inBorrowed]) _ stack belongs)]

theorem LoopState.raw_image {s : Invocation} {cpu : Cpu} {position : Nat} {elements : List UInt8}
    (state : LoopState s cpu position elements) (entry : Entry s) (scratch : 32776 ≤ s.place.scratchCapacity) :
    Snappy.CompressBlock.X86_64.ImageLoaded (blockBase s.place.code) cpu.mem := by
  have inBorrowed : s.place.encoder ∈ s.place.borrowed := by simp [Placement.borrowed, Placement.codeRegions]
  apply reads_stay_encoder entry.encoderImage
  intro a belongs
  rw [state.memory _ (entry.borrowed_unchanged inBorrowed scratch state.capacity belongs),
    saved_outside entry (fun stack => entry.separatedStack s.place.encoder (by simp [inBorrowed]) _ stack belongs)]

end Snappy.Compress.X86_64
