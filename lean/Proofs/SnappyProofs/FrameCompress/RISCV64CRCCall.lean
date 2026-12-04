import SnappyProofs.FrameCompress.RISCV64CRCPolicy

noncomputable section

set_option maxRecDepth 1000000
set_option maxHeartbeats 12000000

namespace Snappy.FrameCompress.RISCV64
open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Compress.RISCV64
open Snappy.ReadLength.RISCV64 (Event)
open Snappy.Crc32c.RISCV64 (Preserved)
open SnappyProofs.ARM64Memory

private theorem linked_sites_visible (count : Nat) :
    ∀ row ∈ Snappy.Crc32c.RISCV64.linkedSites count, row ∈ Snappy.Crc32c.RISCV64.sites := by
  let sites := Snappy.Crc32c.RISCV64.sites
  have loop (n : Nat) : ∀ row ∈ Snappy.Crc32c.RISCV64.loopSites n, row ∈ sites := by
    induction n with
    | zero =>
      intro row member
      simp only [Snappy.Crc32c.RISCV64.loopSites, List.mem_singleton] at member
      subst row
      exact List.getElem_mem _
    | succ n ih =>
      intro row member
      simp only [Snappy.Crc32c.RISCV64.loopSites, List.mem_append, List.mem_singleton] at member
      rcases member with (first | body) | rest
      · subst row
        exact List.getElem_mem _
      · exact List.mem_of_mem_drop (List.mem_of_mem_take body)
      · exact ih row rest
  intro row rowIn
  simp only [Snappy.Crc32c.RISCV64.linkedSites, List.mem_append] at rowIn
  rcases rowIn with head | work | tail
  · exact List.mem_of_mem_take head
  · exact loop _ row work
  · exact List.mem_of_mem_drop tail

private theorem checksum_event_length {base : Addr} {cpu after : RegisterMachine}
    {rows : List Snappy.Crc32c.RISCV64.Site}
    (run : Snappy.Crc32c.RISCV64.FetchedRun base cpu rows after) :
    (Snappy.Crc32c.RISCV64.events base cpu rows).length = rows.length := by
  induction rows generalizing cpu with
  | nil => rfl
  | cons first later ih =>
    obtain ⟨next, _, evaluation, rest⟩ := run
    rw [Snappy.Crc32c.RISCV64.events_step evaluation]
    simp only [List.length_cons, ih rest]

def crcTrace {start : Invocation} (cur : Cursor start) (position count : Nat) : List Event :=
  (Snappy.Crc32c.RISCV64.schedule cur.memory cur.cpu (chunkBytes start.place position count)).map checksumObserved

structure ChecksumDone (start : Invocation) (cur finish : Cursor start) (position count : Nat) : Prop where
  pc : finish.cpu.pc = start.place.code + 160#64
  word : finish.memory.read64 (start.place.stackAt 96) =
    Snappy.Crc32c.RISCV64.maskedOutput (chunkBytes start.place position count)
  kept : Preserved cur.cpu finish.cpu
  memory : finish.memory = cur.memory.write64 (start.place.stackAt 96)
    (Snappy.Crc32c.RISCV64.maskedOutput (chunkBytes start.place position count))
  steps : (crcTrace cur position count).length = 11 * count + 22

private theorem checksum_linked {start : Invocation} {cur : Cursor start} {position count : Nat}
    {after : RegisterMachine} {view : CPU} (ready : CRCReady start cur position count)
    (done : Snappy.Crc32c.RISCV64.CallResult cur.machine after cur.memory cur.cpu view (chunkBytes start.place position count)) :
    Path start.place.code (crcTrace cur position count) cur.machine after := by
  have linked := done.runs
  rw [ready.pc] at linked
  have path := linkChecksum linked (linked_sites_visible _)
  rw [← ready.pc, done.trace] at path
  exact path

private theorem checksum_ram {start : Invocation} {cur : Cursor start} {after : RegisterMachine}
    {addr value : Addr} (bound : addr.toNat + 8 ≤ 2 ^ 64)
    (changed : after.mem = (putByteList cur.machine (storeBytes (n := 8) addr value)).mem) :
    RAMAgrees (cur.memory.write64 addr value) after := by
  have correct := storeBytes_agrees cur.memory cur.machine addr 8 value cur.ram bound
  rw [writeByteList_store_eight] at correct
  intro a readable
  rw [changed]
  exact correct a readable

private theorem checksum_frame {start : Invocation} {cur : Cursor start} {after : RegisterMachine}
    {addr value : Addr}
    (changed : after.mem = (putByteList cur.machine (storeBytes (n := 8) addr value)).mem) :
    ∀ n : Nat, (n < addr.toNat ∨ addr.toNat + 8 ≤ n) → after.mem.get? n = cur.machine.mem.get? n := by
  intro n apart
  rw [changed]
  apply putByteList_lookup_outside
  intro loc member hit
  obtain ⟨index, same⟩ := List.mem_ofFn.mp member
  have position := congrArg Prod.fst same
  change addr.toNat + index.val = loc.1 at position
  have bounds := index.isLt
  omega

private theorem checksum_installed {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    {cur : Cursor start} {position count : Nat} {after : RegisterMachine} {view : CPU}
    (ready : CRCReady start cur position count)
    (done : Snappy.Crc32c.RISCV64.CallResult cur.machine after cur.memory cur.cpu view (chunkBytes start.place position count)) :
    ∃ finish : Cursor start, finish.machine = after ∧ finish.cpu = view ∧
      finish.memory = cur.memory.write64 (start.place.stackAt 96)
        (Snappy.Crc32c.RISCV64.maskedOutput (chunkBytes start.place position count)) := by
  have authority := crc_output_allowed entry ready cur.machine (fun _ _ => rfl)
  have access : start.place.fullStack.contains (cur.cpu.reg 11) 8 := by
    rw [ready.output]
    exact stackWithin entry (index := 96) (by decide) (by decide)
  have lanes := Cursor.stackByte entry access
  let value := Snappy.Crc32c.RISCV64.maskedOutput (chunkBytes start.place position count)
  have contents : after.mem = (putByteList cur.machine (storeBytes (n := 8) (cur.cpu.reg 11) value)).mem := done.mem
  have ram := checksum_ram authority.physical.inRange contents
  have frame := checksum_frame contents
  let finish := cur.write64 lanes done.regs done.sys ram frame
  exact ⟨finish, rfl, rfl, by change cur.memory.write64 (cur.cpu.reg 11) value = _; rw [ready.output]⟩

private theorem checksum_cost {start : Invocation} {cur : Cursor start} {position count : Nat}
    {after : RegisterMachine} {view : CPU} (ready : CRCReady start cur position count)
    (done : Snappy.Crc32c.RISCV64.CallResult cur.machine after cur.memory cur.cpu view (chunkBytes start.place position count)) :
    (crcTrace cur position count).length = 11 * count + 22 := by
  unfold crcTrace
  rw [List.length_map, ← done.trace, checksum_event_length done.runs, Snappy.Crc32c.RISCV64.linked_length,
    chunkBytes_size ready.fits]

theorem invoke_crc {start : Invocation} {raw : Encoder.Image} (entry : Entry raw start)
    {cur : Cursor start} {position count : Nat} (ready : CRCReady start cur position count) :
    ∃ finish : Cursor start, Path start.place.code (crcTrace cur position count) cur.machine finish.machine ∧
      ChecksumDone start cur finish position count := by
  obtain ⟨after, view, done⟩ := Snappy.Crc32c.RISCV64.call (crc_call_input entry ready)
  obtain ⟨finish, exactMachine, exactView, memory⟩ := checksum_installed entry ready done
  have path := checksum_linked ready done
  exact ⟨finish, exactMachine.symm ▸ path,
    ⟨(congrArg CPU.pc exactView).trans (done.pc.trans ready.link), by rw [memory, write64_read64_same],
      exactView.symm ▸ done.kept, memory, checksum_cost ready done⟩⟩

end Snappy.FrameCompress.RISCV64
