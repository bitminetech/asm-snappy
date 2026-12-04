import SnappyProofs.FrameUncompress.RISCV64Image
import SnappyProofs.Crc32c.RISCV64Trace
import SnappyProofs.GetUncompressedLength.RISCV64Path
import SnappyProofs.UncompressBlock.RISCV64Path

noncomputable section

namespace Snappy.FrameUncompress.RISCV64

open LeanRV64D LeanRV64D.Functions SnappyProofs.RISCV64Scalar
open Snappy.Crc32c.RISCV64 (DecodeProfile Encoding LoadedSite Site)
open Snappy.ReadLength.RISCV64 (Access Event instructionFetch)

def siteAt (offset : Nat) : Option Site := sites.find? fun site => site.offset == offset

private def widthChecked : Encoding → Prop
  | .compressed word => isRVC word = true
  | .base word => isRVC (Sail.BitVec.extractLsb word 15 0) = false

private instance (encoding : Encoding) : Decidable (widthChecked encoding) := by
  cases encoding <;> unfold widthChecked <;> infer_instance

set_option maxRecDepth 40000 in
theorem encodingWidths (site : Site) (member : site ∈ sites) : widthChecked site.encoding := by
  have checked : ∀ i : Fin sites.length, widthChecked sites[i.val].encoding := by decide +kernel
  obtain ⟨i, bound, same⟩ := List.getElem_of_mem member
  exact same ▸ checked ⟨i, bound⟩

def wrapperObserved (cpu : CPU) (site : Site) : Event :=
  instructionFetch cpu.pc site.encoding.bytes.length ++
    Snappy.GetUncompressedLength.RISCV64.wrapperData cpu site.instruction

def checksumObserved (event : Snappy.Crc32c.RISCV64.Event) : Event :=
  (event.fetch.map fun a => (⟨.fetch, a.1, a.2⟩ : Access)) ++
    (event.reads.map fun a => ⟨.read, a.1, a.2⟩) ++ (event.writes.map fun a => ⟨.write, a.1, a.2⟩)

def WrapperStep (base : Addr) (event : Event) (before after : RegisterMachine) : Prop :=
  ∃ (view : CPU) (site : Site), siteAt site.offset = some site ∧ RegistersAgree before view ∧
    view.pc = base + BitVec.ofNat 64 site.offset ∧
    retireFetched.run before = .ok (some site.instruction) after ∧ event = wrapperObserved view site

def ChecksumStep (base : Addr) (event : Event) (before after : RegisterMachine) : Prop :=
  ∃ site ∈ Snappy.Crc32c.RISCV64.sites,
    before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset) ∧
    retireFetched.run before = .ok (some site.instruction) after ∧
    event = checksumObserved (Snappy.Crc32c.RISCV64.observed base before site)

inductive Retires (base : Addr) (event : Event) (before after : RegisterMachine) : Prop where
  | wrapper : WrapperStep base event before after → Retires base event before after
  | reader : Snappy.ReadLength.RISCV64.Retirement (readerBase base) event before after → Retires base event before after
  | block : Snappy.UncompressBlock.RISCV64.Retirement (blockBase base) event before after → Retires base event before after
  | checksum : ChecksumStep (crcBase base) event before after → Retires base event before after

inductive Path (base : Addr) : List Event → RegisterMachine → RegisterMachine → Prop where
  | done (machine : RegisterMachine) : Path base [] machine machine
  | step : Retires base event before after → Path base rest after final → Path base (event :: rest) before final

theorem Path.append {base : Addr} {a b : List Event} {before between after : RegisterMachine}
    (first : Path base a before between) (rest : Path base b between after) : Path base (a ++ b) before after := by
  induction first with
  | done => exact rest
  | step retires _ ih => exact .step retires (ih rest)

theorem retireWrapper {base : Addr} {before after : RegisterMachine} {view : CPU} {memory : Memory} {site : Site}
    (known : siteAt site.offset = some site) (regs : RegistersAgree before view)
    (pc : view.pc = base + BitVec.ofNat 64 site.offset) (loaded : LoadedSite memory view.pc site)
    (aligned : Sail.BitVec.access view.pc 0 = 0#1) (profile : DecodeProfile before) (bare : BareMachine before)
    (ram : RAMAgrees memory before) (grant : FetchGrants memory before view.pc)
    (retired : (retireScalar site.encoding.bytes.length site.instruction).run before = .ok true after) :
    Retires base (wrapperObserved view site) before after := by
  have member := List.mem_of_find?_eq_some known
  exact .wrapper ⟨view, site, known, regs, pc,
    Snappy.Crc32c.RISCV64.retire_loaded_encoding before after memory view.pc (encodingWidths site member)
      loaded regs.pc aligned profile bare ram grant (decodedAt before profile member) retired, rfl⟩

theorem linkReader {base : Addr} {trace : List Event} {before after : RegisterMachine}
    (path : Snappy.ReadLength.RISCV64.FetchedPath (readerBase base) trace before after) : Path base trace before after := by
  induction trace generalizing before with
  | nil =>
    change before = after at path
    subst after
    exact .done _
  | cons _ _ ih =>
    obtain ⟨_, step, tail⟩ := path
    exact .step (.reader step) (ih tail)

theorem linkBlock {base : Addr} {trace : List Event} {before after : RegisterMachine}
    (path : Snappy.UncompressBlock.RISCV64.Path (blockBase base) trace before after) : Path base trace before after := by
  induction path with
  | done => exact .done _
  | next first _ ih => exact .step (.block first) ih

theorem linkChecksum {base : Addr} {rows : List Site} {before after : RegisterMachine}
    (run : Snappy.Crc32c.RISCV64.FetchedRun (crcBase base) before rows after)
    (known : ∀ row ∈ rows, row ∈ Snappy.Crc32c.RISCV64.sites) :
    Path base ((Snappy.Crc32c.RISCV64.events (crcBase base) before rows).map checksumObserved) before after := by
  induction rows generalizing before with
  | nil =>
    change before = after at run
    subst after
    exact .done _
  | cons site rest ih =>
    obtain ⟨middle, pc, executed, tail⟩ := run
    rw [Snappy.Crc32c.RISCV64.events_step executed, List.map_cons]
    exact .step (.checksum ⟨site, known _ List.mem_cons_self, pc, executed, rfl⟩)
      (ih tail fun row owned => known row (List.mem_cons_of_mem _ owned))

end Snappy.FrameUncompress.RISCV64
