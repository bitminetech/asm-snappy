import SnappyProofs.FrameUncompress.X86_64Image
import SnappyProofs.Crc32c.X86_64Trace
import SnappyProofs.UncompressBlock.X86_64Live

namespace Snappy.FrameUncompress.X86_64

open X86
open Snappy.ReadLength.X86_64 (Access)

def blockAccess (access : Snappy.UncompressBlock.X86_64.Access) : Access :=
  ⟨match access.kind with | .fetch => .fetch | .read => .read | .write => .write,
    access.address, access.width⟩

def checksumAccesses (event : Snappy.Crc32c.X86_64.Event) : List Access :=
  ⟨.fetch, event.fetch.address, event.fetch.width⟩ ::
    (event.reads.map fun read => ⟨.read, read.address, read.width⟩) ++
    (event.writes.map fun write => ⟨.write, write.address, write.width⟩)

def linkedFetch (base : Val) (cpu : Cpu) : Option (Instr × List Access) :=
  match fetch base cpu with
  | some site => some (site.instruction, wrapperAccesses site cpu)
  | none => match Snappy.ReadLength.X86_64.fetch (readerBase base) cpu with
    | some site => some (site.instruction, site.accesses cpu)
    | none => match Snappy.UncompressBlock.X86_64.fetch (blockBase base) cpu with
      | some site => some (site.instruction, (site.accesses cpu).map blockAccess)
      | none => (Snappy.Crc32c.X86_64.fetch (crcBase base) cpu).map fun site =>
        (site.instruction, checksumAccesses (Snappy.Crc32c.X86_64.observed cpu site))

structure Retires (base : Val) (event : List Access) (before after : Cpu) : Prop where
  execution : ∃ instruction, linkedFetch base before = some (instruction, event) ∧ step instruction before = after
  running : before.ms = none
  remainsRunning : after.ms = none

inductive Path (base : Val) : List (List Access) → Cpu → Cpu → Prop where
  | done (cpu : Cpu) : Path base [] cpu cpu
  | step : Retires base event before after → Path base tail after final → Path base (event :: tail) before final

theorem Path.append {base : Val} {a b : List (List Access)} {start middle final : Cpu}
    (head : Path base a start middle) (tail : Path base b middle final) : Path base (a ++ b) start final := by
  induction head with
  | done => exact tail
  | step retired _ ih => exact .step retired (ih tail)

theorem Path.unique {base : Val} {start left right : Cpu} {a b : List (List Access)}
    (first : Path base a start left) (second : Path base b start right)
    (stopLeft : linkedFetch base left = none) (stopRight : linkedFetch base right = none) :
    left = right ∧ a = b := by
  induction first generalizing right b with
  | done =>
    cases second with
    | done => exact ⟨rfl, rfl⟩
    | step next _ =>
      obtain ⟨_, fetched, _⟩ := next.execution
      rw [stopLeft] at fetched
      cases fetched
  | @step event start middle tail left head _ ih =>
    obtain ⟨_, fetched, outcome⟩ := head.execution
    cases second with
    | done =>
      rw [stopRight] at fetched
      cases fetched
    | step other remaining =>
      obtain ⟨_, alternate, ending⟩ := other.execution
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (fetched.symm.trans alternate))
      obtain ⟨finish, sameTail⟩ := ih ((ending.symm.trans outcome) ▸ remaining) stopLeft stopRight
      exact ⟨finish, congrArg (List.cons event) sameTail⟩

end Snappy.FrameUncompress.X86_64
