import SnappyProofs.FrameCompressSize.RISCV64Decode
import SnappyProofs.FrameCompressSize.RISCV64Arithmetic
import SnappyProofs.FrameCompressSize.RISCV64Schedule
import SnappyProofs.CompressSize.RISCV64Replay
import SnappyProofs.RISCV64Control

noncomputable section

namespace Snappy.FrameCompressSize.RISCV64

open LeanRV64D LeanRV64D.Functions
open SnappyProofs.RISCV64Scalar
open Snappy.CompressSize.RISCV64 (Encoding.bytes Site Site.offset Site.encoding Site.instruction
  DecodeProfile DecodeProfile.after LoadedSite bare_after FetchedRun FetchedRun.done FetchedRun.step FetchedRun.append)

/-- Executable RAM at each instruction start of the 40-byte frame sizing image. -/
structure CallCode (entry : RegisterMachine) (memory : Memory) (base : Addr) : Prop where
  image : ∀ site ∈ instructionSites, LoadedSite memory (base + BitVec.ofNat 64 site.offset) site
  aligned : ∀ site ∈ instructionSites, Sail.BitVec.access (base + BitVec.ofNat 64 site.offset) 0 = 0#1
  granted : ∀ state, SystemRegistersAgree entry state → ∀ site ∈ instructionSites,
    FetchGrants memory state (base + BitVec.ofNat 64 site.offset)

structure Stage (entry machine : RegisterMachine) (memory : Memory) (cpu : CPU) : Prop where
  view : RegistersAgree machine cpu
  same : SystemRegistersAgree entry machine
  ram : RAMAgrees memory machine

theorem fetch_step {entry machine after : RegisterMachine} {memory : Memory} {base : Addr}
    (code : CallCode entry memory base) (profile : DecodeProfile entry) (bare : BareMachine entry)
    (same : SystemRegistersAgree entry machine) (ram : RAMAgrees memory machine)
    {site : Site} (member : site ∈ instructionSites)
    (pc : machine.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
    (retires : (retireScalar site.encoding.bytes.length site.instruction).run machine = .ok true after) :
    retireFetched.run machine = .ok (some site.instruction) after :=
  retire_loaded_site machine after memory _ member (code.image site member) pc (code.aligned site member)
    (profile.after same) (bare_after bare same) ram (code.granted machine same site member) retires

/-- Connect Sail's register-only retirement to actual code and keep the call
metadata for the next instruction. -/
theorem register_step {entry machine : RegisterMachine} {memory : Memory} {base : Addr}
    {before after : CPU} (code : CallCode entry memory base) (profile : DecodeProfile entry)
    (bare : BareMachine entry) (start : Stage entry machine memory before) {site : Site}
    (member : site ∈ instructionSites) (whereAbouts : before.pc = base + BitVec.ofNat 64 site.offset)
    (retire : RegisterRetires machine site.encoding.bytes.length site.instruction after) :
    ∃ final, FetchedRun base machine [site] final ∧ Stage entry final memory after ∧ final.mem = machine.mem := by
  obtain ⟨final, retired, view, sameMem, sameSys⟩ := retire
  have pc := start.view.pc.trans (congrArg some whereAbouts)
  have fetched := fetch_step code profile bare start.same start.ram member pc retired
  have ram : RAMAgrees memory final := by
    intro address mapped
    change final.mem.get? address.toNat = _
    rw [sameMem]
    exact start.ram address mapped
  exact ⟨final, FetchedRun.step pc fetched (FetchedRun.done base final),
    ⟨view, start.same.trans sameSys, ram⟩, sameMem⟩

end Snappy.FrameCompressSize.RISCV64
