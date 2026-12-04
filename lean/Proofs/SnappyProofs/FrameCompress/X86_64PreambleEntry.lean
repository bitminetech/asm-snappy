import SnappyProofs.FrameCompress.X86_64RegisterOps

namespace Snappy.FrameCompress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (loadWord load_eval)
open Snappy.ReadLength.X86_64 (Access)

def blockOffset : Nat := 32776

def preambleEntryTrace (base stack : Val) : List (List Access) :=
  [[⟨.fetch, base + 169#64, 7⟩],
    [⟨.fetch, base + 176#64, 5⟩, ⟨.read, stack + 8#64, 8⟩]]

set_option maxRecDepth 140000 in
set_option maxHeartbeats 12000000 in
theorem replay_preamble_entry {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (pc : s.rip = base + 169#64) (live : s.ms = none) :
    ∃ finish, LocalPath base s finish (preambleEntryTrace base s.regs.rsp) ∧
      finish.rip = base + 181#64 ∧ finish.ms = none ∧ finish.mem = s.mem ∧
      finish.regs = (s.regs.set .rdi (s.regs.r13 + BitVec.ofNat 64 blockOffset)).set
        .rax (s.mem.readSize .q (s.regs.rsp + 8#64)) := by
  let a := moveWord s .rdi (s.regs.r13 + BitVec.ofNat 64 blockOffset) 7
  let finish := loadWord a .rax .rsp 8#64 5
  have pcA : a.rip = base + 176#64 := by
    simp only [a, moveWord, assign_rip, pc, BitVec.add_assoc]
    rfl
  have pcF : finish.rip = base + 181#64 := by
    change a.rip + 5#64 = _
    rw [pcA, BitVec.add_assoc]; rfl
  have e0 : siteAt 169 = some ⟨169, [0x49, 0x8d, 0xbd, 0x08, 0x80, 0, 0],
    ⟨.lea .q .rdi {base := some .r13, disp := BitVec.ofNat 64 blockOffset}, 7⟩⟩ := by decide +kernel
  have e1 : siteAt 176 = some ⟨176, [0x48, 0x8b, 0x44, 0x24, 0x08],
    ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8#64}), 5⟩⟩ := by decide +kernel
  have encoded := lea_word s .rdi {base := some .r13, disp := BitVec.ofNat 64 blockOffset} 7 live rfl
  have aLive : a.ms = none := by simp only [a, moveWord, assign_ms, live]
  have aImage : ImageLoaded base a.mem := by simpa only [a, moveWord, assign] using image
  have first := LocalPath.atInstruction (before := s) (after := a) e0 image pc live
    (by simpa [a, Ea.offset, Regs.get] using encoded) aLive
  have second := LocalPath.atInstruction (before := a) (after := finish) e1 aImage pcA aLive
    (load_eval a .rax .rsp 8#64 5 aLive) aLive
  refine ⟨finish, ?_, pcF, aLive, rfl, rfl⟩
  have stack : a.regs.rsp = s.regs.rsp := rfl
  simpa [preambleEntryTrace, observes, Snappy.ReadLength.X86_64.instrAccesses, pc, pcA, Ea.addr, Ea.offset,
    Regs.get, stack] using first.append second

end Snappy.FrameCompress.X86_64
