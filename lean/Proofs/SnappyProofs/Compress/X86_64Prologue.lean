import SnappyProofs.Compress.X86_64Entry
import SnappyProofs.CompressBlock.X86_64SaveStack

namespace Snappy.Compress.X86_64

open X86
open Snappy.CompressBlock.X86_64 (ContainsByte Site pushState push_eval saveBankState)
open Snappy.CompressBlock.X86_64 (Access)

def StackSeparate (base entry : Val) : Prop :=
  ∀ off < 263, ∀ pushed < 6, ∀ i < 8,
    base + BitVec.ofNat 64 off ≠ entry - BitVec.ofNat 64 (8 * (pushed + 1)) + BitVec.ofNat 64 i

private theorem saved_at {base entry : Val} {s : Cpu} {reg : GPR} {len depth offset : Nat} {bytes : List UInt8}
    (encoded : siteAt offset = some ⟨offset, bytes, ⟨.push .q (.reg reg), len⟩⟩)
    (image : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 offset)
    (sp : s.regs.rsp = entry - BitVec.ofNat 64 (8 * depth))
    (apart : StackSeparate base entry) (fits : depth < 6) :
    Path base s (pushState s reg len) 1
        (wrapperObservation ⟨offset, bytes, ⟨.push .q (.reg reg), len⟩⟩ s (pushState s reg len)) ∧
      ImageLoaded base (pushState s reg len).mem ∧
      (pushState s reg len).rip = base + BitVec.ofNat 64 (offset + len) ∧
      (pushState s reg len).regs.rsp = entry - BitVec.ofNat 64 (8 * (depth + 1)) := by
  have address : s.regs.rsp - 8#64 = entry - BitVec.ofNat 64 (8 * (depth + 1)) := by
    rw [sp, Nat.mul_add, ← BitVec.ofNat_add_ofNat]
    bv_omega
  have keep : ImageLoaded base (pushState s reg len).mem := by
    change ImageLoaded base (s.mem.writeSize .q (s.regs.rsp - 8#64) (s.regs.get reg))
    apply image.after_store
    intro i within
    rintro ⟨lane, laneFits, collision⟩
    rw [address] at collision
    exact apart i within depth fits lane laneFits collision
  refine ⟨Path.atInstruction encoded image pc live (push_eval _ _ _ live) live, keep, ?_, address⟩
  change s.rip + BitVec.ofNat 64 len = _
  rw [pc, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

def bankTrace (base sp : Val) : List Access :=
  [.fetch base 1, .write (sp - 8#64) 8, .retire (base + 1),
   .fetch (base + 1) 1, .write (sp - 16#64) 8, .retire (base + 2),
   .fetch (base + 2) 2, .write (sp - 24#64) 8, .retire (base + 4),
   .fetch (base + 4) 2, .write (sp - 32#64) 8, .retire (base + 6),
   .fetch (base + 6) 2, .write (sp - 40#64) 8, .retire (base + 8),
   .fetch (base + 8) 2, .write (sp - 48#64) 8, .retire (base + 10)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
theorem save_registers {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = base) (separate : StackSeparate base s.regs.rsp) :
    Path base s (saveBankState s) 6 (bankTrace base s.regs.rsp) ∧
      ImageLoaded base (saveBankState s).mem ∧
      (saveBankState s).rip = base + 10#64 ∧
      (saveBankState s).regs.rsp = s.regs.rsp - 48#64 := by
  have e0 : siteAt 0 = some ⟨0, [0x53], ⟨.push .q (.reg .rbx), 1⟩⟩ := by decide +kernel
  have e1 : siteAt 1 = some ⟨1, [0x55], ⟨.push .q (.reg .rbp), 1⟩⟩ := by decide +kernel
  have e2 : siteAt 2 = some ⟨2, [0x41, 0x54], ⟨.push .q (.reg .r12), 2⟩⟩ := by decide +kernel
  have e3 : siteAt 4 = some ⟨4, [0x41, 0x55], ⟨.push .q (.reg .r13), 2⟩⟩ := by decide +kernel
  have e4 : siteAt 6 = some ⟨6, [0x41, 0x56], ⟨.push .q (.reg .r14), 2⟩⟩ := by decide +kernel
  have e5 : siteAt 8 = some ⟨8, [0x41, 0x57], ⟨.push .q (.reg .r15), 2⟩⟩ := by decide +kernel
  obtain ⟨p0, i0, c0, s0⟩ := saved_at (depth := 0) e0 image live (by simpa using pc)
    (by simp) separate (by decide)
  obtain ⟨p1, i1, c1, s1⟩ := saved_at (depth := 1) e1 i0 live c0 s0 separate (by decide)
  obtain ⟨p2, i2, c2, s2⟩ := saved_at (depth := 2) e2 i1 live c1 s1 separate (by decide)
  obtain ⟨p3, i3, c3, s3⟩ := saved_at (depth := 3) e3 i2 live c2 s2 separate (by decide)
  obtain ⟨p4, i4, c4, s4⟩ := saved_at (depth := 4) e4 i3 live c3 s3 separate (by decide)
  obtain ⟨p5, i5, c5, s5⟩ := saved_at (depth := 5) e5 i4 live c4 s4 separate (by decide)
  refine ⟨?_, i5, c5, s5⟩
  have traced := p0.append (p1.append (p2.append (p3.append (p4.append p5))))
  have below (n : Nat) :
      s.regs.rsp - BitVec.ofNat 64 n - 8#64 = s.regs.rsp - BitVec.ofNat 64 (n + 8) := by
    rw [← BitVec.ofNat_add_ofNat]
    bv_omega
  simpa [saveBankState, bankTrace, wrapperObservation, Site.observation, Site.dataAccesses, pc, c0, c1, c2, c3, c4, c5,
    s0, s1, s2, s3, s4, below] using traced

end Snappy.Compress.X86_64
