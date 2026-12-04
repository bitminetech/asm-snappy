import SnappyProofs.Crc32c.X86_64Trace
import SnappyProofs.Crc32c.X86_64Frame

namespace Snappy.Crc32c.X86_64

open X86

def siteEvent (base stack : Val) (offset width : Nat)
    (reads writes : List Access := []) : Event :=
  ⟨⟨base + BitVec.ofNat 64 offset, width⟩, stack, reads, writes⟩

def linearState (index : Nat) : Nat → Cpu → Cpu
  | 0, s => s
  | n + 1, s => linearState (index + 1) n (executeAt index s)

def linearTrace (index : Nat) : Nat → Cpu → List Event
  | 0, _ => []
  | n + 1, s => observed s sites[index]! :: linearTrace (index + 1) n (executeAt index s)

def linearDraws (index : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => draws index + linearDraws (index + 1) n

structure LinearResult (base : Val) (index n : Nat) (s : Cpu) : Prop where
  path : Prefix base (linearTrace index n s) s (linearState index n s)
  pc : (linearState index n s).rip =
    base + BitVec.ofNat 64 sites[index + n]!.offset
  live : (linearState index n s).ms = none
  mem : (linearState index n s).mem = s.mem
  stack : (linearState index n s).regs.rsp = s.regs.rsp
  frame : callerView (linearState index n s) = callerView s
  oracleBits : (linearState index n s).oracle.bits = s.oracle.bits
  oracleCount : (linearState index n s).oracle.cursor = s.oracle.cursor + linearDraws index n

private theorem boundaries : ∀ index : Fin 20,
    sites[index.val]!.offset + sites[index.val]!.instruction.len = sites[index.val + 1]!.offset ∧
      sites[index.val]!.instruction.op ≠ .ret := by
  decide +kernel

theorem linear_steps {base : Val} {index n : Nat} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 sites[index]!.offset)
    (inImage : index + n < sites.length)
    (allowed : ∀ i, index ≤ i → i < index + n → i ∈ straightSites ∧ i ≠ 18) :
    LinearResult base index n s := by
  induction n generalizing index s with
  | zero =>
    exact ⟨.refl _, by simpa only [linearState, Nat.add_zero] using pc, live, rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    have all := allowed index (by omega) (by omega)
    have one := straight_shape (s := s) all.1 live
    have owned : (executeAt index s).mem = s.mem := by
      simpa only [all.2, ite_false] using one.mem
    have total : index + (n + 1) < 21 := inImage
    have idx : index < 20 := by omega
    obtain ⟨adjacent, notRet⟩ := boundaries ⟨index, idx⟩
    have nextPC : (executeAt index s).rip =
        base + BitVec.ofNat 64 sites[index + 1]!.offset := by
      rw [one.pc, pc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, adjacent]
    have remaining : index + 1 + n < sites.length := by
      change index + 1 + n < 21
      omega
    have tail := ih (s := executeAt index s) (index := index + 1)
      (owned.symm ▸ loaded) one.live nextPC remaining (fun i lo hi => allowed i (by omega) (by omega))
    have first := retireAt ⟨index, (show index < 21 by omega)⟩ loaded pc
    refine ⟨.next notRet first tail.path, ?_, tail.live, tail.mem.trans owned,
      tail.stack.trans one.stack, tail.frame.trans one.abi, tail.oracleBits.trans one.oracleBits, ?_⟩
    · simpa only [linearState, show index + 1 + n = index + (n + 1) by omega] using tail.pc
    · change (linearState (index + 1) n (executeAt index s)).oracle.cursor =
        s.oracle.cursor + (draws index + linearDraws (index + 1) n)
      rw [tail.oracleCount, one.oracleCount, Nat.add_assoc]

end Snappy.Crc32c.X86_64
