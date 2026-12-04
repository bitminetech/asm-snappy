import SnappyProofs.FrameCompress.X86_64PacketBytes
import SnappyProofs.FrameCompress.X86_64CopyLoop
import SnappyProofs.FrameCompress.X86_64Advance

namespace Snappy.FrameCompress.X86_64
open X86
open Snappy.CompressBlock.X86_64
  (ContainsByte WriteSpan spanBytes spanBytes_eq_of_reads DisjointSpans CopyEffect)
open Snappy.ReadLength.X86_64 (Access)

def packetBytes (kind : CopyKind) (data payload : List UInt8) : List UInt8 :=
  headerBytes kind payload.length ++ Snappy.FrameCompress.checksumBytes data ++ payload

@[simp] theorem packetBytes_length (kind : CopyKind) (data payload : List UInt8) :
    (packetBytes kind data payload).length = 8 + payload.length := by simp [packetBytes]; omega

structure PacketReady (base : Val) (s : Cpu) (kind : CopyKind) (data : ByteArray)
    (payload : List UInt8) : Prop where
  pc : s.rip = base + (match kind with | .compressed => 276#64 | .uncompressed => 344#64)
  live : s.ms = none
  image : ImageLoaded base s.mem
  length : (payloadCount s kind).toNat = payload.length
  small : payload.length + 4 < 2 ^ 24
  checksum : s.regs.rdx = checksumWord data
  contents : spanBytes s.mem (payloadSource s kind) payload.length = payload
  disjoint : ∀ i < payload.length, ∀ j < 8 + payload.length,
    payloadSource s kind + BitVec.ofNat 64 i ≠ s.regs.rbp + BitVec.ofNat 64 j
  away : ∀ off < 478, ∀ i < 8 + payload.length,
    base + BitVec.ofNat 64 off ≠ s.regs.rbp + BitVec.ofNat 64 i
  wordTarget : canonical (atOffset base kind.wordTop) = true
  tailTarget : canonical (atOffset base kind.tailTop) = true
  doneTarget : canonical (atOffset base kind.copyDone) = true

def packetHeaderTrace (base : Val) (s : Cpu) : CopyKind → List (List Access)
  | .compressed => compressed_header_trace base s.regs.rsp s.regs.rbp
  | .uncompressed => uncompressed_header_trace base s.regs.rsp s.regs.rbp

structure PacketDone (base : Val) (s t : Cpu) (kind : CopyKind) (data payload : List UInt8) : Prop where
  pc : t.rip = atOffset base kind.copyDone
  live : t.ms = none
  loaded : ImageLoaded base t.mem
  cursor : t.regs.rbp = s.regs.rbp + BitVec.ofNat 64 (8 + payload.length)
  span : WriteSpan s.mem t.mem s.regs.rbp (packetBytes kind data payload)
  kept : ∀ r : GPR, r ≠ .rax → r ≠ .rbp → r ≠ .rcx → r ≠ .rsi → t.regs.get r = s.regs.get r

theorem replay_packet {base : Val} {s : Cpu} {kind : CopyKind} {data : ByteArray} {payload : List UInt8}
    (entry : PacketReady base s kind data payload) :
    ∃ finish, LocalPath base s finish (packetHeaderTrace base s kind ++
      copyTrace base (payloadSource s kind) (s.regs.rbp + 8#64) kind payload.length) ∧
      PacketDone base s finish kind data.toList payload := by
  have first : ∀ off < 478, ¬ContainsByte s.regs.rbp 4 (base + BitVec.ofNat 64 off) := by
    intro off ho ⟨i, hi, eq⟩
    exact entry.away off ho i (by omega) eq
  have second : ∀ off < 478, ¬ContainsByte (s.regs.rbp + 4#64) 4 (base + BitVec.ofNat 64 off) := by
    intro off ho ⟨i, hi, eq⟩
    change base + BitVec.ofNat 64 off = s.regs.rbp + BitVec.ofNat 64 4 + BitVec.ofNat 64 i at eq
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat] at eq
    exact entry.away off ho (4 + i) (by omega) eq
  have start : ∃ middle, LocalPath base s middle (packetHeaderTrace base s kind) ∧ HeaderResult base kind s middle := by
    cases kind
    · exact replay_compressed_header entry.image entry.pc entry.live first second
    · exact replay_uncompressed_header entry.image entry.pc entry.live first second
  obtain ⟨middle, firstPath, header⟩ := start
  have small : (payloadCount s kind).toNat + 4 < 2 ^ 24 := entry.length.symm ▸ entry.small
  have written := header_written header small entry.checksum
  rw [entry.length] at written
  let prefixBytes := headerBytes kind payload.length ++ Snappy.FrameCompress.checksumBytes data.toList
  have headLen : prefixBytes.length = 8 := by simp [prefixBytes]
  have source : spanBytes middle.mem middle.regs.rsi payload.length = payload := by
    rw [header.source]
    refine Eq.trans (spanBytes_eq_of_reads ?_) entry.contents
    intro i hi
    apply written.outside
    rintro ⟨j, hj, collides⟩
    exact entry.disjoint i hi j (by change j < prefixBytes.length at hj; omega) collides
  have next : CopySafe base kind middle payload.length := by
    refine ⟨header.live, header.image, by rw [header.len, entry.length], ?_, ?_, entry.wordTarget,
      entry.tailTarget, entry.doneTarget⟩
    · intro i hi j hj
      rw [header.source, header.target]
      change _ ≠ s.regs.rbp + BitVec.ofNat 64 8 + BitVec.ofNat 64 j
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact entry.disjoint i hi (8 + j) (by omega)
    · intro i hi off ho
      rw [header.target]
      change _ ≠ s.regs.rbp + BitVec.ofNat 64 8 + BitVec.ofNat 64 i
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact entry.away off ho (8 + i) (by omega)
  obtain ⟨finish, lastPath, copied⟩ := X86_64CopyPayload next header.pc
  have bytes := copied.effect.writeSpan
  rw [source, header.target] at bytes
  change WriteSpan middle.mem finish.mem (s.regs.rbp + 8#64) payload at bytes
  have transport : middle.regs.rbp = s.regs.rbp + BitVec.ofNat 64 prefixBytes.length := by rw [headLen]; exact header.target
  have bytes' : WriteSpan middle.mem finish.mem (s.regs.rbp + BitVec.ofNat 64 prefixBytes.length) payload := by
    rw [← transport, header.target]
    exact bytes
  have fit : prefixBytes.length + payload.length ≤ 2 ^ 64 := by have := entry.small; omega
  have packet := written.append bytes' fit
  rw [header.source, header.target] at lastPath
  refine ⟨finish, firstPath.append lastPath, ⟨copied.pc, copied.live, copied.loaded, ?_, ?_, ?_⟩⟩
  · rw [copied.dst, header.target]
    change s.regs.rbp + BitVec.ofNat 64 8 + BitVec.ofNat 64 payload.length = _
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  · simpa only [packetBytes, List.append_assoc] using packet
  · intro r a b c d
    exact (copied.saved r d b a c).trans (header.kept r a b c d)

end Snappy.FrameCompress.X86_64
