import SnappyProofs.FrameCompress.ARM64Path

namespace Snappy.FrameCompress.ARM64

open Arm64
open Snappy.UncompressBlock.ARM64 (Access)

namespace Schedule

def fetch (base : Addr) (offset : Nat) : Access :=
  ⟨.fetch, base + BitVec.ofNat 64 offset, 4⟩

def read (address : Addr) (bytes : Nat) : Access := ⟨.read, address, bytes⟩
def write (address : Addr) (bytes : Nat) : Access := ⟨.write, address, bytes⟩

def savePair (base : Addr) (site : Nat) (frame : Addr) (offset : Nat) : List Access :=
  [fetch base (4 * site), write (frame + BitVec.ofNat 64 offset) 8,
    write (frame + BitVec.ofNat 64 offset + 8#64) 8]

def preserved (base frame : Addr) : List Access :=
  [2, 3, 4, 5, 6].flatMap fun site => savePair base site frame (16 * (site - 1))

def prologue (base frame : Addr) : List Access :=
  savePair base 0 frame 0 ++ [fetch base 4] ++ preserved base frame

def restorePair (base : Addr) (site : Nat) (frame : Addr) (offset : Nat) : List Access :=
  [fetch base (4 * site), read (frame + BitVec.ofNat 64 offset) 8,
    read (frame + BitVec.ofNat 64 offset + 8#64) 8]

def restorePreserved (base frame : Addr) : List Access :=
  [113, 114, 115, 116, 117].flatMap fun site => restorePair base site frame (16 * (118 - site))

def epilogue (base frame : Addr) : List Access :=
  restorePreserved base frame ++ restorePair base 118 frame 0 ++ [fetch base 476]

def input (base header : Addr) : List Access :=
  [fetch base 28, read (header + 8#64) 8, fetch base 32, fetch base 36,
    read (header + 16#64) 8, fetch base 40, fetch base 44]

def scratch (base header : Addr) : List Access :=
  [fetch base 48, read header 8, fetch base 52, fetch base 56, fetch base 60, fetch base 64]

def output (base header : Addr) (short : Bool) : List Access :=
  [fetch base 68, fetch base 72, fetch base 76, fetch base 80, fetch base 84, fetch base 88,
    read header 8, fetch base 92, fetch base 96] ++
    if short then [] else [fetch base 100, fetch base 104]

def control (base : Addr) (offsets : List Nat) : List Access := offsets.map (fetch base)

def chunkGate (base : Addr) (finished : Bool) : List Access :=
  if finished then control base [152, 156] else control base [152, 156, 160, 164, 168, 172]

def identifier (base out : Addr) : List Access :=
  control base [108, 112, 116, 120, 124, 128] ++
    [write out 8, fetch base 132, fetch base 136, write (out + 8#64) 2] ++
    control base [140, 144, 148]

def checksumCall (base frame : Addr) : List Access :=
  [fetch base 176] ++ savePair base 45 frame 96 ++ control base [184, 188, 192]

def varintLast (base cursor : Addr) : List Access :=
  [fetch base 228, write cursor 1]

def varintMore (base cursor : Addr) : List Access :=
  [fetch base 212, fetch base 216, write cursor 1, fetch base 220, fetch base 224]

def varint (base cursor : Addr) (remaining : Nat) : Nat → List Access
  | 0 => []
  | fuel + 1 =>
    control base [204, 208] ++
      if remaining < 128 then varintLast base cursor
      else varintMore base cursor ++ varint base (cursor + 1#64) (remaining / 128) fuel

def transfer (base : Addr) (site bytes : Nat) (source out : Addr) : List Access :=
  [fetch base site, read source bytes, fetch base (site + 4), write out bytes]

def encoder (base frame cursor : Addr) (width : Nat) : List Access :=
  control base [196, 200] ++ varint base cursor width 3 ++
    [fetch base 232, write (frame + 120#64) 8] ++ control base [236, 240, 244, 248]

def publish (base out : Addr) : List Access :=
  control base [424, 428, 432, 436] ++ [write (out + 8#64) 8, write (out + 16#64) 8] ++
    control base [440, 444]

def representation (base frame : Addr) : List Access :=
  [fetch base 252, read (frame + 120#64) 8, fetch base 256, fetch base 260,
    fetch base 264, read (frame + 112#64) 4, fetch base 268, fetch base 272]

def tag (base : Addr) (raw : Bool) : List Access :=
  control base (if raw then [344, 348, 352] else [276, 280])

def chunkStores (base out : Addr) (raw : Bool) : List Access :=
  [fetch base (if raw then 356 else 284), write out 4,
    fetch base (if raw then 360 else 288), write (out + 4#64) 4]

def copySetup (base : Addr) (raw : Bool) : List Access :=
  control base (if raw then [364, 368] else [292])

def emitChunk (base out : Addr) (raw : Bool) : List Access :=
  tag base raw ++ chunkStores base out raw ++ copySetup base raw

end Schedule

end Snappy.FrameCompress.ARM64
