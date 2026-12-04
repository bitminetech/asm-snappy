import SnappyProofs.Compress.ARM64Machine

namespace Snappy.Compress.ARM64

open Arm64

def fetchAt (base : Addr) (offset : Nat) : Access :=
  ⟨.fetch, base + BitVec.ofNat 64 offset, 4⟩

def fetches (base : Addr) (offsets : List Nat) : List Access :=
  offsets.map (fetchAt base)

def readsAt (address : Addr) (width : Nat) : Access := ⟨.read, address, width⟩
def writesAt (address : Addr) (width : Nat) : Access := ⟨.write, address, width⟩

def stackPrelude (base sp : Addr) : List Access :=
  let frame := sp - 128#64
  [fetchAt base 0, writesAt frame 8, writesAt (frame + 8#64) 8, fetchAt base 4] ++
    [2, 3, 4, 5, 6].flatMap fun site =>
      [fetchAt base (4 * site), writesAt (frame + BitVec.ofNat 64 (16 * (site - 1))) 8,
        writesAt (frame + BitVec.ofNat 64 (16 * (site - 1) + 8)) 8]

def stackEpilogue (base frame : Addr) : List Access :=
  ([63, 64, 65, 66, 67, 68].flatMap fun site =>
    [fetchAt base (4 * site), readsAt (frame + BitVec.ofNat 64 (16 * (68 - site))) 8,
      readsAt (frame + BitVec.ofNat 64 (16 * (68 - site) + 8)) 8]) ++ [fetchAt base 276]

def inputSchedule (base header : Addr) : List Access :=
  [fetchAt base 28, readsAt (header + 8#64) 8, fetchAt base 32, fetchAt base 36,
    readsAt (header + 16#64) 8, fetchAt base 40, fetchAt base 44]

def scratchSchedule (base scratch : Addr) : List Access :=
  [fetchAt base 56, readsAt scratch 8, fetchAt base 60, fetchAt base 64, fetchAt base 68]

def outputSchedule (base output : Addr) : List Access :=
  [fetchAt base 100, readsAt output 8, fetchAt base 104, fetchAt base 108]

def chunkSchedule (base frame : Addr) : List Access :=
  fetches base [156, 160, 164, 168, 172, 176, 180, 184] ++
  [writesAt (frame + 104#64) 8, writesAt (frame + 112#64) 8] ++
  fetches base [188, 192, 196, 200, 204]

def publishSchedule (base frame target : Addr) : List Access :=
  [fetchAt base 212, readsAt (frame + 96#64) 8, fetchAt base 216, fetchAt base 220,
    fetchAt base 224, fetchAt base 228, writesAt (target + 8#64) 8,
    writesAt (target + 16#64) 8, fetchAt base 232, fetchAt base 236]

def varintSchedule (base cursor : Addr) (groups : List UInt8) : List Access :=
  match groups with
  | [] => []
  | _ :: [] => [fetchAt base 120, fetchAt base 124, fetchAt base 144, writesAt cursor 1]
  | _ :: next :: rest =>
    [fetchAt base 120, fetchAt base 124, fetchAt base 128, fetchAt base 132, writesAt cursor 1,
      fetchAt base 136, fetchAt base 140] ++ varintSchedule base (cursor + 1#64) (next :: rest)

end Snappy.Compress.ARM64
