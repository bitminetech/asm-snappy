import SnappyProofs.FrameUncompress.X86_64StartLoop

namespace Snappy.FrameUncompress.X86_64

open Snappy.ReadLength.X86_64 (Access)

def entryEvents (start : Invocation) : List (List Access) :=
  (saveTrace start.place.code (start.place.frameStart + 112#64) ++ argumentTrace start) ++ capacityTrace start

def acceptedEvents (p : Placement) : List (List Access) :=
  [fetchEvent p.code 59 3, fetchEvent p.code 62 2]

end Snappy.FrameUncompress.X86_64
