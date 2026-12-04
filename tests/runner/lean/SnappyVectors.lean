import SnappyReference
import EthLib.Networking.Snappy.FrameEncode

open EthLib.Networking.Snappy SnappyReference

abbrev VectorReader := StateT Nat (Except String)

def takeBytes (file : ByteArray) (count : Nat) : VectorReader ByteArray := do
  let start ← get
  let stop := start + count
  if file.size < stop then throw s!"unexpected end of vector file at byte {start}"
  set stop
  return file.extract start stop

def takeNat (file : ByteArray) : VectorReader Nat := do
  let bytes ← takeBytes file 8
  return bytes.toList.foldr (fun b n => b.toNat + 256 * n) 0

def takeBlob (file : ByteArray) : VectorReader ByteArray := do
  let size ← takeNat file
  takeBytes file size

def matchesResult (actual : Except Refusal Nat) (status size : Nat) : Bool :=
  match actual with
  | .ok n => status == 0 && n == size
  | .error refusal => refusal.status == status

def matchesBytes (actual : Except Refusal ByteArray) (expected : ByteArray) : Bool :=
  match actual with
  | .ok bytes => bytes == expected
  | .error _ => false

def encodersRoundTrip (input : ByteArray) : Bool :=
  let block := compress input
  let framed := encodeFrames input
  block.size ≤ blockBound input.size && framed.size ≤ frameBound input.size &&
    matchesBytes (uncompress block (byteListHeaderSize + input.size)) input &&
    match decodeFrames framed with
    | .ok output => output == input
    | .error _ => false

def checkCase (file : ByteArray) (kind : Nat) : VectorReader (String × Bool) := do
  let name := String.fromUTF8! (← takeBlob file)
  let input ← takeBlob file
  let passed ← match kind with
    | 1 => do
      let expected ← takeBlob file
      pure (matchesResult (getUncompressedLength input) 0 expected.size &&
        matchesBytes (uncompress input (byteListHeaderSize + expected.size)) expected)
    | 2 => do
      let status ← takeNat file
      let length ← takeNat file
      let (limit, expectedStatus) :=
        if status != 0 then (0, 2)
        else if length ≤ 64 * 2 ^ 20 then (length, 2)
        else (0, 1)
      pure (matchesResult (getUncompressedLength input) status length &&
        match uncompress input (byteListHeaderSize + limit) with
        | .error refusal => refusal.status == expectedStatus
        | .ok _ => false)
    | 3 => do
      let length ← takeNat file
      let consumed ← takeNat file
      let expected ← takeBlob file
      pure (match frameUncompress input length (byteListHeaderSize + length) with
        | .ok (output, used) => output == expected && used == consumed
        | .error _ => false)
    | 4 => do
      let length ← takeNat file
      let status ← takeNat file
      pure (match frameUncompress input length (byteListHeaderSize + length) with
        | .error refusal => refusal.status == status
        | .ok _ => false)
    | 5 => pure (encodersRoundTrip input)
    | _ => throw s!"unknown vector kind {kind}"
  return (name, passed)

def checkFile (file : ByteArray) : Except String (Nat × Array String) := do
  let ((cases, failures), _) ← (readCases file).run 0
  return (cases, failures)
where
  readCases (file : ByteArray) : VectorReader (Nat × Array String) := do
    if (← takeBytes file 8) != "SNPVEC01".toUTF8 then throw "invalid vector file magic"
    let kind ← takeNat file
    let cases ← takeNat file
    let mut failures := #[]
    for _ in [0:cases] do
      let (name, passed) ← checkCase file kind
      if !passed then failures := failures.push name
    if (← get) != file.size then throw "bytes left after the last vector"
    return (cases, failures)

def main (files : List String) : IO UInt32 := do
  if files.isEmpty then
    IO.eprintln "usage: snappy-reference-vectors VECTOR_FILE ..."
    return 2
  let mut failed := false
  for path in files do
    let file ← IO.FS.readBinFile path
    match checkFile file with
    | .error error =>
      IO.eprintln s!"{path}: {error}"
      failed := true
    | .ok (cases, failures) =>
      for name in failures.toList.take 10 do
        IO.eprintln s!"{path}: {name} disagrees with the EthLib-backed reference"
      IO.println s!"{path}: {cases} cases, {failures.size} failed"
      failed := failed || !failures.isEmpty
  return if failed then 1 else 0
