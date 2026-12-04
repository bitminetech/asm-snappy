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

def frameRoundTrip (input framed : ByteArray) : Bool :=
  framed.size ≤ frameBound input.size &&
    match decodeFrames framed with
    | .ok output => output == input
    | .error _ => false

def encodersRoundTrip (input : ByteArray) : Bool :=
  let block := compress input
  block.size ≤ blockBound input.size &&
    matchesBytes (uncompress block (byteListHeaderSize + input.size)) input &&
    frameRoundTrip input (encodeFrames input)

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

def checkAssemblyDump (file : ByteArray) : Except String Nat :=
  (readDump.run 0).map (·.1)
where
  readDump : VectorReader Nat := do
    if (← takeBytes file 8) != "SNPDMP01".toUTF8 then throw "invalid assembly dump magic"
    let mut cases := 0
    for _ in [0:(file.size - 8) / 24] do
      if (← get) == file.size then break
      let input ← takeBlob file
      let block ← takeBlob file
      let framed ← takeBlob file
      if block.size > blockBound input.size ||
          !matchesBytes (uncompress block (byteListHeaderSize + input.size)) input then
        throw s!"assembly block {cases} differs from the EthLib reference"
      if !frameRoundTrip input framed then
        throw s!"assembly frame {cases} differs from the EthLib reference"
      cases := cases + 1
    if (← get) != file.size then throw "bytes left after the last assembly dump entry"
    return cases

def main (files : List String) : IO UInt32 := do
  if let ["--assembly-dump", path] := files then
    match checkAssemblyDump (← IO.FS.readBinFile path) with
    | .error error =>
      IO.eprintln error
      return 1
    | .ok cases =>
      IO.println s!"PASS EthLib decoded {cases} assembly blocks and {cases} assembly frames"
      return 0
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
