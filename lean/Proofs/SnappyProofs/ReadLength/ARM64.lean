import SnappyProofs.ReadLength.ARM64Loop

namespace Snappy.ReadLength.ARM64

open Arm64

/-- The decoder's entire ARM64 path up to result publication. The reference
result determines which epilogue the fetched instructions enter. -/
theorem reference_steps {base : Addr} {s : State} (input : List UInt8)
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base)
    (descriptorStart : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (descriptorCount : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true)
    (count : (s.mem.read64 (s.readReg64 .x0 + 8#64)).toNat = input.length)
    (readable : ∀ j b, input[j]? = some b →
      let address := s.mem.read64 (s.readReg64 .x0) + BitVec.ofNat 64 j
      s.mem.canRead address 1 = true ∧ s.mem.read8 address = b.toBitVec) :
    ∃ after, Path base (prologue base s.sp (s.readReg64 .x0) ++
      loopSchedule base s.sp (s.mem.read64 (s.readReg64 .x0)) 5 0 input) s after ∧
      after.mem = s.mem ∧ after.status = .Running ∧
      after.readReg64 .x1 = s.readReg64 .x1 ∧ after.sp = s.sp ∧
      after.readReg64 .lr = s.readReg64 .lr ∧
      match SnappyReference.readLength input with
      | none => after.pc = base + 88#64
      | some (value, used) => after.pc = base + 76#64 ∧
        (after.readReg64 .x4).toNat = value ∧ (after.readReg64 .x6).toNat = used := by
  have entered := enter_steps loaded running pc descriptorStart descriptorCount
  have loopPC := enter_pc pc
  have layout : loopInput (enter s) 0 input := by
    refine ⟨rfl, ?_, ?_⟩
    · change _ = 0 + input.length
      rw [Nat.zero_add]
      exact count
    · intro j b h
      change s.mem.canRead (s.mem.read64 (s.readReg64 .x0) + BitVec.ofNat 64 (0 + j)) 1 = true ∧
        s.mem.read8 (s.mem.read64 (s.readReg64 .x0) + BitVec.ofNat 64 (0 + j)) = b.toBitVec
      rw [Nat.zero_add]
      exact readable j b h
  have accZero : ((enter s).readReg64 .x4).toNat = 0 := rfl
  have accBound : ((enter s).readReg64 .x4).toNat < 2 ^ (7 * 0) := by
    rw [accZero]
    decide
  obtain ⟨after, body, frame, result⟩ :=
    loop_steps 5 (enter s) 0 input loaded running loopPC (by decide) (by decide)
      layout rfl accBound
  obtain ⟨mem, live, out, _, _, stack, link⟩ := frame
  refine ⟨after, appendPath entered body, mem, live, out, stack, link, ?_⟩
  rw [← Snappy.ReadLength.scan_result]
  change (match Snappy.ReadLength.scan 5 0 input with
    | none => after.pc = base + 88#64
    | some (value, rest) => after.pc = base + 76#64 ∧
        (after.readReg64 .x4).toNat = value ∧
        (after.readReg64 .x6).toNat = 0 + (input.length - rest.length)) at result
  cases hs : Snappy.ReadLength.scan 5 0 input with
  | none => simpa only [hs, Option.map_none] using result
  | some pair =>
    obtain ⟨n, rest⟩ := pair
    simpa only [hs, Nat.zero_add, Option.map_some] using result

/-- The output's two words occupy bytes unavailable for executable code. -/
def outputAwayFromCode (base output : Addr) : Prop :=
  ∀ (i : Fin Image.arm64Words.length) (j : Fin 4) (k : Fin 8),
    let byte := base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val
    byte ≠ output + BitVec.ofNat 64 k.val ∧
    byte ≠ (output + 8#64) + BitVec.ofNat 64 k.val

theorem outsideWord {mem : Memory} {a v p : Addr}
    (away : ∀ k : Fin 8, p ≠ a + BitVec.ofNat 64 k.val) :
    (mem.write64 a v).cells p = mem.cells p := by
  have h0 : p ≠ a := by simpa using away ⟨0, by decide⟩
  have h1 : p ≠ a + 1#64 := away ⟨1, by decide⟩
  have h2 : p ≠ a + 2#64 := away ⟨2, by decide⟩
  have h3 : p ≠ a + 3#64 := away ⟨3, by decide⟩
  have h4 : p ≠ a + 4#64 := away ⟨4, by decide⟩
  have h5 : p ≠ a + 5#64 := away ⟨5, by decide⟩
  have h6 : p ≠ a + 6#64 := away ⟨6, by decide⟩
  have h7 : p ≠ a + 7#64 := away ⟨7, by decide⟩
  simp [Memory.write64, Memory.write8, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem outputKeepsImage {base output : Addr} {mem : Memory} (v n : Addr)
    (loaded : HasImage base mem) (separated : outputAwayFromCode base output) :
    HasImage base ((mem.write64 output v).write64 (output + 8#64) n) := by
  intro i
  let after := (mem.write64 output v).write64 (output + 8#64) n
  let pc := base + BitVec.ofNat 64 (4 * i.val)
  have kept (j : Fin 4) : after.cells (pc + BitVec.ofNat 64 j.val) =
      mem.cells (pc + BitVec.ofNat 64 j.val) := by
    rw [outsideWord (fun k => (separated i j k).2)]
    exact outsideWord (fun k => (separated i j k).1)
  have h0 : after.cells pc = mem.cells pc := by simpa using kept ⟨0, by decide⟩
  have h1 : after.cells (pc + 1#64) = mem.cells (pc + 1#64) := kept ⟨1, by decide⟩
  have h2 : after.cells (pc + 2#64) = mem.cells (pc + 2#64) := kept ⟨2, by decide⟩
  have h3 : after.cells (pc + 3#64) = mem.cells (pc + 3#64) := kept ⟨3, by decide⟩
  have ⟨align, execute, word⟩ := loaded i
  refine ⟨align, ?_, ?_⟩
  · have address2 : pc + 1#64 + 1#64 = pc + 2#64 := by rw [BitVec.add_assoc]; rfl
    have address3 : pc + 2#64 + 1#64 = pc + 3#64 := by rw [BitVec.add_assoc]; rfl
    have same : after.canExec pc 4 = mem.canExec pc 4 := by
      simp [Memory.canExec, Memory.allPerm, Memory.perm, address2, address3, h0, h1, h2, h3]
    exact same.trans execute
  · have same : after.read32 pc = mem.read32 pc := by
      simp [Memory.read32, Memory.read8, h0, h1, h2, h3]
    exact same.trans word

private theorem return_steps {base : Addr} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (ok : Bool)
    (pc : s.pc = base + (if ok then 80#64 else 88#64)) :
    ∃ final, Path base (sites base s.sp (if ok then [20, 21] else [22, 23])) s final ∧ final.mem = s.mem ∧
      final.status = .Running ∧ final.sp = s.sp ∧ final.pc = s.readReg64 .lr ∧
      final.readReg64 .x0 = (if ok then 0 else 2) := by
  cases ok
  · let marked := (s.writeReg64 .x0 2).advancePC
    have mark : Retirement base (observedSite base 22 s) s marked :=
      stepAt (s := s) (index := ⟨22, by decide⟩) (inst := .moveWide .W64 .MOVZ .x0 2 0) loaded running pc (by decide +kernel)
    have markedPC : marked.pc = base + 92#64 := by
      change s.pc + 4#64 = _
      rw [show s.pc = base + 88#64 from pc, BitVec.add_assoc]
      rfl
    let final := marked.setPC (marked.readReg64 .lr)
    have ret : Retirement base (observedSite base 23 marked) marked final :=
      stepAt (s := marked) (index := ⟨23, by decide⟩) (inst := .ret .lr) loaded running markedPC (by decide +kernel)
    exact ⟨final, .step mark (.step ret (.refl _)), rfl, running, rfl, rfl, rfl⟩
  · let marked := (s.writeReg64 .x0 0).advancePC
    have mark : Retirement base (observedSite base 20 s) s marked :=
      stepAt (s := s) (index := ⟨20, by decide⟩) (inst := .moveWide .W64 .MOVZ .x0 0 0)
        loaded running pc (by decide +kernel)
    have markedPC : marked.pc = base + 84#64 := by
      change s.pc + 4#64 = _
      rw [show s.pc = base + 80#64 from pc, BitVec.add_assoc]
      rfl
    let final := marked.setPC (marked.readReg64 .lr)
    have ret : Retirement base (observedSite base 21 marked) marked final :=
      stepAt (s := marked) (index := ⟨21, by decide⟩) (inst := .ret .lr) loaded running markedPC (by decide +kernel)
    exact ⟨final, .step mark (.step ret (.refl _)), rfl, running, rfl, rfl, rfl⟩

set_option maxHeartbeats 2000000 in
/-- Functional correctness of the loaded ARM64 leaf for every byte list,
including malformed encodings. The result records the exact output-memory
effect of the pair store, or preservation of memory on refusal. -/
theorem arm64_result {base : Addr} {s : State} (input : List UInt8)
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base)
    (descriptorStart : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (descriptorCount : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true)
    (count : (s.mem.read64 (s.readReg64 .x0 + 8#64)).toNat = input.length)
    (readable : ∀ j b, input[j]? = some b →
      let address := s.mem.read64 (s.readReg64 .x0) + BitVec.ofNat 64 j
      s.mem.canRead address 1 = true ∧ s.mem.read8 address = b.toBitVec)
    (valueWritable : s.mem.canWrite (s.readReg64 .x1) 8 = true)
    (countWritable : s.mem.canWrite (s.readReg64 .x1 + 8#64) 8 = true)
    (separated : outputAwayFromCode base (s.readReg64 .x1)) :
    ∃ final, Path base (prologue base s.sp (s.readReg64 .x0) ++
        loopSchedule base s.sp (s.mem.read64 (s.readReg64 .x0)) 5 0 input ++
        epilogue base s.sp (s.readReg64 .x1) (SnappyReference.readLength input).isSome) s final ∧ final.status = .Running ∧
      final.sp = s.sp ∧ final.pc = s.readReg64 .lr ∧
      match SnappyReference.readLength input with
      | none => final.readReg64 .x0 = 2 ∧ final.mem = s.mem
      | some (value, used) => final.readReg64 .x0 = 0 ∧
        final.mem = (s.mem.write64 (s.readReg64 .x1) (BitVec.ofNat 64 value)).write64
          (s.readReg64 .x1 + 8#64) (BitVec.ofNat 64 used) := by
  obtain ⟨after, body, mem, live, out, stack, link, result⟩ :=
    reference_steps input loaded running pc descriptorStart descriptorCount count readable
  have hasImage : HasImage base after.mem := mem ▸ loaded
  cases reference : SnappyReference.readLength input with
  | none =>
    simp only [reference] at result
    obtain ⟨final, tail, tailMem, tailLive, tailStack, tailLink, status⟩ :=
      return_steps (s := after) hasImage live false result
    rw [stack] at tail
    refine ⟨final, ?_, tailLive, tailStack.trans stack, tailLink.trans link,
      status, tailMem.trans mem⟩
    exact appendPath body tail
  | some pair =>
    obtain ⟨value, used⟩ := pair
    simp only [reference] at result
    obtain ⟨epilogue, hv, hu⟩ := result
    have valueWrite : after.mem.canWrite (after.readReg64 .x1) 8 = true := by
      rw [mem, out]
      exact valueWritable
    have countWrite : after.mem.canWrite (after.readReg64 .x1 + 8#64) 8 = true := by
      rw [mem, out]
      exact countWritable
    let written := writeLength after
    have store : Retirement base (observedSite base 19 after) after written :=
      write_length_step hasImage live epilogue valueWrite countWrite
    have writtenPC : written.pc = base + 80#64 := by
      change after.pc + 4#64 = _
      rw [epilogue, BitVec.add_assoc]
      rfl
    have codeSeparated : outputAwayFromCode base (after.readReg64 .x1) := by
      rw [out]
      exact separated
    have storedImage : HasImage base written.mem :=
      outputKeepsImage (after.readReg64 .x4) (after.readReg64 .x6) hasImage codeSeparated
    obtain ⟨final, tail, tailMem, tailLive, tailStack, tailLink, status⟩ :=
      return_steps (s := written) storedImage live true writtenPC
    have writtenStack : written.sp = s.sp := stack
    rw [writtenStack] at tail
    have storeEvent : observedSite base 19 after = site base 19 s.sp [] (pairAccess (s.readReg64 .x1)) := by
      change site base 19 after.sp [] (pairAccess (after.readReg64 .x1)) = _
      rw [stack, out]
    rw [storeEvent] at store
    refine ⟨final, appendPath body (.step store tail), tailLive, tailStack.trans stack,
      tailLink.trans link, status, ?_⟩
    have valueWord : after.readReg64 .x4 = BitVec.ofNat 64 value := by
      rw [← hv, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have usedWord : after.readReg64 .x6 = BitVec.ofNat 64 used := by
      rw [← hu, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [tailMem]
    change (after.mem.write64 (after.readReg64 .x1) (after.readReg64 .x4)).write64
      (after.readReg64 .x1 + 8#64) (after.readReg64 .x6) = _
    rw [mem, out, valueWord, usedWord]

end Snappy.ReadLength.ARM64
