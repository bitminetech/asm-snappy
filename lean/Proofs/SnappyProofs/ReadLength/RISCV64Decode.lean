import LeanRV64D.InstsEnd
import SnappyModels.ReadLength

noncomputable section

namespace Snappy.ReadLength.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

def decoderState : SequentialState RegisterType trivialChoiceSource :=
  let state : SequentialState RegisterType trivialChoiceSource := default
  { state with regs := state.regs
      |>.insert .misa 0x800000000014112d
      |>.insert .cur_privilege .Machine
      |>.insert .mseccfg 0 }

private def decode16 (state : SequentialState RegisterType trivialChoiceSource) (word : BitVec 16) :
    Option instruction :=
  match (encdec_compressed_backwards word).run state with
  | .ok value _ => some value
  | .error _ _ => none

private def decode32 (state : SequentialState RegisterType trivialChoiceSource) (word : BitVec 32) :
    Option instruction :=
  match (encdec_backwards word).run state with
  | .ok value _ => some value
  | .error _ _ => none

def decode (state : SequentialState RegisterType trivialChoiceSource) (code : List UInt8) :
    Option instruction :=
  match code with
  | [a, b] => decode16 state (b.toBitVec ++ a.toBitVec)
  | [a, b, c, d] => decode32 state (d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec)
  | _ => none

/-- Exact decoded operands and branch displacements for the linked leaf. -/
def instructions : List instruction := [
  .C_LD (0, .Cregidx 2, .Cregidx 4),
  .C_LD (1, .Cregidx 2, .Cregidx 5),
  .C_LI (0, .Regidx 14), .C_LI (0, .Regidx 15), .C_LI (0, .Regidx 16),
  .BTYPE (60, .Regidx 13, .Regidx 16, .BGEU),
  .RTYPE (.Regidx 16, .Regidx 12, .Regidx 5, .ADD),
  .LOAD (0, .Regidx 5, .Regidx 17, true, 1),
  .C_ADDI (1, .Regidx 16), .C_LI (28, .Regidx 5),
  .BTYPE (10, .Regidx 5, .Regidx 15, .BNE), .C_LI (16, .Regidx 5),
  .BTYPE (38, .Regidx 5, .Regidx 17, .BGEU),
  .ITYPE (127, .Regidx 17, .Regidx 5, .ANDI),
  .RTYPE (.Regidx 15, .Regidx 5, .Regidx 5, .SLL),
  .RTYPE (.Regidx 5, .Regidx 14, .Regidx 14, .OR),
  .ITYPE (128, .Regidx 0, .Regidx 6, .ADDI),
  .BTYPE (8, .Regidx 6, .Regidx 17, .BLTU),
  .C_ADDI (7, .Regidx 15), .C_J (-24),
  .C_SD (0, .Cregidx 3, .Cregidx 6), .STORE (8, .Regidx 16, .Regidx 11, 8),
  .C_LI (0, .Regidx 10), .C_JR (.Regidx 1), .C_LI (2, .Regidx 10), .C_JR (.Regidx 1)
]

abbrev Machine := SequentialState RegisterType trivialChoiceSource

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

private theorem run_readRegister (m : Machine) (r : Register) (v : RegisterType r)
    (h : m.regs.get? r = some v) : (LeanRV64D.readReg r).run m = .ok v m := by
  unfold LeanRV64D.readReg PreSail.readReg
  rw [run_bind]
  have getState : (get : SailM Machine).run m = .ok m m := rfl
  rw [getState]
  simp only
  rw [h]
  rfl

private theorem zca (s : Machine) (misa : s.regs.get? .misa = some 0x800000000014112d) :
    (currentlyEnabled .Ext_Zca).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_bind, run_pure]
  rw [run_readRegister s .misa _ misa]
  rfl

private theorem pause (s : Machine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

private theorem zicfilp (s : Machine) (priv : s.regs.get? .cur_privilege = some .Machine)
    (sec : s.regs.get? .mseccfg = some 0) :
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s := by
  simp only [currentlyEnabled, hartSupports, run_bind, run_pure]
  rw [run_readRegister s .cur_privilege _ priv]
  simp only [get_xLPE, run_bind, run_pure]
  rw [run_readRegister s .mseccfg _ sec]
  rfl

private theorem run_decode_register (word : BitVec 5) (s : Machine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

structure Profile (s : Machine) : Prop where
  misa : s.regs.get? .misa = some 0x800000000014112d
  privilege : s.regs.get? .cur_privilege = some .Machine
  security : s.regs.get? .mseccfg = some 0

theorem decoder_profile : Profile decoderState where
  misa := by
    have hsec : Register.mseccfg ≠ .misa := by decide
    have hpriv : Register.cur_privilege ≠ .misa := by decide
    simp [decoderState, Std.ExtDHashMap.get?_insert, hsec, hpriv]
  privilege := by
    have hsec : Register.mseccfg ≠ .cur_privilege := by decide
    simp [decoderState, Std.ExtDHashMap.get?_insert, hsec]
  security := by simp [decoderState]

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

theorem decodeSite0 (s : Machine) (h : Profile s) :
    (encdec_compressed_backwards 0x6110#16).run s = .ok instructions[0]! s := by
  simp (config := {decide := true}) only [encdec_compressed_backwards, ↓run_bind, ↓run_pure,
    zca s h.misa, ↓reduceIte]
  rfl

theorem decodeSite1 (s : Machine) (h : Profile s) :
    (encdec_compressed_backwards 0x6514#16).run s = .ok instructions[1]! s := by
  simp (config := {decide := true}) only [encdec_compressed_backwards, ↓run_bind, ↓run_pure,
    zca s h.misa, ↓reduceIte]
  rfl

theorem decodeSite2 (s : Machine) (h : Profile s) :
    (encdec_compressed_backwards 0x4701#16).run s = .ok instructions[2]! s := by
  simp (config := {decide := true}) only [encdec_compressed_backwards, ↓run_bind, ↓run_pure,
    zca s h.misa, run_decode_register, ↓reduceIte]
  rfl

theorem decodeSite3 (s : Machine) (h : Profile s) :
    (encdec_compressed_backwards 0x4781#16).run s = .ok instructions[3]! s := by
  simp (config := {decide := true}) only [encdec_compressed_backwards, ↓run_bind, ↓run_pure,
    zca s h.misa, run_decode_register, ↓reduceIte]
  rfl

theorem decodeSite4 (s : Machine) (h : Profile s) :
    (encdec_compressed_backwards 0x4801#16).run s = .ok instructions[4]! s := by
  simp (config := {decide := true}) only [encdec_compressed_backwards, ↓run_bind, ↓run_pure,
    zca s h.misa, run_decode_register, ↓reduceIte]
  rfl

theorem decodeSite5 (s : Machine) (h : Profile s) :
    (encdec_backwards 0x02d87e63#32).run s = .ok instructions[5]! s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    pause s, zicfilp s h.privilege h.security, run_decode_register, ↓reduceIte]
  rfl

theorem decodeSite6 (s : Machine) (h : Profile s) :
    (encdec_backwards 0x010602b3#32).run s = .ok instructions[6]! s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    pause s, zicfilp s h.privilege h.security, run_decode_register, ↓reduceIte]
  rfl

theorem decodeSite7 (s : Machine) (h : Profile s) :
    (encdec_backwards 0x0002c883#32).run s = .ok instructions[7]! s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    pause s, zicfilp s h.privilege h.security, run_decode_register, ↓reduceIte]
  rfl

theorem decodeSite8 (s : Machine) (h : Profile s) :
    (encdec_compressed_backwards 0x0805#16).run s = .ok instructions[8]! s := by
  simp (config := {decide := true}) only [encdec_compressed_backwards, ↓run_bind, ↓run_pure,
    zca s h.misa, run_decode_register, ↓reduceIte]
  rfl

theorem decodeSite9 (s : Machine) (h : Profile s) :
    (encdec_compressed_backwards 0x42f1#16).run s = .ok instructions[9]! s := by
  simp (config := {decide := true}) only [encdec_compressed_backwards, ↓run_bind, ↓run_pure,
    zca s h.misa, run_decode_register, ↓reduceIte]
  rfl

theorem decodeSite10 (s : Machine) (h : Profile s) :
    (encdec_backwards 0x00579563#32).run s = .ok instructions[10]! s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    pause s, zicfilp s h.privilege h.security, run_decode_register, ↓reduceIte]
  rfl

theorem decodeSite11 (s : Machine) (h : Profile s) :
    (encdec_compressed_backwards 0x42c1#16).run s = .ok instructions[11]! s := by
  simp (config := {decide := true}) only [encdec_compressed_backwards, ↓run_bind, ↓run_pure,
    zca s h.misa, run_decode_register, ↓reduceIte]
  rfl

theorem decodeSite12 (s : Machine) (h : Profile s) :
    (encdec_backwards 0x0258f363#32).run s = .ok instructions[12]! s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    pause s, zicfilp s h.privilege h.security, run_decode_register, ↓reduceIte]
  rfl

theorem decodeSite13 (s : Machine) (h : Profile s) :
    (encdec_backwards 0x07f8f293#32).run s = .ok instructions[13]! s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    pause s, zicfilp s h.privilege h.security, run_decode_register, ↓reduceIte]
  rfl

theorem decodeSite14 (s : Machine) (h : Profile s) :
    (encdec_backwards 0x00f292b3#32).run s = .ok instructions[14]! s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    pause s, zicfilp s h.privilege h.security, run_decode_register, ↓reduceIte]
  rfl

theorem decodeSite15 (s : Machine) (h : Profile s) :
    (encdec_backwards 0x00576733#32).run s = .ok instructions[15]! s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    pause s, zicfilp s h.privilege h.security, run_decode_register, ↓reduceIte]
  rfl

theorem decodeSite16 (s : Machine) (h : Profile s) :
    (encdec_backwards 0x08000313#32).run s = .ok instructions[16]! s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    pause s, zicfilp s h.privilege h.security, run_decode_register, ↓reduceIte]
  rfl

theorem decodeSite17 (s : Machine) (h : Profile s) :
    (encdec_backwards 0x0068e463#32).run s = .ok instructions[17]! s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    pause s, zicfilp s h.privilege h.security, run_decode_register, ↓reduceIte]
  rfl

theorem decodeSite18 (s : Machine) (h : Profile s) :
    (encdec_compressed_backwards 0x079d#16).run s = .ok instructions[18]! s := by
  simp (config := {decide := true}) only [encdec_compressed_backwards, ↓run_bind, ↓run_pure,
    zca s h.misa, run_decode_register, ↓reduceIte]
  rfl

theorem decodeSite19 (s : Machine) (h : Profile s) :
    (encdec_compressed_backwards 0xbfc1#16).run s = .ok instructions[19]! s := by
  simp (config := {decide := true}) only [encdec_compressed_backwards, ↓run_bind, ↓run_pure,
    zca s h.misa, ↓reduceIte]
  rfl

theorem decodeSite20 (s : Machine) (h : Profile s) :
    (encdec_compressed_backwards 0xe198#16).run s = .ok instructions[20]! s := by
  simp (config := {decide := true}) only [encdec_compressed_backwards, ↓run_bind, ↓run_pure,
    zca s h.misa, ↓reduceIte]
  rfl

theorem decodeSite21 (s : Machine) (h : Profile s) :
    (encdec_backwards 0x0105b423#32).run s = .ok instructions[21]! s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    pause s, zicfilp s h.privilege h.security, run_decode_register, ↓reduceIte]
  rfl

theorem decodeSite22 (s : Machine) (h : Profile s) :
    (encdec_compressed_backwards 0x4501#16).run s = .ok instructions[22]! s := by
  simp (config := {decide := true}) only [encdec_compressed_backwards, ↓run_bind, ↓run_pure,
    zca s h.misa, run_decode_register, ↓reduceIte]
  rfl

theorem decodeSite23 (s : Machine) (h : Profile s) :
    (encdec_compressed_backwards 0x8082#16).run s = .ok instructions[23]! s := by
  simp (config := {decide := true}) only [encdec_compressed_backwards, ↓run_bind, ↓run_pure,
    zca s h.misa, run_decode_register, ↓reduceIte]
  rfl

theorem decodeSite24 (s : Machine) (h : Profile s) :
    (encdec_compressed_backwards 0x4509#16).run s = .ok instructions[24]! s := by
  simp (config := {decide := true}) only [encdec_compressed_backwards, ↓run_bind, ↓run_pure,
    zca s h.misa, run_decode_register, ↓reduceIte]
  rfl

theorem decodeSite25 (s : Machine) (h : Profile s) :
    (encdec_compressed_backwards 0x8082#16).run s = .ok instructions[25]! s := by
  simp (config := {decide := true}) only [encdec_compressed_backwards, ↓run_bind, ↓run_pure,
    zca s h.misa, run_decode_register, ↓reduceIte]
  rfl

/-- Every linked instruction decodes under the required CSR profile.
The pinned Sail decoder preserves the input state at each site. -/
theorem decode_image (s : Machine) (profile : Profile s) :
    Image.riscv64Instructions.map (decode s) = instructions.map some := by
  change [
    decode16 s 0x6110#16, decode16 s 0x6514#16, decode16 s 0x4701#16, decode16 s 0x4781#16,
    decode16 s 0x4801#16, decode32 s 0x02d87e63#32, decode32 s 0x010602b3#32, decode32 s 0x0002c883#32,
    decode16 s 0x0805#16, decode16 s 0x42f1#16, decode32 s 0x00579563#32, decode16 s 0x42c1#16,
    decode32 s 0x0258f363#32, decode32 s 0x07f8f293#32, decode32 s 0x00f292b3#32, decode32 s 0x00576733#32,
    decode32 s 0x08000313#32, decode32 s 0x0068e463#32, decode16 s 0x079d#16, decode16 s 0xbfc1#16,
    decode16 s 0xe198#16, decode32 s 0x0105b423#32, decode16 s 0x4501#16, decode16 s 0x8082#16,
    decode16 s 0x4509#16, decode16 s 0x8082#16
  ] = _
  simp only [decode16, decode32,
    decodeSite0 s profile, decodeSite1 s profile, decodeSite2 s profile, decodeSite3 s profile,
    decodeSite4 s profile, decodeSite5 s profile, decodeSite6 s profile, decodeSite7 s profile,
    decodeSite8 s profile, decodeSite9 s profile, decodeSite10 s profile, decodeSite11 s profile,
    decodeSite12 s profile, decodeSite13 s profile, decodeSite14 s profile, decodeSite15 s profile,
    decodeSite16 s profile, decodeSite17 s profile, decodeSite18 s profile, decodeSite19 s profile,
    decodeSite20 s profile, decodeSite21 s profile, decodeSite22 s profile, decodeSite23 s profile,
    decodeSite24 s profile]
  rfl

end Snappy.ReadLength.RISCV64
