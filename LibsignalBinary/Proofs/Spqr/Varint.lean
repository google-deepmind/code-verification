/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.VarintBridge -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5DecodeVarintSlowDecomp

/-!
# `prost::encoding::varint::decode_varint_slow` Verification (`LibsignalBinary.Proofs.Spqr.Varint`)

Proves `0-sorry` `AbiCallOk` contracts for
`_RINvNtNtCslxaXlBbp2xk_5prost8encoding6varint18decode_varint_slowQRShECs9vWyNfiRYgx_4spqr`
in `GeneratedLean.SpqrAtoms` via **ProofLib V5** (`ProofLib.Arm64.V5` Tier-1 `BufReaches` +
`arm64WpPromotedBlock` over `GeneratedLean.VDec.SpqrV5DecodeVarintSlowDecomp`), connected to
`CryptoVerification.LibsignalTripleRatchet.varintSlow`,
`CryptoVerification.LibsignalProtoCodec.decodeVarint` (`VarintBridge`), and
`CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.Varint

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs emp ptsTo ptsToU64
  ptsToUninit sepExists ptsTo_append ptsTo_uninit_of_full ptsToUninit_add sepConj_emp sepConj_assoc)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open CryptoVerification.LibsignalProtoCodec (decodeVarint decodeVarintAux)
open CryptoVerification.LibsignalTripleRatchet (varintSlow varintSlowAux)
open CryptoVerification.LibsignalTripleRatchet.VarintBridge (varintSlow_some_iff)
open LibsignalBinary.Generated.Spqr
  (rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint18decode_varint_slowQRShECs9vWyNfiRYgx_4spqrAtom)
open ProofLib.V4 (AllocaId CallConv Op Term V4Block V4CallSpec V4Fn Val)
open ProofLib.Arm64.V4 (Arm64AtomHints Arm64EnvCtx Arm64Loc arm64V4Arch AtomLiveVeneersLoaded
  atomLiveVeneersLoaded_of_relocs arm64AtomBridge_abiLowerSoundTermNoTpidrWith
  arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers checkArm64Atom fnUsesTlsBase
  readCallConvArgs readCallConvRets)
open ProofLib.Core.V5 (BufCell BufMem BufReaches Mem2RegPlan StepOutcome checkMem2Reg
  checkMem2Reg_empty initRegs interpBufMem planKeptRes promoteBlock_ops_empty promoteFn)
open ProofLib.Arm64.V5 (bufWitness_intro abiCallOk_of_funcIR_buf_noTpidr_conseq
  abiCallOk_of_funcIR_promoted_noTpidr abiCallOk_seam_fnSpecAt arm64WpFuncM_call
  arm64WpPromotedBlock_of_bufReaches)
open GeneratedLean.VDec.SpqrV5DecodeVarintSlowDecomp (spqrDecodeVarintSlow_cc
  spqrDecodeVarintSlow_ccEntries spqrDecodeVarintSlow_ccTable spqrDecodeVarintSlow_hints
  spqrDecodeVarintSlow_l1 spqrDecodeVarintSlow_atom_ok spqrDecodeVarintSlow_no_tpidr)

/-! ## 1. Symbol Constants & Pure Arithmetic Bridges -/

/-- Exported symbol name of `prost::encoding::varint::decode_varint_slow::<&[u8]>` in `spqr`. -/
@[expose] def spqrDecodeVarintSlowSym : String :=
  "_RINvNtNtCslxaXlBbp2xk_5prost8encoding6varint18decode_varint_slowQRShECs9vWyNfiRYgx_4spqr"

/-- External symbol name of `prost::error::DecodeError::from(DecodeErrorKind)` in `WireAtoms`. -/
@[expose] def prostDecodeErrorFromSym : String :=
  "_RNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4from"

/-- Niche discriminant `0x8000000000000001` written to `[sp]` for `DecodeErrorKind::InvalidVarint`. -/
@[expose] def invalidVarintKindWord : BitVec 64 := 0x8000000000000001#64

/-- Code atom for `prost::encoding::varint::decode_varint_slow::<&[u8]>` in `SpqrAtoms`. -/
abbrev decodeVarintSlowAtom :=
  rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint18decode_varint_slowQRShECs9vWyNfiRYgx_4spqrAtom

/-- Bit 7 of a byte is `false` iff `b.toNat ≤ 0x7f`. -/
theorem getLsbD7_eq_false_iff : ∀ b : BitVec 8, b.getLsbD 7 = false ↔ b.toNat ≤ 0x7f := by
  decide

theorem getLsbD7_eq_true_iff : ∀ b : BitVec 8, b.getLsbD 7 = true ↔ ¬ (b.toNat ≤ 0x7f) := by
  decide

/-- Equivalence between `LibsignalSpqrV1.Proto.decodeVarint` and `varintSlow`. -/
theorem protoDecodeVarint_ok_iff_varintSlow (bs : List (BitVec 8)) (val : BitVec 64) (k : Nat) :
    varintSlow bs = some (val, k) ↔
      1 ≤ k ∧ k ≤ bs.length ∧
        CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint bs = .ok (val, bs.drop k) := by
  rw [varintSlow_some_iff]
  suffices haux : ∀ (fuel idx : Nat) (acc : BitVec 64) (s : List (BitVec 8)),
      fuel + idx = 10 → idx < 10 →
      (CryptoVerification.LibsignalSpqrV1.Proto.decodeVarintAux fuel idx acc s =
        .ok (val, bs.drop k) ↔ decodeVarintAux idx acc s = some (val, bs.drop k)) by
    unfold CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint decodeVarint
    rw [show (0 : BitVec 64) = 0#64 from rfl, haux 10 0 0#64 bs rfl (by omega)]
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _; omega
  | succ f ih =>
    intro idx acc s hsum hlt
    cases s with
    | nil => simp [CryptoVerification.LibsignalSpqrV1.Proto.decodeVarintAux, decodeVarintAux]
    | cons b rest =>
      unfold CryptoVerification.LibsignalSpqrV1.Proto.decodeVarintAux decodeVarintAux
      have hmask : (0x7f#8 : BitVec 8) = 0x7F := rfl
      have hmul : idx * 7 = 7 * idx := Nat.mul_comm idx 7
      by_cases h9 : idx = 9
      · subst h9
        have hb02 : (b ≥ 0x02#8) ↔ 2 ≤ b.toNat := Iff.rfl
        simp only [beq_self_eq_true, ↓reduceIte, hb02, hmask]
        by_cases hle : b.toNat ≤ 0x7F
        · by_cases hge2 : 2 ≤ b.toNat <;> simp [hle, hge2]
        · simp [hle, show 2 ≤ b.toNat by omega]
      · have hb80 : (b < 0x80#8) ↔ b.toNat ≤ 0x7F := by change b.toNat < 128 ↔ b.toNat ≤ 127; omega
        simp only [beq_false_of_ne h9, Bool.false_eq_true, ↓reduceIte, hb80, h9, false_and, hmask, hmul]
        by_cases hle : b.toNat ≤ 0x7F
        · simp [hle]
        · simp only [hle, ↓reduceIte]; exact ih (idx + 1) _ rest (by omega) (by omega)

/-! ## 2. `AbiSpec` Definitions (`Ok` Case & Full `Result` Case) -/

/-- `16`-byte `&[u8]` slice descriptor `(ptr, len)` in memory at `sliceCellPtr`. -/
@[expose] def SliceRefOwn (sliceCellPtr dataPtr : BitVec 64) (len : Nat) : SepProp :=
  ptsToU64 sliceCellPtr .full dataPtr ∗
  ptsToU64 (sliceCellPtr + 8#64) .full (BitVec.ofNat 64 len)

/-- Abstract error-allocation contract for `prost::error::DecodeError::from(DecodeErrorKind)`:
given a 48-byte `DecodeErrorKind` buffer at `kindPtr` (`rb.x0 = kindPtr`), transforms `errPre`
into `errPost kindBytes rb'.x0` while preserving `ptsTo kindPtr .full kindBytes`. -/
@[expose] def prostErrFromCallSpec (kindPtr : BitVec 64) (kindBytes : List (BitVec 8))
    (errStackNeed : Nat) (errPre : SepProp)
    (errPost : List (BitVec 8) → BitVec 64 → SepProp) : AbiSpec where
  stackNeed := errStackNeed
  pre := fun rb =>
    ⌜rb.x0 = kindPtr ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ kindBytes.length = 48⌝ ∗
    ptsTo kindPtr .full kindBytes ∗
    errPre
  post := fun _ rb' =>
    ptsTo kindPtr .full kindBytes ∗
    errPost kindBytes rb'.x0

/-- Postcondition of `decode_varint_slow` matching `varintSlow bs`:
- on `some (val, k)`: `x0 = 0`, `x1 = val`, `k` bytes consumed from `[sliceCellPtr]`, `errPre` untouched;
- on `none`: `x0 = 1`, `x1 = errBoxPtr`, `min 10 bs.length` bytes consumed, and `errPost` holds on a
  48-byte `InvalidVarint` (`0x8000000000000001`) buffer. -/
@[expose] def DecodeVarintSlowPost (outerPtr sliceCellPtr dataPtr : BitVec 64)
    (dqOuter dqData : Dfrac) (bs : List (BitVec 8))
    (errPre : SepProp) (errPost : List (BitVec 8) → BitVec 64 → SepProp)
    (rb' : MachineRegs) : SepProp :=
  match varintSlow bs with
  | some (val, k) =>
    ⌜rb'.x0 = 0#64 ∧ rb'.x1 = val⌝ ∗
    ptsToU64 outerPtr dqOuter sliceCellPtr ∗
    SliceRefOwn sliceCellPtr (dataPtr + BitVec.ofNat 64 k) (bs.length - k) ∗
    ptsTo dataPtr dqData bs ∗
    errPre
  | none =>
    ptsToU64 outerPtr dqOuter sliceCellPtr ∗
    SliceRefOwn sliceCellPtr
      (dataPtr + BitVec.ofNat 64 (min 10 bs.length))
      (bs.length - min 10 bs.length) ∗
    ptsTo dataPtr dqData bs ∗
    sepExists fun padBs : List (BitVec 8) =>
      ⌜rb'.x0 = 1#64 ∧ padBs.length = 40⌝ ∗
      errPost (leBytes64 invalidVarintKindWord ++ padBs) rb'.x1

/-- Full `Result<u64, DecodeError>` AAPCS64 contract for
`prost::encoding::varint::decode_varint_slow::<&[u8]>`. -/
@[expose] def decodeVarintSlowSpec (outerPtr sliceCellPtr dataPtr : BitVec 64)
    (dqOuter dqData : Dfrac) (bs : List (BitVec 8))
    (errStackNeed : Nat) (errPre : SepProp)
    (errPost : List (BitVec 8) → BitVec 64 → SepProp) : AbiSpec where
  stackNeed := 64 + errStackNeed
  pre := fun rb =>
    ⌜rb.x0 = outerPtr ∧
      bs.length < 2 ^ 64 ∧
      dataPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsToU64 outerPtr dqOuter sliceCellPtr ∗
    SliceRefOwn sliceCellPtr dataPtr bs.length ∗
    ptsTo dataPtr dqData bs ∗
    errPre
  post := fun _ rb' =>
    DecodeVarintSlowPost outerPtr sliceCellPtr dataPtr dqOuter dqData bs errPre errPost rb'

/-- Pure `Ok` AAPCS64 contract for `prost::encoding::varint::decode_varint_slow::<&[u8]>`
(zero `DecodeError::from` call or heap requirements when `varintSlow bs = some (val, k)`). -/
@[expose] def decodeVarintSlowSomeSpec (outerPtr sliceCellPtr dataPtr : BitVec 64)
    (dqOuter dqData : Dfrac) (bs : List (BitVec 8)) (val : BitVec 64) (k : Nat) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜rb.x0 = outerPtr ∧
      bs.length < 2 ^ 64 ∧
      dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      varintSlow bs = some (val, k)⌝ ∗
    ptsToU64 outerPtr dqOuter sliceCellPtr ∗
    SliceRefOwn sliceCellPtr dataPtr bs.length ∗
    ptsTo dataPtr dqData bs
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64 ∧ rb'.x1 = val⌝ ∗
    ptsToU64 outerPtr dqOuter sliceCellPtr ∗
    SliceRefOwn sliceCellPtr (dataPtr + BitVec.ofNat 64 k) (bs.length - k) ∗
    ptsTo dataPtr dqData bs

/-! ## 3. Pure Helpers & ProofLib V5 Tier-1 `BufReaches` Proof -/

private def varintState (outerPtr sliceCellPtr dataPtr : BitVec 64)
    (dqOuter dqData : Dfrac) (bs : List (BitVec 8)) (k : Nat) : SepProp :=
  ptsToU64 outerPtr dqOuter sliceCellPtr ∗
  SliceRefOwn sliceCellPtr (dataPtr + BitVec.ofNat 64 k) (bs.length - k) ∗
  ptsTo dataPtr dqData bs

private def varintBufMem (outerPtr sliceCellPtr dataPtr : BitVec 64)
    (dqOuter dqData : Dfrac) (bs : List (BitVec 8)) (k : Nat) : BufMem :=
  [ .init outerPtr dqOuter (leBytes64 sliceCellPtr),
    .init sliceCellPtr .full (leBytes64 (dataPtr + BitVec.ofNat 64 k)),
    .init (sliceCellPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (bs.length - k))),
    .init dataPtr dqData bs ]

private def varintStop (outerPtr sliceCellPtr dataPtr : BitVec 64)
    (dqOuter dqData : Dfrac) (bs : List (BitVec 8)) : StepOutcome → BufMem → Prop :=
  match varintSlow bs with
  | some (val, k) => fun out m =>
      (∃ nrs, out = .ret [.int .w64 0#64, .int .w64 val] nrs) ∧
      m = varintBufMem outerPtr sliceCellPtr dataPtr dqOuter dqData bs k
  | none => fun out m =>
      (∃ x nrs, out = .jump 4 [.int .w64 x] nrs) ∧
      m = varintBufMem outerPtr sliceCellPtr dataPtr dqOuter dqData bs (min 10 bs.length)

private def hintsDead4 : Arm64AtomHints :=
  { spqrDecodeVarintSlow_hints with
    callees := [],
    blocks := spqrDecodeVarintSlow_hints.blocks.mapIdx fun i b =>
      if i == 4 then { b with dead := true } else b }

private def fnDead4 : V4Fn :=
  { spqrDecodeVarintSlow_l1 with
    blocks := spqrDecodeVarintSlow_l1.blocks.set 4
      { params := [(.int .w64)], ops := [], term := .unreachable } }

private theorem fnDead4_atom_ok :
    checkArm64Atom decodeVarintSlowAtom spqrDecodeVarintSlow_ccTable hintsDead4 fnDead4 = true := by
  decide +kernel

private theorem fnDead4_no_tls : fnUsesTlsBase fnDead4 = false := by decide +kernel

private def planKeepAlloca0 : Mem2RegPlan :=
  { fields := [], kept := [⟨0, 0, 48⟩], retArities := [], entryAbs := [] }

private theorem planKeepAlloca0_ok :
    checkMem2Reg spqrDecodeVarintSlow_l1 planKeepAlloca0 = true := by decide

private theorem bv_b0_mask7 : ∀ b : BitVec 8,
    b.zeroExtend 64 &&& 127#64 = (b &&& 0x7f#8).zeroExtend 64 := by decide
private theorem bv_b0_bit7 : ∀ b : BitVec 8,
    ((b.zeroExtend 64 &&& 128#64) != 0#64) = true ↔ ¬ (b.toNat ≤ 0x7f) := by decide
private theorem bv_s32_mask7 : ∀ b : BitVec 8,
    (b.signExtend 32 &&& 127#32).zeroExtend 64 = (b &&& 0x7f#8).zeroExtend 64 := by decide
private theorem bv_s32_bit31_zero : ∀ b : BitVec 8,
    (((b.signExtend 32).zeroExtend 64 &&& 2147483648#64) == 0#64) = true ↔ b.toNat ≤ 0x7f := by decide
private theorem bv_s64_bit63 : ∀ b : BitVec 8,
    ((b.signExtend 64 &&& 9223372036854775808#64) != 0#64) = true ↔ ¬ (b.toNat ≤ 0x7f) := by decide
private theorem bv_s64_hi1_iff : ∀ b : BitVec 8, b.toNat ≤ 0x7f →
    ((BitVec.ule 1#32 ((b.signExtend 64).truncate 32) &&
      !(((b.signExtend 64).truncate 32 - 1#32) == 0#32)) = true ↔ 2 ≤ b.toNat) := by decide
private theorem bv_b9_shl63 {b : BitVec 8} (hle : b.toNat ≤ 1) :
    b.signExtend 64 <<< 63 = (b &&& 0x7f#8).zeroExtend 64 <<< 63 := by revert b hle; decide

private theorem bv64_ofNat_sub {n k : Nat} (hle : k ≤ n) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 k = BitVec.ofNat 64 (n - k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp [BitVec.toNat_ofNat]; omega))]
  simp [BitVec.toNat_ofNat]; omega

private theorem bv64_sub_eq_zero_iff {n k : Nat} (hn : n < 2 ^ 64) (hk : k < 2 ^ 64) :
    ((BitVec.ofNat 64 n - BitVec.ofNat 64 k) == 0#64) = true ↔ n = k := by
  simp only [beq_iff_eq]
  refine ⟨fun h => ?_, fun h => by subst h; simp⟩
  have h1 := congrArg BitVec.toNat
    (by rw [← BitVec.sub_add_cancel (BitVec.ofNat 64 n) (BitVec.ofNat 64 k), h, BitVec.zero_add] :
      BitVec.ofNat 64 n = BitVec.ofNat 64 k)
  simp [BitVec.toNat_ofNat] at h1; omega

private theorem bv64_ofNat_eq_zero_iff {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = true ↔ n = 0 := by
  simpa using bv64_sub_eq_zero_iff hn (by decide : 0 < 2 ^ 64)

private theorem drop_take_cons {bs : List (BitVec 8)} {k : Nat} (hk : k < bs.length) (h10 : k < 10) :
    (bs.drop k).take (10 - k) = bs[k] :: (bs.drop (k + 1)).take (10 - (k + 1)) := by
  rw [List.drop_eq_getElem_cons hk, show 10 - k = (10 - (k + 1)) + 1 by omega, List.take_succ_cons]

private theorem bufCell_read_u64 (p w : BitVec 64) (dq : Dfrac) :
    (BufCell.init p dq (leBytes64 w)).read p .w64 = some (.int .w64 w) := by
  rw [BufCell.read_init_zero p dq (leBytes64 w) .w64 (by simp) (by simp),
    List.take_of_length_le (by simp), ← ProofLib.V4.Tactics.val_encodeLE_w64,
    ProofLib.V4.Val.decodeLE_encodeLE .w64 rfl]

private theorem bufCell_read_u8 (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (k : Nat)
    (hBound : bs.length ≤ 2 ^ 64) (hk : k < bs.length) :
    (BufCell.init p dq bs).read (p + BitVec.ofNat 64 k) .w8 = some (.int .w8 (bs[k]'hk)) := by
  rw [BufCell.read_init_at p dq bs k .w8 hBound (by show k + 1 ≤ bs.length; omega)]
  dsimp only [ProofLib.V4.MemW.bytes]; rw [List.drop_eq_getElem_cons hk]; rfl

private theorem bufCell_write_u64 (p old new : BitVec 64) :
    (BufCell.init p .full (leBytes64 old)).write p .w64 (.int .w64 new) =
      some [.init p .full (leBytes64 new)] := by
  rw [BufCell.write_init_zero p (leBytes64 old) .w64 (.int .w64 new) (by simp) (by simp),
    ProofLib.V4.Tactics.val_encodeLE_w64]
  simp [ProofLib.Core.V5.updateBytes, leBytes64]

/-- Shared L1 block template for stages `k = 2..9` length checks (`blocks[2*k + 2]`). -/
private def stageChkBlk (k nextBlk : Nat) : V4Block :=
  { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
    ops := [
      Op.pure (.const .w64 (BitVec.ofNat 64 k)) [], Op.pure (.bin .sub .w64) [2, 0],
      Op.pure (.const .w64 (0#64)) [], Op.pure (.cmp .slt .w64) [1, 0],
      Op.pure (.cmp .eq .w64) [2, 1], Op.pure (.cmp .uge .w64) [6, 4],
      Op.pure (.ovf .subS .w64) [7, 5] ],
    term := Term.condBr 2 4 [10] nextBlk [10, 9, 8, 7] }

/-- Shared L1 block template for stages `k = 1..8` byte decode (`blocks[2*k + 3]`). -/
private def stageBodyBlk (k nextBlk : Nat) : V4Block :=
  { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64)],
    ops := [
      Op.pure (.const .w64 (BitVec.ofNat 64 k)) [], Op.pure (.bin .add .w64) [1, 0],
      Op.load .w8 0, Op.pure (.sext .w8 .w32) [0], Op.pure (.zext .w32 .w64) [0],
      Op.pure (.const .w64 (BitVec.ofNat 64 (k + 1))) [], Op.pure (.bin .add .w64) [6, 0],
      Op.pure (.const .w64 (BitVec.ofNat 64 (k + 1))) [], Op.pure (.bin .sub .w64) [9, 0],
      Op.store .w64 11 2, Op.pure (.const .w64 (8#64)) [], Op.pure (.bin .add .w64) [12, 0],
      Op.store .w64 0 2, Op.pure (.trunc .w64 .w32) [6], Op.pure (.const .w32 (127#32)) [],
      Op.pure (.bin .and .w32) [1, 0], Op.pure (.zext .w32 .w64) [0],
      Op.pure (.const .w64 (BitVec.ofNat 64 (7 * k))) [], Op.pure (.bin .shl .w64) [1, 0],
      Op.pure (.bin .or .w64) [20, 0], Op.pure (.const .w64 (2147483648#64)) [],
      Op.pure (.bin .and .w64) [14, 0], Op.pure (.const .w64 (0#64)) [],
      Op.pure (.cmp .eq .w64) [1, 0] ],
    term := Term.condBr 0 2 [4] nextBlk [4, 24, 23, 22] }

private theorem blocks_stageChk {k : Nat} (hk1 : 2 ≤ k) (hk2 : k ≤ 9) :
    spqrDecodeVarintSlow_l1.blocks[2 * k + 2]? = some (stageChkBlk k (2 * k + 3)) := by
  match k with | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl | 0 | 1 | _ + 10 => omega

private theorem blocks_stageBody {k : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ 8) :
    spqrDecodeVarintSlow_l1.blocks[2 * k + 3]? = some (stageBodyBlk k (2 * k + 4)) := by
  match k with | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl | 0 | _ + 9 => omega

private theorem decode_varint_slow_bufReaches
    (fn : V4Fn) (plan : Mem2RegPlan) (symAddr : ProofLib.V4.SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (tls outerPtr sliceCellPtr dataPtr a1 : BitVec 64)
    (dqOuter dqData : Dfrac) (bs : List (BitVec 8))
    (hFields : plan.fields = []) (hRet : plan.retArities = []) (hbs_lt : bs.length < 2 ^ 64)
    (hblks : ∀ b, b ≠ 4 → fn.blocks[b]? = spqrDecodeVarintSlow_l1.blocks[b]?) :
    BufReaches (promoteFn fn plan) symAddr ab tls
      (varintStop outerPtr sliceCellPtr dataPtr dqOuter dqData bs)
      0 [.int .w64 outerPtr, .int .w64 a1] (initRegs plan)
      (varintBufMem outerPtr sliceCellPtr dataPtr dqOuter dqData bs 0) := by
  let rs := initRegs plan
  let Stop := varintStop outerPtr sliceCellPtr dataPtr dqOuter dqData bs
  let mem := varintBufMem outerPtr sliceCellPtr dataPtr dqOuter dqData bs
  let R := BufReaches (promoteFn fn plan) symAddr ab tls Stop
  let args (acc : BitVec 64) : List Val :=
    [.int .w64 acc, .int .w64 sliceCellPtr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 dataPtr]
  have hbs_le : bs.length ≤ 2 ^ 64 := Nat.le_of_lt hbs_lt
  have hstop : ∀ (x : BitVec 64) (k : Nat) (m : BufMem),
      varintSlow bs = none → min 10 bs.length = k → m = mem k → R 4 [.int .w64 x] rs m := by
    intro x k m hnone hmin hm
    apply BufReaches.done; dsimp only [Stop, varintStop]; rw [hnone, hmin]; exact ⟨⟨x, rs, rfl⟩, hm⟩
  have hblk2 : ∀ (val : BitVec 64) (k : Nat) (m : BufMem),
      varintSlow bs = some (val, k) → m = mem k → R 2 [.int .w64 val] rs m := by
    intro val k m hres hm
    refine BufReaches.step_blk_eq (hblks 2 (by decide)) (promoteBlock_ops_empty _ _ _ hFields hRet) ?_
    dsimp only [spqrDecodeVarintSlow_l1, List.getElem?_cons_succ, List.getElem?_cons_zero,
      List.map, List.reverse, List.reverseAux]
    buf_pure; dsimp only [Stop, varintStop]; rw [hres]; exact ⟨⟨rs, rfl⟩, hm⟩
  have hblk21 : ∀ acc, 9 < bs.length →
      varintSlow bs = varintSlowAux 9 acc ((bs.drop 9).take 1) → R 21 (args acc) rs (mem 9) := by
    intro acc hgt9 hinv
    have hsub10 : BitVec.ofNat 64 bs.length - 10#64 = BitVec.ofNat 64 (bs.length - 10) :=
      bv64_ofNat_sub (by omega) hbs_lt
    let b9 := bs[9]'hgt9
    have htake : (bs.drop 9).take 1 = [b9] := by simpa [b9] using drop_take_cons hgt9 (by omega)
    refine BufReaches.step_blk_eq (hblks 21 (by decide)) (promoteBlock_ops_empty _ _ _ hFields hRet) ?_
    dsimp only [spqrDecodeVarintSlow_l1, List.getElem?_cons_succ, List.getElem?_cons_zero,
      List.map, List.reverse, List.reverseAux, args, mem, varintBufMem]
    buf_pure; buf_load 3; · exact bufCell_read_u8 dataPtr dqData bs 9 hbs_le hgt9
    buf_pure; buf_store 1; · exact bufCell_write_u64 sliceCellPtr _ _
    buf_pure; buf_store 2; · exact bufCell_write_u64 (sliceCellPtr + 8#64) _ _
    buf_pure; split
    · rename_i hneg
      have hnle := (bv_s64_bit63 b9).mp hneg
      exact hstop acc 10 _ (by rw [hinv, htake]; simp [varintSlowAux, hnle]) (by omega)
        (by simp [mem, varintBufMem, hsub10])
    · rename_i hpos
      have hle7f : b9.toNat ≤ 0x7f := Classical.byContradiction fun hn => hpos ((bv_s64_bit63 b9).mpr hn)
      refine BufReaches.step_blk_eq (hblks 22 (by decide)) (promoteBlock_ops_empty _ _ _ hFields hRet) ?_
      dsimp only [spqrDecodeVarintSlow_l1, List.getElem?_cons_succ, List.getElem?_cons_zero,
        List.map, List.reverse, List.reverseAux]
      buf_pure; split
      · rename_i hhi
        have hge2 := (bv_s64_hi1_iff b9 hle7f).mp hhi
        exact hstop acc 10 _ (by rw [hinv, htake]; simp [varintSlowAux, hle7f, hge2]) (by omega)
          (by simp [mem, varintBufMem, hsub10])
      · rename_i hlo
        have hle1 : b9.toNat ≤ 1 := by by_contra h; exact hlo ((bv_s64_hi1_iff b9 hle7f).mpr (by omega))
        have hsome : varintSlow bs = some (acc ||| ((b9 &&& 0x7f#8).zeroExtend 64 <<< 63), 10) := by
          rw [hinv, htake]; simp [varintSlowAux, hle7f, show ¬ (2 ≤ b9.toNat) by omega]
        refine BufReaches.step_blk_eq (hblks 23 (by decide)) (promoteBlock_ops_empty _ _ _ hFields hRet) ?_
        dsimp only [spqrDecodeVarintSlow_l1, List.getElem?_cons_succ, List.getElem?_cons_zero,
          List.map, List.reverse, List.reverseAux]
        buf_pure; dsimp only [Stop, varintStop]; rw [hsome]
        exact ⟨⟨rs, by rw [bv_b9_shl63 hle1]⟩, by simp [varintBufMem, hsub10]⟩
  have hstageBody : ∀ {k} (_ : 1 ≤ k) (_ : k ≤ 8) acc, k < bs.length →
      varintSlow bs = varintSlowAux k acc ((bs.drop k).take (10 - k)) →
      (∀ acc', varintSlow bs = varintSlowAux (k + 1) acc' ((bs.drop (k + 1)).take (10 - (k + 1))) →
        R (2 * k + 4) (args acc') rs (mem (k + 1))) →
      R (2 * k + 3) (args acc) rs (mem k) := by
    intro k hk1 hk2 acc hgt hinv hnext
    have hsubk := bv64_ofNat_sub (show k + 1 ≤ bs.length by omega) hbs_lt
    let bk := bs[k]'hgt
    let acc' := acc ||| ((bk &&& 0x7f#8).zeroExtend 64 <<< (7 * k))
    have htake := drop_take_cons hgt (by omega)
    refine BufReaches.step_blk_eq (by rw [hblks (2 * k + 3) (by omega)]; exact blocks_stageBody hk1 hk2)
      (promoteBlock_ops_empty _ _ _ hFields hRet) ?_
    dsimp only [stageBodyBlk, List.map, List.reverse, List.reverseAux, args, mem, varintBufMem]
    buf_pure; buf_load 3; · exact bufCell_read_u8 dataPtr dqData bs k hbs_le hgt
    buf_pure; buf_store 1; · exact bufCell_write_u64 sliceCellPtr _ _
    buf_pure; buf_store 2; · exact bufCell_write_u64 (sliceCellPtr + 8#64) _ _
    buf_pure
    have hacc_eq : acc ||| (bk.signExtend 32 &&& 127#32).zeroExtend 64 <<<
        ((BitVec.ofNat 64 (7 * k)).toNat % 64) = acc' := by
      rw [bv_s32_mask7 bk, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 7 * k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    split
    · rename_i hdone
      have hle7f := (bv_s32_bit31_zero bk).mp hdone
      rw [hacc_eq]
      exact hblk2 acc' (k + 1) _
        (by rw [hinv, htake]; simp [varintSlowAux, hle7f, show k ≠ 9 by omega, acc', bk])
        (by simp [mem, varintBufMem, hsubk])
    · rename_i hcont
      have hnle : ¬ (bk.toNat ≤ 0x7f) := fun h => hcont ((bv_s32_bit31_zero bk).mpr h)
      have hinv' : varintSlow bs = varintSlowAux (k + 1) acc' ((bs.drop (k + 1)).take (10 - (k + 1))) := by
        rw [hinv, htake]; simp [varintSlowAux, hnle, acc', bk]
      dsimp only [List.cons_append, List.nil_append]; rw [hacc_eq, hsubk]; exact hnext acc' hinv'
  have hstageChk : ∀ {k} (_ : 2 ≤ k) (_ : k ≤ 9) acc, k ≤ bs.length →
      varintSlow bs = varintSlowAux k acc ((bs.drop k).take (10 - k)) →
      (k < bs.length → R (2 * k + 3) (args acc) rs (mem k)) → R (2 * k + 2) (args acc) rs (mem k) := by
    intro k hk1 hk2 acc hle hinv hnext
    refine BufReaches.step_blk_eq (by rw [hblks (2 * k + 2) (by omega)]; exact blocks_stageChk hk1 hk2)
      (promoteBlock_ops_empty _ _ _ hFields hRet) ?_
    dsimp only [stageChkBlk, List.map, List.reverse, List.reverseAux, args]
    buf_pure; split
    · rename_i heq
      have hlenk := (bv64_sub_eq_zero_iff hbs_lt (by omega)).mp heq
      exact hstop acc k _ (by rw [hinv, List.drop_eq_nil_of_le (by omega)]; simp [varintSlowAux])
        (by omega) rfl
    · rename_i hne
      have hnek : bs.length ≠ k := fun h => hne ((bv64_sub_eq_zero_iff hbs_lt (by omega)).mpr h)
      exact hnext (by omega)
  have hstages : ∀ n, n ≤ 7 → ∀ acc, 9 - n ≤ bs.length →
      varintSlow bs = varintSlowAux (9 - n) acc ((bs.drop (9 - n)).take (10 - (9 - n))) →
      R (2 * (9 - n) + 2) (args acc) rs (mem (9 - n)) := by
    intro n; induction n with
    | zero => intro _ acc hle hinv; exact hstageChk (k := 9) (by omega) (by omega) acc hle hinv (hblk21 acc · hinv)
    | succ m ih =>
      intro hm acc hle hinv
      have hsucc : 9 - (m + 1) + 1 = 9 - m := by omega
      have hblk_eq : 2 * (9 - (m + 1)) + 4 = 2 * (9 - m) + 2 := by omega
      exact hstageChk (by omega) (by omega) acc hle hinv fun hgt =>
        hstageBody (by omega) (by omega) acc hgt hinv fun acc' hinv' => by
          rw [hblk_eq, hsucc]; exact ih (by omega) acc' (by omega) (hsucc ▸ hinv')
  -- Entry: Blocks 0, 1, 3
  refine BufReaches.step_blk_eq (hblks 0 (by decide)) (promoteBlock_ops_empty _ _ _ hFields hRet) ?_
  dsimp only [spqrDecodeVarintSlow_l1, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.map, List.reverse, List.reverseAux, varintBufMem]
  buf_pure; buf_load 0; · exact bufCell_read_u64 outerPtr sliceCellPtr dqOuter
  buf_pure; buf_load 2; · exact bufCell_read_u64 (sliceCellPtr + 8#64) (BitVec.ofNat 64 bs.length) .full
  buf_pure; split
  · rename_i hlen0
    have hlen_z := (bv64_ofNat_eq_zero_iff hbs_lt).mp hlen0
    exact hstop a1 0 _ (by rw [List.eq_nil_of_length_eq_zero hlen_z]; rfl) (by omega) rfl
  · rename_i hlen_ne
    have hpos : 0 < bs.length := by
      have hne : bs.length ≠ 0 := fun h => hlen_ne ((bv64_ofNat_eq_zero_iff hbs_lt).mpr h); omega
    refine BufReaches.step_blk_eq (hblks 1 (by decide)) (promoteBlock_ops_empty _ _ _ hFields hRet) ?_
    dsimp only [spqrDecodeVarintSlow_l1, List.getElem?_cons_succ, List.getElem?_cons_zero,
      List.map, List.reverse, List.reverseAux]
    buf_load 1; · exact bufCell_read_u64 sliceCellPtr (dataPtr + 0#64) .full
    buf_pure; buf_load 3; · simpa using bufCell_read_u8 dataPtr dqData bs 0 hbs_le hpos
    buf_pure; buf_store 1; · exact bufCell_write_u64 sliceCellPtr _ _
    buf_pure; buf_store 2; · exact bufCell_write_u64 (sliceCellPtr + 8#64) _ _
    buf_pure
    have hsub1 : BitVec.ofNat 64 bs.length - 1#64 = BitVec.ofNat 64 (bs.length - 1) :=
      bv64_ofNat_sub (by omega) hbs_lt
    let b0 := bs[0]'hpos
    let acc1 := (b0 &&& 0x7f#8).zeroExtend 64
    have hacc1_eq : b0.zeroExtend 64 &&& 127#64 = acc1 := bv_b0_mask7 b0
    have htake0 : bs.take 10 = b0 :: (bs.drop 1).take 9 := by simpa [b0] using drop_take_cons hpos (by omega)
    split
    · rename_i hb0
      have hnle := (bv_b0_bit7 b0).mp hb0
      have hinv1 : varintSlow bs = varintSlowAux 1 acc1 ((bs.drop 1).take 9) := by
        unfold varintSlow; rw [htake0]; simp [varintSlowAux, hnle, acc1]
      refine BufReaches.step_blk_eq (hblks 3 (by decide)) (promoteBlock_ops_empty _ _ _ hFields hRet) ?_
      dsimp only [spqrDecodeVarintSlow_l1, List.getElem?_cons_succ, List.getElem?_cons_zero,
        List.map, List.reverse, List.reverseAux]
      buf_pure; split
      · rename_i hne1
        have hgt1 : 1 < bs.length := by
          have hne : bs.length ≠ 1 := fun h => by
            have h1 := (bv64_sub_eq_zero_iff hbs_lt (by decide : 1 < 2 ^ 64)).mpr h; simp [h1] at hne1
          omega
        have hstep := hstageBody (k := 1) (by omega) (by omega) acc1 hgt1 hinv1
          fun acc2 hinv2 => hstages 7 (by omega) acc2 (by omega) hinv2
        dsimp only [args, mem, varintBufMem] at hstep
        dsimp only [List.cons_append, List.nil_append]
        rw [show BitVec.zeroExtend 64 bs[0] &&& 127#64 = acc1 from hacc1_eq, hsub1, BitVec.add_zero]
        exact hstep
      · rename_i heq1
        have hlen1 : bs.length = 1 :=
          (bv64_sub_eq_zero_iff hbs_lt (by decide : 1 < 2 ^ 64)).mp (by simpa using heq1)
        exact hstop _ 1 _ (by rw [hinv1, List.drop_eq_nil_of_le (by omega)]; simp [varintSlowAux])
          (by omega) (by simp [mem, varintBufMem, hsub1])
    · rename_i hb0
      have hle7f : b0.toNat ≤ 0x7f := Classical.byContradiction fun hn => hb0 ((bv_b0_bit7 b0).mpr hn)
      rw [show BitVec.zeroExtend 64 bs[0] &&& 127#64 = acc1 from hacc1_eq]
      exact hblk2 acc1 1 _ (by unfold varintSlow; rw [htake0]; simp [varintSlowAux, hle7f, acc1])
        (by simp [mem, varintBufMem, hsub1])

private theorem decodeVarintSlowAtom_reloc_off :
    ∀ r ∈ decodeVarintSlowAtom.relocs, r.offset = 0x58 := by decide

private theorem decodeVarintSlowAtom_dead4_noLive :
    ¬ ProofLib.Arm64.V4.isLiveAtomOffset hintsDead4 0x58 := by
  simp [ProofLib.Arm64.V4.isLiveAtomOffset, hintsDead4, spqrDecodeVarintSlow_hints]

private theorem interpBufMem_varintBufMem (outerPtr sliceCellPtr dataPtr : BitVec 64)
    (dqOuter dqData : Dfrac) (bs : List (BitVec 8)) (k : Nat) :
    interpBufMem arm64V4Arch.logic (varintBufMem outerPtr sliceCellPtr dataPtr dqOuter dqData bs k) =
      varintState outerPtr sliceCellPtr dataPtr dqOuter dqData bs k := by
  dsimp only [interpBufMem, varintBufMem, varintState, ProofLib.Core.V5.interpBufCell,
    SliceRefOwn, arm64V4Arch, AtomSep.ptsToU64]
  change (ptsTo outerPtr dqOuter (leBytes64 sliceCellPtr) ∗
    (ptsTo sliceCellPtr .full (leBytes64 (dataPtr + BitVec.ofNat 64 k)) ∗
     (ptsTo (sliceCellPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (bs.length - k))) ∗
      (ptsTo dataPtr dqData bs ∗ emp)))) = _
  rw [sepConj_emp, sepConj_assoc]

private theorem planKeptRes_keepAlloca0 (ab : AllocaId → BitVec 64) :
    planKeptRes arm64V4Arch.logic spqrDecodeVarintSlow_l1.allocas planKeepAlloca0 ab =
      ptsToUninit (ab 0) 48 := by
  have heq : ProofLib.Core.V5.allSlotPartitions spqrDecodeVarintSlow_l1.allocas planKeepAlloca0 =
      [(0, [.kept 0 0 48])] := rfl
  unfold planKeptRes; rw [heq]; dsimp only [ProofLib.Core.V5.slotKeptRes, arm64V4Arch]
  change ((ptsToUninit (ab 0 + 0#64) 48 ∗ emp) ∗ emp) = _; simp [sepConj_emp]

private theorem ptsTo_merge_u64_tail (p w : BitVec 64) (tail : List (BitVec 8))
    (hlen : tail.length = 40) :
    (ptsToU64 p .full w ∗ ptsTo (p + 8#64) .full tail) ⊢
      ptsTo p .full (leBytes64 w ++ tail) := by
  have heq := (ptsTo_append (dq := .full) (addr := p) (bs1 := leBytes64 w) (bs2 := tail)
    (by simp [hlen])).symm
  rw [show BitVec.ofNat 64 (leBytes64 w).length = 8#64 from rfl] at heq
  exact Entails.of_eq heq

private abbrev ret64 (rets : List Val) (i : Nat) : BitVec 64 :=
  (rets[i]?.map Val.as64).getD 0#64

private def prostErrCc : CallConv Arm64Loc :=
  { argLocs := [.x0, .x1], retLocs := [.x0], preservedLocs := Arm64Loc.aapcs64Preserved,
    argTys := [.int .w64, .int .w64], retTys := [.int .w64], stackAlign := 16, callerReturnSlot := false }

private theorem readCallConvArgs_spqrCc (rb : MachineRegs) :
    readCallConvArgs spqrDecodeVarintSlow_cc rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl
private theorem readCallConvRets_spqrCc (rb : MachineRegs) :
    readCallConvRets spqrDecodeVarintSlow_cc rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl
private theorem readCallConvArgs_prostErrCc (rb : MachineRegs) :
    readCallConvArgs prostErrCc rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl
private theorem readCallConvRets_prostErrCc (rb : MachineRegs) :
    readCallConvRets prostErrCc rb = [.int .w64 rb.x0] := rfl

private def prostErrUninitV4Spec (kindPtr : BitVec 64) (errPre : SepProp)
    (errPost : List (BitVec 8) → BitVec 64 → SepProp) : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    ⌜(args[0]?.map Val.as64) = some kindPtr ∧ kindPtr.toNat + 48 ≤ 2 ^ 64⌝ ∗
    ptsToU64 kindPtr .full invalidVarintKindWord ∗ ptsToUninit (kindPtr + 8#64) 40 ∗ errPre
  post := fun _ rets =>
    ⌜rets = [.int .w64 (ret64 rets 0)]⌝ ∗ ptsToUninit kindPtr 48 ∗
      sepExists fun padBs : List (BitVec 8) =>
        ⌜padBs.length = 40⌝ ∗ errPost (leBytes64 invalidVarintKindWord ++ padBs) (ret64 rets 0)

private theorem prostErrUninit_fnSpecAt {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {sig : AtomSep.ABI.V2.CallSig}
    (kindPtr : BitVec 64) (errStackNeed : Nat) (errPre : SepProp)
    (errPost : List (BitVec 8) → BitVec 64 → SepProp)
    (hsig : ProofLib.Arm64.V4.callConvToCallSig? prostErrCc errStackNeed .sysv = some sig)
    (herr_from : ∀ (kp : BitVec 64) (kb : List (BitVec 8)),
      AbiCallOk onExit addr ctx (prostErrFromCallSpec kp kb errStackNeed errPre errPost)) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit addr
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig (prostErrUninitV4Spec kindPtr errPre errPost)) := by
  refine abiCallOk_seam_fnSpecAt
    (abiSpec := ProofLib.Arm64.V4.V4CallSpec.toAbiSpec prostErrCc errStackNeed
      (prostErrUninitV4Spec kindPtr errPre errPost))
    hsig (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, prostErrUninitV4Spec]
  rw [readCallConvArgs_prostErrCc]
  dsimp only [Val.as64, List.getElem?_cons_zero, Option.map_some]
  let F := ctx ∗ AtomSep.regsOwn rb0 ∗ AtomSep.StackBelow rb0.sp errStackNeed ∗
    ⌜some rb0.x0 = some kindPtr ∧ kindPtr.toNat + 48 ≤ 2 ^ 64⌝ ∗
    ptsToU64 kindPtr .full invalidVarintKindWord ∗ errPre
  refine AtomSep.Reaches.mono_pre (by dsimp only [F]; sep_perm : _ ⊢ ptsToUninit (kindPtr + 8#64) 40 ∗ F)
    (AtomSep.Reaches.materialize_uninit (kindPtr + 8#64) 40 fun padBs hpad => ?_)
  let kindBs := leBytes64 invalidVarintKindWord ++ padBs
  have hlen48 : kindBs.length = 48 := by simp [kindBs, hpad]
  have hbase := herr_from kindPtr kindBs rb0 errStackNeed hsp (Nat.le_refl _)
  dsimp only [prostErrFromCallSpec] at hbase
  refine AtomSep.Reaches.mono_pre ?_ (AtomSep.Reaches.bupd_post (AtomSep.Reaches.mono_post ?_ hbase))
  · refine AtomSep.Entails.trans (by dsimp only [F]; sep_perm : _ ⊢
      ⌜some rb0.x0 = some kindPtr ∧ kindPtr.toNat + 48 ≤ 2 ^ 64⌝ ∗
      (ptsToU64 kindPtr .full invalidVarintKindWord ∗ ptsTo (kindPtr + 8#64) .full padBs) ∗
      (ctx ∗ AtomSep.regsOwn rb0 ∗ AtomSep.StackBelow rb0.sp errStackNeed ∗ errPre)) ?_
    apply AtomSep.pure_sepConj_elim_left; rintro ⟨hx0, hbnd⟩
    refine AtomSep.Entails.trans (AtomSep.sepConj_mono_left _ (ptsTo_merge_u64_tail kindPtr _ padBs hpad)) ?_
    sep_cancel; exact ⟨Option.some.inj hx0, hbnd, hlen48⟩
  · intro pc'; apply AtomSep.pure_sepConj_elim_left; intro hpc
    refine AtomSep.sepExists_elim fun rb' => ?_
    have hreclaim : ptsTo kindPtr .full kindBs ⊢ |==> ptsToUninit kindPtr 48 := by
      simpa [hlen48] using ptsTo_uninit_of_full kindPtr kindBs
    let G := ⌜AtomSep.CalleeSavedPreservedFor .sysv rb0 rb'⌝ ∗ AtomSep.regsOwn rb' ∗
      AtomSep.StackBelow rb0.sp errStackNeed ∗ errPost kindBs rb'.x0
    refine AtomSep.Entails.trans (by dsimp only [G]; sep_perm : _ ⊢ ptsTo kindPtr .full kindBs ∗ G) ?_
    refine AtomSep.Entails.trans (AtomSep.sepConj_mono_left _ hreclaim) ?_
    refine AtomSep.Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    refine AtomSep.pure_sepConj_intro_left hpc (AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ rb'))
    rw [readCallConvRets_prostErrCc]
    dsimp only [G, ret64, Val.as64, List.getElem?_cons_zero, Option.map_some, Option.getD]; sep_cancel
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ padBs); sep_cancel

private def decodeVarintSlowV4Spec (outerPtr sliceCellPtr dataPtr : BitVec 64)
    (dqOuter dqData : Dfrac) (bs : List (BitVec 8))
    (errPre : SepProp) (errPost : List (BitVec 8) → BitVec 64 → SepProp) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    ⌜(∃ a1, args = [.int .w64 outerPtr, .int .w64 a1]) ∧ bs.length < 2 ^ 64 ∧
      dataPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    varintState outerPtr sliceCellPtr dataPtr dqOuter dqData bs 0 ∗ errPre
  post := fun _ rets =>
    match varintSlow bs with
    | some (val, k) =>
      ⌜ret64 rets 0 = 0#64 ∧ ret64 rets 1 = val⌝ ∗
      varintState outerPtr sliceCellPtr dataPtr dqOuter dqData bs k ∗ errPre
    | none =>
      varintState outerPtr sliceCellPtr dataPtr dqOuter dqData bs (min 10 bs.length) ∗
      sepExists fun padBs : List (BitVec 8) =>
        ⌜ret64 rets 0 = 1#64 ∧ padBs.length = 40⌝ ∗
        errPost (leBytes64 invalidVarintKindWord ++ padBs) (ret64 rets 1)

private def decodeVarintSlowSomeV4Spec (outerPtr sliceCellPtr dataPtr : BitVec 64)
    (dqOuter dqData : Dfrac) (bs : List (BitVec 8)) (val : BitVec 64) (k : Nat) :
    V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    ⌜(∃ a1, args = [.int .w64 outerPtr, .int .w64 a1]) ∧ bs.length < 2 ^ 64 ∧
      dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧ varintSlow bs = some (val, k)⌝ ∗
    varintState outerPtr sliceCellPtr dataPtr dqOuter dqData bs 0
  post := fun _ rets =>
    ⌜ret64 rets 0 = 0#64 ∧ ret64 rets 1 = val⌝ ∗
    varintState outerPtr sliceCellPtr dataPtr dqOuter dqData bs k

/-! ## 4. Exported Atom & Symbol Contracts -/

/-- Full `Result<u64, DecodeError>` atom contract for
`prost::encoding::varint::decode_varint_slow::<&[u8]>` (`0-sorry`). -/
theorem decode_varint_slow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outerPtr sliceCellPtr dataPtr : BitVec 64)
    (dqOuter dqData : Dfrac) (bs : List (BitVec 8))
    (errStackNeed : Nat) (errPre : SepProp)
    (errPost : List (BitVec 8) → BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl)
    (hven : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none)
    (herr_from : ∀ (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr prostDecodeErrorFromSym) ctx
        (prostErrFromCallSpec kindPtr kindBytes errStackNeed errPre errPost)) :
    AbiCallOk onExit
      (pl.atomAddr decodeVarintSlowAtom.id)
      ctx
      (decodeVarintSlowSpec outerPtr sliceCellPtr dataPtr dqOuter dqData bs
        errStackNeed errPre errPost) := by
  have hven_all : ctx ⊢ AtomVeneersLoaded decodeVarintSlowAtom pl :=
    Entails.trans (by sep_cancel) <| atomVeneersLoaded_of_relocs fun r hr _ => by
      rw [decodeVarintSlowAtom_reloc_off r hr]; exact hven
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => pl.symAddr prostDecodeErrorFromSym,
      callConvs := spqrDecodeVarintSlow_ccTable,
      calls := fun sym ccId sp => sym = 0 ∧ ccId = 1 ∧ ∃ kp, sp = prostErrUninitV4Spec kp errPre errPost,
      callsInd := fun _ _ _ => False }
  have hlower :=
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit decodeVarintSlowAtom pl ctx
      spqrDecodeVarintSlow_ccTable spqrDecodeVarintSlow_cc spqrDecodeVarintSlow_hints
      spqrDecodeVarintSlow_l1 envCtx errStackNeed (fun _ => errStackNeed)
      rfl (fun _ h => h) hcode hven_all spqrDecodeVarintSlow_atom_ok spqrDecodeVarintSlow_no_tpidr
      (fun _ _ => Nat.le_refl _) fun desc calleeCc sig sp hmem hcc hsig hcall => by
        dsimp only [spqrDecodeVarintSlow_hints] at hmem; simp only [List.mem_singleton] at hmem
        subst hmem; rcases hcall with ⟨_, _, kp, rfl⟩; refine ⟨rfl, ?_⟩
        change ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr prostDecodeErrorFromSym + 0#64) _
        rw [BitVec.add_zero]
        have hcc1 : calleeCc = prostErrCc := by
          simp [spqrDecodeVarintSlow_ccTable, spqrDecodeVarintSlow_ccEntries] at hcc; exact hcc.symm
        subst hcc1; exact prostErrUninit_fnSpecAt kp errStackNeed errPre errPost hsig herr_from).forget
  let v4Spec := decodeVarintSlowV4Spec outerPtr sliceCellPtr dataPtr dqOuter dqData bs errPre errPost
  have hbase : AbiCallOk onExit (pl.atomAddr decodeVarintSlowAtom.id) ctx
      (ProofLib.Arm64.V4.V4CallSpec.toAbiSpec spqrDecodeVarintSlow_cc
        (spqrDecodeVarintSlow_hints.frameSize + errStackNeed) v4Spec) .sysv := by
    refine abiCallOk_of_funcIR_promoted_noTpidr planKeepAlloca0_ok hlower v4Spec ?_
    intro args ab hAb
    rw [planKeptRes_keepAlloca0]; dsimp only [v4Spec, decodeVarintSlowV4Spec]; rw [sepConj_assoc]
    apply AtomSep.pure_sepConj_elim_left; rintro ⟨⟨a1, rfl⟩, hbs_lt, _⟩
    have hva48 : (ab 0).toNat + 48 ≤ 2 ^ 64 := hAb 0 { size := 48, align := 16 } rfl
    have hreach := decode_varint_slow_bufReaches spqrDecodeVarintSlow_l1 planKeepAlloca0
      envCtx.symAddr ab 0#64 outerPtr sliceCellPtr dataPtr a1 dqOuter dqData bs
      rfl rfl hbs_lt (fun _ _ => rfl)
    refine Entails.trans ?_ (arm64WpPromotedBlock_of_bufReaches (F := errPre ∗ ptsToUninit (ab 0) 48)
      planKeepAlloca0_ok hreach ?_ ?_)
    · rw [interpBufMem_varintBufMem]; sep_perm
    · intro nb nvs nrs m' hStop; dsimp only [varintStop] at hStop
      cases hres : varintSlow bs with
      | some _ => rw [hres] at hStop; rcases hStop with ⟨⟨_, hEq⟩, _⟩; cases hEq
      | none =>
        rw [hres] at hStop; rcases hStop with ⟨⟨x, _, hEq⟩, rfl⟩
        injection hEq with hnb hnvs hnrs; subst hnb; subst hnvs; subst hnrs
        let blk4 : V4Block :=
          { params := [.int .w64],
            ops := [
              Op.pure (.const .w64 0#64) [], Op.pure (.const .w64 9223372036854775809#64) [],
              Op.pure (.bin .or .w64) [1, 0], Op.pure (.allocaAddr 0 0) [], Op.pure (.allocaAddr 0 0) [],
              Op.store .w64 0 2, Op.call 0 1 [1, 5], Op.pure (.const .w64 0#64) [],
              Op.pure (.bin .or .w64) [0, 1], Op.pure (.const .w32 1#32) [], Op.pure (.zext .w32 .w64) [0] ],
            term := Term.ret [0, 2] }
        have hblk4 : spqrDecodeVarintSlow_l1.blocks[4]? = some blk4 := rfl
        refine Entails.trans ?_ (ProofLib.Arm64.V5.arm64WpPromotedBlock_step planKeepAlloca0_ok)
        rw [ProofLib.Core.V5.evalPromotedBlockStep_of_eq spqrDecodeVarintSlow_l1 planKeepAlloca0 _ _ _ 4 hblk4,
          promoteBlock_ops_empty _ _ _ rfl rfl]
        dsimp only [ProofLib.Arm64.V5.arm64WpFuncM, blk4, List.map, List.reverse, List.reverseAux]
        funcm_pure
        let S := interpBufMem arm64V4Arch.logic
          (varintBufMem outerPtr sliceCellPtr dataPtr dqOuter dqData bs (min 10 bs.length))
        rw [ptsToUninit_add (addr := ab 0) (m := 8) (n := 40) (by omega)]
        refine Entails.trans (by sep_perm : _ ⊢
          ptsToUninit (ab 0) ProofLib.V4.MemW.w64.bytes ∗ (S ∗ errPre ∗ ptsToUninit (ab 0 + 8#64) 40)) ?_
        refine ProofLib.Core.V5.wpFuncM_store_uninit (A := arm64V4Arch) (envCtx := envCtx) (cfg := _) (onExit := _) ?_
        rw [ProofLib.V4.Tactics.val_encodeLE_w64]
        change (S ∗ errPre ∗ ptsToUninit (ab 0 + 8#64) 40) ∗ ptsTo (ab 0) .full (leBytes64 9223372036854775809#64) ⊢
          ProofLib.Arm64.V5.arm64WpFuncM envCtx _ _ _ _ (.call 0 1 [.int .w64 (ab 0), .int .w64 x] _)
        refine arm64WpFuncM_call (F := S) (prostErrUninitV4Spec (ab 0) errPre errPost) ⟨rfl, rfl, ab 0, rfl⟩
          (by dsimp only [prostErrUninitV4Spec, invalidVarintKindWord, AtomSep.ptsToU64]; sep_cancel; exact ⟨rfl, hva48⟩)
          fun retVals => ?_
        let r0 := ret64 retVals 0
        dsimp only [ProofLib.Arm64.V5.arm64WpFuncM, prostErrUninitV4Spec]
        rw [AtomSep.sepConj_comm, sepConj_assoc]
        apply AtomSep.pure_sepConj_elim_left; intro hrets
        have hr : retVals = [.int .w64 r0] := hrets
        rw [hr]; dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
        funcm_pure
        dsimp only [S]; rw [planKeptRes_keepAlloca0, interpBufMem_varintBufMem]
        refine Entails.trans ?_ (AtomSep.bupd_intro _)
        dsimp only [ret64, Val.as64, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.getD]
        sep_cancel
        refine AtomSep.sepExists_elim fun padBs => ?_
        refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ padBs); sep_cancel
    · intro vals nrs m' hStop; dsimp only [varintStop] at hStop
      cases hres : varintSlow bs with
      | none => rw [hres] at hStop; rcases hStop with ⟨⟨_, _, hEq⟩, _⟩; cases hEq
      | some vk =>
        rcases vk with ⟨val, k⟩; rw [hres] at hStop; rcases hStop with ⟨⟨_, hEq⟩, rfl⟩
        injection hEq with hvals _; subst hvals
        rw [planKeptRes_keepAlloca0, interpBufMem_varintBufMem]
        refine Entails.trans ?_ (AtomSep.bupd_intro _)
        dsimp only [ret64, Val.as64, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.getD]
        sep_cancel
  refine AbiCallOk.conseq (by dsimp only [decodeVarintSlowSpec, spqrDecodeVarintSlow_hints]; exact Nat.le_refl _)
    (fun rb => by
      dsimp only [decodeVarintSlowSpec, v4Spec, decodeVarintSlowV4Spec, varintState,
        ProofLib.Arm64.V4.V4CallSpec.toAbiSpec]
      rw [readCallConvArgs_spqrCc]; simp only [BitVec.add_zero, Nat.sub_zero]
      apply AtomSep.pure_sepConj_elim_left; rintro ⟨hx0, hlt, hbnd⟩
      sep_cancel; exact ⟨⟨rb.x1, by rw [hx0]⟩, hlt, hbnd⟩)
    (fun rb rb' => by
      dsimp only [decodeVarintSlowSpec, DecodeVarintSlowPost, v4Spec, decodeVarintSlowV4Spec, varintState,
        ProofLib.Arm64.V4.V4CallSpec.toAbiSpec]
      rw [readCallConvRets_spqrCc]
      dsimp only [ret64, Val.as64, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.getD]
      cases varintSlow bs with
      | none => dsimp only [varintState]; sep_cancel
      | some vk => rcases vk with ⟨v, k⟩; dsimp only [varintState]; sep_cancel)
    hbase

/-- Symbol-addressed `Result<u64, DecodeError>` contract for
`_RINvNtNtCslxaXlBbp2xk_5prost8encoding6varint18decode_varint_slowQRShECs9vWyNfiRYgx_4spqr`
(`0-sorry`). -/
@[fn_spec "_RINvNtNtCslxaXlBbp2xk_5prost8encoding6varint18decode_varint_slowQRShECs9vWyNfiRYgx_4spqr"]
theorem decode_varint_slow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outerPtr sliceCellPtr dataPtr : BitVec 64)
    (dqOuter dqData : Dfrac) (bs : List (BitVec 8))
    (errStackNeed : Nat) (errPre : SepProp)
    (errPost : List (BitVec 8) → BitVec 64 → SepProp)
    (hsym : pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl)
    (hven : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none)
    (herr_from : ∀ (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr prostDecodeErrorFromSym) ctx
        (prostErrFromCallSpec kindPtr kindBytes errStackNeed errPre errPost)) :
    AbiCallOk onExit
      (pl.symAddr spqrDecodeVarintSlowSym)
      ctx
      (decodeVarintSlowSpec outerPtr sliceCellPtr dataPtr dqOuter dqData bs
        errStackNeed errPre errPost) := by
  rw [hsym]
  exact decode_varint_slow_atom_ok outerPtr sliceCellPtr dataPtr dqOuter dqData bs
    errStackNeed errPre errPost hcode hven herr_from

/-- Pure `Ok` atom contract for `prost::encoding::varint::decode_varint_slow::<&[u8]>` (`0-sorry`):
requires zero `DecodeError::from` call or heap framing when `varintSlow bs = some (val, k)`. -/
theorem decode_varint_slow_some_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outerPtr sliceCellPtr dataPtr : BitVec 64)
    (dqOuter dqData : Dfrac) (bs : List (BitVec 8)) (val : BitVec 64) (k : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl) :
    AbiCallOk onExit
      (pl.atomAddr decodeVarintSlowAtom.id)
      ctx
      (decodeVarintSlowSomeSpec outerPtr sliceCellPtr dataPtr dqOuter dqData bs val k) := by
  have hven_live : ctx ⊢ AtomLiveVeneersLoaded decodeVarintSlowAtom hintsDead4 pl :=
    Entails.trans (by sep_cancel) <| atomLiveVeneersLoaded_of_relocs fun r hr _ hlive => by
      rw [decodeVarintSlowAtom_reloc_off r hr] at hlive; exact absurd hlive decodeVarintSlowAtom_dead4_noLive
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) spqrDecodeVarintSlow_ccTable
  have hlower :=
    arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers onExit decodeVarintSlowAtom pl ctx
      spqrDecodeVarintSlow_ccTable spqrDecodeVarintSlow_cc hintsDead4 fnDead4 envCtx
      rfl (fun _ h => h) fnDead4_no_tls hcode hven_live fnDead4_atom_ok (fun _ _ _ _ hmem => by cases hmem)
  let v4Spec := decodeVarintSlowSomeV4Spec outerPtr sliceCellPtr dataPtr dqOuter dqData bs val k
  refine abiCallOk_of_funcIR_buf_noTpidr_conseq (checkMem2Reg_empty fnDead4) rfl (Nat.le_refl _)
    hlower v4Spec
    (fun rb => by
      dsimp only [decodeVarintSlowSomeSpec, v4Spec, decodeVarintSlowSomeV4Spec, varintState]
      rw [readCallConvArgs_spqrCc]; simp only [BitVec.add_zero, Nat.sub_zero]
      apply AtomSep.pure_sepConj_elim_left; rintro ⟨hx0, hlt, hbnd, hres⟩
      sep_cancel; exact ⟨⟨rb.x1, by rw [hx0]⟩, hlt, hbnd, hres⟩)
    (fun rb rb' => by
      dsimp only [decodeVarintSlowSomeSpec, v4Spec, decodeVarintSlowSomeV4Spec, varintState]
      rw [readCallConvRets_spqrCc]
      dsimp only [ret64, Val.as64, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.getD]
      sep_cancel)
    ?_
  intro args ab; dsimp only [v4Spec, decodeVarintSlowSomeV4Spec]
  apply AtomSep.pure_sepConj_elim_left; rintro ⟨⟨a1, rfl⟩, hbs_lt, _, hres⟩
  have hreach := decode_varint_slow_bufReaches fnDead4 Mem2RegPlan.empty
    envCtx.symAddr ab 0#64 outerPtr sliceCellPtr dataPtr a1 dqOuter dqData bs rfl rfl hbs_lt
    (fun b hb => by dsimp only [fnDead4]; rw [List.getElem?_set_ne hb.symm])
  dsimp only [varintStop] at hreach; rw [hres] at hreach
  refine bufWitness_intro (m₀ := varintBufMem outerPtr sliceCellPtr dataPtr dqOuter dqData bs 0)
    (m₁ := varintBufMem outerPtr sliceCellPtr dataPtr dqOuter dqData bs k)
    (F := emp) (rets := [.int .w64 0#64, .int .w64 val]) hreach ?_ ?_
    (hLe := ProofLib.Core.V5.instBufRawLeEmpty _)
  · rw [interpBufMem_varintBufMem]; sep_cancel
  · rw [interpBufMem_varintBufMem]
    dsimp only [ret64, Val.as64, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.getD]
    sep_cancel

/-- Symbol-addressed pure `Ok` contract for
`_RINvNtNtCslxaXlBbp2xk_5prost8encoding6varint18decode_varint_slowQRShECs9vWyNfiRYgx_4spqr`
(`0-sorry`). -/
theorem decode_varint_slow_some_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outerPtr sliceCellPtr dataPtr : BitVec 64)
    (dqOuter dqData : Dfrac) (bs : List (BitVec 8)) (val : BitVec 64) (k : Nat)
    (hsym : pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl) :
    AbiCallOk onExit
      (pl.symAddr spqrDecodeVarintSlowSym)
      ctx
      (decodeVarintSlowSomeSpec outerPtr sliceCellPtr dataPtr dqOuter dqData bs val k) := by
  rw [hsym]
  exact decode_varint_slow_some_atom_ok outerPtr sliceCellPtr dataPtr dqOuter dqData bs val k hcode

end LibsignalBinary.Proofs.Spqr.Varint
