/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.VarintBridge -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import ProofLib.ABI.V2
import ProofLib.IPM
import ProofLib.VDec.V2
import LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs
import GeneratedLean.VDec.SpqrDecodeVarintSlowDecomp

/-!
# `prost::encoding::varint::decode_varint_slow` Verification (`LibsignalBinary.Proofs.Spqr.Varint`)

Proves `0-sorry` `AbiCallOk` contracts for
`_RINvNtNtCslxaXlBbp2xk_5prost8encoding6varint18decode_varint_slowQRShECs9vWyNfiRYgx_4spqr`
in `GeneratedLean.SpqrAtoms` via **ProofLib V2** (`ProofLib.VDec.V2` + `ProofLib.ABI.V2` +
`ProofLib.IPM` over `GeneratedLean.VDec.SpqrDecodeVarintSlowDecomp`), connected to
`CryptoVerification.LibsignalTripleRatchet.varintSlow`,
`CryptoVerification.LibsignalProtoCodec.decodeVarint` (`VarintBridge`), and
`CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.Varint

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU64 ptsToUninit sepExists subPState
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_va_bound
  sepConj_emp sepConj_assoc sepConj_mono_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (
  CallSpec CallSig FnSpecAt fnSpecAt_of_abiCallOk_c
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeV2Defs (
  liftFn_abiCallOk_liveVen liftFn_abiCallOk_liveVen_deadBlocks
  ptsToU64_open ptsToU64_close
)
open CryptoVerification.LibsignalProtoCodec (decodeVarint decodeVarintAux)
open CryptoVerification.LibsignalTripleRatchet (varintSlow varintSlowAux)
open CryptoVerification.LibsignalTripleRatchet.VarintBridge (varintSlow_some_iff)
open LibsignalBinary.Generated.Spqr (
  rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint18decode_varint_slowQRShECs9vWyNfiRYgx_4spqrAtom
)
open GeneratedLean.VDec.SpqrDecodeVarintSlowDecomp (
  spqrDecodeVarintSlowMachCFG spqrDecodeVarintSlowHints spqrDecodeVarintSlowIR
  spqrDecodeVarintSlow_decompiled
  spqrDecodeVarintSlow_ir_0 spqrDecodeVarintSlow_ir_1 spqrDecodeVarintSlow_ir_2
  spqrDecodeVarintSlow_ir_3 spqrDecodeVarintSlow_ir_4 spqrDecodeVarintSlow_ir_21
  spqrDecodeVarintSlow_ir_22 spqrDecodeVarintSlow_ir_23
)
open VDec.IR (BasicBlock BlockId IRFn AllocaId Val allocasUninit)
open VDec.V2 (CallCfg wpBlock wpBlock_step)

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
  suffices haux :
      ∀ (fuel idx : Nat) (acc : BitVec 64) (s : List (BitVec 8)),
        fuel + idx = 10 → idx < 10 →
        (CryptoVerification.LibsignalSpqrV1.Proto.decodeVarintAux fuel idx acc s =
          .ok (val, bs.drop k) ↔
          decodeVarintAux idx acc s = some (val, bs.drop k)) by
    have h0 := haux 10 0 0#64 bs rfl (by omega)
    unfold CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint decodeVarint
    have hz : (0 : BitVec 64) = 0#64 := rfl
    rw [hz, h0]
  intro fuel
  induction fuel with
  | zero => intro idx _ _ hsum hlt; omega
  | succ f ih =>
    intro idx acc s hsum hlt
    cases s with
    | nil =>
      simp [CryptoVerification.LibsignalSpqrV1.Proto.decodeVarintAux, decodeVarintAux]
    | cons b rest =>
      unfold CryptoVerification.LibsignalSpqrV1.Proto.decodeVarintAux decodeVarintAux
      have hmask : (0x7f#8 : BitVec 8) = 0x7F := rfl
      have hmul : idx * 7 = 7 * idx := Nat.mul_comm idx 7
      by_cases h9 : idx = 9
      · subst h9
        have hb02 : b ≥ 0x02#8 ↔ 0x02 ≤ b.toNat := by
          change 2 ≤ b.toNat ↔ 2 ≤ b.toNat; rfl
        simp only [beq_self_eq_true, ↓reduceIte, hb02, hmask]
        by_cases hle : b.toNat ≤ 0x7F
        · simp only [hle, ↓reduceIte]
          by_cases hge2 : 2 ≤ b.toNat <;> simp [hge2]
        · have hge2 : 2 ≤ b.toNat := by omega
          simp [hle, hge2]
      · have h9b : (idx == 9) = false := beq_false_of_ne h9
        have hb80 : b < 0x80#8 ↔ b.toNat ≤ 0x7F := by
          change b.toNat < 128 ↔ b.toNat ≤ 127; omega
        simp only [h9b, Bool.false_eq_true, ↓reduceIte, hb80, h9, false_and, hmask, hmul]
        by_cases hle : b.toNat ≤ 0x7F
        · simp [hle]
        · simp only [hle, ↓reduceIte]
          exact ih (idx + 1) _ rest (by omega) (by omega)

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

/-! ## 3. Pure Helpers & Unified ProofLib V2 IPM Proof -/

private theorem bv_b0_mask7 : ∀ b : BitVec 8, (b.zeroExtend 32).zeroExtend 64 &&& 0x7f#64 = (b &&& 0x7f#8).zeroExtend 64 := by decide
private theorem bv_b0_bit7 : ∀ b : BitVec 8, ((b.zeroExtend 32).zeroExtend 64).getLsbD 7 = true ↔ ¬ (b.toNat ≤ 0x7f) := by decide
private theorem bv_s32_mask7 : ∀ b : BitVec 8, (b.signExtend 32 &&& 0x7f#32).zeroExtend 64 = (b &&& 0x7f#8).zeroExtend 64 := by decide
private theorem bv_s32_bit31_zero : ∀ b : BitVec 8, (!((b.signExtend 32).zeroExtend 64).getLsbD 31) = true ↔ b.toNat ≤ 0x7f := by decide
private theorem bv_s64_bit63 : ∀ b : BitVec 8, (b.signExtend 64).getLsbD 63 = true ↔ ¬ (b.toNat ≤ 0x7f) := by decide
private theorem bv_s64_hi1_true {b : BitVec 8} (hle : b.toNat ≤ 0x7f)
    (h : ConditionHolds .HI (subPState ((b.signExtend 64).truncate 32) 0x1#32) = true) :
    2 ≤ b.toNat := by
  revert b hle h; decide
private theorem bv_s64_hi1_false {b : BitVec 8} (hle : b.toNat ≤ 0x7f)
    (h : ConditionHolds .HI (subPState ((b.signExtend 64).truncate 32) 0x1#32) = false) :
    b.toNat ≤ 1 := by
  revert b hle h; decide
private theorem bv_b9_shl63 {b : BitVec 8} (hle : b.toNat ≤ 1) :
    b.signExtend 64 <<< (63 % 64) = (b &&& 0x7f#8).zeroExtend 64 <<< 63 := by
  revert b hle; decide

private theorem bv64_ofNat_sub {n k : Nat} (hle : k ≤ n) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 k = BitVec.ofNat 64 (n - k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp [BitVec.toNat_ofNat]; omega))]
  simp [BitVec.toNat_ofNat]; omega

private theorem bv64_ne1_true {x : BitVec 64}
    (h : ConditionHolds .NE (subPState x 1#64) = true) : x ≠ 1#64 := by
  intro heq; subst heq; exact absurd h (by decide)

private theorem bv64_ne1_false {x : BitVec 64}
    (h : ConditionHolds .NE (subPState x 1#64) = false) : x = 1#64 := by
  simp only [ConditionHolds, subPState, AtomSep.AddWithCarry, Bool.not_eq_false',
    beq_iff_eq] at h
  have hz := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat,
    BitVec.toNat_setWidth, ite_true] at hz
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  simp only [BitVec.toNat_ofNat]
  omega

private theorem bv64_ofNat_eq_iff {n k : Nat} (hn : n < 2 ^ 64) (hk : k < 2 ^ 64) :
    (BitVec.ofNat 64 n == BitVec.ofNat 64 k) = true ↔ n = k := by
  simp only [beq_iff_eq]
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
  · intro h; subst h; rfl

private theorem drop_take_cons {bs : List (BitVec 8)} {k : Nat} (hk : k < bs.length) (h10 : k < 10) :
    (bs.drop k).take (10 - k) = bs[k] :: (bs.drop (k + 1)).take (10 - (k + 1)) := by
  rw [List.drop_eq_getElem_cons hk, show 10 - k = (10 - (k + 1)) + 1 by omega, List.take_succ_cons]

private theorem list_take1_drop {bs : List (BitVec 8)} {k : Nat} (hk : k < bs.length) :
    (bs.drop k).take 1 = [bs[k]'hk] := by
  rw [List.drop_eq_getElem_cons hk]; rfl

private theorem list_take1_zero {bs : List (BitVec 8)} (h0 : 0 < bs.length) :
    bs.take 1 = [bs[0]'h0] := by
  simpa using list_take1_drop h0

/-- Shared block template for stages `k = 2..9` length checks (`blocks[2*k + 2]`). -/
private def stageChkBlk (k nextBlk : Nat) : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 (BitVec.ofNat 64 k)) [],
      .pure .sub64 [4, 0],
      .pure .subFlags64 [5, 1]
    ],
    term := .condBr (.flags .EQ 0) 4 [5] nextBlk [4, 6, 3, 5] }

/-- Shared block template for stages `k = 1..8` byte decode (`blocks[2*k + 3]`). -/
private def stageBodyBlk (k nextBlk : Nat) : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64],
    ops := [
      .pure (.const64 (BitVec.ofNat 64 k)) [],
      .pure .add64 [4, 0],
      .load .B8 true false 0,
      .pure (.const64 (BitVec.ofNat 64 (k + 1))) [],
      .pure .add64 [7, 0],
      .pure (.const64 (BitVec.ofNat 64 (k + 1))) [],
      .pure .sub64 [8, 0],
      .storePair64 8 2 0,
      .pure (.const32 0x7f#32) [],
      .pure .and32 [5, 0],
      .pure .zext32to64 [0],
      .pure (.shl64Imm (7 * k)) [0],
      .pure .or64 [11, 0],
      .pure .zext32to64 [9]
    ],
    term := .condBr (.bitZero64 0 31) 2 [1] nextBlk [15, 1, 16, 14] }

private theorem blocks_stageChk {k : Nat} (hk1 : 2 ≤ k) (hk2 : k ≤ 9) :
    spqrDecodeVarintSlowIR.blocks[2 * k + 2]? = some (stageChkBlk k (2 * k + 3)) := by
  match k with | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl | 0 | 1 | _ + 10 => omega

private theorem blocks_stageBody {k : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ 8) :
    spqrDecodeVarintSlowIR.blocks[2 * k + 3]? = some (stageBodyBlk k (2 * k + 4)) := by
  match k with | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl | 0 | _ + 9 => omega

private theorem decodeVarintSlowAtom_reloc_off :
    ∀ r ∈ decodeVarintSlowAtom.relocs, r.offset = 0x58 := by
  decide

private theorem ptsTo_merge_u64_tail (p w : BitVec 64) (tail : List (BitVec 8))
    (hlen : tail.length = 40) :
    (ptsToU64 p .full w ∗ ptsTo (p + 8#64) .full tail) ⊢
      ptsTo p .full (leBytes64 w ++ tail) := by
  have hl8 : (leBytes64 w).length = 8 := rfl
  have heq := (ptsTo_append (dq := .full) (addr := p)
    (bs1 := leBytes64 w) (bs2 := tail) (by rw [hl8, hlen]; omega)).symm
  rw [show BitVec.ofNat 64 (leBytes64 w).length = 8#64 from rfl] at heq
  exact Entails.of_eq heq

private theorem sliceRefOwn_open (sliceCellPtr dataPtr : BitVec 64) (len : Nat) :
    SliceRefOwn sliceCellPtr dataPtr len ⊢
      ptsTo sliceCellPtr .full (leBytes64 dataPtr) ∗
      ptsTo (sliceCellPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 len)) :=
  Entails.rfl

private theorem sliceRefOwn_close (sliceCellPtr dataPtr : BitVec 64) (len : Nat) :
    (ptsTo sliceCellPtr .full (leBytes64 dataPtr) ∗
     ptsTo (sliceCellPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 len))) ⊢
      SliceRefOwn sliceCellPtr dataPtr len :=
  Entails.rfl

private def decodeVarintSlowRetPost (outerPtr sliceCellPtr dataPtr : BitVec 64)
    (dqOuter dqData : Dfrac) (bs : List (BitVec 8))
    (errPre : SepProp) (errPost : List (BitVec 8) → BitVec 64 → SepProp)
    (rv : List Val) : SepProp :=
  let rets := VDec.V2.abiValsOfVals rv
  match varintSlow bs with
  | some (val, k) =>
    ⌜CallSpec.a64 rets 0 = 0#64 ∧ CallSpec.a64 rets 1 = val⌝ ∗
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
      ⌜CallSpec.a64 rets 0 = 1#64 ∧ padBs.length = 40⌝ ∗
      errPost (leBytes64 invalidVarintKindWord ++ padBs) (CallSpec.a64 rets 1)

/-- Unified ProofLib V2 WP proof of `decode_varint_slow` over `fn` (either the full
`spqrDecodeVarintSlowIR` or `spqrDecodeVarintSlowIR.markDeadBlocks [4]` when `varintSlow bs = some`). -/
private theorem decode_varint_slow_wp_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fn : IRFn) (cfg : CallCfg) (allocaBase : AllocaId → BitVec 64)
    (outerPtr sliceCellPtr dataPtr a1 : BitVec 64)
    (dqOuter dqData : Dfrac) (bs : List (BitVec 8))
    (errStackNeed : Nat) (errPre : SepProp)
    (errPost : List (BitVec 8) → BitVec 64 → SepProp)
    (hbs_lt : bs.length < 2 ^ 64) (_hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hblks : ∀ b, b ≠ 4 → fn.blocks[b]? = spqrDecodeVarintSlowIR.blocks[b]?)
    (hblk4_cfg : varintSlow bs = none →
      fn.blocks[4]? = spqrDecodeVarintSlowIR.blocks[4]? ∧
      cfg = CallCfg.ofFn pl spqrDecodeVarintSlowMachCFG spqrDecodeVarintSlowHints errStackNeed .sysv ∧
      ∀ (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)),
        ctx ⊢ FnSpecAt onExit (pl.symAddr prostDecodeErrorFromSym)
          (CallSpec.ofAbiSpec (.c 2 1 errStackNeed .sysv)
            (prostErrFromCallSpec kindPtr kindBytes errStackNeed errPre errPost))) :
    (□ ctx ∗ ptsToU64 outerPtr dqOuter sliceCellPtr ∗
      SliceRefOwn sliceCellPtr dataPtr bs.length ∗
      ptsTo dataPtr dqData bs ∗ errPre ∗ ptsToUninit (allocaBase 0) 48) ⊢
    wpBlock onExit cfg fn allocaBase
      (fun rv => decodeVarintSlowRetPost outerPtr sliceCellPtr dataPtr dqOuter dqData bs errPre errPost rv ∗
        ptsToUninit (allocaBase 0) 48)
      0 [.i64 outerPtr, .i64 a1]
      (decodeVarintSlowRetPost outerPtr sliceCellPtr dataPtr dqOuter dqData bs errPre errPost) := by
  let post : List Val → SepProp := fun rv =>
    decodeVarintSlowRetPost outerPtr sliceCellPtr dataPtr dqOuter dqData bs errPre errPost rv ∗
    ptsToUninit (allocaBase 0) 48
  let tailPost : List Val → SepProp :=
    decodeVarintSlowRetPost outerPtr sliceCellPtr dataPtr dqOuter dqData bs errPre errPost
  iStart as [#hctx [houter [hslice [hdata [herrPre hu48]]]]]
  have hblk2 : ∀ (val : BitVec 64) (k : Nat), varintSlow bs = some (val, k) →
      (□ ctx ∗ ptsToU64 outerPtr dqOuter sliceCellPtr ∗
        SliceRefOwn sliceCellPtr (dataPtr + BitVec.ofNat 64 k) (bs.length - k) ∗
        ptsTo dataPtr dqData bs ∗ errPre ∗ ptsToUninit (allocaBase 0) 48) ⊢
      wpBlock onExit cfg fn allocaBase post 2 [.i64 val] tailPost := by
    intro val k hres
    iStart as [#hctx [houter [hslice [hdata [herrPre hu48]]]]]
    iApply (wpBlock_step (hblks 2 (by decide)))
    dsimp only [spqrDecodeVarintSlow_ir_2]
    wp_steps; wp_ret_raw
    dsimp only [post, decodeVarintSlowRetPost, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal,
      List.map, CallSpec.listGetD, CallSpec.a64, AtomSep.ABI.V2.AbiVal.as64]; rw [hres]; dsimp only
    iFrame!
  have hblk4 : ∀ (x : BitVec 64), varintSlow bs = none →
      (□ ctx ∗ ptsToU64 outerPtr dqOuter sliceCellPtr ∗
        SliceRefOwn sliceCellPtr
          (dataPtr + BitVec.ofNat 64 (min 10 bs.length))
          (bs.length - min 10 bs.length) ∗
        ptsTo dataPtr dqData bs ∗ errPre ∗ ptsToUninit (allocaBase 0) 48) ⊢
      wpBlock onExit cfg fn allocaBase post 4 [.i64 x] tailPost := by
    intro x hnone
    obtain ⟨hb4, hcfgEq, herrFn⟩ := hblk4_cfg hnone
    subst hcfgEq
    iStart as [#hctx [houter [hslice [hdata [herrPre hu48]]]]]
    iPure hu48 with (ptsToUninit_va_bound (by omega)) as %hva
    have hva48 : (allocaBase 0).toNat + 48 ≤ 2 ^ 64 := by
      have hlim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
      omega
    iApply (wpBlock_step hb4)
    dsimp only [spqrDecodeVarintSlow_ir_4]
    iDestruct (Entails.of_eq (ptsToUninit_add (addr := allocaBase 0) (m := 8) (n := 40) (by omega)))
      with [hu48] as [hu8 hu40]
    wp_steps
    iMaterialize hu40 as ⟨%padBs, %hpad, hpadBuf⟩
    iDestruct (ptsTo_merge_u64_tail (allocaBase 0) invalidVarintKindWord padBs hpad)
      with [hu8 hpadBuf] as h48
    let kindBs := leBytes64 invalidVarintKindWord ++ padBs
    have hlen48 : kindBs.length = 48 := by simp [kindBs, hpad]
    iDestruct (herrFn (allocaBase 0) kindBs) with [#hctx] as #hcall
    wp_call (CallSpec.ofAbiSpec (.c 2 1 errStackNeed .sysv)
      (prostErrFromCallSpec (allocaBase 0) kindBs errStackNeed errPre errPost))
    · exact Nat.le_refl _
    · iSplit
      · dsimp only [prostDecodeErrorFromSym]; iExact #hcall
      iSplitL [h48 herrPre]
      · dsimp only [CallSpec.ofAbiSpec, prostErrFromCallSpec, AtomSep.ABI.V2.CallSig.c,
          AtomSep.ABI.V2.CallSig.regsOfVals, AtomSep.ABI.V2.CallSig.argLocs,
          AtomSep.ABI.V2.RegLoc.gprs, AtomSep.ABI.V2.RegLoc.write, AtomSep.ABI.V2.AbiVal.as64,
          List.finRange, List.take, List.map]
        iFrame!
      dsimp only [CallSpec.ofAbiSpec, prostErrFromCallSpec, AtomSep.ABI.V2.CallSig.c,
        AtomSep.ABI.V2.CallSig.regsOfVals, AtomSep.ABI.V2.CallSig.retLocs,
        AtomSep.ABI.V2.RegLoc.gprs, AtomSep.ABI.V2.RegLoc.write, AtomSep.ABI.V2.AbiVal.as64,
        List.finRange, List.take, List.map]
      iIntros %r0 [h48 herrPost]
      iMod (ptsTo_uninit_of_full (allocaBase 0) kindBs) with [h48] as hu48
      rw [hlen48]
      wp_steps; wp_ret_raw
      dsimp only [post, decodeVarintSlowRetPost, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal,
        List.map, CallSpec.listGetD, CallSpec.a64, AtomSep.ABI.V2.AbiVal.as64]
      rw [hnone]; dsimp only
      iFrame!
      iExists padBs
      iFrame!
  have hblk21 : ∀ (acc : BitVec 64), 9 < bs.length →
      varintSlow bs = varintSlowAux 9 acc ((bs.drop 9).take 1) →
      (□ ctx ∗ ptsToU64 outerPtr dqOuter sliceCellPtr ∗
        SliceRefOwn sliceCellPtr (dataPtr + 9#64) (bs.length - 9) ∗
        ptsTo dataPtr dqData bs ∗ errPre ∗ ptsToUninit (allocaBase 0) 48) ⊢
      wpBlock onExit cfg fn allocaBase post 21
        [.i64 dataPtr, .i64 (BitVec.ofNat 64 bs.length), .i64 sliceCellPtr, .i64 acc] tailPost := by
    intro acc hgt9 hinv
    have hsub10 : BitVec.ofNat 64 bs.length - 10#64 = BitVec.ofNat 64 (bs.length - 10) :=
      bv64_ofNat_sub (by omega) hbs_lt
    have hmin10 : min 10 bs.length = 10 := by omega
    iStart as [#hctx [houter [hslice [hdata [herrPre hu48]]]]]
    iDestruct (sliceRefOwn_open sliceCellPtr (dataPtr + 9#64) (bs.length - 9))
      with [hslice] as [hsp hlen]
    iApply (wpBlock_step (hblks 21 (by decide)))
    dsimp only [spqrDecodeVarintSlow_ir_21]
    iFocusRo hdata at 9, 1 as [hbyte hback]
    rw [list_take1_drop hgt9]
    wp_steps
    iApplyWand hback hbyte as hdata
    rw [hsub10]
    iDestruct (sliceRefOwn_close sliceCellPtr (dataPtr + 10#64) (bs.length - 10))
      with [hsp hlen] as hslice
    let b9 := bs[9]'hgt9
    have htake : (bs.drop 9).take 1 = [b9] := by simpa [b9] using drop_take_cons hgt9 (by omega)
    wp_branch hneg
    · have hnle : ¬ (b9.toNat ≤ 0x7f) := (bv_s64_bit63 b9).mp hneg
      have hnone : varintSlow bs = none := by rw [hinv, htake]; simp [varintSlowAux, hnle]
      iApply (hblk4 acc hnone)
      rw [hmin10]; iFrame!
    · have hle7f : b9.toNat ≤ 0x7f := Classical.byContradiction fun hn => by
        have h1 := (bv_s64_bit63 b9).mpr hn; rw [hneg] at h1; cases h1
      iApply (wpBlock_step (hblks 22 (by decide)))
      dsimp only [spqrDecodeVarintSlow_ir_22]
      wp_steps
      wp_branch hhi
      · have hge2 : 2 ≤ b9.toNat := bv_s64_hi1_true hle7f hhi
        have hnone : varintSlow bs = none := by rw [hinv, htake]; simp [varintSlowAux, hle7f, hge2]
        iApply (hblk4 acc hnone)
        rw [hmin10]; iFrame!
      · have hle1 : b9.toNat ≤ 1 := bv_s64_hi1_false hle7f hhi
        have hsome : varintSlow bs = some (acc ||| ((b9 &&& 0x7f#8).zeroExtend 64 <<< 63), 10) := by
          rw [hinv, htake]; simp [varintSlowAux, hle7f, show ¬ (2 ≤ b9.toNat) by omega]
        iApply (wpBlock_step (hblks 23 (by decide)))
        dsimp only [spqrDecodeVarintSlow_ir_23]
        wp_steps; rw [bv_b9_shl63 hle1]
        wp_ret_raw
        dsimp only [post, decodeVarintSlowRetPost]; rw [hsome]; dsimp only
        iFrame!
  have hstageBody : ∀ {k : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ 8) (acc : BitVec 64), k < bs.length →
      varintSlow bs = varintSlowAux k acc ((bs.drop k).take (10 - k)) →
      (∀ acc', varintSlow bs = varintSlowAux (k + 1) acc' ((bs.drop (k + 1)).take (10 - (k + 1))) →
        (□ ctx ∗ ptsToU64 outerPtr dqOuter sliceCellPtr ∗
          SliceRefOwn sliceCellPtr (dataPtr + BitVec.ofNat 64 (k + 1)) (bs.length - (k + 1)) ∗
          ptsTo dataPtr dqData bs ∗ errPre ∗ ptsToUninit (allocaBase 0) 48) ⊢
        wpBlock onExit cfg fn allocaBase post (2 * k + 4)
          [.i64 (BitVec.ofNat 64 bs.length), .i64 acc', .i64 dataPtr, .i64 sliceCellPtr] tailPost) →
      (□ ctx ∗ ptsToU64 outerPtr dqOuter sliceCellPtr ∗
        SliceRefOwn sliceCellPtr (dataPtr + BitVec.ofNat 64 k) (bs.length - k) ∗
        ptsTo dataPtr dqData bs ∗ errPre ∗ ptsToUninit (allocaBase 0) 48) ⊢
      wpBlock onExit cfg fn allocaBase post (2 * k + 3)
        [.i64 dataPtr, .i64 (BitVec.ofNat 64 bs.length), .i64 sliceCellPtr, .i64 acc] tailPost := by
    intro k hk1 hk2 acc hgt hinv hnext
    iStart as [#hctx [houter [hslice [hdata [herrPre hu48]]]]]
    iDestruct (sliceRefOwn_open sliceCellPtr (dataPtr + BitVec.ofNat 64 k) (bs.length - k))
      with [hslice] as [hsp hlen]
    iApply (wpBlock_step (by rw [hblks (2 * k + 3) (by omega)]; exact blocks_stageBody hk1 hk2))
    dsimp only [stageBodyBlk]
    iFocusRo hdata at k, 1 as [hbyte hback]
    rw [list_take1_drop hgt]
    wp_steps
    iApplyWand hback hbyte as hdata
    rw [bv64_ofNat_sub (by omega) hbs_lt, bv_s32_mask7, show (7 * k) % 64 = 7 * k by omega]
    iDestruct (sliceRefOwn_close sliceCellPtr (dataPtr + BitVec.ofNat 64 (k + 1)) (bs.length - (k + 1)))
      with [hsp hlen] as hslice
    let bk := bs[k]'hgt
    let acc' := acc ||| ((bk &&& 0x7f#8).zeroExtend 64 <<< (7 * k))
    have htake := drop_take_cons hgt (by omega)
    wp_branch hdone
    · have hle7f : bk.toNat ≤ 0x7f := (bv_s32_bit31_zero bk).mp hdone
      have hsome : varintSlow bs = some (acc', k + 1) := by
        rw [hinv, htake]; simp [varintSlowAux, hle7f, show k ≠ 9 by omega, acc', bk]
      iApply (hblk2 acc' (k + 1) hsome)
      iFrame!
    · have hnle : ¬ (bk.toNat ≤ 0x7f) := fun h => by
        have h1 := (bv_s32_bit31_zero bk).mpr h; rw [hdone] at h1; cases h1
      have hinv' : varintSlow bs = varintSlowAux (k + 1) acc' ((bs.drop (k + 1)).take (10 - (k + 1))) := by
        rw [hinv, htake]; simp [varintSlowAux, hnle, acc', bk]
      iApply (hnext acc' hinv')
      iFrame!
  have hstageChk : ∀ {k : Nat} (hk1 : 2 ≤ k) (hk2 : k ≤ 9) (acc : BitVec 64), k ≤ bs.length →
      varintSlow bs = varintSlowAux k acc ((bs.drop k).take (10 - k)) →
      (k < bs.length →
        (□ ctx ∗ ptsToU64 outerPtr dqOuter sliceCellPtr ∗
          SliceRefOwn sliceCellPtr (dataPtr + BitVec.ofNat 64 k) (bs.length - k) ∗
          ptsTo dataPtr dqData bs ∗ errPre ∗ ptsToUninit (allocaBase 0) 48) ⊢
        wpBlock onExit cfg fn allocaBase post (2 * k + 3)
          [.i64 dataPtr, .i64 (BitVec.ofNat 64 bs.length), .i64 sliceCellPtr, .i64 acc] tailPost) →
      (□ ctx ∗ ptsToU64 outerPtr dqOuter sliceCellPtr ∗
        SliceRefOwn sliceCellPtr (dataPtr + BitVec.ofNat 64 k) (bs.length - k) ∗
        ptsTo dataPtr dqData bs ∗ errPre ∗ ptsToUninit (allocaBase 0) 48) ⊢
      wpBlock onExit cfg fn allocaBase post (2 * k + 2)
        [.i64 (BitVec.ofNat 64 bs.length), .i64 acc, .i64 dataPtr, .i64 sliceCellPtr] tailPost := by
    intro k hk1 hk2 acc hle hinv hnext
    iStart as [#hctx [houter [hslice [hdata [herrPre hu48]]]]]
    iApply (wpBlock_step (by rw [hblks (2 * k + 2) (by omega)]; exact blocks_stageChk hk1 hk2))
    dsimp only [stageChkBlk]
    wp_steps
    wp_branch heq
    · have hlenk : bs.length = k := (bv64_ofNat_eq_iff hbs_lt (by omega)).mp (by simpa using heq)
      have hnone : varintSlow bs = none := by
        rw [hinv, List.drop_eq_nil_of_le (by omega)]; simp [varintSlowAux]
      iApply (hblk4 acc hnone)
      rw [show min 10 bs.length = k by omega]; iFrame!
    · have hnek : bs.length ≠ k := fun h => by
        have := (bv64_ofNat_eq_iff hbs_lt (by omega)).mpr h; simp [this] at heq
      iApply (hnext (by omega))
      iFrame!
  have hstages : ∀ (n : Nat), n ≤ 7 →
      ∀ (acc : BitVec 64), (9 - n) ≤ bs.length →
        varintSlow bs = varintSlowAux (9 - n) acc ((bs.drop (9 - n)).take (10 - (9 - n))) →
        (□ ctx ∗ ptsToU64 outerPtr dqOuter sliceCellPtr ∗
          SliceRefOwn sliceCellPtr (dataPtr + BitVec.ofNat 64 (9 - n)) (bs.length - (9 - n)) ∗
          ptsTo dataPtr dqData bs ∗ errPre ∗ ptsToUninit (allocaBase 0) 48) ⊢
        wpBlock onExit cfg fn allocaBase post (2 * (9 - n) + 2)
          [.i64 (BitVec.ofNat 64 bs.length), .i64 acc, .i64 dataPtr, .i64 sliceCellPtr] tailPost := by
    intro n
    induction n with
    | zero =>
      intro _ acc hle hinv
      exact hstageChk (k := 9) (by omega) (by omega) acc hle hinv (fun hgt => hblk21 acc hgt hinv)
    | succ m ih =>
      intro hm acc hle hinv
      have hk1 : 2 ≤ 9 - (m + 1) := by omega
      have hk2 : 9 - (m + 1) ≤ 8 := by omega
      have hsucc : 9 - (m + 1) + 1 = 9 - m := by omega
      have hblk_eq : 2 * (9 - (m + 1)) + 4 = 2 * (9 - m) + 2 := by omega
      exact hstageChk hk1 (by omega) acc hle hinv fun hgt =>
        hstageBody (by omega) hk2 acc hgt hinv fun acc' hinv' => by
          rw [hblk_eq, hsucc]
          exact ih (by omega) acc' (by omega) (hsucc ▸ hinv')
  -- Entry: Blocks 0, 1, 3
  iDestruct (sliceRefOwn_open sliceCellPtr dataPtr bs.length) with [hslice] as [hsp hlen]
  iDestruct (ptsToU64_open outerPtr dqOuter sliceCellPtr) with [houter] as houter
  iApply (wpBlock_step (hblks 0 (by decide)))
  dsimp only [spqrDecodeVarintSlow_ir_0]
  wp_steps
  iDestruct (ptsToU64_close outerPtr dqOuter sliceCellPtr) with [houter] as houter
  wp_branch hlen0
  · have hlen_z : bs.length = 0 := (bv64_ofNat_eq_iff hbs_lt (by omega)).mp (by simpa using hlen0)
    have hnone : varintSlow bs = none := by rw [List.eq_nil_of_length_eq_zero hlen_z]; rfl
    iDestruct (sliceRefOwn_close sliceCellPtr dataPtr bs.length) with [hsp hlen] as hslice
    iApply (hblk4 a1 hnone)
    rw [show min 10 bs.length = 0 by omega, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero]
    iFrame!
  · have hpos : 0 < bs.length := by
      have hne : bs.length ≠ 0 := fun h => by
        have := (bv64_ofNat_eq_iff hbs_lt (by omega)).mpr h; simp [this] at hlen0
      omega
    iApply (wpBlock_step (hblks 1 (by decide)))
    dsimp only [spqrDecodeVarintSlow_ir_1]
    iFocusRo hdata at 0, 1 as [hbyte hback]
    rw [list_take1_zero hpos]
    wp_steps
    iApplyWand hback hbyte as hdata
    rw [bv64_ofNat_sub (by omega) hbs_lt, bv_b0_mask7]
    iDestruct (sliceRefOwn_close sliceCellPtr (dataPtr + 1#64) (bs.length - 1))
      with [hsp hlen] as hslice
    let b0 := bs[0]'hpos
    let acc1 := (b0 &&& 0x7f#8).zeroExtend 64
    have htake0 : bs.take 10 = b0 :: (bs.drop 1).take 9 := by
      simpa [b0] using drop_take_cons hpos (by omega)
    wp_branch hb0
    · have hnle : ¬ (b0.toNat ≤ 0x7f) := (bv_b0_bit7 b0).mp hb0
      have hinv1 : varintSlow bs = varintSlowAux 1 acc1 ((bs.drop 1).take 9) := by
        unfold varintSlow; rw [htake0]; simp [varintSlowAux, hnle, acc1]
      iApply (wpBlock_step (hblks 3 (by decide)))
      dsimp only [spqrDecodeVarintSlow_ir_3]
      wp_steps
      wp_branch hne1
      · have hgt1 : 1 < bs.length := by
          have hne := bv64_ne1_true hne1
          have : bs.length ≠ 1 := fun h => hne (by rw [h])
          omega
        iApply (hstageBody (k := 1) (by omega) (by omega) acc1 hgt1 hinv1 fun acc2 hinv2 =>
          hstages 7 (by omega) acc2 (by omega) hinv2)
        iFrame!
      · have hlen1 : bs.length = 1 := by
          have heq := bv64_ne1_false hne1
          exact (bv64_ofNat_eq_iff hbs_lt (by omega)).mp (beq_iff_eq.mpr heq)
        have hnone : varintSlow bs = none := by
          rw [hinv1, List.drop_eq_nil_of_le (by omega)]; simp [varintSlowAux]
        iApply (hblk4 acc1 hnone)
        rw [show min 10 bs.length = 1 by omega]; iFrame!
    · have hle7f : b0.toNat ≤ 0x7f := Classical.byContradiction fun hn => by
        have h1 := (bv_b0_bit7 b0).mpr hn; rw [hb0] at h1; cases h1
      have hsome1 : varintSlow bs = some (acc1, 1) := by
        unfold varintSlow; rw [htake0]; simp [varintSlowAux, hle7f, acc1]
      iApply (hblk2 acc1 1 hsome1)
      iFrame!

private def decodeVarintSlowV2Spec (outerPtr sliceCellPtr dataPtr : BitVec 64)
    (dqOuter dqData : Dfrac) (bs : List (BitVec 8))
    (errStackNeed : Nat) (errPre : SepProp)
    (errPost : List (BitVec 8) → BitVec 64 → SepProp) : CallSpec where
  sig := CallSig.c 2 2 (64 + errStackNeed)
  pre := fun args =>
    ⌜CallSpec.a64 args 0 = outerPtr ∧
      bs.length < 2 ^ 64 ∧
      dataPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsToU64 outerPtr dqOuter sliceCellPtr ∗
    SliceRefOwn sliceCellPtr dataPtr bs.length ∗
    ptsTo dataPtr dqData bs ∗
    errPre
  post := fun _ rets =>
    match varintSlow bs with
    | some (val, k) =>
      ⌜CallSpec.a64 rets 0 = 0#64 ∧ CallSpec.a64 rets 1 = val⌝ ∗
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
        ⌜CallSpec.a64 rets 0 = 1#64 ∧ padBs.length = 40⌝ ∗
        errPost (leBytes64 invalidVarintKindWord ++ padBs) (CallSpec.a64 rets 1)

private def decodeVarintSlowSomeV2Spec (outerPtr sliceCellPtr dataPtr : BitVec 64)
    (dqOuter dqData : Dfrac) (bs : List (BitVec 8)) (val : BitVec 64) (k : Nat) : CallSpec where
  sig := CallSig.c 2 2 64
  pre := fun args =>
    ⌜CallSpec.a64 args 0 = outerPtr ∧
      bs.length < 2 ^ 64 ∧
      dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      varintSlow bs = some (val, k)⌝ ∗
    ptsToU64 outerPtr dqOuter sliceCellPtr ∗
    SliceRefOwn sliceCellPtr dataPtr bs.length ∗
    ptsTo dataPtr dqData bs
  post := fun _ rets =>
    ⌜CallSpec.a64 rets 0 = 0#64 ∧ CallSpec.a64 rets 1 = val⌝ ∗
    ptsToU64 outerPtr dqOuter sliceCellPtr ∗
    SliceRefOwn sliceCellPtr (dataPtr + BitVec.ofNat 64 k) (bs.length - k) ∗
    ptsTo dataPtr dqData bs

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
  have hven_live : ∀ off ∈ spqrDecodeVarintSlowMachCFG.liveCallOffsets,
      pl.veneerAt decodeVarintSlowAtom.id off = none := fun off hoff => by
    have hoff58 : off = 0x58 := by revert off hoff; decide +kernel
    rw [hoff58]; exact hven
  let v2Spec := decodeVarintSlowV2Spec outerPtr sliceCellPtr dataPtr dqOuter dqData bs
    errStackNeed errPre errPost
  refine AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl)
    (fun _ _ => by
      dsimp only [v2Spec, decodeVarintSlowV2Spec, decodeVarintSlowSpec, DecodeVarintSlowPost,
        CallSpec.toAbiSpec, CallSig.c, CallSig.readRets, CallSpec.a64, AtomSep.ABI.V2.AbiVal.as64]
      cases varintSlow bs <;> exact Entails.rfl)
    (liftFn_abiCallOk_liveVen decodeVarintSlowAtom spqrDecodeVarintSlowMachCFG
      spqrDecodeVarintSlowHints spqrDecodeVarintSlowIR v2Spec errStackNeed
      hcode hven_live spqrDecodeVarintSlow_decompiled ?_
      (hstack := rfl)
      (hnoGot := by decide +kernel)
      (hentry0 := by decide +kernel)
      (hchkShape := by dsimp only [v2Spec, decodeVarintSlowV2Spec, CallSig.c]; decide +kernel)
      (hstrong := by decide +kernel))
  intro allocaBase args hm
  dsimp only [v2Spec, decodeVarintSlowV2Spec, CallSig.c] at hm
  rw [show AtomSep.ABI.V2.RegLoc.gprs 2 = [.x 0, .x 1] from rfl] at hm
  obtain ⟨x0, x1, rfl⟩ : ∃ x0 x1, args = [.i64 x0, .i64 x1] := by
    rcases args with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · exact False.elim hm
    · exact False.elim hm.2
    · rcases v0 with _ | x0 | _ | _ <;> try exact False.elim hm.1
      rcases v1 with _ | x1 | _ | _ <;> try exact False.elim hm.2.1
      exact ⟨x0, x1, rfl⟩
    · exact False.elim hm.2.2
  rw [show spqrDecodeVarintSlowIR.allocas = [48] from rfl,
    show spqrDecodeVarintSlowIR.entry = 0 from rfl]
  dsimp only [allocasUninit]
  rw [show (fun retVals : List Val =>
        v2Spec.post (VDec.V2.abiValsOfVals [.i64 x0, .i64 x1]) (VDec.V2.abiValsOfVals retVals) ∗
          ptsToUninit (allocaBase 0) 48 ∗ emp) =
      (fun rv => decodeVarintSlowRetPost outerPtr sliceCellPtr dataPtr dqOuter dqData bs errPre errPost rv ∗
          ptsToUninit (allocaBase 0) 48) by
    funext rv; rw [sepConj_emp]; rfl]
  rw [show (fun rv : List Val =>
        v2Spec.post (VDec.V2.abiValsOfVals [.i64 x0, .i64 x1]) (VDec.V2.abiValsOfVals rv)) =
      decodeVarintSlowRetPost outerPtr sliceCellPtr dataPtr dqOuter dqData bs errPre errPost by rfl]
  dsimp only [v2Spec, decodeVarintSlowV2Spec, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map,
    CallSpec.listGetD, CallSpec.a64, AtomSep.ABI.V2.AbiVal.as64]
  simp only [sepConj_emp]
  iStart as [#hctx [[%hp [houter [hslice [hdata herrPre]]]] hu48]]
  rcases hp with ⟨hx0, hbs_lt, hbnd⟩
  subst hx0
  have hwp := decode_varint_slow_wp_ok (onExit := onExit) (pl := pl) (ctx := ctx)
    spqrDecodeVarintSlowIR _ allocaBase x0 sliceCellPtr dataPtr x1
    dqOuter dqData bs errStackNeed errPre errPost hbs_lt hbnd (fun _ _ => rfl) fun _ =>
      ⟨rfl, rfl, fun kp kb => fnSpecAt_of_abiCallOk_c 2 1 (herr_from kp kb)⟩
  iApply (hwp); iFrame!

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
  have hdead_blks : ∀ b, b ≠ 4 →
      (spqrDecodeVarintSlowIR.markDeadBlocks [4]).blocks[b]? = spqrDecodeVarintSlowIR.blocks[b]? := by
    intro b hb
    by_cases hlt : b < 24
    · match b, hb, hlt with
      | 0, _, _ | 1, _, _ | 2, _, _ | 3, _, _ | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _
      | 9, _, _ | 10, _, _ | 11, _, _ | 12, _, _ | 13, _, _ | 14, _, _ | 15, _, _ | 16, _, _
      | 17, _, _ | 18, _, _ | 19, _, _ | 20, _, _ | 21, _, _ | 22, _, _ | 23, _, _ => rfl
      | _ + 24, _, hlt => omega
    · simp only [List.getElem?_eq_none (by show 24 ≤ b; omega :
          (spqrDecodeVarintSlowIR.markDeadBlocks [4]).blocks.length ≤ b),
        List.getElem?_eq_none (by show 24 ≤ b; omega : spqrDecodeVarintSlowIR.blocks.length ≤ b)]
  have hven_dead : ∀ off ∈ (spqrDecodeVarintSlowMachCFG.markDeadBlocks [4]).liveCallOffsets,
      pl.veneerAt decodeVarintSlowAtom.id off = none := fun off hoff => by
    have hnil : (spqrDecodeVarintSlowMachCFG.markDeadBlocks [4]).liveCallOffsets = [] := by decide +kernel
    rw [hnil] at hoff; cases hoff
  let v2Spec := decodeVarintSlowSomeV2Spec outerPtr sliceCellPtr dataPtr dqOuter dqData bs val k
  refine AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (liftFn_abiCallOk_liveVen_deadBlocks decodeVarintSlowAtom spqrDecodeVarintSlowMachCFG
      spqrDecodeVarintSlowHints spqrDecodeVarintSlowIR v2Spec [4] 0
      hcode hven_dead spqrDecodeVarintSlow_decompiled ?_
      (hstack := rfl)
      (hnoGot := by decide +kernel)
      (hentry0 := by decide +kernel)
      (hchkShape := by dsimp only [v2Spec, decodeVarintSlowSomeV2Spec, CallSig.c]; decide +kernel)
      (hstrong := by decide +kernel))
  intro allocaBase args hm
  dsimp only [v2Spec, decodeVarintSlowSomeV2Spec, CallSig.c] at hm ⊢
  rw [show AtomSep.ABI.V2.RegLoc.gprs 2 = [.x 0, .x 1] from rfl] at hm
  obtain ⟨x0, x1, rfl⟩ : ∃ x0 x1, args = [.i64 x0, .i64 x1] := by
    rcases args with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · exact False.elim hm
    · exact False.elim hm.2
    · rcases v0 with _ | x0 | _ | _ <;> try exact False.elim hm.1
      rcases v1 with _ | x1 | _ | _ <;> try exact False.elim hm.2.1
      exact ⟨x0, x1, rfl⟩
    · exact False.elim hm.2.2
  rw [show (spqrDecodeVarintSlowIR.markDeadBlocks [4]).allocas = [48] from rfl,
    show (spqrDecodeVarintSlowIR.markDeadBlocks [4]).entry = 0 from rfl]
  dsimp only [VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map, CallSpec.listGetD,
    CallSpec.a64, AtomSep.ABI.V2.AbiVal.as64, allocasUninit]
  simp only [sepConj_emp]
  iStart as [#hctx [[%hp [houter [hslice hdata]]] hu48]]
  rcases hp with ⟨hx0, hbs_lt, hbnd, hres⟩
  subst hx0
  have hwp := decode_varint_slow_wp_ok (onExit := onExit) (pl := pl) (ctx := ctx)
    (spqrDecodeVarintSlowIR.markDeadBlocks [4])
    (CallCfg.ofFn pl (spqrDecodeVarintSlowMachCFG.markDeadBlocks [4]) spqrDecodeVarintSlowHints 0 .sysv)
    allocaBase x0 sliceCellPtr dataPtr x1
    dqOuter dqData bs 0 emp (fun _ _ => emp) hbs_lt hbnd hdead_blks
    (fun hnone => by rw [hres] at hnone; cases hnone)
  have hpost_eq : decodeVarintSlowRetPost x0 sliceCellPtr dataPtr dqOuter dqData bs emp (fun _ _ => emp) =
      (fun rv =>
        ⌜CallSpec.a64 (VDec.V2.abiValsOfVals rv) 0 = 0#64 ∧
          CallSpec.a64 (VDec.V2.abiValsOfVals rv) 1 = val⌝ ∗
        ptsToU64 x0 dqOuter sliceCellPtr ∗
        SliceRefOwn sliceCellPtr (dataPtr + BitVec.ofNat 64 k) (bs.length - k) ∗
        ptsTo dataPtr dqData bs) := by
    funext rv; dsimp only [decodeVarintSlowRetPost]; rw [hres, sepConj_emp]
  rw [hpost_eq] at hwp
  rw [show (fun retVals : List Val =>
        (⌜CallSpec.a64 (VDec.V2.abiValsOfVals retVals) 0 = 0#64 ∧
            CallSpec.a64 (VDec.V2.abiValsOfVals retVals) 1 = val⌝ ∗
          ptsToU64 x0 dqOuter sliceCellPtr ∗
          SliceRefOwn sliceCellPtr (dataPtr + BitVec.ofNat 64 k) (bs.length - k) ∗
          ptsTo dataPtr dqData bs) ∗
          ptsToUninit (allocaBase 0) 48 ∗ emp) =
      (fun retVals : List Val =>
        (⌜CallSpec.a64 (VDec.V2.abiValsOfVals retVals) 0 = 0#64 ∧
            CallSpec.a64 (VDec.V2.abiValsOfVals retVals) 1 = val⌝ ∗
          ptsToU64 x0 dqOuter sliceCellPtr ∗
          SliceRefOwn sliceCellPtr (dataPtr + BitVec.ofNat 64 k) (bs.length - k) ∗
          ptsTo dataPtr dqData bs) ∗
          ptsToUninit (allocaBase 0) 48) by
    funext _; rw [sepConj_emp]]
  iApply (hwp); iFrame!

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
