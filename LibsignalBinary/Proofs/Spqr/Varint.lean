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
import GeneratedLean.VDec.SpqrDecodeVarintSlowDecomp
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge

/-!
# `prost::encoding::varint::decode_varint_slow` Verification (`LibsignalBinary.Proofs.Spqr.Varint`)

Proves `0-sorry` `AbiCallOk` contracts for
`_RINvNtNtCslxaXlBbp2xk_5prost8encoding6varint18decode_varint_slowQRShECs9vWyNfiRYgx_4spqr`
in `GeneratedLean.SpqrAtoms` via `ProofLib.VDec` (`GeneratedLean.VDec.SpqrDecodeVarintSlowDecomp`),
connected to `CryptoVerification.LibsignalTripleRatchet.varintSlow`,
`CryptoVerification.LibsignalProtoCodec.decodeVarint` (`VarintBridge`), and
`CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.Varint

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches sepExists
  sepExists_intro sepExists_elim sepExists_mono sepConj_mono_left sepConj_mono_right sepConj_assoc
  bupd_frame_l bupd_frame_r bupd_mono bupd_sepExists ptsTo_uninit_of_full ptsToUninit_add ptsTo_append
  pure_sepConj_intro_left pure_sepConj_elim_left PtsToFocusedRest subPState
  ptsTo_focus_eq_simplified ptsTo_unfocus_ro
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalProtoCodec (decodeVarint decodeVarintAux)
open CryptoVerification.LibsignalTripleRatchet (varintSlow varintSlowAux)
open CryptoVerification.LibsignalTripleRatchet.VarintBridge (varintSlow_some_iff)
open LibsignalBinary.Generated.Spqr (
  rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint18decode_varint_slowQRShECs9vWyNfiRYgx_4spqrAtom
)
open GeneratedLean.VDec.SpqrDecodeVarintSlowDecomp (
  spqrDecodeVarintSlowMachCFG spqrDecodeVarintSlowHints spqrDecodeVarintSlowIR
  spqrDecodeVarintSlow_decompiled spqrDecodeVarintSlow_all64
)
open VDec.IR (
  Op Term BasicBlock IRFn IRCallSpec CalleeEnv AllocaId Val IRReaches IRFnOk wpOps wpTerm
  allocasUninit envGet wpOps_load_keep wpOps_load8_u32_byte_dq
  wpOps_load8_s32_byte wpOps_store64_uninit wpOps_call1 wpTerm_conseq readSlice_one_eq
)
open VDec.Lift (
  abiCallSpec abiCallPost OnlyArgsRets CalleeAbiEnv calleeEnvOfList calleeAbiEnv_1
  calleeEntryOk_abi irFnOk_abi2 liftFnAtom_abi_sound_withMaxCalleeStack sepPure_frame_intro
)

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
        have hb80 : b < 0x80#8 ↔ b.toNat ≤ 0x7F := by
          change b.toNat < 128 ↔ b.toNat ≤ 127; omega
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

theorem prostErrFromCallSpec_frameX16 (kindPtr : BitVec 64) (kindBytes : List (BitVec 8))
    (errStackNeed : Nat) (errPre : SepProp)
    (errPost : List (BitVec 8) → BitVec 64 → SepProp) :
    (prostErrFromCallSpec kindPtr kindBytes errStackNeed errPre errPost).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem prostErrFromCallSpec_frameX30 (kindPtr : BitVec 64) (kindBytes : List (BitVec 8))
    (errStackNeed : Nat) (errPre : SepProp)
    (errPost : List (BitVec 8) → BitVec 64 → SepProp) :
    (prostErrFromCallSpec kindPtr kindBytes errStackNeed errPre errPost).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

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

theorem decodeVarintSlowSpec_frameX16 (outerPtr sliceCellPtr dataPtr : BitVec 64)
    (dqOuter dqData : Dfrac) (bs : List (BitVec 8))
    (errStackNeed : Nat) (errPre : SepProp)
    (errPost : List (BitVec 8) → BitVec 64 → SepProp) :
    (decodeVarintSlowSpec outerPtr sliceCellPtr dataPtr dqOuter dqData bs
      errStackNeed errPre errPost).FrameX16 := by
  refine ⟨fun _ _ => rfl, fun _ _ _ => ?_⟩
  cases varintSlow bs <;> rfl

theorem decodeVarintSlowSpec_frameX30 (outerPtr sliceCellPtr dataPtr : BitVec 64)
    (dqOuter dqData : Dfrac) (bs : List (BitVec 8))
    (errStackNeed : Nat) (errPre : SepProp)
    (errPost : List (BitVec 8) → BitVec 64 → SepProp) :
    (decodeVarintSlowSpec outerPtr sliceCellPtr dataPtr dqOuter dqData bs
      errStackNeed errPre errPost).FrameX30 := by
  refine ⟨fun _ _ => rfl, fun _ _ _ => ?_⟩
  cases varintSlow bs <;> rfl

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

theorem decodeVarintSlowSomeSpec_frameX16 (outerPtr sliceCellPtr dataPtr : BitVec 64)
    (dqOuter dqData : Dfrac) (bs : List (BitVec 8)) (val : BitVec 64) (k : Nat) :
    (decodeVarintSlowSomeSpec outerPtr sliceCellPtr dataPtr dqOuter dqData bs val k).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem decodeVarintSlowSomeSpec_frameX30 (outerPtr sliceCellPtr dataPtr : BitVec 64)
    (dqOuter dqData : Dfrac) (bs : List (BitVec 8)) (val : BitVec 64) (k : Nat) :
    (decodeVarintSlowSomeSpec outerPtr sliceCellPtr dataPtr dqOuter dqData bs val k).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 3. VDec Callee Adapter, Pure BitVector/List Helpers, & Unified IR Proof -/

private abbrev ErrHyp (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp)
    (bs : List (BitVec 8)) (errStackNeed : Nat) (errPre : SepProp)
    (errPost : List (BitVec 8) → BitVec 64 → SepProp) : Prop :=
  varintSlow bs = none →
    pl.veneerAt decodeVarintSlowAtom.id 0x58 = none ∧
    ∀ (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr prostDecodeErrorFromSym) ctx
        (prostErrFromCallSpec kindPtr kindBytes errStackNeed errPre errPost)

/-- Uninitialized-padding wrapper around `prostErrFromCallSpec` that materializes the 40-byte
uninitialized tail via `Reaches.materialize_uninit` and forgets the 48-byte buffer back to
`ptsToUninit` on return. -/
private def prostErrFromUninitPadSpec (kindPtr : BitVec 64) (errStackNeed : Nat) (errPre : SepProp)
    (errPost : List (BitVec 8) → BitVec 64 → SepProp) : AbiSpec where
  stackNeed := errStackNeed
  pre := fun rb =>
    ⌜rb.x0 = kindPtr ∧ kindPtr.toNat + 48 ≤ 2 ^ 64⌝ ∗
    ptsToU64 kindPtr .full invalidVarintKindWord ∗
    ptsToUninit (kindPtr + 8#64) 40 ∗
    errPre
  post := fun _ rb' =>
    ptsToUninit kindPtr 48 ∗
    sepExists fun padBs : List (BitVec 8) =>
      ⌜padBs.length = 40⌝ ∗ errPost (leBytes64 invalidVarintKindWord ++ padBs) rb'.x0

private theorem prostErrFromUninitPad_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (kindPtr : BitVec 64) (errStackNeed : Nat)
    (errPre : SepProp) (errPost : List (BitVec 8) → BitVec 64 → SepProp)
    (herr_from : ∀ (kp : BitVec 64) (kb : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr prostDecodeErrorFromSym) ctx
        (prostErrFromCallSpec kp kb errStackNeed errPre errPost)) :
    AbiCallOk onExit (pl.symAddr prostDecodeErrorFromSym) ctx
      (prostErrFromUninitPadSpec kindPtr errStackNeed errPre errPost) := by
  intro rb cap hsp hle
  dsimp only [prostErrFromUninitPadSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb.x0 = kindPtr ∧ kindPtr.toNat + 48 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsToU64 kindPtr .full invalidVarintKindWord ∗ ptsToUninit (kindPtr + 8#64) 40 ∗ errPre))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hbnd⟩ => ?_)
  refine Reaches.mono_pre
    (P' := ptsToUninit (kindPtr + 8#64) 40 ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToU64 kindPtr .full invalidVarintKindWord ∗ errPre))
    (by sep_perm) (Reaches.materialize_uninit (kindPtr + 8#64) 40 fun padBs hpad => ?_)
  have hmerge : (ptsToU64 kindPtr .full invalidVarintKindWord ∗ ptsTo (kindPtr + 8#64) .full padBs) =
      ptsTo kindPtr .full (leBytes64 invalidVarintKindWord ++ padBs) := by
    have hl8 : (leBytes64 invalidVarintKindWord).length = 8 := rfl
    exact (ptsTo_append (dq := .full) (addr := kindPtr)
      (bs1 := leBytes64 invalidVarintKindWord) (bs2 := padBs) (by rw [hl8, hpad]; omega)).symm
  have hlen48 : (leBytes64 invalidVarintKindWord ++ padBs).length = 48 := by
    rw [List.length_append, hpad]; rfl
  have hcall := herr_from kindPtr (leBytes64 invalidVarintKindWord ++ padBs) rb cap hsp hle
  dsimp only [prostErrFromCallSpec] at hcall
  refine Reaches.bupd_post (Reaches.conseq ?_ (fun _ => ?_) hcall)
  · rw [← hmerge]
    exact Entails.trans (pure_sepConj_intro_left (And.intro hx0 (And.intro hbnd hlen48)) Entails.rfl) (by sep_perm)
  · have huninit : ptsTo kindPtr .full (leBytes64 invalidVarintKindWord ++ padBs) ⊢ |==> ptsToUninit kindPtr 48 := by
      rw [← hlen48]; exact ptsTo_uninit_of_full _ _
    refine Entails.trans (sepConj_mono_right _ (sepExists_mono fun rb' => ?_))
      (Entails.trans (sepConj_mono_right _ (bupd_sepExists _)) (bupd_frame_l _ _))
    have hpack : errPost (leBytes64 invalidVarintKindWord ++ padBs) rb'.x0 ⊢
        sepExists fun ys : List (BitVec 8) =>
          ⌜ys.length = 40⌝ ∗ errPost (leBytes64 invalidVarintKindWord ++ ys) rb'.x0 :=
      Entails.trans (pure_sepConj_intro_left hpad Entails.rfl)
        (sepExists_intro (fun ys : List (BitVec 8) => ⌜ys.length = 40⌝ ∗ errPost (leBytes64 invalidVarintKindWord ++ ys) rb'.x0) padBs)
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (Entails.trans (Carbon.sepConj_mono huninit hpack) (bupd_frame_r _ _))))) ?_
    exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l _ _)))
      (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (bupd_frame_l _ _))

private def decodeVarintSlowCallees (pl : LinkPlacement) (bs : List (BitVec 8))
    (errStackNeed : Nat) (errPre : SepProp)
    (errPost : List (BitVec 8) → BitVec 64 → SepProp) : CalleeEnv :=
  calleeEnvOfList pl spqrDecodeVarintSlowMachCFG.symSigs [
    fun s => varintSlow bs = none ∧
      ∃ kindPtr, s = abiCallSpec 2 1 (prostErrFromUninitPadSpec kindPtr errStackNeed errPre errPost)]

private theorem decodeVarintSlowAtom_reloc_off :
    ∀ r ∈ decodeVarintSlowAtom.relocs, r.offset = 0x58 := by
  decide

private theorem decodeVarintSlowCallees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (bs : List (BitVec 8)) (errStackNeed : Nat)
    (errPre : SepProp) (errPost : List (BitVec 8) → BitVec 64 → SepProp)
    (herr : ErrHyp onExit pl ctx bs errStackNeed errPre errPost) :
    CalleeAbiEnv onExit decodeVarintSlowAtom pl ctx errStackNeed
      spqrDecodeVarintSlowMachCFG.symSigs
      (decodeVarintSlowCallees pl bs errStackNeed errPre errPost)
      spqrDecodeVarintSlowMachCFG.sretSyms := by
  refine calleeAbiEnv_1 ?_
  intro off tgt ac rc irSpec hP hsig hreloc hac hrc
  have hnone : varintSlow bs = none := hP.1
  obtain ⟨hven, herr_from⟩ := herr hnone
  have hnoVen : ∀ r ∈ decodeVarintSlowAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.target = .sym prostDecodeErrorFromSym false →
      pl.veneerAt decodeVarintSlowAtom.id r.offset = none := fun r hr _ _ => by
    rw [decodeVarintSlowAtom_reloc_off r hr]; exact hven
  exact calleeEntryOk_abi (symId := 0) (symName := prostDecodeErrorFromSym) (argCount := 2) (retCount := 1)
    (P := fun s => varintSlow bs = none ∧ ∃ kp, s = abiCallSpec 2 1 (prostErrFromUninitPadSpec kp errStackNeed errPre errPost))
    rfl hnoVen (fun _ h => by
      rcases h with ⟨_, kp, hEq⟩
      exact ⟨prostErrFromUninitPadSpec kp errStackNeed errPre errPost, hEq, {}, Nat.le_refl _,
        prostErrFromUninitPad_ok kp errStackNeed errPre errPost herr_from⟩)
    (by decide) (by decide) (by decide) off tgt ac rc irSpec hP hsig hreloc hac hrc

private theorem bv_b0_mask7 : ∀ b : BitVec 8, (b.zeroExtend 32).zeroExtend 64 &&& 0x7f#64 = (b &&& 0x7f#8).zeroExtend 64 := by decide
private theorem bv_b0_bit7 : ∀ b : BitVec 8, ((b.zeroExtend 32).zeroExtend 64).getLsbD 7 = true ↔ ¬ (b.toNat ≤ 0x7f) := by decide
private theorem bv_s32_mask7 : ∀ b : BitVec 8, (b.signExtend 32 &&& 0x7f#32).zeroExtend 64 = (b &&& 0x7f#8).zeroExtend 64 := by decide
private theorem bv_s32_bit31_zero : ∀ b : BitVec 8, (!((b.signExtend 32).zeroExtend 64).getLsbD 31) = true ↔ b.toNat ≤ 0x7f := by decide
private theorem bv_s64_bit63 : ∀ b : BitVec 8, (b.signExtend 64).getLsbD 63 = true ↔ ¬ (b.toNat ≤ 0x7f) := by decide
private theorem bv_s64_hi1_true {b : BitVec 8} (hle : b.toNat ≤ 0x7f)
    (h : ((subPState ((b.signExtend 64).truncate 32) 0x1#32).c && !((b.signExtend 64).truncate 32 == 0x1#32)) = true) :
    2 ≤ b.toNat := by
  revert b hle h; decide
private theorem bv_s64_hi1_false {b : BitVec 8} (hle : b.toNat ≤ 0x7f)
    (h : ((subPState ((b.signExtend 64).truncate 32) 0x1#32).c && !((b.signExtend 64).truncate 32 == 0x1#32)) = false) :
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

private theorem bv64_ofNat_eq_iff {n k : Nat} (hn : n < 2 ^ 64) (hk : k < 2 ^ 64) :
    (BitVec.ofNat 64 n == BitVec.ofNat 64 k) = true ↔ n = k := by
  simp only [beq_iff_eq]
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
  · intro h; subst h; rfl

private theorem drop_take_cons {bs : List (BitVec 8)} {k : Nat} (hk : k < bs.length) (h10 : k < 10) :
    (bs.drop k).take (10 - k) = bs[k] :: (bs.drop (k + 1)).take (10 - (k + 1)) := by
  rw [List.drop_eq_getElem_cons hk, show 10 - k = (10 - (k + 1)) + 1 by omega, List.take_succ_cons]

private theorem wpOps_load8_s64_byte {callees : CalleeEnv}
    {allocaBase : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {base : BitVec 64} {dq : Dfrac} {fullBs : List (BitVec 8)} {off : Nat}
    {k : List Val → SepProp → Prop}
    (hent : P ⊢ ptsTo base dq fullBs ∗ R)
    (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hoff : off < fullBs.length)
    (hnext : wpOps callees allocaBase rest
      (.i64 ((fullBs[off]'hoff).signExtend 64) :: env) (ptsTo base dq fullBs ∗ R) k) :
    wpOps callees allocaBase (.load .B8 true true addrIdx :: rest) env P k := by
  have hslice := readSlice_one_eq hoff
  refine wpOps.conseq hent (wpOps_load_keep (w := .B8) (signed := true) (out64 := true) (dq := dq)
    (bs := [fullBs[off]'hoff]) (R := PtsToFocusedRest base dq fullBs off 1 ∗ R) rfl
    (Entails.trans (sepConj_mono_left R (Entails.of_eq (ptsTo_focus_eq_simplified haddr (by omega) hslice)))
      (Entails.of_eq (sepConj_assoc _ _ _)))
    (by rw [← sepConj_assoc]; exact sepConj_mono_left R (ptsTo_unfocus_ro haddr hslice.symm))
    hnext)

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

private abbrev SlowState (ab : AllocaId → BitVec 64) (outerPtr sliceCellPtr dataPtr : BitVec 64)
    (dqOuter dqData : Dfrac) (bs : List (BitVec 8)) (errPre : SepProp) (consumed : Nat) : SepProp :=
  ptsToU64 outerPtr dqOuter sliceCellPtr ∗
  SliceRefOwn sliceCellPtr (dataPtr + BitVec.ofNat 64 consumed) (bs.length - consumed) ∗
  ptsTo dataPtr dqData bs ∗
  errPre ∗
  allocasUninit ab spqrDecodeVarintSlowIR.allocas 0

private theorem decode_varint_slow_ir_ok (pl : LinkPlacement)
    (outerPtr sliceCellPtr dataPtr : BitVec 64) (dqOuter dqData : Dfrac) (bs : List (BitVec 8))
    (errStackNeed : Nat) (errPre : SepProp) (errPost : List (BitVec 8) → BitVec 64 → SepProp) :
    IRFnOk spqrDecodeVarintSlowIR (decodeVarintSlowCallees pl bs errStackNeed errPre errPost)
      (abiCallSpec 2 2 (decodeVarintSlowSpec outerPtr sliceCellPtr dataPtr dqOuter dqData bs
        errStackNeed errPre errPost)) := by
  let callees := decodeVarintSlowCallees pl bs errStackNeed errPre errPost
  let spec := decodeVarintSlowSpec outerPtr sliceCellPtr dataPtr dqOuter dqData bs errStackNeed errPre errPost
  apply irFnOk_abi2; intro ab a0 a1
  dsimp only [spec, decodeVarintSlowSpec]
  rw [sepConj_assoc]
  refine IRReaches.pure_left fun ⟨hx0, hbs_lt, hbnd⟩ => ?_
  subst hx0
  let post : List Val → SepProp := fun rv =>
    abiCallPost spec [.i64 a0, .i64 a1] 2 rv ∗ allocasUninit ab spqrDecodeVarintSlowIR.allocas 0
  let tailPost : List Val → SepProp := abiCallPost spec [.i64 a0, .i64 a1] 2
  have hblk2 : ∀ (val : BitVec 64) (k : Nat), varintSlow bs = some (val, k) →
      IRReaches spqrDecodeVarintSlowIR callees ab post 2 [.i64 val]
        (SlowState ab a0 sliceCellPtr dataPtr dqOuter dqData bs errPre k) tailPost := fun val k hres => by
    ir_enter; dsimp only [post, spec, decodeVarintSlowSpec, SlowState]; ir_abi_simp
    dsimp only [DecodeVarintSlowPost]; rw [hres]; dsimp only
    exact Entails.trans (pure_sepConj_intro_left (And.intro (rfl : 0#64 = 0#64) (rfl : val = val)) Entails.rfl) (by sep_perm)
  have hblk4 : ∀ (x : BitVec 64), varintSlow bs = none →
      IRReaches spqrDecodeVarintSlowIR callees ab post 4 [.i64 x]
        (SlowState ab a0 sliceCellPtr dataPtr dqOuter dqData bs errPre (min 10 bs.length)) tailPost := fun x hnone => by
    dsimp only [SlowState, allocasUninit, spqrDecodeVarintSlowIR]
    refine IRReaches.conseq (by sep_perm)
      (IRReaches.ptsToUninit_va_bound (ptr := ab 0) (len := 48) (by omega) fun hva => ?_)
    have hlim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    have hsplit : ptsToUninit (ab 0) 48 = (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 40) :=
      ptsToUninit_add (m := 8) (n := 40) (by omega)
    rw [hsplit]
    ir_enter
    refine wpOps_store64_uninit (by sep_frame; exact Entails.rfl) ?_
    ir_pure
    refine wpOps_call1 (spec := abiCallSpec 2 1 (prostErrFromUninitPadSpec (ab 0) errStackNeed errPre errPost))
      (R := ptsToU64 a0 dqOuter sliceCellPtr ∗
        SliceRefOwn sliceCellPtr (dataPtr + BitVec.ofNat 64 (min 10 bs.length)) (bs.length - min 10 bs.length) ∗
        ptsTo dataPtr dqData bs)
      ⟨hnone, ab 0, rfl⟩ ?_ fun errPtr => ?_
    · ir_abi_simp; dsimp only [prostErrFromUninitPadSpec, invalidVarintKindWord]
      exact sepPure_frame_intro ⟨rfl, by omega⟩ (by sep_perm)
    · ir_abi_simp; dsimp only [prostErrFromUninitPadSpec]; ir_pure
      dsimp only [post, spec, decodeVarintSlowSpec, allocasUninit, spqrDecodeVarintSlowIR]
      ir_abi_simp; dsimp only [DecodeVarintSlowPost]; rw [hnone]; dsimp only
      refine Entails.trans (by sep_perm)
        (Entails.trans (Entails.of_eq (Carbon.sepExists_sepConj_left
          (fun padBs : List (BitVec 8) => ⌜padBs.length = 40⌝ ∗ errPost (leBytes64 invalidVarintKindWord ++ padBs) errPtr)
          (ptsToUninit (ab 0) 48 ∗ ptsToU64 a0 dqOuter sliceCellPtr ∗
            SliceRefOwn sliceCellPtr (dataPtr + BitVec.ofNat 64 (min 10 bs.length)) (bs.length - min 10 bs.length) ∗
            ptsTo dataPtr dqData bs))) ?_)
      refine sepExists_elim fun padBs => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hpad => ?_
      refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepExists_intro (fun ys : List (BitVec 8) => ⌜(0x1#32 : BitVec 32).zeroExtend 64 = 1#64 ∧ ys.length = 40⌝ ∗ errPost (leBytes64 invalidVarintKindWord ++ ys) errPtr) padBs)))))
      exact Entails.trans (pure_sepConj_intro_left (And.intro (rfl : (0x1#32 : BitVec 32).zeroExtend 64 = 1#64) hpad) Entails.rfl) (by sep_perm)
  have hblk21 : ∀ (acc : BitVec 64), 9 < bs.length →
      varintSlow bs = varintSlowAux 9 acc ((bs.drop 9).take 1) →
      IRReaches spqrDecodeVarintSlowIR callees ab post 21
        [.i64 dataPtr, .i64 (BitVec.ofNat 64 bs.length), .i64 sliceCellPtr, .i64 acc]
        (SlowState ab a0 sliceCellPtr dataPtr dqOuter dqData bs errPre 9) tailPost := fun acc hgt9 hinv => by
    have hsub10 : BitVec.ofNat 64 bs.length - 10#64 = BitVec.ofNat 64 (bs.length - 10) := bv64_ofNat_sub (by omega) hbs_lt
    have hmin10 : min 10 bs.length = 10 := by omega
    ir_enter
    dsimp only [SlowState, SliceRefOwn]
    refine wpOps_load8_s64_byte (base := dataPtr) (dq := dqData) (fullBs := bs) (off := 9) (by sep_perm) rfl hgt9 ?_
    ir_pure
    ir_storePair64_at (dataPtr + 9#64), (BitVec.ofNat 64 (bs.length - 9)), rfl
    rw [hsub10]
    let b9 := bs[9]'hgt9
    have htake : (bs.drop 9).take 1 = [b9] := by simpa [b9] using drop_take_cons hgt9 (by omega)
    ir_branch hneg
    · have hnle : ¬ (b9.toNat ≤ 0x7f) := (bv_s64_bit63 b9).mp hneg
      have hnone : varintSlow bs = none := by rw [hinv, htake]; simp [varintSlowAux, hnle]
      exact IRReaches.conseq (by dsimp only [SlowState, SliceRefOwn]; rw [hmin10]; sep_perm) (hblk4 acc hnone)
    · have hle7f : b9.toNat ≤ 0x7f := Classical.byContradiction fun hn => by
        have h1 := (bv_s64_bit63 b9).mpr hn; rw [hneg] at h1; cases h1
      ir_enter; ir_branch hhi
      · have hge2 : 2 ≤ b9.toNat := bv_s64_hi1_true hle7f hhi
        have hnone : varintSlow bs = none := by rw [hinv, htake]; simp [varintSlowAux, hle7f, hge2]
        exact IRReaches.conseq (by dsimp only [SlowState, SliceRefOwn]; rw [hmin10]; sep_perm) (hblk4 acc hnone)
      · have hle1 : b9.toNat ≤ 1 := bv_s64_hi1_false hle7f hhi
        have hsome : varintSlow bs = some (acc ||| ((b9 &&& 0x7f#8).zeroExtend 64 <<< 63), 10) := by
          rw [hinv, htake]; simp [varintSlowAux, hle7f, show ¬ (2 ≤ b9.toNat) by omega]
        ir_enter; rw [bv_b9_shl63 hle1]
        dsimp only [post, spec, decodeVarintSlowSpec]; ir_abi_simp
        dsimp only [DecodeVarintSlowPost]; rw [hsome]; dsimp only [SliceRefOwn]
        exact Entails.trans (pure_sepConj_intro_left
          (And.intro (rfl : 0#64 = 0#64) (rfl : acc ||| ((b9 &&& 0x7f#8).zeroExtend 64 <<< 63) = _)) Entails.rfl) (by sep_perm)
  have hstageBody : ∀ {k : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ 8) (acc : BitVec 64), k < bs.length →
      varintSlow bs = varintSlowAux k acc ((bs.drop k).take (10 - k)) →
      (∀ acc', varintSlow bs = varintSlowAux (k + 1) acc' ((bs.drop (k + 1)).take (10 - (k + 1))) →
        IRReaches spqrDecodeVarintSlowIR callees ab post (2 * k + 4)
          [.i64 (BitVec.ofNat 64 bs.length), .i64 acc', .i64 dataPtr, .i64 sliceCellPtr]
          (SlowState ab a0 sliceCellPtr dataPtr dqOuter dqData bs errPre (k + 1)) tailPost) →
      IRReaches spqrDecodeVarintSlowIR callees ab post (2 * k + 3)
        [.i64 dataPtr, .i64 (BitVec.ofNat 64 bs.length), .i64 sliceCellPtr, .i64 acc]
        (SlowState ab a0 sliceCellPtr dataPtr dqOuter dqData bs errPre k) tailPost := fun {k} hk1 hk2 acc hgt hinv hnext => by
    refine IRReaches.step (blocks_stageBody hk1 hk2) ?_; dsimp only [stageBodyBlk]; ir_pure
    dsimp only [SlowState, SliceRefOwn]
    refine wpOps_load8_s32_byte (base := dataPtr) (dq := dqData) (fullBs := bs) (off := k) (by sep_perm) rfl hgt ?_
    ir_pure
    ir_storePair64_at (dataPtr + BitVec.ofNat 64 k), (BitVec.ofNat 64 (bs.length - k)), rfl
    rw [bv64_ofNat_sub (by omega) hbs_lt, bv_s32_mask7, show (7 * k) % 64 = 7 * k by omega]
    let bk := bs[k]'hgt
    let acc' := acc ||| ((bk &&& 0x7f#8).zeroExtend 64 <<< (7 * k))
    have htake := drop_take_cons hgt (by omega)
    ir_branch hdone
    · have hle7f : bk.toNat ≤ 0x7f := (bv_s32_bit31_zero bk).mp hdone
      have hsome : varintSlow bs = some (acc', k + 1) := by
        rw [hinv, htake]; simp [varintSlowAux, hle7f, show k ≠ 9 by omega, acc', bk]
      exact IRReaches.conseq (by dsimp only [SlowState, SliceRefOwn]; sep_perm) (hblk2 acc' (k + 1) hsome)
    · have hnle : ¬ (bk.toNat ≤ 0x7f) := fun h => by
        have h1 := (bv_s32_bit31_zero bk).mpr h; rw [hdone] at h1; cases h1
      have hinv' : varintSlow bs = varintSlowAux (k + 1) acc' ((bs.drop (k + 1)).take (10 - (k + 1))) := by
        rw [hinv, htake]; simp [varintSlowAux, hnle, acc', bk]
      exact IRReaches.conseq (by dsimp only [SlowState, SliceRefOwn]; sep_perm) (hnext acc' hinv')
  have hstageChk : ∀ {k : Nat} (hk1 : 2 ≤ k) (hk2 : k ≤ 9) (acc : BitVec 64), k ≤ bs.length →
      varintSlow bs = varintSlowAux k acc ((bs.drop k).take (10 - k)) →
      (k < bs.length →
        IRReaches spqrDecodeVarintSlowIR callees ab post (2 * k + 3)
          [.i64 dataPtr, .i64 (BitVec.ofNat 64 bs.length), .i64 sliceCellPtr, .i64 acc]
          (SlowState ab a0 sliceCellPtr dataPtr dqOuter dqData bs errPre k) tailPost) →
      IRReaches spqrDecodeVarintSlowIR callees ab post (2 * k + 2)
        [.i64 (BitVec.ofNat 64 bs.length), .i64 acc, .i64 dataPtr, .i64 sliceCellPtr]
        (SlowState ab a0 sliceCellPtr dataPtr dqOuter dqData bs errPre k) tailPost := fun {k} hk1 hk2 acc hle hinv hnext => by
    refine IRReaches.step (blocks_stageChk hk1 hk2) ?_; dsimp only [stageChkBlk]; ir_pure
    ir_branch_bv heq
    · have hlenk : bs.length = k := (bv64_ofNat_eq_iff hbs_lt (by omega)).mp heq
      have hnone : varintSlow bs = none := by rw [hinv, List.drop_eq_nil_of_le (by omega)]; simp [varintSlowAux]
      rw [show k = min 10 bs.length by omega]
      exact hblk4 acc hnone
    · have hnek : bs.length ≠ k := fun h => by have := (bv64_ofNat_eq_iff hbs_lt (by omega)).mpr h; simp [this] at heq
      exact hnext (by omega)
  have hstages : ∀ (n : Nat), n ≤ 7 →
      ∀ (acc : BitVec 64), (9 - n) ≤ bs.length →
        varintSlow bs = varintSlowAux (9 - n) acc ((bs.drop (9 - n)).take (10 - (9 - n))) →
        IRReaches spqrDecodeVarintSlowIR callees ab post (2 * (9 - n) + 2)
          [.i64 (BitVec.ofNat 64 bs.length), .i64 acc, .i64 dataPtr, .i64 sliceCellPtr]
          (SlowState ab a0 sliceCellPtr dataPtr dqOuter dqData bs errPre (9 - n)) tailPost := by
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
  change IRReaches spqrDecodeVarintSlowIR callees ab post 0 [.i64 a0, .i64 a1] _ tailPost
  dsimp only [SliceRefOwn]
  ir_enter
  ir_load64_dq_at dqOuter, sliceCellPtr, rfl
  ir_load64_at (BitVec.ofNat 64 bs.length), rfl
  ir_branch hlen0
  · have hlen_z : bs.length = 0 := (bv64_ofNat_eq_iff hbs_lt (by omega)).mp hlen0
    have hnone : varintSlow bs = none := by rw [List.eq_nil_of_length_eq_zero hlen_z]; rfl
    exact IRReaches.conseq
      (by dsimp only [SlowState, SliceRefOwn]; rw [show min 10 bs.length = 0 by omega]; simp; sep_perm)
      (hblk4 a1 hnone)
  · have hpos : 0 < bs.length := by
      have hne : bs.length ≠ 0 := fun h => by have := (bv64_ofNat_eq_iff hbs_lt (by omega)).mpr h; simp [this] at hlen0
      omega
    ir_enter
    ir_load64_at dataPtr, rfl
    refine wpOps_load8_u32_byte_dq (base := dataPtr) (dq := dqData) (fullBs := bs) (off := 0) (by sep_perm) (by simp) hpos ?_
    ir_storePair64_at dataPtr, (BitVec.ofNat 64 bs.length), rfl
    rw [bv64_ofNat_sub (by omega) hbs_lt, bv_b0_mask7]
    let b0 := bs[0]'hpos
    let acc1 := (b0 &&& 0x7f#8).zeroExtend 64
    have htake0 : bs.take 10 = b0 :: (bs.drop 1).take 9 := by simpa [b0] using drop_take_cons hpos (by omega)
    ir_branch hb0
    · have hnle : ¬ (b0.toNat ≤ 0x7f) := (bv_b0_bit7 b0).mp hb0
      have hinv1 : varintSlow bs = varintSlowAux 1 acc1 ((bs.drop 1).take 9) := by
        unfold varintSlow; rw [htake0]; simp [varintSlowAux, hnle, acc1]
      ir_enter; ir_branch_bv hne1
      · have hgt1 : 1 < bs.length := by
          have : bs.length ≠ 1 := fun h => by
            have := (bv64_ofNat_eq_iff hbs_lt (by omega)).mpr h; simp [bne_iff_ne] at hne1; exact hne1 (by simpa using this)
          omega
        exact IRReaches.conseq (by dsimp only [SlowState, SliceRefOwn]; sep_perm)
          (hstageBody (k := 1) (by omega) (by omega) acc1 hgt1 hinv1 fun acc2 hinv2 =>
            hstages 7 (by omega) acc2 (by omega) hinv2)
      · have hlen1 : bs.length = 1 := by
          have heq : BitVec.ofNat 64 bs.length = 1#64 := by simpa [bne_eq_false_iff_eq] using hne1
          exact (bv64_ofNat_eq_iff hbs_lt (by omega)).mp (by simp [heq])
        have hnone : varintSlow bs = none := by rw [hinv1, List.drop_eq_nil_of_le (by omega)]; simp [varintSlowAux]
        exact IRReaches.conseq
          (by dsimp only [SlowState, SliceRefOwn]; rw [show min 10 bs.length = 1 by omega]; sep_perm)
          (hblk4 acc1 hnone)
    · have hle7f : b0.toNat ≤ 0x7f := Classical.byContradiction fun hn => by
        have h1 := (bv_b0_bit7 b0).mpr hn; rw [hb0] at h1; cases h1
      have hsome1 : varintSlow bs = some (acc1, 1) := by
        unfold varintSlow; rw [htake0]; simp [varintSlowAux, hle7f, acc1]
      exact IRReaches.conseq (by dsimp only [SlowState, SliceRefOwn]; sep_perm) (hblk2 acc1 1 hsome1)

/-- Internal conditional-error core theorem for `decode_varint_slow`, unifying both the full
`Result` contract (`decodeVarintSlowSpec`) and the zero-heap `Ok` contract
(`decodeVarintSlowSomeSpec`). -/
private theorem decode_varint_slow_core_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outerPtr sliceCellPtr dataPtr : BitVec 64)
    (dqOuter dqData : Dfrac) (bs : List (BitVec 8))
    (errStackNeed : Nat) (errPre : SepProp)
    (errPost : List (BitVec 8) → BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl)
    (herr : ErrHyp onExit pl ctx bs errStackNeed errPre errPost) :
    AbiCallOk onExit
      (pl.atomAddr decodeVarintSlowAtom.id)
      ctx
      (decodeVarintSlowSpec outerPtr sliceCellPtr dataPtr dqOuter dqData bs
        errStackNeed errPre errPost) :=
  liftFnAtom_abi_sound_withMaxCalleeStack
    decodeVarintSlowAtom spqrDecodeVarintSlowMachCFG spqrDecodeVarintSlowHints spqrDecodeVarintSlowIR
    (decodeVarintSlowCallees pl bs errStackNeed errPre errPost)
    (decodeVarintSlowSpec outerPtr sliceCellPtr dataPtr dqOuter dqData bs errStackNeed errPre errPost)
    2 2 errStackNeed
    hcode spqrDecodeVarintSlow_decompiled spqrDecodeVarintSlow_all64
    rfl rfl rfl rfl
    ⟨fun _ => rfl, fun _ _ => by dsimp only [decodeVarintSlowSpec, DecodeVarintSlowPost]; cases varintSlow bs <;> rfl⟩
    (decodeVarintSlowCallees_ok bs errStackNeed errPre errPost herr)
    (decode_varint_slow_ir_ok pl outerPtr sliceCellPtr dataPtr dqOuter dqData bs errStackNeed errPre errPost)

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
        errStackNeed errPre errPost) :=
  decode_varint_slow_core_ok outerPtr sliceCellPtr dataPtr dqOuter dqData bs
    errStackNeed errPre errPost hcode (fun _ => ⟨hven, herr_from⟩)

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
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [decodeVarintSlowSomeSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb.x0 = outerPtr ∧ bs.length < 2 ^ 64 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧ varintSlow bs = some (val, k)⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 64 ∗
        ptsToU64 outerPtr dqOuter sliceCellPtr ∗ SliceRefOwn sliceCellPtr dataPtr bs.length ∗ ptsTo dataPtr dqData bs))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hbs_lt, hbnd, hres⟩ => ?_)
  have hcore := decode_varint_slow_core_ok (onExit := onExit) (pl := pl) (ctx := ctx)
    outerPtr sliceCellPtr dataPtr dqOuter dqData bs 0 emp (fun _ _ => emp) hcode
    (fun hnone => by rw [hres] at hnone; cases hnone)
  have hex := hcore rb 64 hsp (Nat.le_refl 64)
  dsimp only [decodeVarintSlowSpec, DecodeVarintSlowPost] at hex
  rw [hres] at hex
  dsimp only at hex
  refine Reaches.mono_post
    (post' := fun pc' =>
      ⌜pc' = rb.x30⌝ ∗ sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 64 ∗
          (⌜rb'.x0 = 0#64 ∧ rb'.x1 = val⌝ ∗
            ptsToU64 outerPtr dqOuter sliceCellPtr ∗
            SliceRefOwn sliceCellPtr (dataPtr + BitVec.ofNat 64 k) (bs.length - k) ∗
            ptsTo dataPtr dqData bs ∗ emp))
    (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' => by sep_perm)) ?_
  refine Reaches.mono_pre ?_ hex
  have hpure : ⌜rb.x0 = outerPtr ∧ bs.length < 2 ^ 64 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64⌝ =
      (emp : SepProp) := by
    simp [hx0, hbs_lt, hbnd]
  rw [hpure]
  sep_perm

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
