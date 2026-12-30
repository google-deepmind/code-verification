/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Wire.Prost -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base
import LibsignalBinary.Proofs.Spqr.ProtoVarint
import LibsignalBinary.Proofs.Spqr.ProtoVarintBytes
import LibsignalBinary.Proofs.Spqr.ProtoVarintDecBase

/-!
# SPQR v1.6.0 `prost::encoding::bytes::merge` Helpers & Base Paths (`ProtoVarintBytesMergeBase`)

Pure `takeExact`/`mergeBytes` bridge lemmas, `BytesMut` inline-tag bit-twiddling lemmas,
224-byte stack-frame invariants, error epilogues (`UnexpectedWireType`, `BufferUnderflow`),
and the zero-length (`len = 0`) merge path for `prost::encoding::bytes::merge<Vec<u8>, &[u8]>`
in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergeBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit StackBelow regsOwn Reaches
  pers_dup sepConj_mono_left sepConj_mono_right sepConj_elim_left
  sepExists_intro sepExists_elim
  pure_sepConj_intro_left pure_sepConj_elim_left
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add bupd_frame_l bupd_frame_r
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  mallocPhysCost mallocSlotsCost freePhysRefund
)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType DecodeErr checkWireType takeExact decodeVarint mergeBytes
)
open LibsignalBinary.Proofs.Wire.Prost (
  ProstDecodeErrorInnerOwn prostDecodeErrorFromSpec
)
open LibsignalBinary.Proofs.Spqr.Defs (
  extProstDecodeErrorFromSym extBytesFromVecSym SpqrByteVecOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (
  ProstBufCursorOwn ProstKindNonOwning ProstDecodeErrOwn prostBytesMergeSpec
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  bytesMergeAtom ProtoEncodePlacement ProtoVarintCodeCtx
  veneer_none_of_all prostDecodeErrOwn_of_inner_zero
  reserveStepPhys mallocPhysCost_le_reserveStepPhys mallocSlotsCost_le_32
  SpqrBytesFromVecDeps uninit_split_at ptsTo_append_at
)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (reaches_perm_from_2nd)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBytes (
  reaches_stack_bound pack_byteVecOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintDecBase (
  prostKindNonOwning_of_word ptsToU64_pair_eq
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (
  MaybeZeroCapByteVecOwn maybeZeroCapByteVec_to_spqrByteVecOwn SpqrBytesFromVecDepsU
  spqrBytesDropEvenUnifiedSpec
)

/-! ## 1. Pure `takeExact` / `mergeBytes` & BitVector Helpers -/

theorem ctx_code_bytes_merge {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtoVarintCodeCtx pl) :
    ctx ⊢ CodeAtomLoaded bytesMergeAtom pl :=
  Entails.trans hctx (by unfold ProtoVarintCodeCtx; sep_cancel)

theorem mergeBytes_of_wt_ne {wt : WireType} (bs : List (BitVec 8))
    (hne : wt ≠ .lengthDelimited) :
    mergeBytes wt bs = .error (.unexpectedWireType .lengthDelimited wt) := by
  have hbeq : (WireType.lengthDelimited != wt) = true := by
    cases wt <;> first | contradiction | decide
  simp [mergeBytes, checkWireType, Bind.bind, Except.bind, hbeq]

theorem mergeBytes_of_decode_err {bs : List (BitVec 8)} {e : DecodeErr}
    (herr : decodeVarint bs = .error e) :
    mergeBytes .lengthDelimited bs = .error e := by
  simp [mergeBytes, checkWireType, Bind.bind, Except.bind, herr]

theorem takeExact_of_gt :
    ∀ (n : Nat) (rest : List (BitVec 8)),
      rest.length < n → takeExact n rest = .error .bufferUnderflow
  | 0, _, h => by omega
  | _ + 1, [], _ => rfl
  | n + 1, _ :: tl, h => by
    have htl : tl.length < n := by simp at h; omega
    simp [takeExact, takeExact_of_gt n tl htl, Bind.bind, Except.bind]

theorem takeExact_of_le :
    ∀ (n : Nat) (rest : List (BitVec 8)),
      n ≤ rest.length → takeExact n rest = .ok (rest.take n, rest.drop n)
  | 0, rest, _ => by simp [takeExact]
  | n + 1, [], h => by simp at h
  | n + 1, b :: tl, h => by
    have htl : n ≤ tl.length := by simp at h; omega
    simp [takeExact, takeExact_of_le n tl htl, Bind.bind, Except.bind]

theorem mergeBytes_of_underflow {bs rest : List (BitVec 8)} {len : BitVec 64}
    (hdec : decodeVarint bs = .ok (len, rest)) (hlt : rest.length < len.toNat) :
    mergeBytes .lengthDelimited bs = .error .bufferUnderflow := by
  simp [mergeBytes, checkWireType, Bind.bind, Except.bind, hdec, takeExact_of_gt len.toNat rest hlt]

theorem mergeBytes_of_ok {bs rest : List (BitVec 8)} {len : BitVec 64}
    (hdec : decodeVarint bs = .ok (len, rest)) (hle : len.toNat ≤ rest.length) :
    mergeBytes .lengthDelimited bs = .ok (rest.take len.toNat, rest.drop len.toNat) := by
  simp [mergeBytes, checkWireType, Bind.bind, Except.bind, hdec, takeExact_of_le len.toNat rest hle]

theorem wmask_ff_eq_two_iff {x0 : BitVec 64} {wt : WireType}
    (hx0 : x0.truncate 8 = wt.toU32.truncate 8) :
    BitVec.truncate 32 (x0 &&& 1095216660735#64) = 2#32 ↔ wt = .lengthDelimited := by
  have hmask : BitVec.truncate 32 (x0 &&& 1095216660735#64) = (x0.truncate 8).zeroExtend 32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    dsimp only [BitVec.truncate, BitVec.zeroExtend]
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
    by_cases h8 : i < 8
    · have hm : (1095216660735#64).getLsbD i = true := by
        revert i; decide
      simp [hi, h8, hm]
    · have hm : (1095216660735#64).getLsbD i = false := by
        have hi32 : i < 32 := hi
        revert i; decide
      simp [hi, h8, hm]
  rw [hmask, hx0]
  cases wt <;> decide

theorem bytesMut_data_props (raw : BitVec 64) :
    let q := if raw < 7#64 then raw else 7#64
    let d := 1#64 ||| (q <<< 2)
    (d.truncate 32).getLsbD 0 = true ∧ d >>> 5 = 0#64 := by
  intro q d
  have hq : q.toNat ≤ 7 := by
    dsimp [q]
    split
    · rename_i hlt; rw [BitVec.lt_def] at hlt; change raw.toNat < 7 at hlt; omega
    · decide
  have hsh : (q <<< 2).toNat = 4 * q.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have : q.toNat * 2 ^ 2 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt this]; omega
  have hd_lt : d.toNat < 32 := by
    have ho : (1#64 ||| (q <<< 2)).toNat = 1 ||| (q <<< 2).toNat := BitVec.toNat_or 1#64 (q <<< 2)
    dsimp only [d]
    rw [ho]
    have h1 : 1 < 2 ^ 5 := by decide
    have h2 : (q <<< 2).toNat < 2 ^ 5 := by rw [hsh]; omega
    exact Nat.or_lt_two_pow h1 h2
  constructor
  · dsimp [d]
    simp
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    change d.toNat / 32 = 0
    omega

theorem csel_min_eq_left {len : BitVec 64} {rlen : Nat}
    (hle : len.toNat ≤ rlen) (hr64 : rlen < 2 ^ 64) :
    (if len < BitVec.ofNat 64 rlen then len else BitVec.ofNat 64 rlen) = len := by
  split
  · rfl
  · rename_i hnot
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr64] at hnot
    have heq : rlen = len.toNat := by omega
    rw [heq, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem csel_zero_min_eq_zero (rem : BitVec 64) :
    (if (0#64 : BitVec 64) < rem then 0#64 else rem) = 0#64 := by
  split
  · rfl
  · rename_i hnot
    rw [BitVec.lt_def] at hnot
    change ¬ 0 < rem.toNat at hnot
    apply BitVec.eq_of_toNat_eq
    change rem.toNat = 0
    omega

theorem even_ptr_lsb_false {p : BitVec 64} (h16 : p.toNat % 16 = 0) :
    p.getLsbD 0 = false := by
  rw [BitVec.getLsbD_eq_getElem (by decide : 0 < 64), BitVec.getElem_eq_testBit_toNat]
  simp [Nat.testBit_zero]
  omega

theorem sp_off_eq (sp0 : BitVec 64) :
    ((sp0 + 160#64) - 72#64 = sp0 + 88#64) ∧
    ((sp0 + 160#64) - 56#64 = sp0 + 104#64) ∧
    ((sp0 + 160#64) - 48#64 = sp0 + 112#64) ∧
    ((sp0 + 160#64) - 32#64 = sp0 + 128#64) ∧
    ((sp0 + 160#64) - 24#64 = sp0 + 136#64) ∧
    ((sp0 + 160#64) - 16#64 = sp0 + 144#64) ∧
    ((sp0 + 88#64) + 8#64 = sp0 + 96#64) ∧
    ((sp0 + 88#64) + 16#64 = sp0 + 104#64) ∧
    ((sp0 + 112#64) + 8#64 = sp0 + 120#64) ∧
    ((sp0 + 112#64) + 16#64 = sp0 + 128#64) ∧
    ((sp0 + 112#64) + 24#64 = sp0 + 136#64) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ((try simp only [BitVec.sub_eq_add_neg]); rw [BitVec.add_assoc]; rfl)

theorem sp_sub224_bound {sp : BitVec 64} {sub : Nat} (h : 224 + sub ≤ sp.toNat) :
    (sp - 224#64).toNat + 224 ≤ 2 ^ 64 := by
  have hle : (224#64 : BitVec 64) ≤ sp := by
    rw [BitVec.le_def]; change 224 ≤ sp.toNat; omega
  rw [BitVec.toNat_sub_of_le hle]
  have := sp.isLt
  change sp.toNat - 224 + 224 ≤ 2 ^ 64
  omega

/-! ## 2. 224-Byte Stack Frame, Callee-Saved Helpers, & Buffer Reset Lemmas -/

@[expose] def BytesMergeSavedRegs (rb rCur : MachineRegs) : Prop :=
  rCur.sp = rb.sp - 224#64 ∧
  rCur.x29 = (rb.sp - 224#64) + 160#64 ∧
  CalleeSavedPreserved { rb with
    sp := rb.sp - 224#64,
    x19 := rCur.x19, x20 := rCur.x20, x21 := rCur.x21,
    x22 := rCur.x22, x23 := rCur.x23, x24 := rCur.x24, x29 := rCur.x29 } rCur

theorem bmSavedRegs_step {rb rCur rNext : MachineRegs}
    (hs : BytesMergeSavedRegs rb rCur)
    (hsp : rNext.sp = rb.sp - 224#64 := by rfl)
    (hx29 : rNext.x29 = (rb.sp - 224#64) + 160#64 := by rfl)
    (hnext : CalleeSavedPreserved
      { rCur with x19 := rNext.x19, x20 := rNext.x20, x21 := rNext.x21,
                  x22 := rNext.x22, x23 := rNext.x23, x24 := rNext.x24,
                  x29 := rNext.x29, sp := rNext.sp } rNext := by exact {}) :
    BytesMergeSavedRegs rb rNext := by
  rcases hs with ⟨_, _, hcs⟩
  refine ⟨hsp, hx29, {
    x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
    x23_eq := rfl, x24_eq := rfl,
    x25_eq := hnext.x25_eq.trans hcs.x25_eq, x26_eq := hnext.x26_eq.trans hcs.x26_eq,
    x27_eq := hnext.x27_eq.trans hcs.x27_eq, x28_eq := hnext.x28_eq.trans hcs.x28_eq,
    x29_eq := rfl, sp_eq := hsp,
    d8_eq := hnext.d8_eq.trans hcs.d8_eq, d9_eq := hnext.d9_eq.trans hcs.d9_eq,
    d10_eq := hnext.d10_eq.trans hcs.d10_eq, d11_eq := hnext.d11_eq.trans hcs.d11_eq,
    d12_eq := hnext.d12_eq.trans hcs.d12_eq, d13_eq := hnext.d13_eq.trans hcs.d13_eq,
    d14_eq := hnext.d14_eq.trans hcs.d14_eq, d15_eq := hnext.d15_eq.trans hcs.d15_eq }⟩

theorem bmSavedRegs_after_call {rb rCur rMid rbRet : MachineRegs}
    (hs : BytesMergeSavedRegs rb rCur) (hcall : CalleeSavedPreserved rMid rbRet)
    (hsp : rMid.sp = rb.sp - 224#64 := by rfl)
    (hx29 : rMid.x29 = (rb.sp - 224#64) + 160#64 := by rfl)
    (hmid : CalleeSavedPreserved
      { rCur with x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21,
                  x22 := rMid.x22, x23 := rMid.x23, x24 := rMid.x24,
                  x29 := rMid.x29, sp := rMid.sp } rMid := by exact {}) :
    BytesMergeSavedRegs rb
      { rbRet with
        x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21, x22 := rMid.x22,
        x23 := rMid.x23, x24 := rMid.x24, x25 := rMid.x25, x26 := rMid.x26,
        x27 := rMid.x27, x28 := rMid.x28, x29 := rMid.x29, sp := rMid.sp } := by
  rcases hs with ⟨_, _, hcs⟩
  refine ⟨hsp, hx29, {
    x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
    x23_eq := rfl, x24_eq := rfl,
    x25_eq := hmid.x25_eq.trans hcs.x25_eq, x26_eq := hmid.x26_eq.trans hcs.x26_eq,
    x27_eq := hmid.x27_eq.trans hcs.x27_eq, x28_eq := hmid.x28_eq.trans hcs.x28_eq,
    x29_eq := rfl, sp_eq := hsp,
    d8_eq := hcall.d8_eq.trans (hmid.d8_eq.trans hcs.d8_eq),
    d9_eq := hcall.d9_eq.trans (hmid.d9_eq.trans hcs.d9_eq),
    d10_eq := hcall.d10_eq.trans (hmid.d10_eq.trans hcs.d10_eq),
    d11_eq := hcall.d11_eq.trans (hmid.d11_eq.trans hcs.d11_eq),
    d12_eq := hcall.d12_eq.trans (hmid.d12_eq.trans hcs.d12_eq),
    d13_eq := hcall.d13_eq.trans (hmid.d13_eq.trans hcs.d13_eq),
    d14_eq := hcall.d14_eq.trans (hmid.d14_eq.trans hcs.d14_eq),
    d15_eq := hcall.d15_eq.trans (hmid.d15_eq.trans hcs.d15_eq) }⟩

@[expose] def BytesMergeSavedArea (rb : MachineRegs) (subStack : Nat) : SepProp :=
  StackBelow (rb.sp - 224#64) subStack ∗
  ptsTo (rb.sp - 224#64 + 160#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (rb.sp - 224#64 + 176#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (rb.sp - 224#64 + 192#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (rb.sp - 224#64 + 208#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

/-- Forget `ptsTo addr .full bs` to `ptsToUninit addr n` anywhere in a `Reaches` precondition. -/
theorem reaches_forget_ptsTo_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (addr : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    {post : BitVec 64 → SepProp} (hlen : bs.length = n) (hextract : P ⊢ ptsTo addr .full bs ∗ F)
    (hk : Reaches onExit pc (ptsToUninit addr n ∗ F) post) : Reaches onExit pc P post := by
  rw [← hlen] at hk
  exact Reaches.mono_pre hextract (Reaches.bupd_left
    (Entails.trans (sepConj_mono_left F (ptsTo_uninit_of_full addr bs)) (bupd_frame_r _ F)) hk)

/-- Materialize `ptsToUninit addr n` anywhere in a `Reaches` precondition. -/
theorem reaches_materialize_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (addr : BitVec 64) (n : Nat) {post : BitVec 64 → SepProp}
    (hextract : P ⊢ ptsToUninit addr n ∗ F)
    (hk : ∀ bs : List (BitVec 8), bs.length = n → Reaches onExit pc (ptsTo addr .full bs ∗ F) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hextract (Reaches.materialize_uninit addr n hk)

/-- Pull persistent vtable slot `(vt + 32#64) ↦□ fnPtr` from `ctx` into spatial state. -/
theorem reaches_with_vtable_slot {onExit : ProcessOutcome → Prop} {pc vt fnPtr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs} {rest : SepProp}
    {post : BitVec 64 → SepProp}
    (hvt : ctx ⊢ ⌜(vt + 32#64).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToU64 (vt + 32#64) .discarded fnPtr)
    (hk : (vt + 32#64).toNat + 8 ≤ 2 ^ 64 →
      Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsToU64 (vt + 32#64) .discarded fnPtr ∗ rest)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  have hdup : ctx ∗ regsOwn r ∗ rest ⊢
      ⌜(vt + 32#64).toNat + 8 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn r ∗ (ptsToU64 (vt + 32#64) .discarded fnPtr ∗ rest)) := by
    have hc : ctx ⊢ ctx ∗ (⌜(vt + 32#64).toNat + 8 ≤ 2 ^ 64⌝ ∗
        ptsToU64 (vt + 32#64) .discarded fnPtr) :=
      Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hvt)
    exact Entails.trans (sepConj_mono_left _ hc) (by sep_perm)
  exact Reaches.mono_pre hdup (Reaches.pure_left hk)

/-- Pull persistent vtable slot `(vt + 32#64) ↦□ fnPtr` from `ctx` into spatial state
(without requiring a separate address-bound conjunct). -/
theorem reaches_with_vtable_slot_raw {onExit : ProcessOutcome → Prop} {pc vt fnPtr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs} {rest : SepProp}
    {post : BitVec 64 → SepProp}
    (hvt : ctx ⊢ ptsToU64 (vt + 32#64) .discarded fnPtr)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsToU64 (vt + 32#64) .discarded fnPtr ∗ rest)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  have hc : ctx ⊢ ctx ∗ ptsToU64 (vt + 32#64) .discarded fnPtr :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hvt)
  exact Reaches.mono_pre (Entails.trans (sepConj_mono_left _ hc) (by sep_perm)) hk

/-- Unified minimal `Bytes::from<Vec<u8>>` + vtable-drop bundle for single-atom `bytes::merge`
transfers (omits the unused vtable address-bound conjunct from `SpqrBytesFromVecDepsU`). -/
structure BytesFromVecCodeDepsU (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (freeRefund : Nat → Nat) (vtEmpty fnDropEmpty vtEven fnDropEven : BitVec 64)
    (fromStackNeed dropStackNeed : Nat) : Prop where
  vt_empty_slot : ctx ⊢ ptsToU64 (vtEmpty + 32#64) .discarded fnDropEmpty
  vt_even_slot : ctx ⊢ ptsToU64 (vtEven + 32#64) .discarded fnDropEven
  from_empty_ok : ∀ vecHdrPtr bufPtr sretPtr : BitVec 64,
    AbiCallOk onExit (pl.symAddr extBytesFromVecSym) ctx
      (LibsignalBinary.Proofs.Spqr.ProtoVarintBase.spqrBytesFromVecEmptySpec
        vtEmpty vecHdrPtr bufPtr sretPtr fromStackNeed)
  from_even_ok : ∀ vecHdrPtr bufPtr sretPtr len : BitVec 64,
    AbiCallOk onExit (pl.symAddr extBytesFromVecSym) ctx
      (LibsignalBinary.Proofs.Spqr.ProtoVarintBase.spqrBytesFromVecEvenSpec
        vtEven vecHdrPtr bufPtr sretPtr len fromStackNeed)
  drop_empty_ok : AbiCallOk onExit fnDropEmpty ctx
    (LibsignalBinary.Proofs.Spqr.ProtoVarintBase.spqrBytesDropEmptySpec dropStackNeed)
  drop_even_ok : ∀ (bufPtr : BitVec 64) (cap pa sa : Nat),
    AbiCallOk onExit fnDropEven ctx
      (spqrBytesDropEvenUnifiedSpec heap block freeRefund bufPtr cap pa sa dropStackNeed)

theorem BytesFromVecCodeDepsU.ofSpqrU {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {freeRefund : Nat → Nat} {vtEmpty fnDropEmpty vtEven fnDropEven : BitVec 64}
    {fromStackNeed dropStackNeed : Nat}
    (d : SpqrBytesFromVecDepsU onExit pl ctx heap block freeRefund
      vtEmpty fnDropEmpty vtEven fnDropEven fromStackNeed dropStackNeed) :
    BytesFromVecCodeDepsU onExit pl ctx heap block freeRefund
      vtEmpty fnDropEmpty vtEven fnDropEven fromStackNeed dropStackNeed where
  vt_empty_slot := Entails.trans d.vt_empty_slot (AtomSep.sepConj_elim_right _ _)
  vt_even_slot := Entails.trans d.vt_even_slot (AtomSep.sepConj_elim_right _ _)
  from_empty_ok := d.from_empty_ok
  from_even_ok := d.from_even_ok
  drop_empty_ok := d.drop_empty_ok
  drop_even_ok := d.drop_even_ok

/-- Minimal `Bytes::from<Vec<u8>>` + vtable-drop bundle for single-atom `bytes::merge` transfers
(omits the unused vtable address-bound conjunct from `SpqrBytesFromVecDeps`). -/
structure BytesFromVecCodeDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (vtEmpty fnDropEmpty vtEven fnDropEven : BitVec 64)
    (fromStackNeed dropStackNeed : Nat) : Prop where
  vt_empty_slot : ctx ⊢ ptsToU64 (vtEmpty + 32#64) .discarded fnDropEmpty
  vt_even_slot : ctx ⊢ ptsToU64 (vtEven + 32#64) .discarded fnDropEven
  from_empty_ok : ∀ vecHdrPtr bufPtr sretPtr : BitVec 64,
    AbiCallOk onExit (pl.symAddr extBytesFromVecSym) ctx
      (LibsignalBinary.Proofs.Spqr.ProtoVarintBase.spqrBytesFromVecEmptySpec
        vtEmpty vecHdrPtr bufPtr sretPtr fromStackNeed)
  from_even_ok : ∀ vecHdrPtr bufPtr sretPtr len : BitVec 64,
    AbiCallOk onExit (pl.symAddr extBytesFromVecSym) ctx
      (LibsignalBinary.Proofs.Spqr.ProtoVarintBase.spqrBytesFromVecEvenSpec
        vtEven vecHdrPtr bufPtr sretPtr len fromStackNeed)
  drop_empty_ok : AbiCallOk onExit fnDropEmpty ctx
    (LibsignalBinary.Proofs.Spqr.ProtoVarintBase.spqrBytesDropEmptySpec dropStackNeed)
  drop_even_ok : ∀ (bufPtr : BitVec 64) (cap pa sa : Nat),
    AbiCallOk onExit fnDropEven ctx
      (LibsignalBinary.Proofs.Spqr.ProtoVarintBase.spqrBytesDropEvenSpec
        heap block bufPtr cap pa sa dropStackNeed)

theorem BytesFromVecCodeDeps.ofSpqr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {vtEmpty fnDropEmpty vtEven fnDropEven : BitVec 64} {fromStackNeed dropStackNeed : Nat}
    (d : SpqrBytesFromVecDeps onExit pl ctx heap block vtEmpty fnDropEmpty vtEven fnDropEven
      fromStackNeed dropStackNeed) :
    BytesFromVecCodeDeps onExit pl ctx heap block vtEmpty fnDropEmpty vtEven fnDropEven
      fromStackNeed dropStackNeed where
  vt_empty_slot := Entails.trans d.vt_empty_slot (AtomSep.sepConj_elim_right _ _)
  vt_even_slot := Entails.trans d.vt_even_slot (AtomSep.sepConj_elim_right _ _)
  from_empty_ok := d.from_empty_ok
  from_even_ok := d.from_even_ok
  drop_empty_ok := d.drop_empty_ok
  drop_even_ok := d.drop_even_ok

theorem BytesFromVecCodeDeps.toU {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {vtEmpty fnDropEmpty vtEven fnDropEven : BitVec 64} {fromStackNeed dropStackNeed : Nat}
    (d : BytesFromVecCodeDeps onExit pl ctx heap block vtEmpty fnDropEmpty vtEven fnDropEven
      fromStackNeed dropStackNeed) :
    BytesFromVecCodeDepsU onExit pl ctx heap block freePhysRefund
      vtEmpty fnDropEmpty vtEven fnDropEven fromStackNeed dropStackNeed where
  vt_empty_slot := d.vt_empty_slot
  vt_even_slot := d.vt_even_slot
  from_empty_ok := d.from_empty_ok
  from_even_ok := d.from_even_ok
  drop_empty_ok := d.drop_empty_ok
  drop_even_ok := d.drop_even_ok

theorem reaches_drop_vtable_slot {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {V rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ (V ∗ rest)) post :=
  Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.sepConj_elim_right _ _))) hk

/-- Convert `oldCap` buffer (`ptsTo oldPtr .full oldBs ∗ ptsToUninit ...`) into `ptsToUninit oldPtr oldCap`
after `[vecPtr + 16]` has been zeroed (`vec.clear()`). -/
theorem vec_tail_clear_bupd (block : BitVec 64 → Nat → SepProp)
    (oldPtr : BitVec 64) (oldCap : Nat) (oldBs : List (BitVec 8))
    (hle : oldBs.length ≤ oldCap) (hbd : oldPtr.toNat + oldCap ≤ 2 ^ 64) :
    (if oldCap = 0 then emp
     else ptsTo oldPtr .full oldBs ∗
       (if (Dfrac.full : Dfrac) = .full then
          ptsToUninit (oldPtr + BitVec.ofNat 64 oldBs.length) (oldCap - oldBs.length) ∗
          block oldPtr oldCap
        else emp)) ⊢
    |==> (if oldCap = 0 then emp
          else ptsToUninit oldPtr oldCap ∗ block oldPtr oldCap) := by
  by_cases hc0 : oldCap = 0
  · simp only [hc0, ↓reduceIte]; exact AtomSep.bupd_intro _
  · simp only [hc0, ↓reduceIte]
    have hmerge : (ptsToUninit oldPtr oldBs.length ∗
        ptsToUninit (oldPtr + BitVec.ofNat 64 oldBs.length) (oldCap - oldBs.length)) ⊢
        ptsToUninit oldPtr oldCap := by
      have hu := ptsToUninit_add (addr := oldPtr) (m := oldBs.length) (n := oldCap - oldBs.length)
        (by omega)
      rw [show oldBs.length + (oldCap - oldBs.length) = oldCap by omega] at hu
      exact Entails.of_eq hu.symm
    refine Entails.trans
      (sepConj_mono_left _ (ptsTo_uninit_of_full oldPtr oldBs))
      (Entails.trans (bupd_frame_r _ _) (AtomSep.bupd_mono ?_))
    refine Entails.trans (by sep_perm :
      ptsToUninit oldPtr oldBs.length ∗
        (ptsToUninit (oldPtr + BitVec.ofNat 64 oldBs.length) (oldCap - oldBs.length) ∗
          block oldPtr oldCap) ⊢
      (ptsToUninit oldPtr oldBs.length ∗
        ptsToUninit (oldPtr + BitVec.ofNat 64 oldBs.length) (oldCap - oldBs.length)) ∗
      block oldPtr oldCap) ?_
    exact sepConj_mono_left (block oldPtr oldCap) hmerge

theorem empty_vec_pack_from_cleared (block : BitVec 64 → Nat → SepProp)
    (vecPtr oldPtr : BitVec 64) (oldCap : Nat)
    (hvec24 : vecPtr.toNat + 24 ≤ 2 ^ 64) (h63 : oldCap < 2 ^ 63)
    (hne : oldPtr ≠ 0#64) (hbd : oldPtr.toNat + oldCap ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗
      ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
      ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
      (if oldCap = 0 then emp
       else ptsToUninit oldPtr oldCap ∗ block oldPtr oldCap)) ⊢
    SpqrByteVecOwn block vecPtr .full [] := by
  unfold SpqrByteVecOwn
  refine Entails.trans ?_ (sepExists_intro _ oldCap)
  refine Entails.trans ?_ (sepExists_intro _ oldPtr)
  refine pure_sepConj_intro_left ⟨hvec24, Nat.zero_le _, h63, hne, hbd⟩ ?_
  by_cases hc0 : oldCap = 0
  · simp only [hc0, ↓reduceIte, List.length_nil]
    sep_perm
  · simp only [hc0, ↓reduceIte, List.length_nil, Nat.sub_zero]
    have h0 : BitVec.ofNat 64 0 = 0#64 := rfl
    rw [h0, BitVec.add_zero, AtomSep.ptsTo_nil oldPtr .full]
    sep_perm

/-! ## 3. Error Epilogues (`+0x5c` UnexpectedWireType & `+0x50` BufferUnderflow) -/

theorem bytes_merge_err_from_at_74 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {rCur : MachineRegs}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (vecPtr bufPtrPtr slicePtr dataPtr curDataPtr curLenWord : BitVec 64)
    (dq : Dfrac) (oldBs bs kindBytes : List (BitVec 8))
    (pa sa physAvail slotsAvail physNeed slotsNeed subStack allocStackNeed : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + subStack ≤ rb.sp.toNat)
    (hsub_stack : 32 + allocStackNeed ≤ subStack)
    (hcode : ctx ⊢ CodeAtomLoaded bytesMergeAtom pl)
    (hv78 : pl.veneerAt bytesMergeAtom.id 0x78 = none)
    (herr_from : ∀ (kindPtr : BitVec 64) (kb : List (BitVec 8)) (pa0 sa0 : Nat),
      AbiCallOk onExit (pl.symAddr extProstDecodeErrorFromSym) ctx
        (prostDecodeErrorFromSpec heap block kindPtr .full kb pa0 sa0 allocStackNeed))
    (hkind_len : kindBytes.length = 48)
    (hkind_ok : ProstKindNonOwning kindBytes)
    (hpa_pre : mallocPhysCost 72 ≤ pa) (hsa_pre : mallocSlotsCost 72 ≤ sa)
    (hpa_rem : physAvail - physNeed ≤ pa - mallocPhysCost 72)
    (hsa_rem : slotsAvail - slotsNeed ≤ sa - mallocSlotsCost 72)
    (hs : BytesMergeSavedRegs rb rCur) :
    Reaches onExit (pl.atomAddr bytesMergeAtom.id + 0x74#64)
      (ctx ∗ regsOwn rCur ∗ BytesMergeSavedArea rb subStack ∗
        ptsToUninit (rb.sp - 224#64) 8 ∗
        ptsTo (rb.sp - 224#64 + 8#64) .full kindBytes ∗
        ptsToUninit (rb.sp - 224#64 + 56#64) 104 ∗
        SpqrByteVecOwn block vecPtr .full oldBs ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToU64 slicePtr .full curDataPtr ∗
        ptsToU64 (slicePtr + 8#64) .full curLenWord ∗
        ptsTo dataPtr dq bs ∗
        heap pa sa)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (224 + subStack) ∗
          (∃ₛ physAfter slotsAfter : Nat,
            ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
            SpqrByteVecOwn block vecPtr .full oldBs ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗
            ptsToUninit slicePtr 16 ∗
            ptsTo dataPtr dq bs ∗
            ProstDecodeErrOwn block rb'.x0 0 ∗
            heap physAfter slotsAfter)) := by
  dsimp only [BytesMergeSavedArea]
  have hsp_bd := sp_sub224_bound hsp224
  have h224_le : 224 ≤ rb.sp.toNat := by omega
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show rCur = { rCur with
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases rCur; dsimp at hsp_r hx29_r; subst hsp_r hx29_r; rfl]
  sym_steps
  have hcall := herr_from (rb.sp - 224#64 + 8#64) kindBytes pa sa
  have hpure :
      rb.sp - 224#64 + 8#64 = rb.sp - 224#64 + 8#64 ∧
      (rb.sp - 224#64 + 8#64).toNat + 48 ≤ 2 ^ 64 ∧
      kindBytes.length = 48 ∧ mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa := by
    have hadd8 : (rb.sp - 224#64 + 8#64).toNat = (rb.sp - 224#64).toNat + 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (rb.sp - 224#64).toNat + 8 < 2 ^ 64)]
    exact ⟨rfl, by omega, hkind_len, hpa_pre, hsa_pre⟩
  sym_call hcall
  have hcs_call : CalleeSavedPreserved _ _ := ‹_›
  have hs_call := bmSavedRegs_after_call hs hcs_call
  -- Forget slicePtr (16 B) to ptsToUninit slicePtr 16
  have hsl_eq := (ptsToU64_pair_eq slicePtr curDataPtr curLenWord).symm
  sep_rw [Entails.of_eq hsl_eq]
  refine reaches_forget_ptsTo_any slicePtr (leBytes64 curDataPtr ++ leBytes64 curLenWord) 16
    (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_
  sym_steps
  have hcs_fields := hs_call.2.2; cases hcs_fields
  sym_stack_free
  sym_ret
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  refine Entails.trans ?_ (sepExists_intro _ (pa - mallocPhysCost 72))
  refine Entails.trans ?_ (sepExists_intro _ (sa - mallocSlotsCost 72))
  refine pure_sepConj_intro_left ⟨hpa_rem, hsa_rem⟩ ?_
  sep_cancel
  exact Entails.trans (AtomSep.sepConj_elim_right _ _)
    (prostDecodeErrOwn_of_inner_zero block _ kindBytes hkind_ok)

/-! ## 4. Zero-Length Merge Path (`+0xe0..+0x280`, `len = 0`) -/

theorem bm_scratch_split (sp0 : BitVec 64) (hbd : sp0.toNat + 160 ≤ 2 ^ 64) :
    ptsToUninit sp0 160 =
      (ptsToUninit sp0 56 ∗
       ptsToUninit (sp0 + 56#64) 16 ∗
       ptsToUninit (sp0 + 72#64) 16 ∗
       ptsToUninit (sp0 + 88#64) 16 ∗
       ptsToUninit (sp0 + 104#64) 8 ∗
       ptsToUninit (sp0 + 112#64) 32 ∗
       ptsToUninit (sp0 + 144#64) 8 ∗
       ptsToUninit (sp0 + 152#64) 8) := by
  have h0 : ptsToUninit sp0 160 = ptsToUninit (sp0 + 0#64) (160 - 0) := by
    rw [BitVec.add_zero]
  rw [h0,
    uninit_split_at sp0 0 56 160 (by omega) hbd,
    uninit_split_at sp0 56 16 160 (by omega) hbd,
    uninit_split_at sp0 72 16 160 (by omega) hbd,
    uninit_split_at sp0 88 16 160 (by omega) hbd,
    uninit_split_at sp0 104 8 160 (by omega) hbd,
    uninit_split_at sp0 112 32 160 (by omega) hbd,
    uninit_split_at sp0 144 8 160 (by omega) hbd]
  have h0z : sp0 + 0#64 = sp0 := BitVec.add_zero sp0
  rw [h0z]

theorem reaches_forget_pair_u64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest F : SepProp}
    (addr : BitVec 64) {a b : BitVec 64} {post : BitVec 64 → SepProp}
    (hextract : rest ⊢ ptsTo addr .full (leBytes64 a ++ leBytes64 b) ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsToUninit addr 16 ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  have h16 : (leBytes64 a ++ leBytes64 b).length = 16 := by simp [leBytes64]
  rw [← h16] at hk
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hextract)) ?_
  have hb := Entails.trans (sepConj_mono_left F
    (ptsTo_uninit_of_full addr (leBytes64 a ++ leBytes64 b))) (bupd_frame_r _ F)
  exact Reaches.bupd_left (Entails.trans (sepConj_mono_right ctx
    (Entails.trans (sepConj_mono_right (regsOwn r) hb) (bupd_frame_l (regsOwn r) _)))
    (bupd_frame_l ctx _)) hk

theorem bm_reaches_forget_scratch {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest F : SepProp} (sp0 : BitVec 64)
    (b88 b104 b112 b128 b144 : List (BitVec 8))
    {post : BitVec 64 → SepProp}
    (hbd : sp0.toNat + 160 ≤ 2 ^ 64)
    (h88 : b88.length = 16) (h104 : b104.length = 8)
    (h112 : b112.length = 16) (h128 : b128.length = 16) (h144 : b144.length = 8)
    (hextract : rest ⊢
      (ptsToUninit sp0 56 ∗
        ptsToUninit (sp0 + 56#64) 16 ∗
        ptsToUninit (sp0 + 72#64) 16 ∗
        ptsTo (sp0 + 88#64) .full b88 ∗
        ptsTo (sp0 + 104#64) .full b104 ∗
        ptsTo (sp0 + 112#64) .full b112 ∗
        ptsTo (sp0 + 128#64) .full b128 ∗
        ptsTo (sp0 + 144#64) .full b144 ∗
        ptsToUninit (sp0 + 152#64) 8) ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsToUninit sp0 160 ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hextract)) ?_
  refine reaches_forget_ptsTo_any (sp0 + 88#64) b88 16 h88 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_any (sp0 + 104#64) b104 8 h104 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_any (sp0 + 112#64) b112 16 h112 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_any (sp0 + 128#64) b128 16 h128 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_any (sp0 + 144#64) b144 8 h144 (by sep_frame; exact Entails.rfl) ?_
  have h112_32 : (ptsToUninit (sp0 + 112#64) 16 ∗ ptsToUninit (sp0 + 128#64) 16) =
      ptsToUninit (sp0 + 112#64) 32 := by
    have hu := ptsToUninit_add (addr := sp0 + 112#64) (m := 16) (n := 16) (by decide)
    have hoff : (sp0 + 112#64) + 16#64 = sp0 + 128#64 := by rw [BitVec.add_assoc]; rfl
    rw [hoff] at hu
    exact hu.symm
  refine Reaches.mono_pre ?_ hk
  rw [bm_scratch_split sp0 hbd, ← h112_32]
  sep_perm

theorem reaches_prep_vec88 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest F : SepProp}
    (sp0 : BitVec 64) {a b c : BitVec 64} {a' b' c' : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hextract : rest ⊢
      (ptsTo (sp0 + 88#64) .full (leBytes64 a ++ leBytes64 b) ∗
        ptsTo (sp0 + 104#64) .full (leBytes64 c)) ∗ F)
    (ha : a = a') (hb : b = b') (hc : c = c')
    (hk : Reaches onExit pc
      (ctx ∗ regsOwn r ∗
        (ptsToU64 (sp0 + 88#64) .full a' ∗
          ptsToU64 ((sp0 + 88#64) + 8#64) .full b' ∗
          ptsToU64 ((sp0 + 88#64) + 16#64) .full c' ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  subst ha hb hc
  have h16 : (sp0 + 88#64) + 16#64 = sp0 + 104#64 := by rw [BitVec.add_assoc]; rfl
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hextract))
    (Reaches.mono_pre ?_ hk)
  rw [ptsToU64_pair_eq, h16]
  change ctx ∗ regsOwn r ∗ ((_ ∗ ptsToU64 (sp0 + 104#64) .full c) ∗ F) ⊢ _
  sep_perm

theorem reaches_pair_u64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest F : SepProp}
    (p a b : BitVec 64) {p8 : BitVec 64} {post : BitVec 64 → SepProp}
    (hp8 : p + 8#64 = p8)
    (hextract : rest ⊢ (ptsToU64 p .full a ∗ ptsToU64 p8 .full b) ∗ F)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsTo p .full (leBytes64 a ++ leBytes64 b) ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  subst hp8
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hextract)) ?_
  rw [← ptsToU64_pair_eq p a b]
  exact hk

theorem reaches_set_x23 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest : SepProp} {post : BitVec 64 → SepProp}
    (v : BitVec 64) (hv : r.x23 = v)
    (hk : Reaches onExit pc (ctx ∗ regsOwn { r with x23 := v } ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  have heq : { r with x23 := v } = r := by cases r; dsimp at hv; subst hv; rfl
  rwa [heq] at hk

theorem reaches_clear_old_vec {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest F : SepProp}
    (block : BitVec 64 → Nat → SepProp) (oldPtr : BitVec 64) (oldCap : Nat)
    (oldBs : List (BitVec 8)) {post : BitVec 64 → SepProp}
    (hle : oldBs.length ≤ oldCap) (hbd : oldPtr.toNat + oldCap ≤ 2 ^ 64)
    (hextract : rest ⊢
      (if oldCap = 0 then emp
       else ptsTo oldPtr .full oldBs ∗
         (if (Dfrac.full : Dfrac) = .full then
            ptsToUninit (oldPtr + BitVec.ofNat 64 oldBs.length) (oldCap - oldBs.length) ∗
            block oldPtr oldCap
          else emp)) ∗ F)
    (hk : Reaches onExit pc
      (ctx ∗ regsOwn r ∗
        ((if oldCap = 0 then emp
          else ptsToUninit oldPtr oldCap ∗ block oldPtr oldCap) ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hextract)) ?_
  have hb := Entails.trans
    (sepConj_mono_left F (vec_tail_clear_bupd block oldPtr oldCap oldBs hle hbd))
    (bupd_frame_r _ F)
  have hb2 := Entails.trans (sepConj_mono_right ctx (Entails.trans (sepConj_mono_right (regsOwn r) hb)
    (bupd_frame_l (regsOwn r) _))) (bupd_frame_l ctx _)
  exact Reaches.bupd_left hb2 hk

private theorem bytes_merge_epilogue_zero_at_1f4 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r1 : MachineRegs}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (freeRefund : Nat → Nat) (fresh : Bool)
    (vtEmpty fnDropEmpty vtEven fnDropEven : BitVec 64)
    (fromStackNeed dropStackNeed : Nat)
    (deps : BytesFromVecCodeDepsU onExit pl ctx heap block freeRefund
      vtEmpty fnDropEmpty vtEven fnDropEven fromStackNeed dropStackNeed)
    (vecPtr bufPtrPtr slicePtr dataPtr restPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs rest : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed subStack : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + subStack ≤ rb.sp.toNat) (hdrop_stack : dropStackNeed ≤ subStack)
    (hrest_eq : restPtr = dataPtr + BitVec.ofNat 64 (bs.length - rest.length))
    (hcode : ctx ⊢ CodeAtomLoaded bytesMergeAtom pl)
    (hs : BytesMergeSavedRegs rb r1)
    (hx19 : r1.x19 = vecPtr) (hx23 : r1.x23 = 0#64) :
    Reaches onExit (pl.atomAddr bytesMergeAtom.id + 0x1f4#64)
      (ctx ∗ regsOwn r1 ∗ BytesMergeSavedArea rb subStack ∗
        ptsToUninit (rb.sp - 224#64) 56 ∗
        ptsToUninit (rb.sp - 224#64 + 56#64) 16 ∗
        ptsToUninit (rb.sp - 224#64 + 72#64) 16 ∗
        ptsToU64 (rb.sp - 224#64 + 88#64) .full 0#64 ∗
        ptsToU64 (rb.sp - 224#64 + 96#64) .full 1#64 ∗
        ptsToU64 (rb.sp - 224#64 + 104#64) .full 0#64 ∗
        ptsTo (rb.sp - 224#64 + 112#64) .full (leBytes64 vtEmpty ++ leBytes64 1#64) ∗
        ptsToU64 (rb.sp - 224#64 + 128#64) .full 0#64 ∗
        ptsToU64 (rb.sp - 224#64 + 136#64) .full 0#64 ∗
        ptsToUninit (rb.sp - 224#64 + 144#64) 8 ∗
        ptsToUninit (rb.sp - 224#64 + 152#64) 8 ∗
        MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ∗
        ProstBufCursorOwn bufPtrPtr slicePtr restPtr rest ∗
        ptsTo dataPtr dq bs ∗
        heap physAvail slotsAvail)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (224 + subStack) ∗
          (∃ₛ physAfter slotsAfter : Nat,
            ⌜rb'.x0 = 0#64 ∧
              physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
            SpqrByteVecOwn block vecPtr .full [] ∗
            ProstBufCursorOwn bufPtrPtr slicePtr
              (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) rest ∗
            ptsTo dataPtr dq bs ∗
            heap physAfter slotsAfter)) := by
  have hsp0_224 : (rb.sp - 224#64).toNat + 224 ≤ 2 ^ 64 := sp_sub224_bound hsp224
  have h224_le : 224 ≤ rb.sp.toNat := by omega
  rcases sp_off_eq (rb.sp - 224#64) with
    ⟨_, _, _, _, _, _, _h88_8, _, _, _, _⟩
  dsimp only [BytesMergeSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show r1 = { r1 with
      x19 := vecPtr, x23 := 0#64,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases r1; dsimp at hx19 hx23 hsp_r hx29_r
    subst hx19 hx23 hsp_r hx29_r; rfl]
  sep_rw [maybeZeroCapByteVec_to_spqrByteVecOwn fresh block vecPtr oldBs]
  sym_open_inv [SpqrByteVecOwn] as ⟨oldCap, oldPtr, hvec24, hold_le, hold63, holdNe, holdBd⟩
  sym_steps; sym_branch hbhi1
  · exfalso; simp [BitVec.not_lt_zero] at hbhi1
  · sym_steps
    refine reaches_with_vtable_slot_raw deps.vt_empty_slot ?_
    sym_steps
    apply reaches_drop_vtable_slot
    sym_call deps.drop_empty_ok
    have hcs_drop : CalleeSavedPreserved _ _ := ‹_›
    have hs_drop := bmSavedRegs_after_call hs hcs_drop
    sym_steps
    refine reaches_pair_u64 (rb.sp - 224#64 + 88#64) 0#64 1#64 _h88_8
      (by sep_frame; exact Entails.rfl) ?_
    have h128_8 : (rb.sp - 224#64 + 128#64) + 8#64 = rb.sp - 224#64 + 136#64 := by
      rw [BitVec.add_assoc]; rfl
    refine reaches_pair_u64 (rb.sp - 224#64 + 128#64) 0#64 0#64 h128_8
      (by sep_frame; exact Entails.rfl) ?_
    refine bm_reaches_forget_scratch (rb.sp - 224#64)
      (leBytes64 0#64 ++ leBytes64 1#64)
      (leBytes64 0#64)
      (leBytes64 vtEmpty ++ leBytes64 1#64)
      (leBytes64 0#64 ++ leBytes64 0#64)
      (leBytes64 0#64)
      (by omega)
      (by simp [leBytes64]) (by simp [leBytes64])
      (by simp [leBytes64]) (by simp [leBytes64]) (by simp [leBytes64])
      (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_clear_old_vec block oldPtr oldCap oldBs hold_le holdBd
      (by sep_frame; exact Entails.rfl) ?_
    have hcs_fields := hs_drop.2.2; cases hcs_fields
    sym_stack_free
    sym_ret
    refine Entails.trans ?_ (AtomSep.bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ physAvail)
    refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
    refine pure_sepConj_intro_left ⟨trivial, by omega, by omega⟩ ?_
    rw [← hrest_eq]
    have hpack := empty_vec_pack_from_cleared block vecPtr oldPtr oldCap
      hvec24 hold63 holdNe holdBd
    sep_rw [hpack]
    sep_frame

theorem bytes_merge_ok_zero_at_e0_of_code {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {rCur : MachineRegs}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (freeRefund : Nat → Nat) (fresh : Bool)
    (vtEmpty fnDropEmpty vtEven fnDropEven : BitVec 64)
    (fromStackNeed dropStackNeed : Nat)
    (deps : BytesFromVecCodeDepsU onExit pl ctx heap block freeRefund
      vtEmpty fnDropEmpty vtEven fnDropEven fromStackNeed dropStackNeed)
    (vecPtr bufPtrPtr slicePtr dataPtr restPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs rest : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed subStack : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + subStack ≤ rb.sp.toNat)
    (hfrom_stack : fromStackNeed ≤ subStack) (hdrop_stack : dropStackNeed ≤ subStack)
    (_hr_lt : rest.length < 2 ^ 64)
    (hrest_eq : restPtr = dataPtr + BitVec.ofNat 64 (bs.length - rest.length))
    (hcode : ctx ⊢ CodeAtomLoaded bytesMergeAtom pl)
    (hv1f0 : pl.veneerAt bytesMergeAtom.id 0x1f0 = none)
    (hs : BytesMergeSavedRegs rb rCur)
    (hx0 : rCur.x0 = 0#64) (hx8 : rCur.x8 = BitVec.ofNat 64 rest.length)
    (hx19 : rCur.x19 = vecPtr) (hx20 : rCur.x20 = bufPtrPtr) (hx24 : rCur.x24 = slicePtr) :
    Reaches onExit (pl.atomAddr bytesMergeAtom.id + 0xe0#64)
      (ctx ∗ regsOwn rCur ∗ BytesMergeSavedArea rb subStack ∗
        ptsToUninit (rb.sp - 224#64) 160 ∗
        MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ∗
        ProstBufCursorOwn bufPtrPtr slicePtr restPtr rest ∗
        ptsTo dataPtr dq bs ∗
        heap physAvail slotsAvail)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (224 + subStack) ∗
          (∃ₛ physAfter slotsAfter : Nat,
            ⌜rb'.x0 = 0#64 ∧
              physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
            SpqrByteVecOwn block vecPtr .full [] ∗
            ProstBufCursorOwn bufPtrPtr slicePtr
              (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) rest ∗
            ptsTo dataPtr dq bs ∗
            heap physAfter slotsAfter)) := by
  have hsp0_224 : (rb.sp - 224#64).toNat + 224 ≤ 2 ^ 64 := sp_sub224_bound hsp224
  rcases sp_off_eq (rb.sp - 224#64) with
    ⟨_hoff72, _, _hoff48, _, _, _, _h88_8, h88_16, _h112_8, _, _⟩
  dsimp only [BytesMergeSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show rCur = { rCur with
      x0 := 0#64, x8 := BitVec.ofNat 64 rest.length,
      x19 := vecPtr, x20 := bufPtrPtr, x24 := slicePtr,
      x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases rCur; dsimp at hx0 hx8 hx19 hx20 hx24 hsp_r hx29_r
    subst hx0 hx8 hx19 hx20 hx24 hsp_r hx29_r; rfl]
  rw [bm_scratch_split (rb.sp - 224#64) (by omega)]
  sym_steps; sym_branch hcbz
  · sym_steps
    refine reaches_prep_vec88 (rb.sp - 224#64) (a' := 0#64) (b' := 1#64) (c' := 0#64)
      (by sep_frame; exact Entails.rfl) (by decide) (by decide) (by decide) ?_
    rw [_h88_8, h88_16]
    have hsp88_bd : (rb.sp - 224#64 + 88#64).toNat + 24 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 88 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (rb.sp - 224#64).toNat + 88 < 2 ^ 64)]; omega
    have hsp112_bd : (rb.sp - 224#64 + 112#64).toNat + 32 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 112 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (rb.sp - 224#64).toNat + 112 < 2 ^ 64)]; omega
    have hx0_from : ((rb.sp - 224#64) + 160#64) - 72#64 = rb.sp - 224#64 + 88#64 := _hoff72
    have hx8_from : ((rb.sp - 224#64) + 160#64) - 48#64 = rb.sp - 224#64 + 112#64 := _hoff48
    have hcall_from := deps.from_empty_ok (rb.sp - 224#64 + 88#64) 1#64 (rb.sp - 224#64 + 112#64)
    sym_call hcall_from
    have hcs_from : CalleeSavedPreserved _ _ := ‹_›
    have hs_from := bmSavedRegs_after_call hs hcs_from
    refine reaches_pair_u64 (rb.sp - 224#64 + 112#64) vtEmpty 1#64 _h112_8
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_pair_u64 (rb.sp - 224#64 + 56#64)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_pair_u64 (rb.sp - 224#64 + 72#64)
      (by sep_frame; exact Entails.rfl) ?_
    apply reaches_perm_from_2nd
    · exact bytes_merge_epilogue_zero_at_1f4 heap block freeRefund fresh
        vtEmpty fnDropEmpty vtEven fnDropEven
        fromStackNeed dropStackNeed deps vecPtr bufPtrPtr slicePtr dataPtr restPtr dq
        oldBs bs rest physAvail slotsAvail physNeed slotsNeed subStack rb
        hsp hsp224 hdrop_stack hrest_eq hcode hs_from rfl (by dsimp only []; decide)
    · dsimp only [BytesMergeSavedArea]; sep_perm
  · exfalso
    simp only [decide_eq_true_eq] at hcbz
    rw [csel_zero_min_eq_zero] at hcbz
    cases hcbz

theorem bytes_merge_ok_zero_at_e0 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {rCur : MachineRegs}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (freeRefund : Nat → Nat) (fresh : Bool)
    (vtEmpty fnDropEmpty vtEven fnDropEven : BitVec 64)
    (fromStackNeed dropStackNeed : Nat)
    (deps : SpqrBytesFromVecDepsU onExit pl ctx heap block freeRefund
      vtEmpty fnDropEmpty vtEven fnDropEven fromStackNeed dropStackNeed)
    (vecPtr bufPtrPtr slicePtr dataPtr restPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs rest : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed subStack : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + subStack ≤ rb.sp.toNat)
    (hfrom_stack : fromStackNeed ≤ subStack) (hdrop_stack : dropStackNeed ≤ subStack)
    (hr_lt : rest.length < 2 ^ 64)
    (hrest_eq : restPtr = dataPtr + BitVec.ofNat 64 (bs.length - rest.length))
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoVarintCodeCtx pl)
    (hs : BytesMergeSavedRegs rb rCur)
    (hx0 : rCur.x0 = 0#64) (hx8 : rCur.x8 = BitVec.ofNat 64 rest.length)
    (hx19 : rCur.x19 = vecPtr) (hx20 : rCur.x20 = bufPtrPtr) (hx24 : rCur.x24 = slicePtr) :
    Reaches onExit (pl.atomAddr bytesMergeAtom.id + 0xe0#64)
      (ctx ∗ regsOwn rCur ∗ BytesMergeSavedArea rb subStack ∗
        ptsToUninit (rb.sp - 224#64) 160 ∗
        MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ∗
        ProstBufCursorOwn bufPtrPtr slicePtr restPtr rest ∗
        ptsTo dataPtr dq bs ∗
        heap physAvail slotsAvail)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (224 + subStack) ∗
          (∃ₛ physAfter slotsAfter : Nat,
            ⌜rb'.x0 = 0#64 ∧
              physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
            SpqrByteVecOwn block vecPtr .full [] ∗
            ProstBufCursorOwn bufPtrPtr slicePtr
              (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) rest ∗
            ptsTo dataPtr dq bs ∗
            heap physAfter slotsAfter)) :=
  bytes_merge_ok_zero_at_e0_of_code heap block freeRefund fresh
    vtEmpty fnDropEmpty vtEven fnDropEven
    fromStackNeed dropStackNeed (BytesFromVecCodeDepsU.ofSpqrU deps)
    vecPtr bufPtrPtr slicePtr dataPtr restPtr dq oldBs bs rest
    physAvail slotsAvail physNeed slotsNeed subStack rb
    hsp hsp224 hfrom_stack hdrop_stack hr_lt hrest_eq
    (ctx_code_bytes_merge hctx) (veneer_none_of_all hpl.ven_bytes_merge (off := 0x1f0))
    hs hx0 hx8 hx19 hx20 hx24

end LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergeBase
