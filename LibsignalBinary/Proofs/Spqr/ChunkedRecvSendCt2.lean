/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Pure -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import VerifiedLibraries.MuslRust
import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.ChainDefs
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.RawVecBase
import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop
import LibsignalBinary.Proofs.Spqr.StatesDefs
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.SpqrUcSendCt2Decomp

/-!
# SPQR v1.6.0 `Ct1SentEkReceived::send_ct2` Verification (`ChunkedRecvSendCt2`)

Proves `0-sorry` `ct1_sent_ek_recv_send_ct2_ok` (`AbiCallOk`) for
`spqr::v1::unchunked::send_ct::Ct1SentEkReceived::send_ct2` (`ct1SentEkRecvSendCt2Atom`) via
`ProofLib.VDec` (`GeneratedLean.VDec.SpqrUcSendCt2Decomp`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU16 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_emp emp_sepConj sepConj_mono sepExists_intro sepExists_elim
  pure_sepConj_elim_left pure_sepConj_intro_left ptsTo_nil ptsTo_append ptsToUninit_add
  pers_dup sepConj_mono_left sepConj_mono_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open VerifiedLibraries.RustStd (
  rustAllocSym rdlAllocSpec rustDeallocSym rustNoAllocShimSym rustNoAllocShimSpec
  doReserveFreshSpec doReserveGrowSpec rawVecGrowCapGen rawVecGrowCapGen_ge_req
  rawVecGrowCapGen_le_of_bounds
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.HMAC (toBEBytes)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Authenticator MlKem spqrAuthApi
  swapAdjacentPairs flipEndiannessOfEncapsulationStateBytes issue1275NeedsFlip
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1SentEkReceived Ct2Sent)
open LibsignalBinary.Proofs.Spqr.Defs (
  extMaxLogLevelFilterSym extMlKemEncaps2Sym extLibcruxHmacSym SpqrByteVecOwn AuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.ChainDefs (roDataAtomLoaded_ptsTo_bounds)
open LibsignalBinary.Proofs.Spqr.PolyBase (reclaim_byteVec_buf)
open LibsignalBinary.Proofs.Spqr.RawVecBase (spqrDoReserveAtom ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Spqr.StatesDefs (UnchunkedCt1SentEkReceivedOwn UnchunkedCt2SentOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx LogFilterOff optAllocPhysCost optAllocSlotsCost
  ct1SentEkRecvSendCt2Atom sliceConcatAtom ctLabelAtom ctLabelAtom_bytes
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps mlKemEncaps2CallSpec sliceConcat3CallSpec libcruxHmacSha256CallSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (SendCt2OutOwn ct1SentEkRecvSendCt2Spec)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2Pure (
  SendCt2OkInv send_ct2_ok_inv maxAllocPhysBound
  swapAdjacentPairs_length swapAdjacentPairs_append_even
  u16OfPairLE ptsTo_cons_cons_eq_u16 sle32_zext16_iff eq32_zext16_iff
  rev16_128 ptsTo_64_split join_swap64 leBytes64_rev64_eq_toBEBytes8
  mallocPhysCost_le_maxAllocPhysBound reallocPhysCost_le_maxAllocPhysBound
  mallocSlotsCost_le_32 reallocSlotsCost_le_36 optAllocSlotsCost_le_32
)
open GeneratedLean.VDec.SpqrUcSendCt2Decomp (
  spqrUcSendCt2MachCFG spqrUcSendCt2Hints spqrUcSendCt2IR
  spqrUcSendCt2_decompiled spqrUcSendCt2_all64 spqrUcSendCt2_relocs_eq
)
open VDec.IR (CalleeEnv IRReaches)
open VDec.Lift (
  calleeEnvOfList calleeAbiEnv_ofList calleeEntryOk_abi calleeEntryOk_abi_atom
  calleeEntryOk_abi_sret calleeEntryOk_data abiCallSpec abiCallSpecSret abiCallPost
  irFnOkAllocaCtx_abi2 liftFnAtom_abi_sound_withMaxCalleeStack_alloca_ctx
)

/-! ## 1. Heap & Stack Resource Budgets -/

/-- Physical memory budget for `Ct1SentEkReceived::send_ct2`. -/
@[expose] def sendCt2PhysNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) (ct1Len : Nat) : Nat :=
  mallocPhysCost 2080 +
    mallocPhysCost 128 +
    maxAllocPhysBound (2 * (ct1Len + 128)) +
    optAllocPhysCost (ct1Len + 171) +
    deps.hmacPhysNeed

/-- Virtual-address slot budget for `Ct1SentEkReceived::send_ct2`. -/
@[expose] def sendCt2SlotsNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  132 + deps.hmacSlotsNeed

/-- Stack budget (`0x150` frame plus maximum callee stack requirement) for `send_ct2`. -/
@[expose] def sendCt2StackNeed {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  0x150 + max (112 + deps.allocSN)
    (max (112 + deps.reallocSN)
      (max deps.deallocSN
        (max deps.encaps2SN
          (max deps.concat3SN deps.hmacSN))))

/-! ## 2. Pure & Separation-Logic Helpers -/

private def ByteVecTail (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (bufPtr : BitVec 64) (len : Nat) : SepProp :=
  if cap = 0 then emp
  else ptsToUninit (bufPtr + BitVec.ofNat 64 len) (cap - len) ∗ block bufPtr cap

private theorem spqrByteVecOwn_unpack (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block hdrPtr .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo bufPtr .full bs ∗
        ByteVecTail block cap bufPtr bs.length := by
  unfold SpqrByteVecOwn ByteVecTail
  refine sepExists_elim fun cap => sepExists_elim fun bufPtr => pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (pure_sepConj_intro_left hp Entails.rfl)
  by_cases hc : cap = 0
  · subst hc; have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hbs
    simp only [↓reduceIte, ptsTo_nil, sepConj_emp]; exact Entails.rfl
  · simp only [hc, ↓reduceIte]; sep_perm

private theorem spqrByteVecOwn_pack (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hbnd : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ cap) (hcap : cap < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbuf : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗ ByteVecTail block cap bufPtr bs.length) ⊢
      SpqrByteVecOwn block hdrPtr .full bs := by
  unfold SpqrByteVecOwn ByteVecTail
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (pure_sepConj_intro_left ⟨hbnd, hle, hcap, hne, hbuf⟩ Entails.rfl)
  by_cases hc : cap = 0
  · subst hc; have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hbs
    simp only [↓reduceIte, ptsTo_nil, sepConj_emp]; exact Entails.rfl
  · simp only [hc, ↓reduceIte]; sep_perm

private theorem cap_eq_zero_of_bv {cap : Nat} (hcap : cap < 2 ^ 63) (h : BitVec.ofNat 64 cap = 0#64) :
    cap = 0 := by
  have ht := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact ht

private theorem byteVecTail_zero {block : BitVec 64 → Nat → SepProp}
    {bufPtr : BitVec 64} {bs : List (BitVec 8)} (hle : bs.length ≤ 0) :
    (ptsTo bufPtr .full bs ∗ ByteVecTail block 0 bufPtr bs.length) ⊢ emp := by
  have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [hnil]; unfold ByteVecTail; simp only [↓reduceIte, ptsTo_nil, emp_sepConj]; exact Entails.rfl

private theorem byteVecTail_reclaim {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {cap : Nat} {bufPtr : BitVec 64} {bs : List (BitVec 8)}
    (hc : cap ≠ 0) (hle : bs.length ≤ cap) (hcap : cap < 2 ^ 63) :
    (ptsTo bufPtr .full bs ∗ ByteVecTail m.Block cap bufPtr bs.length) ⊢
      |==> (ptsToUninit bufPtr cap ∗ m.Block bufPtr cap) := by
  unfold ByteVecTail; simp only [hc, ↓reduceIte]; exact reclaim_byteVec_buf m hle hcap

private theorem rodata_extract_1 {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (a : AtomSep.ObjLink.ObjDataAtom) (h : ctx ⊢ RODataAtomLoaded a pl)
    (hr : a.relocs = [] := by rfl) (hl : a.bytes.length = a.size := by decide) :
    ctx ⊢ ctx ∗ ⌜(pl.atomAddr a.id).toNat + a.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr a.id) .discarded a.bytes := by
  have he := Entails.trans h (roDataAtomLoaded_ptsTo_bounds (atom := a) (pl := pl) hr hl)
  refine Entails.trans (Entails.of_eq (pers_dup ctx)) (Entails.trans (sepConj_mono_right ctx he) ?_)
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜(pl.atomAddr a.id).toNat % a.align.max 1 = 0 ∧ (pl.atomAddr a.id).toNat + a.size ≤ 2 ^ 48⌝ ∗
    ctx ∗ ptsTo (pl.atomAddr a.id) .discarded a.bytes) ?_
  refine pure_sepConj_elim_left fun ⟨_, hb⟩ =>
    Entails.trans (pure_sepConj_intro_left hb Entails.rfl) (by sep_perm)

private theorem pair64_at (p : BitVec 64) (off : BitVec 64) (a b : BitVec 64)
    (hoff : (p + off) + 8#64 = p + (off + 8#64) := by simp [BitVec.add_assoc]) :
    (ptsToU64 (p + off) .full a ∗ ptsToU64 (p + (off + 8#64)) .full b) =
      ptsTo (p + off) .full (leBytes64 a ++ leBytes64 b) := by
  rw [← hoff, ptsToU64_pair_eq]

private theorem append_ptsTo16 (p : BitVec 64) (bs1 bs2 : List (BitVec 8))
    (h1 : bs1.length = 16) (h2 : bs2.length = 16) :
    (ptsTo p .full bs1 ∗ ptsTo (p + 16#64) .full bs2) = ptsTo p .full (bs1 ++ bs2) := by
  simpa [h1] using (ptsTo_append (addr := p) (dq := .full) (bs1 := bs1) (bs2 := bs2) (by omega)).symm

private theorem evalSimdTwoRegMisc_rev16 (v : BitVec 128) :
    VDec.IR.evalSimdTwoRegMiscVal true false 0#2 1#5 v 0#128 = rev16_128 v := by
  unfold VDec.IR.evalSimdTwoRegMiscVal rev16_128; simp only [beq_self_eq_true, Bool.not_false, Bool.and_true, ↓reduceIte]
  bv_solve

private theorem ptsTo_128_split_4x32 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 128) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 32) ∗
       ptsTo (p + 32#64) .full ((bs.drop 32).take 32) ∗
       ptsTo (p + 64#64) .full ((bs.drop 64).take 32) ∗
       ptsTo (p + 96#64) .full (bs.drop 96)) := by
  have h1 := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take 32) (bs2 := bs.drop 32) (by simp [h])
  have h2 := ptsTo_append (addr := p + 32#64) (dq := .full) (bs1 := (bs.drop 32).take 32) (bs2 := (bs.drop 32).drop 32) (by simp [h])
  have h3 := ptsTo_append (addr := p + 64#64) (dq := .full) (bs1 := (bs.drop 64).take 32) (bs2 := (bs.drop 64).drop 32) (by simp [h])
  rw [List.take_append_drop] at h1 h2 h3
  simp only [List.drop_drop, List.length_take, List.length_drop, h,
    Nat.min_eq_left (by omega : 32 ≤ 128), Nat.min_eq_left (by omega : 32 ≤ 128 - 32),
    Nat.min_eq_left (by omega : 32 ≤ 128 - 64), BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h1 h2 h3
  rw [h1, h2, h3]

private theorem ptsTo_128_join_from_8x16 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 128) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE (List.take 16 (bs.take 32)) 0)) ∗
     ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE (List.drop 16 (bs.take 32)) 0)) ∗
     ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE (List.take 16 ((bs.drop 32).take 32)) 0)) ∗
     ptsTo (p + 48#64) .full (leBytes128 (word128OfBytesLE (List.drop 16 ((bs.drop 32).take 32)) 0)) ∗
     ptsTo (p + 64#64) .full (leBytes128 (word128OfBytesLE (List.take 16 ((bs.drop 64).take 32)) 0)) ∗
     ptsTo (p + 80#64) .full (leBytes128 (word128OfBytesLE (List.drop 16 ((bs.drop 64).take 32)) 0)) ∗
     ptsTo (p + 96#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (bs.drop 96)) 0)) ∗
     ptsTo (p + 112#64) .full (leBytes128 (word128OfBytesLE (List.drop 16 (bs.drop 96)) 0))) =
    ptsTo p .full bs := by
  have h16 : ∀ xs : List (BitVec 8), xs.length = 16 → leBytes128 (word128OfBytesLE xs 0) = xs := fun xs hx => by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := xs) (off := 0) (by omega),
        List.drop_zero, List.take_of_length_le (by omega)]
  have h32 : ∀ (q : BitVec 64) (xs : List (BitVec 8)), xs.length = 32 →
      (ptsTo q .full (leBytes128 (word128OfBytesLE (xs.take 16) 0)) ∗
       ptsTo (q + 16#64) .full (leBytes128 (word128OfBytesLE (xs.drop 16) 0))) = ptsTo q .full xs := by
    intro q xs hx
    rw [h16 _ (by simp [hx]), h16 _ (by simp [hx]),
        append_ptsTo16 q _ _ (by simp [hx]) (by simp [hx]), List.take_append_drop]
  have h0 := h32 p (bs.take 32) (by simp [h])
  have h1 := h32 (p + 32#64) ((bs.drop 32).take 32) (by simp [h])
  have h2 := h32 (p + 64#64) ((bs.drop 64).take 32) (by simp [h])
  have h3 := h32 (p + 96#64) (bs.drop 96) (by simp [h])
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h1 h2 h3
  rw [ptsTo_128_split_4x32 p h, ← h0, ← h1, ← h2, ← h3]; sep_perm

private theorem issue1275NeedsFlip_cons_cons (b0 b1 : BitVec 8) (rest : List (BitVec 8)) :
    issue1275NeedsFlip (b0 :: b1 :: rest) =
      let w := u16OfPairLE b0 b1
      if w == 0x0000#16 || w == 0xffff#16 then issue1275NeedsFlip rest
      else if w == 0x0001#16 || w == 0x0002#16 || w == 0xfffe#16 then false
      else if w == 0x0100#16 || w == 0x0200#16 || w == 0xfeff#16 then true
      else false := rfl

private theorem sub1_lt2_iff (w : BitVec 16) (hw_ne0 : w ≠ 0#16) :
    (w.zeroExtend 32 - 1#32 < 2#32) ↔ (w = 1#16 ∨ w = 2#16) := by
  constructor
  · intro h
    have hw_lt : w.toNat < 65536 := w.isLt
    have hw_pos : 1 ≤ w.toNat := by
      by_contra h0; exact hw_ne0 (BitVec.eq_of_toNat_eq (show w.toNat = 0 by omega))
    have hz : (w.zeroExtend 32).toNat = w.toNat := by
      rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    have hsub : (w.zeroExtend 32 - 1#32).toNat = w.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hz]; change 1 ≤ w.toNat; omega), hz]; rfl
    rw [BitVec.lt_def, hsub] at h; change w.toNat - 1 < 2 at h
    rcases (by omega : w.toNat = 1 ∨ w.toNat = 2) with h1 | h2
    · exact Or.inl (BitVec.eq_of_toNat_eq h1)
    · exact Or.inr (BitVec.eq_of_toNat_eq h2)
  · rintro (rfl | rfl) <;> decide

private theorem needsFlip_false_of_low (b0 b1 : BitVec 8) (rest : List (BitVec 8))
    (hw_ne0 : u16OfPairLE b0 b1 ≠ 0#16) (hw_le511 : (u16OfPairLE b0 b1).toNat ≤ 511)
    (hw_not12 : ¬ (u16OfPairLE b0 b1 = 1#16 ∨ u16OfPairLE b0 b1 = 2#16))
    (hw_ne100 : u16OfPairLE b0 b1 ≠ 0x0100#16) :
    issue1275NeedsFlip (b0 :: b1 :: rest) = false := by
  rw [issue1275NeedsFlip_cons_cons]; dsimp only; set w := u16OfPairLE b0 b1
  have hne_ffff : w ≠ 0xffff#16 := fun h => by rw [h] at hw_le511; simp at hw_le511
  have hne_1 : w ≠ 1#16 := fun h => hw_not12 (Or.inl h)
  have hne_2 : w ≠ 2#16 := fun h => hw_not12 (Or.inr h)
  have hne_fffe : w ≠ 0xfffe#16 := fun h => by rw [h] at hw_le511; simp at hw_le511
  have hne_200 : w ≠ 0x0200#16 := fun h => by rw [h] at hw_le511; simp at hw_le511
  have hne_feff : w ≠ 0xfeff#16 := fun h => by rw [h] at hw_le511; simp at hw_le511
  rw [beq_false_of_ne hw_ne0, beq_false_of_ne hne_ffff, beq_false_of_ne hne_1, beq_false_of_ne hne_2,
      beq_false_of_ne hne_fffe, beq_false_of_ne hw_ne100, beq_false_of_ne hne_200, beq_false_of_ne hne_feff]; rfl

private theorem needsFlip_false_of_high (b0 b1 : BitVec 8) (rest : List (BitVec 8))
    (hw_gt511 : 512 ≤ (u16OfPairLE b0 b1).toNat)
    (hw_ne200 : u16OfPairLE b0 b1 ≠ 0x0200#16) (hw_nefeff : u16OfPairLE b0 b1 ≠ 0xfeff#16)
    (hw_nefffe : u16OfPairLE b0 b1 ≠ 0xfffe#16) (hw_neffff : u16OfPairLE b0 b1 ≠ 0xffff#16) :
    issue1275NeedsFlip (b0 :: b1 :: rest) = false := by
  rw [issue1275NeedsFlip_cons_cons]; dsimp only; set w := u16OfPairLE b0 b1
  have hne0 : w ≠ 0#16 := fun h => by rw [h] at hw_gt511; simp at hw_gt511
  have hne1 : w ≠ 1#16 := fun h => by rw [h] at hw_gt511; simp at hw_gt511
  have hne2 : w ≠ 2#16 := fun h => by rw [h] at hw_gt511; simp at hw_gt511
  have hne100 : w ≠ 0x0100#16 := fun h => by rw [h] at hw_gt511; simp at hw_gt511
  rw [beq_false_of_ne hne0, beq_false_of_ne hw_neffff, beq_false_of_ne hne1, beq_false_of_ne hne2,
      beq_false_of_ne hw_nefffe, beq_false_of_ne hne100, beq_false_of_ne hw_ne200, beq_false_of_ne hw_nefeff]; rfl

private theorem ir_le_zext16_iff (w : BitVec 16) (c : BitVec 16) :
    (!(!w.zeroExtend 32 == c.zeroExtend 32 &&
       (AtomSep.subPState (w.zeroExtend 32) (c.zeroExtend 32)).n ==
       (AtomSep.subPState (w.zeroExtend 32) (c.zeroExtend 32)).v)) = true ↔ w.toNat ≤ c.toNat := by
  rw [← sle32_zext16_iff]; unfold AtomSep.subPState AtomSep.AddWithCarry; bv_solve

private theorem ir_cc_sub1_2_iff (w : BitVec 16) (hw_ne0 : w ≠ 0#16) :
    (!(AtomSep.subPState (w.zeroExtend 32 - 1#32) 2#32).c) = true ↔ (w = 1#16 ∨ w = 2#16) := by
  rw [← sub1_lt2_iff w hw_ne0]; unfold AtomSep.subPState AtomSep.AddWithCarry; bv_solve

private theorem trunc32_zext64_zext32 (w : BitVec 16) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 w)) = w.zeroExtend 32 := by bv_solve

private theorem ir_ls_u64_iff (a b : BitVec 64) :
    (!((AtomSep.subPState a b).c && !a == b)) = true ↔ a.toNat ≤ b.toNat := by
  have : a ≤ b ↔ a.toNat ≤ b.toNat := BitVec.le_def
  rw [← this]; unfold AtomSep.subPState AtomSep.AddWithCarry; bv_solve

private theorem ir_cc_u64_iff (a b : BitVec 64) :
    (!(AtomSep.subPState a b).c) = true ↔ a.toNat < b.toNat := by
  have : a < b ↔ a.toNat < b.toNat := BitVec.lt_def
  rw [← this]; unfold AtomSep.subPState AtomSep.AddWithCarry; bv_solve

private def rdlAllocSpecFlat (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ MAX_MALLOC_REQ ∧
      rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat ∧
      mallocPhysCost rb.x0.toNat ≤ physAvail ∧ mallocSlotsCost rb.x0.toNat ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
      rb'.x0.toNat + rb.x0.toNat ≤ USER_VA_LIMIT ∧
      rb'.x0.toNat + rb.x0.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb'.x0 rb.x0.toNat ∗ block rb'.x0 rb.x0.toNat ∗
    heap (physAvail - mallocPhysCost rb.x0.toNat) (slotsAvail - mallocSlotsCost rb.x0.toNat)

private theorem rdlAllocSpecFlat_eq (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa sn : Nat) : rdlAllocSpecFlat heap block pa sa sn = rdlAllocSpec heap block pa sa sn := rfl

private def doReserveFreshSpecFlat (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail allocSN : Nat) : AbiSpec where
  stackNeed := 112 + allocSN
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      rb.x3 = 1#64 ∧ rb.x4 = 1#64 ∧ 1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧
      1 * rawVecGrowCapGen 1 0 (rb.x1.toNat + rb.x2.toNat) ≤ MAX_MALLOC_REQ ∧
      mallocPhysCost (1 * rawVecGrowCapGen 1 0 (rb.x1.toNat + rb.x2.toNat)) ≤ physAvail ∧
      mallocSlotsCost (1 * rawVecGrowCapGen 1 0 (rb.x1.toNat + rb.x2.toNat)) ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ heap physAvail slotsAvail
  post := fun rb _rb' =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + 1 * rawVecGrowCapGen 1 0 (rb.x1.toNat + rb.x2.toNat) ≤ USER_VA_LIMIT ∧
        newPtr.toNat + 1 * rawVecGrowCapGen 1 0 (rb.x1.toNat + rb.x2.toNat) ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 (rawVecGrowCapGen 1 0 (rb.x1.toNat + rb.x2.toNat))) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr (1 * rawVecGrowCapGen 1 0 (rb.x1.toNat + rb.x2.toNat)) ∗
      block newPtr (1 * rawVecGrowCapGen 1 0 (rb.x1.toNat + rb.x2.toNat)) ∗
      heap (physAvail - mallocPhysCost (1 * rawVecGrowCapGen 1 0 (rb.x1.toNat + rb.x2.toNat)))
        (slotsAvail - mallocSlotsCost (1 * rawVecGrowCapGen 1 0 (rb.x1.toNat + rb.x2.toNat)))

private theorem doReserveFreshSpecFlat_eq (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (pa sa sn : Nat) :
    doReserveFreshSpecFlat heap block selfPtr oldPtr pa sa sn =
      doReserveFreshSpec heap block selfPtr oldPtr 1 1 pa sa sn := rfl

private def doReserveGrowSpecFlat (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocSN : Nat) : AbiSpec where
  stackNeed := 112 + reallocSN
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      rb.x3 = 1#64 ∧ rb.x4 = 1#64 ∧ 1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧
      1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldCap ∧
      1 * rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat) ≤ MAX_MALLOC_REQ ∧
      reallocPhysCost (1 * rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat)) ≤ physAvail ∧
      reallocSlotsCost (1 * rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat)) ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗
    block oldPtr oldCap ∗ heap physAvail slotsAvail
  post := fun rb _rb' =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + 1 * rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat) ≤ USER_VA_LIMIT ∧
        newPtr.toNat + 1 * rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat) ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 (rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat))) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (1 * rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat) - bs.length) ∗
      block newPtr (1 * rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat)) ∗
      heap (physAvail - reallocPhysCost (1 * rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat)) +
          VerifiedLibraries.Mallocng.Pure.freePhysRefund oldCap)
        (slotsAvail - reallocSlotsCost (1 * rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat)))

private theorem doReserveGrowSpecFlat_eq (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (pa sa sn : Nat) :
    doReserveGrowSpecFlat heap block selfPtr oldPtr oldCap bs pa sa sn =
      doReserveGrowSpec heap block selfPtr oldPtr 1 1 oldCap bs pa sa sn := by
  unfold doReserveGrowSpecFlat doReserveGrowSpec; simp only [Nat.one_mul]

private def sliceConcat3CallSpecFlat (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sret slicesPtr p0 p1 p2 : BitVec 64) (dqArr dq0 dq1 dq2 : Dfrac)
    (s0 s1 s2 : List (BitVec 8)) (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = sret ∧ rb.x1 = slicesPtr ∧ rb.x2 = 3#64 ∧
      sret.toNat + 24 ≤ 2 ^ 64 ∧ slicesPtr.toNat + 48 ≤ 2 ^ 64 ∧
      p0.toNat + s0.length ≤ 2 ^ 64 ∧ p1.toNat + s1.length ≤ 2 ^ 64 ∧
      p2.toNat + s2.length ≤ 2 ^ 64 ∧
      s0.length + s1.length + s2.length ≤ MAX_MALLOC_REQ ∧
      optAllocPhysCost (s0.length + s1.length + s2.length) ≤ physAvail ∧
      optAllocSlotsCost (s0.length + s1.length + s2.length) ≤ slotsAvail⌝ ∗
    ptsToUninit sret 24 ∗
    ptsToU64 slicesPtr dqArr p0 ∗
    ptsToU64 (slicesPtr + 8#64) dqArr (BitVec.ofNat 64 s0.length) ∗
    ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗
    ptsToU64 (slicesPtr + 24#64) dqArr (BitVec.ofNat 64 s1.length) ∗
    ptsToU64 (slicesPtr + 32#64) dqArr p2 ∗
    ptsToU64 (slicesPtr + 40#64) dqArr (BitVec.ofNat 64 s2.length) ∗
    ptsTo p0 dq0 s0 ∗ ptsTo p1 dq1 s1 ∗ ptsTo p2 dq2 s2 ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    SpqrByteVecOwn block sret .full (s0 ++ s1 ++ s2) ∗
    ptsToU64 slicesPtr dqArr p0 ∗
    ptsToU64 (slicesPtr + 8#64) dqArr (BitVec.ofNat 64 s0.length) ∗
    ptsToU64 (slicesPtr + 16#64) dqArr p1 ∗
    ptsToU64 (slicesPtr + 24#64) dqArr (BitVec.ofNat 64 s1.length) ∗
    ptsToU64 (slicesPtr + 32#64) dqArr p2 ∗
    ptsToU64 (slicesPtr + 40#64) dqArr (BitVec.ofNat 64 s2.length) ∗
    ptsTo p0 dq0 s0 ∗ ptsTo p1 dq1 s1 ∗ ptsTo p2 dq2 s2 ∗
    heap (physAvail - optAllocPhysCost (s0.length + s1.length + s2.length))
      (slotsAvail - optAllocSlotsCost (s0.length + s1.length + s2.length))

private theorem sliceConcat3CallSpecFlat_eq (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sret slicesPtr p0 p1 p2 : BitVec 64) (dqArr dq0 dq1 dq2 : Dfrac)
    (s0 s1 s2 : List (BitVec 8)) (pa sa sn : Nat) :
    sliceConcat3CallSpecFlat heap block sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2 pa sa sn =
      sliceConcat3CallSpec heap block sret slicesPtr p0 p1 p2 dqArr dq0 dq1 dq2 s0 s1 s2 pa sa sn := rfl

/-! ## 3. Main Theorem: `ct1_sent_ek_recv_send_ct2_ok` -/

set_option maxHeartbeats 1600000 in
theorem ct1_sent_ek_recv_send_ct2_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr : BitVec 64)
    (self : Ct1SentEkReceived (spqrAuthApi F))
    (res : Ct2Sent (spqrAuthApi F) × List (BitVec 8) × List (BitVec 8))
    (dqLog : Dfrac) (logVal : BitVec 64) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr ct1SentEkRecvSendCt2Atom.id) ctx
      (ct1SentEkRecvSendCt2Spec F K m.Heap m.Block outPtr selfPtr self res
        (LogFilterOff pl dqLog logVal) pa sa
        (sendCt2PhysNeed deps self.ct1.length)
        (sendCt2SlotsNeed deps)
        (sendCt2StackNeed deps)) := by
  have hcode : ctx ⊢ CodeAtomLoaded ct1SentEkRecvSendCt2Atom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hro_ctLabel : ctx ⊢ RODataAtomLoaded ctLabelAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hnoVen : ∀ r ∈ ct1SentEkRecvSendCt2Atom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → pl.veneerAt ct1SentEkRecvSendCt2Atom.id r.offset = none := by
    intro r hr hk
    have hall : (ct1SentEkRecvSendCt2Atom.relocs.all fun x =>
        !(x.kind == .call26 || x.kind == .jump26) ||
          decide (x.offset ∈ [0x16c, 0x1ec, 0x1f0, 0x1fc, 0x214, 0x268, 0x26c, 0x278, 0x2b4,
            0x330, 0x354, 0x368, 0x3a4, 0x3b8, 0x3cc, 0x40c, 0x430, 0x444, 0x470, 0x47c, 0x488])) = true := by
      dsimp only [ct1SentEkRecvSendCt2Atom]; rw [spqrUcSendCt2_relocs_eq]; decide
    have hr' := List.all_eq_true.mp hall r hr
    have hck : (r.kind == .call26 || r.kind == .jump26) = true := by rcases hk with h | h <;> simp [h]
    simp only [hck, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hr'
    exact hpl.ven_send_ct2 r.offset hr'
  let mcs := max (112 + deps.allocSN) (max (112 + deps.reallocSN)
    (max deps.deallocSN (max deps.encaps2SN (max deps.concat3SN deps.hmacSN))))
  let callees : CalleeEnv := calleeEnvOfList pl spqrUcSendCt2MachCFG.symSigs [
    fun s => ∃ pa' sa', s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa' sa' deps.allocSN),
    fun s => ∃ ptr req pa' sa', s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa' sa' deps.deallocSN),
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun s => ∃ sretPtr keyPtr dataPtr key data pa' sa', s = abiCallSpecSret 7 0
      (libcruxHmacSha256CallSpec F m.Heap m.Block sretPtr keyPtr dataPtr .full .full key data pa' sa'
        deps.hmacPhysNeed deps.hmacSlotsNeed deps.hmacSN),
    fun s => ∃ esPtr ekPtr sretPtr esVec ekVec, s = abiCallSpecSret 2 0
      (mlKemEncaps2CallSpec K deps.encaps2SN esPtr ekPtr sretPtr .full .full esVec ekVec),
    fun _ => False,
    fun s => ∃ srcBs, s = abiCallSpec 3 1 (memcpyUninitSpec .full srcBs),
    fun s => (∃ hdrPtr oldPtr pa' sa', s = abiCallSpec 5 0 (doReserveFreshSpec m.Heap m.Block hdrPtr oldPtr 1 1 pa' sa' deps.allocSN)) ∨
             (∃ hdrPtr oldPtr oldCap bs pa' sa', s = abiCallSpec 5 0 (doReserveGrowSpec m.Heap m.Block hdrPtr oldPtr 1 1 oldCap bs pa' sa' deps.reallocSN)),
    fun s => ∃ sret slicesPtr p0 p1 p2 s0 s1 s2 pa' sa', s = abiCallSpec 3 1
      (sliceConcat3CallSpec m.Heap m.Block sret slicesPtr p0 p1 p2 .full .discarded .full .full s0 s1 s2 pa' sa' deps.concat3SN),
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False
  ]
  have hcallees : VDec.Lift.CalleeAbiEnv onExit ct1SentEkRecvSendCt2Atom pl ctx mcs
      spqrUcSendCt2MachCFG.symSigs callees spqrUcSendCt2MachCFG.sretSyms := by
    apply calleeAbiEnv_ofList; intro i sym hget
    match i with
    | 0 =>
      cases hget
      exact calleeEntryOk_abi (symId := 0) (symName := rustAllocSym) (argCount := 2) (retCount := 1) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨pa', sa', hs⟩ => ⟨_, hs, {}, by dsimp only [rdlAllocSpec, mcs]; omega, deps.alloc_ok pa' sa'⟩
    | 1 =>
      cases hget
      exact calleeEntryOk_abi (symId := 1) (symName := rustDeallocSym) (argCount := 3) (retCount := 0) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨ptr, req, pa', sa', hs⟩ => ⟨_, hs, {}, by dsimp only [freeBlockNoRefundSpec, mcs]; omega, deps.dealloc_no_refund_ok ptr req pa' sa'⟩
    | 2 =>
      cases hget
      exact calleeEntryOk_abi (symId := 2) (symName := rustNoAllocShimSym) (argCount := 0) (retCount := 0) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ hs => ⟨_, hs, {}, by dsimp only [rustNoAllocShimSpec, mcs]; omega, deps.shim_ok⟩
    | 3 =>
      cases hget
      exact calleeEntryOk_abi_sret (symId := 3) (symName := extLibcruxHmacSym) (argCount := 7) (retCount := 0) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨sretPtr, keyPtr, dataPtr, key, data, pa', sa', hs⟩ =>
          ⟨_, hs, {}, by dsimp only [libcruxHmacSha256CallSpec, mcs]; omega,
            deps.hmac_ok sretPtr keyPtr dataPtr .full .full key data pa' sa'⟩
    | 4 =>
      cases hget
      exact calleeEntryOk_abi_sret (symId := 4) (symName := extMlKemEncaps2Sym) (argCount := 2) (retCount := 0) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨esPtr, ekPtr, sretPtr, esVec, ekVec, hs⟩ =>
          ⟨_, hs, {}, by dsimp only [mlKemEncaps2CallSpec, mcs]; omega,
            deps.encaps2_ok esPtr ekPtr sretPtr .full .full esVec ekVec⟩
    | 5 => cases hget; exact calleeEntryOk_data (symId := 5)
    | 6 =>
      cases hget
      exact calleeEntryOk_abi (symId := 6) (symName := "memcpy") (argCount := 3) (retCount := 1) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨srcBs, hs⟩ => ⟨_, hs, {}, by dsimp only [memcpyUninitSpec, mcs]; omega, deps.memcpy_ok .full srcBs⟩
    | 7 =>
      cases hget
      exact calleeEntryOk_abi_atom (symId := 7) (calleeId := spqrDoReserveAtom.id) (argCount := 5) (retCount := 0) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ h => by
          rcases h with ⟨hdrPtr, oldPtr, pa', sa', hs⟩ | ⟨hdrPtr, oldPtr, oldCap, bs, pa', sa', hs⟩
          · exact ⟨_, hs, {}, by dsimp only [doReserveFreshSpec, RawVecBase.doReserveFreshUnifiedSpec, mcs]; omega,
              deps.do_reserve_fresh_ok hpl hctx hdrPtr oldPtr 1 1 pa' sa'⟩
          · exact ⟨_, hs, {}, by dsimp only [doReserveGrowSpec, RawVecBase.doReserveGrowUnifiedSpec, mcs]; omega,
              deps.do_reserve_grow_ok hpl hctx hdrPtr oldPtr 1 1 oldCap bs pa' sa'⟩
    | 8 =>
      cases hget
      exact calleeEntryOk_abi_atom (symId := 8) (calleeId := sliceConcatAtom.id) (argCount := 3) (retCount := 1) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨sret, slicesPtr, p0, p1, p2, s0, s1, s2, pa', sa', hs⟩ =>
          ⟨_, hs, {}, by dsimp only [sliceConcat3CallSpec, mcs]; omega,
            deps.slice_concat3_ok sret slicesPtr p0 p1 p2 .full .discarded .full .full s0 s1 s2 pa' sa'⟩
    | 9 => cases hget; exact calleeEntryOk_data (symId := 9)
    | 10 => cases hget; exact calleeEntryOk_data (symId := 10)
    | 11 => cases hget; exact calleeEntryOk_data (symId := 11)
    | 12 => cases hget; exact calleeEntryOk_data (symId := 12)
    | 13 => cases hget; exact calleeEntryOk_data (symId := 13)
    | 14 => cases hget; exact calleeEntryOk_data (symId := 14)
    | 15 => cases hget; exact calleeEntryOk_data (symId := 15)
    | 16 => cases hget; exact calleeEntryOk_data (symId := 16)
    | 17 => cases hget; exact calleeEntryOk_data (symId := 17)
    | 18 => cases hget; exact calleeEntryOk_data (symId := 18)
    | 19 => cases hget; exact calleeEntryOk_data (symId := 19)
    | _ + 20 => cases hget
  refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca_ctx ct1SentEkRecvSendCt2Atom spqrUcSendCt2MachCFG
    spqrUcSendCt2Hints spqrUcSendCt2IR callees _ 2 0 mcs
    hcode spqrUcSendCt2_decompiled spqrUcSendCt2_all64 rfl rfl rfl rfl {} hcallees ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only [mcs]; omega))
  apply irFnOkAllocaCtx_abi2; intro ab x0 x1 hab
  rcases hab 0 216 rfl with ⟨hab_ne, hab_al8, hab_bnd⟩
  dsimp only [Arm64.USER_VA_LIMIT] at hab_bnd
  conv => arg 7; dsimp only [ct1SentEkRecvSendCt2Spec, spqrUcSendCt2IR, VDec.IR.allocasUninit]
  ir_pure_left ⟨hx0, hx1, hsend_ok, hout_al, hout_bnd, hself_al, hself_bnd, hpa_need, hsa_need⟩
  subst x0 x1
  obtain ⟨⟨esVec, ekVec, hes_len, hek_len, hesVec_eq, hekVec_eq, hmacKey_lt, hmacData_lt, hres_eq⟩⟩ := send_ct2_ok_inv hsend_ok
  let tailPost : List VDec.IR.Val → SepProp := abiCallPost
    (ct1SentEkRecvSendCt2Spec F K m.Heap m.Block outPtr selfPtr self res
      (LogFilterOff pl dqLog logVal) pa sa (sendCt2PhysNeed deps self.ct1.length)
      (sendCt2SlotsNeed deps) (sendCt2StackNeed deps))
    [.i64 outPtr, .i64 selfPtr] 0
  change IRReaches spqrUcSendCt2IR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 216 ∗ emp) 0 _ _ tailPost
  have hro := rodata_extract_1 ctLabelAtom hro_ctLabel
  rw [ctLabelAtom_bytes] at hro
  ir_sep_apply hro; ir_pure_left hctLabel_bnd
  conv => arg 7; dsimp only [LogFilterOff, UnchunkedCt1SentEkReceivedOwn, AuthenticatorOwn]
  ir_pure_left _; ir_pure_left _; ir_pure_left hlog_le
  ir_sep_apply (spqrByteVecOwn_unpack m.Block selfPtr self.auth.rootKey)
  ir_exists rkCap; ir_exists rkBuf; ir_pure_left ⟨_, hrk_le, hrk_cap, hrk_ne, hrk_buf⟩
  ir_sep_apply (spqrByteVecOwn_unpack m.Block (selfPtr + 24#64) self.auth.macKey)
  ir_exists mkCap; ir_exists mkBuf; ir_pure_left ⟨_, hmk_le, hmk_cap, hmk_ne, hmk_buf⟩
  ir_sep_apply (spqrByteVecOwn_unpack m.Block (selfPtr + 0x30#64) self.es)
  ir_exists esCap; ir_exists esBuf; ir_pure_left ⟨_, hes_le, hes_cap, hes_ne, hes_buf⟩
  ir_sep_apply (spqrByteVecOwn_unpack m.Block (selfPtr + 0x48#64) self.ek)
  ir_exists ekCap; ir_exists ekBuf; ir_pure_left ⟨_, hek_le, hek_cap, hek_ne, hek_buf⟩
  ir_sep_apply (spqrByteVecOwn_unpack m.Block (selfPtr + 0x60#64) self.ct1)
  ir_exists ct1Cap; ir_exists ct1Buf; ir_pure_left ⟨_, hct1_le, hct1_cap, hct1_ne, hct1_buf⟩
  simp only [BitVec.add_assoc]
  have hctLabel_len : Authenticator.ctLabel.length = 35 := by decide
  have hbe8_len : (toBEBytes 8 self.epoch).length = 8 := by simp [toBEBytes]
  have hct1_lt32 : self.ct1.length + 171 < 2 ^ 32 := by
    have := hmacData_lt
    simp only [List.length_append, hctLabel_len, hbe8_len] at this
    have hct2l : (K.encaps2 esVec ekVec).toList.length = 128 := by simp
    omega
  -- Shared epilogue: B36 -> B34 -> B32 -> B30 -> B29 -> B24
  let ct2 := (K.encaps2 esVec ekVec).toList
  have hct2_len : ct2.length = 128 := by simp [ct2]
  let logCell : SepProp := ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal
  let roCell : SepProp := ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel
  let selfAuthHead : SepProp :=
    ptsToU64 selfPtr .full (BitVec.ofNat 64 rkCap) ∗ ptsToU64 (selfPtr + 8#64) .full rkBuf ∗
    ptsToU64 (selfPtr + 16#64) .full (BitVec.ofNat 64 self.auth.rootKey.length) ∗
    ptsToU64 (selfPtr + 24#64) .full (BitVec.ofNat 64 mkCap) ∗
    ptsTo rkBuf .full self.auth.rootKey ∗ ByteVecTail m.Block rkCap rkBuf self.auth.rootKey.length ∗
    ptsTo mkBuf .full self.auth.macKey ∗ ByteVecTail m.Block mkCap mkBuf self.auth.macKey.length
  let selfRestHdrs : SepProp :=
    ptsToU64 (selfPtr + 32#64) .full mkBuf ∗ ptsToU64 (selfPtr + 40#64) .full (BitVec.ofNat 64 self.auth.macKey.length) ∗
    ptsToU64 (selfPtr + 48#64) .full (BitVec.ofNat 64 esCap) ∗ ptsToU64 (selfPtr + 56#64) .full esBuf ∗
    ptsToU64 (selfPtr + 64#64) .full (BitVec.ofNat 64 self.es.length) ∗ ptsToU64 (selfPtr + 72#64) .full (BitVec.ofNat 64 ekCap) ∗
    ptsToU64 (selfPtr + 80#64) .full ekBuf ∗ ptsToU64 (selfPtr + 88#64) .full (BitVec.ofNat 64 self.ek.length) ∗
    ptsTo (selfPtr + 96#64) .full (leBytes64 (BitVec.ofNat 64 ct1Cap) ++ leBytes64 ct1Buf) ∗
    ptsToU64 (selfPtr + 112#64) .full (BitVec.ofNat 64 self.ct1.length) ∗ ptsToU64 (selfPtr + 120#64) .full self.epoch
  let esBody : SepProp := ptsTo esBuf .full self.es ∗ ByteVecTail m.Block esCap esBuf self.es.length
  let ekBody : SepProp := ptsTo ekBuf .full self.ek ∗ ByteVecTail m.Block ekCap ekBuf self.ek.length
  -- B36: drop ekBuf, return
  have hB36 : ∀ paF saF, pa - sendCt2PhysNeed deps self.ct1.length ≤ paF →
      sa - sendCt2SlotsNeed deps ≤ saF →
      IRReaches spqrUcSendCt2IR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 216 ∗ emp) 36
        [.i64 (BitVec.ofNat 64 ekCap), .i64 ekBuf]
        (SendCt2OutOwn m.Block outPtr .full res ∗ ptsToUninit selfPtr 128 ∗
          ekBody ∗ m.Heap paF saF ∗ logCell ∗ ptsToUninit (ab 0) 216 ∗ ctx ∗ roCell) tailPost := by
    intro paF saF hpaF hsaF
    have hB38 : IRReaches spqrUcSendCt2IR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 216 ∗ emp) 38 []
        (SendCt2OutOwn m.Block outPtr .full res ∗ ptsToUninit selfPtr 128 ∗
          m.Heap paF saF ∗ logCell ∗ ptsToUninit (ab 0) 216 ∗ ctx ∗ roCell) tailPost := by
      ir_enter; dsimp only [tailPost, abiCallPost, ct1SentEkRecvSendCt2Spec, LogFilterOff, logCell]
      refine Entails.trans ?_ (sepConj_mono (sepExists_intro _ paF) Entails.rfl)
      refine Entails.trans ?_ (sepConj_mono (sepExists_intro _ saF) Entails.rfl)
      refine Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left ⟨hpaF, hsaF⟩ Entails.rfl) Entails.rfl)
      exact Entails.trans (by sep_perm : _ ⊢ (ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗
        (SendCt2OutOwn m.Block outPtr .full res ∗ ptsToUninit selfPtr 128 ∗ m.Heap paF saF)) ∗
        ptsToUninit (ab 0) 216 ∗ ctx ∗ roCell)
        (Entails.trans (sepConj_mono (sepConj_mono (pure_sepConj_intro_left hlog_le Entails.rfl) Entails.rfl) Entails.rfl)
          (by sep_cancel))
    ir_enter; ir_branch hek0
    · have hc0 := cap_eq_zero_of_bv hek_cap (by simpa using hek0)
      subst hc0; dsimp only [ekBody]; ir_sep_apply (byteVecTail_zero (block := m.Block) hek_le)
      exact VDec.IR.IRReaches.conseq (by sep_perm) hB38
    · have hcnz : ekCap ≠ 0 := by rintro rfl; simp at hek0
      dsimp only [ekBody]; ir_sep_apply (byteVecTail_reclaim m hcnz hek_le hek_cap)
      ir_enter; ir_call (freeBlockNoRefundSpec m.Heap m.Block ekBuf ekCap paF saF deps.deallocSN)
      · ir_steps; exact VDec.IR.IRReaches.conseq (by sep_perm) hB38
      · exact ⟨ekBuf, ekCap, paF, saF, rfl⟩
  -- B34: drop esBuf -> B36
  have hB34 : ∀ paF saF, pa - sendCt2PhysNeed deps self.ct1.length ≤ paF →
      sa - sendCt2SlotsNeed deps ≤ saF →
      IRReaches spqrUcSendCt2IR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 216 ∗ emp) 34
        [.i64 (BitVec.ofNat 64 esCap), .i64 (BitVec.ofNat 64 ekCap), .i64 esBuf, .i64 ekBuf]
        (SendCt2OutOwn m.Block outPtr .full res ∗ ptsToUninit selfPtr 128 ∗
          esBody ∗ ekBody ∗ m.Heap paF saF ∗ logCell ∗ ptsToUninit (ab 0) 216 ∗ ctx ∗ roCell) tailPost := by
    intro paF saF hpaF hsaF
    ir_enter; ir_branch hes0
    · have hc0 := cap_eq_zero_of_bv hes_cap (by simpa using hes0)
      subst hc0; dsimp only [esBody]; ir_sep_apply (byteVecTail_zero (block := m.Block) hes_le)
      exact VDec.IR.IRReaches.conseq (by sep_perm) (hB36 paF saF hpaF hsaF)
    · have hcnz : esCap ≠ 0 := by rintro rfl; simp at hes0
      dsimp only [esBody]; ir_sep_apply (byteVecTail_reclaim m hcnz hes_le hes_cap)
      ir_enter; ir_call (freeBlockNoRefundSpec m.Heap m.Block esBuf esCap paF saF deps.deallocSN)
      · ir_steps; exact VDec.IR.IRReaches.conseq (by sep_perm) (hB36 paF saF hpaF hsaF)
      · exact ⟨esBuf, esCap, paF, saF, rfl⟩
  -- B30: append ct2 to ct1Buf', concat3, hmac, drop macIn, B32 pack outPtr, drop ct1Buf' -> B34
  have hB30 : ∀ (ct1Cap' : Nat) (ct1Buf' : BitVec 64) (ct2Buf : BitVec 64) (pa3 sa3 : Nat),
      self.ct1.length + 128 ≤ ct1Cap' → ct1Cap' < 2 ^ 63 → ct1Buf' ≠ 0#64 → ct1Buf'.toNat + ct1Cap' ≤ 2 ^ 64 →
      ct2Buf ≠ 0#64 → ct2Buf.toNat + 128 ≤ 2 ^ 64 →
      pa - sendCt2PhysNeed deps self.ct1.length + optAllocPhysCost (self.ct1.length + 171) + deps.hmacPhysNeed ≤ pa3 →
      sa - sendCt2SlotsNeed deps + 32 + deps.hmacSlotsNeed ≤ sa3 →
      IRReaches spqrUcSendCt2IR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 216 ∗ emp) 30
        [.i64 ct2Buf, .i64 (BitVec.ofNat 64 self.ct1.length), .i64 mkBuf,
         .i64 (BitVec.ofNat 64 self.auth.macKey.length), .i64 selfPtr, .i64 outPtr,
         .i64 (BitVec.ofNat 64 esCap), .i64 (BitVec.ofNat 64 ekCap), .i64 esBuf, .i64 ekBuf]
        (ptsToUninit outPtr 104 ∗ selfAuthHead ∗ selfRestHdrs ∗ esBody ∗ ekBody ∗
          ptsTo ct1Buf' .full self.ct1 ∗
          ptsToUninit (ct1Buf' + BitVec.ofNat 64 self.ct1.length) (ct1Cap' - self.ct1.length) ∗
          m.Block ct1Buf' ct1Cap' ∗
          ptsTo ct2Buf .full ct2 ∗ m.Block ct2Buf 128 ∗
          ptsToU64 (ab 0) .full self.epoch ∗
          ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 ct1Cap') ∗
          ptsToU64 (ab 0 + 16#64) .full ct1Buf' ∗
          ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 self.ct1.length) ∗
          ptsToUninit (ab 0 + 32#64) 184 ∗
          m.Heap pa3 sa3 ∗ logCell ∗ ctx ∗ roCell) tailPost := by
    intro ct1Cap' ct1Buf' ct2Buf pa3 sa3 hcap'_ge hcap'_63 hbuf'_ne hbuf'_bnd hct2_ne hct2_bnd hpa3 hsa3
    have hct1_tail_split : ptsToUninit (ct1Buf' + BitVec.ofNat 64 self.ct1.length) (ct1Cap' - self.ct1.length) =
        (ptsToUninit (ct1Buf' + BitVec.ofNat 64 self.ct1.length) 128 ∗
         ptsToUninit (ct1Buf' + BitVec.ofNat 64 (self.ct1.length + 128)) (ct1Cap' - (self.ct1.length + 128))) := by
      have hsum : 128 + (ct1Cap' - (self.ct1.length + 128)) = ct1Cap' - self.ct1.length := by omega
      rw [← hsum, ptsToUninit_add (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hct1_tail_split, ptsTo_128_split_4x32 ct2Buf hct2_len]
    ir_alloca_split (ct1Buf' + BitVec.ofNat 64 self.ct1.length) [32, 32, 32, 32]
    ir_alloca_split (ab 0 + 32#64) [8, 8, 8, 8, 8, 8, 8, 80, 24, 8, 16]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    ir_enter; ir_steps
    simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
    ir_sep_rw [(ptsTo_128_split_4x32 (ct1Buf' + BitVec.ofNat 64 self.ct1.length) hct2_len).symm]
    have hct12_join : (ptsTo ct1Buf' .full self.ct1 ∗ ptsTo (ct1Buf' + BitVec.ofNat 64 self.ct1.length) .full ct2) =
        ptsTo ct1Buf' .full (self.ct1 ++ ct2) := by
      exact (ptsTo_append (addr := ct1Buf') (dq := .full) (bs1 := self.ct1) (bs2 := ct2) (by omega)).symm
    have hct2_join : (ptsTo ct2Buf .full (ct2.take 32) ∗ ptsTo (ct2Buf + 32#64) .full ((ct2.drop 32).take 32) ∗
        ptsTo (ct2Buf + 64#64) .full ((ct2.drop 64).take 32) ∗ ptsTo (ct2Buf + 96#64) .full (ct2.drop 96)) =
        ptsTo ct2Buf .full ct2 := (ptsTo_128_split_4x32 ct2Buf hct2_len).symm
    ir_sep_rw [hct12_join]; ir_sep_rw [hct2_join]
    have hbe8 : ptsToU64 (ab 0 + 192#64) .full (rev64 self.epoch) = ptsTo (ab 0 + 192#64) .full (toBEBytes 8 self.epoch) := by
      unfold ptsToU64; rw [leBytes64_rev64_eq_toBEBytes8]
    ir_sep_rw [hbe8]
    have htot_eq : Authenticator.ctLabel.length + (toBEBytes 8 self.epoch).length + (self.ct1 ++ ct2).length = self.ct1.length + 171 := by
      simp [hctLabel_len, hbe8_len, hct2_len]; omega
    have hct1_add128 : BitVec.ofNat 64 self.ct1.length + 128#64 = BitVec.ofNat 64 (self.ct1 ++ ct2).length := by
      rw [List.length_append, hct2_len, BitVec.ofNat_add]
    have hsl_norm :
        (ptsToU64 (ab 0 + 40#64) .full (callees.symAddr 19) ∗
         ptsToU64 (ab 0 + 48#64) .full (BitVec.zeroExtend 64 35#32) ∗
         ptsToU64 (ab 0 + 56#64) .full (ab 0 + BitVec.ofInt 64 192) ∗
         ptsToU64 (ab 0 + 64#64) .full (BitVec.zeroExtend 64 8#32) ∗
         ptsToU64 (ab 0 + 72#64) .full ct1Buf' ∗
         ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 self.ct1.length + 128#64)) =
        (ptsToU64 (ab 0 + 40#64) .full (pl.atomAddr ctLabelAtom.id) ∗
         ptsToU64 ((ab 0 + 40#64) + 8#64) .full (BitVec.ofNat 64 Authenticator.ctLabel.length) ∗
         ptsToU64 ((ab 0 + 40#64) + 16#64) .full (ab 0 + 192#64) ∗
         ptsToU64 ((ab 0 + 40#64) + 24#64) .full (BitVec.ofNat 64 (toBEBytes 8 self.epoch).length) ∗
         ptsToU64 ((ab 0 + 40#64) + 32#64) .full ct1Buf' ∗
         ptsToU64 ((ab 0 + 40#64) + 40#64) .full (BitVec.ofNat 64 (self.ct1 ++ ct2).length)) := by
      rw [hct1_add128, show callees.symAddr 19 = pl.atomAddr ctLabelAtom.id by
            simp [callees, calleeEnvOfList, spqrUcSendCt2MachCFG, VDec.Lift.symAddrOfSigs,
              AtomSep.ObjLink.LinkPlacement.targetBase, ctLabelAtom]; rfl,
          show BitVec.ofInt 64 192 = 192#64 from rfl,
          show BitVec.zeroExtend 64 (35#32 : BitVec 32) = BitVec.ofNat 64 Authenticator.ctLabel.length by simp [hctLabel_len],
          show BitVec.zeroExtend 64 (8#32 : BitVec 32) = BitVec.ofNat 64 (toBEBytes 8 self.epoch).length by simp [hbe8_len]]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_sep_rw [hsl_norm]
    ir_call (sliceConcat3CallSpecFlat m.Heap m.Block (ab 0 + 168#64) (ab 0 + 40#64)
      (pl.atomAddr ctLabelAtom.id) (ab 0 + 192#64) ct1Buf' .full .discarded .full .full
      Authenticator.ctLabel (toBEBytes 8 self.epoch) (self.ct1 ++ ct2) pa3 sa3 deps.concat3SN) with rvC
    · let macIn := Authenticator.ctLabel ++ toBEBytes 8 self.epoch ++ (self.ct1 ++ ct2)
      let pa4 := pa3 - optAllocPhysCost macIn.length
      let sa4 := sa3 - optAllocSlotsCost macIn.length
      have hmi_len_eq : macIn.length = Authenticator.ctLabel.length + (toBEBytes 8 self.epoch).length + (self.ct1 ++ ct2).length := by
        simp [macIn, List.length_append, Nat.add_assoc]
      rw [← hmi_len_eq]
      ir_sep_apply (spqrByteVecOwn_unpack m.Block (ab 0 + 168#64) macIn)
      ir_exists miCap; ir_exists miBuf; ir_pure_left ⟨_, hmi_le, hmi_cap, hmi_ne, hmi_buf⟩
      simp only [BitVec.add_assoc]
      ir_alloca_reclaim (ab 0 + 40#64) [8, 8, 8]
      ir_steps
      dsimp only [selfAuthHead]
      ir_call (abiCallSpecSret 7 0 (libcruxHmacSha256CallSpec F m.Heap m.Block (ab 0 + 40#64) mkBuf miBuf .full .full
        self.auth.macKey macIn pa4 sa4 deps.hmacPhysNeed deps.hmacSlotsNeed deps.hmacSN))
      · ir_exists pa5; ir_exists sa5; ir_pure_left ⟨hpa5, hsa5⟩
        ir_steps
        have hpa5_ge : pa - sendCt2PhysNeed deps self.ct1.length ≤ pa5 := by
          have : macIn.length = self.ct1.length + 171 := by
            dsimp only [macIn]; simp [hctLabel_len, hbe8_len, hct2_len]; omega
          dsimp only [pa4] at hpa5; rw [this] at hpa5; omega
        have hsa5_ge : sa - sendCt2SlotsNeed deps ≤ sa5 := by
          have := optAllocSlotsCost_le_32 macIn.length
          dsimp only [sa4] at hsa5; omega
        -- Shared B32: pack outPtr, drop ct1Buf' -> B34
        have hB32 : IRReaches spqrUcSendCt2IR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 216 ∗ emp) 32
            [.i64 selfPtr, .i64 outPtr, .i64 ct2Buf, .i64 mkBuf,
             .i64 (BitVec.ofNat 64 self.auth.macKey.length), .i64 (BitVec.ofNat 64 esCap),
             .i64 ct1Buf', .i64 (BitVec.ofNat 64 ekCap), .i64 esBuf, .i64 ekBuf]
            (ptsToUninit outPtr 104 ∗ selfAuthHead ∗ selfRestHdrs ∗ esBody ∗ ekBody ∗
              ptsTo ct1Buf' .full (self.ct1 ++ ct2) ∗
              ptsToUninit (ct1Buf' + BitVec.ofNat 64 (self.ct1.length + 128)) (ct1Cap' - (self.ct1.length + 128)) ∗
              m.Block ct1Buf' ct1Cap' ∗
              ptsTo ct2Buf .full ct2 ∗ m.Block ct2Buf 128 ∗
              ptsToU64 (ab 0) .full self.epoch ∗
              ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 ct1Cap') ∗
              ptsToU64 (ab 0 + 16#64) .full ct1Buf' ∗
              ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 self.ct1.length) ∗
              ptsToUninit (ab 0 + 32#64) 8 ∗
              SpqrByteVecOwn m.Block (ab 0 + 40#64) .full ((CryptoGames.HMAC.hmacWith F self.auth.macKey macIn).take 32) ∗
              ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 (toBEBytes 8 self.epoch).length) ∗
              ptsToU64 (ab 0 + 72#64) .full ct1Buf' ∗
              ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 (self.ct1 ++ ct2).length) ∗
              ptsToUninit (ab 0 + 88#64) 80 ∗
              ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 miCap) ∗
              ptsToU64 (ab 0 + 176#64) .full miBuf ∗
              ptsToU64 (ab 0 + 184#64) .full (BitVec.ofNat 64 macIn.length) ∗
              ptsTo (ab 0 + 192#64) .full (toBEBytes 8 self.epoch) ∗
              ptsToUninit (ab 0 + 200#64) 16 ∗
              m.Heap pa5 sa5 ∗ logCell ∗ ctx ∗ roCell) tailPost := by
          dsimp only [selfAuthHead, selfRestHdrs]
          ir_sep_apply (spqrByteVecOwn_unpack m.Block (ab 0 + 40#64) ((CryptoGames.HMAC.hmacWith F self.auth.macKey macIn).take 32))
          ir_exists macCap; ir_exists macBuf; ir_pure_left ⟨_, hmac_le, hmac_cap, hmac_ne, hmac_buf⟩
          simp only [BitVec.add_assoc]
          ir_sep_rw [ptsToU64_pair_eq selfPtr (BitVec.ofNat 64 rkCap) rkBuf]
          ir_sep_rw [pair64_at selfPtr 16#64 (BitVec.ofNat 64 self.auth.rootKey.length) (BitVec.ofNat 64 mkCap)]
          ir_sep_rw [append_ptsTo16 selfPtr
            (leBytes64 (BitVec.ofNat 64 rkCap) ++ leBytes64 rkBuf)
            (leBytes64 (BitVec.ofNat 64 self.auth.rootKey.length) ++ leBytes64 (BitVec.ofNat 64 mkCap))
            (by simp) (by simp)]
          ir_sep_rw [pair64_at (ab 0) 40#64 (BitVec.ofNat 64 macCap) macBuf]
          ir_alloca_split outPtr [32, 8, 8, 8, 8, 8, 8, 16, 8]
          ir_enter; repeat ir_step_mem
          ir_alloca_reclaim selfPtr [32, 8, 8, 8, 8, 8, 8, 8, 8, 16, 8, 8]
          ir_alloca_reclaim (ab 0) [8, 8, 8, 8, 8, 16, 8, 8, 8, 8, 80, 8, 8, 8, 8, 16]
          have hpair128 : ∀ a b : BitVec 64,
              leBytes128 (word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0) = leBytes64 a ++ leBytes64 b := fun a b => by
            rw [← AtomSep.Pure.leBytes128_append b a, AtomSep.word128OfBytesLE_leBytes128, AtomSep.Pure.leBytes128_append]
          have htake16 : ∀ a b c d : BitVec 64,
              List.take 16 (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) = leBytes64 a ++ leBytes64 b := fun a b c d =>
            List.take_left' (by simp)
          have hdrop16 : ∀ a b c d : BitVec 64,
              List.drop 16 (leBytes64 a ++ leBytes64 b ++ (leBytes64 c ++ leBytes64 d)) = leBytes64 c ++ leBytes64 d := fun a b c d =>
            List.drop_left' (by simp)
          simp only [htake16, hdrop16, hpair128,
            show BitVec.zeroExtend 64 (0x80#32 : BitVec 32) = BitVec.ofNat 64 128 from rfl]
          have hout_pack :
              (ptsTo outPtr .full (leBytes64 (BitVec.ofNat 64 rkCap) ++ leBytes64 rkBuf) ∗
                ptsTo (outPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 self.auth.rootKey.length) ++ leBytes64 (BitVec.ofNat 64 mkCap)) ∗
                ptsToU64 (outPtr + 32#64) .full mkBuf ∗ ptsToU64 (outPtr + 40#64) .full (BitVec.ofNat 64 self.auth.macKey.length) ∗
                ptsToU64 (outPtr + 48#64) .full self.epoch ∗
                ptsToU64 (outPtr + 56#64) .full (BitVec.ofNat 64 128) ∗ ptsToU64 (outPtr + 64#64) .full ct2Buf ∗
                ptsToU64 (outPtr + 72#64) .full (BitVec.ofNat 64 128) ∗
                ptsTo (outPtr + 80#64) .full (leBytes64 (BitVec.ofNat 64 macCap) ++ leBytes64 macBuf) ∗
                ptsToU64 (outPtr + 96#64) .full (BitVec.ofNat 64 ((CryptoGames.HMAC.hmacWith F self.auth.macKey macIn).take 32).length) ∗
                ptsTo rkBuf .full self.auth.rootKey ∗ ByteVecTail m.Block rkCap rkBuf self.auth.rootKey.length ∗
                ptsTo mkBuf .full self.auth.macKey ∗ ByteVecTail m.Block mkCap mkBuf self.auth.macKey.length ∗
                ptsTo ct2Buf .full ct2 ∗ m.Block ct2Buf 128 ∗
                ptsTo macBuf .full ((CryptoGames.HMAC.hmacWith F self.auth.macKey macIn).take 32) ∗
                ByteVecTail m.Block macCap macBuf ((CryptoGames.HMAC.hmacWith F self.auth.macKey macIn).take 32).length) ⊢
                SendCt2OutOwn m.Block outPtr .full res := by
            rw [hres_eq]; dsimp only [SendCt2OutOwn, UnchunkedCt2SentOwn, AuthenticatorOwn, macIn, ct2]
            rw [← ptsToU64_pair_eq outPtr, ← ptsToU64_pair_eq (outPtr + 16#64), ← ptsToU64_pair_eq (outPtr + 80#64)]
            simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
            have hrk_p := spqrByteVecOwn_pack m.Block outPtr rkBuf rkCap self.auth.rootKey (by omega) hrk_le hrk_cap hrk_ne hrk_buf
            have hmk_p := spqrByteVecOwn_pack m.Block (outPtr + 24#64) mkBuf mkCap self.auth.macKey (add_ofNat_bound (n1 := 24) (n2 := 24) (by omega)) hmk_le hmk_cap hmk_ne hmk_buf
            have hct2_p : (ptsToU64 (outPtr + 56#64) .full (BitVec.ofNat 64 128) ∗ ptsToU64 (outPtr + 64#64) .full ct2Buf ∗
                ptsToU64 (outPtr + 72#64) .full (BitVec.ofNat 64 128) ∗ ptsTo ct2Buf .full ct2 ∗ m.Block ct2Buf 128) ⊢
                SpqrByteVecOwn m.Block (outPtr + 56#64) .full ct2 := by
              have h := spqrByteVecOwn_pack m.Block (outPtr + 56#64) ct2Buf 128 ct2
                (add_ofNat_bound (n1 := 56) (n2 := 24) (by omega)) (by omega) (by decide) hct2_ne hct2_bnd
              dsimp only [ByteVecTail] at h
              simp only [hct2_len, Nat.sub_self, show (128 : Nat) ≠ 0 by decide, ↓reduceIte, AtomSep.ptsToUninit_zero, emp_sepConj,
                BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h
              exact h
            have hmac_p := spqrByteVecOwn_pack m.Block (outPtr + 80#64) macBuf macCap
              ((CryptoGames.HMAC.hmacWith F self.auth.macKey macIn).take 32)
              (add_ofNat_bound (n1 := 80) (n2 := 24) (by omega)) hmac_le hmac_cap hmac_ne hmac_buf
            simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hmk_p hmac_p
            sep_rw [hrk_p, hmk_p, hct2_p, hmac_p]; sep_cancel <;> omega
          ir_sep_rw [← append_ptsTo16 outPtr
            (leBytes64 (BitVec.ofNat 64 rkCap) ++ leBytes64 rkBuf)
            (leBytes64 (BitVec.ofNat 64 self.auth.rootKey.length) ++ leBytes64 (BitVec.ofNat 64 mkCap))
            (by simp) (by simp)]
          ir_sep_apply hout_pack
          ir_steps; ir_branch hct1'0
          · exfalso; have hc0 := cap_eq_zero_of_bv hcap'_63 (by simpa using hct1'0); omega
          · have hrecl_ct1 : (ptsTo ct1Buf' .full (self.ct1 ++ ct2) ∗
                ptsToUninit (ct1Buf' + BitVec.ofNat 64 (self.ct1.length + 128)) (ct1Cap' - (self.ct1.length + 128)) ∗
                m.Block ct1Buf' ct1Cap') ⊢ |==> (ptsToUninit ct1Buf' ct1Cap' ∗ m.Block ct1Buf' ct1Cap') := by
              have hl : (self.ct1 ++ ct2).length = self.ct1.length + 128 := by simp [hct2_len]
              rw [← hl]; exact reclaim_byteVec_buf m (by omega) hcap'_63
            ir_sep_apply hrecl_ct1
            ir_enter; ir_call (freeBlockNoRefundSpec m.Heap m.Block ct1Buf' ct1Cap' pa5 sa5 deps.deallocSN)
            · ir_steps; exact VDec.IR.IRReaches.conseq (by sep_perm) (hB34 pa5 sa5 hpa5_ge hsa5_ge)
            · exact ⟨ct1Buf', ct1Cap', pa5, sa5, rfl⟩
        ir_branch hmi0
        · have hc0 := cap_eq_zero_of_bv hmi_cap (by simpa using hmi0)
          subst hc0; ir_sep_apply (byteVecTail_zero (block := m.Block) hmi_le)
          exact VDec.IR.IRReaches.conseq (by dsimp only [selfAuthHead, roCell]; simp only [emp_sepConj, show BitVec.ofNat 64 self.ct1.length + (128 : BitVec 64) = BitVec.ofNat 64 (self.ct1.length + 128) from (BitVec.ofNat_add _ _).symm]; sep_cancel) hB32
        · have hcnz : miCap ≠ 0 := by rintro rfl; simp at hmi0
          ir_sep_apply (byteVecTail_reclaim m hcnz hmi_le hmi_cap)
          ir_enter; ir_call (freeBlockNoRefundSpec m.Heap m.Block miBuf miCap pa5 sa5 deps.deallocSN)
          · ir_steps; exact VDec.IR.IRReaches.conseq (by dsimp only [selfAuthHead, roCell]; simp only [show BitVec.ofNat 64 self.ct1.length + (128 : BitVec 64) = BitVec.ofNat 64 (self.ct1.length + 128) from (BitVec.ofNat_add _ _).symm]; sep_cancel) hB32
          · exact ⟨miBuf, miCap, pa5, sa5, rfl⟩
      · exact ⟨ab 0 + 40#64, mkBuf, miBuf, self.auth.macKey, macIn, pa4, sa4, rfl⟩
      · have hmacIn_lt32 : macIn.length < 2 ^ 32 := by
          dsimp only [macIn]; simp only [List.append_assoc]; exact hmacData_lt
        have hpa4_ge : deps.hmacPhysNeed ≤ pa4 := by
          have : macIn.length = self.ct1.length + 171 := by dsimp only [macIn]; simp [hctLabel_len, hbe8_len, hct2_len]; omega
          dsimp only [pa4]; rw [this]; omega
        have hsa4_ge : deps.hmacSlotsNeed ≤ sa4 := by
          have := optAllocSlotsCost_le_32 macIn.length; dsimp only [sa4]; omega
        have hab40_tn : (ab 0 + 40#64).toNat = (ab 0).toNat + 40 := by
          have h40 : (40#64 : BitVec 64).toNat = 40 := rfl
          rw [BitVec.toNat_add, h40, Nat.mod_eq_of_lt (by omega)]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmacKey_lt, hmacIn_lt32,
          by omega, by omega,
          by rw [hab40_tn]; omega, add_ofNat_bound (ptr := ab 0) (n1 := 40) (n2 := 24) (by omega),
          hpa4_ge, hsa4_ge⟩
    · exact ⟨ab 0 + 168#64, ab 0 + 40#64, pl.atomAddr ctLabelAtom.id, ab 0 + 192#64, ct1Buf',
        Authenticator.ctLabel, toBEBytes 8 self.epoch, self.ct1 ++ ct2, pa3, sa3, by rw [sliceConcat3CallSpecFlat_eq]⟩
    · have hmax_tot : Authenticator.ctLabel.length + (toBEBytes 8 self.epoch).length + (self.ct1 ++ ct2).length ≤ MAX_MALLOC_REQ := by
        unfold MAX_MALLOC_REQ; omega
      have hsa3_opt : optAllocSlotsCost (Authenticator.ctLabel.length + (toBEBytes 8 self.epoch).length + (self.ct1 ++ ct2).length) ≤ sa3 := by
        have := optAllocSlotsCost_le_32 (Authenticator.ctLabel.length + (toBEBytes 8 self.epoch).length + (self.ct1 ++ ct2).length); omega
      exact ⟨rfl, rfl, rfl,
        add_ofNat_bound (ptr := ab 0) (n1 := 168) (n2 := 24) (by omega),
        add_ofNat_bound (ptr := ab 0) (n1 := 40) (n2 := 48) (by omega),
        by omega,
        add_ofNat_bound (ptr := ab 0) (n1 := 192) (n2 := (toBEBytes 8 self.epoch).length) (by rw [hbe8_len]; omega),
        by simp [List.length_append, hct2_len]; omega,
        hmax_tot, by rw [htot_eq]; omega, hsa3_opt⟩
  -- B29: reserve ct1 if cap - len < 128, then B30
  have hB29 : ∀ (ct2Buf : BitVec 64) (pa2 sa2 : Nat),
      ct2Buf ≠ 0#64 → ct2Buf.toNat + 128 ≤ 2 ^ 64 →
      pa - sendCt2PhysNeed deps self.ct1.length + maxAllocPhysBound (2 * (self.ct1.length + 128)) +
        optAllocPhysCost (self.ct1.length + 171) + deps.hmacPhysNeed ≤ pa2 →
      sa - sendCt2SlotsNeed deps + 68 + deps.hmacSlotsNeed ≤ sa2 →
      IRReaches spqrUcSendCt2IR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 216 ∗ emp) 29
        [.i64 ct2Buf, .i64 mkBuf, .i64 (BitVec.ofNat 64 self.auth.macKey.length), .i64 selfPtr, .i64 outPtr,
         .i64 (BitVec.ofNat 64 esCap), .i64 (BitVec.ofNat 64 ekCap), .i64 esBuf, .i64 ekBuf]
        (ptsToUninit outPtr 104 ∗ selfAuthHead ∗ selfRestHdrs ∗ esBody ∗ ekBody ∗
          ptsTo ct1Buf .full self.ct1 ∗ ByteVecTail m.Block ct1Cap ct1Buf self.ct1.length ∗
          ptsTo ct2Buf .full ct2 ∗ m.Block ct2Buf 128 ∗
          ptsToU64 (ab 0) .full self.epoch ∗
          ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 ct1Cap) ∗
          ptsToU64 (ab 0 + 16#64) .full ct1Buf ∗
          ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 self.ct1.length) ∗
          ptsToUninit (ab 0 + 32#64) 184 ∗
          m.Heap pa2 sa2 ∗ logCell ∗ ctx ∗ roCell) tailPost := by
    intro ct2Buf pa2 sa2 hct2_ne hct2_bnd hpa2 hsa2
    ir_enter; ir_steps; ir_branch hres_ls
    · -- B41: ct1Cap - ct1Len <= 127 -> call do_reserve_and_handle
      have hcap_lt : ct1Cap - self.ct1.length ≤ 127 := by
        have hc : (BitVec.ofNat 64 ct1Cap).toNat = ct1Cap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hl : (BitVec.ofNat 64 self.ct1.length).toNat = self.ct1.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hs : (BitVec.ofNat 64 ct1Cap - BitVec.ofNat 64 self.ct1.length).toNat = ct1Cap - self.ct1.length := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hc, hl]; omega), hc, hl]
        have hle := (ir_ls_u64_iff _ 127#64).mp hres_ls
        rw [hs] at hle; exact hle
      set newCap := rawVecGrowCapGen 1 ct1Cap (self.ct1.length + 128)
      have hnew_ge : self.ct1.length + 128 ≤ newCap := rawVecGrowCapGen_ge_req 1 ct1Cap _
      have hnew_le : newCap ≤ 2 * (self.ct1.length + 128) :=
        rawVecGrowCapGen_le_of_bounds (by omega) (by omega) (by change 8 ≤ 2 * (self.ct1.length + 128); omega)
      have hnew_max : 1 * newCap ≤ MAX_MALLOC_REQ := by unfold MAX_MALLOC_REQ; omega
      have hlen_tn : (BitVec.ofNat 64 self.ct1.length).toNat = self.ct1.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hreq_eq : (BitVec.ofNat 64 self.ct1.length).toNat + (BitVec.zeroExtend 64 (128#32 : BitVec 32)).toNat =
          self.ct1.length + 128 := by rw [hlen_tn]; rfl
      have h16_8 : ab 0 + 16#64 = (ab 0 + 8#64) + 8#64 := by simp [BitVec.add_assoc]
      have h16_8' : ab 0 + (16 : BitVec 64) = (ab 0 + 8#64) + 8#64 := h16_8
      by_cases hcap0 : ct1Cap = 0
      · subst hcap0
        have hct1_nil : self.ct1 = [] := List.eq_nil_of_length_eq_zero (by omega)
        ir_sep_apply (byteVecTail_zero (block := m.Block) hct1_le)
        ir_enter; rw [h16_8']
        ir_call (doReserveFreshSpecFlat m.Heap m.Block (ab 0 + 8#64) ct1Buf pa2 sa2 deps.allocSN)
        · ir_exists newPtr; ir_pure_left ⟨hnew_ne, _, _, hnew_bnd⟩
          rw [← h16_8]; ir_steps
          simp only [hreq_eq, Nat.one_mul] at hnew_bnd ⊢
          have hp_cost := mallocPhysCost_le_maxAllocPhysBound hnew_le
          have hs_cost := mallocSlotsCost_le_32 newCap
          have hnil_pts : emp ⊢ ptsTo newPtr .full self.ct1 := by rw [hct1_nil, AtomSep.ptsTo_nil]; exact Entails.rfl
          have hnc_eq : rawVecGrowCapGen 1 0 (self.ct1.length + 128) = newCap := rfl
          rw [hnc_eq]
          have hnp_u : ptsToUninit newPtr newCap = ptsToUninit (newPtr + BitVec.ofNat 64 self.ct1.length) (newCap - self.ct1.length) := by
            simp [hct1_nil]
          ir_sep_rw [hnp_u]
          exact VDec.IR.IRReaches.conseq
            (Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (Entails.trans (sepConj_mono_left _ hnil_pts) (by sep_perm)))
            (hB30 newCap newPtr ct2Buf (pa2 - mallocPhysCost newCap) (sa2 - mallocSlotsCost newCap)
              hnew_ge (by omega) hnew_ne hnew_bnd hct2_ne hct2_bnd (by omega) (by omega))
        · exact Or.inl ⟨ab 0 + 8#64, ct1Buf, pa2, sa2, by rw [doReserveFreshSpecFlat_eq]⟩
        · have hp_cost := mallocPhysCost_le_maxAllocPhysBound hnew_le
          have hs_cost := mallocSlotsCost_le_32 newCap
          exact ⟨rfl, add_ofNat_bound (ptr := ab 0) (n1 := 8) (n2 := 16) (by omega), rfl, rfl, le_rfl, by decide, le_rfl,
            by rw [hreq_eq]; exact hnew_max,
            by rw [hreq_eq, Nat.one_mul]; change mallocPhysCost newCap ≤ pa2; omega,
            by rw [hreq_eq, Nat.one_mul]; change mallocSlotsCost newCap ≤ sa2; omega⟩
      · dsimp only [ByteVecTail]; simp only [hcap0, ↓reduceIte]
        ir_enter; rw [h16_8]
        ir_call (doReserveGrowSpecFlat m.Heap m.Block (ab 0 + 8#64) ct1Buf ct1Cap self.ct1 pa2 sa2 deps.reallocSN)
        · ir_exists newPtr; ir_pure_left ⟨hnew_ne, _, _, hnew_bnd⟩
          rw [← h16_8]; ir_steps
          simp only [hreq_eq, Nat.one_mul] at hnew_bnd ⊢
          have hp_cost := reallocPhysCost_le_maxAllocPhysBound hnew_le
          have hs_cost := reallocSlotsCost_le_36 newCap
          exact VDec.IR.IRReaches.conseq (by sep_perm)
            (hB30 newCap newPtr ct2Buf
              (pa2 - reallocPhysCost newCap + VerifiedLibraries.Mallocng.Pure.freePhysRefund ct1Cap)
              (sa2 - reallocSlotsCost newCap)
              hnew_ge (by omega) hnew_ne hnew_bnd hct2_ne hct2_bnd (by omega) (by omega))
        · exact Or.inr ⟨ab 0 + 8#64, ct1Buf, ct1Cap, self.ct1, pa2, sa2, by rw [doReserveGrowSpecFlat_eq]⟩
        · have hp_cost := reallocPhysCost_le_maxAllocPhysBound hnew_le
          have hs_cost := reallocSlotsCost_le_36 newCap
          exact ⟨rfl, add_ofNat_bound (ptr := ab 0) (n1 := 8) (n2 := 16) (by omega), rfl, rfl, le_rfl, by decide, le_rfl, by omega, hct1_ne, by omega,
            by rw [hreq_eq]; exact hnew_max,
            by rw [hreq_eq, Nat.one_mul]; change reallocPhysCost newCap ≤ pa2; omega,
            by rw [hreq_eq, Nat.one_mul]; change reallocSlotsCost newCap ≤ sa2; omega⟩
    · -- Already enough capacity -> B30 directly
      have hcap_ge : self.ct1.length + 128 ≤ ct1Cap := by
        have hc : (BitVec.ofNat 64 ct1Cap).toNat = ct1Cap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hl : (BitVec.ofNat 64 self.ct1.length).toNat = self.ct1.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hs : (BitVec.ofNat 64 ct1Cap - BitVec.ofNat 64 self.ct1.length).toNat = ct1Cap - self.ct1.length := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hc, hl]; omega), hc, hl]
        by_contra hlt
        have htr := (ir_ls_u64_iff _ 127#64).mpr (by rw [hs]; change ct1Cap - self.ct1.length ≤ 127; omega)
        rw [htr] at hres_ls; cases hres_ls
      have hcap_ne0 : ct1Cap ≠ 0 := by omega
      dsimp only [ByteVecTail]; simp only [hcap_ne0, ↓reduceIte]
      exact VDec.IR.IRReaches.conseq (by sep_perm)
        (hB30 ct1Cap ct1Buf ct2Buf pa2 sa2 hcap_ge hct1_cap hct1_ne hct1_buf hct2_ne hct2_bnd (by omega) (by omega))
  -- B24: check ekLen == 1152, ekBuf != 0, encaps2, alloc(128), copy ct2, optional drop flipBuf -> B29
  have hB24 : ∀ (esPtr wasFlip x27Val : BitVec 64) (pa1 sa1 : Nat) (extraEs : SepProp),
      esPtr.toNat + 2080 ≤ 2 ^ 64 →
      (wasFlip = 0#64 → extraEs = emp ∧ esPtr = esBuf ∧ self.es = esVec.toList) →
      (wasFlip = 1#64 → esPtr ≠ 0#64 ∧ extraEs = (esBody ∗ m.Block esPtr 2080)) →
      (wasFlip = 0#64 ∨ wasFlip = 1#64) →
      pa - sendCt2PhysNeed deps self.ct1.length + mallocPhysCost 128 +
        maxAllocPhysBound (2 * (self.ct1.length + 128)) +
        optAllocPhysCost (self.ct1.length + 171) + deps.hmacPhysNeed ≤ pa1 →
      sa - sendCt2SlotsNeed deps + 100 + deps.hmacSlotsNeed ≤ sa1 →
      IRReaches spqrUcSendCt2IR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 216 ∗ emp) 24
        [.i64 (BitVec.ofNat 64 self.ek.length), .i64 ekBuf, .i64 esPtr, .i64 wasFlip,
         .i64 x27Val, .i64 mkBuf, .i64 (BitVec.ofNat 64 self.auth.macKey.length),
         .i64 selfPtr, .i64 outPtr,
         .i64 (BitVec.ofNat 64 esCap), .i64 (BitVec.ofNat 64 ekCap), .i64 esBuf]
        (ptsToUninit outPtr 104 ∗ selfAuthHead ∗ selfRestHdrs ∗ ekBody ∗
          ptsTo esPtr .full esVec.toList ∗ extraEs ∗
          (if wasFlip = 0#64 then ByteVecTail m.Block esCap esBuf self.es.length else emp) ∗
          ptsTo ct1Buf .full self.ct1 ∗ ByteVecTail m.Block ct1Cap ct1Buf self.ct1.length ∗
          ptsToU64 (ab 0) .full self.epoch ∗
          ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 ct1Cap) ∗
          ptsToU64 (ab 0 + 16#64) .full ct1Buf ∗
          ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 self.ct1.length) ∗
          ptsToUninit (ab 0 + 32#64) 8 ∗
          ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 self.es.length) ∗
          ptsToUninit (ab 0 + 48#64) 168 ∗
          m.Heap pa1 sa1 ∗ logCell ∗ ctx ∗ roCell) tailPost := by
    intro esPtr wasFlip x27Val pa1 sa1 extraEs hesPtr_bnd hfl0 hfl1 hfl_or hpa1 hsa1
    ir_enter; ir_branch hek_ne1152
    · exfalso; rw [hek_len] at hek_ne1152; simp at hek_ne1152
    · ir_enter; ir_branch hek_z
      · exfalso; exact hek_ne (by simpa using hek_z)
      · ir_alloca_split (ab 0 + 48#64) [120, 48]
        ir_alloca_reclaim (ab 0 + 40#64) [8, 120]
        dsimp only [ekBody]; conv in ptsTo ekBuf .full self.ek => rw [← hekVec_eq]
        ir_enter
        ir_call (abiCallSpecSret 2 0 (mlKemEncaps2CallSpec K deps.encaps2SN esPtr ekBuf (ab 0 + 40#64) .full .full esVec ekVec))
        · ir_call rustNoAllocShimSpec
          · ir_steps
            ir_call (rdlAllocSpecFlat m.Heap m.Block pa1 sa1 deps.allocSN) with ct2Buf
            · ir_pure_left ⟨hct2_ne, _, _, hct2_bnd⟩
              have hreq128 : (BitVec.zeroExtend 64 (0x80#32 : BitVec 32)).toNat = 128 := rfl
              rw [hreq128] at hct2_bnd ⊢
              ir_steps; ir_branch hct2_z
              · exfalso; exact hct2_ne (by simpa using hct2_z)
              · rw [ptsTo_128_split_4x32 (ab 0 + 40#64) hct2_len]
                ir_alloca_split ct2Buf [32, 32, 32, 32]
                simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
                ir_enter; repeat ir_step_mem
                ir_sep_rw [(ptsTo_128_split_4x32 ct2Buf hct2_len).symm]
                ir_alloca_reclaim (ab 0 + 32#64) [8, 32, 32, 32, 32, 48]
                rw [hekVec_eq]
                have hpa2 : pa - sendCt2PhysNeed deps self.ct1.length + maxAllocPhysBound (2 * (self.ct1.length + 128)) +
                    optAllocPhysCost (self.ct1.length + 171) + deps.hmacPhysNeed ≤ pa1 - mallocPhysCost 128 := by omega
                have hsa2 : sa - sendCt2SlotsNeed deps + 68 + deps.hmacSlotsNeed ≤ sa1 - mallocSlotsCost 128 := by
                  have := mallocSlotsCost_le_32 128; omega
                ir_steps; ir_branch hfl_z
                · rcases hfl_or with rfl | rfl
                  · rcases hfl0 rfl with ⟨rfl, rfl, hes_eq⟩
                    rw [← hes_eq]; simp only [show (0#64 : BitVec 64) = (0 : BitVec 64) from rfl, ↓reduceIte, emp_sepConj]
                    exact VDec.IR.IRReaches.conseq (by dsimp only [esBody, ekBody]; sep_perm)
                      (hB29 ct2Buf (pa1 - mallocPhysCost 128) (sa1 - mallocSlotsCost 128) hct2_ne hct2_bnd hpa2 hsa2)
                  · exfalso; simp at hfl_z
                · rcases hfl_or with rfl | rfl
                  · exfalso; simp at hfl_z
                  · rcases hfl1 rfl with ⟨hesPtr_ne, rfl⟩
                    simp only [show (1#64 : BitVec 64) ≠ (0 : BitVec 64) by decide, ↓reduceIte]
                    have hes_recl : ptsTo esPtr .full esVec.toList ⊢ |==> ptsToUninit esPtr 2080 := by
                      simpa only [List.Vector.toList_length] using AtomSep.ptsTo_uninit_of_full esPtr esVec.toList
                    ir_sep_apply hes_recl
                    ir_enter
                    ir_call (freeBlockNoRefundSpec m.Heap m.Block esPtr 2080 (pa1 - mallocPhysCost 128) (sa1 - mallocSlotsCost 128) deps.deallocSN)
                    · ir_steps
                      exact VDec.IR.IRReaches.conseq (by dsimp only [ekBody]; sep_perm)
                        (hB29 ct2Buf (pa1 - mallocPhysCost 128) (sa1 - mallocSlotsCost 128) hct2_ne hct2_bnd hpa2 hsa2)
                    · exact ⟨esPtr, 2080, pa1 - mallocPhysCost 128, sa1 - mallocSlotsCost 128, rfl⟩
            · exact ⟨pa1, sa1, by rw [rdlAllocSpecFlat_eq]⟩
            · have hs128 := mallocSlotsCost_le_32 128
              have hr128 : (BitVec.zeroExtend 64 (0x80#32 : BitVec 32)).toNat = 128 := rfl
              exact ⟨by decide, by decide, by decide, by decide,
                by rw [hr128]; omega, by rw [hr128]; omega⟩
          · exact rfl
        · exact ⟨esPtr, ekBuf, ab 0 + 40#64, esVec, ekVec, rfl⟩
        · exact ⟨rfl, rfl, rfl, hesPtr_bnd, by omega, add_ofNat_bound (ptr := ab 0) (n1 := 40) (n2 := 128) (by omega)⟩
  -- Shared B17 (needsFlip = false -> B24 with wasFlip=0) and B15 (log check -> B17)
  have hB17 : issue1275NeedsFlip ((self.es.drop 1536).take 512) = false →
      IRReaches spqrUcSendCt2IR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 216 ∗ emp) 17
        [.i64 esBuf, .i64 (BitVec.ofNat 64 self.ek.length), .i64 ekBuf, .i64 mkBuf,
         .i64 (BitVec.ofNat 64 self.auth.macKey.length), .i64 selfPtr, .i64 outPtr,
         .i64 (BitVec.ofNat 64 esCap), .i64 (BitVec.ofNat 64 ekCap)]
        (ptsToUninit outPtr 104 ∗ selfAuthHead ∗ selfRestHdrs ∗ esBody ∗ ekBody ∗
          ptsTo ct1Buf .full self.ct1 ∗ ByteVecTail m.Block ct1Cap ct1Buf self.ct1.length ∗
          ptsToU64 (ab 0) .full self.epoch ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 ct1Cap) ∗
          ptsToU64 (ab 0 + 16#64) .full ct1Buf ∗ ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 self.ct1.length) ∗
          ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 self.es.length) ∗
          ptsToUninit (ab 0 + 48#64) 168 ∗ m.Heap pa sa ∗ logCell ∗ ctx ∗ roCell) tailPost := by
    intro hnf
    have hes_eq : self.es = esVec.toList := by rw [hesVec_eq, hnf]; rfl
    ir_enter
    dsimp only [esBody]; conv in ptsTo esBuf .full self.es => rw [hes_eq]
    exact VDec.IR.IRReaches.conseq (by simp only [↓reduceIte]; sep_perm)
      (hB24 esBuf 0#64 0xffffffffffffffff#64 pa sa emp (by omega) (fun _ => ⟨rfl, rfl, hes_eq⟩)
        (fun h => absurd h (by decide)) (Or.inl rfl)
        (by dsimp only [sendCt2PhysNeed] at hpa_need ⊢; omega)
        (by dsimp only [sendCt2SlotsNeed] at hsa_need ⊢; omega))
  have hB15 : issue1275NeedsFlip ((self.es.drop 1536).take 512) = false →
      IRReaches spqrUcSendCt2IR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 216 ∗ emp) 15
        [.i64 esBuf, .i64 (BitVec.ofNat 64 self.ek.length), .i64 ekBuf, .i64 mkBuf,
         .i64 (BitVec.ofNat 64 self.auth.macKey.length), .i64 selfPtr, .i64 outPtr,
         .i64 (BitVec.ofNat 64 esCap), .i64 (BitVec.ofNat 64 ekCap)]
        (ptsToUninit outPtr 104 ∗ selfAuthHead ∗ selfRestHdrs ∗ esBody ∗ ekBody ∗
          ptsTo ct1Buf .full self.ct1 ∗ ByteVecTail m.Block ct1Cap ct1Buf self.ct1.length ∗
          ptsToU64 (ab 0) .full self.epoch ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 ct1Cap) ∗
          ptsToU64 (ab 0 + 16#64) .full ct1Buf ∗ ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 self.ct1.length) ∗
          ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 self.es.length) ∗
          ptsToUninit (ab 0 + 48#64) 168 ∗ m.Heap pa sa ∗ logCell ∗ ctx ∗ roCell) tailPost := by
    intro hnf
    dsimp only [logCell]
    have hlog9 : pl.symAddr extMaxLogLevelFilterSym = callees.symAddr 9 := rfl
    rw [hlog9]; ir_enter; ir_steps; ir_branch hlog_ls
    · rw [← hlog9]; exact VDec.IR.IRReaches.conseq (by dsimp only [logCell]; sep_perm) (hB17 hnf)
    · exfalso; have := (ir_ls_u64_iff logVal 1#64).mpr hlog_le; rw [this] at hlog_ls; cases hlog_ls
  -- Shared B18 (needsFlip = true -> B20 alloc 2080 -> B21 memcpy -> B22 SIMD rev16 loop -> B23 -> B24)
  have hB18 : issue1275NeedsFlip ((self.es.drop 1536).take 512) = true →
      IRReaches spqrUcSendCt2IR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 216 ∗ emp) 18
        [.i64 esBuf, .i64 (BitVec.ofNat 64 self.ek.length), .i64 ekBuf, .i64 mkBuf,
         .i64 (BitVec.ofNat 64 self.auth.macKey.length), .i64 selfPtr, .i64 outPtr,
         .i64 (BitVec.ofNat 64 esCap), .i64 (BitVec.ofNat 64 ekCap)]
        (ptsToUninit outPtr 104 ∗ selfAuthHead ∗ selfRestHdrs ∗ esBody ∗ ekBody ∗
          ptsTo ct1Buf .full self.ct1 ∗ ByteVecTail m.Block ct1Cap ct1Buf self.ct1.length ∗
          ptsToU64 (ab 0) .full self.epoch ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 ct1Cap) ∗
          ptsToU64 (ab 0 + 16#64) .full ct1Buf ∗ ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 self.ct1.length) ∗
          ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 self.es.length) ∗
          ptsToUninit (ab 0 + 48#64) 168 ∗ m.Heap pa sa ∗ logCell ∗ ctx ∗ roCell) tailPost := by
    intro hnf
    dsimp only [logCell]
    have hlog9 : pl.symAddr extMaxLogLevelFilterSym = callees.symAddr 9 := rfl
    rw [hlog9]; ir_enter; ir_steps; ir_branch hlog_cc
    · rw [← hlog9]; ir_enter
      ir_call rustNoAllocShimSpec
      · ir_steps
        ir_call (rdlAllocSpecFlat m.Heap m.Block pa sa deps.allocSN) with flipBuf
        · ir_pure_left ⟨hfl_ne, _, _, hfl_bnd⟩
          have hreq2080 : (BitVec.zeroExtend 64 (0x820#32 : BitVec 32)).toNat = 2080 := rfl
          rw [hreq2080] at hfl_bnd ⊢
          ir_steps; ir_branch hfl_z
          · exfalso; exact hfl_ne (by simpa using hfl_z)
          · dsimp only [esBody]; ir_enter
            ir_call (memcpyUninitSpec .full self.es) with rvMc
            · ir_steps
              -- Split flipBuf[0..2080) into [0..2048) + [2048..2080)
              have hflip_split : ptsTo flipBuf .full self.es =
                  (ptsTo flipBuf .full (self.es.take 2048) ∗ ptsTo (flipBuf + 2048#64) .full (self.es.drop 2048)) := by
                have := ptsTo_append (addr := flipBuf) (dq := .full) (bs1 := self.es.take 2048) (bs2 := self.es.drop 2048) (by simp [hes_len])
                rw [List.take_append_drop] at this
                simpa [hes_len] using this
              ir_sep_rw [hflip_split]
              -- B22 SIMD rev16 loop over 64*(rem+1) bytes starting at flipBuf + off
              have hB22 : ∀ (rem off : Nat) (bs : List (BitVec 8)) (R : SepProp),
                  off + 64 * (rem + 1) = 2048 → bs.length = 64 * (rem + 1) →
                  (IRReaches spqrUcSendCt2IR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 216 ∗ emp) 23
                    [.i64 (BitVec.ofNat 64 self.ek.length), .i64 ekBuf, .i64 flipBuf,
                     .i64 (BitVec.zeroExtend 64 (2080#32 : BitVec 32)), .i64 mkBuf,
                     .i64 (BitVec.ofNat 64 self.auth.macKey.length), .i64 selfPtr, .i64 outPtr,
                     .i64 (BitVec.ofNat 64 esCap), .i64 (BitVec.ofNat 64 ekCap), .i64 esBuf]
                    (ptsTo (flipBuf + BitVec.ofNat 64 off) .full (swapAdjacentPairs bs) ∗ R) tailPost) →
                  IRReaches spqrUcSendCt2IR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 216 ∗ emp) 22
                    [.i64 flipBuf, .i64 (BitVec.ofNat 64 off), .i64 (BitVec.ofNat 64 self.ek.length), .i64 ekBuf,
                     .i64 (BitVec.zeroExtend 64 (2080#32 : BitVec 32)), .i64 mkBuf,
                     .i64 (BitVec.ofNat 64 self.auth.macKey.length), .i64 selfPtr, .i64 outPtr,
                     .i64 (BitVec.ofNat 64 esCap), .i64 (BitVec.ofNat 64 ekCap), .i64 esBuf]
                    (ptsTo (flipBuf + BitVec.ofNat 64 off) .full bs ∗ R) tailPost := by
                intro rem; induction rem with
                | zero =>
                  intro off bs R hoff hlen hk
                  have h64 : bs.length = 64 := by omega
                  rw [ptsTo_64_split (flipBuf + BitVec.ofNat 64 off) h64]
                  ir_enter; repeat ir_step_mem
                  conv => arg 5; simp +zetaDelta only [evalSimdTwoRegMisc_rev16, AtomSep.Pure.word128OfBytesLE_leBytes128]
                  ir_sep_rw [join_swap64 (flipBuf + BitVec.ofNat 64 off) h64]
                  ir_steps; ir_branch hne
                  · exfalso; rw [show BitVec.ofNat 64 off + 64#64 = 0x800#64 by rw [← BitVec.ofNat_add, hoff]] at hne; simp at hne
                  · exact VDec.IR.IRReaches.conseq (by sep_perm) hk
                | succ k ih =>
                  intro off bs R hoff hlen hk
                  have hhd_len : (bs.take 64).length = 64 := by simp; omega
                  have htl_len : (bs.drop 64).length = 64 * (k + 1) := by simp; omega
                  have hsp : ptsTo (flipBuf + BitVec.ofNat 64 off) .full bs =
                      (ptsTo (flipBuf + BitVec.ofNat 64 off) .full (bs.take 64) ∗
                       ptsTo (flipBuf + BitVec.ofNat 64 (off + 64)) .full (bs.drop 64)) := by
                    have h := ptsTo_append (addr := flipBuf + BitVec.ofNat 64 off) (dq := .full)
                      (bs1 := bs.take 64) (bs2 := bs.drop 64) (by simp [hhd_len, htl_len]; omega)
                    rw [List.take_append_drop, hhd_len, BitVec.add_assoc, ← BitVec.ofNat_add] at h; exact h
                  rw [hsp, ptsTo_64_split (flipBuf + BitVec.ofNat 64 off) hhd_len]
                  ir_enter; repeat ir_step_mem
                  conv => arg 5; simp +zetaDelta only [evalSimdTwoRegMisc_rev16, AtomSep.Pure.word128OfBytesLE_leBytes128]
                  ir_sep_rw [join_swap64 (flipBuf + BitVec.ofNat 64 off) hhd_len]
                  rw [show BitVec.ofNat 64 off + 64#64 = BitVec.ofNat 64 (off + 64) by rw [BitVec.ofNat_add]]
                  ir_steps; ir_branch hne
                  · refine VDec.IR.IRReaches.conseq (by sep_perm)
                      (ih (off + 64) (bs.drop 64) (ptsTo (flipBuf + BitVec.ofNat 64 off) .full (swapAdjacentPairs (bs.take 64)) ∗ R)
                        (by omega) htl_len ?_)
                    have hjoin_sw : (ptsTo (flipBuf + BitVec.ofNat 64 off) .full (swapAdjacentPairs (bs.take 64)) ∗
                        ptsTo (flipBuf + BitVec.ofNat 64 (off + 64)) .full (swapAdjacentPairs (bs.drop 64))) =
                        ptsTo (flipBuf + BitVec.ofNat 64 off) .full (swapAdjacentPairs bs) := by
                      have h := ptsTo_append (addr := flipBuf + BitVec.ofNat 64 off) (dq := .full)
                        (bs1 := swapAdjacentPairs (bs.take 64)) (bs2 := swapAdjacentPairs (bs.drop 64))
                        (by simp [swapAdjacentPairs_length, hhd_len, htl_len]; omega)
                      rw [← swapAdjacentPairs_append_even (bs.take 64) (bs.drop 64) (by omega),
                          List.take_append_drop, swapAdjacentPairs_length, hhd_len,
                          BitVec.add_assoc, ← BitVec.ofNat_add] at h
                      exact h.symm
                    exact VDec.IR.IRReaches.conseq (by rw [← hjoin_sw]; sep_perm) hk
                  · exfalso
                    have heq : BitVec.ofNat 64 (off + 64) = 0x800#64 := by simpa using hne
                    have ht := congrArg BitVec.toNat heq
                    have hlt : off + 64 < 2 ^ 64 := by omega
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
                    change off + 64 = 2048 at ht; omega
              have hflip0 : flipBuf + 0#64 = flipBuf := BitVec.add_zero flipBuf
              refine VDec.IR.IRReaches.conseq (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, hflip0]; sep_perm)
                (hB22 31 0 (self.es.take 2048) _ (by decide) (by simp [hes_len]) ?_)
              rw [show BitVec.ofNat 64 0 = 0#64 from rfl, hflip0]
              have hflip_rejoin : (ptsTo flipBuf .full (swapAdjacentPairs (self.es.take 2048)) ∗
                  ptsTo (flipBuf + 2048#64) .full (self.es.drop 2048)) = ptsTo flipBuf .full esVec.toList := by
                have h := ptsTo_append (addr := flipBuf) (dq := .full)
                  (bs1 := swapAdjacentPairs (self.es.take 2048)) (bs2 := self.es.drop 2048)
                  (by simp [swapAdjacentPairs_length, hes_len])
                rw [swapAdjacentPairs_length, show (self.es.take 2048).length = 2048 by simp [hes_len]] at h
                rw [hesVec_eq, hnf]; simp only [↓reduceIte]
                unfold flipEndiannessOfEncapsulationStateBytes; simp only [hes_len]
                exact h.symm
              ir_sep_rw [hflip_rejoin]
              ir_enter
              have hs2080 := mallocSlotsCost_le_32 2080
              exact VDec.IR.IRReaches.conseq (by dsimp only [esBody, logCell]; simp only [show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]; sep_perm)
                (hB24 flipBuf 1#64 (BitVec.zeroExtend 64 (2080#32 : BitVec 32)) (pa - mallocPhysCost 2080) (sa - mallocSlotsCost 2080)
                  (esBody ∗ m.Block flipBuf 2080) hfl_bnd (fun h => absurd h (by decide))
                  (fun _ => ⟨hfl_ne, rfl⟩) (Or.inr rfl)
                  (by dsimp only [sendCt2PhysNeed] at hpa_need ⊢; omega)
                  (by dsimp only [sendCt2SlotsNeed] at hsa_need ⊢; omega))
            · exact ⟨self.es, rfl⟩
        · exact ⟨pa, sa, by rw [rdlAllocSpecFlat_eq]⟩
        · have hs2080 := mallocSlotsCost_le_32 2080
          have hr2080 : (BitVec.zeroExtend 64 (0x820#32 : BitVec 32)).toNat = 2080 := rfl
          exact ⟨by decide, by decide, by decide, by decide,
            by rw [hr2080]; dsimp only [sendCt2PhysNeed] at hpa_need; omega,
            by rw [hr2080]; dsimp only [sendCt2SlotsNeed] at hsa_need; omega⟩
      · exact rfl
    · exfalso
      have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
      have h3 : (3#64 : BitVec 64).toNat = 3 := rfl
      have := (ir_cc_u64_iff logVal 3#64).mpr (by omega); rw [this] at hlog_cc; cases hlog_cc
  -- B4 scan loop over `self.es.drop 1536 |>.take 512` (256 u16 words)
  have hB4 : ∀ (n : Nat) (off : Nat) (scanRest : List (BitVec 8)) (R : SepProp),
      1536 + off + 2 * (n + 1) = 2048 → scanRest.length = 2 * (n + 1) →
      (issue1275NeedsFlip scanRest = false →
        IRReaches spqrUcSendCt2IR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 216 ∗ emp) 17
          [.i64 esBuf, .i64 (BitVec.ofNat 64 self.ek.length), .i64 ekBuf, .i64 mkBuf,
           .i64 (BitVec.ofNat 64 self.auth.macKey.length), .i64 selfPtr, .i64 outPtr,
           .i64 (BitVec.ofNat 64 esCap), .i64 (BitVec.ofNat 64 ekCap)]
          (ptsTo (esBuf + BitVec.ofNat 64 (1536 + off)) .full scanRest ∗ R) tailPost) →
      (issue1275NeedsFlip scanRest = false →
        IRReaches spqrUcSendCt2IR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 216 ∗ emp) 15
          [.i64 esBuf, .i64 (BitVec.ofNat 64 self.ek.length), .i64 ekBuf, .i64 mkBuf,
           .i64 (BitVec.ofNat 64 self.auth.macKey.length), .i64 selfPtr, .i64 outPtr,
           .i64 (BitVec.ofNat 64 esCap), .i64 (BitVec.ofNat 64 ekCap)]
          (ptsTo (esBuf + BitVec.ofNat 64 (1536 + off)) .full scanRest ∗ R) tailPost) →
      (issue1275NeedsFlip scanRest = false →
        IRReaches spqrUcSendCt2IR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 216 ∗ emp) 24
          [.i64 (BitVec.ofNat 64 self.ek.length), .i64 ekBuf, .i64 esBuf, .i64 0#64,
           .i64 0xffffffffffffffff#64, .i64 mkBuf, .i64 (BitVec.ofNat 64 self.auth.macKey.length),
           .i64 selfPtr, .i64 outPtr,
           .i64 (BitVec.ofNat 64 esCap), .i64 (BitVec.ofNat 64 ekCap), .i64 esBuf]
          (ptsTo (esBuf + BitVec.ofNat 64 (1536 + off)) .full scanRest ∗ R) tailPost) →
      (issue1275NeedsFlip scanRest = true →
        IRReaches spqrUcSendCt2IR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 216 ∗ emp) 18
          [.i64 esBuf, .i64 (BitVec.ofNat 64 self.ek.length), .i64 ekBuf, .i64 mkBuf,
           .i64 (BitVec.ofNat 64 self.auth.macKey.length), .i64 selfPtr, .i64 outPtr,
           .i64 (BitVec.ofNat 64 esCap), .i64 (BitVec.ofNat 64 ekCap)]
          (ptsTo (esBuf + BitVec.ofNat 64 (1536 + off)) .full scanRest ∗ R) tailPost) →
      IRReaches spqrUcSendCt2IR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 216 ∗ emp) 4
        [.i64 (BitVec.ofNat 64 (2 * (n + 1))), .i64 2#64, .i64 (esBuf + BitVec.ofNat 64 (1536 + off)),
         .i64 0xfffe#64, .i64 esBuf, .i64 0xffff#64, .i64 (BitVec.ofNat 64 self.ek.length), .i64 ekBuf,
         .i64 0xffffffffffffffff#64, .i64 mkBuf, .i64 (BitVec.ofNat 64 self.auth.macKey.length),
         .i64 selfPtr, .i64 outPtr,
         .i64 (BitVec.ofNat 64 esCap), .i64 (BitVec.ofNat 64 ekCap)]
        (ptsTo (esBuf + BitVec.ofNat 64 (1536 + off)) .full scanRest ∗ R) tailPost := by
    -- Shared B5 classifier for one u16 word `(b0, b1)` at `esBuf + (1536 + off)`
    have hB5 : ∀ (n off : Nat) (b0 b1 : BitVec 8) (rest : List (BitVec 8)) (R : SepProp),
        1536 + off + 2 * (n + 1) = 2048 → rest.length = 2 * n →
        (issue1275NeedsFlip (b0 :: b1 :: rest) = false →
          IRReaches spqrUcSendCt2IR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 216 ∗ emp) 15
            [.i64 esBuf, .i64 (BitVec.ofNat 64 self.ek.length), .i64 ekBuf, .i64 mkBuf,
             .i64 (BitVec.ofNat 64 self.auth.macKey.length), .i64 selfPtr, .i64 outPtr,
             .i64 (BitVec.ofNat 64 esCap), .i64 (BitVec.ofNat 64 ekCap)]
            (ptsTo (esBuf + BitVec.ofNat 64 (1536 + off)) .full (b0 :: b1 :: rest) ∗ R) tailPost) →
        (issue1275NeedsFlip (b0 :: b1 :: rest) = false →
          IRReaches spqrUcSendCt2IR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 216 ∗ emp) 24
            [.i64 (BitVec.ofNat 64 self.ek.length), .i64 ekBuf, .i64 esBuf, .i64 0#64,
             .i64 0xffffffffffffffff#64, .i64 mkBuf, .i64 (BitVec.ofNat 64 self.auth.macKey.length),
             .i64 selfPtr, .i64 outPtr,
             .i64 (BitVec.ofNat 64 esCap), .i64 (BitVec.ofNat 64 ekCap), .i64 esBuf]
            (ptsTo (esBuf + BitVec.ofNat 64 (1536 + off)) .full (b0 :: b1 :: rest) ∗ R) tailPost) →
        (issue1275NeedsFlip (b0 :: b1 :: rest) = true →
          IRReaches spqrUcSendCt2IR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 216 ∗ emp) 18
            [.i64 esBuf, .i64 (BitVec.ofNat 64 self.ek.length), .i64 ekBuf, .i64 mkBuf,
             .i64 (BitVec.ofNat 64 self.auth.macKey.length), .i64 selfPtr, .i64 outPtr,
             .i64 (BitVec.ofNat 64 esCap), .i64 (BitVec.ofNat 64 ekCap)]
            (ptsTo (esBuf + BitVec.ofNat 64 (1536 + off)) .full (b0 :: b1 :: rest) ∗ R) tailPost) →
        (issue1275NeedsFlip (b0 :: b1 :: rest) = issue1275NeedsFlip rest →
          IRReaches spqrUcSendCt2IR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 216 ∗ emp) 3
            [.i64 (BitVec.ofNat 64 (2 * (n + 1))), .i64 2#64, .i64 (esBuf + BitVec.ofNat 64 (1536 + off)),
             .i64 esBuf, .i64 2#64, .i64 (BitVec.ofNat 64 self.ek.length), .i64 ekBuf,
             .i64 0xfffe#64, .i64 0xffff#64, .i64 0xffffffffffffffff#64,
             .i64 mkBuf, .i64 (BitVec.ofNat 64 self.auth.macKey.length), .i64 selfPtr, .i64 outPtr,
             .i64 (BitVec.ofNat 64 esCap), .i64 (BitVec.ofNat 64 ekCap)]
            (ptsToU16 (esBuf + BitVec.ofNat 64 (1536 + off)) .full (u16OfPairLE b0 b1) ∗
             ptsTo (esBuf + BitVec.ofNat 64 (1536 + off) + 2#64) .full rest ∗ R) tailPost) →
        IRReaches spqrUcSendCt2IR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 216 ∗ emp) 5
          [.i64 (esBuf + BitVec.ofNat 64 (1536 + off)), .i64 0xfffe#64, .i64 esBuf,
           .i64 (BitVec.ofNat 64 (2 * (n + 1))), .i64 2#64, .i64 0xffff#64,
           .i64 (BitVec.ofNat 64 self.ek.length), .i64 2#64, .i64 ekBuf, .i64 0xffffffffffffffff#64,
           .i64 mkBuf, .i64 (BitVec.ofNat 64 self.auth.macKey.length), .i64 selfPtr, .i64 outPtr,
           .i64 (BitVec.ofNat 64 esCap), .i64 (BitVec.ofNat 64 ekCap)]
          (ptsToU16 (esBuf + BitVec.ofNat 64 (1536 + off)) .full (u16OfPairLE b0 b1) ∗
           ptsTo (esBuf + BitVec.ofNat 64 (1536 + off) + 2#64) .full rest ∗ R) tailPost := by
      intro n off b0 b1 rest R hoff hrest hk15 hk24 hk18 hk3
      have hrejoin : (ptsToU16 (esBuf + BitVec.ofNat 64 (1536 + off)) .full (u16OfPairLE b0 b1) ∗
          ptsTo (esBuf + BitVec.ofNat 64 (1536 + off) + 2#64) .full rest) =
          ptsTo (esBuf + BitVec.ofNat 64 (1536 + off)) .full (b0 :: b1 :: rest) :=
        (ptsTo_cons_cons_eq_u16 _ b0 b1 rest (by omega)).symm
      ir_enter; ir_steps; ir_branch hle511
      · have hw_le511 : (u16OfPairLE b0 b1).toNat ≤ 511 := (ir_le_zext16_iff _ 0x1ff#16).mp hle511
        ir_enter; ir_branch hw_ne0
        · have hw_nz : u16OfPairLE b0 b1 ≠ 0#16 := fun h => by
            rw [h] at hw_ne0; simp at hw_ne0
          ir_enter; simp only [trunc32_zext64_zext32] at *; ir_branch hsub1
          · have hw12 : u16OfPairLE b0 b1 = 1#16 ∨ u16OfPairLE b0 b1 = 2#16 := (ir_cc_sub1_2_iff _ hw_nz).mp hsub1
            have hnf : issue1275NeedsFlip (b0 :: b1 :: rest) = false := by
              rw [issue1275NeedsFlip_cons_cons]; rcases hw12 with h | h <;> simp [h]
            ir_sep_rw [hrejoin]; exact VDec.IR.IRReaches.conseq (by sep_perm) (hk24 hnf)
          · ir_enter; ir_branch hw100
            · have hw_eq : u16OfPairLE b0 b1 = 0x100#16 := (eq32_zext16_iff _ 0x100#16).mp (by simpa [trunc32_zext64_zext32] using hw100)
              have hnf : issue1275NeedsFlip (b0 :: b1 :: rest) = true := by rw [issue1275NeedsFlip_cons_cons]; simp [hw_eq]
              ir_sep_rw [hrejoin]; exact VDec.IR.IRReaches.conseq (by sep_perm) (hk18 hnf)
            · have hw_ne : u16OfPairLE b0 b1 ≠ 0x100#16 := fun h => by rw [h] at hw100; simp at hw100
              have hw_n12 : ¬(u16OfPairLE b0 b1 = 1#16 ∨ u16OfPairLE b0 b1 = 2#16) := fun h => by
                have htr := (ir_cc_sub1_2_iff _ hw_nz).mpr h; rw [htr] at hsub1; cases hsub1
              have hnf := needsFlip_false_of_low b0 b1 rest hw_nz hw_le511 hw_n12 hw_ne
              ir_enter; ir_sep_rw [hrejoin]; exact VDec.IR.IRReaches.conseq (by sep_perm) (hk15 hnf)
        · have hw0 : u16OfPairLE b0 b1 = 0#16 := by
            have ht := congrArg BitVec.toNat (by simpa [trunc32_zext64_zext32] using hw_ne0 : (u16OfPairLE b0 b1).zeroExtend 32 = 0#32)
            have h := (u16OfPairLE b0 b1).isLt; simp [BitVec.toNat_setWidth] at ht
            rw [Nat.mod_eq_of_lt (by omega : (u16OfPairLE b0 b1).toNat < 4294967296)] at ht
            exact BitVec.eq_of_toNat_eq ht
          have hnf_eq : issue1275NeedsFlip (b0 :: b1 :: rest) = issue1275NeedsFlip rest := by
            rw [issue1275NeedsFlip_cons_cons]; simp [hw0]
          exact VDec.IR.IRReaches.conseq (by sep_perm) (hk3 hnf_eq)
      · have hw_gt511 : 512 ≤ (u16OfPairLE b0 b1).toNat := by
          by_contra hle; have htr := (ir_le_zext16_iff (u16OfPairLE b0 b1) 0x1ff#16).mpr (by change _ ≤ 511; omega)
          have htr' : (!(!(u16OfPairLE b0 b1).zeroExtend 32 == 511#32 &&
              (AtomSep.subPState ((u16OfPairLE b0 b1).zeroExtend 32) 511#32).n ==
              (AtomSep.subPState ((u16OfPairLE b0 b1).zeroExtend 32) 511#32).v)) = true := htr
          rw [htr'] at hle511; cases hle511
        ir_enter; simp only [trunc32_zext64_zext32] at *; ir_branch hle_fffe
        · have hw_le_fffe : (u16OfPairLE b0 b1).toNat ≤ 0xfffe :=
            (ir_le_zext16_iff _ 0xfffe#16).mp (by simpa [trunc32_zext64_zext32] using hle_fffe)
          ir_enter; ir_branch hw200
          · have hw_eq : u16OfPairLE b0 b1 = 0x200#16 := (eq32_zext16_iff _ 0x200#16).mp (by simpa [trunc32_zext64_zext32] using hw200)
            have hnf : issue1275NeedsFlip (b0 :: b1 :: rest) = true := by rw [issue1275NeedsFlip_cons_cons]; simp [hw_eq]
            ir_sep_rw [hrejoin]; exact VDec.IR.IRReaches.conseq (by sep_perm) (hk18 hnf)
          · ir_enter; ir_branch hwfeff
            · have hw_eq : u16OfPairLE b0 b1 = 0xfeff#16 := (eq32_zext16_iff _ 0xfeff#16).mp (by simpa [trunc32_zext64_zext32] using hwfeff)
              have hnf : issue1275NeedsFlip (b0 :: b1 :: rest) = true := by rw [issue1275NeedsFlip_cons_cons]; simp [hw_eq]
              ir_sep_rw [hrejoin]; exact VDec.IR.IRReaches.conseq (by sep_perm) (hk18 hnf)
            · ir_enter; ir_branch hwfffe
              · have hw_eq : u16OfPairLE b0 b1 = 0xfffe#16 := (eq32_zext16_iff _ 0xfffe#16).mp (by simpa [trunc32_zext64_zext32] using hwfffe)
                have hnf : issue1275NeedsFlip (b0 :: b1 :: rest) = false := by rw [issue1275NeedsFlip_cons_cons]; simp [hw_eq]
                ir_sep_rw [hrejoin]; exact VDec.IR.IRReaches.conseq (by sep_perm) (hk24 hnf)
              · have hw_ne200 : u16OfPairLE b0 b1 ≠ 0x200#16 := fun h => by rw [h] at hw200; simp at hw200
                have hw_nefeff : u16OfPairLE b0 b1 ≠ 0xfeff#16 := fun h => by rw [h] at hwfeff; simp at hwfeff
                have hw_nefffe : u16OfPairLE b0 b1 ≠ 0xfffe#16 := fun h => by rw [h] at hwfffe; simp at hwfffe
                have hw_neffff : u16OfPairLE b0 b1 ≠ 0xffff#16 := fun h => by rw [h] at hw_le_fffe; simp at hw_le_fffe
                have hnf := needsFlip_false_of_high b0 b1 rest hw_gt511 hw_ne200 hw_nefeff hw_nefffe hw_neffff
                ir_sep_rw [hrejoin]; exact VDec.IR.IRReaches.conseq (by sep_perm) (hk15 hnf)
        · ir_enter; ir_branch hwffff
          · have hw_eq : u16OfPairLE b0 b1 = 0xffff#16 := (eq32_zext16_iff _ 0xffff#16).mp (by simpa [trunc32_zext64_zext32] using hwffff)
            have hnf_eq : issue1275NeedsFlip (b0 :: b1 :: rest) = issue1275NeedsFlip rest := by
              rw [issue1275NeedsFlip_cons_cons]; simp [hw_eq]
            exact VDec.IR.IRReaches.conseq (by sep_perm) (hk3 hnf_eq)
          · exfalso
            have hw_gt_fffe : 0xfffe < (u16OfPairLE b0 b1).toNat := by
              by_contra hle; have htr := (ir_le_zext16_iff (u16OfPairLE b0 b1) 0xfffe#16).mpr (by change _ ≤ 65534; omega)
              have htr' : (!(!(u16OfPairLE b0 b1).zeroExtend 32 == BitVec.truncate 32 65534#64 &&
                  (AtomSep.subPState ((u16OfPairLE b0 b1).zeroExtend 32) (BitVec.truncate 32 65534#64)).n ==
                  (AtomSep.subPState ((u16OfPairLE b0 b1).zeroExtend 32) (BitVec.truncate 32 65534#64)).v)) = true := htr
              rw [htr'] at hle_fffe; cases hle_fffe
            have hw_lt : (u16OfPairLE b0 b1).toNat < 65536 := (u16OfPairLE b0 b1).isLt
            have hw_eq : u16OfPairLE b0 b1 = 0xffff#16 := BitVec.eq_of_toNat_eq (by change _ = 65535; omega)
            rw [hw_eq] at hwffff; simp at hwffff
    intro n; induction n with
    | zero =>
      intro off scanRest R hoff hlen hk17 hk15 hk24 hk18
      rcases scanRest with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
      · simp at hlen
      · simp at hlen
      · have hnil : rest = [] := by simpa using hlen
        subst hnil
        rw [ptsTo_cons_cons_eq_u16 (esBuf + BitVec.ofNat 64 (1536 + off)) b0 b1 [] (by decide)]
        have hrejoin : (ptsToU16 (esBuf + BitVec.ofNat 64 (1536 + off)) .full (u16OfPairLE b0 b1) ∗
            ptsTo (esBuf + BitVec.ofNat 64 (1536 + off) + 2#64) .full []) =
            ptsTo (esBuf + BitVec.ofNat 64 (1536 + off)) .full [b0, b1] :=
          (ptsTo_cons_cons_eq_u16 _ b0 b1 [] (by decide)).symm
        ir_enter; ir_branch hcsel_eq
        · exfalso; revert hcsel_eq; decide
        · refine VDec.IR.IRReaches.conseq (by sep_perm)
            (hB5 0 off b0 b1 [] R hoff rfl hk15 hk24 hk18 fun hnf_eq => ?_)
          ir_enter; ir_branch hrem0
          · ir_sep_rw [hrejoin]; exact VDec.IR.IRReaches.conseq (by sep_perm) (hk17 (hnf_eq.trans rfl))
          · exfalso; simp at hrem0
    | succ k ih =>
      intro off scanRest R hoff hlen hk17 hk15 hk24 hk18
      rcases scanRest with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
      · simp at hlen
      · simp at hlen; omega
      · have hrest_len : rest.length = 2 * (k + 1) := by simp [Nat.mul_add] at hlen; omega
        rw [ptsTo_cons_cons_eq_u16 (esBuf + BitVec.ofNat 64 (1536 + off)) b0 b1 rest (by omega)]
        have hrejoin : (ptsToU16 (esBuf + BitVec.ofNat 64 (1536 + off)) .full (u16OfPairLE b0 b1) ∗
            ptsTo (esBuf + BitVec.ofNat 64 (1536 + off) + 2#64) .full rest) =
            ptsTo (esBuf + BitVec.ofNat 64 (1536 + off)) .full (b0 :: b1 :: rest) :=
          (ptsTo_cons_cons_eq_u16 _ b0 b1 rest (by omega)).symm
        have hstep_sub : BitVec.ofNat 64 (2 * (k + 1 + 1)) - 2#64 = BitVec.ofNat 64 (2 * (k + 1)) := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub_of_le] <;>
            simp [BitVec.le_def, BitVec.toNat_ofNat] <;> omega
        have hstep_add : esBuf + BitVec.ofNat 64 (1536 + off) + 2#64 = esBuf + BitVec.ofNat 64 (1536 + (off + 2)) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1
        have hrem_ne0 : BitVec.ofNat 64 (2 * (k + 1)) ≠ 0#64 := fun h => by
          have ht := congrArg BitVec.toNat h
          have hlt : 2 * (k + 1) < 2 ^ 64 := by omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht; change 2 * (k + 1) = 0 at ht; omega
        have hcsel2 : ConditionHolds CondCode.CC (AtomSep.subPState (BitVec.ofNat 64 (2 * (k + 1 + 1))) 2#64) = false := by
          change (!(AtomSep.subPState (BitVec.ofNat 64 (2 * (k + 1 + 1))) 2#64).c) = false
          have h := (ir_cc_u64_iff (BitVec.ofNat 64 (2 * (k + 1 + 1))) 2#64)
          have hnot : ¬((BitVec.ofNat 64 (2 * (k + 1 + 1))).toNat < (2#64 : BitVec 64).toNat) := by
            have hlt : 2 * (k + 1 + 1) < 2 ^ 64 := by omega
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
            change ¬(2 * (k + 1 + 1) < 2); omega
          cases hb : !(AtomSep.subPState (BitVec.ofNat 64 (2 * (k + 1 + 1))) 2#64).c
          · rfl
          · exact absurd (h.mp hb) hnot
        have hcsel_eq2 : (if ConditionHolds CondCode.CC (AtomSep.subPState (BitVec.ofNat 64 (2 * (k + 1 + 1))) 2#64) = true
            then BitVec.ofNat 64 (2 * (k + 1 + 1)) else 2#64) = 2#64 := by rw [hcsel2]; rfl
        have hne1 : BitVec.ofNat 64 (2 * (k + 1 + 1)) ≠ 1#64 := fun h => by
          have ht := congrArg BitVec.toNat h
          have hlt : 2 * (k + 1 + 1) < 2 ^ 64 := by omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht; change 2 * (k + 1 + 1) = 1 at ht; omega
        ir_enter; ir_branch hcsel_eq
        · exfalso; exact hne1 (by simpa [AtomSep.subPState] using hcsel_eq)
        · rw [hcsel_eq2]
          refine VDec.IR.IRReaches.conseq (by sep_perm)
            (hB5 (k + 1) off b0 b1 rest R hoff hrest_len hk15 hk24 hk18 fun hnf_eq => ?_)
          ir_enter; rw [hstep_sub, hstep_add]; ir_branch hrem0
          · exfalso; exact hrem_ne0 (by simpa using hrem0)
          · refine VDec.IR.IRReaches.conseq (by rw [← hstep_add]; sep_perm)
              (ih (off + 2) rest (ptsToU16 (esBuf + BitVec.ofNat 64 (1536 + off)) .full (u16OfPairLE b0 b1) ∗ R)
                (by omega) hrest_len
                (fun h => VDec.IR.IRReaches.conseq (by rw [← hstep_add, ← hrejoin]; sep_perm) (hk17 (hnf_eq.trans h)))
                (fun h => VDec.IR.IRReaches.conseq (by rw [← hstep_add, ← hrejoin]; sep_perm) (hk15 (hnf_eq.trans h)))
                (fun h => VDec.IR.IRReaches.conseq (by rw [← hstep_add, ← hrejoin]; sep_perm) (hk24 (hnf_eq.trans h)))
                (fun h => VDec.IR.IRReaches.conseq (by rw [← hstep_add, ← hrejoin]; sep_perm) (hk18 (hnf_eq.trans h))))
  -- B0 -> B1 -> B4
  ir_sep_rw [pair64_at selfPtr 0x60#64 (BitVec.ofNat 64 ct1Cap) ct1Buf]
  ir_alloca_split (ab 0) [8, 16, 8, 8, 8, 168]
  ir_enter; ir_steps; ir_branch hes_ne2080
  · exfalso; rw [hes_len] at hes_ne2080; simp at hes_ne2080
  · ir_enter
    simp only [show BitVec.zeroExtend 64 (0x200#32 : BitVec 32) = BitVec.ofNat 64 (2 * (255 + 1)) from rfl,
      show BitVec.zeroExtend 64 (0x2#32 : BitVec 32) = 2#64 from rfl,
      show BitVec.zeroExtend 64 (0xfffe#32 : BitVec 32) = 0xfffe#64 from rfl,
      show BitVec.zeroExtend 64 (0xffff#32 : BitVec 32) = 0xffff#64 from rfl,
      show (1536#64 : BitVec 64) = BitVec.ofNat 64 (1536 + 0) from rfl]
    -- Split `ab 0 + 8` 16B `ptsTo` back into two `ptsToU64`s (`ct1Cap`, `ct1Buf`)
    have hab8_split :
        ptsTo (ab 0 + 8#64) .full (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 ct1Cap) ++ leBytes64 ct1Buf) 0)) =
          (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 ct1Cap) ∗ ptsToU64 (ab 0 + 16#64) .full ct1Buf) := by
      have h16 : leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 ct1Cap) ++ leBytes64 ct1Buf) 0) =
          leBytes64 (BitVec.ofNat 64 ct1Cap) ++ leBytes64 ct1Buf := by
        rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := _) (off := 0) (by simp),
            List.drop_zero, List.take_of_length_le (by simp)]
      rw [h16, ← pair64_at (ab 0) 8#64 (BitVec.ofNat 64 ct1Cap) ct1Buf]
      simp only [BitVec.reduceAdd]
    ir_sep_rw [hab8_split]
    -- Split self.es into [0..1536) ++ [1536..2048) ++ [2048..2080)
    have hes_3way : ptsTo esBuf .full self.es =
        (ptsTo esBuf .full (self.es.take 1536) ∗
         ptsTo (esBuf + BitVec.ofNat 64 (1536 + 0)) .full ((self.es.drop 1536).take 512) ∗
         ptsTo (esBuf + 2048#64) .full (self.es.drop 2048)) := by
      have h1 := ptsTo_append (addr := esBuf) (dq := .full) (bs1 := self.es.take 1536) (bs2 := self.es.drop 1536) (by simp [hes_len])
      have h2 := ptsTo_append (addr := esBuf + 1536#64) (dq := .full) (bs1 := (self.es.drop 1536).take 512) (bs2 := (self.es.drop 1536).drop 512) (by simp [hes_len])
      rw [List.take_append_drop] at h1 h2
      simp only [List.drop_drop, List.length_take, List.length_drop, hes_len,
        Nat.min_eq_left (by omega : 1536 ≤ 2080), Nat.min_eq_left (by omega : 512 ≤ 2080 - 1536),
        BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h1 h2
      rw [h1, h2]
    ir_sep_rw [hes_3way]
    refine VDec.IR.IRReaches.conseq (by sep_perm)
      (hB4 255 0 ((self.es.drop 1536).take 512) _ (by decide) (by simp [hes_len])
        (fun hnf => VDec.IR.IRReaches.conseq (by dsimp only [selfAuthHead, selfRestHdrs, esBody, ekBody, logCell, roCell]; rw [hes_3way]; sep_perm) (hB17 hnf))
        (fun hnf => VDec.IR.IRReaches.conseq (by dsimp only [selfAuthHead, selfRestHdrs, esBody, ekBody, logCell, roCell]; rw [hes_3way]; sep_perm) (hB15 hnf))
        (fun hnf => by
          have hes_eq : self.es = esVec.toList := by rw [hesVec_eq, hnf]; rfl
          exact VDec.IR.IRReaches.conseq
            (by dsimp only [selfAuthHead, selfRestHdrs, ekBody, logCell, roCell]; simp only [↓reduceIte]; rw [← hes_eq, hes_3way]; sep_perm)
            (hB24 esBuf 0#64 0xffffffffffffffff#64 pa sa emp (by omega) (fun _ => ⟨rfl, rfl, hes_eq⟩)
              (fun h => absurd h (by decide)) (Or.inl rfl)
              (by dsimp only [sendCt2PhysNeed] at hpa_need ⊢; omega)
              (by dsimp only [sendCt2SlotsNeed] at hsa_need ⊢; omega)))
        (fun hnf => VDec.IR.IRReaches.conseq (by dsimp only [selfAuthHead, selfRestHdrs, esBody, ekBody, logCell, roCell]; rw [hes_3way]; sep_perm) (hB18 hnf)))

end LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2
