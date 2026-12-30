/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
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
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5UcSendCt2Decomp
import LibsignalBinary.Proofs.Common.FastSep

/-!
# SPQR v1.6.0 `Ct1SentEkReceived::send_ct2` Verification (`ChunkedRecvSendCt2`)

Proves `0-sorry` `ct1_sent_ek_recv_send_ct2_ok` (`AbiCallOk`) for
`spqr::v1::unchunked::send_ct::Ct1SentEkReceived::send_ct2` (`ct1SentEkRecvSendCt2Atom`) via
`ProofLib.Arm64.V5` (`GeneratedLean.VDec.SpqrV5UcSendCt2Decomp`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2

open scoped LibsignalBinary.Proofs.Common.FastSep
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
open ProofLib.V4 (AllocaId Val wpBlockTerm)
open ProofLib.Arm64.V4 (
  Arm64EnvCtx Arm64AtomCalleeDesc FrameChunksAbLayout AtomLiveVeneersLoaded
  atomLiveVeneersLoaded_of_relocs aapcs64CallConv aapcs64Sret
  arm64V4Arch allocaRes
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg MidBlockCtx wpProgCall)
open ProofLib.Arm64.V5 (
  Arm64ExtSound arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr
  arm64ExtSound_withCallFam_abiCallOk_gpr arm64ExtSound_withCallFam_sret
  Arm64ProgLinked arm64ProgLinked_empty abiCallOk_of_wpProgCall_gpr
  mkV4SretSpec
)
open GeneratedLean.VDec.SpqrV5UcSendCt2Decomp (
  spqrUcSendCt2_cc spqrUcSendCt2_ccTable spqrUcSendCt2_hints spqrUcSendCt2_l2
  spqrUcSendCt2_lowerSoundWith_liveVeneers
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

private theorem spqrByteVecOwn_unpack_l {block : BitVec 64 → Nat → SepProp} {hdrPtr : BitVec 64}
    {bs : List (BitVec 8)} {R G : SepProp}
    (h : ∀ (cap : Nat) (bufPtr : BitVec 64),
      hdrPtr.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 →
      (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
       ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
       ptsTo bufPtr .full bs ∗ ByteVecTail block cap bufPtr bs.length ∗ R) ⊢ G) :
    (SpqrByteVecOwn block hdrPtr .full bs ∗ R) ⊢ G := by
  refine Entails.trans (sepConj_mono_left R (spqrByteVecOwn_unpack block hdrPtr bs)) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bufPtr => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hb, hle, hcap, hne, hbuf⟩ => ?_
  exact Entails.trans (by sep_perm) (h cap bufPtr hb hle hcap hne hbuf)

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
    (hr : a.relocs = [] := by rfl) (hl : a.bytes.length = a.size := by decide +kernel) :
    ctx ⊢ ctx ∗ ⌜(pl.atomAddr a.id).toNat + a.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr a.id) .discarded a.bytes := by
  have he := Entails.trans h (roDataAtomLoaded_ptsTo_bounds (atom := a) (pl := pl) hr hl)
  refine Entails.trans (Entails.of_eq (pers_dup ctx)) (Entails.trans (sepConj_mono_right ctx he) ?_)
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜(pl.atomAddr a.id).toNat % a.align.max 1 = 0 ∧ (pl.atomAddr a.id).toNat + a.size ≤ 2 ^ 48⌝ ∗
    ctx ∗ ptsTo (pl.atomAddr a.id) .discarded a.bytes) ?_
  refine pure_sepConj_elim_left fun ⟨_, hb⟩ =>
    Entails.trans (pure_sepConj_intro_left hb Entails.rfl) (by sep_perm)

private theorem arm64RawSimdEval_rev16 (v : BitVec 128) :
    ProofLib.Arm64.V4.arm64RawSimdEval 1281 [.v128 v] = some [.v128 (rev16_128 v)] := by
  have hev : ProofLib.Arm64.V4.evalSimdTwoRegMiscVal true false 0#2 1#5 0#128 v = some (rev16_128 v) := by
    unfold ProofLib.Arm64.V4.evalSimdTwoRegMiscVal AsmCore.evalSimdTwoRegMiscExt rev16_128
    rfl
  unfold ProofLib.Arm64.V4.arm64RawSimdEval
  rw [show ProofLib.Arm64.V4.SimdRawKey.ofRawId? 1281 =
      some (ProofLib.Arm64.V4.SimdRawKey.twoRegMisc true false 0#2 1#5) by decide +kernel]
  dsimp only [ProofLib.Arm64.V4.simdTwoRegMiscValid, ProofLib.Arm64.V4.simdTwoRegMiscReadsRd]
  rw [hev]; rfl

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

private theorem ab0_mod8_of_layout {ab : AllocaId → BitVec 64}
    (hab : FrameChunksAbLayout spqrUcSendCt2_hints.frameSize spqrUcSendCt2_hints.chunks ab) :
    (ab 0).toNat % 8 = 0 := by
  rcases hab with ⟨sp0, hsp16, rfl⟩
  change (sp0 + BitVec.ofInt 64 (-336)).toNat % 8 = 0
  rw [BitVec.toNat_add, BitVec.toNat_ofInt]
  omega

private theorem elim_bupd_l {P Q G : SepProp}
    [AtomSep.IPM.ElimBupd (L := AtomSep.IPM.instIpmLogicAtomSep) G]
    (hUpd : P ⊢ |==> Q) (hCont : Q ⊢ G) : P ⊢ G :=
  Entails.trans hUpd (Entails.trans (AtomSep.bupd_mono hCont)
    (AtomSep.IPM.ElimBupd.elim_bupd (L := AtomSep.IPM.instIpmLogicAtomSep)))

private theorem elim_bupd_sep_l {P Q R G : SepProp}
    [AtomSep.IPM.ElimBupd (L := AtomSep.IPM.instIpmLogicAtomSep) G]
    (hUpd : P ⊢ |==> Q) (hCont : (Q ∗ R) ⊢ G) : (P ∗ R) ⊢ G :=
  elim_bupd_l (Entails.trans (sepConj_mono_left R hUpd) (AtomSep.bupd_frame_r Q R)) hCont

private def opsAbsorbBupd : List ProofLib.V4.Op → Bool
  | .call _ _ _ :: _ | .store _ _ _ :: _ | .load _ _ :: _ => true
  | .pure _ _ :: rest => opsAbsorbBupd rest
  | _ => false

private theorem elimBupd_of_opsAbsorbBupd {P : ProofLib.Core.V5.MidProg}
    {ext : ProofLib.Arm64.V4.Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    (ops : List ProofLib.V4.Op) (env : List Val) (k : List Val → SepProp)
    (hAbs : opsAbsorbBupd ops = true) :
    AtomSep.IPM.ElimBupd (L := AtomSep.IPM.instIpmLogicAtomSep)
      (ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit)
        .erased ext cfg ab onExit ops env k) := by
  induction ops generalizing env with
  | nil => simp [opsAbsorbBupd] at hAbs
  | cons op rest ih =>
    cases op with
    | call _ _ _ | store _ _ _ | load _ _ => infer_instance
    | pure pop args =>
      simp only [opsAbsorbBupd] at hAbs
      exact @ProofLib.Arm64.V5.instElimBupdArm64WpOpsPure P ext cfg ab onExit pop args rest env k
        (ih (ProofLib.V4.evalCorePureOp (arm64V4Arch.symAddr ext) ab (arm64V4Arch.tlsBase cfg) pop
          (ProofLib.V4.envGetList env args) :: env) hAbs)
    | _ => simp [opsAbsorbBupd] at hAbs

private theorem elim_bupd_wpOps_sep_l {P : ProofLib.Core.V5.MidProg}
    {ext : ProofLib.Arm64.V4.Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {ops : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp} {A B R : SepProp}
    (hUpd : A ⊢ |==> B)
    (hCont : (B ∗ R) ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit)
      .erased ext cfg ab onExit ops env k)
    (hAbs : opsAbsorbBupd ops = true := by rfl) :
    (A ∗ R) ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext cfg onExit)
      .erased ext cfg ab onExit ops env k :=
  @elim_bupd_sep_l _ _ _ _
    (elimBupd_of_opsAbsorbBupd (P := P) (ext := ext) (cfg := cfg) (ab := ab) (onExit := onExit) ops env k hAbs)
    hUpd hCont

private theorem entails_ite_true {P A B : SepProp} {c : Prop} [Decidable c]
    (hc : c) (h : P ⊢ A) : P ⊢ (if c then A else B) := by
  rw [ite_eq_left hc]; exact h

private theorem entails_ite_false {P A B : SepProp} {c : Prop} [Decidable c]
    (hnc : ¬ c) (h : P ⊢ B) : P ⊢ (if c then A else B) := by
  rw [ite_eq_right hnc]; exact h

private theorem ptsToUninit_merge_pair {a : BitVec 64} {m n : Nat} :
    (ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) n) ⊢ ptsToUninit a (m + n) :=
  AtomSep.IPM.ptsToUninit_merge (L := AtomSep.IPM.instIpmLogicAtomSep)

private theorem ptsToU64_pair_le128 (p : BitVec 64) (a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) = ptsTo p .full (leBytes128 (b ++ a)) := by
  rw [ptsToU64_pair_eq, AtomSep.Pure.leBytes128_append]

private theorem ptsToU64_pair_le128_at (p off : BitVec 64) (a b : BitVec 64)
    (hoff : (p + off) + 8#64 = p + (off + 8#64) := by simp [BitVec.add_assoc]) :
    (ptsToU64 (p + off) .full a ∗ ptsToU64 (p + (off + 8#64)) .full b) =
      ptsTo (p + off) .full (leBytes128 (b ++ a)) := by
  rw [← hoff, ptsToU64_pair_le128]

private theorem ptsTo_16_eq_leBytes128 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 16) :
    ptsTo p .full bs = ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega),
      List.drop_zero, List.take_of_length_le (by omega)]

private theorem ptsTo_128_split_8x16_le (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 128) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
       ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0)) ∗
       ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 32).take 16) 0)) ∗
       ptsTo (p + 48#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 48).take 16) 0)) ∗
       ptsTo (p + 64#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 64).take 16) 0)) ∗
       ptsTo (p + 80#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 80).take 16) 0)) ∗
       ptsTo (p + 96#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 96).take 16) 0)) ∗
       ptsTo (p + 112#64) .full (leBytes128 (word128OfBytesLE (bs.drop 112) 0))) := by
  have h16 : ∀ (q : BitVec 64) (xs : List (BitVec 8)), xs.length = 32 →
      ptsTo q .full xs =
        (ptsTo q .full (leBytes128 (word128OfBytesLE (xs.take 16) 0)) ∗
         ptsTo (q + 16#64) .full (leBytes128 (word128OfBytesLE (xs.drop 16) 0))) := by
    intro q xs hxs
    have hsp := ptsTo_append (addr := q) (dq := .full) (bs1 := xs.take 16) (bs2 := xs.drop 16) (by simp [hxs])
    rw [List.take_append_drop] at hsp
    simp only [List.length_take, hxs, Nat.min_eq_left (by decide : 16 ≤ 32)] at hsp
    rw [hsp, ptsTo_16_eq_leBytes128 q _ (by simp [hxs]), ptsTo_16_eq_leBytes128 (q + 16#64) _ (by simp [hxs])]
  rw [ptsTo_128_split_4x32 p h,
      h16 p (bs.take 32) (by simp [h]),
      h16 (p + 32#64) ((bs.drop 32).take 32) (by simp [h]),
      h16 (p + 64#64) ((bs.drop 64).take 32) (by simp [h]),
      h16 (p + 96#64) (bs.drop 96) (by simp [h])]
  simp only [List.take_take, List.drop_take, List.drop_drop,
    Nat.min_eq_left (by decide : 16 ≤ 32), Nat.reduceSub, Nat.reduceAdd,
    BitVec.add_assoc, BitVec.reduceAdd]
  sep_perm

private theorem ptsToUninit_104_split_b32 (p : BitVec 64) :
    ptsToUninit p 104 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 8 ∗
       ptsToUninit (p + 40#64) 8 ∗ ptsToUninit (p + 48#64) 8 ∗ ptsToUninit (p + 56#64) 8 ∗
       ptsToUninit (p + 64#64) 8 ∗ ptsToUninit (p + 72#64) 8 ∗ ptsToUninit (p + 80#64) 16 ∗
       ptsToUninit (p + 96#64) 8) := by
  have step : ∀ (a : BitVec 64) (m n : Nat) (_ : m + n ≤ 2 ^ 64 := by decide),
      ptsToUninit a (m + n) = (ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) n) :=
    fun a m n h => ptsToUninit_add (addr := a) (m := m) (n := n) h
  rw [show (104 : Nat) = 16 + (16 + (8 + (8 + (8 + (8 + (8 + (8 + (16 + 8)))))))) by decide]
  repeat rw [step _ _ _ (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsToUninit_240_split_b0 (p : BitVec 64) :
    ptsToUninit p 240 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 16 ∗ ptsToUninit (p + 48#64) 8 ∗
       ptsToUninit (p + 56#64) 8 ∗ ptsToUninit (p + 64#64) 8 ∗ ptsToUninit (p + 72#64) 168) := by
  have step : ∀ (a : BitVec 64) (m n : Nat) (_ : m + n ≤ 2 ^ 64 := by decide),
      ptsToUninit a (m + n) = (ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) n) :=
    fun a m n h => ptsToUninit_add (addr := a) (m := m) (n := n) h
  rw [show (240 : Nat) = 8 + (8 + (8 + (8 + (16 + (8 + (8 + (8 + 168))))))) by decide]
  repeat rw [step _ _ _ (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsToUninit_128_split_8x16 (p : BitVec 64) :
    ptsToUninit p 128 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
       ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 16 ∗
       ptsToUninit (p + 96#64) 16 ∗ ptsToUninit (p + 112#64) 16) := by
  have step : ∀ (a : BitVec 64) (m n : Nat) (_ : m + n ≤ 2 ^ 64 := by decide),
      ptsToUninit a (m + n) = (ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) n) :=
    fun a m n h => ptsToUninit_add (addr := a) (m := m) (n := n) h
  rw [show (128 : Nat) = 16 + (16 + (16 + (16 + (16 + (16 + (16 + 16)))))) by decide]
  repeat rw [step _ _ _ (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsToUninit_184_split_b30 (p : BitVec 64) :
    ptsToUninit p 184 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 8 ∗
       ptsToUninit (p + 48#64) 8 ∗ ptsToUninit (p + 56#64) 80 ∗ ptsToUninit (p + 136#64) 24 ∗
       ptsToUninit (p + 160#64) 8 ∗ ptsToUninit (p + 168#64) 16) := by
  have step : ∀ (a : BitVec 64) (m n : Nat) (_ : m + n ≤ 2 ^ 64 := by decide),
      ptsToUninit a (m + n) = (ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) n) :=
    fun a m n h => ptsToUninit_add (addr := a) (m := m) (n := n) h
  rw [show (184 : Nat) = 8 + (8 + (8 + (8 + (8 + (8 + (8 + (80 + (24 + (8 + 16))))))))) by decide]
  repeat rw [step _ _ _ (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsToUninit_168_split_b26 (a : BitVec 64) :
    ptsToUninit a 168 = (ptsToUninit a 120 ∗ ptsToUninit (a + 120#64) 48) :=
  ptsToUninit_add (m := 120) (n := 48) (by decide)

private theorem bupd_reclaim_uninit_16 (a : BitVec 64) (v : BitVec 128) :
    ptsTo a .full (leBytes128 v) ⊢ |==> ptsToUninit a 16 := by
  have hl : (leBytes128 v).length = 16 := by simp [leBytes128]
  rw [← hl]; exact AtomSep.ptsTo_uninit_of_full a (leBytes128 v)

private theorem bupd_reclaim_u64_8 (a : BitVec 64) (v : BitVec 64) :
    ptsToU64 a .full v ⊢ |==> ptsToUninit a 8 :=
  ProofLib.Arm64.V5.ptsToU64_to_uninit a v

private theorem bupd_reclaim_24_from_3u64 (a : BitVec 64) (v0 v1 v2 : BitVec 64) :
    (ptsToU64 a .full v0 ∗ ptsToU64 (a + 8#64) .full v1 ∗ ptsToU64 (a + 16#64) .full v2) ⊢
      |==> ptsToUninit a 24 := by
  have h1 := ProofLib.Arm64.V5.bupd_sep_pair (bupd_reclaim_u64_8 a v0) (bupd_reclaim_u64_8 (a + 8#64) v1)
  have h2 := ProofLib.Arm64.V5.bupd_sep_pair h1 (bupd_reclaim_u64_8 (a + 16#64) v2)
  refine Entails.trans (by sep_perm) (Entails.trans h2 (AtomSep.bupd_mono ?_))
  have hm1 := ptsToUninit_merge_pair (a := a) (m := 8) (n := 8)
  have hm2 := ptsToUninit_merge_pair (a := a) (m := 16) (n := 8)
  exact Entails.trans (sepConj_mono_left _ hm1) hm2

private theorem bupd_reclaim_self128 (p : BitVec 64)
    (v0 v1 : BitVec 128) (u2 u3 u4 u5 u6 u7 u8 u9 u11 u12 : BitVec 64) (v10 : BitVec 128) :
    (ptsTo p .full (leBytes128 v0) ∗ ptsTo (p + 16#64) .full (leBytes128 v1) ∗
     ptsToU64 (p + 32#64) .full u2 ∗ ptsToU64 (p + 40#64) .full u3 ∗
     ptsToU64 (p + 48#64) .full u4 ∗ ptsToU64 (p + 56#64) .full u5 ∗
     ptsToU64 (p + 64#64) .full u6 ∗ ptsToU64 (p + 72#64) .full u7 ∗
     ptsToU64 (p + 80#64) .full u8 ∗ ptsToU64 (p + 88#64) .full u9 ∗
     ptsTo (p + 96#64) .full (leBytes128 v10) ∗
     ptsToU64 (p + 112#64) .full u11 ∗ ptsToU64 (p + 120#64) .full u12) ⊢
      |==> ptsToUninit p 128 := by
  have h01 := ProofLib.Arm64.V5.bupd_sep_pair (bupd_reclaim_uninit_16 p v0) (bupd_reclaim_uninit_16 (p + 16#64) v1)
  have h23 := ProofLib.Arm64.V5.bupd_sep_pair (bupd_reclaim_u64_8 (p + 32#64) u2) (bupd_reclaim_u64_8 (p + 40#64) u3)
  have h45 := ProofLib.Arm64.V5.bupd_sep_pair (bupd_reclaim_u64_8 (p + 48#64) u4) (bupd_reclaim_u64_8 (p + 56#64) u5)
  have h67 := ProofLib.Arm64.V5.bupd_sep_pair (bupd_reclaim_u64_8 (p + 64#64) u6) (bupd_reclaim_u64_8 (p + 72#64) u7)
  have h89 := ProofLib.Arm64.V5.bupd_sep_pair (bupd_reclaim_u64_8 (p + 80#64) u8) (bupd_reclaim_u64_8 (p + 88#64) u9)
  have h10 := bupd_reclaim_uninit_16 (p + 96#64) v10
  have h1112 := ProofLib.Arm64.V5.bupd_sep_pair (bupd_reclaim_u64_8 (p + 112#64) u11) (bupd_reclaim_u64_8 (p + 120#64) u12)
  have hA := ProofLib.Arm64.V5.bupd_sep_pair (ProofLib.Arm64.V5.bupd_sep_pair h01 h23) (ProofLib.Arm64.V5.bupd_sep_pair h45 h67)
  have hB := ProofLib.Arm64.V5.bupd_sep_pair (ProofLib.Arm64.V5.bupd_sep_pair h89 h10) h1112
  refine Entails.trans (by sep_perm) (Entails.trans (ProofLib.Arm64.V5.bupd_sep_pair hA hB) (AtomSep.bupd_mono ?_))
  have m := fun (off m1 m2 : Nat) => by
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using
      (ptsToUninit_merge_pair (a := p + BitVec.ofNat 64 off) (m := m1) (n := m2))
  have m0 := ptsToUninit_merge_pair (a := p) (m := 16) (n := 16)
  have m1 := ptsToUninit_merge_pair (a := p) (m := 32) (n := 16)
  have m2 := ptsToUninit_merge_pair (a := p) (m := 48) (n := 16)
  have m3 := ptsToUninit_merge_pair (a := p) (m := 64) (n := 16)
  have m4 := ptsToUninit_merge_pair (a := p) (m := 80) (n := 16)
  have m5 := ptsToUninit_merge_pair (a := p) (m := 96) (n := 16)
  have m6 := ptsToUninit_merge_pair (a := p) (m := 112) (n := 16)
  have s32 := m 32 8 8; have s48 := m 48 8 8; have s64 := m 64 8 8; have s80 := m 80 8 8; have s112 := m 112 8 8
  sep_rw [m0, s32, m1, s48, m2, s64, m3, s80, m4, m5, s112, m6]; exact Entails.rfl

private theorem bupd_reclaim_ab216 (a : BitVec 64)
    (u0 u1 u2 u3 : BitVec 64) (v5 : BitVec 128) (u7 u8 u9 u10 u12 u13 u14 : BitVec 64) (bs15 : List (BitVec 8))
    (hbs15 : bs15.length = 8) :
    (ptsToU64 a .full u0 ∗ ptsToU64 (a + 8#64) .full u1 ∗ ptsToU64 (a + 16#64) .full u2 ∗
     ptsToU64 (a + 24#64) .full u3 ∗ ptsToUninit (a + 32#64) 8 ∗
     ptsTo (a + 40#64) .full (leBytes128 v5) ∗ ptsToU64 (a + 56#64) .full u7 ∗
     ptsToU64 (a + 64#64) .full u8 ∗ ptsToU64 (a + 72#64) .full u9 ∗ ptsToU64 (a + 80#64) .full u10 ∗
     ptsToUninit (a + 88#64) 80 ∗
     ptsToU64 (a + 168#64) .full u12 ∗ ptsToU64 (a + 176#64) .full u13 ∗ ptsToU64 (a + 184#64) .full u14 ∗
     ptsTo (a + 192#64) .full bs15 ∗ ptsToUninit (a + 200#64) 16) ⊢
      |==> ptsToUninit a 216 := by
  have h01 := ProofLib.Arm64.V5.bupd_sep_pair (bupd_reclaim_u64_8 a u0) (bupd_reclaim_u64_8 (a + 8#64) u1)
  have h23 := ProofLib.Arm64.V5.bupd_sep_pair (bupd_reclaim_u64_8 (a + 16#64) u2) (bupd_reclaim_u64_8 (a + 24#64) u3)
  have h57 := ProofLib.Arm64.V5.bupd_sep_pair (bupd_reclaim_uninit_16 (a + 40#64) v5) (bupd_reclaim_u64_8 (a + 56#64) u7)
  have h89 := ProofLib.Arm64.V5.bupd_sep_pair (bupd_reclaim_u64_8 (a + 64#64) u8) (bupd_reclaim_u64_8 (a + 72#64) u9)
  have h10 := bupd_reclaim_u64_8 (a + 80#64) u10
  have h1213 := ProofLib.Arm64.V5.bupd_sep_pair (bupd_reclaim_u64_8 (a + 168#64) u12) (bupd_reclaim_u64_8 (a + 176#64) u13)
  have h15 : ptsTo (a + 192#64) .full bs15 ⊢ |==> ptsToUninit (a + 192#64) 8 := by
    rw [← hbs15]; exact AtomSep.ptsTo_uninit_of_full _ bs15
  have h1415 := ProofLib.Arm64.V5.bupd_sep_pair (bupd_reclaim_u64_8 (a + 184#64) u14) h15
  have hA := ProofLib.Arm64.V5.bupd_sep_pair (ProofLib.Arm64.V5.bupd_sep_pair h01 h23) (ProofLib.Arm64.V5.bupd_sep_pair h57 h89)
  have hB := ProofLib.Arm64.V5.bupd_sep_pair (ProofLib.Arm64.V5.bupd_sep_pair h10 h1213) h1415
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (ProofLib.Arm64.V5.bupd_sep_pair hA hB)) ?_)
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
  have m := fun (off m1 m2 : Nat) => by
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using
      (ptsToUninit_merge_pair (a := a + BitVec.ofNat 64 off) (m := m1) (n := m2))
  have m0 := ptsToUninit_merge_pair (a := a) (m := 8) (n := 8)
  have m1 := ptsToUninit_merge_pair (a := a) (m := 16) (n := 16)
  have m2 := ptsToUninit_merge_pair (a := a) (m := 32) (n := 8)
  have m3 := ptsToUninit_merge_pair (a := a) (m := 40) (n := 16)
  have m4 := ptsToUninit_merge_pair (a := a) (m := 56) (n := 8)
  have m5 := ptsToUninit_merge_pair (a := a) (m := 64) (n := 16)
  have m6 := ptsToUninit_merge_pair (a := a) (m := 80) (n := 8)
  have m7 := ptsToUninit_merge_pair (a := a) (m := 88) (n := 80)
  have m8 := ptsToUninit_merge_pair (a := a) (m := 168) (n := 16)
  have m9 := ptsToUninit_merge_pair (a := a) (m := 184) (n := 16)
  have m10 := ptsToUninit_merge_pair (a := a) (m := 200) (n := 16)
  have s16 := m 16 8 8; have s64 := m 64 8 8; have s168 := m 168 8 8; have s184 := m 184 8 8
  sep_rw [m0, s16, m1, m2, m3, m4, s64, m5, m6, m7, s168, m8, s184, m9, m10]; exact Entails.rfl

private theorem bupd_reclaim_ab184_b27 (a : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 128) :
    (ptsToUninit a 8 ∗ ptsTo (a + 8#64) .full bs ∗ ptsToUninit (a + 136#64) 48) ⊢
      |==> ptsToUninit a 184 := by
  have hmid : ptsTo (a + 8#64) .full bs ⊢ |==> ptsToUninit (a + 8#64) 128 := by
    rw [← hbs]; exact AtomSep.ptsTo_uninit_of_full _ bs
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (a + 8#64) .full bs ∗ (ptsToUninit a 8 ∗ ptsToUninit (a + 136#64) 48)) ?_
  refine Entails.trans (sepConj_mono_left _ hmid) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
  have m1 := ptsToUninit_merge_pair (a := a) (m := 8) (n := 128)
  have m2 := ptsToUninit_merge_pair (a := a) (m := 136) (n := 48)
  exact Entails.trans (by sep_perm : _ ⊢ (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 128) ∗ ptsToUninit (a + 136#64) 48)
    (Entails.trans (sepConj_mono_left _ m1) m2)

private theorem bupd_reclaim_u64_to_128 (a : BitVec 64) (v : BitVec 64) :
    (ptsToU64 a .full v ∗ ptsToUninit (a + 8#64) 120) ⊢ |==> ptsToUninit a 128 := by
  refine Entails.trans (sepConj_mono_left _ (bupd_reclaim_u64_8 a v)) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
  exact ptsToUninit_merge_pair (a := a) (m := 8) (n := 120)

private theorem wpOps_isaRaw_rev16 {A : ProofLib.V4.V4Arch SepProp}
    [ProofLib.Arm64.V5.HasArm64Raw A]
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {argVar : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp} {v : BitVec 128}
    (hArg : ProofLib.V4.envGet env argVar = .v128 v)
    (hCont : P ⊢ ProofLib.V4.wpOps A .erased envCtx cfg ab onExit rest (.v128 (rev16_128 v) :: env) k) :
    P ⊢ ProofLib.V4.wpOps A .erased envCtx cfg ab onExit (.isaRaw 1281 [argVar] :: rest) env k := by
  refine ProofLib.Arm64.V5.wpOps_isaRaw_arm64_simd_eval1
    (id := 1281) (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128])
    (ins := [.v128 v]) (out := .v128 (rev16_128 v))
    (by decide) (by decide) (by decide +kernel)
    ?_ (arm64RawSimdEval_rev16 v) hCont
  change [ProofLib.V4.envGet env argVar] = [.v128 v]
  rw [hArg]

/-! ## 3. V5 External Call Environment & Linking -/

private def sendCt2SymAddr (pl : LinkPlacement) : ProofLib.V4.SymId → BitVec 64
  | 100 => pl.atomAddr ct1SentEkRecvSendCt2Atom.id
  | 0 => pl.symAddr extMaxLogLevelFilterSym
  | 1 => pl.symAddr rustNoAllocShimSym
  | 2 => pl.symAddr rustAllocSym
  | 3 => pl.symAddr "memcpy"
  | 4 => pl.symAddr extMlKemEncaps2Sym
  | 5 => pl.symAddr rustDeallocSym
  | 6 => pl.atomAddr ctLabelAtom.id
  | 7 => pl.atomAddr sliceConcatAtom.id
  | 8 => pl.symAddr extLibcruxHmacSym
  | 16 => pl.atomAddr spqrDoReserveAtom.id
  | s => match spqrUcSendCt2_hints.callees.find? (fun d => d.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none => match spqrUcSendCt2_hints.syms.find? (fun d => d.sym == s) with
      | some d => pl.resolveTarget d.target d.addend
      | none => 0#64

private def sendCt2StackOf {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) : ProofLib.V4.SymId → Nat
  | 100 => sendCt2StackNeed deps
  | 1 => 0
  | 2 => deps.allocSN
  | 3 => 0
  | 4 => deps.encaps2SN
  | 5 => deps.deallocSN
  | 7 => deps.concat3SN
  | 8 => deps.hmacSN
  | 16 => max (112 + deps.allocSN) (112 + deps.reallocSN)
  | _ => 0

private def allocPre (heap : Nat → Nat → SepProp) : (Nat × Nat) → List (BitVec 64) → SepProp
  | (pa', sa'), [sz, al] =>
    ⌜1 ≤ sz.toNat ∧ sz.toNat ≤ MAX_MALLOC_REQ ∧
      al.toNat ≤ 16 ∧ al.toNat ≤ sz.toNat ∧
      mallocPhysCost sz.toNat ≤ pa' ∧ mallocSlotsCost sz.toNat ≤ sa'⌝ ∗
    heap pa' sa'
  | _, _ => ⌜False⌝

private def allocPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) :
    (Nat × Nat) → List (BitVec 64) → List (BitVec 64) → SepProp
  | (pa', sa'), [sz, _], [p] =>
    ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧
      p.toNat + sz.toNat ≤ USER_VA_LIMIT ∧ p.toNat + sz.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit p sz.toNat ∗ block p sz.toNat ∗
    heap (pa' - mallocPhysCost sz.toNat) (sa' - mallocSlotsCost sz.toNat)
  | _, _, _ => ⌜False⌝

private def memcpyPre : List (BitVec 8) → List (BitVec 64) → SepProp
  | srcBs, [dst, src, n] =>
    ⌜srcBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit dst n.toNat ∗ ptsTo src .full srcBs
  | _, _ => ⌜False⌝

private def memcpyPost : List (BitVec 8) → List (BitVec 64) → List (BitVec 64) → SepProp
  | srcBs, [dst, src, _], [rv] => ptsTo dst .full srcBs ∗ ptsTo src .full srcBs ∗ ⌜rv = dst⌝
  | _, _, _ => ⌜False⌝

private def encaps2Pre :
    (BitVec 64 × BitVec 64 × BitVec 64 × List.Vector (BitVec 8) 2080 × List.Vector (BitVec 8) 1152) →
    BitVec 64 → List (BitVec 64) → SepProp
  | (esPtr, ekPtr, sretPtr, esVec, ekVec), x8, [x0, x1] =>
    ⌜x0 = esPtr ∧ x1 = ekPtr ∧ x8 = sretPtr ∧
      esPtr.toNat + 2080 ≤ 2 ^ 64 ∧ ekPtr.toNat + 1152 ≤ 2 ^ 64 ∧ sretPtr.toNat + 128 ≤ 2 ^ 64⌝ ∗
    ptsTo esPtr .full esVec.toList ∗ ptsTo ekPtr .full ekVec.toList ∗ ptsToUninit sretPtr 128
  | _, _, _ => ⌜False⌝

private def encaps2Post (K : MlKem) :
    (BitVec 64 × BitVec 64 × BitVec 64 × List.Vector (BitVec 8) 2080 × List.Vector (BitVec 8) 1152) →
    BitVec 64 → List (BitVec 64) → SepProp
  | (esPtr, ekPtr, sretPtr, esVec, ekVec), _, _ =>
    ptsTo esPtr .full esVec.toList ∗ ptsTo ekPtr .full ekVec.toList ∗
    ptsTo sretPtr .full (K.encaps2 esVec ekVec).toList

private def deallocPre (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) :
    (BitVec 64 × Nat × Nat × Nat) → List (BitVec 64) → SepProp
  | (ptr, req, pa', sa'), [x0, _, _] =>
    ⌜x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap pa' sa'
  | _, _ => ⌜False⌝

private def deallocPost (heap : Nat → Nat → SepProp) :
    (BitVec 64 × Nat × Nat × Nat) → List (BitVec 64) → List (BitVec 64) → SepProp
  | (_, _, pa', sa'), _, _ => heap pa' sa'

private def concat3Pre (heap : Nat → Nat → SepProp) :
    (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
      List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × Nat × Nat) →
    List (BitVec 64) → SepProp
  | (sret, slicesPtr, p0, p1, p2, s0, s1, s2, pa', sa'), [x0, x1, x2] =>
    ⌜x0 = sret ∧ x1 = slicesPtr ∧ x2 = 3#64 ∧
      sret.toNat + 24 ≤ 2 ^ 64 ∧ slicesPtr.toNat + 48 ≤ 2 ^ 64 ∧
      p0.toNat + s0.length ≤ 2 ^ 64 ∧ p1.toNat + s1.length ≤ 2 ^ 64 ∧
      p2.toNat + s2.length ≤ 2 ^ 64 ∧
      s0.length + s1.length + s2.length ≤ MAX_MALLOC_REQ ∧
      optAllocPhysCost (s0.length + s1.length + s2.length) ≤ pa' ∧
      optAllocSlotsCost (s0.length + s1.length + s2.length) ≤ sa'⌝ ∗
    ptsToUninit sret 24 ∗
    ptsToU64 slicesPtr .full p0 ∗
    ptsToU64 (slicesPtr + 8#64) .full (BitVec.ofNat 64 s0.length) ∗
    ptsToU64 (slicesPtr + 16#64) .full p1 ∗
    ptsToU64 (slicesPtr + 24#64) .full (BitVec.ofNat 64 s1.length) ∗
    ptsToU64 (slicesPtr + 32#64) .full p2 ∗
    ptsToU64 (slicesPtr + 40#64) .full (BitVec.ofNat 64 s2.length) ∗
    ptsTo p0 .discarded s0 ∗ ptsTo p1 .full s1 ∗ ptsTo p2 .full s2 ∗ heap pa' sa'
  | _, _ => ⌜False⌝

private def concat3Post (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) :
    (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
      List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × Nat × Nat) →
    List (BitVec 64) → List (BitVec 64) → SepProp
  | (sret, slicesPtr, p0, p1, p2, s0, s1, s2, pa', sa'), _, _ =>
    SpqrByteVecOwn block sret .full (s0 ++ s1 ++ s2) ∗
    ptsToU64 slicesPtr .full p0 ∗
    ptsToU64 (slicesPtr + 8#64) .full (BitVec.ofNat 64 s0.length) ∗
    ptsToU64 (slicesPtr + 16#64) .full p1 ∗
    ptsToU64 (slicesPtr + 24#64) .full (BitVec.ofNat 64 s1.length) ∗
    ptsToU64 (slicesPtr + 32#64) .full p2 ∗
    ptsToU64 (slicesPtr + 40#64) .full (BitVec.ofNat 64 s2.length) ∗
    ptsTo p0 .discarded s0 ∗ ptsTo p1 .full s1 ∗ ptsTo p2 .full s2 ∗
    heap (pa' - optAllocPhysCost (s0.length + s1.length + s2.length))
      (sa' - optAllocSlotsCost (s0.length + s1.length + s2.length))

private def hmacPre (heap : Nat → Nat → SepProp) (hmacPhys hmacSlots : Nat) :
    (BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 8) × Nat × Nat) →
    BitVec 64 → List (BitVec 64) → SepProp
  | (sretPtr, keyPtr, dataPtr, key, data, pa', sa'), x8, [x0, x1, x2, x3, x4, x5, x6] =>
    ⌜x0.truncate 8 = 0#8 ∧
      x1 = keyPtr ∧ x2 = BitVec.ofNat 64 key.length ∧
      x3 = dataPtr ∧ x4 = BitVec.ofNat 64 data.length ∧
      x5.truncate 8 = 1#8 ∧ x6 = 32#64 ∧ x8 = sretPtr ∧
      key.length < 2 ^ 32 ∧ data.length < 2 ^ 32 ∧
      keyPtr.toNat + key.length ≤ 2 ^ 64 ∧ dataPtr.toNat + data.length ≤ 2 ^ 64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      hmacPhys ≤ pa' ∧ hmacSlots ≤ sa'⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo keyPtr .full key ∗ ptsTo dataPtr .full data ∗ heap pa' sa'
  | _, _, _ => ⌜False⌝

private def hmacPost (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (hmacPhys hmacSlots : Nat) :
    (BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 8) × Nat × Nat) →
    BitVec 64 → List (BitVec 64) → SepProp
  | (sretPtr, keyPtr, dataPtr, key, data, pa', sa'), _, _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜pa' - hmacPhys ≤ physAfter ∧ sa' - hmacSlots ≤ slotsAfter⌝ ∗
      SpqrByteVecOwn block sretPtr .full ((CryptoGames.HMAC.hmacWith F key data).take 32) ∗
      ptsTo keyPtr .full key ∗ ptsTo dataPtr .full data ∗ heap physAfter slotsAfter

private def reserveFreshPre (heap : Nat → Nat → SepProp) :
    (BitVec 64 × BitVec 64 × Nat × Nat) → List (BitVec 64) → SepProp
  | (hdrPtr, oldPtr, pa', sa'), [x0, x1, x2, x3, x4] =>
    ⌜x0 = hdrPtr ∧ hdrPtr.toNat + 16 ≤ 2 ^ 64 ∧
      x3 = 1#64 ∧ x4 = 1#64 ∧ 1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧
      1 * rawVecGrowCapGen 1 0 (x1.toNat + x2.toNat) ≤ MAX_MALLOC_REQ ∧
      mallocPhysCost (1 * rawVecGrowCapGen 1 0 (x1.toNat + x2.toNat)) ≤ pa' ∧
      mallocSlotsCost (1 * rawVecGrowCapGen 1 0 (x1.toNat + x2.toNat)) ≤ sa'⌝ ∗
    ptsToU64 hdrPtr .full 0#64 ∗ ptsToU64 (hdrPtr + 8#64) .full oldPtr ∗ heap pa' sa'
  | _, _ => ⌜False⌝

private def reserveFreshPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) :
    (BitVec 64 × BitVec 64 × Nat × Nat) → List (BitVec 64) → List (BitVec 64) → SepProp
  | (hdrPtr, _, pa', sa'), [_, x1, x2, _, _], _ =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + 1 * rawVecGrowCapGen 1 0 (x1.toNat + x2.toNat) ≤ USER_VA_LIMIT ∧
        newPtr.toNat + 1 * rawVecGrowCapGen 1 0 (x1.toNat + x2.toNat) ≤ 2 ^ 64⌝ ∗
      ptsToU64 hdrPtr .full (BitVec.ofNat 64 (rawVecGrowCapGen 1 0 (x1.toNat + x2.toNat))) ∗
      ptsToU64 (hdrPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr (1 * rawVecGrowCapGen 1 0 (x1.toNat + x2.toNat)) ∗
      block newPtr (1 * rawVecGrowCapGen 1 0 (x1.toNat + x2.toNat)) ∗
      heap (pa' - mallocPhysCost (1 * rawVecGrowCapGen 1 0 (x1.toNat + x2.toNat)))
        (sa' - mallocSlotsCost (1 * rawVecGrowCapGen 1 0 (x1.toNat + x2.toNat)))
  | _, _, _ => ⌜False⌝

private def reserveGrowPre (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) :
    (BitVec 64 × BitVec 64 × Nat × List (BitVec 8) × Nat × Nat) → List (BitVec 64) → SepProp
  | (hdrPtr, oldPtr, oldCap, bs, pa', sa'), [x0, x1, x2, x3, x4] =>
    ⌜x0 = hdrPtr ∧ hdrPtr.toNat + 16 ≤ 2 ^ 64 ∧
      x3 = 1#64 ∧ x4 = 1#64 ∧ 1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧
      1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldCap ∧
      1 * rawVecGrowCapGen 1 oldCap (x1.toNat + x2.toNat) ≤ MAX_MALLOC_REQ ∧
      reallocPhysCost (1 * rawVecGrowCapGen 1 oldCap (x1.toNat + x2.toNat)) ≤ pa' ∧
      reallocSlotsCost (1 * rawVecGrowCapGen 1 oldCap (x1.toNat + x2.toNat)) ≤ sa'⌝ ∗
    ptsToU64 hdrPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (hdrPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗
    block oldPtr oldCap ∗ heap pa' sa'
  | _, _ => ⌜False⌝

private def reserveGrowPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) :
    (BitVec 64 × BitVec 64 × Nat × List (BitVec 8) × Nat × Nat) →
    List (BitVec 64) → List (BitVec 64) → SepProp
  | (hdrPtr, _, oldCap, bs, pa', sa'), [_, x1, x2, _, _], _ =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + 1 * rawVecGrowCapGen 1 oldCap (x1.toNat + x2.toNat) ≤ USER_VA_LIMIT ∧
        newPtr.toNat + 1 * rawVecGrowCapGen 1 oldCap (x1.toNat + x2.toNat) ≤ 2 ^ 64⌝ ∗
      ptsToU64 hdrPtr .full (BitVec.ofNat 64 (rawVecGrowCapGen 1 oldCap (x1.toNat + x2.toNat))) ∗
      ptsToU64 (hdrPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length)
        (1 * rawVecGrowCapGen 1 oldCap (x1.toNat + x2.toNat) - bs.length) ∗
      block newPtr (1 * rawVecGrowCapGen 1 oldCap (x1.toNat + x2.toNat)) ∗
      heap (pa' - reallocPhysCost (1 * rawVecGrowCapGen 1 oldCap (x1.toNat + x2.toNat)) +
          VerifiedLibraries.Mallocng.Pure.freePhysRefund oldCap)
        (sa' - reallocSlotsCost (1 * rawVecGrowCapGen 1 oldCap (x1.toNat + x2.toNat)))
  | _, _, _ => ⌜False⌝

private def sendCt2Ext (F : ShaCompress) (K : MlKem) (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (hmacPhys hmacSlots : Nat) : Arm64EnvCtx :=
  (((((((((Arm64EnvCtx.empty (sendCt2SymAddr pl) spqrUcSendCt2_ccTable).withCall 1 1
      (mkV4GprSpec 1 0 0 (fun _ => emp) (fun _ _ => emp)))
    |>.withCallFam 2 2 (fun p => mkV4GprSpec 2 2 1 (allocPre heap p) (allocPost heap block p)))
    |>.withCallFam 3 3 (fun bs => mkV4GprSpec 3 3 1 (memcpyPre bs) (memcpyPost bs)))
    |>.withCallFam 4 4 (fun p => mkV4SretSpec 4 2 (encaps2Pre p) (encaps2Post K p)))
    |>.withCallFam 5 5 (fun p => mkV4GprSpec 5 3 0 (deallocPre heap block p) (deallocPost heap p)))
    |>.withCallFam 7 3 (fun p => mkV4GprSpec 3 3 1 (concat3Pre heap p) (concat3Post heap block p)))
    |>.withCallFam 8 6 (fun p => mkV4SretSpec 6 7 (hmacPre heap hmacPhys hmacSlots p)
      (hmacPost F heap block hmacPhys hmacSlots p)))
    |>.withCallFam 16 8 (fun p => mkV4GprSpec 8 5 0 (reserveFreshPre heap p) (reserveFreshPost heap block p)))
    |>.withCallFam 16 8 (fun p => mkV4GprSpec 8 5 0 (reserveGrowPre heap block p) (reserveGrowPost heap block p))

private def sendCt2Prog : MidProg :=
  MidProg.add MidProg.empty 100 {
    fn := spqrUcSendCt2_l2
    cc := 0
    abPred := FrameChunksAbLayout spqrUcSendCt2_hints.frameSize spqrUcSendCt2_hints.chunks
  }

private theorem sendCt2Ext_symAddr (F : ShaCompress) (K : MlKem) (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (hp hs : Nat) :
    (sendCt2Ext F K pl heap block hp hs).symAddr = sendCt2SymAddr pl := rfl

private theorem sendCt2Ext_call_shim {F : ShaCompress} {K : MlKem} {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} {hp hs : Nat} :
    (sendCt2Ext F K pl heap block hp hs).calls 1 1 (mkV4GprSpec 1 0 0 (fun _ => emp) (fun _ _ => emp)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
      (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
        (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ 1 1 _))))))))

private theorem sendCt2Ext_call_alloc {F : ShaCompress} {K : MlKem} {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} {hp hs : Nat} (pa' sa' : Nat) :
    (sendCt2Ext F K pl heap block hp hs).calls 2 2
      (mkV4GprSpec 2 2 1 (allocPre heap (pa', sa')) (allocPost heap block (pa', sa'))) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
      (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 2 2 _ (pa', sa'))))))))

private theorem sendCt2Ext_call_memcpy {F : ShaCompress} {K : MlKem} {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} {hp hs : Nat} (bs : List (BitVec 8)) :
    (sendCt2Ext F K pl heap block hp hs).calls 3 3 (mkV4GprSpec 3 3 1 (memcpyPre bs) (memcpyPost bs)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
      (Arm64EnvCtx.withCallFam_self _ 3 3 _ bs))))))

private theorem sendCt2Ext_call_encaps2 {F : ShaCompress} {K : MlKem} {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} {hp hs : Nat}
    (esPtr ekPtr sretPtr : BitVec 64) (esVec : List.Vector (BitVec 8) 2080) (ekVec : List.Vector (BitVec 8) 1152) :
    (sendCt2Ext F K pl heap block hp hs).calls 4 4
      (mkV4SretSpec 4 2 (encaps2Pre (esPtr, ekPtr, sretPtr, esVec, ekVec))
        (encaps2Post K (esPtr, ekPtr, sretPtr, esVec, ekVec))) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
      (Arm64EnvCtx.withCallFam_self _ 4 4 _ (esPtr, ekPtr, sretPtr, esVec, ekVec))))))

private theorem sendCt2Ext_call_dealloc {F : ShaCompress} {K : MlKem} {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} {hp hs : Nat}
    (ptr : BitVec 64) (req pa' sa' : Nat) :
    (sendCt2Ext F K pl heap block hp hs).calls 5 5
      (mkV4GprSpec 5 3 0 (deallocPre heap block (ptr, req, pa', sa')) (deallocPost heap (ptr, req, pa', sa'))) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 5 5 _ (ptr, req, pa', sa')))))

private theorem sendCt2Ext_call_concat3 {F : ShaCompress} {K : MlKem} {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} {hp hs : Nat}
    (sret slicesPtr p0 p1 p2 : BitVec 64) (s0 s1 s2 : List (BitVec 8)) (pa' sa' : Nat) :
    (sendCt2Ext F K pl heap block hp hs).calls 7 3
      (mkV4GprSpec 3 3 1 (concat3Pre heap (sret, slicesPtr, p0, p1, p2, s0, s1, s2, pa', sa'))
        (concat3Post heap block (sret, slicesPtr, p0, p1, p2, s0, s1, s2, pa', sa'))) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ 7 3 _ (sret, slicesPtr, p0, p1, p2, s0, s1, s2, pa', sa'))))

private theorem sendCt2Ext_call_hmac {F : ShaCompress} {K : MlKem} {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} {hp hs : Nat}
    (sretPtr keyPtr dataPtr : BitVec 64) (key data : List (BitVec 8)) (pa' sa' : Nat) :
    (sendCt2Ext F K pl heap block hp hs).calls 8 6
      (mkV4SretSpec 6 7 (hmacPre heap hp hs (sretPtr, keyPtr, dataPtr, key, data, pa', sa'))
        (hmacPost F heap block hp hs (sretPtr, keyPtr, dataPtr, key, data, pa', sa'))) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ 8 6 _ (sretPtr, keyPtr, dataPtr, key, data, pa', sa')))

private theorem sendCt2Ext_call_resFresh {F : ShaCompress} {K : MlKem} {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} {hp hs : Nat}
    (hdrPtr oldPtr : BitVec 64) (pa' sa' : Nat) :
    (sendCt2Ext F K pl heap block hp hs).calls 16 8
      (mkV4GprSpec 8 5 0 (reserveFreshPre heap (hdrPtr, oldPtr, pa', sa'))
        (reserveFreshPost heap block (hdrPtr, oldPtr, pa', sa'))) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 16 8 _ (hdrPtr, oldPtr, pa', sa'))

private theorem sendCt2Ext_call_resGrow {F : ShaCompress} {K : MlKem} {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} {hp hs : Nat}
    (hdrPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (pa' sa' : Nat) :
    (sendCt2Ext F K pl heap block hp hs).calls 16 8
      (mkV4GprSpec 8 5 0 (reserveGrowPre heap block (hdrPtr, oldPtr, oldCap, bs, pa', sa'))
        (reserveGrowPost heap block (hdrPtr, oldPtr, oldCap, bs, pa', sa'))) :=
  Arm64EnvCtx.withCallFam_self _ 16 8 _ (hdrPtr, oldPtr, oldCap, bs, pa', sa')

private theorem sendCt2_linked {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m) :
    Arm64ProgLinked onExit ctx sendCt2Prog
      (sendCt2Ext F K pl m.Heap m.Block deps.hmacPhysNeed deps.hmacSlotsNeed)
      (sendCt2StackOf deps) .sysv := by
  have hcode : ctx ⊢ CodeAtomLoaded ct1SentEkRecvSendCt2Atom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hven : ctx ⊢ AtomLiveVeneersLoaded ct1SentEkRecvSendCt2Atom spqrUcSendCt2_hints pl := by
    have hvEmp : emp ⊢ AtomLiveVeneersLoaded ct1SentEkRecvSendCt2Atom spqrUcSendCt2_hints pl := by
      refine atomLiveVeneersLoaded_of_relocs fun r hr hk _ => ?_
      have hall : (ct1SentEkRecvSendCt2Atom.relocs.all fun x =>
          !(x.kind == .call26 || x.kind == .jump26) ||
            decide (x.offset ∈ [0x16c, 0x1ec, 0x1f0, 0x1fc, 0x214, 0x268, 0x26c, 0x278, 0x2b4,
              0x330, 0x354, 0x368, 0x3a4, 0x3b8, 0x3cc, 0x40c, 0x430, 0x444, 0x470, 0x47c, 0x488])) = true := by
        decide +kernel
      have hr' := List.all_eq_true.mp hall r hr
      have hck : (r.kind == .call26 || r.kind == .jump26) = true := by rcases hk with h | h <;> simp [h]
      simp only [hck, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hr'
      exact hpl.ven_send_ct2 r.offset hr'
    rw [← sepConj_emp ctx]
    exact Entails.trans (sepConj_mono_right ctx hvEmp) (by sep_cancel)
  have hExt : Arm64ExtSound onExit ctx
      (sendCt2Ext F K pl m.Heap m.Block deps.hmacPhysNeed deps.hmacSlotsNeed)
      (sendCt2StackOf deps) .sysv := by
    unfold sendCt2Ext
    have hExt0 := arm64ExtSound_empty (onExit := onExit) (ctx := ctx) (flavor := .sysv)
      (sendCt2SymAddr pl) spqrUcSendCt2_ccTable (sendCt2StackOf deps)
    have hExt1 := arm64ExtSound_withCall_abiCallOk_gpr (abiSpec := rustNoAllocShimSpec)
      (sym := 1) (ccId := 1) (nArgs := 0) (nRets := 0)
      (preFn := fun _ => emp) (postFn := fun _ _ => emp) hExt0
      (by rfl) (by change 0 ≤ 0; omega)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) deps.shim_ok
    have hExt2 := arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun (pa', sa') => rdlAllocSpec m.Heap m.Block pa' sa' deps.allocSN)
      (sym := 2) (ccId := 2) (nArgs := 2) (nRets := 1)
      (preFn := allocPre m.Heap) (postFn := allocPost m.Heap m.Block) hExt1
      (by rfl) (fun _ => by change deps.allocSN ≤ deps.allocSN; omega)
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun (pa', sa') => by exact deps.alloc_ok pa' sa')
    have hExt3 := arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun bs => memcpyUninitSpec .full bs)
      (sym := 3) (ccId := 3) (nArgs := 3) (nRets := 1)
      (preFn := memcpyPre) (postFn := memcpyPost) hExt2
      (by rfl) (fun _ => by change 0 ≤ 0; omega)
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun bs => by exact deps.memcpy_ok .full bs)
    have hExt4 := arm64ExtSound_withCallFam_sret
      (abiSpec := fun (esPtr, ekPtr, sretPtr, esVec, ekVec) =>
        mlKemEncaps2CallSpec K deps.encaps2SN esPtr ekPtr sretPtr .full .full esVec ekVec)
      (sym := 4) (ccId := 4) (nArgs := 2)
      (preFn := encaps2Pre) (postFn := encaps2Post K) hExt3
      (by rfl) (fun _ => by change deps.encaps2SN ≤ deps.encaps2SN; omega)
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun (esPtr, ekPtr, sretPtr, esVec, ekVec) => by exact deps.encaps2_ok esPtr ekPtr sretPtr .full .full esVec ekVec)
    have hExt5 := arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun (ptr, req, pa', sa') =>
        freeBlockNoRefundSpec m.Heap m.Block ptr req pa' sa' deps.deallocSN)
      (sym := 5) (ccId := 5) (nArgs := 3) (nRets := 0)
      (preFn := deallocPre m.Heap m.Block) (postFn := deallocPost m.Heap) hExt4
      (by rfl) (fun _ => by change deps.deallocSN ≤ deps.deallocSN; omega)
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun (ptr, req, pa', sa') => by exact deps.dealloc_no_refund_ok ptr req pa' sa')
    have hExt6 := arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun (sret, slicesPtr, p0, p1, p2, s0, s1, s2, pa', sa') =>
        sliceConcat3CallSpec m.Heap m.Block sret slicesPtr p0 p1 p2 .full .discarded .full .full s0 s1 s2 pa' sa' deps.concat3SN)
      (sym := 7) (ccId := 3) (nArgs := 3) (nRets := 1)
      (preFn := concat3Pre m.Heap) (postFn := concat3Post m.Heap m.Block) hExt5
      (by rfl) (fun _ => by change deps.concat3SN ≤ deps.concat3SN; omega)
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun (sret, slicesPtr, p0, p1, p2, s0, s1, s2, pa', sa') => by
        exact deps.slice_concat3_ok sret slicesPtr p0 p1 p2 .full .discarded .full .full s0 s1 s2 pa' sa')
    have hExt7 := arm64ExtSound_withCallFam_sret
      (abiSpec := fun (sretPtr, keyPtr, dataPtr, key, data, pa', sa') =>
        libcruxHmacSha256CallSpec F m.Heap m.Block sretPtr keyPtr dataPtr .full .full key data pa' sa'
          deps.hmacPhysNeed deps.hmacSlotsNeed deps.hmacSN)
      (sym := 8) (ccId := 6) (nArgs := 7)
      (preFn := hmacPre m.Heap deps.hmacPhysNeed deps.hmacSlotsNeed)
      (postFn := hmacPost F m.Heap m.Block deps.hmacPhysNeed deps.hmacSlotsNeed) hExt6
      (by rfl) (fun _ => by change deps.hmacSN ≤ deps.hmacSN; omega)
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun (sretPtr, keyPtr, dataPtr, key, data, pa', sa') => by
        exact deps.hmac_ok sretPtr keyPtr dataPtr .full .full key data pa' sa')
    have hExt8 := arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun (hdrPtr, oldPtr, pa', sa') =>
        doReserveFreshSpec m.Heap m.Block hdrPtr oldPtr 1 1 pa' sa' deps.allocSN)
      (sym := 16) (ccId := 8) (nArgs := 5) (nRets := 0)
      (preFn := reserveFreshPre m.Heap) (postFn := reserveFreshPost m.Heap m.Block) hExt7
      (by rfl) (fun _ => by
        change (doReserveFreshSpec m.Heap m.Block _ _ 1 1 _ _ deps.allocSN).stackNeed ≤
          max (112 + deps.allocSN) (112 + deps.reallocSN)
        dsimp [doReserveFreshSpec, RawVecBase.doReserveFreshUnifiedSpec]; omega)
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun (hdrPtr, oldPtr, pa', sa') => by exact deps.do_reserve_fresh_ok hpl hctx hdrPtr oldPtr 1 1 pa' sa')
    exact arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun (hdrPtr, oldPtr, oldCap, bs, pa', sa') =>
        doReserveGrowSpec m.Heap m.Block hdrPtr oldPtr 1 1 oldCap bs pa' sa' deps.reallocSN)
      (sym := 16) (ccId := 8) (nArgs := 5) (nRets := 0)
      (preFn := reserveGrowPre m.Heap m.Block) (postFn := reserveGrowPost m.Heap m.Block) hExt8
      (by rfl) (fun _ => by
        change (doReserveGrowSpec m.Heap m.Block _ _ 1 1 _ _ _ _ deps.reallocSN).stackNeed ≤
          max (112 + deps.allocSN) (112 + deps.reallocSN)
        dsimp [doReserveGrowSpec, RawVecBase.doReserveGrowUnifiedSpec]; omega)
      (fun _ _ => by dsimp [reserveGrowPre, doReserveGrowSpec]; simp only [Nat.one_mul]; exact Entails.rfl)
      (fun _ _ _ => by dsimp [reserveGrowPost, doReserveGrowSpec]; simp only [Nat.one_mul]; exact Entails.rfl)
      (fun (hdrPtr, oldPtr, oldCap, bs, pa', sa') => by
        exact deps.do_reserve_grow_ok hpl hctx hdrPtr oldPtr 1 1 oldCap bs pa' sa')
  let mcs := max (112 + deps.allocSN) (max (112 + deps.reallocSN)
    (max deps.deallocSN (max deps.encaps2SN (max deps.concat3SN deps.hmacSN))))
  refine (arm64ProgLinked_empty hExt).add (by rfl) fun envCtx hSymAddr _hInd _hCc hEnvCalls => ?_
  have hStackLe : ∀ d ∈ spqrUcSendCt2_hints.callees, sendCt2StackOf deps d.sym ≤ mcs := by
    intro d hd
    rcases (by simpa [spqrUcSendCt2_hints] using hd) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [sendCt2StackOf, mcs]; omega)
  have hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : ProofLib.V4.CallConv ProofLib.Arm64.V4.Arm64Loc)
      (sig : AtomSep.ABI.V2.CallSig) (spec : ProofLib.V4.V4CallSpec SepProp),
      desc ∈ spqrUcSendCt2_hints.callees →
      spqrUcSendCt2_ccTable.lookup desc.ccId = some calleeCc →
      ProofLib.Arm64.V4.callConvToCallSig? calleeCc (sendCt2StackOf deps desc.sym) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig spec)) := by
    intro desc calleeCc sig spec hd hLk hSig hCall
    have hid_concat : sliceConcatAtom.id =
        Generated.Spqr.rNvXs0_NtCshlmZ2E5RoO1_5alloc5sliceSRShINtB5_6ConcathE6concatCs9vWyNfiRYgx_4spqrAtomId := rfl
    have hid_reserve : spqrDoReserveAtom.id =
        Generated.Spqr.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs9vWyNfiRYgx_4spqrAtomId := rfl
    have hRes : pl.resolveTarget desc.target desc.addend =
        (sendCt2Ext F K pl m.Heap m.Block deps.hmacPhysNeed deps.hmacSlotsNeed).symAddr desc.sym ∧
        pl.isUndefWeakTarget desc.target = false ∧ desc.flavor = .sysv := by
      rcases (by simpa [spqrUcSendCt2_hints] using hd) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by simp [sendCt2Ext_symAddr, sendCt2SymAddr, rustNoAllocShimSym, rustAllocSym,
          extMlKemEncaps2Sym, rustDeallocSym, extLibcruxHmacSym, hid_concat, hid_reserve,
          spqrUcSendCt2_hints, LinkPlacement.resolveTarget, LinkPlacement.targetBase], rfl, rfl⟩
    exact ⟨hRes.2.1, hRes.1 ▸ hEnvCalls desc.sym desc.ccId calleeCc sig spec hLk (hRes.2.2 ▸ hSig) hCall⟩
  have hSyms : ∀ desc ∈ spqrUcSendCt2_hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by
    intro desc hd
    rw [hSymAddr, sendCt2Ext_symAddr]
    rcases (by simpa [spqrUcSendCt2_hints] using hd) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
        | (simp [sendCt2SymAddr, ctLabelAtom, spqrUcSendCt2_hints,
            LinkPlacement.resolveTarget, LinkPlacement.targetBase]; done)
        | (simp [sendCt2SymAddr, ctLabelAtom,
            LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rfl)
  have hDataRefs : ∀ desc ∈ spqrUcSendCt2_hints.dataRefs,
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by
    intro desc hd
    rw [hSymAddr, sendCt2Ext_symAddr]
    rcases (by simpa [spqrUcSendCt2_hints] using hd) with rfl
    simp [sendCt2SymAddr, extMaxLogLevelFilterSym, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  exact spqrUcSendCt2_lowerSoundWith_liveVeneers onExit pl ctx envCtx mcs (fun d => sendCt2StackOf deps d.sym)
    hcode hven hStackLe hCalls hSyms hDataRefs

/-! ## 4. Modular Phase Proofs (`B38` .. `B4`) -/

private def sendCt2Post (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr : BitVec 64) (self : Ct1SentEkReceived (spqrAuthApi F))
    (res : Ct2Sent (spqrAuthApi F) × List (BitVec 8) × List (BitVec 8))
    (dqLog : Dfrac) (logVal : BitVec 64) (pa sa : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp :=
  fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜pa - sendCt2PhysNeed deps self.ct1.length ≤ physAfter ∧
        sa - sendCt2SlotsNeed deps ≤ slotsAfter⌝ ∗
      SendCt2OutOwn m.Block outPtr .full res ∗
      ptsToUninit selfPtr 0x80 ∗
      m.Heap physAfter slotsAfter ∗
      LogFilterOff pl dqLog logVal

private abbrev sendCt2Bctx {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr : BitVec 64) (self : Ct1SentEkReceived (spqrAuthApi F))
    (res : Ct2Sent (spqrAuthApi F) × List (BitVec 8) × List (BitVec 8))
    (dqLog : Dfrac) (logVal : BitVec 64) (pa sa : Nat) (ab : AllocaId → BitVec 64) :
    MidBlockCtx arm64V4Arch .erased where
  prog := sendCt2Prog
  ext := sendCt2Ext F K pl m.Heap m.Block deps.hmacPhysNeed deps.hmacSlotsNeed
  cfg := {}
  onExit := fun o _ => onExit o
  fn := spqrUcSendCt2_l2
  ab := ab
  post := fun rets =>
    |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep spqrUcSendCt2_l2.allocas ab ∗
      ProofLib.Arm64.V4.Bridges.matchGprList 0 rets
        (sendCt2Post F K deps outPtr selfPtr self res dqLog logVal pa sa [outPtr, selfPtr]))

/-- Phase B34–B38: drop `esBuf` and `ekBuf`, reclaim stack alloca, and return. -/
private theorem sendCt2_b34 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr : BitVec 64) (self : Ct1SentEkReceived (spqrAuthApi F))
    (res : Ct2Sent (spqrAuthApi F) × List (BitVec 8) × List (BitVec 8))
    (dqLog : Dfrac) (logVal : BitVec 64) (pa sa : Nat) (ab : AllocaId → BitVec 64)
    (hab_bnd : (ab 0).toNat + 240 ≤ 2 ^ 64) (hlog_le : logVal.toNat ≤ 1)
    (esCap ekCap : Nat) (esBuf ekBuf : BitVec 64)
    (hes_le : self.es.length ≤ esCap) (hes_cap : esCap < 2 ^ 63) (hes_ne : esBuf ≠ 0#64)
    (hek_le : self.ek.length ≤ ekCap) (hek_cap : ekCap < 2 ^ 63) (hek_ne : ekBuf ≠ 0#64)
    (paF saF : Nat) (hpaF : pa - sendCt2PhysNeed deps self.ct1.length ≤ paF)
    (hsaF : sa - sendCt2SlotsNeed deps ≤ saF) :
    (SendCt2OutOwn m.Block outPtr .full res ∗ ptsToUninit selfPtr 128 ∗
      ptsTo esBuf .full self.es ∗ ByteVecTail m.Block esCap esBuf self.es.length ∗
      ptsTo ekBuf .full self.ek ∗ ByteVecTail m.Block ekCap ekBuf self.ek.length ∗
      m.Heap paF saF ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗
      ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 esCap) ∗
      ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 ekCap) ∗
      ptsToUninit (ab 0 + 24#64) 216 ∗ ctx ∗
      ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢
    (sendCt2Bctx deps outPtr selfPtr self res dqLog logVal pa sa ab).wpBlk 34
      [.int .w64 esBuf, .int .w64 ekBuf] := by
  have hB38 :
      (SendCt2OutOwn m.Block outPtr .full res ∗ ptsToUninit selfPtr 128 ∗
        m.Heap paF saF ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗
        ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 esCap) ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 ekCap) ∗
        ptsToUninit (ab 0 + 24#64) 216 ∗ ctx ∗
        ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢
      (sendCt2Bctx deps outPtr selfPtr self res dqLog logVal pa sa ab).wpBlk 38 [] := by
    prog_enter; prog_term
    change _ ⊢ |==> ((⌜(ab 0).toNat + 240 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 240 ∗ emp) ∗
      ProofLib.Arm64.V4.Bridges.matchGprList 0 []
        (sendCt2Post F K deps outPtr selfPtr self res dqLog logVal pa sa [outPtr, selfPtr]))
    have hrecl_ab : (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 esCap) ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 ekCap) ∗ ptsToUninit (ab 0 + 24#64) 216) ⊢
        |==> ptsToUninit (ab 0) 240 := by
      have h12 := ProofLib.Arm64.V5.bupd_sep_pair
        (bupd_reclaim_u64_8 (ab 0 + 8#64) (BitVec.ofNat 64 esCap))
        (bupd_reclaim_u64_8 (ab 0 + 16#64) (BitVec.ofNat 64 ekCap))
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 esCap) ∗
         ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 ekCap)) ∗
        (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 24#64) 216)) ?_
      refine Entails.trans (sepConj_mono_left _ h12) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
      have h01 := ptsToUninit_merge_pair (a := ab 0) (m := 8) (n := 8)
      have h02 := ptsToUninit_merge_pair (a := ab 0) (m := 16) (n := 8)
      have h03 := ptsToUninit_merge_pair (a := ab 0) (m := 24) (n := 216)
      exact Entails.trans (by sep_perm : _ ⊢ ((ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8) ∗
          ptsToUninit (ab 0 + 16#64) 8) ∗ ptsToUninit (ab 0 + 24#64) 216)
        (Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono_left _ h01) h02)) h03)
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 esCap) ∗
       ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 ekCap) ∗ ptsToUninit (ab 0 + 24#64) 216) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hrecl_ab) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    dsimp only [sendCt2Post, ProofLib.Arm64.V4.Bridges.matchGprList, LogFilterOff]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToUninit (ab 0) 240 ∗
      (ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗
       (SendCt2OutOwn m.Block outPtr .full res ∗ ptsToUninit selfPtr 128 ∗ m.Heap paF saF ∗ ctx ∗
        ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel))) ?_
    refine sepConj_mono (pure_sepConj_intro_left hab_bnd (by rw [sepConj_emp]; exact Entails.rfl)) ?_
    refine Entails.trans ?_ (sepExists_intro _ paF)
    refine Entails.trans ?_ (sepExists_intro _ saF)
    refine Entails.trans ?_ (pure_sepConj_intro_left ⟨hpaF, hsaF⟩ Entails.rfl)
    exact Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left hlog_le Entails.rfl)) (by sep_cancel)
  have hB36 :
      (SendCt2OutOwn m.Block outPtr .full res ∗ ptsToUninit selfPtr 128 ∗
        ptsTo ekBuf .full self.ek ∗ ByteVecTail m.Block ekCap ekBuf self.ek.length ∗
        m.Heap paF saF ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗
        ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 esCap) ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 ekCap) ∗
        ptsToUninit (ab 0 + 24#64) 216 ∗ ctx ∗
        ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢
      (sendCt2Bctx deps outPtr selfPtr self res dqLog logVal pa sa ab).wpBlk 36 [.int .w64 ekBuf] := by
    prog_enter; prog_steps_block
    by_cases hek0 : BitVec.ofNat 64 ekCap = 0#64
    · rw [ite_eq_left (by simp [hek0])]
      have hc0 := cap_eq_zero_of_bv hek_cap hek0
      subst hc0
      refine Entails.trans (by sep_perm : _ ⊢ (ptsTo ekBuf .full self.ek ∗ ByteVecTail m.Block 0 ekBuf self.ek.length) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (byteVecTail_zero (block := m.Block) hek_le)) ?_
      exact Entails.trans (by sep_perm) hB38
    · rw [ite_eq_right (by simp [beq_false_of_ne hek0])]
      have hcnz : ekCap ≠ 0 := by rintro rfl; exact hek0 rfl
      prog_enter; prog_steps_block
      refine Entails.trans (by sep_perm : _ ⊢ (ptsTo ekBuf .full self.ek ∗ ByteVecTail m.Block ekCap ekBuf self.ek.length) ∗ _) ?_
      refine elim_bupd_wpOps_sep_l (byteVecTail_reclaim m hcnz hek_le hek_cap) ?_
      prog_ext_call! (sendCt2Ext_call_dealloc ekBuf ekCap paF saF) => _
      prog_term; exact Entails.trans (by sep_perm) hB38
  prog_enter; prog_steps_block
  by_cases hes0 : BitVec.ofNat 64 esCap = 0#64
  · rw [ite_eq_left (by simp [hes0])]
    have hc0 := cap_eq_zero_of_bv hes_cap hes0
    subst hc0
    refine Entails.trans (by sep_perm : _ ⊢ (ptsTo esBuf .full self.es ∗ ByteVecTail m.Block 0 esBuf self.es.length) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (byteVecTail_zero (block := m.Block) hes_le)) ?_
    exact Entails.trans (by sep_perm) hB36
  · rw [ite_eq_right (by simp [beq_false_of_ne hes0])]
    have hcnz : esCap ≠ 0 := by rintro rfl; exact hes0 rfl
    prog_enter; prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢ (ptsTo esBuf .full self.es ∗ ByteVecTail m.Block esCap esBuf self.es.length) ∗ _) ?_
    refine elim_bupd_wpOps_sep_l (byteVecTail_reclaim m hcnz hes_le hes_cap) ?_
    prog_ext_call! (sendCt2Ext_call_dealloc esBuf esCap paF saF) => _
    prog_term; exact Entails.trans (by sep_perm) hB36

/-- Phase B32–B33: pack `outPtr`, reclaim `selfPtr` and `ab 0 + 24..240`, drop `ct1Buf'`, jump to B34. -/
private theorem sendCt2_b32 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr : BitVec 64) (self : Ct1SentEkReceived (spqrAuthApi F))
    (res : Ct2Sent (spqrAuthApi F) × List (BitVec 8) × List (BitVec 8))
    (dqLog : Dfrac) (logVal : BitVec 64) (pa sa : Nat) (ab : AllocaId → BitVec 64)
    (hab_bnd : (ab 0).toNat + 240 ≤ 2 ^ 64) (hout_bnd : outPtr.toNat + 0x68 ≤ 2 ^ 64)
    (hlog_le : logVal.toNat ≤ 1)
    (esVec : List.Vector (BitVec 8) 2080) (ekVec : List.Vector (BitVec 8) 1152)
    (hres_eq : res = ({ auth := self.auth, epoch := self.epoch }, (K.encaps2 esVec ekVec).toList,
      (CryptoGames.HMAC.hmacWith F self.auth.macKey
        (Authenticator.ctLabel ++ toBEBytes 8 self.epoch ++ (self.ct1 ++ (K.encaps2 esVec ekVec).toList))).take 32))
    (rkCap mkCap esCap ekCap ct1Cap ct1Cap' miCap : Nat)
    (rkBuf mkBuf esBuf ekBuf ct1Buf ct1Buf' ct2Buf miBuf : BitVec 64)
    (hrk_le : self.auth.rootKey.length ≤ rkCap) (hrk_cap : rkCap < 2 ^ 63) (hrk_ne : rkBuf ≠ 0#64) (hrk_buf : rkBuf.toNat + rkCap ≤ 2 ^ 64)
    (hmk_le : self.auth.macKey.length ≤ mkCap) (hmk_cap : mkCap < 2 ^ 63) (hmk_ne : mkBuf ≠ 0#64) (hmk_buf : mkBuf.toNat + mkCap ≤ 2 ^ 64)
    (hes_le : self.es.length ≤ esCap) (hes_cap : esCap < 2 ^ 63) (hes_ne : esBuf ≠ 0#64)
    (hek_le : self.ek.length ≤ ekCap) (hek_cap : ekCap < 2 ^ 63) (hek_ne : ekBuf ≠ 0#64)
    (hcap'_ge : self.ct1.length + 128 ≤ ct1Cap') (hcap'_63 : ct1Cap' < 2 ^ 63) (hbuf'_ne : ct1Buf' ≠ 0#64)
    (hct2_ne : ct2Buf ≠ 0#64) (hct2_bnd : ct2Buf.toNat + 128 ≤ 2 ^ 64)
    (pa5 sa5 : Nat) (hpa5_ge : pa - sendCt2PhysNeed deps self.ct1.length ≤ pa5)
    (hsa5_ge : sa - sendCt2SlotsNeed deps ≤ sa5) :
    let ct2 := (K.encaps2 esVec ekVec).toList
    let macIn := Authenticator.ctLabel ++ toBEBytes 8 self.epoch ++ (self.ct1 ++ ct2)
    (ptsToUninit outPtr 104 ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 rkCap) ∗ ptsToU64 (selfPtr + 8#64) .full rkBuf ∗
      ptsToU64 (selfPtr + 16#64) .full (BitVec.ofNat 64 self.auth.rootKey.length) ∗
      ptsToU64 (selfPtr + 24#64) .full (BitVec.ofNat 64 mkCap) ∗
      ptsTo rkBuf .full self.auth.rootKey ∗ ByteVecTail m.Block rkCap rkBuf self.auth.rootKey.length ∗
      ptsTo mkBuf .full self.auth.macKey ∗ ByteVecTail m.Block mkCap mkBuf self.auth.macKey.length ∗
      ptsToU64 (selfPtr + 32#64) .full mkBuf ∗ ptsToU64 (selfPtr + 40#64) .full (BitVec.ofNat 64 self.auth.macKey.length) ∗
      ptsToU64 (selfPtr + 48#64) .full (BitVec.ofNat 64 esCap) ∗ ptsToU64 (selfPtr + 56#64) .full esBuf ∗
      ptsToU64 (selfPtr + 64#64) .full (BitVec.ofNat 64 self.es.length) ∗ ptsToU64 (selfPtr + 72#64) .full (BitVec.ofNat 64 ekCap) ∗
      ptsToU64 (selfPtr + 80#64) .full ekBuf ∗ ptsToU64 (selfPtr + 88#64) .full (BitVec.ofNat 64 self.ek.length) ∗
      ptsTo (selfPtr + 96#64) .full (leBytes128 (ct1Buf ++ BitVec.ofNat 64 ct1Cap)) ∗
      ptsToU64 (selfPtr + 112#64) .full (BitVec.ofNat 64 self.ct1.length) ∗ ptsToU64 (selfPtr + 120#64) .full self.epoch ∗
      ptsTo esBuf .full self.es ∗ ByteVecTail m.Block esCap esBuf self.es.length ∗
      ptsTo ekBuf .full self.ek ∗ ByteVecTail m.Block ekCap ekBuf self.ek.length ∗
      ptsTo ct1Buf' .full (self.ct1 ++ ct2) ∗
      ptsToUninit (ct1Buf' + BitVec.ofNat 64 (self.ct1.length + 128)) (ct1Cap' - (self.ct1.length + 128)) ∗
      m.Block ct1Buf' ct1Cap' ∗
      ptsTo ct2Buf .full ct2 ∗ m.Block ct2Buf 128 ∗
      ptsToUninit (ab 0) 8 ∗
      ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 esCap) ∗
      ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 ekCap) ∗
      ptsToU64 (ab 0 + 24#64) .full self.epoch ∗
      ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 ct1Cap') ∗
      ptsToU64 (ab 0 + 40#64) .full ct1Buf' ∗
      ptsToU64 (ab 0 + 48#64) .full (BitVec.ofNat 64 self.ct1.length) ∗
      ptsToUninit (ab 0 + 56#64) 8 ∗
      SpqrByteVecOwn m.Block (ab 0 + 64#64) .full ((CryptoGames.HMAC.hmacWith F self.auth.macKey macIn).take 32) ∗
      ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 (toBEBytes 8 self.epoch).length) ∗
      ptsToU64 (ab 0 + 96#64) .full ct1Buf' ∗
      ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 (self.ct1 ++ ct2).length) ∗
      ptsToUninit (ab 0 + 112#64) 80 ∗
      ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 miCap) ∗
      ptsToU64 (ab 0 + 200#64) .full miBuf ∗
      ptsToU64 (ab 0 + 208#64) .full (BitVec.ofNat 64 macIn.length) ∗
      ptsTo (ab 0 + 216#64) .full (toBEBytes 8 self.epoch) ∗
      ptsToUninit (ab 0 + 224#64) 16 ∗
      m.Heap pa5 sa5 ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗ ctx ∗
      ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢
    (sendCt2Bctx deps outPtr selfPtr self res dqLog logVal pa sa ab).wpBlk 32
      [.int .w64 esBuf, .int .w64 ekBuf, .int .w64 mkBuf,
       .int .w64 (BitVec.ofNat 64 self.auth.macKey.length), .int .w64 ct2Buf,
       .int .w64 outPtr, .int .w64 selfPtr, .int .w64 ct1Buf'] := by
  intro ct2 macIn
  have hct2_len : ct2.length = 128 := by simp [ct2]
  have hbe8_len : (toBEBytes 8 self.epoch).length = 8 := by simp [toBEBytes]
  refine Entails.trans (by sep_perm : _ ⊢
    SpqrByteVecOwn m.Block (ab 0 + 64#64) .full ((CryptoGames.HMAC.hmacWith F self.auth.macKey macIn).take 32) ∗ _) ?_
  refine spqrByteVecOwn_unpack_l fun macCap macBuf _ hmac_le hmac_cap hmac_ne hmac_buf => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_104_split_b32 outPtr]
  have hself0 := ptsToU64_pair_le128 selfPtr (BitVec.ofNat 64 rkCap) rkBuf
  have hself16 := ptsToU64_pair_le128_at selfPtr 16#64 (BitVec.ofNat 64 self.auth.rootKey.length) (BitVec.ofNat 64 mkCap)
  have hab64 := ptsToU64_pair_le128_at (ab 0) 64#64 (BitVec.ofNat 64 macCap) macBuf
  refine Entails.trans (by sep_rw [hself0, hself16, hab64]; exact Entails.rfl) ?_
  prog_enter; prog_steps_block
  have hct1'_nz : (BitVec.ofNat 64 ct1Cap' == 0#64) = false := by
    refine beq_false_of_ne fun h => by have := cap_eq_zero_of_bv hcap'_63 h; omega
  refine entails_ite_false (by simp [hct1'_nz]) ?_
  prog_enter; prog_steps_block
  -- Reclaim selfPtr[0..128) and ab 0 + 24..240
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo selfPtr .full (leBytes128 (rkBuf ++ BitVec.ofNat 64 rkCap)) ∗
     ptsTo (selfPtr + 16#64) .full (leBytes128 (BitVec.ofNat 64 mkCap ++ BitVec.ofNat 64 self.auth.rootKey.length)) ∗
     ptsToU64 (selfPtr + 32#64) .full mkBuf ∗ ptsToU64 (selfPtr + 40#64) .full (BitVec.ofNat 64 self.auth.macKey.length) ∗
     ptsToU64 (selfPtr + 48#64) .full (BitVec.ofNat 64 esCap) ∗ ptsToU64 (selfPtr + 56#64) .full esBuf ∗
     ptsToU64 (selfPtr + 64#64) .full (BitVec.ofNat 64 self.es.length) ∗ ptsToU64 (selfPtr + 72#64) .full (BitVec.ofNat 64 ekCap) ∗
     ptsToU64 (selfPtr + 80#64) .full ekBuf ∗ ptsToU64 (selfPtr + 88#64) .full (BitVec.ofNat 64 self.ek.length) ∗
     ptsTo (selfPtr + 96#64) .full (leBytes128 (ct1Buf ++ BitVec.ofNat 64 ct1Cap)) ∗
     ptsToU64 (selfPtr + 112#64) .full (BitVec.ofNat 64 self.ct1.length) ∗ ptsToU64 (selfPtr + 120#64) .full self.epoch) ∗ _) ?_
  refine elim_bupd_wpOps_sep_l (bupd_reclaim_self128 selfPtr _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 (ab 0 + 24#64) .full self.epoch ∗
     ptsToU64 ((ab 0 + 24#64) + 8#64) .full (BitVec.ofNat 64 ct1Cap') ∗
     ptsToU64 ((ab 0 + 24#64) + 16#64) .full ct1Buf' ∗
     ptsToU64 ((ab 0 + 24#64) + 24#64) .full (BitVec.ofNat 64 self.ct1.length) ∗
     ptsToUninit ((ab 0 + 24#64) + 32#64) 8 ∗
     ptsTo ((ab 0 + 24#64) + 40#64) .full (leBytes128 (macBuf ++ BitVec.ofNat 64 macCap)) ∗
     ptsToU64 ((ab 0 + 24#64) + 56#64) .full (BitVec.ofNat 64 ((CryptoGames.HMAC.hmacWith F self.auth.macKey macIn).take 32).length) ∗
     ptsToU64 ((ab 0 + 24#64) + 64#64) .full (BitVec.ofNat 64 (toBEBytes 8 self.epoch).length) ∗
     ptsToU64 ((ab 0 + 24#64) + 72#64) .full ct1Buf' ∗
     ptsToU64 ((ab 0 + 24#64) + 80#64) .full (BitVec.ofNat 64 (self.ct1 ++ ct2).length) ∗
     ptsToUninit ((ab 0 + 24#64) + 88#64) 80 ∗
     ptsToU64 ((ab 0 + 24#64) + 168#64) .full (BitVec.ofNat 64 miCap) ∗
     ptsToU64 ((ab 0 + 24#64) + 176#64) .full miBuf ∗
     ptsToU64 ((ab 0 + 24#64) + 184#64) .full (BitVec.ofNat 64 macIn.length) ∗
     ptsTo ((ab 0 + 24#64) + 192#64) .full (toBEBytes 8 self.epoch) ∗
     ptsToUninit ((ab 0 + 24#64) + 200#64) 16) ∗ _) ?_
  refine elim_bupd_wpOps_sep_l (bupd_reclaim_ab216 (ab 0 + 24#64) _ _ _ _ _ _ _ _ _ _ _ _ _ hbe8_len) ?_
  have hout_pack :
      (ptsTo outPtr .full (leBytes128 (rkBuf ++ BitVec.ofNat 64 rkCap)) ∗
        ptsTo (outPtr + 16#64) .full (leBytes128 (BitVec.ofNat 64 mkCap ++ BitVec.ofNat 64 self.auth.rootKey.length)) ∗
        ptsToU64 (outPtr + 32#64) .full mkBuf ∗ ptsToU64 (outPtr + 40#64) .full (BitVec.ofNat 64 self.auth.macKey.length) ∗
        ptsToU64 (outPtr + 48#64) .full self.epoch ∗
        ptsToU64 (outPtr + 56#64) .full 128#64 ∗ ptsToU64 (outPtr + 64#64) .full ct2Buf ∗
        ptsToU64 (outPtr + 72#64) .full 128#64 ∗
        ptsTo (outPtr + 80#64) .full (leBytes128 (macBuf ++ BitVec.ofNat 64 macCap)) ∗
        ptsToU64 (outPtr + 96#64) .full (BitVec.ofNat 64 ((CryptoGames.HMAC.hmacWith F self.auth.macKey macIn).take 32).length) ∗
        ptsTo rkBuf .full self.auth.rootKey ∗ ByteVecTail m.Block rkCap rkBuf self.auth.rootKey.length ∗
        ptsTo mkBuf .full self.auth.macKey ∗ ByteVecTail m.Block mkCap mkBuf self.auth.macKey.length ∗
        ptsTo ct2Buf .full ct2 ∗ m.Block ct2Buf 128 ∗
        ptsTo macBuf .full ((CryptoGames.HMAC.hmacWith F self.auth.macKey macIn).take 32) ∗
        ByteVecTail m.Block macCap macBuf ((CryptoGames.HMAC.hmacWith F self.auth.macKey macIn).take 32).length) ⊢
        SendCt2OutOwn m.Block outPtr .full res := by
    rw [hres_eq]; dsimp only [SendCt2OutOwn, UnchunkedCt2SentOwn, AuthenticatorOwn, macIn, ct2]
    rw [← ptsToU64_pair_le128 outPtr, ← ptsToU64_pair_le128 (outPtr + 16#64), ← ptsToU64_pair_le128 (outPtr + 80#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hrk_p := spqrByteVecOwn_pack m.Block outPtr rkBuf rkCap self.auth.rootKey (by omega) hrk_le hrk_cap hrk_ne hrk_buf
    have hmk_p := spqrByteVecOwn_pack m.Block (outPtr + 24#64) mkBuf mkCap self.auth.macKey (add_ofNat_bound (n1 := 24) (n2 := 24) (by omega)) hmk_le hmk_cap hmk_ne hmk_buf
    have hct2_p : (ptsToU64 (outPtr + 56#64) .full 128#64 ∗ ptsToU64 (outPtr + 64#64) .full ct2Buf ∗
        ptsToU64 (outPtr + 72#64) .full 128#64 ∗ ptsTo ct2Buf .full ct2 ∗ m.Block ct2Buf 128) ⊢
        SpqrByteVecOwn m.Block (outPtr + 56#64) .full ct2 := by
      have h := spqrByteVecOwn_pack m.Block (outPtr + 56#64) ct2Buf 128 ct2
        (add_ofNat_bound (n1 := 56) (n2 := 24) (by omega)) (by omega) (by decide) hct2_ne hct2_bnd
      dsimp only [ByteVecTail] at h
      simp only [hct2_len, Nat.sub_self, show (128 : Nat) ≠ 0 by decide, ↓reduceIte, AtomSep.ptsToUninit_zero, emp_sepConj,
        BitVec.add_assoc, BitVec.reduceAdd] at h
      exact h
    have hmac_p := spqrByteVecOwn_pack m.Block (outPtr + 80#64) macBuf macCap
      ((CryptoGames.HMAC.hmacWith F self.auth.macKey macIn).take 32)
      (add_ofNat_bound (n1 := 80) (n2 := 24) (by omega)) hmac_le hmac_cap hmac_ne hmac_buf
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hmk_p hmac_p
    sep_rw [hrk_p, hmk_p, hct2_p, hmac_p]; sep_cancel <;> omega
  refine Entails.trans (by sep_rw [hout_pack]; exact Entails.rfl) ?_
  have hrecl_ct1 : (ptsTo ct1Buf' .full (self.ct1 ++ ct2) ∗
      ptsToUninit (ct1Buf' + BitVec.ofNat 64 (self.ct1.length + 128)) (ct1Cap' - (self.ct1.length + 128)) ∗
      m.Block ct1Buf' ct1Cap') ⊢ |==> (ptsToUninit ct1Buf' ct1Cap' ∗ m.Block ct1Buf' ct1Cap') := by
    have hl : (self.ct1 ++ ct2).length = self.ct1.length + 128 := by simp [hct2_len]
    rw [← hl]; exact reclaim_byteVec_buf m (by omega) hcap'_63
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo ct1Buf' .full (self.ct1 ++ ct2) ∗
     ptsToUninit (ct1Buf' + BitVec.ofNat 64 (self.ct1.length + 128)) (ct1Cap' - (self.ct1.length + 128)) ∗
     m.Block ct1Buf' ct1Cap') ∗ _) ?_
  refine elim_bupd_wpOps_sep_l hrecl_ct1 ?_
  prog_ext_call! (sendCt2Ext_call_dealloc ct1Buf' ct1Cap' pa5 sa5) => _
  prog_term
  exact Entails.trans (by sep_perm)
    (sendCt2_b34 deps outPtr selfPtr self res dqLog logVal pa sa ab hab_bnd hlog_le
      esCap ekCap esBuf ekBuf hes_le hes_cap hes_ne hek_le hek_cap hek_ne pa5 sa5 hpa5_ge hsa5_ge)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2048 in
/-- Phase B30–B31: append `ct2` to `ct1Buf'`, call `slice::concat` + `libcrux_hmac`, drop `macIn`, jump to B32. -/
private theorem sendCt2_b30 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr : BitVec 64) (self : Ct1SentEkReceived (spqrAuthApi F))
    (res : Ct2Sent (spqrAuthApi F) × List (BitVec 8) × List (BitVec 8))
    (dqLog : Dfrac) (logVal : BitVec 64) (pa sa : Nat) (ab : AllocaId → BitVec 64)
    (hab_bnd : (ab 0).toNat + 240 ≤ 2 ^ 64) (hab_mod8 : (ab 0).toNat % 8 = 0)
    (hout_bnd : outPtr.toNat + 0x68 ≤ 2 ^ 64) (hctLabel_bnd : (pl.atomAddr ctLabelAtom.id).toNat + ctLabelAtom.size ≤ 2 ^ 48)
    (hlog_le : logVal.toNat ≤ 1)
    (esVec : List.Vector (BitVec 8) 2080) (ekVec : List.Vector (BitVec 8) 1152)
    (hmacKey_lt : self.auth.macKey.length < 2 ^ 32)
    (hmacData_lt : (Authenticator.ctLabel ++ toBEBytes 8 self.epoch ++ self.ct1 ++ (K.encaps2 esVec ekVec).toList).length < 2 ^ 32)
    (hres_eq : res = ({ auth := self.auth, epoch := self.epoch }, (K.encaps2 esVec ekVec).toList,
      (CryptoGames.HMAC.hmacWith F self.auth.macKey
        (Authenticator.ctLabel ++ toBEBytes 8 self.epoch ++ (self.ct1 ++ (K.encaps2 esVec ekVec).toList))).take 32))
    (rkCap mkCap esCap ekCap ct1Cap ct1Cap' : Nat)
    (rkBuf mkBuf esBuf ekBuf ct1Buf ct1Buf' ct2Buf : BitVec 64)
    (hrk_le : self.auth.rootKey.length ≤ rkCap) (hrk_cap : rkCap < 2 ^ 63) (hrk_ne : rkBuf ≠ 0#64) (hrk_buf : rkBuf.toNat + rkCap ≤ 2 ^ 64)
    (hmk_le : self.auth.macKey.length ≤ mkCap) (hmk_cap : mkCap < 2 ^ 63) (hmk_ne : mkBuf ≠ 0#64) (hmk_buf : mkBuf.toNat + mkCap ≤ 2 ^ 64)
    (hes_le : self.es.length ≤ esCap) (hes_cap : esCap < 2 ^ 63) (hes_ne : esBuf ≠ 0#64)
    (hek_le : self.ek.length ≤ ekCap) (hek_cap : ekCap < 2 ^ 63) (hek_ne : ekBuf ≠ 0#64)
    (hcap'_ge : self.ct1.length + 128 ≤ ct1Cap') (hcap'_63 : ct1Cap' < 2 ^ 63)
    (hbuf'_ne : ct1Buf' ≠ 0#64) (hbuf'_bnd : ct1Buf'.toNat + ct1Cap' ≤ 2 ^ 64)
    (hct2_ne : ct2Buf ≠ 0#64) (hct2_bnd : ct2Buf.toNat + 128 ≤ 2 ^ 64)
    (pa3 sa3 : Nat)
    (hpa3 : pa - sendCt2PhysNeed deps self.ct1.length + optAllocPhysCost (self.ct1.length + 171) + deps.hmacPhysNeed ≤ pa3)
    (hsa3 : sa - sendCt2SlotsNeed deps + 32 + deps.hmacSlotsNeed ≤ sa3) :
    let ct2 := (K.encaps2 esVec ekVec).toList
    (ptsToUninit outPtr 104 ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 rkCap) ∗ ptsToU64 (selfPtr + 8#64) .full rkBuf ∗
      ptsToU64 (selfPtr + 16#64) .full (BitVec.ofNat 64 self.auth.rootKey.length) ∗
      ptsToU64 (selfPtr + 24#64) .full (BitVec.ofNat 64 mkCap) ∗
      ptsTo rkBuf .full self.auth.rootKey ∗ ByteVecTail m.Block rkCap rkBuf self.auth.rootKey.length ∗
      ptsTo mkBuf .full self.auth.macKey ∗ ByteVecTail m.Block mkCap mkBuf self.auth.macKey.length ∗
      ptsToU64 (selfPtr + 32#64) .full mkBuf ∗ ptsToU64 (selfPtr + 40#64) .full (BitVec.ofNat 64 self.auth.macKey.length) ∗
      ptsToU64 (selfPtr + 48#64) .full (BitVec.ofNat 64 esCap) ∗ ptsToU64 (selfPtr + 56#64) .full esBuf ∗
      ptsToU64 (selfPtr + 64#64) .full (BitVec.ofNat 64 self.es.length) ∗ ptsToU64 (selfPtr + 72#64) .full (BitVec.ofNat 64 ekCap) ∗
      ptsToU64 (selfPtr + 80#64) .full ekBuf ∗ ptsToU64 (selfPtr + 88#64) .full (BitVec.ofNat 64 self.ek.length) ∗
      ptsTo (selfPtr + 96#64) .full (leBytes128 (ct1Buf ++ BitVec.ofNat 64 ct1Cap)) ∗
      ptsToU64 (selfPtr + 112#64) .full (BitVec.ofNat 64 self.ct1.length) ∗ ptsToU64 (selfPtr + 120#64) .full self.epoch ∗
      ptsTo esBuf .full self.es ∗ ByteVecTail m.Block esCap esBuf self.es.length ∗
      ptsTo ekBuf .full self.ek ∗ ByteVecTail m.Block ekCap ekBuf self.ek.length ∗
      ptsTo ct1Buf' .full self.ct1 ∗
      ptsToUninit (ct1Buf' + BitVec.ofNat 64 self.ct1.length) (ct1Cap' - self.ct1.length) ∗
      m.Block ct1Buf' ct1Cap' ∗
      ptsTo ct2Buf .full ct2 ∗ m.Block ct2Buf 128 ∗
      ptsToUninit (ab 0) 8 ∗
      ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 esCap) ∗
      ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 ekCap) ∗
      ptsToU64 (ab 0 + 24#64) .full self.epoch ∗
      ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 ct1Cap') ∗
      ptsToU64 (ab 0 + 40#64) .full ct1Buf' ∗
      ptsToU64 (ab 0 + 48#64) .full (BitVec.ofNat 64 self.ct1.length) ∗
      ptsToUninit (ab 0 + 56#64) 184 ∗
      m.Heap pa3 sa3 ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗ ctx ∗
      ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢
    (sendCt2Bctx deps outPtr selfPtr self res dqLog logVal pa sa ab).wpBlk 30
      [.int .w64 (BitVec.ofNat 64 self.ct1.length), .int .w64 esBuf, .int .w64 ekBuf,
       .int .w64 mkBuf, .int .w64 (BitVec.ofNat 64 self.auth.macKey.length),
       .int .w64 ct2Buf, .int .w64 (ab 0 + 240#64), .int .w64 outPtr, .int .w64 selfPtr] := by
  intro ct2
  have hct2_len : ct2.length = 128 := by simp [ct2]
  have hctLabel_len : Authenticator.ctLabel.length = 35 := by decide +kernel
  have hbe8_len : (toBEBytes 8 self.epoch).length = 8 := by simp [toBEBytes]
  have hct1_lt32 : self.ct1.length + 171 < 2 ^ 32 := by
    have := hmacData_lt; simp only [List.length_append, hctLabel_len, hbe8_len] at this
    have hct2l : (K.encaps2 esVec ekVec).toList.length = 128 := by simp
    omega
  have hct1_tail_split : ptsToUninit (ct1Buf' + BitVec.ofNat 64 self.ct1.length) (ct1Cap' - self.ct1.length) =
      (ptsToUninit (ct1Buf' + BitVec.ofNat 64 self.ct1.length) 128 ∗
       ptsToUninit (ct1Buf' + BitVec.ofNat 64 (self.ct1.length + 128)) (ct1Cap' - (self.ct1.length + 128))) := by
    have hsum : 128 + (ct1Cap' - (self.ct1.length + 128)) = ct1Cap' - self.ct1.length := by omega
    rw [← hsum, ptsToUninit_add (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
  have h184_ab : ptsToUninit (ab 0 + 56#64) 184 =
      (ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗
       ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 8 ∗ ptsToUninit (ab 0 + 96#64) 8 ∗
       ptsToUninit (ab 0 + 104#64) 8 ∗ ptsToUninit (ab 0 + 112#64) 80 ∗ ptsToUninit (ab 0 + 192#64) 24 ∗
       ptsToUninit (ab 0 + 216#64) 8 ∗ ptsToUninit (ab 0 + 224#64) 16) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using ptsToUninit_184_split_b30 (ab 0 + 56#64)
  rw [hct1_tail_split, ptsTo_128_split_8x16_le ct2Buf hct2_len,
      ptsToUninit_128_split_8x16 (ct1Buf' + BitVec.ofNat 64 self.ct1.length), h184_ab]
  prog_enter; prog_steps_block
  have hct2_rejoin :
      (ptsTo ct2Buf .full (leBytes128 (word128OfBytesLE (ct2.take 16) 0)) ∗
       ptsTo (ct2Buf + 16#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 16).take 16) 0)) ∗
       ptsTo (ct2Buf + 32#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 32).take 16) 0)) ∗
       ptsTo (ct2Buf + 48#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 48).take 16) 0)) ∗
       ptsTo (ct2Buf + 64#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 64).take 16) 0)) ∗
       ptsTo (ct2Buf + 80#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 80).take 16) 0)) ∗
       ptsTo (ct2Buf + 96#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 96).take 16) 0)) ∗
       ptsTo (ct2Buf + 112#64) .full (leBytes128 (word128OfBytesLE (ct2.drop 112) 0))) =
      ptsTo ct2Buf .full ct2 := (ptsTo_128_split_8x16_le ct2Buf hct2_len).symm
  have hct2_dst_rejoin :
      (ptsTo (ct1Buf' + BitVec.ofNat 64 self.ct1.length) .full (leBytes128 (word128OfBytesLE (ct2.take 16) 0)) ∗
       ptsTo (ct1Buf' + BitVec.ofNat 64 self.ct1.length + 16#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 16).take 16) 0)) ∗
       ptsTo (ct1Buf' + BitVec.ofNat 64 self.ct1.length + 32#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 32).take 16) 0)) ∗
       ptsTo (ct1Buf' + BitVec.ofNat 64 self.ct1.length + 48#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 48).take 16) 0)) ∗
       ptsTo (ct1Buf' + BitVec.ofNat 64 self.ct1.length + 64#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 64).take 16) 0)) ∗
       ptsTo (ct1Buf' + BitVec.ofNat 64 self.ct1.length + 80#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 80).take 16) 0)) ∗
       ptsTo (ct1Buf' + BitVec.ofNat 64 self.ct1.length + 96#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 96).take 16) 0)) ∗
       ptsTo (ct1Buf' + BitVec.ofNat 64 self.ct1.length + 112#64) .full (leBytes128 (word128OfBytesLE (ct2.drop 112) 0))) =
      ptsTo (ct1Buf' + BitVec.ofNat 64 self.ct1.length) .full ct2 :=
    (ptsTo_128_split_8x16_le (ct1Buf' + BitVec.ofNat 64 self.ct1.length) hct2_len).symm
  have hct12_join : (ptsTo ct1Buf' .full self.ct1 ∗ ptsTo (ct1Buf' + BitVec.ofNat 64 self.ct1.length) .full ct2) =
      ptsTo ct1Buf' .full (self.ct1 ++ ct2) :=
    (ptsTo_append (addr := ct1Buf') (dq := .full) (bs1 := self.ct1) (bs2 := ct2) (by omega)).symm
  have hbe8 : ptsToU64 (ab 0 + 216#64) .full (AsmCore.rev64 self.epoch) = ptsTo (ab 0 + 216#64) .full (toBEBytes 8 self.epoch) := by
    unfold ptsToU64; rw [leBytes64_rev64_eq_toBEBytes8]
  have htot_eq : Authenticator.ctLabel.length + (toBEBytes 8 self.epoch).length + (self.ct1 ++ ct2).length = self.ct1.length + 171 := by
    simp [hctLabel_len, hbe8_len, hct2_len]; omega
  have hct1_add128 : BitVec.ofNat 64 self.ct1.length + 128#64 = BitVec.ofNat 64 (self.ct1 ++ ct2).length := by
    rw [List.length_append, hct2_len, BitVec.ofNat_add]
  have hsym6 : (sendCt2Ext F K pl m.Heap m.Block deps.hmacPhysNeed deps.hmacSlotsNeed).symAddr 6 =
      pl.atomAddr ctLabelAtom.id := rfl
  have hctLabel_35 : (35#64 : BitVec 64) = BitVec.ofNat 64 Authenticator.ctLabel.length := by simp [hctLabel_len]
  have hbe8_8 : (8#64 : BitVec 64) = BitVec.ofNat 64 (toBEBytes 8 self.epoch).length := by simp [hbe8_len]
  have hsl_norm :
      (ptsToU64 (ab 0 + 64#64) .full ((sendCt2Ext F K pl m.Heap m.Block deps.hmacPhysNeed deps.hmacSlotsNeed).symAddr 6) ∗
       ptsToU64 (ab 0 + 72#64) .full 35#64 ∗
       ptsToU64 (ab 0 + 80#64) .full (ab 0 + 216#64) ∗
       ptsToU64 (ab 0 + 88#64) .full 8#64 ∗
       ptsToU64 (ab 0 + 96#64) .full ct1Buf' ∗
       ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 self.ct1.length + 128#64)) =
      (ptsToU64 (ab 0 + 64#64) .full (pl.atomAddr ctLabelAtom.id) ∗
       ptsToU64 ((ab 0 + 64#64) + 8#64) .full (BitVec.ofNat 64 Authenticator.ctLabel.length) ∗
       ptsToU64 ((ab 0 + 64#64) + 16#64) .full (ab 0 + 216#64) ∗
       ptsToU64 ((ab 0 + 64#64) + 24#64) .full (BitVec.ofNat 64 (toBEBytes 8 self.epoch).length) ∗
       ptsToU64 ((ab 0 + 64#64) + 32#64) .full ct1Buf' ∗
       ptsToU64 ((ab 0 + 64#64) + 40#64) .full (BitVec.ofNat 64 (self.ct1 ++ ct2).length)) := by
    rw [hsym6, hctLabel_35, hbe8_8, hct1_add128]; simp only [BitVec.add_assoc]; rfl
  refine Entails.trans (by
    sep_rw [hct2_rejoin, hct2_dst_rejoin, hct12_join, hbe8, hsl_norm]; sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 192#64) 24 ∗
      ptsToU64 (ab 0 + 64#64) .full (pl.atomAddr ctLabelAtom.id) ∗
      ptsToU64 ((ab 0 + 64#64) + 8#64) .full (BitVec.ofNat 64 Authenticator.ctLabel.length) ∗
      ptsToU64 ((ab 0 + 64#64) + 16#64) .full (ab 0 + 216#64) ∗
      ptsToU64 ((ab 0 + 64#64) + 24#64) .full (BitVec.ofNat 64 (toBEBytes 8 self.epoch).length) ∗
      ptsToU64 ((ab 0 + 64#64) + 32#64) .full ct1Buf' ∗
      ptsToU64 ((ab 0 + 64#64) + 40#64) .full (BitVec.ofNat 64 (self.ct1 ++ ct2).length) ∗
      ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel ∗
      ptsTo (ab 0 + 216#64) .full (toBEBytes 8 self.epoch) ∗
      ptsTo ct1Buf' .full (self.ct1 ++ ct2) ∗ m.Heap pa3 sa3) ∗ _) ?_
  prog_ext_call! (sendCt2Ext_call_concat3 (ab 0 + 192#64) (ab 0 + 64#64) (pl.atomAddr ctLabelAtom.id)
    (ab 0 + 216#64) ct1Buf' Authenticator.ctLabel (toBEBytes 8 self.epoch) (self.ct1 ++ ct2) pa3 sa3) => rvC
  · have hmax_tot : Authenticator.ctLabel.length + (toBEBytes 8 self.epoch).length + (self.ct1 ++ ct2).length ≤ MAX_MALLOC_REQ := by
      unfold MAX_MALLOC_REQ; omega
    have hsa3_opt : optAllocSlotsCost (Authenticator.ctLabel.length + (toBEBytes 8 self.epoch).length + (self.ct1 ++ ct2).length) ≤ sa3 := by
      have := optAllocSlotsCost_le_32 (Authenticator.ctLabel.length + (toBEBytes 8 self.epoch).length + (self.ct1 ++ ct2).length); omega
    exact ⟨rfl, rfl, rfl,
      add_ofNat_bound (ptr := ab 0) (n1 := 192) (n2 := 24) (by omega),
      add_ofNat_bound (ptr := ab 0) (n1 := 64) (n2 := 48) (by omega),
      by omega,
      add_ofNat_bound (ptr := ab 0) (n1 := 216) (n2 := (toBEBytes 8 self.epoch).length) (by rw [hbe8_len]; omega),
      by simp [List.length_append, hct2_len]; omega,
      hmax_tot, by rw [htot_eq]; omega, hsa3_opt⟩
  · let macIn := Authenticator.ctLabel ++ toBEBytes 8 self.epoch ++ (self.ct1 ++ ct2)
    let pa4 := pa3 - optAllocPhysCost macIn.length
    let sa4 := sa3 - optAllocSlotsCost macIn.length
    have hmi_len_eq : macIn.length = Authenticator.ctLabel.length + (toBEBytes 8 self.epoch).length + (self.ct1 ++ ct2).length := by
      simp [macIn, List.length_append, Nat.add_assoc]
    rw [← hmi_len_eq]
    refine Entails.trans (by sep_perm : _ ⊢ SpqrByteVecOwn m.Block (ab 0 + 192#64) .full macIn ∗ _) ?_
    refine spqrByteVecOwn_unpack_l fun miCap miBuf _ hmi_le hmi_cap hmi_ne hmi_buf => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 (ab 0 + 64#64) .full (pl.atomAddr ctLabelAtom.id) ∗
       ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 Authenticator.ctLabel.length) ∗
       ptsToU64 (ab 0 + 80#64) .full (ab 0 + 216#64)) ∗ _) ?_
    refine elim_bupd_sep_l (by simpa [BitVec.add_assoc] using (bupd_reclaim_24_from_3u64 (ab 0 + 64#64)
      (pl.atomAddr ctLabelAtom.id) (BitVec.ofNat 64 Authenticator.ctLabel.length) (ab 0 + 216#64))) ?_
    prog_steps_block
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit (ab 0 + 64#64) 24 ∗ ptsTo mkBuf .full self.auth.macKey ∗
       ptsTo miBuf .full macIn ∗ m.Heap pa4 sa4) ∗ _) ?_
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_sret (P := sendCt2Prog) rfl
      (sendCt2Ext_call_hmac (ab 0 + 64#64) mkBuf miBuf self.auth.macKey macIn pa4 sa4)
      (sretPtr := ab 0 + 64#64)
      (xs := [0#64, mkBuf, BitVec.ofNat 64 self.auth.macKey.length, miBuf, BitVec.ofNat 64 macIn.length, 1#64, 32#64])
      rfl rfl (sepConj_mono_left _ (by
        dsimp only [hmacPre]
        have hmacIn_lt32 : macIn.length < 2 ^ 32 := by
          dsimp only [macIn]; simp only [List.append_assoc]; exact hmacData_lt
        have hpa4_ge : deps.hmacPhysNeed ≤ pa4 := by
          have : macIn.length = self.ct1.length + 171 := by dsimp only [macIn]; simp [hctLabel_len, hbe8_len, hct2_len]; omega
          dsimp only [pa4]; rw [this]; omega
        have hsa4_ge : deps.hmacSlotsNeed ≤ sa4 := by
          have := optAllocSlotsCost_le_32 macIn.length; dsimp only [sa4]; omega
        have hab64_tn : (ab 0 + 64#64).toNat = (ab 0).toNat + 64 := by
          have h64 : (64#64 : BitVec 64).toNat = 64 := rfl
          rw [BitVec.toNat_add, h64, Nat.mod_eq_of_lt (by omega)]
        exact AtomSep.pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmacKey_lt, hmacIn_lt32,
          by omega, by omega,
          by rw [hab64_tn]; omega, add_ofNat_bound (ptr := ab 0) (n1 := 64) (n2 := 24) (by omega),
          hpa4_ge, hsa4_ge⟩ Entails.rfl)) ?_
    dsimp only [hmacPost]
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun pa5 => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun sa5 => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hpa5, hsa5⟩ => ?_
    prog_steps_block
    have hpa5_ge : pa - sendCt2PhysNeed deps self.ct1.length ≤ pa5 := by
      have : macIn.length = self.ct1.length + 171 := by
        dsimp only [macIn]; simp [hctLabel_len, hbe8_len, hct2_len]; omega
      dsimp only [pa4] at hpa5; rw [this] at hpa5; omega
    have hsa5_ge : sa - sendCt2SlotsNeed deps ≤ sa5 := by
      have := optAllocSlotsCost_le_32 macIn.length; dsimp only [sa4] at hsa5; omega
    have hB32 := sendCt2_b32 deps outPtr selfPtr self res dqLog logVal pa sa ab
      hab_bnd hout_bnd hlog_le esVec ekVec hres_eq
      rkCap mkCap esCap ekCap ct1Cap ct1Cap' miCap rkBuf mkBuf esBuf ekBuf ct1Buf ct1Buf' ct2Buf miBuf
      hrk_le hrk_cap hrk_ne hrk_buf hmk_le hmk_cap hmk_ne hmk_buf
      hes_le hes_cap hes_ne hek_le hek_cap hek_ne hcap'_ge hcap'_63 hbuf'_ne hct2_ne hct2_bnd
      pa5 sa5 hpa5_ge hsa5_ge
    by_cases hmi0 : BitVec.ofNat 64 miCap = 0#64
    · refine entails_ite_true (by simp [hmi0]) ?_
      have hc0 := cap_eq_zero_of_bv hmi_cap hmi0
      subst hc0
      refine Entails.trans (by sep_perm : _ ⊢ (ptsTo miBuf .full macIn ∗ ByteVecTail m.Block 0 miBuf macIn.length) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (byteVecTail_zero (block := m.Block) hmi_le)) ?_
      exact Entails.trans (by sep_perm) hB32
    · refine entails_ite_false (by simp [beq_false_of_ne hmi0]) ?_
      have hcnz : miCap ≠ 0 := by rintro rfl; exact hmi0 rfl
      prog_enter; prog_steps_block
      refine Entails.trans (by sep_perm : _ ⊢ (ptsTo miBuf .full macIn ∗ ByteVecTail m.Block miCap miBuf macIn.length) ∗ _) ?_
      refine elim_bupd_wpOps_sep_l (byteVecTail_reclaim m hcnz hmi_le hmi_cap) ?_
      refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit miBuf miCap ∗ m.Block miBuf miCap ∗ m.Heap pa5 sa5) ∗ _) ?_
      refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 (P := sendCt2Prog) rfl
        (sendCt2Ext_call_dealloc miBuf miCap pa5 sa5)
        (xs := [miBuf, BitVec.ofNat 64 miCap, 1#64]) rfl rfl
        (sepConj_mono_left _ (by dsimp only [deallocPre]; exact AtomSep.pure_sepConj_intro_left ⟨rfl, hmi_ne⟩ Entails.rfl)) ?_
      dsimp only [deallocPost]
      prog_term; exact Entails.trans (by sep_perm) hB32

set_option maxHeartbeats 800000 in
/-- Phase B29 & B41: reserve capacity in `ct1` if `ct1Cap - ct1Len ≤ 127`, then jump to B30. -/
private theorem sendCt2_b29 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr : BitVec 64) (self : Ct1SentEkReceived (spqrAuthApi F))
    (res : Ct2Sent (spqrAuthApi F) × List (BitVec 8) × List (BitVec 8))
    (dqLog : Dfrac) (logVal : BitVec 64) (pa sa : Nat) (ab : AllocaId → BitVec 64)
    (hab_bnd : (ab 0).toNat + 240 ≤ 2 ^ 64) (hab_mod8 : (ab 0).toNat % 8 = 0)
    (hout_bnd : outPtr.toNat + 0x68 ≤ 2 ^ 64) (hctLabel_bnd : (pl.atomAddr ctLabelAtom.id).toNat + ctLabelAtom.size ≤ 2 ^ 48)
    (hlog_le : logVal.toNat ≤ 1)
    (esVec : List.Vector (BitVec 8) 2080) (ekVec : List.Vector (BitVec 8) 1152)
    (hmacKey_lt : self.auth.macKey.length < 2 ^ 32)
    (hmacData_lt : (Authenticator.ctLabel ++ toBEBytes 8 self.epoch ++ self.ct1 ++ (K.encaps2 esVec ekVec).toList).length < 2 ^ 32)
    (hres_eq : res = ({ auth := self.auth, epoch := self.epoch }, (K.encaps2 esVec ekVec).toList,
      (CryptoGames.HMAC.hmacWith F self.auth.macKey
        (Authenticator.ctLabel ++ toBEBytes 8 self.epoch ++ (self.ct1 ++ (K.encaps2 esVec ekVec).toList))).take 32))
    (rkCap mkCap esCap ekCap ct1Cap : Nat)
    (rkBuf mkBuf esBuf ekBuf ct1Buf ct2Buf : BitVec 64)
    (hrk_le : self.auth.rootKey.length ≤ rkCap) (hrk_cap : rkCap < 2 ^ 63) (hrk_ne : rkBuf ≠ 0#64) (hrk_buf : rkBuf.toNat + rkCap ≤ 2 ^ 64)
    (hmk_le : self.auth.macKey.length ≤ mkCap) (hmk_cap : mkCap < 2 ^ 63) (hmk_ne : mkBuf ≠ 0#64) (hmk_buf : mkBuf.toNat + mkCap ≤ 2 ^ 64)
    (hes_le : self.es.length ≤ esCap) (hes_cap : esCap < 2 ^ 63) (hes_ne : esBuf ≠ 0#64)
    (hek_le : self.ek.length ≤ ekCap) (hek_cap : ekCap < 2 ^ 63) (hek_ne : ekBuf ≠ 0#64)
    (hct1_le : self.ct1.length ≤ ct1Cap) (hct1_cap : ct1Cap < 2 ^ 63) (hct1_ne : ct1Buf ≠ 0#64) (hct1_buf : ct1Buf.toNat + ct1Cap ≤ 2 ^ 64)
    (hct2_ne : ct2Buf ≠ 0#64) (hct2_bnd : ct2Buf.toNat + 128 ≤ 2 ^ 64)
    (pa2 sa2 : Nat)
    (hpa2 : pa - sendCt2PhysNeed deps self.ct1.length + maxAllocPhysBound (2 * (self.ct1.length + 128)) +
      optAllocPhysCost (self.ct1.length + 171) + deps.hmacPhysNeed ≤ pa2)
    (hsa2 : sa - sendCt2SlotsNeed deps + 68 + deps.hmacSlotsNeed ≤ sa2) :
    let ct2 := (K.encaps2 esVec ekVec).toList
    (ptsToUninit outPtr 104 ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 rkCap) ∗ ptsToU64 (selfPtr + 8#64) .full rkBuf ∗
      ptsToU64 (selfPtr + 16#64) .full (BitVec.ofNat 64 self.auth.rootKey.length) ∗
      ptsToU64 (selfPtr + 24#64) .full (BitVec.ofNat 64 mkCap) ∗
      ptsTo rkBuf .full self.auth.rootKey ∗ ByteVecTail m.Block rkCap rkBuf self.auth.rootKey.length ∗
      ptsTo mkBuf .full self.auth.macKey ∗ ByteVecTail m.Block mkCap mkBuf self.auth.macKey.length ∗
      ptsToU64 (selfPtr + 32#64) .full mkBuf ∗ ptsToU64 (selfPtr + 40#64) .full (BitVec.ofNat 64 self.auth.macKey.length) ∗
      ptsToU64 (selfPtr + 48#64) .full (BitVec.ofNat 64 esCap) ∗ ptsToU64 (selfPtr + 56#64) .full esBuf ∗
      ptsToU64 (selfPtr + 64#64) .full (BitVec.ofNat 64 self.es.length) ∗ ptsToU64 (selfPtr + 72#64) .full (BitVec.ofNat 64 ekCap) ∗
      ptsToU64 (selfPtr + 80#64) .full ekBuf ∗ ptsToU64 (selfPtr + 88#64) .full (BitVec.ofNat 64 self.ek.length) ∗
      ptsTo (selfPtr + 96#64) .full (leBytes128 (ct1Buf ++ BitVec.ofNat 64 ct1Cap)) ∗
      ptsToU64 (selfPtr + 112#64) .full (BitVec.ofNat 64 self.ct1.length) ∗ ptsToU64 (selfPtr + 120#64) .full self.epoch ∗
      ptsTo esBuf .full self.es ∗ ByteVecTail m.Block esCap esBuf self.es.length ∗
      ptsTo ekBuf .full self.ek ∗ ByteVecTail m.Block ekCap ekBuf self.ek.length ∗
      ptsTo ct1Buf .full self.ct1 ∗ ByteVecTail m.Block ct1Cap ct1Buf self.ct1.length ∗
      ptsTo ct2Buf .full ct2 ∗ m.Block ct2Buf 128 ∗
      ptsToUninit (ab 0) 8 ∗
      ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 esCap) ∗
      ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 ekCap) ∗
      ptsToU64 (ab 0 + 24#64) .full self.epoch ∗
      ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 ct1Cap) ∗
      ptsToU64 (ab 0 + 40#64) .full ct1Buf ∗
      ptsToU64 (ab 0 + 48#64) .full (BitVec.ofNat 64 self.ct1.length) ∗
      (|==> ptsToUninit (ab 0 + 56#64) 184) ∗
      m.Heap pa2 sa2 ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗ ctx ∗
      ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢
    (sendCt2Bctx deps outPtr selfPtr self res dqLog logVal pa sa ab).wpBlk 29
      [.int .w64 esBuf, .int .w64 ekBuf, .int .w64 mkBuf,
       .int .w64 (BitVec.ofNat 64 self.auth.macKey.length), .int .w64 ct2Buf,
       .int .w64 (ab 0 + 240#64), .int .w64 outPtr, .int .w64 selfPtr] := by
  intro ct2
  have hctLabel_len : Authenticator.ctLabel.length = 35 := by decide +kernel
  have hbe8_len : (toBEBytes 8 self.epoch).length = 8 := by simp [toBEBytes]
  have hct1_lt32 : self.ct1.length + 171 < 2 ^ 32 := by
    have := hmacData_lt; simp only [List.length_append, hctLabel_len, hbe8_len] at this
    have hct2l : (K.encaps2 esVec ekVec).toList.length = 128 := by simp
    omega
  prog_enter
  refine Entails.trans (by sep_perm : _ ⊢ (|==> ptsToUninit (ab 0 + 56#64) 184) ∗ _) ?_
  refine elim_bupd_wpOps_sep_l Entails.rfl ?_
  prog_steps_block
  have hc : (BitVec.ofNat 64 ct1Cap).toNat = ct1Cap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hl : (BitVec.ofNat 64 self.ct1.length).toNat = self.ct1.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hs : (BitVec.ofNat 64 ct1Cap - BitVec.ofNat 64 self.ct1.length).toNat = ct1Cap - self.ct1.length := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hc, hl]; omega), hc, hl]
  by_cases hcap_lt : ct1Cap - self.ct1.length ≤ 127
  · have hcond : (BitVec.ofNat 64 ct1Cap - BitVec.ofNat 64 self.ct1.length).ule 127#64 = true := by
      rw [BitVec.ule_eq_decide]; simp [hs, show (127#64 : BitVec 64).toNat = 127 from rfl]; omega
    refine entails_ite_true hcond ?_
    set newCap := rawVecGrowCapGen 1 ct1Cap (self.ct1.length + 128)
    have hnew_ge : self.ct1.length + 128 ≤ newCap := rawVecGrowCapGen_ge_req 1 ct1Cap _
    have hnew_le : newCap ≤ 2 * (self.ct1.length + 128) :=
      rawVecGrowCapGen_le_of_bounds (by omega) (by omega) (by change 8 ≤ 2 * (self.ct1.length + 128); omega)
    have hnew_max : 1 * newCap ≤ MAX_MALLOC_REQ := by unfold MAX_MALLOC_REQ; omega
    have hreq_eq : (BitVec.ofNat 64 self.ct1.length).toNat + (128#64 : BitVec 64).toNat =
        self.ct1.length + 128 := by rw [hl]; rfl
    have h40_8 : ab 0 + 40#64 = (ab 0 + 32#64) + 8#64 := by simp [BitVec.add_assoc]
    by_cases hcap0 : ct1Cap = 0
    · subst hcap0
      have hct1_nil : self.ct1 = [] := List.eq_nil_of_length_eq_zero (by omega)
      refine Entails.trans (by sep_perm : _ ⊢ (ptsTo ct1Buf .full self.ct1 ∗ ByteVecTail m.Block 0 ct1Buf self.ct1.length) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (byteVecTail_zero (block := m.Block) hct1_le)) ?_
      prog_enter; prog_steps_block
      rw [h40_8]
      prog_ext_call! (sendCt2Ext_call_resFresh (ab 0 + 32#64) ct1Buf pa2 sa2) => _
      · have hp_cost := mallocPhysCost_le_maxAllocPhysBound hnew_le
        have hs_cost := mallocSlotsCost_le_32 newCap
        exact ⟨rfl, add_ofNat_bound (ptr := ab 0) (n1 := 32) (n2 := 16) (by omega), rfl, rfl, le_rfl, by decide, le_rfl,
          by rw [hreq_eq]; exact hnew_max,
          by rw [hreq_eq, Nat.one_mul]; change mallocPhysCost newCap ≤ pa2; omega,
          by rw [hreq_eq, Nat.one_mul]; change mallocSlotsCost newCap ≤ sa2; omega⟩
      · rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun newPtr => ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hnew_ne, _, _, hnew_bnd⟩ => ?_
        rw [← h40_8]; prog_steps_block
        simp only [hreq_eq, Nat.one_mul] at hnew_bnd ⊢
        have hp_cost := mallocPhysCost_le_maxAllocPhysBound hnew_le
        have hs_cost := mallocSlotsCost_le_32 newCap
        have hnil_pts : emp ⊢ ptsTo newPtr .full self.ct1 := by rw [hct1_nil, AtomSep.ptsTo_nil]; exact Entails.rfl
        have hnc_eq : rawVecGrowCapGen 1 0 (self.ct1.length + 128) = newCap := rfl
        rw [hnc_eq]
        have hnp_u : ptsToUninit newPtr newCap = ptsToUninit (newPtr + BitVec.ofNat 64 self.ct1.length) (newCap - self.ct1.length) := by
          simp [hct1_nil]
        rw [hnp_u]
        exact Entails.trans
          (Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (Entails.trans (sepConj_mono_left _ hnil_pts) (by sep_perm)))
          (sendCt2_b30 deps outPtr selfPtr self res dqLog logVal pa sa ab hab_bnd hab_mod8 hout_bnd hctLabel_bnd hlog_le
            esVec ekVec hmacKey_lt hmacData_lt hres_eq rkCap mkCap esCap ekCap 0 newCap
            rkBuf mkBuf esBuf ekBuf ct1Buf newPtr ct2Buf
            hrk_le hrk_cap hrk_ne hrk_buf hmk_le hmk_cap hmk_ne hmk_buf
            hes_le hes_cap hes_ne hek_le hek_cap hek_ne hnew_ge (by omega) hnew_ne hnew_bnd hct2_ne hct2_bnd
            (pa2 - mallocPhysCost newCap) (sa2 - mallocSlotsCost newCap) (by omega) (by omega))
    · have hct1_tail : ByteVecTail m.Block ct1Cap ct1Buf self.ct1.length =
          (ptsToUninit (ct1Buf + BitVec.ofNat 64 self.ct1.length) (ct1Cap - self.ct1.length) ∗
           m.Block ct1Buf ct1Cap) := by
        dsimp only [ByteVecTail]; simp only [hcap0, ↓reduceIte]
      rw [hct1_tail]
      prog_enter; prog_steps_block
      rw [h40_8]
      prog_ext_call! (sendCt2Ext_call_resGrow (ab 0 + 32#64) ct1Buf ct1Cap self.ct1 pa2 sa2) => _
      · have hp_cost := reallocPhysCost_le_maxAllocPhysBound hnew_le
        have hs_cost := reallocSlotsCost_le_36 newCap
        exact ⟨rfl, add_ofNat_bound (ptr := ab 0) (n1 := 32) (n2 := 16) (by omega), rfl, rfl, le_rfl, by decide, le_rfl,
          by omega, hct1_ne, by omega,
          by rw [hreq_eq]; exact hnew_max,
          by rw [hreq_eq, Nat.one_mul]; change reallocPhysCost newCap ≤ pa2; omega,
          by rw [hreq_eq, Nat.one_mul]; change reallocSlotsCost newCap ≤ sa2; omega⟩
      · rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun newPtr => ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hnew_ne, _, _, hnew_bnd⟩ => ?_
        rw [← h40_8]; prog_steps_block
        simp only [hreq_eq, Nat.one_mul] at hnew_bnd ⊢
        have hp_cost := reallocPhysCost_le_maxAllocPhysBound hnew_le
        have hs_cost := reallocSlotsCost_le_36 newCap
        exact Entails.trans (by sep_perm)
          (sendCt2_b30 deps outPtr selfPtr self res dqLog logVal pa sa ab hab_bnd hab_mod8 hout_bnd hctLabel_bnd hlog_le
            esVec ekVec hmacKey_lt hmacData_lt hres_eq rkCap mkCap esCap ekCap ct1Cap newCap
            rkBuf mkBuf esBuf ekBuf ct1Buf newPtr ct2Buf
            hrk_le hrk_cap hrk_ne hrk_buf hmk_le hmk_cap hmk_ne hmk_buf
            hes_le hes_cap hes_ne hek_le hek_cap hek_ne hnew_ge (by omega) hnew_ne hnew_bnd hct2_ne hct2_bnd
            (pa2 - reallocPhysCost newCap + VerifiedLibraries.Mallocng.Pure.freePhysRefund ct1Cap)
            (sa2 - reallocSlotsCost newCap) (by omega) (by omega))
  · have hcond : ¬ ((BitVec.ofNat 64 ct1Cap - BitVec.ofNat 64 self.ct1.length).ule 127#64 = true) := by
      rw [BitVec.ule_eq_decide]; simp [hs, show (127#64 : BitVec 64).toNat = 127 from rfl]; omega
    refine entails_ite_false hcond ?_
    have hcap_ne0 : ct1Cap ≠ 0 := by omega
    have hct1_tail : ByteVecTail m.Block ct1Cap ct1Buf self.ct1.length =
        (ptsToUninit (ct1Buf + BitVec.ofNat 64 self.ct1.length) (ct1Cap - self.ct1.length) ∗
         m.Block ct1Buf ct1Cap) := by
      dsimp only [ByteVecTail]; simp only [hcap_ne0, ↓reduceIte]
    rw [hct1_tail]
    exact Entails.trans (by sep_perm)
      (sendCt2_b30 deps outPtr selfPtr self res dqLog logVal pa sa ab hab_bnd hab_mod8 hout_bnd hctLabel_bnd hlog_le
        esVec ekVec hmacKey_lt hmacData_lt hres_eq rkCap mkCap esCap ekCap ct1Cap ct1Cap
        rkBuf mkBuf esBuf ekBuf ct1Buf ct1Buf ct2Buf
        hrk_le hrk_cap hrk_ne hrk_buf hmk_le hmk_cap hmk_ne hmk_buf
        hes_le hes_cap hes_ne hek_le hek_cap hek_ne (by omega) hct1_cap hct1_ne hct1_buf hct2_ne hct2_bnd
        pa2 sa2 (by omega) (by omega))

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2048 in
/-- Phase B24–B28: check `ek`, run `encaps2`, allocate/copy `ct2`, optionally drop `flipBuf`, jump to B29. -/
private theorem sendCt2_b24 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr : BitVec 64) (self : Ct1SentEkReceived (spqrAuthApi F))
    (res : Ct2Sent (spqrAuthApi F) × List (BitVec 8) × List (BitVec 8))
    (dqLog : Dfrac) (logVal : BitVec 64) (pa sa : Nat) (ab : AllocaId → BitVec 64)
    (hab_bnd : (ab 0).toNat + 240 ≤ 2 ^ 64) (hab_mod8 : (ab 0).toNat % 8 = 0)
    (hout_bnd : outPtr.toNat + 0x68 ≤ 2 ^ 64) (hctLabel_bnd : (pl.atomAddr ctLabelAtom.id).toNat + ctLabelAtom.size ≤ 2 ^ 48)
    (hlog_le : logVal.toNat ≤ 1)
    (esVec : List.Vector (BitVec 8) 2080) (ekVec : List.Vector (BitVec 8) 1152)
    (hek_len : self.ek.length = 1152) (hekVec_eq : ekVec.toList = self.ek)
    (hmacKey_lt : self.auth.macKey.length < 2 ^ 32)
    (hmacData_lt : (Authenticator.ctLabel ++ toBEBytes 8 self.epoch ++ self.ct1 ++ (K.encaps2 esVec ekVec).toList).length < 2 ^ 32)
    (hres_eq : res = ({ auth := self.auth, epoch := self.epoch }, (K.encaps2 esVec ekVec).toList,
      (CryptoGames.HMAC.hmacWith F self.auth.macKey
        (Authenticator.ctLabel ++ toBEBytes 8 self.epoch ++ (self.ct1 ++ (K.encaps2 esVec ekVec).toList))).take 32))
    (rkCap mkCap esCap ekCap ct1Cap : Nat)
    (rkBuf mkBuf esBuf ekBuf ct1Buf : BitVec 64)
    (hrk_le : self.auth.rootKey.length ≤ rkCap) (hrk_cap : rkCap < 2 ^ 63) (hrk_ne : rkBuf ≠ 0#64) (hrk_buf : rkBuf.toNat + rkCap ≤ 2 ^ 64)
    (hmk_le : self.auth.macKey.length ≤ mkCap) (hmk_cap : mkCap < 2 ^ 63) (hmk_ne : mkBuf ≠ 0#64) (hmk_buf : mkBuf.toNat + mkCap ≤ 2 ^ 64)
    (hes_le : self.es.length ≤ esCap) (hes_cap : esCap < 2 ^ 63) (hes_ne : esBuf ≠ 0#64)
    (hek_le : self.ek.length ≤ ekCap) (hek_cap : ekCap < 2 ^ 63) (hek_ne : ekBuf ≠ 0#64) (hek_buf : ekBuf.toNat + ekCap ≤ 2 ^ 64)
    (hct1_le : self.ct1.length ≤ ct1Cap) (hct1_cap : ct1Cap < 2 ^ 63) (hct1_ne : ct1Buf ≠ 0#64) (hct1_buf : ct1Buf.toNat + ct1Cap ≤ 2 ^ 64)
    (esPtr wasFlip x27Val : BitVec 64) (pa1 sa1 : Nat) (extraEs : SepProp)
    (hesPtr_bnd : esPtr.toNat + 2080 ≤ 2 ^ 64)
    (hfl0 : wasFlip = 0#64 → extraEs = emp ∧ esPtr = esBuf ∧ self.es = esVec.toList)
    (hfl1 : wasFlip = 1#64 → esPtr ≠ 0#64 ∧ x27Val = 2080#64 ∧
      extraEs = (ptsTo esBuf .full self.es ∗ ByteVecTail m.Block esCap esBuf self.es.length ∗ m.Block esPtr 2080))
    (hfl_or : wasFlip = 0#64 ∨ wasFlip = 1#64)
    (hpa1 : pa - sendCt2PhysNeed deps self.ct1.length + mallocPhysCost 128 +
      maxAllocPhysBound (2 * (self.ct1.length + 128)) +
      optAllocPhysCost (self.ct1.length + 171) + deps.hmacPhysNeed ≤ pa1)
    (hsa1 : sa - sendCt2SlotsNeed deps + 100 + deps.hmacSlotsNeed ≤ sa1) :
    (ptsToUninit outPtr 104 ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 rkCap) ∗ ptsToU64 (selfPtr + 8#64) .full rkBuf ∗
      ptsToU64 (selfPtr + 16#64) .full (BitVec.ofNat 64 self.auth.rootKey.length) ∗
      ptsToU64 (selfPtr + 24#64) .full (BitVec.ofNat 64 mkCap) ∗
      ptsTo rkBuf .full self.auth.rootKey ∗ ByteVecTail m.Block rkCap rkBuf self.auth.rootKey.length ∗
      ptsTo mkBuf .full self.auth.macKey ∗ ByteVecTail m.Block mkCap mkBuf self.auth.macKey.length ∗
      ptsToU64 (selfPtr + 32#64) .full mkBuf ∗ ptsToU64 (selfPtr + 40#64) .full (BitVec.ofNat 64 self.auth.macKey.length) ∗
      ptsToU64 (selfPtr + 48#64) .full (BitVec.ofNat 64 esCap) ∗ ptsToU64 (selfPtr + 56#64) .full esBuf ∗
      ptsToU64 (selfPtr + 64#64) .full (BitVec.ofNat 64 self.es.length) ∗ ptsToU64 (selfPtr + 72#64) .full (BitVec.ofNat 64 ekCap) ∗
      ptsToU64 (selfPtr + 80#64) .full ekBuf ∗ ptsToU64 (selfPtr + 88#64) .full (BitVec.ofNat 64 self.ek.length) ∗
      ptsTo (selfPtr + 96#64) .full (leBytes128 (ct1Buf ++ BitVec.ofNat 64 ct1Cap)) ∗
      ptsToU64 (selfPtr + 112#64) .full (BitVec.ofNat 64 self.ct1.length) ∗ ptsToU64 (selfPtr + 120#64) .full self.epoch ∗
      ptsTo ekBuf .full self.ek ∗ ByteVecTail m.Block ekCap ekBuf self.ek.length ∗
      ptsTo esPtr .full esVec.toList ∗ extraEs ∗
      (if wasFlip = 0#64 then ByteVecTail m.Block esCap esBuf self.es.length else emp) ∗
      ptsTo ct1Buf .full self.ct1 ∗ ByteVecTail m.Block ct1Cap ct1Buf self.ct1.length ∗
      ptsToUninit (ab 0) 8 ∗
      ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 esCap) ∗
      ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 ekCap) ∗
      ptsToU64 (ab 0 + 24#64) .full self.epoch ∗
      ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 ct1Cap) ∗
      ptsToU64 (ab 0 + 40#64) .full ct1Buf ∗
      ptsToU64 (ab 0 + 48#64) .full (BitVec.ofNat 64 self.ct1.length) ∗
      ptsToUninit (ab 0 + 56#64) 8 ∗
      ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 self.es.length) ∗
      ptsToUninit (ab 0 + 72#64) 168 ∗
      m.Heap pa1 sa1 ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗ ctx ∗
      ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢
    (sendCt2Bctx deps outPtr selfPtr self res dqLog logVal pa sa ab).wpBlk 24
      [.int .w64 esBuf, .int .w64 ekBuf, .int .w64 mkBuf,
       .int .w64 (BitVec.ofNat 64 self.auth.macKey.length),
       .int .w64 (BitVec.ofNat 64 self.ek.length),
       .int .w64 (ab 0 + 240#64), .int .w64 outPtr, .int .w64 selfPtr,
       .int .w64 x27Val, .int .w64 esPtr, .int .w64 wasFlip] := by
  let ct2 := (K.encaps2 esVec ekVec).toList
  have hct2_len : ct2.length = 128 := by simp [ct2]
  prog_enter; prog_steps_block
  refine entails_ite_false (by rw [hek_len]; decide) ?_
  prog_enter; prog_steps_block
  refine entails_ite_false (by simp [beq_false_of_ne hek_ne]) ?_
  rw [ptsToUninit_168_split_b26 (ab 0 + 72#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter; prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 self.es.length) ∗ ptsToUninit (ab 0 + 72#64) 120) ∗ _) ?_
  refine elim_bupd_wpOps_sep_l (by simpa [BitVec.add_assoc] using bupd_reclaim_u64_to_128 (ab 0 + 64#64) (BitVec.ofNat 64 self.es.length)) ?_
  conv in ptsTo ekBuf .full self.ek => rw [← hekVec_eq]
  prog_ext_call! (sendCt2Ext_call_encaps2 esPtr ekBuf (ab 0 + 64#64) esVec ekVec) => _
  · exact ⟨rfl, rfl, rfl, hesPtr_bnd, by omega, add_ofNat_bound (ptr := ab 0) (n1 := 64) (n2 := 128) (by omega)⟩
  · prog_ext_call! sendCt2Ext_call_shim => _
    prog_steps_block
    prog_ext_call! (sendCt2Ext_call_alloc pa1 sa1) => ct2Buf
    · have hs128 := mallocSlotsCost_le_32 128
      have hr128 : (128#64 : BitVec 64).toNat = 128 := rfl
      exact ⟨by decide, by decide, by decide, by decide,
        by rw [hr128]; omega, by rw [hr128]; omega⟩
    · rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hct2_ne, _, _, hct2_bnd⟩ => ?_
      have hreq128 : (128#64 : BitVec 64).toNat = 128 := rfl
      rw [hreq128] at hct2_bnd ⊢
      prog_steps_block
      refine entails_ite_false (by simp [beq_false_of_ne hct2_ne]) ?_
      have hct2_ab : ptsTo (ab 0 + 64#64) .full (K.encaps2 esVec ekVec).toList =
          (ptsTo (ab 0 + 64#64) .full (leBytes128 (word128OfBytesLE (ct2.take 16) 0)) ∗
           ptsTo (ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 16).take 16) 0)) ∗
           ptsTo (ab 0 + 96#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 32).take 16) 0)) ∗
           ptsTo (ab 0 + 112#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 48).take 16) 0)) ∗
           ptsTo (ab 0 + 128#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 64).take 16) 0)) ∗
           ptsTo (ab 0 + 144#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 80).take 16) 0)) ∗
           ptsTo (ab 0 + 160#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 96).take 16) 0)) ∗
           ptsTo (ab 0 + 176#64) .full (leBytes128 (word128OfBytesLE (ct2.drop 112) 0))) := by
        simpa only [ct2, BitVec.add_assoc, BitVec.reduceAdd] using ptsTo_128_split_8x16_le (ab 0 + 64#64) hct2_len
      rw [hct2_ab, ptsToUninit_128_split_8x16 ct2Buf]
      prog_enter; prog_steps_block
      have hct2_join :
          (ptsTo ct2Buf .full (leBytes128 (word128OfBytesLE (ct2.take 16) 0)) ∗
           ptsTo (ct2Buf + 16#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 16).take 16) 0)) ∗
           ptsTo (ct2Buf + 32#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 32).take 16) 0)) ∗
           ptsTo (ct2Buf + 48#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 48).take 16) 0)) ∗
           ptsTo (ct2Buf + 64#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 64).take 16) 0)) ∗
           ptsTo (ct2Buf + 80#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 80).take 16) 0)) ∗
           ptsTo (ct2Buf + 96#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 96).take 16) 0)) ∗
           ptsTo (ct2Buf + 112#64) .full (leBytes128 (word128OfBytesLE (ct2.drop 112) 0))) =
          ptsTo ct2Buf .full ct2 := (ptsTo_128_split_8x16_le ct2Buf hct2_len).symm
      have hab64_join :
          (ptsTo (ab 0 + 64#64) .full (leBytes128 (word128OfBytesLE (ct2.take 16) 0)) ∗
           ptsTo (ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 16).take 16) 0)) ∗
           ptsTo (ab 0 + 96#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 32).take 16) 0)) ∗
           ptsTo (ab 0 + 112#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 48).take 16) 0)) ∗
           ptsTo (ab 0 + 128#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 64).take 16) 0)) ∗
           ptsTo (ab 0 + 144#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 80).take 16) 0)) ∗
           ptsTo (ab 0 + 160#64) .full (leBytes128 (word128OfBytesLE ((ct2.drop 96).take 16) 0)) ∗
           ptsTo (ab 0 + 176#64) .full (leBytes128 (word128OfBytesLE (ct2.drop 112) 0))) =
          ptsTo (ab 0 + 64#64) .full ct2 := by
        simpa only [ct2] using hct2_ab.symm
      refine Entails.trans (by sep_rw [hct2_join, hab64_join]; exact Entails.rfl) ?_
      rw [hekVec_eq]
      have hpa2 : pa - sendCt2PhysNeed deps self.ct1.length + maxAllocPhysBound (2 * (self.ct1.length + 128)) +
          optAllocPhysCost (self.ct1.length + 171) + deps.hmacPhysNeed ≤ pa1 - mallocPhysCost 128 := by omega
      have hsa2 : sa - sendCt2SlotsNeed deps + 68 + deps.hmacSlotsNeed ≤ sa1 - mallocSlotsCost 128 := by
        have := mallocSlotsCost_le_32 128; omega
      have hB29 := sendCt2_b29 deps outPtr selfPtr self res dqLog logVal pa sa ab hab_bnd hab_mod8 hout_bnd
        hctLabel_bnd hlog_le esVec ekVec hmacKey_lt hmacData_lt hres_eq rkCap mkCap esCap ekCap ct1Cap
        rkBuf mkBuf esBuf ekBuf ct1Buf ct2Buf
        hrk_le hrk_cap hrk_ne hrk_buf hmk_le hmk_cap hmk_ne hmk_buf
        hes_le hes_cap hes_ne hek_le hek_cap hek_ne hct1_le hct1_cap hct1_ne hct1_buf hct2_ne hct2_bnd
        (pa1 - mallocPhysCost 128) (sa1 - mallocSlotsCost 128) hpa2 hsa2
      rcases hfl_or with rfl | rfl
      · rcases hfl0 rfl with ⟨rfl, rfl, hes_eq⟩
        refine entails_ite_true (by decide) ?_
        rw [← hes_eq]; simp only [↓reduceIte, emp_sepConj]
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToUninit (ab 0 + 56#64) 8 ∗ ptsTo (ab 0 + 64#64) .full ct2 ∗ ptsToUninit (ab 0 + 192#64) 48) ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ (by simpa [BitVec.add_assoc] using bupd_reclaim_ab184_b27 (ab 0 + 56#64) ct2 hct2_len)) ?_
        exact Entails.trans (by sep_perm) hB29
      · rcases hfl1 rfl with ⟨hesPtr_ne, rfl, rfl⟩
        refine entails_ite_false (by decide) ?_
        simp only [show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
        prog_enter; prog_steps_block
        have hes_recl : ptsTo esPtr .full esVec.toList ⊢ |==> ptsToUninit esPtr 2080 := by
          simpa only [List.Vector.toList_length] using AtomSep.ptsTo_uninit_of_full esPtr esVec.toList
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToUninit (ab 0 + 56#64) 8 ∗ ptsTo (ab 0 + 64#64) .full ct2 ∗ ptsToUninit (ab 0 + 192#64) 48) ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ (by simpa [BitVec.add_assoc] using bupd_reclaim_ab184_b27 (ab 0 + 56#64) ct2 hct2_len)) ?_
        refine Entails.trans (by sep_perm : _ ⊢ ptsTo esPtr .full esVec.toList ∗ _) ?_
        refine elim_bupd_wpOps_sep_l hes_recl ?_
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToUninit esPtr 2080 ∗ m.Block esPtr 2080 ∗
           m.Heap (pa1 - mallocPhysCost 128) (sa1 - mallocSlotsCost 128)) ∗ _) ?_
        refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 (P := sendCt2Prog) rfl
          (sendCt2Ext_call_dealloc esPtr 2080 (pa1 - mallocPhysCost 128) (sa1 - mallocSlotsCost 128))
          (xs := [esPtr, 2080#64, 1#64]) rfl rfl
          (sepConj_mono_left _ (by dsimp only [deallocPre]; exact AtomSep.pure_sepConj_intro_left ⟨rfl, hesPtr_ne⟩ Entails.rfl)) ?_
        dsimp only [deallocPost]
        prog_term; exact Entails.trans (by sep_perm) hB29

set_option maxHeartbeats 800000 in
/-- Phase B18–B23: `needsFlip = true` — check log level, alloc `flipBuf`, `memcpy`, SIMD `rev16` loop, jump to B24. -/
private theorem sendCt2_b18 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr : BitVec 64) (self : Ct1SentEkReceived (spqrAuthApi F))
    (res : Ct2Sent (spqrAuthApi F) × List (BitVec 8) × List (BitVec 8))
    (dqLog : Dfrac) (logVal : BitVec 64) (pa sa : Nat) (ab : AllocaId → BitVec 64)
    (hab_bnd : (ab 0).toNat + 240 ≤ 2 ^ 64) (hab_mod8 : (ab 0).toNat % 8 = 0)
    (hout_bnd : outPtr.toNat + 0x68 ≤ 2 ^ 64) (hctLabel_bnd : (pl.atomAddr ctLabelAtom.id).toNat + ctLabelAtom.size ≤ 2 ^ 48)
    (hpa_need : sendCt2PhysNeed deps self.ct1.length ≤ pa) (hsa_need : sendCt2SlotsNeed deps ≤ sa)
    (hlog_le : logVal.toNat ≤ 1)
    (esVec : List.Vector (BitVec 8) 2080) (ekVec : List.Vector (BitVec 8) 1152)
    (hes_len : self.es.length = 2080) (hek_len : self.ek.length = 1152)
    (hesVec_eq : esVec.toList = if issue1275NeedsFlip ((self.es.drop 1536).take 512) then
      flipEndiannessOfEncapsulationStateBytes self.es else self.es)
    (hekVec_eq : ekVec.toList = self.ek)
    (hmacKey_lt : self.auth.macKey.length < 2 ^ 32)
    (hmacData_lt : (Authenticator.ctLabel ++ toBEBytes 8 self.epoch ++ self.ct1 ++ (K.encaps2 esVec ekVec).toList).length < 2 ^ 32)
    (hres_eq : res = ({ auth := self.auth, epoch := self.epoch }, (K.encaps2 esVec ekVec).toList,
      (CryptoGames.HMAC.hmacWith F self.auth.macKey
        (Authenticator.ctLabel ++ toBEBytes 8 self.epoch ++ (self.ct1 ++ (K.encaps2 esVec ekVec).toList))).take 32))
    (rkCap mkCap esCap ekCap ct1Cap : Nat)
    (rkBuf mkBuf esBuf ekBuf ct1Buf : BitVec 64)
    (hrk_le : self.auth.rootKey.length ≤ rkCap) (hrk_cap : rkCap < 2 ^ 63) (hrk_ne : rkBuf ≠ 0#64) (hrk_buf : rkBuf.toNat + rkCap ≤ 2 ^ 64)
    (hmk_le : self.auth.macKey.length ≤ mkCap) (hmk_cap : mkCap < 2 ^ 63) (hmk_ne : mkBuf ≠ 0#64) (hmk_buf : mkBuf.toNat + mkCap ≤ 2 ^ 64)
    (hes_le : self.es.length ≤ esCap) (hes_cap : esCap < 2 ^ 63) (hes_ne : esBuf ≠ 0#64) (hes_buf : esBuf.toNat + esCap ≤ 2 ^ 64)
    (hek_le : self.ek.length ≤ ekCap) (hek_cap : ekCap < 2 ^ 63) (hek_ne : ekBuf ≠ 0#64) (hek_buf : ekBuf.toNat + ekCap ≤ 2 ^ 64)
    (hct1_le : self.ct1.length ≤ ct1Cap) (hct1_cap : ct1Cap < 2 ^ 63) (hct1_ne : ct1Buf ≠ 0#64) (hct1_buf : ct1Buf.toNat + ct1Cap ≤ 2 ^ 64)
    (hnf : issue1275NeedsFlip ((self.es.drop 1536).take 512) = true) :
    (ptsToUninit outPtr 104 ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 rkCap) ∗ ptsToU64 (selfPtr + 8#64) .full rkBuf ∗
      ptsToU64 (selfPtr + 16#64) .full (BitVec.ofNat 64 self.auth.rootKey.length) ∗
      ptsToU64 (selfPtr + 24#64) .full (BitVec.ofNat 64 mkCap) ∗
      ptsTo rkBuf .full self.auth.rootKey ∗ ByteVecTail m.Block rkCap rkBuf self.auth.rootKey.length ∗
      ptsTo mkBuf .full self.auth.macKey ∗ ByteVecTail m.Block mkCap mkBuf self.auth.macKey.length ∗
      ptsToU64 (selfPtr + 32#64) .full mkBuf ∗ ptsToU64 (selfPtr + 40#64) .full (BitVec.ofNat 64 self.auth.macKey.length) ∗
      ptsToU64 (selfPtr + 48#64) .full (BitVec.ofNat 64 esCap) ∗ ptsToU64 (selfPtr + 56#64) .full esBuf ∗
      ptsToU64 (selfPtr + 64#64) .full (BitVec.ofNat 64 self.es.length) ∗ ptsToU64 (selfPtr + 72#64) .full (BitVec.ofNat 64 ekCap) ∗
      ptsToU64 (selfPtr + 80#64) .full ekBuf ∗ ptsToU64 (selfPtr + 88#64) .full (BitVec.ofNat 64 self.ek.length) ∗
      ptsTo (selfPtr + 96#64) .full (leBytes128 (ct1Buf ++ BitVec.ofNat 64 ct1Cap)) ∗
      ptsToU64 (selfPtr + 112#64) .full (BitVec.ofNat 64 self.ct1.length) ∗ ptsToU64 (selfPtr + 120#64) .full self.epoch ∗
      ptsTo esBuf .full self.es ∗ ByteVecTail m.Block esCap esBuf self.es.length ∗
      ptsTo ekBuf .full self.ek ∗ ByteVecTail m.Block ekCap ekBuf self.ek.length ∗
      ptsTo ct1Buf .full self.ct1 ∗ ByteVecTail m.Block ct1Cap ct1Buf self.ct1.length ∗
      ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 esCap) ∗
      ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 ekCap) ∗
      ptsToU64 (ab 0 + 24#64) .full self.epoch ∗ ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 ct1Cap) ∗
      ptsToU64 (ab 0 + 40#64) .full ct1Buf ∗ ptsToU64 (ab 0 + 48#64) .full (BitVec.ofNat 64 self.ct1.length) ∗
      ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 self.es.length) ∗
      ptsToUninit (ab 0 + 72#64) 168 ∗ m.Heap pa sa ∗
      ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗ ctx ∗
      ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢
    (sendCt2Bctx deps outPtr selfPtr self res dqLog logVal pa sa ab).wpBlk 18
      [.int .w64 esBuf, .int .w64 ekBuf, .int .w64 mkBuf,
       .int .w64 (BitVec.ofNat 64 self.auth.macKey.length),
       .int .w64 (BitVec.ofNat 64 self.ek.length),
       .int .w64 (ab 0 + 240#64), .int .w64 outPtr, .int .w64 selfPtr] := by
  have hsym0 : pl.symAddr extMaxLogLevelFilterSym =
      (sendCt2Ext F K pl m.Heap m.Block deps.hmacPhysNeed deps.hmacSlotsNeed).symAddr 0 := rfl
  rw [hsym0]
  prog_enter; prog_steps_block
  refine entails_ite_true (by
    rw [BitVec.ult_eq_decide]; simp [show (3#64 : BitVec 64).toNat = 3 from rfl]; omega) ?_
  rw [← hsym0]
  prog_enter
  prog_ext_call! sendCt2Ext_call_shim => _
  prog_steps_block
  prog_ext_call! (sendCt2Ext_call_alloc pa sa) => flipBuf
  · have hs2080 := mallocSlotsCost_le_32 2080
    have hr2080 : (2080#64 : BitVec 64).toNat = 2080 := rfl
    exact ⟨by decide, by decide, by decide, by decide,
      by rw [hr2080]; dsimp only [sendCt2PhysNeed] at hpa_need; omega,
      by rw [hr2080]; dsimp only [sendCt2SlotsNeed] at hsa_need; omega⟩
  · rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hfl_ne, _, _, hfl_bnd⟩ => ?_
    have hreq2080 : (2080#64 : BitVec 64).toNat = 2080 := rfl
    rw [hreq2080] at hfl_bnd ⊢
    prog_steps_block
    refine entails_ite_false (by simp [beq_false_of_ne hfl_ne]) ?_
    prog_enter; prog_steps_block
    conv in ptsToUninit flipBuf 2080 => rw [← hreq2080]
    prog_ext_call! (sendCt2Ext_call_memcpy self.es) => rvMc
    prog_steps_block
    have hflip_split : ptsTo flipBuf .full self.es =
        (ptsTo flipBuf .full (self.es.take 2048) ∗ ptsTo (flipBuf + 2048#64) .full (self.es.drop 2048)) := by
      have := ptsTo_append (addr := flipBuf) (dq := .full) (bs1 := self.es.take 2048) (bs2 := self.es.drop 2048) (by simp [hes_len])
      rw [List.take_append_drop] at this
      simpa [hes_len] using this
    rw [hflip_split]
    -- B22 SIMD rev16 loop over 64*(rem+1) bytes starting at flipBuf + off
    have hB22 : ∀ (rem off : Nat) (bs : List (BitVec 8)) (R : SepProp),
        off + 64 * (rem + 1) = 2048 → bs.length = 64 * (rem + 1) →
        ((ptsTo (flipBuf + BitVec.ofNat 64 off) .full (swapAdjacentPairs bs) ∗ R) ⊢
          (sendCt2Bctx deps outPtr selfPtr self res dqLog logVal pa sa ab).wpBlk 23
            [.int .w64 esBuf, .int .w64 ekBuf, .int .w64 mkBuf,
             .int .w64 (BitVec.ofNat 64 self.auth.macKey.length),
             .int .w64 (BitVec.ofNat 64 self.ek.length),
             .int .w64 (ab 0 + 240#64), .int .w64 outPtr, .int .w64 selfPtr,
             .int .w64 2080#64, .int .w64 flipBuf]) →
        (ptsTo (flipBuf + BitVec.ofNat 64 off) .full bs ∗ R) ⊢
          (sendCt2Bctx deps outPtr selfPtr self res dqLog logVal pa sa ab).wpBlk 22
            [.int .w64 esBuf, .int .w64 ekBuf, .int .w64 mkBuf,
             .int .w64 (BitVec.ofNat 64 self.auth.macKey.length),
             .int .w64 (BitVec.ofNat 64 self.ek.length),
             .int .w64 (ab 0 + 240#64), .int .w64 outPtr, .int .w64 selfPtr,
             .int .w64 (BitVec.ofNat 64 off), .int .w64 2080#64, .int .w64 flipBuf] := by
      intro rem; induction rem with
      | zero =>
        intro off bs R hoff hlen hk
        have h64 : bs.length = 64 := by omega
        rw [ptsTo_64_split (flipBuf + BitVec.ofNat 64 off) h64]
        prog_enter; prog_steps_block
        refine Entails.trans (by
          rw [← join_swap64 (flipBuf + BitVec.ofNat 64 off) h64]; sep_perm :
          _ ⊢ ptsTo (flipBuf + BitVec.ofNat 64 off) .full (swapAdjacentPairs bs) ∗ R) ?_
        have hdone : (BitVec.ofNat 64 off + 64#64 == 2048#64) = true := by
          rw [show BitVec.ofNat 64 off + 64#64 = 2048#64 by rw [← BitVec.ofNat_add, hoff]]; decide
        refine entails_ite_true hdone ?_
        exact hk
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
        prog_enter; prog_steps_block
        refine Entails.trans (by
          rw [← join_swap64 (flipBuf + BitVec.ofNat 64 off) hhd_len]; sep_perm :
          _ ⊢ ptsTo (flipBuf + BitVec.ofNat 64 off) .full (swapAdjacentPairs (bs.take 64)) ∗
            ptsTo (flipBuf + BitVec.ofNat 64 (off + 64)) .full (bs.drop 64) ∗ R) ?_
        have hadd64 : BitVec.ofNat 64 off + 64#64 = BitVec.ofNat 64 (off + 64) := by rw [BitVec.ofNat_add]
        have hcont : ¬ ((BitVec.ofNat 64 off + 64#64 == 2048#64) = true) := by
          rw [hadd64]
          have hne : BitVec.ofNat 64 (off + 64) ≠ 2048#64 := fun heq => by
            have ht := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
            change off + 64 = 2048 at ht; omega
          simp [beq_false_of_ne hne]
        refine entails_ite_false hcont ?_
        rw [hadd64]
        refine Entails.trans (by sep_perm)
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
        exact Entails.trans (by rw [← hjoin_sw]; sep_perm) hk
    have hflip0 : flipBuf + 0#64 = flipBuf := BitVec.add_zero flipBuf
    refine Entails.trans (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, hflip0]; sep_perm)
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
    refine Entails.trans (by sep_rw [hflip_rejoin]; exact Entails.rfl) ?_
    prog_enter; prog_steps_block
    have hs2080 := mallocSlotsCost_le_32 2080
    exact Entails.trans (by simp only [show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]; sep_perm)
      (sendCt2_b24 deps outPtr selfPtr self res dqLog logVal pa sa ab hab_bnd hab_mod8 hout_bnd hctLabel_bnd hlog_le
        esVec ekVec hek_len hekVec_eq hmacKey_lt hmacData_lt hres_eq
        rkCap mkCap esCap ekCap ct1Cap rkBuf mkBuf esBuf ekBuf ct1Buf
        hrk_le hrk_cap hrk_ne hrk_buf hmk_le hmk_cap hmk_ne hmk_buf
        hes_le hes_cap hes_ne hek_le hek_cap hek_ne hek_buf hct1_le hct1_cap hct1_ne hct1_buf
        flipBuf 1#64 2080#64 (pa - mallocPhysCost 2080) (sa - mallocSlotsCost 2080)
        (ptsTo esBuf .full self.es ∗ ByteVecTail m.Block esCap esBuf self.es.length ∗ m.Block flipBuf 2080)
        hfl_bnd (fun h => absurd h (by decide)) (fun _ => ⟨hfl_ne, rfl, rfl⟩) (Or.inr rfl)
        (by dsimp only [sendCt2PhysNeed] at hpa_need ⊢; omega)
        (by dsimp only [sendCt2SlotsNeed] at hsa_need ⊢; omega))

/-- Phase B4–B14: scan `self.es[1536..2048)` for `issue1275NeedsFlip`. -/
private theorem sendCt2_b4 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr selfPtr : BitVec 64) (self : Ct1SentEkReceived (spqrAuthApi F))
    (res : Ct2Sent (spqrAuthApi F) × List (BitVec 8) × List (BitVec 8))
    (dqLog : Dfrac) (logVal : BitVec 64) (pa sa : Nat) (ab : AllocaId → BitVec 64)
    (mkBuf esBuf ekBuf : BitVec 64)
    (n off : Nat) (scanRest : List (BitVec 8)) (R : SepProp)
    (hoff : 1536 + off + 2 * (n + 1) = 2048) (hlen : scanRest.length = 2 * (n + 1))
    (hk17 : issue1275NeedsFlip scanRest = false →
      (ptsTo (esBuf + BitVec.ofNat 64 (1536 + off)) .full scanRest ∗ R) ⊢
      (sendCt2Bctx deps outPtr selfPtr self res dqLog logVal pa sa ab).wpBlk 17
        [.int .w64 esBuf, .int .w64 ekBuf, .int .w64 mkBuf,
         .int .w64 (BitVec.ofNat 64 self.auth.macKey.length),
         .int .w64 (BitVec.ofNat 64 self.ek.length),
         .int .w64 (ab 0 + 240#64), .int .w64 outPtr, .int .w64 selfPtr])
    (hk15 : issue1275NeedsFlip scanRest = false →
      (ptsTo (esBuf + BitVec.ofNat 64 (1536 + off)) .full scanRest ∗ R) ⊢
      (sendCt2Bctx deps outPtr selfPtr self res dqLog logVal pa sa ab).wpBlk 15
        [.int .w64 esBuf, .int .w64 ekBuf, .int .w64 mkBuf,
         .int .w64 (BitVec.ofNat 64 self.auth.macKey.length),
         .int .w64 (BitVec.ofNat 64 self.ek.length),
         .int .w64 (ab 0 + 240#64), .int .w64 outPtr, .int .w64 selfPtr])
    (hk24 : issue1275NeedsFlip scanRest = false →
      (ptsTo (esBuf + BitVec.ofNat 64 (1536 + off)) .full scanRest ∗ R) ⊢
      (sendCt2Bctx deps outPtr selfPtr self res dqLog logVal pa sa ab).wpBlk 24
        [.int .w64 esBuf, .int .w64 ekBuf, .int .w64 mkBuf,
         .int .w64 (BitVec.ofNat 64 self.auth.macKey.length),
         .int .w64 (BitVec.ofNat 64 self.ek.length),
         .int .w64 (ab 0 + 240#64), .int .w64 outPtr, .int .w64 selfPtr,
         .int .w64 0xffffffffffffffff#64, .int .w64 esBuf, .int .w64 0#64])
    (hk18 : issue1275NeedsFlip scanRest = true →
      (ptsTo (esBuf + BitVec.ofNat 64 (1536 + off)) .full scanRest ∗ R) ⊢
      (sendCt2Bctx deps outPtr selfPtr self res dqLog logVal pa sa ab).wpBlk 18
        [.int .w64 esBuf, .int .w64 ekBuf, .int .w64 mkBuf,
         .int .w64 (BitVec.ofNat 64 self.auth.macKey.length),
         .int .w64 (BitVec.ofNat 64 self.ek.length),
         .int .w64 (ab 0 + 240#64), .int .w64 outPtr, .int .w64 selfPtr]) :
    (ptsTo (esBuf + BitVec.ofNat 64 (1536 + off)) .full scanRest ∗ R) ⊢
    (sendCt2Bctx deps outPtr selfPtr self res dqLog logVal pa sa ab).wpBlk 4
      [.int .w64 esBuf, .int .w64 ekBuf, .int .w64 mkBuf,
       .int .w64 (BitVec.ofNat 64 self.auth.macKey.length),
       .int .w64 (BitVec.ofNat 64 self.ek.length),
       .int .w64 (ab 0 + 240#64), .int .w64 2#64, .int .w64 0xfffe#64,
       .int .w64 outPtr, .int .w64 selfPtr,
       .int .w64 (esBuf + BitVec.ofNat 64 (1536 + off)),
       .int .w64 (BitVec.ofNat 64 (2 * (n + 1))), .int .w64 0xffff#64,
       .int .w64 0xffffffffffffffff#64] := by
  let bctx := sendCt2Bctx deps outPtr selfPtr self res dqLog logVal pa sa ab
  -- Shared B5 classifier for one u16 word `(b0, b1)` at `esBuf + (1536 + off)`
  have hB5 : ∀ (n' off' : Nat) (b0 b1 : BitVec 8) (rest : List (BitVec 8)) (R' : SepProp),
      1536 + off' + 2 * (n' + 1) = 2048 → rest.length = 2 * n' →
      (issue1275NeedsFlip (b0 :: b1 :: rest) = false →
        (ptsTo (esBuf + BitVec.ofNat 64 (1536 + off')) .full (b0 :: b1 :: rest) ∗ R') ⊢
        bctx.wpBlk 15 [.int .w64 esBuf, .int .w64 ekBuf, .int .w64 mkBuf,
          .int .w64 (BitVec.ofNat 64 self.auth.macKey.length), .int .w64 (BitVec.ofNat 64 self.ek.length),
          .int .w64 (ab 0 + 240#64), .int .w64 outPtr, .int .w64 selfPtr]) →
      (issue1275NeedsFlip (b0 :: b1 :: rest) = false →
        (ptsTo (esBuf + BitVec.ofNat 64 (1536 + off')) .full (b0 :: b1 :: rest) ∗ R') ⊢
        bctx.wpBlk 24 [.int .w64 esBuf, .int .w64 ekBuf, .int .w64 mkBuf,
          .int .w64 (BitVec.ofNat 64 self.auth.macKey.length), .int .w64 (BitVec.ofNat 64 self.ek.length),
          .int .w64 (ab 0 + 240#64), .int .w64 outPtr, .int .w64 selfPtr,
          .int .w64 0xffffffffffffffff#64, .int .w64 esBuf, .int .w64 0#64]) →
      (issue1275NeedsFlip (b0 :: b1 :: rest) = true →
        (ptsTo (esBuf + BitVec.ofNat 64 (1536 + off')) .full (b0 :: b1 :: rest) ∗ R') ⊢
        bctx.wpBlk 18 [.int .w64 esBuf, .int .w64 ekBuf, .int .w64 mkBuf,
          .int .w64 (BitVec.ofNat 64 self.auth.macKey.length), .int .w64 (BitVec.ofNat 64 self.ek.length),
          .int .w64 (ab 0 + 240#64), .int .w64 outPtr, .int .w64 selfPtr]) →
      (issue1275NeedsFlip (b0 :: b1 :: rest) = issue1275NeedsFlip rest →
        (ptsToU16 (esBuf + BitVec.ofNat 64 (1536 + off')) .full (u16OfPairLE b0 b1) ∗
         ptsTo (esBuf + BitVec.ofNat 64 (1536 + off') + 2#64) .full rest ∗ R') ⊢
        bctx.wpBlk 3 [.int .w64 esBuf, .int .w64 ekBuf, .int .w64 mkBuf,
          .int .w64 (BitVec.ofNat 64 self.auth.macKey.length), .int .w64 (BitVec.ofNat 64 self.ek.length),
          .int .w64 (ab 0 + 240#64), .int .w64 2#64, .int .w64 0xfffe#64,
          .int .w64 outPtr, .int .w64 selfPtr,
          .int .w64 (esBuf + BitVec.ofNat 64 (1536 + off')),
          .int .w64 (BitVec.ofNat 64 (2 * (n' + 1))), .int .w64 0xffff#64,
          .int .w64 0xffffffffffffffff#64, .int .w64 2#64]) →
      (ptsToU16 (esBuf + BitVec.ofNat 64 (1536 + off')) .full (u16OfPairLE b0 b1) ∗
       ptsTo (esBuf + BitVec.ofNat 64 (1536 + off') + 2#64) .full rest ∗ R') ⊢
      bctx.wpBlk 5 [.int .w64 esBuf, .int .w64 ekBuf, .int .w64 mkBuf,
        .int .w64 (BitVec.ofNat 64 self.auth.macKey.length), .int .w64 (BitVec.ofNat 64 self.ek.length),
        .int .w64 (ab 0 + 240#64), .int .w64 2#64, .int .w64 0xfffe#64,
        .int .w64 outPtr, .int .w64 selfPtr,
        .int .w64 (esBuf + BitVec.ofNat 64 (1536 + off')),
        .int .w64 (BitVec.ofNat 64 (2 * (n' + 1))), .int .w64 0xffff#64,
        .int .w64 0xffffffffffffffff#64, .int .w64 2#64] := by
    intro n' off' b0 b1 rest R' hoff' hrest hk15' hk24' hk18' hk3'
    have hrejoin : (ptsToU16 (esBuf + BitVec.ofNat 64 (1536 + off')) .full (u16OfPairLE b0 b1) ∗
        ptsTo (esBuf + BitVec.ofNat 64 (1536 + off') + 2#64) .full rest) =
        ptsTo (esBuf + BitVec.ofNat 64 (1536 + off')) .full (b0 :: b1 :: rest) :=
      (ptsTo_cons_cons_eq_u16 _ b0 b1 rest (by omega)).symm
    set w := u16OfPairLE b0 b1
    have htrunc_zext : BitVec.truncate 32 (w.zeroExtend 64) = w.zeroExtend 32 := by bv_solve
    prog_enter; prog_steps_block
    by_cases hw_le511 : w.toNat ≤ 511
    · refine entails_ite_true ((sle32_zext16_iff w 511#16).mpr hw_le511) ?_
      prog_enter; prog_steps_block
      by_cases hw0 : w = 0#16
      · refine entails_ite_false (by rw [htrunc_zext, hw0]; decide) ?_
        have hnf_eq : issue1275NeedsFlip (b0 :: b1 :: rest) = issue1275NeedsFlip rest := by
          rw [issue1275NeedsFlip_cons_cons]; simp [w, hw0]
        exact Entails.trans (by sep_perm) (hk3' hnf_eq)
      · refine entails_ite_true (by
          rw [htrunc_zext]
          have h := fun h => hw0 ((eq32_zext16_iff w 0#16).mp h)
          simp [bne]; exact h) ?_
        prog_enter; prog_steps_block
        by_cases hw12 : w = 1#16 ∨ w = 2#16
        · refine entails_ite_true (by
            rw [htrunc_zext, BitVec.ult_eq_decide, decide_eq_true_eq]; exact (sub1_lt2_iff w hw0).mpr hw12) ?_
          have hnf : issue1275NeedsFlip (b0 :: b1 :: rest) = false := by
            rw [issue1275NeedsFlip_cons_cons]; rcases hw12 with h | h <;> simp [w, h]
          exact Entails.trans (by sep_rw [hrejoin]; sep_perm) (hk24' hnf)
        · refine entails_ite_false (by
            rw [htrunc_zext, BitVec.ult_eq_decide, decide_eq_true_eq]; intro h; exact hw12 ((sub1_lt2_iff w hw0).mp h)) ?_
          prog_enter; prog_steps_block
          by_cases hw100 : w = 0x100#16
          · refine entails_ite_true (by rw [htrunc_zext, hw100]; decide) ?_
            have hnf : issue1275NeedsFlip (b0 :: b1 :: rest) = true := by
              rw [issue1275NeedsFlip_cons_cons]; simp [w, hw100]
            exact Entails.trans (by sep_rw [hrejoin]; sep_perm) (hk18' hnf)
          · refine entails_ite_false (by
              rw [htrunc_zext]; simp [beq_iff_eq]; intro h; exact hw100 ((eq32_zext16_iff w 0x100#16).mp h)) ?_
            prog_enter; prog_term
            have hnf := needsFlip_false_of_low b0 b1 rest hw0 hw_le511 hw12 hw100
            exact Entails.trans (by sep_rw [hrejoin]; sep_perm) (hk15' hnf)
    · have hw_gt511 : 512 ≤ w.toNat := by omega
      refine entails_ite_false (by
        intro h; exact hw_le511 ((sle32_zext16_iff w 511#16).mp h)) ?_
      prog_enter; prog_steps_block
      by_cases hw_le_fffe : w.toNat ≤ 0xfffe
      · refine entails_ite_true (by
          rw [htrunc_zext]; exact (sle32_zext16_iff w 0xfffe#16).mpr hw_le_fffe) ?_
        prog_enter; prog_steps_block
        by_cases hw200 : w = 0x200#16
        · refine entails_ite_true (by rw [htrunc_zext, hw200]; decide) ?_
          have hnf : issue1275NeedsFlip (b0 :: b1 :: rest) = true := by
            rw [issue1275NeedsFlip_cons_cons]; simp [w, hw200]
          exact Entails.trans (by sep_rw [hrejoin]; sep_perm) (hk18' hnf)
        · refine entails_ite_false (by
            rw [htrunc_zext]; simp [beq_iff_eq]; intro h; exact hw200 ((eq32_zext16_iff w 0x200#16).mp h)) ?_
          prog_enter; prog_steps_block
          by_cases hwfeff : w = 0xfeff#16
          · refine entails_ite_true (by rw [htrunc_zext, hwfeff]; decide) ?_
            have hnf : issue1275NeedsFlip (b0 :: b1 :: rest) = true := by
              rw [issue1275NeedsFlip_cons_cons]; simp [w, hwfeff]
            exact Entails.trans (by sep_rw [hrejoin]; sep_perm) (hk18' hnf)
          · refine entails_ite_false (by
              rw [htrunc_zext]; simp [beq_iff_eq]; intro h; exact hwfeff ((eq32_zext16_iff w 0xfeff#16).mp h)) ?_
            prog_enter; prog_steps_block
            by_cases hwfffe : w = 0xfffe#16
            · refine entails_ite_true (by rw [htrunc_zext, hwfffe]; decide) ?_
              have hnf : issue1275NeedsFlip (b0 :: b1 :: rest) = false := by
                rw [issue1275NeedsFlip_cons_cons]; simp [w, hwfffe]
              exact Entails.trans (by sep_rw [hrejoin]; sep_perm) (hk24' hnf)
            · refine entails_ite_false (by
                rw [htrunc_zext]; simp [beq_iff_eq]; intro h; exact hwfffe ((eq32_zext16_iff w 0xfffe#16).mp h)) ?_
              have hw_neffff : w ≠ 0xffff#16 := fun h => by rw [h] at hw_le_fffe; simp at hw_le_fffe
              have hnf := needsFlip_false_of_high b0 b1 rest hw_gt511 hw200 hwfeff hwfffe hw_neffff
              exact Entails.trans (by sep_rw [hrejoin]; sep_perm) (hk15' hnf)
      · have hw_eq : w = 0xffff#16 := BitVec.eq_of_toNat_eq (by have := w.isLt; change w.toNat = 65535; omega)
        refine entails_ite_false (by
          rw [htrunc_zext]; intro h; exact hw_le_fffe ((sle32_zext16_iff w 0xfffe#16).mp h)) ?_
        prog_enter; prog_steps_block
        refine entails_ite_true (by rw [htrunc_zext, hw_eq]; decide) ?_
        have hnf_eq : issue1275NeedsFlip (b0 :: b1 :: rest) = issue1275NeedsFlip rest := by
          rw [issue1275NeedsFlip_cons_cons]; simp [w, hw_eq]
        exact Entails.trans (by sep_perm) (hk3' hnf_eq)
  induction n generalizing off scanRest R with
  | zero =>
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
      prog_enter; prog_steps_block
      refine Entails.trans (by sep_perm)
        (hB5 0 off b0 b1 [] R hoff rfl hk15 hk24 hk18 fun hnf_eq => ?_)
      prog_enter; prog_steps_block
      exact Entails.trans (by sep_rw [hrejoin]; sep_perm)
        (hk17 (hnf_eq.trans (by simp [issue1275NeedsFlip])))
  | succ k ih =>
    rcases scanRest with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
    · simp at hlen
    · simp at hlen; omega
    · have hrest_len : rest.length = 2 * (k + 1) := by simp [Nat.mul_add] at hlen; omega
      rw [ptsTo_cons_cons_eq_u16 (esBuf + BitVec.ofNat 64 (1536 + off)) b0 b1 rest (by omega)]
      have hrejoin : (ptsToU16 (esBuf + BitVec.ofNat 64 (1536 + off)) .full (u16OfPairLE b0 b1) ∗
          ptsTo (esBuf + BitVec.ofNat 64 (1536 + off) + 2#64) .full rest) =
          ptsTo (esBuf + BitVec.ofNat 64 (1536 + off)) .full (b0 :: b1 :: rest) :=
        (ptsTo_cons_cons_eq_u16 _ b0 b1 rest (by omega)).symm
      have hstep_add : esBuf + BitVec.ofNat 64 (1536 + off) + 2#64 = esBuf + BitVec.ofNat 64 (1536 + (off + 2)) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
      have hstep_sub : BitVec.ofNat 64 (2 * (k + 1 + 1)) - 2#64 = BitVec.ofNat 64 (2 * (k + 1)) := by
        have h1 : 2 * (k + 1 + 1) = 2 * (k + 1) + 2 := by omega
        rw [h1, BitVec.ofNat_add]; bv_solve
      have hge2 : (BitVec.ofNat 64 (2 * (k + 1 + 1))).ult 2#64 = false := by
        rw [BitVec.ult_eq_decide]; simp [BitVec.toNat_ofNat]; omega
      have hne1 : (BitVec.ofNat 64 (2 * (k + 1 + 1)) == 1#64) = false := by
        refine beq_false_of_ne fun h => by
          have ht := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * (k + 1 + 1) < 2 ^ 64)] at ht
          change 2 * (k + 1 + 1) = 1 at ht; omega
      have hrem_ne0 : (BitVec.ofNat 64 (2 * (k + 1)) == 0#64) = false := by
        refine beq_false_of_ne fun h => by
          have ht := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * (k + 1) < 2 ^ 64)] at ht
          change 2 * (k + 1) = 0 at ht; omega
      prog_enter; prog_steps_block
      refine entails_ite_false (by simp [hne1]) ?_
      have hcsel : (if ProofLib.V4.evalCmpPred (ProofLib.V4.L2.cmpPredInvert ProofLib.V4.CmpPred.uge) ProofLib.V4.W.w64
          (BitVec.ofNat 64 (2 * (k + 1 + 1))) 2#64 = true then
          BitVec.ofNat 64 (2 * (k + 1 + 1)) else 2#64) = 2#64 := by
        dsimp only [ProofLib.V4.evalCmpPred, ProofLib.V4.L2.cmpPredInvert]
        exact ite_eq_right (by simp [hge2])
      have hB5_eq := congrArg (fun v => bctx.wpBlk 5
        [.int .w64 esBuf, .int .w64 ekBuf, .int .w64 mkBuf,
         .int .w64 (BitVec.ofNat 64 self.auth.macKey.length), .int .w64 (BitVec.ofNat 64 self.ek.length),
         .int .w64 (ab 0 + 240#64), .int .w64 2#64, .int .w64 0xfffe#64,
         .int .w64 outPtr, .int .w64 selfPtr,
         .int .w64 (esBuf + BitVec.ofNat 64 (1536 + off)),
         .int .w64 (BitVec.ofNat 64 (2 * (k + 1 + 1))), .int .w64 0xffff#64,
         .int .w64 0xffffffffffffffff#64, .int .w64 v]) hcsel
      refine Entails.trans (by sep_perm) (hB5_eq.symm ▸
        (hB5 (k + 1) off b0 b1 rest R hoff hrest_len hk15 hk24 hk18 fun hnf_eq => ?_))
      prog_enter; prog_steps_block
      refine entails_ite_false (by
        simp [beq_iff_eq]; intro h
        have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * (k + 1 + 1) < 2 ^ 64)] at ht
        change 2 * (k + 1 + 1) = 2 at ht; omega) ?_
      have hB4_eq := congrArg (fun (p : BitVec 64 × BitVec 64) => bctx.wpBlk 4
        [.int .w64 esBuf, .int .w64 ekBuf, .int .w64 mkBuf,
         .int .w64 (BitVec.ofNat 64 self.auth.macKey.length), .int .w64 (BitVec.ofNat 64 self.ek.length),
         .int .w64 (ab 0 + 240#64), .int .w64 2#64, .int .w64 0xfffe#64,
         .int .w64 outPtr, .int .w64 selfPtr,
         .int .w64 p.1, .int .w64 p.2, .int .w64 0xffff#64,
         .int .w64 0xffffffffffffffff#64]) (congrArg₂ Prod.mk hstep_add hstep_sub)
      change _ ⊢ bctx.wpBlk 4
        [.int .w64 esBuf, .int .w64 ekBuf, .int .w64 mkBuf,
         .int .w64 (BitVec.ofNat 64 self.auth.macKey.length), .int .w64 (BitVec.ofNat 64 self.ek.length),
         .int .w64 (ab 0 + 240#64), .int .w64 2#64, .int .w64 0xfffe#64,
         .int .w64 outPtr, .int .w64 selfPtr,
         .int .w64 (esBuf + BitVec.ofNat 64 (1536 + off) + 2#64),
         .int .w64 (BitVec.ofNat 64 (2 * (k + 1 + 1)) - 2#64), .int .w64 0xffff#64,
         .int .w64 0xffffffffffffffff#64]
      refine Entails.trans (by rw [← hstep_add]; sep_perm) (hB4_eq.symm ▸
        (ih (off + 2) rest (ptsToU16 (esBuf + BitVec.ofNat 64 (1536 + off)) .full (u16OfPairLE b0 b1) ∗ R)
          (by omega) hrest_len
          (fun h => Entails.trans (by rw [← hstep_add, ← hrejoin]; sep_perm) (hk17 (hnf_eq.trans h)))
          (fun h => Entails.trans (by rw [← hstep_add, ← hrejoin]; sep_perm) (hk15 (hnf_eq.trans h)))
          (fun h => Entails.trans (by rw [← hstep_add, ← hrejoin]; sep_perm) (hk24 (hnf_eq.trans h)))
          (fun h => Entails.trans (by rw [← hstep_add, ← hrejoin]; sep_perm) (hk18 (hnf_eq.trans h)))))

/-! ## 5. Main Theorem: `ct1_sent_ek_recv_send_ct2_ok` -/

set_option maxHeartbeats 800000 in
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
  have hro_ctLabel : ctx ⊢ RODataAtomLoaded ctLabelAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hLinked := sendCt2_linked hpl hctx deps
  let preFn : List (BitVec 64) → SepProp := fun xs =>
    match xs with
    | [x0, x1] =>
      ⌜x0 = outPtr ∧ x1 = selfPtr ∧
        self.send_ct2 K = .ok res ∧
        outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x68 ≤ 2 ^ 64 ∧
        selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x80 ≤ 2 ^ 64 ∧
        sendCt2PhysNeed deps self.ct1.length ≤ pa ∧ sendCt2SlotsNeed deps ≤ sa⌝ ∗
      ptsToUninit outPtr 0x68 ∗
      UnchunkedCt1SentEkReceivedOwn m.Block selfPtr .full self ∗
      m.Heap pa sa ∗
      LogFilterOff pl dqLog logVal
    | _ => ⌜False⌝
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 100) (ccId := 0)
    (nArgs := 2) (nRets := 0) hLinked (by rfl) (by exact Nat.le_refl _)
    preFn (sendCt2Post F K deps outPtr selfPtr self res dqLog logVal pa sa)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hLen
  match xs with
  | [x0, x1] =>
    prog_inline
    intro ab hAbLayout
    have hab_mod8 : (ab 0).toNat % 8 = 0 := ab0_mod8_of_layout hAbLayout
    change ((ctx ∗ preFn [x0, x1]) ∗ (⌜(ab 0).toNat + 240 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 240 ∗ emp)) ⊢ _
    dsimp only [preFn]
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜x0 = outPtr ∧ x1 = selfPtr ∧
        self.send_ct2 K = .ok res ∧
        outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x68 ≤ 2 ^ 64 ∧
        selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x80 ≤ 2 ^ 64 ∧
        sendCt2PhysNeed deps self.ct1.length ≤ pa ∧ sendCt2SlotsNeed deps ≤ sa⌝ ∗
      ⌜(ab 0).toNat + 240 ≤ 2 ^ 64⌝ ∗
      ctx ∗ ptsToUninit outPtr 0x68 ∗
      UnchunkedCt1SentEkReceivedOwn m.Block selfPtr .full self ∗
      m.Heap pa sa ∗ LogFilterOff pl dqLog logVal ∗ ptsToUninit (ab 0) 240) ?_
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hsend_ok, hout_al, hout_bnd, hself_al, hself_bnd, hpa_need, hsa_need⟩ => ?_
    refine pure_sepConj_elim_left fun hab_bnd => ?_
    subst x0 x1
    obtain ⟨⟨esVec, ekVec, hes_len, hek_len, hesVec_eq, hekVec_eq, hmacKey_lt, hmacData_lt, hres_eq⟩⟩ := send_ct2_ok_inv hsend_ok
    have hro := rodata_extract_1 ctLabelAtom hro_ctLabel
    rw [ctLabelAtom_bytes] at hro
    refine Entails.trans (sepConj_mono_left _ hro) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜(pl.atomAddr ctLabelAtom.id).toNat + ctLabelAtom.size ≤ 2 ^ 48⌝ ∗
      UnchunkedCt1SentEkReceivedOwn m.Block selfPtr .full self ∗
      LogFilterOff pl dqLog logVal ∗
      ctx ∗ ptsToUninit outPtr 0x68 ∗ m.Heap pa sa ∗ ptsToUninit (ab 0) 240 ∗
      ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ?_
    refine pure_sepConj_elim_left fun hctLabel_bnd => ?_
    dsimp only [LogFilterOff, UnchunkedCt1SentEkReceivedOwn, AuthenticatorOwn]
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜selfPtr.toNat + 0x80 ≤ 2 ^ 64⌝ ∗ ⌜selfPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ⌜logVal.toNat ≤ 1⌝ ∗
      SpqrByteVecOwn m.Block selfPtr .full self.auth.rootKey ∗
      SpqrByteVecOwn m.Block (selfPtr + 24#64) .full self.auth.macKey ∗
      SpqrByteVecOwn m.Block (selfPtr + 0x30#64) .full self.es ∗
      SpqrByteVecOwn m.Block (selfPtr + 0x48#64) .full self.ek ∗
      SpqrByteVecOwn m.Block (selfPtr + 0x60#64) .full self.ct1 ∗
      ptsToU64 (selfPtr + 0x78#64) .full self.epoch ∗
      ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗
      ctx ∗ ptsToUninit outPtr 0x68 ∗ m.Heap pa sa ∗ ptsToUninit (ab 0) 240 ∗
      ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ?_
    refine pure_sepConj_elim_left fun _ => pure_sepConj_elim_left fun _ => pure_sepConj_elim_left fun hlog_le => ?_
    refine spqrByteVecOwn_unpack_l fun rkCap rkBuf _ hrk_le hrk_cap hrk_ne hrk_buf => ?_
    refine Entails.trans (by sep_perm : _ ⊢ SpqrByteVecOwn m.Block (selfPtr + 24#64) .full self.auth.macKey ∗ _) ?_
    refine spqrByteVecOwn_unpack_l fun mkCap mkBuf _ hmk_le hmk_cap hmk_ne hmk_buf => ?_
    refine Entails.trans (by sep_perm : _ ⊢ SpqrByteVecOwn m.Block (selfPtr + 0x30#64) .full self.es ∗ _) ?_
    refine spqrByteVecOwn_unpack_l fun esCap esBuf _ hes_le hes_cap hes_ne hes_buf => ?_
    refine Entails.trans (by sep_perm : _ ⊢ SpqrByteVecOwn m.Block (selfPtr + 0x48#64) .full self.ek ∗ _) ?_
    refine spqrByteVecOwn_unpack_l fun ekCap ekBuf _ hek_le hek_cap hek_ne hek_buf => ?_
    refine Entails.trans (by sep_perm : _ ⊢ SpqrByteVecOwn m.Block (selfPtr + 0x60#64) .full self.ct1 ∗ _) ?_
    refine spqrByteVecOwn_unpack_l fun ct1Cap ct1Buf _ hct1_le hct1_cap hct1_ne hct1_buf => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    change _ ⊢ (sendCt2Bctx deps outPtr selfPtr self res dqLog logVal pa sa ab).wpFn [.int .w64 outPtr, .int .w64 selfPtr]
    -- B0 -> B1 -> B4
    have hself96 := ptsToU64_pair_le128_at selfPtr 96#64 (BitVec.ofNat 64 ct1Cap) ct1Buf
    rw [ptsToUninit_240_split_b0 (ab 0)]
    refine Entails.trans (by sep_rw [hself96]; exact Entails.rfl) ?_
    prog_enter; prog_steps_block
    refine entails_ite_false (by rw [hes_len]; decide) ?_
    prog_enter; prog_steps_block
    have hab32_split : ptsTo (ab 0 + 32#64) .full (leBytes128 (ct1Buf ++ BitVec.ofNat 64 ct1Cap)) =
        (ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 ct1Cap) ∗ ptsToU64 (ab 0 + 40#64) .full ct1Buf) := by
      simpa [BitVec.add_assoc] using (ptsToU64_pair_le128 (ab 0 + 32#64) (BitVec.ofNat 64 ct1Cap) ct1Buf).symm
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
    let restB4 : SepProp :=
      ptsTo esBuf .full (self.es.take 1536) ∗ ptsTo (esBuf + 2048#64) .full (self.es.drop 2048) ∗
      ptsToUninit outPtr 104 ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 rkCap) ∗ ptsToU64 (selfPtr + 8#64) .full rkBuf ∗
      ptsToU64 (selfPtr + 16#64) .full (BitVec.ofNat 64 self.auth.rootKey.length) ∗
      ptsToU64 (selfPtr + 24#64) .full (BitVec.ofNat 64 mkCap) ∗
      ptsTo rkBuf .full self.auth.rootKey ∗ ByteVecTail m.Block rkCap rkBuf self.auth.rootKey.length ∗
      ptsTo mkBuf .full self.auth.macKey ∗ ByteVecTail m.Block mkCap mkBuf self.auth.macKey.length ∗
      ptsToU64 (selfPtr + 32#64) .full mkBuf ∗ ptsToU64 (selfPtr + 40#64) .full (BitVec.ofNat 64 self.auth.macKey.length) ∗
      ptsToU64 (selfPtr + 48#64) .full (BitVec.ofNat 64 esCap) ∗ ptsToU64 (selfPtr + 56#64) .full esBuf ∗
      ptsToU64 (selfPtr + 64#64) .full (BitVec.ofNat 64 self.es.length) ∗ ptsToU64 (selfPtr + 72#64) .full (BitVec.ofNat 64 ekCap) ∗
      ptsToU64 (selfPtr + 80#64) .full ekBuf ∗ ptsToU64 (selfPtr + 88#64) .full (BitVec.ofNat 64 self.ek.length) ∗
      ptsTo (selfPtr + 96#64) .full (leBytes128 (ct1Buf ++ BitVec.ofNat 64 ct1Cap)) ∗
      ptsToU64 (selfPtr + 112#64) .full (BitVec.ofNat 64 self.ct1.length) ∗ ptsToU64 (selfPtr + 120#64) .full self.epoch ∗
      ByteVecTail m.Block esCap esBuf self.es.length ∗
      ptsTo ekBuf .full self.ek ∗ ByteVecTail m.Block ekCap ekBuf self.ek.length ∗
      ptsTo ct1Buf .full self.ct1 ∗ ByteVecTail m.Block ct1Cap ct1Buf self.ct1.length ∗
      ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 esCap) ∗
      ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 ekCap) ∗
      ptsToU64 (ab 0 + 24#64) .full self.epoch ∗ ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 ct1Cap) ∗
      ptsToU64 (ab 0 + 40#64) .full ct1Buf ∗ ptsToU64 (ab 0 + 48#64) .full (BitVec.ofNat 64 self.ct1.length) ∗
      ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 self.es.length) ∗
      ptsToUninit (ab 0 + 72#64) 168 ∗ m.Heap pa sa ∗
      ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗ ctx ∗
      ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel
    have hB17 : issue1275NeedsFlip ((self.es.drop 1536).take 512) = false →
        (ptsTo (esBuf + BitVec.ofNat 64 (1536 + 0)) .full ((self.es.drop 1536).take 512) ∗ restB4) ⊢
        (sendCt2Bctx deps outPtr selfPtr self res dqLog logVal pa sa ab).wpBlk 17
          [.int .w64 esBuf, .int .w64 ekBuf, .int .w64 mkBuf,
           .int .w64 (BitVec.ofNat 64 self.auth.macKey.length), .int .w64 (BitVec.ofNat 64 self.ek.length),
           .int .w64 (ab 0 + 240#64), .int .w64 outPtr, .int .w64 selfPtr] := by
      intro hnf
      have hes_eq : self.es = esVec.toList := by rw [hesVec_eq, hnf]; rfl
      prog_enter; prog_steps_block
      exact Entails.trans (by simp only [↓reduceIte]; dsimp only [restB4]; rw [← hes_eq, hes_3way]; sep_perm)
        (sendCt2_b24 deps outPtr selfPtr self res dqLog logVal pa sa ab hab_bnd hab_mod8 hout_bnd hctLabel_bnd hlog_le
          esVec ekVec hek_len hekVec_eq hmacKey_lt hmacData_lt hres_eq
          rkCap mkCap esCap ekCap ct1Cap rkBuf mkBuf esBuf ekBuf ct1Buf
          hrk_le hrk_cap hrk_ne hrk_buf hmk_le hmk_cap hmk_ne hmk_buf
          hes_le hes_cap hes_ne hek_le hek_cap hek_ne hek_buf hct1_le hct1_cap hct1_ne hct1_buf
          esBuf 0#64 0xffffffffffffffff#64 pa sa emp (by omega) (fun _ => ⟨rfl, rfl, hes_eq⟩)
          (fun h => absurd h (by decide)) (Or.inl rfl)
          (by dsimp only [sendCt2PhysNeed] at hpa_need ⊢; omega)
          (by dsimp only [sendCt2SlotsNeed] at hsa_need ⊢; omega))
    have hB15 : issue1275NeedsFlip ((self.es.drop 1536).take 512) = false →
        (ptsTo (esBuf + BitVec.ofNat 64 (1536 + 0)) .full ((self.es.drop 1536).take 512) ∗ restB4) ⊢
        (sendCt2Bctx deps outPtr selfPtr self res dqLog logVal pa sa ab).wpBlk 15
          [.int .w64 esBuf, .int .w64 ekBuf, .int .w64 mkBuf,
           .int .w64 (BitVec.ofNat 64 self.auth.macKey.length), .int .w64 (BitVec.ofNat 64 self.ek.length),
           .int .w64 (ab 0 + 240#64), .int .w64 outPtr, .int .w64 selfPtr] := by
      intro hnf
      dsimp only [restB4]
      have hsym0 : pl.symAddr extMaxLogLevelFilterSym =
          (sendCt2Ext F K pl m.Heap m.Block deps.hmacPhysNeed deps.hmacSlotsNeed).symAddr 0 := rfl
      rw [hsym0]
      prog_enter; prog_steps_block
      refine entails_ite_true (by
        rw [BitVec.ule_eq_decide]; simp [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega) ?_
      rw [← hsym0]
      exact hB17 hnf
    refine Entails.trans (by dsimp only [restB4, Val.encodeLE]; sep_rw [hab32_split, hes_3way]; sep_perm)
      (sendCt2_b4 deps outPtr selfPtr self res dqLog logVal pa sa ab mkBuf esBuf ekBuf
        255 0 ((self.es.drop 1536).take 512) restB4 (by decide) (by simp [hes_len])
        hB17 hB15
        (fun hnf => by
          have hes_eq : self.es = esVec.toList := by rw [hesVec_eq, hnf]; rfl
          exact Entails.trans (by simp only [↓reduceIte]; dsimp only [restB4]; rw [← hes_eq, hes_3way]; sep_perm)
            (sendCt2_b24 deps outPtr selfPtr self res dqLog logVal pa sa ab hab_bnd hab_mod8 hout_bnd hctLabel_bnd hlog_le
              esVec ekVec hek_len hekVec_eq hmacKey_lt hmacData_lt hres_eq
              rkCap mkCap esCap ekCap ct1Cap rkBuf mkBuf esBuf ekBuf ct1Buf
              hrk_le hrk_cap hrk_ne hrk_buf hmk_le hmk_cap hmk_ne hmk_buf
              hes_le hes_cap hes_ne hek_le hek_cap hek_ne hek_buf hct1_le hct1_cap hct1_ne hct1_buf
              esBuf 0#64 0xffffffffffffffff#64 pa sa emp (by omega) (fun _ => ⟨rfl, rfl, hes_eq⟩)
              (fun h => absurd h (by decide)) (Or.inl rfl)
              (by dsimp only [sendCt2PhysNeed] at hpa_need ⊢; omega)
              (by dsimp only [sendCt2SlotsNeed] at hsa_need ⊢; omega)))
        (fun hnf => Entails.trans (by dsimp only [restB4]; rw [hes_3way]; sep_perm)
          (sendCt2_b18 deps outPtr selfPtr self res dqLog logVal pa sa ab hab_bnd hab_mod8 hout_bnd hctLabel_bnd
            hpa_need hsa_need hlog_le esVec ekVec hes_len hek_len hesVec_eq hekVec_eq hmacKey_lt hmacData_lt hres_eq
            rkCap mkCap esCap ekCap ct1Cap rkBuf mkBuf esBuf ekBuf ct1Buf
            hrk_le hrk_cap hrk_ne hrk_buf hmk_le hmk_cap hmk_ne hmk_buf
            hes_le hes_cap hes_ne hes_buf hek_le hek_cap hek_ne hek_buf hct1_le hct1_cap hct1_ne hct1_buf hnf)))

end LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2
