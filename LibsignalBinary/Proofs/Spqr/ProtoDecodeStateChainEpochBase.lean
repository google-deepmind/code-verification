/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Top
public import LibsignalBinary.Proofs.Wire.Prost -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 Tag 2 (`ChainPB` & `ChainEpochPB`) Base Engine (`ProtoDecodeStateChainEpochBase`)

Unified pure/spatial base for Tag 2 (`ChainPB` and `ChainEpochPB`) of `spqr::decode_state`:
register normalization/preservation, stack-frame bounds, `RawVec<ChainEpoch>::grow_one`,
112-byte NEON chunk helpers, `EpochDirectionPB` & `ChainPB` init/drop/lens lemmas,
polymorphic `mergeLoopBin`/`mergeMessage` step lemmas, and unified `mergeLoopCanon` budgets.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  StackBelow Reaches ReachesAt emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn
  emp_sepConj sepConj_assoc sepConj_emp sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_intro pure_sepConj_intro_left pure_sepConj_elim_left
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_zero ptsToUninit_merge_step
  bupd_mono bupd_frame_l bupd_frame_r length_leBytes64 length_leBytes32 length_leBytes128)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.Pure (leBytes128_word128OfBytesLE)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost
  reallocPhysCost reallocSlotsCost freePhysRefund)
open CryptoVerification.LibsignalSpqrV1 (ChainParamsPB EpochDirectionPB ChainEpochPB ChainPB PqRatchetState)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr checkWireType takeExact
  decodeVarint decodeKey mergeBytes mergeMessage mergeOptMessage mergeRepeatedMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (ProtoPrefixStep decodeKey_length_lt
  mergeLoopBin mergeLoopBin_fuel
  protoPrefixStep_mergeInt32 protoPrefixStep_mergeUint64 protoPrefixStep_mergeBytes
  protoPrefixStep_mergeOptMessage protoPrefixStep_mergeRepeatedMessage protoPrefixStep_skipField)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn EpochDirectionPBOwn
  OptEpochDirectionPBOwn ChainEpochPBOwn ChainEpochPBSliceOwn OptChainParamsPBOwn ChainPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Spqr.RawVec (rawVecGrowOneCap rawVecGrowOneFreshSpec
  rawVecGrowOneFreshSpec_frameX16 rawVecGrowOneFreshSpec_frameX30
  rawVecGrowOneGrowSpec rawVecGrowOneGrowSpec_frameX16 rawVecGrowOneGrowSpec_frameX30
  growOneChainEpochSym)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (ChainParamsPBOwn ProstSubCursorOwn
  mergePhysNeed mergeSlotsNeed mergePhysNeed_le_linear)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (mergeMessage_of_bin_none mergeMessage_of_bin_some)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (subs_hs_iff_le mergeMessageBin_of_loop)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeLoopCanon mergeLoopCanon_fuel
  mergeMsgCanon msgCanon_entry_props msgPhysNeedU msgSlotsNeedU bytesCostP bytesCostS
  MaybeZeroCapByteVecOwn maybeZeroCapByteVec_of_words maybeZeroCapByteVec_to_spqrByteVecOwn
  EpochDirFlexOwn)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (chainParamsStepCanon epochDirStepCanon
  chainEpochStepCanon chainStepCanon pqRatchetStepCanon)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (relocatable_chainEpochPBSliceOwn
  SpqrDecodeStateDeps SpqrDecodeStateDepsU chainEpochGrowOneSpecU
  TopLoopBudgetU topLoopBudgetU_step_peel)

/-! ## 1. Spatial Split/Join & Linear Budget Primitives -/

theorem add_off_bnd {p : BitVec 64} {off sz tot : Nat}
    (hp : p.toNat + tot ≤ 2 ^ 64) (h : off + sz ≤ tot := by omega) :
    (p + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  by_cases hsz : sz = 0
  · subst hsz; exact Nat.le_of_lt (BitVec.isLt _)
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem top_linear_slack {topC E bsLen sLen avail pa : Nat}
    (hs_le : sLen ≤ bsLen) (havail : topC * bsLen + 6 * E ≤ avail)
    (hpa : avail - topC * (bsLen - sLen) ≤ pa) :
    avail - (topC * bsLen + 6 * E) + topC * sLen + 6 * E ≤ pa := by
  have : topC * bsLen = topC * (bsLen - sLen) + topC * sLen := by
    conv_lhs => rw [show bsLen = (bsLen - sLen) + sLen by omega, Nat.mul_add]
  omega

theorem top_linear_advance {topC bsLen sLen sLen' avail pa pa' cost : Nat}
    (hs_le : sLen ≤ bsLen) (hs'_le : sLen' ≤ sLen) (hcost : cost ≤ topC * (sLen - sLen'))
    (hpa : avail - topC * (bsLen - sLen) ≤ pa) (hpa' : pa - cost ≤ pa') :
    avail - topC * (bsLen - sLen') ≤ pa' := by
  have : topC * (bsLen - sLen') = topC * (bsLen - sLen) + topC * (sLen - sLen') := by
    conv_lhs => rw [show bsLen - sLen' = (bsLen - sLen) + (sLen - sLen') by omega, Nat.mul_add]
  omega

theorem sub_len_bv {n : Nat} {len : BitVec 64} (hn : n < 2 ^ 64) (hle : len.toNat ≤ n) :
    BitVec.ofNat 64 n - len = BitVec.ofNat 64 (n - len.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le ((subs_hs_iff_le hn).mpr hle),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

theorem u_split0 (p : BitVec 64) (a b ab : Nat)
    (hab : a + b = ab := by decide) (h64 : ab ≤ 2 ^ 64 := by decide) :
    ptsToUninit p ab = (ptsToUninit p a ∗ ptsToUninit (p + BitVec.ofNat 64 a) b) := by
  subst hab; exact (ptsToUninit_merge_step (base := p) (m := a) (n := b) h64).symm

theorem u_split (base : BitVec 64) (off a b ab : Nat)
    (hab : a + b = ab := by decide) (h64 : ab ≤ 2 ^ 64 := by decide) :
    ptsToUninit (base + BitVec.ofNat 64 off) ab =
      (ptsToUninit (base + BitVec.ofNat 64 off) a ∗ ptsToUninit (base + BitVec.ofNat 64 (off + a)) b) := by
  subst hab
  have h := (ptsToUninit_merge_step (base := base + BitVec.ofNat 64 off) (m := a) (n := b) h64).symm
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h

theorem pts_split_at (p : BitVec 64) (k : Nat) (bs : List (BitVec 8))
    (hk : k ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64 := by omega) :
    ptsTo p .full bs = (ptsTo p .full (bs.take k) ∗ ptsTo (p + BitVec.ofNat 64 k) .full (bs.drop k)) := by
  conv_lhs => rw [← List.take_append_drop k bs]
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take k) (bs2 := bs.drop k)
    (by rw [List.length_take, List.length_drop]; omega)
  rwa [List.length_take_of_le hk] at h

theorem pts_join0 (p : BitVec 64) (n1 : Nat) (b1 b2 : List (BitVec 8))
    (h1 : b1.length = n1) (h64 : b1.length + b2.length ≤ 2 ^ 64 := by simp_all; omega) :
    (ptsTo p .full b1 ∗ ptsTo (p + BitVec.ofNat 64 n1) .full b2) = ptsTo p .full (b1 ++ b2) := by
  subst h1; exact (ptsTo_append (addr := p) (dq := .full) (bs1 := b1) (bs2 := b2) h64).symm

theorem bupd_uninit_pts (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := h ▸ ptsTo_uninit_of_full p bs

theorem bupd_sep2 {A A' B B' : SepProp} (hA : A ⊢ |==> A') (hB : B ⊢ |==> B') :
    (A ∗ B) ⊢ |==> (A' ∗ B') :=
  Entails.trans (sepConj_mono hA hB) (Entails.trans (bupd_frame_r _ _)
    (Entails.trans (bupd_mono (bupd_frame_l _ _)) (Entails.of_eq (AtomSep.bupd_trans _))))

/-! ## 2. `RawVec<ChainEpoch>::grow_one` Unified Wrapper (`chain_epoch_grow_one_u_ok`) -/

private theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by unfold MAX_MALLOC_REQ; decide

private theorem reallocPhysCost_le_growEpochPhys {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} (deps : SpqrDecodeStateDeps onExit pl ctx m)
    {req : Nat} (hreq : req ≤ 112 * rawVecGrowOneCap deps.maxEpochCap) :
    reallocPhysCost req ≤ deps.growEpochPhys := by
  unfold SpqrDecodeStateDeps.growEpochPhys reallocPhysCost mallocPhysCost
  by_cases hlt : req < MMAP_THRESHOLD
  · simp only [hlt, ↓reduceIte]; exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left 1081344 _)
  · simp only [hlt, ↓reduceIte]
    have hmax_ge : ¬ (112 * rawVecGrowOneCap deps.maxEpochCap < MMAP_THRESHOLD) := by omega
    have hmono : Arm64.Process.pageAlignUp (req + 20) + 16384 ≤
        reallocPhysCost (112 * rawVecGrowOneCap deps.maxEpochCap) := by
      unfold reallocPhysCost mallocPhysCost; simp only [hmax_ge, ↓reduceIte]
      unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
    exact Nat.le_trans hmono (Nat.le_max_right _ _)

private theorem reallocSlotsCost_le_growEpochSlots {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} (deps : SpqrDecodeStateDeps onExit pl ctx m)
    (req : Nat) : reallocSlotsCost req ≤ deps.growEpochSlots := by
  have h32 : mallocSlotsCost req ≤ 32 := by unfold mallocSlotsCost; split <;> omega
  unfold SpqrDecodeStateDeps.growEpochSlots reallocSlotsCost; omega

attribute [local simp]
  rawVecGrowOneFreshSpec_frameX16 rawVecGrowOneFreshSpec_frameX30
  rawVecGrowOneGrowSpec_frameX16 rawVecGrowOneGrowSpec_frameX30

theorem chain_epoch_grow_one_u_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrDecodeStateDeps onExit pl ctx m)
    (hdrPtr bufPtr : BitVec 64) (links : List ChainEpochPB) (pa sa : Nat)
    (hmax : links.length ≤ deps.maxEpochCap) :
    AbiCallOk onExit (pl.symAddr growOneChainEpochSym) ctx
      (chainEpochGrowOneSpecU m.Heap m.Block hdrPtr bufPtr links pa sa
        deps.growEpochPhys deps.growEpochSlots
        (112 + Nat.max deps.codec.allocStack deps.codec.reallocStack)) := by
  cases links with
  | nil =>
    have hmp : mallocPhysCost (112 * 4) ≤ deps.growEpochPhys :=
      Nat.le_trans (by unfold mallocPhysCost MMAP_THRESHOLD; decide) (Nat.le_max_left 1081344 _)
    have hms : mallocSlotsCost (112 * 4) ≤ deps.growEpochSlots := by
      unfold SpqrDecodeStateDeps.growEpochSlots mallocSlotsCost; split <;> omega
    have h448_req : 112 * 4 ≤ MAX_MALLOC_REQ := by unfold MAX_MALLOC_REQ; decide
    refine AbiCallOk.conseq
      (spec := rawVecGrowOneFreshSpec m.Heap m.Block hdrPtr bufPtr 112 pa sa deps.codec.allocStack)
      (Nat.add_le_add_left (Nat.le_max_left _ _) 112) (fun rb => ?_) (fun _ _ => ?_)
      (deps.grow_epoch_fresh_ok hdrPtr bufPtr pa sa)
    · dsimp only [chainEpochGrowOneSpecU, rawVecGrowOneFreshSpec, List.length_nil]
      simp only [↓reduceIte, emp_sepConj]; apply pure_sepConj_elim_left
      rintro ⟨hx0, hhdr, _, _, hpa, hsa⟩
      exact pure_sepConj_intro_left ⟨hx0, by omega, h448_req, by omega, by omega⟩ Entails.rfl
    · dsimp only [chainEpochGrowOneSpecU, rawVecGrowOneFreshSpec, List.length_nil]
      apply sepExists_elim; intro newPtr; apply pure_sepConj_elim_left; rintro ⟨hnz, hal16, _, hbnd448⟩
      refine Entails.trans ?_ (sepExists_intro _ 4)
      refine Entails.trans ?_ (sepExists_intro _ newPtr)
      refine Entails.trans ?_ (sepExists_intro _ (pa - mallocPhysCost (112 * 4)))
      refine Entails.trans ?_ (sepExists_intro _ (sa - mallocSlotsCost (112 * 4)))
      refine pure_sepConj_intro_left ⟨by decide, fun _ => rfl, by decide, hnz, by omega, hbnd448, by omega, by omega⟩ ?_
      simp only [ChainEpochPBSliceOwn, emp_sepConj, Nat.zero_mul, Nat.sub_zero,
        show newPtr + BitVec.ofNat 64 0 = newPtr from BitVec.add_zero newPtr]; exact Entails.rfl
  | cons ep es =>
    let oldCap := (ep :: es).length; let newCap := rawVecGrowOneCap oldCap
    have hold_pos : 1 ≤ oldCap := by simp [oldCap]
    have hcap_lt : oldCap < newCap := by dsimp only [newCap, rawVecGrowOneCap]; simp only [Nat.max_def]; split_ifs <;> omega
    have hcap_mono : newCap ≤ rawVecGrowOneCap deps.maxEpochCap := by
      dsimp only [newCap, rawVecGrowOneCap]; simp only [Nat.max_def]; split_ifs <;> omega
    have hreq_max : 112 * newCap ≤ 112 * rawVecGrowOneCap deps.maxEpochCap := Nat.mul_le_mul_left 112 hcap_mono
    have hnew_req : 112 * newCap ≤ MAX_MALLOC_REQ := Nat.le_trans hreq_max deps.h_maxEpochCap_req
    have hnew63 : newCap * 112 < 2 ^ 63 := Nat.lt_of_le_of_lt (by rw [Nat.mul_comm]; exact hnew_req) max_malloc_req_lt_pow63
    have hrp := reallocPhysCost_le_growEpochPhys deps hreq_max
    have hrs := reallocSlotsCost_le_growEpochSlots deps (112 * newCap)
    apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [chainEpochGrowOneSpecU]
    simp only [show (ep :: es).length ≠ 0 by simp, ↓reduceIte]
    refine Reaches.mono_pre (by sep_perm : _ ⊢
      ⌜rb.x0 = hdrPtr ∧ hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bufPtr ≠ 0#64 ∧
        bufPtr.toNat + oldCap * 112 ≤ 2 ^ 64 ∧ deps.growEpochPhys ≤ pa ∧ deps.growEpochSlots ≤ sa⌝ ∗
      (ChainEpochPBSliceOwn m.Block bufPtr .full (ep :: es) ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (112 + Nat.max deps.codec.allocStack deps.codec.reallocStack) ∗
          ptsToU64 hdrPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
          m.Block bufPtr (oldCap * 112) ∗ m.Heap pa sa)))
      (Reaches.pure_left fun ⟨hx0, hhdr, hbnz, hbbnd, hpa, hsa⟩ => ?_)
    refine Reaches.mono_pre (sepConj_mono_left _ (relocatable_chainEpochPBSliceOwn m.Block (ep :: es) bufPtr hbbnd)) ?_
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun elemBytes => ?_
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun H => ?_
    refine Reaches.mono_pre (by sep_perm : _ ⊢
      ⌜elemBytes.length = oldCap * 112 ∧ ∀ dst : BitVec 64, dst.toNat + oldCap * 112 ≤ 2 ^ 64 →
          (ptsTo dst .full elemBytes ∗ H) ⊢ ChainEpochPBSliceOwn m.Block dst .full (ep :: es)⌝ ∗
      (H ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (112 + Nat.max deps.codec.allocStack deps.codec.reallocStack) ∗
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsTo bufPtr .full elemBytes ∗ m.Block bufPtr (oldCap * 112) ∗ m.Heap pa sa)))
      (Reaches.pure_left fun ⟨helem_len, hmk⟩ => ?_)
    have hmul_comm : 112 * oldCap = oldCap * 112 := Nat.mul_comm 112 oldCap
    have hcall := (AbiCallOk.frame H (deps.grow_epoch_grow_ok hdrPtr bufPtr oldCap elemBytes pa sa)) rb
      (112 + Nat.max deps.codec.allocStack deps.codec.reallocStack) hsp
      (Nat.add_le_add_left (Nat.le_max_right _ _) 112)
    dsimp only [AbiSpec.frame, rawVecGrowOneGrowSpec] at hcall
    refine Reaches.mono_pre ?_ (ReachesAt.to_reaches hcall (Reaches.exists_left fun rb' => ?_))
    · have huninit0 : ptsToUninit (bufPtr + BitVec.ofNat 64 elemBytes.length) (112 * oldCap - elemBytes.length) = emp := by
        rw [helem_len, hmul_comm, Nat.sub_self, ptsToUninit_zero]
      rw [huninit0, hmul_comm]
      have hpure_in : rb.x0 = hdrPtr ∧ hdrPtr.toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ oldCap ∧ bufPtr ≠ 0#64 ∧
          elemBytes.length ≤ oldCap * 112 ∧ 112 * newCap ≤ MAX_MALLOC_REQ ∧
          reallocPhysCost (112 * newCap) ≤ pa ∧ reallocSlotsCost (112 * newCap) ≤ sa :=
        ⟨hx0, by omega, hold_pos, hbnz, by omega, hnew_req, by omega, by omega⟩
      refine Entails.trans (by sep_perm : _ ⊢
        ctx ∗ regsOwn rb ∗ StackBelow rb.sp (112 + Nat.max deps.codec.allocStack deps.codec.reallocStack) ∗
        (ptsToU64 hdrPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
          ptsTo bufPtr .full elemBytes ∗ emp ∗ m.Block bufPtr (oldCap * 112) ∗ m.Heap pa sa) ∗ H) ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (pure_sepConj_intro_left hpure_in Entails.rfl))))
    · refine Reaches.mono_pre ?_ (Reaches.refl_post onExit rb.x30 _)
      apply pure_sepConj_elim_left; intro hcs
      refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb'))
      refine pure_sepConj_intro_left hcs ?_
      rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right]
      apply sepExists_elim; intro newPtr
      let pa' := pa - reallocPhysCost (112 * newCap) + freePhysRefund (112 * oldCap)
      let sa' := sa - reallocSlotsCost (112 * newCap)
      refine sepConj_mono_right _ (sepConj_mono_right _ ?_); simp only [sepConj_assoc]
      apply pure_sepConj_elim_left; rintro ⟨hnz, hal16, _, hbnd⟩
      have hmul_new : 112 * newCap = newCap * 112 := Nat.mul_comm 112 newCap
      have hrem_eq : 112 * newCap - oldCap * 112 = (newCap - oldCap) * 112 := by rw [hmul_new, Nat.sub_mul]
      have huninit_eq : ptsToUninit (newPtr + BitVec.ofNat 64 elemBytes.length) (112 * newCap - elemBytes.length) =
          ptsToUninit (newPtr + BitVec.ofNat 64 (oldCap * 112)) ((rawVecGrowOneCap oldCap - oldCap) * 112) := by
        dsimp only [newCap] at hrem_eq ⊢; rw [helem_len, hrem_eq]
      have hblk_eq : m.Block newPtr (112 * newCap) = m.Block newPtr (rawVecGrowOneCap oldCap * 112) := by
        dsimp only [newCap] at hmul_new ⊢; rw [hmul_new]
      dsimp only [newCap] at hcap_lt hnew63 hmul_new pa' sa'; rw [hmul_new] at hbnd
      refine Entails.trans ?_ (sepExists_intro _ (rawVecGrowOneCap oldCap))
      refine Entails.trans ?_ (sepExists_intro _ newPtr)
      refine Entails.trans ?_ (sepExists_intro _ pa')
      refine Entails.trans ?_ (sepExists_intro _ sa')
      refine pure_sepConj_intro_left ⟨hcap_lt, fun h0 => by simp at h0, hnew63, hnz, by omega, hbnd, by omega, by omega⟩ ?_
      rw [huninit_eq, hblk_eq]
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)) ∗
        ptsToU64 (hdrPtr + 8#64) .full newPtr ∗ (ptsTo newPtr .full elemBytes ∗ H) ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (oldCap * 112)) ((rawVecGrowOneCap oldCap - oldCap) * 112) ∗
        m.Block newPtr (rawVecGrowOneCap oldCap * 112) ∗ m.Heap pa' sa') ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (hmk newPtr (by omega))))

/-! ## 3. 112-Byte NEON Q-Chunks, `EpochDirectionPB` & `ChainPB` Init / Drop / Lenses -/

private theorem split_pts_16 (p : BitVec 64) (xs : List (BitVec 8))
    (h16 : 16 ≤ xs.length) (hlt : xs.length < 2 ^ 64) :
    ptsTo p .full xs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE xs 0)) ∗ ptsTo (p + 0x10#64) .full (xs.drop 16)) := by
  have htake : leBytes128 (word128OfBytesLE xs 0) = xs.take 16 := by
    simpa using leBytes128_word128OfBytesLE (xs := xs) (off := 0) h16
  rw [htake]; exact pts_split_at p 16 xs h16 (by omega)

theorem ptsTo_112_q128 (p : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 112) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (p + 0x10#64) .full (leBytes128 (word128OfBytesLE (bs.drop 16) 0)) ∗
       ptsTo (p + 0x20#64) .full (leBytes128 (word128OfBytesLE (bs.drop 32) 0)) ∗
       ptsTo (p + 0x30#64) .full (leBytes128 (word128OfBytesLE (bs.drop 48) 0)) ∗
       ptsTo (p + 0x40#64) .full (leBytes128 (word128OfBytesLE (bs.drop 64) 0)) ∗
       ptsTo (p + 0x50#64) .full (leBytes128 (word128OfBytesLE (bs.drop 80) 0)) ∗
       ptsTo (p + 0x60#64) .full (leBytes128 (word128OfBytesLE (bs.drop 96) 0))) := by
  have step (k : Nat) (hk : k + 16 ≤ 112) :
      ptsTo (p + BitVec.ofNat 64 k) .full (bs.drop k) =
        (ptsTo (p + BitVec.ofNat 64 k) .full (leBytes128 (word128OfBytesLE (bs.drop k) 0)) ∗
         ptsTo (p + BitVec.ofNat 64 (k + 16)) .full (bs.drop (k + 16))) := by
    have s := split_pts_16 (p + BitVec.ofNat 64 k) (bs.drop k) (by simp [hbs]; omega) (by simp [hbs]; omega)
    simpa [List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add] using s
  have hlast : bs.drop 96 = leBytes128 (word128OfBytesLE (bs.drop 96) 0) := by
    rw [leBytes128_word128OfBytesLE (xs := bs.drop 96) (off := 0) (by simp [hbs]),
        List.drop_zero, List.take_of_length_le (by simp [hbs])]
  conv_lhs => rw [split_pts_16 p bs (by omega) (by omega), step 16 (by decide), step 32 (by decide),
      step 48 (by decide), step 64 (by decide), step 80 (by decide), hlast]

theorem uninit_112_q128 (p : BitVec 64) :
    ptsToUninit p 112 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 0x10#64) 16 ∗ ptsToUninit (p + 0x20#64) 16 ∗
       ptsToUninit (p + 0x30#64) 16 ∗ ptsToUninit (p + 0x40#64) 16 ∗
       ptsToUninit (p + 0x50#64) 16 ∗ ptsToUninit (p + 0x60#64) 16) := by
  rw [u_split0 p 16 96 112, u_split p 0x10 16 80 96, u_split p 0x20 16 64 80,
      u_split p 0x30 16 48 64, u_split p 0x40 16 32 48, u_split p 0x50 16 16 32]

theorem epochDirectionFlex_default_of_writes (fr : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) {pad : List (BitVec 8)} (hb : ptr.toNat + 0x38 ≤ 2 ^ 64) (hpad : pad.length = 4) :
    (ptsTo ptr .full (leBytes64 0#64) ∗ ptsTo (ptr + 8#64) .full (leBytes64 1#64) ∗
     ptsTo (ptr + 0x10#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (ptr + 0x20#64) .full (leBytes64 1#64) ∗ ptsTo (ptr + 0x28#64) .full (leBytes64 0#64) ∗
     ptsTo (ptr + 0x30#64) .full (leBytes32 0#32) ∗ ptsTo (ptr + 0x34#64) .full pad) ⊢
      EpochDirFlexOwn (fr, fr) block ptr default := by
  have h10 := (pts_join0 (ptr + 0x10#64) 8 (leBytes64 0#64) (leBytes64 0#64) (length_leBytes64 _) (by decide)).symm
  rw [BitVec.add_assoc] at h10; rw [h10]
  have hv1 := maybeZeroCapByteVec_of_words fr block ptr 1#64 (by omega) (by decide)
  have hv2 := maybeZeroCapByteVec_of_words fr block (ptr + 0x18#64) 1#64 (add_off_bnd hb) (by decide)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hv2
  unfold EpochDirFlexOwn; refine Entails.trans ?_ (sepExists_intro _ pad)
  refine pure_sepConj_intro_left ⟨hb, hpad⟩ ?_
  dsimp only [ptsToU64, ptsToU32] at hv1 hv2 ⊢
  exact Entails.trans (by sep_perm) (sepConj_mono hv1 (sepConj_mono_left _ hv2))

theorem spqrByteVecOwn_drop_bupd (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (vbs : List (BitVec 8)) :
    SpqrByteVecOwn block hdrPtr .full vbs ⊢ |==>
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64⌝ ∗
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 vbs.length) ∗
        (if cap = 0 then emp else ptsToUninit bufPtr cap ∗ block bufPtr cap) := by
  unfold SpqrByteVecOwn; apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; rintro ⟨hb, hle, hcap63, hnz, _⟩
  have hbody :
      (if cap = 0 then emp else ptsTo bufPtr .full vbs ∗
        (if Dfrac.full = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 vbs.length) (cap - vbs.length) ∗ block bufPtr cap else emp)) ⊢
      |==> (if cap = 0 then emp else ptsToUninit bufPtr cap ∗ block bufPtr cap) := by
    by_cases hc : cap = 0
    · simp only [hc, ↓reduceIte]; exact AtomSep.bupd_intro _
    · simp only [hc, ↓reduceIte]
      have hm := ptsToUninit_merge_step (base := bufPtr) (m := vbs.length) (n := cap - vbs.length) (by omega)
      rw [Nat.add_sub_cancel' hle] at hm
      exact Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full bufPtr vbs))
        (Entails.trans (bupd_frame_r _ _) (bupd_mono (by rw [← sepConj_assoc, hm]; exact Entails.rfl)))
  rw [← sepConj_assoc, ← sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ hbody) (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left ⟨hb, hcap63, hnz⟩ (by sep_perm)

theorem hdr24_u64_to_uninit (hdrPtr w0 w1 w2 : BitVec 64) :
    (ptsToU64 hdrPtr .full w0 ∗ ptsToU64 (hdrPtr + 8#64) .full w1 ∗ ptsToU64 (hdrPtr + 16#64) .full w2) ⊢
      |==> ptsToUninit hdrPtr 24 := by
  dsimp only [ptsToU64]
  rw [← sepConj_assoc, pts_join0 hdrPtr 8 _ _ (length_leBytes64 _) (by simp),
      pts_join0 hdrPtr 16 _ _ (by simp) (by simp)]
  exact bupd_uninit_pts hdrPtr _ 24 (by simp)

theorem epochDirection_drop_bupd (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (pb : EpochDirectionPB) :
    EpochDirectionPBOwn block ptr .full pb ⊢ |==>
      ∃ₛ cap1 : Nat, ∃ₛ buf1 : BitVec 64, ∃ₛ cap2 : Nat, ∃ₛ buf2 : BitVec 64,
        ⌜cap1 < 2 ^ 63 ∧ buf1 ≠ 0#64 ∧ cap2 < 2 ^ 63 ∧ buf2 ≠ 0#64⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap1) ∗ ptsToU64 (ptr + 8#64) .full buf1 ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 pb.next.length) ∗
        (if cap1 = 0 then emp else ptsToUninit buf1 cap1 ∗ block buf1 cap1) ∗
        ptsToU64 (ptr + 0x18#64) .full (BitVec.ofNat 64 cap2) ∗ ptsToU64 (ptr + 0x20#64) .full buf2 ∗
        ptsToU64 (ptr + 0x28#64) .full (BitVec.ofNat 64 pb.prev.length) ∗
        (if cap2 = 0 then emp else ptsToUninit buf2 cap2 ∗ block buf2 cap2) ∗
        ptsToUninit (ptr + 0x30#64) 8 := by
  unfold EpochDirectionPBOwn; apply sepExists_elim; intro pad; apply pure_sepConj_elim_left; rintro ⟨_, hpad⟩
  have hu2 := spqrByteVecOwn_drop_bupd block (ptr + 0x18#64) pb.prev
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hu2
  have hu3 : (ptsToU32 (ptr + 0x30#64) .full pb.ctr ∗ ptsTo (ptr + 0x34#64) .full pad) ⊢
      |==> ptsToUninit (ptr + 0x30#64) 8 := by
    dsimp only [ptsToU32]; rw [show ptr + 0x34#64 = (ptr + 0x30#64) + 4#64 by rw [BitVec.add_assoc]; rfl,
      pts_join0 _ 4 _ _ (length_leBytes32 _) (by simp [hpad])]
    exact bupd_uninit_pts _ _ 8 (by simp [hpad])
  refine Entails.trans (bupd_sep2 (spqrByteVecOwn_drop_bupd block ptr pb.next) (bupd_sep2 hu2 hu3)) (bupd_mono ?_)
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro cap1
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro buf1
  rw [sepExists_sepConj_left, sepExists_sepConj_right]; apply sepExists_elim; intro cap2
  rw [sepExists_sepConj_left, sepExists_sepConj_right]; apply sepExists_elim; intro buf2
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ cap1 < 2 ^ 63 ∧ buf1 ≠ 0#64⌝ ∗
    ⌜(ptr + 0x18#64).toNat + 24 ≤ 2 ^ 64 ∧ cap2 < 2 ^ 63 ∧ buf2 ≠ 0#64⌝ ∗ _) ?_
  apply pure_sepConj_elim_left; rintro ⟨_, hc1, hn1⟩; apply pure_sepConj_elim_left; rintro ⟨_, hc2, hn2⟩
  refine Entails.trans ?_ (sepExists_intro _ cap1); refine Entails.trans ?_ (sepExists_intro _ buf1)
  refine Entails.trans ?_ (sepExists_intro _ cap2); refine Entails.trans ?_ (sepExists_intro _ buf2)
  exact pure_sepConj_intro_left ⟨hc1, hn1, hc2, hn2⟩ (by sep_perm)

theorem epochDirection_hdrs_to_uninit (ptr w0 w1 w2 w3 w4 w5 : BitVec 64) :
    (ptsToU64 ptr .full w0 ∗ ptsToU64 (ptr + 8#64) .full w1 ∗ ptsToU64 (ptr + 16#64) .full w2 ∗
     ptsToU64 (ptr + 0x18#64) .full w3 ∗ ptsToU64 (ptr + 0x20#64) .full w4 ∗
     ptsToU64 (ptr + 0x28#64) .full w5 ∗ ptsToUninit (ptr + 0x30#64) 8) ⊢
      |==> ptsToUninit ptr 0x38 := by
  have hh2 := hdr24_u64_to_uninit (ptr + 0x18#64) w3 w4 w5
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hh2
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 ptr .full w0 ∗ ptsToU64 (ptr + 8#64) .full w1 ∗ ptsToU64 (ptr + 16#64) .full w2) ∗
    ((ptsToU64 (ptr + 0x18#64) .full w3 ∗ ptsToU64 (ptr + 0x20#64) .full w4 ∗
      ptsToU64 (ptr + 0x28#64) .full w5) ∗ ptsToUninit (ptr + 0x30#64) 8)) ?_
  refine Entails.trans (bupd_sep2 (hdr24_u64_to_uninit ptr w0 w1 w2)
    (bupd_sep2 hh2 (AtomSep.bupd_intro _))) (bupd_mono (Entails.of_eq ?_))
  rw [← sepConj_assoc, ← u_split0 ptr 24 24 48, ← u_split0 ptr 48 8 0x38]

theorem optEpochDirection_none_to_uninit (ptr : BitVec 64) {tail : List (BitVec 8)} (htail : tail.length = 48) :
    (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail) ⊢ |==> ptsToUninit ptr 0x38 := by
  dsimp only [ptsToU64]; rw [pts_join0 ptr 8 _ _ (length_leBytes64 _) (by simp [htail])]
  exact bupd_uninit_pts ptr _ 0x38 (by simp [htail])

theorem cap_eq_zero_of_cbz {cap : Nat} (hcap : cap < 2 ^ 63) (hbr : (BitVec.ofNat 64 cap == 0#64) = true) : cap = 0 := by
  have hto := congrArg BitVec.toNat (show BitVec.ofNat 64 cap = 0#64 by simpa using hbr)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto; exact hto

theorem cap_ne_zero_of_not_cbz {cap : Nat} (hbr : (BitVec.ofNat 64 cap == 0#64) = false) : cap ≠ 0 := by
  intro h0; subst h0; simp at hbr

/-! ## 4. `ChainFlexOwn`, Init Helpers, Expose-Cap, & Field Lenses -/

@[expose] def ChainFlexOwn (exactCap fr : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (pb : ChainPB) : SepProp :=
  ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
    ⌜ptr.toNat + 0x50 ≤ 2 ^ 64 ∧ pb.links.length ≤ cap ∧ cap * 112 < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + cap * 112 ≤ 2 ^ 64 ∧
      (exactCap = true → cap = if pb.links.length = 0 then 0 else 4)⌝ ∗
    ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
    ptsToU64 (ptr + 0x10#64) .full (BitVec.ofNat 64 pb.links.length) ∗
    (if cap = 0 then emp
     else ChainEpochPBSliceOwn block bufPtr .full pb.links ∗
       (if Dfrac.full = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 (pb.links.length * 112)) ((cap - pb.links.length) * 112) ∗
          block bufPtr (cap * 112)
        else emp)) ∗
    MaybeZeroCapByteVecOwn fr block (ptr + 0x18#64) pb.nextRoot ∗
    ptsToU64 (ptr + 0x30#64) .full pb.currentEpoch ∗ ptsToU64 (ptr + 0x38#64) .full pb.sendEpoch ∗
    OptChainParamsPBOwn (ptr + 0x40#64) .full pb.params ∗ ptsToU32 (ptr + 0x4c#64) .full pb.direction

theorem chainFlexOwn_to_own (exactCap fr : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (pb : ChainPB) : ChainFlexOwn exactCap fr block ptr pb ⊢ ChainPBOwn block ptr .full pb := by
  unfold ChainFlexOwn ChainPBOwn; apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; rintro ⟨h1, h2, h3, h4, h5, h6, _⟩
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6⟩ ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (maybeZeroCapByteVec_to_spqrByteVecOwn fr block (ptr + 0x18#64) pb.nextRoot)))))

theorem chainPBOwn_to_flex_false (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (pb : ChainPB) :
    ChainPBOwn block ptr .full pb ⊢ ChainFlexOwn false false block ptr pb := by
  unfold ChainPBOwn ChainFlexOwn; apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; rintro ⟨h1, h2, h3, h4, h5, h6⟩
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, fun h => nomatch h⟩ Entails.rfl

theorem chainFlex_default_of_writes (exactCap fr : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) {tail8 : List (BitVec 8)} (hb : ptr.toNat + 0x50 ≤ 2 ^ 64) (htail8 : tail8.length = 8) :
    (ptsTo ptr .full (leBytes64 0#64 ++ leBytes64 8#64) ∗
     ptsTo (ptr + 0x10#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (ptr + 0x20#64) .full (leBytes64 1#64) ∗ ptsTo (ptr + 0x28#64) .full (leBytes64 0#64) ∗
     ptsTo (ptr + 0x30#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (ptr + 0x40#64) .full (leBytes32 0#32) ∗ ptsTo (ptr + 0x44#64) .full tail8 ∗
     ptsTo (ptr + 0x4c#64) .full (leBytes32 0#32)) ⊢ ChainFlexOwn exactCap fr block ptr default := by
  have j0 := (pts_join0 ptr 8 (leBytes64 0#64) (leBytes64 8#64) (length_leBytes64 _) (by decide)).symm
  have j10 := (pts_join0 (ptr + 0x10#64) 8 (leBytes64 0#64) (leBytes64 0#64) (length_leBytes64 _) (by decide)).symm
  have j30 := (pts_join0 (ptr + 0x30#64) 8 (leBytes64 0#64) (leBytes64 0#64) (length_leBytes64 _) (by decide)).symm
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at j10 j30
  rw [j0, j10, j30]
  have hnr := maybeZeroCapByteVec_of_words fr block (ptr + 0x18#64) 1#64 (add_off_bnd hb) (by decide)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hnr
  have hcp : (ptsTo (ptr + 0x40#64) .full (leBytes32 0#32) ∗ ptsTo (ptr + 0x44#64) .full tail8) ⊢
      OptChainParamsPBOwn (ptr + 0x40#64) .full none := by
    unfold OptChainParamsPBOwn; rw [BitVec.add_assoc]
    refine Entails.trans ?_ (sepExists_intro _ tail8)
    exact pure_sepConj_intro_left ⟨add_off_bnd hb, htail8⟩ Entails.rfl
  unfold ChainFlexOwn
  refine Entails.trans ?_ (sepExists_intro _ (0 : Nat)); refine Entails.trans ?_ (sepExists_intro _ 8#64)
  change _ ⊢ ⌜_⌝ ∗ ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 8#64 ∗ ptsToU64 (ptr + 0x10#64) .full 0#64 ∗
    emp ∗ MaybeZeroCapByteVecOwn fr block (ptr + 0x18#64) [] ∗ ptsToU64 (ptr + 0x30#64) .full 0#64 ∗
    ptsToU64 (ptr + 0x38#64) .full 0#64 ∗ OptChainParamsPBOwn (ptr + 0x40#64) .full none ∗ ptsToU32 (ptr + 0x4c#64) .full 0#32
  rw [emp_sepConj]
  refine pure_sepConj_intro_left ⟨hb, Nat.le_refl _, by decide, by decide, by decide, by decide, fun _ => rfl⟩ ?_
  dsimp only [ptsToU64, ptsToU32] at hnr ⊢
  exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono hnr (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hcp)))))))

theorem chainParams_init_of_d8_wzr (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (hb : (ptr + 4#64).toNat + 8 ≤ 2 ^ 64) :
    (ptsTo ptr .full (leBytes64 1#64) ∗ ptsTo (ptr + 8#64) .full (leBytes32 0#32)) ⊢
      (ptsToU32 ptr .full 1#32 ∗ ChainParamsPBOwn block (ptr + 4#64) .full default) := by
  have heq : leBytes64 1#64 = leBytes32 1#32 ++ leBytes32 0#32 := by decide
  rw [heq, (pts_join0 ptr 4 _ _ (length_leBytes32 _) (by decide)).symm, sepConj_assoc]
  refine sepConj_mono_right _ ?_; unfold ChainParamsPBOwn; rw [BitVec.add_assoc]
  exact pure_sepConj_intro_left hb Entails.rfl

theorem chainPB_expose_cap (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (pb : ChainPB) :
    ChainPBOwn block ptr .full pb ⊢
      ∃ₛ cap : Nat, ∃ₛ R_c : SepProp, ⌜cap < 2 ^ 63⌝ ∗ ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R_c ∗
        ⌜(ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R_c) ⊢ ChainPBOwn block ptr .full pb⌝ := by
  unfold ChainPBOwn; apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; rintro ⟨hb, hle, hc63, hnz, hal, hbbnd⟩; dsimp only [ptsToU64]
  let R_c := ptsTo (ptr + 8#64) .full (leBytes64 bufPtr) ∗ ptsTo (ptr + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 pb.links.length)) ∗
    (if cap = 0 then emp else ChainEpochPBSliceOwn block bufPtr .full pb.links ∗
      (if Dfrac.full = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (pb.links.length * 112)) ((cap - pb.links.length) * 112) ∗ block bufPtr (cap * 112) else emp)) ∗
    SpqrByteVecOwn block (ptr + 0x18#64) .full pb.nextRoot ∗ ptsTo (ptr + 0x30#64) .full (leBytes64 pb.currentEpoch) ∗
    ptsTo (ptr + 0x38#64) .full (leBytes64 pb.sendEpoch) ∗ OptChainParamsPBOwn (ptr + 0x40#64) .full pb.params ∗
    ptsToU32 (ptr + 0x4c#64) .full pb.direction
  have hback : (ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R_c) ⊢ ChainPBOwn block ptr .full pb := by
    unfold ChainPBOwn; refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    exact pure_sepConj_intro_left ⟨hb, hle, hc63, hnz, hal, hbbnd⟩ Entails.rfl
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ R_c)
  refine pure_sepConj_intro_left (by omega : cap < 2 ^ 63) (Entails.trans (by dsimp only [R_c]; sep_perm : _ ⊢ ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R_c) ?_)
  exact sepConj_mono_right _ (Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ (pure_intro hback)))

theorem epochDirection_expose_cap (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (pb : EpochDirectionPB) :
    EpochDirectionPBOwn block ptr .full pb ⊢
      ∃ₛ cap : Nat, ∃ₛ R_ed : SepProp, ⌜cap < 2 ^ 63⌝ ∗ ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R_ed ∗
        ⌜(ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R_ed) ⊢ EpochDirectionPBOwn block ptr .full pb⌝ := by
  unfold EpochDirectionPBOwn; apply sepExists_elim; intro pad; apply pure_sepConj_elim_left; rintro ⟨hb56, hpad⟩
  conv in SpqrByteVecOwn block ptr .full pb.next => unfold SpqrByteVecOwn
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro cap
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hb24, hle, hc63, hnz, hbbnd⟩; dsimp only [ptsToU64]
  let R_ed := ptsTo (ptr + 8#64) .full (leBytes64 bufPtr) ∗ ptsTo (ptr + 16#64) .full (leBytes64 (BitVec.ofNat 64 pb.next.length)) ∗
    (if cap = 0 then emp else ptsTo bufPtr .full pb.next ∗
      (if Dfrac.full = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 pb.next.length) (cap - pb.next.length) ∗ block bufPtr cap else emp)) ∗
    SpqrByteVecOwn block (ptr + 0x18#64) .full pb.prev ∗ ptsToU32 (ptr + 0x30#64) .full pb.ctr ∗ ptsTo (ptr + 0x34#64) .full pad
  have hback : (ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R_ed) ⊢ EpochDirectionPBOwn block ptr .full pb := by
    unfold EpochDirectionPBOwn; refine Entails.trans ?_ (sepExists_intro _ pad); refine pure_sepConj_intro_left ⟨hb56, hpad⟩ ?_
    have hv1 : (ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ ptsTo (ptr + 8#64) .full (leBytes64 bufPtr) ∗
        ptsTo (ptr + 16#64) .full (leBytes64 (BitVec.ofNat 64 pb.next.length)) ∗
        (if cap = 0 then emp else ptsTo bufPtr .full pb.next ∗
          (if Dfrac.full = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 pb.next.length) (cap - pb.next.length) ∗ block bufPtr cap else emp))) ⊢
        SpqrByteVecOwn block ptr .full pb.next := by
      unfold SpqrByteVecOwn; refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      exact pure_sepConj_intro_left ⟨hb24, hle, hc63, hnz, hbbnd⟩ Entails.rfl
    exact Entails.trans (by dsimp only [R_ed]; sep_perm) (sepConj_mono_left _ hv1)
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ R_ed)
  refine pure_sepConj_intro_left hc63 (Entails.trans (by dsimp only [R_ed]; sep_perm : _ ⊢ ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R_ed) ?_)
  exact sepConj_mono_right _ (Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ (pure_intro hback)))

private theorem chainFlex_lens_gen {α : Type} (exactCap fr : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (pb : ChainPB) (cur : α) (F : α → SepProp) (upd : α → Bool × ChainPB)
    (hlinks : ∀ v, (upd v).2.links = pb.links) (Rest : SepProp)
    (hin : (MaybeZeroCapByteVecOwn fr block (ptr + 0x18#64) pb.nextRoot ∗
        ptsToU64 (ptr + 0x30#64) .full pb.currentEpoch ∗ ptsToU64 (ptr + 0x38#64) .full pb.sendEpoch ∗
        OptChainParamsPBOwn (ptr + 0x40#64) .full pb.params ∗ ptsToU32 (ptr + 0x4c#64) .full pb.direction) ⊢ F cur ∗ Rest)
    (hout : ∀ v, (F v ∗ Rest) ⊢ (MaybeZeroCapByteVecOwn (upd v).1 block (ptr + 0x18#64) (upd v).2.nextRoot ∗
        ptsToU64 (ptr + 0x30#64) .full (upd v).2.currentEpoch ∗ ptsToU64 (ptr + 0x38#64) .full (upd v).2.sendEpoch ∗
        OptChainParamsPBOwn (ptr + 0x40#64) .full (upd v).2.params ∗ ptsToU32 (ptr + 0x4c#64) .full (upd v).2.direction)) :
    ChainFlexOwn exactCap fr block ptr pb ⊢
      ∃ₛ R_f : SepProp, F cur ∗ R_f ∗ ⌜∀ v, (F v ∗ R_f) ⊢ ChainFlexOwn exactCap (upd v).1 block ptr (upd v).2⌝ := by
  unfold ChainFlexOwn; apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro hp
  let L := ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
    ptsToU64 (ptr + 0x10#64) .full (BitVec.ofNat 64 pb.links.length) ∗
    (if cap = 0 then emp else ChainEpochPBSliceOwn block bufPtr .full pb.links ∗
      (if Dfrac.full = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (pb.links.length * 112)) ((cap - pb.links.length) * 112) ∗ block bufPtr (cap * 112) else emp))
  have hset : ∀ v, (F v ∗ (L ∗ Rest)) ⊢ ChainFlexOwn exactCap (upd v).1 block ptr (upd v).2 := fun v => by
    unfold ChainFlexOwn; rw [hlinks v]
    refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine pure_sepConj_intro_left hp (Entails.trans (by dsimp only [L]; sep_perm : _ ⊢ L ∗ (F v ∗ Rest)) ?_)
    exact Entails.trans (sepConj_mono_right _ (hout v)) (by dsimp only [L]; sep_perm)
  refine Entails.trans ?_ (sepExists_intro _ (L ∗ Rest))
  refine Entails.trans (by dsimp only [L]; sep_perm : _ ⊢ L ∗ _) ?_
  refine Entails.trans (sepConj_mono_right _ hin) (Entails.trans (by sep_perm : _ ⊢ F cur ∗ (L ∗ Rest)) ?_)
  exact sepConj_mono_right _ (Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ (pure_intro hset)))

theorem chainFlex_lens_direction (exactCap fr : Bool) (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (pb : ChainPB) :
    ChainFlexOwn exactCap fr block ptr pb ⊢ ∃ₛ R_f : SepProp,
      ptsTo (ptr + 0x4c#64) .full (leBytes32 pb.direction) ∗ R_f ∗
      ⌜∀ v : BitVec 32, (ptsTo (ptr + 0x4c#64) .full (leBytes32 v) ∗ R_f) ⊢ ChainFlexOwn exactCap fr block ptr { pb with direction := v }⌝ :=
  chainFlex_lens_gen exactCap fr block ptr pb pb.direction (fun v => ptsTo (ptr + 0x4c#64) .full (leBytes32 v))
    (fun v => (fr, { pb with direction := v })) (fun _ => rfl) _ (by dsimp only [ptsToU32]; sep_perm) (fun _ => by dsimp only [ptsToU32]; sep_perm)

theorem chainFlex_lens_currentEpoch (exactCap fr : Bool) (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (pb : ChainPB) :
    ChainFlexOwn exactCap fr block ptr pb ⊢ ∃ₛ R_f : SepProp,
      ptsTo (ptr + 0x30#64) .full (leBytes64 pb.currentEpoch) ∗ R_f ∗
      ⌜∀ v : BitVec 64, (ptsTo (ptr + 0x30#64) .full (leBytes64 v) ∗ R_f) ⊢ ChainFlexOwn exactCap fr block ptr { pb with currentEpoch := v }⌝ :=
  chainFlex_lens_gen exactCap fr block ptr pb pb.currentEpoch (fun v => ptsTo (ptr + 0x30#64) .full (leBytes64 v))
    (fun v => (fr, { pb with currentEpoch := v })) (fun _ => rfl) _ (by dsimp only [ptsToU64]; sep_perm) (fun _ => by dsimp only [ptsToU64]; sep_perm)

theorem chainFlex_lens_sendEpoch (exactCap fr : Bool) (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (pb : ChainPB) :
    ChainFlexOwn exactCap fr block ptr pb ⊢ ∃ₛ R_f : SepProp,
      ptsTo (ptr + 0x38#64) .full (leBytes64 pb.sendEpoch) ∗ R_f ∗
      ⌜∀ v : BitVec 64, (ptsTo (ptr + 0x38#64) .full (leBytes64 v) ∗ R_f) ⊢ ChainFlexOwn exactCap fr block ptr { pb with sendEpoch := v }⌝ :=
  chainFlex_lens_gen exactCap fr block ptr pb pb.sendEpoch (fun v => ptsTo (ptr + 0x38#64) .full (leBytes64 v))
    (fun v => (fr, { pb with sendEpoch := v })) (fun _ => rfl) _ (by dsimp only [ptsToU64]; sep_perm) (fun _ => by dsimp only [ptsToU64]; sep_perm)

theorem chainFlex_lens_nextRoot (exactCap fr : Bool) (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (pb : ChainPB) :
    ChainFlexOwn exactCap fr block ptr pb ⊢ ∃ₛ R_f : SepProp,
      MaybeZeroCapByteVecOwn fr block (ptr + 0x18#64) pb.nextRoot ∗ R_f ∗
      ⌜∀ (fr' : Bool) (v : List (BitVec 8)), (MaybeZeroCapByteVecOwn fr' block (ptr + 0x18#64) v ∗ R_f) ⊢
        ChainFlexOwn exactCap fr' block ptr { pb with nextRoot := v }⌝ := by
  refine Entails.trans (chainFlex_lens_gen exactCap fr block ptr pb (fr, pb.nextRoot)
    (fun p : Bool × List (BitVec 8) => MaybeZeroCapByteVecOwn p.1 block (ptr + 0x18#64) p.2)
    (fun p => (p.1, { pb with nextRoot := p.2 })) (fun _ => rfl) _ (by sep_perm) (fun _ => by sep_perm)) ?_
  apply sepExists_elim; intro R_f; refine Entails.trans ?_ (sepExists_intro _ R_f)
  refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
  rw [← sepConj_emp (⌜∀ v : Bool × List (BitVec 8), _⌝)]
  exact pure_sepConj_elim_left fun h => Entails.trans (pure_sepConj_intro_left (fun fr' v => h (fr', v)) Entails.rfl) (Entails.of_eq (sepConj_emp _))

theorem chainFlex_lens_params (exactCap fr : Bool) (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (pb : ChainPB) :
    ChainFlexOwn exactCap fr block ptr pb ⊢ ∃ₛ R_f : SepProp,
      OptChainParamsPBOwn (ptr + 0x40#64) .full pb.params ∗ R_f ∗
      ⌜∀ v : Option ChainParamsPB, (OptChainParamsPBOwn (ptr + 0x40#64) .full v ∗ R_f) ⊢
        ChainFlexOwn exactCap fr block ptr { pb with params := v }⌝ :=
  chainFlex_lens_gen exactCap fr block ptr pb pb.params (fun v => OptChainParamsPBOwn (ptr + 0x40#64) .full v)
    (fun v => (fr, { pb with params := v })) (fun _ => rfl) _ (by sep_perm) (fun _ => by sep_perm)

/-! ## 5. Cursor, `ProtoPrefixStep`, & Polymorphic `mergeLoopBin`/`mergeMessage` Helpers -/

theorem subCursor_expose_len (bufPtrPtr slicePtr basePtr : BitVec 64) (baseBs cur : List (BitVec 8)) :
    ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ⊢
      ∃ₛ R_cur : SepProp, ⌜cur = baseBs.drop (baseBs.length - cur.length)⌝ ∗
        ptsTo (slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 cur.length)) ∗ R_cur ∗
        ⌜(ptsTo (slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 cur.length)) ∗ R_cur) ⊢
          ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur⌝ := by
  unfold ProstSubCursorOwn ProstBufCursorOwn; apply pure_sepConj_elim_left; intro h1; apply pure_sepConj_elim_left; intro h2
  let R_cur := ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full (basePtr + BitVec.ofNat 64 (baseBs.length - cur.length))
  have hback : (ptsTo (slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 cur.length)) ∗ R_cur) ⊢
      ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur :=
    pure_sepConj_intro_left h1 (pure_sepConj_intro_left h2 (by dsimp only [R_cur, ptsToU64]; sep_perm))
  refine Entails.trans ?_ (sepExists_intro _ R_cur)
  refine pure_sepConj_intro_left h1.2.2 (Entails.trans (by dsimp only [R_cur, ptsToU64]; sep_perm : _ ⊢ ptsTo (slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 cur.length)) ∗ R_cur) ?_)
  exact sepConj_mono_right _ (Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ (pure_intro hback)))

theorem sub_cursor_eq_drop {baseBs rest0 cur : List (BitVec 8)} {len : Nat}
    (hcur : cur = baseBs.drop (baseBs.length - cur.length))
    (hr0 : rest0 = baseBs.drop (baseBs.length - rest0.length))
    (hr0_le : rest0.length ≤ baseBs.length) (hlen_le : len ≤ rest0.length)
    (hcur_len : cur.length = rest0.length - len) : cur = rest0.drop len := by
  rw [hcur, hr0, List.drop_drop]; congr 1; omega

theorem and7_eq2_iff_truncate8 (x : BitVec 64) : (x &&& 7#64) = 2#64 ↔ (x &&& 7#64).truncate 8 = 2#8 :=
  ⟨fun h => by rw [h]; rfl, fun h => by
    have hlt : (x &&& 7#64).toNat < 8 := by
      have : (x &&& 7#64).toNat ≤ (7#64 : BitVec 64).toNat := by
        rw [BitVec.toNat_and]; exact Nat.and_le_right
      have h7 : (7#64 : BitVec 64).toNat = 7 := rfl; omega
    have htr : ((x &&& 7#64).truncate 8).toNat = 2 := by rw [h]; rfl
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)] at htr
    exact BitVec.eq_of_toNat_eq htr⟩

theorem protoPrefixStep_chainEpochPB_mergeField (m : ChainEpochPB) (tag : BitVec 32) (wt : WireType) (depth : Nat) :
    ProtoPrefixStep (fun bs => ChainEpochPB.mergeField m tag wt bs depth) := by
  unfold ChainEpochPB.mergeField
  refine ProtoPrefixStep.ite _ ?_ (ProtoPrefixStep.ite _ ?_ (protoPrefixStep_skipField _ _ _ _))
  · exact ProtoPrefixStep.bind_ok (protoPrefixStep_mergeOptMessage EpochDirectionPB.mergeField wt m.send depth)
      (by rintro _ _ _ _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩) (by rintro _ _ _ _ ⟨⟩)
  · exact ProtoPrefixStep.bind_ok (protoPrefixStep_mergeOptMessage EpochDirectionPB.mergeField wt m.recv depth)
      (by rintro _ _ _ _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩) (by rintro _ _ _ _ ⟨⟩)

theorem protoPrefixStep_chainPB_mergeField (m : ChainPB) (tag : BitVec 32) (wt : WireType) (depth : Nat) :
    ProtoPrefixStep (fun bs => ChainPB.mergeField m tag wt bs depth) := by
  unfold ChainPB.mergeField
  refine ProtoPrefixStep.ite _ ?_ (ProtoPrefixStep.ite _ ?_ (ProtoPrefixStep.ite _ ?_
    (ProtoPrefixStep.ite _ ?_ (ProtoPrefixStep.ite _ ?_ (ProtoPrefixStep.ite _ ?_ (protoPrefixStep_skipField _ _ _ _))))))
  · exact ProtoPrefixStep.bind_ok (protoPrefixStep_mergeInt32 _) (by rintro _ _ _ _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩) (by rintro _ _ _ _ ⟨⟩)
  · exact ProtoPrefixStep.bind_ok (protoPrefixStep_mergeUint64 _) (by rintro _ _ _ _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩) (by rintro _ _ _ _ ⟨⟩)
  · exact ProtoPrefixStep.bind_ok (protoPrefixStep_mergeRepeatedMessage _ _ _ _) (by rintro _ _ _ _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩) (by rintro _ _ _ _ ⟨⟩)
  · exact ProtoPrefixStep.bind_ok (protoPrefixStep_mergeBytes _) (by rintro _ _ _ _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩) (by rintro _ _ _ _ ⟨⟩)
  · exact ProtoPrefixStep.bind_ok (protoPrefixStep_mergeUint64 _) (by rintro _ _ _ _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩) (by rintro _ _ _ _ ⟨⟩)
  · exact ProtoPrefixStep.bind_ok (protoPrefixStep_mergeOptMessage _ _ _ _) (by rintro _ _ _ _ _ ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩) (by rintro _ _ _ _ ⟨⟩)

theorem mergeMessage_err_of_wt {M : Type} (mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8)))
    {wt : WireType} (m0 : M) (bs0 : List (BitVec 8)) (d : Nat) (h : wt ≠ .lengthDelimited) :
    mergeMessage mf wt m0 bs0 d = .error (.unexpectedWireType .lengthDelimited wt) := by
  have hne : (WireType.lengthDelimited != wt) = true := by cases wt <;> simp_all
  simp [mergeMessage, checkWireType, hne, Bind.bind, Except.bind]

theorem mergeMessage_err_of_dv {M : Type} (mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8)))
    (m0 : M) {bs0 : List (BitVec 8)} (depth' : Nat) {e : DecodeErr} (hdv : decodeVarint bs0 = .error e) :
    mergeMessage mf .lengthDelimited m0 bs0 (depth' + 1) = .error e := by
  simp [mergeMessage, checkWireType, hdv, Bind.bind, Except.bind]

private theorem takeExact_err_of_gt : ∀ {n : Nat} {bs : List (BitVec 8)}, bs.length < n → takeExact n bs = .error .bufferUnderflow
  | _ + 1, [], _ => rfl
  | _ + 1, _ :: _, h => by simp [takeExact, takeExact_err_of_gt (Nat.lt_of_succ_lt_succ h), Bind.bind, Except.bind]

theorem mergeMessage_err_of_underflow {M : Type} (mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8)))
    (m0 : M) {bs0 rest0 : List (BitVec 8)} {len : BitVec 64} (depth' : Nat)
    (hdv : decodeVarint bs0 = .ok (len, rest0)) (hlt : rest0.length < len.toNat) :
    mergeMessage mf .lengthDelimited m0 bs0 (depth' + 1) = .error .bufferUnderflow := by
  simp [mergeMessage, checkWireType, hdv, takeExact_err_of_gt hlt, Bind.bind, Except.bind]

theorem mergeMessage_err_of_eof {M : Type} {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {m0 curM : M} {bs0 rest0 cur : List (BitVec 8)} {len : BitVec 64} {depth' : Nat}
    (hdv0 : decodeVarint bs0 = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hle_lim : cur.length ≤ rest0.length - len.toNat) (hne_lim : cur.length ≠ rest0.length - len.toNat)
    (hloop_eq : mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth') :
    ∃ e, mergeMessage mf .lengthDelimited m0 bs0 (depth' + 1) = .error e :=
  mergeMessage_of_bin_none hmf (by rw [mergeMessageBin_of_loop hdv0 hlen_le, hloop_eq, mergeLoopBin.eq_def]; simp [hle_lim, hne_lim])

theorem mergeMessage_ok_of_exit {M : Type} {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {m0 curM : M} {bs0 rest0 cur : List (BitVec 8)} {len : BitVec 64} {depth' : Nat}
    (hdv0 : decodeVarint bs0 = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (heq_lim : cur.length = rest0.length - len.toNat)
    (hloop_eq : mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth') :
    mergeMessage mf .lengthDelimited m0 bs0 (depth' + 1) = .ok (curM, rest0.drop len.toNat) :=
  mergeMessage_of_bin_some hmf (by rw [mergeMessageBin_of_loop hdv0 hlen_le, hloop_eq, mergeLoopBin.eq_def]; simp [heq_lim])

theorem mergeMessage_err_of_dk {M : Type} {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {m0 curM : M} {bs0 rest0 cur : List (BitVec 8)} {len : BitVec 64} {depth' : Nat}
    (hdv0 : decodeVarint bs0 = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hgt : rest0.length - len.toNat < cur.length) (hdk_err : (decodeKey cur).toOption = none)
    (hloop_eq : mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth') :
    ∃ e, mergeMessage mf .lengthDelimited m0 bs0 (depth' + 1) = .error e := by
  obtain ⟨f', hf'⟩ : ∃ f', cur.length - (rest0.length - len.toNat) = f' + 1 := ⟨cur.length - (rest0.length - len.toNat) - 1, by omega⟩
  exact mergeMessage_of_bin_none hmf (by rw [mergeMessageBin_of_loop hdv0 hlen_le, hloop_eq, hf', mergeLoopBin.eq_def]; simp [show ¬ (cur.length ≤ rest0.length - len.toNat) by omega, hdk_err])

theorem mergeMessage_err_of_field {M : Type} {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {m0 curM : M} {bs0 rest0 cur rest : List (BitVec 8)} {len : BitVec 64}
    {tag : BitVec 32} {wt_f : WireType} {depth' : Nat} {ef : DecodeErr}
    (hdv0 : decodeVarint bs0 = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hgt : rest0.length - len.toNat < cur.length) (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (herr_f : mf curM tag wt_f rest depth' = .error ef)
    (hloop_eq : mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth') :
    ∃ e, mergeMessage mf .lengthDelimited m0 bs0 (depth' + 1) = .error e := by
  obtain ⟨f', hf'⟩ : ∃ f', cur.length - (rest0.length - len.toNat) = f' + 1 := ⟨cur.length - (rest0.length - len.toNat) - 1, by omega⟩
  exact mergeMessage_of_bin_none hmf (by rw [mergeMessageBin_of_loop hdv0 hlen_le, hloop_eq, hf', mergeLoopBin.eq_def]; simp [show ¬ (cur.length ≤ rest0.length - len.toNat) by omega, hdk, herr_f, Except.toOption])

theorem mergeLoopBin_step_ok {M : Type} {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {m0 curM nextM : M} {rest0 cur rest rest' : List (BitVec 8)} {len : BitVec 64}
    {tag : BitVec 32} {wt_f : WireType} {depth' : Nat}
    (hgt : rest0.length - len.toNat < cur.length) (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (hok_f : mf curM tag wt_f rest depth' = .ok (nextM, rest'))
    (hloop_eq : mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth') :
    mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (rest'.length - (rest0.length - len.toNat)) nextM rest' (rest0.length - len.toNat) depth' := by
  have hlt1 := decodeKey_length_lt hdk; have hle2 := (hmf curM tag wt_f depth').length_le hok_f
  obtain ⟨f', hf'⟩ : ∃ f', cur.length - (rest0.length - len.toNat) = f' + 1 := ⟨cur.length - (rest0.length - len.toNat) - 1, by omega⟩
  refine hloop_eq.trans ?_; rw [hf', mergeLoopBin.eq_def]
  simp only [show ¬ (cur.length ≤ rest0.length - len.toNat) by omega, ↓reduceIte, hdk, hok_f, Except.toOption]
  exact mergeLoopBin_fuel hmf _ rest' _ f' _ nextM depth' (Nat.le_refl _) (by omega) (Nat.le_refl _)

/-! ## 6. Generic `mergeLoopCanon` Budget Engine & `Ch`/`Links`/`Ep` Budgets -/

private theorem mlc_exit {M F : Type} {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    {f finF : F} {m : M} {cur : List (BitVec 8)} {lim d remP remS : Nat}
    (heq : cur.length = lim) (hml : mergeLoopCanon mf sc (cur.length - lim) f m cur lim d = some (finF, remP, remS)) :
    remP = 0 ∧ remS = 0 := by
  rw [mergeLoopCanon.eq_def] at hml
  simp only [heq, Nat.le_refl, ↓reduceIte, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hml
  exact ⟨hml.2.1.symm, hml.2.2.symm⟩

private theorem mlc_eof_false {M F : Type} {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    {f : F} {m : M} {cur : List (BitVec 8)} {lim d : Nat} {res : F × Nat × Nat}
    (hle : cur.length ≤ lim) (hne : cur.length ≠ lim)
    (hml : mergeLoopCanon mf sc (cur.length - lim) f m cur lim d = some res) : False := by
  rw [mergeLoopCanon.eq_def] at hml; simp [hle, hne] at hml

private theorem mlc_has_varint {M F : Type} {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    {f : F} {m : M} {cur : List (BitVec 8)} {lim d : Nat} {res : F × Nat × Nat}
    (hgt : lim < cur.length) (hml : mergeLoopCanon mf sc (cur.length - lim) f m cur lim d = some res) :
    ∃ kv r, decodeVarint cur = .ok (kv, r) := by
  obtain ⟨f', hf'⟩ : ∃ f', cur.length - lim = f' + 1 := ⟨cur.length - lim - 1, by omega⟩
  rw [hf', mergeLoopCanon.eq_def] at hml
  simp only [show ¬ (cur.length ≤ lim) by omega, ↓reduceIte] at hml
  rcases hdv : decodeVarint cur with _ | ⟨kv, r⟩
  · simp [decodeKey, hdv, Bind.bind, Except.bind, Except.toOption] at hml
  · exact ⟨kv, r, rfl⟩

private theorem mlc_dk_err_false {M F : Type} {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    {f : F} {m : M} {cur : List (BitVec 8)} {lim d : Nat} {res : F × Nat × Nat}
    (hgt : lim < cur.length) (hdk : (decodeKey cur).toOption = none)
    (hml : mergeLoopCanon mf sc (cur.length - lim) f m cur lim d = some res) : False := by
  obtain ⟨f', hf'⟩ : ∃ f', cur.length - lim = f' + 1 := ⟨cur.length - lim - 1, by omega⟩
  rw [hf', mergeLoopCanon.eq_def] at hml; simp [show ¬ (cur.length ≤ lim) by omega, hdk] at hml

private theorem mlc_step_peel {M F : Type} {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    (hpps : ∀ m t w d, ProtoPrefixStep (fun bs => mf m t w bs d))
    {f finF : F} {m : M} {cur rest : List (BitVec 8)} {tag : BitVec 32} {wt : WireType} {lim d remP remS : Nat}
    (hgt : lim < cur.length) (hdk : decodeKey cur = .ok ((tag, wt), rest))
    (hml : mergeLoopCanon mf sc (cur.length - lim) f m cur lim d = some (finF, remP, remS)) :
    ∃ nextF cp cs nextM rest' rp rs,
      sc f m tag wt rest = some (nextF, cp, cs) ∧ mf m tag wt rest d = .ok (nextM, rest') ∧
      mergeLoopCanon mf sc (rest'.length - lim) nextF nextM rest' lim d = some (finF, rp, rs) ∧
      remP = cp + rp ∧ remS = cs + rs := by
  obtain ⟨f', hf'⟩ : ∃ f', cur.length - lim = f' + 1 := ⟨cur.length - lim - 1, by omega⟩
  rw [hf', mergeLoopCanon.eq_def] at hml
  simp only [show ¬ (cur.length ≤ lim) by omega, ↓reduceIte, hdk, Except.toOption] at hml
  rcases hsc : sc f m tag wt rest with _ | ⟨nextF, cp, cs⟩
  · simp [hsc] at hml
  · simp only [hsc] at hml
    rcases hmf : mf m tag wt rest d with _ | ⟨nextM, rest'⟩
    · simp [hmf] at hml
    · simp only [hmf] at hml
      have hlt1 := decodeKey_length_lt hdk; have hle2 := (hpps m tag wt d).length_le hmf
      rw [mergeLoopCanon_fuel hpps (rest'.length - lim) rest' lim f' (rest'.length - lim)
        nextF nextM d (Nat.le_refl _) (by omega) (Nat.le_refl _)] at hml
      rcases hnext : mergeLoopCanon mf sc (rest'.length - lim) nextF nextM rest' lim d with _ | ⟨finF', rp, rs⟩
      · simp [hnext] at hml
      · simp only [hnext, Option.some.injEq, Prod.mk.injEq] at hml
        rcases hml with ⟨rfl, rfl, rfl⟩
        exact ⟨nextF, cp, cs, nextM, rest', rp, rs, rfl, rfl, hnext, rfl, rfl⟩

theorem top_chain_canon_peel {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx .canon heap block}
    {bs cur rest : List (BitVec 8)} {physAvail slotsAvail curPhys curSlots : Nat}
    {curM : PqRatchetState} {wt : WireType}
    (hne : cur ≠ []) (hdk : decodeKey cur = .ok ((2#32, wt), rest))
    (hb : TopLoopBudgetU d bs physAvail slotsAvail curM cur curPhys curSlots) :
    curM.chain = none ∧
    ∃ totP totS subP subS rp rs finF ch' rest',
      mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon bs.length () default bs 0 100 = some ((), totP, totS) ∧
      mergeMsgCanon ChainPB.mergeField chainStepCanon wt true default rest 100 = some (finF, subP, subS) ∧
      mergeMessage ChainPB.mergeField wt default rest 100 = .ok (ch', rest') ∧
      mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon rest'.length ()
          { curM with chain := some ch' } rest' 0 100 = some ((), rp, rs) ∧
      totP ≤ physAvail ∧ totS ≤ slotsAvail ∧
      physAvail - totP + (subP + rp) ≤ curPhys ∧ slotsAvail - totS + (subS + rs) ≤ curSlots := by
  obtain ⟨totP, totS, cp, cs, rp, rs, nextM, rest', htot, hsc, hmf, hnext, htP, htS, hcp, hcs⟩ :=
    topLoopBudgetU_step_peel hne hdk hb
  unfold pqRatchetStepCanon at hsc
  simp only [show (2#32 == 1#32) = false from rfl, Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and] at hsc
  rcases hch : curM.chain with _ | ch
  · simp only [hch, Option.isNone_none, ↓reduceIte] at hsc
    rcases hmc : mergeMsgCanon ChainPB.mergeField chainStepCanon wt true default rest 100 with _ | ⟨finF, sp, ss⟩
    · simp [hmc] at hsc
    · simp only [hmc, Option.some.injEq, Prod.mk.injEq] at hsc; rcases hsc with ⟨_, rfl, rfl⟩
      simp only [PqRatchetState.mergeField, show (2#32 == 1#32) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, hch, mergeOptMessage, Option.getD_none, Bind.bind, Except.bind] at hmf
      rcases hmm : mergeMessage ChainPB.mergeField wt default rest 100 with _ | ⟨ch', r'⟩
      · simp [hmm] at hmf
      · simp only [hmm, Except.ok.injEq, Prod.mk.injEq] at hmf; rcases hmf with ⟨rfl, rfl⟩
        exact ⟨rfl, totP, totS, sp, ss, rp, rs, finF, ch', r', htot, rfl, rfl, hnext, htP, htS, hcp, hcs⟩
  · simp [hch] at hsc

@[expose] def ChLoopBudgetU {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (d : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (bs : List (BitVec 8)) (physAvail slotsAvail paBase saBase : Nat)
    (rest_ch0 : List (BitVec 8)) (len_ch : BitVec 64)
    (fr : Bool) (curCh : ChainPB) (cur_ch : List (BitVec 8)) (pa_ch sa_ch : Nat) : Prop :=
  match mode with
  | .linear =>
    d.physNeedU bs ≤ physAvail ∧ d.slotsNeedU bs ≤ slotsAvail ∧
    physAvail - d.topStepPhys * (bs.length - cur_ch.length) ≤ pa_ch ∧
    slotsAvail - d.topStepSlots * (bs.length - cur_ch.length) ≤ sa_ch
  | .canon =>
    ∃ finF remP remS,
      mergeLoopCanon ChainPB.mergeField chainStepCanon
        (cur_ch.length - (rest_ch0.length - len_ch.toNat)) fr curCh cur_ch (rest_ch0.length - len_ch.toNat) 99 =
        some (finF, remP, remS) ∧ paBase + remP ≤ pa_ch ∧ saBase + remS ≤ sa_ch

theorem chLoopBudgetU_enter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs cur rest rest_ch0 : List (BitVec 8)} {len_ch : BitVec 64}
    {physAvail slotsAvail curPhys curSlots : Nat} {curM : PqRatchetState} {ch0 : ChainPB}
    (hch0 : ch0 = curM.chain.getD default) (hne : cur ≠ [])
    (hdk : decodeKey cur = .ok ((2#32, .lengthDelimited), rest)) (hr_lt_cur : rest.length < cur.length)
    (hdv0 : decodeVarint rest = .ok (len_ch, rest_ch0)) (hr0_lt : rest_ch0.length < rest.length)
    (_hlen_le : len_ch.toNat ≤ rest_ch0.length)
    (hb : TopLoopBudgetU d bs physAvail slotsAvail curM cur curPhys curSlots) :
    ∃ paBase saBase,
      ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch (mode == .canon) ch0 rest_ch0 curPhys curSlots ∧
      (∀ ch' pa_ch sa_ch,
        mergeMessage ChainPB.mergeField .lengthDelimited ch0 rest 100 = .ok (ch', rest_ch0.drop len_ch.toNat) →
        (mode = .linear →
          physAvail - d.topStepPhys * (bs.length - (rest_ch0.drop len_ch.toNat).length) ≤ pa_ch ∧
          slotsAvail - d.topStepSlots * (bs.length - (rest_ch0.drop len_ch.toNat).length) ≤ sa_ch) →
        (mode = .canon → paBase ≤ pa_ch ∧ saBase ≤ sa_ch) →
        TopLoopBudgetU d bs physAvail slotsAvail { curM with chain := some ch' } (rest_ch0.drop len_ch.toNat) pa_ch sa_ch) := by
  cases mode with
  | linear =>
    rcases hb with ⟨hp_in, hs_in, hpa_cur, hsa_cur⟩
    have hm1 := Nat.mul_le_mul_left d.topStepPhys (show bs.length - cur.length ≤ bs.length - rest_ch0.length by omega)
    have hm2 := Nat.mul_le_mul_left d.topStepSlots (show bs.length - cur.length ≤ bs.length - rest_ch0.length by omega)
    exact ⟨0, 0, ⟨hp_in, hs_in, by omega, by omega⟩, fun _ _ _ _ hlin _ => ⟨hp_in, hs_in, (hlin rfl).1, (hlin rfl).2⟩⟩
  | canon =>
    obtain ⟨hch_none, totP, totS, subP, subS, rp, rs, finF, ch1, r1, htot, hmc, hmm1, hnext, htP, htS, hcp, hcs⟩ :=
      top_chain_canon_peel hne hdk hb
    have hch0_def : ch0 = default := by rw [hch0, hch_none]; rfl
    subst hch0_def
    obtain ⟨_, _, _, _, _, _, hdv', _, hmc', hml'⟩ := msgCanon_entry_props (by rw [hmc]; rfl)
    rw [hdv0] at hdv'; simp only [Except.ok.injEq, Prod.mk.injEq] at hdv'; rcases hdv' with ⟨rfl, rfl⟩
    rw [hmc] at hmc'; simp only [Option.some.injEq, Prod.mk.injEq] at hmc'; rcases hmc' with ⟨rfl, rfl, rfl⟩
    refine ⟨physAvail - totP + rp, slotsAvail - totS + rs,
      ⟨finF, subP, subS, hml', by omega, by omega⟩, fun ch' pa_ch sa_ch hmm _ hcan => ?_⟩
    rw [hmm] at hmm1; simp only [Except.ok.injEq, Prod.mk.injEq] at hmm1; rcases hmm1 with ⟨rfl, rfl⟩
    exact ⟨totP, totS, rp, rs, htot, hnext, htP, htS, (hcan rfl).1, (hcan rfl).2⟩

theorem chLoopBudgetU_exit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_ch0 cur_ch : List (BitVec 8)} {len_ch : BitVec 64}
    {physAvail slotsAvail paBase saBase pa_ch sa_ch : Nat} {fr : Bool} {curCh : ChainPB}
    (_hlen_le : len_ch.toNat ≤ rest_ch0.length) (heq_lim : cur_ch.length = rest_ch0.length - len_ch.toNat)
    (hb : ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    (mode = .linear →
      physAvail - d.topStepPhys * (bs.length - (rest_ch0.drop len_ch.toNat).length) ≤ pa_ch ∧
      slotsAvail - d.topStepSlots * (bs.length - (rest_ch0.drop len_ch.toNat).length) ≤ sa_ch) ∧
    (mode = .canon → paBase ≤ pa_ch ∧ saBase ≤ sa_ch) := by
  cases mode with
  | linear =>
    have hdrop : (rest_ch0.drop len_ch.toNat).length = cur_ch.length := by rw [List.length_drop]; omega
    exact ⟨fun _ => by rw [hdrop]; exact ⟨hb.2.2.1, hb.2.2.2⟩, fun h => nomatch h⟩
  | canon =>
    rcases hb with ⟨_, _, _, hml, hpa, hsa⟩
    obtain ⟨rfl, rfl⟩ := mlc_exit heq_lim hml
    exact ⟨(fun h => nomatch h), fun _ => ⟨by omega, by omega⟩⟩

theorem chLoopBudgetU_lin_of_eof {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_ch0 cur_ch : List (BitVec 8)} {len_ch : BitVec 64}
    {physAvail slotsAvail paBase saBase pa_ch sa_ch : Nat} {fr : Bool} {curCh : ChainPB}
    (hle_lim : cur_ch.length ≤ rest_ch0.length - len_ch.toNat) (hne_lim : cur_ch.length ≠ rest_ch0.length - len_ch.toNat)
    (hb : ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) : mode = .linear := by
  cases mode with
  | linear => rfl
  | canon => rcases hb with ⟨_, _, _, hml, _, _⟩; exact False.elim (mlc_eof_false hle_lim hne_lim hml)

theorem chLoopBudgetU_has_varint {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_ch0 cur_ch : List (BitVec 8)} {len_ch : BitVec 64}
    {physAvail slotsAvail paBase saBase pa_ch sa_ch : Nat} {fr : Bool} {curCh : ChainPB}
    (hcur_le_bs : cur_ch.length ≤ bs.length) (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length)
    (hb : ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    d.codec.varintPhys ≤ pa_ch ∧ d.codec.varintSlots ≤ sa_ch ∧
    (mode = .linear ∨ ∃ kv r, decodeVarint cur_ch = .ok (kv, r)) := by
  cases mode with
  | linear =>
    rcases hb with ⟨hp_in, hs_in, hpa, hsa⟩
    have := top_linear_slack hcur_le_bs hp_in hpa; have := top_linear_slack hcur_le_bs hs_in hsa
    have := d.codec.errPhys_bounds; have := d.codec.errSlots_bounds; exact ⟨by omega, by omega, Or.inl rfl⟩
  | canon =>
    have ⟨hvp, hvs⟩ := d.codec.h_canon_varint rfl; rcases hb with ⟨_, _, _, hml, _, _⟩
    exact ⟨by omega, by omega, Or.inr (mlc_has_varint hgt hml)⟩

theorem chLoopBudgetU_lin_of_dk_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_ch0 cur_ch : List (BitVec 8)} {len_ch : BitVec 64}
    {physAvail slotsAvail paBase saBase pa_ch sa_ch : Nat} {fr : Bool} {curCh : ChainPB}
    (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length) (hdk_err : (decodeKey cur_ch).toOption = none)
    (hb : ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) : mode = .linear := by
  cases mode with
  | linear => rfl
  | canon => rcases hb with ⟨_, _, _, hml, _, _⟩; exact False.elim (mlc_dk_err_false hgt hdk_err hml)

theorem chLoopBudgetU_step_peel {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx .canon heap block}
    {bs rest_ch0 cur_ch rest_f : List (BitVec 8)} {len_ch : BitVec 64}
    {physAvail slotsAvail paBase saBase pa_ch sa_ch : Nat} {fr : Bool} {curCh : ChainPB}
    {tag : BitVec 32} {wt_f : WireType}
    (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length) (hdk : decodeKey cur_ch = .ok ((tag, wt_f), rest_f))
    (hb : ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    ∃ nextF cp cs nextCh rest_f' finF rp rs,
      chainStepCanon fr curCh tag wt_f rest_f = some (nextF, cp, cs) ∧
      ChainPB.mergeField curCh tag wt_f rest_f 99 = .ok (nextCh, rest_f') ∧
      mergeLoopCanon ChainPB.mergeField chainStepCanon (rest_f'.length - (rest_ch0.length - len_ch.toNat))
        nextF nextCh rest_f' (rest_ch0.length - len_ch.toNat) 99 = some (finF, rp, rs) ∧
      paBase + (cp + rp) ≤ pa_ch ∧ saBase + (cs + rs) ≤ sa_ch := by
  rcases hb with ⟨finF, _, _, hml, hpa, hsa⟩
  obtain ⟨nextF, cp, cs, nextCh, rest_f', rp, rs, hsc, hmf, hnext, rfl, rfl⟩ :=
    mlc_step_peel protoPrefixStep_chainPB_mergeField hgt hdk hml
  exact ⟨nextF, cp, cs, nextCh, rest_f', finF, rp, rs, hsc, hmf, hnext, hpa, hsa⟩

theorem chLoopBudgetU_lin_of_field_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_ch0 cur_ch rest_f : List (BitVec 8)} {len_ch : BitVec 64}
    {physAvail slotsAvail paBase saBase pa_ch sa_ch : Nat} {fr : Bool} {curCh : ChainPB}
    {tag : BitVec 32} {wt_f : WireType} {e : DecodeErr}
    (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length) (hdk : decodeKey cur_ch = .ok ((tag, wt_f), rest_f))
    (herr : ChainPB.mergeField curCh tag wt_f rest_f 99 = .error e)
    (hb : ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) : mode = .linear := by
  cases mode with
  | linear => rfl
  | canon => obtain ⟨_, _, _, _, _, _, _, _, _, hmf, _, _, _⟩ := chLoopBudgetU_step_peel hgt hdk hb; rw [herr] at hmf; cases hmf

theorem chLoopBudgetU_lin_of_skip {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_ch0 cur_ch rest_f : List (BitVec 8)} {len_ch : BitVec 64}
    {physAvail slotsAvail paBase saBase pa_ch sa_ch : Nat} {fr : Bool} {curCh : ChainPB}
    {tag : BitVec 32} {wt_f : WireType}
    (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length) (hdk : decodeKey cur_ch = .ok ((tag, wt_f), rest_f))
    (hne : tag ≠ 1#32 ∧ tag ≠ 2#32 ∧ tag ≠ 3#32 ∧ tag ≠ 4#32 ∧ tag ≠ 5#32 ∧ tag ≠ 6#32)
    (hb : ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) : mode = .linear := by
  cases mode with
  | linear => rfl
  | canon =>
    obtain ⟨_, _, _, _, _, _, _, _, hsc, _, _, _, _⟩ := chLoopBudgetU_step_peel hgt hdk hb
    rcases hne with ⟨h1, h2, h3, h4, h5, h6⟩; unfold chainStepCanon at hsc
    simp [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h4, beq_false_of_ne h5, beq_false_of_ne h6] at hsc

theorem chLoopBudgetU_varint_field_has_dv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_ch0 cur_ch rest_f : List (BitVec 8)} {len_ch : BitVec 64}
    {physAvail slotsAvail paBase saBase pa_ch sa_ch : Nat} {fr : Bool} {curCh : ChainPB} {tag : BitVec 32}
    (hcur_le_bs : cur_ch.length ≤ bs.length) (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length)
    (htag : tag = 1#32 ∨ tag = 2#32 ∨ tag = 5#32) (hdk : decodeKey cur_ch = .ok ((tag, .varint), rest_f))
    (hb : ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    d.codec.varintPhys ≤ pa_ch ∧ d.codec.varintSlots ≤ sa_ch ∧ (mode = .linear ∨ ∃ v r, decodeVarint rest_f = .ok (v, r)) := by
  cases mode with
  | linear =>
    rcases hb with ⟨hp_in, hs_in, hpa, hsa⟩
    have := top_linear_slack hcur_le_bs hp_in hpa; have := top_linear_slack hcur_le_bs hs_in hsa
    have := d.codec.errPhys_bounds; have := d.codec.errSlots_bounds; exact ⟨by omega, by omega, Or.inl rfl⟩
  | canon =>
    have ⟨hvp, hvs⟩ := d.codec.h_canon_varint rfl
    obtain ⟨_, _, _, _, _, _, _, _, _, hmf, _, _, _⟩ := chLoopBudgetU_step_peel hgt hdk hb
    refine ⟨by omega, by omega, Or.inr ?_⟩
    rcases hdv : decodeVarint rest_f with _ | ⟨v, r⟩
    · rcases htag with rfl | rfl | rfl <;>
        simp [ChainPB.mergeField, CryptoVerification.LibsignalSpqrV1.Proto.mergeInt32,
          CryptoVerification.LibsignalSpqrV1.Proto.mergeUint64,
          CryptoVerification.LibsignalSpqrV1.Proto.checkWireType, hdv, Bind.bind, Except.bind] at hmf
    · exact ⟨v, r, rfl⟩

theorem chLoopBudgetU_varint_advance {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_ch0 cur_ch rest_f rest_f' : List (BitVec 8)} {len_ch : BitVec 64}
    {physAvail slotsAvail paBase saBase pa_ch sa_ch : Nat} {fr : Bool} {curCh nextCh : ChainPB} {tag : BitVec 32}
    (hcur_le_bs : cur_ch.length ≤ bs.length) (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length)
    (hlt' : rest_f'.length ≤ cur_ch.length) (htag : tag = 1#32 ∨ tag = 2#32 ∨ tag = 5#32)
    (hdk : decodeKey cur_ch = .ok ((tag, .varint), rest_f))
    (hmf : ChainPB.mergeField curCh tag .varint rest_f 99 = .ok (nextCh, rest_f'))
    (hb : ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr nextCh rest_f' pa_ch sa_ch := by
  cases mode with
  | linear =>
    rcases hb with ⟨hp_in, hs_in, hpa, hsa⟩
    exact ⟨hp_in, hs_in, top_linear_advance hcur_le_bs hlt' (cost := 0) (by omega) hpa (by omega),
      top_linear_advance hcur_le_bs hlt' (cost := 0) (by omega) hsa (by omega)⟩
  | canon =>
    obtain ⟨_, _, _, _, _, finF, rp, rs, hsc, hmf1, hnext, hpa, hsa⟩ := chLoopBudgetU_step_peel hgt hdk hb
    rw [hmf] at hmf1; simp only [Except.ok.injEq, Prod.mk.injEq] at hmf1; rcases hmf1 with ⟨rfl, rfl⟩
    unfold chainStepCanon at hsc
    rcases htag with rfl | rfl | rfl <;>
      (simp only [beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsc
       rcases hsc with ⟨rfl, rfl, rfl⟩; exact ⟨finF, rp, rs, hnext, by omega, by omega⟩)

theorem chLoopBudgetU_bytes_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_ch0 cur_ch rest_f : List (BitVec 8)} {len_ch : BitVec 64}
    {physAvail slotsAvail paBase saBase pa_ch sa_ch : Nat} {fr : Bool} {curCh : ChainPB} {wt_f : WireType}
    (hcur_le_bs : cur_ch.length ≤ bs.length) (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length)
    (hdk : decodeKey cur_ch = .ok ((4#32, wt_f), rest_f))
    (hb : ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    bytesCostP mode d.codec.bytesPhys wt_f rest_f ≤ pa_ch ∧ bytesCostS mode d.codec.bytesSlots wt_f rest_f ≤ sa_ch ∧
    (mode = .canon → fr = true ∧ ∃ newBs r', mergeBytes wt_f rest_f = .ok (newBs, r')) := by
  cases mode with
  | linear =>
    rcases hb with ⟨hp_in, hs_in, hpa, hsa⟩
    have := top_linear_slack hcur_le_bs hp_in hpa; have := top_linear_slack hcur_le_bs hs_in hsa
    have := Nat.le_trans (Nat.le_add_right d.codec.stepPhys d.growEpochPhys)
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left d.topStepPhys (show 1 ≤ cur_ch.length by omega)))
    have := Nat.le_trans (Nat.le_add_right d.codec.stepSlots d.growEpochSlots)
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left d.topStepSlots (show 1 ≤ cur_ch.length by omega)))
    have := d.codec.stepPhys_bounds; have := d.codec.stepSlots_bounds
    exact ⟨by dsimp only [bytesCostP]; omega, by dsimp only [bytesCostS]; omega, fun h => nomatch h⟩
  | canon =>
    obtain ⟨_, _, _, _, _, _, _, _, hsc, _, _, hpa, hsa⟩ := chLoopBudgetU_step_peel hgt hdk hb
    unfold chainStepCanon at hsc
    simp only [show (4#32 == 1#32) = false from rfl, show (4#32 == 2#32) = false from rfl,
      show (4#32 == 5#32) = false from rfl, show (4#32 == 3#32) = false from rfl,
      beq_self_eq_true, Bool.or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hsc
    rcases hfr : fr with _ | _
    · simp [hfr] at hsc
    · simp only [hfr, Bool.true_and] at hsc
      rcases hmb : mergeBytes wt_f rest_f with _ | ⟨nb, r'⟩
      · simp [hmb, Except.toOption] at hsc
      · simp only [hmb, Except.toOption, Option.isSome_some, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsc
        rcases hsc with ⟨_, rfl, rfl⟩
        exact ⟨by dsimp only [bytesCostP]; omega, by dsimp only [bytesCostS]; omega, fun _ => ⟨rfl, nb, r', rfl⟩⟩

theorem chLoopBudgetU_bytes_advance {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_ch0 cur_ch rest_f rest_f' : List (BitVec 8)} {len_ch : BitVec 64}
    {physAvail slotsAvail paBase saBase pa_ch sa_ch pa' sa' : Nat} {fr : Bool} {curCh : ChainPB}
    {wt_f : WireType} {newBs : List (BitVec 8)}
    (hcur_le_bs : cur_ch.length ≤ bs.length) (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length)
    (hlt' : rest_f'.length < cur_ch.length) (hdk : decodeKey cur_ch = .ok ((4#32, wt_f), rest_f))
    (hmb : mergeBytes wt_f rest_f = .ok (newBs, rest_f'))
    (hpa_sub : pa_ch - bytesCostP mode d.codec.bytesPhys wt_f rest_f ≤ pa')
    (hsa_sub : sa_ch - bytesCostS mode d.codec.bytesSlots wt_f rest_f ≤ sa')
    (hb : ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch false { curCh with nextRoot := newBs } rest_f' pa' sa' := by
  cases mode with
  | linear =>
    rcases hb with ⟨hp_in, hs_in, hpa, hsa⟩
    dsimp only [bytesCostP, bytesCostS] at hpa_sub hsa_sub
    have := d.codec.stepPhys_bounds; have := d.codec.stepSlots_bounds
    have hcp : d.codec.bytesPhys ≤ d.topStepPhys * (cur_ch.length - rest_f'.length) :=
      Nat.le_trans (by dsimp only [SpqrDecodeStateDepsU.topStepPhys]; omega)
        (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (by omega)))
    have hcs : d.codec.bytesSlots ≤ d.topStepSlots * (cur_ch.length - rest_f'.length) :=
      Nat.le_trans (by dsimp only [SpqrDecodeStateDepsU.topStepSlots]; omega)
        (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (by omega)))
    exact ⟨hp_in, hs_in, top_linear_advance hcur_le_bs (Nat.le_of_lt hlt') hcp hpa hpa_sub,
      top_linear_advance hcur_le_bs (Nat.le_of_lt hlt') hcs hsa hsa_sub⟩
  | canon =>
    obtain ⟨_, _, _, _, _, finF, rp, rs, hsc, hmf1, hnext, hpa, hsa⟩ := chLoopBudgetU_step_peel hgt hdk hb
    have hmf : ChainPB.mergeField curCh 4#32 wt_f rest_f 99 = .ok ({ curCh with nextRoot := newBs }, rest_f') := by
      simp [ChainPB.mergeField, hmb, Bind.bind, Except.bind]
    rw [hmf] at hmf1; simp only [Except.ok.injEq, Prod.mk.injEq] at hmf1; rcases hmf1 with ⟨rfl, rfl⟩
    unfold chainStepCanon at hsc
    simp only [show (4#32 == 1#32) = false from rfl, show (4#32 == 2#32) = false from rfl,
      show (4#32 == 5#32) = false from rfl, show (4#32 == 3#32) = false from rfl,
      beq_self_eq_true, Bool.or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      hmb, Except.toOption, Option.isSome_some, Bool.and_true] at hsc
    rcases hfr : fr with _ | _
    · simp [hfr] at hsc
    · simp only [hfr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsc; rcases hsc with ⟨rfl, rfl, rfl⟩
      dsimp only [bytesCostP, bytesCostS] at hpa_sub hsa_sub; exact ⟨finF, rp, rs, hnext, by omega, by omega⟩

theorem chLoopBudgetU_params_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_ch0 cur_ch rest_f : List (BitVec 8)} {len_ch : BitVec 64}
    {physAvail slotsAvail paBase saBase pa_ch sa_ch : Nat} {fr : Bool} {curCh : ChainPB}
    {cp0 : ChainParamsPB} {wt_f : WireType} (hcp0 : cp0 = curCh.params.getD default)
    (hcur_le_bs : cur_ch.length ≤ bs.length) (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length)
    (hlt_dv : rest_f.length < cur_ch.length) (hdk : decodeKey cur_ch = .ok ((6#32, wt_f), rest_f))
    (hb : ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    msgPhysNeedU mode ChainParamsPB.mergeField chainParamsStepCanon d.codec.stepPhys d.codec.errPhys 1 wt_f () cp0 rest_f 99 ≤ pa_ch ∧
    msgSlotsNeedU mode ChainParamsPB.mergeField chainParamsStepCanon d.codec.stepSlots d.codec.errSlots 1 wt_f () cp0 rest_f 99 ≤ sa_ch ∧
    (mode = .canon → curCh.params = none ∧
      (mergeMsgCanon ChainParamsPB.mergeField chainParamsStepCanon wt_f () cp0 rest_f 99).isSome = true) := by
  cases mode with
  | linear =>
    rcases hb with ⟨hp_in, hs_in, hpa, hsa⟩
    have := top_linear_slack hcur_le_bs hp_in hpa; have := top_linear_slack hcur_le_bs hs_in hsa
    have := mergePhysNeed_le_linear ChainParamsPB.mergeField d.codec.stepPhys d.codec.errPhys 1 wt_f cp0 rest_f 99
    have := mergePhysNeed_le_linear ChainParamsPB.mergeField d.codec.stepSlots d.codec.errSlots 1 wt_f cp0 rest_f 99
    have hm1 : d.codec.stepPhys * rest_f.length + d.codec.stepPhys ≤ d.topStepPhys * cur_ch.length := by
      have h := Nat.mul_le_mul_left d.codec.stepPhys (show rest_f.length + 1 ≤ cur_ch.length by omega)
      rw [Nat.mul_add, Nat.mul_one] at h; exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    have hm2 : d.codec.stepSlots * rest_f.length + d.codec.stepSlots ≤ d.topStepSlots * cur_ch.length := by
      have h := Nat.mul_le_mul_left d.codec.stepSlots (show rest_f.length + 1 ≤ cur_ch.length by omega)
      rw [Nat.mul_add, Nat.mul_one] at h; exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed]; exact ⟨by omega, by omega, fun h => nomatch h⟩
  | canon =>
    obtain ⟨_, _, _, _, _, _, _, _, hsc, _, _, hpa, hsa⟩ := chLoopBudgetU_step_peel hgt hdk hb
    unfold chainStepCanon at hsc
    simp only [show (6#32 == 1#32) = false from rfl, show (6#32 == 2#32) = false from rfl,
      show (6#32 == 5#32) = false from rfl, show (6#32 == 3#32) = false from rfl,
      show (6#32 == 4#32) = false from rfl, beq_self_eq_true, Bool.or_self, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hsc
    rcases hp_opt : curCh.params with _ | _
    · simp only [hp_opt, Option.isNone_none, ↓reduceIte] at hsc
      have hcp_def : cp0 = default := by rw [hcp0, hp_opt]; rfl
      subst hcp_def
      rcases hmc : mergeMsgCanon ChainParamsPB.mergeField chainParamsStepCanon wt_f () default rest_f 99 with _ | ⟨u, sp, ss⟩
      · simp [hmc] at hsc
      · simp only [hmc, Option.some.injEq, Prod.mk.injEq] at hsc; rcases hsc with ⟨_, rfl, rfl⟩
        dsimp only [msgPhysNeedU, msgSlotsNeedU]; rw [hmc]; dsimp only; exact ⟨by omega, by omega, fun _ => ⟨rfl, rfl⟩⟩
    · simp [hp_opt] at hsc

theorem chLoopBudgetU_params_advance {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_ch0 cur_ch rest_f rest_f' : List (BitVec 8)} {len_ch : BitVec 64}
    {physAvail slotsAvail paBase saBase pa_ch sa_ch pa' sa' : Nat} {fr : Bool} {curCh : ChainPB}
    {cp0 cp' : ChainParamsPB} {wt_f : WireType} (hcp0 : cp0 = curCh.params.getD default)
    (hcur_le_bs : cur_ch.length ≤ bs.length) (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length)
    (hlt_dv : rest_f.length < cur_ch.length) (hle' : rest_f'.length ≤ rest_f.length)
    (hdk : decodeKey cur_ch = .ok ((6#32, wt_f), rest_f))
    (hm_cp : mergeMessage ChainParamsPB.mergeField wt_f cp0 rest_f 99 = .ok (cp', rest_f'))
    (hpa_sub : pa_ch - msgPhysNeedU mode ChainParamsPB.mergeField chainParamsStepCanon d.codec.stepPhys d.codec.errPhys 1 wt_f () cp0 rest_f 99 ≤ pa')
    (hsa_sub : sa_ch - msgSlotsNeedU mode ChainParamsPB.mergeField chainParamsStepCanon d.codec.stepSlots d.codec.errSlots 1 wt_f () cp0 rest_f 99 ≤ sa')
    (hb : ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr { curCh with params := some cp' } rest_f' pa' sa' := by
  cases mode with
  | linear =>
    rcases hb with ⟨hp_in, hs_in, hpa, hsa⟩
    dsimp only [msgPhysNeedU, msgSlotsNeedU, mergePhysNeed, mergeSlotsNeed] at hpa_sub hsa_sub
    rw [hm_cp] at hpa_sub hsa_sub; dsimp only at hpa_sub hsa_sub
    exact ⟨hp_in, hs_in,
      top_linear_advance hcur_le_bs (by omega) (Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))) hpa hpa_sub,
      top_linear_advance hcur_le_bs (by omega) (Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))) hsa hsa_sub⟩
  | canon =>
    obtain ⟨_, _, _, _, _, finF, rp, rs, hsc, hmf1, hnext, hpa, hsa⟩ := chLoopBudgetU_step_peel hgt hdk hb
    have hmf : ChainPB.mergeField curCh 6#32 wt_f rest_f 99 = .ok ({ curCh with params := some cp' }, rest_f') := by
      have hm' := hm_cp; rw [hcp0] at hm'
      simp only [ChainPB.mergeField, show (6#32 == 1#32) = false from rfl, show (6#32 == 2#32) = false from rfl,
        show (6#32 == 3#32) = false from rfl, show (6#32 == 4#32) = false from rfl, show (6#32 == 5#32) = false from rfl,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, mergeOptMessage, hm', Bind.bind, Except.bind]
    rw [hmf] at hmf1; simp only [Except.ok.injEq, Prod.mk.injEq] at hmf1; rcases hmf1 with ⟨rfl, rfl⟩
    unfold chainStepCanon at hsc
    simp only [show (6#32 == 1#32) = false from rfl, show (6#32 == 2#32) = false from rfl,
      show (6#32 == 5#32) = false from rfl, show (6#32 == 3#32) = false from rfl,
      show (6#32 == 4#32) = false from rfl, beq_self_eq_true, Bool.or_self, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hsc
    rcases hp_opt : curCh.params with _ | _
    · simp only [hp_opt, Option.isNone_none, ↓reduceIte] at hsc
      have hcp_def : cp0 = default := by rw [hcp0, hp_opt]; rfl
      subst hcp_def
      rcases hmc : mergeMsgCanon ChainParamsPB.mergeField chainParamsStepCanon wt_f () default rest_f 99 with _ | ⟨u, sp, ss⟩
      · simp [hmc] at hsc
      · simp only [hmc, Option.some.injEq, Prod.mk.injEq] at hsc; rcases hsc with ⟨rfl, rfl, rfl⟩
        dsimp only [msgPhysNeedU, msgSlotsNeedU] at hpa_sub hsa_sub; rw [hmc] at hpa_sub hsa_sub; dsimp only at hpa_sub hsa_sub
        exact ⟨finF, rp, rs, hnext, by omega, by omega⟩
    · simp [hp_opt] at hsc

@[expose] def LinksEntryBudgetU {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (d : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (bs : List (BitVec 8)) (physAvail slotsAvail epBaseP epBaseS : Nat)
    (curCh : ChainPB) (wt_f : WireType) (rest_f : List (BitVec 8)) (pa_ch sa_ch : Nat) : Prop :=
  match mode with
  | .linear =>
    d.physNeedU bs ≤ physAvail ∧ d.slotsNeedU bs ≤ slotsAvail ∧
    physAvail - d.topStepPhys * (bs.length - (rest_f.length + 1)) ≤ pa_ch ∧
    slotsAvail - d.topStepSlots * (bs.length - (rest_f.length + 1)) ≤ sa_ch
  | .canon =>
    curCh.links.length < 4 ∧ ∃ subP subS,
      mergeMsgCanon ChainEpochPB.mergeField chainEpochStepCanon wt_f () default rest_f 99 = some ((), subP, subS) ∧
      epBaseP + (if curCh.links.length = 0 then poolAllocPhys 448 else 0) + subP ≤ pa_ch ∧
      epBaseS + (if curCh.links.length = 0 then poolAllocSlots6400 448 else 0) + subS ≤ sa_ch

theorem chLoopBudgetU_links_enter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_ch0 cur_ch rest_f : List (BitVec 8)} {len_ch : BitVec 64}
    {physAvail slotsAvail paBase saBase pa_ch sa_ch : Nat} {fr : Bool} {curCh : ChainPB} {wt_f : WireType}
    (hcur_le_bs : cur_ch.length ≤ bs.length) (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length)
    (hlt_dv : rest_f.length < cur_ch.length) (hdk : decodeKey cur_ch = .ok ((3#32, wt_f), rest_f))
    (hb : ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    ∃ epBaseP epBaseS,
      LinksEntryBudgetU d bs physAvail slotsAvail epBaseP epBaseS curCh wt_f rest_f pa_ch sa_ch ∧
      (∀ ep rest_f' pa' sa',
        ChainPB.mergeField curCh 3#32 wt_f rest_f 99 = .ok ({ curCh with links := curCh.links ++ [ep] }, rest_f') →
        (mode = .linear →
          physAvail - d.topStepPhys * (bs.length - rest_f'.length) ≤ pa' ∧
          slotsAvail - d.topStepSlots * (bs.length - rest_f'.length) ≤ sa') →
        (mode = .canon → epBaseP ≤ pa' ∧ epBaseS ≤ sa') →
        ChLoopBudgetU d bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr
          { curCh with links := curCh.links ++ [ep] } rest_f' pa' sa') := by
  cases mode with
  | linear =>
    rcases hb with ⟨hp_in, hs_in, hpa, hsa⟩
    have hm1 := Nat.mul_le_mul_left d.topStepPhys (show bs.length - cur_ch.length ≤ bs.length - (rest_f.length + 1) by omega)
    have hm2 := Nat.mul_le_mul_left d.topStepSlots (show bs.length - cur_ch.length ≤ bs.length - (rest_f.length + 1) by omega)
    exact ⟨0, 0, ⟨hp_in, hs_in, by omega, by omega⟩, fun _ _ _ _ _ hlin _ => ⟨hp_in, hs_in, (hlin rfl).1, (hlin rfl).2⟩⟩
  | canon =>
    obtain ⟨_, _, _, _, _, finF, rp, rs, hsc, hmf1, hnext, hpa, hsa⟩ := chLoopBudgetU_step_peel hgt hdk hb
    unfold chainStepCanon at hsc
    simp only [show (3#32 == 1#32) = false from rfl, show (3#32 == 2#32) = false from rfl,
      show (3#32 == 5#32) = false from rfl, beq_self_eq_true, Bool.or_self, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hsc
    by_cases hlt4 : curCh.links.length < 4
    · simp only [decide_eq_true hlt4, ↓reduceIte] at hsc
      rcases hmc : mergeMsgCanon ChainEpochPB.mergeField chainEpochStepCanon wt_f () default rest_f 99 with _ | ⟨u, sp, ss⟩
      · simp [hmc] at hsc
      · cases u; simp only [hmc, Option.some.injEq, Prod.mk.injEq] at hsc; rcases hsc with ⟨rfl, rfl, rfl⟩
        refine ⟨paBase + rp, saBase + rs, ⟨hlt4, sp, ss, hmc, by omega, by omega⟩, fun _ _ _ _ hmf _ hcan => ?_⟩
        rw [hmf] at hmf1; simp only [Except.ok.injEq, Prod.mk.injEq] at hmf1; rcases hmf1 with ⟨rfl, rfl⟩
        exact ⟨finF, rp, rs, hnext, (hcan rfl).1, (hcan rfl).2⟩
    · simp [hlt4] at hsc

@[expose] def EpLoopBudgetU {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (d : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (bs rest_f rest_ep0 : List (BitVec 8)) (len_ep : BitVec 64)
    (physAvail slotsAvail epBaseP epBaseS : Nat)
    (curCh : ChainPB) (curEp : ChainEpochPB) (cur_ep : List (BitVec 8)) (pa_ep sa_ep : Nat) : Prop :=
  match mode with
  | .linear =>
    d.physNeedU bs ≤ physAvail ∧ d.slotsNeedU bs ≤ slotsAvail ∧
    physAvail - d.topStepPhys * (bs.length - (rest_f.length + 1)) - d.codec.stepPhys * (rest_ep0.length - cur_ep.length) ≤ pa_ep ∧
    slotsAvail - d.topStepSlots * (bs.length - (rest_f.length + 1)) - d.codec.stepSlots * (rest_ep0.length - cur_ep.length) ≤ sa_ep
  | .canon =>
    curCh.links.length < 4 ∧ ∃ remP remS,
      mergeLoopCanon ChainEpochPB.mergeField chainEpochStepCanon
        (cur_ep.length - (rest_ep0.length - len_ep.toNat)) () curEp cur_ep (rest_ep0.length - len_ep.toNat) 98 = some ((), remP, remS) ∧
      epBaseP + (if curCh.links.length = 0 then poolAllocPhys 448 else 0) + remP ≤ pa_ep ∧
      epBaseS + (if curCh.links.length = 0 then poolAllocSlots6400 448 else 0) + remS ≤ sa_ep

theorem ep_linear_slack_k {C G E bsLen rfLen r0Len curLen remLen avail pa k : Nat}
    (hrf : rfLen < bsLen) (_hr0 : r0Len < rfLen) (_hcur : curLen ≤ r0Len) (hk : (r0Len - curLen) + remLen + k ≤ rfLen + 1)
    (hin : (C + G) * bsLen + 6 * E ≤ avail)
    (hpa : avail - (C + G) * (bsLen - (rfLen + 1)) - C * (r0Len - curLen) ≤ pa) :
    avail - ((C + G) * bsLen + 6 * E) + C * remLen + k * C + 6 * E ≤ pa := by
  have h0 := top_linear_slack (sLen := rfLen + 1) (by omega) hin (Nat.le_refl _)
  have h2 := Nat.mul_le_mul_left C hk
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm C k] at h2
  have := Nat.le_trans h2 (Nat.mul_le_mul_right _ (Nat.le_add_right C G)); omega

theorem linksEntryBudgetU_lin_of_wt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_f : List (BitVec 8)} {physAvail slotsAvail epBaseP epBaseS pa_ch sa_ch : Nat}
    {curCh : ChainPB} {wt_f : WireType} (hwt_ne : wt_f ≠ .lengthDelimited)
    (hb : LinksEntryBudgetU d bs physAvail slotsAvail epBaseP epBaseS curCh wt_f rest_f pa_ch sa_ch) : mode = .linear := by
  cases mode with
  | linear => rfl
  | canon => rcases hb with ⟨_, _, _, hmc, _, _⟩; exact absurd (msgCanon_entry_props (by rw [hmc]; rfl)).1 hwt_ne

theorem linksEntryBudgetU_has_dv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_f : List (BitVec 8)} {physAvail slotsAvail epBaseP epBaseS pa_ch sa_ch : Nat} {curCh : ChainPB}
    (hrf_lt_bs : rest_f.length < bs.length)
    (hb : LinksEntryBudgetU d bs physAvail slotsAvail epBaseP epBaseS curCh .lengthDelimited rest_f pa_ch sa_ch) :
    d.codec.varintPhys ≤ pa_ch ∧ d.codec.varintSlots ≤ sa_ch ∧ (mode = .linear ∨ ∃ len r0, decodeVarint rest_f = .ok (len, r0)) := by
  cases mode with
  | linear =>
    rcases hb with ⟨hp_in, hs_in, hpa, hsa⟩
    have := top_linear_slack (sLen := rest_f.length + 1) (by omega) hp_in hpa
    have := top_linear_slack (sLen := rest_f.length + 1) (by omega) hs_in hsa
    have := d.codec.errPhys_bounds; have := d.codec.errSlots_bounds; exact ⟨by omega, by omega, Or.inl rfl⟩
  | canon =>
    have ⟨hvp, hvs⟩ := d.codec.h_canon_varint rfl; rcases hb with ⟨_, _, _, hmc, _, _⟩
    obtain ⟨_, len, r0, _, _, _, hdv, _, _, _⟩ := msgCanon_entry_props (by rw [hmc]; rfl)
    exact ⟨by omega, by omega, Or.inr ⟨len, r0, hdv⟩⟩

theorem linksEntryBudgetU_lin_of_dv_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_f : List (BitVec 8)} {physAvail slotsAvail epBaseP epBaseS pa_ch sa_ch : Nat}
    {curCh : ChainPB} {e : DecodeErr} (hdv : decodeVarint rest_f = .error e)
    (hb : LinksEntryBudgetU d bs physAvail slotsAvail epBaseP epBaseS curCh .lengthDelimited rest_f pa_ch sa_ch) : mode = .linear := by
  cases mode with
  | linear => rfl
  | canon =>
    rcases hb with ⟨_, _, _, hmc, _, _⟩; obtain ⟨_, _, _, _, _, _, hdv', _, _, _⟩ := msgCanon_entry_props (by rw [hmc]; rfl)
    rw [hdv] at hdv'; cases hdv'

theorem linksEntryBudgetU_lin_of_underflow {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_f rest_ep0 : List (BitVec 8)} {len_ep : BitVec 64}
    {physAvail slotsAvail epBaseP epBaseS pa_ch sa_ch : Nat} {curCh : ChainPB}
    (hdv : decodeVarint rest_f = .ok (len_ep, rest_ep0)) (hgt : rest_ep0.length < len_ep.toNat)
    (hb : LinksEntryBudgetU d bs physAvail slotsAvail epBaseP epBaseS curCh .lengthDelimited rest_f pa_ch sa_ch) : mode = .linear := by
  cases mode with
  | linear => rfl
  | canon =>
    rcases hb with ⟨_, _, _, hmc, _, _⟩; obtain ⟨_, _, _, _, _, _, hdv', hle', _, _⟩ := msgCanon_entry_props (by rw [hmc]; rfl)
    rw [hdv] at hdv'; simp only [Except.ok.injEq, Prod.mk.injEq] at hdv'; rcases hdv' with ⟨rfl, rfl⟩; omega

theorem linksEntryBudgetU_to_epLoop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_f rest_ep0 : List (BitVec 8)} {len_ep : BitVec 64}
    {physAvail slotsAvail epBaseP epBaseS pa_ch sa_ch : Nat} {curCh : ChainPB}
    (hdv : decodeVarint rest_f = .ok (len_ep, rest_ep0))
    (hb : LinksEntryBudgetU d bs physAvail slotsAvail epBaseP epBaseS curCh .lengthDelimited rest_f pa_ch sa_ch) :
    EpLoopBudgetU d bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS curCh default rest_ep0 pa_ch sa_ch := by
  cases mode with
  | linear => rcases hb with ⟨hp_in, hs_in, hpa, hsa⟩; exact ⟨hp_in, hs_in, by simp [hpa], by simp [hsa]⟩
  | canon =>
    rcases hb with ⟨hlt4, sp, ss, hmc, hpa, hsa⟩
    obtain ⟨_, _, _, _, _, _, hdv', _, hmc', hml'⟩ := msgCanon_entry_props (by rw [hmc]; rfl)
    rw [hdv] at hdv'; simp only [Except.ok.injEq, Prod.mk.injEq] at hdv'; rcases hdv' with ⟨rfl, rfl⟩
    rw [hmc] at hmc'; simp only [Option.some.injEq, Prod.mk.injEq] at hmc'; rcases hmc' with ⟨_, rfl, rfl⟩
    exact ⟨hlt4, sp, ss, hml', hpa, hsa⟩

theorem epLoopBudgetU_exit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_f rest_ep0 cur_ep : List (BitVec 8)} {len_ep : BitVec 64}
    {physAvail slotsAvail epBaseP epBaseS pa_ep sa_ep : Nat} {curCh : ChainPB} {curEp : ChainEpochPB}
    (hrf_lt_bs : rest_f.length < bs.length) (hr0_lt : rest_ep0.length < rest_f.length)
    (hlen_le : len_ep.toNat ≤ rest_ep0.length) (heq_lim : cur_ep.length = rest_ep0.length - len_ep.toNat)
    (hb : EpLoopBudgetU d bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS curCh curEp cur_ep pa_ep sa_ep) :
    (mode = .linear →
      d.growEpochPhys ≤ pa_ep ∧ d.growEpochSlots ≤ sa_ep ∧
      physAvail - d.topStepPhys * (bs.length - (rest_ep0.drop len_ep.toNat).length) ≤ pa_ep - d.growEpochPhys ∧
      slotsAvail - d.topStepSlots * (bs.length - (rest_ep0.drop len_ep.toNat).length) ≤ sa_ep - d.growEpochSlots) ∧
    (mode = .canon →
      curCh.links.length < 4 ∧
      epBaseP + (if curCh.links.length = 0 then poolAllocPhys 448 else 0) ≤ pa_ep ∧
      epBaseS + (if curCh.links.length = 0 then poolAllocSlots6400 448 else 0) ≤ sa_ep) := by
  cases mode with
  | linear =>
    rcases hb with ⟨hp_in, hs_in, hpa_ep, hsa_ep⟩
    have hdrop : (rest_ep0.drop len_ep.toNat).length = cur_ep.length := by rw [List.length_drop]; omega
    have aux {C G E avail pa : Nat} (hin : (C + G) * bs.length + 6 * E ≤ avail)
        (hpa : avail - (C + G) * (bs.length - (rest_f.length + 1)) - C * (rest_ep0.length - cur_ep.length) ≤ pa) :
        G ≤ pa ∧ avail - (C + G) * (bs.length - cur_ep.length) ≤ pa - G := by
      have h0 := top_linear_slack (sLen := rest_f.length + 1) (by omega) hin (Nat.le_refl _)
      have hm1 : C * (rest_ep0.length - cur_ep.length) ≤ (C + G) * rest_f.length :=
        Nat.le_trans (Nat.mul_le_mul_left C (by omega)) (Nat.mul_le_mul_right _ (Nat.le_add_right C G))
      have hm2 : C * (rest_ep0.length - cur_ep.length) ≤ (C + G) * (rest_f.length - cur_ep.length) :=
        Nat.le_trans (Nat.mul_le_mul_left C (by omega)) (Nat.mul_le_mul_right _ (Nat.le_add_right C G))
      have hd : bs.length - cur_ep.length = (bs.length - (rest_f.length + 1)) + 1 + (rest_f.length - cur_ep.length) := by omega
      rw [Nat.mul_add, Nat.mul_one] at h0; rw [hd, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
    have ⟨h1, h2⟩ := aux hp_in hpa_ep; have ⟨h3, h4⟩ := aux hs_in hsa_ep
    exact ⟨fun _ => by rw [hdrop]; exact ⟨h1, h3, h2, h4⟩, fun h => nomatch h⟩
  | canon =>
    rcases hb with ⟨hlt4, _, _, hml, hpa, hsa⟩
    obtain ⟨rfl, rfl⟩ := mlc_exit heq_lim hml
    exact ⟨(fun h => nomatch h), fun _ => ⟨hlt4, by omega, by omega⟩⟩

theorem epLoopBudgetU_lin_of_eof {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_f rest_ep0 cur_ep : List (BitVec 8)} {len_ep : BitVec 64}
    {physAvail slotsAvail epBaseP epBaseS pa_ep sa_ep : Nat} {curCh : ChainPB} {curEp : ChainEpochPB}
    (hle_lim : cur_ep.length ≤ rest_ep0.length - len_ep.toNat) (hne_lim : cur_ep.length ≠ rest_ep0.length - len_ep.toNat)
    (hb : EpLoopBudgetU d bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS curCh curEp cur_ep pa_ep sa_ep) : mode = .linear := by
  cases mode with
  | linear => rfl
  | canon => rcases hb with ⟨_, _, _, hml, _, _⟩; exact False.elim (mlc_eof_false hle_lim hne_lim hml)

theorem epLoopBudgetU_has_varint {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_f rest_ep0 cur_ep : List (BitVec 8)} {len_ep : BitVec 64}
    {physAvail slotsAvail epBaseP epBaseS pa_ep sa_ep : Nat} {curCh : ChainPB} {curEp : ChainEpochPB}
    (hrf_lt_bs : rest_f.length < bs.length) (hr0_lt : rest_ep0.length < rest_f.length)
    (hcur_le : cur_ep.length ≤ rest_ep0.length) (hgt : rest_ep0.length - len_ep.toNat < cur_ep.length)
    (hb : EpLoopBudgetU d bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS curCh curEp cur_ep pa_ep sa_ep) :
    d.codec.varintPhys ≤ pa_ep ∧ d.codec.varintSlots ≤ sa_ep ∧ (mode = .linear ∨ ∃ kv r, decodeVarint cur_ep = .ok (kv, r)) := by
  cases mode with
  | linear =>
    rcases hb with ⟨hp_in, hs_in, hpa_ep, hsa_ep⟩
    have := ep_linear_slack_k (k := 2) (remLen := cur_ep.length) hrf_lt_bs hr0_lt hcur_le (by omega) hp_in hpa_ep
    have := ep_linear_slack_k (k := 2) (remLen := cur_ep.length) hrf_lt_bs hr0_lt hcur_le (by omega) hs_in hsa_ep
    have := d.codec.errPhys_bounds; have := d.codec.errSlots_bounds; exact ⟨by omega, by omega, Or.inl rfl⟩
  | canon =>
    have ⟨hvp, hvs⟩ := d.codec.h_canon_varint rfl; rcases hb with ⟨_, _, _, hml, _, _⟩
    exact ⟨by omega, by omega, Or.inr (mlc_has_varint hgt hml)⟩

theorem epLoopBudgetU_lin_of_dk_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_f rest_ep0 cur_ep : List (BitVec 8)} {len_ep : BitVec 64}
    {physAvail slotsAvail epBaseP epBaseS pa_ep sa_ep : Nat} {curCh : ChainPB} {curEp : ChainEpochPB}
    (hgt : rest_ep0.length - len_ep.toNat < cur_ep.length) (hdk_err : (decodeKey cur_ep).toOption = none)
    (hb : EpLoopBudgetU d bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS curCh curEp cur_ep pa_ep sa_ep) : mode = .linear := by
  cases mode with
  | linear => rfl
  | canon => rcases hb with ⟨_, _, _, hml, _, _⟩; exact False.elim (mlc_dk_err_false hgt hdk_err hml)

theorem epLoopBudgetU_step_peel {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx .canon heap block}
    {bs rest_f rest_ep0 cur_ep rest_e : List (BitVec 8)} {len_ep : BitVec 64}
    {physAvail slotsAvail epBaseP epBaseS pa_ep sa_ep : Nat}
    {curCh : ChainPB} {curEp : ChainEpochPB} {tag : BitVec 32} {wt_e : WireType}
    (hgt : rest_ep0.length - len_ep.toNat < cur_ep.length) (hdk : decodeKey cur_ep = .ok ((tag, wt_e), rest_e))
    (hb : EpLoopBudgetU d bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS curCh curEp cur_ep pa_ep sa_ep) :
    curCh.links.length < 4 ∧ ∃ cp cs nextEp rest_e' rp rs,
      chainEpochStepCanon () curEp tag wt_e rest_e = some ((), cp, cs) ∧
      ChainEpochPB.mergeField curEp tag wt_e rest_e 98 = .ok (nextEp, rest_e') ∧
      mergeLoopCanon ChainEpochPB.mergeField chainEpochStepCanon (rest_e'.length - (rest_ep0.length - len_ep.toNat))
        () nextEp rest_e' (rest_ep0.length - len_ep.toNat) 98 = some ((), rp, rs) ∧
      epBaseP + (if curCh.links.length = 0 then poolAllocPhys 448 else 0) + (cp + rp) ≤ pa_ep ∧
      epBaseS + (if curCh.links.length = 0 then poolAllocSlots6400 448 else 0) + (cs + rs) ≤ sa_ep := by
  rcases hb with ⟨hlt4, _, _, hml, hpa, hsa⟩
  obtain ⟨u, cp, cs, nextEp, rest_e', rp, rs, hsc, hmf, hnext, rfl, rfl⟩ :=
    mlc_step_peel protoPrefixStep_chainEpochPB_mergeField hgt hdk hml
  cases u; exact ⟨hlt4, cp, cs, nextEp, rest_e', rp, rs, hsc, hmf, hnext, hpa, hsa⟩

theorem epLoopBudgetU_lin_of_skip {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_f rest_ep0 cur_ep rest_e : List (BitVec 8)} {len_ep : BitVec 64}
    {physAvail slotsAvail epBaseP epBaseS pa_ep sa_ep : Nat}
    {curCh : ChainPB} {curEp : ChainEpochPB} {tag : BitVec 32} {wt_e : WireType}
    (hgt : rest_ep0.length - len_ep.toNat < cur_ep.length) (hdk : decodeKey cur_ep = .ok ((tag, wt_e), rest_e))
    (ht1 : tag ≠ 1#32) (ht2 : tag ≠ 2#32)
    (hb : EpLoopBudgetU d bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS curCh curEp cur_ep pa_ep sa_ep) : mode = .linear := by
  cases mode with
  | linear => rfl
  | canon =>
    obtain ⟨_, _, _, _, _, _, _, hsc, _, _, _, _⟩ := epLoopBudgetU_step_peel hgt hdk hb
    unfold chainEpochStepCanon at hsc; simp [beq_false_of_ne ht1, beq_false_of_ne ht2] at hsc

theorem epLoopBudgetU_lin_of_field_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_f rest_ep0 cur_ep rest_e : List (BitVec 8)} {len_ep : BitVec 64}
    {physAvail slotsAvail epBaseP epBaseS pa_ep sa_ep : Nat}
    {curCh : ChainPB} {curEp : ChainEpochPB} {tag : BitVec 32} {wt_e : WireType} {e : DecodeErr}
    (hgt : rest_ep0.length - len_ep.toNat < cur_ep.length) (hdk : decodeKey cur_ep = .ok ((tag, wt_e), rest_e))
    (herr : ChainEpochPB.mergeField curEp tag wt_e rest_e 98 = .error e)
    (hb : EpLoopBudgetU d bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS curCh curEp cur_ep pa_ep sa_ep) : mode = .linear := by
  cases mode with
  | linear => rfl
  | canon => obtain ⟨_, _, _, _, _, _, _, _, hmf, _, _, _⟩ := epLoopBudgetU_step_peel hgt hdk hb; rw [herr] at hmf; cases hmf

private theorem chainEpochStepCanon_ed {sendOpt recvOpt : Option EpochDirectionPB} {wt_e : WireType}
    {rest_e : List (BitVec 8)} {cp cs : Nat} (isSend : Bool)
    (hsc : chainEpochStepCanon () ⟨sendOpt, recvOpt⟩ (if isSend then 1#32 else 2#32) wt_e rest_e = some ((), cp, cs)) :
    (if isSend then sendOpt else recvOpt) = none ∧
    ∃ f', mergeMsgCanon EpochDirectionPB.mergeField epochDirStepCanon wt_e (true, true) default rest_e 98 = some (f', cp, cs) := by
  unfold chainEpochStepCanon at hsc
  have h1 : (if isSend then sendOpt else recvOpt).isNone = true ∧
      (match mergeMsgCanon EpochDirectionPB.mergeField epochDirStepCanon wt_e (true, true) default rest_e 98 with
       | some (_, p, s) => some ((), p, s) | none => none) = some ((), cp, cs) := by
    cases isSend
    · simp only [Bool.false_eq_true, ↓reduceIte, show (2#32 == 1#32) = false from rfl,
        beq_self_eq_true, Bool.false_and, Bool.true_and] at hsc ⊢
      cases recvOpt
      · exact ⟨rfl, hsc⟩
      · simp at hsc
    · simp only [↓reduceIte, beq_self_eq_true, Bool.true_and] at hsc ⊢
      cases sendOpt
      · exact ⟨rfl, hsc⟩
      · simp at hsc
  have hnone : (if isSend then sendOpt else recvOpt) = none := Option.isNone_iff_eq_none.mp h1.1
  rcases hmc : mergeMsgCanon EpochDirectionPB.mergeField epochDirStepCanon wt_e (true, true) default rest_e 98 with _ | ⟨f', sp, ss⟩
  · simp [hmc] at h1
  · simp only [hmc, Option.some.injEq, Prod.mk.injEq] at h1; rcases h1.2 with ⟨_, rfl, rfl⟩; exact ⟨hnone, f', rfl⟩

theorem epLoopBudgetU_ed_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_f rest_ep0 cur_ep rest_e : List (BitVec 8)} {len_ep : BitVec 64}
    {physAvail slotsAvail epBaseP epBaseS pa_ep sa_ep : Nat}
    {curCh : ChainPB} {sendOpt recvOpt : Option EpochDirectionPB} {ed0 : EpochDirectionPB}
    {wt_e : WireType} (isSend : Bool) (hed0 : ed0 = (if isSend then sendOpt else recvOpt).getD default)
    (hrf_lt_bs : rest_f.length < bs.length) (hr0_lt : rest_ep0.length < rest_f.length)
    (hcur_le : cur_ep.length ≤ rest_ep0.length) (hgt : rest_ep0.length - len_ep.toNat < cur_ep.length)
    (hlt_dv : rest_e.length < cur_ep.length)
    (hdk : decodeKey cur_ep = .ok (((if isSend then 1#32 else 2#32), wt_e), rest_e))
    (hb : EpLoopBudgetU d bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS curCh ⟨sendOpt, recvOpt⟩ cur_ep pa_ep sa_ep) :
    msgPhysNeedU mode EpochDirectionPB.mergeField epochDirStepCanon d.codec.stepPhys d.codec.errPhys 1 wt_e (mode == .canon, mode == .canon) ed0 rest_e 98 ≤ pa_ep ∧
    msgSlotsNeedU mode EpochDirectionPB.mergeField epochDirStepCanon d.codec.stepSlots d.codec.errSlots 1 wt_e (mode == .canon, mode == .canon) ed0 rest_e 98 ≤ sa_ep ∧
    (mode = .canon → (if isSend then sendOpt else recvOpt) = none ∧
      (mergeMsgCanon EpochDirectionPB.mergeField epochDirStepCanon wt_e (true, true) ed0 rest_e 98).isSome = true) := by
  cases mode with
  | linear =>
    rcases hb with ⟨hp_in, hs_in, hpa_ep, hsa_ep⟩
    have := ep_linear_slack_k (k := 3) (remLen := rest_e.length) hrf_lt_bs hr0_lt hcur_le (by omega) hp_in hpa_ep
    have := ep_linear_slack_k (k := 3) (remLen := rest_e.length) hrf_lt_bs hr0_lt hcur_le (by omega) hs_in hsa_ep
    have := mergePhysNeed_le_linear EpochDirectionPB.mergeField d.codec.stepPhys d.codec.errPhys 1 wt_e ed0 rest_e 98
    have := mergePhysNeed_le_linear EpochDirectionPB.mergeField d.codec.stepSlots d.codec.errSlots 1 wt_e ed0 rest_e 98
    dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed]; exact ⟨by omega, by omega, fun h => nomatch h⟩
  | canon =>
    obtain ⟨_, cp, cs, _, _, _, _, hsc, _, _, hpa, hsa⟩ := epLoopBudgetU_step_peel hgt hdk hb
    obtain ⟨hnone, f', hmc⟩ := chainEpochStepCanon_ed isSend hsc
    have hed_def : ed0 = default := by rw [hed0, hnone]; rfl
    subst hed_def
    dsimp only [msgPhysNeedU, msgSlotsNeedU]; rw [show (BudgetMode.canon == BudgetMode.canon) = true from rfl, hmc]; dsimp only
    exact ⟨by omega, by omega, fun _ => ⟨hnone, rfl⟩⟩

theorem epLoopBudgetU_ed_advance {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs rest_f rest_ep0 cur_ep rest_e rest_e' : List (BitVec 8)} {len_ep : BitVec 64}
    {physAvail slotsAvail epBaseP epBaseS pa_ep sa_ep pa' sa' : Nat}
    {curCh : ChainPB} {sendOpt recvOpt : Option EpochDirectionPB} {ed0 ed' : EpochDirectionPB}
    {wt_e : WireType} (isSend : Bool) (hed0 : ed0 = (if isSend then sendOpt else recvOpt).getD default)
    (hcur_le : cur_ep.length ≤ rest_ep0.length) (hgt : rest_ep0.length - len_ep.toNat < cur_ep.length)
    (hlt_dv : rest_e.length < cur_ep.length) (hle' : rest_e'.length ≤ rest_e.length)
    (hdk : decodeKey cur_ep = .ok (((if isSend then 1#32 else 2#32), wt_e), rest_e))
    (hm_ed : mergeMessage EpochDirectionPB.mergeField wt_e ed0 rest_e 98 = .ok (ed', rest_e'))
    (hpa_sub : pa_ep - msgPhysNeedU mode EpochDirectionPB.mergeField epochDirStepCanon d.codec.stepPhys d.codec.errPhys 1 wt_e (mode == .canon, mode == .canon) ed0 rest_e 98 ≤ pa')
    (hsa_sub : sa_ep - msgSlotsNeedU mode EpochDirectionPB.mergeField epochDirStepCanon d.codec.stepSlots d.codec.errSlots 1 wt_e (mode == .canon, mode == .canon) ed0 rest_e 98 ≤ sa')
    (hb : EpLoopBudgetU d bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS curCh ⟨sendOpt, recvOpt⟩ cur_ep pa_ep sa_ep) :
    EpLoopBudgetU d bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS
      curCh (if isSend then ⟨some ed', recvOpt⟩ else ⟨sendOpt, some ed'⟩) rest_e' pa' sa' := by
  cases mode with
  | linear =>
    rcases hb with ⟨hp_in, hs_in, hpa_ep, hsa_ep⟩
    dsimp only [msgPhysNeedU, msgSlotsNeedU, mergePhysNeed, mergeSlotsNeed] at hpa_sub hsa_sub
    rw [hm_ed] at hpa_sub hsa_sub; dsimp only at hpa_sub hsa_sub
    have hm1 := Nat.mul_le_mul_left d.codec.stepPhys (show (rest_ep0.length - cur_ep.length) + (rest_e.length - rest_e'.length) ≤ rest_ep0.length - rest_e'.length by omega)
    have hm2 := Nat.mul_le_mul_left d.codec.stepSlots (show (rest_ep0.length - cur_ep.length) + (rest_e.length - rest_e'.length) ≤ rest_ep0.length - rest_e'.length by omega)
    rw [Nat.mul_add] at hm1 hm2; exact ⟨hp_in, hs_in, by omega, by omega⟩
  | canon =>
    obtain ⟨hlt4, cp, cs, _, _, rp, rs, hsc, hmf1, hnext, hpa, hsa⟩ := epLoopBudgetU_step_peel hgt hdk hb
    obtain ⟨hnone, f', hmc⟩ := chainEpochStepCanon_ed isSend hsc
    have hmf : ChainEpochPB.mergeField ⟨sendOpt, recvOpt⟩ (if isSend then 1#32 else 2#32) wt_e rest_e 98 =
        .ok (if isSend then ⟨some ed', recvOpt⟩ else ⟨sendOpt, some ed'⟩, rest_e') := by
      cases isSend <;> (
        have hm' := hm_ed; rw [hed0] at hm'
        simp only [↓reduceIte, Bool.false_eq_true] at hm'
        simp only [ChainEpochPB.mergeField, ↓reduceIte, Bool.false_eq_true,
          show (2#32 == 1#32) = false from rfl, beq_self_eq_true, mergeOptMessage, hm', Bind.bind, Except.bind])
    rw [hmf] at hmf1; simp only [Except.ok.injEq, Prod.mk.injEq] at hmf1; rcases hmf1 with ⟨rfl, rfl⟩
    have hed_def : ed0 = default := by rw [hed0, hnone]; rfl
    subst hed_def
    dsimp only [msgPhysNeedU, msgSlotsNeedU] at hpa_sub hsa_sub
    rw [show (BudgetMode.canon == BudgetMode.canon) = true from rfl, hmc] at hpa_sub hsa_sub; dsimp only at hpa_sub hsa_sub
    exact ⟨hlt4, rp, rs, hnext, by omega, by omega⟩

end LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase
