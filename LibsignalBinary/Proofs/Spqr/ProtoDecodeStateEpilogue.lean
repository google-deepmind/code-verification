/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.ABI.V2
public import ProofLib.VDec.V2
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs -- proof-setup: allow-public-import
public import GeneratedLean.VDec.SpqrDecodeStateDecomp -- proof-setup: allow-public-import
import ProofLib.IPM
import LibsignalBinary.Proofs.Wire.Prost
import LibsignalBinary.Proofs.Spqr.ProtoMergeBase
import LibsignalBinary.Proofs.Spqr.ProtoMergeStep
import LibsignalBinary.Proofs.Spqr.ProtoMergeReloc
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `spqr::decode_state` V2 Return, Ok, & Error-Funnel Blocks (`ProtoDecodeStateEpilogue`)

ProofLib V2 (`wpBlock` + `IPM` + `ABI.V2`) proofs for all return, empty-slice, ok-copy, and
error-funnel blocks (`B129..B136`, `B146`, `B167..B168`, `B177..B184`) of `spqr::decode_state`,
plus O(1) `CallCfg.checkCall` and symbol-address lemmas for `spqrDecodeStateMachCFG`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoDecodeStateEpilogue

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_assoc sepConj_emp emp_sepConj
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add length_leBytes64
)
open AtomSep.Pure (leBytes64_word64OfBytesLE)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (CallSig CallSpec FnSpecAt)
open VDec.IR (AllocaId Val allocasUninit AllocaBaseBoundsOk)
open VDec.V2 (CallCfg wpBlock abiValsOfVals)
open CryptoVerification.LibsignalSpqrV1 (PqRatchetState)
open CryptoVerification.LibsignalSpqrV1.Proto (RECURSION_LIMIT spqrDecodeState)
open CryptoVerification.SpqrV1.Prost.MessageMerge (mergeLoopBin)
open LibsignalBinary.Proofs.Wire.Prost (
  ProstStackEntry ProstDecodeErrorInnerOwn ProstStackBufOwn prostStackBytes_length
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn OptVersionNegotiationPBOwn VersionNegotiationPBOwn
  OptChainPBOwn OptChainParamsPBOwn
  extRustDeallocSym extProstDecodeErrorFromSym extProstDecodeErrorPushSym
)
open LibsignalBinary.Proofs.Spqr.RawVec (growOneChainEpochSym)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word nicheMinus3Word PqRatchetStatePBOwn PqRatchetStateResultOwn
  OptPqRatchetInnerPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (
  decodeVarintAtom skipFieldAtom bytesMergeAtom mergeChainParamsAtom mergeV1StateAtom
  mergeEpochDirectionAtom dropOptInnerStateAtom dropPqRatchetStateAtom
  ProstSubCursorOwn prostErrStepPhys prostErrStepSlots
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeReloc (
  relocatable_optChainParamsPBOwn relocatable_optChainPBOwn relocatable_optPqRatchetInner
  relocatable_pqRatchetStatePBOwn
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (
  BudgetMode err_from_uninit_u_ok err_push_wrap_u_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (
  SpqrDecodeStateDepsU TopLoopBudgetU topLoopBudgetU_exit_ok
  pqMaxVecLen pqChainLinksLen spqrDecodeState_ok_of_loopBin
  nonOwningKind_word_checks
  pqRatchetStatePBOwn_default_of_niche_pts pqRatchetStateResultOwn_err_stateDecode_of_pts
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs (
  checkCall_ofFn_c fnSpecAt_atom_add_zero
  freeBlockNoRefundV2Spec fnSpecAt_freeBlockNoRefund
  prostErrFromUninitV2Spec fnSpecAt_errFromUninit
  prostErrPushWrapV2Spec fnSpecAt_errPushWrap
  memcpyUninitV2Spec fnSpecAt_memcpyUninit
  dropGlueV2Spec fnSpecAt_dropGlue
  spqrDecodeStateV2Spec ptsToUninit_split_len ptsTo_u64_to_uninit add_bnd_v2
)
open LibsignalBinary.Generated.Spqr (cst8_off0AtomId)
open GeneratedLean.VDec.SpqrDecodeStateDecomp (
  spqrDecodeStateIR spqrDecodeStateMachCFG spqrDecodeStateHints
  spqrDecodeState_ir_122 spqrDecodeState_ir_123 spqrDecodeState_ir_124
  spqrDecodeState_ir_129 spqrDecodeState_ir_130 spqrDecodeState_ir_131 spqrDecodeState_ir_132
  spqrDecodeState_ir_133 spqrDecodeState_ir_134 spqrDecodeState_ir_136 spqrDecodeState_ir_146
  spqrDecodeState_ir_167 spqrDecodeState_ir_168 spqrDecodeState_ir_177 spqrDecodeState_ir_178
  spqrDecodeState_ir_179 spqrDecodeState_ir_182 spqrDecodeState_ir_183 spqrDecodeState_ir_184
)

/-! ## 1. `CallCfg`, Postcondition, & O(1) `checkCall` / `symAddr` Lemmas -/

@[expose] def dsCfg (pl : LinkPlacement) (mcs : Nat) : CallCfg :=
  CallCfg.ofFn pl spqrDecodeStateMachCFG spqrDecodeStateHints mcs .sysv

@[expose] def dsPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed : Nat)
    (allocaBase : AllocaId → BitVec 64) : List Val → SepProp :=
  fun _ =>
    (∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      PqRatchetStateResultOwn block sretPtr .full (spqrDecodeState bs) ∗
      SpqrByteVecOwn block vecHdrPtr dq bs ∗
      heap physAfter slotsAfter) ∗
    allocasUninit allocaBase spqrDecodeStateIR.allocas 0

theorem dsPost_eq_fnV2Ok {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {vecHdrPtr sretPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {physAvail slotsAvail physNeed slotsNeed stackNeed : Nat}
    {allocaBase : AllocaId → BitVec 64} {args : List Val} :
    (fun retVals =>
      (spqrDecodeStateV2Spec heap block vecHdrPtr sretPtr dq bs
        physAvail slotsAvail physNeed slotsNeed stackNeed).post
        (abiValsOfVals args) (abiValsOfVals retVals) ∗
      allocasUninit allocaBase spqrDecodeStateIR.allocas 0) =
    dsPost heap block vecHdrPtr sretPtr dq bs physAvail slotsAvail physNeed slotsNeed allocaBase :=
  rfl

theorem ds_alloca_bounds {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab) :
    (ab 0).toNat + 1296 ≤ 2 ^ 64 ∧ ab 0 ≠ 0#64 ∧
    (ab 1).toNat + 8 ≤ 2 ^ 64 ∧ ab 1 ≠ 0#64 := by
  have h0 := hab 0 1296 (by decide)
  have h1 := hab 1 8 (by decide)
  have hu : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
  exact ⟨Nat.le_trans h0.2 hu, h0.1, Nat.le_trans h1.2 hu, h1.1⟩

-- O(1) `checkCall` lemmas for all 13 callees of `spqrDecodeStateMachCFG`.
local macro "def_ds_chk" name:ident idx:num nArg:num nRet:num : command =>
  `(theorem $name (pl : LinkPlacement) (mcs stk : Nat) (h : stk ≤ mcs) :
        (dsCfg pl mcs).checkCall (some $idx) $nArg $nRet (CallSig.c $nArg $nRet stk .sysv) false 0 0 = true :=
      checkCall_ofFn_c pl spqrDecodeStateMachCFG spqrDecodeStateHints mcs $idx $nArg $nRet stk
        (by decide) (by decide) (by decide) (by decide) (by decide) h)

def_ds_chk ds_chk_dealloc 0 3 0
def_ds_chk ds_chk_errPush 1 5 0
def_ds_chk ds_chk_growEpoch 2 1 0
def_ds_chk ds_chk_errFrom 3 1 1
theorem ds_chk_memcpy (pl : LinkPlacement) (mcs : Nat) :
    (dsCfg pl mcs).checkCall (some 4) 3 1 (CallSig.c 3 1 0 .sysv) false 0 0 = true :=
  checkCall_ofFn_c pl spqrDecodeStateMachCFG spqrDecodeStateHints mcs 4 3 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (Nat.zero_le _)
def_ds_chk ds_chk_dropInner 5 1 0
def_ds_chk ds_chk_dropPq 6 1 0
def_ds_chk ds_chk_skipField 7 4 1
def_ds_chk ds_chk_bytesMerge 8 3 1
def_ds_chk ds_chk_decodeVarint 9 1 2
def_ds_chk ds_chk_mergeCp 10 3 1
def_ds_chk ds_chk_mergeV1 11 3 1
def_ds_chk ds_chk_mergeEd 12 3 1

-- O(1) `symAddr` lookups so `wp_call` / `loadD` never unfolds `AtomId` or `symSigs`.
theorem ds_symAddr_0 (pl : LinkPlacement) (mcs : Nat) : (dsCfg pl mcs).symAddr 0 = pl.symAddr extRustDeallocSym := rfl
theorem ds_symAddr_1 (pl : LinkPlacement) (mcs : Nat) : (dsCfg pl mcs).symAddr 1 = pl.symAddr extProstDecodeErrorPushSym := rfl
theorem ds_symAddr_2 (pl : LinkPlacement) (mcs : Nat) : (dsCfg pl mcs).symAddr 2 = pl.symAddr growOneChainEpochSym := rfl
theorem ds_symAddr_3 (pl : LinkPlacement) (mcs : Nat) : (dsCfg pl mcs).symAddr 3 = pl.symAddr extProstDecodeErrorFromSym := rfl
theorem ds_symAddr_4 (pl : LinkPlacement) (mcs : Nat) : (dsCfg pl mcs).symAddr 4 = pl.symAddr "memcpy" := rfl
theorem ds_symAddr_5 (pl : LinkPlacement) (mcs : Nat) : (dsCfg pl mcs).symAddr 5 = pl.atomAddr dropOptInnerStateAtom.id + 0#64 := rfl
theorem ds_symAddr_6 (pl : LinkPlacement) (mcs : Nat) : (dsCfg pl mcs).symAddr 6 = pl.atomAddr dropPqRatchetStateAtom.id + 0#64 := rfl
theorem ds_symAddr_7 (pl : LinkPlacement) (mcs : Nat) : (dsCfg pl mcs).symAddr 7 = pl.atomAddr skipFieldAtom.id + 0#64 := rfl
theorem ds_symAddr_8 (pl : LinkPlacement) (mcs : Nat) : (dsCfg pl mcs).symAddr 8 = pl.atomAddr bytesMergeAtom.id + 0#64 := rfl
theorem ds_symAddr_9 (pl : LinkPlacement) (mcs : Nat) : (dsCfg pl mcs).symAddr 9 = pl.atomAddr decodeVarintAtom.id + 0#64 := rfl
theorem ds_symAddr_10 (pl : LinkPlacement) (mcs : Nat) : (dsCfg pl mcs).symAddr 10 = pl.atomAddr mergeChainParamsAtom.id + 0#64 := rfl
theorem ds_symAddr_11 (pl : LinkPlacement) (mcs : Nat) : (dsCfg pl mcs).symAddr 11 = pl.atomAddr mergeV1StateAtom.id + 0#64 := rfl
theorem ds_symAddr_12 (pl : LinkPlacement) (mcs : Nat) : (dsCfg pl mcs).symAddr 12 = pl.atomAddr mergeEpochDirectionAtom.id + 0#64 := rfl
theorem ds_symAddr_13 (pl : LinkPlacement) (mcs : Nat) : (dsCfg pl mcs).symAddr 13 = pl.atomAddr cst8_off0AtomId + 0#64 := rfl

/-! ## 2. Pure `PqRatchetStatePBOwn` Head16/Tail336 Unpack Helper -/

private theorem pts_join_off (p : BitVec 64) (o1 o2 : Nat) (b1 b2 : List (BitVec 8))
    (ho : o1 + b1.length = o2) (h64 : b1.length + b2.length ≤ 2 ^ 64) :
    (ptsTo (p + BitVec.ofNat 64 o1) .full b1 ∗ ptsTo (p + BitVec.ofNat 64 o2) .full b2) =
      ptsTo (p + BitVec.ofNat 64 o1) .full (b1 ++ b2) := by
  have h := (ptsTo_append (addr := p + BitVec.ofNat 64 o1) (dq := .full) (bs1 := b1) (bs2 := b2) h64).symm
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ho] at h; exact h

theorem pqRatchetStatePBOwn_unpack_head16_tail336 (block : BitVec 64 → Nat → SepProp)
    (pqPtr : BitVec 64) (st : PqRatchetState) :
    PqRatchetStatePBOwn block pqPtr .full st ⊢
      ∃ₛ w0 w1 : BitVec 64, ∃ₛ tail336 : List (BitVec 8), ∃ₛ H : SepProp,
        ⌜w0 + 2#64 ≠ 0#64 ∧ tail336.length = 0x150 ∧
          (∀ dst : BitVec 64, dst.toNat + 0x160 ≤ 2 ^ 64 →
            (ptsTo dst .full (leBytes64 w0) ∗ ptsTo (dst + 8#64) .full (leBytes64 w1) ∗
             ptsTo (dst + 0x10#64) .full tail336 ∗ H) ⊢
              PqRatchetStatePBOwn block dst .full st)⌝ ∗
        ptsTo pqPtr .full (leBytes64 w0) ∗ ptsTo (pqPtr + 8#64) .full (leBytes64 w1) ∗
        ptsTo (pqPtr + 0x10#64) .full tail336 ∗ H := by
  unfold PqRatchetStatePBOwn; apply pure_sepConj_elim_left; intro hb_pq
  have hch_rel := relocatable_optChainPBOwn block st.chain (pqPtr + 0x30#64) (add_bnd_v2 (by omega))
  have hin_rel := relocatable_optPqRatchetInner block st.inner (pqPtr + 0x80#64) (add_bnd_v2 (by omega))
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono hch_rel hin_rel)) ?_
  have htail_any (p : BitVec 64) (b32 bsCh bsIn : List (BitVec 8))
      (h32 : b32.length = 32) (hCh : bsCh.length = 0x50) (hIn : bsIn.length = 0xe0) :
      (ptsTo (p + 0x10#64) .full b32 ∗ ptsTo (p + 0x30#64) .full bsCh ∗ ptsTo (p + 0x80#64) .full bsIn) =
      ptsTo (p + 0x10#64) .full (b32 ++ bsCh ++ bsIn) := by
    rw [← sepConj_assoc, pts_join_off p 0x10 0x30 b32 bsCh (by omega) (by omega),
        pts_join_off p 0x10 0x80 (b32 ++ bsCh) bsIn (by simp [h32, hCh]) (by simp [h32, hCh, hIn])]
  rcases hvn_eq : st.versionNegotiation with _ | vn
  · dsimp only [OptVersionNegotiationPBOwn]
    iStart as [⟨%t1, %ht1p, hvn0, hvn1⟩ [⟨%bsCh, %Hch, %hchp, hch_p, hch_h⟩ ⟨%bsIn, %Hin, %hinp, hin_p, hin_h⟩]]
    rcases ht1p with ⟨_, ht1⟩
    rcases hchp with ⟨hbsCh, hCh_rb⟩
    rcases hinp with ⟨hbsIn, hIn_rb⟩
    let w1 := word64OfBytesLE t1 0
    have hsplit_any (p : BitVec 64) : ptsTo (p + 8#64) .full t1 =
        (ptsTo (p + 8#64) .full (leBytes64 w1) ∗ ptsTo (p + 0x10#64) .full (t1.drop 8)) := by
      have hw1 := leBytes64_word64OfBytesLE (xs := t1) (off := 0) (by omega)
      simp only [List.drop_zero] at hw1
      rw [pts_join_off p 8 0x10 (leBytes64 w1) (t1.drop 8) (by simp) (by simp; omega), hw1, List.take_append_drop]
    iExists vecNoneNicheWord; iExists w1; iExists (t1.drop 8 ++ bsCh ++ bsIn); iExists (Hch ∗ Hin)
    iSplit
    · refine ⟨by unfold vecNoneNicheWord; decide, by simp [ht1, hbsCh, hbsIn], fun dst hdst => ?_⟩
      rw [← htail_any dst (t1.drop 8) bsCh bsIn (by simp [ht1]) hbsCh hbsIn]
      iStart as [hd0 hd1 [hd10 hd30 hd80] [hhch hhin]]
      have hvn_none : (ptsTo dst .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (dst + 8#64) .full t1) ⊢
          OptVersionNegotiationPBOwn block dst .full none := by
        dsimp only [OptVersionNegotiationPBOwn]
        iStart as [ha hb]; iExists t1; iSplit
        · exact ⟨by omega, ht1⟩
        · iFrame!
      iSplit
      · exact hdst
      · iSplitL [hd0 hd1 hd10]
        · iApply (hvn_none); rw [hsplit_any dst]; iFrame!
        · iSplitL [hd30 hhch]
          · iApply (hCh_rb (dst + 0x30#64) (add_bnd_v2 (by omega))); iFrame!
          · iApply (hIn_rb (dst + 0x80#64) (add_bnd_v2 (by omega))); iFrame!
    · iDestruct (Entails.of_eq (hsplit_any pqPtr)) with [hvn1] as [hw1 hdrop]
      rw [← htail_any pqPtr (t1.drop 8) bsCh bsIn (by simp [ht1]) hbsCh hbsIn]
      iFrame!
  · dsimp only [OptVersionNegotiationPBOwn, VersionNegotiationPBOwn]
    iStart as [⟨%pad, %hpadp, hvec, hcp, hdir, hmin, hpadpt⟩
      [⟨%bsCh, %Hch, %hchp, hch_p, hch_h⟩ ⟨%bsIn, %Hin, %hinp, hin_p, hin_h⟩]]
    rcases hpadp with ⟨_, hpad⟩
    rcases hchp with ⟨hbsCh, hCh_rb⟩
    rcases hinp with ⟨hbsIn, hIn_rb⟩
    iDestruct (relocatable_optChainParamsPBOwn vn.chainParams (pqPtr + 0x18#64) (add_bnd_v2 (by omega)))
      with [hcp] as ⟨%bsCp, %Hcp, %hcpp, hcp_p, hcp_h⟩
    rcases hcpp with ⟨hbsCp, hCp_rb⟩
    dsimp only [SpqrByteVecOwn]
    iDestruct hvec as ⟨%cap, %bufPtr, %hvecp, hv0, hv1, hv2, hbuf⟩
    rcases hvecp with ⟨_, hlen_cap, hcap_lt, hbuf_ne, hbuf_b⟩
    let wLen := leBytes64 (BitVec.ofNat 64 vn.authKey.length)
    let tail32 := wLen ++ bsCp ++ leBytes32 vn.direction ++ leBytes32 vn.minVersion ++ pad
    have htail32_len : tail32.length = 32 := by simp [tail32, wLen, hbsCp, hpad]
    have hcap_ne : BitVec.ofNat 64 cap + 2#64 ≠ 0#64 := fun heq => by
      have h := congrArg BitVec.toNat heq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (2#64 : BitVec 64).toNat = 2 from rfl,
          show (0#64 : BitVec 64).toNat = 0 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega
    have hjoin_any (p : BitVec 64) :
        (ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗ ptsTo (p + 0x18#64) .full bsCp ∗
         ptsToU32 (p + 0x24#64) .full vn.direction ∗ ptsToU32 (p + 0x28#64) .full vn.minVersion ∗
         ptsTo (p + 0x2c#64) .full pad ∗ ptsTo (p + 0x30#64) .full bsCh ∗ ptsTo (p + 0x80#64) .full bsIn) =
        ptsTo (p + 0x10#64) .full (tail32 ++ bsCh ++ bsIn) := by
      change (ptsTo (p + 0x10#64) .full wLen ∗ ptsTo (p + 0x18#64) .full bsCp ∗
        ptsTo (p + 0x24#64) .full (leBytes32 vn.direction) ∗ ptsTo (p + 0x28#64) .full (leBytes32 vn.minVersion) ∗
        ptsTo (p + 0x2c#64) .full pad ∗ ptsTo (p + 0x30#64) .full bsCh ∗ ptsTo (p + 0x80#64) .full bsIn) = _
      rw [← htail_any p tail32 bsCh bsIn htail32_len hbsCh hbsIn]
      simp only [← sepConj_assoc]
      rw [pts_join_off p 0x10 0x18 wLen bsCp (by simp [wLen]) (by simp [wLen, hbsCp]),
          pts_join_off p 0x10 0x24 (wLen ++ bsCp) _ (by simp [wLen, hbsCp]) (by simp [wLen, hbsCp]),
          pts_join_off p 0x10 0x28 _ _ (by simp [wLen, hbsCp]) (by simp [wLen, hbsCp]),
          pts_join_off p 0x10 0x2c _ pad (by simp [wLen, hbsCp]) (by simp [wLen, hbsCp, hpad])]
    let Hbuf : SepProp :=
      if cap = 0 then emp else ptsTo bufPtr .full vn.authKey ∗
        (if (.full : Dfrac) = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗ block bufPtr cap
         else emp)
    iExists (BitVec.ofNat 64 cap); iExists bufPtr; iExists (tail32 ++ bsCh ++ bsIn)
    iExists (Hbuf ∗ Hcp ∗ Hch ∗ Hin)
    iSplit
    · refine ⟨hcap_ne, by simp [htail32_len, hbsCh, hbsIn], fun dst hdst => ?_⟩
      rw [← hjoin_any dst]
      iStart as [hd0 hd1 [hd10 hd18 hd24 hd28 hd2c hd30 hd80] [hhbuf hhcp hhch hhin]]
      iSplit
      · exact hdst
      · iSplitL [hd0 hd1 hd10 hd18 hd24 hd28 hd2c hhbuf hhcp]
        · iExists pad; iSplit
          · exact ⟨by omega, hpad⟩
          · iSplitL [hd0 hd1 hd10 hhbuf]
            · iExists cap; iExists bufPtr
              iSplit
              · exact ⟨by omega, hlen_cap, hcap_lt, hbuf_ne, hbuf_b⟩
              · iFrame!
            · iSplitL [hd18 hhcp]
              · iApply (hCp_rb (dst + 0x18#64) (add_bnd_v2 (by omega))); iFrame!
              · iFrame!
        · iSplitL [hd30 hhch]
          · iApply (hCh_rb (dst + 0x30#64) (add_bnd_v2 (by omega))); iFrame!
          · iApply (hIn_rb (dst + 0x80#64) (add_bnd_v2 (by omega))); iFrame!
    · rw [← hjoin_any pqPtr]
      iFrame!

/-! ## 3. V2 Epilogue & Error-Funnel Block Lemmas (`B184`, `B129`, `B135..B136`, `B179..B183`, `B130..B134`, `B146`, `B167..B168`, `B177..B178`) -/

abbrev EpWp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64)
    {tailPost : List Val → SepProp} (bid : Nat) (args : List Val) : SepProp :=
  wpBlock onExit (dsCfg pl deps.calleeStackU) spqrDecodeStateIR ab
    (dsPost heap block vecHdrPtr sretPtr dq bs physAvail slotsAvail
      (deps.physNeedU bs) (deps.slotsNeedU bs) ab) bid args tailPost

private theorem ep_uninit_split8 (p : BitVec 64) :
    ptsToUninit (p + 0x2c0#64) 0x250 = (ptsToUninit (p + 0x2c0#64) 8 ∗ ptsToUninit (p + 0x2c8#64) 0x248) := by
  have h := ptsToUninit_split_len (p + 0x2c0#64) 8 0x248 (by decide)
  rwa [show (p + 0x2c0#64) + BitVec.ofNat 64 8 = p + 0x2c8#64 by bv_omega] at h

private theorem ep_uninit_split16 (p w : BitVec 64) :
    ptsToUninit (p + 0x2c0#64) 0x250 =
      (ptsToUninit (p + 0x2c0#64) 8 ∗ ptsToUninit (p + 0x2c8#64) 8 ∗
       ptsToUninit (p + BitVec.ofNat 64 (0x2c8 + (leBytes64 w).length)) (40 - (leBytes64 w).length) ∗
       ptsToUninit (p + 0x2f0#64) 0x220) := by
  rw [length_leBytes64, show (40 - 8 : Nat) = 32 from rfl, show (0x250 : Nat) = 8 + (8 + (32 + 0x220)) from rfl]
  repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
  simp only [BitVec.add_assoc]; rfl

section EpilogueBlocks

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
  (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
  (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64)
  {tailPost : List Val → SepProp}

omit [SepPersistent ctx] in
/-- `B184`: function return (`ret []`). -/
theorem wp_ds_184 (pa' sa' : Nat)
    (hpa' : physAvail - deps.physNeedU bs ≤ pa') (hsa' : slotsAvail - deps.slotsNeedU bs ≤ sa') :
    (PqRatchetStateResultOwn block sretPtr .full (spqrDecodeState bs) ∗
     SpqrByteVecOwn block vecHdrPtr dq bs ∗
     heap pa' sa' ∗
     ptsToUninit (ab 0) 1296 ∗ ptsToUninit (ab 1) 8) ⊢
    EpWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost) 184 [] := by
  iStart as [hres hvec hh ha0 ha1]
  wp_block
  dsimp only [spqrDecodeState_ir_184]
  wp_ret
  dsimp only [dsPost, allocasUninit, spqrDecodeStateIR]
  iSplitL [hres hvec hh]
  · iExists pa'; iExists sa'; iSplit
    · exact ⟨hpa', hsa'⟩
    · iFrame!
  · iFrame!

omit [SepPersistent ctx] in
/-- `B129`: empty-slice fast path (`bs = []`) writing default `PqRatchetState` directly to `sretPtr`. -/
theorem wp_ds_129 (hbs_nil : bs = []) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64) :
    (ptsToUninit sretPtr 0x160 ∗
     SpqrByteVecOwn block vecHdrPtr dq bs ∗
     heap physAvail slotsAvail ∗
     ptsToUninit (ab 0) 1296 ∗ ptsToUninit (ab 1) 8) ⊢
    EpWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost) 129 [.i64 sretPtr] := by
  have hs1 : ptsToUninit sretPtr 0x160 =
      (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 40 ∗
       ptsToUninit (sretPtr + 0x30#64) 8 ∗ ptsToUninit (sretPtr + 0x38#64) 72 ∗
       ptsToUninit (sretPtr + 0x80#64) 8 ∗ ptsToUninit (sretPtr + 0x88#64) 216) := by
    rw [show (0x160 : Nat) = 8 + (40 + (8 + (72 + (8 + 216)))) from rfl]
    repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
    simp only [BitVec.add_assoc]; rfl
  rw [hs1]
  iStart as [[hu0 hu8 hu30 hu38 hu80 hu88] hvec hh ha0 ha1]
  wp_steps
  dsimp only [spqrDecodeState_ir_129]
  wp_jump
  iMaterialize hu8 as ⟨%t1, %ht1, hp1⟩
  iMaterialize hu38 as ⟨%t2, %ht2, hp2⟩
  iMaterialize hu88 as ⟨%t3, %ht3, hp3⟩
  have hdec : spqrDecodeState bs = .ok { versionNegotiation := none, chain := none, inner := none } := by
    subst hbs_nil; rfl
  iApply (wp_ds_184 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab physAvail slotsAvail
    (Nat.sub_le _ _) (Nat.sub_le _ _))
  rw [hdec]
  iFrame!
  dsimp only [PqRatchetStateResultOwn]
  iApply (pqRatchetStatePBOwn_default_of_niche_pts block sretPtr hsret_b ht1 ht2 ht3)
  iFrame!

/-- `B135..B136`: `.ok st` return epilogue (`memcpy` 336B to `ab 0`, niche check, `memcpy` to `sretPtr + 0x10`, `storePair64`). -/
theorem wp_ds_135 (st : PqRatchetState) (pa' sa' : Nat)
    (hdec : spqrDecodeState bs = .ok st)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hpa' : physAvail - deps.physNeedU bs ≤ pa') (hsa' : slotsAvail - deps.slotsNeedU bs ≤ sa') :
    (ctx ∗
     PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full st ∗
     ptsToUninit (ab 0) 0x160 ∗
     ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗
     ptsToUninit (ab 1) 8 ∗
     ptsToUninit sretPtr 0x160 ∗
     SpqrByteVecOwn block vecHdrPtr dq bs ∗
     heap pa' sa') ⊢
    EpWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost) 135 [.i64 sretPtr] := by
  have ⟨hab0, _, _, _⟩ := ds_alloca_bounds hab
  have hchk_mc := ds_chk_memcpy pl deps.calleeStackU
  have hsym_mc := ds_symAddr_4 pl deps.calleeStackU
  iStart as [#hctx hpq hu0 hu2c0 ha1 hsret hvec hh]
  iDestruct (pqRatchetStatePBOwn_unpack_head16_tail336 block (ab 0 + 0x160#64) st)
    with [hpq] as ⟨%w0, %w1, %tail336, %H, %hpqp, hp0, hp1, hptail, hH⟩
  rcases hpqp with ⟨hw0_ne, htail_len, hrebuild⟩
  have hmc_spec := fnSpecAt_memcpyUninit (deps.memcpy_ok .full tail336)
  rw [← hsym_mc] at hmc_spec
  iDestruct (hmc_spec) with [#hctx] as #hmc
  have hu0_split : ptsToUninit (ab 0) 0x160 =
      (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 0x10) := by
    rw [show (0x160 : Nat) = 0x150 + 0x10 from rfl]
    exact ptsToUninit_split_len (ab 0) 0x150 0x10 (by decide)
  iDestruct (Entails.of_eq hu0_split) with [hu0] as [hu0_150 hu150]
  have hp1_addr : ab 0 + BitVec.ofNat 64 (352 + 8) = ab 0 + 0x168#64 := by bv_omega
  have hpt_addr : (ab 0 + 0x160#64) + 0x10#64 = ab 0 + 0x170#64 := by bv_omega
  iDestruct (Entails.of_eq (congrArg (fun a => ptsTo a .full tail336) hpt_addr)) with [hptail] as hptail
  wp_steps
  rw [show ab 0 + BitVec.ofNat 64 (352 + 8) = (ab 0 + 352#64) + 8#64 by bv_omega]
  wp_steps
  wp_call (memcpyUninitV2Spec .full tail336)
  dsimp only [memcpyUninitV2Spec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hu0_150 hptail]
  · iSplit
    · exact ⟨by rw [htail_len]; rfl, by bv_omega, add_bnd_v2 (p := ab 0) (off := 0x170) (sz := 0x150) (by omega)⟩
    · iFrame!
  · iIntros %r0 [hmc_dst hmc_src %hr0]
    wp_steps
    wp_branch hbr
    · exfalso
      have heq : w0 + 2#64 = 0#64 := by simpa using hbr
      exact hw0_ne heq
    · have hsret_split : ptsToUninit sretPtr 0x160 =
          (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗ ptsToUninit (sretPtr + 0x10#64) 0x150) := by
        rw [show (0x160 : Nat) = 8 + (8 + 0x150) from rfl]
        repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
        simp only [BitVec.add_assoc]; rfl
      iDestruct (Entails.of_eq hsret_split) with [hsret] as [hs0 hs8 hs10]
      iDestruct (hmc_spec) with [#hctx] as #hmc2
      wp_steps
      wp_call (memcpyUninitV2Spec .full tail336)
      dsimp only [memcpyUninitV2Spec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
      iSplitL [hs10 hmc_dst]
      · iSplit
        · exact ⟨by rw [htail_len]; rfl, add_bnd_v2 (p := sretPtr) (off := 0x10) (sz := 0x150) (by omega), by bv_omega⟩
        · iFrame!
      · iIntros %r1 [hsret_tail hmc_dst2 %hr1]
        wp_steps
        dsimp only [spqrDecodeState_ir_136]
        wp_jump
        -- Reclaim all alloca 0 pieces back to `ptsToUninit (ab 0) 1296`
        iMod (ptsTo_uninit_of_full (ab 0) tail336) with [hmc_dst2] as hu_0
        iMod (ptsTo_u64_to_uninit (ab 0 + 0x160#64) w0) with [hp0] as hu_160
        iMod (ptsTo_u64_to_uninit (ab 0 + BitVec.ofNat 64 (352 + 8)) w1) with [hp1] as hu_168
        iMod (ptsTo_uninit_of_full (ab 0 + 0x170#64) tail336) with [hmc_src] as hu_170
        rw [htail_len, hp1_addr]
        have ha0_merge :
            (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 0x10 ∗
             ptsToUninit (ab 0 + 0x160#64) 8 ∗ ptsToUninit (ab 0 + 0x168#64) 8 ∗
             ptsToUninit (ab 0 + 0x170#64) 0x150 ∗ ptsToUninit (ab 0 + 0x2c0#64) 0x250) =
            ptsToUninit (ab 0) 1296 := by
          rw [show (1296 : Nat) = 0x150 + (0x10 + (8 + (8 + (0x150 + 0x250)))) from rfl]
          repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
          simp only [BitVec.add_assoc]; rfl
        iApply (wp_ds_184 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab pa' sa' hpa' hsa')
        rw [hdec, ← ha0_merge]
        iFrame!
        dsimp only [PqRatchetStateResultOwn]
        iApply (hrebuild sretPtr hsret_b)
        iFrame!

/-- `B180..B184`: free `ProstDecodeErrOwn` (non-owning kind), write `Err(.stateDecode)` to `sretPtr`, return. -/
theorem wp_ds_180 (boxPtr : BitVec 64) (maxStack pa' sa' : Nat)
    (hlin : mode = .linear)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hpa' : physAvail - deps.physNeedU bs ≤ pa') (hsa' : slotsAvail - deps.slotsNeedU bs ≤ sa') :
    (ctx ∗
     ProstDecodeErrOwn block boxPtr maxStack ∗
     ptsToUninit (ab 0) 1296 ∗ ptsToUninit (ab 1) 8 ∗
     ptsToUninit sretPtr 0x160 ∗
     SpqrByteVecOwn block vecHdrPtr dq bs ∗
     heap pa' sa') ⊢
    EpWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      180 [.i64 boxPtr, .i64 sretPtr] := by
  have hfree_stk : deps.codec.freeStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 hlin
    have h2 := deps.codec.baseCalleeStack_bounds.2.2.2.1
    omega
  have hchk_dealloc := ds_chk_dealloc pl deps.calleeStackU deps.codec.freeStack hfree_stk
  have hsym_dealloc := ds_symAddr_0 pl deps.calleeStackU
  iStart as [#hctx herr ha0 ha1 hsret hvec hh]
  dsimp only [ProstDecodeErrOwn]
  iDestruct herr as ⟨%kindBytes, %stackCap, %es, %herrp, hinner⟩
  rcases herrp with ⟨hbox_ne, ⟨k, hk11, hkind_t8⟩, hes_le, hcap_le⟩
  dsimp only [ProstDecodeErrorInnerOwn]
  iDestruct hinner as ⟨%stackPtr, %hinnerp, hcap_p, hstk_p, hlen_p, hkind_p, hbox_blk, hstk_buf⟩
  rcases hinnerp with ⟨_, hbox_al, _, hbox_b, hkind_len⟩
  let w0 : BitVec 64 := 0x8000000000000000#64 + BitVec.ofNat 64 k
  have hkind_split : ptsTo (boxPtr + 24#64) .full kindBytes =
      (ptsTo (boxPtr + 24#64) .full (leBytes64 w0) ∗ ptsTo (boxPtr + 32#64) .full (kindBytes.drop 8)) := by
    have h1 := ptsTo_append (addr := boxPtr + 24#64) (dq := .full) (bs1 := leBytes64 w0)
      (bs2 := kindBytes.drop 8) (by simp [hkind_len])
    rw [length_leBytes64, show (boxPtr + 24#64) + BitVec.ofNat 64 8 = boxPtr + 32#64 by bv_omega] at h1
    have h2 : leBytes64 w0 ++ kindBytes.drop 8 = kindBytes := by
      rw [← hkind_t8, List.take_append_drop]
    rw [h2] at h1
    exact h1
  iDestruct (Entails.of_eq hkind_split) with [hkind_p] as [hkind0 hkind_rest]
  dsimp only [ptsToU64]
  wp_steps
  wp_branch hcs
  · exfalso
    have ⟨hslt, hxor, hult⟩ := nonOwningKind_word_checks hk11
    change w0.slt 0#64 = true at hslt
    have hmi : ConditionHolds .MI (AtomSep.subPState w0 0#64) = true := by
      simp only [AtomSep.conditionHolds_MI_subPState, BitVec.sub_zero, BitVec.msb_eq_toInt, decide_eq_true_iff]
      simpa [BitVec.slt] using hslt
    rw [hmi] at hcs
    simp only [↓reduceIte, w0, hxor] at hcs
    simp only [AtomSep.conditionHolds_CS_subPState, decide_eq_true_eq, BitVec.le_def] at hcs
    have hk_lt : (BitVec.ofNat 64 k).toNat < (11#64 : BitVec 64).toNat := by
      simpa [BitVec.ult] using hult
    omega
  · -- B181: check stackCap == 0
    have hfinish_183 :
        (ctx ∗
         ptsTo boxPtr .full (leBytes64 (BitVec.ofNat 64 stackCap)) ∗
         ptsTo (boxPtr + 8#64) .full (leBytes64 stackPtr) ∗
         ptsTo (boxPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 es.length)) ∗
         ptsTo (boxPtr + 24#64) .full (leBytes64 w0) ∗
         ptsTo (boxPtr + 32#64) .full (kindBytes.drop 8) ∗
         block boxPtr 72 ∗
         ptsToUninit (ab 0) 1296 ∗ ptsToUninit (ab 1) 8 ∗
         ptsToUninit sretPtr 0x160 ∗
         SpqrByteVecOwn block vecHdrPtr dq bs ∗
         heap pa' sa') ⊢
        wpBlock onExit (dsCfg pl deps.calleeStackU) spqrDecodeStateIR ab
          (dsPost heap block vecHdrPtr sretPtr dq bs physAvail slotsAvail
            (deps.physNeedU bs) (deps.slotsNeedU bs) ab)
          183 [.i64 boxPtr, .i64 sretPtr] tailPost := by
      iStart as [#hctx' hcp hsp hlp hk0 hkr hbb ha0' ha1' hsr hv hh']
      have hdealloc_box := fnSpecAt_freeBlockNoRefund (deps.codec.dealloc_ok hlin boxPtr 72 pa' sa')
      rw [← hsym_dealloc] at hdealloc_box
      iDestruct (hdealloc_box) with [#hctx'] as #hdb
      iMod (ptsTo_u64_to_uninit boxPtr (BitVec.ofNat 64 stackCap)) with [hcp] as hub0
      iMod (ptsTo_u64_to_uninit (boxPtr + 8#64) stackPtr) with [hsp] as hub8
      iMod (ptsTo_u64_to_uninit (boxPtr + 16#64) (BitVec.ofNat 64 es.length)) with [hlp] as hub16
      iMod (ptsTo_u64_to_uninit (boxPtr + 24#64) w0) with [hk0] as hub24
      iMod (ptsTo_uninit_of_full (boxPtr + 32#64) (kindBytes.drop 8)) with [hkr] as hub32
      rw [show (kindBytes.drop 8).length = 40 by simp [hkind_len]]
      have hbox_uninit :
          (ptsToUninit boxPtr 8 ∗ ptsToUninit (boxPtr + 8#64) 8 ∗ ptsToUninit (boxPtr + 16#64) 8 ∗
           ptsToUninit (boxPtr + 24#64) 8 ∗ ptsToUninit (boxPtr + 32#64) 40) = ptsToUninit boxPtr 72 := by
        rw [show (72 : Nat) = 8 + (8 + (8 + (8 + 40))) from rfl]
        repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
        simp only [BitVec.add_assoc]; rfl
      have hsret_split : ptsToUninit sretPtr 0x160 =
          (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 1 ∗
           ptsToUninit (sretPtr + 9#64) 23 ∗ ptsToUninit (sretPtr + 0x20#64) 320) := by
        rw [show (0x160 : Nat) = 8 + (1 + (23 + 320)) from rfl]
        repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
        simp only [BitVec.add_assoc]; rfl
      iDestruct (Entails.of_eq hsret_split) with [hsr] as [hs0 hs8 hs9 hs20]
      wp_steps
      wp_call (freeBlockNoRefundV2Spec heap block boxPtr 72 pa' sa' deps.codec.freeStack)
      dsimp only [freeBlockNoRefundV2Spec, CallSpec.fn3_void, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
      iSplitL [hub0 hub8 hub16 hub24 hub32 hbb hh']
      · iSplit
        · exact ⟨rfl, hbox_ne⟩
        · rw [← hbox_uninit]; iFrame!
      · iIntros hh2
        wp_steps
        dsimp only [spqrDecodeState_ir_183]
        wp_jump
        iMaterialize hs9 as ⟨%errPad, %herrPad, hp9⟩
        iMaterialize hs20 as ⟨%tail320, %htail320, hp20⟩
        iApply (wp_ds_184 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab pa' sa' hpa' hsa')
        rw [hdec]
        iFrame!
        iApply (pqRatchetStateResultOwn_err_stateDecode_of_pts block sretPtr hsret_b herrPad htail320)
        iFrame!
    wp_steps
    wp_branch hcap0
    · -- stackCap == 0
      iApply (hfinish_183); iFrame!
    · -- stackCap != 0 -> B182 frees stack buffer
      have hcap_pos : 0 < stackCap := by
        by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; subst h0; simp at hcap0
      dsimp only [ProstStackBufOwn]
      simp only [hcap_pos, ↓reduceIte]
      iDestruct hstk_buf as [%hstkp hsp_es hsp_un hsp_blk]
      rcases hstkp with ⟨hes_le_cap, _, hsp_ne, _, _⟩
      have hdealloc_stk := fnSpecAt_freeBlockNoRefund
        (deps.codec.dealloc_ok hlin stackPtr (32 * stackCap) pa' sa')
      rw [← hsym_dealloc] at hdealloc_stk
      iDestruct (hdealloc_stk) with [#hctx] as #hds
      iMod (ptsTo_uninit_of_full stackPtr _) with [hsp_es] as husp1
      rw [prostStackBytes_length]
      have hsp_merge :
          (ptsToUninit stackPtr (32 * es.length) ∗
           ptsToUninit (stackPtr + BitVec.ofNat 64 (32 * es.length)) (32 * stackCap - 32 * es.length)) =
          ptsToUninit stackPtr (32 * stackCap) := by
        have h := (ptsToUninit_split_len stackPtr (32 * es.length) (32 * stackCap - 32 * es.length)
          (by have := Nat.mul_le_mul_left 32 hes_le_cap; omega)).symm
        rwa [Nat.add_sub_of_le (Nat.mul_le_mul_left 32 hes_le_cap)] at h
      wp_steps
      wp_call (freeBlockNoRefundV2Spec heap block stackPtr (32 * stackCap) pa' sa' deps.codec.freeStack)
      dsimp only [freeBlockNoRefundV2Spec, CallSpec.fn3_void, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
      iSplitL [husp1 hsp_un hsp_blk hh]
      · iSplit
        · exact ⟨rfl, hsp_ne⟩
        · rw [← hsp_merge]; iFrame!
      · iIntros hh2
        dsimp only [spqrDecodeState_ir_182]
        wp_jump
        iApply (hfinish_183); iFrame!

/-- `B179`: `memcpy` 352B `PqRatchetState` to `ab 0 + 0x2c0`, `drop_pq`, jump to `B180`. -/
theorem wp_ds_179 (stErr : PqRatchetState) (boxPtr : BitVec 64) (maxStack pa' sa' : Nat)
    (hlin : mode = .linear)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hpa' : physAvail - deps.physNeedU bs ≤ pa') (hsa' : slotsAvail - deps.slotsNeedU bs ≤ sa') :
    (ctx ∗
     PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗
     ProstDecodeErrOwn block boxPtr maxStack ∗
     ptsToUninit (ab 0) 0x160 ∗
     ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗
     ptsToUninit (ab 1) 8 ∗
     ptsToUninit sretPtr 0x160 ∗
     SpqrByteVecOwn block vecHdrPtr dq bs ∗
     heap pa' sa') ⊢
    EpWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      179 [.i64 boxPtr, .i64 sretPtr] := by
  have ⟨hab0, _, _, _⟩ := ds_alloca_bounds hab
  have hchk_mc := ds_chk_memcpy pl deps.calleeStackU
  have hsym_mc := ds_symAddr_4 pl deps.calleeStackU
  have hdp_stk : deps.dropPqStack ≤ deps.calleeStackU := deps.calleeStackU_bounds.2.2.2.2.2.2.2.1 hlin
  have hchk_dp := ds_chk_dropPq pl deps.calleeStackU deps.dropPqStack hdp_stk
  have hsym_dp := ds_symAddr_6 pl deps.calleeStackU
  iStart as [#hctx hpq herr hu0 hu2c0 ha1 hsret hvec hh]
  iDestruct (relocatable_pqRatchetStatePBOwn block stErr (ab 0 + 0x160#64)
    (add_bnd_v2 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega)))
    with [hpq] as ⟨%pqBs, %Hpq, %hpqp, hpq_p, hpq_h⟩
  rcases hpqp with ⟨hpqLen, hpqRb⟩
  have hmc_spec := fnSpecAt_memcpyUninit (deps.memcpy_ok .full pqBs)
  rw [← hsym_mc] at hmc_spec
  have hdp_spec := fnSpecAt_atom_add_zero (fnSpecAt_dropGlue
    (deps.drop_pq_ok hlin (ab 0 + 0x2c0#64) stErr pa' sa'))
  rw [← hsym_dp] at hdp_spec
  iDestruct (hmc_spec) with [#hctx] as #hmc
  iDestruct (hdp_spec) with [#hctx] as #hdp
  have hu2c0_split : ptsToUninit (ab 0 + 0x2c0#64) 0x250 =
      (ptsToUninit (ab 0 + 0x2c0#64) 0x160 ∗ ptsToUninit (ab 0 + 0x420#64) 0xf0) := by
    rw [show (0x250 : Nat) = 0x160 + 0xf0 from rfl]
    have h := ptsToUninit_split_len (ab 0 + 0x2c0#64) 0x160 0xf0 (by decide)
    rwa [show (ab 0 + 0x2c0#64) + BitVec.ofNat 64 0x160 = ab 0 + 0x420#64 by bv_omega] at h
  iDestruct (Entails.of_eq hu2c0_split) with [hu2c0] as [hu_2c0 hu_420]
  wp_steps
  wp_call (memcpyUninitV2Spec .full pqBs)
  dsimp only [memcpyUninitV2Spec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hu_2c0 hpq_p]
  · iSplit
    · exact ⟨by rw [hpqLen]; rfl,
        add_bnd_v2 (p := ab 0) (off := 0x2c0) (sz := 0x160) (by omega),
        add_bnd_v2 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega)⟩
    · iFrame!
  · iIntros %r0 [hpq_dst hpq_src %hr0]
    wp_steps
    wp_call (dropGlueV2Spec heap (ab 0 + 0x2c0#64) 0x160
      (PqRatchetStatePBOwn block (ab 0 + 0x2c0#64) .full stErr) pa' sa' deps.dropPqStack)
    dsimp only [dropGlueV2Spec, CallSpec.fn1_void, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hpq_dst hpq_h hh]
    · iSplit
      · exact ⟨rfl, add_bnd_v2 (p := ab 0) (off := 0x2c0) (sz := 0x160) (by omega)⟩
      · iSplitL [hpq_dst hpq_h]
        · iApply (hpqRb (ab 0 + 0x2c0#64) (add_bnd_v2 (p := ab 0) (off := 0x2c0) (sz := 0x160) (by omega)))
          iFrame!
        · iFrame!
    · iIntros ⟨%pa2, %hpa2, hu_2c0', hh2⟩
      dsimp only [spqrDecodeState_ir_179]
      wp_jump
      iMod (ptsTo_uninit_of_full (ab 0 + 0x160#64) pqBs) with [hpq_src] as hu_160
      rw [hpqLen]
      have ha0_merge :
          (ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 0 + 0x160#64) 0x160 ∗
           ptsToUninit (ab 0 + 0x2c0#64) 0x160 ∗ ptsToUninit (ab 0 + 0x420#64) 0xf0) =
          ptsToUninit (ab 0) 1296 := by
        rw [show (1296 : Nat) = 0x160 + (0x160 + (0x160 + 0xf0)) from rfl]
        repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
        simp only [BitVec.add_assoc]; rfl
      iApply (wp_ds_180 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab boxPtr maxStack pa2 sa'
        hlin hdec hsret_b (by omega) hsa')
      rw [← ha0_merge]
      iFrame!

/-- `B178`: `DecodeError::push(ab 0 + 0x2c0, msgPtr, msgLen, fieldPtr, fieldLen)` then `B179`. -/
theorem wp_ds_178 (stErr : PqRatchetState) (boxPtr msgPtr msgLen fieldPtr fieldLen : BitVec 64)
    (k pa sa : Nat) (hlin : mode = .linear) (hk : k ≤ 5)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - prostErrStepSlots) :
    (ctx ∗
     PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗
     ptsTo (ab 0 + 0x2c0#64) .full (leBytes64 boxPtr) ∗
     ProstDecodeErrOwn block boxPtr k ∗
     ptsToUninit (ab 0) 0x160 ∗
     ptsToUninit (ab 0 + 0x2c8#64) 0x248 ∗
     ptsToUninit (ab 1) 8 ∗
     ptsToUninit sretPtr 0x160 ∗
     SpqrByteVecOwn block vecHdrPtr dq bs ∗
     heap pa sa) ⊢
    EpWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      178 [.i64 msgPtr, .i64 msgLen, .i64 fieldPtr, .i64 fieldLen, .i64 sretPtr] := by
  have hpush_stk : 176 + Nat.max deps.codec.allocStack deps.codec.reallocStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 hlin
    have h2 := deps.codec.baseCalleeStack_bounds.2.2.2.2.2.2.2
    omega
  have hchk_ep := ds_chk_errPush pl deps.calleeStackU _ hpush_stk
  have hsym_ep := ds_symAddr_1 pl deps.calleeStackU
  let entry : ProstStackEntry := ⟨msgPtr, msgLen, fieldPtr, fieldLen⟩
  have hep_spec := fnSpecAt_errPushWrap
    (err_push_wrap_u_ok deps.codec hlin (ab 0 + 0x2c0#64) boxPtr entry k pa sa)
  rw [← hsym_ep] at hep_spec
  iStart as [#hctx hpq h2c0 herr hu0 hu2c8 ha1 hsret hvec hh]
  iDestruct (hep_spec) with [#hctx] as #hep
  wp_steps
  wp_call (prostErrPushWrapV2Spec heap block (ab 0 + 0x2c0#64) boxPtr entry k pa sa
    deps.codec.allocStack deps.codec.reallocStack)
  dsimp only [prostErrPushWrapV2Spec, CallSpec.fn5_void, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [h2c0 herr hh]
  · iSplit
    · exact ⟨rfl, rfl, rfl, rfl, rfl, hk, hp_step, hs_step⟩
    · iFrame!
  · iIntros ⟨%pa', %sa', %hbud, h2c0', herr', hh'⟩
    dsimp only [ptsToU64]
    wp_steps
    dsimp only [spqrDecodeState_ir_178]
    wp_jump
    iMod (ptsTo_u64_to_uninit (ab 0 + 0x2c0#64) boxPtr) with [h2c0'] as hu_2c0
    have hmerge : (ptsToUninit (ab 0 + 0x2c0#64) 8 ∗ ptsToUninit (ab 0 + 0x2c8#64) 0x248) =
        ptsToUninit (ab 0 + 0x2c0#64) 0x250 := by
      have h := (ptsToUninit_split_len (ab 0 + 0x2c0#64) 8 0x248 (by decide)).symm
      rwa [show (ab 0 + 0x2c0#64) + BitVec.ofNat 64 8 = ab 0 + 0x2c8#64 by bv_omega] at h
    iApply (wp_ds_179 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr boxPtr (k + 1)
      pa' sa' hlin hdec hab hsret_b (by omega) (by omega))
    rw [← hmerge]
    iFrame!

/-- `B168`: push `("PqRatchetState", 14, fieldPtr, 5)` -> `B178`. -/
theorem wp_ds_168 (stErr : PqRatchetState) (boxPtr msgPtr fieldPtr : BitVec 64)
    (k pa sa : Nat) (hlin : mode = .linear) (hk : k ≤ 5)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - prostErrStepSlots) :
    (ctx ∗ PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗
     ptsTo (ab 0 + 0x2c0#64) .full (leBytes64 boxPtr) ∗ ProstDecodeErrOwn block boxPtr k ∗
     ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 0 + 0x2c8#64) 0x248 ∗ ptsToUninit (ab 1) 8 ∗
     ptsToUninit sretPtr 0x160 ∗ SpqrByteVecOwn block vecHdrPtr dq bs ∗ heap pa sa) ⊢
    EpWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      168 [.i64 msgPtr, .i64 fieldPtr, .i64 sretPtr] := by
  iStart as [#hctx hpq h2c0 herr hu0 hu2c8 ha1 hsret hvec hh]
  wp_steps; dsimp only [spqrDecodeState_ir_168]; wp_jump
  iApply (wp_ds_178 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr boxPtr _ _ _ _
    k pa sa hlin hk hdec hab hsret_b hp_step hs_step hpa_rem hsa_rem); iFrame!

local macro "def_ds_ep_push" name:ident bid:num ir:ident nextFn:ident is178:num : command => do
  let nextArgs ← if is178.getNat != 0 then `(tactic| iApply ($nextFn deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr boxPtr _ _ _ _ k pa sa hlin hk hdec hab hsret_b hp_step hs_step hpa_rem hsa_rem))
    else `(tactic| iApply ($nextFn deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr boxPtr _ _ k pa sa hlin hk hdec hab hsret_b hp_step hs_step hpa_rem hsa_rem))
  `(
    theorem $name (stErr : PqRatchetState) (boxPtr : BitVec 64)
        (k pa sa : Nat) (hlin : mode = .linear) (hk : k ≤ 5)
        (hdec : spqrDecodeState bs = .error .stateDecode)
        (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
        (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
        (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - prostErrStepPhys)
        (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - prostErrStepSlots) :
        (ctx ∗ PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗ ProstDecodeErrOwn block boxPtr k ∗
         ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗ ptsToUninit (ab 1) 8 ∗
         ptsToUninit sretPtr 0x160 ∗ SpqrByteVecOwn block vecHdrPtr dq bs ∗ heap pa sa) ⊢
        EpWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
          $bid [.i64 boxPtr, .i64 sretPtr] := by
      rw [ep_uninit_split8 (ab 0)]
      iStart as [#hctx hpq herr hu0 [hu2c0 hu2c8] ha1 hsret hvec hh]
      wp_steps; dsimp only [$ir:ident]; wp_jump
      $nextArgs:tactic; iFrame!
  )

def_ds_ep_push wp_ds_177 177 spqrDecodeState_ir_177 wp_ds_178 1
def_ds_ep_push wp_ds_167 167 spqrDecodeState_ir_167 wp_ds_168 0
def_ds_ep_push wp_ds_146 146 spqrDecodeState_ir_146 wp_ds_168 0

/-- `B134`: forward `boxPtr` -> `B179`. -/
theorem wp_ds_134 (stErr : PqRatchetState) (boxPtr : BitVec 64) (maxStack pa' sa' : Nat)
    (hlin : mode = .linear)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hpa' : physAvail - deps.physNeedU bs ≤ pa') (hsa' : slotsAvail - deps.slotsNeedU bs ≤ sa') :
    (ctx ∗
     PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗
     ProstDecodeErrOwn block boxPtr maxStack ∗
     ptsToUninit (ab 0) 0x160 ∗
     ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗
     ptsToUninit (ab 1) 8 ∗
     ptsToUninit sretPtr 0x160 ∗
     SpqrByteVecOwn block vecHdrPtr dq bs ∗
     heap pa' sa') ⊢
    EpWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      134 [.i64 boxPtr, .i64 sretPtr] := by
  iStart as [#hctx hpq herr hu0 hu2c0 ha1 hsret hvec hh]
  wp_steps
  dsimp only [spqrDecodeState_ir_134]
  wp_jump
  iApply (wp_ds_179 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr boxPtr maxStack
    pa' sa' hlin hdec hab hsret_b hpa' hsa')
  iFrame!

/-- `B133`: store `kindTag` at `ab 0 + 0x2c0`, call `DecodeError::from(ab 0 + 0x2c0)`, jump to `B134`. -/
theorem wp_ds_133 (stErr : PqRatchetState) (kindTag : BitVec 64) (tailBytes : List (BitVec 8))
    (pa sa : Nat) (hlin : mode = .linear)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (htail : tailBytes.length ≤ 40)
    (hkind : ∃ k : Nat, k < 11 ∧ kindTag = 0x8000000000000000#64 + BitVec.ofNat 64 k)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - prostErrStepSlots) :
    (ctx ∗
     PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗
     ptsToUninit (ab 0) 0x160 ∗
     ptsToUninit (ab 0 + 0x2c0#64) 8 ∗
     ptsTo (ab 0 + 0x2c8#64) .full tailBytes ∗
     ptsToUninit (ab 0 + BitVec.ofNat 64 (0x2c8 + tailBytes.length)) (40 - tailBytes.length) ∗
     ptsToUninit (ab 0 + 0x2f0#64) 0x220 ∗
     ptsToUninit (ab 1) 8 ∗
     ptsToUninit sretPtr 0x160 ∗
     SpqrByteVecOwn block vecHdrPtr dq bs ∗
     heap pa sa) ⊢
    EpWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      133 [.i64 kindTag, .i64 sretPtr] := by
  have ⟨hab0, _, _, _⟩ := ds_alloca_bounds hab
  have hef_stk : 32 + deps.codec.allocStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 hlin
    have h2 := deps.codec.baseCalleeStack_bounds.2.2.2.2.1
    omega
  have hchk_ef := ds_chk_errFrom pl deps.calleeStackU _ hef_stk
  have hsym_ef := ds_symAddr_3 pl deps.calleeStackU
  let initBs := leBytes64 kindTag ++ tailBytes
  have hinit_len : initBs.length = 8 + tailBytes.length := by simp [initBs]
  have hef_spec := fnSpecAt_errFromUninit
    (err_from_uninit_u_ok deps.codec hlin (ab 0 + 0x2c0#64) initBs 0 pa sa)
  rw [← hsym_ef] at hef_spec
  iStart as [#hctx hpq hu0 hu2c0 htail_p hu_tail hu2f0 ha1 hsret hvec hh]
  iDestruct (hef_spec) with [#hctx] as #hef
  wp_steps
  have hjoin_init : (ptsTo (ab 0 + 0x2c0#64) .full (leBytes64 kindTag) ∗ ptsTo (ab 0 + 0x2c8#64) .full tailBytes) =
      ptsTo (ab 0 + 0x2c0#64) .full initBs := by
    have h := (ptsTo_append (addr := ab 0 + 0x2c0#64) (dq := .full) (bs1 := leBytes64 kindTag)
      (bs2 := tailBytes) (by simp; omega)).symm
    rwa [length_leBytes64, show (ab 0 + 0x2c0#64) + BitVec.ofNat 64 8 = ab 0 + 0x2c8#64 by bv_omega] at h
  have hu_addr : (ab 0 + 0x2c0#64) + BitVec.ofNat 64 initBs.length =
      ab 0 + BitVec.ofNat 64 (0x2c8 + tailBytes.length) := by
    rw [hinit_len]; bv_omega
  wp_call (prostErrFromUninitV2Spec heap block (ab 0 + 0x2c0#64) initBs 0 pa sa deps.codec.allocStack)
  dsimp only [prostErrFromUninitV2Spec, CallSpec.fn1, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hu2c0 htail_p hu_tail hh]
  · iSplit
    · refine ⟨rfl, add_bnd_v2 (p := ab 0) (off := 0x2c0) (sz := 48) (by omega), by omega, by omega, ?_, hp_step, hs_step⟩
      rcases hkind with ⟨k, hk11, rfl⟩
      refine ⟨k, hk11, ?_⟩
      dsimp only [initBs]
      rw [List.take_append_of_le_length (by rw [length_leBytes64]),
          List.take_of_length_le (by rw [length_leBytes64])]
    · rw [← hjoin_init, hu_addr, show 48 - initBs.length = 40 - tailBytes.length by omega]
      iFrame!
  · iIntros %boxPtr [hu48 herr hh']
    dsimp only [spqrDecodeState_ir_133]
    wp_jump
    have hmerge : (ptsToUninit (ab 0 + 0x2c0#64) 48 ∗ ptsToUninit (ab 0 + 0x2f0#64) 0x220) =
        ptsToUninit (ab 0 + 0x2c0#64) 0x250 := by
      have h := (ptsToUninit_split_len (ab 0 + 0x2c0#64) 48 0x220 (by decide)).symm
      rwa [show (ab 0 + 0x2c0#64) + BitVec.ofNat 64 48 = ab 0 + 0x2f0#64 by bv_omega] at h
    iApply (wp_ds_134 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr boxPtr 0
      (pa - prostErrStepPhys) (sa - prostErrStepSlots) hlin hdec hab hsret_b hpa_rem hsa_rem)
    rw [← hmerge]
    iFrame!

local macro "def_ds_ep_dk_u64" name:ident bid:num ir:ident kNum:num args:term : command => do
  let wId := Lean.mkIdent `payWord
  `(
    theorem $name (stErr : PqRatchetState) ($wId:ident : BitVec 64)
        (pa sa : Nat) (hlin : mode = .linear) (hdec : spqrDecodeState bs = .error .stateDecode)
        (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
        (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
        (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - prostErrStepPhys)
        (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - prostErrStepSlots) :
        (ctx ∗ PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗
         ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗ ptsToUninit (ab 1) 8 ∗
         ptsToUninit sretPtr 0x160 ∗ SpqrByteVecOwn block vecHdrPtr dq bs ∗ heap pa sa) ⊢
        EpWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost) $bid $args := by
      rw [ep_uninit_split16 (ab 0) $wId]
      iStart as [#hctx hpq hu0 [hu2c0 hu2c8 hu2d0 hu2f0] ha1 hsret hvec hh]
      wp_steps; dsimp only [$ir:ident]; wp_jump
      iApply (wp_ds_133 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr _ (leBytes64 $wId)
        pa sa hlin hdec hab hsret_b (by simp) ⟨$kNum, by decide, by decide⟩ hp_step hs_step hpa_rem hsa_rem)
      iFrame!
  )

def_ds_ep_dk_u64 wp_ds_130 130 spqrDecodeState_ir_130 4 [.i64 0x8000000000000006#64, .i64 payWord, .i64 sretPtr]
def_ds_ep_dk_u64 wp_ds_131 131 spqrDecodeState_ir_131 3 [.i64 payWord, .i64 sretPtr]

/-- `B132`: `tag = 0` error (`InvalidTag`, kindTag `0x8000000000000005`, empty payload). -/
theorem wp_ds_132 (stErr : PqRatchetState)
    (pa sa : Nat) (hlin : mode = .linear)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - prostErrStepSlots) :
    (ctx ∗
     PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗
     ptsToUninit (ab 0) 0x160 ∗
     ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗
     ptsToUninit (ab 1) 8 ∗
     ptsToUninit sretPtr 0x160 ∗
     SpqrByteVecOwn block vecHdrPtr dq bs ∗
     heap pa sa) ⊢
    EpWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      132 [.i64 0x8000000000000006#64, .i64 sretPtr] := by
  have hsplit : ptsToUninit (ab 0 + 0x2c0#64) 0x250 =
      (ptsToUninit (ab 0 + 0x2c0#64) 8 ∗
       ptsToUninit (ab 0 + BitVec.ofNat 64 (0x2c8 + ([] : List (BitVec 8)).length)) 40 ∗
       ptsToUninit (ab 0 + 0x2f0#64) 0x220) := by
    rw [show (0x250 : Nat) = 8 + (40 + 0x220) from rfl]
    repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
    simp only [List.length_nil, BitVec.add_assoc]; rfl
  rw [hsplit]
  iStart as [#hctx hpq hu0 [hu2c0 hu2c8 hu2f0] ha1 hsret hvec hh]
  wp_steps
  dsimp only [spqrDecodeState_ir_132]
  wp_jump
  iApply (wp_ds_133 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr _ []
    pa sa hlin hdec hab hsret_b (by decide) ⟨5, by decide, by decide⟩ hp_step hs_step hpa_rem hsa_rem)
  rw [AtomSep.ptsTo_nil]
  iFrame!

/-! ## 4. Shared Cursor Forget, Loop Continuation `DsB2Cont`, & `B122..B124` -/

/-- Canonical 7-parameter loop argument vector `[x21, x19, x26, x25, x28, v8, x23]` for `B2` / `B122`. -/
abbrev dsLoopArgs (sretPtr : BitVec 64) (v8 : BitVec 128) : List Val :=
  [.i64 0x8000000000000006#64, .i64 sretPtr, .i64 nicheMinus2Word,
   .i64 8#64, .i64 1#64, .v128 v8, .i64 vecNoneNicheWord]

/-- Forget the stack-allocated `ProstSubCursorOwn` at `(ab 1, ab 0 + 0x150)` back to
`ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 1) 8`. -/
theorem forget_sub_cursor_v2 (ab : AllocaId → BitVec 64) (dataPtr : BitVec 64)
    (bs cur : List (BitVec 8)) :
    (ptsToUninit (ab 0) 0x150 ∗ ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) dataPtr bs cur) ⊢
      |==> (ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 1) 8) := by
  dsimp only [ProstSubCursorOwn, ProstBufCursorOwn]
  iStart as [hu150 [%hsub [%hbuf h1 h150 h158]]]
  iMod (ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)) with [h1] as hu1
  iMod (ptsTo_u64_to_uninit (ab 0 + 0x150#64) _) with [h150] as hu_150
  iMod (ptsTo_u64_to_uninit ((ab 0 + 0x150#64) + 8#64) _) with [h158] as hu_158
  iModIntro
  have hm : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 8 ∗
      ptsToUninit ((ab 0 + 0x150#64) + 8#64) 8) = ptsToUninit (ab 0) 0x160 := by
    rw [show (0x160 : Nat) = 0x150 + (8 + 8) from rfl]
    repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
  rw [← hm]; iFrame!

/-- Continuation contract for the top-level `PqRatchetState` merge loop at `B2`. -/
@[expose] def DsB2Cont (dataPtr : BitVec 64) (VecShell : SepProp) (fuel : Nat) : Prop :=
  ∀ (curM : PqRatchetState) (cur : List (BitVec 8)) (curPhys curSlots : Nat) (v8 : BitVec 128),
    cur ≠ [] →
    cur.length ≤ fuel →
    cur.length ≤ bs.length →
    cur = bs.drop (bs.length - cur.length) →
    pqMaxVecLen curM + cur.length ≤ deps.codec.maxVecCap →
    pqChainLinksLen curM + cur.length ≤ deps.maxEpochCap →
    v8.truncate 64 = 1#64 →
    TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots →
    mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
      mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT →
    (ctx ∗
     ptsToUninit (ab 0) 0x150 ∗
     ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) dataPtr bs cur ∗
     ptsTo dataPtr dq bs ∗ VecShell ∗
     PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full curM ∗
     ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗
     ptsToUninit sretPtr 0x160 ∗
     heap curPhys curSlots) ⊢
    wpBlock onExit (dsCfg pl deps.calleeStackU) spqrDecodeStateIR ab
      (dsPost heap block vecHdrPtr sretPtr dq bs physAvail slotsAvail
        (deps.physNeedU bs) (deps.slotsNeedU bs) ab)
      2 (dsLoopArgs sretPtr v8) tailPost

/-- `B123`: loop-tail dispatch (`cur.length ≠ 0` -> `B2` via `hB2`; `cur.length = 0` -> `B124 -> B135`). -/
theorem wp_ds_123 (dataPtr : BitVec 64) (VecShell : SepProp) (fuel : Nat)
    (hB2 : DsB2Cont deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      dataPtr VecShell fuel)
    (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab)
    (hbs_ne : bs ≠ []) (hbs_lt : bs.length < 2 ^ 64)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (curM : PqRatchetState) (cur : List (BitVec 8)) (curPhys curSlots : Nat) (v8 : BitVec 128)
    (hcur_fuel : cur.length ≤ fuel) (hcur_le : cur.length ≤ bs.length)
    (hcur_drop : cur = bs.drop (bs.length - cur.length))
    (hvec_cur : pqMaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hlinks_cur : pqChainLinksLen curM + cur.length ≤ deps.maxEpochCap)
    (hv8 : v8.truncate 64 = 1#64)
    (hbud : TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots)
    (hloop : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
      mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT) :
    (ctx ∗
     ptsToUninit (ab 0) 0x150 ∗
     ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) dataPtr bs cur ∗
     ptsTo dataPtr dq bs ∗ VecShell ∗
     PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full curM ∗
     ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗
     ptsToUninit sretPtr 0x160 ∗
     heap curPhys curSlots) ⊢
    EpWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      123 (.i64 (BitVec.ofNat 64 cur.length) :: dsLoopArgs sretPtr v8) := by
  iStart as [#hctx hu150 hcur hdata hvs hpq hu2c0 hsret hh]
  wp_block
  dsimp only [spqrDecodeState_ir_123]
  wp_branch hne
  · have hcur_ne : cur ≠ [] := fun hnil => by subst hnil; simp at hne
    iApply (hB2 curM cur curPhys curSlots v8 hcur_ne hcur_fuel hcur_le hcur_drop
      hvec_cur hlinks_cur hv8 hbud hloop)
    iFrame!
  · have hcur_nil : cur = [] := by
      have h0 : BitVec.ofNat 64 cur.length = 0#64 := by simpa using hne
      have hlen0 : cur.length = 0 := by
        have := congrArg BitVec.toNat h0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        exact this
      exact List.eq_nil_of_length_eq_zero hlen0
    subst hcur_nil
    wp_block
    dsimp only [spqrDecodeState_ir_124]
    wp_jump
    have ⟨hpa', hsa'⟩ := topLoopBudgetU_exit_ok hbud
    have hdec := spqrDecodeState_ok_of_loopBin hbs_ne hloop
    iMod (forget_sub_cursor_v2 ab dataPtr bs []) with [hu150 hcur] as [hu160 ha1]
    iDestruct (hreclose_vec) with [hdata hvs] as hvec
    iApply (wp_ds_135 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab curM
      curPhys curSlots hdec hab hsret_b hpa' hsa')
    iFrame!

/-- `B122`: reload `cur.length` from `ab 0 + 0x158` and jump to `B123`. -/
theorem wp_ds_122 (dataPtr : BitVec 64) (VecShell : SepProp) (fuel : Nat)
    (hB2 : DsB2Cont deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      dataPtr VecShell fuel)
    (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab)
    (hbs_ne : bs ≠ []) (hbs_lt : bs.length < 2 ^ 64)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (curM : PqRatchetState) (cur : List (BitVec 8)) (curPhys curSlots : Nat) (v8 : BitVec 128)
    (hcur_fuel : cur.length ≤ fuel) (hcur_le : cur.length ≤ bs.length)
    (hcur_drop : cur = bs.drop (bs.length - cur.length))
    (hvec_cur : pqMaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hlinks_cur : pqChainLinksLen curM + cur.length ≤ deps.maxEpochCap)
    (hv8 : v8.truncate 64 = 1#64)
    (hbud : TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots)
    (hloop : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
      mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT) :
    (ctx ∗
     ptsToUninit (ab 0) 0x150 ∗
     ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) dataPtr bs cur ∗
     ptsTo dataPtr dq bs ∗ VecShell ∗
     PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full curM ∗
     ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗
     ptsToUninit sretPtr 0x160 ∗
     heap curPhys curSlots) ⊢
    EpWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      122 (dsLoopArgs sretPtr v8) := by
  iStart as [#hctx hu150 hcur hdata hvs hpq hu2c0 hsret hh]
  dsimp only [ProstSubCursorOwn, ProstBufCursorOwn, ptsToU64]
  iDestruct hcur as [%hsub [%hbuf h1 h150 h158]]
  have h158_addr : (ab 0 + 0x150#64) + 8#64 = ab 0 + 0x158#64 := by bv_omega
  iDestruct (Entails.of_eq (congrArg (fun a => ptsTo a .full (leBytes64 (BitVec.ofNat 64 cur.length))) h158_addr))
    with [h158] as h158
  wp_steps
  dsimp only [spqrDecodeState_ir_122]
  wp_jump
  iApply (wp_ds_123 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab dataPtr VecShell fuel
    hB2 hreclose_vec hab hbs_ne hbs_lt hsret_b curM cur curPhys curSlots v8
    hcur_fuel hcur_le hcur_drop hvec_cur hlinks_cur hv8 hbud hloop)
  iFrame!
  dsimp only [ProstSubCursorOwn, ProstBufCursorOwn, ptsToU64]
  iSplit
  · exact hsub
  · iSplit
    · exact hbuf
    · rw [h158_addr]; iFrame!

end EpilogueBlocks

end LibsignalBinary.Proofs.Spqr.ProtoDecodeStateEpilogue
