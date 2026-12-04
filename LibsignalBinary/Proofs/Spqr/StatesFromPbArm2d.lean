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
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbArm2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm2b
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 2 Part D: Mid & Late Error Cleanups (`StatesFromPbArm2d`)

Proves `EkSentSlots` / `LowAuthSlots` staging helpers and mid/late error cleanups (`0x2268..0x22d8`,
`0x2ac8..0x2b10 -> 0x2ba8`, and `0x2b98..0x2bac -> 0x11b4`) for jump-table Arm `2` (`headerSent`)
in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm2d

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved emp ptsTo ptsToU32
  ptsToU64 ptsToUninit regsOwn StackBelow Reaches bupd_trans sepConj_assoc sepConj_mono
  sepConj_mono_left sepConj_mono_right emp_sepConj sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left ptsTo_uninit_of_full ptsToUninit_add)
open Carbon.Pure (readSlice)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Authenticator ProtoAuthenticator PolyEncoder V1State
  States spqrPolyApi spqrAuthApi)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn AuthenticatorOwn
  PolySliceOwn PolyEncoderOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (UnchunkedEkSentOwn
  polyEncoderTag64Own_entails_polyEncoderOwn dropGlueSpec_frameX16 dropGlueSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbDeps
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_ok
  pack_byteVec_hdr add_ofNat_bound ofNat64_ne_nicheMinus1 cmn_minus1_iff)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (reaches_bupd_in reaches_rw_in
  reaches_merge_uninit_in forget_u64 forget_optNiche_none reclaim_ite_buf cbz_zero_of_lt
  cbz_ne_zero jump_join)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (statesFromPbPhysNeed statesFromPbSlotsNeed
  statesSubStackNeed CsStatesFrame StatesCalleeSavedSlots csStatesFrame_step
  csStatesFrame_after_call)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (polyEncTag64 polyEncPolys PolyEncCoreHeap
  extract_polySlice_from_core388 repack_polyEncoderTag64)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ClonedVecBuf pack_cloned_byteVec
  reclaim_clonedVecBuf)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm2a (OptDecHeap optDec_some_pure Arm2AuthEnv
  VecProps IteBuf Arm2Goal)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm2b (arm2_err_11b4 arm2_err_1164)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSpec_frameX16 dropGlueSpec_frameX30

/-! ## 1. `LowAuthSlots` & `EkSentSlots` Stack Staging Abbreviations & Helpers -/

abbrev LowAuthSlots (sp0 dstMk ptrDk : BitVec 64)
    (a : ProtoAuthenticator) (u : V1State.Unchunked.EkSent) : SepProp :=
  ptsToUninit sp0 0xa0 ∗
  ptsToU64 (sp0 + 0xa0#64) .full (BitVec.ofNat 64 u.dk.length) ∗
  ptsToUninit (sp0 + 0xa8#64) 0x20 ∗
  ptsToU64 (sp0 + 0xc8#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
  ptsToU64 (sp0 + 0xd0#64) .full dstMk ∗
  ptsToUninit (sp0 + 0xd8#64) 8 ∗
  ptsToU64 (sp0 + 0xe0#64) .full ptrDk ∗
  ptsToU64 (sp0 + 0x918#64) .full (BitVec.ofNat 64 a.macKey.length)

abbrev EkSentSlots (sp0 dstRk dstMk ptrDk : BitVec 64)
    (a : ProtoAuthenticator) (u : V1State.Unchunked.EkSent) (capDk : Nat) : SepProp :=
  ptsToU64 (sp0 + 0x500#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
  ptsToU64 (sp0 + 0x508#64) .full dstRk ∗
  ptsToU64 (sp0 + 0x510#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
  ptsToU64 (sp0 + 0x518#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
  ptsToU64 (sp0 + 0x520#64) .full dstMk ∗
  ptsToU64 (sp0 + 0x528#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
  ptsToU64 (sp0 + 0x530#64) .full (BitVec.ofNat 64 capDk) ∗
  ptsToU64 (sp0 + 0x538#64) .full ptrDk ∗
  ptsToU64 (sp0 + 0x540#64) .full (BitVec.ofNat 64 u.dk.length) ∗
  ptsToU64 (sp0 + 0x548#64) .full u.epoch

private theorem bupd_sep {P1 Q1 P2 Q2 : SepProp} (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  Entails.trans
    (Entails.trans (sepConj_mono h1 h2)
      (Entails.trans (Carbon.bupd_frame_r _ _) (Carbon.bupd_mono (Carbon.bupd_frame_l _ _))))
    (Entails.of_eq (bupd_trans _))

private theorem merge_uninit_off {base : BitVec 64} {o1 o2 n1 n2 : Nat}
    (ho : o1 + n1 = o2 := by decide) (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (ptsToUninit (base + BitVec.ofNat 64 o1) n1 ∗ ptsToUninit (base + BitVec.ofNat 64 o2) n2) =
      ptsToUninit (base + BitVec.ofNat 64 o1) (n1 + n2) := by
  have ha : (base + BitVec.ofNat 64 o1) + BitVec.ofNat 64 n1 = base + BitVec.ofNat 64 o2 := by
    subst ho; rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [← ha, ← ptsToUninit_add h64]

theorem forget_ekSentSlots (sp0 dstRk dstMk ptrDk : BitVec 64)
    (a : ProtoAuthenticator) (u : V1State.Unchunked.EkSent) (capDk : Nat) :
    EkSentSlots sp0 dstRk dstMk ptrDk a u capDk ⊢ |==> ptsToUninit (sp0 + 0x500#64) 0x50 := by
  dsimp only [EkSentSlots]
  refine Entails.trans (bupd_sep (forget_u64 _ _) (bupd_sep (forget_u64 _ _)
    (bupd_sep (forget_u64 _ _) (bupd_sep (forget_u64 _ _) (bupd_sep (forget_u64 _ _)
      (bupd_sep (forget_u64 _ _) (bupd_sep (forget_u64 _ _) (bupd_sep (forget_u64 _ _)
        (bupd_sep (forget_u64 _ _) (forget_u64 _ _)))))))))) (Carbon.bupd_mono ?_)
  rw [merge_uninit_off (o1 := 0x540) (o2 := 0x548) (n1 := 8) (n2 := 8),
    merge_uninit_off (o1 := 0x538) (o2 := 0x540) (n1 := 8) (n2 := 16),
    merge_uninit_off (o1 := 0x530) (o2 := 0x538) (n1 := 8) (n2 := 24),
    merge_uninit_off (o1 := 0x528) (o2 := 0x530) (n1 := 8) (n2 := 32),
    merge_uninit_off (o1 := 0x520) (o2 := 0x528) (n1 := 8) (n2 := 40),
    merge_uninit_off (o1 := 0x518) (o2 := 0x520) (n1 := 8) (n2 := 48),
    merge_uninit_off (o1 := 0x510) (o2 := 0x518) (n1 := 8) (n2 := 56),
    merge_uninit_off (o1 := 0x508) (o2 := 0x510) (n1 := 8) (n2 := 64),
    merge_uninit_off (o1 := 0x500) (o2 := 0x508) (n1 := 8) (n2 := 72)]
  exact Entails.rfl

theorem pack_ekSentSlots {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sp0 dstRk dstMk ptrDk : BitVec 64)
    (a : ProtoAuthenticator) (u : V1State.Unchunked.EkSent) (capDk : Nat)
    (vdk : VecProps ptrDk u.dk capDk) (hsp0_bnd : sp0.toNat + 0x980 ≤ 2 ^ 64) :
    (EkSentSlots sp0 dstRk dstMk ptrDk a u capDk ∗
      ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m ptrDk u.dk capDk) ⊢
      UnchunkedEkSentOwn (F := F) m.Block (sp0 + 0x500#64) .full
        { epoch := u.epoch, auth := Authenticator.fromPb a, dk := u.dk } := by
  have h500_50 : (sp0 + 0x500#64).toNat + 0x50 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h500_48 : (sp0 + 0x500#64).toNat + 48 ≤ 2 ^ 64 := by omega
  have h500_24 : (sp0 + 0x500#64).toNat + 24 ≤ 2 ^ 64 := by omega
  have h518_24 : (sp0 + 0x518#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h530_24 : (sp0 + 0x530#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hrk := pack_cloned_byteVec m (sp0 + 0x500#64) dstRk a.rootKey h500_24
  have hmk := pack_cloned_byteVec m (sp0 + 0x518#64) dstMk a.macKey h518_24
  have hdk := pack_byteVec_hdr m (sp0 + 0x530#64) u.dk capDk ptrDk h530_24
    vdk.hle vdk.hc63 vdk.hne vdk.hbnd
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrk hmk hdk
  dsimp only [EkSentSlots, IteBuf, UnchunkedEkSentOwn, AuthenticatorOwn, Authenticator.fromPb]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sep_rw [hrk]; sep_rw [hmk]; sep_rw [hdk]
  refine Entails.trans (show _ ⊢
    ((SpqrByteVecOwn m.Block (sp0 + 0x500#64) .full a.rootKey ∗
        SpqrByteVecOwn m.Block (sp0 + 0x518#64) .full a.macKey) ∗
      SpqrByteVecOwn m.Block (sp0 + 0x530#64) .full u.dk ∗
      ptsToU64 (sp0 + 0x548#64) .full u.epoch) by sep_perm) ?_
  exact pure_sepConj_intro_left h500_50 (sepConj_mono_left _ (pure_sepConj_intro_left h500_48 Entails.rfl))

/-! ## 2. Mid & Late Error Cleanups (`0x2268..0x22d8`, `0x2ac8..0x2bac`) -/

private theorem arm2_err_22b8 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.HeaderSent} {u : V1State.Unchunked.EkSent}
    {a : ProtoAuthenticator} {src48 src32 : List (BitVec 8)} {pa0 sa0 : Nat}
    (ae : Arm2AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 src32 pa0 sa0)
    (rb : MachineRegs) (ptrDk w22 : BitVec 64) (capDk pa sa : Nat)
    (vdk : VecProps ptrDk u.dk capDk)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx22 : rb.x22 = w22) (hx26 : rb.x26 = BitVec.ofNat 64 capDk)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x22b8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0xe0 ∗ ptsToU64 (sp0 + 0xe0#64) .full ptrDk ∗
        ptsToUninit (sp0 + 0xe8#64) 0x330 ∗
        ptsToU64 (sp0 + 0x418#64) .full w22 ∗ ptsTo (sp0 + 0x420#64) .full src32 ∗
        ptsToUninit (sp0 + 0x440#64) 0x4d0 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        (if capDk = 0 then emp else ptsToUninit ptrDk capDk ∗ m.Block ptrDk capDk) ∗
        OptDecHeap m.Block v.receivingCt1 w22 src32 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (Arm2Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only
  let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have hsub : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hven := ae.env.hpl.ven_states_from_pb 0x22c8 (by decide)
  have hcDk63 := vdk.hc63; have _hptrDk_ne := vdk.hne
  suffices h22cc : ∀ rbM : MachineRegs,
      CsStatesFrame rb0 rbM → rbM.sp = rb0.sp - 0x980#64 →
      rbM.x19 = sretPtr → rbM.x22 = w22 →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x22cc#64)
        (ctx ∗ regsOwn rbM ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
          ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0x418 ∗
          ptsToU64 ((rb0.sp - 0x980#64) + 0x418#64) .full w22 ∗
          ptsTo ((rb0.sp - 0x980#64) + 0x420#64) .full src32 ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0x440#64) 0x4d0 ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
          StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
          OptDecHeap m.Block v.receivingCt1 w22 src32 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
        (Arm2Goal deps rb0 pbPtr sretPtr pb pa0 sa0) by
    have hrb : rb = { rb with sp := sp0, x19 := sretPtr, x22 := w22, x26 := BitVec.ofNat 64 capDk } := by
      cases rb; dsimp only [sp0] at hsp hx19 hx22 hx26 ⊢; rw [hsp, hx19, hx22, hx26]
    conv in regsOwn _ => rw [hrb]
    dsimp only [sp0] at *
    sym_steps to 0x22b8; sym_branch hbr
    · have hc0 : capDk = 0 := cbz_zero_of_lt hcDk63 hbr
      subst hc0; simp only [↓reduceIte, emp_sepConj]
      refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xe0#64) ptrDk) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xe0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xe8 0x330 (by decide) (by sep_frame; exact Entails.rfl) ?_
      exact jump_join (h22cc _ (csStatesFrame_step hcsF _) rfl rfl rfl) (by sep_perm)
    · have hc_ne : capDk ≠ 0 := cbz_ne_zero hbr
      simp only [hc_ne, ↓reduceIte]; sym_steps to 0x22c8
      sym_call (dealloc_no_refund_ok deps ptrDk capDk pa sa)
      have hcs_d := ‹CalleeSavedPreserved _ _›
      refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xe0#64) ptrDk) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xe0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xe8 0x330 (by decide) (by sep_frame; exact Entails.rfl) ?_
      exact jump_join (h22cc _ (csStatesFrame_after_call (csStatesFrame_step hcsF _) hcs_d) rfl rfl rfl) (by sep_perm)
  intro rbM hcsM hspM hx19M hx22M
  have hrbM : rbM = { rbM with sp := rb0.sp - 0x980#64, x19 := sretPtr, x22 := w22 } := by
    cases rbM; subst hspM hx19M hx22M; rfl
  conv in regsOwn _ => rw [hrbM]
  have h32 := ae.h32
  rcases hdec : v.receivingCt1 with _ | dpb
  · dsimp only [OptDecHeap]
    refine Reaches.mono_pre (show _ ⊢ ⌜w22 = vecNoneNicheWord⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun hw22 => ?_)
    subst hw22
    sym_steps to 0x11b4
    refine reaches_bupd_in
      (forget_optNiche_none ((rb0.sp - 0x980#64) + 0x418#64) vecNoneNicheWord src32 0x28 (by decide) (by omega))
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x418 0x28 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x440 0x4d0 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm2_err_11b4 ae.env _ .stateDecode pa sa herr (Or.inl ⟨rfl, rfl⟩)
        (csStatesFrame_step hcsM _) rfl rfl hpa hsa)
      (by sep_perm)
  · refine reaches_rw_in (optDec_some_pure m.Block dpb w22 src32) (by sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre
      (show _ ⊢ ⌜∃ cap0 : Nat, cap0 < 2 ^ 63 ∧ w22 = BitVec.ofNat 64 cap0 ∧
          word32OfBytesLE (readSlice src32 16 4) 0 = dpb.ptsNeeded⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨cap0, hc0, hw22, _⟩ => ?_)
    subst hw22
    sym_steps to 0x22d4; sym_branch hcond
    · exact jump_join (arm2_err_1164 ae.env _ .stateDecode dpb (BitVec.ofNat 64 cap0) src32 pa sa herr
          (Or.inl ⟨rfl, rfl⟩) h32 (csStatesFrame_step hcsM _) rfl rfl rfl hpa hsa)
        (by sep_perm)
    · exfalso
      have heq : BitVec.ofNat 64 cap0 + 1#64 = 0#64 := by simpa using hcond
      exact ofNat64_ne_nicheMinus1 hc0 ((cmn_minus1_iff _).mp heq)

theorem arm2_err_2294 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.HeaderSent} {u : V1State.Unchunked.EkSent}
    {a : ProtoAuthenticator} {src48 src32 : List (BitVec 8)} {pa0 sa0 : Nat}
    (ae : Arm2AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 src32 pa0 sa0)
    (rb : MachineRegs) (dstRk dstMk ptrDk w22 : BitVec 64) (capDk pa sa : Nat)
    (vdk : VecProps ptrDk u.dk capDk)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx0 : rb.x0 = dstMk) (hx1 : rb.x1 = BitVec.ofNat 64 a.rootKey.length)
    (hx19 : rb.x19 = sretPtr) (hx22 : rb.x22 = w22)
    (hx23 : rb.x23 = BitVec.ofNat 64 a.macKey.length)
    (hx26 : rb.x26 = BitVec.ofNat 64 capDk)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2294#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        LowAuthSlots sp0 dstMk ptrDk a u ∗
        ptsToUninit (sp0 + 0xe8#64) 0x330 ∗
        ptsToU64 (sp0 + 0x418#64) .full w22 ∗ ptsTo (sp0 + 0x420#64) .full src32 ∗
        ptsToUninit (sp0 + 0x440#64) 0xc0 ∗
        EkSentSlots sp0 dstRk dstMk ptrDk a u capDk ∗
        ptsToUninit (sp0 + 0x550#64) 0x3c0 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        IteBuf m ptrDk u.dk capDk ∗
        OptDecHeap m.Block v.receivingCt1 w22 src32 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (Arm2Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [LowAuthSlots, IteBuf]
  let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have hsub : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hvena0 := ae.env.hpl.ven_states_from_pb 0x22a0 (by decide)
  have _hvenb4 := ae.env.hpl.ven_states_from_pb 0x22b4 (by decide)
  refine reaches_bupd_in (reclaim_clonedVecBuf m dstRk a.rootKey) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre
    (show _ ⊢ ⌜dstRk ≠ 0#64 ∧ dstRk.toNat + a.rootKey.length ≤ 2 ^ 64 ∧ a.rootKey.length < 2 ^ 63⌝ ∗ _
      by sep_frame; exact Entails.rfl)
    (Reaches.pure_left fun ⟨hdstRk_ne, _, hrk63⟩ => ?_)
  refine reaches_bupd_in (reclaim_clonedVecBuf m dstMk a.macKey) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre
    (show _ ⊢ ⌜dstMk ≠ 0#64 ∧ dstMk.toNat + a.macKey.length ≤ 2 ^ 64 ∧ a.macKey.length < 2 ^ 63⌝ ∗ _
      by sep_frame; exact Entails.rfl)
    (Reaches.pure_left fun ⟨hdstMk_ne, _, hmk63⟩ => ?_)
  refine reaches_bupd_in (reclaim_ite_buf m ptrDk u.dk capDk vdk.hle (by have := vdk.hc63; omega))
    (by sep_frame; exact Entails.rfl) ?_
  suffices h22a8 : ∀ rbM : MachineRegs,
      CsStatesFrame rb0 rbM → rbM.sp = rb0.sp - 0x980#64 →
      rbM.x0 = dstMk → rbM.x19 = sretPtr → rbM.x22 = w22 →
      rbM.x23 = BitVec.ofNat 64 a.macKey.length → rbM.x26 = BitVec.ofNat 64 capDk →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x22a8#64)
        (ctx ∗ regsOwn rbM ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
          ptsToUninit sretPtr 0x3a0 ∗
          LowAuthSlots (rb0.sp - 0x980#64) dstMk ptrDk a u ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0xe8#64) 0x330 ∗
          ptsToU64 ((rb0.sp - 0x980#64) + 0x418#64) .full w22 ∗
          ptsTo ((rb0.sp - 0x980#64) + 0x420#64) .full src32 ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0x440#64) 0xc0 ∗
          EkSentSlots (rb0.sp - 0x980#64) dstRk dstMk ptrDk a u capDk ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0x550#64) 0x3c0 ∗
          StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
          (if a.macKey.length = 0 then emp else ptsToUninit dstMk a.macKey.length ∗ m.Block dstMk a.macKey.length) ∗
          (if capDk = 0 then emp else ptsToUninit ptrDk capDk ∗ m.Block ptrDk capDk) ∗
          OptDecHeap m.Block v.receivingCt1 w22 src32 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
        (Arm2Goal deps rb0 pbPtr sretPtr pb pa0 sa0) by
    have hrb : rb =
        { rb with
          sp := sp0, x0 := dstMk, x1 := BitVec.ofNat 64 a.rootKey.length, x19 := sretPtr,
          x22 := w22, x23 := BitVec.ofNat 64 a.macKey.length, x26 := BitVec.ofNat 64 capDk } := by
      cases rb; dsimp only [sp0] at hsp hx0 hx1 hx19 hx22 hx23 hx26 ⊢
      rw [hsp, hx0, hx1, hx19, hx22, hx23, hx26]
    conv in regsOwn _ => rw [hrb]
    dsimp only [sp0, EkSentSlots] at *
    sym_steps to 0x2294; sym_branch hrk_br
    · have hrk0 : a.rootKey.length = 0 := cbz_zero_of_lt hrk63 hrk_br
      simp only [hrk0, ↓reduceIte, emp_sepConj]
      exact jump_join (h22a8 _ (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl)
        (by dsimp only [LowAuthSlots, EkSentSlots]; simp only [hrk0]; sep_perm)
    · have hrk_ne : a.rootKey.length ≠ 0 := cbz_ne_zero hrk_br
      simp only [hrk_ne, ↓reduceIte]
      sym_steps to 0x22a0
      sym_call (dealloc_no_refund_ok deps dstRk a.rootKey.length pa sa)
      have hcs_d := ‹CalleeSavedPreserved _ _›
      sym_steps to 0x22a8
      exact jump_join (h22a8 _ (csStatesFrame_step (csStatesFrame_after_call (csStatesFrame_step hcsF _) hcs_d) _)
          rfl rfl rfl rfl rfl rfl)
        (by dsimp only [LowAuthSlots, EkSentSlots]; sep_perm)
  intro rbM hcsM hspM hx0M hx19M hx22M hx23M hx26M
  have hrbM : rbM =
      { rbM with
        sp := rb0.sp - 0x980#64, x0 := dstMk, x19 := sretPtr, x22 := w22,
        x23 := BitVec.ofNat 64 a.macKey.length, x26 := BitVec.ofNat 64 capDk } := by
    cases rbM; subst hspM hx0M hx19M hx22M hx23M hx26M; rfl
  conv in regsOwn _ => rw [hrbM]
  dsimp only [LowAuthSlots]
  refine reaches_bupd_in (forget_ekSentSlots (rb0.sp - 0x980#64) dstRk dstMk ptrDk a u capDk) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xa0#64) (BitVec.ofNat 64 u.dk.length)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xc8#64) (BitVec.ofNat 64 a.rootKey.length)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xd0#64) dstMk) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x918#64) (BitVec.ofNat 64 a.macKey.length)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xa0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xa8 0x20 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xc8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xd0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xd8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x440#64) 0xc0 0x50 (by decide) (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x440#64) 0x110 0x3c0 (by decide) (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x22a8; sym_branch hmk_br
  · have hmk0 : a.macKey.length = 0 := cbz_zero_of_lt hmk63 hmk_br
    simp only [hmk0, ↓reduceIte, emp_sepConj]
    exact jump_join (arm2_err_22b8 ae _ ptrDk w22 capDk pa sa vdk herr (csStatesFrame_step hcsM _) rfl rfl rfl rfl hpa hsa) (by sep_perm)
  · have hmk_ne : a.macKey.length ≠ 0 := cbz_ne_zero hmk_br
    simp only [hmk_ne, ↓reduceIte]; sym_steps to 0x22b4
    sym_call (dealloc_no_refund_ok deps dstMk a.macKey.length pa sa)
    have hcs_d := ‹CalleeSavedPreserved _ _›
    exact jump_join (arm2_err_22b8 ae _ ptrDk w22 capDk pa sa vdk herr (csStatesFrame_after_call (csStatesFrame_step hcsM _) hcs_d) rfl rfl rfl rfl hpa hsa) (by sep_perm)

theorem arm2_err_2268 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.HeaderSent} {u : V1State.Unchunked.EkSent}
    {a : ProtoAuthenticator} {src48 src32 : List (BitVec 8)} {pa0 sa0 : Nat}
    (ae : Arm2AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 src32 pa0 sa0)
    (rb : MachineRegs) (dstRk dstMk ptrDk w22 : BitVec 64) (capDk pa sa : Nat)
    (vdk : VecProps ptrDk u.dk capDk)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx22 : rb.x22 = w22)
    (hx26 : rb.x26 = BitVec.ofNat 64 capDk)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2268#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        LowAuthSlots sp0 dstMk ptrDk a u ∗
        ptsToUninit (sp0 + 0xe8#64) 0x330 ∗
        ptsToU64 (sp0 + 0x418#64) .full w22 ∗ ptsTo (sp0 + 0x420#64) .full src32 ∗
        ptsToUninit (sp0 + 0x440#64) 0xc0 ∗
        EkSentSlots sp0 dstRk dstMk ptrDk a u capDk ∗
        ptsToUninit (sp0 + 0x550#64) 0x3c0 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        IteBuf m ptrDk u.dk capDk ∗
        OptDecHeap m.Block v.receivingCt1 w22 src32 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (Arm2Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [LowAuthSlots, IteBuf]
  let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have h920_sub : (sp0 + 0x920#64) - 8#64 = sp0 + 0x918#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hsub : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hven78 := ae.env.hpl.ven_states_from_pb 0x2278 (by decide)
  have _hvenb4 := ae.env.hpl.ven_states_from_pb 0x22b4 (by decide)
  refine reaches_bupd_in (reclaim_clonedVecBuf m dstRk a.rootKey) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre
    (show _ ⊢ ⌜dstRk ≠ 0#64 ∧ dstRk.toNat + a.rootKey.length ≤ 2 ^ 64 ∧ a.rootKey.length < 2 ^ 63⌝ ∗ _
      by sep_frame; exact Entails.rfl)
    (Reaches.pure_left fun ⟨hdstRk_ne, _, hrk63⟩ => ?_)
  refine reaches_bupd_in (reclaim_clonedVecBuf m dstMk a.macKey) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre
    (show _ ⊢ ⌜dstMk ≠ 0#64 ∧ dstMk.toNat + a.macKey.length ≤ 2 ^ 64 ∧ a.macKey.length < 2 ^ 63⌝ ∗ _
      by sep_frame; exact Entails.rfl)
    (Reaches.pure_left fun ⟨hdstMk_ne, _, hmk63⟩ => ?_)
  refine reaches_bupd_in (reclaim_ite_buf m ptrDk u.dk capDk vdk.hle (by have := vdk.hc63; omega))
    (by sep_frame; exact Entails.rfl) ?_
  suffices h227c : ∀ rbM : MachineRegs,
      CsStatesFrame rb0 rbM → rbM.sp = rb0.sp - 0x980#64 →
      rbM.x19 = sretPtr → rbM.x22 = w22 → rbM.x26 = BitVec.ofNat 64 capDk →
      rbM.x29 = (rb0.sp - 0x980#64) + 0x920#64 →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x227c#64)
        (ctx ∗ regsOwn rbM ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
          ptsToUninit sretPtr 0x3a0 ∗
          LowAuthSlots (rb0.sp - 0x980#64) dstMk ptrDk a u ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0xe8#64) 0x330 ∗
          ptsToU64 ((rb0.sp - 0x980#64) + 0x418#64) .full w22 ∗
          ptsTo ((rb0.sp - 0x980#64) + 0x420#64) .full src32 ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0x440#64) 0xc0 ∗
          EkSentSlots (rb0.sp - 0x980#64) dstRk dstMk ptrDk a u capDk ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0x550#64) 0x3c0 ∗
          StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
          (if a.macKey.length = 0 then emp else ptsToUninit dstMk a.macKey.length ∗ m.Block dstMk a.macKey.length) ∗
          (if capDk = 0 then emp else ptsToUninit ptrDk capDk ∗ m.Block ptrDk capDk) ∗
          OptDecHeap m.Block v.receivingCt1 w22 src32 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
        (Arm2Goal deps rb0 pbPtr sretPtr pb pa0 sa0) by
    have hrb : rb =
        { rb with sp := sp0, x19 := sretPtr, x22 := w22, x26 := BitVec.ofNat 64 capDk,
                  x29 := sp0 + 0x920#64 } := by
      cases rb; dsimp only [sp0] at hsp hx19 hx22 hx26 hx29 ⊢; rw [hsp, hx19, hx22, hx26, hx29]
    conv in regsOwn _ => rw [hrb]
    dsimp only [sp0, EkSentSlots] at *
    sym_steps to 0x226c; sym_branch hrk_br
    · have hrk0 : a.rootKey.length = 0 := cbz_zero_of_lt hrk63 hrk_br
      simp only [hrk0, ↓reduceIte, emp_sepConj]
      exact jump_join (h227c _ (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl)
        (by dsimp only [LowAuthSlots, EkSentSlots]; simp only [hrk0]; sep_perm)
    · have hrk_ne : a.rootKey.length ≠ 0 := cbz_ne_zero hrk_br
      simp only [hrk_ne, ↓reduceIte]
      sym_steps to 0x2278
      sym_call (dealloc_no_refund_ok deps dstRk a.rootKey.length pa sa)
      have hcs_d := ‹CalleeSavedPreserved _ _›
      exact jump_join (h227c _ (csStatesFrame_after_call (csStatesFrame_step hcsF _) hcs_d)
          rfl rfl rfl rfl rfl)
        (by dsimp only [LowAuthSlots, EkSentSlots]; sep_perm)
  intro rbM hcsM hspM hx19M hx22M hx26M hx29M
  have hrbM : rbM =
      { rbM with
        sp := rb0.sp - 0x980#64, x19 := sretPtr, x22 := w22,
        x26 := BitVec.ofNat 64 capDk, x29 := (rb0.sp - 0x980#64) + 0x920#64 } := by
    cases rbM; subst hspM hx19M hx22M hx26M hx29M; rfl
  conv in regsOwn _ => rw [hrbM]
  dsimp only [LowAuthSlots]; dsimp only [sp0] at h920_sub
  refine reaches_bupd_in (forget_ekSentSlots (rb0.sp - 0x980#64) dstRk dstMk ptrDk a u capDk) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xa0#64) (BitVec.ofNat 64 u.dk.length)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xc8#64) (BitVec.ofNat 64 a.rootKey.length)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xa0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xa8 0x20 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xc8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x440#64) 0xc0 0x50 (by decide) (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x440#64) 0x110 0x3c0 (by decide) (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x2280; sym_branch hmk_br
  · have hmk0 : a.macKey.length = 0 := cbz_zero_of_lt hmk63 hmk_br
    simp only [hmk0, ↓reduceIte, emp_sepConj]
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xd0#64) dstMk) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x918#64) 0#64) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xd0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xd8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm2_err_22b8 ae _ ptrDk w22 capDk pa sa vdk herr (csStatesFrame_step hcsM _) rfl rfl rfl rfl hpa hsa) (by sep_perm)
  · have hmk_ne : a.macKey.length ≠ 0 := cbz_ne_zero hmk_br
    simp only [hmk_ne, ↓reduceIte]; sym_steps to 0x22b4
    sym_call (dealloc_no_refund_ok deps dstMk a.macKey.length pa sa)
    have hcs_d := ‹CalleeSavedPreserved _ _›
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xd0#64) dstMk) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x918#64) (BitVec.ofNat 64 a.macKey.length)) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xd0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xd8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm2_err_22b8 ae _ ptrDk w22 capDk pa sa vdk herr (csStatesFrame_after_call (csStatesFrame_step hcsM _) hcs_d) rfl rfl rfl rfl hpa hsa) (by sep_perm)

private theorem arm2_err_2afc {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.HeaderSent} {u : V1State.Unchunked.EkSent}
    {a : ProtoAuthenticator} {src48 src32 : List (BitVec 8)} {pa0 sa0 : Nat}
    (ae : Arm2AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 src32 pa0 sa0)
    (rb : MachineRegs) (ptrDk : BitVec 64) (capDk pa1 sa : Nat)
    (vdk : VecProps ptrDk u.dk capDk)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = ptrDk) (hx26 : rb.x26 = BitVec.ofNat 64 capDk)
    (hpa1 : pa0 - statesFromPbPhysNeed deps pb ≤ pa1)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2afc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        (if capDk = 0 then emp else ptsToUninit ptrDk capDk ∗ m.Block ptrDk capDk) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa1 sa)
      (Arm2Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have hsub : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hven0c := ae.env.hpl.ven_states_from_pb 0x2b0c (by decide)
  have hcDk63 := vdk.hc63; have _hptrDk_ne := vdk.hne
  have hrb : rb =
      { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr, x20 := ptrDk, x26 := BitVec.ofNat 64 capDk } := by
    cases rb; subst hsp hx19 hx20 hx26; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x2afc; sym_branch hdk_br
  · have hc0 : capDk = 0 := cbz_zero_of_lt hcDk63 hdk_br
    subst hc0; simp only [↓reduceIte, emp_sepConj]
    sym_steps to 0x11b4
    exact jump_join (arm2_err_11b4 ae.env _ .stateDecode pa1 sa herr (Or.inl ⟨rfl, rfl⟩)
        (csStatesFrame_step hcsF _) rfl rfl hpa1 hsa)
      (by sep_perm)
  · have hc_ne : capDk ≠ 0 := cbz_ne_zero hdk_br
    simp only [hc_ne, ↓reduceIte]
    sym_steps to 0x2b0c
    sym_call (dealloc_no_refund_ok deps ptrDk capDk pa1 sa)
    have hcs_d := ‹CalleeSavedPreserved _ _›
    sym_steps to 0x11b4
    exact jump_join (arm2_err_11b4 ae.env _ .stateDecode pa1 sa herr (Or.inl ⟨rfl, rfl⟩)
        (csStatesFrame_step (csStatesFrame_after_call (csStatesFrame_step hcsF _) hcs_d) _)
        rfl rfl hpa1 hsa)
      (by sep_perm)

private theorem reclaim_mk_to_2afc (sp0 wD0 wE0 w918 : BitVec 64) :
    (ptsToUninit sp0 0xd0 ∗ ptsToU64 (sp0 + 0xd0#64) .full wD0 ∗
      ptsToUninit (sp0 + 0xd8#64) 8 ∗ ptsToU64 (sp0 + 0xe0#64) .full wE0 ∗
      ptsToUninit (sp0 + 0xe8#64) 0x828 ∗ ptsToU64 (sp0 + 0x918#64) .full w918) ⊢
    |==> (ptsToUninit sp0 0x910 ∗ ptsToUninit (sp0 + 0x918#64) 8) := by
  refine Entails.trans
    (bupd_sep (Carbon.bupd_intro _) (bupd_sep (forget_u64 _ _)
      (bupd_sep (Carbon.bupd_intro _) (bupd_sep (forget_u64 _ _)
        (bupd_sep (Carbon.bupd_intro _) (forget_u64 _ _))))))
    (Carbon.bupd_mono ?_)
  simp only [← sepConj_assoc]
  rw [← ptsToUninit_add (addr := sp0) (m := 0xd0) (n := 8) (by decide),
    ← ptsToUninit_add (addr := sp0) (m := 0xd8) (n := 8) (by decide),
    ← ptsToUninit_add (addr := sp0) (m := 0xe0) (n := 8) (by decide),
    ← ptsToUninit_add (addr := sp0) (m := 0xe8) (n := 0x828) (by decide)]
  exact Entails.rfl

private theorem arm2_err_2ae4 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.HeaderSent} {u : V1State.Unchunked.EkSent}
    {a : ProtoAuthenticator} {src48 src32 : List (BitVec 8)} {pa0 sa0 : Nat}
    (ae : Arm2AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 src32 pa0 sa0)
    (rb : MachineRegs) (dstMk ptrDk : BitVec 64) (capDk pa1 sa : Nat)
    (vdk : VecProps ptrDk u.dk capDk)
    (hdstMk_ne : dstMk ≠ 0#64) (hmk63 : a.macKey.length < 2 ^ 63)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx26 : rb.x26 = BitVec.ofNat 64 capDk)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa1 : pa0 - statesFromPbPhysNeed deps pb ≤ pa1)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2ae4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0xd0 ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 0xd0#64) .full dstMk ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0xd8#64) 8 ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 0xe0#64) .full ptrDk ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0xe8#64) 0x828 ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 0x918#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        (if a.macKey.length = 0 then emp else ptsToUninit dstMk a.macKey.length ∗ m.Block dstMk a.macKey.length) ∗
        (if capDk = 0 then emp else ptsToUninit ptrDk capDk ∗ m.Block ptrDk capDk) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa1 sa)
      (Arm2Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have h920_sub : ((rb0.sp - 0x980#64) + 0x920#64) - 8#64 = (rb0.sp - 0x980#64) + 0x918#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hsub : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hvenf8 := ae.env.hpl.ven_states_from_pb 0x2af8 (by decide)
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr, x26 := BitVec.ofNat 64 capDk,
                            x29 := (rb0.sp - 0x980#64) + 0x920#64 } := by
    cases rb; subst hsp hx19 hx26 hx29; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x2aec; sym_branch hmk_br
  · have hmk0 : a.macKey.length = 0 := cbz_zero_of_lt hmk63 hmk_br
    simp only [hmk0, ↓reduceIte, emp_sepConj]
    refine reaches_bupd_in (reclaim_mk_to_2afc (rb0.sp - 0x980#64) dstMk ptrDk 0#64) (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm2_err_2afc ae _ ptrDk capDk pa1 sa vdk herr (csStatesFrame_step hcsF _) rfl rfl rfl rfl hpa1 hsa) (by sep_perm)
  · have hmk_ne : a.macKey.length ≠ 0 := cbz_ne_zero hmk_br
    simp only [hmk_ne, ↓reduceIte]; sym_steps to 0x2af8
    sym_call (dealloc_no_refund_ok deps dstMk a.macKey.length pa1 sa)
    have hcs_d := ‹CalleeSavedPreserved _ _›
    refine reaches_bupd_in (reclaim_mk_to_2afc (rb0.sp - 0x980#64) dstMk ptrDk (BitVec.ofNat 64 a.macKey.length)) (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm2_err_2afc ae _ ptrDk capDk pa1 sa vdk herr (csStatesFrame_after_call (csStatesFrame_step hcsF _) hcs_d) rfl rfl rfl rfl hpa1 hsa) (by sep_perm)

private theorem reclaim_enc_tail_2ac8 (sp0 w580 : BitVec 64) (idx : BitVec 32)
    (pad4 : List (BitVec 8)) (hpad4 : pad4.length = 4) :
    (ptsToUninit (sp0 + 0x550#64) 0x30 ∗ ptsToU64 (sp0 + 0x580#64) .full w580 ∗
      ptsToUninit (sp0 + 0x588#64) 0x180 ∗ ptsToU32 (sp0 + 0x708#64) .full idx ∗
      ptsTo (sp0 + 0x70c#64) .full pad4 ∗ ptsToUninit (sp0 + 0x710#64) 0x200) ⊢
    |==> ptsToUninit (sp0 + 0x550#64) 0x3c0 := by
  have hp4 : ptsTo (sp0 + 0x70c#64) .full pad4 ⊢ |==> ptsToUninit (sp0 + 0x70c#64) 4 := by
    simpa [hpad4] using ptsTo_uninit_of_full (sp0 + 0x70c#64) pad4
  have hi4 : ptsToU32 (sp0 + 0x708#64) .full idx ⊢ |==> ptsToUninit (sp0 + 0x708#64) 4 :=
    ptsTo_uninit_of_full (sp0 + 0x708#64) (leBytes32 idx)
  refine Entails.trans
    (bupd_sep (Carbon.bupd_intro _) (bupd_sep (forget_u64 _ _)
      (bupd_sep (Carbon.bupd_intro _) (bupd_sep hi4 (bupd_sep hp4 (Carbon.bupd_intro _))))))
    (Carbon.bupd_mono ?_)
  rw [merge_uninit_off (base := sp0) (o1 := 0x70c) (o2 := 0x710) (n1 := 4) (n2 := 0x200),
    merge_uninit_off (base := sp0) (o1 := 0x708) (o2 := 0x70c) (n1 := 4) (n2 := 0x204),
    merge_uninit_off (base := sp0) (o1 := 0x588) (o2 := 0x708) (n1 := 0x180) (n2 := 0x208),
    merge_uninit_off (base := sp0) (o1 := 0x580) (o2 := 0x588) (n1 := 8) (n2 := 0x388),
    merge_uninit_off (base := sp0) (o1 := 0x550) (o2 := 0x580) (n1 := 0x30) (n2 := 0x390)]
  exact Entails.rfl

private theorem reclaim_rk_to_2ae4 (sp0 wA0 wC8 dstRk dstMk ptrDk : BitVec 64)
    (a : ProtoAuthenticator) (u : V1State.Unchunked.EkSent) (capDk : Nat) :
    (ptsToUninit sp0 0xa0 ∗ ptsToU64 (sp0 + 0xa0#64) .full wA0 ∗
      ptsToUninit (sp0 + 0xa8#64) 0x20 ∗ ptsToU64 (sp0 + 0xc8#64) .full wC8 ∗
      ptsToUninit (sp0 + 0xe8#64) 0x418 ∗ EkSentSlots sp0 dstRk dstMk ptrDk a u capDk ∗
      ptsToUninit (sp0 + 0x550#64) 0x3c0) ⊢
    |==> (ptsToUninit sp0 0xd0 ∗ ptsToUninit (sp0 + 0xe8#64) 0x828) := by
  refine Entails.trans
    (bupd_sep (Carbon.bupd_intro _) (bupd_sep (forget_u64 _ _)
      (bupd_sep (Carbon.bupd_intro _) (bupd_sep (forget_u64 _ _)
        (bupd_sep (Carbon.bupd_intro _)
          (bupd_sep (forget_ekSentSlots sp0 dstRk dstMk ptrDk a u capDk) (Carbon.bupd_intro _)))))))
    (Carbon.bupd_mono ?_)
  rw [merge_uninit_off (base := sp0) (o1 := 0x500) (o2 := 0x550) (n1 := 0x50) (n2 := 0x3c0),
    merge_uninit_off (base := sp0) (o1 := 0xe8) (o2 := 0x500) (n1 := 0x418) (n2 := 0x410)]
  simp only [Nat.reduceAdd, ← sepConj_assoc]
  rw [← ptsToUninit_add (addr := sp0) (m := 0xa0) (n := 8) (by decide),
    ← ptsToUninit_add (addr := sp0) (m := 0xa8) (n := 0x20) (by decide),
    ← ptsToUninit_add (addr := sp0) (m := 0xc8) (n := 8) (by decide)]
  exact Entails.rfl

theorem arm2_err_2ac8 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.HeaderSent} {u : V1State.Unchunked.EkSent}
    {a : ProtoAuthenticator} {src48 src32 : List (BitVec 8)} {pa0 sa0 : Nat}
    (ae : Arm2AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 src32 pa0 sa0)
    (rb : MachineRegs) (dstRk dstMk ptrDk : BitVec 64) (capDk : Nat)
    (enc : PolyEncoder) (core388 pad4 : List (BitVec 8)) (pa sa : Nat)
    (vdk : VecProps ptrDk u.dk capDk)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcore : core388.length = 388) (hpad4 : pad4.length = 4)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx23 : rb.x23 = (rb0.sp - 0x980#64) + 0x580#64)
    (hx26 : rb.x26 = BitVec.ofNat 64 capDk)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2ac8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        LowAuthSlots sp0 dstMk ptrDk a u ∗ ptsToUninit (sp0 + 0xe8#64) 0x418 ∗
        EkSentSlots sp0 dstRk dstMk ptrDk a u capDk ∗ ptsToUninit (sp0 + 0x550#64) 0x30 ∗
        ptsToU64 (sp0 + 0x580#64) .full (polyEncTag64 enc) ∗
        ptsTo (sp0 + 0x588#64) .full core388 ∗ ptsTo (sp0 + 0x70c#64) .full pad4 ∗
        ptsToUninit (sp0 + 0x710#64) 0x200 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        PolyEncCoreHeap m.Block enc core388 ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        IteBuf m ptrDk u.dk capDk ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (Arm2Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [LowAuthSlots, IteBuf]
  let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16; have hsp0_bnd := ae.env.hb.sp0_bound
  have h588_bnd : (sp0 + 0x588#64).toNat + 0x184 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hsn_p16 : deps.dropPoly16SN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have hsub : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hvencc := ae.env.hpl.ven_states_from_pb 0x2acc (by decide)
  have _hvene0 := ae.env.hpl.ven_states_from_pb 0x2ae0 (by decide)
  have hex := extract_polySlice_from_core388 m.Block (sp0 + 0x588#64) enc core388 h588_bnd hcore
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hex
  refine reaches_rw_in hex (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (show _ ⊢ ⌜(polyEncPolys enc).length = 16⌝ ∗ _ by sep_frame; exact Entails.rfl) (Reaches.pure_left fun h16 => ?_)
  refine reaches_bupd_in (reclaim_clonedVecBuf m dstRk a.rootKey) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (show _ ⊢ ⌜dstRk ≠ 0#64 ∧ dstRk.toNat + a.rootKey.length ≤ 2 ^ 64 ∧ a.rootKey.length < 2 ^ 63⌝ ∗ _ by sep_frame; exact Entails.rfl)
    (Reaches.pure_left fun ⟨hdstRk_ne, _, hrk63⟩ => ?_)
  refine reaches_bupd_in (reclaim_clonedVecBuf m dstMk a.macKey) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (show _ ⊢ ⌜dstMk ≠ 0#64 ∧ dstMk.toNat + a.macKey.length ≤ 2 ^ 64 ∧ a.macKey.length < 2 ^ 63⌝ ∗ _ by sep_frame; exact Entails.rfl)
    (Reaches.pure_left fun ⟨hdstMk_ne, _, hmk63⟩ => ?_)
  refine reaches_bupd_in (reclaim_ite_buf m ptrDk u.dk capDk vdk.hle (by have := vdk.hc63; omega)) (by sep_frame; exact Entails.rfl) ?_
  have hrb : rb = { rb with sp := sp0, x19 := sretPtr, x23 := sp0 + 0x580#64,
                            x26 := BitVec.ofNat 64 capDk, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx23 hx26 hx29 ⊢; rw [hsp, hx19, hx23, hx26, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_steps to 0x2acc
  sym_call (deps.drop_poly16_polys_ok ((rb0.sp - 0x980#64) + 0x588#64) (polyEncPolys enc) pa sa h16)
  have hcs0 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun pa1 => Reaches.mono_pre
    (show _ ⊢ ⌜pa ≤ pa1⌝ ∗ _ by sep_frame; exact Entails.rfl)
    (Reaches.pure_left fun hpa1 => ?_)
  refine reaches_bupd_in (reclaim_enc_tail_2ac8 (rb0.sp - 0x980#64) (polyEncTag64 enc) enc.idx pad4 hpad4)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [EkSentSlots]
  sym_steps to 0x2ad4; sym_branch hrk_br
  · have hrk0 : a.rootKey.length = 0 := cbz_zero_of_lt hrk63 hrk_br
    simp only [hrk0, ↓reduceIte, emp_sepConj]
    refine reaches_bupd_in
      (reclaim_rk_to_2ae4 (rb0.sp - 0x980#64) (BitVec.ofNat 64 u.dk.length) 0#64 dstRk dstMk ptrDk a u capDk)
      (by dsimp only [EkSentSlots]; simp only [hrk0]; sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm2_err_2ae4 ae _ dstMk ptrDk capDk pa1 sa vdk hdstMk_ne hmk63 herr
        (csStatesFrame_step hcs0 _) rfl rfl rfl rfl (by omega) hsa) (by sep_perm)
  · have hrk_ne : a.rootKey.length ≠ 0 := cbz_ne_zero hrk_br
    simp only [hrk_ne, ↓reduceIte]
    sym_steps to 0x2ae0
    sym_call (dealloc_no_refund_ok deps dstRk a.rootKey.length pa1 sa)
    have hcs_d := ‹CalleeSavedPreserved _ _›
    refine reaches_bupd_in
      (reclaim_rk_to_2ae4 (rb0.sp - 0x980#64) (BitVec.ofNat 64 u.dk.length)
        (BitVec.ofNat 64 a.rootKey.length) dstRk dstMk ptrDk a u capDk)
      (by dsimp only [EkSentSlots]; sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm2_err_2ae4 ae _ dstMk ptrDk capDk pa1 sa vdk hdstMk_ne hmk63 herr
        (csStatesFrame_after_call (csStatesFrame_step hcs0 _) hcs_d) rfl rfl rfl rfl (by omega) hsa)
      (by sep_perm)

private theorem reclaim_stack_2b98 (sp0 wA0 wC8 wD0 wE0 w918 : BitVec 64) :
    (ptsToUninit sp0 0xa0 ∗ ptsToU64 (sp0 + 0xa0#64) .full wA0 ∗
      ptsToUninit (sp0 + 0xa8#64) 0x20 ∗ ptsToU64 (sp0 + 0xc8#64) .full wC8 ∗
      ptsToU64 (sp0 + 0xd0#64) .full wD0 ∗ ptsToUninit (sp0 + 0xd8#64) 8 ∗
      ptsToU64 (sp0 + 0xe0#64) .full wE0 ∗ ptsToUninit (sp0 + 0xe8#64) 0x418 ∗
      ptsToUninit (sp0 + 0x500#64) 0x50 ∗ ptsToUninit (sp0 + 0x550#64) 0x30 ∗
      ptsToUninit (sp0 + 0x580#64) 0x190 ∗ ptsToUninit (sp0 + 0x710#64) 0x200 ∗
      ptsToU64 (sp0 + 0x918#64) .full w918) ⊢
    |==> (ptsToUninit sp0 0x910 ∗ ptsToUninit (sp0 + 0x918#64) 8) := by
  refine Entails.trans
    (bupd_sep (Carbon.bupd_intro _) (bupd_sep (forget_u64 _ _)
      (bupd_sep (Carbon.bupd_intro _) (bupd_sep (forget_u64 _ _)
        (bupd_sep (forget_u64 _ _) (bupd_sep (Carbon.bupd_intro _)
          (bupd_sep (forget_u64 _ _) (bupd_sep (Carbon.bupd_intro _)
            (bupd_sep (Carbon.bupd_intro _) (bupd_sep (Carbon.bupd_intro _)
              (bupd_sep (Carbon.bupd_intro _)
                (bupd_sep (Carbon.bupd_intro _) (forget_u64 _ _)))))))))))))
    (Carbon.bupd_mono ?_)
  simp only [← sepConj_assoc]
  rw [← ptsToUninit_add (addr := sp0) (m := 0xa0) (n := 8) (by decide),
    ← ptsToUninit_add (addr := sp0) (m := 0xa8) (n := 0x20) (by decide),
    ← ptsToUninit_add (addr := sp0) (m := 0xc8) (n := 8) (by decide),
    ← ptsToUninit_add (addr := sp0) (m := 0xd0) (n := 8) (by decide),
    ← ptsToUninit_add (addr := sp0) (m := 0xd8) (n := 8) (by decide),
    ← ptsToUninit_add (addr := sp0) (m := 0xe0) (n := 8) (by decide),
    ← ptsToUninit_add (addr := sp0) (m := 0xe8) (n := 0x418) (by decide),
    ← ptsToUninit_add (addr := sp0) (m := 0x500) (n := 0x50) (by decide),
    ← ptsToUninit_add (addr := sp0) (m := 0x550) (n := 0x30) (by decide),
    ← ptsToUninit_add (addr := sp0) (m := 0x580) (n := 0x190) (by decide),
    ← ptsToUninit_add (addr := sp0) (m := 0x710) (n := 0x200) (by decide)]
  exact Entails.rfl

private theorem arm2_err_2ba0 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.HeaderSent} {u : V1State.Unchunked.EkSent}
    {a : ProtoAuthenticator} {src48 src32 : List (BitVec 8)} {pa0 sa0 : Nat}
    (ae : Arm2AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 src32 pa0 sa0)
    (rb : MachineRegs) (dstMk ptrDk : BitVec 64) (pa1 sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hpa1 : pa0 - statesFromPbPhysNeed deps pb ≤ pa1)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2ba0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        LowAuthSlots sp0 dstMk ptrDk a u ∗
        ptsToUninit (sp0 + 0xe8#64) 0x418 ∗
        UnchunkedEkSentOwn (F := F) m.Block (sp0 + 0x500#64) .full
          { epoch := u.epoch, auth := Authenticator.fromPb a, dk := u.dk } ∗
        ptsToUninit (sp0 + 0x550#64) 0x30 ∗
        ptsToUninit (sp0 + 0x580#64) 0x190 ∗
        ptsToUninit (sp0 + 0x710#64) 0x200 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa1 sa)
      (Arm2Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [LowAuthSlots]
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16
  have _h500_bnd : ((rb0.sp - 0x980#64) + 0x500#64).toNat + 0x50 ≤ 2 ^ 64 :=
    add_ofNat_bound ae.env.hb.sp0_bound (by decide)
  have _hsn_ek : deps.dropEkSentSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hvena4 := ae.env.hpl.ven_states_from_pb 0x2ba4 (by decide)
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr } := by
    cases rb; subst hsp hx19; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x2ba4
  sym_call (deps.drop_ek_sent_ok ((rb0.sp - 0x980#64) + 0x500#64)
    { epoch := u.epoch, auth := Authenticator.fromPb a, dk := u.dk } pa1 sa)
  have hcs2 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun pa2 => Reaches.mono_pre
    (show _ ⊢ ⌜pa1 ≤ pa2⌝ ∗ _ by sep_frame; exact Entails.rfl)
    (Reaches.pure_left fun hpa2 => ?_)
  sym_steps to 0x11b4
  refine reaches_bupd_in
    (reclaim_stack_2b98 (rb0.sp - 0x980#64) (BitVec.ofNat 64 u.dk.length)
      (BitVec.ofNat 64 a.rootKey.length) dstMk ptrDk (BitVec.ofNat 64 a.macKey.length))
    (by sep_frame; exact Entails.rfl) ?_
  exact jump_join (arm2_err_11b4 ae.env _ .stateDecode pa2 sa herr (Or.inl ⟨rfl, rfl⟩)
      (csStatesFrame_step hcs2 _) rfl rfl (by omega) hsa)
    (by sep_perm)

theorem arm2_err_2b98 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.HeaderSent} {u : V1State.Unchunked.EkSent}
    {a : ProtoAuthenticator} {src48 src32 : List (BitVec 8)} {pa0 sa0 : Nat}
    (ae : Arm2AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 src32 pa0 sa0)
    (rb : MachineRegs) (dstRk dstMk ptrDk : BitVec 64) (capDk : Nat)
    (enc : PolyEncoder) (core388 pad4 : List (BitVec 8)) (pa sa : Nat)
    (vdk : VecProps ptrDk u.dk capDk)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcore : core388.length = 388) (hpad4 : pad4.length = 4)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2b98#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        LowAuthSlots sp0 dstMk ptrDk a u ∗
        ptsToUninit (sp0 + 0xe8#64) 0x418 ∗
        EkSentSlots sp0 dstRk dstMk ptrDk a u capDk ∗
        ptsToUninit (sp0 + 0x550#64) 0x30 ∗
        ptsToU64 (sp0 + 0x580#64) .full (polyEncTag64 enc) ∗
        ptsTo (sp0 + 0x588#64) .full core388 ∗
        ptsTo (sp0 + 0x70c#64) .full pad4 ∗
        ptsToUninit (sp0 + 0x710#64) 0x200 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        PolyEncCoreHeap m.Block enc core388 ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        IteBuf m ptrDk u.dk capDk ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (Arm2Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [LowAuthSlots]
  let sp0 := rb0.sp - 0x980#64
  have hcode := ae.env.hcode; have hsp0_16 := ae.env.hb.sp0_align16; have hsp0_bnd := ae.env.hb.sp0_bound
  have h580_bnd : (sp0 + 0x580#64).toNat + 0x190 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hsn_enc : deps.dropPolyEncSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hven9c := ae.env.hpl.ven_states_from_pb 0x2b9c (by decide)
  have henc_pack :
      (ptsToU64 (sp0 + 0x580#64) .full (polyEncTag64 enc) ∗
        ptsTo (sp0 + 0x588#64) .full core388 ∗
        ptsTo (sp0 + 0x70c#64) .full pad4 ∗
        PolyEncCoreHeap m.Block enc core388) ⊢
      PolyEncoderOwn m.Block (sp0 + 0x580#64) .full enc := by
    have hrep := repack_polyEncoderTag64 m.Block (sp0 + 0x580#64) enc core388 pad4 h580_bnd hcore hpad4
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrep
    exact hrep.trans (polyEncoderTag64Own_entails_polyEncoderOwn m.Block (sp0 + 0x580#64) .full enc)
  have hek_pack := pack_ekSentSlots (F := F) m sp0 dstRk dstMk ptrDk a u capDk vdk hsp0_bnd
  refine reaches_rw_in henc_pack (by sep_frame; exact Entails.rfl) ?_
  refine reaches_rw_in hek_pack (by sep_frame; exact Entails.rfl) ?_
  have hrb : rb = { rb with sp := sp0, x19 := sretPtr } := by
    cases rb; dsimp only [sp0] at hsp hx19 ⊢; rw [hsp, hx19]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_steps to 0x2b9c
  sym_call (deps.drop_poly_enc_ok ((rb0.sp - 0x980#64) + 0x580#64) enc pa sa)
  have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun pa1 => Reaches.mono_pre
    (show _ ⊢ ⌜pa ≤ pa1⌝ ∗ _ by sep_frame; exact Entails.rfl)
    (Reaches.pure_left fun hpa1 => ?_)
  exact jump_join (arm2_err_2ba0 ae _ dstMk ptrDk pa1 sa herr hcs1 rfl rfl (by omega) hsa)
    (by dsimp only [LowAuthSlots]; sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm2d
