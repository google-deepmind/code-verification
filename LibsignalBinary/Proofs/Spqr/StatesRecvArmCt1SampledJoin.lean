/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledSelf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledJoinAux -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom

/-!
# `States::recv` Unified 4-Mode `Ct1Sampled` Join (`0x278c..0x2a24 + 0x2b28..0x2b50`)

Proves `ct1Sampled_join_reaches` across all four `x21` dispatch modes (`Ct1Sampled`,
`Ct1Acknowledged`, `EkReceivedCt1Sampled`, `Ct2Sampled`) into the shared `0x2ccc` `Ok` epilogue in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledJoin

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  CalleeSavedPreserved MachineRegs regsOwn StackBelow Reaches SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU64 ptsToUninit ptsToUninit_add
  sepConj_mono sepConj_mono_left pure_sepConj_intro_left
  bupd_intro bupd_mono bupd_trans bupd_frame_l bupd_frame_r
)
open Carbon.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Spqr.Defs (extMaxLogLevelFilterSym vecNoneNicheWord)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (statesRecvAtom OptEpochSecretOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (SpqrRecvPlacement LogFilterOff)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (SpqrChunkedRecvContracts)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed sp_sub_add_bnd_al8 leBytes64_length leBytes128_length
  leBytes64_word64_exact leBytes128_word128_exact ptsTo_merge_off
  reaches_pure_focus reaches_split_uninit_focus reaches_bupd_focus
  bupd_uninit_ptsTo bupd_uninit_u64 bupd_uninit_join_off pack_optEpochSecret_none
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_symAddr_apply shiftAtomPl_veneer_none
  checkSubCodeAtom reaches_with_subAtom
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmBase (
  FrameSavedOwn EpilogueStageOwn
  epilogueStateBytes epilogueStateBytes_length states_recv_ok_epilogue
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledSelf (
  Ct1TailLayout readSlice_zero_pair64 readSlice_zero_pair128
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledJoinAux (
  ct1SampledJoinSubAtom ct1SampledJoinSubAtom_ok
  ct1SampledJoinLogCSubAtom ct1SampledJoinLogCSubAtom_ok
  ct1SampledJoin2924SubAtom ct1SampledJoin2924SubAtom_ok
  ct1SampledJoin2998SubAtom ct1SampledJoin2998SubAtom_ok
  ct1SampledJoin29f8SubAtom ct1SampledJoin29f8SubAtom_ok
  ct1SampledSimdTailSubAtom ct1SampledSimdTailSubAtom_ok
  JoinStackReadOwn reclaim_join_stack logFilter_le_two reaches_drop_subAtom reaches_bind_regs
)

attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

/-! ## 1. `JoinMode` Dispatch & Prefix Slice Identities -/

/-- The 4 `x21` dispatch modes of `0x278c`. -/
inductive JoinMode where
  | ct1Sampled (tag : BitVec 64) (htag : tag = 0#64 ∨ tag = 1#64)
  | ct1Ack
  | ekRecvCt1Sampled
  | ct2Sampled

@[expose] def JoinMode.inTag : JoinMode → BitVec 64
  | .ct1Sampled tag _ => tag
  | .ct1Ack => 2#64
  | .ekRecvCt1Sampled => 3#64
  | .ct2Sampled => 4#64

@[expose] def JoinMode.outTag : JoinMode → BitVec 64
  | .ct1Sampled tag _ => tag
  | .ct1Ack => 11#64
  | .ekRecvCt1Sampled => 10#64
  | .ct2Sampled => 12#64

@[expose] def JoinMode.payloadBytes : JoinMode → Nat
  | .ct1Sampled _ _ => 920
  | .ct1Ack => 528
  | .ekRecvCt1Sampled => 528
  | .ct2Sampled => 456

private theorem pair128_len (a b : BitVec 128) : (leBytes128 a ++ leBytes128 b).length = 32 := rfl

private theorem reaches_switch_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Pall rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (oldSub newSub : CodeAtom) (oldPl : LinkPlacement) (startOff localOff : Nat) {offBv : BitVec 64}
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hoff : offBv = BitVec.ofNat 64 (startOff + localOff) := by decide)
    (hok : checkSubCodeAtom statesRecvAtom newSub startOff = true)
    (hk :
      let plSub := shiftAtomPl pl statesRecvAtom.id newSub.id startOff
      let ctxSub := CodeAtomLoaded newSub plSub ∗ ctx
      (ctxSub ⊢ CodeAtomLoaded newSub plSub) →
      (∀ {sym : String} {spec : Carbon.AbiSpec},
        Carbon.AbiCallOk onExit (pl.symAddr sym) ctx spec →
        Carbon.AbiCallOk onExit (plSub.symAddr sym) ctxSub spec) →
      (∀ {calleeId : Carbon.ObjLink.AtomId} {spec : Carbon.AbiSpec},
        Carbon.AbiCallOk onExit (pl.atomAddr calleeId) ctx spec →
        calleeId ≠ newSub.id →
        Carbon.AbiCallOk onExit (plSub.atomAddr calleeId) ctxSub spec) →
      Reaches onExit (plSub.atomAddr newSub.id + BitVec.ofNat 64 localOff)
        (ctxSub ∗ rest) post)
    (hperm : Pall ⊢ CodeAtomLoaded oldSub oldPl ∗ (ctx ∗ rest) := by
      sep_frame; try exact Entails.rfl) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + offBv) Pall post :=
  reaches_drop_subAtom oldSub oldPl
    (reaches_with_subAtom statesRecvAtom newSub startOff localOff hcode hoff hok hk)
    hperm

private def prefix528 (L : Ct1TailLayout) : List (BitVec 8) :=
  (leBytes64 L.w08 ++ leBytes64 L.w10) ++ ((leBytes64 L.w18 ++ leBytes64 L.w20) ++
  (leBytes128 L.q28 ++ (leBytes64 L.w38 ++ (leBytes128 L.q40 ++
  (leBytes64 L.w50 ++ (leBytes128 L.q58 ++ (leBytes64 L.w68 ++ (leBytes128 L.q70 ++
  (leBytes64 L.w80 ++ (leBytes128 L.q88 ++ (leBytes128 L.q98 ++ (leBytes128 L.qa8 ++
  (leBytes128 L.qb8 ++ (leBytes128 L.qc8 ++ (leBytes128 L.qd8 ++ (leBytes128 L.qe8 ++
  (leBytes128 L.qf8 ++ ((leBytes128 L.q108 ++ leBytes128 L.q118) ++
  ((leBytes128 L.q128 ++ leBytes128 L.q138) ++ ((leBytes128 L.q148 ++ leBytes128 L.q158) ++
  ((leBytes128 L.q168 ++ leBytes128 L.q178) ++ ((leBytes128 L.q188 ++ leBytes128 L.q198) ++
  ((leBytes128 L.q1a8 ++ leBytes128 L.q1b8) ++ ((leBytes64 L.w1c8 ++ leBytes64 L.w1d0) ++
  ((leBytes64 L.w1d8 ++ leBytes64 L.w1e0) ++ (L.b1e8 ++ (leBytes64 L.w1f8 ++ L.b200.take 24)))))))))))))))))))))))))))

private theorem take528_eq (L : Ct1TailLayout) (h1e8 : L.b1e8.length = 16)
    (h200 : L.b200.length = 376) : L.toBytes.take 528 = prefix528 L := by
  have hp24 : (L.b200.take 24).length = 24 := by simp [h200]
  have hp : (prefix528 L).length = 528 := by
    unfold prefix528
    simp only [List.length_append, leBytes64_length, leBytes128_length, h1e8, hp24, Nat.reduceAdd]
  have hb : L.b200 = L.b200.take 24 ++ L.b200.drop 24 := (List.take_append_drop 24 L.b200).symm
  have hall : L.toBytes = prefix528 L ++ (L.b200.drop 24 ++ ((leBytes128 L.q378a ++ leBytes128 L.q378b) ++ leBytes64 L.w398)) := by
    unfold Ct1TailLayout.toBytes prefix528; conv_lhs => rw [hb]
    simp only [List.append_assoc]
  rw [hall, ← hp, List.take_left]

private def prefix456 (L : Ct1TailLayout) : List (BitVec 8) :=
  (leBytes64 L.w08 ++ leBytes64 L.w10) ++ ((leBytes64 L.w18 ++ leBytes64 L.w20) ++
  (leBytes128 L.q28 ++ (leBytes64 L.w38 ++ (leBytes128 L.q40 ++
  (leBytes64 L.w50 ++ (leBytes128 L.q58 ++ (leBytes64 L.w68 ++ (leBytes128 L.q70 ++
  (leBytes64 L.w80 ++ (leBytes128 L.q88 ++ (leBytes128 L.q98 ++ (leBytes128 L.qa8 ++
  (leBytes128 L.qb8 ++ (leBytes128 L.qc8 ++ (leBytes128 L.qd8 ++ (leBytes128 L.qe8 ++
  (leBytes128 L.qf8 ++ ((leBytes128 L.q108 ++ leBytes128 L.q118) ++
  ((leBytes128 L.q128 ++ leBytes128 L.q138) ++ ((leBytes128 L.q148 ++ leBytes128 L.q158) ++
  ((leBytes128 L.q168 ++ leBytes128 L.q178) ++ ((leBytes128 L.q188 ++ leBytes128 L.q198) ++
  ((leBytes128 L.q1a8 ++ leBytes128 L.q1b8) ++ leBytes64 L.w1c8)))))))))))))))))))))))

private theorem take456_eq (L : Ct1TailLayout) : L.toBytes.take 456 = prefix456 L := by
  have hp : (prefix456 L).length = 456 := by
    unfold prefix456; simp only [List.length_append, leBytes64_length, leBytes128_length, Nat.reduceAdd]
  have hall : L.toBytes = prefix456 L ++ (leBytes64 L.w1d0 ++ ((leBytes64 L.w1d8 ++ leBytes64 L.w1e0) ++
      (L.b1e8 ++ (leBytes64 L.w1f8 ++ (L.b200 ++ ((leBytes128 L.q378a ++ leBytes128 L.q378b) ++ leBytes64 L.w398)))))) := by
    unfold Ct1TailLayout.toBytes prefix456; simp only [List.append_assoc]
  rw [hall, ← hp, List.take_left]

/-! ## 2. Shared Tail Sub-Joins (`0x2944..0x2994` & `0x2998..0x2b50`) -/

private theorem join_load_2944 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb r : MachineRegs) (stackNeed : Nat) (outPtr : BitVec 64)
    (L : Ct1TailLayout) (b1d0 b1e0 : List (BitVec 8)) (w200 : BitVec 64) (b210 : List (BitVec 8))
    {rest postOut : SepProp}
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat) (hstk : 0x10a0 ≤ stackNeed)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (h1e8 : L.b1e8.length = 16) (hb1d0 : b1d0.length = 16)
    (hb1e0 : b1e0.length = 32) (hb210 : b210.length = 376)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hpl : SpqrRecvPlacement pl)
    (hr_sp : r.sp = rb.sp - 0x10a0#64) (hr_x19 : r.x19 = outPtr)
    (hr_x20 : r.x20 = L.w1e0) (hr_x22 : r.x22 = -1#64)
    (hr_x24 : r.x24 = L.w08) (hr_x26 : r.x26 = L.w80)
    (hr_x27 : r.x27 = L.w1f8) (hr_x28 : r.x28 = L.w1d8)
    (hpack : ∀ fullBs : List (BitVec 8),
      fullBs.length = 928 →
      fullBs = (leBytes64 r.x21 ++ leBytes64 L.w08) ++
        ((leBytes64 L.w10 ++ leBytes64 L.w18) ++
        (leBytes64 L.w20 ++ (leBytes128 L.q28 ++ (leBytes64 L.w38 ++ (leBytes128 L.q40 ++
        (leBytes64 L.w50 ++ (leBytes128 L.q58 ++ (leBytes64 L.w68 ++ (leBytes128 L.q70 ++
        (leBytes64 L.w80 ++ (leBytes128 L.q88 ++ (leBytes128 L.q98 ++ (leBytes128 L.qa8 ++
        (leBytes128 L.qb8 ++ (leBytes128 L.qc8 ++ (leBytes128 L.qd8 ++ (leBytes128 L.qe8 ++
        (leBytes128 L.qf8 ++ ((leBytes128 L.q108 ++ leBytes128 L.q118) ++
        ((leBytes128 L.q128 ++ leBytes128 L.q138) ++
        ((leBytes128 L.q148 ++ leBytes128 L.q158) ++
        ((leBytes128 L.q168 ++ leBytes128 L.q178) ++
        ((leBytes128 L.q188 ++ leBytes128 L.q198) ++
        ((leBytes128 L.q1a8 ++ leBytes128 L.q1b8) ++
        ((leBytes64 L.w1c8 ++ leBytes64 L.w1d0) ++
        ((leBytes64 L.w1d8 ++ leBytes64 L.w1e0) ++
        (L.b1e8 ++ (leBytes64 L.w1f8 ++ (b210 ++ (b1e0 ++ leBytes64 w200)))))))))))))))))))))))))))))) →
      (ptsTo outPtr .full fullBs ∗ OptEpochSecretOwn m.Block (outPtr + 0x3a0#64) .full none ∗ rest) ⊢
        |==> postOut) :
    let spF := rb.sp - 0x10a0#64
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x2944#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
       ptsToUninit spF 8 ∗ JoinStackReadOwn spF L ∗
       EpilogueStageOwn spF L.w1d0 L.w50 L.w1c8 L.w10 b1d0 b1e0 w200 b210 L.b1e8 ∗
       ptsToUninit (spF + 0x3a0#64) 0xc60 ∗ FrameSavedOwn rb stackNeed ∗ rest)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗ postOut) := by
  dsimp only
  refine reaches_with_subAtom statesRecvAtom ct1SampledJoin2924SubAtom 0x2924 0x20 hcode rfl
    ct1SampledJoin2924SubAtom_ok fun _ _ _ => ?_
  have hsp_al : ∀ off sz : Nat, off % 8 = 0 → off + sz ≤ 0x1b0 →
      ((rb.sp - 0x10a0#64) + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 ∧
      ((rb.sp - 0x10a0#64) + BitVec.ofNat 64 off).toNat % 8 = 0 := fun off sz ho8 hhi =>
    sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := off) (sz := sz) (by omega) (by decide) ho8 (by decide)
  have hs1 := hsp_al 8 16 (by decide) (by decide); have hs2 := hsp_al 24 8 (by decide) (by decide); have hs3 := hsp_al 40 8 (by decide) (by decide)
  have hs4 := hsp_al 48 16 (by decide) (by decide); have hs5 := hsp_al 64 32 (by decide) (by decide); have hs6 := hsp_al 96 32 (by decide) (by decide)
  have hs7 := hsp_al 128 32 (by decide) (by decide); have hs8 := hsp_al 160 16 (by decide) (by decide); have hs9 := hsp_al 176 32 (by decide) (by decide)
  have hs10 := hsp_al 208 32 (by decide) (by decide); have hs11 := hsp_al 240 32 (by decide) (by decide); have hs12 := hsp_al 272 32 (by decide) (by decide)
  have hs13 := hsp_al 304 16 (by decide) (by decide); have hs14 := hsp_al 320 32 (by decide) (by decide); have hs15 := hsp_al 352 32 (by decide) (by decide)
  have hs16 := hsp_al 384 32 (by decide) (by decide); have hs17 := hsp_al 416 16 (by decide) (by decide)
  have hr : r = { r with
      sp := rb.sp - 0x10a0#64, x19 := outPtr, x20 := L.w1e0, x22 := -1#64,
      x24 := L.w08, x26 := L.w80, x27 := L.w1f8, x28 := L.w1d8 } := by
    cases r; dsimp only at hr_sp hr_x19 hr_x20 hr_x22 hr_x24 hr_x26 hr_x27 hr_x28 ⊢
    subst hr_sp; subst hr_x19; subst hr_x20; subst hr_x22; subst hr_x24; subst hr_x26; subst hr_x27; subst hr_x28; rfl
  rw [hr]
  unfold JoinStackReadOwn
  sym_steps 21
  have hpc : (shiftAtomPl pl statesRecvAtom.id ct1SampledJoin2924SubAtom.id 0x2924).atomAddr
      ct1SampledJoin2924SubAtom.id + 0x3a8#64 = pl.atomAddr statesRecvAtom.id + 0x2ccc#64 := by
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc]
  refine reaches_bupd_focus (reclaim_join_stack (rb.sp - 0x10a0#64) L) ?_
    (hperm := by unfold JoinStackReadOwn; sep_frame; try exact Entails.rfl)
  refine reaches_drop_subAtom ct1SampledJoin2924SubAtom
    (shiftAtomPl pl statesRecvAtom.id ct1SampledJoin2924SubAtom.id 0x2924) ?_
  refine reaches_bind_regs fun rCur hrCur => ?_
  refine Reaches.mono_pre
    (by sep_frame; try exact Entails.rfl)
    (states_recv_ok_epilogue deps rb rCur stackNeed outPtr
      L.w1d0 L.w50 L.w1c8 L.w10 b1d0 b1e0 w200 b210 L.b1e8
      (rest := rest)
      hsp16 hsp_bnd hstk (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) hout_al hout_bnd
      hb1d0 hb1e0 hb210 h1e8 hcode (hpl.ven_states_recv 0x2d5c (by decide)) ?_)
  have hlen := epilogueStateBytes_length rCur L.w1d0 L.w50 L.w1c8 L.w10 b1e0 w200 b210 L.b1e8
    hb1e0 hb210 h1e8
  have hsec : ptsTo (outPtr + 0x3a0#64) .full (leBytes64 rCur.x22 ++ (leBytes64 rCur.x20 ++ b1d0)) ⊢
      OptEpochSecretOwn m.Block (outPtr + 0x3a0#64) .full none := by
    rw [show rCur.x22 = vecNoneNicheWord by rw [hrCur]; rfl, show rCur.x20 = L.w1e0 by rw [hrCur]]
    exact pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64) L.w1e0 b1d0
      (add_ofNat_bound (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb1d0
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono hsec Entails.rfl))
    (hpack _ hlen ?_)
  rw [hrCur]; rfl

private theorem join_modeD_2998 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (rb r : MachineRegs) (stackNeed : Nat) (outPtr : BitVec 64)
    (dqLog : Dfrac) (logVal : BitVec 64)
    (L : Ct1TailLayout) (b1d0 b1e0 : List (BitVec 8)) (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    {rest postOut : SepProp}
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat) (hstk : 0x10a0 ≤ stackNeed)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hpl : SpqrRecvPlacement pl)
    (hr_sp : r.sp = rb.sp - 0x10a0#64) (hr_x19 : r.x19 = outPtr)
    (hr_x20 : r.x20 = L.w1e0) (hr_x24 : r.x24 = L.w08) (hr_x26 : r.x26 = L.w80)
    (hpack : ∀ fullBs : List (BitVec 8),
      fullBs.length = 928 →
      fullBs.take 464 = leBytes64 12#64 ++ L.toBytes.take 456 →
      (ptsTo outPtr .full fullBs ∗ OptEpochSecretOwn m.Block (outPtr + 0x3a0#64) .full none ∗
       LogFilterOff pl dqLog logVal ∗ rest) ⊢ |==> postOut) :
    let spF := rb.sp - 0x10a0#64
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x2998#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
       ptsToUninit spF 8 ∗ JoinStackReadOwn spF L ∗
       EpilogueStageOwn spF L.w1d0 L.w50 L.w1c8 L.w10 b1d0 b1e0 w200 b210 b390 ∗
       ptsToUninit (spF + 0x3a0#64) 0xc60 ∗ FrameSavedOwn rb stackNeed ∗
       LogFilterOff pl dqLog logVal ∗ rest)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗ postOut) := by
  dsimp only
  refine reaches_with_subAtom statesRecvAtom ct1SampledJoin2998SubAtom 0x2998 0 hcode rfl
    ct1SampledJoin2998SubAtom_ok fun _ _ _ => ?_
  unfold LogFilterOff
  refine reaches_pure_focus (φ := logVal.toNat ≤ 1) ?_
    (hperm := by sep_frame; try exact Entails.rfl); intro hlog_le
  have hlog_le2 := logFilter_le_two hlog_le
  have hsp_al : ∀ off sz : Nat, off % 8 = 0 → off + sz ≤ 0x1b0 →
      ((rb.sp - 0x10a0#64) + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 ∧
      ((rb.sp - 0x10a0#64) + BitVec.ofNat 64 off).toNat % 8 = 0 := fun off sz ho8 hhi =>
    sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := off) (sz := sz) (by omega) (by decide) ho8 (by decide)
  have hs1 := hsp_al 8 16 (by decide) (by decide); have hs2 := hsp_al 24 8 (by decide) (by decide); have hs3 := hsp_al 40 8 (by decide) (by decide)
  have hs4 := hsp_al 48 16 (by decide) (by decide); have hs5 := hsp_al 64 32 (by decide) (by decide); have hs6 := hsp_al 96 32 (by decide) (by decide)
  have hs7 := hsp_al 128 32 (by decide) (by decide); have hs8 := hsp_al 160 16 (by decide) (by decide); have hs9 := hsp_al 176 32 (by decide) (by decide)
  have hs10 := hsp_al 208 32 (by decide) (by decide); have hs11 := hsp_al 240 32 (by decide) (by decide); have hs12 := hsp_al 272 32 (by decide) (by decide)
  have hs13 := hsp_al 304 16 (by decide) (by decide); have hs14 := hsp_al 320 32 (by decide) (by decide); have hs15 := hsp_al 352 32 (by decide) (by decide)
  have hs16 := hsp_al 384 32 (by decide) (by decide); have hs17 := hsp_al 416 16 (by decide) (by decide)
  have hr : r = { r with
      sp := rb.sp - 0x10a0#64, x19 := outPtr, x20 := L.w1e0, x24 := L.w08, x26 := L.w80 } := by
    cases r; dsimp only at hr_sp hr_x19 hr_x20 hr_x24 hr_x26 ⊢
    subst hr_sp; subst hr_x19; subst hr_x20; subst hr_x24; subst hr_x26; rfl
  rw [hr]
  unfold JoinStackReadOwn
  rw [← shiftAtomPl_symAddr_apply pl statesRecvAtom.id ct1SampledJoin2998SubAtom.id 0x2998 extMaxLogLevelFilterSym]
  sym_steps 4
  rw [shiftAtomPl_symAddr_apply pl statesRecvAtom.id ct1SampledJoin2998SubAtom.id 0x2998 extMaxLogLevelFilterSym]
  have hpc0 : (shiftAtomPl pl statesRecvAtom.id ct1SampledJoin2998SubAtom.id 0x2998).atomAddr
      ct1SampledJoin2998SubAtom.id + 0x60#64 = pl.atomAddr statesRecvAtom.id + 0x29f8#64 := by
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc0]
  refine reaches_switch_subAtom ct1SampledJoin2998SubAtom ct1SampledJoin29f8SubAtom
    (shiftAtomPl pl statesRecvAtom.id ct1SampledJoin2998SubAtom.id 0x2998) 0x29f8 0 hcode rfl
    ct1SampledJoin29f8SubAtom_ok fun _ _ _ => ?_
  sym_steps 12
  have hpc1 : (shiftAtomPl pl statesRecvAtom.id ct1SampledJoin29f8SubAtom.id 0x29f8).atomAddr
      ct1SampledJoin29f8SubAtom.id + 0x130#64 = pl.atomAddr statesRecvAtom.id + 0x2b28#64 := by
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc1]
  refine reaches_switch_subAtom ct1SampledJoin29f8SubAtom ct1SampledSimdTailSubAtom
    (shiftAtomPl pl statesRecvAtom.id ct1SampledJoin29f8SubAtom.id 0x29f8) 0x2b28 0 hcode rfl
    ct1SampledSimdTailSubAtom_ok fun _ _ _ => ?_
  sym_steps 11
  have hpc2 : (shiftAtomPl pl statesRecvAtom.id ct1SampledSimdTailSubAtom.id 0x2b28).atomAddr
      ct1SampledSimdTailSubAtom.id + 0x1a4#64 = pl.atomAddr statesRecvAtom.id + 0x2ccc#64 := by
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc2]
  refine reaches_bupd_focus (reclaim_join_stack (rb.sp - 0x10a0#64) L) ?_
    (hperm := by unfold JoinStackReadOwn; sep_frame; try exact Entails.rfl)
  refine reaches_drop_subAtom ct1SampledSimdTailSubAtom
    (shiftAtomPl pl statesRecvAtom.id ct1SampledSimdTailSubAtom.id 0x2b28) ?_
  refine reaches_bind_regs fun rCur hrCur => ?_
  have hlog_pack : ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ⊢
      LogFilterOff pl dqLog logVal := pure_sepConj_intro_left hlog_le Entails.rfl
  refine reaches_bupd_focus (Entails.trans hlog_pack (bupd_intro _)) ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  refine Reaches.mono_pre
    (by sep_frame; try exact Entails.rfl)
    (states_recv_ok_epilogue deps rb rCur stackNeed outPtr
      L.w1d0 L.w50 L.w1c8 L.w10 b1d0 b1e0 w200 b210 b390
      (rest := LogFilterOff pl dqLog logVal ∗ rest)
      hsp16 hsp_bnd hstk (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) hout_al hout_bnd
      hb1d0 hb1e0 hb210 hb390 hcode (hpl.ven_states_recv 0x2d5c (by decide)) ?_)
  have hlen := epilogueStateBytes_length rCur L.w1d0 L.w50 L.w1c8 L.w10 b1e0 w200 b210 b390
    hb1e0 hb210 hb390
  have hsec : ptsTo (outPtr + 0x3a0#64) .full (leBytes64 rCur.x22 ++ (leBytes64 rCur.x20 ++ b1d0)) ⊢
      OptEpochSecretOwn m.Block (outPtr + 0x3a0#64) .full none := by
    rw [show rCur.x22 = vecNoneNicheWord by rw [hrCur]; rfl, show rCur.x20 = L.w1e0 by rw [hrCur]]
    exact pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64) L.w1e0 b1d0
      (add_ofNat_bound (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb1d0
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono hsec Entails.rfl))
    (hpack _ hlen ?_)
  rw [take456_eq]
  let p464 := leBytes64 12#64 ++ prefix456 L
  have hp464 : p464.length = 464 := by
    dsimp only [p464]; unfold prefix456
    simp only [List.length_append, leBytes64_length, leBytes128_length, Nat.reduceAdd]
  have hall : epilogueStateBytes rCur L.w1d0 L.w50 L.w1c8 L.w10 b1e0 w200 b210 b390 =
      p464 ++ (leBytes64 L.w1d0 ++ ((leBytes64 rCur.x28 ++ leBytes64 rCur.x20) ++
        (b390 ++ (leBytes64 rCur.x2 ++ (b210 ++ (b1e0 ++ leBytes64 w200)))))) := by
    rw [hrCur]; dsimp only [p464]; unfold epilogueStateBytes prefix456
    have h12 : BitVec.zeroExtend 64 (BitVec.truncate 32 12#64) = 12#64 := rfl
    rw [h12]; simp only [List.append_assoc]
  rw [hall, ← hp464, List.take_left]

/-! ## 3. Upper Stack Reclaim Helpers & `ct1Sampled_join_reaches` -/

private theorem reclaim_join_upper_ad (spF : BitVec 64) (L : Ct1TailLayout)
    (h1e8 : L.b1e8.length = 16) (h200 : L.b200.length = 376) :
    (ptsToUninit (spF + 928#64) 16 ∗
     ptsToUninit (spF + 944#64) 8 ∗
     ptsToUninit (spF + 952#64) 392 ∗
     ptsToUninit (spF + 1344#64) 1824 ∗
     ptsTo (spF + 3168#64) .full L.b1e8 ∗
     ptsTo (spF + 3184#64) .full (leBytes128 L.q378a) ∗
     ptsTo (spF + 3200#64) .full (leBytes128 L.q378b) ∗
     ptsTo (spF + 3216#64) .full (leBytes64 L.w398) ∗
     ptsTo (spF + 3224#64) .full L.b200 ∗
     ptsToUninit (spF + 3600#64) 208 ∗
     ptsToUninit (spF + 3808#64) 16 ∗
     ptsToUninit (spF + 3824#64) 272) ⊢
      |==> ptsToUninit (spF + 0x3a0#64) 0xc60 := by
  have j1 := bupd_uninit_join_off spF (o1 := 3808) (o2 := 3824) (n1 := 16) (n2 := 272) (n := 288)
    (bupd_intro _) (bupd_intro _)
  have j2 := bupd_uninit_join_off spF (o1 := 3600) (o2 := 3808) (n1 := 208) (n2 := 288) (n := 496)
    (bupd_intro _) j1
  have j3 := bupd_uninit_join_off spF (o1 := 3224) (o2 := 3600) (n1 := 376) (n2 := 496) (n := 872)
    (bupd_uninit_ptsTo _ _ h200) j2
  have j4 := bupd_uninit_join_off spF (o1 := 3216) (o2 := 3224) (n1 := 8) (n2 := 872) (n := 880)
    (bupd_uninit_u64 _ L.w398) j3
  have j5 := bupd_uninit_join_off spF (o1 := 3200) (o2 := 3216) (n1 := 16) (n2 := 880) (n := 896)
    (bupd_uninit_ptsTo _ _ (leBytes128_length L.q378b)) j4
  have j6 := bupd_uninit_join_off spF (o1 := 3184) (o2 := 3200) (n1 := 16) (n2 := 896) (n := 912)
    (bupd_uninit_ptsTo _ _ (leBytes128_length L.q378a)) j5
  have j7 := bupd_uninit_join_off spF (o1 := 3168) (o2 := 3184) (n1 := 16) (n2 := 912) (n := 928)
    (bupd_uninit_ptsTo _ _ h1e8) j6
  have j8 := bupd_uninit_join_off spF (o1 := 1344) (o2 := 3168) (n1 := 1824) (n2 := 928) (n := 2752)
    (bupd_intro _) j7
  have j9 := bupd_uninit_join_off spF (o1 := 952) (o2 := 1344) (n1 := 392) (n2 := 2752) (n := 3144)
    (bupd_intro _) j8
  have j10 := bupd_uninit_join_off spF (o1 := 944) (o2 := 952) (n1 := 8) (n2 := 3144) (n := 3152)
    (bupd_intro _) j9
  exact Entails.trans (by sep_perm)
    (bupd_uninit_join_off spF (o1 := 928) (o2 := 944) (n1 := 16) (n2 := 3152) (n := 3168)
      (bupd_intro _) j10)

private theorem reclaim_join_upper_bc (spF : BitVec 64) (L : Ct1TailLayout)
    (h1e8 : L.b1e8.length = 16) (h200 : L.b200.length = 376) :
    (ptsTo (spF + 928#64) .full (L.b200.take 16) ∗
     ptsTo (spF + 944#64) .full ((L.b200.drop 16).take 8) ∗
     ptsToUninit (spF + 952#64) 392 ∗
     ptsToUninit (spF + 1344#64) 1824 ∗
     ptsTo (spF + 3168#64) .full L.b1e8 ∗
     ptsTo (spF + 3184#64) .full (leBytes128 L.q378a) ∗
     ptsTo (spF + 3200#64) .full (leBytes128 L.q378b) ∗
     ptsTo (spF + 3216#64) .full (leBytes64 L.w398) ∗
     ptsTo (spF + 3224#64) .full L.b200 ∗
     ptsToUninit (spF + 3600#64) 208 ∗
     ptsTo (spF + 3808#64) .full L.b1e8 ∗
     ptsToUninit (spF + 3824#64) 272) ⊢
      |==> ptsToUninit (spF + 0x3a0#64) 0xc60 := by
  have ht16 : (L.b200.take 16).length = 16 := by simp [h200]
  have ht8 : ((L.b200.drop 16).take 8).length = 8 := by simp [h200]
  have j1 := bupd_uninit_join_off spF (o1 := 3808) (o2 := 3824) (n1 := 16) (n2 := 272) (n := 288)
    (bupd_uninit_ptsTo _ _ h1e8) (bupd_intro _)
  have j2 := bupd_uninit_join_off spF (o1 := 3600) (o2 := 3808) (n1 := 208) (n2 := 288) (n := 496)
    (bupd_intro _) j1
  have j3 := bupd_uninit_join_off spF (o1 := 3224) (o2 := 3600) (n1 := 376) (n2 := 496) (n := 872)
    (bupd_uninit_ptsTo _ _ h200) j2
  have j4 := bupd_uninit_join_off spF (o1 := 3216) (o2 := 3224) (n1 := 8) (n2 := 872) (n := 880)
    (bupd_uninit_u64 _ L.w398) j3
  have j5 := bupd_uninit_join_off spF (o1 := 3200) (o2 := 3216) (n1 := 16) (n2 := 880) (n := 896)
    (bupd_uninit_ptsTo _ _ (leBytes128_length L.q378b)) j4
  have j6 := bupd_uninit_join_off spF (o1 := 3184) (o2 := 3200) (n1 := 16) (n2 := 896) (n := 912)
    (bupd_uninit_ptsTo _ _ (leBytes128_length L.q378a)) j5
  have j7 := bupd_uninit_join_off spF (o1 := 3168) (o2 := 3184) (n1 := 16) (n2 := 912) (n := 928)
    (bupd_uninit_ptsTo _ _ h1e8) j6
  have j8 := bupd_uninit_join_off spF (o1 := 1344) (o2 := 3168) (n1 := 1824) (n2 := 928) (n := 2752)
    (bupd_intro _) j7
  have j9 := bupd_uninit_join_off spF (o1 := 952) (o2 := 1344) (n1 := 392) (n2 := 2752) (n := 3144)
    (bupd_intro _) j8
  have j10 := bupd_uninit_join_off spF (o1 := 944) (o2 := 952) (n1 := 8) (n2 := 3144) (n := 3152)
    (bupd_uninit_ptsTo _ _ ht8) j9
  exact Entails.trans (by sep_perm)
    (bupd_uninit_join_off spF (o1 := 928) (o2 := 944) (n1 := 16) (n2 := 3152) (n := 3168)
      (bupd_uninit_ptsTo _ _ ht16) j10)

private theorem split_b200_sp (spF : BitVec 64) (b200 : List (BitVec 8)) (h200 : b200.length = 376) :
    ptsTo (spF + 3224#64) .full b200 =
      (ptsTo (spF + 3224#64) .full (b200.take 16) ∗
       ptsTo (spF + 3240#64) .full ((b200.drop 16).take 8) ∗
       ptsTo (spF + 3248#64) .full (b200.drop 24)) := by
  have h1 : b200 = b200.take 16 ++ ((b200.drop 16).take 8 ++ b200.drop 24) := by
    rw [← List.append_assoc, ← List.take_add, List.take_append_drop]
  conv_lhs => rw [h1]
  rw [← ptsTo_merge_off spF 3224 3240 (b200.take 16) _ (by simp [h200]) (by simp [h200]),
      ← ptsTo_merge_off spF 3240 3248 ((b200.drop 16).take 8) _ (by simp [h200]) (by simp [h200])]

private theorem free_b210_b390 (spF : BitVec 64) (b210 b390 : List (BitVec 8))
    (hb210 : b210.length = 376) (hb390 : b390.length = 16) :
    (ptsTo (spF + 528#64) .full b210 ∗ ptsTo (spF + 912#64) .full b390) ⊢
      |==> (ptsToUninit (spF + 528#64) 16 ∗
            ptsToUninit (spF + 544#64) 8 ∗
            ptsTo (spF + 552#64) .full (b210.drop 24) ∗
            ptsToUninit (spF + 912#64) 16) := by
  have hb210_eq : ptsTo (spF + 528#64) .full b210 =
      (ptsTo (spF + 528#64) .full (b210.take 24) ∗ ptsTo (spF + 552#64) .full (b210.drop 24)) := by
    conv_lhs => rw [(List.take_append_drop 24 b210).symm]
    exact (ptsTo_merge_off spF 528 552 (b210.take 24) (b210.drop 24) (by simp [hb210]) (by simp [hb210])).symm
  rw [hb210_eq]
  have u24 : ptsTo (spF + 528#64) .full (b210.take 24) ⊢
      |==> (ptsToUninit (spF + 528#64) 16 ∗ ptsToUninit (spF + 544#64) 8) := by
    refine Entails.trans (bupd_uninit_ptsTo _ _ (by simp [hb210] : (b210.take 24).length = 24)) (bupd_mono (Entails.of_eq ?_))
    rw [show (24 : Nat) = 16 + 8 from rfl, ptsToUninit_add (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
  have u16 := bupd_uninit_ptsTo (spF + 912#64) b390 hb390
  have u_both : (ptsTo (spF + 528#64) .full (b210.take 24) ∗ ptsTo (spF + 912#64) .full b390) ⊢
      |==> ((ptsToUninit (spF + 528#64) 16 ∗ ptsToUninit (spF + 544#64) 8) ∗ ptsToUninit (spF + 912#64) 16) := by
    refine Entails.trans (sepConj_mono u24 u16) ?_
    exact Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono (bupd_frame_l _ _)) (Entails.of_eq (bupd_trans _)))
  refine Entails.trans
    (by sep_perm :
      ((ptsTo (spF + 528#64) .full (b210.take 24) ∗ ptsTo (spF + 552#64) .full (b210.drop 24)) ∗
       ptsTo (spF + 912#64) .full b390) ⊢
      (ptsTo (spF + 528#64) .full (b210.take 24) ∗ ptsTo (spF + 912#64) .full b390) ∗
      ptsTo (spF + 552#64) .full (b210.drop 24))
    (Entails.trans (sepConj_mono_left _ u_both) ?_)
  exact Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))

set_option maxHeartbeats 400000 in
/-- Unified 4-mode `0x278c..0x2a24 + 0x2b28..0x2b50 -> 0x2ccc` join for `States.ct1Sampled`. -/
theorem ct1Sampled_join_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (jm : JoinMode) (rb r : MachineRegs) (outPtr : BitVec 64)
    (dqLog : Dfrac) (logVal : BitVec 64)
    (L : Ct1TailLayout) (b1d0 b1e0 : List (BitVec 8)) (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    {rest postOut : SepProp}
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (h1e8 : L.b1e8.length = 16) (h200 : L.b200.length = 376)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hpl : SpqrRecvPlacement pl)
    (hr_sp : r.sp = rb.sp - 0x10a0#64) (hr_x19 : r.x19 = outPtr) (hr_x21 : r.x21 = jm.inTag)
    (hr_x24 : r.x24 = L.w08) (hr_x26 : r.x26 = L.w80)
    (hr_x27 : r.x27 = L.w1f8) (hr_x28 : r.x28 = L.w1d8)
    (hpack : ∀ fullBs : List (BitVec 8),
      fullBs.length = 928 →
      fullBs.take (8 + jm.payloadBytes) = leBytes64 jm.outTag ++ L.toBytes.take jm.payloadBytes →
      (ptsTo outPtr .full fullBs ∗ OptEpochSecretOwn m.Block (outPtr + 0x3a0#64) .full none ∗
       LogFilterOff pl dqLog logVal ∗ rest) ⊢ |==> postOut) :
    let spF := rb.sp - 0x10a0#64
    let stackNeed := statesRecvStackNeed deps contracts
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x278c#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
       ptsToUninit spF 8 ∗ JoinStackReadOwn spF L ∗
       EpilogueStageOwn spF L.w1d0 L.w50 L.w1c8 L.w10 b1d0 b1e0 w200 b210 b390 ∗
       ptsTo (spF + 0x3a0#64) .full L.b200 ∗
       ptsTo (spF + 0x518#64) .full (leBytes128 L.q378a ++ leBytes128 L.q378b) ∗
       ptsToU64 (spF + 0x538#64) .full L.w398 ∗
       ptsToUninit (spF + 0x540#64) 0x720 ∗
       ptsTo (spF + 0xc60#64) .full L.b1e8 ∗
       ptsToUninit (spF + 0xc70#64) 0x390 ∗
       FrameSavedOwn rb stackNeed ∗ LogFilterOff pl dqLog logVal ∗ rest)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗ postOut) := by
  dsimp only
  refine reaches_with_subAtom statesRecvAtom ct1SampledJoinSubAtom 0x278c 0 hcode rfl
    ct1SampledJoinSubAtom_ok fun _ liftSym _ => ?_
  have hv10 : (shiftAtomPl pl statesRecvAtom.id ct1SampledJoinSubAtom.id 0x278c).veneerAt
      ct1SampledJoinSubAtom.id 0x10 = none :=
    shiftAtomPl_veneer_none rfl (hpl.ven_states_recv 0x279c (by decide))
  have hv60 : (shiftAtomPl pl statesRecvAtom.id ct1SampledJoinSubAtom.id 0x278c).veneerAt
      ct1SampledJoinSubAtom.id 0x60 = none :=
    shiftAtomPl_veneer_none rfl (hpl.ven_states_recv 0x27ec (by decide))
  have hstk : 0x10a0 ≤ statesRecvStackNeed deps contracts := by unfold statesRecvStackNeed; omega
  have hmc_sn : 0 ≤ statesRecvStackNeed deps contracts - 0x10a0 := Nat.zero_le _
  have hsp_al : ∀ off sz : Nat, off % 8 = 0 → off + sz ≤ 0x1000 →
      ((rb.sp - 0x10a0#64) + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 ∧
      ((rb.sp - 0x10a0#64) + BitVec.ofNat 64 off).toNat % 8 = 0 := fun off sz ho8 hhi =>
    sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := off) (sz := sz) (by omega) (by decide) ho8 (by decide)
  have hs32 := hsp_al 32 8 (by decide) (by decide); have hs480 := hsp_al 480 32 (by decide) (by decide)
  have hs512 := hsp_al 512 8 (by decide) (by decide); have hs528 := hsp_al 528 376 (by decide) (by decide)
  have hs528_16 := hsp_al 528 16 (by decide) (by decide); have hs544 := hsp_al 544 8 (by decide) (by decide)
  have hs912 := hsp_al 912 16 (by decide) (by decide); have hs928 := hsp_al 928 376 (by decide) (by decide)
  have hs928_16 := hsp_al 928 16 (by decide) (by decide); have hs944 := hsp_al 944 8 (by decide) (by decide)
  have hs1304 := hsp_al 1304 32 (by decide) (by decide); have hs1336 := hsp_al 1336 8 (by decide) (by decide)
  have hs3168 := hsp_al 3168 16 (by decide) (by decide); have hs3184 := hsp_al 3184 16 (by decide) (by decide)
  have hs3200 := hsp_al 3200 16 (by decide) (by decide); have hs3216 := hsp_al 3216 8 (by decide) (by decide)
  have hs3224 := hsp_al 3224 376 (by decide) (by decide); have hs3224_16 := hsp_al 3224 16 (by decide) (by decide)
  have hs3240 := hsp_al 3240 8 (by decide) (by decide); have hs3808 := hsp_al 3808 16 (by decide) (by decide)
  refine reaches_split_uninit_focus ((rb.sp - 0x10a0#64) + 0xc70#64) 16 896 ?_
  refine reaches_split_uninit_focus (((rb.sp - 0x10a0#64) + 0xc70#64) + 16#64) 16 880 ?_
  refine reaches_split_uninit_focus ((((rb.sp - 0x10a0#64) + 0xc70#64) + 16#64) + 16#64) 8 872 ?_
  refine reaches_split_uninit_focus (((((rb.sp - 0x10a0#64) + 0xc70#64) + 16#64) + 16#64) + 8#64) 376 496 ?_
  refine reaches_split_uninit_focus ((((((rb.sp - 0x10a0#64) + 0xc70#64) + 16#64) + 16#64) + 8#64) + 376#64) 208 288 ?_
  refine reaches_split_uninit_focus (((((((rb.sp - 0x10a0#64) + 0xc70#64) + 16#64) + 16#64) + 8#64) + 376#64) + 208#64) 16 272 ?_
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hr : r = { r with
      sp := rb.sp - 0x10a0#64, x19 := outPtr, x21 := jm.inTag,
      x24 := L.w08, x26 := L.w80, x27 := L.w1f8, x28 := L.w1d8 } := by
    cases r; dsimp only at hr_sp hr_x19 hr_x21 hr_x24 hr_x26 hr_x27 hr_x28 ⊢
    subst hr_sp; subst hr_x19; subst hr_x21; subst hr_x24; subst hr_x26; subst hr_x27; subst hr_x28; rfl
  rw [hr]
  unfold FrameSavedOwn JoinStackReadOwn EpilogueStageOwn
  sym_steps 4
  sym_call (liftSym (deps.memcpy_ok .full L.b200))
  sym_steps 4
  have hrec_3a0 : (ptsTo ((rb.sp - 0x10a0#64) + 928#64) .full L.b200 ∗
      ptsTo ((rb.sp - 0x10a0#64) + 1304#64) .full (leBytes128 L.q378a ++ leBytes128 L.q378b) ∗
      ptsToU64 ((rb.sp - 0x10a0#64) + 1336#64) .full L.w398) ⊢
      |==> (ptsToUninit ((rb.sp - 0x10a0#64) + 928#64) 16 ∗
            ptsToUninit ((rb.sp - 0x10a0#64) + 944#64) 8 ∗
            ptsToUninit ((rb.sp - 0x10a0#64) + 952#64) 392) := by
    let spF := rb.sp - 0x10a0#64
    have u1 := bupd_uninit_join_off spF (o1 := 928) (o2 := 1304) (n1 := 376) (n2 := 32) (n := 408)
      (bupd_uninit_ptsTo _ _ h200) (bupd_uninit_ptsTo _ _ (pair128_len L.q378a L.q378b))
    have u2 := bupd_uninit_join_off spF (o1 := 928) (o2 := 1336) (n1 := 408) (n2 := 8) (n := 416)
      u1 (bupd_uninit_u64 _ L.w398)
    refine Entails.trans (by sep_perm) (Entails.trans u2 (bupd_mono (Entails.of_eq ?_)))
    rw [show (416 : Nat) = 16 + (8 + 392) from rfl, ptsToUninit_add (by decide),
        ptsToUninit_add (by decide), BitVec.add_assoc, ← BitVec.ofNat_add,
        BitVec.add_assoc, ← BitVec.ofNat_add]
  refine reaches_bupd_focus hrec_3a0 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  cases jm with
  | ct1Sampled tag htag =>
    dsimp only [JoinMode.inTag, JoinMode.outTag, JoinMode.payloadBytes] at hpack ⊢
    have hfree_stg : (ptsTo ((rb.sp - 0x10a0#64) + 480#64) .full b1e0 ∗
        ptsToU64 ((rb.sp - 0x10a0#64) + 512#64) .full w200 ∗
        ptsTo ((rb.sp - 0x10a0#64) + 528#64) .full b210 ∗
        ptsTo ((rb.sp - 0x10a0#64) + 912#64) .full b390) ⊢
        |==> (ptsToUninit ((rb.sp - 0x10a0#64) + 480#64) 32 ∗
              ptsToUninit ((rb.sp - 0x10a0#64) + 512#64) 8 ∗
              ptsToUninit ((rb.sp - 0x10a0#64) + 528#64) 376 ∗
              ptsToUninit ((rb.sp - 0x10a0#64) + 912#64) 16) := by
      let spF := rb.sp - 0x10a0#64
      have a1 : (ptsTo (spF + 480#64) .full b1e0 ∗ ptsToU64 (spF + 512#64) .full w200) ⊢
          |==> (ptsToUninit (spF + 480#64) 32 ∗ ptsToUninit (spF + 512#64) 8) :=
        Entails.trans (sepConj_mono (bupd_uninit_ptsTo _ _ hb1e0) (bupd_uninit_u64 _ _))
          (Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono (bupd_frame_l _ _)) (Entails.of_eq (bupd_trans _))))
      have a2 : (ptsTo (spF + 528#64) .full b210 ∗ ptsTo (spF + 912#64) .full b390) ⊢
          |==> (ptsToUninit (spF + 528#64) 376 ∗ ptsToUninit (spF + 912#64) 16) :=
        Entails.trans (sepConj_mono (bupd_uninit_ptsTo _ _ hb210) (bupd_uninit_ptsTo _ _ hb390))
          (Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono (bupd_frame_l _ _)) (Entails.of_eq (bupd_trans _))))
      refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono a1 a2) ?_)
      refine Entails.trans (bupd_frame_r _ _) (Entails.trans (bupd_mono (bupd_frame_l _ _)) ?_)
      rw [bupd_trans]; exact bupd_mono (by sep_perm)
    refine reaches_bupd_focus hfree_stg ?_ (hperm := by sep_frame; try exact Entails.rfl)
    have hpc : (shiftAtomPl pl statesRecvAtom.id ct1SampledJoinSubAtom.id 0x278c).atomAddr
        ct1SampledJoinSubAtom.id + 0x1b8#64 = pl.atomAddr statesRecvAtom.id + 0x2944#64 := by
      rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    have ht920 : L.toBytes.length = 920 := by
      unfold Ct1TailLayout.toBytes
      simp only [List.length_append, leBytes64_length, leBytes128_length, h1e8, h200, Nat.reduceAdd]
    rcases htag with rfl | rfl
    · sym_steps 15; sym_call (liftSym (deps.memcpy_ok .full L.b200))
      rw [leBytes128_word128_exact h1e8]; sym_steps 7; rw [hpc]
      refine reaches_bupd_focus (reclaim_join_upper_ad (rb.sp - 0x10a0#64) L h1e8 h200) ?_
        (hperm := by sep_frame; try exact Entails.rfl)
      refine reaches_drop_subAtom ct1SampledJoinSubAtom
        (shiftAtomPl pl statesRecvAtom.id ct1SampledJoinSubAtom.id 0x278c) ?_
      refine reaches_bind_regs fun rCur hrCur => ?_
      refine Reaches.mono_pre
        (by unfold JoinStackReadOwn EpilogueStageOwn FrameSavedOwn Carbon.ptsToU64
            sep_frame; try exact Entails.rfl)
        (join_load_2944 deps rb rCur (statesRecvStackNeed deps contracts) outPtr
          L b1d0 (leBytes128 L.q378a ++ leBytes128 L.q378b) L.w398 L.b200
          (rest := LogFilterOff pl dqLog logVal ∗ rest)
          hsp16 hsp_bnd hstk hout_al hout_bnd h1e8 hb1d0 (pair128_len L.q378a L.q378b) h200 hcode hpl
          (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]; rfl)
          (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
          fun fullBs hfull heq => hpack fullBs hfull ?_)
      rw [List.take_of_length_le (Nat.le_of_eq hfull), List.take_of_length_le (Nat.le_of_eq ht920),
          heq, hrCur]; unfold Ct1TailLayout.toBytes; dsimp only; simp only [List.append_assoc]
    · sym_steps 15; sym_call (liftSym (deps.memcpy_ok .full L.b200))
      rw [leBytes128_word128_exact h1e8]; sym_steps 7; rw [hpc]
      refine reaches_bupd_focus (reclaim_join_upper_ad (rb.sp - 0x10a0#64) L h1e8 h200) ?_
        (hperm := by sep_frame; try exact Entails.rfl)
      refine reaches_drop_subAtom ct1SampledJoinSubAtom
        (shiftAtomPl pl statesRecvAtom.id ct1SampledJoinSubAtom.id 0x278c) ?_
      refine reaches_bind_regs fun rCur hrCur => ?_
      refine Reaches.mono_pre
        (by unfold JoinStackReadOwn EpilogueStageOwn FrameSavedOwn Carbon.ptsToU64
            sep_frame; try exact Entails.rfl)
        (join_load_2944 deps rb rCur (statesRecvStackNeed deps contracts) outPtr
          L b1d0 (leBytes128 L.q378a ++ leBytes128 L.q378b) L.w398 L.b200
          (rest := LogFilterOff pl dqLog logVal ∗ rest)
          hsp16 hsp_bnd hstk hout_al hout_bnd h1e8 hb1d0 (pair128_len L.q378a L.q378b) h200 hcode hpl
          (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]; rfl)
          (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
          fun fullBs hfull heq => hpack fullBs hfull ?_)
      rw [List.take_of_length_le (Nat.le_of_eq hfull), List.take_of_length_le (Nat.le_of_eq ht920),
          heq, hrCur]; unfold Ct1TailLayout.toBytes; dsimp only; simp only [List.append_assoc]
  | ct1Ack =>
    dsimp only [JoinMode.inTag, JoinMode.outTag, JoinMode.payloadBytes] at hpack ⊢
    unfold LogFilterOff
    refine reaches_pure_focus (φ := logVal.toNat ≤ 1) ?_
      (hperm := by sep_frame; try exact Entails.rfl); intro hlog_le
    have hlog_le2 := logFilter_le_two hlog_le
    have hb200_sp := split_b200_sp (rb.sp - 0x10a0#64) L.b200 h200
    sep_rw [Entails.of_eq hb200_sp]
    refine reaches_bupd_focus (free_b210_b390 (rb.sp - 0x10a0#64) b210 b390 hb210 hb390) ?_
      (hperm := by sep_frame; try exact Entails.rfl)
    have ht16 : (L.b200.take 16).length = 16 := by simp [h200]
    have ht8 : ((L.b200.drop 16).take 8).length = 8 := by simp [h200]
    sym_steps 10
    have hpc0 : (shiftAtomPl pl statesRecvAtom.id ct1SampledJoinSubAtom.id 0x278c).atomAddr
        ct1SampledJoinSubAtom.id + 0x120#64 = pl.atomAddr statesRecvAtom.id + 0x28ac#64 := by
      rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc0]
    refine reaches_switch_subAtom ct1SampledJoinSubAtom ct1SampledJoinLogCSubAtom
      (shiftAtomPl pl statesRecvAtom.id ct1SampledJoinSubAtom.id 0x278c) 0x2894 0x18 hcode rfl
      ct1SampledJoinLogCSubAtom_ok fun _ _ _ => ?_
    sym_steps 6
    rw [leBytes128_word128_exact h1e8, leBytes128_word128_exact ht16, leBytes64_word64_exact ht8]
    rw [← shiftAtomPl_symAddr_apply pl statesRecvAtom.id ct1SampledJoinLogCSubAtom.id 0x2894 extMaxLogLevelFilterSym]
    sym_steps 4
    rw [shiftAtomPl_symAddr_apply pl statesRecvAtom.id ct1SampledJoinLogCSubAtom.id 0x2894 extMaxLogLevelFilterSym]
    have hpc1 : (shiftAtomPl pl statesRecvAtom.id ct1SampledJoinLogCSubAtom.id 0x2894).atomAddr
        ct1SampledJoinLogCSubAtom.id + 0x90#64 = pl.atomAddr statesRecvAtom.id + 0x2924#64 := by
      rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc1]
    refine reaches_switch_subAtom ct1SampledJoinLogCSubAtom ct1SampledJoin2924SubAtom
      (shiftAtomPl pl statesRecvAtom.id ct1SampledJoinLogCSubAtom.id 0x2894) 0x2924 0 hcode rfl
      ct1SampledJoin2924SubAtom_ok fun _ _ _ => ?_
    sym_steps 8
    rw [leBytes128_word128_exact h1e8, leBytes128_word128_exact ht16, leBytes64_word64_exact ht8]
    have hpc : (shiftAtomPl pl statesRecvAtom.id ct1SampledJoin2924SubAtom.id 0x2924).atomAddr
        ct1SampledJoin2924SubAtom.id + 0x20#64 = pl.atomAddr statesRecvAtom.id + 0x2944#64 := by
      rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc]
    let b210' := L.b200.take 24 ++ b210.drop 24
    have hb210' : b210'.length = 376 := by simp [b210', h200, hb210]
    have hm_b210 : (ptsTo ((rb.sp - 0x10a0#64) + 528#64) .full (L.b200.take 16) ∗
        ptsTo ((rb.sp - 0x10a0#64) + 544#64) .full ((L.b200.drop 16).take 8) ∗
        ptsTo ((rb.sp - 0x10a0#64) + 552#64) .full (b210.drop 24)) =
        ptsTo ((rb.sp - 0x10a0#64) + 528#64) .full b210' := by
      rw [ptsTo_merge_off (rb.sp - 0x10a0#64) 544 552 ((L.b200.drop 16).take 8) (b210.drop 24) (by simp [ht8]) (by simp [ht8, hb210]),
          ptsTo_merge_off (rb.sp - 0x10a0#64) 528 544 (L.b200.take 16) _ (by simp [ht16]) (by simp [ht16, ht8, hb210]),
          ← List.append_assoc, ← List.take_add]
    sep_rw [Entails.of_eq hm_b210]
    sep_rw [Entails.of_eq hb200_sp.symm]
    refine reaches_bupd_focus (reclaim_join_upper_bc (rb.sp - 0x10a0#64) L h1e8 h200) ?_
      (hperm := by sep_frame; try exact Entails.rfl)
    have hlog_pack : ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ⊢
        LogFilterOff pl dqLog logVal := pure_sepConj_intro_left hlog_le Entails.rfl
    refine reaches_bupd_focus (Entails.trans hlog_pack (bupd_intro _)) ?_
      (hperm := by sep_frame; try exact Entails.rfl)
    refine reaches_drop_subAtom ct1SampledJoin2924SubAtom
      (shiftAtomPl pl statesRecvAtom.id ct1SampledJoin2924SubAtom.id 0x2924) ?_
    refine reaches_bind_regs fun rCur hrCur => ?_
    refine Reaches.mono_pre
      (by dsimp only [JoinStackReadOwn, EpilogueStageOwn, FrameSavedOwn, Carbon.ptsToU64]
          sep_frame; try exact Entails.rfl)
      (join_load_2944 deps rb rCur (statesRecvStackNeed deps contracts) outPtr
        L b1d0 b1e0 w200 b210'
        (rest := LogFilterOff pl dqLog logVal ∗ rest)
        hsp16 hsp_bnd hstk hout_al hout_bnd h1e8 hb1d0 hb1e0 hb210' hcode hpl
        (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]; rfl)
        (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
        fun fullBs hfull heq => hpack fullBs hfull ?_)
    have hx21_11 : rCur.x21 = 11#64 := by rw [hrCur]; rfl
    rw [hx21_11] at heq
    let p536 := leBytes64 11#64 ++ L.toBytes.take 528
    have hp536 : p536.length = 8 + 528 := by
      dsimp only [p536]; rw [take528_eq L h1e8 h200]; unfold prefix528
      have hp24 : (L.b200.take 24).length = 24 := by simp [h200]
      simp only [List.length_append, leBytes64_length, leBytes128_length, h1e8, hp24, Nat.reduceAdd]
    have hall : fullBs = p536 ++ (b210.drop 24 ++ (b1e0 ++ leBytes64 w200)) := by
      rw [heq]; dsimp only [p536, b210']; rw [take528_eq L h1e8 h200]; unfold prefix528; simp only [List.append_assoc]
    rw [hall, ← hp536, List.take_left]
  | ekRecvCt1Sampled =>
    dsimp only [JoinMode.inTag, JoinMode.outTag, JoinMode.payloadBytes] at hpack ⊢
    unfold LogFilterOff
    refine reaches_pure_focus (φ := logVal.toNat ≤ 1) ?_
      (hperm := by sep_frame; try exact Entails.rfl); intro hlog_le
    have hlog_le2 := logFilter_le_two hlog_le
    have hb200_sp := split_b200_sp (rb.sp - 0x10a0#64) L.b200 h200
    sep_rw [Entails.of_eq hb200_sp]
    refine reaches_bupd_focus (free_b210_b390 (rb.sp - 0x10a0#64) b210 b390 hb210 hb390) ?_
      (hperm := by sep_frame; try exact Entails.rfl)
    have ht16 : (L.b200.take 16).length = 16 := by simp [h200]
    have ht8 : ((L.b200.drop 16).take 8).length = 8 := by simp [h200]
    sym_steps 17
    rw [leBytes128_word128_exact h1e8, leBytes128_word128_exact ht16, leBytes64_word64_exact ht8]
    rw [← shiftAtomPl_symAddr_apply pl statesRecvAtom.id ct1SampledJoinSubAtom.id 0x278c extMaxLogLevelFilterSym]
    sym_steps 4
    rw [shiftAtomPl_symAddr_apply pl statesRecvAtom.id ct1SampledJoinSubAtom.id 0x278c extMaxLogLevelFilterSym]
    have hpc0 : (shiftAtomPl pl statesRecvAtom.id ct1SampledJoinSubAtom.id 0x278c).atomAddr
        ct1SampledJoinSubAtom.id + 0x108#64 = pl.atomAddr statesRecvAtom.id + 0x2894#64 := by
      rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc0]
    refine reaches_switch_subAtom ct1SampledJoinSubAtom ct1SampledJoinLogCSubAtom
      (shiftAtomPl pl statesRecvAtom.id ct1SampledJoinSubAtom.id 0x278c) 0x2894 0 hcode rfl
      ct1SampledJoinLogCSubAtom_ok fun _ _ _ => ?_
    sym_steps 6
    have hpc1 : (shiftAtomPl pl statesRecvAtom.id ct1SampledJoinLogCSubAtom.id 0x2894).atomAddr
        ct1SampledJoinLogCSubAtom.id + 0xa4#64 = pl.atomAddr statesRecvAtom.id + 0x2938#64 := by
      rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc1]
    refine reaches_switch_subAtom ct1SampledJoinLogCSubAtom ct1SampledJoin2924SubAtom
      (shiftAtomPl pl statesRecvAtom.id ct1SampledJoinLogCSubAtom.id 0x2894) 0x2924 0x14 hcode rfl
      ct1SampledJoin2924SubAtom_ok fun _ _ _ => ?_
    sym_steps 3
    rw [leBytes128_word128_exact h1e8, leBytes128_word128_exact ht16, leBytes64_word64_exact ht8]
    have hpc : (shiftAtomPl pl statesRecvAtom.id ct1SampledJoin2924SubAtom.id 0x2924).atomAddr
        ct1SampledJoin2924SubAtom.id + 0x20#64 = pl.atomAddr statesRecvAtom.id + 0x2944#64 := by
      rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc]
    let b210' := L.b200.take 24 ++ b210.drop 24
    have hb210' : b210'.length = 376 := by simp [b210', h200, hb210]
    have hm_b210 : (ptsTo ((rb.sp - 0x10a0#64) + 528#64) .full (L.b200.take 16) ∗
        ptsTo ((rb.sp - 0x10a0#64) + 544#64) .full ((L.b200.drop 16).take 8) ∗
        ptsTo ((rb.sp - 0x10a0#64) + 552#64) .full (b210.drop 24)) =
        ptsTo ((rb.sp - 0x10a0#64) + 528#64) .full b210' := by
      rw [ptsTo_merge_off (rb.sp - 0x10a0#64) 544 552 ((L.b200.drop 16).take 8) (b210.drop 24) (by simp [ht8]) (by simp [ht8, hb210]),
          ptsTo_merge_off (rb.sp - 0x10a0#64) 528 544 (L.b200.take 16) _ (by simp [ht16]) (by simp [ht16, ht8, hb210]),
          ← List.append_assoc, ← List.take_add]
    sep_rw [Entails.of_eq hm_b210]
    sep_rw [Entails.of_eq hb200_sp.symm]
    refine reaches_bupd_focus (reclaim_join_upper_bc (rb.sp - 0x10a0#64) L h1e8 h200) ?_
      (hperm := by sep_frame; try exact Entails.rfl)
    have hlog_pack : ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ⊢
        LogFilterOff pl dqLog logVal := pure_sepConj_intro_left hlog_le Entails.rfl
    refine reaches_bupd_focus (Entails.trans hlog_pack (bupd_intro _)) ?_
      (hperm := by sep_frame; try exact Entails.rfl)
    refine reaches_drop_subAtom ct1SampledJoin2924SubAtom
      (shiftAtomPl pl statesRecvAtom.id ct1SampledJoin2924SubAtom.id 0x2924) ?_
    refine reaches_bind_regs fun rCur hrCur => ?_
    refine Reaches.mono_pre
      (by dsimp only [JoinStackReadOwn, EpilogueStageOwn, FrameSavedOwn, Carbon.ptsToU64]
          sep_frame; try exact Entails.rfl)
      (join_load_2944 deps rb rCur (statesRecvStackNeed deps contracts) outPtr
        L b1d0 b1e0 w200 b210'
        (rest := LogFilterOff pl dqLog logVal ∗ rest)
        hsp16 hsp_bnd hstk hout_al hout_bnd h1e8 hb1d0 hb1e0 hb210' hcode hpl
        (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]; rfl)
        (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
        fun fullBs hfull heq => hpack fullBs hfull ?_)
    have hx21_10 : rCur.x21 = 10#64 := by rw [hrCur]; rfl
    rw [hx21_10] at heq
    let p536 := leBytes64 10#64 ++ L.toBytes.take 528
    have hp536 : p536.length = 8 + 528 := by
      dsimp only [p536]; rw [take528_eq L h1e8 h200]; unfold prefix528
      have hp24 : (L.b200.take 24).length = 24 := by simp [h200]
      simp only [List.length_append, leBytes64_length, leBytes128_length, h1e8, hp24, Nat.reduceAdd]
    have hall : fullBs = p536 ++ (b210.drop 24 ++ (b1e0 ++ leBytes64 w200)) := by
      rw [heq]; dsimp only [p536, b210']; rw [take528_eq L h1e8 h200]; unfold prefix528; simp only [List.append_assoc]
    rw [hall, ← hp536, List.take_left]
  | ct2Sampled =>
    dsimp only [JoinMode.inTag, JoinMode.outTag, JoinMode.payloadBytes] at hpack ⊢
    sym_steps 11
    have hpc : (shiftAtomPl pl statesRecvAtom.id ct1SampledJoinSubAtom.id 0x278c).atomAddr
        ct1SampledJoinSubAtom.id + 0x20c#64 = pl.atomAddr statesRecvAtom.id + 0x2998#64 := by
      rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc]
    refine reaches_bupd_focus (reclaim_join_upper_ad (rb.sp - 0x10a0#64) L h1e8 h200) ?_
      (hperm := by sep_frame; try exact Entails.rfl)
    refine reaches_drop_subAtom ct1SampledJoinSubAtom
      (shiftAtomPl pl statesRecvAtom.id ct1SampledJoinSubAtom.id 0x278c) ?_
    refine reaches_bind_regs fun rCur hrCur => ?_
    exact Reaches.mono_pre
      (by dsimp only [JoinStackReadOwn, EpilogueStageOwn, FrameSavedOwn, Carbon.ptsToU64]
          sep_frame; try exact Entails.rfl)
      (join_modeD_2998 deps rb rCur (statesRecvStackNeed deps contracts) outPtr
        dqLog logVal L b1d0 b1e0 w200 b210 b390
        (rest := rest)
        hsp16 hsp_bnd hstk hout_al hout_bnd hb1d0 hb1e0 hb210 hb390 hcode hpl
        (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
        hpack)

end LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledJoin
