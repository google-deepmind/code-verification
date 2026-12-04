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
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmBase -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `States::recv` Simple Arm Combinators & `448`-Byte Layout (`StatesRecvArmSimpleAux`)

Shared context/veneer/budget helpers, prologue dispatch & result-packing combinators, and `448`-byte
(`Words448`) register/stack split-merge lemmas for `StatesRecvArmSimple*` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleAux

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Dfrac SepPersistent Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk
  ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn StackBelow Reaches ptsToUninit_add
  sepConj_mono sepConj_mono_right sepExists_intro sepExists_mono
  pure_sepConj_elim_left pure_sepConj_intro_left bupd_intro
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Message MessagePayload States StatesResult V1Recv spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn ChunkOwn MessageOwn extMaxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound reaches_exists_elim_left)
open LibsignalBinary.Proofs.Spqr.StatesDefs (StatesOwn)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (statesRecvAtom OptEpochSecretOwn StatesRecvResultOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  statesRecvJtAtom SpqrRecvPlacement SpqrRecvCodeCtx LogFilterOff
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (SpqrChunkedRecvContracts)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed sp_sub_toNat sp_sub_add_bnd_al8
  leBytes64_length leBytes128_length leBytes128_word128_exact bs_split bs_words1 bs_words4
  ptsTo_merge_zero ptsTo_merge_off DropVecSlot spqrByteVecOwn_to_dropVecSlot
  reaches_pure_focus reaches_bupd_focus bupd_uninit_ptsTo bupd_uninit_join_zero bupd_uninit_join_off
  pack_epochOutOfRange_result pack_optEpochSecret_none
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (shiftAtomPl checkSubCodeAtom reaches_with_subAtom)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmBase (
  FrameSavedOwn EpilogueStageOwn epilogueStage_reclaim ValidRecvTagEntry prologue_dispatch_ok epilogueStateBytes
)

/-! ## 1. Context, Veneer, Budget, Focus, & Stack Reclaim Helpers -/

theorem codeCtx_statesRecv {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl) :
    ctx ⊢ CodeAtomLoaded statesRecvAtom pl := by
  refine Entails.trans hctx ?_; unfold SpqrRecvCodeCtx; sep_frame

theorem codeCtx_jt {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl) :
    ctx ⊢ RODataAtomLoaded statesRecvJtAtom pl := by
  refine Entails.trans hctx ?_; unfold SpqrRecvCodeCtx; sep_frame

theorem ven_statesRecv {pl : LinkPlacement} (hpl : SpqrRecvPlacement pl) (off : Nat)
    (hmem : off ∈ ChunkedRecvPlacement.statesRecvCallOffsets := by decide) :
    pl.veneerAt statesRecvAtom.id off = none :=
  hpl.ven_states_recv off hmem

theorem reaches_of_abiCallOk_frame {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx F P : SepProp} {spec : AbiSpec} {rb0 rb : MachineRegs} {cap : Nat}
    {Q : MachineRegs → SepProp}
    (hok : AbiCallOk onExit entry ctx spec)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_eq : rb.sp = rb0.sp) (hx30_eq : rb.x30 = rb0.x30)
    (hcs0 : CalleeSavedPreserved rb0 rb)
    (hneed : spec.stackNeed ≤ cap)
    (hpre : P ⊢ spec.pre rb ∗ F)
    (hpost : ∀ rb', CalleeSavedPreserved rb rb' → spec.post rb rb' ∗ F ⊢ Q rb') :
    Reaches onExit entry (ctx ∗ regsOwn rb ∗ StackBelow rb0.sp cap ∗ P)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗ Q rb') := by
  have hf := (AbiCallOk.frame F hok) rb cap hsp hneed
  dsimp only [AbiSpec.frame] at hf
  rw [hsp_eq, hx30_eq] at hf
  refine Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hpre))) ?_
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' => ?_)) hf
  refine pure_sepConj_elim_left fun hcs =>
    pure_sepConj_intro_left (CalleeSavedPreserved.trans hcs0 hcs) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (hpost rb' hcs))

theorem reaches_drop_vec_off {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pall R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (base : BitVec 64) (o0 o1 o2 : Nat)
    (bs : List (BitVec 8))
    (hk : ∀ (cap dPtr : BitVec 64),
      Reaches onExit pc
        ((ptsToU64 (base + BitVec.ofNat 64 o0) .full cap ∗
          ptsToU64 (base + BitVec.ofNat 64 o1) .full dPtr ∗
          ptsToUninit (base + BitVec.ofNat 64 o2) 8 ∗
          DropVecSlot block cap dPtr) ∗ R) post)
    (ho1 : o0 + 8 = o1 := by decide) (ho2 : o0 + 16 = o2 := by decide)
    (hperm : Pall ⊢ SpqrByteVecOwn block (base + BitVec.ofNat 64 o0) .full bs ∗ R := by
      sep_frame; try exact Entails.rfl) :
    Reaches onExit pc Pall post := by
  subst ho1; subst ho2
  have ha1 : (base + BitVec.ofNat 64 o0) + 8#64 = base + BitVec.ofNat 64 (o0 + 8) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha2 : (base + BitVec.ofNat 64 o0) + 16#64 = base + BitVec.ofNat 64 (o0 + 16) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine reaches_bupd_focus
    (spqrByteVecOwn_to_dropVecSlot block (base + BitVec.ofNat 64 o0) bs) ?_ (hperm := hperm)
  refine reaches_exists_elim_left fun cap => ?_
  refine reaches_exists_elim_left fun dPtr => ?_
  rw [ha1, ha2]; exact hk cap dPtr

theorem reaches_subAtom_focus {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Pall rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (atom subAtom : Carbon.ObjLink.CodeAtom) (startOff localOff : Nat) {offBv : BitVec 64}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff : offBv = BitVec.ofNat 64 (startOff + localOff) := by decide)
    (hok : checkSubCodeAtom atom subAtom startOff = true := by decide)
    (hk :
      let plSub := shiftAtomPl pl atom.id subAtom.id startOff
      let ctxSub := CodeAtomLoaded subAtom plSub ∗ ctx
      (ctxSub ⊢ CodeAtomLoaded subAtom plSub) →
      (∀ {sym : String} {spec : AbiSpec},
        AbiCallOk onExit (pl.symAddr sym) ctx spec →
        AbiCallOk onExit (plSub.symAddr sym) ctxSub spec) →
      (∀ {calleeId : Carbon.ObjLink.AtomId} {spec : AbiSpec},
        AbiCallOk onExit (pl.atomAddr calleeId) ctx spec →
        calleeId ≠ subAtom.id →
        AbiCallOk onExit (plSub.atomAddr calleeId) ctxSub spec) →
      Reaches onExit (plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff)
        (ctxSub ∗ rest) post)
    (hperm : Pall ⊢ ctx ∗ rest := by sep_frame; try exact Entails.rfl) :
    Reaches onExit (pl.atomAddr atom.id + offBv) Pall post :=
  Reaches.mono_pre hperm (reaches_with_subAtom atom subAtom startOff localOff hcode hoff hok hk)

theorem stackNeed_ge_frame {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m) :
    0x10a0 ≤ statesRecvStackNeed deps contracts := by
  unfold statesRecvStackNeed; omega

theorem callee_simple_stack_bounds {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m) :
    let sn := statesRecvStackNeed deps contracts
    deps.deallocSN ≤ sn - 0x10a0 ∧ deps.deallocSN ≤ sn ∧
    deps.dropSortedSet16SN ≤ sn - 0x10a0 ∧ deps.dropCt2SampledSN ≤ sn ∧
    deps.dropEkRecvCt1SampledSN ≤ sn - 0x10a0 ∧
    contracts.ct2NextSN ≤ sn - 0x10a0 ∧ contracts.ekRecvAckSN ≤ sn - 0x10a0 := by
  dsimp only
  let mx := StatesRecvArmHelpers.statesRecvMaxCalleeSN deps contracts
  have h1 : deps.deallocSN ≤ mx := by
    dsimp only [mx]; unfold StatesRecvArmHelpers.statesRecvMaxCalleeSN
    exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have h5 : deps.dropSortedSet16SN ≤ mx := by
    dsimp only [mx]; unfold StatesRecvArmHelpers.statesRecvMaxCalleeSN
    iterate 5 refine Nat.le_trans ?_ (Nat.le_max_right _ _)
    exact Nat.le_max_left _ _
  have h6 : deps.dropCt2SampledSN ≤ mx := by
    dsimp only [mx]; unfold StatesRecvArmHelpers.statesRecvMaxCalleeSN
    iterate 6 refine Nat.le_trans ?_ (Nat.le_max_right _ _)
    exact Nat.le_max_left _ _
  have h7 : deps.dropEkRecvCt1SampledSN ≤ mx := by
    dsimp only [mx]; unfold StatesRecvArmHelpers.statesRecvMaxCalleeSN
    iterate 7 refine Nat.le_trans ?_ (Nat.le_max_right _ _)
    exact Nat.le_max_left _ _
  have h11 : contracts.ct2NextSN ≤ mx := by
    dsimp only [mx]; unfold StatesRecvArmHelpers.statesRecvMaxCalleeSN
    iterate 11 refine Nat.le_trans ?_ (Nat.le_max_right _ _)
    exact Nat.le_max_left _ _
  have h15 : contracts.ekRecvAckSN ≤ mx := by
    dsimp only [mx]; unfold StatesRecvArmHelpers.statesRecvMaxCalleeSN
    iterate 15 refine Nat.le_trans ?_ (Nat.le_max_right _ _)
    exact Nat.le_max_left _ _
  unfold statesRecvStackNeed; dsimp only [mx] at *; omega

theorem logFilter_le_two {logVal : BitVec 64} (h : logVal.toNat ≤ 1) :
    decide (logVal ≤ 2#64) = true :=
  decide_eq_true (by rw [BitVec.le_def]; change logVal.toNat ≤ 2; omega)

theorem epoch_le_decide {a b : BitVec 64} (h : ¬ (b < a)) :
    decide (a ≤ b) = true :=
  decide_eq_true (by rw [BitVec.le_def]; rw [BitVec.lt_def] at h; omega)

theorem savedRegs_align {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ sp.toNat) :
    ((sp - 0x10a0#64) + 0x1000#64).toNat % 8 = 0 ∧
    ((sp - 0x10a0#64) + 0x1000#64).toNat + 0xa0 ≤ 2 ^ 64 ∧
    ((sp - 0x10a0#64) + 0x1000#64).toNat % 16 = 0 := by
  have hb := sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := 0x1000) (sz := 0xa0)
    (by decide) (by decide) (by decide) (by decide)
  have hsub_sp := sp_sub_toNat (sp := sp) (frame := 0x10a0) hsp_bnd (by decide)
  have h4096 : (0x1000#64 : BitVec 64).toNat = 4096 := rfl
  have hlt : (sp - 0x10a0#64).toNat + 4096 < 2 ^ 64 := by
    rw [hsub_sp]; have := sp.isLt; omega
  have hadd16 : ((sp - 0x10a0#64) + 0x1000#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_add, h4096, Nat.mod_eq_of_lt hlt, hsub_sp]; omega
  exact ⟨hb.2, hb.1, hadd16⟩

theorem reclaim_prologue_frame (spF : BitVec 64) (spill424 : List (BitVec 8))
    (w1b0 w1b8 w1c0 w1c8 : BitVec 64) (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (hspill : spill424.length = 424) (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16) :
    (ptsTo spF .full (leBytes64 0#64 ++ spill424) ∗
     EpilogueStageOwn spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
     ptsToUninit (spF + 0x3a0#64) 0x370 ∗
     ptsToUninit (spF + 0x710#64) 0x380 ∗
     ptsToUninit (spF + 0xa90#64) 0x570) ⊢
      |==> ptsToUninit spF 0x1000 := by
  have hlow : ptsTo spF .full (leBytes64 0#64 ++ spill424) ⊢ |==> ptsToUninit spF 0x1b0 :=
    bupd_uninit_ptsTo spF _ (by simp [hspill])
  have hstg := epilogueStage_reclaim spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
    hb1d0 hb1e0 hb210 hb390
  have hhi1 : (ptsToUninit (spF + 0x710#64) 0x380 ∗ ptsToUninit (spF + 0xa90#64) 0x570) ⊢
      |==> ptsToUninit (spF + 0x710#64) 0x8f0 :=
    bupd_uninit_join_off spF (o1 := 0x710) (o2 := 0xa90) (n1 := 0x380) (n2 := 0x570) (n := 0x8f0)
      (bupd_intro _) (bupd_intro _)
  have hhi2 : (ptsToUninit (spF + 0x3a0#64) 0x370 ∗
      (ptsToUninit (spF + 0x710#64) 0x380 ∗ ptsToUninit (spF + 0xa90#64) 0x570)) ⊢
      |==> ptsToUninit (spF + 0x3a0#64) 0xc60 :=
    bupd_uninit_join_off spF (o1 := 0x3a0) (o2 := 0x710) (n1 := 0x370) (n2 := 0x8f0) (n := 0xc60)
      (bupd_intro _) hhi1
  have hmid : (EpilogueStageOwn spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
      (ptsToUninit (spF + 0x3a0#64) 0x370 ∗
       (ptsToUninit (spF + 0x710#64) 0x380 ∗ ptsToUninit (spF + 0xa90#64) 0x570))) ⊢
      |==> ptsToUninit (spF + 0x1b0#64) 0xe50 :=
    bupd_uninit_join_off spF (o1 := 0x1b0) (o2 := 0x3a0) (n1 := 496) (n2 := 0xc60) (n := 0xe50)
      hstg hhi2
  exact Entails.trans (by sep_perm)
    (bupd_uninit_join_zero spF (n1 := 0x1b0) (n2 := 0xe50) (n := 0x1000) hlow hmid)

theorem merge_epilogue_upper_uninit (spF : BitVec 64) :
    (ptsToUninit (spF + 0x3a0#64) 0x370 ∗
     ptsToUninit (spF + 0x710#64) 0x380 ∗
     ptsToUninit (spF + 0xa90#64) 0x570) = ptsToUninit (spF + 0x3a0#64) 0xc60 := by
  have h1 : (ptsToUninit (spF + 0x710#64) 0x380 ∗ ptsToUninit (spF + 0xa90#64) 0x570) =
      ptsToUninit (spF + 0x710#64) 0x8f0 := by
    have := ptsToUninit_add (addr := spF + 0x710#64) (m := 0x380) (n := 0x570) (by decide)
    rw [BitVec.add_assoc] at this; exact this.symm
  have h2 : (ptsToUninit (spF + 0x3a0#64) 0x370 ∗ ptsToUninit (spF + 0x710#64) 0x8f0) =
      ptsToUninit (spF + 0x3a0#64) 0xc60 := by
    have := ptsToUninit_add (addr := spF + 0x3a0#64) (m := 0x370) (n := 0x8f0) (by decide)
    rw [BitVec.add_assoc] at this; exact this.symm
  rw [h1, h2]

/-! ## 2. Opaque Payload Tail, Postcondition Packing, & Prologue Entry Combinators -/

@[expose] def MsgPayloadOwn (ptr : BitVec 64) (dq : Dfrac)
    (payload : MessagePayload spqrPolyApi) : SepProp :=
  match payload with
  | .none =>
    ∃ₛ tail : List (BitVec 8), ⌜tail.length = 39⌝ ∗ ptsToU8 (ptr + 8#64) dq 0#8 ∗ ptsTo (ptr + 9#64) dq tail
  | .hdr c =>
    ∃ₛ p0 p1 : List (BitVec 8), ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (ptr + 8#64) dq 1#8 ∗
      ptsTo (ptr + 9#64) dq p0 ∗ ChunkOwn (ptr + 0x0a#64) dq c ∗ ptsTo (ptr + 0x2c#64) dq p1
  | .ek c =>
    ∃ₛ p0 p1 : List (BitVec 8), ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (ptr + 8#64) dq 2#8 ∗
      ptsTo (ptr + 9#64) dq p0 ∗ ChunkOwn (ptr + 0x0a#64) dq c ∗ ptsTo (ptr + 0x2c#64) dq p1
  | .ekCt1Ack c =>
    ∃ₛ p0 p1 : List (BitVec 8), ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (ptr + 8#64) dq 3#8 ∗
      ptsTo (ptr + 9#64) dq p0 ∗ ChunkOwn (ptr + 0x0a#64) dq c ∗ ptsTo (ptr + 0x2c#64) dq p1
  | .ct1Ack _ =>
    ∃ₛ tail : List (BitVec 8), ⌜tail.length = 39⌝ ∗ ptsToU8 (ptr + 8#64) dq 4#8 ∗ ptsTo (ptr + 9#64) dq tail
  | .ct1 c =>
    ∃ₛ p0 p1 : List (BitVec 8), ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (ptr + 8#64) dq 5#8 ∗
      ptsTo (ptr + 9#64) dq p0 ∗ ChunkOwn (ptr + 0x0a#64) dq c ∗ ptsTo (ptr + 0x2c#64) dq p1
  | .ct2 c =>
    ∃ₛ p0 p1 : List (BitVec 8), ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsToU8 (ptr + 8#64) dq 6#8 ∗
      ptsTo (ptr + 9#64) dq p0 ∗ ChunkOwn (ptr + 0x0a#64) dq c ∗ ptsTo (ptr + 0x2c#64) dq p1

theorem messageOwn_eq (ptr : BitVec 64) (dq : Dfrac) (msg : Message spqrPolyApi) :
    MessageOwn ptr dq msg =
      (⌜ptr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 ptr dq msg.epoch ∗ MsgPayloadOwn ptr dq msg.payload) := rfl

@[expose] def RecvPostOut {F : ShaCompress}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr : BitVec 64) (res : StatesResult (V1Recv spqrPolyApi (spqrAuthApi F)))
    (msgFull extraPost : SepProp) (physAvail slotsAvail physNeed slotsNeed : Nat) : SepProp :=
  ∃ₛ physAfter slotsAfter : Nat,
    ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
    StatesRecvResultOwn block outPtr .full res ∗ ptsToUninit selfPtr 928 ∗
    msgFull ∗ heap physAfter slotsAfter ∗ extraPost

theorem pack_recvPostOut_epochErr {F : ShaCompress}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr epMsg : BitVec 64) (pad7 pad8 tail928 : List (BitVec 8))
    {res : StatesResult (V1Recv spqrPolyApi (spqrAuthApi F))} (msgFull extraPost : SepProp)
    (physAvail slotsAvail physNeed slotsNeed physAfter slotsAfter : Nat)
    (hres : res = .error (.err (.epochOutOfRange epMsg)))
    (hpa : physAvail - physNeed ≤ physAfter) (hsa : slotsAvail - slotsNeed ≤ slotsAfter)
    (hout : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hp7 : pad7.length = 7) (hp8 : pad8.length = 8) (ht928 : tail928.length = 928) :
    ((ptsToU64 outPtr .full vecNoneNicheWord ∗ ptsToU8 (outPtr + 8#64) .full 4#8 ∗
      ptsTo (outPtr + 9#64) .full pad7 ∗ ptsToU64 (outPtr + 0x10#64) .full epMsg ∗
      ptsTo (outPtr + 0x18#64) .full pad8 ∗ ptsTo (outPtr + 0x20#64) .full tail928) ∗
     ptsToUninit selfPtr 928 ∗ msgFull ∗ heap physAfter slotsAfter ∗ extraPost) ⊢
      RecvPostOut heap block outPtr selfPtr res msgFull extraPost
        physAvail slotsAvail physNeed slotsNeed := by
  subst hres
  have herr := pack_epochOutOfRange_result (F := F) block outPtr epMsg pad7 pad8 tail928 hout hp7 hp8 ht928
  unfold RecvPostOut
  refine Entails.trans (sepConj_mono herr Entails.rfl) ?_
  refine Entails.trans ?_ (sepExists_intro
    (fun pa => ∃ₛ sa, ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      StatesRecvResultOwn block outPtr .full (.error (.err (.epochOutOfRange epMsg))) ∗
      ptsToUninit selfPtr 928 ∗ msgFull ∗ heap pa sa ∗ extraPost) physAfter)
  refine Entails.trans ?_ (sepExists_intro
    (fun sa => ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      StatesRecvResultOwn block outPtr .full (.error (.err (.epochOutOfRange epMsg))) ∗
      ptsToUninit selfPtr 928 ∗ msgFull ∗ heap physAfter sa ∗ extraPost) slotsAfter)
  exact pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl

theorem pack_recvPostOut_ok_none {F : ShaCompress}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr : BitVec 64) (r : MachineRegs)
    (w1b0 w1b8 w1c0 w1c8 : BitVec 64) (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (st' : States spqrPolyApi (spqrAuthApi F))
    {res : StatesResult (V1Recv spqrPolyApi (spqrAuthApi F))}
    {H : SepProp} (msgFull extraPost : SepProp)
    (physAvail slotsAvail physNeed slotsNeed physAfter slotsAfter : Nat)
    (hres : res = .ok { key := none, state := st' }) (hx22 : r.x22 = vecNoneNicheWord)
    (hpa : physAvail - physNeed ≤ physAfter) (hsa : slotsAvail - slotsNeed ≤ slotsAfter)
    (hout : outPtr.toNat + 960 ≤ 2 ^ 64) (hb1d0 : b1d0.length = 16)
    (hst : (ptsTo outPtr .full (epilogueStateBytes r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390) ∗ H) ⊢
      StatesOwn block outPtr .full st') :
    (ptsTo outPtr .full (epilogueStateBytes r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390) ∗
     ptsTo (outPtr + 0x3a0#64) .full (leBytes64 r.x22 ++ (leBytes64 r.x20 ++ b1d0)) ∗
     (H ∗ ptsToUninit selfPtr 928 ∗ msgFull ∗ heap physAfter slotsAfter ∗ extraPost)) ⊢
      |==> RecvPostOut heap block outPtr selfPtr res msgFull extraPost
        physAvail slotsAvail physNeed slotsNeed := by
  subst hres; refine Entails.trans ?_ (bupd_intro _); rw [hx22]
  have hopt := pack_optEpochSecret_none block (outPtr + 0x3a0#64) r.x20 b1d0
    (add_ofNat_bound (n1 := 0x3a0) (n2 := 0x20) hout) hb1d0
  unfold RecvPostOut StatesRecvResultOwn; dsimp only
  have hresOwn := sepConj_mono hst hopt
  refine Entails.trans
    (by sep_perm : _ ⊢
      ((ptsTo outPtr .full (epilogueStateBytes r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390) ∗ H) ∗
       ptsTo (outPtr + 0x3a0#64) .full (leBytes64 vecNoneNicheWord ++ (leBytes64 r.x20 ++ b1d0))) ∗
      (ptsToUninit selfPtr 928 ∗ msgFull ∗ heap physAfter slotsAfter ∗ extraPost)) ?_
  refine Entails.trans (sepConj_mono hresOwn Entails.rfl) ?_
  refine Entails.trans ?_ (sepExists_intro
    (fun pa => ∃ₛ sa, ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      (StatesOwn block outPtr .full st' ∗ OptEpochSecretOwn block (outPtr + 0x3a0#64) .full none) ∗
      ptsToUninit selfPtr 928 ∗ msgFull ∗ heap pa sa ∗ extraPost) physAfter)
  refine Entails.trans ?_ (sepExists_intro
    (fun sa => ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      (StatesOwn block outPtr .full st' ∗ OptEpochSecretOwn block (outPtr + 0x3a0#64) .full none) ∗
      ptsToUninit selfPtr 928 ∗ msgFull ∗ heap physAfter sa ∗ extraPost) slotsAfter)
  exact pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl

theorem states_recv_arm_enter {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqLog : Dfrac) (logVal : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F)) (msg : Message spqrPolyApi)
    (msgPred selfBody : SepProp) (tagWord entryOff : BitVec 64)
    (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (htag : ValidRecvTagEntry tagWord entryOff)
    (hself_unpack : StatesOwn m.Block selfPtr .full st ⊢ ptsToU64 selfPtr .full tagWord ∗ selfBody)
    (hk :
      ∀ (rb : MachineRegs),
        rb.sp.toNat % 16 = 0 →
        outPtr ≠ 0#64 → outPtr.toNat % 8 = 0 → outPtr.toNat + 960 ≤ 2 ^ 64 →
        selfPtr ≠ 0#64 → selfPtr.toNat % 8 = 0 → selfPtr.toNat + 928 ≤ 2 ^ 64 →
        msgPtr ≠ 0#64 → msgPtr.toNat % 8 = 0 → msgPtr.toNat + 48 ≤ 2 ^ 64 →
        (!(States.recv K st msg).isPanic) = true →
        statesRecvPhysNeed deps contracts st ≤ physAvail →
        statesRecvSlotsNeed deps contracts st ≤ slotsAvail →
        logVal.toNat ≤ 1 →
        ∀ (w8 w9 w10 w11 : BitVec 64) (ps0 : PState) (spill424 : List (BitVec 8))
          (w1b0 w1b8 w1c0 w1c8 : BitVec 64) (b1d0 b1e0 : List (BitVec 8))
          (w200 : BitVec 64) (b210 b390 : List (BitVec 8)),
          spill424.length = 424 → b1d0.length = 16 → b1e0.length = 32 →
          b210.length = 376 → b390.length = 16 → 0x10a0 ≤ rb.sp.toNat →
          Reaches onExit (pl.atomAddr statesRecvAtom.id + entryOff)
            (ctx ∗
             regsOwn
               { rb with
                 x0 := outPtr, x1 := selfPtr, x2 := msgPtr,
                 x8 := w8, x9 := w9, x10 := w10, x11 := w11, x12 := outPtr + 0x108#64,
                 x19 := outPtr, x20 := (rb.sp - 0x10a0#64) + 0x4a8#64, x21 := tagWord,
                 x22 := (rb.sp - 0x10a0#64) + 0x710#64, x23 := msgPtr,
                 x24 := (rb.sp - 0x10a0#64) + 0xee0#64, x25 := (rb.sp - 0x10a0#64) + 0x3a0#64,
                 x26 := (rb.sp - 0x10a0#64) + 0x818#64, x27 := (rb.sp - 0x10a0#64) + 0xa90#64,
                 x28 := selfPtr + 0x108#64, x29 := (rb.sp - 0x10a0#64) + 0x1040#64,
                 sp := rb.sp - 0x10a0#64, pstate := ps0 } ∗
             ptsTo (rb.sp - 0x10a0#64) .full (leBytes64 0#64 ++ spill424) ∗
             EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
             ptsToUninit ((rb.sp - 0x10a0#64) + 0x3a0#64) 0x370 ∗
             ptsToUninit ((rb.sp - 0x10a0#64) + 0x710#64) 0x380 ∗
             ptsToUninit ((rb.sp - 0x10a0#64) + 0xa90#64) 0x570 ∗
             FrameSavedOwn rb (statesRecvStackNeed deps contracts) ∗ ptsToU64 selfPtr .full tagWord ∗
             ptsToUninit outPtr 960 ∗ selfBody ∗ msgPred ∗ m.Heap physAvail slotsAvail ∗
             ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal)
            (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
              regsOwn rb' ∗ StackBelow rb.sp (statesRecvStackNeed deps contracts) ∗
              RecvPostOut m.Heap m.Block outPtr selfPtr (States.recv K st msg) msgPred
                (LogFilterOff pl dqLog logVal) physAvail slotsAvail
                (statesRecvPhysNeed deps contracts st) (statesRecvSlotsNeed deps contracts st))) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      { stackNeed := statesRecvStackNeed deps contracts
        pre := fun rb =>
          ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = msgPtr ∧
            outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 960 ≤ 2 ^ 64 ∧
            selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 928 ≤ 2 ^ 64 ∧
            msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 48 ≤ 2 ^ 64 ∧
            !(States.recv K st msg).isPanic ∧
            statesRecvPhysNeed deps contracts st ≤ physAvail ∧
            statesRecvSlotsNeed deps contracts st ≤ slotsAvail⌝ ∗
          ptsToUninit outPtr 960 ∗ StatesOwn m.Block selfPtr .full st ∗ msgPred ∗
          m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal
        post := fun _ _ =>
          RecvPostOut m.Heap m.Block outPtr selfPtr (States.recv K st msg) msgPred
            (LogFilterOff pl dqLog logVal) physAvail slotsAvail
            (statesRecvPhysNeed deps contracts st) (statesRecvSlotsNeed deps contracts st) } := by
  have hcode := codeCtx_statesRecv hctx; have hjt := codeCtx_jt hctx
  have hstk := stackNeed_ge_frame deps contracts
  apply AbiCallOk.of_exact_stack; intro rb hsp16; dsimp only
  refine reaches_pure_focus
    (φ := rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = msgPtr ∧
      outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 960 ≤ 2 ^ 64 ∧
      selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 928 ≤ 2 ^ 64 ∧
      msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 48 ≤ 2 ^ 64 ∧
      !(States.recv K st msg).isPanic ∧
      statesRecvPhysNeed deps contracts st ≤ physAvail ∧
      statesRecvSlotsNeed deps contracts st ≤ slotsAvail)
    fun ⟨hx0, hx1, hx2, hout_nz, hout_al, hout_bnd, hself_nz, hself_al, hself_bnd,
        hmsg_nz, hmsg_al, hmsg_bnd, hnpanic, hphys_le, hslots_le⟩ => ?_
  unfold LogFilterOff
  refine reaches_pure_focus (φ := logVal.toNat ≤ 1) fun hlog_le => ?_
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb ∗ StackBelow rb.sp (statesRecvStackNeed deps contracts) ∗
      ptsToU64 rb.x1 .full tagWord ∗
      (ptsToUninit outPtr 960 ∗ selfBody ∗ msgPred ∗ m.Heap physAvail slotsAvail ∗
       ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal))
    (by
      rw [hx1]
      exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono hself_unpack Entails.rfl))
          (by sep_perm)))))
    (prologue_dispatch_ok rb (statesRecvStackNeed deps contracts) tagWord entryOff
      hsp16 hstk (by rw [hx1]; exact hself_bnd) (by rw [hx1]; exact hself_al) hcode hjt htag ?_)
  dsimp only
  intro w8 w9 w10 w11 ps0 spill424 w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
    hspill hb1d0 hb1e0 hb210 hb390 hsp_bnd
  have hreg_eq :
      { rb with
        x8 := w8, x9 := w9, x10 := w10, x11 := w11, x12 := rb.x0 + 0x108#64,
        x19 := rb.x0, x20 := (rb.sp - 0x10a0#64) + 0x4a8#64, x21 := tagWord,
        x22 := (rb.sp - 0x10a0#64) + 0x710#64, x23 := rb.x2,
        x24 := (rb.sp - 0x10a0#64) + 0xee0#64, x25 := (rb.sp - 0x10a0#64) + 0x3a0#64,
        x26 := (rb.sp - 0x10a0#64) + 0x818#64, x27 := (rb.sp - 0x10a0#64) + 0xa90#64,
        x28 := rb.x1 + 0x108#64, x29 := (rb.sp - 0x10a0#64) + 0x1040#64,
        sp := rb.sp - 0x10a0#64, pstate := ps0 } =
      { rb with
        x0 := outPtr, x1 := selfPtr, x2 := msgPtr,
        x8 := w8, x9 := w9, x10 := w10, x11 := w11, x12 := outPtr + 0x108#64,
        x19 := outPtr, x20 := (rb.sp - 0x10a0#64) + 0x4a8#64, x21 := tagWord,
        x22 := (rb.sp - 0x10a0#64) + 0x710#64, x23 := msgPtr,
        x24 := (rb.sp - 0x10a0#64) + 0xee0#64, x25 := (rb.sp - 0x10a0#64) + 0x3a0#64,
        x26 := (rb.sp - 0x10a0#64) + 0x818#64, x27 := (rb.sp - 0x10a0#64) + 0xa90#64,
        x28 := selfPtr + 0x108#64, x29 := (rb.sp - 0x10a0#64) + 0x1040#64,
        sp := rb.sp - 0x10a0#64, pstate := ps0 } := by
    cases rb; dsimp only at hx0 hx1 hx2 ⊢; subst hx0; subst hx1; subst hx2; rfl
  rw [hreg_eq, hx1]
  exact Reaches.mono_pre (by sep_perm)
    (hk rb hsp16 hout_nz hout_al hout_bnd hself_nz hself_al hself_bnd
      hmsg_nz hmsg_al hmsg_bnd hnpanic hphys_le hslots_le hlog_le
      w8 w9 w10 w11 ps0 spill424 w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
      hspill hb1d0 hb1e0 hb210 hb390 hsp_bnd)

/-! ## 3. Shared `448`-Byte (`0x1c0` B) Register/Stack Split & Merge Combinator (`Words448`) -/

theorem spF_bounds {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ sp.toNat) :
    (sp - 0x10a0#64).toNat + 0x10a0 ≤ 2 ^ 64 ∧ (sp - 0x10a0#64).toNat % 16 = 0 := by
  have hsub := LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers.sp_sub_toNat
    (sp := sp) (frame := 0x10a0) hsp_bnd (by decide)
  have hlt := sp.isLt
  change (sp - BitVec.ofNat 64 0x10a0).toNat + 0x10a0 ≤ 2 ^ 64 ∧
    (sp - BitVec.ofNat 64 0x10a0).toNat % 16 = 0
  rw [hsub]; omega

/-- Canonical `448`-byte (`0x1c0` B) word/qword decomposition matching the GPR + NEON staging
layout used across `headerReceived`, `ct2Sampled`, `ekReceivedCt1Sampled`, and `0x2ccc`. -/
structure Words448 where
  w0 : BitVec 64
  w8 : BitVec 64
  w16 : BitVec 64
  w24 : BitVec 64
  q32 : BitVec 128
  w48 : BitVec 64
  q56 : BitVec 128
  w72 : BitVec 64
  q80 : BitVec 128
  w96 : BitVec 64
  q104 : BitVec 128
  w120 : BitVec 64
  q128 : BitVec 128
  q144 : BitVec 128
  q160 : BitVec 128
  q176 : BitVec 128
  q192 : BitVec 128
  q208 : BitVec 128
  q224 : BitVec 128
  q240 : BitVec 128
  q256 : BitVec 128
  q272 : BitVec 128
  q288 : BitVec 128
  q304 : BitVec 128
  q320 : BitVec 128
  q336 : BitVec 128
  q352 : BitVec 128
  q368 : BitVec 128
  q384 : BitVec 128
  q400 : BitVec 128
  q416 : BitVec 128
  q432 : BitVec 128

@[expose] def Words448.toBytes (u : Words448) : List (BitVec 8) :=
  leBytes64 u.w0 ++ (leBytes64 u.w8 ++ (leBytes64 u.w16 ++ (leBytes64 u.w24 ++
  (leBytes128 u.q32 ++ (leBytes64 u.w48 ++ (leBytes128 u.q56 ++ (leBytes64 u.w72 ++
  (leBytes128 u.q80 ++ (leBytes64 u.w96 ++ (leBytes128 u.q104 ++ (leBytes64 u.w120 ++
  (leBytes128 u.q128 ++ (leBytes128 u.q144 ++ (leBytes128 u.q160 ++ (leBytes128 u.q176 ++
  (leBytes128 u.q192 ++ (leBytes128 u.q208 ++ (leBytes128 u.q224 ++ (leBytes128 u.q240 ++
  (leBytes128 u.q256 ++ (leBytes128 u.q272 ++ (leBytes128 u.q288 ++ (leBytes128 u.q304 ++
  (leBytes128 u.q320 ++ (leBytes128 u.q336 ++ (leBytes128 u.q352 ++ (leBytes128 u.q368 ++
  (leBytes128 u.q384 ++ (leBytes128 u.q400 ++ (leBytes128 u.q416 ++ leBytes128 u.q432))))))))))))))))))))))))))))))

theorem Words448.toBytes_length (u : Words448) : u.toBytes.length = 448 := by
  simp [Words448.toBytes]

private theorem bs_qwords4 {bs : List (BitVec 8)} (h : bs.length = 64) :
    ∃ a b c d : BitVec 128,
      bs = leBytes128 a ++ (leBytes128 b ++ (leBytes128 c ++ leBytes128 d)) := by
  rcases bs_split (bs := bs) (n1 := 16) (n2 := 48) (by omega) with ⟨b0, r1, hb0, hr1, rfl⟩
  rcases bs_split (bs := r1) (n1 := 16) (n2 := 32) (by omega) with ⟨b1, r2, hb1, hr2, rfl⟩
  rcases bs_split (bs := r2) (n1 := 16) (n2 := 16) (by omega) with ⟨b2, b3, hb2, hb3, rfl⟩
  exact ⟨word128OfBytesLE b0 0, word128OfBytesLE b1 0, word128OfBytesLE b2 0, word128OfBytesLE b3 0,
    by rw [leBytes128_word128_exact hb0, leBytes128_word128_exact hb1,
         leBytes128_word128_exact hb2, leBytes128_word128_exact hb3]⟩

theorem words448_of_bytes {bs : List (BitVec 8)} (h : bs.length = 448) :
    ∃ u : Words448, bs = u.toBytes := by
  rcases bs_split (bs := bs) (n1 := 128) (n2 := 320) (by omega) with ⟨lo, hi, hlo, hhi, rfl⟩
  rcases bs_split (bs := lo) (n1 := 32) (n2 := 96) (by omega) with ⟨lo0, lo1, hlo0, hlo1, rfl⟩
  rcases bs_words4 hlo0 with ⟨w0, w8, w16, w24, rfl⟩
  rcases bs_split (bs := lo1) (n1 := 16) (n2 := 80) (by omega) with ⟨bq32, lo2, hq32, hlo2, rfl⟩
  rcases bs_split (bs := lo2) (n1 := 8) (n2 := 72) (by omega) with ⟨bw48, lo3, hw48, hlo3, rfl⟩
  rcases bs_split (bs := lo3) (n1 := 16) (n2 := 56) (by omega) with ⟨bq56, lo4, hq56, hlo4, rfl⟩
  rcases bs_split (bs := lo4) (n1 := 8) (n2 := 48) (by omega) with ⟨bw72, lo5, hw72, hlo5, rfl⟩
  rcases bs_split (bs := lo5) (n1 := 16) (n2 := 32) (by omega) with ⟨bq80, lo6, hq80, hlo6, rfl⟩
  rcases bs_split (bs := lo6) (n1 := 8) (n2 := 24) (by omega) with ⟨bw96, lo7, hw96, hlo7, rfl⟩
  rcases bs_split (bs := lo7) (n1 := 16) (n2 := 8) (by omega) with ⟨bq104, bw120, hq104, hw120, rfl⟩
  rcases bs_words1 hw48 with ⟨w48, rfl⟩; rcases bs_words1 hw72 with ⟨w72, rfl⟩
  rcases bs_words1 hw96 with ⟨w96, rfl⟩; rcases bs_words1 hw120 with ⟨w120, rfl⟩
  rcases bs_split (bs := hi) (n1 := 64) (n2 := 256) (by omega) with ⟨c0, r0, hc0, hr0, rfl⟩
  rcases bs_split (bs := r0) (n1 := 64) (n2 := 192) (by omega) with ⟨c1, r1, hc1, hr1, rfl⟩
  rcases bs_split (bs := r1) (n1 := 64) (n2 := 128) (by omega) with ⟨c2, r2, hc2, hr2, rfl⟩
  rcases bs_split (bs := r2) (n1 := 64) (n2 := 64) (by omega) with ⟨c3, c4, hc3, hc4, rfl⟩
  rcases bs_qwords4 hc0 with ⟨q128, q144, q160, q176, rfl⟩
  rcases bs_qwords4 hc1 with ⟨q192, q208, q224, q240, rfl⟩
  rcases bs_qwords4 hc2 with ⟨q256, q272, q288, q304, rfl⟩
  rcases bs_qwords4 hc3 with ⟨q320, q336, q352, q368, rfl⟩
  rcases bs_qwords4 hc4 with ⟨q384, q400, q416, q432, rfl⟩
  refine ⟨⟨w0, w8, w16, w24, word128OfBytesLE bq32 0, w48, word128OfBytesLE bq56 0,
    w72, word128OfBytesLE bq80 0, w96, word128OfBytesLE bq104 0, w120,
    q128, q144, q160, q176, q192, q208, q224, q240,
    q256, q272, q288, q304, q320, q336, q352, q368, q384, q400, q416, q432⟩, ?_⟩
  rw [← leBytes128_word128_exact hq32, ← leBytes128_word128_exact hq56,
      ← leBytes128_word128_exact hq80, ← leBytes128_word128_exact hq104]
  simp [Words448.toBytes, List.append_assoc]

/-- 32-slot memory layout at `base + BitVec.ofNat 64 off` (`off .. off + 448`). -/
@[expose] def Words448OwnOff (base : BitVec 64) (off : Nat) (u : Words448) : SepProp :=
  ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 u.w0) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x08)) .full (leBytes64 u.w8) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x10)) .full (leBytes64 u.w16) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x18)) .full (leBytes64 u.w24) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x20)) .full (leBytes128 u.q32) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x30)) .full (leBytes64 u.w48) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x38)) .full (leBytes128 u.q56) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x48)) .full (leBytes64 u.w72) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x50)) .full (leBytes128 u.q80) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x60)) .full (leBytes64 u.w96) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x68)) .full (leBytes128 u.q104) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x78)) .full (leBytes64 u.w120) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x80)) .full (leBytes128 u.q128) ∗ ptsTo (base + BitVec.ofNat 64 (off + 0x90)) .full (leBytes128 u.q144) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0xa0)) .full (leBytes128 u.q160) ∗ ptsTo (base + BitVec.ofNat 64 (off + 0xb0)) .full (leBytes128 u.q176) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0xc0)) .full (leBytes128 u.q192) ∗ ptsTo (base + BitVec.ofNat 64 (off + 0xd0)) .full (leBytes128 u.q208) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0xe0)) .full (leBytes128 u.q224) ∗ ptsTo (base + BitVec.ofNat 64 (off + 0xf0)) .full (leBytes128 u.q240) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x100)) .full (leBytes128 u.q256) ∗ ptsTo (base + BitVec.ofNat 64 (off + 0x110)) .full (leBytes128 u.q272) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x120)) .full (leBytes128 u.q288) ∗ ptsTo (base + BitVec.ofNat 64 (off + 0x130)) .full (leBytes128 u.q304) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x140)) .full (leBytes128 u.q320) ∗ ptsTo (base + BitVec.ofNat 64 (off + 0x150)) .full (leBytes128 u.q336) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x160)) .full (leBytes128 u.q352) ∗ ptsTo (base + BitVec.ofNat 64 (off + 0x170)) .full (leBytes128 u.q368) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x180)) .full (leBytes128 u.q384) ∗ ptsTo (base + BitVec.ofNat 64 (off + 0x190)) .full (leBytes128 u.q400) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x1a0)) .full (leBytes128 u.q416) ∗ ptsTo (base + BitVec.ofNat 64 (off + 0x1b0)) .full (leBytes128 u.q432)

@[expose] def Words448UninitOff (base : BitVec 64) (off : Nat) : SepProp :=
  ptsToUninit (base + BitVec.ofNat 64 off) 8 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x08)) 8 ∗
  ptsToUninit (base + BitVec.ofNat 64 (off + 0x10)) 8 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x18)) 8 ∗
  ptsToUninit (base + BitVec.ofNat 64 (off + 0x20)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x30)) 8 ∗
  ptsToUninit (base + BitVec.ofNat 64 (off + 0x38)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x48)) 8 ∗
  ptsToUninit (base + BitVec.ofNat 64 (off + 0x50)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x60)) 8 ∗
  ptsToUninit (base + BitVec.ofNat 64 (off + 0x68)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x78)) 8 ∗
  ptsToUninit (base + BitVec.ofNat 64 (off + 0x80)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x90)) 16 ∗
  ptsToUninit (base + BitVec.ofNat 64 (off + 0xa0)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0xb0)) 16 ∗
  ptsToUninit (base + BitVec.ofNat 64 (off + 0xc0)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0xd0)) 16 ∗
  ptsToUninit (base + BitVec.ofNat 64 (off + 0xe0)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0xf0)) 16 ∗
  ptsToUninit (base + BitVec.ofNat 64 (off + 0x100)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x110)) 16 ∗
  ptsToUninit (base + BitVec.ofNat 64 (off + 0x120)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x130)) 16 ∗
  ptsToUninit (base + BitVec.ofNat 64 (off + 0x140)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x150)) 16 ∗
  ptsToUninit (base + BitVec.ofNat 64 (off + 0x160)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x170)) 16 ∗
  ptsToUninit (base + BitVec.ofNat 64 (off + 0x180)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x190)) 16 ∗
  ptsToUninit (base + BitVec.ofNat 64 (off + 0x1a0)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x1b0)) 16

private theorem merge_step_off (base : BitVec 64) (off k1 k2 n1 n2 : Nat)
    (b1 acc : List (BitVec 8)) (hb1 : b1.length = n1) (hacc : acc.length = n2)
    (hk : k1 + n1 = k2 := by decide) (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (ptsTo (base + BitVec.ofNat 64 (off + k1)) .full b1 ∗
     ptsTo (base + BitVec.ofNat 64 (off + k2)) .full acc) =
      ptsTo (base + BitVec.ofNat 64 (off + k1)) .full (b1 ++ acc) ∧
    (b1 ++ acc).length = n1 + n2 :=
  ⟨ptsTo_merge_off base (off + k1) (off + k2) b1 acc (by omega) (by rw [hb1, hacc]; exact h64),
   by rw [List.length_append, hb1, hacc]⟩

theorem words448OwnOff_eq (base : BitVec 64) (off : Nat) (u : Words448) :
    Words448OwnOff base off u = ptsTo (base + BitVec.ofNat 64 off) .full u.toBytes := by
  unfold Words448OwnOff Words448.toBytes
  have l64 := leBytes64_length; have l128 := leBytes128_length
  rcases merge_step_off base off 0x1a0 0x1b0 16 16 _ _ (l128 _) (l128 _) with ⟨e30, h30⟩; rcases merge_step_off base off 0x190 0x1a0 16 32 _ _ (l128 _) h30 with ⟨e29, h29⟩
  rcases merge_step_off base off 0x180 0x190 16 48 _ _ (l128 _) h29 with ⟨e28, h28⟩; rcases merge_step_off base off 0x170 0x180 16 64 _ _ (l128 _) h28 with ⟨e27, h27⟩
  rcases merge_step_off base off 0x160 0x170 16 80 _ _ (l128 _) h27 with ⟨e26, h26⟩; rcases merge_step_off base off 0x150 0x160 16 96 _ _ (l128 _) h26 with ⟨e25, h25⟩
  rcases merge_step_off base off 0x140 0x150 16 112 _ _ (l128 _) h25 with ⟨e24, h24⟩; rcases merge_step_off base off 0x130 0x140 16 128 _ _ (l128 _) h24 with ⟨e23, h23⟩
  rcases merge_step_off base off 0x120 0x130 16 144 _ _ (l128 _) h23 with ⟨e22, h22⟩; rcases merge_step_off base off 0x110 0x120 16 160 _ _ (l128 _) h22 with ⟨e21, h21⟩
  rcases merge_step_off base off 0x100 0x110 16 176 _ _ (l128 _) h21 with ⟨e20, h20⟩; rcases merge_step_off base off 0xf0 0x100 16 192 _ _ (l128 _) h20 with ⟨e19, h19⟩
  rcases merge_step_off base off 0xe0 0xf0 16 208 _ _ (l128 _) h19 with ⟨e18, h18⟩; rcases merge_step_off base off 0xd0 0xe0 16 224 _ _ (l128 _) h18 with ⟨e17, h17⟩
  rcases merge_step_off base off 0xc0 0xd0 16 240 _ _ (l128 _) h17 with ⟨e16, h16⟩; rcases merge_step_off base off 0xb0 0xc0 16 256 _ _ (l128 _) h16 with ⟨e15, h15⟩
  rcases merge_step_off base off 0xa0 0xb0 16 272 _ _ (l128 _) h15 with ⟨e14, h14⟩; rcases merge_step_off base off 0x90 0xa0 16 288 _ _ (l128 _) h14 with ⟨e13, h13⟩
  rcases merge_step_off base off 0x80 0x90 16 304 _ _ (l128 _) h13 with ⟨e12, h12⟩; rcases merge_step_off base off 0x78 0x80 8 320 _ _ (l64 _) h12 with ⟨e11, h11⟩
  rcases merge_step_off base off 0x68 0x78 16 328 _ _ (l128 _) h11 with ⟨e10, h10⟩; rcases merge_step_off base off 0x60 0x68 8 344 _ _ (l64 _) h10 with ⟨e9, h9⟩
  rcases merge_step_off base off 0x50 0x60 16 352 _ _ (l128 _) h9 with ⟨e8, h8⟩; rcases merge_step_off base off 0x48 0x50 8 368 _ _ (l64 _) h8 with ⟨e7, h7⟩
  rcases merge_step_off base off 0x38 0x48 16 376 _ _ (l128 _) h7 with ⟨e6, h6⟩; rcases merge_step_off base off 0x30 0x38 8 392 _ _ (l64 _) h6 with ⟨e5, h5⟩
  rcases merge_step_off base off 0x20 0x30 16 400 _ _ (l128 _) h5 with ⟨e4, h4⟩; rcases merge_step_off base off 0x18 0x20 8 416 _ _ (l64 _) h4 with ⟨e3, h3⟩
  rcases merge_step_off base off 0x10 0x18 8 424 _ _ (l64 _) h3 with ⟨e2, h2⟩; rcases merge_step_off base off 0x08 0x10 8 432 _ _ (l64 _) h2 with ⟨e1, h1⟩
  rw [e30, e29, e28, e27, e26, e25, e24, e23, e22, e21, e20, e19, e18, e17, e16, e15,
      e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1]
  exact ptsTo_merge_off base off (off + 0x08) (leBytes64 u.w0) _ (by rw [l64]) (by rw [l64, h1]; decide)

theorem words448OwnOff_reclaim (base : BitVec 64) (off : Nat) (u : Words448) :
    Words448OwnOff base off u ⊢ |==> ptsToUninit (base + BitVec.ofNat 64 off) 448 := by
  rw [words448OwnOff_eq]
  exact bupd_uninit_ptsTo (base + BitVec.ofNat 64 off) u.toBytes u.toBytes_length

private theorem uninit_step_off (base : BitVec 64) (off k1 k2 n1 n2 n : Nat)
    (hk : k1 + n1 = k2 := by decide) (hn : n1 + n2 = n := by decide)
    (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (ptsToUninit (base + BitVec.ofNat 64 (off + k1)) n1 ∗
     ptsToUninit (base + BitVec.ofNat 64 (off + k2)) n2) =
      ptsToUninit (base + BitVec.ofNat 64 (off + k1)) n := by
  subst hn
  have h := ptsToUninit_add (addr := base + BitVec.ofNat 64 (off + k1)) (m := n1) (n := n2) h64
  have ha : (base + BitVec.ofNat 64 (off + k1)) + BitVec.ofNat 64 n1 =
      base + BitVec.ofNat 64 (off + k2) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  rw [ha] at h; exact h.symm

theorem words448UninitOff_eq (base : BitVec 64) (off : Nat) :
    ptsToUninit (base + BitVec.ofNat 64 off) 448 = Words448UninitOff base off := by
  symm; unfold Words448UninitOff
  rw [uninit_step_off base off 0x1a0 0x1b0 16 16 32, uninit_step_off base off 0x190 0x1a0 16 32 48,
      uninit_step_off base off 0x180 0x190 16 48 64, uninit_step_off base off 0x170 0x180 16 64 80,
      uninit_step_off base off 0x160 0x170 16 80 96, uninit_step_off base off 0x150 0x160 16 96 112,
      uninit_step_off base off 0x140 0x150 16 112 128, uninit_step_off base off 0x130 0x140 16 128 144,
      uninit_step_off base off 0x120 0x130 16 144 160, uninit_step_off base off 0x110 0x120 16 160 176,
      uninit_step_off base off 0x100 0x110 16 176 192, uninit_step_off base off 0xf0 0x100 16 192 208,
      uninit_step_off base off 0xe0 0xf0 16 208 224, uninit_step_off base off 0xd0 0xe0 16 224 240,
      uninit_step_off base off 0xc0 0xd0 16 240 256, uninit_step_off base off 0xb0 0xc0 16 256 272,
      uninit_step_off base off 0xa0 0xb0 16 272 288, uninit_step_off base off 0x90 0xa0 16 288 304,
      uninit_step_off base off 0x80 0x90 16 304 320, uninit_step_off base off 0x78 0x80 8 320 328,
      uninit_step_off base off 0x68 0x78 16 328 344, uninit_step_off base off 0x60 0x68 8 344 352,
      uninit_step_off base off 0x50 0x60 16 352 368, uninit_step_off base off 0x48 0x50 8 368 376,
      uninit_step_off base off 0x38 0x48 16 376 392, uninit_step_off base off 0x30 0x38 8 392 400,
      uninit_step_off base off 0x20 0x30 16 400 416, uninit_step_off base off 0x18 0x20 8 416 424,
      uninit_step_off base off 0x10 0x18 8 424 432, uninit_step_off base off 0x08 0x10 8 432 440]
  have h0 := ptsToUninit_add (addr := base + BitVec.ofNat 64 off) (m := 8) (n := 440) (by decide)
  have ha0 : (base + BitVec.ofNat 64 off) + 8#64 = base + BitVec.ofNat 64 (off + 0x08) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ha0] at h0; exact h0.symm

/-- Paired `32`-byte upper slots (`off + 0x80 .. off + 0x1c0`) for `ldp q` entry blocks. -/
@[expose] def Words448LdpQOwnOff (base : BitVec 64) (off : Nat) (u : Words448) : SepProp :=
  ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 u.w0) ∗ ptsTo (base + BitVec.ofNat 64 (off + 0x08)) .full (leBytes64 u.w8) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x10)) .full (leBytes64 u.w16) ∗ ptsTo (base + BitVec.ofNat 64 (off + 0x18)) .full (leBytes64 u.w24) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x20)) .full (leBytes128 u.q32) ∗ ptsTo (base + BitVec.ofNat 64 (off + 0x30)) .full (leBytes64 u.w48) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x38)) .full (leBytes128 u.q56) ∗ ptsTo (base + BitVec.ofNat 64 (off + 0x48)) .full (leBytes64 u.w72) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x50)) .full (leBytes128 u.q80) ∗ ptsTo (base + BitVec.ofNat 64 (off + 0x60)) .full (leBytes64 u.w96) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x68)) .full (leBytes128 u.q104) ∗ ptsTo (base + BitVec.ofNat 64 (off + 0x78)) .full (leBytes64 u.w120) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x80)) .full (leBytes128 u.q128 ++ leBytes128 u.q144) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0xa0)) .full (leBytes128 u.q160 ++ leBytes128 u.q176) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0xc0)) .full (leBytes128 u.q192 ++ leBytes128 u.q208) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0xe0)) .full (leBytes128 u.q224 ++ leBytes128 u.q240) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x100)) .full (leBytes128 u.q256 ++ leBytes128 u.q272) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x120)) .full (leBytes128 u.q288 ++ leBytes128 u.q304) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x140)) .full (leBytes128 u.q320 ++ leBytes128 u.q336) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x160)) .full (leBytes128 u.q352 ++ leBytes128 u.q368) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x180)) .full (leBytes128 u.q384 ++ leBytes128 u.q400) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 0x1a0)) .full (leBytes128 u.q416 ++ leBytes128 u.q432)

theorem words448LdpQOwnOff_eq (base : BitVec 64) (off : Nat) (u : Words448) :
    Words448OwnOff base off u = Words448LdpQOwnOff base off u := by
  unfold Words448OwnOff Words448LdpQOwnOff
  have m (k1 k2 : Nat) (a b : BitVec 128) (R : SepProp) (hk : k1 + 16 = k2 := by decide) :
      (ptsTo (base + BitVec.ofNat 64 (off + k1)) .full (leBytes128 a) ∗
       ptsTo (base + BitVec.ofNat 64 (off + k2)) .full (leBytes128 b) ∗ R) =
      (ptsTo (base + BitVec.ofNat 64 (off + k1)) .full (leBytes128 a ++ leBytes128 b) ∗ R) := by
    rw [← Carbon.sepConj_assoc,
        (merge_step_off base off k1 k2 16 16 _ _ (leBytes128_length a) (leBytes128_length b) hk).1]
  rw [m 0x80 0x90, m 0xa0 0xb0, m 0xc0 0xd0, m 0xe0 0xf0, m 0x100 0x110,
      m 0x120 0x130, m 0x140 0x150, m 0x160 0x170, m 0x180 0x190,
      (merge_step_off base off 0x1a0 0x1b0 16 16 _ _ (leBytes128_length _) (leBytes128_length _)).1]

@[expose] def Words448InRegs (r : MachineRegs) (w1b8 w1c8 : BitVec 64) (u : Words448) : Prop :=
  r.x15 = u.w0 ∧ w1c8 = u.w8 ∧ r.x14 = u.w16 ∧ r.x17 = u.w24 ∧
  r.simd.v9 = u.q32 ∧ r.x16 = u.w48 ∧ r.simd.v10 = u.q56 ∧ w1b8 = u.w72 ∧
  r.simd.v11 = u.q80 ∧ r.x18 = u.w96 ∧ r.simd.v12 = u.q104 ∧ r.x26 = u.w120 ∧
  r.simd.v13 = u.q128 ∧ r.simd.v14 = u.q144 ∧ r.simd.v15 = u.q160 ∧ r.simd.v8 = u.q176 ∧
  r.simd.v20 = u.q192 ∧ r.simd.v21 = u.q208 ∧ r.simd.v22 = u.q224 ∧ r.simd.v23 = u.q240 ∧
  r.simd.v26 = u.q256 ∧ r.simd.v16 = u.q272 ∧ r.simd.v27 = u.q288 ∧ r.simd.v17 = u.q304 ∧
  r.simd.v28 = u.q320 ∧ r.simd.v18 = u.q336 ∧ r.simd.v29 = u.q352 ∧ r.simd.v19 = u.q368 ∧
  r.simd.v30 = u.q384 ∧ r.simd.v2 = u.q400 ∧ r.simd.v31 = u.q416 ∧ r.simd.v3 = u.q432

theorem epilogueStateBytes_eq_448 (r : MachineRegs)
    (w1b0 w1b8 w1c0 w1c8 : BitVec 64) (b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8)) (u : Words448)
    (hregs : Words448InRegs r w1b8 w1c8 u) :
    epilogueStateBytes r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390 =
      leBytes64 r.x21 ++ u.toBytes ++
      ((leBytes64 w1c0 ++ leBytes64 w1b0) ++
       ((leBytes64 r.x28 ++ leBytes64 r.x20) ++
        (b390 ++ (leBytes64 r.x2 ++ (b210 ++ (b1e0 ++ leBytes64 w200)))))) := by
  rcases hregs with ⟨e0, e8, e16, e24, e32, e48, e56, e72, e80, e96, e104, e120,
    e128, e144, e160, e176, e192, e208, e224, e240,
    e256, e272, e288, e304, e320, e336, e352, e368, e384, e400, e416, e432⟩
  unfold epilogueStateBytes Words448.toBytes
  rw [e0, e8, e16, e24, e32, e48, e56, e72, e80, e96, e104, e120,
      e128, e144, e160, e176, e192, e208, e224, e240,
      e256, e272, e288, e304, e320, e336, e352, e368, e384, e400, e416, e432]
  simp only [List.append_assoc]

end LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleAux
