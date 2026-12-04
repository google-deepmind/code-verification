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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Prologue & Jump-Table Dispatcher (`StatesFromPbPrologue`)

Proves `V1StateAuthMaxOk` budget derivation, `.rodata` jump-table slice extraction for
`statesFromPbJtAtom`, stack frame allocation (`0x00..0x28`), `pb.innerState = none` error exit
(`0x2c..0x40 -> 0x286c`), and parametric jump-table dispatch (`0x2c..0x7c`) for both the 10 tagged
variants and untagged Arm `7` (`ct1Sampled`) in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbPrologue

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left assert_pure_left pers_dup
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open Carbon.ObjLink (
  LinkPlacement CodeAtomLoaded RODataAtomLoaded
  roDataAtomLoaded_bounds roDataAtomLoaded_extract_slice
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  ProtoAuthenticator V1State States spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrErrorBytesMatch SpqrErrorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  statesFromPbAtom statesFromPbJtAtom
  optAllocPhysCost inlineAuthPhysCost OptAuthMaxOk V1StateAuthMaxOk
  req_le_max_of_phys_avail SpqrStatesFromPbDeps add_ofNat_bound
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (
  reaches_bupd_in reaches_rw_in reaches_merge_uninit_in forget_u64 jump_join
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  optInlineAuthPhys optCallAuthPhys
  statesFromPbPhysNeed statesFromPbSlotsNeed statesSubStackNeed
  CsStatesFrame StatesCalleeSavedSlots StatesPostGoal
  csStatesFrame_refl csStatesFrame_step exec_err_286c
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (
  ArmEntryRegs ArmEntryBounds materialize_bytes_in
)

/-! ## 1. `V1StateAuthMaxOk` Derivation from `physAvail ≤ MAX_MALLOC_REQ` -/

theorem optAuthMaxOk_of_inline_cost (oa : Option ProtoAuthenticator) (physAvail : Nat)
    (hcost : (match oa with | none => 0 | some a => inlineAuthPhysCost a) ≤ physAvail)
    (hpa : physAvail ≤ MAX_MALLOC_REQ) : OptAuthMaxOk oa := by
  cases oa with
  | none => trivial
  | some a =>
    dsimp only [OptAuthMaxOk, inlineAuthPhysCost, optAllocPhysCost] at hcost ⊢
    constructor
    · by_cases hr0 : a.rootKey.length = 0
      · unfold MAX_MALLOC_REQ; omega
      · simp only [hr0, ↓reduceIte] at hcost
        exact req_le_max_of_phys_avail (by omega) (Or.inr hpa)
    · by_cases hm0 : a.macKey.length = 0
      · unfold MAX_MALLOC_REQ; omega
      · simp only [hm0, ↓reduceIte] at hcost
        exact req_le_max_of_phys_avail (by omega) (Or.inr hpa)

theorem optAuthMaxOk_of_call_cost {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (oa : Option ProtoAuthenticator) (physAvail : Nat)
    (hcost : optCallAuthPhys deps oa ≤ physAvail)
    (hpa : physAvail ≤ MAX_MALLOC_REQ) : OptAuthMaxOk oa := by
  cases oa with
  | none => trivial
  | some a =>
    have hge := deps.auth_phys_ge a
    dsimp only [optCallAuthPhys] at hcost
    exact optAuthMaxOk_of_inline_cost (some a) physAvail (by dsimp only []; omega) hpa

theorem optAuthMaxOk_of_inline_phys (oa : Option ProtoAuthenticator) (physAvail : Nat)
    (hcost : optInlineAuthPhys oa ≤ physAvail)
    (hpa : physAvail ≤ MAX_MALLOC_REQ) : OptAuthMaxOk oa :=
  optAuthMaxOk_of_inline_cost oa physAvail hcost hpa

theorem v1StateAuthMaxOk_of_budget {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (pb : V1State) (physAvail : Nat)
    (hphys : statesFromPbPhysNeed deps pb ≤ physAvail)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ) :
    V1StateAuthMaxOk pb := by
  rcases hmax_or with h | hpa
  · exact h
  · unfold V1StateAuthMaxOk
    unfold statesFromPbPhysNeed at hphys
    rcases hpb : pb.innerState with _ | st <;> simp only [hpb] at hphys ⊢
    cases st with
    | keysUnsampled v =>
      cases huc : v.uc <;> simp only [huc] at hphys ⊢
      exact optAuthMaxOk_of_inline_phys _ physAvail (by omega) hpa
    | keysSampled v =>
      cases huc : v.uc <;> simp only [huc] at hphys ⊢
      exact optAuthMaxOk_of_inline_phys _ physAvail (by omega) hpa
    | headerSent v =>
      cases huc : v.uc <;> simp only [huc] at hphys ⊢
      exact optAuthMaxOk_of_inline_phys _ physAvail (by omega) hpa
    | ct1Received v =>
      cases huc : v.uc <;> simp only [huc] at hphys ⊢
      exact optAuthMaxOk_of_call_cost deps _ physAvail (by omega) hpa
    | ekSentCt1Received v =>
      cases huc : v.uc <;> simp only [huc] at hphys ⊢
      exact optAuthMaxOk_of_call_cost deps _ physAvail (by omega) hpa
    | noHeaderReceived v =>
      cases huc : v.uc <;> simp only [huc] at hphys ⊢
      exact optAuthMaxOk_of_inline_phys _ physAvail (by omega) hpa
    | headerReceived v =>
      cases huc : v.uc <;> simp only [huc] at hphys ⊢
      exact optAuthMaxOk_of_inline_phys _ physAvail (by omega) hpa
    | ct1Sampled v =>
      cases huc : v.uc <;> simp only [huc] at hphys ⊢
      exact optAuthMaxOk_of_call_cost deps _ physAvail (by omega) hpa
    | ekReceivedCt1Sampled v =>
      cases huc : v.uc <;> simp only [huc] at hphys ⊢
      exact optAuthMaxOk_of_inline_phys _ physAvail (by omega) hpa
    | ct1Acknowledged v =>
      cases huc : v.uc <;> simp only [huc] at hphys ⊢
      exact optAuthMaxOk_of_call_cost deps _ physAvail (by omega) hpa
    | ct2Sampled v =>
      cases huc : v.uc <;> simp only [huc] at hphys ⊢
      exact optAuthMaxOk_of_inline_phys _ physAvail (by omega) hpa

/-! ## 2. Jump-Table `.rodata` Slice Extraction (`statesFromPbJtAtom`) -/

theorem with_jt_entry {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P : SepProp} [SepPersistent ctx] {pc : BitVec 64}
    (idx : Nat) (hidx : idx < 11) {post : BitVec 64 → SepProp}
    (hro : ctx ⊢ RODataAtomLoaded statesFromPbJtAtom pl)
    (hhas_ctx : P ⊢ ctx ∗ P := by sep_cancel)
    (hk : (pl.atomAddr statesFromPbJtAtom.id).toNat % 2 = 0 →
      (pl.atomAddr statesFromPbJtAtom.id).toNat + 22 ≤ 2 ^ 48 →
      Reaches onExit pc
        (ptsTo (pl.atomAddr statesFromPbJtAtom.id + BitVec.ofNat 64 (2 * idx)) .discarded
          ((statesFromPbJtAtom.bytes.drop (2 * idx)).take 2) ∗ P) post) :
    Reaches onExit pc P post := by
  have hsz : 2 * idx + 2 ≤ statesFromPbJtAtom.size := by
    have : statesFromPbJtAtom.size = 22 := rfl
    omega
  have hextr : RODataAtomLoaded statesFromPbJtAtom pl ⊢
      ⌜(pl.atomAddr statesFromPbJtAtom.id).toNat % Nat.max statesFromPbJtAtom.align 1 = 0 ∧
        (pl.atomAddr statesFromPbJtAtom.id).toNat + statesFromPbJtAtom.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr statesFromPbJtAtom.id + BitVec.ofNat 64 (2 * idx)) .discarded
        ((statesFromPbJtAtom.bytes.drop (2 * idx)).take 2) :=
    Entails.trans (assert_pure_left (roDataAtomLoaded_bounds statesFromPbJtAtom pl))
      (sepConj_mono_right _
        (roDataAtomLoaded_extract_slice (atom := statesFromPbJtAtom) (pl := pl) hsz))
  have hdup : P ⊢ RODataAtomLoaded statesFromPbJtAtom pl ∗ P :=
    Entails.trans hhas_ctx (sepConj_mono_left P hro)
  refine Reaches.mono_pre (Entails.trans hdup (sepConj_mono_left P hextr)) ?_
  refine Reaches.mono_pre (Entails.of_eq (sepConj_assoc _ _ _)) ?_
  refine Reaches.pure_left fun ⟨hal, hbnd⟩ => ?_
  have hal2 : (pl.atomAddr statesFromPbJtAtom.id).toNat % 2 = 0 := by
    change (pl.atomAddr statesFromPbJtAtom.id).toNat % 2 = 0 at hal; exact hal
  have hbnd22 : (pl.atomAddr statesFromPbJtAtom.id).toNat + 22 ≤ 2 ^ 48 := by
    change (pl.atomAddr statesFromPbJtAtom.id).toNat + 22 ≤ 2 ^ 48 at hbnd; exact hbnd
  exact hk hal2 hbnd22

/-! ## 3. Prologue Stack Allocation (`0x00..0x2c`) -/

private theorem with_cur_rb {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : (rbCur : MachineRegs) → rbCur = rb → Reaches onExit pc (ctx ∗ regsOwn rbCur ∗ P) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post :=
  hk rb rfl

private theorem split_prologue_stack (rb0 : MachineRegs) :
    ptsToUninit (rb0.sp - 0x980#64) 0x980 =
      (ptsToUninit (rb0.sp - 0x980#64) 8 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 8#64) 0x908 ∗
        ptsToUninit (rb0.sp - 0x70#64) 8 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        ptsToUninit ((rb0.sp - 0x70#64) + 0x10#64) 16 ∗
        ptsToUninit ((rb0.sp - 0x70#64) + 0x20#64) 16 ∗
        ptsToUninit ((rb0.sp - 0x70#64) + 0x30#64) 16 ∗
        ptsToUninit ((rb0.sp - 0x70#64) + 0x40#64) 16 ∗
        ptsToUninit ((rb0.sp - 0x70#64) + 0x50#64) 16 ∗
        ptsToUninit ((rb0.sp - 0x70#64) + 0x60#64) 16) := by
  have h10 : (rb0.sp - 0x980#64) + 0x910#64 = rb0.sp - 0x70#64 := by bv_omega
  have h20 : (rb0.sp - 0x980#64) + 0x920#64 = (rb0.sp - 0x70#64) + 0x10#64 := by bv_omega
  have h30 : (rb0.sp - 0x980#64) + 0x930#64 = (rb0.sp - 0x70#64) + 0x20#64 := by bv_omega
  have h40 : (rb0.sp - 0x980#64) + 0x940#64 = (rb0.sp - 0x70#64) + 0x30#64 := by bv_omega
  have h50 : (rb0.sp - 0x980#64) + 0x950#64 = (rb0.sp - 0x70#64) + 0x40#64 := by bv_omega
  have h60 : (rb0.sp - 0x980#64) + 0x960#64 = (rb0.sp - 0x70#64) + 0x50#64 := by bv_omega
  have h70 : (rb0.sp - 0x980#64) + 0x970#64 = (rb0.sp - 0x70#64) + 0x60#64 := by bv_omega
  rw [ptsToUninit_add (addr := rb0.sp - 0x980#64) (m := 8) (n := 0x978) (by decide),
    ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 8#64) (m := 0x908) (n := 0x70) (by decide),
    ptsToUninit_add (addr := ((rb0.sp - 0x980#64) + 8#64) + 0x908#64) (m := 8) (n := 0x68) (by decide),
    ptsToUninit_add (addr := (((rb0.sp - 0x980#64) + 8#64) + 0x908#64) + 8#64) (m := 8) (n := 0x60) (by decide),
    ptsToUninit_add (addr := ((((rb0.sp - 0x980#64) + 8#64) + 0x908#64) + 8#64) + 8#64) (m := 16) (n := 0x50) (by decide),
    ptsToUninit_add (addr := (((((rb0.sp - 0x980#64) + 8#64) + 0x908#64) + 8#64) + 8#64) + 16#64) (m := 16) (n := 0x40) (by decide),
    ptsToUninit_add (addr := ((((((rb0.sp - 0x980#64) + 8#64) + 0x908#64) + 8#64) + 8#64) + 16#64) + 16#64) (m := 16) (n := 0x30) (by decide),
    ptsToUninit_add (addr := (((((((rb0.sp - 0x980#64) + 8#64) + 0x908#64) + 8#64) + 8#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 0x20) (by decide),
    ptsToUninit_add (addr := ((((((((rb0.sp - 0x980#64) + 8#64) + 0x908#64) + 8#64) + 8#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [h10, h20, h30, h40, h50, h60, h70]

theorem prologue_alloc_0000_to_002c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rb0 : MachineRegs) (pbPtr sretPtr : BitVec 64) (subSN : Nat)
    (R : SepProp) {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hx0 : rb0.x0 = pbPtr) (hx8 : rb0.x8 = sretPtr)
    (hk : ∀ (rb2c : MachineRegs),
      0x980 ≤ rb0.sp.toNat →
      CsStatesFrame rb0 rb2c →
      rb2c.sp = rb0.sp - 0x980#64 →
      rb2c.x0 = pbPtr →
      rb2c.x19 = sretPtr →
      rb2c.x29 = (rb0.sp - 0x980#64) + 0x920#64 →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x002c#64)
        (ctx ∗ regsOwn rb2c ∗
          StackBelow (rb0.sp - 0x980#64) subSN ∗
          ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
          StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗ R) post) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (0x980 + subSN) ∗ R) post := by
  sym_stack_alloc 0x980
  have hsp980 : 0x980 ≤ rb0.sp.toNat := by assumption
  have hsp70_al : (rb0.sp - 0x70#64).toNat % 16 = 0 := by
    have h70 : (0x70#64 : BitVec 64) ≤ rb0.sp := by rw [BitVec.le_def]; change 0x70 ≤ rb0.sp.toNat; omega
    rw [BitVec.toNat_sub_of_le h70]; change (rb0.sp.toNat - 0x70) % 16 = 0; omega
  have hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0 := by
    have hbv : (0x980#64 : BitVec 64) ≤ rb0.sp := by rw [BitVec.le_def]; exact hsp980
    rw [BitVec.toNat_sub_of_le hbv]; change (rb0.sp.toNat - 0x980) % 16 = 0; omega
  have hsp_sub : (rb0.sp - 0x70#64) - 0x910#64 = rb0.sp - 0x980#64 := by bv_omega
  have hrb0 : rb0 = { rb0 with x0 := pbPtr, x8 := sretPtr } := by
    cases rb0; subst hx0 hx8; rfl
  conv in regsOwn _ => rw [hrb0]
  rw [Nat.add_sub_cancel_left]
  refine Reaches.mono_pre (show _ ⊢ ctx ∗ regsOwn _ ∗ _ by sep_frame; exact Entails.rfl) ?_
  refine reaches_rw_in (Entails.of_eq (split_prologue_stack rb0)) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (show _ ⊢ ctx ∗ regsOwn _ ∗ _ by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x0024
  conv in regsOwn _ => rw [hsp_sub]
  sym_steps to 0x002c
  refine reaches_bupd_in (forget_u64 (rb0.sp - 0x980#64) 0#64) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 8 0x908 (by decide) (by sep_frame; exact Entails.rfl) ?_
  have hpack_cs :
      (ptsToU64 (rb0.sp - 0x70#64) .full (rb0.simd.v8.truncate 64) ∗
        ptsTo ((rb0.sp - 0x70#64) + 0x10#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo ((rb0.sp - 0x70#64) + 0x20#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
        ptsTo ((rb0.sp - 0x70#64) + 0x30#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
        ptsTo ((rb0.sp - 0x70#64) + 0x40#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo ((rb0.sp - 0x70#64) + 0x50#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo ((rb0.sp - 0x70#64) + 0x60#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) =
      StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) := by
    dsimp only [StatesCalleeSavedSlots]
    have h10 : rb0.sp - 0x70#64 = (rb0.sp - 0x980#64) + 0x910#64 := by bv_omega
    rw [h10]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_rw_in (Entails.of_eq hpack_cs) (by sep_frame; exact Entails.rfl) ?_
  refine with_cur_rb fun rb2c hrb2c => ?_
  exact Reaches.mono_pre (by sep_perm)
    (hk rb2c hsp980
      (by subst hrb2c; exact csStatesFrame_step (csStatesFrame_refl rb0) _)
      (by subst hrb2c; rfl)
      (by subst hrb2c; rfl)
      (by subst hrb2c; rfl)
      (by subst hrb2c; dsimp only []; bv_omega))

/-! ## 4. `pb.innerState = none` Branch (`0x2c..0x40 -> 0x286c`) -/

private theorem pack_stateDecode_1byte (errPtr : BitVec 64) (tail23 : List (BitVec 8))
    (hbnd : errPtr.toNat + 24 ≤ 2 ^ 64) (ht23 : tail23.length = 23) :
    (ptsToU8 errPtr .full 0#8 ∗ ptsTo (errPtr + 1#64) .full tail23) ⊢
      SpqrErrorOwn errPtr .full .stateDecode := by
  dsimp only [ptsToU8]
  have hm : (ptsTo errPtr .full [0#8] ∗ ptsTo (errPtr + 1#64) .full tail23) =
      ptsTo errPtr .full (0#8 :: tail23) := by
    simpa only [List.singleton_append, List.length_singleton] using
      (ptsTo_append (addr := errPtr) (bs1 := [0#8]) (bs2 := tail23) (by simp [ht23])).symm
  rw [hm]
  unfold SpqrErrorOwn
  refine Entails.trans ?_ (sepExists_intro _ (0#8 :: tail23))
  have hbm : SpqrErrorBytesMatch (0#8 :: tail23) .stateDecode :=
    ⟨by simp [ht23], rfl, trivial⟩
  dsimp only []
  rw [Carbon.sepConj_emp]
  exact pure_sepConj_intro_left ⟨hbnd, hbm⟩ Entails.rfl

theorem prologue_none_002c {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64) (pb : V1State)
    (tail216 : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hpb : pb.innerState = none) (ht216 : tail216.length = 216)
    (hcs : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx0 : rb.x0 = pbPtr) (hx19 : rb.x19 = sretPtr) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x002c#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        ptsToU64 pbPtr .full nicheMinus2Word ∗
        ptsTo (pbPtr + 8#64) .full tail216 ∗
        m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  have hpb_al := hb.hpb_al; have hsret_bnd := hb.hsret_bnd
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x0 := pbPtr, x19 := sretPtr } := by
    cases rb; subst hsp hx0 hx19; rfl
  conv in regsOwn _ => rw [hrb]
  rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 0x398) (by decide),
    ptsToUninit_add (addr := sretPtr + 8#64) (m := 1) (n := 0x397) (by decide),
    ptsToUninit_add (addr := (sretPtr + 8#64) + 1#64) (m := 23) (n := 0x380) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine materialize_bytes_in (sretPtr + 9#64) 23 (by sep_frame; exact Entails.rfl)
    fun tail23 htail23 => ?_
  refine Reaches.mono_pre (show _ ⊢ ctx ∗ regsOwn _ ∗ _ by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x0034
  sym_branch hbr
  sym_steps to 0x286c
  have herr_pack := pack_stateDecode_1byte (sretPtr + 8#64) tail23
    (add_ofNat_bound hsret_bnd (by decide)) htail23
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at herr_pack
  refine reaches_rw_in herr_pack (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 pbPtr nicheMinus2Word) (by sep_frame; exact Entails.rfl) ?_
  have hf_tail : ptsTo (pbPtr + 8#64) .full tail216 ⊢ |==> ptsToUninit (pbPtr + 8#64) 216 := by
    rw [← ht216]; exact ptsTo_uninit_of_full _ _
  refine reaches_bupd_in hf_tail (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in pbPtr 8 216 (by decide) (by sep_frame; exact Entails.rfl) ?_
  have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
    simp [States.from_pb, hpb]
  exact jump_join
    (exec_err_286c m rb0 _ pbPtr sretPtr pb .stateDecode physAvail slotsAvail
      (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)
      physAvail slotsAvail hcode hb.hsp0 hb.hsp980 hsret_bnd herr
      (csStatesFrame_step hcs _) rfl rfl rfl (by omega) (by omega))
    (by sep_perm)

/-! ## 5. Parametric Jump-Table Dispatcher (`0x2c..0x7c`) -/

theorem cmn_minus2_false_of_ne {w : BitVec 64} (hne : w ≠ nicheMinus2Word)
    (h : (w + 2#64 != 0#64) = false) : False := by
  have heq : w + 2#64 = 0#64 := bne_eq_false_iff_eq.mp h
  apply hne
  calc w = (w + 2#64) - 2#64 := (BitVec.add_sub_cancel w 2#64).symm
    _ = 0#64 - 2#64 := by rw [heq]
    _ = nicheMinus2Word := rfl

theorem prologue_jt_002c {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr w0 entryOff : BitVec 64)
    (idx : Nat) (pb : V1State) (R_pay : SepProp) (physAvail slotsAvail : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded statesFromPbJtAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hidx : idx < 11)
    (hne2 : w0 ≠ nicheMinus2Word)
    (hlo : ((w0 ^^^ 0x8000000000000000#64).toNat < 11 ∧
        w0 ^^^ 0x8000000000000000#64 = BitVec.ofNat 64 idx) ∨
      (11 ≤ (w0 ^^^ 0x8000000000000000#64).toNat ∧ idx = 7))
    (hoff :
      0x0080#64 +
        ((word16OfBytesLE ((statesFromPbJtAtom.bytes.drop (2 * idx)).take 2) 0).zeroExtend 64 <<< 2) =
      entryOff := by decide)
    (hcs : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx0 : rb.x0 = pbPtr) (hx19 : rb.x19 = sretPtr)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hk : ∀ (rbArm : MachineRegs),
      ArmEntryRegs rb0 rbArm pbPtr sretPtr →
      rbArm.x9 = w0 →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + entryOff)
        (ctx ∗ regsOwn rbArm ∗
          StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
          ptsToUninit sretPtr 0x3a0 ∗
          ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
          StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
          ptsToU64 pbPtr .full w0 ∗
          R_pay ∗
          m.Heap physAvail slotsAvail)
        (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
          (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps))) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x002c#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        ptsToU64 pbPtr .full w0 ∗
        R_pay ∗
        m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  have hpb_al := hb.hpb_al; have hpb_bnd := hb.hpb_bnd
  set rbInit : MachineRegs :=
    { rb with
      sp := rb0.sp - 0x980#64, x0 := pbPtr, x19 := sretPtr,
      x29 := (rb0.sp - 0x980#64) + 0x920#64 }
  have hrb : rb = rbInit := by
    dsimp only [rbInit]
    cases rb; dsimp only at hsp hx0 hx19 hx29 ⊢
    subst hsp hx0 hx19; rw [hx29]
  conv in regsOwn _ => rw [hrb]
  refine with_jt_entry idx hidx hro (hk := fun hal_jt hbnd_jt => ?_)
  have hjt_len : ((statesFromPbJtAtom.bytes.drop (2 * idx)).take 2).length = 2 := by
    have : statesFromPbJtAtom.bytes.length = 22 := by decide
    rw [List.length_take, List.length_drop]; omega
  have hjt_shl : BitVec.ofNat 64 idx <<< 1 = BitVec.ofNat 64 (2 * idx) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  rw [← hjt_shl]
  have hjt_al : (pl.atomAddr statesFromPbJtAtom.id + (BitVec.ofNat 64 idx <<< 1)).toNat % 2 = 0 := by
    rw [hjt_shl, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hlt := (pl.atomAddr statesFromPbJtAtom.id).isLt
    omega
  have hjt_bnd : (pl.atomAddr statesFromPbJtAtom.id + (BitVec.ofNat 64 idx <<< 1)).toNat + 2 ≤ 2 ^ 64 := by
    rw [hjt_shl, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗ regsOwn rbInit ∗
      ptsTo (pl.atomAddr statesFromPbJtAtom.id + (BitVec.ofNat 64 idx <<< 1)) .discarded
        ((statesFromPbJtAtom.bytes.drop (2 * idx)).take 2) ∗
      StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
      ptsToUninit sretPtr 0x3a0 ∗
      ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
      ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
      StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
      ptsToU64 pbPtr .full w0 ∗
      R_pay ∗
      m.Heap physAvail slotsAvail by sep_perm) ?_
  sym_steps to 0x0034
  sym_branch hbr_none
  · sym_steps to 0x0060
    have hx8_idx :
        (if decide (w0 ^^^ 0x8000000000000000#64 < 11#64) = true
         then w0 ^^^ 0x8000000000000000#64
         else BitVec.zeroExtend 64 (BitVec.truncate 32 7#64)) = BitVec.ofNat 64 idx := by
      rcases hlo with ⟨hlt, heq⟩ | ⟨hge, hidx7⟩
      · have hlt' : w0 ^^^ 0x8000000000000000#64 < 11#64 := by
          rw [BitVec.lt_def]; exact hlt
        rw [decide_eq_true hlt']
        exact heq
      · have hnot : ¬ (w0 ^^^ 0x8000000000000000#64 < 11#64) := by
          rw [BitVec.lt_def]; change ¬ ((w0 ^^^ 0x8000000000000000#64).toNat < 11); omega
        rw [decide_eq_false hnot, hidx7]; rfl
    conv in regsOwn _ => rw [hx8_idx]
    sym_steps to 0x006c
    have h11 : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨
        idx = 6 ∨ idx = 7 ∨ idx = 8 ∨ idx = 9 ∨ idx = 10 := by omega
    rcases h11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [hjt_shl] at hjt_al hjt_bnd ⊢
      subst hoff
      sym_steps 5
      have hpc_eq :
          ∀ off16 : BitVec 64,
            (pl.atomAddr statesFromPbAtom.id + BitVec.ofNat 64 (104 + 24)) + off16 =
              pl.atomAddr statesFromPbAtom.id + (0x0080#64 + off16) := fun off16 => by
        change (pl.atomAddr statesFromPbAtom.id + 0x0080#64) + off16 = _
        rw [BitVec.add_assoc]
      rw [hpc_eq]
      refine with_cur_rb fun rbArm hrbArm => ?_
      refine Reaches.mono_pre
        (show _ ⊢ ctx ∗ regsOwn rbArm ∗
          StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
          ptsToUninit sretPtr 0x3a0 ∗
          ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
          StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
          ptsToU64 pbPtr .full w0 ∗
          R_pay ∗
          m.Heap physAvail slotsAvail by sep_cancel) ?_
      have hrArm : ArmEntryRegs rb0 rbArm pbPtr sretPtr :=
        { csF  := by subst hrbArm; exact csStatesFrame_step hcs _
          hsp  := by subst hrbArm; rfl
          hx13 := by subst hrbArm; rfl
          hx19 := by subst hrbArm; rfl
          hx21 := by subst hrbArm; rfl
          hx23 := by subst hrbArm; rfl
          hx25 := by subst hrbArm; rfl
          hx28 := by subst hrbArm; rfl
          hx29 := by subst hrbArm; rfl }
      exact hk rbArm hrArm (by subst hrbArm; rfl)
  · exact False.elim (cmn_minus2_false_of_ne hne2 hbr_none)

theorem prologue_tagged_002c {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr tagWord entryOff tailOff : BitVec 64)
    (idx tailLen : Nat) (pb : V1State) (R_arm : SepProp) (physAvail slotsAvail : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded statesFromPbJtAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hidx : idx < 11 := by decide)
    (hne2 : tagWord ≠ nicheMinus2Word := by decide)
    (htag : (tagWord ^^^ 0x8000000000000000#64).toNat < 11 ∧
      tagWord ^^^ 0x8000000000000000#64 = BitVec.ofNat 64 idx := by decide)
    (hoff :
      0x0080#64 +
        ((word16OfBytesLE ((statesFromPbJtAtom.bytes.drop (2 * idx)).take 2) 0).zeroExtend 64 <<< 2) =
      entryOff := by decide)
    (hcs : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx0 : rb.x0 = pbPtr) (hx19 : rb.x19 = sretPtr)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (harm : ∀ (rbArm : MachineRegs),
      ArmEntryRegs rb0 rbArm pbPtr sretPtr →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + entryOff)
        (ctx ∗ regsOwn rbArm ∗
          StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
          ptsToUninit sretPtr 0x3a0 ∗
          ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
          StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
          ptsToUninit pbPtr 8 ∗
          R_arm ∗
          ptsToUninit (pbPtr + tailOff) tailLen ∗
          m.Heap physAvail slotsAvail)
        (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
          (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps))) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x002c#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        (∃ₛ tail : List (BitVec 8),
          ⌜pbPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = tailLen⌝ ∗
          ptsToU64 pbPtr .full tagWord ∗
          R_arm ∗
          ptsTo (pbPtr + tailOff) .full tail) ∗
        m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun tail => ?_
  refine Reaches.mono_pre
    (show _ ⊢ ⌜pbPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = tailLen⌝ ∗ _ by sep_frame; exact Entails.rfl)
    (Reaches.pure_left fun ⟨_, htail⟩ => ?_)
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗ regsOwn rb ∗
      StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
      ptsToUninit sretPtr 0x3a0 ∗
      ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
      ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
      StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
      ptsToU64 pbPtr .full tagWord ∗
      (R_arm ∗ ptsTo (pbPtr + tailOff) .full tail) ∗
      m.Heap physAvail slotsAvail by sep_perm) ?_
  refine prologue_jt_002c deps rb0 rb pbPtr sretPtr tagWord entryOff idx pb
    (R_arm ∗ ptsTo (pbPtr + tailOff) .full tail) physAvail slotsAvail
    hcode hro hb hidx hne2 (Or.inl htag) hoff hcs hsp hx0 hx19 hx29
    fun rbArm hrArm _ => ?_
  refine reaches_bupd_in (forget_u64 pbPtr tagWord) (by sep_frame; exact Entails.rfl) ?_
  have hf_tail : ptsTo (pbPtr + tailOff) .full tail ⊢ |==> ptsToUninit (pbPtr + tailOff) tailLen := by
    rw [← htail]; exact ptsTo_uninit_of_full _ _
  refine reaches_bupd_in hf_tail (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_perm) (harm rbArm hrArm)

end LibsignalBinary.Proofs.Spqr.StatesFromPbPrologue
