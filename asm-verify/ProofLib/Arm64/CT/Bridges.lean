/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.CT.Lift
public import ProofLib.Arm64.Logic.DslBridge
public import ProofLib.Arm64.Effects.SubroutineCt
import ProofLib.Arm64.Sep.Tactics

/-!
# Ergonomic Functional-to-CT Lifting Bridges (`ProofLib.Arm64.CT.Bridges`)

- **Layer / Role**: Untrusted AArch64 constant-time lifting metatheory (`prooflib-arm64`,
  `Role::Proof`, `0 TCB`).
- **Purpose**: Ergonomic one-call wrappers turning `.erased` `subroutine_ok_with` and
  `AtomSep.AbiCallOk` proofs into `Specs.Dsl.ComputesCT` and `Specs.Dsl.ElfLib.computesCt`
  theorems via `checkCtBytes ... = true := by decide`, eliminating `LowEqv` and `LR`-invariance
  boilerplate at call sites.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.CT

open _root_.Arm64 _root_.Arm64.Process Specs.Dsl

/-! ## 1. `WellFormedEntry` & `AbsState.mkEntry` Entry Helpers -/

/-- `WellFormedEntry` is invariant under writing `Reg.lr` (`X30`). -/
theorem wellFormedEntry_writeReg64_lr (s : State) (lr : BitVec 64)
    (h : WellFormedEntry s) : WellFormedEntry (s.writeReg64 .lr lr) := h

private theorem foldl_mask_getLsbD {w : Nat} (xs : List Nat) (acc : BitVec w) (k : Nat)
    (_hk : k < w)
    (h : (xs.foldl (fun a i => if i < w then a ||| (1#w <<< i) else a) acc).getLsbD k = true) :
    acc.getLsbD k = true ∨ k ∈ xs := by
  induction xs generalizing acc with
  | nil => left; exact h
  | cons x rest ih =>
    simp only [List.foldl_cons] at h
    rcases ih _ h with hacc | hmem
    · by_cases hx : x < w
      · simp only [hx, ↓reduceIte, BitVec.getLsbD_or, Bool.or_eq_true] at hacc
        rcases hacc with ha | hbit
        · left; exact ha
        · right
          simp only [BitVec.getLsbD_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hbit
          have hxle : x ≤ k := by have h' := hbit.1.2; simp at h'; omega
          have hsub : k - x = 0 := by
            have h1 := hbit.2
            cases hkx : k - x with
            | zero => rfl
            | succ m =>
              rw [hkx] at h1
              simp only [BitVec.getLsbD, BitVec.toNat_ofNat] at h1
              have hmod : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
              rw [hmod] at h1
              simp [Nat.testBit_succ] at h1
          have hkxEq : k = x := by omega
          subst hkxEq
          exact List.mem_cons_self
      · simp only [hx, ↓reduceIte] at hacc
        left; exact hacc
    · right; exact List.mem_cons_of_mem x hmem

/-- Build `LowEqv cenv.lr cenv.lr (AbsState.mkEntry pubGprs pubVregs (AbsState.ditOfModel model))`
    directly from `CtEntryOk` (under `WellFormedEntry`) plus equality on the declared public GPRs
    and VRegs. -/
theorem lowEqv_mkEntry_of_ctEntryOk
    {model : LeakageModel} {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {cenv : CallEnv} {s0₁ s0₂ : State}
    {pubGprs pubVregs : List Nat}
    (hct₁ : CtEntryOk model codeLoaded entry_pc WellFormedEntry cenv s0₁)
    (hct₂ : CtEntryOk model codeLoaded entry_pc WellFormedEntry cenv s0₂)
    (hpubGpr : ∀ i ∈ pubGprs, i < 31 →
        s0₁.readReg64 (.gpr (BitVec.ofNat 5 i)) = s0₂.readReg64 (.gpr (BitVec.ofNat 5 i)))
    (hpubVreg : ∀ i ∈ pubVregs, i < 32 →
        s0₁.readVReg128 (BitVec.ofNat 5 i) = s0₂.readVReg128 (BitVec.ofNat 5 i)) :
    LowEqv cenv.lr cenv.lr (AbsState.mkEntry pubGprs pubVregs (AbsState.ditOfModel model)) s0₁ s0₂ := by
  have hce : CallEnv.ofState s0₁ = CallEnv.ofState s0₂ := hct₁.2.1.trans hct₂.2.1.symm
  refine
    { run₁ := hct₁.1.2.1
      run₂ := hct₂.1.2.1
      pc_eq := hct₁.1.1.trans hct₂.1.1.symm
      dit_eq := congrArg CallEnv.dit hce
      dit_known := fun b hb => by
        have hm := hct₁.2.2.1
        cases model with
        | classicCt => simp [AbsState.ditOfModel, AbsState.mkEntry] at hb
        | armFeatDit dit =>
          cases dit with
          | callerEnabled =>
            simp only [AbsState.mkEntry, AbsState.ditOfModel, Option.some.injEq] at hb
            subst hb; exact hm.1
          | selfEnabled => simp [AbsState.ditOfModel, AbsState.mkEntry] at hb
        | armFeatDitPlusFmov dit =>
          cases dit with
          | callerEnabled =>
            simp only [AbsState.mkEntry, AbsState.ditOfModel, Option.some.injEq] at hb
            subst hb; exact hm.1
          | selfEnabled => simp [AbsState.ditOfModel, AbsState.mkEntry] at hb
      tpidr_eq := congrArg CallEnv.tpidrEl0 hce
      excl_eq := congrArg CallEnv.exclFails hce
      fpcr_eq := congrArg CallEnv.fpcr hce
      fpsr_eq := congrArg CallEnv.fpsr hce
      cpu_eq := congrArg CallEnv.cpu hce
      va₁ := hct₁.2.2.2.1.1
      va₂ := hct₂.2.2.2.1.1
      sp_eq := fun _ => congrArg CallEnv.sp hce
      nzcv_eq := fun hc => by simp [AbsState.mkEntry] at hc
      lr_orig := fun _ => ⟨congrArg CallEnv.lr hct₁.2.1, congrArg CallEnv.lr hct₂.2.1⟩
      gpr_eq := fun idx hi hb => by
        simp only [AbsState.mkEntry] at hb
        rcases foldl_mask_getLsbD pubGprs 0#31 idx.toNat hi hb with h0 | hmem
        · simp at h0
        · have heq := hpubGpr idx.toNat hmem hi
          have hidx : BitVec.ofNat 5 idx.toNat = idx := BitVec.eq_of_toNat_eq (by simp)
          rwa [hidx] at heq
      vreg_eq := fun idx hb => by
        simp only [AbsState.mkEntry] at hb
        rcases foldl_mask_getLsbD pubVregs 0#32 idx.toNat idx.isLt hb with h0 | hmem
        · simp at h0
        · have heq := hpubVreg idx.toNat hmem idx.isLt
          have hidx : BitVec.ofNat 5 idx.toNat = idx := BitVec.eq_of_toNat_eq (by simp)
          rwa [hidx] at heq }

/-! ## 2. One-Call `ComputesCT` & `ElfLib.computesCt` Lifters -/

/-- One-call `Specs.Dsl.ComputesCT` lifter from an `.erased` `subroutine_ok_with` proof +
    `checkCtBytes ... = true` under `WellFormedEntry`. -/
theorem computesCt_of_subroutine_ok_ct_lift
    {Layout Pub : Type} {Sec Out : Pub → Type}
    {model : LeakageModel} {envM : EnvModel} {abi : AbiPolicy} {prog_e : Program}
    {codeLoaded : Memory → Prop} {base entry_pc : BitVec 64}
    {bs : List (BitVec 8)} {entryIdx : Nat} {pubGprs pubVregs : List Nat}
    {f : (p : Pub) → Sec p → Out p}
    {enc : FnEncoding Layout Pub Sec Out}
    (htot : enc.TotalOnSecrets model envM codeLoaded entry_pc WellFormedEntry)
    (hchk : checkCtBytes model bs entryIdx
        (AbsState.mkEntry pubGprs pubVregs (AbsState.ditOfModel model)) = true)
    (halign : base.toNat % 4 = 0)
    (hentryPc : entry_pc = base + BitVec.ofNat 64 (4 * entryIdx))
    (hcode : ∀ m, codeLoaded m → CodeBytesLoaded base bs m)
    (henv : EnvNonSvcDet envM)
    (hPreLr : ∀ loc p (s : Sec p) s0,
        enc.pre loc p s (s0.writeReg64 .lr 1#64) = enc.pre loc p s s0)
    (hPostLr : ∀ loc p (s : Sec p) s0 sf,
        enc.post loc p s (f p s) (s0.writeReg64 .lr 1#64) ((sf.setPC 1#64).writeReg64 .lr 1#64) =
          enc.post loc p s (f p s) s0 sf)
    (hPubRegs : ∀ cenv envPub loc p (s₁ s₂ : Sec p) R₁ R₂ s0₁ s0₂,
        enc.validLayout cenv.sp loc p →
        CtEntryOk model codeLoaded entry_pc WellFormedEntry cenv s0₁ →
        CtEntryOk model codeLoaded entry_pc WellFormedEntry cenv s0₂ →
        envM.pubState s0₁ = envPub → envM.pubState s0₂ = envPub →
        (s0₁.mem ⊨ enc.pre loc p s₁ s0₁ ∗ R₁) →
        (s0₂.mem ⊨ enc.pre loc p s₂ s0₂ ∗ R₂) →
        (∀ i ∈ pubGprs, i < 31 →
          s0₁.readReg64 (.gpr (BitVec.ofNat 5 i)) = s0₂.readReg64 (.gpr (BitVec.ofNat 5 i))) ∧
        (∀ i ∈ pubVregs, i < 32 →
          s0₁.readVReg128 (BitVec.ofNat 5 i) = s0₂.readVReg128 (BitVec.ofNat 5 i)))
    (hErased : subroutine_ok_with abi prog_e codeLoaded entry_pc (enc.toSpec f) WellFormedEntry) :
    ComputesCT model envM codeLoaded entry_pc f enc abi WellFormedEntry :=
  computesCt_of_subroutine_ok_with htot hchk halign hentryPc hcode henv
    (fun s0 hw => wellFormedEntry_writeReg64_lr s0 1#64 hw)
    hPreLr hPostLr
    (fun cenv envPub loc p s₁ s₂ R₁ R₂ s0₁ s0₂ hvl hct₁ hct₂ hpub₁ hpub₂ hpre₁ hpre₂ =>
      let ⟨hg, hv⟩ := hPubRegs cenv envPub loc p s₁ s₂ R₁ R₂ s0₁ s0₂
        hvl hct₁ hct₂ hpub₁ hpub₂ hpre₁ hpre₂
      lowEqv_mkEntry_of_ctEntryOk hct₁ hct₂ hg hv)
    hErased

/-- One-call `Specs.Dsl.ElfLib.computesCt` lifter combining kernel-verified symbol/segment checks
    (`elfLib_computesCt_of_fastCheck`) with `computesCt_of_subroutine_ok_ct_lift`. -/
theorem elfLib_computesCt_of_subroutine_ok_ct_lift
    {Layout Pub : Type} {Sec Out : Pub → Type}
    {lib : Specs.Dsl.ElfLib} {img : ElfImage}
    {model : LeakageModel} {envM : EnvModel} {abi : AbiPolicy} {prog_e : Program}
    {target : List (BitVec 8)} {base entry_pc : BitVec 64}
    {segStart segLen : Nat} {bs : List (BitVec 8)} {entryIdx : Nat}
    {pubGprs pubVregs : List Nat}
    {f : (p : Pub) → Sec p → Out p}
    {enc : FnEncoding Layout Pub Sec Out}
    (hparse : ElfImage.parse lib.bytes = .ok img)
    (hsym : AtomSep.DslBridge.fastCheckUniqueSym lib.bytes target entry_pc = true)
    (hrx : AtomSep.DslBridge.fastHasRxSegment lib.bytes segStart segLen = true)
    (halignEntry : (entry_pc &&& 3#64) = 0#64)
    (hlo : segStart ≤ entry_pc.toNat)
    (hhi : entry_pc.toNat + 4 ≤ segStart + segLen)
    (htot : enc.TotalOnSecrets model envM (ElfCodeLoaded img) entry_pc WellFormedEntry)
    (hchk : checkCtBytes model bs entryIdx
        (AbsState.mkEntry pubGprs pubVregs (AbsState.ditOfModel model)) = true)
    (halign : base.toNat % 4 = 0)
    (hentryPc : entry_pc = base + BitVec.ofNat 64 (4 * entryIdx))
    (hcode : ∀ m, ElfCodeLoaded img m → CodeBytesLoaded base bs m)
    (henv : EnvNonSvcDet envM)
    (hPreLr : ∀ loc p (s : Sec p) s0,
        enc.pre loc p s (s0.writeReg64 .lr 1#64) = enc.pre loc p s s0)
    (hPostLr : ∀ loc p (s : Sec p) s0 sf,
        enc.post loc p s (f p s) (s0.writeReg64 .lr 1#64) ((sf.setPC 1#64).writeReg64 .lr 1#64) =
          enc.post loc p s (f p s) s0 sf)
    (hPubRegs : ∀ cenv envPub loc p (s₁ s₂ : Sec p) R₁ R₂ s0₁ s0₂,
        enc.validLayout cenv.sp loc p →
        CtEntryOk model (ElfCodeLoaded img) entry_pc WellFormedEntry cenv s0₁ →
        CtEntryOk model (ElfCodeLoaded img) entry_pc WellFormedEntry cenv s0₂ →
        envM.pubState s0₁ = envPub → envM.pubState s0₂ = envPub →
        (s0₁.mem ⊨ enc.pre loc p s₁ s0₁ ∗ R₁) →
        (s0₂.mem ⊨ enc.pre loc p s₂ s0₂ ∗ R₂) →
        (∀ i ∈ pubGprs, i < 31 →
          s0₁.readReg64 (.gpr (BitVec.ofNat 5 i)) = s0₂.readReg64 (.gpr (BitVec.ofNat 5 i))) ∧
        (∀ i ∈ pubVregs, i < 32 →
          s0₁.readVReg128 (BitVec.ofNat 5 i) = s0₂.readVReg128 (BitVec.ofNat 5 i)))
    (hErased : subroutine_ok_with abi prog_e (ElfCodeLoaded img) entry_pc (enc.toSpec f) WellFormedEntry) :
    lib.computesCt model envM (String.ofList (target.map (fun b => Char.ofNat b.toNat))) f enc abi :=
  AtomSep.Effects.elfLib_computesCt_of_fastCheck hparse hsym hrx halignEntry hlo hhi
    (computesCt_of_subroutine_ok_ct_lift htot hchk halign hentryPc hcode henv
      hPreLr hPostLr hPubRegs hErased)

/-! ## 3. Direct `.erased` `AbiCallOk` → `ComputesCT` Bridge -/

private theorem stepReaches_mono {prog : Program} {P Q : State → Prop} {s : State}
    (h : StepReaches prog P s) (himp : ∀ sf, P sf → Q sf) : StepReaches prog Q s := by
  induction h with
  | here hp => exact StepReaches.here (himp _ hp)
  | step hrun hprog _ ih => exact StepReaches.step hrun hprog fun s' hs' => ih s' hs'

/-- Lift an `.erased` `AtomSep.AbiCallOk` proof directly to `Specs.Dsl.subroutine_ok_with
    AbiPolicy.sysvPreserveTpidr Program.pureMem` by automatically framing `tpidrOwn .full s0.tpidrEl0`
    around `abiSpec` (requiring zero `tpidrOwn` plumbing in `abiSpec` and zero `NoSvcInMem`). -/
theorem abiCallOk_to_subroutine_ok_sysvPreserveTpidr {α : Type}
    {codeLoaded : Memory → Prop} {entry : BitVec 64} {dslSpec : Specs.Dsl.Spec α}
    {frozenDom : BitVec 64 → Bool} {ctx : AtomSep.SepProp}
    (hfrozen : ∀ m, codeLoaded m → ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false)
    (hctx : ∀ m, codeLoaded m → AtomSep.memPool m frozenDom ⊢ |==> ctx)
    (hbridge : ∀ (x : α) (s0 : State) (h_pre : Specs.Dsl.Heap),
      Specs.Dsl.AapcsEntry s0 entry →
      WellFormedEntry s0 →
      codeLoaded s0.mem →
      (dslSpec.pre x s0).holds h_pre →
      h_pre.Matches s0.mem →
      ∃ (cap : Nat) (abiSpec : AtomSep.AbiSpec) (P_pre' : AtomSep.SepProp),
        abiSpec.stackNeed ≤ cap ∧
        AtomSep.AbiCallOk (fun _ => False) entry ctx abiSpec ∧
        AtomSep.DslBridge.GroundHoldsExactBupd (AtomSep.DslBridge.toGroundHeap h_pre) P_pre' ∧
        (P_pre' ⊢ |==> (AtomSep.StackBelow s0.sp cap ∗ abiSpec.pre (AtomSep.MachineRegs.ofState s0))) ∧
        (∀ rb', AtomSep.SepNoStop (abiSpec.post (AtomSep.MachineRegs.ofState s0) rb')) ∧
        (∀ (sf : State) (h_post : AtomSep.GroundHeap),
          sf.pc = s0.readReg64 Reg.lr →
          sf.status = .Running →
          AtomSep.CalleeSavedPreserved (AtomSep.MachineRegs.ofState s0) (AtomSep.MachineRegs.ofState sf) →
          AtomSep.GroundHoldsAt sf h_post
            (AtomSep.StackBelow s0.sp cap ∗ abiSpec.post (AtomSep.MachineRegs.ofState s0) (AtomSep.MachineRegs.ofState sf)) →
          ∃ h_dsl : Specs.Dsl.Heap,
            (AtomSep.DslBridge.toGroundHeap h_dsl).Sub h_post ∧ (dslSpec.post x s0 sf).holds h_dsl)) :
    subroutine_ok_with .sysvPreserveTpidr Program.pureMem codeLoaded entry dslSpec WellFormedEntry := by
  intro x R s0 haapcs hwf hcode hic ⟨h_tot, ⟨h_pre, h_fr, hd, h_tot_eq, hpre_dsl, hfr_dsl⟩, htot_match⟩
  subst h_tot_eq
  have hm_tot_g : ((AtomSep.DslBridge.toGroundHeap h_pre).union (AtomSep.DslBridge.toGroundHeap h_fr)).Matches s0.mem := by
    rw [← AtomSep.DslBridge.toGroundHeap_union]
    exact (AtomSep.DslBridge.toGroundHeap_matches_iff _ _).mpr htot_match
  have hd_g : (AtomSep.DslBridge.toGroundHeap h_pre).Disjoint (AtomSep.DslBridge.toGroundHeap h_fr) :=
    (AtomSep.DslBridge.toGroundHeap_disjoint_iff _ _).mpr hd
  have hm_pre : h_pre.Matches s0.mem :=
    (AtomSep.DslBridge.toGroundHeap_matches_iff _ _).mp
      (AtomSep.GroundHeap.matches_union_left hd_g hm_tot_g)
  obtain ⟨cap, abiSpec, P_pre', hcap, habi, hexact, hupd, hnostop, hpost_ex⟩ :=
    hbridge x s0 h_pre haapcs hwf hcode hpre_dsl hm_pre
  have hsp16 : (AtomSep.MachineRegs.ofState s0).sp.toNat % 16 = 0 := by
    have hsp := haapcs.2.2.1
    simp only [CpuState.spAligned, beq_iff_eq] at hsp
    have h4 : (s0.sp &&& 15#64).toNat = s0.sp.toNat % 16 := by
      rw [BitVec.toNat_and]
      change s0.sp.toNat &&& 15 = s0.sp.toNat % 16
      exact Nat.and_two_pow_sub_one_eq_mod s0.sp.toNat 4
    have h0 : (s0.sp &&& 15#64).toNat = 0 := by rw [hsp]; rfl
    change s0.sp.toNat % 16 = 0; omega
  have hreach_raw := habi (AtomSep.MachineRegs.ofState s0) cap hsp16 hcap
  obtain ⟨P_ex, hP_ex_upd, hP_ex_exact⟩ := hexact
  have hsig_s0 : AtomSep.SigStateInvState s0 :=
    ⟨hwf.2.1.1, hwf.2.1.2, by
      have hr := hwf.2.2.1
      cases hrl : s0.os.rlimits with
      | mk a d f => rw [hrl] at hr; rcases hr with ⟨rfl, rfl, rfl⟩; rfl⟩
  have htp0 : AtomSep.GroundHoldsAt s0 AtomSep.GroundHeap.empty (AtomSep.tpidrOwn .full s0.tpidrEl0) :=
    AtomSep.GroundHoldsAt.tpidrOwn_full_holdsAt hwf.1 hsig_s0 hwf.2.2.2 haapcs.2.2.2
  have hpre_at : AtomSep.GroundHoldsAt s0 (AtomSep.DslBridge.toGroundHeap h_pre)
      (P_ex ∗ AtomSep.tpidrOwn .full s0.tpidrEl0) := by
    have hsep := AtomSep.GroundHoldsExact.sep_holdsAt
      (AtomSep.GroundHeap.disjoint_symm (AtomSep.DslBridge.gh_disjoint_empty_left _))
      ((AtomSep.DslBridge.toGroundHeap_matches_iff _ _).mpr hm_pre) hP_ex_exact htp0
    rwa [AtomSep.DslBridge.gh_union_comm_of_disjoint
          (AtomSep.GroundHeap.disjoint_symm (AtomSep.DslBridge.gh_disjoint_empty_left _)),
        AtomSep.DslBridge.gh_union_empty_left] at hsep
  have hreach_framed := AtomSep.Reaches.frame (AtomSep.tpidrOwn .full s0.tpidrEl0) hreach_raw
  have h1 : P_ex ⊢ |==> (AtomSep.StackBelow s0.sp cap ∗ abiSpec.pre (AtomSep.MachineRegs.ofState s0)) :=
    AtomSep.Entails.trans hP_ex_upd
      (AtomSep.Entails.trans (AtomSep.bupd_mono hupd) (AtomSep.Entails.of_eq (AtomSep.bupd_trans _)))
  have hpre_ent :
      (ctx ∗ AtomSep.regsOwn (AtomSep.MachineRegs.ofState s0) ∗
        (P_ex ∗ AtomSep.tpidrOwn .full s0.tpidrEl0)) ⊢
      |==> ((ctx ∗ AtomSep.regsOwn (AtomSep.MachineRegs.ofState s0) ∗
        AtomSep.StackBelow (AtomSep.MachineRegs.ofState s0).sp cap ∗ abiSpec.pre (AtomSep.MachineRegs.ofState s0)) ∗
        AtomSep.tpidrOwn .full s0.tpidrEl0) := by
    refine AtomSep.Entails.trans
      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
        (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
          (AtomSep.sepConj_mono h1 (AtomSep.Entails.refl _)))) ?_
    refine AtomSep.Entails.trans
      (AtomSep.sepConj_mono (AtomSep.Entails.refl _)
        (AtomSep.sepConj_mono (AtomSep.Entails.refl _) (AtomSep.bupd_frame_r _ _))) ?_
    refine AtomSep.Entails.trans
      (AtomSep.sepConj_mono (AtomSep.Entails.refl _) (AtomSep.bupd_frame_l _ _)) ?_
    refine AtomSep.Entails.trans (AtomSep.bupd_frame_l _ _) ?_
    exact AtomSep.bupd_mono (by sep_perm)
  have hreach_bupd := AtomSep.Reaches.bupd_left hpre_ent hreach_framed
  have hreach_clean : AtomSep.Reaches (fun _ => False) entry
      (ctx ∗ AtomSep.regsOwn (AtomSep.MachineRegs.ofState s0) ∗
        (P_ex ∗ AtomSep.tpidrOwn .full s0.tpidrEl0))
      (fun pc' => ∃ₛ rb',
        ⌜pc' = (AtomSep.MachineRegs.ofState s0).x30 ∧
          AtomSep.CalleeSavedPreserved (AtomSep.MachineRegs.ofState s0) rb'⌝ ∗
        AtomSep.regsOwn rb' ∗
        ((AtomSep.StackBelow s0.sp cap ∗ abiSpec.post (AtomSep.MachineRegs.ofState s0) rb') ∗
          AtomSep.tpidrOwn .full s0.tpidrEl0)) := by
    refine AtomSep.Reaches.mono_post (fun pc' => ?_) hreach_bupd
    rw [AtomSep.sepConj_assoc, AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
    refine AtomSep.sepExists_elim fun rb' => AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ rb')
    refine AtomSep.Entails.trans (by sep_perm :
      (⌜pc' = (AtomSep.MachineRegs.ofState s0).x30⌝ ∗
        (⌜AtomSep.CalleeSavedPreserved (AtomSep.MachineRegs.ofState s0) rb'⌝ ∗
          AtomSep.regsOwn rb' ∗ AtomSep.StackBelow (AtomSep.MachineRegs.ofState s0).sp cap ∗
          abiSpec.post (AtomSep.MachineRegs.ofState s0) rb') ∗
        AtomSep.tpidrOwn .full s0.tpidrEl0) ⊢
      ((⌜pc' = (AtomSep.MachineRegs.ofState s0).x30⌝ ∗
        ⌜AtomSep.CalleeSavedPreserved (AtomSep.MachineRegs.ofState s0) rb'⌝) ∗
        AtomSep.regsOwn rb' ∗
        ((AtomSep.StackBelow s0.sp cap ∗ abiSpec.post (AtomSep.MachineRegs.ofState s0) rb') ∗
          AtomSep.tpidrOwn .full s0.tpidrEl0))) ?_
    rw [AtomSep.pure_sepConj_pure]
    exact AtomSep.Entails.refl _
  haveI : ∀ (_pc' : BitVec 64) (rb' : AtomSep.MachineRegs),
      AtomSep.SepNoStop ((AtomSep.StackBelow s0.sp cap ∗ abiSpec.post (AtomSep.MachineRegs.ofState s0) rb') ∗
        AtomSep.tpidrOwn .full s0.tpidrEl0) :=
    fun _ rb' => @AtomSep.sepNoStop_sepConj _ _
      (@AtomSep.sepNoStop_sepConj _ _ (AtomSep.sepNoStop_stackBelow _ _) (hnostop rb'))
      (AtomSep.sepNoStop_tpidrOwn _ _)
  have hstep := AtomSep.Reaches.ground_adequacy_stepReaches
    (hrun := haapcs.2.1) (hpc := haapcs.1) (hva := hwf.1) (hsig := hsig_s0)
    (hd := hd_g) (hm := hm_tot_g) (hfrozen := hfrozen s0.mem hcode) (hctx := hctx s0.mem hcode)
    (hpre := hpre_at) hreach_clean
    (hicache := fun a hdom _ => hic a fun m hm => by
      rcases (hfrozen m hm a hdom).1 with h | h <;> simp [h, Perm.frozen, Perm.rx, Perm.ro])
  refine stepReaches_mono hstep ?_
  intro sf ⟨h_post, hsf_run, ⟨hsf_pc, hcs⟩, hd_post, hm_post_union, hpost_at⟩
  have htp_eq : sf.tpidrEl0 = s0.tpidrEl0 :=
    AtomSep.GroundHoldsAt.tpidrOwn_sound
      (AtomSep.GroundHoldsAt.entails (AtomSep.Entails.trans (AtomSep.Entails.of_eq (AtomSep.sepConj_comm _ _)) (AtomSep.sepConj_elim_left _ _)) hpost_at)
  have hpost_body : AtomSep.GroundHoldsAt sf h_post
      (AtomSep.StackBelow s0.sp cap ∗ abiSpec.post (AtomSep.MachineRegs.ofState s0) (AtomSep.MachineRegs.ofState sf)) :=
    AtomSep.GroundHoldsAt.entails (AtomSep.sepConj_elim_left _ _) hpost_at
  obtain ⟨h_dsl, hsub_dsl, hdsl_post⟩ := hpost_ex sf h_post hsf_pc hsf_run hcs hpost_body
  have hcs_dsl : CallingConventionPreserved s0 sf :=
    AtomSep.DslBridge.calleeSaved_to_dsl hcs (hpost_at.fpcr_eq.trans hwf.2.2.2.symm)
  have hd_dsl_fr : h_dsl.Disjoint h_fr :=
    (AtomSep.DslBridge.toGroundHeap_disjoint_iff _ _).mp
      (AtomSep.GroundHeap.sub_disjoint_left hsub_dsl hd_post)
  have hm_dsl_fr : (h_dsl.union h_fr).Matches sf.mem := by
    rw [← AtomSep.DslBridge.toGroundHeap_matches_iff, AtomSep.DslBridge.toGroundHeap_union]
    exact AtomSep.GroundHeap.sub_union_matches_left hsub_dsl hd_post hm_post_union
  exact Or.inl ⟨⟨hsf_pc, hcs_dsl.1, hsf_run⟩, ⟨hcs_dsl, trivial, htp_eq⟩,
    ⟨h_dsl.union h_fr, ⟨h_dsl, h_fr, hd_dsl_fr, rfl, hdsl_post, hfr_dsl⟩, hm_dsl_fr⟩⟩

/-- Lift an `.erased` `AtomSep.AbiCallOk` proof directly to `Specs.Dsl.ComputesCT` (under
    `AbiPolicy.sysvPreserveTpidr` and `WellFormedEntry`), requiring zero machine re-proving,
    zero `tpidrOwn` boilerplate, and zero manual trace construction. -/
theorem computesCt_of_abiCallOk_ct_lift
    {Layout Pub : Type} {Sec Out : Pub → Type}
    {model : LeakageModel} {envM : EnvModel}
    {codeLoaded : Memory → Prop} {base entry_pc : BitVec 64}
    {bs : List (BitVec 8)} {entryIdx : Nat} {pubGprs pubVregs : List Nat}
    {f : (p : Pub) → Sec p → Out p}
    {enc : FnEncoding Layout Pub Sec Out}
    {frozenDom : BitVec 64 → Bool} {ctx : AtomSep.SepProp}
    (htot : enc.TotalOnSecrets model envM codeLoaded entry_pc WellFormedEntry)
    (hchk : checkCtBytes model bs entryIdx
        (AbsState.mkEntry pubGprs pubVregs (AbsState.ditOfModel model)) = true)
    (halign : base.toNat % 4 = 0)
    (hentryPc : entry_pc = base + BitVec.ofNat 64 (4 * entryIdx))
    (hcode : ∀ m, codeLoaded m → CodeBytesLoaded base bs m)
    (henv : EnvNonSvcDet envM)
    (hfrozen : ∀ m, codeLoaded m → ∀ a, frozenDom a = true →
        (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false)
    (hctx : ∀ m, codeLoaded m → AtomSep.memPool m frozenDom ⊢ |==> ctx)
    (hPreLr : ∀ loc p (s : Sec p) s0,
        enc.pre loc p s (s0.writeReg64 .lr 1#64) = enc.pre loc p s s0)
    (hPostLr : ∀ loc p (s : Sec p) s0 sf,
        enc.post loc p s (f p s) (s0.writeReg64 .lr 1#64) ((sf.setPC 1#64).writeReg64 .lr 1#64) =
          enc.post loc p s (f p s) s0 sf)
    (hPubRegs : ∀ cenv envPub loc p (s₁ s₂ : Sec p) R₁ R₂ s0₁ s0₂,
        enc.validLayout cenv.sp loc p →
        CtEntryOk model codeLoaded entry_pc WellFormedEntry cenv s0₁ →
        CtEntryOk model codeLoaded entry_pc WellFormedEntry cenv s0₂ →
        envM.pubState s0₁ = envPub → envM.pubState s0₂ = envPub →
        (s0₁.mem ⊨ enc.pre loc p s₁ s0₁ ∗ R₁) →
        (s0₂.mem ⊨ enc.pre loc p s₂ s0₂ ∗ R₂) →
        (∀ i ∈ pubGprs, i < 31 →
          s0₁.readReg64 (.gpr (BitVec.ofNat 5 i)) = s0₂.readReg64 (.gpr (BitVec.ofNat 5 i))) ∧
        (∀ i ∈ pubVregs, i < 32 →
          s0₁.readVReg128 (BitVec.ofNat 5 i) = s0₂.readVReg128 (BitVec.ofNat 5 i)))
    (hbridge : ∀ (x : Layout × Sigma Sec) (s0 : State) (h_pre : Specs.Dsl.Heap),
        Specs.Dsl.AapcsEntry s0 entry_pc →
        WellFormedEntry s0 →
        codeLoaded s0.mem →
        ((enc.toSpec f).pre x s0).holds h_pre →
        h_pre.Matches s0.mem →
        ∃ (cap : Nat) (abiSpec : AtomSep.AbiSpec) (P_pre' : AtomSep.SepProp),
          abiSpec.stackNeed ≤ cap ∧
          AtomSep.AbiCallOk (fun _ => False) entry_pc ctx abiSpec ∧
          AtomSep.DslBridge.GroundHoldsExactBupd (AtomSep.DslBridge.toGroundHeap h_pre) P_pre' ∧
          (P_pre' ⊢ |==> (AtomSep.StackBelow s0.sp cap ∗ abiSpec.pre (AtomSep.MachineRegs.ofState s0))) ∧
          (∀ rb', AtomSep.SepNoStop (abiSpec.post (AtomSep.MachineRegs.ofState s0) rb')) ∧
          (∀ (sf : State) (h_post : AtomSep.GroundHeap),
            sf.pc = s0.readReg64 Reg.lr →
            sf.status = .Running →
            AtomSep.CalleeSavedPreserved (AtomSep.MachineRegs.ofState s0) (AtomSep.MachineRegs.ofState sf) →
            AtomSep.GroundHoldsAt sf h_post
              (AtomSep.StackBelow s0.sp cap ∗ abiSpec.post (AtomSep.MachineRegs.ofState s0) (AtomSep.MachineRegs.ofState sf)) →
            ∃ h_dsl : Specs.Dsl.Heap,
              (AtomSep.DslBridge.toGroundHeap h_dsl).Sub h_post ∧ ((enc.toSpec f).post x s0 sf).holds h_dsl)) :
    ComputesCT model envM codeLoaded entry_pc f enc .sysvPreserveTpidr WellFormedEntry :=
  computesCt_of_subroutine_ok_ct_lift htot hchk halign hentryPc hcode henv
    hPreLr hPostLr hPubRegs
    (abiCallOk_to_subroutine_ok_sysvPreserveTpidr hfrozen hctx hbridge)

end ProofLib.Arm64.CT

end
