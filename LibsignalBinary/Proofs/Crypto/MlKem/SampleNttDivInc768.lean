/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Specifications.LibsignalSpqrV1.MlKem
public import LibsignalBinary.Proofs.Crypto.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Select -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTop
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Top
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Top
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768V5GenKp
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768V5Encaps
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768V5Decaps
meta import ProofLib.Arm64

/-!
# ML-KEM-768 Incremental `SampleNTT` Divergence & Unconditional Contracts (`SampleNttDivInc768`)

Unites the ProofLib V5 ML-KEM-768 divergence proofs (`SampleNttDivInc768V5GenKp`,
`SampleNttDivInc768V5Encaps`, `SampleNttDivInc768V5Decaps`) with the terminating contracts
(`FromSeedTop`, `Encaps1Top`, `Decaps768Top`) to discharge `SampleNttDivBase.SampleNttDivergesAtPl`,
`SampleNttDivBase.SampleNttStuckPost`, `CliSpqrSendExtDeps` stuckness obligations, and
unconditional `AbiCallOk` contracts under `SampleNttDivBase.SampleNttExcuseCtx` across all three
ML-KEM-768 incremental `SampleNTT` entry points (`mlkemFromSeedSym`, `mlkemEncaps1Sym`,
`mlkemDecapsSym`) for [LibsignalBinary](../../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768

open Arm64 (State Program)
open Arm64.Process (IsSingleThreadMonOf MtState MtSteps ProcessOutcome)
open AtomSep (AbiCallOk AbiSpec Dfrac Entails ExecAt MachineRegs Reaches SepNoStop SepPersistent SepProp
  StackBelow affine_elim emp pers_dup ptsTo ptsToUninit pure_sepConj_elim_left
  pure_sepConj_intro_left regsOwn sepConj_emp sepConj_mono_left sepConj_mono_right
  sepExists_intro stopAllowed)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.MLKEM (Mlkem768FromSeedTerminates Mlkem768Encaps1Terminates
  Mlkem768DecapsTerminates mlkem768Incremental)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Crypto.Spec (mlkemFromSeedSym mlkemEncaps1Sym mlkemDecapsSym)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (SampleNttDivergesAtPl SampleNttStuckPost
  sampleNttStuckPost_absorb SampleNttExcuseCtx reaches_of_sampleNttStuck readBytes_len_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (KeccakNeonLoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (FromSeedPlacement FromSeedLoadedCtx
  FromSeedRoDataCtx FromSeedSampleRoCtx FromSeedCbdRoCtxA FromSeedCbdRoCtxB)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTop (mlkemFromSeedCallSpec mlkem_from_seed_call_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (Encaps1Placement Encaps1LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Top (mlkem_encaps1_call_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (MlkemEncaps1OutOwn mlkemEncaps1CallSpec)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (Decaps768Placement Decaps768LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Select (mlKemDecapsCallSpec)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Top (mlkem768_decapsulate_term_sym_ok)

local macro "drop_frame" : tactic => `(tactic| (sep_cancel; try exact affine_elim _))

/-! ## 1. `SepNoStop` Instances & Entrypoint Divergence Wrappers -/

instance instSepNoStopKeccakNeonLoadedCtx (pl : LinkPlacement) :
    SepNoStop (KeccakNeonLoadedCtx pl) := by
  unfold KeccakNeonLoadedCtx; infer_instance

instance instSepNoStopFromSeedLoadedCtx (pl : LinkPlacement) :
    SepNoStop (FromSeedLoadedCtx pl) := by
  unfold FromSeedLoadedCtx FromSeedRoDataCtx FromSeedSampleRoCtx FromSeedCbdRoCtxA FromSeedCbdRoCtxB
  infer_instance

instance instSepNoStopEncaps1LoadedCtx (pl : LinkPlacement) :
    SepNoStop (Encaps1LoadedCtx pl) :=
  SampleNttDivInc768V5Encaps.instSepNoStopEncaps1LoadedCtx pl

instance instSepNoStopDecaps768LoadedCtx (pl : LinkPlacement) :
    SepNoStop (Decaps768LoadedCtx pl) :=
  SampleNttDivInc768V5Decaps.instSepNoStopDecaps768LoadedCtx pl

/-- `AtomSep.ExecAt.stop_diverge_loop` non-termination at `pl.symAddr mlkemFromSeedSym`. -/
theorem step_from_seed_diverge_execAt_of_onStop {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pl : LinkPlacement} (hpl : FromSeedPlacement pl) {rb : MachineRegs} {stackNeed : Nat}
    {dqSeed : Dfrac} {seed : List.Vector (BitVec 8) 64}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 33712 ≤ stackNeed) (hdiv : ¬ Mlkem768FromSeedTerminates seed)
    (hstop : ∀ u : State, u.status = .Running → u.pc = pl.symAddr mlkemFromSeedSym →
      MachineRegs.ofState u = rb → u.mem.readBytes rb.x0 64 = seed.toList →
      (∀ (mu : MtState) (mon : Bool), IsSingleThreadMonOf mu u mon →
        ∀ msf : MtState, MtSteps Program.pureMem mu msf → msf.procStatus = .Running) → onStop u) :
    (stopAllowed onStop ∗ (FromSeedLoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x0 dqSeed seed.toList)) ⊢
      ExecAt onExit (pl.symAddr mlkemFromSeedSym) :=
  SampleNttDivInc768V5GenKp.step_from_seed_diverge_execAt_of_onStop hpl hsp hstack hdiv hstop

/-- `AtomSep.ExecAt.stop_diverge_loop` non-termination at `pl.symAddr mlkemEncaps1Sym`. -/
theorem step_encaps1_diverge_execAt_of_onStop {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pl : LinkPlacement} (hpl : Encaps1Placement pl) {rb : MachineRegs} {stackNeed : Nat}
    {dqHdr dqRand : Dfrac} {hdr rand : List (BitVec 8)}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 18336 ≤ stackNeed)
    (hx1 : hdr.length = rb.x1.toNat) (hx6 : 32 ≤ rb.x6.toNat)
    (hrand : rand.length = 32) (hdiv : ¬ Mlkem768Encaps1Terminates hdr)
    (hstop : ∀ u : State, u.status = .Running → u.pc = pl.symAddr mlkemEncaps1Sym →
      MachineRegs.ofState u = rb → u.mem.readBytes rb.x0 hdr.length = hdr →
      (∀ (mu : MtState) (mon : Bool), IsSingleThreadMonOf mu u mon →
        ∀ msf : MtState, MtSteps Program.pureMem mu msf → msf.procStatus = .Running) → onStop u) :
    (stopAllowed onStop ∗ (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
      ptsTo rb.x0 dqHdr hdr ∗ ptsTo rb.x2 dqRand rand)) ⊢
      ExecAt onExit (pl.symAddr mlkemEncaps1Sym) :=
  SampleNttDivInc768V5Encaps.step_encaps1_diverge_execAt_of_onStop hpl hsp hstack hx1 hx6 hrand hdiv hstop

/-- `AtomSep.ExecAt.stop_diverge_loop` non-termination at `pl.symAddr mlkemDecapsSym`. -/
theorem step_decaps_diverge_execAt_of_onStop {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pl : LinkPlacement} (hpl : Decaps768Placement pl) {rb : MachineRegs} {stackNeed : Nat}
    {dqDk dqCt1 dqCt2 : Dfrac} {dkVec : List.Vector (BitVec 8) 2400} {ct1Bs ct2Bs : List (BitVec 8)}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 27088 ≤ stackNeed)
    (hct1 : ct1Bs.length = 960) (hct2 : ct2Bs.length = 128) (hdiv : ¬ Mlkem768DecapsTerminates dkVec)
    (hstop : ∀ u : State, u.status = .Running → u.pc = pl.symAddr mlkemDecapsSym →
      MachineRegs.ofState u = rb → u.mem.readBytes rb.x0 2400 = dkVec.toList →
      (∀ (mu : MtState) (mon : Bool), IsSingleThreadMonOf mu u mon →
        ∀ msf : MtState, MtSteps Program.pureMem mu msf → msf.procStatus = .Running) → onStop u) :
    (stopAllowed onStop ∗ (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
      ptsTo rb.x0 dqDk dkVec.toList ∗ ptsTo rb.x1 dqCt1 ct1Bs ∗ ptsTo rb.x2 dqCt2 ct2Bs)) ⊢
      ExecAt onExit (pl.symAddr mlkemDecapsSym) :=
  SampleNttDivInc768V5Decaps.step_decaps_diverge_execAt_of_onStop hpl hsp hstack hct1 hct2 hdiv hstop

/-! ## 2. `SampleNttDivergesAtPl` & `SampleNttStuckPost` Discharge Across All 3 Entrypoints -/

theorem mlkem768_from_seed_execAt_of_stop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl) {rb : MachineRegs} {stackNeed : Nat}
    {dqSeed : Dfrac} {seed : List.Vector (BitVec 8) 64}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 33712 ≤ stackNeed) (hdiv : ¬ Mlkem768FromSeedTerminates seed) :
    (stopAllowed (SampleNttDivergesAtPl pl) ∗
      (FromSeedLoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x0 dqSeed seed.toList)) ⊢
      ExecAt onExit (pl.symAddr mlkemFromSeedSym) :=
  step_from_seed_diverge_execAt_of_onStop hpl hsp hstack hdiv fun u hrun hpc hrb hbs hsteps => by
    have hx0 : u.readReg64 .x0 = rb.x0 := by rw [← MachineRegs.readReg64_ofState u .x0, hrb]; rfl
    have hvec : (⟨u.mem.readBytes (u.readReg64 .x0) 64, readBytes_len_eq u.mem (u.readReg64 .x0) 64⟩ : List.Vector (BitVec 8) 64) = seed := by
      rcases seed with ⟨seedBs, hseed64⟩; exact Subtype.ext (hx0.symm ▸ hbs)
    exact ⟨hrun, Or.inr (Or.inr (Or.inl ⟨hpc, hvec.symm ▸ hdiv⟩)), hsteps⟩

theorem mlkem768_encaps1_execAt_of_stop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Encaps1Placement pl) {rb : MachineRegs} {stackNeed : Nat}
    {dqHdr dqRand : Dfrac} {hdr rand : List (BitVec 8)}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 18336 ≤ stackNeed)
    (hx1 : hdr.length = rb.x1.toNat) (hx6 : 32 ≤ rb.x6.toNat)
    (hrand : rand.length = 32) (hdiv : ¬ Mlkem768Encaps1Terminates hdr) :
    (stopAllowed (SampleNttDivergesAtPl pl) ∗
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x0 dqHdr hdr ∗ ptsTo rb.x2 dqRand rand)) ⊢
      ExecAt onExit (pl.symAddr mlkemEncaps1Sym) :=
  step_encaps1_diverge_execAt_of_onStop hpl hsp hstack hx1 hx6 hrand hdiv fun u hrun hpc hrb hbs hsteps => by
    have hx0 : u.readReg64 .x0 = rb.x0 := by rw [← MachineRegs.readReg64_ofState u .x0, hrb]; rfl
    have hx1_u : (u.readReg64 .x1).toNat = hdr.length := by rw [← MachineRegs.readReg64_ofState u .x1, hrb]; exact hx1.symm
    have hbs_u : u.mem.readBytes (u.readReg64 .x0) (u.readReg64 .x1).toNat = hdr := by rw [hx0, hx1_u]; exact hbs
    exact ⟨hrun, Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc, hbs_u.symm ▸ hdiv⟩))), hsteps⟩

theorem mlkem768_decapsulate_execAt_of_stop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) {rb : MachineRegs} {stackNeed : Nat}
    {dqDk dqCt1 dqCt2 : Dfrac} {dkVec : List.Vector (BitVec 8) 2400} {ct1Bs ct2Bs : List (BitVec 8)}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 27088 ≤ stackNeed)
    (hct1 : ct1Bs.length = 960) (hct2 : ct2Bs.length = 128) (hdiv : ¬ Mlkem768DecapsTerminates dkVec) :
    (stopAllowed (SampleNttDivergesAtPl pl) ∗
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        ptsTo rb.x0 dqDk dkVec.toList ∗ ptsTo rb.x1 dqCt1 ct1Bs ∗ ptsTo rb.x2 dqCt2 ct2Bs)) ⊢
      ExecAt onExit (pl.symAddr mlkemDecapsSym) :=
  step_decaps_diverge_execAt_of_onStop hpl hsp hstack hct1 hct2 hdiv fun u hrun hpc hrb hbs hsteps => by
    have hx0 : u.readReg64 .x0 = rb.x0 := by rw [← MachineRegs.readReg64_ofState u .x0, hrb]; rfl
    have hvec : (⟨u.mem.readBytes (u.readReg64 .x0) 2400, readBytes_len_eq u.mem (u.readReg64 .x0) 2400⟩ : List.Vector (BitVec 8) 2400) = dkVec := by
      rcases dkVec with ⟨dkBs, hdk2400⟩; exact Subtype.ext (hx0.symm ▸ hbs)
    exact ⟨hrun, Or.inr (Or.inr (Or.inr (Or.inr ⟨hpc, hvec.symm ▸ hdiv⟩))), hsteps⟩

theorem mlkem768_from_seed_sampleNttStuckPost {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl) {rb : MachineRegs} {stackNeed : Nat}
    {dqSeed : Dfrac} {seed : List.Vector (BitVec 8) 64} (Frame : SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 33712 ≤ stackNeed) (hdiv : ¬ Mlkem768FromSeedTerminates seed) :
    ((FromSeedLoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x0 dqSeed seed.toList) ∗ Frame) ⊢
      SampleNttStuckPost pl (pl.symAddr mlkemFromSeedSym) := by
  refine Entails.trans (sepConj_mono_left Frame ?_) (sampleNttStuckPost_absorb pl (pl.symAddr mlkemFromSeedSym) Frame)
  unfold SampleNttStuckPost; let P_entry := FromSeedLoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x0 dqSeed seed.toList
  exact Entails.trans (pure_sepConj_intro_left (fun _ => mlkem768_from_seed_execAt_of_stop hpl hsp hstack hdiv) Entails.rfl)
    (sepExists_intro (fun Q => ⌜∀ onExit, (stopAllowed (SampleNttDivergesAtPl pl) ∗ Q) ⊢ ExecAt onExit (pl.symAddr mlkemFromSeedSym)⌝ ∗ Q) P_entry)

theorem mlkem768_encaps1_sampleNttStuckPost {pl : LinkPlacement}
    (hpl : Encaps1Placement pl) {rb : MachineRegs} {stackNeed : Nat}
    {dqHdr dqRand : Dfrac} {hdr rand : List (BitVec 8)} (Frame : SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 18336 ≤ stackNeed)
    (hx1 : hdr.length = rb.x1.toNat) (hx6 : 32 ≤ rb.x6.toNat)
    (hrand : rand.length = 32) (hdiv : ¬ Mlkem768Encaps1Terminates hdr) :
    ((Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x0 dqHdr hdr ∗ ptsTo rb.x2 dqRand rand) ∗ Frame) ⊢
      SampleNttStuckPost pl (pl.symAddr mlkemEncaps1Sym) := by
  refine Entails.trans (sepConj_mono_left Frame ?_) (sampleNttStuckPost_absorb pl (pl.symAddr mlkemEncaps1Sym) Frame)
  unfold SampleNttStuckPost; let P_entry := Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x0 dqHdr hdr ∗ ptsTo rb.x2 dqRand rand
  exact Entails.trans (pure_sepConj_intro_left (fun _ => mlkem768_encaps1_execAt_of_stop hpl hsp hstack hx1 hx6 hrand hdiv) Entails.rfl)
    (sepExists_intro (fun Q => ⌜∀ onExit, (stopAllowed (SampleNttDivergesAtPl pl) ∗ Q) ⊢ ExecAt onExit (pl.symAddr mlkemEncaps1Sym)⌝ ∗ Q) P_entry)

theorem mlkem768_decapsulate_sampleNttStuckPost {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) {rb : MachineRegs} {stackNeed : Nat}
    {dqDk dqCt1 dqCt2 : Dfrac} {dkVec : List.Vector (BitVec 8) 2400} {ct1Bs ct2Bs : List (BitVec 8)}
    (Frame : SepProp) (hsp : rb.sp.toNat % 16 = 0) (hstack : 27088 ≤ stackNeed)
    (hct1 : ct1Bs.length = 960) (hct2 : ct2Bs.length = 128) (hdiv : ¬ Mlkem768DecapsTerminates dkVec) :
    ((Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        ptsTo rb.x0 dqDk dkVec.toList ∗ ptsTo rb.x1 dqCt1 ct1Bs ∗ ptsTo rb.x2 dqCt2 ct2Bs) ∗ Frame) ⊢
      SampleNttStuckPost pl (pl.symAddr mlkemDecapsSym) := by
  refine Entails.trans (sepConj_mono_left Frame ?_) (sampleNttStuckPost_absorb pl (pl.symAddr mlkemDecapsSym) Frame)
  unfold SampleNttStuckPost; let P_entry := Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x0 dqDk dkVec.toList ∗ ptsTo rb.x1 dqCt1 ct1Bs ∗ ptsTo rb.x2 dqCt2 ct2Bs
  exact Entails.trans (pure_sepConj_intro_left (fun _ => mlkem768_decapsulate_execAt_of_stop hpl hsp hstack hct1 hct2 hdiv) Entails.rfl)
    (sepExists_intro (fun Q => ⌜∀ onExit, (stopAllowed (SampleNttDivergesAtPl pl) ∗ Q) ⊢ ExecAt onExit (pl.symAddr mlkemDecapsSym)⌝ ∗ Q) P_entry)

/-! ## 3. `Reaches` Contracts Producing `SampleNttStuckPost` & `CliSpqrSendExtDeps` Discharge -/

/-- `Reaches` contract at `pl.symAddr mlkemFromSeedSym` producing `SampleNttStuckPost pl`. -/
theorem mlkem768_from_seed_stuck_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Frame : SepProp} (hpl : FromSeedPlacement pl) (hctx : ctx ⊢ FromSeedLoadedCtx pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqSeed : Dfrac} {seed : List.Vector (BitVec 8) 64}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 33712 ≤ stackNeed) (hdiv : ¬ Mlkem768FromSeedTerminates seed) :
    Reaches onExit (pl.symAddr mlkemFromSeedSym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x0 dqSeed seed.toList ∗ Frame) (SampleNttStuckPost pl) :=
  Reaches.mono_pre (Entails.trans (sepConj_mono_left _ hctx)
      (Entails.trans (by sep_perm) (mlkem768_from_seed_sampleNttStuckPost (dqSeed := dqSeed) hpl Frame hsp hstack hdiv)))
    (Reaches.refl_post onExit (pl.symAddr mlkemFromSeedSym) (SampleNttStuckPost pl))

/-- `Reaches` contract at `pl.symAddr mlkemEncaps1Sym` producing `SampleNttStuckPost pl`. -/
theorem mlkem768_encaps1_stuck_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Frame : SepProp} (hpl : Encaps1Placement pl) (hctx : ctx ⊢ Encaps1LoadedCtx pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqHdr dqRand : Dfrac} {hdr rand : List (BitVec 8)}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 18336 ≤ stackNeed)
    (hx1 : hdr.length = rb.x1.toNat) (hx6 : 32 ≤ rb.x6.toNat)
    (hrand : rand.length = 32) (hdiv : ¬ Mlkem768Encaps1Terminates hdr) :
    Reaches onExit (pl.symAddr mlkemEncaps1Sym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x0 dqHdr hdr ∗ ptsTo rb.x2 dqRand rand ∗ Frame)
      (SampleNttStuckPost pl) :=
  Reaches.mono_pre (Entails.trans (sepConj_mono_left _ hctx)
      (Entails.trans (by sep_perm) (mlkem768_encaps1_sampleNttStuckPost (dqHdr := dqHdr) (dqRand := dqRand) hpl Frame hsp hstack hx1 hx6 hrand hdiv)))
    (Reaches.refl_post onExit (pl.symAddr mlkemEncaps1Sym) (SampleNttStuckPost pl))

/-- `Reaches` contract at `pl.symAddr mlkemDecapsSym` producing `SampleNttStuckPost pl`. -/
theorem mlkem768_decapsulate_stuck_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Frame : SepProp} (hpl : Decaps768Placement pl) (hctx : ctx ⊢ Decaps768LoadedCtx pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqDk dqCt1 dqCt2 : Dfrac}
    {dkVec : List.Vector (BitVec 8) 2400} {ct1Bs ct2Bs : List (BitVec 8)}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 27088 ≤ stackNeed)
    (hct1 : ct1Bs.length = 960) (hct2 : ct2Bs.length = 128) (hdiv : ¬ Mlkem768DecapsTerminates dkVec) :
    Reaches onExit (pl.symAddr mlkemDecapsSym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        ptsTo rb.x0 dqDk dkVec.toList ∗ ptsTo rb.x1 dqCt1 ct1Bs ∗ ptsTo rb.x2 dqCt2 ct2Bs ∗ Frame)
      (SampleNttStuckPost pl) :=
  Reaches.mono_pre (Entails.trans (sepConj_mono_left _ hctx)
      (Entails.trans (by sep_perm) (mlkem768_decapsulate_sampleNttStuckPost (dqDk := dqDk) (dqCt1 := dqCt1) (dqCt2 := dqCt2) hpl Frame hsp hstack hct1 hct2 hdiv)))
    (Reaches.refl_post onExit (pl.symAddr mlkemDecapsSym) (SampleNttStuckPost pl))

theorem mlkem768_from_seed_call_stuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (hpl : FromSeedPlacement pl) (hctx : ctx ⊢ FromSeedLoadedCtx pl)
    (rb : MachineRegs) (seedPtr sretPtr : BitVec 64) (dqSeed : Dfrac)
    (seed : List.Vector (BitVec 8) 64) (cap : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 33712 ≤ cap)
    (hx0 : rb.x0 = seedPtr) (_hx8 : rb.x8 = sretPtr) (hdiv : ¬ Mlkem768FromSeedTerminates seed)
    (_hbSeed : seedPtr.toNat + 64 ≤ 2 ^ 64) (_hbSret : sretPtr.toNat + 2400 ≤ 2 ^ 64) :
    Reaches onExit (pl.symAddr mlkemFromSeedSym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 2400 ∗ ptsTo seedPtr dqSeed seed.toList)
      (SampleNttStuckPost pl) := by
  subst hx0; exact Reaches.mono_pre (by sep_perm)
    (mlkem768_from_seed_stuck_ok (dqSeed := dqSeed) (Frame := ptsToUninit sretPtr 2400) hpl hctx hsp hstack hdiv)

theorem mlkem768_encaps1_call_stuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (hpl : Encaps1Placement pl) (hctx : ctx ⊢ Encaps1LoadedCtx pl)
    (rb : MachineRegs) (hdrPtr randPtr esPtr ssPtr sretPtr : BitVec 64)
    (dqHdr dqRand : Dfrac) (hdr : List (BitVec 8)) (rand : List.Vector (BitVec 8) 32) (cap : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 18336 ≤ cap)
    (hx0 : rb.x0 = hdrPtr) (hx1 : rb.x1 = BitVec.ofNat 64 hdr.length) (hx2 : rb.x2 = randPtr)
    (_hx3 : rb.x3 = esPtr) (_hx4 : rb.x4 = 2080#64) (_hx5 : rb.x5 = ssPtr) (hx6 : rb.x6 = 32#64)
    (_hx8 : rb.x8 = sretPtr) (hdiv : ¬ Mlkem768Encaps1Terminates hdr) (hlt : hdr.length < 2 ^ 64)
    (_hbHdr : hdrPtr.toNat + hdr.length ≤ 2 ^ 64) (_hbRand : randPtr.toNat + 32 ≤ 2 ^ 64)
    (_hbEs : esPtr.toNat + 2080 ≤ 2 ^ 64) (_hbSs : ssPtr.toNat + 32 ≤ 2 ^ 64) (_hbSret : sretPtr.toNat + 961 ≤ 2 ^ 64) :
    Reaches onExit (pl.symAddr mlkemEncaps1Sym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 961 ∗
        ptsToUninit esPtr 2080 ∗ ptsToUninit ssPtr 32 ∗ ptsTo hdrPtr dqHdr hdr ∗ ptsTo randPtr dqRand rand.toList)
      (SampleNttStuckPost pl) := by
  subst hx0 hx2
  have hlen : hdr.length = rb.x1.toNat := by rw [hx1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hx6_ge : 32 ≤ rb.x6.toNat := by rw [hx6]; decide
  exact Reaches.mono_pre (by sep_perm)
    (mlkem768_encaps1_stuck_ok (dqHdr := dqHdr) (dqRand := dqRand)
      (Frame := ptsToUninit sretPtr 961 ∗ ptsToUninit esPtr 2080 ∗ ptsToUninit ssPtr 32)
      hpl hctx hsp hstack hlen hx6_ge rand.toList_length hdiv)

/-! ## 4. `SampleNttExcuseCtx` Discharge & Unconditional `AbiCallOk` Contracts -/

private theorem reaches_any_of_stuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {ctx Loaded Rest P_core : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ Loaded) (hexc : ctx ⊢ SampleNttExcuseCtx onExit pl) {post : BitVec 64 → SepProp}
    (halign : (Loaded ∗ Rest) ⊢ P_core) (hstuck : (P_core ∗ emp) ⊢ SampleNttStuckPost pl pc) :
    Reaches onExit pc (ctx ∗ Rest) post := by
  refine reaches_of_sampleNttStuck (pl := pl) (R := emp) ?_; rw [sepConj_emp]
  have hboth : ctx ⊢ SampleNttExcuseCtx onExit pl ∗ Loaded := by
    conv_lhs => rw [pers_dup ctx]
    exact Entails.trans (sepConj_mono_left _ hexc) (sepConj_mono_right _ hctx)
  have hcore : (Loaded ∗ Rest) ⊢ SampleNttStuckPost pl pc := by rw [← sepConj_emp P_core] at halign; exact Entails.trans halign hstuck
  exact Entails.trans (sepConj_mono_left _ hboth) (Entails.trans (by sep_perm) (sepConj_mono_right _ hcore))

/-- `SampleNttExcuseCtx`-backed divergence discharge at `pl.symAddr mlkemFromSeedSym`. -/
theorem mlkem768_from_seed_reaches_stuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : FromSeedPlacement pl) (hctx : ctx ⊢ FromSeedLoadedCtx pl) (hexc : ctx ⊢ SampleNttExcuseCtx onExit pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqSeed : Dfrac} {seed : List.Vector (BitVec 8) 64} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 33712 ≤ stackNeed) (hdiv : ¬ Mlkem768FromSeedTerminates seed) :
    Reaches onExit (pl.symAddr mlkemFromSeedSym)
      (ctx ∗ (regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x0 dqSeed seed.toList ∗ R)) post :=
  reaches_any_of_stuck hctx hexc (by drop_frame) (mlkem768_from_seed_sampleNttStuckPost (dqSeed := dqSeed) hpl emp hsp hstack hdiv)

/-- `SampleNttExcuseCtx`-backed divergence discharge at `pl.symAddr mlkemEncaps1Sym`. -/
theorem mlkem768_encaps1_reaches_stuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : Encaps1Placement pl) (hctx : ctx ⊢ Encaps1LoadedCtx pl) (hexc : ctx ⊢ SampleNttExcuseCtx onExit pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqHdr dqRand : Dfrac} {hdr rand : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 18336 ≤ stackNeed)
    (hx1 : hdr.length = rb.x1.toNat) (hx6 : 32 ≤ rb.x6.toNat)
    (hrand : rand.length = 32) (hdiv : ¬ Mlkem768Encaps1Terminates hdr) :
    Reaches onExit (pl.symAddr mlkemEncaps1Sym)
      (ctx ∗ (regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ ptsTo rb.x0 dqHdr hdr ∗ ptsTo rb.x2 dqRand rand ∗ R)) post :=
  reaches_any_of_stuck hctx hexc (by drop_frame) (mlkem768_encaps1_sampleNttStuckPost (dqHdr := dqHdr) (dqRand := dqRand) hpl emp hsp hstack hx1 hx6 hrand hdiv)

/-- `SampleNttExcuseCtx`-backed divergence discharge at `pl.symAddr mlkemDecapsSym`. -/
theorem mlkem768_decapsulate_reaches_stuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : Decaps768Placement pl) (hctx : ctx ⊢ Decaps768LoadedCtx pl) (hexc : ctx ⊢ SampleNttExcuseCtx onExit pl)
    {rb : MachineRegs} {stackNeed : Nat} {dqDk dqCt1 dqCt2 : Dfrac}
    {dkVec : List.Vector (BitVec 8) 2400} {ct1Bs ct2Bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0) (hstack : 27088 ≤ stackNeed)
    (hct1 : ct1Bs.length = 960) (hct2 : ct2Bs.length = 128) (hdiv : ¬ Mlkem768DecapsTerminates dkVec) :
    Reaches onExit (pl.symAddr mlkemDecapsSym)
      (ctx ∗ (regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
        ptsTo rb.x0 dqDk dkVec.toList ∗ ptsTo rb.x1 dqCt1 ct1Bs ∗ ptsTo rb.x2 dqCt2 ct2Bs ∗ R)) post :=
  reaches_any_of_stuck hctx hexc (by drop_frame)
    (mlkem768_decapsulate_sampleNttStuckPost (dqDk := dqDk) (dqCt1 := dqCt1) (dqCt2 := dqCt2) hpl emp hsp hstack hct1 hct2 hdiv)

/-- Unconditional (`SampleNttExcuseCtx`-backed) `from_seed` call specification (`rfl`-identical to
`Incremental768.mlkemFromSeedUncondCallSpec`). -/
@[expose] def mlkemFromSeedUncondCallSpec (K : MlKem)
    (seedPtr sretPtr : BitVec 64) (dqSeed : Dfrac) (seed : List.Vector (BitVec 8) 64) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = seedPtr ∧ rb.x8 = sretPtr ∧ seedPtr.toNat + 64 ≤ 2 ^ 64 ∧ sretPtr.toNat + 2400 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 2400 ∗ ptsTo seedPtr dqSeed seed.toList
  post := fun _ _ => ptsTo sretPtr .full (K.keyPair seed).toList ∗ ptsTo seedPtr dqSeed seed.toList

#derive_abi_frames mlkemFromSeedUncondCallSpec

/-- Unconditional (`SampleNttExcuseCtx`-backed) `encapsulate1` call specification (`rfl`-identical to
`Incremental768.mlkemEncaps1UncondCallSpec`). -/
@[expose] def mlkemEncaps1UncondCallSpec (K : MlKem)
    (hdrPtr randPtr esPtr ssPtr sretPtr : BitVec 64) (dqHdr dqRand : Dfrac)
    (hdr : List (BitVec 8)) (rand : List.Vector (BitVec 8) 32) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = hdrPtr ∧ rb.x1 = BitVec.ofNat 64 hdr.length ∧ rb.x2 = randPtr ∧ rb.x3 = esPtr ∧ rb.x4 = 2080#64 ∧
      rb.x5 = ssPtr ∧ rb.x6 = 32#64 ∧ rb.x8 = sretPtr ∧ hdr.length < 2 ^ 64 ∧ hdrPtr.toNat + hdr.length ≤ 2 ^ 64 ∧
      randPtr.toNat + 32 ≤ 2 ^ 64 ∧ esPtr.toNat + 2080 ≤ 2 ^ 64 ∧ ssPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 961 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 961 ∗ ptsToUninit esPtr 2080 ∗ ptsToUninit ssPtr 32 ∗ ptsTo hdrPtr dqHdr hdr ∗ ptsTo randPtr dqRand rand.toList
  post := fun _ _ => MlkemEncaps1OutOwn sretPtr esPtr ssPtr (K.encaps1 hdr rand) ∗ ptsTo hdrPtr dqHdr hdr ∗ ptsTo randPtr dqRand rand.toList

#derive_abi_frames mlkemEncaps1UncondCallSpec

section UncondSymOk
attribute [local irreducible] mlkem768Incremental

theorem mlkem768_from_seed_div_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : FromSeedPlacement pl) (hctx : ctx ⊢ FromSeedLoadedCtx pl) (hexc : ctx ⊢ SampleNttExcuseCtx onExit pl)
    (seedPtr sretPtr : BitVec 64) (dqSeed : Dfrac) (seed : List.Vector (BitVec 8) 64) (stackNeed : Nat)
    (hstack : 33712 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr mlkemFromSeedSym) ctx
      (mlkemFromSeedUncondCallSpec mlkem768Incremental seedPtr sretPtr dqSeed seed stackNeed) := by
  by_cases hterm : Mlkem768FromSeedTerminates seed
  · exact AbiCallOk.conseq
      (spec := mlkemFromSeedCallSpec mlkem768Incremental seedPtr sretPtr dqSeed seed stackNeed)
      (Nat.le_refl stackNeed)
      (fun _ => by
        dsimp only [mlkemFromSeedUncondCallSpec, mlkemFromSeedCallSpec]
        apply pure_sepConj_elim_left; intro ⟨hx0, hx8, hb1, hb2⟩
        exact pure_sepConj_intro_left ⟨hx0, hx8, hterm, hb1, hb2⟩ Entails.rfl)
      (fun _ _ => Entails.rfl) (mlkem_from_seed_call_ok hpl hctx seedPtr sretPtr dqSeed seed stackNeed hstack)
  · apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [mlkemFromSeedUncondCallSpec]
    refine Reaches.mono_pre
      (P' := ⌜rb.x0 = seedPtr ∧ rb.x8 = sretPtr ∧ seedPtr.toNat + 64 ≤ 2 ^ 64 ∧ sretPtr.toNat + 2400 ≤ 2 ^ 64⌝ ∗
        (ctx ∗ (regsOwn rb ∗ StackBelow rb.sp stackNeed ∗ (ptsToUninit sretPtr 2400 ∗ ptsTo seedPtr dqSeed seed.toList))))
      (by sep_perm) (Reaches.pure_left fun ⟨hx0, _, _, _⟩ => ?_)
    subst hx0; exact Reaches.mono_pre (by sep_perm)
      (mlkem768_from_seed_reaches_stuck (dqSeed := dqSeed) (R := ptsToUninit sretPtr 2400) hpl hctx hexc hsp hstack hterm)

theorem mlkem768_encaps1_div_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : Encaps1Placement pl) (hctx : ctx ⊢ Encaps1LoadedCtx pl) (hexc : ctx ⊢ SampleNttExcuseCtx onExit pl)
    (hdrPtr randPtr esPtr ssPtr sretPtr : BitVec 64) (dqHdr dqRand : Dfrac)
    (hdr : List (BitVec 8)) (rand : List.Vector (BitVec 8) 32) (stackNeed : Nat)
    (hstack : 18336 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr mlkemEncaps1Sym) ctx
      (mlkemEncaps1UncondCallSpec mlkem768Incremental hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand stackNeed) := by
  by_cases hterm : Mlkem768Encaps1Terminates hdr
  · exact AbiCallOk.conseq
      (spec := mlkemEncaps1CallSpec mlkem768Incremental hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand stackNeed)
      (Nat.le_refl stackNeed)
      (fun _ => by
        dsimp only [mlkemEncaps1UncondCallSpec, mlkemEncaps1CallSpec]
        apply pure_sepConj_elim_left; intro ⟨h0, h1, h2, h3, h4, h5, h6, h8, hlt, hb0, hb1, hb2, hb3, hb4⟩
        exact pure_sepConj_intro_left ⟨h0, h1, h2, h3, h4, h5, h6, h8, hterm, hlt, hb0, hb1, hb2, hb3, hb4⟩ Entails.rfl)
      (fun _ _ => Entails.rfl)
      (AbiCallOk.mono_ctx hctx (mlkem_encaps1_call_ok onExit hpl hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand stackNeed hstack))
  · apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [mlkemEncaps1UncondCallSpec]
    refine Reaches.mono_pre
      (P' := ⌜rb.x0 = hdrPtr ∧ rb.x1 = BitVec.ofNat 64 hdr.length ∧ rb.x2 = randPtr ∧ rb.x3 = esPtr ∧ rb.x4 = 2080#64 ∧
          rb.x5 = ssPtr ∧ rb.x6 = 32#64 ∧ rb.x8 = sretPtr ∧ hdr.length < 2 ^ 64 ∧ hdrPtr.toNat + hdr.length ≤ 2 ^ 64 ∧
          randPtr.toNat + 32 ≤ 2 ^ 64 ∧ esPtr.toNat + 2080 ≤ 2 ^ 64 ∧ ssPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 961 ≤ 2 ^ 64⌝ ∗
        (ctx ∗ (regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
          (ptsToUninit sretPtr 961 ∗ ptsToUninit esPtr 2080 ∗ ptsToUninit ssPtr 32 ∗ ptsTo hdrPtr dqHdr hdr ∗ ptsTo randPtr dqRand rand.toList))))
      (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, _, _, _, hx6, _, hlt, _⟩ => ?_)
    subst hx0 hx2
    have hlen : hdr.length = rb.x1.toNat := by rw [hx1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hx6_ge : 32 ≤ rb.x6.toNat := by rw [hx6]; decide
    exact Reaches.mono_pre (by sep_perm)
      (mlkem768_encaps1_reaches_stuck (dqHdr := dqHdr) (dqRand := dqRand)
        (R := ptsToUninit sretPtr 961 ∗ ptsToUninit esPtr 2080 ∗ ptsToUninit ssPtr 32)
        hpl hctx hexc hsp hstack hlen hx6_ge rand.toList_length hterm)

theorem mlkem768_decapsulate_div_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : Decaps768Placement pl) (hctx : ctx ⊢ Decaps768LoadedCtx pl) (hexc : ctx ⊢ SampleNttExcuseCtx onExit pl)
    (stackNeed : Nat) (dkPtr ct1Ptr ct2Ptr sretPtr : BitVec 64) (dqDk dqCt1 dqCt2 : Dfrac)
    (dkVec : List.Vector (BitVec 8) 2400) (ct1Vec : List.Vector (BitVec 8) 960) (ct2Vec : List.Vector (BitVec 8) 128)
    (hstack : 27088 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr mlkemDecapsSym) ctx
      (mlKemDecapsCallSpec mlkem768Incremental stackNeed dkPtr ct1Ptr ct2Ptr sretPtr dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec) := by
  by_cases hterm : Mlkem768DecapsTerminates dkVec
  · exact mlkem768_decapsulate_term_sym_ok hpl hctx stackNeed dkPtr ct1Ptr ct2Ptr sretPtr
      dqDk dqCt1 dqCt2 dkVec ct1Vec ct2Vec hterm hstack
  · apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [mlKemDecapsCallSpec]
    refine Reaches.mono_pre
      (P' := ⌜rb.x0 = dkPtr ∧ rb.x1 = ct1Ptr ∧ rb.x2 = ct2Ptr ∧ rb.x8 = sretPtr ∧
          dkPtr.toNat + 2400 ≤ 2 ^ 64 ∧ ct1Ptr.toNat + 960 ≤ 2 ^ 64 ∧
          ct2Ptr.toNat + 128 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
        (ctx ∗ (regsOwn rb ∗ StackBelow rb.sp stackNeed ∗
          (ptsTo dkPtr dqDk dkVec.toList ∗ ptsTo ct1Ptr dqCt1 ct1Vec.toList ∗
            ptsTo ct2Ptr dqCt2 ct2Vec.toList ∗ ptsToUninit sretPtr 32))))
      (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, _, _, _, _, _⟩ => ?_)
    subst hx0 hx1 hx2
    exact Reaches.mono_pre (by sep_perm)
      (mlkem768_decapsulate_reaches_stuck (dqDk := dqDk) (dqCt1 := dqCt1) (dqCt2 := dqCt2)
        (R := ptsToUninit sretPtr 32)
        hpl hctx hexc hsp hstack ct1Vec.toList_length ct2Vec.toList_length hterm)

end UncondSymOk

end LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivInc768
