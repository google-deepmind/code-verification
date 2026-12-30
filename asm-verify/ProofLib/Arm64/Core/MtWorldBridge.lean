/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.MtWorld
public import ProofLib.Arm64.Core.World
import Iris.Algebra.Lib.ExclAuth
import Iris.Instances.UPred.Instance

/-!
# Unified `WorldUR` ↔ `MtIProp` Homomorphism & Ghost-Slot Bridge (`ProofLib.Core.MtWorldBridge`)

- **Layer / Role**: Internal unified Iris bridge (`ProofLib:Core`, untrusted).
- **Purpose**: Connects single-threaded `WorldUR` (`ProofLib.Core.World`) and the unified
  multi-threaded Iris logic `MtIProp` (`ProofLib.Core.MtWorld`):
  1. Authoritative-fragment agreement and frame-preserving update laws for `ownMtStateAuth` /
     `ownMtFrag`, `ownStopTraceRaw`, `ownGhostRaw`, `ownAuthNat` / `ownFragNat`, and `ownExclNat`.
  2. Fresh ghost-name allocation (`ownAuthNat_alloc`, `ownExclNat_alloc`) via `GenMap.bound`.
  3. Exact CMRA homomorphism `projTidWorld (tid : Tid) : IResUR Arm64MtGF → WorldUR` and
     functorial proposition lifter `liftTidUPredFor (tid : Tid) : Iris.UPred WorldUR → MtIProp`
     preserving all BI connectives and lifting single-thread `StateInterp` / `RawStepAt4`
     frame-preserving updates directly onto any thread `tid` of `MtState`.
-/

public section

local stepindex Nat

namespace AtomSep.MtIris

open Arm64 Arm64.Process
open Iris Iris.OFE Iris.ORA Iris.BI Iris.View

/-! ## 1. Authoritative-Fragment Machine Camera Laws -/

private theorem view_ext {A B : Type _} [OFE A] [UORA B] {R : Iris.ViewRel A B}
    {x y : Iris.View R} (h1 : x.auth = y.auth) (h2 : x.frag = y.frag) : x = y := by
  cases x; cases y; cases h1; cases h2; rfl

private theorem ordN_of_inc {α : Type _} [ORA α] [IncOrd α] {n : Nat} {a b : α} (h : a ≼ b) :
    a ≼ₒ{n} b :=
  Ordered.ordN_of_ord n (IncOrd.inc_ord h)

private theorem option_op_eq_none_left {α : Type} [ORA α] {a b : Option α}
    (h : a • b = none) : a = none := by
  cases a with
  | none => rfl
  | some x => cases b <;> cases h

theorem view_auth_one_op_auth_none {A B : Type _} [OFE A] [UORA B] {R : Iris.ViewRel A B}
    [Iris.IsViewRel R] {k : Nat} {a : A} {x : Iris.View R} (hv : ✓{k} ((●V a : Iris.View R) • x)) :
    x.auth = none := by
  cases hx : x.auth with
  | none => rfl
  | some q =>
    exfalso
    rcases q with ⟨dq, ag⟩
    have hcomb : ((●V a : Iris.View R) • x).auth = some (Iris.DFrac.own 1 • dq, Iris.toAgree a • ag) := by
      change some (Iris.DFrac.own 1, Iris.toAgree a) • x.auth = _
      rw [hx]; rfl
    have hvdq : ✓{k} (Iris.DFrac.own 1 • dq) := by
      cases hmv : (●V a : Iris.View R) • x with
      | mk ma mf =>
        rw [hmv] at hv hcomb
        simp only at hcomb
        subst hcomb
        exact hv.1
    have hlt : (1 : Iris.Qp).val < 1 :=
      Iris.DFrac.valid_own_op (Iris.ORA.Discrete.discrete_valid (ORA.validN_of_le (Nat.zero_le _) hvdq))
    exact absurd hlt (by decide)

private theorem getUCMRASlot_of_ordN_bridge {Extra : Nat → Iris.GFunctor}
    (i : GType) (γ : GName) [HasUnit (SlotElemFor Extra i)]
    [Unital (SlotElemFor Extra i)] [OrdIncN (SlotElemFor Extra i)] [Iris.OFE.Discrete (SlotElemFor Extra i)]
    {n : Nat} {r1 r2 : IResUR (MtGF Extra)} (hord : r1 ≼ₒ{n} r2) :
    getUCMRASlot i γ r1 ≼ getUCMRASlot i γ r2 := by
  have hgi : (r1 i).car γ ≼ₒ{n} (r2 i).car γ := hord i γ
  unfold getUCMRASlot
  cases h1 : (r1 i).car γ with
  | none => exact ⟨getUCMRASlot i γ r2, (Unital.unit_left_id (α := SlotElemFor Extra i)).symm⟩
  | some a =>
    cases h2 : (r2 i).car γ with
    | none =>
      rw [h1, h2] at hgi
      exact False.elim hgi
    | some b =>
      rw [h1, h2] at hgi
      cases hgi with
      | inl hdist =>
        have hab : a = b := Iris.OFE.Discrete.discrete_0 (hdist.le (Nat.zero_le _))
        exact ⟨HasUnit.unit, by rw [hab, ORA.comm.trans Unital.unit_left_id]⟩
      | inr hord' =>
        obtain ⟨c, hc⟩ := OrdIncN.ordN_incN hord'
        have hab : b = a • c := Iris.OFE.Discrete.discrete_0 (hc.le (Nat.zero_le _))
        exact ⟨c, hab⟩

theorem ownMtStateAuth_valid {Extra : Nat → Iris.GFunctor} (ms : GhostMtState) :
    ownMtStateAuth (Extra := Extra) ms ⊢ (⌜UserVaMapped ms.shared.mem ∧ MtSigStateInv ms⌝ : MtIPropFor Extra) := by
  refine (ownUCMRA_valid 2 MachineGName _).trans (Iris.BI.pure_mono fun hv => ?_)
  have hrel : MtMachineViewRel 0 ⟨(.conc, false, ms)⟩ {} :=
    (Iris.View.auth_one_validN_iff 0 (DiscreteVal.mk (ExecMode.conc, false, ms))).mp (hv.validN (n := 0))
  exact ⟨hrel.1, hrel.2.1⟩

theorem ownMtStateAuth_fpcrInv {Extra : Nat → Iris.GFunctor} (ms : GhostMtState) :
    ownMtStateAuth (Extra := Extra) ms ⊢ (⌜MtFpcrInv ms⌝ : MtIPropFor Extra) := by
  refine (ownUCMRA_valid 2 MachineGName _).trans (Iris.BI.pure_mono fun hv => ?_)
  have hrel : MtMachineViewRel 0 ⟨(.conc, false, ms)⟩ {} :=
    (Iris.View.auth_one_validN_iff 0 (DiscreteVal.mk (ExecMode.conc, false, ms))).mp (hv.validN (n := 0))
  exact hrel.2.2.2.2.2.1

theorem ownMtStateAuth_movprfxInv {Extra : Nat → Iris.GFunctor} (ms : GhostMtState) :
    ownMtStateAuth (Extra := Extra) ms ⊢ (⌜MtMovprfxInv ms⌝ : MtIPropFor Extra) := by
  refine (ownUCMRA_valid 2 MachineGName _).trans (Iris.BI.pure_mono fun hv => ?_)
  have hrel : MtMachineViewRel 0 ⟨(.conc, false, ms)⟩ {} :=
    (Iris.View.auth_one_validN_iff 0 (DiscreteVal.mk (ExecMode.conc, false, ms))).mp (hv.validN (n := 0))
  exact hrel.2.2.2.2.2.2.1

theorem ownMtStateAuth_frag_agree_full {Extra : Nat → Iris.GFunctor} (ms : GhostMtState) (f : MtMachineFrag) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag f) ⊢
      (⌜UserVaMapped ms.shared.mem ∧ MtSigStateInv ms ∧ MtMachineRelProp ms f ∧ MtTpidrDiscardOnly f⌝ : MtIPropFor Extra) := by
  unfold ownMtStateAuth ownMtFrag ownMachineRaw
  rw [← ownUCMRA_op 2 MachineGName _ _]
  refine (ownUCMRA_valid 2 MachineGName _).trans (Iris.BI.pure_mono fun hv => ?_)
  have h := (Iris.View.auth_one_op_frag_validN_iff (n := 0) (a := DiscreteVal.mk (ExecMode.conc, false, ms)) (b := f)).mp
    (hv.validN (n := 0))
  exact ⟨h.1, h.2.1, h.2.2.1, (h.2.2.2.1 rfl).1⟩

theorem ownMtStateAuth_frag_ditRel {Extra : Nat → Iris.GFunctor} (ms : GhostMtState) (f : MtMachineFrag) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag f) ⊢ (⌜MtDitRel ms f⌝ : MtIPropFor Extra) := by
  unfold ownMtStateAuth ownMtFrag ownMachineRaw
  rw [← ownUCMRA_op 2 MachineGName _ _]
  refine (ownUCMRA_valid 2 MachineGName _).trans (Iris.BI.pure_mono fun hv => ?_)
  have h := (Iris.View.auth_one_op_frag_validN_iff (n := 0) (a := DiscreteVal.mk (ExecMode.conc, false, ms)) (b := f)).mp
    (hv.validN (n := 0))
  exact (h.2.2.2.1 rfl).2.1

theorem ownMtStateAuth_frag_exclMonUnknownOnly {Extra : Nat → Iris.GFunctor} (ms : GhostMtState) (f : MtMachineFrag) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag f) ⊢ (⌜MtExclMonUnknownOnly f⌝ : MtIPropFor Extra) := by
  unfold ownMtStateAuth ownMtFrag ownMachineRaw
  rw [← ownUCMRA_op 2 MachineGName _ _]
  refine (ownUCMRA_valid 2 MachineGName _).trans (Iris.BI.pure_mono fun hv => ?_)
  have h := (Iris.View.auth_one_op_frag_validN_iff (n := 0) (a := DiscreteVal.mk (ExecMode.conc, false, ms)) (b := f)).mp
    (hv.validN (n := 0))
  exact (h.2.2.2.1 rfl).2.2

theorem ownMtStateAuth_frag_agree {Extra : Nat → Iris.GFunctor} (ms : GhostMtState) (f : MtMachineFrag) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag f) ⊢
      (⌜UserVaMapped ms.shared.mem ∧ MtSigStateInv ms ∧ MtMachineRelProp ms f⌝ : MtIPropFor Extra) :=
  (ownMtStateAuth_frag_agree_full ms f).trans (Iris.BI.pure_mono fun ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩)

theorem ownMtStateAuth_frag_tpidrDiscardOnly {Extra : Nat → Iris.GFunctor} (ms : GhostMtState) (f : MtMachineFrag) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag f) ⊢ (⌜MtTpidrDiscardOnly f⌝ : MtIPropFor Extra) :=
  (ownMtStateAuth_frag_agree_full ms f).trans (Iris.BI.pure_mono fun ⟨_, _, _, h4⟩ => h4)

theorem ownMtStateAuth_frag_update_rel {Extra : Nat → Iris.GFunctor} {ms ms' : GhostMtState} {f f' : MtMachineFrag}
    (hva' : UserVaMapped ms'.shared.mem)
    (hsig' : MtSigStateInv ms')
    (hrel : ∀ f_frame : MtMachineFrag,
      UserVaMapped ms.shared.mem →
      MtSigStateInv ms →
      MtMachineRelProp ms (f • f_frame) →
      MtMachineRelProp ms' (f' • f_frame))
    (hnoOwn : MtTpidrDiscardOnly f → MtTpidrDiscardOnly f')
    (hdit : ∀ f_frame : MtMachineFrag,
      MtDitRel ms (f • f_frame) →
      MtDitRel ms' (f' • f_frame))
    (hmon : MtExclMonUnknownOnly f → MtExclMonUnknownOnly f')
    (hfpcr' : MtFpcrInv ms → MtFpcrInv ms')
    (hmov' : MtMovprfxInv ms → MtMovprfxInv ms')
    (hhw' : ∀ f_frame : MtMachineFrag,
      MtMachineRelProp ms (f • f_frame) →
      ✓ (f' • f_frame) →
      MtHwMonRel .conc ms (f • f_frame) →
      MtHwMonRel .conc ms' (f' • f_frame)) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag f) ⊢
      |==> iprop(ownMtStateAuth ms' ∗ ownMtFrag f') := by
  unfold ownMtStateAuth ownMtFrag ownMachineRaw
  rw [← ownUCMRA_op 2 MachineGName _ _, ← ownUCMRA_op 2 MachineGName _ _]
  refine ownUCMRA_update 2 MachineGName ?_
  refine Iris.View.auth_one_op_frag_update (R := MtMachineViewRel) fun _ bf hvr => ?_
  rcases hvr with ⟨hva, hsig, hmr, hconc, _, hfpcr, hmov, hhw⟩
  have ⟨hdisc0, hdit0, hmon0⟩ := hconc rfl
  have hmr' : MtMachineRelProp ms' (f' • bf) := hrel bf hva hsig hmr
  exact ⟨hva', hsig', hmr', fun _ =>
    ⟨mtTpidrDiscardOnly_op (hnoOwn (mtTpidrDiscardOnly_mono_left hdisc0))
       (mtTpidrDiscardOnly_mono_right hdisc0),
     hdit bf hdit0,
     mtExclMonUnknownOnly_op_of_valid (hmon (mtExclMonUnknownOnly_mono_left hmon0))
       (mtExclMonUnknownOnly_mono_right hmon0) (mtMachineRelProp_valid hmr')⟩,
    (fun ht => nomatch ht),
    hfpcr' hfpcr,
    hmov' hmov,
    hhw' bf hmr (mtMachineRelProp_valid hmr') hhw⟩

theorem ownMtStateAuth_frag_update {Extra : Nat → Iris.GFunctor} {ms ms' : GhostMtState} {f f' : MtMachineFrag}
    (hva' : UserVaMapped ms'.shared.mem)
    (hsig' : MtSigStateInv ms')
    (hrel : ∀ f_frame : MtMachineFrag,
      UserVaMapped ms.shared.mem →
      MtSigStateInv ms →
      MtMachineRelProp ms (f • f_frame) →
      MtMachineRelProp ms' (f' • f_frame))
    (hnoOwn : MtTpidrDiscardOnly f → MtTpidrDiscardOnly f' := by
      intro _ t
      simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_tpidr,
        fragRegs, fragRegsCore, fragPtsTo, fragPtsToUninit, fragCodeAt, fragTpidr,
        fragSigAltStack, fragSigMask, fragSigPending]
      repeat (split <;> simp [TpidrDiscardOnly])
      try (simp [TpidrDiscardOnly]; rfl))
    (hdit : ∀ f_frame : MtMachineFrag,
      MtDitRel ms (f • f_frame) →
      MtDitRel ms' (f' • f_frame) := by
      intro ff hdit t hne
      have hne' : ((f • ff).threads t).dit ≠ none := by
        simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_dit] using hne
      obtain ⟨ts, hts, hd⟩ := hdit t hne'
      refine ⟨ts, hts, ?_⟩
      simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_dit] using hd)
    (hmon : MtExclMonUnknownOnly f → MtExclMonUnknownOnly f' := by
      intro _ t
      simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_exclMon,
        fragRegs, fragRegsCore, fragPtsTo, fragPtsToUninit, fragCodeAt, fragTpidr,
        fragSigAltStack, fragSigMask, fragSigPending, ditFragAt, ThreadCpuFrag.ditFrag]
      repeat (split <;> simp [ExclMonUnknownOnly])
      try (simp [ExclMonUnknownOnly]; rfl))
    (hfpcr' : MtFpcrInv ms → MtFpcrInv ms' := by exact id)
    (hmov' : MtMovprfxInv ms → MtMovprfxInv ms' := by exact id)
    (hhw' : ∀ f_frame : MtMachineFrag,
      ✓ (f' • f_frame) →
      MtHwMonRel .conc ms (f • f_frame) →
      MtHwMonRel .conc ms' (f' • f_frame) := by
      intro ff _ hhw
      refine ⟨⟨fun t => ?_, fun t ts hts => ?_, fun t => ?_, fun t => ?_⟩, ?_, ?_⟩
      · have ht := hhw.1.1 t
        simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_exclMonAddr,
          fragRegs, fragRegsCore, fragPtsTo, fragPtsToUninit, fragCodeAt, fragTpidr,
          fragSigAltStack, fragSigMask, fragSigPending, ditFragAt, ThreadCpuFrag.ditFrag] at ht ⊢
        try exact ht
        repeat (split <;> simp [ExclMonAddrUnknownOnly])
      · have ht := hhw.1.2.1 t ts hts
        simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_concExclMonAddr,
          fragRegs, fragRegsCore, fragPtsTo, fragPtsToUninit, fragCodeAt, fragTpidr,
          fragSigAltStack, fragSigMask, fragSigPending, ditFragAt, ThreadCpuFrag.ditFrag] at ht ⊢
        try exact ht
      · have ht := hhw.1.2.2.1 t
        simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_concExclMonAddr,
          fragRegs, fragRegsCore, fragPtsTo, fragPtsToUninit, fragCodeAt, fragTpidr,
          fragSigAltStack, fragSigMask, fragSigPending, ditFragAt, ThreadCpuFrag.ditFrag] at ht ⊢
        try exact ht
      · have ht := hhw.1.2.2.2 t
        simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_exclMonAddr,
          ThreadCpuFrag.op_concExclMonAddr,
          fragRegs, fragRegsCore, fragPtsTo, fragPtsToUninit, fragCodeAt, fragTpidr,
          fragSigAltStack, fragSigMask, fragSigPending, ditFragAt, ThreadCpuFrag.ditFrag] at ht ⊢
        try exact ht
      · intro ag hag
        exact hhw.2.1 ag (by simpa [MtMachineFrag.op_zvaGranule, atTid,
          fragRegs, fragRegsCore, fragPtsTo, fragPtsToUninit, fragCodeAt, fragTpidr,
          fragSigAltStack, fragSigMask, fragSigPending, ditFragAt] using hag)
      · intro ag hag
        exact hhw.2.2 ag (by simpa [MtMachineFrag.op_cacheLine, atTid,
          fragRegs, fragRegsCore, fragPtsTo, fragPtsToUninit, fragCodeAt, fragTpidr,
          fragSigAltStack, fragSigMask, fragSigPending, ditFragAt] using hag)) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag f) ⊢
      |==> iprop(ownMtStateAuth ms' ∗ ownMtFrag f') :=
  ownMtStateAuth_frag_update_rel hva' hsig' hrel hnoOwn hdit hmon hfpcr' hmov' (fun ff _ hv hhw => hhw' ff hv hhw)

theorem ownMtStateAuth_update_alloc {Extra : Nat → Iris.GFunctor} {ms ms' : GhostMtState} {f' : MtMachineFrag}
    (hva' : UserVaMapped ms'.shared.mem)
    (hsig' : MtSigStateInv ms')
    (hrel : ∀ f_frame : MtMachineFrag,
      UserVaMapped ms.shared.mem →
      MtSigStateInv ms →
      MtMachineRelProp ms f_frame →
      MtMachineRelProp ms' (f' • f_frame))
    (hdisc' : MtTpidrDiscardOnly f' := by exact mtTpidrDiscardOnly_unit)
    (hdit' : ∀ f_frame : MtMachineFrag,
      MtDitRel ms f_frame →
      MtDitRel ms' (f' • f_frame) := by
      intro ff hdit t hne
      have hne' : (ff.threads t).dit ≠ none := by
        simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_dit] using hne
      obtain ⟨ts, hts, hd⟩ := hdit t hne'
      refine ⟨ts, hts, ?_⟩
      simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_dit] using hd)
    (hmon' : MtExclMonUnknownOnly f' := by exact mtExclMonUnknownOnly_unit)
    (hfpcr' : MtFpcrInv ms → MtFpcrInv ms' := by exact id)
    (hmov' : MtMovprfxInv ms → MtMovprfxInv ms' := by exact id)
    (hhw' : ∀ f_frame : MtMachineFrag,
      ✓ (f' • f_frame) →
      MtHwMonRel .conc ms f_frame →
      MtHwMonRel .conc ms' (f' • f_frame) := by
      intro ff _ hhw
      refine ⟨⟨fun t => ?_, fun t ts hts => ?_, fun t => ?_, fun t => ?_⟩, ?_, ?_⟩
      · have ht := hhw.1.1 t
        simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_exclMonAddr,
          fragRegs, fragRegsCore, fragPtsTo, fragPtsToUninit, fragCodeAt, fragTpidr,
          fragSigAltStack, fragSigMask, fragSigPending, ditFragAt, ThreadCpuFrag.ditFrag] at ht ⊢
        try exact ht
        repeat (split <;> simp [ExclMonAddrUnknownOnly])
      · have ht := hhw.1.2.1 t ts hts
        simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_concExclMonAddr,
          fragRegs, fragRegsCore, fragPtsTo, fragPtsToUninit, fragCodeAt, fragTpidr,
          fragSigAltStack, fragSigMask, fragSigPending, ditFragAt, ThreadCpuFrag.ditFrag] at ht ⊢
        try exact ht
      · have ht := hhw.1.2.2.1 t
        simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_concExclMonAddr,
          fragRegs, fragRegsCore, fragPtsTo, fragPtsToUninit, fragCodeAt, fragTpidr,
          fragSigAltStack, fragSigMask, fragSigPending, ditFragAt, ThreadCpuFrag.ditFrag] at ht ⊢
        try exact ht
      · have ht := hhw.1.2.2.2 t
        simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_exclMonAddr,
          ThreadCpuFrag.op_concExclMonAddr,
          fragRegs, fragRegsCore, fragPtsTo, fragPtsToUninit, fragCodeAt, fragTpidr,
          fragSigAltStack, fragSigMask, fragSigPending, ditFragAt, ThreadCpuFrag.ditFrag] at ht ⊢
        try exact ht
      · intro ag hag
        exact hhw.2.1 ag (by simpa [MtMachineFrag.op_zvaGranule, atTid,
          fragRegs, fragRegsCore, fragPtsTo, fragPtsToUninit, fragCodeAt, fragTpidr,
          fragSigAltStack, fragSigMask, fragSigPending, ditFragAt] using hag)
      · intro ag hag
        exact hhw.2.2 ag (by simpa [MtMachineFrag.op_cacheLine, atTid,
          fragRegs, fragRegsCore, fragPtsTo, fragPtsToUninit, fragCodeAt, fragTpidr,
          fragSigAltStack, fragSigMask, fragSigPending, ditFragAt] using hag)) :
    ownMtStateAuth (Extra := Extra) ms ⊢ |==> iprop(ownMtStateAuth ms' ∗ ownMtFrag f') := by
  have hunit : ownMtStateAuth (Extra := Extra) ms = iprop(ownMtStateAuth ms ∗ ownMtFrag {}) := by
    rw [ownMtFrag_unit]
    exact (Iris.BI.BiEntails.to_eq Iris.BI.sep_emp).symm
  rw [hunit]
  refine ownMtStateAuth_frag_update hva' hsig' (fun ff hva hsig hmr => ?_) (fun _ => hdisc')
    (fun ff hdit => hdit' ff (by rwa [← MtMachineFrag.unit_eq, UORA.unit_left_id] at hdit))
    (fun _ => hmon') hfpcr' hmov'
    (fun ff hv hhw => hhw' ff hv (by rwa [← MtMachineFrag.unit_eq, UORA.unit_left_id] at hhw))
  rw [← MtMachineFrag.unit_eq, UORA.unit_left_id] at hmr
  exact hrel ff hva hsig hmr

/-- Mint persistent `tpidrOwn .discarded ts.tpidrEl0` for any live/existing thread `tid` directly
    from `ownMtStateAuth ms` in `.conc` mode (sound because `MtMachineViewRel` enforces
    `MtTpidrDiscardOnly` on every `.conc` fragment). -/
theorem ownMtStateAuth_bupd_tpidr_discarded {Extra : Nat → Iris.GFunctor} {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    (hts : ms.threads tid = some ts) :
    ownMtStateAuth (Extra := Extra) ms ⊢
      |==> iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragTpidr .discard ts.tpidrEl0))) := by
  have hunit : ownMtStateAuth (Extra := Extra) ms = iprop(ownMtStateAuth ms ∗ ownMtFrag {}) := by
    rw [ownMtFrag_unit]
    exact (Iris.BI.BiEntails.to_eq Iris.BI.sep_emp).symm
  rw [hunit]
  unfold ownMtStateAuth ownMtFrag ownMachineRaw
  rw [← ownUCMRA_op 2 MachineGName _ _, ← ownUCMRA_op 2 MachineGName _ _]
  refine ownUCMRA_update 2 MachineGName ?_
  refine Iris.View.auth_one_op_frag_update (R := MtMachineViewRel) fun _ bf hvr => ?_
  rcases hvr with ⟨hva, hsig, hmr, hconc, _, hfpcr, hmov, hhw⟩
  rw [← MtMachineFrag.unit_eq, UORA.unit_left_id] at hmr hconc hhw
  have ⟨hdisc_bf, hdit_bf, hmon_bf⟩ := hconc rfl
  have hdisc_new : MtTpidrDiscardOnly (atTid tid (fragTpidr .discard ts.tpidrEl0)) :=
    (mtTpidrDiscardOnly_atTid_iff tid _).mpr rfl
  refine ⟨hva, hsig, ?_, fun _ => ⟨mtTpidrDiscardOnly_op hdisc_new hdisc_bf, ?_, ?_⟩, (fun ht => nomatch ht), hfpcr, hmov, ?_⟩
  · have hsplit := (mtMachineRelProp_threadSingle_iff hts bf).mp hmr
    change MtMachineRelProp ms (atTid tid (fragTpidr .discard ts.tpidrEl0) • bf)
    rw [mtMachineRelProp_threadSingle_iff hts]
    refine ⟨?_, ?_, (fun t hne_t hne_f => ?_), ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · change (none : Option (Iris.Excl (DiscreteVal SigAltStack))) • bf.linux.os.sigAltStack = none; rw [hsplit.1.1]; rfl
      · change (none : Option (Iris.Excl (DiscreteVal (BitVec 64)))) • bf.linux.os.sigMask = none; rw [hsplit.1.2.1]; rfl
      · change (none : Option (Iris.Excl (DiscreteVal (BitVec 64)))) • bf.linux.os.sigPending = none; rw [hsplit.1.2.2]; rfl
    · rw [projectTid_op, projectTid_atTid]
      rw [show MachineRelProp (ms.toThreadSingle ts) (fragTpidr .discard ts.tpidrEl0 • projectTid tid bf) ↔
            MachineRelPropCore arm64LinuxCpuView (ms.toThreadSingle ts)
              (fragTpidr .discard ts.tpidrEl0 • projectTid tid bf) from Iff.rfl,
          machineRelPropCore_iff_linux]
      have hbf' := (machineRelPropCore_iff_linux (V := arm64LinuxCpuView) (ms.toThreadSingle ts) (projectTid tid bf)).mp hsplit.2.1
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · change ExclOptRel _ (none • (projectTid tid bf).regs)
        exact hbf'.1
      · change DfracAgreeOptRel ts.tpidrEl0
          (some (Iris.DFrac.discard, Iris.toAgree (DiscreteVal.mk ts.tpidrEl0)) • (bf.threads tid).tpidr)
        cases hft : (bf.threads tid).tpidr with
        | none => exact ⟨trivial, rfl⟩
        | some p =>
          rcases p with ⟨df, ag⟩
          have hdf : df = .discard := by
            have hd := hdisc_bf tid
            rw [hft] at hd
            exact hd
          subst hdf
          have hag : ag = Iris.toAgree (DiscreteVal.mk ts.tpidrEl0) := by
            have hr := hbf'.2.1
            change DfracAgreeOptRel ts.tpidrEl0 (bf.threads tid).tpidr at hr
            rw [hft] at hr
            exact hr.2
          subst hag
          exact ⟨trivial, Iris.Agree.idemp⟩
      · intro k hk
        change ((UORA.unit : ExclBound) • (projectTid tid bf).exclBound).bound = some k at hk
        rw [UORA.unit_left_id] at hk
        exact hbf'.2.2.1 k hk
      · exact hbf'.2.2.2.1
      · have htoL : toLinuxCore (fragTpidr .discard ts.tpidrEl0) = (UORA.unit : LinuxMemFrag) := rfl
        rw [toLinuxCore_op, htoL, UORA.unit_left_id]
        exact hbf'.2.2.2.2
    · have htf_eq : (atTid tid (fragTpidr .discard ts.tpidrEl0) • bf).threads t = bf.threads t := by
        simp only [MtMachineFrag.op_threads, atTid, beq_eq_false_iff_ne.mpr hne_t]
        exact UORA.unit_left_id
      rw [htf_eq] at hne_f ⊢
      exact hsplit.2.2.1 t hne_t hne_f
    · simp only [MtMachineFrag.op_threads, atTid, BEq.rfl, ↓reduceIte, toThreadCpu, ThreadCpuFrag.op_dit]
      exact hsplit.2.2.2.1
    · simp only [MtMachineFrag.op_threads, atTid, BEq.rfl, ↓reduceIte, toThreadCpu, ThreadCpuFrag.op_exclMon]
      exact hsplit.2.2.2.2.1
    · rw [projectTid_op, projectTid_atTid]
      exact hsplit.2.2.2.2.2.1
    · simp only [MtMachineFrag.op_threads, atTid, BEq.rfl, ↓reduceIte, toThreadCpu,
        ThreadCpuFrag.op_concExclMonAddr]
      exact hsplit.2.2.2.2.2.2
  · intro t hne
    have hdit_t : ((atTid tid (fragTpidr .discard ts.tpidrEl0) • bf).threads t).dit = (bf.threads t).dit := by
      simp only [MtMachineFrag.op_threads, atTid, ThreadCpuFrag.op_dit]
      split <;> rfl
    rw [hdit_t] at hne ⊢
    exact hdit_bf t hne
  · intro t
    have hmon_t : ((atTid tid (fragTpidr .discard ts.tpidrEl0) • bf).threads t).exclMon = (bf.threads t).exclMon := by
      simp only [MtMachineFrag.op_threads, atTid, ThreadCpuFrag.op_exclMon]
      split <;> rfl
    rw [hmon_t]
    exact hmon_bf t
  · refine mtHwMonRel_conc_preserved_swap (f := {}) (f' := atTid tid (fragTpidr .discard ts.tpidrEl0))
      (fun t => by dsimp only [atTid, toThreadCpu]; split <;> rfl)
      (fun t => by dsimp only [atTid, toThreadCpu]; split <;> rfl)
      rfl rfl rfl rfl (exclMonPreservedOrCleared_refl ms) ?_
    change MtHwMonRel .conc ms ((UORA.unit : MtMachineFrag) • bf)
    rw [UORA.unit_left_id]
    exact hhw

/-! ## 2. StopTrace, Ghost, ExclAuth Nat, and Excl Nat Slot Laws -/

theorem ownStopTraceRaw_unit {Extra : Nat → Iris.GFunctor} :
    ownStopTraceRaw (Extra := Extra) UORA.unit = (iprop(emp) : MtIPropFor Extra) :=
  ownUCMRA_unit 3 StopTraceGName

theorem ownStopTraceRaw_op {Extra : Nat → Iris.GFunctor} (a b : StopTraceUR) :
    ownStopTraceRaw (Extra := Extra) (a • b) = iprop(ownStopTraceRaw a ∗ ownStopTraceRaw b) :=
  ownUCMRA_op 3 StopTraceGName a b

theorem ownStopTraceRaw_valid {Extra : Nat → Iris.GFunctor} (a : StopTraceUR) :
    ownStopTraceRaw (Extra := Extra) a ⊢ (⌜✓ a⌝ : MtIPropFor Extra) :=
  ownUCMRA_valid 3 StopTraceGName a

theorem ownStopTraceRaw_update {Extra : Nat → Iris.GFunctor} {a b : StopTraceUR} (h : a ~~> b) :
    ownStopTraceRaw (Extra := Extra) a ⊢ |==> ownStopTraceRaw b :=
  ownUCMRA_update 3 StopTraceGName h

theorem ownGhostRaw_unit {Extra : Nat → Iris.GFunctor} :
    ownGhostRaw (Extra := Extra) UORA.unit = (iprop(emp) : MtIPropFor Extra) :=
  ownUCMRA_unit 4 GhostGName

theorem ownGhostRaw_op {Extra : Nat → Iris.GFunctor} (a b : GhostUR) :
    ownGhostRaw (Extra := Extra) (a • b) = iprop(ownGhostRaw a ∗ ownGhostRaw b) :=
  ownUCMRA_op 4 GhostGName a b

theorem ownGhostRaw_valid {Extra : Nat → Iris.GFunctor} (a : GhostUR) :
    ownGhostRaw (Extra := Extra) a ⊢ (⌜✓ a⌝ : MtIPropFor Extra) :=
  ownUCMRA_valid 4 GhostGName a

theorem ownGhostRaw_update {Extra : Nat → Iris.GFunctor} {a b : GhostUR} (h : a ~~> b) :
    ownGhostRaw (Extra := Extra) a ⊢ |==> ownGhostRaw b :=
  ownUCMRA_update 4 GhostGName h

theorem ownAuthNat_frag_agree {Extra : Nat → Iris.GFunctor} (γ : GName) (a b : Nat) :
    iprop(ownAuthNat (Extra := Extra) γ a ∗ ownFragNat γ b) ⊢ (⌜a = b⌝ : MtIPropFor Extra) := by
  unfold ownAuthNat ownFragNat
  rw [← ownUCMRA_op 7 γ _ _]
  refine (ownUCMRA_valid 7 γ _).trans (Iris.BI.pure_mono fun hv => ?_)
  exact congrArg DiscreteVal.val (Iris.ExclAuth.agree hv)

theorem ownAuthNat_frag_update {Extra : Nat → Iris.GFunctor} (γ : GName) (a b c : Nat) :
    iprop(ownAuthNat (Extra := Extra) γ a ∗ ownFragNat γ b) ⊢
      |==> iprop(ownAuthNat γ c ∗ ownFragNat γ c) := by
  unfold ownAuthNat ownFragNat
  rw [← ownUCMRA_op 7 γ _ _, ← ownUCMRA_op 7 γ _ _]
  exact ownUCMRA_update 7 γ
    (Iris.ExclAuth.update (a := DiscreteVal.mk a) (b := DiscreteVal.mk b) (a' := DiscreteVal.mk c))

/-- Allocate a fresh authoritative-fragment `Nat` ghost cell (`ExclAuth Nat`). -/
theorem ownAuthNat_alloc {Extra : Nat → Iris.GFunctor} (n0 : Nat) :
    (iprop(emp) : MtIPropFor Extra) ⊢ |==> iprop(∃ γ : GName, ownAuthNat γ n0 ∗ ownFragNat γ n0) := by
  intro n r _ k rf _ hvr
  obtain ⟨N1, hN1⟩ := (r.val 7).bound
  obtain ⟨N2, hN2⟩ := (rf 7).bound
  let γ : GName := max N1 N2
  have hrγ : (r.val 7).car γ = none := hN1 γ (Nat.le_max_left _ _)
  have hrfγ : (rf 7).car γ = none := hN2 γ (Nat.le_max_right _ _)
  let elem : SlotElemFor Extra 7 := (Iris.ExclAuth.auth (A := DiscreteVal Nat) ⟨n0⟩) •
                           (Iris.ExclAuth.frag (A := DiscreteVal Nat) ⟨n0⟩)
  let r' : IResUR (MtGF Extra) := setSlot 7 γ elem r.val
  refine ⟨r', ?_, iprop(ownAuthNat γ n0 ∗ ownFragNat γ n0), ⟨γ, rfl⟩, ?_⟩
  · intro j m
    by_cases hj : j = 7
    · subst hj
      by_cases hm : m = γ
      · subst hm
        change ✓{k} ((r' 7).car γ • (rf 7).car γ)
        simp only [r', setSlot, ↓reduceDIte, genMap_alter_car_eq, hrfγ]
        exact (Iris.ExclAuth.valid (a := DiscreteVal.mk n0)).validN
      · have hv0 : ✓{k} ((r.val 7).car m • (rf 7).car m) := hvr 7 m
        change ✓{k} ((r' 7).car m • (rf 7).car m)
        simpa [r', setSlot, genMap_alter_car_ne _ hm] using hv0
    · have hv0 : ✓{k} ((r.val j).car m • (rf j).car m) := hvr j m
      change ✓{k} ((r' j).car m • (rf j).car m)
      simpa [r', setSlot, hj] using hv0
  · unfold ownAuthNat ownFragNat
    rw [← ownUCMRA_op 7 γ _ _]
    refine ⟨HasUnit.unit, ?_⟩
    have hslot : getUCMRASlot 7 γ r' = elem := by
      unfold getUCMRASlot r' setSlot
      simp only [↓reduceDIte, genMap_alter_car_eq]
    rw [hslot]
    exact (ORA.comm.trans Unital.unit_left_id).symm

/-- Allocate a fresh exclusive `Nat` ghost token (`Excl Nat`). -/
theorem ownExclNat_alloc {Extra : Nat → Iris.GFunctor} (v : Nat) :
    (iprop(emp) : MtIPropFor Extra) ⊢ |==> iprop(∃ γ : GName, ownExclNat γ v) := by
  intro n r _ k rf _ hvr
  obtain ⟨N1, hN1⟩ := (r.val 6).bound
  obtain ⟨N2, hN2⟩ := (rf 6).bound
  let γ : GName := max N1 N2
  have hrfγ : (rf 6).car γ = none := hN2 γ (Nat.le_max_right _ _)
  let elem : SlotElemFor Extra 6 := Iris.Excl.excl ⟨v⟩
  let r' : IResUR (MtGF Extra) := setSlot 6 γ elem r.val
  refine ⟨r', ?_, ownExclNat γ v, ⟨γ, rfl⟩, ?_⟩
  · intro j m
    by_cases hj : j = 6
    · subst hj
      by_cases hm : m = γ
      · subst hm
        change ✓{k} ((r' 6).car γ • (rf 6).car γ)
        simp only [r', setSlot, ↓reduceDIte, genMap_alter_car_eq, hrfγ]
        trivial
      · have hv0 : ✓{k} ((r.val 6).car m • (rf 6).car m) := hvr 6 m
        change ✓{k} ((r' 6).car m • (rf 6).car m)
        simpa [r', setSlot, genMap_alter_car_ne _ hm] using hv0
    · have hv0 : ✓{k} ((r.val j).car m • (rf j).car m) := hvr j m
      change ✓{k} ((r' j).car m • (rf j).car m)
      simpa [r', setSlot, hj] using hv0
  · change resAt 6 γ elem ≼ₒ{k} r'
    intro j m
    by_cases hj : j = 6
    · subst hj
      by_cases hm : m = γ
      · subst hm
        simp only [resAt, r', setSlot, ↓reduceDIte, GenMap.singleton_map_in, genMap_alter_car_eq]
        exact Or.inl OFE.Dist.rfl
      · simp only [resAt, r', setSlot, ↓reduceDIte, GenMap.singleton_map_none hm, genMap_alter_car_ne _ hm]
        exact ordN_of_inc ⟨(r.val 6).car m, rfl⟩
    · simp only [resAt, r', setSlot, hj, ↓reduceDIte, GenMap.empty_map_lookup]
      exact ordN_of_inc ⟨(r.val j).car m, rfl⟩

theorem ownExclNat_exclusive {Extra : Nat → Iris.GFunctor} (γ : GName) (v1 v2 : Nat) :
    iprop(ownExclNat (Extra := Extra) γ v1 ∗ ownExclNat γ v2) ⊢ (⌜False⌝ : MtIPropFor Extra) := by
  unfold ownExclNat
  refine (own_resAt_op 6 γ _ _).2.trans ?_
  intro n r hord
  have hv := r.property
  have hv' : ✓{n} resAt (Extra := Extra) 6 γ (Iris.Excl.excl (DiscreteVal.mk v1) • Iris.Excl.excl (DiscreteVal.mk v2)) :=
    ORA.validN_of_ordN hord hv
  exact resAt_validN.mp hv'

/-! ## 3. Exact CMRA Homomorphism `projTidWorld` & `liftTidUPredFor` -/

/-- Project an `MtState` to the single-threaded `Arm64.State` of thread `tid` (falling back to
    an empty `ThreadState` if `tid` is absent, in which case `MtMachineRelProp` guarantees thread
    `tid`'s fragment is `{}`). -/
def mtStateAtTid (tid : Tid) (ms : GhostMtState) : State :=
  ms.toThreadSingle ((ms.threads tid).getD {})

theorem mtStateAtTid_eq_of_some {tid : Tid} {ms : GhostMtState} {ts : ThreadState}
    (hts : ms.threads tid = some ts) :
    mtStateAtTid tid ms = ms.toThreadSingle ts := by
  simp [mtStateAtTid, hts]

theorem mtStateAtTid_ofSingle (s : State) :
    mtStateAtTid mainTid (GhostMtState.ofSingle s) = s := by
  have hts : (GhostMtState.ofSingle s).threads mainTid = some (ThreadState.ofSingle s) := by
    simp [GhostMtState.threads_ofSingle]
  rw [mtStateAtTid_eq_of_some hts]
  cases s with
  | mk regs vregs sp pc pstate mem tpidr fpsr fpcr tbi0 dit exclFails exclMon cpu sve icache status os =>
    cases os; rfl

/-- Exclusive-monitor activity bit for thread `tid` in `ms` (`false` when absent). -/
def mtMonAtTid (tid : Tid) (ms : GhostMtState) : Bool :=
  match ms.threads tid with
  | some ts => ts.exclMon.isSome
  | none => false

theorem mtMonAtTid_ofSingle (s : State) :
    mtMonAtTid mainTid (GhostMtState.ofSingle s) = s.exclMon.isSome := by
  simp [mtMonAtTid, GhostMtState.threads_ofSingle, ThreadState.ofSingle]

/-- Mode-indexed exclusive-monitor activity bit projected to single-threaded `MachineUR`. -/
def mtModeMonAtTid (mode : ExecMode) (tid : Tid) (ms : GhostMtState) : Bool :=
  match mode with
  | .conc => false
  | .total => mtMonAtTid tid ms
  | .totalMon mons =>
    match mons.find? (fun p => p.1 == tid) with
    | some (_, b) => b
    | none => mtMonAtTid tid ms

@[simp] theorem mtModeMonAtTid_conc (tid : Tid) (ms : GhostMtState) :
    mtModeMonAtTid .conc tid ms = false := by
  simp [mtModeMonAtTid]

@[simp] theorem mtModeMonAtTid_total (tid : Tid) (ms : GhostMtState) :
    mtModeMonAtTid .total tid ms = mtMonAtTid tid ms := by
  simp [mtModeMonAtTid]

@[simp] theorem mtModeMonAtTid_totalMon_head (tid : Tid) (b : Bool) (rest : List (Tid × Bool))
    (ms : GhostMtState) :
    mtModeMonAtTid (.totalMon ((tid, b) :: rest)) tid ms = b := by
  simp [mtModeMonAtTid]

theorem mtMachineViewRel_to_single (tid : Tid) {n : Nat} {st : ExecMode × Bool × GhostMtState} {m : MtMachineFrag}
    (h : MtMachineViewRel n ⟨st⟩ m) :
    MachineViewRel n ⟨(mtStateAtTid tid st.2.2, st.2.1,
      mtModeMonAtTid st.1 tid st.2.2)⟩ (projectTid tid m) := by
  rcases st with ⟨mode, allowOom, ms⟩
  rcases h with ⟨hva, hsig, hrel, hconc, htot, hfpcr, hmov, hhw⟩
  change MachineViewRel n ⟨(mtStateAtTid tid ms, allowOom,
    mtModeMonAtTid mode tid ms)⟩ (projectTid tid m)
  have hmon_rel : ExclMonOptRel (mtModeMonAtTid mode tid ms) (projectTid tid m).exclMon := by
    cases mode with
    | conc =>
      exact exclMonUnknownOnly_exclMonOptRel false ((hconc rfl).2.2 tid)
    | total =>
      cases hts : ms.threads tid with
      | some ts =>
        simpa [mtModeMonAtTid, mtMonAtTid, hts, projectTid] using htot trivial tid ts hts
      | none =>
        have htf : m.threads tid = {} := by
          by_cases hne : m.threads tid = {}
          · exact hne
          · exfalso
            obtain ⟨ts, hts', _⟩ := hrel.1 tid hne
            rw [hts] at hts'
            cases hts'
        simp [projectTid, htf, ExclMonOptRel]
    | totalMon mons =>
      have htot' := htot trivial
      simp only [MtModeExclMonRel] at htot'
      have htid := htot' tid
      simp only [mtModeMonAtTid]
      cases hf : mons.find? (fun p => p.1 == tid) with
      | some p =>
        rw [hf] at htid
        exact htid
      | none =>
        rw [hf] at htid
        cases hts : ms.threads tid with
        | some ts =>
          simpa [mtMonAtTid, hts, projectTid] using htid ts hts
        | none =>
          have htf : m.threads tid = {} := by
            by_cases hne : m.threads tid = {}
            · exact hne
            · exfalso
              obtain ⟨ts, hts', _⟩ := hrel.1 tid hne
              rw [hts] at hts'
              cases hts'
          simp [projectTid, htf, ExclMonOptRel]
  have hhw_rel : HwMonRel arm64LinuxCpuView (mtStateAtTid tid ms) (projectTid tid m).hwMon := by
    refine ⟨?_, hhw.2.1, hhw.2.2⟩
    cases mode with
    | conc =>
      exact exclMonAddrUnknownOnly_exclMonAddrRel _ (hhw.1.1 tid)
    | total =>
      cases hts : ms.threads tid with
      | some ts =>
        rw [mtStateAtTid_eq_of_some hts]
        exact hhw.1.1 tid ts hts
      | none =>
        have htf : m.threads tid = {} := by
          by_cases hne : m.threads tid = {}
          · exact hne
          · exfalso
            obtain ⟨ts, hts', _⟩ := hrel.1 tid hne
            rw [hts] at hts'
            cases hts'
        simp [projectTid, htf, ExclMonAddrRel]
    | totalMon _ =>
      cases hts : ms.threads tid with
      | some ts =>
        rw [mtStateAtTid_eq_of_some hts]
        exact hhw.1.1 tid ts hts
      | none =>
        have htf : m.threads tid = {} := by
          by_cases hne : m.threads tid = {}
          · exact hne
          · exfalso
            obtain ⟨ts, hts', _⟩ := hrel.1 tid hne
            rw [hts] at hts'
            cases hts'
        simp [projectTid, htf, ExclMonAddrRel]
  cases hts : ms.threads tid with
  | some ts =>
    rw [mtStateAtTid_eq_of_some hts] at hhw_rel ⊢
    have hsplit := (mtMachineRelPropOom_threadSingle_iff hts m).mp hrel
    exact ⟨hva, mtSigStateInv_toThreadSingle hsig hts,
      ⟨mtFpcrInv_toThreadSingle hfpcr hts, mtMovprfxInv_toThreadSingle hmov hts⟩,
      hsplit.2.1, hmon_rel, hhw_rel⟩
  | none =>
    have htf : m.threads tid = {} := by
      by_cases hne : m.threads tid = {}
      · exact hne
      · exfalso
        obtain ⟨ts, hts', _⟩ := hrel.1 tid hne
        rw [hts] at hts'
        cases hts'
    have hts_def : mtStateAtTid tid ms = ms.toThreadSingle {} := by simp [mtStateAtTid, hts]
    rw [hts_def] at hhw_rel ⊢
    have hsig0 : SigStateInvCore (ms.toThreadSingle {}).os :=
      ⟨by simp [MtState.toThreadSingle], by simp [MtState.toThreadSingle], hsig.1⟩
    have hL' : LinuxMemRelOom arm64VaSlotConfig allowOom ms.shared.mem (ms.toThreadSingle {}).os m.linux :=
      (linuxMemRelOom_eq_of_sharedOnly (os1 := ms.toLinuxOsState) (os2 := (ms.toThreadSingle {}).os)
        rfl rfl rfl rfl rfl rfl hrel.2.1).mp hrel.2.2.1
    have hproj_linux : toLinuxCore (projectTid tid m) = m.linux := by
      have hsh := hrel.2.1
      rcases m with ⟨ths, ⟨dm, cm, os⟩, rxs, zg, cl⟩
      cases os
      have htf' : ths tid = {} := htf
      rcases hsh with ⟨hs1, hs2, hs3⟩
      simp only at hs1 hs2 hs3
      subst hs1; subst hs2; subst hs3
      simp [projectTid, toLinuxCore, ofLinux, ofLinuxCore, htf']
    refine ⟨hva, hsig0, ⟨rfl, rfl⟩, ?_, hmon_rel, hhw_rel⟩
    rw [machineRelPropOomCore_iff_linux, hproj_linux]
    refine ⟨by simp [projectTid, htf, ExclOptRel],
            by simp [projectTid, htf, DfracAgreeOptRel],
            by intro k hk; simp [projectTid, htf] at hk,
            hrel.2.2.2.1,
            hL'⟩

/-- Non-expansive map projecting `DiscreteVal (ExecMode × Bool × MtState)` to
    `DiscreteVal (State × Bool × Bool)` at thread `tid`. -/
def mtStateAtTidDiscrete (tid : Tid) (st : DiscreteVal (ExecMode × Bool × GhostMtState)) :
    DiscreteVal (State × Bool × Bool) :=
  ⟨(mtStateAtTid tid st.val.2.2, st.val.2.1,
    mtModeMonAtTid st.val.1 tid st.val.2.2)⟩

instance instNEMtStateAtTid (tid : Tid) : OFE.NonExpansive (mtStateAtTidDiscrete tid) where
  ne _ _ _ h := congrArg (mtStateAtTidDiscrete tid) h

/-- Project `MtMachineUR` to single-threaded `MachineUR` at thread `tid`. -/
def projTidMachine (tid : Tid) (mv : MtMachineUR) : MachineUR where
  auth := mv.auth.map fun p => (p.1, Iris.Agree.map (mtStateAtTidDiscrete tid) p.2)
  frag := projectTid tid mv.frag

theorem projTidMachine_unit (tid : Tid) : projTidMachine tid UORA.unit = UORA.unit := by
  exact view_ext rfl rfl

theorem projTidMachine_frag (tid : Tid) (f : MtMachineFrag) :
    projTidMachine tid (◯V f) = (◯V (projectTid tid f) : MachineUR) := by
  unfold projTidMachine; rfl

theorem projTidMachine_auth (tid : Tid) (mode : ExecMode) (allowOom : Bool) (ms : GhostMtState) :
    projTidMachine tid (●V (DiscreteVal.mk (mode, allowOom, ms)) : MtMachineUR) =
      (●V (DiscreteVal.mk (mtStateAtTid tid ms, allowOom,
        mtModeMonAtTid mode tid ms)) : MachineUR) :=
  view_ext (by simp [projTidMachine, Iris.Agree.map_toAgree, mtStateAtTidDiscrete]) rfl

private theorem agree_map_op {α β : Type _} [OFE α] [OFE β] (f : α → β) [OFE.NonExpansive f]
    (x y : Iris.Agree α) :
    Iris.Agree.map f (x • y) = Iris.Agree.map f x • Iris.Agree.map f y :=
  x.ind fun _ => y.ind fun _ => congrArg Iris.Agree.mk (Iris.Agree.Raw.map'_op)

theorem projTidMachine_op (tid : Tid) (a b : MtMachineUR) :
    projTidMachine tid (a • b) = projTidMachine tid a • projTidMachine tid b := by
  rcases a with ⟨aa, fa⟩
  rcases b with ⟨ab, fb⟩
  cases aa with
  | none =>
    cases ab with
    | none => rfl
    | some pb => rfl
  | some pa =>
    cases ab with
    | none => rfl
    | some pb =>
      apply congrArg (fun x => Iris.View.mk x (projectTid tid fa • projectTid tid fb))
      change some (pa.1 • pb.1, Iris.Agree.map (mtStateAtTidDiscrete tid) (pa.2 • pb.2)) =
             some (pa.1 • pb.1, Iris.Agree.map (mtStateAtTidDiscrete tid) pa.2 •
                                Iris.Agree.map (mtStateAtTidDiscrete tid) pb.2)
      rw [agree_map_op]

theorem projTidMachine_validN (tid : Tid) {n : Nat} {mv : MtMachineUR}
    (hv : ✓{n} mv) : ✓{n} projTidMachine tid mv := by
  rcases mv with ⟨ma, mf⟩
  cases ma with
  | none =>
    obtain ⟨ms, hrel⟩ := hv
    exact ⟨mtStateAtTidDiscrete tid ms, mtMachineViewRel_to_single tid hrel⟩
  | some p =>
    rcases p with ⟨dq, ag⟩
    rcases hv with ⟨hdq, ms, hag, hrel⟩
    refine ⟨hdq, mtStateAtTidDiscrete tid ms, ?_, mtMachineViewRel_to_single tid hrel⟩
    have hm2 := OFE.NonExpansive.ne (f := Iris.Agree.map (mtStateAtTidDiscrete tid)) hag
    simpa [Iris.Agree.map_toAgree] using hm2

/-- Exact CMRA homomorphism projecting an `IResUR (MtGF Extra)` resource to `WorldUR` at thread `tid`. -/
def projTidWorld {Extra : Nat → Iris.GFunctor} (tid : Tid) (r : IResUR (MtGF Extra)) : WorldUR :=
  (projTidMachine tid (getUCMRASlot 2 MachineGName r),
   getUCMRASlot 3 StopTraceGName r,
   getUCMRASlot 4 GhostGName r)

theorem projTidWorld_eq {Extra : Nat → Iris.GFunctor} (tid : Tid) (r : IResUR (MtGF Extra)) :
    projTidWorld tid r =
      (projTidMachine tid (getUCMRASlot 2 MachineGName r),
       getUCMRASlot 3 StopTraceGName r,
       getUCMRASlot 4 GhostGName r) := by
  unfold projTidWorld; rfl

theorem projTidWorld_op {Extra : Nat → Iris.GFunctor} (tid : Tid) (r1 r2 : IResUR (MtGF Extra)) :
    projTidWorld tid (r1 • r2) = projTidWorld tid r1 • projTidWorld tid r2 := by
  unfold projTidWorld
  rw [getUCMRASlot_op 2, getUCMRASlot_op 3, getUCMRASlot_op 4, projTidMachine_op]
  rfl

theorem projTidWorld_validN {Extra : Nat → Iris.GFunctor} (tid : Tid) {n : Nat} {r : IResUR (MtGF Extra)}
    (hv : ✓{n} r) : ✓{n} projTidWorld tid r :=
  ⟨projTidMachine_validN tid (getUCMRASlot_validN 2 MachineGName hv),
   getUCMRASlot_validN 3 StopTraceGName hv,
   getUCMRASlot_validN 4 GhostGName hv⟩

theorem projTidWorld_ordN {Extra : Nat → Iris.GFunctor} (tid : Tid) {n : Nat} {r1 r2 : IResUR (MtGF Extra)}
    (hord : r1 ≼ₒ{n} r2) : projTidWorld tid r1 ≼ₒ{n} projTidWorld tid r2 := by
  obtain ⟨c2, hc2⟩ := getUCMRASlot_of_ordN_bridge 2 MachineGName hord
  obtain ⟨c3, hc3⟩ := getUCMRASlot_of_ordN_bridge 3 StopTraceGName hord
  obtain ⟨c4, hc4⟩ := getUCMRASlot_of_ordN_bridge 4 GhostGName hord
  refine ordN_of_inc ⟨(projTidMachine tid c2, c3, c4), ?_⟩
  show projTidWorld tid r2 = (projTidMachine tid (getUCMRASlot 2 MachineGName r1) • projTidMachine tid c2,
    getUCMRASlot 3 StopTraceGName r1 • c3, getUCMRASlot 4 GhostGName r1 • c4)
  unfold projTidWorld
  rw [hc2, hc3, hc4, projTidMachine_op]

/-- Lift any single-threaded `Iris.UPred WorldUR` proposition into `MtIPropFor Extra` at thread `tid`. -/
def liftTidUPredFor {Extra : Nat → Iris.GFunctor} (tid : Tid) (P : Iris.UPred WorldUR) : MtIPropFor Extra where
  holds n r := P.holds n ⟨projTidWorld tid r.val, projTidWorld_validN tid r.property⟩
  mono h hord hle := P.mono h (projTidWorld_ordN tid hord) hle

theorem liftTidUPredFor_holds_iff {Extra : Nat → Iris.GFunctor} (tid : Tid) (P : Iris.UPred WorldUR) (n : Nat)
    (r : ValidAt (IResUR (MtGF Extra)) n) :
    (liftTidUPredFor (Extra := Extra) tid P).holds n r ↔
      P.holds n ⟨projTidWorld tid r.val, projTidWorld_validN tid r.property⟩ :=
  Iff.rfl

theorem liftTidUPredFor_mono {Extra : Nat → Iris.GFunctor} (tid : Tid) {P Q : Iris.UPred WorldUR} (h : P ⊢ Q) :
    liftTidUPredFor (Extra := Extra) tid P ⊢ liftTidUPredFor tid Q :=
  fun n r hp => h n ⟨projTidWorld tid r.val, projTidWorld_validN tid r.property⟩ hp

theorem liftTidUPredFor_ownFrag {Extra : Nat → Iris.GFunctor} (tid : Tid) (f : MachineFrag) :
    liftTidUPredFor (Extra := Extra) tid (ownFrag f) = ownMtFrag (atTid tid f) := by
  apply Iris.BI.BiEntails.to_eq
  constructor
  · intro n r hord_w
    obtain ⟨c, hc⟩ := OrdIncN.ordN_incN hord_w
    have hc_eq : projTidWorld tid r.val = machineFragWorld f • c :=
      Iris.OFE.Discrete.discrete_0 (hc.le (Nat.zero_le _))
    have hv2 := getUCMRASlot_validN 2 MachineGName r.property
    have hsh : SharedLinuxOnly (getUCMRASlot 2 MachineGName r.val).frag.linux := by
      cases hmv : getUCMRASlot 2 MachineGName r.val with
      | mk ma mf =>
        rw [hmv] at hv2
        cases ma with
        | none =>
          obtain ⟨ms, _, _, hrel, _, _⟩ := hv2
          exact hrel.2.1
        | some p =>
          obtain ⟨_, ms, _, _, _, hrel, _, _⟩ := hv2
          exact hrel.2.1
    have hfrag : projectTid tid (getUCMRASlot 2 MachineGName r.val).frag = f • c.1.frag :=
      congrArg (fun w : WorldUR => w.1.frag) hc_eq
    refine ⟨⟨(getUCMRASlot 2 MachineGName r.val).auth,
             atTid tid c.1.frag • otherThreadsFrag tid (getUCMRASlot 2 MachineGName r.val).frag⟩, ?_⟩
    apply view_ext
    · change (getUCMRASlot 2 MachineGName r.val).auth = none • (getUCMRASlot 2 MachineGName r.val).auth
      rfl
    · change (getUCMRASlot 2 MachineGName r.val).frag =
        atTid tid f • (atTid tid c.1.frag • otherThreadsFrag tid (getUCMRASlot 2 MachineGName r.val).frag)
      rw [ORA.assoc, ← atTid_op, ← hfrag]
      exact mtMachineFrag_split_tid tid _ hsh
  · intro n r ⟨c, hc⟩
    refine ordN_of_inc ⟨(projTidMachine tid c, getUCMRASlot 3 StopTraceGName r.val,
                         getUCMRASlot 4 GhostGName r.val), ?_⟩
    change projTidWorld tid r.val =
      (ORA.op (◯V f : MachineUR) (projTidMachine tid c),
       ORA.op (UORA.unit : StopTraceUR) (getUCMRASlot 3 StopTraceGName r.val),
       ORA.op (UORA.unit : GhostUR) (getUCMRASlot 4 GhostGName r.val))
    unfold projTidWorld
    rw [hc, projTidMachine_op, UORA.unit_left_id, UORA.unit_left_id]
    have hproj : projTidMachine tid (◯V atTid tid f) = (◯V f : MachineUR) :=
      view_ext rfl (projectTid_atTid tid f)
    rw [hproj]

theorem liftTidUPredFor_ownStopTrace {Extra : Nat → Iris.GFunctor} (tid : Tid) (st : StopTraceUR) :
    liftTidUPredFor (Extra := Extra) tid (UPred.ownM (M := WorldUR) (UORA.unit, st, UORA.unit)) = ownStopTraceRaw st := by
  apply Iris.BI.BiEntails.to_eq
  constructor
  · intro n r hord_w
    obtain ⟨c, hc⟩ := OrdIncN.ordN_incN hord_w
    have hc_eq : projTidWorld tid r.val = (UORA.unit, st, UORA.unit) • c :=
      Iris.OFE.Discrete.discrete_0 (hc.le (Nat.zero_le _))
    exact ⟨c.2.1, congrArg (fun w : WorldUR => w.2.1) hc_eq⟩
  · intro n r ⟨c, hc⟩
    refine ordN_of_inc ⟨(projTidMachine tid (getUCMRASlot 2 MachineGName r.val), c,
                         getUCMRASlot 4 GhostGName r.val), ?_⟩
    change projTidWorld tid r.val =
      (ORA.op (UORA.unit : MachineUR) (projTidMachine tid (getUCMRASlot 2 MachineGName r.val)),
       ORA.op st c,
       ORA.op (UORA.unit : GhostUR) (getUCMRASlot 4 GhostGName r.val))
    unfold projTidWorld
    rw [hc]
    exact Prod.ext (UORA.unit_left_id (α := MachineUR)).symm (Prod.ext rfl (UORA.unit_left_id (α := GhostUR)).symm)

theorem liftTidUPredFor_ownGhost {Extra : Nat → Iris.GFunctor} (tid : Tid) (g : GhostUR) :
    liftTidUPredFor (Extra := Extra) tid (UPred.ownM (M := WorldUR) (UORA.unit, UORA.unit, g)) = ownGhostRaw g := by
  apply Iris.BI.BiEntails.to_eq
  constructor
  · intro n r hord_w
    obtain ⟨c, hc⟩ := OrdIncN.ordN_incN hord_w
    have hc_eq : projTidWorld tid r.val = (UORA.unit, UORA.unit, g) • c :=
      Iris.OFE.Discrete.discrete_0 (hc.le (Nat.zero_le _))
    exact ⟨c.2.2, congrArg (fun w : WorldUR => w.2.2) hc_eq⟩
  · intro n r ⟨c, hc⟩
    refine ordN_of_inc ⟨(projTidMachine tid (getUCMRASlot 2 MachineGName r.val),
                         getUCMRASlot 3 StopTraceGName r.val, c), ?_⟩
    change projTidWorld tid r.val =
      (ORA.op (UORA.unit : MachineUR) (projTidMachine tid (getUCMRASlot 2 MachineGName r.val)),
       ORA.op (UORA.unit : StopTraceUR) (getUCMRASlot 3 StopTraceGName r.val),
       ORA.op g c)
    unfold projTidWorld
    rw [hc]
    exact Prod.ext (UORA.unit_left_id (α := MachineUR)).symm (Prod.ext (UORA.unit_left_id (α := StopTraceUR)).symm rfl)

theorem liftTidUPredFor_sep_of_sep {Extra : Nat → Iris.GFunctor} (tid : Tid) (P Q : Iris.UPred WorldUR) :
    iprop(liftTidUPredFor (Extra := Extra) tid P ∗ liftTidUPredFor tid Q) ⊢ liftTidUPredFor tid iprop(P ∗ Q) := by
  intro n r ⟨r1, r2, hord, hp, hq⟩
  exact ⟨projTidWorld tid r1, projTidWorld tid r2,
         by rw [← projTidWorld_op]; exact projTidWorld_ordN tid hord, hp, hq⟩

theorem ownMtStateAuth_to_liftStateInterp {Extra : Nat → Iris.GFunctor} {tid : Tid} {ms : GhostMtState} {ts : ThreadState}
    (hts : ms.threads tid = some ts) :
    ownMtStateAuth (Extra := Extra) ms ⊢ liftTidUPredFor tid (StateInterp (ms.toThreadSingle ts)) := by
  intro n r ⟨c, hc⟩
  refine ordN_of_inc ⟨(projTidMachine tid c, getUCMRASlot 3 StopTraceGName r.val,
                       getUCMRASlot 4 GhostGName r.val), ?_⟩
  change projTidWorld tid r.val =
    (ORA.op (●V (DiscreteVal.mk (ms.toThreadSingle ts, false, false)) : MachineUR) (projTidMachine tid c),
     ORA.op (UORA.unit : StopTraceUR) (getUCMRASlot 3 StopTraceGName r.val),
     ORA.op (UORA.unit : GhostUR) (getUCMRASlot 4 GhostGName r.val))
  unfold projTidWorld
  rw [hc, projTidMachine_op]
  have hauth : projTidMachine tid (●V (DiscreteVal.mk (ExecMode.conc, false, ms))) =
      (●V (DiscreteVal.mk (ms.toThreadSingle ts, false, false)) : MachineUR) :=
    view_ext (by simp [projTidMachine, Iris.Agree.map_toAgree, mtStateAtTidDiscrete, mtModeMonAtTid, mtStateAtTid_eq_of_some hts]) rfl
  rw [hauth]
  exact Prod.ext rfl (Prod.ext (UORA.unit_left_id (α := StopTraceUR)).symm (UORA.unit_left_id (α := GhostUR)).symm)

/-! ### `coreTpidrWorld` & `WorldNoTpidrOwn` (Preserving `TpidrDiscardOnly` & `ExclMonUnknownOnly` Across Single-Thread Steps) -/

/-- Normalize an `exclMon` fragment by forgetting any concrete monitor bit (`some (.excl ⟨some _⟩) ↦ some (.excl ⟨none⟩)`). -/
@[expose] def forgetExclMonVal :
    Option (Iris.Excl (DiscreteVal (Option Bool))) → Option (Iris.Excl (DiscreteVal (Option Bool)))
  | none => none
  | some (.excl _) => some (.excl ⟨none⟩)
  | some .invalid => some .invalid

theorem forgetExclMonVal_op (a b : Option (Iris.Excl (DiscreteVal (Option Bool)))) :
    forgetExclMonVal (a • b) = forgetExclMonVal a • forgetExclMonVal b := by
  cases a with
  | none => rfl
  | some ea =>
    cases b with
    | none => cases ea <;> rfl
    | some eb =>
      cases ea <;> cases eb <;> rfl

theorem forgetExclMonVal_unknownOnly {x : Option (Iris.Excl (DiscreteVal (Option Bool)))}
    (hv : ✓ x) : ExclMonUnknownOnly (forgetExclMonVal x) := by
  cases x with
  | none => trivial
  | some e => cases e with
    | excl _ => trivial
    | invalid => exact False.elim hv

theorem forgetExclMonVal_op_valid {a b : Option (Iris.Excl (DiscreteVal (Option Bool)))}
    (hv : ✓ (a • b)) : ✓ (forgetExclMonVal a • b) := by
  cases a with
  | none => exact hv
  | some ea =>
    cases b with
    | none => cases ea with | excl _ => trivial | invalid => exact False.elim hv
    | some eb =>
      change ✓ (some Iris.Excl.invalid) at hv
      exact False.elim hv

theorem forgetExclMonVal_eq_self {x : Option (Iris.Excl (DiscreteVal (Option Bool)))}
    (h : ExclMonUnknownOnly x) : forgetExclMonVal x = x := by
  cases x with
  | none => rfl
  | some e => cases e with
    | excl v =>
      rcases v with ⟨o⟩
      cases o with
      | none => rfl
      | some _ => exact False.elim h
    | invalid => exact False.elim h

/-- Normalize an exact `exclMonAddr` fragment by forgetting any concrete `(addr, size)` pair. -/
@[expose] def forgetExclMonAddrVal :
    Option (Iris.Excl (DiscreteVal (Option (BitVec 64 × Nat)))) →
    Option (Iris.Excl (DiscreteVal (Option (BitVec 64 × Nat))))
  | none => none
  | some (.excl _) => some (.excl ⟨none⟩)
  | some .invalid => some .invalid

theorem forgetExclMonAddrVal_op (a b : Option (Iris.Excl (DiscreteVal (Option (BitVec 64 × Nat))))) :
    forgetExclMonAddrVal (a • b) = forgetExclMonAddrVal a • forgetExclMonAddrVal b := by
  cases a with
  | none => rfl
  | some ea =>
    cases b with
    | none => cases ea <;> rfl
    | some eb =>
      cases ea <;> cases eb <;> rfl

theorem forgetExclMonAddrVal_unknownOnly
    {x : Option (Iris.Excl (DiscreteVal (Option (BitVec 64 × Nat))))}
    (hv : ✓ x) : ExclMonAddrUnknownOnly (forgetExclMonAddrVal x) := by
  cases x with
  | none => trivial
  | some e => cases e with
    | excl _ => trivial
    | invalid => exact False.elim hv

theorem forgetExclMonAddrVal_op_valid
    {a b : Option (Iris.Excl (DiscreteVal (Option (BitVec 64 × Nat))))}
    (hv : ✓ (a • b)) : ✓ (forgetExclMonAddrVal a • b) := by
  cases a with
  | none => exact hv
  | some ea =>
    cases b with
    | none => cases ea with | excl _ => trivial | invalid => exact False.elim hv
    | some eb =>
      change ✓ (some Iris.Excl.invalid) at hv
      exact False.elim hv

theorem forgetExclMonAddrVal_eq_self
    {x : Option (Iris.Excl (DiscreteVal (Option (BitVec 64 × Nat))))}
    (h : ExclMonAddrUnknownOnly x) : forgetExclMonAddrVal x = x := by
  cases x with
  | none => rfl
  | some e => cases e with
    | excl v =>
      rcases v with ⟨o⟩
      cases o with
      | none => rfl
      | some _ => exact False.elim h
    | invalid => exact False.elim h

/-- Replace the `tpidr` component of a `MachineFrag` with its persistent core (`none` or `.discard`)
    and forget any concrete `exclMon` bit or `exclMonAddr` pair. -/
@[expose] def coreTpidrFrag (f : MachineFrag) : MachineFrag :=
  { f with
    tpidr := ORA.core f.tpidr
    exclMon := forgetExclMonVal f.exclMon
    hwMon := { f.hwMon with exclMonAddr := forgetExclMonAddrVal f.hwMon.exclMonAddr } }

theorem coreTpidrFrag_tpidrDiscardOnly (f : MachineFrag) :
    TpidrDiscardOnly (coreTpidrFrag f).tpidr :=
  tpidrDiscardOnly_core f.tpidr

theorem coreTpidrFrag_exclMonUnknownOnly {f : MachineFrag} (hv : ✓ f.exclMon) :
    ExclMonUnknownOnly (coreTpidrFrag f).exclMon :=
  forgetExclMonVal_unknownOnly hv

theorem coreTpidrFrag_exclMonAddrUnknownOnly {f : MachineFrag} (hv : ✓ f.hwMon.exclMonAddr) :
    ExclMonAddrUnknownOnly (coreTpidrFrag f).hwMon.exclMonAddr :=
  forgetExclMonAddrVal_unknownOnly hv

theorem machineRelPropOom_coreTpidrFrag {allowOom : Bool} {s : State} {f g : MachineFrag}
    (h : MachineRelPropOom allowOom s (f • g)) :
    MachineRelPropOom allowOom s (coreTpidrFrag f • g) := by
  rw [show MachineRelPropOom allowOom s (f • g) ↔
        MachineRelPropOomCore arm64LinuxCpuView allowOom s (f • g) from Iff.rfl,
      machineRelPropOomCore_iff_linux] at h
  rw [show MachineRelPropOom allowOom s (coreTpidrFrag f • g) ↔
        MachineRelPropOomCore arm64LinuxCpuView allowOom s (coreTpidrFrag f • g) from Iff.rfl,
      machineRelPropOomCore_iff_linux]
  refine ⟨h.1, ?_, h.2.2.1, h.2.2.2⟩
  have htp_eq : f.tpidr • g.tpidr = (ORA.core f.tpidr • g.tpidr) • f.tpidr := by
    have hco : ORA.core f.tpidr • f.tpidr = f.tpidr := ORA.core_op f.tpidr
    calc f.tpidr • g.tpidr = (ORA.core f.tpidr • f.tpidr) • g.tpidr := by rw [hco]
      _ = (ORA.core f.tpidr • g.tpidr) • f.tpidr := by
            rw [← ORA.assoc, ORA.comm (x := f.tpidr) (y := g.tpidr), ORA.assoc]
  have htp_rel : DfracAgreeOptRel (arm64LinuxCpuView.stateTpidr s) (f.tpidr • g.tpidr) := h.2.1
  exact dfracAgreeOptRel_mono_left (o1 := ORA.core f.tpidr • g.tpidr) (o2 := f.tpidr)
    (htp_eq ▸ htp_rel)

theorem coreTpidrFrag_mono {a b : MachineFrag} (h : a ≼ b) :
    coreTpidrFrag a ≼ coreTpidrFrag b := by
  rcases h with ⟨c, hc⟩
  obtain ⟨ct, hct⟩ := ThreadCpuFrag.core_mono_total (x := a.tpidr) (y := b.tpidr)
    ⟨c.tpidr, congrArg MachineFragCore.tpidr hc⟩
  have h1 := congrArg MachineFragCore.regs hc
  have h3 := congrArg MachineFragCore.dataMem hc
  have h4 := congrArg MachineFragCore.codeMem hc
  have h5 := congrArg MachineFragCore.exclBound hc
  have h6 := congrArg MachineFragCore.os hc
  have h7 : forgetExclMonVal b.exclMon = forgetExclMonVal a.exclMon • forgetExclMonVal c.exclMon := by
    rw [congrArg MachineFragCore.exclMon hc, MachineFrag.op_exclMon, forgetExclMonVal_op]
  have h8 := congrArg MachineFragCore.rxStage hc
  have h9_raw : b.hwMon = a.hwMon • c.hwMon := congrArg MachineFragCore.hwMon hc
  have h9 : ({ b.hwMon with exclMonAddr := forgetExclMonAddrVal b.hwMon.exclMonAddr } : HwMonFrag) =
      ({ a.hwMon with exclMonAddr := forgetExclMonAddrVal a.hwMon.exclMonAddr } : HwMonFrag) •
      ({ c.hwMon with exclMonAddr := forgetExclMonAddrVal c.hwMon.exclMonAddr } : HwMonFrag) := by
    apply HwMonFrag.ext
    · change forgetExclMonAddrVal b.hwMon.exclMonAddr =
        forgetExclMonAddrVal a.hwMon.exclMonAddr • forgetExclMonAddrVal c.hwMon.exclMonAddr
      rw [congrArg HwMonFrag.exclMonAddr h9_raw, HwMonFrag.op_exclMonAddr, forgetExclMonAddrVal_op]
    · change b.hwMon.zvaGranule = a.hwMon.zvaGranule • c.hwMon.zvaGranule
      exact congrArg HwMonFrag.zvaGranule h9_raw
    · change b.hwMon.cacheLine = a.hwMon.cacheLine • c.hwMon.cacheLine
      exact congrArg HwMonFrag.cacheLine h9_raw
    · change b.hwMon.cpuBits = a.hwMon.cpuBits • c.hwMon.cpuBits
      exact congrArg HwMonFrag.cpuBits h9_raw
  let c' : MachineFrag :=
    { c with
      tpidr := ct
      exclMon := forgetExclMonVal c.exclMon
      hwMon := { c.hwMon with exclMonAddr := forgetExclMonAddrVal c.hwMon.exclMonAddr } }
  exact ⟨c', MachineFragCore.ext h1 hct h3 h4 h5 h6 h7 h8 h9⟩

theorem coreTpidrFrag_eq_self_of_discardOnly {f : MachineFrag} (h : TpidrDiscardOnly f.tpidr)
    (hmon : ExclMonUnknownOnly f.exclMon := by first | assumption | trivial)
    (haddr : ExclMonAddrUnknownOnly f.hwMon.exclMonAddr := by first | assumption | trivial) :
    coreTpidrFrag f = f := by
  rcases f with ⟨regs, tpidr, dataMem, codeMem, exclBound, os, exclMon, rxStage, ⟨exclMonAddr, zg, cl⟩⟩
  exact MachineFragCore.ext rfl (tpidrDiscardOnly_core_eq h) rfl rfl rfl rfl
    (forgetExclMonVal_eq_self hmon) rfl
    (HwMonFrag.ext (forgetExclMonAddrVal_eq_self haddr) rfl rfl)

/-- Replace the `tpidr` component of a `WorldUR` resource with its persistent core and forget any
    concrete `exclMon` bit or `exclMonAddr` pair. -/
@[expose] def coreTpidrWorld (w : WorldUR) : WorldUR :=
  (⟨w.1.auth, coreTpidrFrag w.1.frag⟩, w.2)

theorem coreTpidrWorld_validN {n : Nat} {w : WorldUR} (hv : ✓{n} w) : ✓{n} coreTpidrWorld w := by
  refine ⟨?_, hv.2⟩
  have hv1 : ✓{n} w.1 := hv.1
  rcases w with ⟨⟨ma, mf⟩, w2⟩
  have hstep : ∀ (a : DiscreteVal (State × Bool × Bool)),
      MachineViewRel n a mf → MachineViewRel n a (coreTpidrFrag mf) := fun a hrel => by
    have hu : mf • ({} : MachineFrag) = mf := ORA.comm.trans UORA.unit_left_id
    have hu' : coreTpidrFrag mf • ({} : MachineFrag) = coreTpidrFrag mf := ORA.comm.trans UORA.unit_left_id
    refine ⟨hrel.1, hrel.2.1, hrel.2.2.1, ?_, ?_, ?_⟩
    · rw [← hu']
      exact machineRelPropOom_coreTpidrFrag (hu.symm ▸ hrel.2.2.2.1)
    · exact exclMonUnknownOnly_exclMonOptRel a.val.2.2
        (forgetExclMonVal_unknownOnly (exclMonOptRel_valid hrel.2.2.2.2.1))
    · exact ⟨exclMonAddrUnknownOnly_exclMonAddrRel _
          (forgetExclMonAddrVal_unknownOnly (exclMonAddrRel_valid hrel.2.2.2.2.2.1)),
        hrel.2.2.2.2.2.2.1, hrel.2.2.2.2.2.2.2⟩
  cases ma with
  | none =>
    obtain ⟨a, hrel⟩ := hv1
    exact ⟨a, hstep a hrel⟩
  | some p =>
    rcases hv1 with ⟨hdq, a, hag, hrel⟩
    exact ⟨hdq, a, hag, hstep a hrel⟩

theorem coreTpidrWorld_op_of_validN {n : Nat} {a b : WorldUR} (hv : ✓{n} (a • b)) :
    coreTpidrWorld (a • b) = coreTpidrWorld a • coreTpidrWorld b := by
  have hvt : ✓{n} (a.1.frag.tpidr • b.1.frag.tpidr) := by
    have hv1 : ✓{n} (a.1 • b.1) := hv.1
    cases hmv : (a.1 • b.1) with
    | mk ma mf =>
      have hmf : mf = a.1.frag • b.1.frag := (congrArg Iris.View.frag hmv).symm
      rw [hmv] at hv1
      cases ma with
      | none =>
        obtain ⟨s, _, _, _, hrel, _, _⟩ := hv1
        rw [hmf] at hrel
        exact (dfracAgreeOptRel_valid hrel.2.1).validN
      | some p =>
        obtain ⟨_, s, _, _, _, _, hrel, _, _⟩ := hv1
        rw [hmf] at hrel
        exact (dfracAgreeOptRel_valid hrel.2.1).validN
  have hcore_tp : ORA.core (a.1.frag.tpidr • b.1.frag.tpidr) =
      ORA.core a.1.frag.tpidr • ORA.core b.1.frag.tpidr := by
    cases ha : a.1.frag.tpidr with
    | none =>
      cases hb : b.1.frag.tpidr with
      | none => rfl
      | some pb => rcases pb with ⟨db, ab⟩; cases db <;> rfl
    | some pa =>
      rcases pa with ⟨da, aa⟩
      cases hb : b.1.frag.tpidr with
      | none => cases da <;> rfl
      | some pb =>
        rcases pb with ⟨db, ab⟩
        rw [ha, hb] at hvt
        have hag : aa = ab := Iris.OFE.Discrete.discrete_0
          ((Iris.Agree.op_invN hvt.2).le (Nat.zero_le _))
        subst hag
        cases da <;> cases db <;> try rfl
        all_goals
          change some (Iris.DFrac.discard, aa • aa) = some (Iris.DFrac.discard, aa)
          rw [Iris.Agree.idemp]
  apply Prod.ext
  · show (coreTpidrWorld (a • b)).1 = (coreTpidrWorld a • coreTpidrWorld b).1
    apply view_ext
    · rfl
    · exact MachineFragCore.ext rfl hcore_tp rfl rfl rfl rfl
        (forgetExclMonVal_op a.1.frag.exclMon b.1.frag.exclMon) rfl
        (HwMonFrag.ext (forgetExclMonAddrVal_op a.1.frag.hwMon.exclMonAddr b.1.frag.hwMon.exclMonAddr) rfl rfl)
  · rfl

/-- Predicate that a `UPred WorldUR` assertion does not require `.own` / `.ownDiscard` ownership
    on `tpidr` or a concrete `exclMon`/`exclMonAddr` (closed under `coreTpidrWorld`). Automatically
    satisfied by every standard machine resource except `ownFrag (fragTpidr (.own q) _)` and
    `ownFrag (fragRegsExcl _)`. -/
class WorldNoTpidrOwn (Q : Iris.UPred WorldUR) : Prop where
  noTpidrOwn : ∀ (n : Nat) (w : ValidAt WorldUR n),
    Q.holds n w → Q.holds n ⟨coreTpidrWorld w.val, coreTpidrWorld_validN w.property⟩

instance worldNoTpidrOwn_emp : WorldNoTpidrOwn (iprop(emp) : Iris.UPred WorldUR) where
  noTpidrOwn n w _ :=
    (Iris.BI.Affine.affine (P := (iprop(⌜True⌝) : Iris.UPred WorldUR))) n
      ⟨coreTpidrWorld w.val, coreTpidrWorld_validN w.property⟩ trivial

instance worldNoTpidrOwn_pure (φ : Prop) : WorldNoTpidrOwn (iprop(⌜φ⌝) : Iris.UPred WorldUR) where
  noTpidrOwn _ _ h := h

theorem worldNoTpidrOwn_ownFrag {f : MachineFrag} (h : TpidrDiscardOnly f.tpidr)
    (hmon : ExclMonUnknownOnly f.exclMon := by first | assumption | trivial)
    (haddr : ExclMonAddrUnknownOnly f.hwMon.exclMonAddr := by first | assumption | trivial) :
    WorldNoTpidrOwn (ownFrag f) where
  noTpidrOwn n w hord := by
    obtain ⟨c, hc⟩ := OrdIncN.ordN_incN hord
    have hc_eq : w.val = machineFragWorld f • c :=
      Iris.OFE.Discrete.discrete_0 (hc.le (Nat.zero_le _))
    have hfrag_inc : f ≼ w.val.1.frag := ⟨c.1.frag, congrArg (fun x : WorldUR => x.1.frag) hc_eq⟩
    have hcore_inc : coreTpidrFrag f ≼ coreTpidrFrag w.val.1.frag := coreTpidrFrag_mono hfrag_inc
    rw [coreTpidrFrag_eq_self_of_discardOnly h hmon haddr] at hcore_inc
    obtain ⟨cf, hcf⟩ := hcore_inc
    refine ordN_of_inc ⟨(⟨w.val.1.auth, cf⟩, w.val.2), ?_⟩
    apply Prod.ext
    · apply view_ext
      · change w.val.1.auth = none • w.val.1.auth; rfl
      · exact hcf
    · exact Prod.ext (UORA.unit_left_id (α := StopTraceUR)).symm
        (UORA.unit_left_id (α := GhostUR)).symm

instance worldNoTpidrOwn_sep (P Q : Iris.UPred WorldUR) [hP : WorldNoTpidrOwn P] [hQ : WorldNoTpidrOwn Q] :
    WorldNoTpidrOwn iprop(P ∗ Q) where
  noTpidrOwn n w h := by
    rcases h with ⟨a, b, hord, ha, hb⟩
    have hv_ab : ✓{n} (a • b) := ORA.validN_of_ordN hord w.property
    have hva : ✓{n} a := ORA.validN_op_left hv_ab
    have hvb : ✓{n} b := ORA.validN_op_right hv_ab
    obtain ⟨c, hc⟩ := OrdIncN.ordN_incN hord
    have hc_eq : w.val = (a • b) • c := Iris.OFE.Discrete.discrete_0 (hc.le (Nat.zero_le _))
    have hord_c : coreTpidrWorld a • coreTpidrWorld b ≼ₒ{n} coreTpidrWorld w.val := by
      rw [← coreTpidrWorld_op_of_validN hv_ab]
      obtain ⟨cf, hcf⟩ := coreTpidrFrag_mono (a := (a • b).1.frag) (b := w.val.1.frag)
        ⟨c.1.frag, congrArg (fun x : WorldUR => x.1.frag) hc_eq⟩
      have hauth_eq := congrArg (fun x : WorldUR => x.1.auth) hc_eq
      have hsnd_eq := congrArg Prod.snd hc_eq
      refine ordN_of_inc ⟨(⟨c.1.auth, cf⟩, c.2), ?_⟩
      apply Prod.ext
      · apply view_ext
        · exact hauth_eq
        · exact hcf
      · exact hsnd_eq
    exact ⟨coreTpidrWorld a, coreTpidrWorld b, hord_c,
      hP.noTpidrOwn n ⟨a, hva⟩ ha, hQ.noTpidrOwn n ⟨b, hvb⟩ hb⟩

instance worldNoTpidrOwn_exists {α : Sort _} (Φ : α → Iris.UPred WorldUR)
    [hΦ : ∀ a, WorldNoTpidrOwn (Φ a)] : WorldNoTpidrOwn iprop(∃ a, Φ a) where
  noTpidrOwn n w h := by
    rcases h with ⟨_, ⟨a, rfl⟩, ha⟩
    exact ⟨Φ a, ⟨a, rfl⟩, (hΦ a).noTpidrOwn n w ha⟩

instance worldNoTpidrOwn_or (P Q : Iris.UPred WorldUR) [hP : WorldNoTpidrOwn P] [hQ : WorldNoTpidrOwn Q] :
    WorldNoTpidrOwn iprop(P ∨ Q) where
  noTpidrOwn n w h := h.elim (fun hp => Or.inl (hP.noTpidrOwn n w hp)) (fun hq => Or.inr (hQ.noTpidrOwn n w hq))

instance worldNoTpidrOwn_and (P Q : Iris.UPred WorldUR) [hP : WorldNoTpidrOwn P] [hQ : WorldNoTpidrOwn Q] :
    WorldNoTpidrOwn iprop(P ∧ Q) where
  noTpidrOwn n w h := ⟨hP.noTpidrOwn n w h.1, hQ.noTpidrOwn n w h.2⟩

theorem worldNoTpidrOwn_ownStopTrace (st : StopTraceUR) :
    WorldNoTpidrOwn (UPred.ownM (M := WorldUR) (UORA.unit, st, UORA.unit)) where
  noTpidrOwn n w hord := by
    obtain ⟨c, hc⟩ := OrdIncN.ordN_incN hord
    have hc_eq : w.val = (UORA.unit, st, UORA.unit) • c :=
      Iris.OFE.Discrete.discrete_0 (hc.le (Nat.zero_le _))
    have hst_eq := congrArg (fun x : WorldUR => x.2.1) hc_eq
    refine ordN_of_inc ⟨(⟨w.val.1.auth, coreTpidrFrag w.val.1.frag⟩, c.2.1, w.val.2.2), ?_⟩
    apply Prod.ext
    · exact (UORA.unit_left_id (α := MachineUR)).symm
    · exact Prod.ext hst_eq (UORA.unit_left_id (α := GhostUR)).symm

theorem worldNoTpidrOwn_ownGhost (g : GhostUR) :
    WorldNoTpidrOwn (UPred.ownM (M := WorldUR) (UORA.unit, UORA.unit, g)) where
  noTpidrOwn n w hord := by
    obtain ⟨c, hc⟩ := OrdIncN.ordN_incN hord
    have hc_eq : w.val = (UORA.unit, UORA.unit, g) • c :=
      Iris.OFE.Discrete.discrete_0 (hc.le (Nat.zero_le _))
    have hg_eq := congrArg (fun x : WorldUR => x.2.2) hc_eq
    refine ordN_of_inc ⟨(⟨w.val.1.auth, coreTpidrFrag w.val.1.frag⟩, w.val.2.1, c.2.2), ?_⟩
    apply Prod.ext
    · exact (UORA.unit_left_id (α := MachineUR)).symm
    · exact Prod.ext (UORA.unit_left_id (α := StopTraceUR)).symm hg_eq

/-- Master single-thread-to-multi-thread frame-preserving step update:
    any single-threaded `UPred WorldUR` step update from `StateInterp (ms.toThreadSingle ts) ∗ P`
    to `|==> StateInterp s' ∗ Q` (e.g. from `RawStepAt4`, `Model.lean`, or `ModelEffects.lean`)
    lifts directly to a multi-threaded frame-preserving update in `MtIProp` updating `ms` via
    `ms.applyThreadSingle tid ts s' newMon invOthers` while framing all sibling threads `t ≠ tid`
    and all Iris invariants / masks / mode / extra ghost slots! -/
theorem mtState_bupd_of_world_bupdFor {Extra : Nat → Iris.GFunctor} {tid : Tid} {ms : GhostMtState} {ts : ThreadState}
    {s' : State} {newMon : Option ExclMonitor} {invOthers : Bool}
    {P Q : Iris.UPred WorldUR}
    (hts : ms.threads tid = some ts)
    (hdit : s'.dit = ts.dit)
    (hmon : newMon = none ∨ newMon = ts.exclMon)
    (hQ_tp : WorldNoTpidrOwn Q)
    (hupd : iprop(StateInterp (ms.toThreadSingle ts) ∗ P) ⊢ |==> iprop(StateInterp s' ∗ Q)) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ liftTidUPredFor tid P) ⊢
      |==> iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s' newMon invOthers) ∗
                 liftTidUPredFor tid Q) := by
  let ms' := ms.applyThreadSingle tid ts s' newMon invOthers
  let ts' : ThreadState := {
    regs := s'.regs, vregs := s'.vregs, sp := s'.sp, pc := s'.pc, pstate := s'.pstate,
    tpidrEl0 := s'.tpidrEl0, fpsr := s'.fpsr, fpcr := s'.fpcr, tbi0 := s'.tbi0, dit := s'.dit, exclFails := s'.exclFails,
    sve := s'.sve, exclMon := newMon, status := s'.status,
    sigAltStack := s'.os.sigAltStack, sigMask := s'.os.sigMask, sigPending := s'.os.sigPending,
    clearChildTid := ts.clearChildTid, futexWait := none,
    sigTrampolineDepth := ts.sigTrampolineDepth
  }
  have hts' : ms'.threads tid = some ts' :=
    GhostMtState.threads_applyThreadSingle_self ms tid ts s' newMon invOthers
  intro n r hr k rf hkn hvr
  have hr_world : (iprop(StateInterp (ms.toThreadSingle ts) ∗ P) : Iris.UPred WorldUR).holds n
      ⟨projTidWorld tid r.val, projTidWorld_validN tid r.property⟩ := by
    have h1 : iprop(ownMtStateAuth (Extra := Extra) ms ∗ liftTidUPredFor tid P) ⊢
        liftTidUPredFor tid iprop(StateInterp (ms.toThreadSingle ts) ∗ P) :=
      (Iris.BI.sep_mono_left (ownMtStateAuth_to_liftStateInterp hts)).trans
        (liftTidUPredFor_sep_of_sep tid (StateInterp (ms.toThreadSingle ts)) P)
    exact h1 n r hr
  have hvr_world : ✓{k} (projTidWorld tid r.val • projTidWorld tid rf) := by
    rw [← projTidWorld_op]
    exact projTidWorld_validN tid hvr
  -- Extract `ms`'s full validity before invoking `hupd` so we can install a `blockerFrag` on
  -- `exclMonAddr` whenever a framed `concExclMonAddr` is present at `tid`.
  have hmv_r_rf := getUCMRASlot_validN 2 MachineGName hvr
  -- From `hr`, `r` owns `ownMtStateAuth ms`, so `ms` is valid and `(rf 2).auth = none`.
  obtain ⟨r_a, r_p, hord_rp, ⟨c_auth, hc_auth⟩, _⟩ := hr
  obtain ⟨cf_rp, hcf_rp⟩ := getUCMRASlot_of_ordN_bridge 2 MachineGName hord_rp
  let rest : MtMachineUR := ORA.op (ORA.op c_auth (getUCMRASlot 2 MachineGName r_p)) cf_rp
  have hr_slot2 : getUCMRASlot 2 MachineGName r.val = (●V (DiscreteVal.mk (ExecMode.conc, false, ms)) : MtMachineUR) • rest := by
    change getUCMRASlot 2 MachineGName r.val =
      ORA.op (●V (DiscreteVal.mk (ExecMode.conc, false, ms))) (ORA.op (ORA.op c_auth (getUCMRASlot 2 MachineGName r_p)) cf_rp)
    rw [hcf_rp, getUCMRASlot_op, hc_auth]
    rw [← ORA.assoc (x := (●V (DiscreteVal.mk (ExecMode.conc, false, ms)) : MtMachineUR)),
        ← ORA.assoc (x := (●V (DiscreteVal.mk (ExecMode.conc, false, ms)) : MtMachineUR))]
  -- Extract `ms`'s full validity (`UserVaMapped`, `MtSigStateInv`, `MtMachineRelProp`, `MtTpidrDiscardOnly`) from `hmv_r_rf`.
  have hmv_both : ✓{k} ((●V (DiscreteVal.mk (ExecMode.conc, false, ms)) : MtMachineUR) •
      (rest • getUCMRASlot 2 MachineGName rf)) := by
    rw [getUCMRASlot_op 2, hr_slot2, ← ORA.assoc] at hmv_r_rf
    exact hmv_r_rf
  have hrest_rf_none : (rest • getUCMRASlot 2 MachineGName rf).auth = none :=
    view_auth_one_op_auth_none hmv_both
  have hca_none : rest.auth = none := option_op_eq_none_left hrest_rf_none
  have hms_auth_rf_none : (getUCMRASlot 2 MachineGName rf).auth = none := by
    rw [ORA.comm] at hrest_rf_none
    exact option_op_eq_none_left hrest_rf_none
  have hms_rel_all : UserVaMapped ms.shared.mem ∧ MtSigStateInv ms ∧
      MtMachineRelProp ms ((getUCMRASlot 2 MachineGName r.val).frag • (getUCMRASlot 2 MachineGName rf).frag) ∧
      MtTpidrDiscardOnly ((getUCMRASlot 2 MachineGName r.val).frag • (getUCMRASlot 2 MachineGName rf).frag) ∧
      MtDitRel ms ((getUCMRASlot 2 MachineGName r.val).frag • (getUCMRASlot 2 MachineGName rf).frag) ∧
      MtExclMonUnknownOnly ((getUCMRASlot 2 MachineGName r.val).frag • (getUCMRASlot 2 MachineGName rf).frag) ∧
      MtFpcrInv ms ∧
      MtMovprfxInv ms ∧
      MtHwMonRel .conc ms ((getUCMRASlot 2 MachineGName r.val).frag • (getUCMRASlot 2 MachineGName rf).frag) := by
    have hfrag_eq : (getUCMRASlot 2 MachineGName r.val).frag • (getUCMRASlot 2 MachineGName rf).frag =
        rest.frag • (getUCMRASlot 2 MachineGName rf).frag := by
      rw [hr_slot2]
      exact congrArg (fun x : MtMachineFrag => x • (getUCMRASlot 2 MachineGName rf).frag)
        (UORA.unit_left_id (α := MtMachineFrag))
    have hboth' : ✓{k} ((●V (DiscreteVal.mk (ExecMode.conc, false, ms)) : MtMachineUR) •
        (◯V ((getUCMRASlot 2 MachineGName r.val).frag • (getUCMRASlot 2 MachineGName rf).frag) : MtMachineUR)) := by
      rw [hfrag_eq]
      have heq_rhs : rest • getUCMRASlot 2 MachineGName rf =
          (◯V (rest.frag • (getUCMRASlot 2 MachineGName rf).frag) : MtMachineUR) := by
        apply view_ext
        · change rest.auth • (getUCMRASlot 2 MachineGName rf).auth = none
          rw [hca_none, hms_auth_rf_none]; rfl
        · rfl
      rw [← heq_rhs]
      exact hmv_both
    have hv_all := (Iris.View.auth_one_op_frag_validN_iff (n := k)).mp hboth'
    exact ⟨hv_all.1, hv_all.2.1, hv_all.2.2.1, (hv_all.2.2.2.1 rfl).1,
      (hv_all.2.2.2.1 rfl).2.1, (hv_all.2.2.2.1 rfl).2.2,
      hv_all.2.2.2.2.2.1, hv_all.2.2.2.2.2.2.1, hv_all.2.2.2.2.2.2.2⟩
  let others_r : MtMachineFrag := otherThreadsFrag tid (getUCMRASlot 2 MachineGName r.val).frag
  have hconc_tid_eq : ((others_r • (getUCMRASlot 2 MachineGName rf).frag).threads tid).concExclMonAddr =
      (((getUCMRASlot 2 MachineGName r.val).frag • (getUCMRASlot 2 MachineGName rf).frag).threads tid).concExclMonAddr := by
    simp only [MtMachineFrag.op_threads, others_r, otherThreadsFrag, BEq.rfl, ↓reduceIte,
      ThreadCpuFrag.op_concExclMonAddr]
  let blockerFrag : MachineFrag :=
    if (((getUCMRASlot 2 MachineGName r.val).frag • (getUCMRASlot 2 MachineGName rf).frag).threads tid).concExclMonAddr.isSome
    then { ({} : MachineFrag) with hwMon := { exclMonAddr := some (.excl ⟨none⟩) } }
    else {}
  let rf_world : WorldUR :=
    projTidWorld tid rf • (((◯V blockerFrag : MachineUR), (UORA.unit : StopTraceUR), (UORA.unit : GhostUR)) : WorldUR)
  have hvr_world_blk : ✓{k} (projTidWorld tid r.val • rf_world) := by
    cases hcs : (((getUCMRASlot 2 MachineGName r.val).frag • (getUCMRASlot 2 MachineGName rf).frag).threads tid).concExclMonAddr.isSome with
    | false =>
      have hblk_u : blockerFrag = ({} : MachineFrag) := by dsimp only [blockerFrag]; rw [hcs]; rfl
      have hrf_eq : rf_world = projTidWorld tid rf := by
        dsimp only [rf_world]; rw [hblk_u]
        exact ORA.comm.trans UORA.unit_left_id
      rw [hrf_eq]; exact hvr_world
    | true =>
      have hexcl_none : (((getUCMRASlot 2 MachineGName r.val).frag • (getUCMRASlot 2 MachineGName rf).frag).threads tid).exclMonAddr = none :=
        mtExclMonAddrConcDisjoint_excl_none_of_conc_some hms_rel_all.2.2.2.2.2.2.2.2.1.2.2.2 hcs
      have hblk_def : blockerFrag = { ({} : MachineFrag) with hwMon := { exclMonAddr := some (.excl ⟨none⟩) } } := by
        dsimp only [blockerFrag]; rw [hcs]; rfl
      refine ⟨?_, ?_, ?_⟩
      · have hv1 : ✓{k} ((projTidWorld tid r.val).1 • (projTidWorld tid rf).1) := hvr_world.1
        have hauth1 : ((projTidWorld tid r.val).1 • (projTidWorld tid rf).1).auth =
            some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk (ms.toThreadSingle ts, false, false))) := by
          change (projTidMachine tid (getUCMRASlot 2 MachineGName r.val)).auth •
            (projTidMachine tid (getUCMRASlot 2 MachineGName rf)).auth = _
          rw [hr_slot2, projTidMachine_op]
          have h1 : (projTidMachine tid (●V (DiscreteVal.mk (ExecMode.conc, false, ms)) : MtMachineUR)).auth =
              some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk (ms.toThreadSingle ts, false, false))) := by
            simp [projTidMachine, Iris.Agree.map_toAgree, mtStateAtTidDiscrete, mtModeMonAtTid,
              mtStateAtTid_eq_of_some hts]
          have h2 : (projTidMachine tid rest).auth = none := by simp [projTidMachine, hca_none]
          have h3 : (projTidMachine tid (getUCMRASlot 2 MachineGName rf)).auth = none := by
            simp [projTidMachine, hms_auth_rf_none]
          change ((projTidMachine tid (●V (DiscreteVal.mk (ExecMode.conc, false, ms)) : MtMachineUR)).auth •
            (projTidMachine tid rest).auth) • (projTidMachine tid (getUCMRASlot 2 MachineGName rf)).auth = _
          rw [h1, h2, h3]; rfl
        have hcomb_old : (projTidWorld tid r.val).1 • (projTidWorld tid rf).1 =
            (●V (DiscreteVal.mk (ms.toThreadSingle ts, false, false)) : MachineUR) •
            (◯V ((projTidWorld tid r.val).1.frag • (projTidWorld tid rf).1.frag) : MachineUR) := by
          apply view_ext
          · exact hauth1
          · exact (UORA.unit_left_id (α := MachineFrag)).symm
        rw [hcomb_old] at hv1
        have hview := (Iris.View.auth_one_op_frag_validN_iff (n := k)).mp hv1
        have hcomb_new : (projTidWorld tid r.val).1 • ((projTidWorld tid rf).1 • (◯V blockerFrag : MachineUR)) =
            (●V (DiscreteVal.mk (ms.toThreadSingle ts, false, false)) : MachineUR) •
            (◯V (((projTidWorld tid r.val).1.frag • (projTidWorld tid rf).1.frag) • blockerFrag) : MachineUR) := by
          apply view_ext
          · change (projTidWorld tid r.val).1.auth • ((projTidWorld tid rf).1.auth • (◯V blockerFrag : MachineUR).auth) = _
            have hnr : (projTidWorld tid rf).1.auth • (◯V blockerFrag : MachineUR).auth = (projTidWorld tid rf).1.auth :=
              ORA.comm.trans UORA.unit_left_id
            rw [hnr]; exact hauth1
          · change (projTidWorld tid r.val).1.frag • ((projTidWorld tid rf).1.frag • blockerFrag) =
              (UORA.unit : MachineFrag) • (((projTidWorld tid r.val).1.frag • (projTidWorld tid rf).1.frag) • blockerFrag)
            rw [UORA.unit_left_id, ORA.assoc]
        change ✓{k} ((projTidWorld tid r.val).1 • ((projTidWorld tid rf).1 • (◯V blockerFrag : MachineUR)))
        rw [hcomb_new]
        refine (Iris.View.auth_one_op_frag_validN_iff (n := k)).mpr
          ⟨hview.1, hview.2.1, hview.2.2.1, ?_, ?_, ?_⟩
        · have hmr_eq : ((projTidWorld tid r.val).1.frag • (projTidWorld tid rf).1.frag) • blockerFrag =
              { ((projTidWorld tid r.val).1.frag • (projTidWorld tid rf).1.frag) with
                hwMon := ((projTidWorld tid r.val).1.frag • (projTidWorld tid rf).1.frag).hwMon • blockerFrag.hwMon } := by
            rw [hblk_def]
            refine MachineFragCore.ext
              (ORA.comm.trans UORA.unit_left_id) (ORA.comm.trans UORA.unit_left_id)
              (ORA.comm.trans UORA.unit_left_id) (ORA.comm.trans UORA.unit_left_id)
              (ORA.comm.trans UORA.unit_left_id) (ORA.comm.trans UORA.unit_left_id)
              (ORA.comm.trans UORA.unit_left_id) (ORA.comm.trans UORA.unit_left_id) rfl
          rw [hmr_eq]
          exact hview.2.2.2.1
        · have heq_m : (((projTidWorld tid r.val).1.frag • (projTidWorld tid rf).1.frag) • blockerFrag).exclMon =
              ((projTidWorld tid r.val).1.frag • (projTidWorld tid rf).1.frag).exclMon := by
            rw [hblk_def]; exact ORA.comm.trans UORA.unit_left_id
          rw [heq_m]; exact hview.2.2.2.2.1
        · refine ⟨?_, ?_, ?_, ?_⟩
          · have hprev_none : ((projTidWorld tid r.val).1.frag • (projTidWorld tid rf).1.frag).hwMon.exclMonAddr = none := by
              simpa only [projTidWorld, projTidMachine, projectTid, MtMachineFrag.op_threads,
                ThreadCpuFrag.op_exclMonAddr, MachineFrag.op_hwMon, HwMonFrag.op_exclMonAddr] using hexcl_none
            change ExclMonAddrRel _ (((projTidWorld tid r.val).1.frag • (projTidWorld tid rf).1.frag).hwMon.exclMonAddr • blockerFrag.hwMon.exclMonAddr)
            rw [hprev_none, hblk_def]; trivial
          · intro ag hag
            have hag' : ((projTidWorld tid r.val).1.frag • (projTidWorld tid rf).1.frag).hwMon.zvaGranule = some ag := by
              rw [hblk_def] at hag
              change ((projTidWorld tid r.val).1.frag • (projTidWorld tid rf).1.frag).hwMon.zvaGranule •
                (UORA.unit : Option (Iris.Agree (DiscreteVal AsmCore.CacheLineSize))) = some ag at hag
              rwa [ORA.comm, UORA.unit_left_id] at hag
            exact hview.2.2.2.2.2.2.1 ag hag'
          · intro ag hag
            have hag' : ((projTidWorld tid r.val).1.frag • (projTidWorld tid rf).1.frag).hwMon.cacheLine = some ag := by
              rw [hblk_def] at hag
              change ((projTidWorld tid r.val).1.frag • (projTidWorld tid rf).1.frag).hwMon.cacheLine •
                (UORA.unit : Option (Iris.Agree (DiscreteVal AsmCore.CacheLineSize))) = some ag at hag
              rwa [ORA.comm, UORA.unit_left_id] at hag
            exact hview.2.2.2.2.2.2.2.1 ag hag'
          · intro ag hag
            have hag' : ((projTidWorld tid r.val).1.frag • (projTidWorld tid rf).1.frag).hwMon.cpuBits = some ag := by
              rw [hblk_def] at hag
              change ((projTidWorld tid r.val).1.frag • (projTidWorld tid rf).1.frag).hwMon.cpuBits •
                (UORA.unit : Option (Iris.Agree (DiscreteVal (BitVec 64)))) = some ag at hag
              rwa [ORA.comm, UORA.unit_left_id] at hag
            exact hview.2.2.2.2.2.2.2.2 ag hag'
      · change ✓{k} ((projTidWorld tid r.val).2.1 • ((projTidWorld tid rf).2.1 • UORA.unit))
        rw [ORA.comm (x := (projTidWorld tid rf).2.1), UORA.unit_left_id]
        exact hvr_world.2.1
      · change ✓{k} ((projTidWorld tid r.val).2.2 • ((projTidWorld tid rf).2.2 • UORA.unit))
        rw [ORA.comm (x := (projTidWorld tid rf).2.2), UORA.unit_left_id]
        exact hvr_world.2.2
  obtain ⟨w', hvw'_blk, hpost_w'⟩ := hupd n ⟨projTidWorld tid r.val, projTidWorld_validN tid r.property⟩
    hr_world k rf_world hkn hvr_world_blk
  have hvw' : ✓{k} (w' • projTidWorld tid rf) := by
    have h1 : ✓{k} ((w' • projTidWorld tid rf) •
        (((◯V blockerFrag : MachineUR), (UORA.unit : StopTraceUR), (UORA.unit : GhostUR)) : WorldUR)) := by
      rw [← ORA.assoc]; exact hvw'_blk
    exact ORA.validN_op_left h1
  have hw'_exclAddr_none :
      (((getUCMRASlot 2 MachineGName r.val).frag • (getUCMRASlot 2 MachineGName rf).frag).threads tid).concExclMonAddr.isSome →
      w'.1.frag.hwMon.exclMonAddr = none := by
    intro hcs
    have hblk_def : blockerFrag = { ({} : MachineFrag) with hwMon := { exclMonAddr := some (.excl ⟨none⟩) } } := by
      dsimp only [blockerFrag]; rw [hcs]; rfl
    have hv1 : ✓{k} (w'.1 • ((projTidWorld tid rf).1 • (◯V blockerFrag : MachineUR))) := hvw'_blk.1
    have hhw_v : ✓ ((w'.1.frag • (projTidWorld tid rf).1.frag) • blockerFrag).hwMon := by
      cases hmv : (w'.1 • ((projTidWorld tid rf).1 • (◯V blockerFrag : MachineUR))) with
      | mk ma mf =>
        have hmf : mf = (w'.1.frag • (projTidWorld tid rf).1.frag) • blockerFrag := by
          have h0 : mf = w'.1.frag • ((projTidWorld tid rf).1.frag • blockerFrag) :=
            (congrArg Iris.View.frag hmv).symm
          exact h0.trans ORA.assoc
        rw [hmv] at hv1
        cases ma with
        | none =>
          obtain ⟨a, hrel⟩ := hv1
          rw [hmf] at hrel
          exact hwMonRel_valid arm64LinuxCpuView hrel.2.2.2.2.2
        | some p =>
          obtain ⟨_, a, _, hrel⟩ := hv1
          rw [hmf] at hrel
          exact hwMonRel_valid arm64LinuxCpuView hrel.2.2.2.2.2
    have hva : ✓ (w'.1.frag.hwMon.exclMonAddr • blockerFrag.hwMon.exclMonAddr) :=
      ORA.valid_op_left (by
        have h1 : ✓ ((w'.1.frag.hwMon.exclMonAddr • (projTidWorld tid rf).1.frag.hwMon.exclMonAddr) • blockerFrag.hwMon.exclMonAddr) :=
          hhw_v.1
        have heq : (w'.1.frag.hwMon.exclMonAddr • blockerFrag.hwMon.exclMonAddr) • (projTidWorld tid rf).1.frag.hwMon.exclMonAddr =
            (w'.1.frag.hwMon.exclMonAddr • (projTidWorld tid rf).1.frag.hwMon.exclMonAddr) • blockerFrag.hwMon.exclMonAddr := by
          rw [← ORA.assoc, ORA.comm (x := blockerFrag.hwMon.exclMonAddr), ORA.assoc]
        rw [heq]; exact h1)
    rw [hblk_def] at hva
    cases hw : w'.1.frag.hwMon.exclMonAddr with
    | none => rfl
    | some _ => rw [hw] at hva; exact False.elim hva
  -- Extract `s'`'s validity and `MachineRelProp s' (w'.1.frag • projectTid tid rf.frag)` from `hpost_w'` & `hvw'`.
  obtain ⟨wa, wq, hord_wq, hwa_auth, hq_holds⟩ := hpost_w'
  obtain ⟨cw_auth, hcw_auth_dist⟩ := OrdIncN.ordN_incN hwa_auth
  have hcw_auth : wa = ((●V (DiscreteVal.mk (s', false, false)), UORA.unit, UORA.unit) : WorldUR) • cw_auth :=
    Iris.OFE.Discrete.discrete_0 (hcw_auth_dist.le (Nat.zero_le _))
  obtain ⟨c_wq, hc_wq⟩ := OrdIncN.ordN_incN hord_wq
  have hw'_eq : w' = (wa • wq) • c_wq := Iris.OFE.Discrete.discrete_0 (hc_wq.le (Nat.zero_le _))
  have hw'_auth : w'.1.auth = some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk (s', false, false))) := by
    have h1 : w'.1 = (●V (DiscreteVal.mk (s', false, false)) : MachineUR) • (cw_auth.1 • (wq.1 • c_wq.1)) := by
      rw [hw'_eq, hcw_auth]
      change (((●V (DiscreteVal.mk (s', false, false)) : MachineUR) • cw_auth.1) • wq.1) • c_wq.1 = _
      rw [← ORA.assoc, ← ORA.assoc]
    have hvw1 : ✓{k} (w'.1 • (projTidWorld tid rf).1) := hvw'.1
    rw [h1, ← ORA.assoc] at hvw1
    have hrest_none : ((cw_auth.1 • (wq.1 • c_wq.1)) • (projTidWorld tid rf).1).auth = none :=
      view_auth_one_op_auth_none hvw1
    have hrest_none' : (cw_auth.1 • (wq.1 • c_wq.1)).auth = none :=
      option_op_eq_none_left hrest_none
    rw [h1]
    change some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk (s', false, false))) • (cw_auth.1 • (wq.1 • c_wq.1)).auth = _
    rw [hrest_none']; rfl
  have hs'_rel : UserVaMapped s'.mem ∧ SigStateInvCore s'.os ∧
      (s'.fpcr = 0#32 ∧ s'.sve.pendingMovprfx = none) ∧
      MachineRelProp s' (w'.1.frag • projectTid tid (getUCMRASlot 2 MachineGName rf).frag) ∧
      ExclMonOptRel false (w'.1.frag • projectTid tid (getUCMRASlot 2 MachineGName rf).frag).exclMon ∧
      HwMonRel arm64LinuxCpuView s' (w'.1.frag • projectTid tid (getUCMRASlot 2 MachineGName rf).frag).hwMon := by
    have hvw1 : ✓{k} (w'.1 • (projTidWorld tid rf).1) := hvw'.1
    have hrf1_none : (projTidWorld tid rf).1.auth = none := by
      simp [projTidWorld, projTidMachine, hms_auth_rf_none]
    have hcomb : w'.1 • (projTidWorld tid rf).1 =
        (●V (DiscreteVal.mk (s', false, false)) : MachineUR) • (◯V (w'.1.frag • (projTidWorld tid rf).1.frag) : MachineUR) := by
      apply view_ext
      · change w'.1.auth • (projTidWorld tid rf).1.auth = some _
        rw [hw'_auth, hrf1_none]; rfl
      · exact (UORA.unit_left_id (α := MachineFrag)).symm
    rw [hcomb] at hvw1
    exact (Iris.View.auth_one_op_frag_validN_iff (n := k)).mp hvw1
  -- Strip any `.own` on `tpidr` from `w'.1.frag` via `coreTpidrFrag` (preserving `Q` via `hQ_tp`)!
  let w'_frag_c : MachineFrag := coreTpidrFrag w'.1.frag
  let wq_c : WorldUR := coreTpidrWorld wq
  -- Build the updated `IResUR (MtGF Extra)`, keeping all sibling threads and non-{2,3,4} slots untouched!
  let newSlot2 : MtMachineUR := ⟨some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk (ExecMode.conc, false, ms'))),
                                  atTid tid w'_frag_c • others_r⟩
  let r' : IResUR (MtGF Extra) :=
    setSlot 4 GhostGName w'.2.2 (setSlot 3 StopTraceGName w'.2.1 (setSlot 2 MachineGName newSlot2 r.val))
  have hr'_slot2 : getUCMRASlot 2 MachineGName r' = newSlot2 := by
    unfold getUCMRASlot r' setSlot
    simp only [show (2 : GType) ≠ 4 by decide, show (2 : GType) ≠ 3 by decide, ↓reduceDIte, genMap_alter_car_eq]
  have hr'_slot3 : getUCMRASlot 3 StopTraceGName r' = w'.2.1 := by
    unfold getUCMRASlot r' setSlot
    simp only [show (3 : GType) ≠ 4 by decide, ↓reduceDIte, genMap_alter_car_eq]
  have hr'_slot4 : getUCMRASlot 4 GhostGName r' = w'.2.2 := by
    unfold getUCMRASlot r' setSlot
    simp only [↓reduceDIte, genMap_alter_car_eq]
  have hsig_ms' : MtSigStateInv ms' := by
    refine ⟨hs'_rel.2.1.2.2, fun t ts_t hts_t => ?_⟩
    by_cases ht : t = tid
    · subst ht
      rw [hts'] at hts_t; cases hts_t
      exact ⟨hs'_rel.2.1.1, hs'_rel.2.1.2.1⟩
    · have hts_prev : ∃ ts_old, ms.threads t = some ts_old ∧
          ts_t.sigPending = ts_old.sigPending ∧ ts_t.sigMask = ts_old.sigMask := by
        rw [GhostMtState.threads_applyThreadSingle_ne ms tid ts s' newMon invOthers ht] at hts_t
        cases invOthers with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hts_t
          exact ⟨ts_t, hts_t, rfl, rfl⟩
        | true =>
          simp only [↓reduceIte, Option.map_eq_some_iff] at hts_t
          rcases hts_t with ⟨ts_old, hprev, rfl⟩
          exact ⟨ts_old, hprev, rfl, rfl⟩
      obtain ⟨ts_old, hts_old, hp_eq, hm_eq⟩ := hts_prev
      rw [hp_eq, hm_eq]
      exact hms_rel_all.2.1.2 t ts_old hts_old
  have hprev_mframe : MtMachineRelProp ms (others_r • (getUCMRASlot 2 MachineGName rf).frag) := by
    have hsplit_r := mtMachineFrag_split_tid tid (getUCMRASlot 2 MachineGName r.val).frag
      (mtMachineRelProp_mono_left hms_rel_all.2.2.1).2.1
    have h1 := hms_rel_all.2.2.1
    rw [hsplit_r] at h1
    have hreassoc : (atTid tid (projectTid tid (getUCMRASlot 2 MachineGName r.val).frag) • others_r) •
        (getUCMRASlot 2 MachineGName rf).frag =
        (others_r • (getUCMRASlot 2 MachineGName rf).frag) •
        atTid tid (projectTid tid (getUCMRASlot 2 MachineGName r.val).frag) := by
      rw [ORA.comm (x := atTid tid _), ← ORA.assoc, ORA.comm (x := atTid tid _), ORA.assoc]
    rw [hreassoc] at h1
    exact mtMachineRelProp_mono_left h1
  have hproj_others : projectTid tid others_r = {} := by
    simp [projectTid, others_r, otherThreadsFrag]
    rfl
  have hs'_rel_c : MachineRelProp s' (w'_frag_c • projectTid tid (getUCMRASlot 2 MachineGName rf).frag) :=
    machineRelPropOom_coreTpidrFrag hs'_rel.2.2.2.1
  have hnext_mon_valid : ✓ (w'_frag_c • projectTid tid (others_r • (getUCMRASlot 2 MachineGName rf).frag)).exclMon := by
    rw [projectTid_op, hproj_others]
    have hunit : ({} : MachineFrag) = UORA.unit := rfl
    rw [hunit, UORA.unit_left_id]
    exact forgetExclMonVal_op_valid (exclMonOptRel_valid hs'_rel.2.2.2.2.1)
  have hnext_hw_valid : ✓ (w'_frag_c • projectTid tid (others_r • (getUCMRASlot 2 MachineGName rf).frag)).hwMon := by
    rw [projectTid_op, hproj_others]
    have hunit : ({} : MachineFrag) = UORA.unit := rfl
    rw [hunit, UORA.unit_left_id]
    have hhw_v := hwMonRel_valid arm64LinuxCpuView hs'_rel.2.2.2.2.2
    exact ⟨forgetExclMonAddrVal_op_valid hhw_v.1, hhw_v.2.1, hhw_v.2.2⟩
  have hnext_rel : MtMachineRelProp ms' (atTid tid w'_frag_c • (others_r • (getUCMRASlot 2 MachineGName rf).frag)) := by
    refine mtMachineRelProp_applyThreadSingle hts hprev_mframe ?_ hnext_mon_valid hnext_hw_valid
    rw [projectTid_op, hproj_others]
    have hunit : ({} : MachineFrag) = UORA.unit := rfl
    rw [hunit, UORA.unit_left_id]
    exact hs'_rel_c
  have hnext_disc : MtTpidrDiscardOnly (atTid tid w'_frag_c • (others_r • (getUCMRASlot 2 MachineGName rf).frag)) := by
    have hdisc_r : MtTpidrDiscardOnly (getUCMRASlot 2 MachineGName r.val).frag :=
      mtTpidrDiscardOnly_mono_left hms_rel_all.2.2.2.1
    have hdisc_rf : MtTpidrDiscardOnly (getUCMRASlot 2 MachineGName rf).frag :=
      mtTpidrDiscardOnly_mono_right hms_rel_all.2.2.2.1
    have hdisc_others : MtTpidrDiscardOnly others_r := by
      intro t
      dsimp only [others_r, otherThreadsFrag]
      split
      · trivial
      · exact hdisc_r t
    have hdisc_w' : MtTpidrDiscardOnly (atTid tid w'_frag_c) :=
      (mtTpidrDiscardOnly_atTid_iff tid w'_frag_c).mpr (coreTpidrFrag_tpidrDiscardOnly w'.1.frag)
    exact mtTpidrDiscardOnly_op hdisc_w' (mtTpidrDiscardOnly_op hdisc_others hdisc_rf)
  have hnext_dit : MtDitRel ms' (atTid tid w'_frag_c • (others_r • (getUCMRASlot 2 MachineGName rf).frag)) := by
    have hdit_mframe : MtDitRel ms (others_r • (getUCMRASlot 2 MachineGName rf).frag) := by
      intro t hne
      have hdit_t : ((others_r • (getUCMRASlot 2 MachineGName rf).frag).threads t).dit =
          (((getUCMRASlot 2 MachineGName r.val).frag • (getUCMRASlot 2 MachineGName rf).frag).threads t).dit := by
        simp only [MtMachineFrag.op_threads, others_r, otherThreadsFrag, ThreadCpuFrag.op_dit]
        split <;> rfl
      rw [hdit_t] at hne ⊢
      exact hms_rel_all.2.2.2.2.1 t hne
    exact mtDitRel_applyThreadSingle hts hdit hdit_mframe
  have hnext_mon : MtExclMonUnknownOnly (atTid tid w'_frag_c • (others_r • (getUCMRASlot 2 MachineGName rf).frag)) := by
    have hmon_r : MtExclMonUnknownOnly (getUCMRASlot 2 MachineGName r.val).frag :=
      mtExclMonUnknownOnly_mono_left hms_rel_all.2.2.2.2.2.1
    have hmon_rf : MtExclMonUnknownOnly (getUCMRASlot 2 MachineGName rf).frag :=
      mtExclMonUnknownOnly_mono_right hms_rel_all.2.2.2.2.2.1
    have hmon_others : MtExclMonUnknownOnly others_r := by
      intro t
      dsimp only [others_r, otherThreadsFrag]
      split
      · trivial
      · exact hmon_r t
    have hmon_w' : MtExclMonUnknownOnly (atTid tid w'_frag_c) :=
      (mtExclMonUnknownOnly_atTid_iff tid w'_frag_c).mpr
        (coreTpidrFrag_exclMonUnknownOnly (ORA.valid_op_left (exclMonOptRel_valid hs'_rel.2.2.2.2.1)))
    have hmon_frame : MtExclMonUnknownOnly (others_r • (getUCMRASlot 2 MachineGName rf).frag) :=
      mtExclMonUnknownOnly_op_of_valid hmon_others hmon_rf (mtMachineRelProp_valid hprev_mframe)
    exact mtExclMonUnknownOnly_op_of_valid hmon_w' hmon_frame (mtMachineRelProp_valid hnext_rel)
  have hfpcr_ms' : MtFpcrInv ms' :=
    mtFpcrInv_applyThreadSingle hts hms_rel_all.2.2.2.2.2.2.1
      (hs'_rel.2.2.1.1.trans (hms_rel_all.2.2.2.2.2.2.1 tid ts hts).symm)
  have hmov_ms' : MtMovprfxInv ms' :=
    mtMovprfxInv_applyThreadSingle hts hms_rel_all.2.2.2.2.2.2.2.1 hs'_rel.2.2.1.2
  have hhw_ms' : MtHwMonRel .conc ms' (atTid tid w'_frag_c • (others_r • (getUCMRASlot 2 MachineGName rf).frag)) := by
    have haddr_r : MtExclMonAddrUnknownOnly (getUCMRASlot 2 MachineGName r.val).frag :=
      mtExclMonAddrUnknownOnly_mono_left hms_rel_all.2.2.2.2.2.2.2.2.1.1
    have haddr_rf : MtExclMonAddrUnknownOnly (getUCMRASlot 2 MachineGName rf).frag :=
      mtExclMonAddrUnknownOnly_mono_right hms_rel_all.2.2.2.2.2.2.2.2.1.1
    have haddr_others : MtExclMonAddrUnknownOnly others_r := by
      intro t
      dsimp only [others_r, otherThreadsFrag]
      split
      · trivial
      · exact haddr_r t
    have haddr_w' : MtExclMonAddrUnknownOnly (atTid tid w'_frag_c) :=
      (mtExclMonAddrUnknownOnly_atTid_iff tid w'_frag_c).mpr
        (coreTpidrFrag_exclMonAddrUnknownOnly (ORA.valid_op_left (exclMonAddrRel_valid hs'_rel.2.2.2.2.2.1)))
    have haddr_frame : MtExclMonAddrUnknownOnly (others_r • (getUCMRASlot 2 MachineGName rf).frag) :=
      mtExclMonAddrUnknownOnly_op_of_valid haddr_others haddr_rf (mtMachineRelProp_valid hprev_mframe)
    have hconc_all_eq : ∀ t : Tid,
        ((atTid tid w'_frag_c • (others_r • (getUCMRASlot 2 MachineGName rf).frag)).threads t).concExclMonAddr =
        (((getUCMRASlot 2 MachineGName r.val).frag • (getUCMRASlot 2 MachineGName rf).frag).threads t).concExclMonAddr := fun t => by
      by_cases ht : t = tid
      · subst ht
        simp only [MtMachineFrag.op_threads, atTid, BEq.rfl, ↓reduceIte, toThreadCpu,
          ThreadCpuFrag.op_concExclMonAddr, others_r, otherThreadsFrag]
        exact UORA.unit_left_id
      · simp only [MtMachineFrag.op_threads, atTid, beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte,
          ThreadCpuFrag.op_concExclMonAddr, others_r, otherThreadsFrag]
        exact UORA.unit_left_id
    have hmon_pres : ExclMonPreservedOrCleared ms ms' :=
      exclMonPreservedOrCleared_applyThreadSingle hts hmon
    refine ⟨⟨mtExclMonAddrUnknownOnly_op_of_valid haddr_w' haddr_frame (mtMachineRelProp_valid hnext_rel),
      fun t ts_t hts_t => by
        rw [hconc_all_eq t]
        rcases hmon_pres t ts_t hts_t with hnone | ⟨ts0, hts0, heq⟩
        · rw [hnone]; exact exclMonAddrRelConc_none_mon (hms_rel_all.2.2.2.2.2.2.2.2.1.2.2.1 t)
        · rw [heq]; exact hms_rel_all.2.2.2.2.2.2.2.2.1.2.1 t ts0 hts0,
      fun t => by rw [hconc_all_eq t]; exact hms_rel_all.2.2.2.2.2.2.2.2.1.2.2.1 t,
      fun t => ?_⟩, ?_, ?_, ?_⟩
    · by_cases ht : t = tid
      · subst ht
        rw [hconc_all_eq t]
        intro ⟨he, hc⟩
        have hw0 : w'.1.frag.hwMon.exclMonAddr = none := hw'_exclAddr_none hc
        have hrf0 : (((getUCMRASlot 2 MachineGName r.val).frag • (getUCMRASlot 2 MachineGName rf).frag).threads t).exclMonAddr = none :=
          mtExclMonAddrConcDisjoint_excl_none_of_conc_some hms_rel_all.2.2.2.2.2.2.2.2.1.2.2.2 hc
        have hrf_only : ((getUCMRASlot 2 MachineGName rf).frag.threads t).exclMonAddr = none := by
          simp only [MtMachineFrag.op_threads, ThreadCpuFrag.op_exclMonAddr] at hrf0
          exact option_op_eq_none_left (ORA.comm.trans hrf0)
        have he_none : ((atTid t w'_frag_c • (others_r • (getUCMRASlot 2 MachineGName rf).frag)).threads t).exclMonAddr = none := by
          simp only [MtMachineFrag.op_threads, atTid, BEq.rfl, ↓reduceIte, toThreadCpu,
            ThreadCpuFrag.op_exclMonAddr, others_r, otherThreadsFrag, hrf_only, w'_frag_c, coreTpidrFrag, hw0]
          rfl
        rw [he_none] at he; cases he
      · rw [hconc_all_eq t]
        have he_eq : ((atTid tid w'_frag_c • (others_r • (getUCMRASlot 2 MachineGName rf).frag)).threads t).exclMonAddr =
            (((getUCMRASlot 2 MachineGName r.val).frag • (getUCMRASlot 2 MachineGName rf).frag).threads t).exclMonAddr := by
          simp only [MtMachineFrag.op_threads, atTid, beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte,
            ThreadCpuFrag.op_exclMonAddr, others_r, otherThreadsFrag]
          exact UORA.unit_left_id
        rw [he_eq]
        exact hms_rel_all.2.2.2.2.2.2.2.2.1.2.2.2 t
    · intro ag hag
      have hag' : (w'.1.frag • projectTid tid (getUCMRASlot 2 MachineGName rf).frag).hwMon.zvaGranule = some ag := hag
      exact hs'_rel.2.2.2.2.2.2.1 ag hag'
    · intro ag hag
      have hag' : (w'.1.frag • projectTid tid (getUCMRASlot 2 MachineGName rf).frag).hwMon.cacheLine = some ag := hag
      exact hs'_rel.2.2.2.2.2.2.2.1 ag hag'
    · intro ag hag
      have hag' : (w'.1.frag • projectTid tid (getUCMRASlot 2 MachineGName rf).frag).hwMon.cpuBits = some ag := hag
      exact hs'_rel.2.2.2.2.2.2.2.2 ag hag'
  have hv_slot2 : ✓{k} (newSlot2 • getUCMRASlot 2 MachineGName rf) := by
    have hcomb2 : newSlot2 • getUCMRASlot 2 MachineGName rf =
        (●V (DiscreteVal.mk (ExecMode.conc, false, ms')) : MtMachineUR) •
        (◯V (atTid tid w'_frag_c • (others_r • (getUCMRASlot 2 MachineGName rf).frag)) : MtMachineUR) := by
      apply view_ext
      · change newSlot2.auth • (getUCMRASlot 2 MachineGName rf).auth = some _
        rw [hms_auth_rf_none]; rfl
      · change (atTid tid w'_frag_c • others_r) • (getUCMRASlot 2 MachineGName rf).frag =
          (UORA.unit : MtMachineFrag) • (atTid tid w'_frag_c • (others_r • (getUCMRASlot 2 MachineGName rf).frag))
        rw [UORA.unit_left_id, ← ORA.assoc]
    rw [hcomb2]
    exact (Iris.View.auth_one_op_frag_validN_iff (n := k)).mpr
      ⟨hs'_rel.1, hsig_ms', hnext_rel, fun _ => ⟨hnext_disc, hnext_dit, hnext_mon⟩, (fun ht => nomatch ht),
       hfpcr_ms', hmov_ms', hhw_ms'⟩
  refine ⟨r', ?_, ?_⟩
  · -- Validity of `r' • rf` across all slots
    intro j m
    by_cases h4 : j = 4
    · subst h4
      by_cases hm : m = GhostGName
      · subst hm
        have hv4 : ✓{k} (w'.2.2 • getUCMRASlot 4 GhostGName rf) := hvw'.2.2
        change ✓{k} ((r' 4).car GhostGName • (rf 4).car GhostGName)
        simp only [r', setSlot, ↓reduceDIte, genMap_alter_car_eq]
        cases hrf4 : (rf 4).car GhostGName with
        | none =>
          have hrf0 : getUCMRASlot 4 GhostGName rf = HasUnit.unit := by simp [getUCMRASlot, hrf4]
          rw [hrf0, ORA.comm.trans Unital.unit_left_id] at hv4
          exact hv4
        | some z =>
          have hrfz : getUCMRASlot 4 GhostGName rf = z := by simp [getUCMRASlot, hrf4]
          rw [hrfz] at hv4
          exact hv4
      · have hv0 : ✓{k} ((r.val 4).car m • (rf 4).car m) := hvr 4 m
        change ✓{k} ((r' 4).car m • (rf 4).car m)
        simpa [r', setSlot, genMap_alter_car_ne _ hm] using hv0
    · by_cases h3 : j = 3
      · subst h3
        by_cases hm : m = StopTraceGName
        · subst hm
          have hv3 : ✓{k} (w'.2.1 • getUCMRASlot 3 StopTraceGName rf) := hvw'.2.1
          change ✓{k} ((r' 3).car StopTraceGName • (rf 3).car StopTraceGName)
          simp only [r', setSlot, h4, ↓reduceDIte, genMap_alter_car_eq]
          cases hrf3 : (rf 3).car StopTraceGName with
          | none =>
            have hrf0 : getUCMRASlot 3 StopTraceGName rf = HasUnit.unit := by simp [getUCMRASlot, hrf3]
            rw [hrf0, ORA.comm.trans Unital.unit_left_id] at hv3
            exact hv3
          | some z =>
            have hrfz : getUCMRASlot 3 StopTraceGName rf = z := by simp [getUCMRASlot, hrf3]
            rw [hrfz] at hv3
            exact hv3
        · have hv0 : ✓{k} ((r.val 3).car m • (rf 3).car m) := hvr 3 m
          change ✓{k} ((r' 3).car m • (rf 3).car m)
          simpa [r', setSlot, h4, genMap_alter_car_ne _ hm] using hv0
      · by_cases h2 : j = 2
        · subst h2
          by_cases hm : m = MachineGName
          · subst hm
            change ✓{k} ((r' 2).car MachineGName • (rf 2).car MachineGName)
            simp only [r', setSlot, h4, h3, ↓reduceDIte, genMap_alter_car_eq]
            cases hrf2 : (rf 2).car MachineGName with
            | none =>
              have hrf0 : getUCMRASlot 2 MachineGName rf = HasUnit.unit := by simp [getUCMRASlot, hrf2]
              rw [hrf0, ORA.comm.trans Unital.unit_left_id] at hv_slot2
              exact hv_slot2
            | some z =>
              have hrfz : getUCMRASlot 2 MachineGName rf = z := by simp [getUCMRASlot, hrf2]
              rw [hrfz] at hv_slot2
              exact hv_slot2
          · have hv0 : ✓{k} ((r.val 2).car m • (rf 2).car m) := hvr 2 m
            change ✓{k} ((r' 2).car m • (rf 2).car m)
            simpa [r', setSlot, h4, h3, genMap_alter_car_ne _ hm] using hv0
        · have hv0 : ✓{k} ((r.val j).car m • (rf j).car m) := hvr j m
          change ✓{k} ((r' j).car m • (rf j).car m)
          simpa [r', setSlot, h4, h3, h2] using hv0
  · -- Postcondition: split `r'` into `ownMtStateAuth ms'` and `liftTidUPredFor tid Q`
    let r'_auth : IResUR (MtGF Extra) := resAt 2 MachineGName (●V (DiscreteVal.mk (ExecMode.conc, false, ms')))
    let r'_q : IResUR (MtGF Extra) :=
      setSlot 4 GhostGName wq_c.2.2
        (setSlot 3 StopTraceGName wq_c.2.1
          (setSlot 2 MachineGName ⟨none, atTid tid wq_c.1.frag • others_r⟩ r.val))
    have hsplit : r'_auth • r'_q ≼ₒ{k} r' := by
      have hwq_frag_le : wq_c.1.frag ≼ w'_frag_c :=
        coreTpidrFrag_mono ⟨wa.1.frag • c_wq.1.frag, by
          rw [hw'_eq]
          change ((wa.1.frag • wq.1.frag) • c_wq.1.frag) = wq.1.frag • (wa.1.frag • c_wq.1.frag)
          rw [ORA.comm (x := wa.1.frag) (y := wq.1.frag), ← ORA.assoc]⟩
      have hwq_st_le : wq_c.2.1 ≼ w'.2.1 :=
        ⟨wa.2.1 • c_wq.2.1, by
          rw [hw'_eq]
          change ((wa.2.1 • wq.2.1) • c_wq.2.1) = wq.2.1 • (wa.2.1 • c_wq.2.1)
          rw [ORA.comm (x := wa.2.1) (y := wq.2.1), ← ORA.assoc]⟩
      have hwq_g_le : wq_c.2.2 ≼ w'.2.2 :=
        ⟨wa.2.2 • c_wq.2.2, by
          rw [hw'_eq]
          change ((wa.2.2 • wq.2.2) • c_wq.2.2) = wq.2.2 • (wa.2.2 • c_wq.2.2)
          rw [ORA.comm (x := wa.2.2) (y := wq.2.2), ← ORA.assoc]⟩
      intro j m
      change (r'_auth j).car m • (r'_q j).car m ≼ₒ{k} (r' j).car m
      by_cases h4 : j = 4
      · subst h4
        by_cases hm : m = GhostGName
        · subst hm
          simp only [r'_auth, r'_q, r', resAt, setSlot, show (4 : GType) ≠ 2 by decide,
            ↓reduceDIte, GenMap.empty_map_lookup, genMap_alter_car_eq]
          rcases hwq_g_le with ⟨cg, hcg⟩
          exact Or.inr (ordN_of_inc ⟨cg, hcg⟩)
        · simp only [r'_auth, r'_q, r', resAt, setSlot, show (4 : GType) ≠ 2 by decide,
            ↓reduceDIte, GenMap.empty_map_lookup, genMap_alter_car_ne _ hm]
          exact ORA.ordN_refl _
      · by_cases h3 : j = 3
        · subst h3
          by_cases hm : m = StopTraceGName
          · subst hm
            simp only [r'_auth, r'_q, r', resAt, setSlot, show (3 : GType) ≠ 2 by decide,
              h4, ↓reduceDIte, GenMap.empty_map_lookup, genMap_alter_car_eq]
            rcases hwq_st_le with ⟨cs, hcs⟩
            exact Or.inr (ordN_of_inc ⟨cs, hcs⟩)
          · simp only [r'_auth, r'_q, r', resAt, setSlot, show (3 : GType) ≠ 2 by decide,
              h4, ↓reduceDIte, GenMap.empty_map_lookup, genMap_alter_car_ne _ hm]
            exact ORA.ordN_refl _
        · by_cases h2 : j = 2
          · subst h2
            by_cases hm : m = MachineGName
            · subst hm
              simp only [r'_auth, r'_q, r', resAt, setSlot, h4, h3,
                ↓reduceDIte, GenMap.singleton_map_in, genMap_alter_car_eq]
              rcases hwq_frag_le with ⟨cf, hcf⟩
              refine Or.inr (ordN_of_inc ⟨(◯V (atTid tid cf) : MtMachineUR), ?_⟩)
              apply view_ext
              · rfl
              · change atTid tid w'_frag_c • others_r =
                  ((UORA.unit : MtMachineFrag) • (atTid tid wq_c.1.frag • others_r)) • atTid tid cf
                rw [UORA.unit_left_id, hcf, atTid_op, ← ORA.assoc, ORA.comm (x := atTid tid cf), ORA.assoc]
            · simp only [r'_auth, r'_q, r', resAt, setSlot, h4, h3,
                ↓reduceDIte, GenMap.singleton_map_none hm, genMap_alter_car_ne _ hm]
              exact ORA.ordN_refl _
          · simp only [r'_auth, r'_q, r', resAt, setSlot, h4, h3, h2,
              ↓reduceDIte, GenMap.empty_map_lookup]
            exact ORA.ordN_refl _
    refine ⟨r'_auth, r'_q, hsplit, ?_, ?_⟩
    · refine ⟨HasUnit.unit, ?_⟩
      unfold getUCMRASlot r'_auth resAt
      simp only [↓reduceDIte, GenMap.singleton_map_in]
      exact (ORA.comm.trans Unital.unit_left_id).symm
    · have hproj_q : projTidWorld tid r'_q = wq_c := by
        have hwq_auth_none : wq.1.auth = none := by
          have h1 : w'.1 = (●V (DiscreteVal.mk (s', false, false)) : MachineUR) • (cw_auth.1 • (wq.1 • c_wq.1)) := by
            rw [hw'_eq, hcw_auth]
            change (((●V (DiscreteVal.mk (s', false, false)) : MachineUR) • cw_auth.1) • wq.1) • c_wq.1 = _
            rw [← ORA.assoc, ← ORA.assoc]
          have hvw1 : ✓{k} (w'.1 • (projTidWorld tid rf).1) := hvw'.1
          rw [h1, ← ORA.assoc] at hvw1
          have hrest_none : ((cw_auth.1 • (wq.1 • c_wq.1)) • (projTidWorld tid rf).1).auth = none :=
            view_auth_one_op_auth_none hvw1
          have h2 := option_op_eq_none_left hrest_none
          have h3 : (wq.1 • c_wq.1).auth = none := by
            rw [ORA.comm (x := cw_auth.1)] at h2
            exact option_op_eq_none_left h2
          exact option_op_eq_none_left h3
        have hs2 : getUCMRASlot 2 MachineGName r'_q = ⟨none, atTid tid wq_c.1.frag • others_r⟩ := by
          unfold getUCMRASlot r'_q setSlot
          simp only [show (2 : GType) ≠ 4 by decide, show (2 : GType) ≠ 3 by decide, ↓reduceDIte, genMap_alter_car_eq]
        have hs3 : getUCMRASlot 3 StopTraceGName r'_q = wq_c.2.1 := by
          unfold getUCMRASlot r'_q setSlot
          simp only [show (3 : GType) ≠ 4 by decide, ↓reduceDIte, genMap_alter_car_eq]
        have hs4 : getUCMRASlot 4 GhostGName r'_q = wq_c.2.2 := by
          unfold getUCMRASlot r'_q setSlot
          simp only [↓reduceDIte, genMap_alter_car_eq]
        apply Prod.ext
        · show projTidMachine tid (getUCMRASlot 2 MachineGName r'_q) = wq_c.1
          rw [hs2]
          apply view_ext
          · exact hwq_auth_none.symm
          · change projectTid tid (atTid tid wq_c.1.frag • others_r) = wq_c.1.frag
            rw [projectTid_op, projectTid_atTid, hproj_others]
            exact ORA.comm.trans UORA.unit_left_id
        · exact Prod.ext hs3 hs4
      have hvwq : ✓{k} wq :=
        ORA.validN_op_right (ORA.validN_of_ordN hord_wq (ORA.validN_op_left hvw'))
      have hq_c : Q.holds k ⟨wq_c, coreTpidrWorld_validN hvwq⟩ :=
        hQ_tp.noTpidrOwn k ⟨wq, hvwq⟩ hq_holds
      exact Q.mono hq_c (ORA.ordN_of_dist (OFE.Dist.of_eq hproj_q.symm)) (Nat.le_refl k)

/-! ## 4. Exact BI-Homomorphism & `AuthVacuous` Wand Lifting for `liftTidUPredFor` -/

theorem liftTidUPredFor_pure {Extra : Nat → Iris.GFunctor} (tid : Tid) (φ : Prop) :
    liftTidUPredFor (Extra := Extra) tid (iprop(⌜φ⌝) : Iris.UPred WorldUR) ⊣⊢ (iprop(⌜φ⌝) : MtIPropFor Extra) :=
  ⟨fun _ _ h => h, fun _ _ h => h⟩

theorem liftTidUPredFor_emp {Extra : Nat → Iris.GFunctor} (tid : Tid) :
    liftTidUPredFor (Extra := Extra) tid (iprop(emp) : Iris.UPred WorldUR) ⊣⊢ (iprop(emp) : MtIPropFor Extra) :=
  ⟨Iris.BI.affine,
   (Iris.BI.pure_intro trivial).trans
     ((liftTidUPredFor_pure tid True).mpr.trans (liftTidUPredFor_mono tid Iris.BI.affine))⟩

theorem liftTidUPredFor_pure_sep {Extra : Nat → Iris.GFunctor} (tid : Tid) (φ : Prop) (P : Iris.UPred WorldUR) :
    liftTidUPredFor (Extra := Extra) tid iprop(⌜φ⌝ ∗ P) ⊢ iprop(⌜φ⌝ ∗ liftTidUPredFor tid P) := by
  intro n r ⟨w1, w2, hord, hφ, hp⟩
  refine ⟨UORA.unit, r.val, by rw [UORA.unit_left_id], hφ, ?_⟩
  refine P.mono hp ?_ (Nat.le_refl n)
  have hw1 : ORA.op (UORA.unit : WorldUR) w2 ≼ₒ{n} ORA.op w1 w2 :=
    ORA.op_monoN_left_ord w2 (Ordered.ordN_of_ord n (IncOrd.inc_ord ⟨w1, UORA.unit_left_id.symm⟩))
  rw [UORA.unit_left_id] at hw1
  exact hw1.trans hord

theorem liftTidUPredFor_exists {Extra : Nat → Iris.GFunctor} {α : Sort _} (tid : Tid) (Ψ : α → Iris.UPred WorldUR) :
    liftTidUPredFor (Extra := Extra) tid iprop(∃ a, Ψ a) ⊣⊢ iprop(∃ a, liftTidUPredFor tid (Ψ a)) :=
  ⟨fun _ _ ⟨_, ⟨a, rfl⟩, ha⟩ => ⟨liftTidUPredFor tid (Ψ a), ⟨a, rfl⟩, ha⟩,
   Iris.BI.exists_elim fun a => liftTidUPredFor_mono tid (Iris.BI.exists_intro a)⟩

theorem liftTidUPredFor_forall {Extra : Nat → Iris.GFunctor} {α : Sort _} (tid : Tid) (Ψ : α → Iris.UPred WorldUR) :
    liftTidUPredFor (Extra := Extra) tid iprop(∀ a, Ψ a) ⊣⊢ iprop(∀ a, liftTidUPredFor tid (Ψ a)) :=
  ⟨Iris.BI.forall_intro fun a => liftTidUPredFor_mono tid (Iris.BI.forall_elim a),
   fun _ _ h _ ⟨a, ha⟩ => ha ▸ h (liftTidUPredFor tid (Ψ a)) ⟨a, rfl⟩⟩

theorem liftTidUPredFor_and {Extra : Nat → Iris.GFunctor} (tid : Tid) (P Q : Iris.UPred WorldUR) :
    liftTidUPredFor (Extra := Extra) tid iprop(P ∧ Q) ⊣⊢ iprop(liftTidUPredFor tid P ∧ liftTidUPredFor tid Q) :=
  ⟨Iris.BI.and_intro (liftTidUPredFor_mono tid Iris.BI.and_elim_l) (liftTidUPredFor_mono tid Iris.BI.and_elim_r),
   fun _ _ h => h⟩

theorem liftTidUPredFor_or {Extra : Nat → Iris.GFunctor} (tid : Tid) (P Q : Iris.UPred WorldUR) :
    liftTidUPredFor (Extra := Extra) tid iprop(P ∨ Q) ⊣⊢ iprop(liftTidUPredFor tid P ∨ liftTidUPredFor tid Q) :=
  ⟨fun _ _ h => h,
   Iris.BI.or_elim (liftTidUPredFor_mono tid Iris.BI.or_intro_l) (liftTidUPredFor_mono tid Iris.BI.or_intro_r)⟩

theorem liftTidUPredFor_wand_elim {Extra : Nat → Iris.GFunctor} (tid : Tid) (P Q : Iris.UPred WorldUR) :
    liftTidUPredFor (Extra := Extra) tid iprop(P -∗ Q) ⊢ iprop(liftTidUPredFor tid P -∗ liftTidUPredFor tid Q) :=
  Iris.BI.wand_intro ((liftTidUPredFor_sep_of_sep tid _ _).trans
    (liftTidUPredFor_mono tid (Iris.BI.wand_elim .rfl)))

private theorem projTidMachine_core (tid : Tid) (mv : MtMachineUR) :
    projTidMachine tid (ORA.core mv) = ORA.core (projTidMachine tid mv) := by
  rcases mv with ⟨ma, mf⟩
  apply view_ext
  · cases ma with
    | none => rfl
    | some p =>
      rcases p with ⟨dq, ag⟩
      cases dq <;> rfl
  · exact projectTid_core tid mf

theorem projTidWorld_core {Extra : Nat → Iris.GFunctor} (tid : Tid) (r : IResUR (MtGF Extra)) :
    projTidWorld tid (ORA.core r) = ORA.core (projTidWorld tid r) := by
  unfold projTidWorld
  rw [getUCMRASlot_core 2, getUCMRASlot_core 3, getUCMRASlot_core 4, projTidMachine_core]
  rfl

theorem liftTidUPredFor_persistently {Extra : Nat → Iris.GFunctor} (tid : Tid) (P : Iris.UPred WorldUR) :
    liftTidUPredFor (Extra := Extra) tid iprop(<pers> P) ⊣⊢ iprop(<pers> liftTidUPredFor tid P) := by
  constructor
  · intro n r hp
    exact P.mono hp (ORA.ordN_of_dist (OFE.Dist.of_eq (projTidWorld_core tid r.val).symm)) (Nat.le_refl n)
  · intro n r hp
    exact P.mono hp (ORA.ordN_of_dist (OFE.Dist.of_eq (projTidWorld_core tid r.val))) (Nat.le_refl n)

theorem liftTidUPredFor_pers {Extra : Nat → Iris.GFunctor} (tid : Tid) (P : Iris.UPred WorldUR) :
    liftTidUPredFor (Extra := Extra) tid iprop(□ P) ⊣⊢ iprop(□ liftTidUPredFor tid P) := by
  constructor
  · exact (liftTidUPredFor_mono tid Iris.BI.affinely_elim).trans
      ((liftTidUPredFor_persistently tid P).mp.trans (Iris.BI.affinely_intro .rfl))
  · exact Iris.BI.affinely_elim.trans
      ((liftTidUPredFor_persistently tid P).mpr.trans (liftTidUPredFor_mono tid (Iris.BI.affinely_intro .rfl)))

/-- A single-threaded `Iris.UPred WorldUR` proposition is `AuthVacuous` if it holds vacuously
    whenever the machine-state authority slot is non-empty (e.g. `ExecAtRaw` and `ExecAtEffRaw`,
    which start with `∀ s, StateInterp s -∗ ...` where `StateInterp s` owns full authority `●V s`). -/
def AuthVacuous (Q : Iris.UPred WorldUR) : Prop :=
  ∀ (n : Nat) (w : ValidAt WorldUR n), w.val.1.auth ≠ none → Q.holds n w

theorem authVacuous_iff (Q : Iris.UPred WorldUR) :
    AuthVacuous Q ↔ ∀ (n : Nat) (w : ValidAt WorldUR n), w.val.1.auth ≠ none → Q.holds n w :=
  Iff.rfl

theorem authVacuous_forall {α : Sort _} {Ψ : α → Iris.UPred WorldUR}
    (h : ∀ a, AuthVacuous (Ψ a)) : AuthVacuous iprop(∀ a, Ψ a) :=
  fun n w hne _ ⟨a, ha⟩ => ha ▸ h a n w hne

theorem authVacuous_wand {P Q : Iris.UPred WorldUR} (hQ : AuthVacuous Q) :
    AuthVacuous iprop(P -∗ Q) := by
  intro n w hne m w' _ hv _
  apply hQ m ⟨w.val • w', hv⟩
  show ORA.op w.val.1.auth w'.1.auth ≠ none
  cases ha : w.val.1.auth with
  | none => exact absurd ha hne
  | some a =>
    cases hb : w'.1.auth with
    | none => intro h; cases h
    | some b => intro h; cases h

private theorem getUCMRASlot_resAt_eq {Extra : Nat → Iris.GFunctor}
    (i : GType) [HasUnit (SlotElemFor Extra i)]
    (γ : GName) (x : SlotElemFor Extra i) :
    getUCMRASlot (Extra := Extra) i γ (resAt i γ x) = x := by
  simp [getUCMRASlot, resAt, GenMap.singleton_map_in]

private theorem getUCMRASlot_resAt_ne {Extra : Nat → Iris.GFunctor}
    (i j : GType) [HasUnit (SlotElemFor Extra i)]
    (hne : i ≠ j) (γ γ' : GName) (x : SlotElemFor Extra j) :
    getUCMRASlot (Extra := Extra) i γ (resAt j γ' x) = HasUnit.unit := by
  simp [getUCMRASlot, resAt, hne, GenMap.empty_map_lookup]

private theorem option_op_none_r {α : Type _} [ORA α] (x : Option α) : ORA.op x none = x := by
  cases x <;> rfl

private theorem option_op_none_l {α : Type _} [ORA α] (x : Option α) : ORA.op none x = x := by
  cases x <;> rfl

private def spliceMtState (ms0 : GhostMtState) (tid : Tid) (s : State) : GhostMtState where
  ms := {
    shared := (MtState.ofSingle s).shared
    threads t := if t = tid then some (ThreadState.ofSingle s) else ms0.ms.threads t
  }
  lthreads t := if t = tid then some (tid, ThreadState.ofSingle s) else ms0.lthreads t
  nextLtid := max ms0.nextLtid (tid + 1)

private theorem spliceMtState_threads (ms0 : GhostMtState) (tid : Tid) (s : State) (t : Tid) :
    (spliceMtState ms0 tid s).threads t =
      if t = tid then some (ThreadState.ofSingle s) else ms0.threads t := by
  unfold GhostMtState.threads spliceMtState
  by_cases h : t = tid <;> simp [h]

private theorem spliceMtState_toThreadSingle (ms0 : GhostMtState) (tid : Tid) (s : State) :
    (spliceMtState ms0 tid s).toThreadSingle (ThreadState.ofSingle s) = s := by
  cases s with
  | mk regs vregs sp pc pstate mem tpidr fpsr fpcr tbi0 dit exclFails exclMon cpu sve icache status os =>
    cases os; rfl

private theorem atTid_sharedLinuxOnly_aux (tid : Tid) (f : MachineFrag) :
    SharedLinuxOnly (atTid tid f).linux :=
  ⟨rfl, rfl, rfl⟩

private def spliceMode (mode : ExecMode) (tid : Tid) (mon : Bool) : ExecMode :=
  match mode with
  | .totalMon mons => .totalMon ((tid, mon) :: mons)
  | _ => .totalMon [(tid, mon)]

private theorem spliceMtState_valid (st0 : ExecMode × Bool × GhostMtState) (tid : Tid)
    (allowOom : Bool) (mon : Bool) (s : State) (n : Nat)
    {mf : MtMachineFrag} {f' : MachineFrag}
    (hmf : MtMachineViewRel n ⟨st0⟩ mf)
    (hs : MachineViewRel n ⟨(s, allowOom, mon)⟩ (projectTid tid mf • f')) :
    MtMachineViewRel n ⟨(spliceMode st0.1 tid mon, allowOom, spliceMtState st0.2.2 tid s)⟩ (mf • atTid tid f') := by
  rcases st0 with ⟨mode0, allowOom0, ms0⟩
  rcases hmf with ⟨_, hsig0, hrel0, hconc0, htot0, hfpcr0, hmov0, hhw0⟩
  rcases hs with ⟨hva, hsigS, ⟨hfpcrS, hmovS⟩, hrelS, hmonS, hhwS⟩
  let tsS : ThreadState := ThreadState.ofSingle s
  have hsig : MtSigStateInv (spliceMtState ms0 tid s) := by
    refine ⟨hsigS.2.2, fun t ts hts => ?_⟩
    rw [spliceMtState_threads] at hts
    by_cases ht : t = tid
    · subst ht
      simp only [↓reduceIte, Option.some.injEq] at hts
      subst hts
      exact ⟨hsigS.1, hsigS.2.1⟩
    · simp only [ht, ↓reduceIte] at hts
      exact hsig0.2 t ts hts
  have hfpcr : MtFpcrInv (spliceMtState ms0 tid s) := by
    intro t ts hts
    rw [spliceMtState_threads] at hts
    by_cases ht : t = tid
    · subst ht
      simp only [↓reduceIte, Option.some.injEq] at hts
      subst hts
      exact hfpcrS
    · simp only [ht, ↓reduceIte] at hts
      exact hfpcr0 t ts hts
  have hmov : MtMovprfxInv (spliceMtState ms0 tid s) := by
    intro t ts hts
    rw [spliceMtState_threads] at hts
    by_cases ht : t = tid
    · subst ht
      simp only [↓reduceIte, Option.some.injEq] at hts
      subst hts
      exact hmovS
    · simp only [ht, ↓reduceIte] at hts
      exact hmov0 t ts hts
  have hts_tid : (spliceMtState ms0 tid s).threads tid = some tsS := by
    simp [spliceMtState_threads, tsS]
  have hsm_not_conc : spliceMode mode0 tid mon ≠ .conc := by
    cases mode0 <;> simp [spliceMode]
  refine ⟨hva, hsig, (mtMachineRelPropOom_threadSingle_iff hts_tid _).mpr ?_,
    (fun hc => absurd hc hsm_not_conc), ?_, hfpcr, hmov, ?_⟩
  · have hsh_op : SharedLinuxOnly (mf • atTid tid f').linux := by
      have h1 := hrel0.2.1
      have h2 := atTid_sharedLinuxOnly_aux tid f'
      exact ⟨by change mf.linux.os.sigAltStack • (atTid tid f').linux.os.sigAltStack = none
                rw [h1.1, h2.1]; rfl,
             by change mf.linux.os.sigMask • (atTid tid f').linux.os.sigMask = none
                rw [h1.2.1, h2.2.1]; rfl,
             by change mf.linux.os.sigPending • (atTid tid f').linux.os.sigPending = none
                rw [h1.2.2, h2.2.2]; rfl⟩
    refine ⟨hsh_op, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [spliceMtState_toThreadSingle, projectTid_op, projectTid_atTid]
      exact hrelS
    · intro t hne hne_tf
      have htf_eq : (mf • atTid tid f').threads t = mf.threads t := by
        change ORA.op (mf.threads t) ((atTid tid f').threads t) = mf.threads t
        have hnone : (atTid tid f').threads t = {} := by simp [atTid, hne]
        rw [hnone]
        exact ORA.comm.trans UORA.unit_left_id
      rw [htf_eq] at hne_tf ⊢
      obtain ⟨ts0, hts0, hcpu0⟩ := hrel0.1 t hne_tf
      refine ⟨ts0, ?_, hcpu0⟩
      simp [spliceMtState_threads, hne]
      exact hts0
    · have hdit_eq : ((mf • atTid tid f').threads tid).dit = (mf.threads tid).dit := by
        simp only [MtMachineFrag.op_threads, atTid, BEq.rfl, ↓reduceIte, toThreadCpu, ThreadCpuFrag.op_dit]
        exact option_op_none_r _
      rw [hdit_eq]
      exact ((mtMachineRelPropOom_valid hrel0).1 tid).2.2.2.2.2.2.1
    · have hmon_eq : ((mf • atTid tid f').threads tid).exclMon = (projectTid tid mf • f').exclMon := by
        simp only [MtMachineFrag.op_threads, atTid, BEq.rfl, ↓reduceIte, toThreadCpu,
          ThreadCpuFrag.op_exclMon, projectTid, MachineFrag.op_exclMon]
      rw [hmon_eq]
      exact exclMonOptRel_valid hmonS
    · rw [projectTid_op, projectTid_atTid]
      exact hwMonRel_valid arm64LinuxCpuView hhwS
    · have hconc_eq : ((mf • atTid tid f').threads tid).concExclMonAddr = (mf.threads tid).concExclMonAddr := by
        simp only [MtMachineFrag.op_threads, atTid, BEq.rfl, ↓reduceIte, toThreadCpu,
          ThreadCpuFrag.op_concExclMonAddr]
        exact option_op_none_r _
      rw [hconc_eq]
      exact ((mtMachineRelPropOom_valid hrel0).1 tid).2.2.2.2.2.2.2.2.2
  · intro _
    have hmon_tid : ((mf • atTid tid f').threads tid).exclMon = (projectTid tid mf • f').exclMon := by
      simp only [MtMachineFrag.op_threads, atTid, BEq.rfl, ↓reduceIte, toThreadCpu,
        ThreadCpuFrag.op_exclMon, projectTid, MachineFrag.op_exclMon]
    have hmon_other : ∀ t, t ≠ tid → ((mf • atTid tid f').threads t).exclMon = (mf.threads t).exclMon := fun t hne => by
      simp only [MtMachineFrag.op_threads, atTid, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte,
        ThreadCpuFrag.op_exclMon]
      exact option_op_none_r _
    cases mode0 with
    | conc =>
      intro t
      simp only [List.find?_cons, List.find?_nil]
      by_cases ht : t = tid
      · subst ht; simp only [BEq.rfl]; rw [hmon_tid]; exact hmonS
      · simp only [beq_eq_false_iff_ne.mpr (Ne.symm ht)]
        intro ts hts
        simp only [spliceMtState_threads, ht, ↓reduceIte] at hts
        rw [hmon_other t ht]
        exact exclMonUnknownOnly_exclMonOptRel ts.exclMon.isSome ((hconc0 rfl).2.2 t)
    | total =>
      intro t
      simp only [List.find?_cons, List.find?_nil]
      by_cases ht : t = tid
      · subst ht; simp only [BEq.rfl]; rw [hmon_tid]; exact hmonS
      · simp only [beq_eq_false_iff_ne.mpr (Ne.symm ht)]
        intro ts hts
        simp only [spliceMtState_threads, ht, ↓reduceIte] at hts
        rw [hmon_other t ht]
        exact htot0 trivial t ts hts
    | totalMon mons =>
      have htot' := htot0 trivial
      simp only [MtModeExclMonRel] at htot'
      intro t
      simp only [List.find?_cons]
      by_cases ht : t = tid
      · subst ht; simp only [BEq.rfl]; rw [hmon_tid]; exact hmonS
      · simp only [beq_eq_false_iff_ne.mpr (Ne.symm ht)]
        have hprev := htot' t
        cases hf : mons.find? (fun p => p.1 == t) with
        | some p =>
          rw [hf] at hprev
          rw [hmon_other t ht]
          exact hprev
        | none =>
          rw [hf] at hprev
          intro ts hts
          simp only [spliceMtState_threads, ht, ↓reduceIte] at hts
          rw [hmon_other t ht]
          exact hprev ts hts
  · have haddr_all : ∀ t ts, (spliceMtState ms0 tid s).threads t = some ts →
        ExclMonAddrRel (ts.exclMon.map fun mon => (mon.addr, mon.size))
          ((mf • atTid tid f').threads t).exclMonAddr := by
      intro t ts hts
      by_cases ht : t = tid
      · subst ht
        simp only [spliceMtState_threads, ↓reduceIte, Option.some.injEq] at hts
        subst hts
        have haddr_eq : ((mf • atTid t f').threads t).exclMonAddr = (projectTid t mf • f').hwMon.exclMonAddr := by
          simp only [MtMachineFrag.op_threads, atTid, BEq.rfl, ↓reduceIte, toThreadCpu,
            ThreadCpuFrag.op_exclMonAddr, projectTid, MachineFrag.op_hwMon, HwMonFrag.op_exclMonAddr]
        rw [haddr_eq]
        exact hhwS.1
      · simp only [spliceMtState_threads, ht, ↓reduceIte] at hts
        have haddr_eq : ((mf • atTid tid f').threads t).exclMonAddr = (mf.threads t).exclMonAddr := by
          simp only [MtMachineFrag.op_threads, atTid, beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte,
            ThreadCpuFrag.op_exclMonAddr]
          exact option_op_none_r _
        rw [haddr_eq]
        cases mode0 with
        | conc => exact exclMonAddrUnknownOnly_exclMonAddrRel _ (hhw0.1.1 t)
        | total => exact hhw0.1.1 t ts hts
        | totalMon _ => exact hhw0.1.1 t ts hts
    have hconc_valid : ∀ t : Tid, ✓ ((mf • atTid tid f').threads t).concExclMonAddr := fun t => by
      have heq : ((mf • atTid tid f').threads t).concExclMonAddr = (mf.threads t).concExclMonAddr := by
        simp only [MtMachineFrag.op_threads, atTid, ThreadCpuFrag.op_concExclMonAddr]
        split
        · exact option_op_none_r _
        · exact option_op_none_r _
      rw [heq]
      exact ((mtMachineRelPropOom_valid hrel0).1 t).2.2.2.2.2.2.2.2.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases mode0 <;> exact ⟨haddr_all, hconc_valid⟩
    · intro ag hag
      have hag' : (projectTid tid mf • f').hwMon.zvaGranule = some ag := by
        simpa [MtMachineFrag.op_zvaGranule, atTid, projectTid, MachineFrag.op_hwMon, HwMonFrag.op_zvaGranule] using hag
      exact hhwS.2.1 ag hag'
    · intro ag hag
      have hag' : (projectTid tid mf • f').hwMon.cacheLine = some ag := by
        simpa [MtMachineFrag.op_cacheLine, atTid, projectTid, MachineFrag.op_hwMon, HwMonFrag.op_cacheLine] using hag
      exact hhwS.2.2.1 ag hag'
    · intro ag hag
      have hag' : (projectTid tid mf • f').hwMon.cpuBits = some ag := by
        simpa [MtMachineFrag.op_cpuBits, atTid, projectTid, MachineFrag.op_hwMon, HwMonFrag.op_cpuBits] using hag
      exact hhwS.2.2.2 ag hag'

private def embedTidWorld {Extra : Nat → Iris.GFunctor} (tid : Tid) (w : WorldUR) : IResUR (MtGF Extra) :=
  ORA.op (resAt 2 MachineGName (◯V atTid tid w.1.frag))
    (ORA.op (resAt 3 StopTraceGName w.2.1) (resAt 4 GhostGName w.2.2))

private theorem projTidWorld_embedTidWorld {Extra : Nat → Iris.GFunctor} (tid : Tid) {w : WorldUR} (hnone : w.1.auth = none) :
    projTidWorld tid (embedTidWorld (Extra := Extra) tid w) = w := by
  have hs2 : getUCMRASlot 2 MachineGName (embedTidWorld (Extra := Extra) tid w) = (◯V atTid tid w.1.frag : MtMachineUR) := by
    unfold embedTidWorld
    rw [getUCMRASlot_op 2, getUCMRASlot_op 2, getUCMRASlot_resAt_eq, getUCMRASlot_resAt_ne 2 3 (by decide),
      getUCMRASlot_resAt_ne 2 4 (by decide), Unital.unit_left_id, ORA.comm, Unital.unit_left_id]
  have hs3 : getUCMRASlot 3 StopTraceGName (embedTidWorld (Extra := Extra) tid w) = w.2.1 := by
    unfold embedTidWorld
    rw [getUCMRASlot_op 3, getUCMRASlot_op 3, getUCMRASlot_resAt_ne 3 2 (by decide), getUCMRASlot_resAt_eq,
      getUCMRASlot_resAt_ne 3 4 (by decide), Unital.unit_left_id, ORA.comm, Unital.unit_left_id]
  have hs4 : getUCMRASlot 4 GhostGName (embedTidWorld (Extra := Extra) tid w) = w.2.2 := by
    unfold embedTidWorld
    rw [getUCMRASlot_op 4, getUCMRASlot_op 4, getUCMRASlot_resAt_ne 4 2 (by decide),
      getUCMRASlot_resAt_ne 4 3 (by decide), getUCMRASlot_resAt_eq, Unital.unit_left_id, Unital.unit_left_id]
  apply Prod.ext
  · show projTidMachine tid (getUCMRASlot 2 MachineGName (embedTidWorld (Extra := Extra) tid w)) = w.1
    rw [hs2]
    exact view_ext hnone.symm (projectTid_atTid tid w.1.frag)
  · exact Prod.ext hs3 hs4

/-- Exact wand-lifting for `liftTidUPredFor` into any `AuthVacuous` continuation (`ExecAtRaw`,
    `ExecAtEffRaw`, or `∀ pc', _ -∗ ExecAtRaw onExit pc'`). -/
theorem liftTidUPredFor_wand_of_authVacuous {Extra : Nat → Iris.GFunctor} (tid : Tid) (P : Iris.UPred WorldUR) {Q : Iris.UPred WorldUR}
    (hvac : AuthVacuous Q) :
    iprop(liftTidUPredFor (Extra := Extra) tid P -∗ liftTidUPredFor tid Q) ⊢ liftTidUPredFor tid iprop(P -∗ Q) := by
  intro n r h m w' hle hv hp
  by_cases ha : (projTidWorld tid r.val • w').1.auth = none
  · have hr_auth_none : (getUCMRASlot 2 MachineGName r.val).auth = none := by
      have h1 : (projTidWorld tid r.val).1.auth = none := option_op_eq_none_left ha
      cases h2 : (getUCMRASlot 2 MachineGName r.val).auth with
      | none => rfl
      | some p => simp [projTidWorld, projTidMachine, h2] at h1
    have hw'_auth_none : w'.1.auth = none := by
      rw [ORA.comm] at ha
      exact option_op_eq_none_left ha
    let r' : IResUR (MtGF Extra) := embedTidWorld (Extra := Extra) tid w'
    have hproj_r' : projTidWorld tid r' = w' := projTidWorld_embedTidWorld tid hw'_auth_none
    have hv_comb : ✓{m} (r.val • r') := by
      have hvr : ✓{m} r.val := ORA.validN_of_le hle r.property
      intro j γ
      by_cases h2 : j = 2
      · subst h2
        by_cases hγ : γ = MachineGName
        · subst hγ
          cases hrv : ((r.val • r') 2).car MachineGName with
          | none => trivial
          | some x =>
            change ✓{m} x
            have hx : x = getUCMRASlot 2 MachineGName (r.val • r') := by
              simp [getUCMRASlot, hrv]
            rw [hx, getUCMRASlot_op 2]
            have hs2_r' : getUCMRASlot 2 MachineGName r' = (◯V atTid tid w'.1.frag : MtMachineUR) := by
              unfold r' embedTidWorld
              rw [getUCMRASlot_op 2, getUCMRASlot_op 2, getUCMRASlot_resAt_eq, getUCMRASlot_resAt_ne 2 3 (by decide),
                getUCMRASlot_resAt_ne 2 4 (by decide), Unital.unit_left_id, ORA.comm, Unital.unit_left_id]
            rw [hs2_r']
            have hv_r2 := getUCMRASlot_validN 2 MachineGName hvr
            cases hmv : getUCMRASlot 2 MachineGName r.val with
            | mk ma mf =>
              rw [hmv] at hr_auth_none hv_r2
              simp only at hr_auth_none
              subst hr_auth_none
              obtain ⟨ms0, hrel0⟩ := hv_r2
              have hv_w1 : ✓{m} ((projTidWorld tid r.val).1 • w'.1) := hv.1
              have ha_w1 : ((projTidWorld tid r.val).1 • w'.1).auth = none := ha
              have hrel_s : ∃ s : DiscreteVal (State × Bool × Bool),
                  MachineViewRel m s (projectTid tid mf • w'.1.frag) := by
                cases hmv1 : ((projTidWorld tid r.val).1 • w'.1) with
                | mk a1 f1 =>
                  rw [hmv1] at hv_w1 ha_w1
                  simp only at ha_w1
                  subst ha_w1
                  have hf1 : f1 = projectTid tid mf • w'.1.frag := by
                    have hfrag := congrArg Iris.View.frag hmv1
                    have hproj_r1 : (projTidWorld tid r.val).1.frag = projectTid tid mf := by
                      simp [projTidWorld, projTidMachine, hmv]
                    change ((projTidWorld tid r.val).1.frag • w'.1.frag) = f1 at hfrag
                    rw [hproj_r1] at hfrag
                    exact hfrag.symm
                  rw [← hf1]
                  exact hv_w1
              obtain ⟨⟨⟨s, allowOom, mon⟩⟩, hs_rel⟩ := hrel_s
              exact ⟨⟨(spliceMode ms0.val.1 tid mon, allowOom, spliceMtState ms0.val.2.2 tid s)⟩,
                spliceMtState_valid ms0.val tid allowOom mon s m hrel0 hs_rel⟩
        · have hr'_none : (r' 2).car γ = none := by
            show ORA.op (((resAt 2 MachineGName (◯V atTid tid w'.1.frag) : IResUR (MtGF Extra)) 2).car γ)
                  (ORA.op (((resAt 3 StopTraceGName w'.2.1 : IResUR (MtGF Extra)) 2).car γ)
                    (((resAt 4 GhostGName w'.2.2 : IResUR (MtGF Extra)) 2).car γ)) = none
            simp [resAt, GenMap.singleton_map_none hγ, GenMap.empty_map_lookup, option_op_none_r]
          change ✓{m} ORA.op ((r.val 2).car γ) ((r' 2).car γ)
          rw [hr'_none, option_op_none_r]
          exact hvr 2 γ
      · by_cases h3 : j = 3
        · subst h3
          by_cases hγ : γ = StopTraceGName
          · subst hγ
            have hv3 : ✓{m} (getUCMRASlot 3 StopTraceGName r.val • w'.2.1) := hv.2.1
            have hs3_r' : (r' 3).car StopTraceGName = some w'.2.1 := by
              show ORA.op (((resAt 2 MachineGName (◯V atTid tid w'.1.frag) : IResUR (MtGF Extra)) 3).car StopTraceGName)
                    (ORA.op (((resAt 3 StopTraceGName w'.2.1 : IResUR (MtGF Extra)) 3).car StopTraceGName)
                      (((resAt 4 GhostGName w'.2.2 : IResUR (MtGF Extra)) 3).car StopTraceGName)) = _
              simp [resAt, GenMap.singleton_map_in, GenMap.empty_map_lookup, option_op_none_r, option_op_none_l]
            change ✓{m} ORA.op ((r.val 3).car StopTraceGName) ((r' 3).car StopTraceGName)
            rw [hs3_r']
            cases hrv : (r.val 3).car StopTraceGName with
            | none =>
              rw [option_op_none_l]
              change ✓{m} w'.2.1
              simpa [getUCMRASlot, hrv, Unital.unit_left_id] using hv3
            | some x =>
              change ✓{m} (x • w'.2.1)
              simpa [getUCMRASlot, hrv] using hv3
          · have hr'_none : (r' 3).car γ = none := by
              show ORA.op (((resAt 2 MachineGName (◯V atTid tid w'.1.frag) : IResUR (MtGF Extra)) 3).car γ)
                    (ORA.op (((resAt 3 StopTraceGName w'.2.1 : IResUR (MtGF Extra)) 3).car γ)
                      (((resAt 4 GhostGName w'.2.2 : IResUR (MtGF Extra)) 3).car γ)) = none
              simp [resAt, GenMap.singleton_map_none hγ, GenMap.empty_map_lookup, option_op_none_r]
            change ✓{m} ORA.op ((r.val 3).car γ) ((r' 3).car γ)
            rw [hr'_none, option_op_none_r]
            exact hvr 3 γ
        · by_cases h4 : j = 4
          · subst h4
            by_cases hγ : γ = GhostGName
            · subst hγ
              have hv4 : ✓{m} (getUCMRASlot 4 GhostGName r.val • w'.2.2) := hv.2.2
              have hs4_r' : (r' 4).car GhostGName = some w'.2.2 := by
                show ORA.op (((resAt 2 MachineGName (◯V atTid tid w'.1.frag) : IResUR (MtGF Extra)) 4).car GhostGName)
                      (ORA.op (((resAt 3 StopTraceGName w'.2.1 : IResUR (MtGF Extra)) 4).car GhostGName)
                        (((resAt 4 GhostGName w'.2.2 : IResUR (MtGF Extra)) 4).car GhostGName)) = _
                simp [resAt, GenMap.singleton_map_in, GenMap.empty_map_lookup, option_op_none_l]
              change ✓{m} ORA.op ((r.val 4).car GhostGName) ((r' 4).car GhostGName)
              rw [hs4_r']
              cases hrv : (r.val 4).car GhostGName with
              | none =>
                rw [option_op_none_l]
                change ✓{m} w'.2.2
                simpa [getUCMRASlot, hrv, Unital.unit_left_id] using hv4
              | some x =>
                change ✓{m} (x • w'.2.2)
                simpa [getUCMRASlot, hrv] using hv4
            · have hr'_none : (r' 4).car γ = none := by
                show ORA.op (((resAt 2 MachineGName (◯V atTid tid w'.1.frag) : IResUR (MtGF Extra)) 4).car γ)
                      (ORA.op (((resAt 3 StopTraceGName w'.2.1 : IResUR (MtGF Extra)) 4).car γ)
                        (((resAt 4 GhostGName w'.2.2 : IResUR (MtGF Extra)) 4).car γ)) = none
                simp [resAt, GenMap.singleton_map_none hγ, GenMap.empty_map_lookup, option_op_none_r]
              change ✓{m} ORA.op ((r.val 4).car γ) ((r' 4).car γ)
              rw [hr'_none, option_op_none_r]
              exact hvr 4 γ
          · have hr'_none : (r' j).car γ = none := by
              show ORA.op (((resAt 2 MachineGName (◯V atTid tid w'.1.frag) : IResUR (MtGF Extra)) j).car γ)
                    (ORA.op (((resAt 3 StopTraceGName w'.2.1 : IResUR (MtGF Extra)) j).car γ)
                      (((resAt 4 GhostGName w'.2.2 : IResUR (MtGF Extra)) j).car γ)) = none
              simp [resAt, h2, h3, h4, GenMap.empty_map_lookup, option_op_none_r]
            change ✓{m} ORA.op ((r.val j).car γ) ((r' j).car γ)
            rw [hr'_none, option_op_none_r]
            exact hvr j γ
    have hp_r' : (liftTidUPredFor tid P).holds m ⟨r', ORA.validN_op_right hv_comb⟩ := by
      exact P.mono hp (ORA.ordN_of_dist (OFE.Dist.of_eq hproj_r'.symm)) (Nat.le_refl m)
    have hq_rr' := h m r' hle hv_comb hp_r'
    have hproj_comb : projTidWorld tid (r.val • r') = projTidWorld tid r.val • w' := by
      rw [projTidWorld_op, hproj_r']
    exact Q.mono hq_rr' (ORA.ordN_of_dist (OFE.Dist.of_eq hproj_comb)) (Nat.le_refl m)
  · exact hvac m ⟨projTidWorld tid r.val • w', hv⟩ ha

/-- Given a valid `MtIProp` resource `r` and a `WorldUR` frame `w` carrying full machine authority
    `●V s` (`w.1 = ⟨some (.own 1, toAgree s), w.1.frag⟩`), lift `w` to an `MtIProp` frame `rf`
    compatible with `r` whose projection at `tid` is `w` on the nose. -/
theorem exists_mt_frame_of_world_auth {Extra : Nat → Iris.GFunctor} (tid : Tid) {m : Nat} {r : IResUR (MtGF Extra)} {w : WorldUR}
    {s : State} {allowOom : Bool} {mon : Bool}
    (hvr : ✓{m} r) (hv : ✓{m} (projTidWorld tid r • w))
    (hw_auth : w.1.auth = some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk (s, allowOom, mon)))) :
    ∃ rf : IResUR (MtGF Extra), ✓{m} (r • rf) ∧ projTidWorld tid rf = w := by
  have hr_auth_none : (getUCMRASlot 2 MachineGName r).auth = none := by
    have hv1 : ✓{m} ((●V (DiscreteVal.mk (s, allowOom, mon)) : MachineUR) •
        (projTidMachine tid (getUCMRASlot 2 MachineGName r) • (◯V w.1.frag : MachineUR))) := by
      have heq : (●V (DiscreteVal.mk (s, allowOom, mon)) : MachineUR) •
          (projTidMachine tid (getUCMRASlot 2 MachineGName r) • (◯V w.1.frag : MachineUR)) =
          (projTidWorld tid r).1 • w.1 := by
        apply view_ext
        · change ORA.op (some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk (s, allowOom, mon))))
            (ORA.op (projTidMachine tid (getUCMRASlot 2 MachineGName r)).auth none) =
            ORA.op (projTidMachine tid (getUCMRASlot 2 MachineGName r)).auth w.1.auth
          rw [option_op_none_r, hw_auth, ORA.comm]
        · change (UORA.unit : MachineFrag) • (projectTid tid (getUCMRASlot 2 MachineGName r).frag • w.1.frag) =
            projectTid tid (getUCMRASlot 2 MachineGName r).frag • w.1.frag
          exact UORA.unit_left_id
      rw [heq]
      exact hv.1
    have hnone := view_auth_one_op_auth_none hv1
    have h1 : (projTidMachine tid (getUCMRASlot 2 MachineGName r)).auth = none :=
      option_op_eq_none_left hnone
    cases h2 : (getUCMRASlot 2 MachineGName r).auth with
    | none => rfl
    | some p => simp [projTidMachine, h2] at h1
  have hv_r2 := getUCMRASlot_validN 2 MachineGName hvr
  obtain ⟨ms0, hrel0⟩ : ∃ ms0 : DiscreteVal (ExecMode × Bool × GhostMtState),
      MtMachineViewRel m ms0 (getUCMRASlot 2 MachineGName r).frag := by
    cases hmv : getUCMRASlot 2 MachineGName r with
    | mk ma mf =>
      rw [hmv] at hr_auth_none hv_r2
      simp only at hr_auth_none
      subst hr_auth_none
      exact hv_r2
  let ms' := spliceMtState ms0.val.2.2 tid s
  let mode' := spliceMode ms0.val.1 tid mon
  let mv' : MtMachineUR := ⟨some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk (mode', allowOom, ms'))), atTid tid w.1.frag⟩
  let rf : IResUR (MtGF Extra) :=
    ORA.op (resAt 2 MachineGName mv')
      (ORA.op (resAt 3 StopTraceGName w.2.1) (resAt 4 GhostGName w.2.2))
  have hs2_rf : getUCMRASlot 2 MachineGName rf = mv' := by
    unfold rf
    rw [getUCMRASlot_op 2, getUCMRASlot_op 2, getUCMRASlot_resAt_eq, getUCMRASlot_resAt_ne 2 3 (by decide),
      getUCMRASlot_resAt_ne 2 4 (by decide), Unital.unit_left_id, ORA.comm, Unital.unit_left_id]
  have hs3_rf : getUCMRASlot 3 StopTraceGName rf = w.2.1 := by
    unfold rf
    rw [getUCMRASlot_op 3, getUCMRASlot_op 3, getUCMRASlot_resAt_ne 3 2 (by decide), getUCMRASlot_resAt_eq,
      getUCMRASlot_resAt_ne 3 4 (by decide), Unital.unit_left_id, ORA.comm, Unital.unit_left_id]
  have hs4_rf : getUCMRASlot 4 GhostGName rf = w.2.2 := by
    unfold rf
    rw [getUCMRASlot_op 4, getUCMRASlot_op 4, getUCMRASlot_resAt_ne 4 2 (by decide),
      getUCMRASlot_resAt_ne 4 3 (by decide), getUCMRASlot_resAt_eq, Unital.unit_left_id, Unital.unit_left_id]
  refine ⟨rf, ?_, ?_⟩
  · intro j γ
    by_cases h2 : j = 2
    · subst h2
      by_cases hγ : γ = MachineGName
      · subst hγ
        cases hrv : ((r • rf) 2).car MachineGName with
        | none => trivial
        | some x =>
          change ✓{m} x
          have hx : x = getUCMRASlot 2 MachineGName (r • rf) := by simp [getUCMRASlot, hrv]
          rw [hx, getUCMRASlot_op 2, hs2_rf]
          cases hmv : getUCMRASlot 2 MachineGName r with
          | mk ma mf =>
            rw [hmv] at hr_auth_none hrel0
            simp only at hr_auth_none
            subst hr_auth_none
            have hv1 : ✓{m} ((projTidWorld tid r).1 • w.1) := hv.1
            have hrel_s : MachineViewRel m ⟨(s, allowOom, mon)⟩ (projectTid tid mf • w.1.frag) := by
              have ha_eq : ((projTidWorld tid r).1 • w.1).auth =
                  some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk (s, allowOom, mon))) := by
                change ORA.op (projTidMachine tid (getUCMRASlot 2 MachineGName r)).auth w.1.auth = _
                rw [hmv, hw_auth]
                rfl
              have hf_eq : ((projTidWorld tid r).1 • w.1).frag = projectTid tid mf • w.1.frag := by
                simp only [projTidWorld, projTidMachine, hmv]
                rfl
              cases hmv1 : ((projTidWorld tid r).1 • w.1) with
              | mk a1 f1 =>
                rw [hmv1] at hv1 ha_eq hf_eq
                simp only at ha_eq hf_eq
                subst ha_eq; subst hf_eq
                rcases hv1 with ⟨_, s0, hag, hrelS⟩
                have hs0_eq : s0 = ⟨(s, allowOom, mon)⟩ :=
                  Iris.OFE.Discrete.discrete_0 ((Iris.Agree.toAgree_injN hag).le (Nat.zero_le _)).symm
                subst hs0_eq
                exact hrelS
            refine ⟨by show (1 : Iris.Qp).val ≤ 1; exact Rat.le_refl, ⟨(mode', allowOom, ms')⟩, OFE.Dist.rfl, ?_⟩
            exact spliceMtState_valid ms0.val tid allowOom mon s m hrel0 hrel_s
      · have hrf_none : (rf 2).car γ = none := by
          show ORA.op (((resAt 2 MachineGName mv' : IResUR (MtGF Extra)) 2).car γ)
                (ORA.op (((resAt 3 StopTraceGName w.2.1 : IResUR (MtGF Extra)) 2).car γ)
                  (((resAt 4 GhostGName w.2.2 : IResUR (MtGF Extra)) 2).car γ)) = none
          simp [resAt, GenMap.singleton_map_none hγ, GenMap.empty_map_lookup, option_op_none_r]
        change ✓{m} ORA.op ((r 2).car γ) ((rf 2).car γ)
        rw [hrf_none, option_op_none_r]
        exact hvr 2 γ
    · by_cases h3 : j = 3
      · subst h3
        by_cases hγ : γ = StopTraceGName
        · subst hγ
          have hv3 : ✓{m} (getUCMRASlot 3 StopTraceGName r • w.2.1) := hv.2.1
          have hs3_rf_car : (rf 3).car StopTraceGName = some w.2.1 := by
            show ORA.op (((resAt 2 MachineGName mv' : IResUR (MtGF Extra)) 3).car StopTraceGName)
                  (ORA.op (((resAt 3 StopTraceGName w.2.1 : IResUR (MtGF Extra)) 3).car StopTraceGName)
                    (((resAt 4 GhostGName w.2.2 : IResUR (MtGF Extra)) 3).car StopTraceGName)) = _
            simp [resAt, GenMap.singleton_map_in, GenMap.empty_map_lookup, option_op_none_r, option_op_none_l]
          change ✓{m} ORA.op ((r 3).car StopTraceGName) ((rf 3).car StopTraceGName)
          rw [hs3_rf_car]
          cases hrv : (r 3).car StopTraceGName with
          | none =>
            rw [option_op_none_l]; change ✓{m} w.2.1
            simpa [getUCMRASlot, hrv, Unital.unit_left_id] using hv3
          | some x =>
            change ✓{m} (x • w.2.1)
            simpa [getUCMRASlot, hrv] using hv3
        · have hrf_none : (rf 3).car γ = none := by
            show ORA.op (((resAt 2 MachineGName mv' : IResUR (MtGF Extra)) 3).car γ)
                  (ORA.op (((resAt 3 StopTraceGName w.2.1 : IResUR (MtGF Extra)) 3).car γ)
                    (((resAt 4 GhostGName w.2.2 : IResUR (MtGF Extra)) 3).car γ)) = none
            simp [resAt, GenMap.singleton_map_none hγ, GenMap.empty_map_lookup, option_op_none_r]
          change ✓{m} ORA.op ((r 3).car γ) ((rf 3).car γ)
          rw [hrf_none, option_op_none_r]
          exact hvr 3 γ
      · by_cases h4 : j = 4
        · subst h4
          by_cases hγ : γ = GhostGName
          · subst hγ
            have hv4 : ✓{m} (getUCMRASlot 4 GhostGName r • w.2.2) := hv.2.2
            have hs4_rf_car : (rf 4).car GhostGName = some w.2.2 := by
              show ORA.op (((resAt 2 MachineGName mv' : IResUR (MtGF Extra)) 4).car GhostGName)
                    (ORA.op (((resAt 3 StopTraceGName w.2.1 : IResUR (MtGF Extra)) 4).car GhostGName)
                      (((resAt 4 GhostGName w.2.2 : IResUR (MtGF Extra)) 4).car GhostGName)) = _
              simp [resAt, GenMap.singleton_map_in, GenMap.empty_map_lookup, option_op_none_l]
            change ✓{m} ORA.op ((r 4).car GhostGName) ((rf 4).car GhostGName)
            rw [hs4_rf_car]
            cases hrv : (r 4).car GhostGName with
            | none =>
              rw [option_op_none_l]; change ✓{m} w.2.2
              simpa [getUCMRASlot, hrv, Unital.unit_left_id] using hv4
            | some x =>
              change ✓{m} (x • w.2.2)
              simpa [getUCMRASlot, hrv] using hv4
          · have hrf_none : (rf 4).car γ = none := by
              show ORA.op (((resAt 2 MachineGName mv' : IResUR (MtGF Extra)) 4).car γ)
                    (ORA.op (((resAt 3 StopTraceGName w.2.1 : IResUR (MtGF Extra)) 4).car γ)
                      (((resAt 4 GhostGName w.2.2 : IResUR (MtGF Extra)) 4).car γ)) = none
              simp [resAt, GenMap.singleton_map_none hγ, GenMap.empty_map_lookup, option_op_none_r]
            change ✓{m} ORA.op ((r 4).car γ) ((rf 4).car γ)
            rw [hrf_none, option_op_none_r]
            exact hvr 4 γ
        · have hrf_none : (rf j).car γ = none := by
            show ORA.op (((resAt 2 MachineGName mv' : IResUR (MtGF Extra)) j).car γ)
                  (ORA.op (((resAt 3 StopTraceGName w.2.1 : IResUR (MtGF Extra)) j).car γ)
                    (((resAt 4 GhostGName w.2.2 : IResUR (MtGF Extra)) j).car γ)) = none
            simp [resAt, h2, h3, h4, GenMap.empty_map_lookup, option_op_none_r]
          change ✓{m} ORA.op ((r j).car γ) ((rf j).car γ)
          rw [hrf_none, option_op_none_r]
          exact hvr j γ
  · apply Prod.ext
    · show projTidMachine tid (getUCMRASlot 2 MachineGName rf) = w.1
      rw [hs2_rf]
      apply view_ext
      · have hms'_tid : mtStateAtTid tid ms' = s := by
          have hts : ms'.threads tid = some (ThreadState.ofSingle s) := by
            simp [ms', spliceMtState_threads]
          rw [mtStateAtTid_eq_of_some hts]
          exact spliceMtState_toThreadSingle ms0.val.2.2 tid s
        have hmon'_tid : mtModeMonAtTid mode' tid ms' = mon := by
          change mtModeMonAtTid (spliceMode ms0.val.1 tid mon) tid ms' = mon
          cases hmode0 : ms0.val.1 <;> simp [spliceMode, mtModeMonAtTid]
        rw [hw_auth]
        simp [projTidMachine, mv', Iris.Agree.map_toAgree, mtStateAtTidDiscrete, hms'_tid, hmon'_tid]
      · exact projectTid_atTid tid w.1.frag
    · exact Prod.ext hs3_rf hs4_rf


/-! ## 5. Default-Extra (`MtIProp`) Specializations of `liftTidUPredFor` -/

/-- Specialization of `liftTidUPredFor` to `DefaultExtra` (`MtIProp`). -/
abbrev liftTidUPred (tid : Tid) (P : Iris.UPred WorldUR) : MtIProp :=
  liftTidUPredFor (Extra := DefaultExtra) tid P

theorem liftTidUPred_holds_iff (tid : Tid) (P : Iris.UPred WorldUR) (n : Nat)
    (r : ValidAt (IResUR Arm64MtGF) n) :
    (liftTidUPred tid P).holds n r ↔ P.holds n ⟨projTidWorld tid r.val, projTidWorld_validN tid r.property⟩ :=
  liftTidUPredFor_holds_iff tid P n r

theorem liftTidUPred_mono (tid : Tid) {P Q : Iris.UPred WorldUR} (h : P ⊢ Q) :
    liftTidUPred tid P ⊢ liftTidUPred tid Q :=
  liftTidUPredFor_mono tid h

theorem liftTidUPred_ownFrag (tid : Tid) (f : MachineFrag) :
    liftTidUPred tid (ownFrag f) = ownMtFrag (atTid tid f) :=
  liftTidUPredFor_ownFrag tid f

theorem liftTidUPred_ownStopTrace (tid : Tid) (st : StopTraceUR) :
    liftTidUPred tid (UPred.ownM (M := WorldUR) (UORA.unit, st, UORA.unit)) = ownStopTraceRaw st :=
  liftTidUPredFor_ownStopTrace tid st

theorem liftTidUPred_ownGhost (tid : Tid) (g : GhostUR) :
    liftTidUPred tid (UPred.ownM (M := WorldUR) (UORA.unit, UORA.unit, g)) = ownGhostRaw g :=
  liftTidUPredFor_ownGhost tid g

theorem liftTidUPred_sep_of_sep (tid : Tid) (P Q : Iris.UPred WorldUR) :
    iprop(liftTidUPred tid P ∗ liftTidUPred tid Q) ⊢ liftTidUPred tid iprop(P ∗ Q) :=
  liftTidUPredFor_sep_of_sep tid P Q

theorem mtState_bupd_of_world_bupd {tid : Tid} {ms : GhostMtState} {ts : ThreadState}
    {s' : State} {newMon : Option ExclMonitor} {invOthers : Bool}
    {P Q : Iris.UPred WorldUR}
    (hts : ms.threads tid = some ts)
    (hdit_eq : s'.dit = ts.dit)
    (hmon : newMon = none ∨ newMon = ts.exclMon)
    (hQ_tp : WorldNoTpidrOwn Q)
    (hupd : iprop(StateInterp (ms.toThreadSingle ts) ∗ P) ⊢ |==> iprop(StateInterp s' ∗ Q)) :
    iprop(ownMtStateAuth ms ∗ liftTidUPred tid P) ⊢
      |==> iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s' newMon invOthers) ∗ liftTidUPred tid Q) :=
  mtState_bupd_of_world_bupdFor hts hdit_eq hmon hQ_tp hupd

theorem liftTidUPred_pure (tid : Tid) (φ : Prop) :
    liftTidUPred tid (iprop(⌜φ⌝) : Iris.UPred WorldUR) ⊣⊢ (iprop(⌜φ⌝) : MtIProp) :=
  liftTidUPredFor_pure tid φ

theorem liftTidUPred_emp (tid : Tid) :
    liftTidUPred tid (iprop(emp) : Iris.UPred WorldUR) ⊣⊢ (iprop(emp) : MtIProp) :=
  liftTidUPredFor_emp tid

theorem liftTidUPred_pure_sep (tid : Tid) (φ : Prop) (P : Iris.UPred WorldUR) :
    liftTidUPred tid iprop(⌜φ⌝ ∗ P) ⊢ iprop(⌜φ⌝ ∗ liftTidUPred tid P) :=
  liftTidUPredFor_pure_sep tid φ P

theorem liftTidUPred_exists {α : Sort _} (tid : Tid) (Ψ : α → Iris.UPred WorldUR) :
    liftTidUPred tid (iprop(∃ a, Ψ a) : Iris.UPred WorldUR) ⊣⊢ iprop(∃ a, liftTidUPred tid (Ψ a)) :=
  liftTidUPredFor_exists tid Ψ

theorem liftTidUPred_forall {α : Sort _} (tid : Tid) (Ψ : α → Iris.UPred WorldUR) :
    liftTidUPred tid (iprop(∀ a, Ψ a) : Iris.UPred WorldUR) ⊣⊢ iprop(∀ a, liftTidUPred tid (Ψ a)) :=
  liftTidUPredFor_forall tid Ψ

theorem liftTidUPred_and (tid : Tid) (P Q : Iris.UPred WorldUR) :
    liftTidUPred tid iprop(P ∧ Q) ⊣⊢ iprop(liftTidUPred tid P ∧ liftTidUPred tid Q) :=
  liftTidUPredFor_and tid P Q

theorem liftTidUPred_or (tid : Tid) (P Q : Iris.UPred WorldUR) :
    liftTidUPred tid iprop(P ∨ Q) ⊣⊢ iprop(liftTidUPred tid P ∨ liftTidUPred tid Q) :=
  liftTidUPredFor_or tid P Q

theorem liftTidUPred_wand_elim (tid : Tid) (P Q : Iris.UPred WorldUR) :
    liftTidUPred tid iprop(P -∗ Q) ⊢ iprop(liftTidUPred tid P -∗ liftTidUPred tid Q) :=
  liftTidUPredFor_wand_elim tid P Q

theorem liftTidUPred_persistently (tid : Tid) (P : Iris.UPred WorldUR) :
    liftTidUPred tid iprop(<pers> P) ⊣⊢ iprop(<pers> liftTidUPred tid P) :=
  liftTidUPredFor_persistently tid P

theorem liftTidUPred_pers (tid : Tid) (P : Iris.UPred WorldUR) :
    liftTidUPred tid iprop(□ P) ⊣⊢ iprop(□ liftTidUPred tid P) :=
  liftTidUPredFor_pers tid P

theorem liftTidUPred_wand_of_authVacuous (tid : Tid) (P : Iris.UPred WorldUR) {Q : Iris.UPred WorldUR}
    (hvac : AuthVacuous Q) :
    iprop(liftTidUPred tid P -∗ liftTidUPred tid Q) ⊢ liftTidUPred tid iprop(P -∗ Q) :=
  liftTidUPredFor_wand_of_authVacuous tid P hvac

end AtomSep.MtIris
