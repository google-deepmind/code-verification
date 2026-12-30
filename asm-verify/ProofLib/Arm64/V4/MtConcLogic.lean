/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.WP.Concurrent
public import ProofLib.Arm64.Core.MtWpUnified
public import ProofLib.Arm64.Core.MtWp

import ProofLib.Arm64.Core.MtWorldBridge
import ProofLib.Arm64.Core.World
import Iris.BI.DerivedLaws
import Iris.BI.DerivedLawsLater

/-!
# `{Extra}`-Polymorphic `IpmLogic` & `V4ConcLogic` over `MtIPropFor Extra` (`ProofLib.Arm64.V4.MtConcLogic`)

- **Layer / Role**: Untrusted AArch64 V4/V5 concurrency bridge (`prooflib-arm64`, `Role::Proof`,
  `0` TCB edits).
- **Purpose**: Instantiates the architecture-neutral `AtomSep.IPM.IpmLogic` and
  `ProofLib.V4.V4ConcLogic` algebras directly on `{Extra}`-polymorphic
  `AtomSep.MtIris.MtIPropFor Extra` (for arbitrary caller-defined `Extra : Nat → Iris.GFunctor`
  ghost cameras), enabling `ProofLib.V4.wpFnConc` and `ProofLib.Core.V5` concurrent combinators
  to run directly over `MtWpUnified` without restricting to `DefaultExtra`.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V4

open _root_.Arm64 _root_.Arm64.Process
open AtomSep AtomSep.MtIris
open ProofLib.V4
open Iris Iris.BI Iris.BIFUpdate

public section

local stepindex Nat

/-- Map `AtomSep.Dfrac` to `Iris.DFrac` at the public boundary of `MtConcLogic`. -/
@[expose] def mtDfracToIris : AtomSep.Dfrac → Iris.DFrac
  | .own q => .own ⟨q.val, q.pos⟩
  | .discarded => .discard

/-- Byte-slice `ptsTo` assertion in `MtIPropFor Extra` over shared machine memory. -/
@[expose] def mtPtsTo {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : AtomSep.Dfrac) (bs : List (BitVec 8)) : MtIPropFor Extra :=
  ownMtFrag (Extra := Extra) (atTid mainTid (fragPtsTo addr (mtDfracToIris dq) bs))

/-- Uninitialized writable byte-slice `ptsToUninit` assertion in `MtIPropFor Extra`. -/
@[expose] def mtPtsToUninit {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (len : Nat) : MtIPropFor Extra :=
  ownMtFrag (Extra := Extra) (atTid mainTid (fragPtsToUninit addr len))

theorem mtIProp_antisymm {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h1 : P ⊢ Q) (h2 : Q ⊢ P) : P = Q := by
  apply Iris.UPred.ext
  funext n x
  exact propext ⟨h1 n x, h2 n x⟩

theorem mtIProp_eq_of_equiv {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P ⊣⊢ Q) : P = Q :=
  mtIProp_antisymm h.1 h.2

private theorem badAgreeByte_not_toAgree (b : BitVec 8) :
    badAgreeByte ≠ Iris.toAgree (DiscreteVal.mk b) := fun h =>
  badAgreeByte_not_valid (h ▸ Iris.Agree.toAgree_valid)

private theorem mtOwnFrag_valid_dataMem {Extra : Nat → Iris.GFunctor} (f : MachineFrag) :
    ownMtFrag (Extra := Extra) (atTid mainTid f) ⊢
      (⌜∃ m : Memory, UserVaMapped m ∧ DataMemRel m f.dataMem⌝ : MtIPropFor Extra) := by
  refine (ownUCMRA_valid 2 MachineGName (◯V (atTid mainTid f) : MtMachineUR)).trans (pure_mono fun hv => ?_)
  rcases hv 0 with ⟨⟨_, _, ms⟩, hva, _, hrel, _, _⟩
  exact ⟨ms.shared.mem, hva, hrel.2.2.1.1⟩

private theorem mtOwnFrag_update_dataMem {Extra : Nat → Iris.GFunctor}
    {f1 f2 : MachineFrag}
    (hcpu1 : toThreadCpu f1 = {}) (hcpu2 : toThreadCpu f2 = {})
    (hrx : f1.rxStage = f2.rxStage)
    (hcode : (toLinuxShared f1).codeMem = (toLinuxShared f2).codeMem)
    (hos : (toLinuxShared f1).os = (toLinuxShared f2).os)
    (hzva : f1.hwMon.zvaGranule = f2.hwMon.zvaGranule)
    (hcache : f1.hwMon.cacheLine = f2.hwMon.cacheLine)
    (hcpuBits : f1.hwMon.cpuBits = f2.hwMon.cpuBits)
    (hdata : ∀ (m : Memory) (bf : BitVec 64 → Option DataCellUR),
      DataMemRel m (fun a => f1.dataMem a • bf a) →
      DataMemRel m (fun a => f2.dataMem a • bf a)) :
    ownMtFrag (Extra := Extra) (atTid mainTid f1) ⊢
      |==> ownMtFrag (Extra := Extra) (atTid mainTid f2) := by
  refine ownUCMRA_update 2 MachineGName ?_
  intro n mz hv
  have hfrag_step : ∀ (a : DiscreteVal (ExecMode × Bool × GhostMtState)) (mf : MtMachineFrag),
      MtMachineViewRel n a (atTid mainTid f1 • mf) →
      MtMachineViewRel n a (atTid mainTid f2 • mf) := by
    rintro ⟨mode, allowOom, ms⟩ mf ⟨hva, hsig, hrel, htpd, hmon, hfpcr⟩
    have hth_eq : (atTid mainTid f2 • mf).threads = (atTid mainTid f1 • mf).threads := by
      funext t
      simp only [MtMachineFrag.op_threads, atTid, hcpu1, hcpu2]
    have hrx_eq : (atTid mainTid f2 • mf).rxStage = (atTid mainTid f1 • mf).rxStage := by
      change f2.rxStage • mf.rxStage = f1.rxStage • mf.rxStage
      rw [hrx]
    have hzva_eq : (atTid mainTid f2 • mf).zvaGranule = (atTid mainTid f1 • mf).zvaGranule := by
      change f2.hwMon.zvaGranule • mf.zvaGranule = f1.hwMon.zvaGranule • mf.zvaGranule
      rw [hzva]
    have hcache_eq : (atTid mainTid f2 • mf).cacheLine = (atTid mainTid f1 • mf).cacheLine := by
      change f2.hwMon.cacheLine • mf.cacheLine = f1.hwMon.cacheLine • mf.cacheLine
      rw [hcache]
    have hcpuBits_eq : (atTid mainTid f2 • mf).cpuBits = (atTid mainTid f1 • mf).cpuBits := by
      change f2.hwMon.cpuBits • mf.cpuBits = f1.hwMon.cpuBits • mf.cpuBits
      rw [hcpuBits]
    have ht_op : (atTid mainTid f2 • mf).linux =
        { (atTid mainTid f1 • mf).linux with dataMem := fun a => f2.dataMem a • mf.linux.dataMem a } := by
      change ({ dataMem := fun a => (toLinuxShared f2).dataMem a • mf.linux.dataMem a,
                codeMem := fun a => (toLinuxShared f2).codeMem a • mf.linux.codeMem a,
                os := (toLinuxShared f2).os • mf.linux.os } : LinuxMemFrag) =
             { dataMem := fun a => f2.dataMem a • mf.linux.dataMem a,
               codeMem := fun a => (toLinuxShared f1).codeMem a • mf.linux.codeMem a,
               os := (toLinuxShared f1).os • mf.linux.os }
      rw [hcode, hos]
      rfl
    refine ⟨hva, hsig, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun t hne => ?_, ?_, ?_, ?_⟩
      · rw [hth_eq] at hne ⊢
        exact hrel.1 t hne
      · rcases hrel.2.1 with ⟨h1, h2, h3⟩
        rw [ht_op]; exact ⟨h1, h2, h3⟩
      · rcases hrel.2.2.1 with ⟨hd, hrest⟩
        rw [ht_op]
        refine ⟨hdata ms.shared.mem mf.linux.dataMem hd, hrest⟩
      · have hic := hrel.2.2.2
        unfold MtIcacheRel at hic ⊢
        rw [hrx_eq, ht_op, hzva_eq, hcache_eq, hcpuBits_eq]
        exact hic
    · intro hconc
      have h0 := htpd hconc
      refine ⟨?_, ?_, ?_⟩
      · intro t; have := h0.1 t; rwa [hth_eq]
      · intro t hne; rw [hth_eq] at hne ⊢; exact h0.2.1 t hne
      · intro t; have := h0.2.2 t; rwa [hth_eq]
    · intro htot
      have h0 := hmon htot
      cases mode with
      | conc => trivial
      | total =>
        intro t ts hts
        have := h0 t ts hts
        rwa [hth_eq]
      | totalMon mons =>
        intro t
        have := h0 t
        rwa [hth_eq]
    · refine ⟨hfpcr.1, hfpcr.2.1, ?_⟩
      have hhw := hfpcr.2.2
      unfold MtHwMonRel at hhw ⊢
      rw [hzva_eq, hcache_eq, hcpuBits_eq]
      refine ⟨?_, hhw.2⟩
      cases mode with
      | conc =>
        rcases hhw.1 with ⟨hu, hc, hv, hd⟩
        refine ⟨fun t => by have := hu t; rwa [hth_eq],
                fun t ts hts => by have := hc t ts hts; rwa [hth_eq],
                fun t => by have := hv t; rwa [hth_eq],
                fun t => by have := hd t; rwa [hth_eq]⟩
      | total | totalMon _ =>
        rcases hhw.1 with ⟨ha, hv⟩
        exact ⟨fun t ts hts => by have := ha t ts hts; rwa [hth_eq],
               fun t => by have := hv t; rwa [hth_eq]⟩
  cases mz with
  | none =>
    rcases hv with ⟨a, hrel⟩
    refine ⟨a, ?_⟩
    change MtMachineViewRel n a (atTid mainTid f1) at hrel
    have h1 : MtMachineViewRel n a (atTid mainTid f1 • Iris.HasUnit.unit) := by
      rw [Iris.ORA.comm, Iris.UORA.unit_left_id]; exact hrel
    have h2 := hfrag_step a Iris.HasUnit.unit h1
    rw [Iris.ORA.comm, Iris.UORA.unit_left_id] at h2
    exact h2
  | some z =>
    rcases z with ⟨ma, mf⟩
    rcases ma with _ | ⟨dq, ag⟩
    · rcases hv with ⟨a, hrel⟩
      exact ⟨a, hfrag_step a mf hrel⟩
    · rcases hv with ⟨hdq, a, hdist, hrel⟩
      exact ⟨hdq, a, hdist, hfrag_step a mf hrel⟩

theorem mtPtsTo_length_le {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : AtomSep.Dfrac) (bs : List (BitVec 8)) :
    mtPtsTo (Extra := Extra) addr dq bs ⊢ (⌜bs.length ≤ 2 ^ 64⌝ : MtIPropFor Extra) := by
  refine (mtOwnFrag_valid_dataMem _).trans (pure_mono fun ⟨m, _, hd⟩ => ?_)
  by_cases hlen : bs.length ≤ 2 ^ 64
  · exact hlen
  · exfalso
    have hcell : (fragPtsTo addr (mtDfracToIris dq) bs).dataMem 0#64 = some (.inr (.discard, badAgreeByte)) := by
      simp only [fragPtsTo, hlen, ↓reduceIte, BEq.rfl]
    rcases hd 0#64 _ hcell with ⟨_, b', hb', _, _, _⟩
    exact badAgreeByte_not_toAgree b' hb'

theorem mtPtsToUninit_length_le {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (len : Nat) :
    mtPtsToUninit (Extra := Extra) addr len ⊢ (⌜len ≤ 2 ^ 64⌝ : MtIPropFor Extra) := by
  refine (mtOwnFrag_valid_dataMem _).trans (pure_mono fun ⟨m, _, hd⟩ => ?_)
  by_cases hlen : len ≤ 2 ^ 64
  · exact hlen
  · exfalso
    have hcell : (fragPtsToUninit addr len).dataMem 0#64 = some .invalid := by
      simp only [fragPtsToUninit, hlen, ↓reduceIte, BEq.rfl]
    exact hd 0#64 _ hcell

theorem mtPtsTo_va_bound {Extra : Nat → Iris.GFunctor}
    {addr : BitVec 64} {dq : AtomSep.Dfrac} {bs : List (BitVec 8)} (hne : bs ≠ []) :
    mtPtsTo (Extra := Extra) addr dq bs ⊢
      (⌜addr.toNat + bs.length ≤ USER_VA_LIMIT⌝ : MtIPropFor Extra) := by
  refine (mtOwnFrag_valid_dataMem _).trans (pure_mono fun ⟨m, hva, hd⟩ => ?_)
  have hlen : bs.length ≤ 2 ^ 64 := by
    by_cases h : bs.length ≤ 2 ^ 64
    · exact h
    · exfalso
      have hcell : (fragPtsTo addr (mtDfracToIris dq) bs).dataMem 0#64 = some (.inr (.discard, badAgreeByte)) := by
        simp only [fragPtsTo, h, ↓reduceIte, BEq.rfl]
      rcases hd 0#64 _ hcell with ⟨_, b', hb', _, _, _⟩
      exact badAgreeByte_not_toAgree b' hb'
  have hpos : 0 < bs.length := List.length_pos_iff.mpr hne
  refine va_bound_of_userVaMappedCore (Nat.le_refl _) hva hpos hlen fun i hi => ?_
  have hsub : (addr + BitVec.ofNat 64 i - addr).toNat = i := by
    rw [BitVec.add_comm addr, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi hlen)]
  have hidx : (addr + BitVec.ofNat 64 i - addr).toNat < bs.length := by rw [hsub]; exact hi
  have hcell : (fragPtsTo addr (mtDfracToIris dq) bs).dataMem (addr + BitVec.ofNat 64 i) =
      some (.inr (mtDfracToIris dq, Iris.toAgree (DiscreteVal.mk (bs[(addr + BitVec.ofNat 64 i - addr).toNat]'hidx)))) := by
    simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte]
  rcases hd (addr + BitVec.ofNat 64 i) _ hcell with ⟨_, _, _, _, _, hperm⟩
  cases hq : mtDfracToIris dq with
  | discard =>
    rw [hq] at hperm
    cases hp : m.perm (addr + BitVec.ofNat 64 i) with
    | none => simp [hp] at hperm
    | some p => simp [Option.mapped]
  | own _ | ownDiscard _ =>
    rw [hq] at hperm
    rw [hperm]; rfl

theorem mtPtsToUninit_va_bound {Extra : Nat → Iris.GFunctor}
    {addr : BitVec 64} {len : Nat} (hpos : 0 < len) :
    mtPtsToUninit (Extra := Extra) addr len ⊢
      (⌜addr.toNat + len ≤ USER_VA_LIMIT⌝ : MtIPropFor Extra) := by
  refine (mtOwnFrag_valid_dataMem _).trans (pure_mono fun ⟨m, hva, hd⟩ => ?_)
  have hlen : len ≤ 2 ^ 64 := by
    by_cases h : len ≤ 2 ^ 64
    · exact h
    · exfalso
      have hcell : (fragPtsToUninit addr len).dataMem 0#64 = some .invalid := by
        simp only [fragPtsToUninit, h, ↓reduceIte, BEq.rfl]
      exact hd 0#64 _ hcell
  refine va_bound_of_userVaMappedCore (Nat.le_refl _) hva hpos hlen fun i hi => ?_
  have hsub : (addr + BitVec.ofNat 64 i - addr).toNat = i := by
    rw [BitVec.add_comm addr, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi hlen)]
  have hidx : (addr + BitVec.ofNat 64 i - addr).toNat < len := by rw [hsub]; exact hi
  have hcell : (fragPtsToUninit addr len).dataMem (addr + BitVec.ofNat 64 i) =
      some (.inl (.excl (DiscreteVal.mk .uninit))) := by
    simp only [fragPtsToUninit, hlen, hidx, ↓reduceIte]
  rcases hd (addr + BitVec.ofNat 64 i) _ hcell with ⟨hperm, _⟩
  rw [hperm]; rfl

theorem mtPtsTo_persist {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : AtomSep.Dfrac) (bs : List (BitVec 8)) :
    mtPtsTo (Extra := Extra) addr dq bs ⊢ |==> mtPtsTo (Extra := Extra) addr .discarded bs := by
  refine mtOwnFrag_update_dataMem rfl rfl rfl rfl rfl rfl rfl rfl fun m bf hd a c hc => ?_
  change ((fragPtsTo addr .discard bs).dataMem a • bf a) = some c at hc
  by_cases hlen : bs.length ≤ 2 ^ 64
  · by_cases hidx : (a - addr).toNat < bs.length
    · let b := bs[(a - addr).toNat]'hidx
      have hfrag1 : (fragPtsTo addr (mtDfracToIris dq) bs).dataMem a =
          some (.inr (mtDfracToIris dq, Iris.toAgree (DiscreteVal.mk b))) := by
        simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte, b]
      have hfrag2 : (fragPtsTo addr .discard bs).dataMem a =
          some (.inr (.discard, Iris.toAgree (DiscreteVal.mk b))) := by
        simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte, b]
      rw [hfrag2] at hc
      cases hbf : bf a with
      | none =>
        rw [hbf] at hc; cases hc
        have horig := hd a _ (by change (fragPtsTo addr (mtDfracToIris dq) bs).dataMem a • bf a = _; rw [hfrag1, hbf]; rfl)
        rcases horig with ⟨_, b', hb', hnlf, hr8, hperm⟩
        refine ⟨Iris.DFrac.valid_discard, b', hb', hnlf, hr8, ?_⟩
        cases hq : mtDfracToIris dq with
        | discard => rw [hq] at hperm; exact hperm
        | own _ | ownDiscard _ =>
          rw [hq] at hperm
          change m.perm a = some Perm.rw at hperm
          change (m.perm a).r = true
          rw [hperm]; rfl
      | some cbf =>
        rw [hbf] at hc
        cases cbf with
        | invalid =>
          exfalso
          exact hd a .invalid (by change (fragPtsTo addr (mtDfracToIris dq) bs).dataMem a • bf a = _; rw [hfrag1, hbf]; rfl)
        | inl e =>
          exfalso
          exact hd a .invalid (by change (fragPtsTo addr (mtDfracToIris dq) bs).dataMem a • bf a = _; rw [hfrag1, hbf]; rfl)
        | inr p =>
          rcases p with ⟨dqf, agf⟩
          have horig := hd a (.inr (mtDfracToIris dq • dqf, Iris.toAgree (DiscreteVal.mk b) • agf)) (by
            change (fragPtsTo addr (mtDfracToIris dq) bs).dataMem a • bf a = _
            rw [hfrag1, hbf]; rfl)
          injection hc with hc_eq; subst hc_eq
          rcases horig with ⟨hvdq, b', hb', hnlf, hr8, hperm⟩
          have hvd2 : ✓ (Iris.DFrac.discard • dqf) := by
            cases dqf with
            | discard => exact Iris.DFrac.valid_discard
            | own q =>
              rw [Iris.ORA.comm, Iris.DFrac.valid_own_op_discard]
              exact Iris.DFrac.valid_op_own hvdq
            | ownDiscard q =>
              have hlt : q.val < 1 := by
                cases hq : mtDfracToIris dq with
                | discard => rw [hq] at hvdq; exact hvdq
                | own q1 =>
                  rw [hq] at hvdq
                  have hsum : q1.val + q.val < 1 := hvdq
                  have hpos : 0 < q1.val := q1.2
                  grind
                | ownDiscard q1 =>
                  rw [hq] at hvdq
                  have hsum : q1.val + q.val < 1 := hvdq
                  have hpos : 0 < q1.val := q1.2
                  grind
              exact hlt
          refine ⟨hvd2, b', hb', hnlf, hr8, ?_⟩
          cases dqf with
          | discard =>
            cases hq : mtDfracToIris dq with
            | discard => rw [hq] at hperm; exact hperm
            | own _ | ownDiscard _ =>
              rw [hq] at hperm
              change m.perm a = some Perm.rw at hperm
              change (m.perm a).r = true
              rw [hperm]; rfl
          | own _ | ownDiscard _ =>
            cases hq : mtDfracToIris dq <;> rw [hq] at hperm <;> exact hperm
    · have h1 : (fragPtsTo addr (mtDfracToIris dq) bs).dataMem a = none := by
        simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte]
      have h2 : (fragPtsTo addr .discard bs).dataMem a = none := by
        simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte]
      rw [h2] at hc; exact hd a c (by change (fragPtsTo addr (mtDfracToIris dq) bs).dataMem a • bf a = _; rw [h1]; exact hc)
  · have h1 : (fragPtsTo addr (mtDfracToIris dq) bs).dataMem a = (fragPtsTo addr .discard bs).dataMem a := by
      simp only [fragPtsTo, hlen, ↓reduceIte]
    exact hd a c (by change (fragPtsTo addr (mtDfracToIris dq) bs).dataMem a • bf a = _; rw [h1]; exact hc)

theorem mtPtsTo_uninit_of_full {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (bs : List (BitVec 8)) :
    mtPtsTo (Extra := Extra) addr .full bs ⊢ |==> mtPtsToUninit (Extra := Extra) addr bs.length := by
  refine mtOwnFrag_update_dataMem rfl rfl rfl rfl rfl rfl rfl rfl fun m bf hd a c hc => ?_
  change ((fragPtsToUninit addr bs.length).dataMem a • bf a) = some c at hc
  by_cases hlen : bs.length ≤ 2 ^ 64
  · by_cases hidx : (a - addr).toNat < bs.length
    · let b := bs[(a - addr).toNat]'hidx
      have hfrag1 : (fragPtsTo addr (mtDfracToIris .full) bs).dataMem a =
          some (.inr (.own 1, Iris.toAgree (DiscreteVal.mk b))) := by
        simp only [fragPtsTo, mtDfracToIris, hlen, hidx, ↓reduceIte, ↓reduceDIte, b]
        rfl
      have hfrag2 : (fragPtsToUninit addr bs.length).dataMem a =
          some (.inl (.excl (DiscreteVal.mk .uninit))) := by
        simp only [fragPtsToUninit, hlen, hidx, ↓reduceIte]
      have hcell : ∀ c0,
          Iris.ORA.op (some (.inr (.own 1, Iris.toAgree (DiscreteVal.mk b)) : DataCellUR)) (bf a) = some c0 →
          DataCellRel m a c0 := fun c0 hc0 =>
        hd a c0 (by change (fragPtsTo addr (mtDfracToIris .full) bs).dataMem a • bf a = some c0; rw [hfrag1]; exact hc0)
      obtain ⟨hbfa, hperm, hnlf, _⟩ := dataCellRel_op_own_one_frame_none hcell
      rw [hfrag2, hbfa] at hc
      injection hc with hc_eq; subst hc_eq
      exact ⟨hperm, hnlf⟩
    · have h1 : (fragPtsTo addr (mtDfracToIris .full) bs).dataMem a = none := by
        simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte]
      have h2 : (fragPtsToUninit addr bs.length).dataMem a = none := by
        simp only [fragPtsToUninit, hlen, hidx, ↓reduceIte]
      rw [h2] at hc; exact hd a c (by change (fragPtsTo addr (mtDfracToIris .full) bs).dataMem a • bf a = _; rw [h1]; exact hc)
  · exfalso
    have hbad : (fragPtsTo addr (mtDfracToIris .full) bs).dataMem 0#64 = some (.inr (.discard, badAgreeByte)) := by
      simp only [fragPtsTo, hlen, ↓reduceIte, BEq.rfl]
    cases hbf0 : bf 0#64 with
    | none =>
      rcases hd 0#64 _ (by change (fragPtsTo addr (mtDfracToIris .full) bs).dataMem 0#64 • bf 0#64 = _; rw [hbad, hbf0]; rfl) with ⟨_, b', hb', _, _, _⟩
      exact badAgreeByte_not_toAgree b' hb'
    | some c0 =>
      cases c0 with
      | invalid =>
        exact hd 0#64 .invalid (by change (fragPtsTo addr (mtDfracToIris .full) bs).dataMem 0#64 • bf 0#64 = _; rw [hbad, hbf0]; rfl)
      | inl e =>
        exact hd 0#64 .invalid (by change (fragPtsTo addr (mtDfracToIris .full) bs).dataMem 0#64 • bf 0#64 = _; rw [hbad, hbf0]; rfl)
      | inr p =>
        rcases hd 0#64 _ (by change (fragPtsTo addr (mtDfracToIris .full) bs).dataMem 0#64 • bf 0#64 = _; rw [hbad, hbf0]; rfl) with ⟨_, b', hb', _, _, _⟩
        exact badAgreeByte_not_valid (Iris.ORA.valid_op_left (hb' ▸ Iris.Agree.toAgree_valid))

theorem mtPtsTo_discarded_pers {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (bs : List (BitVec 8)) :
    Iris.BI.Persistent (mtPtsTo (Extra := Extra) addr .discarded bs) := by
  have hcore_f : Iris.ORA.core (fragPtsTo addr .discard bs) = fragPtsTo addr .discard bs := by
    apply AtomSep.MachineFragCore.ext <;> try rfl
    funext a
    change Iris.ORA.core ((fragPtsTo addr .discard bs).dataMem a) = (fragPtsTo addr .discard bs).dataMem a
    by_cases hlen : bs.length ≤ 2 ^ 64
    · by_cases hidx : (a - addr).toNat < bs.length
      · have hval : (fragPtsTo addr .discard bs).dataMem a =
            some (.inr (.discard, Iris.toAgree (DiscreteVal.mk (bs[(a - addr).toNat]'hidx)))) := by
          simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte]
        rw [hval]; rfl
      · have hval : (fragPtsTo addr .discard bs).dataMem a = none := by
          simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte]
        rw [hval]; rfl
    · by_cases ha0 : a = 0#64
      · subst ha0
        have hval : (fragPtsTo addr .discard bs).dataMem 0#64 = some (.inr (.discard, badAgreeByte)) := by
          simp only [fragPtsTo, hlen, ↓reduceIte, BEq.rfl]
        rw [hval]; rfl
      · have hval : (fragPtsTo addr .discard bs).dataMem a = none := by
          simp only [fragPtsTo, hlen, beq_eq_false_iff_ne.mpr ha0, Bool.false_eq_true, ↓reduceIte]
        rw [hval]; rfl
  haveI : Iris.ORA.CoreId (atTid mainTid (fragPtsTo addr .discard bs)) :=
    ⟨by change some (Iris.ORA.core (atTid mainTid (fragPtsTo addr .discard bs))) = some _; rw [← atTid_core, hcore_f]⟩
  exact ⟨(ownMtFrag_coreId_pers (Extra := Extra) (atTid mainTid (fragPtsTo addr .discard bs))).trans
    intuitionistically_into_persistently.mp⟩

/-- `{Extra}`-polymorphic `AtomSep.IPM.IpmLogic` instance on `MtIPropFor Extra`. -/
@[expose, implicit_reducible] def mtIpmLogic (Extra : Nat → Iris.GFunctor) :
    AtomSep.IPM.IpmLogic (MtIPropFor Extra) where
  Entails := BIBase.Entails
  emp := BIBase.emp
  pure := BIBase.pure
  sepConj := BIBase.sep
  sepImp := BIBase.wand
  sepAnd := BIBase.and
  sepOr := BIBase.or
  pers := BIBase.intuitionistically
  bupd := Iris.BUpd.bupd
  sepExistsT := fun Φ => BIBase.exists Φ
  sepForallT := fun Φ => BIBase.forall Φ
  Persistent := fun P => Iris.BI.Persistent P
  ptsTo := mtPtsTo (Extra := Extra)
  ptsToUninit := mtPtsToUninit (Extra := Extra)
  entails_refl := fun _ => .rfl
  entails_trans := fun h1 h2 => h1.trans h2
  entails_antisymm := fun h1 h2 => mtIProp_antisymm h1 h2
  sepConj_assoc := fun _ _ _ => mtIProp_eq_of_equiv sep_assoc
  sepConj_comm := fun _ _ => mtIProp_eq_of_equiv sep_comm
  emp_sepConj := fun _ => mtIProp_eq_of_equiv emp_sep
  sepConj_mono := fun h1 h2 => sep_mono h1 h2
  sepConj_elim_left := fun _ _ => sep_elim_left
  pure_true := mtIProp_eq_of_equiv ⟨affine, pure_intro trivial⟩
  pure_intro := fun h => pure_intro h
  pure_elim := fun h => pure_elim' fun hφ => affine.trans (h hφ)
  pure_sepConj_elim_left := fun h => mtU_sep_pure_elim_l h
  pure_sepConj_intro_left := fun hφ hPQ => mtU_sep_pure_intro_l hφ hPQ
  assert_pure_left := fun h =>
    (and_intro h .rfl).trans persistent_and_sep.mp
  sepImp_intro := fun h => wand_intro h
  sepImp_elim := fun h => wand_elim h
  sepAnd_intro := fun h1 h2 => and_intro h1 h2
  sepAnd_elim_left := fun _ _ => and_elim_l
  sepAnd_elim_right := fun _ _ => and_elim_r
  sepOr_intro_left := fun _ _ => or_intro_l
  sepOr_intro_right := fun _ _ => or_intro_r
  sepOr_elim := fun h1 h2 => or_elim h1 h2
  sepOr_sepConj_left := fun _ _ _ => mtIProp_eq_of_equiv sep_or_right
  sepOr_sepConj_right := fun _ _ _ => mtIProp_eq_of_equiv sep_or_left
  sepExistsT_intro := fun _ x => exists_intro x
  sepExistsT_elim := fun h => exists_elim h
  sepExistsT_sepConj_left := fun _ _ => mtIProp_eq_of_equiv sep_exists_right
  sepForallT_intro := fun h => forall_intro h
  sepForallT_elim := fun _ x => forall_elim x
  pers_elim := fun _ => intuitionistically_elim
  pers_mono := fun h => intuitionistically_mono h
  pers_idem := fun _ => mtIProp_eq_of_equiv intuitionistically_idem
  pers_emp := mtIProp_eq_of_equiv intuitionistically_emp
  pers_pure := fun _ => mtIProp_eq_of_equiv ⟨intuitionistically_elim, intuitionistically_intro .rfl⟩
  pers_sepConj := fun _ _ => mtIProp_eq_of_equiv intuitionistically_sep
  pers_dup_box := fun _ =>
    mtIProp_eq_of_equiv ⟨persistent_sep_dup_mp, sep_elim_left⟩
  pers_eq_self := fun P _ =>
    mtIProp_eq_of_equiv ⟨intuitionistically_elim, intuitionistically_intro (PROP := MtIPropFor Extra) (P := P) .rfl⟩
  persistent_of_pers_eq := fun P hEq => by
    refine ⟨?_⟩
    have h : (P : MtIPropFor Extra) ⊢ BIBase.intuitionistically P := by
      simp [hEq]
    exact h.trans (intuitionistically_into_persistently (PROP := MtIPropFor Extra)).mp
  bupd_intro := fun _ => Iris.BIUpdate.intro
  bupd_mono := fun h => Iris.BIUpdate.mono h
  bupd_idemp := fun _ => Iris.BIUpdate.trans
  bupd_frame_r := fun _ _ => Iris.bupd_frame_right
  bupd_sepConj := fun _ _ => Iris.bupd_sep
  ptsTo_nil := fun addr dq => by
    dsimp only [mtPtsTo]
    rw [fragPtsTo_nil, atTid_unit, ownMtFrag_unit]
  ptsTo_append := fun {addr dq bs1 bs2} h => by
    dsimp only [mtPtsTo]
    rw [fragPtsTo_append h, atTid_op, ownMtFrag_op]
  ptsTo_length_le := fun addr dq bs => mtPtsTo_length_le addr dq bs
  ptsToUninit_zero := fun addr => by
    dsimp only [mtPtsToUninit]
    rw [fragPtsToUninit_zero, atTid_unit, ownMtFrag_unit]
  ptsToUninit_add := fun {addr n m} h => by
    dsimp only [mtPtsToUninit]
    rw [fragPtsToUninit_add h, atTid_op, ownMtFrag_op]
  ptsToUninit_length_le := fun addr n => mtPtsToUninit_length_le addr n
  vaLimit := USER_VA_LIMIT
  vaLimit_lt := by decide
  ptsTo_va_bound := fun hne => mtPtsTo_va_bound hne
  ptsToUninit_va_bound := fun hpos => mtPtsToUninit_va_bound hpos
  ptsTo_uninit_of_full := fun addr bs => mtPtsTo_uninit_of_full addr bs
  ptsTo_persist := fun addr dq bs => mtPtsTo_persist addr dq bs
  ptsTo_discarded_pers := fun addr bs => mtPtsTo_discarded_pers addr bs

/-- `{Extra}`-polymorphic `V4ConcLogic` instance on `MtIPropFor Extra` backed directly by
    `MtInvariants` (`later`, `fupd`, `inv`, `Timeless`, `mtU_loeb`), allowing `wpFnConc` to run
    directly over custom `Extra : Nat → Iris.GFunctor` ghost state. -/
@[expose] def mtV4ConcLogic (Extra : Nat → Iris.GFunctor) :
    V4ConcLogic (MtIPropFor Extra) (mtIpmLogic Extra) where
  Mask := CoPset
  Namespace := AtomSep.MtIris.Namespace
  nsMask := AtomSep.MtIris.Namespace.mask
  maskTop := ⊤
  maskEmpty := ∅
  maskSub := fun E1 E2 => E1 ⊆ E2
  maskDiff := fun E1 E2 => E1 \ E2
  later := BIBase.later
  fupd := AtomSep.MtIris.fupd
  inv := AtomSep.MtIris.inv
  IsTimeless := fun P => Iris.BI.Timeless P
  IsObjective := fun _ => True
  later_intro := fun {_} => later_intro
  later_mono := fun h => later_mono h
  later_sep := fun {_ _} => later_sep.mpr
  loeb := fun h => mtU_loeb h
  fupd_intro := fun {_ _} => AtomSep.MtIris.fupd_intro
  fupd_mono := fun h => AtomSep.MtIris.fupd_mono h
  fupd_trans := fun {_ _ _ _} => AtomSep.MtIris.fupd_trans
  fupd_frame_r := fun {_ _ _ _} => AtomSep.MtIris.fupd_frame_r
  bupd_fupd := fun {_ _} => AtomSep.MtIris.bupd_fupd
  inv_pers := fun N I => ⟨(AtomSep.MtIris.inv_pers N I).trans intuitionistically_into_persistently.mp⟩
  inv_alloc := fun N E I _ => AtomSep.MtIris.inv_alloc_ns N E I
  inv_acc := fun N E h I _ => AtomSep.MtIris.inv_acc N E h I
  timeless_inv_acc := fun N E h I _ hT => @AtomSep.MtIris.inv_acc_timeless Extra N E h I hT

@[simp] theorem mtV4ConcLogic_maskTop (Extra : Nat → Iris.GFunctor) :
    (mtV4ConcLogic Extra).maskTop = (⊤ : CoPset) := rfl
@[simp] theorem mtV4ConcLogic_maskEmpty (Extra : Nat → Iris.GFunctor) :
    (mtV4ConcLogic Extra).maskEmpty = (∅ : CoPset) := rfl
@[simp] theorem mtV4ConcLogic_nsMask (Extra : Nat → Iris.GFunctor) (N : AtomSep.MtIris.Namespace) :
    (mtV4ConcLogic Extra).nsMask N = N.mask := rfl
@[simp] theorem mtV4ConcLogic_inv (Extra : Nat → Iris.GFunctor) (N : CoPset) (I : MtIPropFor Extra) :
    (mtV4ConcLogic Extra).inv N I = AtomSep.MtIris.inv N I := rfl
@[simp] theorem mtV4ConcLogic_fupd (Extra : Nat → Iris.GFunctor) (E1 E2 : CoPset) (P : MtIPropFor Extra) :
    (mtV4ConcLogic Extra).fupd E1 E2 P = AtomSep.MtIris.fupd E1 E2 P := rfl

/-- Later-credit non-timeless invariant opening directly on `mtV4ConcLogic Extra`: strips `▷`
    from any (possibly non-timeless) invariant `inv N I` by consuming `£ 1`. -/
theorem mtV4ConcLogic_inv_acc_lc {Extra : Nat → Iris.GFunctor}
    (N E : CoPset) (hsub : N ⊆ E) (I : MtIPropFor Extra) :
    (mtIpmLogic Extra).Entails
      ((mtIpmLogic Extra).sepConj ((mtV4ConcLogic Extra).inv N I) (Iris.LaterCredits.lc 1))
      ((mtV4ConcLogic Extra).fupd E ((mtV4ConcLogic Extra).maskDiff E N)
        ((mtIpmLogic Extra).sepConj I
          ((mtIpmLogic Extra).sepImp I
            ((mtV4ConcLogic Extra).fupd ((mtV4ConcLogic Extra).maskDiff E N) E (mtIpmLogic Extra).emp)))) :=
  AtomSep.MtIris.inv_acc_lc N E hsub I

end
end ProofLib.Arm64.V4
