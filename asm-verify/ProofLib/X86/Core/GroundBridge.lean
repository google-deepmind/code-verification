/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Core.ModelEffects
public import ProofLib.Core.GroundDefs
public import ProofLib.Core.GroundBridgeCore
import Iris.BI.DerivedLaws

/-!
# x86-64 Ground Partial-Heap Bridge & Traced Adequacy (`ProofLib.X86.Core.GroundBridge`)

- **Layer / Role**: Internal engine model (`ProofLib.X86:Proof`, imported privately by
  `ProofLib.X86.Logic.Core`, zero `Arm64` imports).
- **Purpose**: Bridges byte-granular ground partial heaps (`AtomSep.GroundCell`,
  `AtomSep.GroundHeap`) to the x86-64 step-indexed camera `X86WorldUR`, directly reusing the
  ISA-neutral `DataCellUR` and `.authNatMap` ghost constructions from
  `ProofLib.Core.GroundBridgeCore`:
  1. `NoStopUPred`: assertions independent of the stop-predicate/effect-trace camera.
  2. Exact embedding `groundPhysFrag` / `groundWorld` and projection `extractGroundHeap`,
     with composition, disjointness, and sub-heap extraction lemmas.
  3. Exact (`GroundHoldsExactRaw`) and state-indexed (`GroundHoldsAtRaw`) holding predicates
     with introduction, peeling (`peel_ownM`, `peel_fragPtsToUninit`, `peel_fsBase`,
     `peel_gsBase`), and framing rules.
  4. `ground_reachesEff_stop_adequacy`: lifts an `X86.Model.ReachesEffRaw` derivation over
     `X86.stepEffects` directly into `X86.StepReachesTrace`, preserving any disjoint caller
     ground heap `h_frame` and extracting `AsmCore.ctTrace? eff = some ctPost`.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace X86.GroundBridge

open Iris AsmCore X86 X86.World X86.Model
open AtomSep (DiscreteVal GroundCell GroundHeap GhostUR GhostSchemaRaw GhostSlotCMRA
  DataCellUR DataCellRel CodeCellUR ExclOptRel DfracAgreeOptRel
  StopPredCore StopTraceViewRelCore SafeRunTraceEffCore SafeRunTraceEffHistCore
  addHorizonCore traceEffectsCore
  groundCellToDataCell groundGhostUR groundGhostUR_validN groundGhostUR_empty
  groundGhostUR_op_of_disjoint ghostUR_validN_op_groundGhost
  groundGhostUR_singletonFrag groundGhostUR_singletonAuth
  physOfDataMem authOfGhost fragOfGhost agreeValOpt agreeValOpt_toAgree
  agreeValOpt_eq_some_iff agreeValOpt_of_validN agree_eq_of_op_eq_toAgree)

/-! ## 1. Camera Helpers & `NoStopUPred` -/

private local instance instAssocCMRA {M : Type _} [CMRA M] :
    Std.Associative (ORA.op (α := M)) :=
  ⟨fun _ _ _ => ORA.assoc.symm⟩

private local instance instCommCMRA {M : Type _} [CMRA M] :
    Std.Commutative (ORA.op (α := M)) :=
  ⟨fun _ _ => ORA.comm⟩

private theorem ucmra_unit_right_id {M : Type _} [UCMRA M] {x : M} :
    x • UORA.unit = x :=
  ORA.comm.trans UORA.unit_left_id

private theorem opt_none_op_id {α : Type} [CMRA α] (x : Option α) :
    (none : Option α) • x = x := by cases x <;> rfl

private theorem opt_op_none_id {α : Type} [CMRA α] (x : Option α) :
    x • (none : Option α) = x := by cases x <;> rfl

private theorem dfrac_not_valid_op_own_one (dq : DFrac) :
    ¬ ✓ (dq • DFrac.own 1) := by
  cases dq with
  | own q =>
    intro hv
    have hle : q.val + (1 : Qp).val ≤ 1 := hv
    have hpos : 0 < q.val := q.property
    have h1 : (1 : Qp).val = 1 := rfl
    grind
  | discard =>
    intro hv
    have hlt : (1 : Qp).val < 1 := hv
    have h1 : (1 : Qp).val = 1 := rfl
    grind
  | ownDiscard q =>
    intro hv
    have hlt : q.val + (1 : Qp).val < 1 := hv
    have hpos : 0 < q.val := q.property
    have h1 : (1 : Qp).val = 1 := rfl
    grind

private theorem dfrac_not_validN_op_own_one (dq : DFrac) :
    ¬ ✓{0} (dq • DFrac.own 1) := fun hv =>
  dfrac_not_valid_op_own_one dq (ORA.Discrete.discrete_valid hv)

private theorem dfrac_not_validN_own_one_op (dq : DFrac) :
    ¬ ✓{0} (DFrac.own 1 • dq) := fun hv =>
  dfrac_not_validN_op_own_one dq (ORA.comm (x := DFrac.own 1) (y := dq) ▸ hv)

/-- Strip the stop-trace / effect-trace camera component to `UORA.unit`. -/
@[expose] def stripStop (w : X86WorldUR) : X86WorldUR :=
  (w.1, ((UORA.unit : X86StopTraceUR), w.2.2))

theorem stripStop_validN {n : Nat} {w : X86WorldUR} (hv : ✓{n} w) : ✓{n} (stripStop w) :=
  ⟨hv.1, UORA.unit_valid.validN, hv.2.2⟩

theorem stripStop_op (a b : X86WorldUR) : stripStop (a • b) = stripStop a • stripStop b :=
  Prod.ext rfl (Prod.ext UORA.unit_left_id.symm rfl)

theorem stripStop_dist {n : Nat} {a b : X86WorldUR} (h : a ≡{n}≡ b) : stripStop a ≡{n}≡ stripStop b :=
  ⟨h.1, OFE.Dist.rfl, h.2.2⟩

/-- Assertion `P : UPred X86WorldUR` does not depend on the stop-trace / effect-trace camera. -/
@[expose] def NoStopUPred (P : UPred X86WorldUR) : Prop :=
  ∀ (n : Nat) (w : X86WorldUR) (hv : ✓{n} w),
    P n ⟨w, hv⟩ → P n ⟨stripStop w, stripStop_validN hv⟩

namespace NoStopUPred

theorem ownM_of_strip_self {a : X86WorldUR} (ha : stripStop a = a) :
    NoStopUPred (UPred.ownM a) := by
  intro n w hv hord
  obtain ⟨z, hz⟩ := OrdIncN.ordN_incN hord
  refine IncOrd.incN_ordN ⟨stripStop z, ?_⟩
  have h1 := stripStop_dist hz
  rwa [stripStop_op, ha] at h1

theorem emp : NoStopUPred (iprop(emp) : UPred X86WorldUR) := ownM_of_strip_self rfl

theorem pure (φ : Prop) : NoStopUPred (iprop(⌜φ⌝) : UPred X86WorldUR) := fun _ _ _ h => h

theorem ownFrag (f : X86MachineFrag) : NoStopUPred (X86.World.ownFrag f) := ownM_of_strip_self rfl

theorem ownGhostSlot (s : GhostSchemaRaw) (γ : Nat) (x : GhostSlotCMRA s) :
    NoStopUPred (X86.World.ownGhostSlot s γ x) := ownM_of_strip_self rfl

theorem sep {P Q : UPred X86WorldUR} (hP : NoStopUPred P) (hQ : NoStopUPred Q) :
    NoStopUPred iprop(P ∗ Q) := by
  intro n w hv ⟨w1, w2, hw, hp, hq⟩
  have hv_op : ✓{n} (w1 • w2) := ORA.validN_of_ordN hw hv
  have hv1 : ✓{n} w1 := ORA.validN_op_left hv_op
  have hv2 : ✓{n} w2 := ORA.validN_op_right hv_op
  obtain ⟨z, hz⟩ := OrdIncN.ordN_incN hw
  refine ⟨stripStop w1, stripStop w2, ?_, hP n w1 hv1 hp, hQ n w2 hv2 hq⟩
  refine IncOrd.incN_ordN ⟨stripStop z, ?_⟩
  have h1 := stripStop_dist hz
  rwa [stripStop_op, stripStop_op] at h1

theorem and {P Q : UPred X86WorldUR} (hP : NoStopUPred P) (hQ : NoStopUPred Q) :
    NoStopUPred iprop(P ∧ Q) :=
  fun n w hv ⟨hp, hq⟩ => ⟨hP n w hv hp, hQ n w hv hq⟩

theorem or {P Q : UPred X86WorldUR} (hP : NoStopUPred P) (hQ : NoStopUPred Q) :
    NoStopUPred iprop(P ∨ Q) :=
  fun n w hv h => h.elim (fun hp => .inl (hP n w hv hp)) (fun hq => .inr (hQ n w hv hq))

theorem exists_ {α : Sort _} {Φ : α → UPred X86WorldUR} (hΦ : ∀ x, NoStopUPred (Φ x)) :
    NoStopUPred (BI.BIBase.exists Φ) := by
  intro n w hv ⟨P, ⟨x, hx⟩, hp⟩
  refine ⟨P, ⟨x, hx⟩, ?_⟩
  cases hx
  exact hΦ x n w hv hp

theorem forall_ {α : Sort _} {Φ : α → UPred X86WorldUR} (hΦ : ∀ x, NoStopUPred (Φ x)) :
    NoStopUPred (BI.BIBase.forall Φ) := by
  intro n w hv h P ⟨x, hx⟩
  have hp := h P ⟨x, hx⟩
  cases hx
  exact hΦ x n w hv hp

theorem pers {P : UPred X86WorldUR} (hP : NoStopUPred P) :
    NoStopUPred (BI.BIBase.persistently P) := by
  intro n w hv hp
  have hunit : ORA.core (UORA.unit : X86StopTraceUR) = UORA.unit :=
    Option.some.inj ((ORA.pcore_eq_core _).symm.trans UORA.pcore_unit)
  have hcore_strip : ORA.core (stripStop w) = stripStop (ORA.core w) :=
    Prod.ext rfl (Prod.ext hunit rfl)
  change P n ⟨ORA.core (stripStop w), _⟩
  simpa only [hcore_strip] using hP n (ORA.core w) (ORA.validN_core hv) hp

end NoStopUPred

/-! ## 2. Exact Embedding `GroundHeap → X86WorldUR` & Projection `extractGroundHeap` -/

/-- Pure-data `X86MachineFrag` owning only `linux.dataMem` from a ground physical map. -/
@[expose] def groundPhysFrag (phys : BitVec 64 → Option GroundCell) : X86MachineFrag :=
  ofLinux { dataMem := fun a => (phys a).map groundCellToDataCell, os := {} }

theorem groundPhysFrag_empty : groundPhysFrag (fun _ => none) = ({} : X86MachineFrag) := by
  apply X86MachineFrag.ext <;> rfl

theorem x86MachineRel_groundPhysFrag {s : X86.State} {phys : BitVec 64 → Option GroundCell}
    (hm : GroundHeap.PhysMatches phys s.mem) :
    X86MachineRel s (groundPhysFrag phys) := by
  refine ⟨trivial, trivial, trivial, trivial, trivial, ?_, (fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
    trivial, Nat.zero_le _, AtomSep.fdsRel_unit s.os.fs, Nat.zero_le _,
    trivial, trivial, trivial, trivial, AtomSep.vaSlotsRelCore_unit x86VaSlotConfig s.mem,
    trivial, trivial, trivial, trivial, (fun _ h => nomatch h), fun _ => trivial⟩
  intro a c hc
  dsimp only [groundPhysFrag, ofLinux] at hc
  cases hpa : phys a with
  | none => rw [hpa] at hc; nomatch hc
  | some gc =>
    rw [hpa] at hc
    injection hc with hceq; subst hceq
    have hg := hm a gc hpa
    cases gc with
    | rw b =>
      obtain ⟨hr, hp, hlf⟩ := hg
      exact ⟨DFrac.valid_own_one, b, rfl, hlf, hr, hp⟩
    | ro b =>
      obtain ⟨hr, hp, hlf⟩ := hg
      exact ⟨trivial, b, rfl, hlf, hr, hp⟩
    | protNone => exact hg
    | lazy => exact hg

theorem groundPhysFrag_op_of_disjoint {h1 h2 : GroundHeap} (hd : h1.Disjoint h2) :
    groundPhysFrag (h1.union h2).phys = groundPhysFrag h1.phys • groundPhysFrag h2.phys := by
  apply X86MachineFrag.ext <;> try exact (UORA.unit_left_id).symm
  apply AtomSep.LinuxMemFrag.ext <;> try exact (UORA.unit_left_id).symm
  funext a
  change ((h1.union h2).phys a).map groundCellToDataCell =
    ((h1.phys a).map groundCellToDataCell) • ((h2.phys a).map groundCellToDataCell)
  dsimp only [GroundHeap.union]
  rcases hd.1 a with h1n | h2n | ⟨b, h1ro, h2ro⟩
  · rw [h1n]; cases h2.phys a <;> rfl
  · rw [h2n]; cases h1.phys a <;> rfl
  · rw [h1ro, h2ro]
    change some (Csum.inr (DFrac.discard, toAgree (DiscreteVal.mk b))) =
      some (Csum.inr (DFrac.discard • DFrac.discard,
        toAgree (DiscreteVal.mk b) • toAgree (DiscreteVal.mk b)))
    rw [Agree.idemp]; rfl

theorem groundPhysFrag_fragPtsTo_full (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64) :
    groundPhysFrag (fun a =>
      if h : (a - addr).toNat < bs.length then some (.rw (bs[(a - addr).toNat]'h)) else none) =
      fragPtsTo addr (.own 1) bs := by
  apply X86MachineFrag.ext <;> try rfl
  apply AtomSep.LinuxMemFrag.ext <;> try rfl
  funext a
  dsimp only [groundPhysFrag, fragPtsTo, ofLinux, AtomSep.LinuxMemFrag.fragPtsTo]
  simp only [hlen, ↓reduceIte]
  split <;> rfl

theorem groundPhysFrag_fragPtsTo_discarded (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64) :
    groundPhysFrag (fun a =>
      if h : (a - addr).toNat < bs.length then some (.ro (bs[(a - addr).toNat]'h)) else none) =
      fragPtsTo addr .discard bs := by
  apply X86MachineFrag.ext <;> try rfl
  apply AtomSep.LinuxMemFrag.ext <;> try rfl
  funext a
  dsimp only [groundPhysFrag, fragPtsTo, ofLinux, AtomSep.LinuxMemFrag.fragPtsTo]
  simp only [hlen, ↓reduceIte]
  split <;> rfl

theorem groundPhysFrag_fragProtNone (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
    groundPhysFrag (fun a => if (a - addr).toNat < len then some .protNone else none) =
      ofLinux (AtomSep.LinuxMemFrag.fragProtNone addr len) := by
  apply X86MachineFrag.ext <;> try rfl
  apply AtomSep.LinuxMemFrag.ext <;> try rfl
  funext a
  dsimp only [groundPhysFrag, ofLinux, AtomSep.LinuxMemFrag.fragProtNone]
  simp only [hlen, ↓reduceIte]
  split <;> rfl

theorem groundPhysFrag_fragLazyFree (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
    groundPhysFrag (fun a => if (a - addr).toNat < len then some .lazy else none) =
      ofLinux (AtomSep.LinuxMemFrag.fragLazyFree addr len) := by
  apply X86MachineFrag.ext <;> try rfl
  apply AtomSep.LinuxMemFrag.ext <;> try rfl
  funext a
  dsimp only [groundPhysFrag, ofLinux, AtomSep.LinuxMemFrag.fragLazyFree]
  simp only [hlen, ↓reduceIte]
  split <;> rfl

/-- Embed a valid `GroundHeap` into `X86WorldUR`. -/
@[expose] noncomputable def groundWorld (h : GroundHeap) (hv : h.GhostValid) : X86WorldUR :=
  (◯V (groundPhysFrag h.phys), ((UORA.unit : X86StopTraceUR), groundGhostUR h hv))

theorem groundWorld_empty :
    groundWorld GroundHeap.empty GroundHeap.empty_ghostValid = UORA.unit := by
  refine Prod.ext ?_ (Prod.ext rfl groundGhostUR_empty)
  change (◯V (groundPhysFrag (fun _ => none)) : X86MachineUR) = ◯V ({} : X86MachineFrag)
  rw [groundPhysFrag_empty]

theorem groundWorld_op_of_disjoint {h1 h2 : GroundHeap}
    (hd : h1.Disjoint h2) (hv1 : h1.GhostValid) (hv2 : h2.GhostValid) :
    groundWorld (h1.union h2) (GroundHeap.ghostValid_union hd hv1 hv2) =
      groundWorld h1 hv1 • groundWorld h2 hv2 := by
  refine Prod.ext ?_ (Prod.ext (UORA.unit_left_id.symm) (groundGhostUR_op_of_disjoint hd hv1 hv2))
  change (◯V (groundPhysFrag (h1.union h2).phys) : X86MachineUR) =
    ◯V (groundPhysFrag h1.phys • groundPhysFrag h2.phys)
  rw [groundPhysFrag_op_of_disjoint hd]

theorem x86WorldUR_validN_of_rel_ghost {s : X86.State} {f : X86MachineFrag} {g : GhostUR}
    (hva : X86UserVaMapped s.mem) (hsig : X86SigStateInv s)
    (hrel : X86MachineRel s f) (hg : ✓{0} g) :
    ✓{0} ((◯V f, ((UORA.unit : X86StopTraceUR), g)) : X86WorldUR) :=
  ⟨⟨⟨s⟩, hva, hsig, hrel⟩, UORA.unit_valid.validN, hg⟩

theorem groundWorld_validN_of_matches {s : X86.State} {h : GroundHeap}
    (hva : X86UserVaMapped s.mem) (hsig : X86SigStateInv s) (hm : h.Matches s.mem) :
    ✓{0} (groundWorld h hm.2) :=
  x86WorldUR_validN_of_rel_ghost hva hsig (x86MachineRel_groundPhysFrag hm.1)
    (groundGhostUR_validN h hm.2)

/-- Extract a `GroundHeap` from a concrete `(m, f, g)` triple. -/
@[expose] noncomputable def extractGroundHeap (m : X86.Memory) (f : X86MachineFrag) (g : GhostUR) :
    GroundHeap where
  phys := physOfDataMem m f.linux.dataMem
  auth := authOfGhost g
  frag := fragOfGhost g

theorem physOfDataMem_matches {s : X86.State} {f : X86MachineFrag} (hrel : X86MachineRel s f) :
    GroundHeap.PhysMatches (physOfDataMem s.mem f.linux.dataMem) s.mem := by
  intro a c hc
  dsimp only [physOfDataMem] at hc
  cases hdm : f.linux.dataMem a with
  | none => rw [hdm] at hc; nomatch hc
  | some cell =>
    rw [hdm] at hc
    have hcell := hrel.2.2.2.2.2.1 a cell hdm
    rcases cell with (⟨⟨tag⟩⟩ | _) | ⟨dq, ag⟩ | _
    · cases tag with
      | uninit => injection hc with heq; subst heq; exact ⟨rfl, hcell.1, hcell.2⟩
      | protNone => injection hc with heq; subst heq; exact hcell
      | protNoneZero => injection hc with heq; subst heq; exact ⟨hcell.1, hcell.2.2⟩
      | lazyFree => injection hc with heq; subst heq; exact hcell
    · nomatch hc
    · obtain ⟨_, b, _, hnlf, hr8, hperm⟩ := hcell
      cases dq with
      | own q =>
        dsimp only at hc
        split at hc
        · injection hc with heq; subst heq; exact ⟨rfl, hperm, hnlf⟩
        · injection hc with heq; subst heq; exact ⟨rfl, by rw [hperm]; rfl, hnlf⟩
      | discard => injection hc with heq; subst heq; exact ⟨rfl, hperm, hnlf⟩
      | ownDiscard _ => injection hc with heq; subst heq; exact ⟨rfl, by rw [hperm]; rfl, hnlf⟩
    · nomatch hc

theorem ghostOf_ghostValid {m : X86.Memory} {f : X86MachineFrag} {g : GhostUR} (hg : ✓{0} g) :
    (extractGroundHeap m f g).GhostValid :=
  AtomSep.ghostOf_ghostValid_core (Regs := Unit) (m := m) (f := {}) hg

theorem extractGroundHeap_matches {s : X86.State} {f : X86MachineFrag} {g : GhostUR}
    (hrel : X86MachineRel s f) (hg : ✓{0} g) :
    (extractGroundHeap s.mem f g).Matches s.mem :=
  ⟨physOfDataMem_matches hrel, ghostOf_ghostValid hg⟩

theorem extractGroundHeap_groundWorld {m : X86.Memory} {h : GroundHeap}
    (hm : h.Matches m) :
    extractGroundHeap m (groundPhysFrag h.phys) (groundGhostUR h hm.2) = h :=
  AtomSep.extractGroundHeapCore_groundWorld (Regs := Unit) hm

/-! ## 3. Composition, Frozen Pool, & Disjointness Lemmas -/

theorem x86MachineRel_op_groundPhys {s : X86.State} {f : X86MachineFrag}
    {phys : BitVec 64 → Option GroundCell}
    (hrel : X86MachineRel s f)
    (hm : GroundHeap.PhysMatches phys s.mem)
    (hdisj : ∀ a, physOfDataMem s.mem f.linux.dataMem a = none ∨ phys a = none ∨
      ∃ b, physOfDataMem s.mem f.linux.dataMem a = some (.ro b) ∧ phys a = some (.ro b)) :
    X86MachineRel s (f • groundPhysFrag phys) := by
  rcases hrel with ⟨hregs, hfs, hgs, hcpu, hmx, hdata, hcode, hanon, hbrk, hphys, hfds, hfdc,
    hstdin, hstdout, hstderr, hfsE, hva, hsa, hsas, hsm, hsp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ExclOptRel _ (f.regs • none); rwa [opt_op_none_id]
  · change DfracAgreeOptRel _ (f.fsBase • none); rwa [opt_op_none_id]
  · change ExclOptRel _ (f.gsBase • none); rwa [opt_op_none_id]
  · change CpuAgreeOptRel _ (f.cpu • none); rwa [opt_op_none_id]
  · change MxcsrCtrlAgreeOptRel _ (f.mxcsrCtrl • none); rwa [opt_op_none_id]
  · intro a c hc
    change (f.linux.dataMem a • (phys a).map groundCellToDataCell) = some c at hc
    cases hfa : f.linux.dataMem a with
    | none =>
      rw [hfa, opt_none_op_id] at hc
      exact (x86MachineRel_groundPhysFrag hm).2.2.2.2.2.1 a c hc
    | some c1 =>
      cases hpa : phys a with
      | none =>
        rw [hfa, hpa, Option.map_none, opt_op_none_id] at hc
        injection hc with heq; subst heq
        exact hdata a c1 hfa
      | some gc =>
        have hcell1 := hdata a c1 hfa
        have hgc := hm a gc hpa
        rcases hdisj a with hfn | hpn | ⟨b, hfro, hpro⟩
        · dsimp only [physOfDataMem] at hfn; rw [hfa] at hfn
          rcases c1 with (⟨⟨tag⟩⟩ | _) | ⟨dq1, ag1⟩ | _
          · cases tag <;> nomatch hfn
          · exact False.elim hcell1
          · cases dq1 with
            | own q => dsimp only at hfn; split at hfn <;> nomatch hfn
            | discard | ownDiscard _ => nomatch hfn
          · exact False.elim hcell1
        · rw [hpa] at hpn; nomatch hpn
        · rw [hpa] at hpro; injection hpro with heq; subst heq
          dsimp only [physOfDataMem] at hfro; rw [hfa] at hfro
          rw [hfa, hpa, Option.map_some] at hc
          change some (c1 • groundCellToDataCell (.ro b)) = some c at hc
          injection hc with hceq; subst hceq
          rcases c1 with (⟨⟨tag⟩⟩ | _) | ⟨dq1, ag1⟩ | _
          · cases tag <;> nomatch hfro
          · exact False.elim hcell1
          · obtain ⟨hdq1, b1, rfl, hnlf, hr8, hperm1⟩ := hcell1
            obtain ⟨hr8', _, _⟩ := hgc
            have hb_eq : b1 = b := hr8.symm.trans hr8'
            subst hb_eq
            change DataCellRel s.mem a (.inr (dq1 • .discard,
              toAgree (DiscreteVal.mk b1) • toAgree (DiscreteVal.mk b1)))
            rw [Agree.idemp]
            cases dq1 with
            | own q =>
              dsimp only at hfro
              by_cases hq1 : q.val = 1
              · simp only [hq1, ↓reduceIte] at hfro; nomatch hfro
              · have hqle : q.val ≤ 1 := hdq1
                have hqlt : q.val < 1 := by grind
                exact ⟨hqlt, b1, rfl, hnlf, hr8, hperm1⟩
            | discard => exact ⟨trivial, b1, rfl, hnlf, hr8, hperm1⟩
            | ownDiscard _ => exact ⟨hdq1, b1, rfl, hnlf, hr8, hperm1⟩
          · exact False.elim hcell1
  · intro a ag hag
    change ORA.op (f.linux.codeMem a) (none : Option CodeCellUR) = some ag at hag
    rw [opt_op_none_id] at hag; exact hcode a ag hag
  · intro a ag hag
    change ORA.op (f.linux.os.anonMem a) (none : Option (Agree (DiscreteVal Bool))) = some ag at hag
    rw [opt_op_none_id] at hag; exact hanon a ag hag
  · change ExclOptRel _ (f.linux.os.brk • none); rwa [opt_op_none_id]
  · change f.linux.os.physBudget.val + 0 ≤ s.os.physMemAvail; simpa using hphys
  · exact AtomSep.fdsRel_op_right_no_fs rfl rfl rfl rfl rfl rfl hfds
  · change f.linux.os.fdCredit.val + 0 ≤ AtomSep.freeDynamicFds s.os.fs; simpa using hfdc
  · change ExclOptRel (AtomSep.StdinViewRel s.os (f.linux.os.stdout • none)) (f.linux.os.stdin • none)
    rw [opt_op_none_id, opt_op_none_id]; exact hstdin
  · change ExclOptRel (AtomSep.StdoutViewRel s.os (f.linux.os.stderr • none)) (f.linux.os.stdout • none)
    rw [opt_op_none_id, opt_op_none_id]; exact hstdout
  · change ExclOptRel (AtomSep.StderrViewRel s.os) (f.linux.os.stderr • none); rwa [opt_op_none_id]
  · change AtomSep.DfracAgreePredOptRel _ (f.linux.os.fsEntries • none); rwa [opt_op_none_id]
  · change AtomSep.VaSlotsRelCore x86VaSlotConfig s.mem (f.linux.os.vaSlots • UORA.unit); rwa [ucmra_unit_right_id]
  · change ExclOptRel _ (f.linux.os.sigActions • (none : Option _)); rwa [opt_op_none_id]
  · change ExclOptRel _ (f.linux.os.sigAltStack • (none : Option _)); rwa [opt_op_none_id]
  · change ExclOptRel _ (f.linux.os.sigMask • (none : Option _)); rwa [opt_op_none_id]
  · refine ⟨by change ExclOptRel _ (f.linux.os.sigPending • (none : Option _)); rw [opt_op_none_id]; exact hsp.1,
      fun ag hag => ?_, fun p => ?_⟩
    · change ORA.op f.linux.os.oomMode (none : Option (Agree (DiscreteVal Bool))) = some ag at hag
      rw [opt_op_none_id] at hag; exact hsp.2.1 ag hag
    · change AtomSep.MappedPageOptRel s.mem p (f.linux.os.mappedPages p • (none : Option _))
      rw [opt_op_none_id]; exact hsp.2.2 p

theorem x86MachineRel_op_frozenMemPool {s : X86.State} {f : X86MachineFrag}
    {frozenDom : BitVec 64 → Bool}
    (hrel : X86MachineRel s f)
    (hfrozen : ∀ a, frozenDom a = true →
      (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧
      s.mem.isLazyFree a = false) :
    X86MachineRel s (fragMemPool s.mem frozenDom • f) := by
  rcases hrel with ⟨hregs, hfs, hgs, hcpu, hmx, hdata, hcode, hanon, hbrk, hphys, hfds, hfdc,
    hstdin, hstdout, hstderr, hfsE, hva, hsa, hsas, hsm, hsp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ExclOptRel _ (none • f.regs); rwa [opt_none_op_id]
  · change DfracAgreeOptRel _ (none • f.fsBase); rwa [opt_none_op_id]
  · change ExclOptRel _ (none • f.gsBase); rwa [opt_none_op_id]
  · change CpuAgreeOptRel _ (none • f.cpu); rwa [opt_none_op_id]
  · change MxcsrCtrlAgreeOptRel _ (none • f.mxcsrCtrl); rwa [opt_none_op_id]
  · intro a c hc
    change ((fragMemPool s.mem frozenDom).linux.dataMem a • f.linux.dataMem a) = some c at hc
    by_cases hdom : frozenDom a = true
    · obtain ⟨hperm_rxro, hnlf⟩ := hfrozen a hdom
      have hmp : (fragMemPool s.mem frozenDom).linux.dataMem a =
          some (.inr (.discard, toAgree ⟨s.mem.read8 a⟩)) := by
        dsimp only [fragMemPool, ofLinux]
        have hrw_f : (s.mem.perm a == some Perm.rw) = false := by
          rcases hperm_rxro with h | h <;> rw [h] <;> decide
        have hro_t : (s.mem.perm a == some Perm.ro || s.mem.perm a == some Perm.rx) = true := by
          rcases hperm_rxro with h | h <;> rw [h] <;> decide
        simp [hdom, hrw_f, hro_t, hnlf]
      rw [hmp] at hc
      cases hfa : f.linux.dataMem a with
      | none =>
        rw [hfa, opt_op_none_id] at hc
        injection hc with heq; subst heq
        refine ⟨trivial, s.mem.read8 a, rfl, hnlf, rfl, ?_⟩
        rcases hperm_rxro with h | h <;> rw [h] <;> decide
      | some c2 =>
        have hcell2 := hdata a c2 hfa
        rcases c2 with (⟨⟨tag⟩⟩ | _) | ⟨dq2, ag2⟩ | _
        · cases tag <;> rcases hperm_rxro with h | h <;>
            (dsimp only [DataCellRel] at hcell2; rw [h] at hcell2;
             first | cases hcell2.1 | cases hcell2)
        · exact False.elim hcell2
        · obtain ⟨_, b2, rfl, _, hr8, hperm2⟩ := hcell2
          cases dq2 with
          | discard =>
            rw [hfa] at hc
            change some (Csum.inr (DFrac.discard • DFrac.discard,
              toAgree (DiscreteVal.mk (s.mem.read8 a)) • toAgree (DiscreteVal.mk b2))) = some c at hc
            rw [hr8, Agree.idemp] at hc
            injection hc with heq; subst heq
            exact ⟨trivial, b2, rfl, hnlf, hr8, hperm2⟩
          | own _ | ownDiscard _ =>
            rcases hperm_rxro with h | h <;> (rw [h] at hperm2; nomatch hperm2)
        · exact False.elim hcell2
    · have hdom_f : frozenDom a = false := Bool.eq_false_iff.mpr hdom
      have hmp : (fragMemPool s.mem frozenDom).linux.dataMem a = none := by
        simp [fragMemPool, ofLinux, hdom_f]
      rw [hmp, opt_none_op_id] at hc
      exact hdata a c hc
  · intro a ag hag
    change ((fragMemPool s.mem frozenDom).linux.codeMem a • f.linux.codeMem a) = some ag at hag
    by_cases hrx : (frozenDom a && (s.mem.perm a == some Perm.rx) && !s.mem.isLazyFree a) = true
    · have hmp : (fragMemPool s.mem frozenDom).linux.codeMem a = some (toAgree ⟨s.mem.read8 a⟩) := by
        dsimp only [fragMemPool, ofLinux]; rw [hrx]; rfl
      have hperm_rx : s.mem.perm a = some Perm.rx := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hrx; exact hrx.1.2
      have hnlf : s.mem.isLazyFree a = false := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrx; exact hrx.2
      rw [hmp] at hag
      cases hfa : f.linux.codeMem a with
      | none =>
        rw [hfa, opt_op_none_id] at hag
        injection hag with heq; subst heq
        exact ⟨s.mem.read8 a, rfl, hperm_rx, hnlf, rfl⟩
      | some ag2 =>
        obtain ⟨b2, rfl, _, _, hr8⟩ := hcode a ag2 hfa
        rw [hfa] at hag
        change some (toAgree (DiscreteVal.mk (s.mem.read8 a)) • toAgree (DiscreteVal.mk b2)) = some ag at hag
        rw [hr8, Agree.idemp] at hag
        injection hag with heq; subst heq
        exact ⟨b2, rfl, hperm_rx, hnlf, hr8⟩
    · have hrx_f : (frozenDom a && (s.mem.perm a == some Perm.rx) && !s.mem.isLazyFree a) = false :=
        Bool.eq_false_iff.mpr hrx
      have hmp : (fragMemPool s.mem frozenDom).linux.codeMem a = none := by
        dsimp only [fragMemPool, ofLinux]; rw [hrx_f]; rfl
      rw [hmp, opt_none_op_id] at hag
      exact hcode a ag hag
  · intro a ag hag; change ORA.op (none : Option _) _ = some ag at hag; rw [opt_none_op_id] at hag; exact hanon a ag hag
  · change ExclOptRel _ (none • f.linux.os.brk); rwa [opt_none_op_id]
  · change 0 + f.linux.os.physBudget.val ≤ s.os.physMemAvail; simpa using hphys
  · exact AtomSep.fdsRel_op_left_no_fs rfl rfl rfl rfl rfl rfl hfds
  · change 0 + f.linux.os.fdCredit.val ≤ AtomSep.freeDynamicFds s.os.fs; simpa using hfdc
  · change ExclOptRel _ (none • f.linux.os.stdin); rwa [opt_none_op_id]
  · change ExclOptRel _ (none • f.linux.os.stdout); rwa [opt_none_op_id]
  · change ExclOptRel _ (none • f.linux.os.stderr); rwa [opt_none_op_id]
  · change AtomSep.DfracAgreePredOptRel _ (none • f.linux.os.fsEntries); rwa [opt_none_op_id]
  · change AtomSep.VaSlotsRelCore x86VaSlotConfig s.mem (UORA.unit • f.linux.os.vaSlots); rwa [UORA.unit_left_id]
  · change ExclOptRel _ ((none : Option _) • f.linux.os.sigActions); rwa [opt_none_op_id]
  · change ExclOptRel _ ((none : Option _) • f.linux.os.sigAltStack); rwa [opt_none_op_id]
  · change ExclOptRel _ ((none : Option _) • f.linux.os.sigMask); rwa [opt_none_op_id]
  · refine ⟨by change ExclOptRel _ ((none : Option _) • f.linux.os.sigPending); rw [opt_none_op_id]; exact hsp.1,
      fun ag hag => ?_, fun p => ?_⟩
    · change ORA.op (none : Option _) f.linux.os.oomMode = some ag at hag
      rw [opt_none_op_id] at hag; exact hsp.2.1 ag hag
    · change AtomSep.MappedPageOptRel s.mem p ((none : Option _) • f.linux.os.mappedPages p)
      rw [opt_none_op_id]; exact hsp.2.2 p

theorem x86MachineRel_op_regs {s : X86.State} {f : X86MachineFrag}
    (hregs_none : f.regs = none) (hrel : X86MachineRel s f) :
    X86MachineRel s (fragRegs (X86Regs.ofState s) • f) := by
  rcases hrel with ⟨_, hfs, hgs, hcpu, hmx, hlin⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ExclOptRel _ (some (Excl.excl ⟨X86Regs.ofState s⟩) • f.regs)
    rw [hregs_none, opt_op_none_id]; rfl
  · change DfracAgreeOptRel _ (none • f.fsBase); rwa [opt_none_op_id]
  · change ExclOptRel _ (none • f.gsBase); rwa [opt_none_op_id]
  · change CpuAgreeOptRel _ (none • f.cpu); rwa [opt_none_op_id]
  · change MxcsrCtrlAgreeOptRel _ (none • f.mxcsrCtrl); rwa [opt_none_op_id]
  · change AtomSep.LinuxMemRel x86VaSlotConfig s.mem s.os (UORA.unit • f.linux)
    rwa [UORA.unit_left_id]

theorem x86MachineRel_op_cpu {s : X86.State} {f : X86MachineFrag}
    (hrel : X86MachineRel s f) :
    X86MachineRel s (fragCpu s.cpu • f) := by
  rcases hrel with ⟨hregs, hfs, hgs, hcpu, hmx, hlin⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ExclOptRel _ (none • f.regs); rwa [opt_none_op_id]
  · change DfracAgreeOptRel _ (none • f.fsBase); rwa [opt_none_op_id]
  · change ExclOptRel _ (none • f.gsBase); rwa [opt_none_op_id]
  · exact cpuAgreeOptRel_op rfl hcpu
  · change MxcsrCtrlAgreeOptRel _ (none • f.mxcsrCtrl); rwa [opt_none_op_id]
  · change AtomSep.LinuxMemRel x86VaSlotConfig s.mem s.os (UORA.unit • f.linux)
    rwa [UORA.unit_left_id]

theorem x86MachineRel_op_mxcsrCtrl {s : X86.State} {f : X86MachineFrag}
    (hrel : X86MachineRel s f) :
    X86MachineRel s (fragMxcsrCtrl (s.mxcsr &&& mxcsrCtrlMaskAll) • f) := by
  rcases hrel with ⟨hregs, hfs, hgs, hcpu, hmx, hlin⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ExclOptRel _ (none • f.regs); rwa [opt_none_op_id]
  · change DfracAgreeOptRel _ (none • f.fsBase); rwa [opt_none_op_id]
  · change ExclOptRel _ (none • f.gsBase); rwa [opt_none_op_id]
  · change CpuAgreeOptRel _ (none • f.cpu); rwa [opt_none_op_id]
  · exact mxcsrCtrlAgreeOptRel_op rfl hmx
  · change AtomSep.LinuxMemRel x86VaSlotConfig s.mem s.os (UORA.unit • f.linux)
    rwa [UORA.unit_left_id]

private def dummyInitState : X86.State := { os := {} }

private def dummyCpuView : AtomSep.LinuxCpuView X86.State Unit where
  vaCfg := x86VaSlotConfig
  stateRegs := fun _ => ()
  stateTpidr := fun s => s.fsBase
  stateMem := fun s => s.mem
  stateOs := fun s => s.os
  stateStatus := fun s => s.status
  stateExclFails := fun _ => []
  initState := dummyInitState
  initState_va := fun _ h => by simp [dummyInitState, AsmCore.Mem.empty, AsmCore.Mem.perm, Option.mapped] at h
  initState_sig := ⟨rfl, rfl, rfl⟩

theorem extractGroundHeap_disjoint_groundWorld {s : X86.State} {f : X86MachineFrag} {g : GhostUR}
    {hf : GroundHeap} {hfv : hf.GhostValid}
    (hrel : X86MachineRel s (f • groundPhysFrag hf.phys))
    (hg : ✓{0} (g • groundGhostUR hf hfv)) :
    (extractGroundHeap s.mem f g).Disjoint hf := by
  have hghost_disj :
      (AtomSep.extractGroundHeapCore s.mem (UORA.unit : AtomSep.MachineFragCore Unit AtomSep.LinuxUR) g).Disjoint
        ({ auth := hf.auth, frag := hf.frag } : GroundHeap) := by
    have hfv' : ({ auth := hf.auth, frag := hf.frag } : GroundHeap).GhostValid := hfv
    have hrel0 : AtomSep.MachineRelPropCore dummyCpuView s
        ((UORA.unit : AtomSep.MachineFragCore Unit AtomSep.LinuxUR) •
          AtomSep.groundPhysFragCore (fun _ => none)) := by
      rw [AtomSep.groundPhysFragCore_empty, UORA.unit_left_id]
      refine ⟨trivial, trivial, (fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
        (fun _ _ h => nomatch h), trivial, Nat.zero_le _, AtomSep.fdsRel_unit s.os.fs, Nat.zero_le _,
        trivial, trivial, trivial, trivial, ?_,
        trivial, trivial, (fun _ h => nomatch h), trivial, trivial, (fun _ h => nomatch h),
        AtomSep.icacheRelCore_unit dummyCpuView s, fun _ => trivial⟩
      exact AtomSep.vaSlotsRelCore_unit x86VaSlotConfig s.mem
    exact AtomSep.extractGroundHeapCore_disjoint_groundWorld dummyCpuView hrel0
      (hf := { auth := hf.auth, frag := hf.frag }) (hfv := hfv') hg
  refine ⟨fun a => ?_, hghost_disj.2.1, hghost_disj.2.2.1, hghost_disj.2.2.2⟩
  cases hfa : f.linux.dataMem a with
  | none => exact .inl (by simp [extractGroundHeap, physOfDataMem, hfa])
  | some c1 =>
    cases hpa : hf.phys a with
    | none => exact .inr (.inl rfl)
    | some gc =>
      have hcomb : (f • groundPhysFrag hf.phys).linux.dataMem a =
          some (c1 • groundCellToDataCell gc) := by
        change (f.linux.dataMem a • (hf.phys a).map groundCellToDataCell) = _
        rw [hfa, hpa]; rfl
      have hcell := hrel.2.2.2.2.2.1 a _ hcomb
      rcases c1 with (⟨⟨_⟩⟩ | _) | ⟨dq1, ag1⟩ | _
      · cases gc <;> exact False.elim hcell
      · cases gc <;> exact False.elim hcell
      · cases gc with
        | rw b =>
          obtain ⟨hdq, _⟩ := hcell
          exact False.elim (dfrac_not_valid_op_own_one dq1 hdq)
        | protNone | lazy => exact False.elim hcell
        | ro b =>
          obtain ⟨hdq, b', hag, _, hr8, _⟩ := hcell
          have hb : b' = b :=
            congrArg DiscreteVal.val (Agree.toAgree_inj
              (agree_eq_of_op_eq_toAgree (ORA.comm.trans hag)).symm)
          subst hb
          cases dq1 with
          | own q =>
            have hqlt : q.val < 1 := ORA.Valid.validN (n := 0) hdq
            have hne : q.val ≠ 1 := by grind
            exact .inr (.inr ⟨b', by simp [extractGroundHeap, physOfDataMem, hfa, hne, hr8], rfl⟩)
          | discard =>
            exact .inr (.inr ⟨b', by simp [extractGroundHeap, physOfDataMem, hfa, hr8], rfl⟩)
          | ownDiscard _ =>
            exact .inr (.inr ⟨b', by simp [extractGroundHeap, physOfDataMem, hfa, hr8], rfl⟩)
      · cases gc <;> exact False.elim hcell

theorem extractGroundHeap_sub_op_groundWorld {s : X86.State} {f : X86MachineFrag} {g : GhostUR}
    {h1 : GroundHeap} {hv1 : h1.GhostValid}
    (hrel : X86MachineRel s (groundPhysFrag h1.phys • f))
    (hg : ✓{0} (groundGhostUR h1 hv1 • g)) :
    (h1.union (extractGroundHeap s.mem f g)).Sub
      (extractGroundHeap s.mem (groundPhysFrag h1.phys • f) (groundGhostUR h1 hv1 • g)) := by
  have hghost_sub :
      (({ auth := h1.auth, frag := h1.frag } : GroundHeap).union
          (AtomSep.extractGroundHeapCore s.mem (UORA.unit : AtomSep.MachineFragCore Unit AtomSep.LinuxUR) g)).Sub
        (AtomSep.extractGroundHeapCore s.mem
          (AtomSep.groundPhysFragCore (fun _ => none) • (UORA.unit : AtomSep.MachineFragCore Unit AtomSep.LinuxUR))
          (groundGhostUR ({ auth := h1.auth, frag := h1.frag } : GroundHeap) hv1 • g)) := by
    have hrel0 : AtomSep.MachineRelPropCore dummyCpuView s
        (AtomSep.groundPhysFragCore (fun _ => none) •
          (UORA.unit : AtomSep.MachineFragCore Unit AtomSep.LinuxUR)) := by
      rw [AtomSep.groundPhysFragCore_empty, UORA.unit_left_id]
      refine ⟨trivial, trivial, (fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
        (fun _ _ h => nomatch h), trivial, Nat.zero_le _, AtomSep.fdsRel_unit s.os.fs, Nat.zero_le _,
        trivial, trivial, trivial, trivial, ?_,
        trivial, trivial, (fun _ h => nomatch h), trivial, trivial, (fun _ h => nomatch h),
        AtomSep.icacheRelCore_unit dummyCpuView s, fun _ => trivial⟩
      exact AtomSep.vaSlotsRelCore_unit x86VaSlotConfig s.mem
    exact AtomSep.extractGroundHeapCore_sub_op_groundWorld dummyCpuView hrel0
      (h1 := { auth := h1.auth, frag := h1.frag }) (hv1 := hv1) hg
  refine ⟨fun a c hc => ?_, hghost_sub.2.1, hghost_sub.2.2⟩
  dsimp only [GroundHeap.union] at hc
  cases hp1 : h1.phys a with
  | none =>
    rw [hp1] at hc
    have hcomb : (groundPhysFrag h1.phys • f).linux.dataMem a = f.linux.dataMem a := by
      change ((h1.phys a).map groundCellToDataCell • f.linux.dataMem a) = _
      rw [hp1, Option.map_none, opt_none_op_id]
    exact .inl (by dsimp only [extractGroundHeap, physOfDataMem] at hc ⊢; rw [hcomb]; exact hc)
  | some gc1 =>
    rw [hp1] at hc; injection hc with heq; subst heq
    cases hfa : f.linux.dataMem a with
    | none =>
      have hcomb : (groundPhysFrag h1.phys • f).linux.dataMem a = some (groundCellToDataCell gc1) := by
        change ((h1.phys a).map groundCellToDataCell • f.linux.dataMem a) = _
        rw [hp1, hfa, Option.map_some, opt_op_none_id]
      have hcell := hrel.2.2.2.2.2.1 a _ hcomb
      refine .inl ?_
      dsimp only [extractGroundHeap, physOfDataMem]; rw [hcomb]
      cases gc1 with
      | rw b =>
        obtain ⟨_, b', hag, _, hr8, _⟩ := hcell
        have : b' = b := congrArg DiscreteVal.val (Agree.toAgree_inj hag.symm)
        subst this; simp [groundCellToDataCell, hr8]
      | ro b =>
        obtain ⟨_, b', hag, _, hr8, _⟩ := hcell
        have : b' = b := congrArg DiscreteVal.val (Agree.toAgree_inj hag.symm)
        subst this; simp [groundCellToDataCell, hr8]
      | protNone => rfl
      | lazy => rfl
    | some c2 =>
      have hcomb : (groundPhysFrag h1.phys • f).linux.dataMem a =
          some (groundCellToDataCell gc1 • c2) := by
        change ((h1.phys a).map groundCellToDataCell • f.linux.dataMem a) = _
        rw [hp1, hfa]; rfl
      have hcell := hrel.2.2.2.2.2.1 a _ hcomb
      cases gc1 with
      | rw b =>
        rcases c2 with (⟨⟨_⟩⟩ | _) | ⟨dq2, _⟩ | _
        · exact False.elim hcell
        · exact False.elim hcell
        · exact False.elim (dfrac_not_valid_op_own_one dq2 (ORA.comm (x := DFrac.own 1) (y := dq2) ▸ hcell.1))
        · exact False.elim hcell
      | protNone | lazy =>
        rcases c2 with (⟨⟨_⟩⟩ | _) | ⟨_, _⟩ | _ <;> exact False.elim hcell
      | ro b =>
        rcases c2 with (⟨⟨_⟩⟩ | _) | ⟨dq2, ag2⟩ | _
        · exact False.elim hcell
        · exact False.elim hcell
        · obtain ⟨_, b', hag, _, hr8, _⟩ := hcell
          have : b' = b := congrArg DiscreteVal.val (Agree.toAgree_inj (agree_eq_of_op_eq_toAgree hag).symm)
          subst this
          refine .inl ?_
          dsimp only [extractGroundHeap, physOfDataMem]; rw [hcomb]
          cases dq2 <;> simp [groundCellToDataCell, hr8, ORA.op, Csum.op, Prod.op, DFrac.op]
        · exact False.elim hcell

/-! ## 4. Exact & State-Indexed Holding Predicates (`GroundHoldsExactRaw`, `GroundHoldsAtRaw`) -/

/-- State-independent exact holding predicate: `P` holds directly at `groundWorld h hv`. -/
@[expose] def GroundHoldsExactRaw (h : GroundHeap) (P : UPred X86WorldUR) : Prop :=
  ∃ hv : h.GhostValid, ∀ (hvW : ✓{0} (groundWorld h hv)), P 0 ⟨groundWorld h hv, hvW⟩

/-- State-indexed holding predicate: `P` holds at some valid `(◯V f, ε, g)` matching `s` and
    projecting to `h` with `f.regs = none`. -/
@[expose] def GroundHoldsAtRaw (s : X86.State) (h : GroundHeap) (P : UPred X86WorldUR) : Prop :=
  ∃ (f : X86MachineFrag) (g : GhostUR) (hg : ✓{0} g)
    (hva : X86UserVaMapped s.mem) (hsig : X86SigStateInv s) (_hregs : f.regs = none)
    (hrel : X86MachineRel s f),
    extractGroundHeap s.mem f g = h ∧
    P 0 ⟨(◯V f, ((UORA.unit : X86StopTraceUR), g)),
      x86WorldUR_validN_of_rel_ghost hva hsig hrel hg⟩

namespace GroundHoldsExactRaw

theorem ghostValid {h : GroundHeap} {P : UPred X86WorldUR} (hp : GroundHoldsExactRaw h P) :
    h.GhostValid := hp.1

theorem entails {h : GroundHeap} {P Q : UPred X86WorldUR}
    (hent : P ⊢ Q) (hp : GroundHoldsExactRaw h P) : GroundHoldsExactRaw h Q :=
  ⟨hp.1, fun hv => hent 0 ⟨_, hv⟩ (hp.2 hv)⟩

theorem emp : GroundHoldsExactRaw GroundHeap.empty iprop(emp) :=
  ⟨GroundHeap.empty_ghostValid, fun _ =>
    IncOrd.incN_ordN ⟨groundWorld GroundHeap.empty GroundHeap.empty_ghostValid,
      OFE.Dist.of_eq UORA.unit_left_id.symm⟩⟩

theorem pure {φ : Prop} (hφ : φ) : GroundHoldsExactRaw GroundHeap.empty iprop(⌜φ⌝) :=
  ⟨GroundHeap.empty_ghostValid, fun _ => hφ⟩

theorem ownM {h : GroundHeap} (hv : h.GhostValid) :
    GroundHoldsExactRaw h (UPred.ownM (groundWorld h hv)) :=
  ⟨hv, fun _ => ORA.ordN_refl _⟩

theorem sep {h1 h2 : GroundHeap} {P1 P2 : UPred X86WorldUR}
    (hd : h1.Disjoint h2)
    (hp1 : GroundHoldsExactRaw h1 P1) (hp2 : GroundHoldsExactRaw h2 P2) :
    GroundHoldsExactRaw (h1.union h2) iprop(P1 ∗ P2) := by
  refine ⟨GroundHeap.ghostValid_union hd hp1.1 hp2.1, fun hv => ?_⟩
  have heq := groundWorld_op_of_disjoint hd hp1.1 hp2.1
  have hvop : ✓{0} (groundWorld h1 hp1.1 • groundWorld h2 hp2.1) := heq ▸ hv
  have hv1 : ✓{0} (groundWorld h1 hp1.1) := ORA.validN_op_left hvop
  have hv2 : ✓{0} (groundWorld h2 hp2.1) := ORA.validN_op_right hvop
  exact ⟨groundWorld h1 hp1.1, groundWorld h2 hp2.1,
    IncOrd.incN_ordN ⟨UORA.unit, OFE.Dist.of_eq (heq.trans ucmra_unit_right_id.symm)⟩,
    hp1.2 hv1, hp2.2 hv2⟩

theorem exists_intro {α : Sort _} {h : GroundHeap} {Φ : α → UPred X86WorldUR}
    (x : α) (hp : GroundHoldsExactRaw h (Φ x)) :
    GroundHoldsExactRaw h iprop(∃ y, Φ y) :=
  ⟨hp.1, fun hv => ⟨Φ x, ⟨x, rfl⟩, hp.2 hv⟩⟩

theorem or_intro_left {h : GroundHeap} {P Q : UPred X86WorldUR}
    (hp : GroundHoldsExactRaw h P) : GroundHoldsExactRaw h iprop(P ∨ Q) :=
  ⟨hp.1, fun hv => .inl (hp.2 hv)⟩

theorem or_intro_right {h : GroundHeap} {P Q : UPred X86WorldUR}
    (hq : GroundHoldsExactRaw h Q) : GroundHoldsExactRaw h iprop(P ∨ Q) :=
  ⟨hq.1, fun hv => .inr (hq.2 hv)⟩

theorem to_holdsAt {s : X86.State} {h : GroundHeap} {P : UPred X86WorldUR}
    (hva : X86UserVaMapped s.mem) (hsig : X86SigStateInv s) (hm : h.Matches s.mem)
    (hp : GroundHoldsExactRaw h P) :
    GroundHoldsAtRaw s h P :=
  ⟨groundPhysFrag h.phys, groundGhostUR h hm.2, groundGhostUR_validN h hm.2,
    hva, hsig, rfl, x86MachineRel_groundPhysFrag hm.1,
    extractGroundHeap_groundWorld hm, hp.2 (groundWorld_validN_of_matches hva hsig hm)⟩

theorem sep_holdsAt {s : X86.State} {h1 h2 : GroundHeap} {P1 P2 : UPred X86WorldUR}
    (hd : h1.Disjoint h2) (hm1 : h1.Matches s.mem)
    (hp1 : GroundHoldsExactRaw h1 P1) (hp2 : GroundHoldsAtRaw s h2 P2) :
    GroundHoldsAtRaw s (h1.union h2) iprop(P1 ∗ P2) := by
  obtain ⟨f2, g2, hg2, hva, hsig, hregs2, hrel2, rfl, hP2⟩ := hp2
  have hdisj_phys : ∀ a, physOfDataMem s.mem f2.linux.dataMem a = none ∨ h1.phys a = none ∨
      ∃ b, physOfDataMem s.mem f2.linux.dataMem a = some (.ro b) ∧ h1.phys a = some (.ro b) :=
    (GroundHeap.disjoint_symm hd).1
  have hrel12 : X86MachineRel s (groundPhysFrag h1.phys • f2) :=
    ORA.comm (x := f2) (y := groundPhysFrag h1.phys) ▸ x86MachineRel_op_groundPhys hrel2 hm1.1 hdisj_phys
  have hg12 : ✓{0} (groundGhostUR h1 hm1.2 • g2) :=
    ORA.comm (x := g2) (y := groundGhostUR h1 hm1.2) ▸
      ghostUR_validN_op_groundGhost hg2 hm1.2
        (GroundHeap.disjoint_symm hd).2.1
        (GroundHeap.disjoint_symm hd).2.2.1
        (GroundHeap.disjoint_symm hd).2.2.2
  have hregs12 : (groundPhysFrag h1.phys • f2).regs = none := by
    change (none : Option _) • f2.regs = none; rw [hregs2]; rfl
  have hex_eq : extractGroundHeap s.mem (groundPhysFrag h1.phys • f2) (groundGhostUR h1 hm1.2 • g2) =
      h1.union (extractGroundHeap s.mem f2 g2) := by
    have hsub := extractGroundHeap_sub_op_groundWorld (h1 := h1) (hv1 := hm1.2) hrel12 hg12
    apply GroundHeap.ext
    · funext a
      cases hp1a : h1.phys a with
      | none =>
        have hcomb : (groundPhysFrag h1.phys • f2).linux.dataMem a = f2.linux.dataMem a := by
          change ((h1.phys a).map groundCellToDataCell • f2.linux.dataMem a) = _
          rw [hp1a, Option.map_none, opt_none_op_id]
        dsimp only [extractGroundHeap, GroundHeap.union, physOfDataMem]
        rw [hp1a, hcomb]
      | some gc1 =>
        have hsub_a := hsub.1 a gc1 (by simp [GroundHeap.union, hp1a])
        rcases hsub_a with h_eq | ⟨b, rfl, h_rw⟩
        · simpa [GroundHeap.union, hp1a] using h_eq
        · exfalso
          cases hfa : f2.linux.dataMem a with
          | none =>
            have hcomb : (groundPhysFrag h1.phys • f2).linux.dataMem a = some (groundCellToDataCell (.ro b)) := by
              change ((h1.phys a).map groundCellToDataCell • f2.linux.dataMem a) = _
              rw [hp1a, hfa, Option.map_some, opt_op_none_id]
            dsimp only [extractGroundHeap, physOfDataMem] at h_rw; rw [hcomb] at h_rw; nomatch h_rw
          | some c2 =>
            have hcomb : (groundPhysFrag h1.phys • f2).linux.dataMem a =
                some (groundCellToDataCell (.ro b) • c2) := by
              change ((h1.phys a).map groundCellToDataCell • f2.linux.dataMem a) = _
              rw [hp1a, hfa]; rfl
            have hcell := hrel12.2.2.2.2.2.1 a _ hcomb
            rcases c2 with (⟨⟨_⟩⟩ | _) | ⟨dq2, ag2⟩ | _
            · exact False.elim hcell
            · exact False.elim hcell
            · dsimp only [extractGroundHeap, physOfDataMem] at h_rw; rw [hcomb] at h_rw
              cases dq2 <;> nomatch h_rw
            · exact False.elim hcell
    · funext γ
      cases ha1 : h1.auth γ with
      | some m1 =>
        simpa [GroundHeap.union, ha1] using hsub.2.1 γ m1 (by simp [GroundHeap.union, ha1])
      | none =>
        cases ha2 : (extractGroundHeap s.mem f2 g2).auth γ with
        | some m2 =>
          simpa [GroundHeap.union, ha1, ha2] using hsub.2.1 γ m2 (by simp [GroundHeap.union, ha1, ha2])
        | none =>
          dsimp only [GroundHeap.union]; rw [ha1, ha2]
          cases hres : authOfGhost (groundGhostUR h1 hm1.2 • g2) γ with
          | none => exact hres
          | some m =>
            exfalso
            dsimp only [authOfGhost] at hres
            cases hcar : ((groundGhostUR h1 hm1.2 • g2) .authNatMap).car γ with
            | none => rw [hcar] at hres; nomatch hres
            | some v =>
              rw [hcar] at hres; dsimp only at hres
              cases hva' : v.auth with
              | none => rw [hva'] at hres; nomatch hres
              | some pa =>
                rcases pa with ⟨dqa, aga⟩
                rw [hva'] at hres; dsimp only at hres
                have hcar_op : (groundGhostUR h1 hm1.2 .authNatMap).car γ • (g2 .authNatMap).car γ = some v := hcar
                cases hg1c : (groundGhostUR h1 hm1.2 .authNatMap).car γ with
                | none =>
                  rw [hg1c, opt_none_op_id] at hcar_op
                  have : authOfGhost g2 γ = some m := by simp [authOfGhost, hcar_op, hva', hres]
                  change authOfGhost g2 γ = none at ha2
                  rw [ha2] at this; nomatch this
                | some v1 =>
                  have hv1a : v1.auth = none := by
                    by_cases he : h1.auth γ = none ∧ ∀ k, h1.frag γ k = none
                    · rw [AtomSep.groundGhostUR_authNatMap_car_none he] at hg1c; nomatch hg1c
                    · rw [AtomSep.groundGhostUR_authNatMap_car_some he] at hg1c
                      injection hg1c with hv1eq; subst hv1eq; simp [AtomSep.groundNatMapView, ha1]
                  cases hg2c : (g2 .authNatMap).car γ with
                  | none =>
                    rw [hg1c, hg2c, opt_op_none_id] at hcar_op
                    injection hcar_op with hveq; subst hveq; rw [hv1a] at hva'; nomatch hva'
                  | some v2 =>
                    rw [hg1c, hg2c] at hcar_op
                    injection hcar_op with hveq; subst hveq
                    change v1.auth • v2.auth = some (dqa, aga) at hva'
                    rw [hv1a, opt_none_op_id] at hva'
                    have : authOfGhost g2 γ = some m := by simp [authOfGhost, hg2c, hva', hres]
                    change authOfGhost g2 γ = none at ha2
                    rw [ha2] at this; nomatch this
    · funext γ k
      cases hf1 : h1.frag γ k with
      | some v1 =>
        simpa [GroundHeap.union, hf1] using hsub.2.2 γ k v1 (by simp [GroundHeap.union, hf1])
      | none =>
        cases hf2 : (extractGroundHeap s.mem f2 g2).frag γ k with
        | some v2 =>
          simpa [GroundHeap.union, hf1, hf2] using hsub.2.2 γ k v2 (by simp [GroundHeap.union, hf1, hf2])
        | none =>
          dsimp only [GroundHeap.union]; rw [hf1, hf2]
          cases hres : fragOfGhost (groundGhostUR h1 hm1.2 • g2) γ k with
          | none => exact hres
          | some bs =>
            exfalso
            dsimp only [fragOfGhost] at hres
            cases hcar : ((groundGhostUR h1 hm1.2 • g2) .authNatMap).car γ with
            | none => rw [hcar] at hres; nomatch hres
            | some v =>
              rw [hcar] at hres; dsimp only at hres
              cases hvf' : v.frag.car k with
              | none => rw [hvf'] at hres; nomatch hres
              | some pf =>
                rcases pf with ⟨dqf, agf⟩
                rw [hvf'] at hres; dsimp only at hres
                have hcar_op : (groundGhostUR h1 hm1.2 .authNatMap).car γ • (g2 .authNatMap).car γ = some v := hcar
                cases hg1c : (groundGhostUR h1 hm1.2 .authNatMap).car γ with
                | none =>
                  rw [hg1c, opt_none_op_id] at hcar_op
                  have : fragOfGhost g2 γ k = some bs := by simp [fragOfGhost, hcar_op, hvf', hres]
                  change fragOfGhost g2 γ k = none at hf2
                  rw [hf2] at this; nomatch this
                | some v1 =>
                  have hv1f : v1.frag.car k = none := by
                    by_cases he : h1.auth γ = none ∧ ∀ k', h1.frag γ k' = none
                    · rw [AtomSep.groundGhostUR_authNatMap_car_none he] at hg1c; nomatch hg1c
                    · rw [AtomSep.groundGhostUR_authNatMap_car_some he] at hg1c
                      injection hg1c with hv1eq; subst hv1eq; simp [AtomSep.groundNatMapView, hf1]
                  cases hg2c : (g2 .authNatMap).car γ with
                  | none =>
                    rw [hg1c, hg2c, opt_op_none_id] at hcar_op
                    injection hcar_op with hveq; subst hveq; rw [hv1f] at hvf'; nomatch hvf'
                  | some v2 =>
                    rw [hg1c, hg2c] at hcar_op
                    injection hcar_op with hveq; subst hveq
                    change v1.frag.car k • v2.frag.car k = some (dqf, agf) at hvf'
                    rw [hv1f, opt_none_op_id] at hvf'
                    have : fragOfGhost g2 γ k = some bs := by simp [fragOfGhost, hg2c, hvf', hres]
                    change fragOfGhost g2 γ k = none at hf2
                    rw [hf2] at this; nomatch this
  refine ⟨groundPhysFrag h1.phys • f2, groundGhostUR h1 hm1.2 • g2, hg12, hva, hsig,
    hregs12, hrel12, hex_eq, ?_⟩
  refine ⟨groundWorld h1 hm1.2, (◯V f2, ((UORA.unit : X86StopTraceUR), g2)), ?_,
    hp1.2 (groundWorld_validN_of_matches hva hsig hm1), hP2⟩
  refine IncOrd.incN_ordN ⟨UORA.unit, OFE.Dist.of_eq ?_⟩
  rw [ucmra_unit_right_id]
  exact Prod.ext rfl (Prod.ext UORA.unit_left_id.symm rfl)

theorem ptsTo_full (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
    GroundHoldsExactRaw
      { phys := fun a =>
          if h : (a - addr).toNat < bs.length then some (.rw (bs[(a - addr).toNat]'h)) else none }
      (ownFrag (fragPtsTo addr (.own 1) bs)) := by
  refine ⟨GroundHeap.empty_ghostValid, fun _ => ?_⟩
  refine IncOrd.incN_ordN ⟨UORA.unit, OFE.Dist.of_eq ?_⟩
  rw [ucmra_unit_right_id]
  refine Prod.ext ?_ (Prod.ext rfl groundGhostUR_empty)
  change (◯V (groundPhysFrag _) : X86MachineUR) = ◯V (fragPtsTo addr (.own 1) bs)
  rw [groundPhysFrag_fragPtsTo_full addr bs hlen]

theorem ptsTo_discarded (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
    GroundHoldsExactRaw
      { phys := fun a =>
          if h : (a - addr).toNat < bs.length then some (.ro (bs[(a - addr).toNat]'h)) else none }
      (ownFrag (fragPtsTo addr .discard bs)) := by
  refine ⟨GroundHeap.empty_ghostValid, fun _ => ?_⟩
  refine IncOrd.incN_ordN ⟨UORA.unit, OFE.Dist.of_eq ?_⟩
  rw [ucmra_unit_right_id]
  refine Prod.ext ?_ (Prod.ext rfl groundGhostUR_empty)
  change (◯V (groundPhysFrag _) : X86MachineUR) = ◯V (fragPtsTo addr .discard bs)
  rw [groundPhysFrag_fragPtsTo_discarded addr bs hlen]

theorem protNoneRange (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
    GroundHoldsExactRaw
      { phys := fun a => if (a - addr).toNat < len then some .protNone else none }
      (ownFrag (ofLinux (AtomSep.LinuxMemFrag.fragProtNone addr len))) := by
  refine ⟨GroundHeap.empty_ghostValid, fun _ => ?_⟩
  refine IncOrd.incN_ordN ⟨UORA.unit, OFE.Dist.of_eq ?_⟩
  rw [ucmra_unit_right_id]
  refine Prod.ext ?_ (Prod.ext rfl groundGhostUR_empty)
  change (◯V (groundPhysFrag _) : X86MachineUR) =
    ◯V (ofLinux (AtomSep.LinuxMemFrag.fragProtNone addr len))
  rw [groundPhysFrag_fragProtNone addr len hlen]

end GroundHoldsExactRaw

namespace GroundHoldsAtRaw

theorem matches_mem {s : X86.State} {h : GroundHeap} {P : UPred X86WorldUR}
    (hp : GroundHoldsAtRaw s h P) : h.Matches s.mem := by
  obtain ⟨f, g, hg, _, _, _, hrel, rfl, _⟩ := hp
  exact extractGroundHeap_matches hrel hg

theorem entails {s : X86.State} {h : GroundHeap} {P Q : UPred X86WorldUR}
    (hent : P ⊢ Q) (hp : GroundHoldsAtRaw s h P) : GroundHoldsAtRaw s h Q := by
  obtain ⟨f, g, hg, hva, hsig, hregs, hrel, hh, hP⟩ := hp
  exact ⟨f, g, hg, hva, hsig, hregs, hrel, hh, hent 0 ⟨_, _⟩ hP⟩

theorem or_elim {s : X86.State} {h : GroundHeap} {P Q : UPred X86WorldUR}
    (hp : GroundHoldsAtRaw s h iprop(P ∨ Q)) :
    GroundHoldsAtRaw s h P ∨ GroundHoldsAtRaw s h Q := by
  obtain ⟨f, g, hg, hva, hsig, hregs, hrel, hh, hPQ⟩ := hp
  exact hPQ.elim
    (fun hP => .inl ⟨f, g, hg, hva, hsig, hregs, hrel, hh, hP⟩)
    (fun hQ => .inr ⟨f, g, hg, hva, hsig, hregs, hrel, hh, hQ⟩)

theorem exists_elim {α : Sort _} {s : X86.State} {h : GroundHeap} {Φ : α → UPred X86WorldUR}
    (hp : GroundHoldsAtRaw s h iprop(∃ x, Φ x)) :
    ∃ x : α, GroundHoldsAtRaw s h (Φ x) := by
  obtain ⟨f, g, hg, hva, hsig, hregs, hrel, hh, Q, ⟨x, rfl⟩, hPx⟩ := hp
  exact ⟨x, f, g, hg, hva, hsig, hregs, hrel, hh, hPx⟩

theorem pure_elim {s : X86.State} {h : GroundHeap} {φ : Prop}
    (hp : GroundHoldsAtRaw s h iprop(⌜φ⌝)) : φ := by
  obtain ⟨_, _, _, _, _, _, _, _, hφ⟩ := hp; exact hφ

theorem pure_sep_elim {s : X86.State} {h : GroundHeap} {φ : Prop} {P : UPred X86WorldUR}
    (hp : GroundHoldsAtRaw s h iprop(⌜φ⌝ ∗ P)) : φ ∧ GroundHoldsAtRaw s h P := by
  obtain ⟨f, g, hg, hva, hsig, hregs, hrel, hh, w1, w2, hord, hφ, hP⟩ := hp
  refine ⟨hφ, f, g, hg, hva, hsig, hregs, hrel, hh, ?_⟩
  obtain ⟨r, hr⟩ := OrdIncN.ordN_incN hord
  dsimp only at hr
  have hdist : (◯V f, ((UORA.unit : X86StopTraceUR), g)) ≡{0}≡ w2 • (w1 • r) :=
    hr.trans (OFE.Dist.of_eq (by ac_rfl))
  exact UPred.mono P hP (IncOrd.incN_ordN ⟨w1 • r, hdist⟩) (Nat.le_refl 0)

theorem fsBaseOwn_sound {s : X86.State} {h : GroundHeap} {dq : DFrac} {v : BitVec 64}
    (hp : GroundHoldsAtRaw s h (ownFrag (fragFsBaseAt dq v))) : s.fsBase = v := by
  obtain ⟨f, g, hg, hva, hsig, _, hrel, _, hinc⟩ := hp
  obtain ⟨⟨⟨ra, rf⟩, rst, rg⟩, hr⟩ := OrdIncN.ordN_incN hinc
  have heq := congrArg Prod.fst (OFE.Discrete.discrete_0 hr)
  dsimp only [fragWorld] at heq
  have hfeq : f = fragFsBaseAt dq v • rf := congrArg View.frag heq
  have hrel1 : X86MachineRel s (fragFsBaseAt dq v) :=
    x86MachineRel_mono_left (hfeq ▸ hrel)
  exact (congrArg DiscreteVal.val (Agree.toAgree_inj hrel1.2.1.2)).symm

theorem gsBaseOwn_sound {s : X86.State} {h : GroundHeap} {v : BitVec 64}
    (hp : GroundHoldsAtRaw s h (ownFrag (fragGsBase v))) : s.gsBase = v := by
  obtain ⟨f, g, hg, hva, hsig, _, hrel, _, hinc⟩ := hp
  obtain ⟨⟨⟨ra, rf⟩, rst, rg⟩, hr⟩ := OrdIncN.ordN_incN hinc
  have heq := congrArg Prod.fst (OFE.Discrete.discrete_0 hr)
  dsimp only [fragWorld] at heq
  have hfeq : f = fragGsBase v • rf := congrArg View.frag heq
  have hrel1 : X86MachineRel s (fragGsBase v) :=
    x86MachineRel_mono_left (hfeq ▸ hrel)
  exact hrel1.2.2.1

theorem fsBaseOwn_full_holdsAt {s : X86.State}
    (hva : X86UserVaMapped s.mem) (hsig : X86SigStateInv s) :
    GroundHoldsAtRaw s GroundHeap.empty (ownFrag (fragFsBase s.fsBase)) := by
  have hrel : X86MachineRel s (fragFsBase s.fsBase) :=
    ⟨trivial, ⟨DFrac.valid_own_one, rfl⟩, trivial, trivial, trivial,
     (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
     trivial, Nat.zero_le _, AtomSep.fdsRel_unit s.os.fs, Nat.zero_le _,
     trivial, trivial, trivial, trivial, AtomSep.vaSlotsRelCore_unit x86VaSlotConfig s.mem,
     trivial, trivial, trivial, trivial, (fun _ h => nomatch h), fun _ => trivial⟩
  refine ⟨fragFsBase s.fsBase, UORA.unit, UORA.unit_valid.validN, hva, hsig, rfl, hrel, ?_,
    ORA.ordN_refl _⟩
  exact GroundHeap.ext (funext fun _ => rfl) (funext fun _ => rfl) (funext fun _ => funext fun _ => rfl)

theorem gsBaseOwn_full_holdsAt {s : X86.State}
    (hva : X86UserVaMapped s.mem) (hsig : X86SigStateInv s) :
    GroundHoldsAtRaw s GroundHeap.empty (ownFrag (fragGsBase s.gsBase)) := by
  have hrel : X86MachineRel s (fragGsBase s.gsBase) :=
    ⟨trivial, trivial, rfl, trivial, trivial,
     (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
     trivial, Nat.zero_le _, AtomSep.fdsRel_unit s.os.fs, Nat.zero_le _,
     trivial, trivial, trivial, trivial, AtomSep.vaSlotsRelCore_unit x86VaSlotConfig s.mem,
     trivial, trivial, trivial, trivial, (fun _ h => nomatch h), fun _ => trivial⟩
  refine ⟨fragGsBase s.gsBase, UORA.unit, UORA.unit_valid.validN, hva, hsig, rfl, hrel, ?_,
    ORA.ordN_refl _⟩
  exact GroundHeap.ext (funext fun _ => rfl) (funext fun _ => rfl) (funext fun _ => funext fun _ => rfl)

theorem cpuOwn_sound {s : X86.State} {h : GroundHeap} {c : CpuProfile}
    (hp : GroundHoldsAtRaw s h (ownFrag (fragCpu c))) : s.cpu = c := by
  obtain ⟨f, g, hg, hva, hsig, _, hrel, _, hinc⟩ := hp
  obtain ⟨⟨⟨ra, rf⟩, rst, rg⟩, hr⟩ := OrdIncN.ordN_incN hinc
  have heq := congrArg Prod.fst (OFE.Discrete.discrete_0 hr)
  dsimp only [fragWorld] at heq
  have hfeq : f = fragCpu c • rf := congrArg View.frag heq
  exact x86MachineRel_cpu_eq (x86MachineRel_mono_left (hfeq ▸ hrel))

theorem cpuOwn_holdsAt {s : X86.State}
    (hva : X86UserVaMapped s.mem) (hsig : X86SigStateInv s) :
    GroundHoldsAtRaw s GroundHeap.empty (ownFrag (fragCpu s.cpu)) := by
  have hrel : X86MachineRel s (fragCpu s.cpu) :=
    ⟨trivial, trivial, trivial, rfl, trivial,
     (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
     trivial, Nat.zero_le _, AtomSep.fdsRel_unit s.os.fs, Nat.zero_le _,
     trivial, trivial, trivial, trivial, AtomSep.vaSlotsRelCore_unit x86VaSlotConfig s.mem,
     trivial, trivial, trivial, trivial, (fun _ h => nomatch h), fun _ => trivial⟩
  refine ⟨fragCpu s.cpu, UORA.unit, UORA.unit_valid.validN, hva, hsig, rfl, hrel, ?_,
    ORA.ordN_refl _⟩
  exact GroundHeap.ext (funext fun _ => rfl) (funext fun _ => rfl) (funext fun _ => funext fun _ => rfl)

theorem mxcsrCtrlOwn_sound {s : X86.State} {h : GroundHeap} {ctrl : BitVec 32}
    (hp : GroundHoldsAtRaw s h (ownFrag (fragMxcsrCtrl ctrl))) :
    (s.mxcsr &&& mxcsrCtrlMaskAll) = ctrl := by
  obtain ⟨f, g, hg, hva, hsig, _, hrel, _, hinc⟩ := hp
  obtain ⟨⟨⟨ra, rf⟩, rst, rg⟩, hr⟩ := OrdIncN.ordN_incN hinc
  have heq := congrArg Prod.fst (OFE.Discrete.discrete_0 hr)
  dsimp only [fragWorld] at heq
  have hfeq : f = fragMxcsrCtrl ctrl • rf := congrArg View.frag heq
  exact x86MachineRel_mxcsrCtrl_eq (x86MachineRel_mono_left (hfeq ▸ hrel))

theorem mxcsrCtrlOwn_holdsAt {s : X86.State}
    (hva : X86UserVaMapped s.mem) (hsig : X86SigStateInv s) :
    GroundHoldsAtRaw s GroundHeap.empty (ownFrag (fragMxcsrCtrl (s.mxcsr &&& mxcsrCtrlMaskAll))) := by
  have hrel : X86MachineRel s (fragMxcsrCtrl (s.mxcsr &&& mxcsrCtrlMaskAll)) :=
    ⟨trivial, trivial, trivial, trivial, rfl,
     (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
     trivial, Nat.zero_le _, AtomSep.fdsRel_unit s.os.fs, Nat.zero_le _,
     trivial, trivial, trivial, trivial, AtomSep.vaSlotsRelCore_unit x86VaSlotConfig s.mem,
     trivial, trivial, trivial, trivial, (fun _ h => nomatch h), fun _ => trivial⟩
  refine ⟨fragMxcsrCtrl (s.mxcsr &&& mxcsrCtrlMaskAll), UORA.unit, UORA.unit_valid.validN,
    hva, hsig, rfl, hrel, ?_, ORA.ordN_refl _⟩
  exact GroundHeap.ext (funext fun _ => rfl) (funext fun _ => rfl) (funext fun _ => funext fun _ => rfl)

/-- Conjoin persistent `fragMxcsrCtrl (s.mxcsr &&& mxcsrCtrlMaskAll)` onto any `GroundHoldsAtRaw`
    witness without changing the extracted ground heap. -/
theorem sep_mxcsrCtrlOwn {s : X86.State} {h : GroundHeap} {P : UPred X86WorldUR}
    (hp : GroundHoldsAtRaw s h P) :
    GroundHoldsAtRaw s h iprop(ownFrag (fragMxcsrCtrl (s.mxcsr &&& mxcsrCtrlMaskAll)) ∗ P) := by
  obtain ⟨f, g, hg, hva, hsig, hregs, hrel, hh, hP⟩ := hp
  have hregs' : (fragMxcsrCtrl (s.mxcsr &&& mxcsrCtrlMaskAll) • f).regs = none := by
    change (none : Option (Excl (DiscreteVal X86Regs))) • f.regs = none
    rw [hregs]; rfl
  have hrel' : X86MachineRel s (fragMxcsrCtrl (s.mxcsr &&& mxcsrCtrlMaskAll) • f) :=
    x86MachineRel_op_mxcsrCtrl hrel
  have hh' : extractGroundHeap s.mem (fragMxcsrCtrl (s.mxcsr &&& mxcsrCtrlMaskAll) • f) g = h := by
    rw [← hh]
    simp only [extractGroundHeap, X86MachineFrag.op_linux, fragMxcsrCtrl, AtomSep.LinuxMemFrag.empty_op]
  refine ⟨fragMxcsrCtrl (s.mxcsr &&& mxcsrCtrlMaskAll) • f, g, hg, hva, hsig, hregs', hrel', hh', ?_⟩
  refine ⟨fragWorld (fragMxcsrCtrl (s.mxcsr &&& mxcsrCtrlMaskAll)),
    (◯V f, ((UORA.unit : X86StopTraceUR), g)), ?_, ORA.ordN_refl _, hP⟩
  refine IncOrd.incN_ordN ⟨UORA.unit, OFE.Dist.of_eq ?_⟩
  rw [ucmra_unit_right_id]
  exact Prod.ext rfl (Prod.ext UORA.unit_left_id.symm UORA.unit_left_id.symm)

/-- Combine `fsBaseOwn` and `gsBaseOwn` into a single `GroundHoldsAtRaw` witness at `GroundHeap.empty`. -/
theorem fsBase_gsBase_full_holdsAt {s : X86.State}
    (hva : X86UserVaMapped s.mem) (hsig : X86SigStateInv s) :
    GroundHoldsAtRaw s GroundHeap.empty
      iprop(ownFrag (fragFsBase s.fsBase) ∗ ownFrag (fragGsBase s.gsBase)) := by
  have hrel : X86MachineRel s (fragFsBase s.fsBase • fragGsBase s.gsBase) :=
    ⟨trivial, ⟨DFrac.valid_own_one, rfl⟩, rfl, trivial, trivial,
     (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
     trivial, Nat.zero_le _,
     AtomSep.fdsRel_of_fs_fields_eq rfl rfl rfl rfl rfl rfl (AtomSep.fdsRel_unit s.os.fs), Nat.zero_le _,
     trivial, trivial, trivial, trivial, AtomSep.vaSlotsRelCore_unit x86VaSlotConfig s.mem,
     trivial, trivial, trivial, trivial, (fun _ h => nomatch h), fun _ => trivial⟩
  refine ⟨fragFsBase s.fsBase • fragGsBase s.gsBase, UORA.unit, UORA.unit_valid.validN,
    hva, hsig, rfl, hrel, ?_, ?_⟩
  · exact GroundHeap.ext (funext fun _ => rfl) (funext fun _ => rfl) (funext fun _ => funext fun _ => rfl)
  · rw [← ownFrag_op]; exact ORA.ordN_refl _

/-- Mint full physical-memory budget and initial VA-slot credits for state `s` on `GroundHeap.empty`. -/
theorem physMem_vaSlotsAt_holdsAt (g : AtomSep.VaGranularity) {s : X86.State}
    (hva : X86UserVaMapped s.mem) (hsig : X86SigStateInv s) :
    GroundHoldsAtRaw s GroundHeap.empty
      iprop(ownFrag (ofLinux (AtomSep.LinuxMemFrag.fragPhysMem s.os.physMemAvail)) ∗
        ownFrag (ofLinux (AtomSep.LinuxMemFrag.fragVaSlotsAt g
          (AtomSep.freeVaSlotsAtCore x86VaSlotConfig g s.mem)))) := by
  let f : X86MachineFrag :=
    ofLinux (AtomSep.LinuxMemFrag.fragPhysMem s.os.physMemAvail) •
      ofLinux (AtomSep.LinuxMemFrag.fragVaSlotsAt g
        (AtomSep.freeVaSlotsAtCore x86VaSlotConfig g s.mem))
  have hrel : X86MachineRel s f := by
    refine ⟨trivial, trivial, trivial, trivial, trivial,
      (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
      trivial, ?_,
      AtomSep.fdsRel_of_fs_fields_eq rfl rfl rfl rfl rfl rfl (AtomSep.fdsRel_unit s.os.fs), Nat.zero_le _,
      trivial, trivial, trivial, trivial, ?_,
      trivial, trivial, trivial, trivial, (fun _ h => nomatch h), fun _ => trivial⟩
    · change s.os.physMemAvail + 0 ≤ s.os.physMemAvail
      exact Nat.le_refl _
    · have hva_eq : f.linux.os.vaSlots =
          AtomSep.VaAccount.ofPool g { val := AtomSep.freeVaSlotsAtCore x86VaSlotConfig g s.mem } := by
        cases g <;> (change ({} : AtomSep.VaAccount) • _ = _; exact UORA.unit_left_id)
      rw [hva_eq]
      exact AtomSep.vaSlotsRelCore_freeVaSlots_at x86VaSlotConfig g s.mem
  refine ⟨f, UORA.unit, UORA.unit_valid.validN, hva, hsig, rfl, hrel, ?_, ?_⟩
  · exact GroundHeap.ext (funext fun _ => rfl) (funext fun _ => rfl) (funext fun _ => funext fun _ => rfl)
  · rw [← ownFrag_op]; exact ORA.ordN_refl _

/-- Mint `fsBaseOwn`, `gsBaseOwn`, full physical-memory budget, and initial VA-slot credits for
    state `s` simultaneously on `GroundHeap.empty`. -/
theorem fsBase_gsBase_physMem_vaSlotsAt_holdsAt (g : AtomSep.VaGranularity) {s : X86.State}
    (hva : X86UserVaMapped s.mem) (hsig : X86SigStateInv s) :
    GroundHoldsAtRaw s GroundHeap.empty
      iprop(ownFrag (fragFsBase s.fsBase) ∗ ownFrag (fragGsBase s.gsBase) ∗
        ownFrag (ofLinux (AtomSep.LinuxMemFrag.fragPhysMem s.os.physMemAvail)) ∗
        ownFrag (ofLinux (AtomSep.LinuxMemFrag.fragVaSlotsAt g
          (AtomSep.freeVaSlotsAtCore x86VaSlotConfig g s.mem)))) := by
  let f : X86MachineFrag :=
    fragFsBase s.fsBase • (fragGsBase s.gsBase •
      (ofLinux (AtomSep.LinuxMemFrag.fragPhysMem s.os.physMemAvail) •
        ofLinux (AtomSep.LinuxMemFrag.fragVaSlotsAt g
          (AtomSep.freeVaSlotsAtCore x86VaSlotConfig g s.mem))))
  have hrel : X86MachineRel s f := by
    refine ⟨trivial, ⟨DFrac.valid_own_one, rfl⟩, rfl, trivial, trivial,
      (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
      trivial, ?_,
      AtomSep.fdsRel_of_fs_fields_eq rfl rfl rfl rfl rfl rfl (AtomSep.fdsRel_unit s.os.fs), Nat.zero_le _,
      trivial, trivial, trivial, trivial, ?_,
      trivial, trivial, trivial, trivial, (fun _ h => nomatch h), fun _ => trivial⟩
    · change 0 + (0 + (s.os.physMemAvail + 0)) ≤ s.os.physMemAvail
      omega
    · have hva_eq : f.linux.os.vaSlots =
          AtomSep.VaAccount.ofPool g { val := AtomSep.freeVaSlotsAtCore x86VaSlotConfig g s.mem } := by
        change (UORA.unit : AtomSep.VaAccount) •
          ((UORA.unit : AtomSep.VaAccount) •
            ((UORA.unit : AtomSep.VaAccount) •
              (AtomSep.LinuxMemFrag.fragVaSlotsAt g
                (AtomSep.freeVaSlotsAtCore x86VaSlotConfig g s.mem)).os.vaSlots)) = _
        simp only [UORA.unit_left_id]; rfl
      change AtomSep.VaSlotsRelCore x86VaSlotConfig s.mem f.linux.os.vaSlots
      rw [hva_eq]
      exact AtomSep.vaSlotsRelCore_freeVaSlots_at x86VaSlotConfig g s.mem
  refine ⟨f, UORA.unit, UORA.unit_valid.validN, hva, hsig, rfl, hrel, ?_, ?_⟩
  · exact GroundHeap.ext (funext fun _ => rfl) (funext fun _ => rfl) (funext fun _ => funext fun _ => rfl)
  · rw [← ownFrag_op, ← ownFrag_op, ← ownFrag_op]; exact ORA.ordN_refl _

/-- Peel a `fragFsBaseAt dq v` conjunct without changing the extracted ground heap. -/
theorem peel_fsBase {s : X86.State} {h : GroundHeap} {dq : DFrac} {v : BitVec 64}
    {P : UPred X86WorldUR}
    (hp : GroundHoldsAtRaw s h iprop(ownFrag (fragFsBaseAt dq v) ∗ P)) :
    s.fsBase = v ∧ GroundHoldsAtRaw s h P := by
  refine ⟨fsBaseOwn_sound (entails BI.sep_elim_left hp), entails BI.sep_elim_right hp⟩

/-- Peel a `fragGsBase v` conjunct without changing the extracted ground heap. -/
theorem peel_gsBase {s : X86.State} {h : GroundHeap} {v : BitVec 64}
    {P : UPred X86WorldUR}
    (hp : GroundHoldsAtRaw s h iprop(ownFrag (fragGsBase v) ∗ P)) :
    s.gsBase = v ∧ GroundHoldsAtRaw s h P := by
  refine ⟨gsBaseOwn_sound (entails BI.sep_elim_left hp), entails BI.sep_elim_right hp⟩

/-- Peel a `fragCpu c` conjunct without changing the extracted ground heap. -/
theorem peel_cpuOwn {s : X86.State} {h : GroundHeap} {c : CpuProfile}
    {P : UPred X86WorldUR}
    (hp : GroundHoldsAtRaw s h iprop(ownFrag (fragCpu c) ∗ P)) :
    s.cpu = c ∧ GroundHoldsAtRaw s h P := by
  refine ⟨cpuOwn_sound (entails BI.sep_elim_left hp), entails BI.sep_elim_right hp⟩

/-- Peel a `fragMxcsrCtrl ctrl` conjunct without changing the extracted ground heap. -/
theorem peel_mxcsrCtrlOwn {s : X86.State} {h : GroundHeap} {ctrl : BitVec 32}
    {P : UPred X86WorldUR}
    (hp : GroundHoldsAtRaw s h iprop(ownFrag (fragMxcsrCtrl ctrl) ∗ P)) :
    (s.mxcsr &&& mxcsrCtrlMaskAll) = ctrl ∧ GroundHoldsAtRaw s h P := by
  refine ⟨mxcsrCtrlOwn_sound (entails BI.sep_elim_left hp), entails BI.sep_elim_right hp⟩

/-- Exact peeling of an `ownM (groundWorld h1 hv1)` left conjunct. -/
theorem peel_ownM {s : X86.State} {h h1 : GroundHeap} {hv1 : h1.GhostValid} {P2 : UPred X86WorldUR}
    (hp : GroundHoldsAtRaw s h iprop(UPred.ownM (groundWorld h1 hv1) ∗ P2)) :
    ∃ h2, h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧ GroundHoldsAtRaw s h2 P2 := by
  obtain ⟨f, g, hg, hva, hsig, hregs, hrel, hh, w1, w2, hord, hinc1, hP2⟩ := hp
  obtain ⟨r0, hr0⟩ := OrdIncN.ordN_incN hord
  obtain ⟨r1, hr1⟩ := OrdIncN.ordN_incN hinc1
  have heq : (◯V f, ((UORA.unit : X86StopTraceUR), g)) =
      groundWorld h1 hv1 • (w2 • (r1 • r0)) := by
    have e0 := OFE.Discrete.discrete_0 hr0
    have e1 := OFE.Discrete.discrete_0 hr1
    dsimp only at e0 e1
    rw [e0, e1]; ac_rfl
  rcases hwr : w2 • (r1 • r0) with ⟨m2, st2, g2⟩
  rw [hwr] at heq
  have hm_eq := congrArg Prod.fst heq
  have hg_eq := congrArg (fun p => p.2.2) heq
  rcases m2 with ⟨ma2, f2⟩
  have hma2 : ma2 = none := by
    have ha := congrArg View.auth hm_eq
    cases ma2 with
    | none => rfl
    | some _ => nomatch ha
  subst hma2
  have hf_eq : f = groundPhysFrag h1.phys • f2 := congrArg View.frag hm_eq
  have hg_eq' : g = groundGhostUR h1 hv1 • g2 := hg_eq
  have hrel_op : X86MachineRel s (groundPhysFrag h1.phys • f2) := hf_eq ▸ hrel
  have hrel2 : X86MachineRel s f2 :=
    x86MachineRel_mono_left (ORA.comm (x := groundPhysFrag h1.phys) (y := f2) ▸ hrel_op)
  have hregs2 : f2.regs = none := by
    have hr := congrArg X86MachineFrag.regs hf_eq
    rw [hregs] at hr; exact (opt_none_op_id f2.regs).symm.trans hr.symm
  have hg_op : ✓{0} (groundGhostUR h1 hv1 • g2) := hg_eq' ▸ hg
  have hg2 : ✓{0} g2 := ORA.validN_op_right hg_op
  have hst2 : st2 = UORA.unit := by
    have hst_eq := congrArg (fun p => p.2.1) heq
    change (UORA.unit : X86StopTraceUR) = (UORA.unit : X86StopTraceUR) • st2 at hst_eq
    rw [UORA.unit_left_id] at hst_eq; exact hst_eq.symm
  subst hst2
  have hP2' : P2 0 ⟨(◯V f2, ((UORA.unit : X86StopTraceUR), g2)),
      x86WorldUR_validN_of_rel_ghost hva hsig hrel2 hg2⟩ :=
    UPred.mono P2 hP2 (IncOrd.incN_ordN ⟨r1 • r0, OFE.Dist.of_eq hwr.symm⟩) (Nat.le_refl 0)
  let h2 := extractGroundHeap s.mem f2 g2
  have hdisj : h1.Disjoint h2 :=
    GroundHeap.disjoint_symm (extractGroundHeap_disjoint_groundWorld
      (ORA.comm (x := groundPhysFrag h1.phys) (y := f2) ▸ hrel_op)
      (ORA.comm (x := groundGhostUR h1 hv1) (y := g2) ▸ hg_op))
  have hsub : (h1.union h2).Sub h := by
    rw [← hh, hf_eq, hg_eq']
    exact extractGroundHeap_sub_op_groundWorld hrel_op hg_op
  exact ⟨h2, hdisj, hsub, f2, g2, hg2, hva, hsig, hregs2, hrel2, rfl, hP2'⟩

/-- Peel a `fragPtsToUninit addr len` left conjunct (`len ≤ 2^64`). -/
theorem peel_fragPtsToUninit {s : X86.State} {h : GroundHeap} {addr : BitVec 64} {len : Nat}
    {P2 : UPred X86WorldUR} (hlen : len ≤ 2 ^ 64)
    (hp : GroundHoldsAtRaw s h iprop(ownFrag (fragPtsToUninit addr len) ∗ P2)) :
    let h1 : GroundHeap :=
      { phys := fun a => if (a - addr).toNat < len then some (.rw (s.mem.read8 a)) else none }
    ∃ h2, h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧ GroundHoldsAtRaw s h2 P2 := by
  intro h1
  obtain ⟨f, g, hg, hva, hsig, hregs, hrel, hh, w1, w2, hord, hinc1, hP2⟩ := hp
  obtain ⟨r0, hr0⟩ := OrdIncN.ordN_incN hord
  obtain ⟨r1, hr1⟩ := OrdIncN.ordN_incN hinc1
  have heq : (◯V f, ((UORA.unit : X86StopTraceUR), g)) =
      fragWorld (fragPtsToUninit addr len) • (w2 • (r1 • r0)) := by
    have e0 := OFE.Discrete.discrete_0 hr0
    have e1 := OFE.Discrete.discrete_0 hr1
    dsimp only at e0 e1
    rw [e0, e1]; ac_rfl
  rcases hwr : w2 • (r1 • r0) with ⟨m2, st2, g2⟩
  rw [hwr] at heq
  have hm_eq := congrArg Prod.fst heq
  have hg_eq := congrArg (fun p => p.2.2) heq
  rcases m2 with ⟨ma2, f2⟩
  have hma2 : ma2 = none := by
    have ha := congrArg View.auth hm_eq
    cases ma2 with
    | none => rfl
    | some _ => nomatch ha
  subst hma2
  have hf_eq : f = fragPtsToUninit addr len • f2 := congrArg View.frag hm_eq
  have hg_eq' : g = g2 := by
    change g = (UORA.unit : GhostUR) • g2 at hg_eq; rwa [UORA.unit_left_id] at hg_eq
  subst hg_eq'
  have hrel_op : X86MachineRel s (fragPtsToUninit addr len • f2) := hf_eq ▸ hrel
  have hrel2 : X86MachineRel s f2 :=
    x86MachineRel_mono_left (ORA.comm (x := fragPtsToUninit addr len) (y := f2) ▸ hrel_op)
  have hregs2 : f2.regs = none := by
    have hr := congrArg X86MachineFrag.regs hf_eq
    rw [hregs] at hr; exact (opt_none_op_id f2.regs).symm.trans hr.symm
  have hst2 : st2 = UORA.unit := by
    have hst_eq := congrArg (fun p => p.2.1) heq
    change (UORA.unit : X86StopTraceUR) = (UORA.unit : X86StopTraceUR) • st2 at hst_eq
    rw [UORA.unit_left_id] at hst_eq; exact hst_eq.symm
  subst hst2
  have hP2' : P2 0 ⟨(◯V f2, ((UORA.unit : X86StopTraceUR), g)),
      x86WorldUR_validN_of_rel_ghost hva hsig hrel2 hg⟩ :=
    UPred.mono P2 hP2 (IncOrd.incN_ordN ⟨r1 • r0, OFE.Dist.of_eq hwr.symm⟩) (Nat.le_refl 0)
  let h2 := extractGroundHeap s.mem f2 g
  have hdisj : h1.Disjoint h2 := by
    refine ⟨fun a => ?_, fun _ => .inl rfl, fun _ _ => .inl rfl,
      fun _ _ _ _ hp' => by rcases hp' with ⟨h, _⟩ | ⟨_, h⟩ <;> nomatch h⟩
    by_cases hlt : (a - addr).toNat < len
    · right; left
      cases hfa : f2.linux.dataMem a with
      | none => simp [h2, extractGroundHeap, physOfDataMem, hfa]
      | some c2 =>
        exfalso
        have hcomb : (fragPtsToUninit addr len • f2).linux.dataMem a =
            some ((Csum.inl (Excl.excl ⟨.uninit⟩) : DataCellUR) • c2) := by
          change ((fragPtsToUninit addr len).linux.dataMem a • f2.linux.dataMem a) = _
          simp only [fragPtsToUninit, ofLinux, AtomSep.LinuxMemFrag.fragPtsToUninit, hlen, hlt,
            ↓reduceIte, hfa]; rfl
        have hcell := hrel_op.2.2.2.2.2.1 a _ hcomb
        rcases c2 with (⟨⟨_⟩⟩ | _) | ⟨_, _⟩ | _ <;> exact False.elim hcell
    · exact .inl (by dsimp only [h1]; simp only [hlt, ↓reduceIte])
  have hsub : (h1.union h2).Sub h := by
    rw [← hh, hf_eq]
    refine ⟨fun a c hc => ?_, fun γ m ha => ha, fun γ k v hf' => hf'⟩
    dsimp only [GroundHeap.union, h1] at hc
    by_cases hlt : (a - addr).toNat < len
    · simp only [hlt, ↓reduceIte] at hc; injection hc with heq; subst heq
      have hfa : f2.linux.dataMem a = none := by
        cases hfa' : f2.linux.dataMem a with
        | none => rfl
        | some c2 =>
          exfalso
          have hcomb : (fragPtsToUninit addr len • f2).linux.dataMem a =
              some ((Csum.inl (Excl.excl ⟨.uninit⟩) : DataCellUR) • c2) := by
            change ((fragPtsToUninit addr len).linux.dataMem a • f2.linux.dataMem a) = _
            simp only [fragPtsToUninit, ofLinux, AtomSep.LinuxMemFrag.fragPtsToUninit, hlen, hlt,
              ↓reduceIte, hfa']; rfl
          have hcell := hrel_op.2.2.2.2.2.1 a _ hcomb
          rcases c2 with (⟨⟨_⟩⟩ | _) | ⟨_, _⟩ | _ <;> exact False.elim hcell
      refine .inl ?_
      dsimp only [extractGroundHeap, physOfDataMem]
      have hcomb : (fragPtsToUninit addr len • f2).linux.dataMem a = some (.inl (.excl ⟨.uninit⟩)) := by
        change ((fragPtsToUninit addr len).linux.dataMem a • f2.linux.dataMem a) = _
        simp only [fragPtsToUninit, ofLinux, AtomSep.LinuxMemFrag.fragPtsToUninit, hlen, hlt,
          ↓reduceIte, hfa]; rfl
      rw [hcomb]
    · simp only [hlt, ↓reduceIte] at hc
      have hcomb : (fragPtsToUninit addr len • f2).linux.dataMem a = f2.linux.dataMem a := by
        change ((fragPtsToUninit addr len).linux.dataMem a • f2.linux.dataMem a) = _
        simp only [fragPtsToUninit, ofLinux, AtomSep.LinuxMemFrag.fragPtsToUninit, hlen, hlt,
          ↓reduceIte, opt_none_op_id]
      exact .inl (by dsimp only [extractGroundHeap, physOfDataMem] at hc ⊢; rw [hcomb]; exact hc)
  exact ⟨h2, hdisj, hsub, f2, g, hg, hva, hsig, hregs2, hrel2, rfl, hP2'⟩

end GroundHoldsAtRaw

/-! ## 5. Ground Traced Adequacy (`ground_reachesEff_stop_adequacy`) -/

/-- Lift a `ReachesEffRaw` derivation over `X86.stepEffects` directly into concrete
    `X86.StepReachesTrace`, framing any disjoint caller ground heap `h_frame` across the entire
    execution and extracting `AsmCore.ctTrace? eff = some (ctPost sf.rip (X86Regs.ofState sf))`. -/
theorem ground_reachesEff_stop_adequacy {prog : X86.Program}
    {s0 : X86.State} {entryPc : BitVec 64}
    {h_pre h_frame : GroundHeap} {frozenDom : BitVec 64 → Bool}
    {ctx P_pre : UPred X86WorldUR}
    {P_reg : BitVec 64 → X86Regs → Prop}
    {R_post : BitVec 64 → X86Regs → UPred X86WorldUR}
    {ctPost : BitVec 64 → X86Regs → List X86.Effect}
    (hns : ∀ pc' rb', NoStopUPred (R_post pc' rb'))
    (hrun : s0.status = .Running)
    (hpc : s0.rip = entryPc)
    (hva : X86UserVaMapped s0.mem)
    (hsig : X86SigStateInv s0)
    (hd : h_pre.Disjoint h_frame)
    (hm : (h_pre.union h_frame).Matches s0.mem)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hctx : ownFrag (fragMemPool s0.mem frozenDom) ⊢ |==> ctx)
    (hpre : GroundHoldsAtRaw s0 h_pre P_pre)
    (hreach :
      ReachesEffRaw prog (fun _ _ => False) entryPc
        iprop(ctx ∗ ownFrag (fragRegs (X86Regs.ofState s0)) ∗ P_pre ∗ ownEffFrag (initEffFrag none))
        (fun pc' => iprop(∃ rb', ⌜P_reg pc' rb'⌝ ∗ ownFrag (fragRegs rb') ∗ R_post pc' rb' ∗
          ownEffFrag (fragEffCtTrace (ctPost pc' rb'))))) :
    X86.StepReachesTrace prog
      (fun sf eff =>
        ∃ h_post : GroundHeap,
          sf.status = .Running ∧
          P_reg sf.rip (X86Regs.ofState sf) ∧
          h_post.Disjoint h_frame ∧
          (h_post.union h_frame).Matches sf.mem ∧
          GroundHoldsAtRaw sf h_post (R_post sf.rip (X86Regs.ofState sf)) ∧
          AsmCore.ctTrace? eff = some (ctPost sf.rip (X86Regs.ofState sf)))
      s0 [] := by
  have hm_frame : h_frame.Matches s0.mem := GroundHeap.matches_union_right hd hm
  let onStop : StopPredCore X86.State := fun tr sf =>
    ∃ h_post : GroundHeap,
      sf.status = .Running ∧
      P_reg sf.rip (X86Regs.ofState sf) ∧
      h_post.Disjoint h_frame ∧
      (h_post.union h_frame).Matches sf.mem ∧
      GroundHoldsAtRaw sf h_post (R_post sf.rip (X86Regs.ofState sf)) ∧
      AsmCore.ctTrace? (traceEffectsCore (X86.stepEffects prog) tr) =
        some (ctPost sf.rip (X86Regs.ofState sf))
  -- Step 1: Continuation entailment at every return `pc'`.
  let F : UPred X86WorldUR :=
    iprop(ownStopTrace onStop ∗ ownEffFrag (fragEffSynced true) ∗
      UPred.ownM (groundWorld h_frame hm_frame.2))
  have hcont : ∀ pc',
      iprop((∃ rb', ⌜P_reg pc' rb'⌝ ∗ ownFrag (fragRegs rb') ∗ R_post pc' rb' ∗
          ownEffFrag (fragEffCtTrace (ctPost pc' rb'))) ∗ F) ⊢
        ExecAtEffRaw prog (fun _ _ => False) pc' := by
    intro pc'
    unfold ExecAtEffRaw
    refine BI.forall_intro fun box => BI.forall_intro fun horizon => BI.forall_intro fun tr =>
      BI.forall_intro fun eff => BI.forall_intro fun memCap => BI.forall_intro fun synced =>
      BI.forall_intro fun sf => BI.wand_intro (BI.wand_intro ?_)
    refine (?_ : _ ⊢ ⌜sf.status = .Running ∧ box.val tr sf⌝).trans
      (BI.pure_elim' fun ⟨hsf_run, hbox⟩ =>
        BIUpdate.intro.trans (BIUpdate.mono (BI.pure_intro (SafeRunTraceEffCore.stop hsf_run (.inl hbox)))))
    intro n ⟨w, hw⟩ hsat
    have hw0_v : ✓{0} w := ORA.validN_of_le (Nat.zero_le n) hw
    have hsat0 :
        iprop((((∃ rb', ⌜P_reg pc' rb'⌝ ∗ ownFrag (fragRegs rb') ∗ R_post pc' rb' ∗
              ownEffFrag (fragEffCtTrace (ctPost pc' rb'))) ∗ F) ∗
            ⌜sf.status = .Running ∧ sf.rip = pc' ∧ tr.getLast? = some sf ∧
              (synced = true → eff = traceEffectsCore (X86.stepEffects prog) tr)⌝) ∗
          (StateInterp sf ∗ StopTraceEffInterp box.val tr true eff memCap horizon synced)) 0 ⟨w, hw0_v⟩ :=
      UPred.mono _ hsat (ORA.ordN_refl w) (Nat.zero_le n)
    rcases hsat0 with ⟨wA, wSI, hdw_ord, hA, hSI⟩
    rcases hA with ⟨wB, wPure, hdwA_ord, hB, hrun_pc⟩
    rcases hrun_pc with ⟨hsf_run, hsf_pc, hlast, hsync⟩
    rcases hB with ⟨wPost, wF, hdwB_ord, ⟨Qpost, ⟨rb', rfl⟩, hPost⟩, hF⟩
    rcases hPost with ⟨wPReg, wPost1, hdwP_ord, hPreg, hPost1⟩
    rcases hPost1 with ⟨wRegs, wPost2, hdwP1_ord, hincRegs_ord, hPost2⟩
    rcases hPost2 with ⟨wRPost, wCt, hdwP2_ord, hRPost, hincCt_ord⟩
    rcases hF with ⟨wStop, wF1, hdwF_ord, hincStop_ord, hF1⟩
    rcases hF1 with ⟨wSync, wFr, hdwF1_ord, hincSync_ord, hincFr_ord⟩
    rcases hSI with ⟨wState, wTrace, hdwSI_ord, hincState_ord, hincTrace_ord⟩
    obtain ⟨r0, e0⟩ := OrdIncN.ordN_incN hdw_ord
    obtain ⟨r1, e1⟩ := OrdIncN.ordN_incN hdwA_ord
    obtain ⟨r2, e2⟩ := OrdIncN.ordN_incN hdwB_ord
    obtain ⟨r3, e3⟩ := OrdIncN.ordN_incN hdwP_ord
    obtain ⟨r4, e4⟩ := OrdIncN.ordN_incN hdwP1_ord
    obtain ⟨r5, e5⟩ := OrdIncN.ordN_incN hdwP2_ord
    obtain ⟨r6, e6⟩ := OrdIncN.ordN_incN hdwF_ord
    obtain ⟨r7, e7⟩ := OrdIncN.ordN_incN hdwF1_ord
    obtain ⟨r8, e8⟩ := OrdIncN.ordN_incN hdwSI_ord
    obtain ⟨rRegs, eRegs⟩ := OrdIncN.ordN_incN hincRegs_ord
    obtain ⟨rCt, eCt⟩ := OrdIncN.ordN_incN hincCt_ord
    obtain ⟨rStop, eStop⟩ := OrdIncN.ordN_incN hincStop_ord
    obtain ⟨rSync, eSync⟩ := OrdIncN.ordN_incN hincSync_ord
    obtain ⟨rFr, eFr⟩ := OrdIncN.ordN_incN hincFr_ord
    obtain ⟨rState, eState⟩ := OrdIncN.ordN_incN hincState_ord
    obtain ⟨rTrace, eTrace⟩ := OrdIncN.ordN_incN hincTrace_ord
    let rRest : X86WorldUR :=
      ORA.op r0 (ORA.op r1 (ORA.op r2 (ORA.op r3 (ORA.op r4 (ORA.op r5 (ORA.op r6 (ORA.op r7
        (ORA.op r8 (ORA.op rRegs (ORA.op rCt (ORA.op rStop (ORA.op rSync (ORA.op rFr
          (ORA.op rState (ORA.op rTrace (ORA.op wPure wPReg))))))))))))))))
    let wSI' : X86WorldUR :=
      (authState sf, (AtomSep.authStopTraceEffCore box.val tr true eff false memCap horizon synced,
        (UORA.unit : GhostUR)))
    let wStop' : X86WorldUR := stopTraceWorld (AtomSep.fragStopTraceCore (DivW := X86.X86DivW) onStop)
    let wSync' : X86WorldUR := stopTraceWorld (AtomSep.fragEffCore (State := X86.State) (fragEffSynced true))
    let wCt' : X86WorldUR := stopTraceWorld (AtomSep.fragEffCore (State := X86.State) (fragEffCtTrace (ctPost pc' rb')))
    let wFr' : X86WorldUR := groundWorld h_frame hm_frame.2
    let wRegs' : X86WorldUR := fragWorld (fragRegs rb')
    have hw_eq : w =
        ORA.op wSI' (ORA.op wStop' (ORA.op wSync' (ORA.op wCt'
          (ORA.op wFr' (ORA.op wRegs' (ORA.op wRPost rRest)))))) := by
      have d0 := OFE.Discrete.discrete_0 e0
      have d1 := OFE.Discrete.discrete_0 e1
      have d2 := OFE.Discrete.discrete_0 e2
      have d3 := OFE.Discrete.discrete_0 e3
      have d4 := OFE.Discrete.discrete_0 e4
      have d5 := OFE.Discrete.discrete_0 e5
      have d6 := OFE.Discrete.discrete_0 e6
      have d7 := OFE.Discrete.discrete_0 e7
      have d8 := OFE.Discrete.discrete_0 e8
      have dRegs := OFE.Discrete.discrete_0 eRegs
      have dCt := OFE.Discrete.discrete_0 eCt
      have dStop := OFE.Discrete.discrete_0 eStop
      have dSync := OFE.Discrete.discrete_0 eSync
      have dFr := OFE.Discrete.discrete_0 eFr
      have dState := OFE.Discrete.discrete_0 eState
      have dTrace := OFE.Discrete.discrete_0 eTrace
      dsimp only [StateInterp, StopTraceEffInterp, ownFrag, ownEffFrag, ownStopTrace] at d0 d1 d2 d3 d4 d5 d6 d7 d8 dRegs dCt dStop dSync dFr dState dTrace
      have hsi_eq :
          wSI' =
          ORA.op (authState sf, ((UORA.unit : X86StopTraceUR), (UORA.unit : GhostUR)))
            (stopTraceWorld (AtomSep.authStopTraceEffCore box.val tr true eff false memCap horizon synced)) :=
        Prod.ext ucmra_unit_right_id.symm (Prod.ext UORA.unit_left_id.symm UORA.unit_left_id.symm)
      rw [d0, d1, d2, d3, d4, d5, d6, d7, d8, dRegs, dCt, dStop, dSync, dFr, dState, dTrace, hsi_eq]
      dsimp only [rRest, wStop', wSync', wCt', wFr', wRegs']; ac_rfl
    have hw0 : ✓{0} w := hw0_v
    rw [hw_eq] at hw0
    -- Extract stop predicate, synced = true, and ctTrace? eff = some (ctPost pc' rb').
    have hst_v : ✓{0} (ORA.op (AtomSep.authStopTraceEffCore box.val tr true eff false memCap horizon synced)
        (ORA.op (AtomSep.fragStopTraceCore (DivW := X86.X86DivW) onStop)
          (ORA.op (AtomSep.fragEffCore (State := X86.State) (fragEffSynced true))
            (AtomSep.fragEffCore (State := X86.State) (fragEffCtTrace (ctPost pc' rb')))))) := by
      have hv_st := hw0.2.1
      change ✓{0} (ORA.op (AtomSep.authStopTraceEffCore box.val tr true eff false memCap horizon synced)
        (ORA.op (AtomSep.fragStopTraceCore (DivW := X86.X86DivW) onStop)
          (ORA.op (AtomSep.fragEffCore (State := X86.State) (fragEffSynced true))
            (ORA.op (AtomSep.fragEffCore (State := X86.State) (fragEffCtTrace (ctPost pc' rb')))
              (ORA.op (UORA.unit : X86StopTraceUR)
                (ORA.op (UORA.unit : X86StopTraceUR) (ORA.op wRPost.2.1 rRest.2.1))))))) at hv_st
      have hre :
          ORA.op (AtomSep.authStopTraceEffCore box.val tr true eff false memCap horizon synced)
            (ORA.op (AtomSep.fragStopTraceCore (DivW := X86.X86DivW) onStop)
              (ORA.op (AtomSep.fragEffCore (State := X86.State) (fragEffSynced true))
                (ORA.op (AtomSep.fragEffCore (State := X86.State) (fragEffCtTrace (ctPost pc' rb')))
                  (ORA.op (UORA.unit : X86StopTraceUR)
                    (ORA.op (UORA.unit : X86StopTraceUR) (ORA.op wRPost.2.1 rRest.2.1)))))) =
          ORA.op (ORA.op (AtomSep.authStopTraceEffCore box.val tr true eff false memCap horizon synced)
            (ORA.op (AtomSep.fragStopTraceCore (DivW := X86.X86DivW) onStop)
              (ORA.op (AtomSep.fragEffCore (State := X86.State) (fragEffSynced true))
                (AtomSep.fragEffCore (State := X86.State) (fragEffCtTrace (ctPost pc' rb'))))))
            (ORA.op (UORA.unit : X86StopTraceUR)
              (ORA.op (UORA.unit : X86StopTraceUR) (ORA.op wRPost.2.1 rRest.2.1))) := by ac_rfl
      exact ORA.validN_op_left (hre ▸ hv_st)
    obtain ⟨hstop_r, _, _, _, hct_r, _, _, _, _, _, _, hsync_r⟩ :=
      (View.auth_one_op_frag_validN_iff
        (R := StopTraceViewRelCore X86.State X86.X86DivW) (n := 0)).mp hst_v
    have hbox_eq : box.val = onStop := by
      have hag := hstop_r (toAgree ⟨Sum.inl (fun _ => onStop)⟩) rfl
      have heq :
          (Sum.inl (fun _ => box.val) : Sum (AtomSep.StopPredMonCore X86.State) (Bool → X86.State → Prop)) =
            Sum.inl (fun _ => onStop) :=
        congrArg DiscreteVal.val (toAgree.inj hag.symm)
      injection heq with hfun
      exact congrFun hfun false
    have hsynced_eq : synced = true := by
      have hag := hsync_r (toAgree ⟨true⟩) (by
        change (ORA.op (UORA.unit : AtomSep.EffFragCore X86.X86DivW)
          (ORA.op (fragEffSynced true) (fragEffCtTrace (ctPost pc' rb')))).synced = some (toAgree ⟨true⟩)
        rw [UORA.unit_left_id]; rfl)
      exact congrArg DiscreteVal.val (toAgree.inj hag.symm)
    have hct_eq : AsmCore.ctTrace? eff = some (ctPost pc' rb') := by
      have hslot :
          (ORA.op (UORA.unit : AtomSep.EffFragCore X86.X86DivW)
            (ORA.op (fragEffSynced true) (fragEffCtTrace (ctPost pc' rb')))).ct =
          .own (ctPost pc' rb') := by
        rw [UORA.unit_left_id]; rfl
      change AtomSep.TrackSlot.Rel (fun ct => AsmCore.ctTrace? eff = some ct)
        (ORA.op (UORA.unit : AtomSep.EffFragCore X86.X86DivW)
          (ORA.op (fragEffSynced true) (fragEffCtTrace (ctPost pc' rb')))).ct at hct_r
      rw [hslot] at hct_r
      exact hct_r
    -- Extract machine & ghost components for `h_post` and `h_frame`.
    rcases wRPost with ⟨mPost, stPost, gPost⟩
    have hm_tot : ✓{0} (ORA.op (authState sf)
        (ORA.op (◯V (groundPhysFrag h_frame.phys) : X86MachineUR)
          (ORA.op (◯V (fragRegs rb') : X86MachineUR) mPost))) := by
      have hv_m := hw0.1
      change ✓{0} (ORA.op (authState sf) (ORA.op (UORA.unit : X86MachineUR) (ORA.op (UORA.unit : X86MachineUR)
        (ORA.op (UORA.unit : X86MachineUR) (ORA.op (◯V (groundPhysFrag h_frame.phys) : X86MachineUR)
          (ORA.op (◯V (fragRegs rb') : X86MachineUR) (ORA.op mPost rRest.1))))))) at hv_m
      have hre :
          ORA.op (authState sf) (ORA.op (UORA.unit : X86MachineUR) (ORA.op (UORA.unit : X86MachineUR)
            (ORA.op (UORA.unit : X86MachineUR) (ORA.op (◯V (groundPhysFrag h_frame.phys) : X86MachineUR)
              (ORA.op (◯V (fragRegs rb') : X86MachineUR) (ORA.op mPost rRest.1)))))) =
          ORA.op (ORA.op (authState sf)
            (ORA.op (◯V (groundPhysFrag h_frame.phys) : X86MachineUR)
              (ORA.op (◯V (fragRegs rb') : X86MachineUR) mPost))) rRest.1 := by
        rw [UORA.unit_left_id, UORA.unit_left_id, UORA.unit_left_id]; ac_rfl
      exact ORA.validN_op_left (hre ▸ hv_m)
    rcases mPost with ⟨maPost, fPost⟩
    have hmaPost_none : maPost = none := by
      cases maPost with
      | none => rfl
      | some pa =>
        rcases pa with ⟨dq, _⟩
        dsimp only [ORA.ValidN, View.ValidN, ORA.op, View.Op, authState, optionOp] at hm_tot
        exact False.elim (dfrac_not_validN_own_one_op dq hm_tot.1)
    subst hmaPost_none
    obtain ⟨hsf_va, hsf_sig, hrel_all⟩ :=
      (View.auth_one_op_frag_validN_iff (R := X86WorldViewRel) (n := 0)).mp hm_tot
    have hrel_regs_post : X86MachineRel sf (fragRegs rb' • fPost) :=
      x86MachineRel_mono_left (ORA.comm (x := groundPhysFrag h_frame.phys) (y := fragRegs rb' • fPost) ▸ hrel_all)
    have hregs_post : fPost.regs = none := by
      cases hrf : fPost.regs with
      | none => rfl
      | some _ =>
        have h1 := hrel_regs_post.1
        change ExclOptRel _ (some (Excl.excl ⟨rb'⟩) • fPost.regs) at h1
        rw [hrf] at h1; exact False.elim h1
    have hrb'_eq : rb' = X86Regs.ofState sf := by
      have h1 := hrel_regs_post.1
      change ExclOptRel _ (some (Excl.excl ⟨rb'⟩) • fPost.regs) at h1
      rw [hregs_post, opt_op_none_id] at h1; exact h1.symm
    have hrel_post_fr : X86MachineRel sf (fPost • groundPhysFrag h_frame.phys) :=
      x86MachineRel_mono_left
        (f2 := fragRegs rb')
        ((by ac_rfl : groundPhysFrag h_frame.phys • (fragRegs rb' • fPost) =
          (fPost • groundPhysFrag h_frame.phys) • fragRegs rb') ▸ hrel_all)
    have hrel_post : X86MachineRel sf fPost := x86MachineRel_mono_left hrel_post_fr
    have hg_post_fr : ✓{0} (gPost • groundGhostUR h_frame hm_frame.2) := by
      have hv_g := hw0.2.2
      change ✓{0} (ORA.op (UORA.unit : GhostUR) (ORA.op (UORA.unit : GhostUR) (ORA.op (UORA.unit : GhostUR)
        (ORA.op (UORA.unit : GhostUR) (ORA.op (groundGhostUR h_frame hm_frame.2)
          (ORA.op (UORA.unit : GhostUR) (ORA.op gPost rRest.2.2))))))) at hv_g
      have hre :
          ORA.op (UORA.unit : GhostUR) (ORA.op (UORA.unit : GhostUR) (ORA.op (UORA.unit : GhostUR)
            (ORA.op (UORA.unit : GhostUR) (ORA.op (groundGhostUR h_frame hm_frame.2)
              (ORA.op (UORA.unit : GhostUR) (ORA.op gPost rRest.2.2)))))) =
          ORA.op (ORA.op gPost (groundGhostUR h_frame hm_frame.2)) rRest.2.2 := by
        rw [UORA.unit_left_id, UORA.unit_left_id, UORA.unit_left_id, UORA.unit_left_id, UORA.unit_left_id]
        ac_rfl
      exact ORA.validN_op_left (hre ▸ hv_g)
    have hg_post : ✓{0} gPost := ORA.validN_op_left hg_post_fr
    have hwRPost_v : ✓{0} ((◯V fPost : X86MachineUR), (stPost, gPost)) := by
      have hre :
          ORA.op wSI' (ORA.op wStop' (ORA.op wSync' (ORA.op wCt'
            (ORA.op wFr' (ORA.op wRegs' (ORA.op ((◯V fPost : X86MachineUR), (stPost, gPost)) rRest)))))) =
          ORA.op ((◯V fPost : X86MachineUR), (stPost, gPost))
            (ORA.op wSI' (ORA.op wStop' (ORA.op wSync' (ORA.op wCt'
              (ORA.op wFr' (ORA.op wRegs' rRest)))))) := by ac_rfl
      exact ORA.validN_op_left (hre ▸ hw0)
    have hRPost_clean : R_post pc' rb' 0
        ⟨(◯V fPost, ((UORA.unit : X86StopTraceUR), gPost)),
         x86WorldUR_validN_of_rel_ghost hsf_va hsf_sig hrel_post hg_post⟩ :=
      hns pc' rb' 0 ((◯V fPost : X86MachineUR), (stPost, gPost)) hwRPost_v hRPost
    let h_post : GroundHeap := extractGroundHeap sf.mem fPost gPost
    have hd_post : h_post.Disjoint h_frame :=
      extractGroundHeap_disjoint_groundWorld hrel_post_fr hg_post_fr
    have hm_post : h_post.Matches sf.mem := extractGroundHeap_matches hrel_post hg_post
    have hm_frame_sf : h_frame.Matches sf.mem := by
      have hrel_fr : X86MachineRel sf (groundPhysFrag h_frame.phys) :=
        x86MachineRel_mono_left (ORA.comm (x := fPost) (y := groundPhysFrag h_frame.phys) ▸ hrel_post_fr)
      refine ⟨fun a c hc => ?_, hm_frame.2⟩
      have hcell := hrel_fr.2.2.2.2.2.1 a (groundCellToDataCell c) (by
        dsimp only [groundPhysFrag, ofLinux]; rw [hc]; rfl)
      cases c with
      | rw b | ro b =>
        obtain ⟨_, b', hag, hnlf, hr8, hperm⟩ := hcell
        have : b' = b := congrArg DiscreteVal.val (Agree.toAgree_inj hag.symm)
        subst this; exact ⟨hr8, hperm, hnlf⟩
      | protNone | lazy => exact hcell
    refine ⟨hsf_run, ?_⟩
    rw [hbox_eq]
    refine ⟨h_post, hsf_run, ?_, hd_post, GroundHeap.union_matches hd_post hm_post hm_frame_sf, ?_, ?_⟩
    · rw [hsf_pc, ← hrb'_eq]; exact hPreg
    · rw [hsf_pc, ← hrb'_eq]
      exact ⟨fPost, gPost, hg_post, hsf_va, hsf_sig, hregs_post, hrel_post, rfl, hRPost_clean⟩
    · rw [hsf_pc, ← hrb'_eq, ← hsync hsynced_eq]; exact hct_eq
  -- Step 2: Frame `F` onto `hreach`, discharge `ctx` via `hctx`, and feed `hcont`.
  have hreach_F := ReachesEffRaw.frame F hreach
  have hpre_bupd :
      iprop((ownFrag (fragMemPool s0.mem frozenDom) ∗ ownFrag (fragRegs (X86Regs.ofState s0)) ∗
          P_pre ∗ ownEffFrag (initEffFrag none)) ∗ F) ⊢
        |==> iprop((ctx ∗ ownFrag (fragRegs (X86Regs.ofState s0)) ∗
          P_pre ∗ ownEffFrag (initEffFrag none)) ∗ F) :=
    (BI.sep_mono (BI.sep_mono hctx .rfl) .rfl).trans
      ((BI.sep_mono BIUpdate.frame_right .rfl).trans BIUpdate.frame_right)
  have hexec :
      iprop((ownFrag (fragMemPool s0.mem frozenDom) ∗ ownFrag (fragRegs (X86Regs.ofState s0)) ∗
          P_pre ∗ ownEffFrag (initEffFrag none)) ∗ F) ⊢
        ExecAtEffRaw prog (fun _ _ => False) entryPc :=
    BI.sep_emp.mpr.trans
      ((BI.sep_mono .rfl (BI.forall_intro fun pc' => BI.wand_intro (BI.emp_sep.mp.trans (hcont pc')))).trans
        (BI.wand_elim (ReachesEffRaw.bupd_left hpre_bupd hreach_F)))
  -- Step 3: Instantiate `ExecAtEffRaw` at `s0` with `synced = true` and `onStop`.
  have h1 :
      iprop((ownFrag (fragMemPool s0.mem frozenDom) ∗ ownFrag (fragRegs (X86Regs.ofState s0)) ∗
          P_pre ∗ ownEffFrag (initEffFrag none)) ∗ F) ⊢
        iprop((StateInterp s0 ∗ StopTraceEffInterp onStop [s0] true [] none none true) -∗
          |==> ⌜SafeRunTraceEffCore (fun st => st.status) (fun st => st.os)
            (X86.Step prog) (X86.stepEffects prog) (fun _ _ => False) (addHorizonCore onStop none)
            [s0] [] s0⌝) := by
    have he := (((((((hexec.trans (BI.forall_elim (DiscreteVal.mk onStop))).trans
      (BI.forall_elim (none : Option Nat))).trans (BI.forall_elim [s0])).trans
      (BI.forall_elim [])).trans (BI.forall_elim (none : Option Nat))).trans
      (BI.forall_elim true)).trans (BI.forall_elim s0))
    exact (pure_sep_intro_l ⟨hrun, hpc, rfl, fun _ => rfl⟩ he).trans
      (BI.sep_symm.trans (BI.wand_elim .rfl))
  have h3 :
      iprop((StateInterp s0 ∗ StopTraceEffInterp onStop [s0] true [] none none true) ∗
        ((ownFrag (fragMemPool s0.mem frozenDom) ∗ ownFrag (fragRegs (X86Regs.ofState s0)) ∗
          P_pre ∗ ownEffFrag (initEffFrag none)) ∗ F)) ⊢
        ⌜SafeRunTraceEffCore (fun st => st.status) (fun st => st.os)
          (X86.Step prog) (X86.stepEffects prog) (fun _ _ => False) (addHorizonCore onStop none)
          [s0] [] s0⌝ :=
    (BI.sep_symm.trans ((BI.sep_mono h1 .rfl).trans (BI.wand_elim .rfl))).trans bupd_pure_elim
  -- Step 4: Construct the initial step-0 valid world `x0` witnessing the LHS of `h3`.
  obtain ⟨f_pre, g_pre, hvg_pre, _, _, hregs_pre, hrel_pre, rfl, hP_pre⟩ := hpre
  have hrel_pre_fr : X86MachineRel s0 (f_pre • groundPhysFrag h_frame.phys) :=
    x86MachineRel_op_groundPhys hrel_pre hm_frame.1 hd.1
  have hregs_pre_fr : (f_pre • groundPhysFrag h_frame.phys).regs = none := by
    change f_pre.regs • (none : Option (Excl (DiscreteVal X86Regs))) = none; rw [hregs_pre]; rfl
  have hrel_regs_pre_fr :
      X86MachineRel s0 (fragRegs (X86Regs.ofState s0) • (f_pre • groundPhysFrag h_frame.phys)) :=
    x86MachineRel_op_regs hregs_pre_fr hrel_pre_fr
  let f0 : X86MachineFrag :=
    fragMemPool s0.mem frozenDom •
      (fragRegs (X86Regs.ofState s0) • (f_pre • groundPhysFrag h_frame.phys))
  have hrel0 : X86MachineRel s0 f0 :=
    x86MachineRel_op_frozenMemPool hrel_regs_pre_fr hfrozen
  let g0 : GhostUR := g_pre • groundGhostUR h_frame hm_frame.2
  have hg0 : ✓{0} g0 :=
    ghostUR_validN_op_groundGhost hvg_pre hm_frame.2 hd.2.1 hd.2.2.1 hd.2.2.2
  let stFrag : AtomSep.StopTraceFragURCore X86.State X86.X86DivW :=
    (((some (toAgree ⟨Sum.inl (fun _ => onStop)⟩), none), fun _ => none),
      initEffFrag none • fragEffSynced true)
  let x0 : X86WorldUR :=
    (ORA.op (authState s0) (◯V f0),
      (ORA.op (AtomSep.authStopTraceEffCore onStop [s0] true [] false none none true) (◯V stFrag), g0))
  have hv0 : ✓{0} x0 := by
    refine ⟨(View.auth_one_op_frag_validN_iff (R := X86WorldViewRel) (n := 0)).mpr ⟨hva, hsig, hrel0⟩,
      ?_, hg0⟩
    refine (View.auth_one_op_frag_validN_iff
      (R := StopTraceViewRelCore X86.State X86.X86DivW) (n := 0)).mpr
      ⟨?_, (fun _ h => nomatch h), (fun _ _ h => nomatch h), ?_⟩
    · intro ag hag; injection hag with heq; subst heq; exact .rfl
    · refine ⟨rfl, rfl, rfl, ⟨DFrac.valid_own_one, rfl⟩, ?_, trivial, Nat.le_refl 0,
        (fun h => nomatch h), ?_⟩
      · intro ag hag; injection hag with heq; subst heq; exact .rfl
      · intro ag hag; injection hag with heq; subst heq; exact .rfl
  have hstFragOp :
      ORA.op (AtomSep.fragEffCore (State := X86.State) (initEffFrag none))
        (ORA.op (AtomSep.fragStopTraceCore (DivW := X86.X86DivW) onStop)
          (AtomSep.fragEffCore (State := X86.State) (fragEffSynced true))) =
      (◯V stFrag : X86StopTraceUR) := by
    apply congrArg View.Frag
    refine Prod.ext (Prod.ext (Prod.ext rfl rfl) rfl) ?_
    change ORA.op (initEffFrag none) (ORA.op (UORA.unit : AtomSep.EffFragCore X86.X86DivW) (fragEffSynced true)) =
      ORA.op (initEffFrag none) (fragEffSynced true)
    rw [UORA.unit_left_id]
  let wSI : X86WorldUR :=
    (authState s0, (AtomSep.authStopTraceEffCore onStop [s0] true [] false none none true,
      (UORA.unit : GhostUR)))
  let wPool : X86WorldUR := fragWorld (fragMemPool s0.mem frozenDom)
  let wRegs : X86WorldUR := fragWorld (fragRegs (X86Regs.ofState s0))
  let wPre : X86WorldUR := (◯V f_pre, ((UORA.unit : X86StopTraceUR), g_pre))
  let wInitEff : X86WorldUR := stopTraceWorld (AtomSep.fragEffCore (State := X86.State) (initEffFrag none))
  let wStop : X86WorldUR := stopTraceWorld (AtomSep.fragStopTraceCore (DivW := X86.X86DivW) onStop)
  let wSync : X86WorldUR := stopTraceWorld (AtomSep.fragEffCore (State := X86.State) (fragEffSynced true))
  let wFr : X86WorldUR := groundWorld h_frame hm_frame.2
  have hx0_eq : x0 = ORA.op wSI (ORA.op (ORA.op wPool (ORA.op wRegs (ORA.op wPre wInitEff)))
      (ORA.op wStop (ORA.op wSync wFr))) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change ORA.op (authState s0) (◯V f0) =
        ORA.op (authState s0) (ORA.op (ORA.op (◯V (fragMemPool s0.mem frozenDom))
          (ORA.op (◯V (fragRegs (X86Regs.ofState s0))) (ORA.op (◯V f_pre) (UORA.unit : X86MachineUR))))
          (ORA.op (UORA.unit : X86MachineUR) (ORA.op (UORA.unit : X86MachineUR) (◯V (groundPhysFrag h_frame.phys)))))
      rw [ucmra_unit_right_id, UORA.unit_left_id, UORA.unit_left_id]
      dsimp only [f0]; congr 1
      change ORA.op (◯V (fragMemPool s0.mem frozenDom) : X86MachineUR)
          (ORA.op (◯V (fragRegs (X86Regs.ofState s0)) : X86MachineUR)
            (ORA.op (◯V f_pre : X86MachineUR) (◯V (groundPhysFrag h_frame.phys)))) = _
      ac_rfl
    · change ORA.op (AtomSep.authStopTraceEffCore onStop [s0] true [] false none none true) (◯V stFrag : X86StopTraceUR) =
        ORA.op (AtomSep.authStopTraceEffCore onStop [s0] true [] false none none true)
          (ORA.op (ORA.op (UORA.unit : X86StopTraceUR) (ORA.op (UORA.unit : X86StopTraceUR)
            (ORA.op (UORA.unit : X86StopTraceUR) (AtomSep.fragEffCore (State := X86.State) (initEffFrag none)))))
            (ORA.op (AtomSep.fragStopTraceCore (DivW := X86.X86DivW) onStop)
              (ORA.op (AtomSep.fragEffCore (State := X86.State) (fragEffSynced true)) (UORA.unit : X86StopTraceUR))))
      rw [UORA.unit_left_id, UORA.unit_left_id, UORA.unit_left_id, ucmra_unit_right_id, ← hstFragOp]
    · change ORA.op g_pre (groundGhostUR h_frame hm_frame.2) =
        ORA.op (UORA.unit : GhostUR) (ORA.op (ORA.op (UORA.unit : GhostUR) (ORA.op (UORA.unit : GhostUR)
          (ORA.op g_pre (UORA.unit : GhostUR))))
          (ORA.op (UORA.unit : GhostUR) (ORA.op (UORA.unit : GhostUR) (groundGhostUR h_frame hm_frame.2))))
      simp only [UORA.unit_left_id, ucmra_unit_right_id]
  have hsat0 :
      iprop((StateInterp s0 ∗ StopTraceEffInterp onStop [s0] true [] none none true) ∗
        ((ownFrag (fragMemPool s0.mem frozenDom) ∗ ownFrag (fragRegs (X86Regs.ofState s0)) ∗
          P_pre ∗ ownEffFrag (initEffFrag none)) ∗ F)) 0 ⟨x0, hv0⟩ := by
    refine ⟨wSI, ORA.op (ORA.op wPool (ORA.op wRegs (ORA.op wPre wInitEff)))
        (ORA.op wStop (ORA.op wSync wFr)),
      IncOrd.incN_ordN ⟨UORA.unit, OFE.Dist.of_eq (hx0_eq.trans ucmra_unit_right_id.symm)⟩, ?_, ?_⟩
    · refine ⟨(authState s0, ((UORA.unit : X86StopTraceUR), (UORA.unit : GhostUR))),
        stopTraceWorld (AtomSep.authStopTraceEffCore onStop [s0] true [] false none none true),
        IncOrd.incN_ordN ⟨UORA.unit, OFE.Dist.of_eq ?_⟩, ORA.ordN_refl _, ORA.ordN_refl _⟩
      change wSI = _
      rw [ucmra_unit_right_id]
      exact Prod.ext ucmra_unit_right_id.symm (Prod.ext UORA.unit_left_id.symm UORA.unit_left_id.symm)
    · refine ⟨ORA.op wPool (ORA.op wRegs (ORA.op wPre wInitEff)), ORA.op wStop (ORA.op wSync wFr),
        ORA.ordN_refl _, ?_, ?_⟩
      · refine ⟨wPool, ORA.op wRegs (ORA.op wPre wInitEff), ORA.ordN_refl _, ORA.ordN_refl _,
          ⟨wRegs, ORA.op wPre wInitEff, ORA.ordN_refl _, ORA.ordN_refl _,
            ⟨wPre, wInitEff, ORA.ordN_refl _, hP_pre, ORA.ordN_refl _⟩⟩⟩
      · refine ⟨wStop, ORA.op wSync wFr, ORA.ordN_refl _, ORA.ordN_refl _,
          ⟨wSync, wFr, ORA.ordN_refl _, ORA.ordN_refl _, ORA.ordN_refl _⟩⟩
  have hsafe := h3 0 ⟨x0, hv0⟩ hsat0
  exact safeRunTraceEff_stop_to_stepReachesTrace rfl rfl (fun _ _ _ h => h) hsafe

/-! ## 6. History-Indexed State-Invariant Ground Adequacy (`ground_reachesEffHistInv_stop_adequacy`) -/

/-- Lift a history-indexed, state-invariant-coupled `ReachesEffHistInvRaw` derivation into any
    history-indexed reachability predicate `SRT` (such as `SpecsX86.ModelStepReaches`), framing
    any disjoint caller ground heap `h_frame` across the entire execution and extracting
    `Pstate' sf.rip sf` together with `AsmCore.ctTrace? eff = some (ctPost sf.rip (X86Regs.ofState sf))`. -/
theorem ground_reachesEffHistInv_stop_adequacy
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {SRT : (X86.State → List X86.Effect → Prop) → X86.State → List X86.Effect → Prop}
    (hHere : ∀ {done sf eff}, done sf eff → SRT done sf eff)
    (hStep : ∀ {done s eff}, s.status = .Running →
      (∃ s', stepRel eff s s') →
      (∀ s', stepRel eff s s' → SRT done s' (eff ++ stepEffects s s')) →
      SRT done s eff)
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {s0 : X86.State} {entryPc : BitVec 64}
    {h_pre h_frame : GroundHeap} {frozenDom : BitVec 64 → Bool}
    {ctx P_pre : UPred X86WorldUR}
    {P_reg : BitVec 64 → X86Regs → Prop}
    {R_post : BitVec 64 → X86Regs → UPred X86WorldUR}
    {ctPost : BitVec 64 → X86Regs → List X86.Effect}
    (hns : ∀ pc' rb', NoStopUPred (R_post pc' rb'))
    (hrun : s0.status = .Running)
    (hpc : s0.rip = entryPc)
    (hpst0 : Pstate s0)
    (hva : X86UserVaMapped s0.mem)
    (hsig : X86SigStateInv s0)
    (hd : h_pre.Disjoint h_frame)
    (hm : (h_pre.union h_frame).Matches s0.mem)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hctx : ownFrag (fragMemPool s0.mem frozenDom) ⊢ |==> ctx)
    (hpre : GroundHoldsAtRaw s0 h_pre P_pre)
    (hreach :
      ReachesEffHistInvRaw stepRel stepEffects (fun _ _ => False) Pstate Pstate' entryPc
        iprop(ctx ∗ ownFrag (fragRegs (X86Regs.ofState s0)) ∗ P_pre ∗ ownEffFrag (initEffFrag none))
        (fun pc' => iprop(∃ rb', ⌜P_reg pc' rb'⌝ ∗ ownFrag (fragRegs rb') ∗ R_post pc' rb' ∗
          ownEffFrag (fragEffCtTrace (ctPost pc' rb'))))) :
    SRT
      (fun sf eff =>
        ∃ h_post : GroundHeap,
          sf.status = .Running ∧
          Pstate' sf.rip sf ∧
          P_reg sf.rip (X86Regs.ofState sf) ∧
          h_post.Disjoint h_frame ∧
          (h_post.union h_frame).Matches sf.mem ∧
          GroundHoldsAtRaw sf h_post (R_post sf.rip (X86Regs.ofState sf)) ∧
          AsmCore.ctTrace? eff = some (ctPost sf.rip (X86Regs.ofState sf)))
      s0 [] := by
  have hm_frame : h_frame.Matches s0.mem := GroundHeap.matches_union_right hd hm
  let onStop : StopPredCore X86.State := fun tr sf =>
    ∃ h_post : GroundHeap,
      sf.status = .Running ∧
      Pstate' sf.rip sf ∧
      P_reg sf.rip (X86Regs.ofState sf) ∧
      h_post.Disjoint h_frame ∧
      (h_post.union h_frame).Matches sf.mem ∧
      GroundHoldsAtRaw sf h_post (R_post sf.rip (X86Regs.ofState sf)) ∧
      AsmCore.ctTrace? (traceEffectsCore stepEffects tr) =
        some (ctPost sf.rip (X86Regs.ofState sf))
  let F : UPred X86WorldUR :=
    iprop(ownStopTrace onStop ∗ ownEffFrag (fragEffSynced true) ∗
      UPred.ownM (groundWorld h_frame hm_frame.2))
  have hcont : ∀ pc',
      iprop((∃ rb', ⌜P_reg pc' rb'⌝ ∗ ownFrag (fragRegs rb') ∗ R_post pc' rb' ∗
          ownEffFrag (fragEffCtTrace (ctPost pc' rb'))) ∗ F) ⊢
        ExecAtEffHistInvRaw stepRel stepEffects (fun _ _ => False) (Pstate' pc') pc' := by
    intro pc'
    unfold ExecAtEffHistInvRaw
    refine BI.forall_intro fun box => BI.forall_intro fun horizon => BI.forall_intro fun tr =>
      BI.forall_intro fun eff => BI.forall_intro fun memCap => BI.forall_intro fun synced =>
      BI.forall_intro fun sf => BI.wand_intro (BI.wand_intro ?_)
    refine (?_ : _ ⊢ ⌜sf.status = .Running ∧ box.val tr sf⌝).trans
      (BI.pure_elim' fun ⟨hsf_run, hbox⟩ =>
        BIUpdate.intro.trans (BIUpdate.mono (BI.pure_intro (SafeRunTraceEffHistCore.stop hsf_run (.inl hbox)))))
    intro n ⟨w, hw⟩ hsat
    have hw0_v : ✓{0} w := ORA.validN_of_le (Nat.zero_le n) hw
    have hsat0 :
        iprop((((∃ rb', ⌜P_reg pc' rb'⌝ ∗ ownFrag (fragRegs rb') ∗ R_post pc' rb' ∗
              ownEffFrag (fragEffCtTrace (ctPost pc' rb'))) ∗ F) ∗
            ⌜sf.status = .Running ∧ sf.rip = pc' ∧ Pstate' pc' sf ∧ tr.getLast? = some sf ∧
              (synced = true → eff = traceEffectsCore stepEffects tr)⌝) ∗
          (StateInterp sf ∗ StopTraceEffInterp box.val tr true eff memCap horizon synced)) 0 ⟨w, hw0_v⟩ :=
      UPred.mono _ hsat (ORA.ordN_refl w) (Nat.zero_le n)
    rcases hsat0 with ⟨wA, wSI, hdw_ord, hA, hSI⟩
    rcases hA with ⟨wB, wPure, hdwA_ord, hB, hrun_pc⟩
    rcases hrun_pc with ⟨hsf_run, hsf_pc, hsf_pst, hlast, hsync⟩
    rcases hB with ⟨wPost, wF, hdwB_ord, ⟨Qpost, ⟨rb', rfl⟩, hPost⟩, hF⟩
    rcases hPost with ⟨wPReg, wPost1, hdwP_ord, hPreg, hPost1⟩
    rcases hPost1 with ⟨wRegs, wPost2, hdwP1_ord, hincRegs_ord, hPost2⟩
    rcases hPost2 with ⟨wRPost, wCt, hdwP2_ord, hRPost, hincCt_ord⟩
    rcases hF with ⟨wStop, wF1, hdwF_ord, hincStop_ord, hF1⟩
    rcases hF1 with ⟨wSync, wFr, hdwF1_ord, hincSync_ord, hincFr_ord⟩
    rcases hSI with ⟨wState, wTrace, hdwSI_ord, hincState_ord, hincTrace_ord⟩
    obtain ⟨r0, e0⟩ := OrdIncN.ordN_incN hdw_ord
    obtain ⟨r1, e1⟩ := OrdIncN.ordN_incN hdwA_ord
    obtain ⟨r2, e2⟩ := OrdIncN.ordN_incN hdwB_ord
    obtain ⟨r3, e3⟩ := OrdIncN.ordN_incN hdwP_ord
    obtain ⟨r4, e4⟩ := OrdIncN.ordN_incN hdwP1_ord
    obtain ⟨r5, e5⟩ := OrdIncN.ordN_incN hdwP2_ord
    obtain ⟨r6, e6⟩ := OrdIncN.ordN_incN hdwF_ord
    obtain ⟨r7, e7⟩ := OrdIncN.ordN_incN hdwF1_ord
    obtain ⟨r8, e8⟩ := OrdIncN.ordN_incN hdwSI_ord
    obtain ⟨rRegs, eRegs⟩ := OrdIncN.ordN_incN hincRegs_ord
    obtain ⟨rCt, eCt⟩ := OrdIncN.ordN_incN hincCt_ord
    obtain ⟨rStop, eStop⟩ := OrdIncN.ordN_incN hincStop_ord
    obtain ⟨rSync, eSync⟩ := OrdIncN.ordN_incN hincSync_ord
    obtain ⟨rFr, eFr⟩ := OrdIncN.ordN_incN hincFr_ord
    obtain ⟨rState, eState⟩ := OrdIncN.ordN_incN hincState_ord
    obtain ⟨rTrace, eTrace⟩ := OrdIncN.ordN_incN hincTrace_ord
    let rRest : X86WorldUR :=
      ORA.op r0 (ORA.op r1 (ORA.op r2 (ORA.op r3 (ORA.op r4 (ORA.op r5 (ORA.op r6 (ORA.op r7
        (ORA.op r8 (ORA.op rRegs (ORA.op rCt (ORA.op rStop (ORA.op rSync (ORA.op rFr
          (ORA.op rState (ORA.op rTrace (ORA.op wPure wPReg))))))))))))))))
    let wSI' : X86WorldUR :=
      (authState sf, (AtomSep.authStopTraceEffCore box.val tr true eff false memCap horizon synced,
        (UORA.unit : GhostUR)))
    let wStop' : X86WorldUR := stopTraceWorld (AtomSep.fragStopTraceCore (DivW := X86.X86DivW) onStop)
    let wSync' : X86WorldUR := stopTraceWorld (AtomSep.fragEffCore (State := X86.State) (fragEffSynced true))
    let wCt' : X86WorldUR := stopTraceWorld (AtomSep.fragEffCore (State := X86.State) (fragEffCtTrace (ctPost pc' rb')))
    let wFr' : X86WorldUR := groundWorld h_frame hm_frame.2
    let wRegs' : X86WorldUR := fragWorld (fragRegs rb')
    have hw_eq : w =
        ORA.op wSI' (ORA.op wStop' (ORA.op wSync' (ORA.op wCt'
          (ORA.op wFr' (ORA.op wRegs' (ORA.op wRPost rRest)))))) := by
      have d0 := OFE.Discrete.discrete_0 e0
      have d1 := OFE.Discrete.discrete_0 e1
      have d2 := OFE.Discrete.discrete_0 e2
      have d3 := OFE.Discrete.discrete_0 e3
      have d4 := OFE.Discrete.discrete_0 e4
      have d5 := OFE.Discrete.discrete_0 e5
      have d6 := OFE.Discrete.discrete_0 e6
      have d7 := OFE.Discrete.discrete_0 e7
      have d8 := OFE.Discrete.discrete_0 e8
      have dRegs := OFE.Discrete.discrete_0 eRegs
      have dCt := OFE.Discrete.discrete_0 eCt
      have dStop := OFE.Discrete.discrete_0 eStop
      have dSync := OFE.Discrete.discrete_0 eSync
      have dFr := OFE.Discrete.discrete_0 eFr
      have dState := OFE.Discrete.discrete_0 eState
      have dTrace := OFE.Discrete.discrete_0 eTrace
      dsimp only [StateInterp, StopTraceEffInterp, ownFrag, ownEffFrag, ownStopTrace] at d0 d1 d2 d3 d4 d5 d6 d7 d8 dRegs dCt dStop dSync dFr dState dTrace
      have hsi_eq :
          wSI' =
          ORA.op (authState sf, ((UORA.unit : X86StopTraceUR), (UORA.unit : GhostUR)))
            (stopTraceWorld (AtomSep.authStopTraceEffCore box.val tr true eff false memCap horizon synced)) :=
        Prod.ext ucmra_unit_right_id.symm (Prod.ext UORA.unit_left_id.symm UORA.unit_left_id.symm)
      rw [d0, d1, d2, d3, d4, d5, d6, d7, d8, dRegs, dCt, dStop, dSync, dFr, dState, dTrace, hsi_eq]
      dsimp only [rRest, wStop', wSync', wCt', wFr', wRegs']; ac_rfl
    have hw0 : ✓{0} w := hw0_v
    rw [hw_eq] at hw0
    have hst_v : ✓{0} (ORA.op (AtomSep.authStopTraceEffCore box.val tr true eff false memCap horizon synced)
        (ORA.op (AtomSep.fragStopTraceCore (DivW := X86.X86DivW) onStop)
          (ORA.op (AtomSep.fragEffCore (State := X86.State) (fragEffSynced true))
            (AtomSep.fragEffCore (State := X86.State) (fragEffCtTrace (ctPost pc' rb')))))) := by
      have hv_st := hw0.2.1
      change ✓{0} (ORA.op (AtomSep.authStopTraceEffCore box.val tr true eff false memCap horizon synced)
        (ORA.op (AtomSep.fragStopTraceCore (DivW := X86.X86DivW) onStop)
          (ORA.op (AtomSep.fragEffCore (State := X86.State) (fragEffSynced true))
            (ORA.op (AtomSep.fragEffCore (State := X86.State) (fragEffCtTrace (ctPost pc' rb')))
              (ORA.op (UORA.unit : X86StopTraceUR)
                (ORA.op (UORA.unit : X86StopTraceUR) (ORA.op wRPost.2.1 rRest.2.1))))))) at hv_st
      have hre :
          ORA.op (AtomSep.authStopTraceEffCore box.val tr true eff false memCap horizon synced)
            (ORA.op (AtomSep.fragStopTraceCore (DivW := X86.X86DivW) onStop)
              (ORA.op (AtomSep.fragEffCore (State := X86.State) (fragEffSynced true))
                (ORA.op (AtomSep.fragEffCore (State := X86.State) (fragEffCtTrace (ctPost pc' rb')))
                  (ORA.op (UORA.unit : X86StopTraceUR)
                    (ORA.op (UORA.unit : X86StopTraceUR) (ORA.op wRPost.2.1 rRest.2.1)))))) =
          ORA.op (ORA.op (AtomSep.authStopTraceEffCore box.val tr true eff false memCap horizon synced)
            (ORA.op (AtomSep.fragStopTraceCore (DivW := X86.X86DivW) onStop)
              (ORA.op (AtomSep.fragEffCore (State := X86.State) (fragEffSynced true))
                (AtomSep.fragEffCore (State := X86.State) (fragEffCtTrace (ctPost pc' rb'))))))
            (ORA.op (UORA.unit : X86StopTraceUR)
              (ORA.op (UORA.unit : X86StopTraceUR) (ORA.op wRPost.2.1 rRest.2.1))) := by ac_rfl
      exact ORA.validN_op_left (hre ▸ hv_st)
    obtain ⟨hstop_r, _, _, _, hct_r, _, _, _, _, _, _, hsync_r⟩ :=
      (View.auth_one_op_frag_validN_iff
        (R := StopTraceViewRelCore X86.State X86.X86DivW) (n := 0)).mp hst_v
    have hbox_eq : box.val = onStop := by
      have hag := hstop_r (toAgree ⟨Sum.inl (fun _ => onStop)⟩) rfl
      have heq :
          (Sum.inl (fun _ => box.val) : Sum (AtomSep.StopPredMonCore X86.State) (Bool → X86.State → Prop)) =
            Sum.inl (fun _ => onStop) :=
        congrArg DiscreteVal.val (toAgree.inj hag.symm)
      injection heq with hfun
      exact congrFun hfun false
    have hsynced_eq : synced = true := by
      have hag := hsync_r (toAgree ⟨true⟩) (by
        change (ORA.op (UORA.unit : AtomSep.EffFragCore X86.X86DivW)
          (ORA.op (fragEffSynced true) (fragEffCtTrace (ctPost pc' rb')))).synced = some (toAgree ⟨true⟩)
        rw [UORA.unit_left_id]; rfl)
      exact congrArg DiscreteVal.val (toAgree.inj hag.symm)
    have hct_eq : AsmCore.ctTrace? eff = some (ctPost pc' rb') := by
      have hslot :
          (ORA.op (UORA.unit : AtomSep.EffFragCore X86.X86DivW)
            (ORA.op (fragEffSynced true) (fragEffCtTrace (ctPost pc' rb')))).ct =
          .own (ctPost pc' rb') := by
        rw [UORA.unit_left_id]; rfl
      change AtomSep.TrackSlot.Rel (fun ct => AsmCore.ctTrace? eff = some ct)
        (ORA.op (UORA.unit : AtomSep.EffFragCore X86.X86DivW)
          (ORA.op (fragEffSynced true) (fragEffCtTrace (ctPost pc' rb')))).ct at hct_r
      rw [hslot] at hct_r
      exact hct_r
    rcases wRPost with ⟨mPost, stPost, gPost⟩
    have hm_tot : ✓{0} (ORA.op (authState sf)
        (ORA.op (◯V (groundPhysFrag h_frame.phys) : X86MachineUR)
          (ORA.op (◯V (fragRegs rb') : X86MachineUR) mPost))) := by
      have hv_m := hw0.1
      change ✓{0} (ORA.op (authState sf) (ORA.op (UORA.unit : X86MachineUR) (ORA.op (UORA.unit : X86MachineUR)
        (ORA.op (UORA.unit : X86MachineUR) (ORA.op (◯V (groundPhysFrag h_frame.phys) : X86MachineUR)
          (ORA.op (◯V (fragRegs rb') : X86MachineUR) (ORA.op mPost rRest.1))))))) at hv_m
      have hre :
          ORA.op (authState sf) (ORA.op (UORA.unit : X86MachineUR) (ORA.op (UORA.unit : X86MachineUR)
            (ORA.op (UORA.unit : X86MachineUR) (ORA.op (◯V (groundPhysFrag h_frame.phys) : X86MachineUR)
              (ORA.op (◯V (fragRegs rb') : X86MachineUR) (ORA.op mPost rRest.1)))))) =
          ORA.op (ORA.op (authState sf)
            (ORA.op (◯V (groundPhysFrag h_frame.phys) : X86MachineUR)
              (ORA.op (◯V (fragRegs rb') : X86MachineUR) mPost))) rRest.1 := by
        rw [UORA.unit_left_id, UORA.unit_left_id, UORA.unit_left_id]; ac_rfl
      exact ORA.validN_op_left (hre ▸ hv_m)
    rcases mPost with ⟨maPost, fPost⟩
    have hmaPost_none : maPost = none := by
      cases maPost with
      | none => rfl
      | some pa =>
        rcases pa with ⟨dq, _⟩
        dsimp only [ORA.ValidN, View.ValidN, ORA.op, View.Op, authState, optionOp] at hm_tot
        exact False.elim (dfrac_not_validN_own_one_op dq hm_tot.1)
    subst hmaPost_none
    obtain ⟨hsf_va, hsf_sig, hrel_all⟩ :=
      (View.auth_one_op_frag_validN_iff (R := X86WorldViewRel) (n := 0)).mp hm_tot
    have hrel_regs_post : X86MachineRel sf (fragRegs rb' • fPost) :=
      x86MachineRel_mono_left (ORA.comm (x := groundPhysFrag h_frame.phys) (y := fragRegs rb' • fPost) ▸ hrel_all)
    have hregs_post : fPost.regs = none := by
      cases hrf : fPost.regs with
      | none => rfl
      | some _ =>
        have h1 := hrel_regs_post.1
        change ExclOptRel _ (some (Excl.excl ⟨rb'⟩) • fPost.regs) at h1
        rw [hrf] at h1; exact False.elim h1
    have hrb'_eq : rb' = X86Regs.ofState sf := by
      have h1 := hrel_regs_post.1
      change ExclOptRel _ (some (Excl.excl ⟨rb'⟩) • fPost.regs) at h1
      rw [hregs_post, opt_op_none_id] at h1; exact h1.symm
    have hrel_post_fr : X86MachineRel sf (fPost • groundPhysFrag h_frame.phys) :=
      x86MachineRel_mono_left
        (f2 := fragRegs rb')
        ((by ac_rfl : groundPhysFrag h_frame.phys • (fragRegs rb' • fPost) =
          (fPost • groundPhysFrag h_frame.phys) • fragRegs rb') ▸ hrel_all)
    have hrel_post : X86MachineRel sf fPost := x86MachineRel_mono_left hrel_post_fr
    have hg_post_fr : ✓{0} (gPost • groundGhostUR h_frame hm_frame.2) := by
      have hv_g := hw0.2.2
      change ✓{0} (ORA.op (UORA.unit : GhostUR) (ORA.op (UORA.unit : GhostUR) (ORA.op (UORA.unit : GhostUR)
        (ORA.op (UORA.unit : GhostUR) (ORA.op (groundGhostUR h_frame hm_frame.2)
          (ORA.op (UORA.unit : GhostUR) (ORA.op gPost rRest.2.2))))))) at hv_g
      have hre :
          ORA.op (UORA.unit : GhostUR) (ORA.op (UORA.unit : GhostUR) (ORA.op (UORA.unit : GhostUR)
            (ORA.op (UORA.unit : GhostUR) (ORA.op (groundGhostUR h_frame hm_frame.2)
              (ORA.op (UORA.unit : GhostUR) (ORA.op gPost rRest.2.2)))))) =
          ORA.op (ORA.op gPost (groundGhostUR h_frame hm_frame.2)) rRest.2.2 := by
        rw [UORA.unit_left_id, UORA.unit_left_id, UORA.unit_left_id, UORA.unit_left_id, UORA.unit_left_id]
        ac_rfl
      exact ORA.validN_op_left (hre ▸ hv_g)
    have hg_post : ✓{0} gPost := ORA.validN_op_left hg_post_fr
    have hwRPost_v : ✓{0} ((◯V fPost : X86MachineUR), (stPost, gPost)) := by
      have hre :
          ORA.op wSI' (ORA.op wStop' (ORA.op wSync' (ORA.op wCt'
            (ORA.op wFr' (ORA.op wRegs' (ORA.op ((◯V fPost : X86MachineUR), (stPost, gPost)) rRest)))))) =
          ORA.op ((◯V fPost : X86MachineUR), (stPost, gPost))
            (ORA.op wSI' (ORA.op wStop' (ORA.op wSync' (ORA.op wCt'
              (ORA.op wFr' (ORA.op wRegs' rRest)))))) := by ac_rfl
      exact ORA.validN_op_left (hre ▸ hw0)
    have hRPost_clean : R_post pc' rb' 0
        ⟨(◯V fPost, ((UORA.unit : X86StopTraceUR), gPost)),
         x86WorldUR_validN_of_rel_ghost hsf_va hsf_sig hrel_post hg_post⟩ :=
      hns pc' rb' 0 ((◯V fPost : X86MachineUR), (stPost, gPost)) hwRPost_v hRPost
    let h_post : GroundHeap := extractGroundHeap sf.mem fPost gPost
    have hd_post : h_post.Disjoint h_frame :=
      extractGroundHeap_disjoint_groundWorld hrel_post_fr hg_post_fr
    have hm_post : h_post.Matches sf.mem := extractGroundHeap_matches hrel_post hg_post
    have hm_frame_sf : h_frame.Matches sf.mem := by
      have hrel_fr : X86MachineRel sf (groundPhysFrag h_frame.phys) :=
        x86MachineRel_mono_left (ORA.comm (x := fPost) (y := groundPhysFrag h_frame.phys) ▸ hrel_post_fr)
      refine ⟨fun a c hc => ?_, hm_frame.2⟩
      have hcell := hrel_fr.2.2.2.2.2.1 a (groundCellToDataCell c) (by
        dsimp only [groundPhysFrag, ofLinux]; rw [hc]; rfl)
      cases c with
      | rw b | ro b =>
        obtain ⟨_, b', hag, hnlf, hr8, hperm⟩ := hcell
        have : b' = b := congrArg DiscreteVal.val (Agree.toAgree_inj hag.symm)
        subst this; exact ⟨hr8, hperm, hnlf⟩
      | protNone | lazy => exact hcell
    refine ⟨hsf_run, ?_⟩
    rw [hbox_eq]
    refine ⟨h_post, hsf_run, ?_, ?_, hd_post, GroundHeap.union_matches hd_post hm_post hm_frame_sf, ?_, ?_⟩
    · rw [hsf_pc]; exact hsf_pst
    · rw [hsf_pc, ← hrb'_eq]; exact hPreg
    · rw [hsf_pc, ← hrb'_eq]
      exact ⟨fPost, gPost, hg_post, hsf_va, hsf_sig, hregs_post, hrel_post, rfl, hRPost_clean⟩
    · rw [hsf_pc, ← hrb'_eq, ← hsync hsynced_eq]; exact hct_eq
  have hreach_F := ReachesEffHistInvRaw.frame F hreach
  have hpre_bupd :
      iprop((ownFrag (fragMemPool s0.mem frozenDom) ∗ ownFrag (fragRegs (X86Regs.ofState s0)) ∗
          P_pre ∗ ownEffFrag (initEffFrag none)) ∗ F) ⊢
        |==> iprop((ctx ∗ ownFrag (fragRegs (X86Regs.ofState s0)) ∗
          P_pre ∗ ownEffFrag (initEffFrag none)) ∗ F) :=
    (BI.sep_mono (BI.sep_mono hctx .rfl) .rfl).trans
      ((BI.sep_mono BIUpdate.frame_right .rfl).trans BIUpdate.frame_right)
  have hexec :
      iprop((ownFrag (fragMemPool s0.mem frozenDom) ∗ ownFrag (fragRegs (X86Regs.ofState s0)) ∗
          P_pre ∗ ownEffFrag (initEffFrag none)) ∗ F) ⊢
        ExecAtEffHistInvRaw stepRel stepEffects (fun _ _ => False) Pstate entryPc :=
    BI.sep_emp.mpr.trans
      ((BI.sep_mono .rfl (BI.forall_intro fun pc' => BI.wand_intro (BI.emp_sep.mp.trans (hcont pc')))).trans
        (BI.wand_elim (ReachesEffHistInvRaw.bupd_left hpre_bupd hreach_F)))
  have h1 :
      iprop((ownFrag (fragMemPool s0.mem frozenDom) ∗ ownFrag (fragRegs (X86Regs.ofState s0)) ∗
          P_pre ∗ ownEffFrag (initEffFrag none)) ∗ F) ⊢
        iprop((StateInterp s0 ∗ StopTraceEffInterp onStop [s0] true [] none none true) -∗
          |==> ⌜SafeRunTraceEffHistCore (fun st => st.status) (fun st => st.os)
            stepRel stepEffects (fun _ _ => False) (addHorizonCore onStop none)
            [s0] [] s0⌝) := by
    have he := (((((((hexec.trans (BI.forall_elim (DiscreteVal.mk onStop))).trans
      (BI.forall_elim (none : Option Nat))).trans (BI.forall_elim [s0])).trans
      (BI.forall_elim [])).trans (BI.forall_elim (none : Option Nat))).trans
      (BI.forall_elim true)).trans (BI.forall_elim s0))
    exact (pure_sep_intro_l ⟨hrun, hpc, hpst0, rfl, fun _ => rfl⟩ he).trans
      (BI.sep_symm.trans (BI.wand_elim .rfl))
  have h3 :
      iprop((StateInterp s0 ∗ StopTraceEffInterp onStop [s0] true [] none none true) ∗
        ((ownFrag (fragMemPool s0.mem frozenDom) ∗ ownFrag (fragRegs (X86Regs.ofState s0)) ∗
          P_pre ∗ ownEffFrag (initEffFrag none)) ∗ F)) ⊢
        ⌜SafeRunTraceEffHistCore (fun st => st.status) (fun st => st.os)
          stepRel stepEffects (fun _ _ => False) (addHorizonCore onStop none)
          [s0] [] s0⌝ :=
    (BI.sep_symm.trans ((BI.sep_mono h1 .rfl).trans (BI.wand_elim .rfl))).trans bupd_pure_elim
  obtain ⟨f_pre, g_pre, hvg_pre, _, _, hregs_pre, hrel_pre, rfl, hP_pre⟩ := hpre
  have hrel_pre_fr : X86MachineRel s0 (f_pre • groundPhysFrag h_frame.phys) :=
    x86MachineRel_op_groundPhys hrel_pre hm_frame.1 hd.1
  have hregs_pre_fr : (f_pre • groundPhysFrag h_frame.phys).regs = none := by
    change f_pre.regs • (none : Option (Excl (DiscreteVal X86Regs))) = none; rw [hregs_pre]; rfl
  have hrel_regs_pre_fr :
      X86MachineRel s0 (fragRegs (X86Regs.ofState s0) • (f_pre • groundPhysFrag h_frame.phys)) :=
    x86MachineRel_op_regs hregs_pre_fr hrel_pre_fr
  let f0 : X86MachineFrag :=
    fragMemPool s0.mem frozenDom •
      (fragRegs (X86Regs.ofState s0) • (f_pre • groundPhysFrag h_frame.phys))
  have hrel0 : X86MachineRel s0 f0 :=
    x86MachineRel_op_frozenMemPool hrel_regs_pre_fr hfrozen
  let g0 : GhostUR := g_pre • groundGhostUR h_frame hm_frame.2
  have hg0 : ✓{0} g0 :=
    ghostUR_validN_op_groundGhost hvg_pre hm_frame.2 hd.2.1 hd.2.2.1 hd.2.2.2
  let stFrag : AtomSep.StopTraceFragURCore X86.State X86.X86DivW :=
    (((some (toAgree ⟨Sum.inl (fun _ => onStop)⟩), none), fun _ => none),
      initEffFrag none • fragEffSynced true)
  let x0 : X86WorldUR :=
    (ORA.op (authState s0) (◯V f0),
      (ORA.op (AtomSep.authStopTraceEffCore onStop [s0] true [] false none none true) (◯V stFrag), g0))
  have hv0 : ✓{0} x0 := by
    refine ⟨(View.auth_one_op_frag_validN_iff (R := X86WorldViewRel) (n := 0)).mpr ⟨hva, hsig, hrel0⟩,
      ?_, hg0⟩
    refine (View.auth_one_op_frag_validN_iff
      (R := StopTraceViewRelCore X86.State X86.X86DivW) (n := 0)).mpr
      ⟨?_, (fun _ h => nomatch h), (fun _ _ h => nomatch h), ?_⟩
    · intro ag hag; injection hag with heq; subst heq; exact .rfl
    · refine ⟨rfl, rfl, rfl, ⟨DFrac.valid_own_one, rfl⟩, ?_, trivial, Nat.le_refl 0,
        (fun h => nomatch h), ?_⟩
      · intro ag hag; injection hag with heq; subst heq; exact .rfl
      · intro ag hag; injection hag with heq; subst heq; exact .rfl
  have hstFragOp :
      ORA.op (AtomSep.fragEffCore (State := X86.State) (initEffFrag none))
        (ORA.op (AtomSep.fragStopTraceCore (DivW := X86.X86DivW) onStop)
          (AtomSep.fragEffCore (State := X86.State) (fragEffSynced true))) =
      (◯V stFrag : X86StopTraceUR) := by
    apply congrArg View.Frag
    refine Prod.ext (Prod.ext (Prod.ext rfl rfl) rfl) ?_
    change ORA.op (initEffFrag none) (ORA.op (UORA.unit : AtomSep.EffFragCore X86.X86DivW) (fragEffSynced true)) =
      ORA.op (initEffFrag none) (fragEffSynced true)
    rw [UORA.unit_left_id]
  let wSI : X86WorldUR :=
    (authState s0, (AtomSep.authStopTraceEffCore onStop [s0] true [] false none none true,
      (UORA.unit : GhostUR)))
  let wPool : X86WorldUR := fragWorld (fragMemPool s0.mem frozenDom)
  let wRegs : X86WorldUR := fragWorld (fragRegs (X86Regs.ofState s0))
  let wPre : X86WorldUR := (◯V f_pre, ((UORA.unit : X86StopTraceUR), g_pre))
  let wInitEff : X86WorldUR := stopTraceWorld (AtomSep.fragEffCore (State := X86.State) (initEffFrag none))
  let wStop : X86WorldUR := stopTraceWorld (AtomSep.fragStopTraceCore (DivW := X86.X86DivW) onStop)
  let wSync : X86WorldUR := stopTraceWorld (AtomSep.fragEffCore (State := X86.State) (fragEffSynced true))
  let wFr : X86WorldUR := groundWorld h_frame hm_frame.2
  have hx0_eq : x0 = ORA.op wSI (ORA.op (ORA.op wPool (ORA.op wRegs (ORA.op wPre wInitEff)))
      (ORA.op wStop (ORA.op wSync wFr))) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change ORA.op (authState s0) (◯V f0) =
        ORA.op (authState s0) (ORA.op (ORA.op (◯V (fragMemPool s0.mem frozenDom))
          (ORA.op (◯V (fragRegs (X86Regs.ofState s0))) (ORA.op (◯V f_pre) (UORA.unit : X86MachineUR))))
          (ORA.op (UORA.unit : X86MachineUR) (ORA.op (UORA.unit : X86MachineUR) (◯V (groundPhysFrag h_frame.phys)))))
      rw [ucmra_unit_right_id, UORA.unit_left_id, UORA.unit_left_id]
      dsimp only [f0]; congr 1
      change ORA.op (◯V (fragMemPool s0.mem frozenDom) : X86MachineUR)
          (ORA.op (◯V (fragRegs (X86Regs.ofState s0)) : X86MachineUR)
            (ORA.op (◯V f_pre : X86MachineUR) (◯V (groundPhysFrag h_frame.phys)))) = _
      ac_rfl
    · change ORA.op (AtomSep.authStopTraceEffCore onStop [s0] true [] false none none true) (◯V stFrag : X86StopTraceUR) =
        ORA.op (AtomSep.authStopTraceEffCore onStop [s0] true [] false none none true)
          (ORA.op (ORA.op (UORA.unit : X86StopTraceUR) (ORA.op (UORA.unit : X86StopTraceUR)
            (ORA.op (UORA.unit : X86StopTraceUR) (AtomSep.fragEffCore (State := X86.State) (initEffFrag none)))))
            (ORA.op (AtomSep.fragStopTraceCore (DivW := X86.X86DivW) onStop)
              (ORA.op (AtomSep.fragEffCore (State := X86.State) (fragEffSynced true)) (UORA.unit : X86StopTraceUR))))
      rw [UORA.unit_left_id, UORA.unit_left_id, UORA.unit_left_id, ucmra_unit_right_id, ← hstFragOp]
    · change ORA.op g_pre (groundGhostUR h_frame hm_frame.2) =
        ORA.op (UORA.unit : GhostUR) (ORA.op (ORA.op (UORA.unit : GhostUR) (ORA.op (UORA.unit : GhostUR)
          (ORA.op g_pre (UORA.unit : GhostUR))))
          (ORA.op (UORA.unit : GhostUR) (ORA.op (UORA.unit : GhostUR) (groundGhostUR h_frame hm_frame.2))))
      simp only [UORA.unit_left_id, ucmra_unit_right_id]
  have hsat0 :
      iprop((StateInterp s0 ∗ StopTraceEffInterp onStop [s0] true [] none none true) ∗
        ((ownFrag (fragMemPool s0.mem frozenDom) ∗ ownFrag (fragRegs (X86Regs.ofState s0)) ∗
          P_pre ∗ ownEffFrag (initEffFrag none)) ∗ F)) 0 ⟨x0, hv0⟩ := by
    refine ⟨wSI, ORA.op (ORA.op wPool (ORA.op wRegs (ORA.op wPre wInitEff)))
        (ORA.op wStop (ORA.op wSync wFr)),
      IncOrd.incN_ordN ⟨UORA.unit, OFE.Dist.of_eq (hx0_eq.trans ucmra_unit_right_id.symm)⟩, ?_, ?_⟩
    · refine ⟨(authState s0, ((UORA.unit : X86StopTraceUR), (UORA.unit : GhostUR))),
        stopTraceWorld (AtomSep.authStopTraceEffCore onStop [s0] true [] false none none true),
        IncOrd.incN_ordN ⟨UORA.unit, OFE.Dist.of_eq ?_⟩, ORA.ordN_refl _, ORA.ordN_refl _⟩
      change wSI = _
      rw [ucmra_unit_right_id]
      exact Prod.ext ucmra_unit_right_id.symm (Prod.ext UORA.unit_left_id.symm UORA.unit_left_id.symm)
    · refine ⟨ORA.op wPool (ORA.op wRegs (ORA.op wPre wInitEff)), ORA.op wStop (ORA.op wSync wFr),
        ORA.ordN_refl _, ?_, ?_⟩
      · refine ⟨wPool, ORA.op wRegs (ORA.op wPre wInitEff), ORA.ordN_refl _, ORA.ordN_refl _,
          ⟨wRegs, ORA.op wPre wInitEff, ORA.ordN_refl _, ORA.ordN_refl _,
            ⟨wPre, wInitEff, ORA.ordN_refl _, hP_pre, ORA.ordN_refl _⟩⟩⟩
      · refine ⟨wStop, ORA.op wSync wFr, ORA.ordN_refl _, ORA.ordN_refl _,
          ⟨wSync, wFr, ORA.ordN_refl _, ORA.ordN_refl _, ORA.ordN_refl _⟩⟩
  have hsafe := h3 0 ⟨x0, hv0⟩ hsat0
  exact safeRunTraceEffHist_stop_to_reaches hHere hStep (fun _ _ _ h => h) hsafe

/-! ## 7. Untraced Ground Adequacy (`ground_reaches_stop_adequacy`) -/

/-- Lift a plain `ReachesRaw` derivation directly into concrete `X86.StepReaches`, framing any
    disjoint caller ground heap `h_frame` across the entire execution and providing persistent
    `ownFrag (fragCpu s0.cpu)` in the entry precondition. -/
theorem ground_reaches_stop_adequacy {prog : X86.Program}
    {s0 : X86.State} {entryPc : BitVec 64}
    {h_pre h_frame : GroundHeap} {frozenDom : BitVec 64 → Bool}
    {ctx P_pre : UPred X86WorldUR}
    {P_reg : BitVec 64 → X86Regs → Prop}
    {R_post : BitVec 64 → X86Regs → UPred X86WorldUR}
    (hns : ∀ pc' rb', NoStopUPred (R_post pc' rb'))
    (hrun : s0.status = .Running)
    (hpc : s0.rip = entryPc)
    (hva : X86UserVaMapped s0.mem)
    (hsig : X86SigStateInv s0)
    (hd : h_pre.Disjoint h_frame)
    (hm : (h_pre.union h_frame).Matches s0.mem)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hctx : ownFrag (fragMemPool s0.mem frozenDom) ⊢ |==> ctx)
    (hpre : GroundHoldsAtRaw s0 h_pre P_pre)
    (hreach :
      ReachesRaw prog (fun _ => False) (fun _ => False) (fun _ => False) entryPc
        iprop(ctx ∗ ownFrag (fragRegs (X86Regs.ofState s0)) ∗ ownFrag (fragCpu s0.cpu) ∗ P_pre)
        (fun pc' => iprop(∃ rb', ⌜P_reg pc' rb'⌝ ∗ ownFrag (fragRegs rb') ∗ R_post pc' rb'))) :
    X86.StepReaches prog
      (fun sf =>
        ∃ h_post : GroundHeap,
          sf.status = .Running ∧
          P_reg sf.rip (X86Regs.ofState sf) ∧
          h_post.Disjoint h_frame ∧
          (h_post.union h_frame).Matches sf.mem ∧
          GroundHoldsAtRaw sf h_post (R_post sf.rip (X86Regs.ofState sf)))
      s0 := by
  have hm_frame : h_frame.Matches s0.mem := GroundHeap.matches_union_right hd hm
  let donePred : X86.State → Prop := fun sf =>
    ∃ h_post : GroundHeap,
      sf.status = .Running ∧
      P_reg sf.rip (X86Regs.ofState sf) ∧
      h_post.Disjoint h_frame ∧
      (h_post.union h_frame).Matches sf.mem ∧
      GroundHoldsAtRaw sf h_post (R_post sf.rip (X86Regs.ofState sf))
  let onStop : StopPredCore X86.State := fun _ sf => donePred sf
  let F : UPred X86WorldUR :=
    iprop(ownStopTrace onStop ∗ UPred.ownM (groundWorld h_frame hm_frame.2))
  have hcont : ∀ pc',
      iprop((∃ rb', ⌜P_reg pc' rb'⌝ ∗ ownFrag (fragRegs rb') ∗ R_post pc' rb') ∗ F) ⊢
        ExecAtRaw prog (fun _ => False) (fun _ => False) (fun _ => False) pc' := by
    intro pc'
    unfold ExecAtRaw
    refine BI.forall_intro fun box => BI.forall_intro fun tr => BI.forall_intro fun trackEff =>
      BI.forall_intro fun eff => BI.forall_intro fun memCap => BI.forall_intro fun horizon =>
      BI.forall_intro fun synced => BI.forall_intro fun sf => BI.wand_intro (BI.wand_intro ?_)
    refine (?_ : _ ⊢ ⌜sf.status = .Running ∧ ∀ tr', box.val tr' sf⌝).trans
      (BI.pure_elim' fun ⟨hsf_run, hbox⟩ =>
        BIUpdate.intro.trans (BIUpdate.mono (BI.pure_intro (SafeRun.stopped hsf_run hbox))))
    intro n ⟨w, hw⟩ hsat
    have hw0_v : ✓{0} w := ORA.validN_of_le (Nat.zero_le n) hw
    have hsat0 :
        iprop((((∃ rb', ⌜P_reg pc' rb'⌝ ∗ ownFrag (fragRegs rb') ∗ R_post pc' rb') ∗ F) ∗
            ⌜sf.status = .Running ∧ sf.rip = pc'⌝) ∗
          (StateInterp sf ∗ StopTraceEffInterp box.val tr trackEff eff memCap horizon synced)) 0 ⟨w, hw0_v⟩ :=
      UPred.mono _ hsat (ORA.ordN_refl w) (Nat.zero_le n)
    rcases hsat0 with ⟨wA, wSI, hdw_ord, hA, hSI⟩
    rcases hA with ⟨wB, wPure, hdwA_ord, hB, hrun_pc⟩
    rcases hrun_pc with ⟨hsf_run, hsf_pc⟩
    rcases hB with ⟨wPost, wF, hdwB_ord, ⟨Qpost, ⟨rb', rfl⟩, hPost⟩, hF⟩
    rcases hPost with ⟨wPReg, wPost1, hdwP_ord, hPreg, hPost1⟩
    rcases hPost1 with ⟨wRegs, wRPost, hdwP1_ord, hincRegs_ord, hRPost⟩
    rcases hF with ⟨wStop, wFr, hdwF_ord, hincStop_ord, hincFr_ord⟩
    rcases hSI with ⟨wState, wTrace, hdwSI_ord, hincState_ord, hincTrace_ord⟩
    obtain ⟨r0, e0⟩ := OrdIncN.ordN_incN hdw_ord
    obtain ⟨r1, e1⟩ := OrdIncN.ordN_incN hdwA_ord
    obtain ⟨r2, e2⟩ := OrdIncN.ordN_incN hdwB_ord
    obtain ⟨r3, e3⟩ := OrdIncN.ordN_incN hdwP_ord
    obtain ⟨r4, e4⟩ := OrdIncN.ordN_incN hdwP1_ord
    obtain ⟨r5, e5⟩ := OrdIncN.ordN_incN hdwF_ord
    obtain ⟨r6, e6⟩ := OrdIncN.ordN_incN hdwSI_ord
    obtain ⟨rRegs, eRegs⟩ := OrdIncN.ordN_incN hincRegs_ord
    obtain ⟨rStop, eStop⟩ := OrdIncN.ordN_incN hincStop_ord
    obtain ⟨rFr, eFr⟩ := OrdIncN.ordN_incN hincFr_ord
    obtain ⟨rState, eState⟩ := OrdIncN.ordN_incN hincState_ord
    obtain ⟨rTrace, eTrace⟩ := OrdIncN.ordN_incN hincTrace_ord
    let rRest : X86WorldUR :=
      ORA.op r0 (ORA.op r1 (ORA.op r2 (ORA.op r3 (ORA.op r4 (ORA.op r5 (ORA.op r6
        (ORA.op rRegs (ORA.op rStop (ORA.op rFr (ORA.op rState (ORA.op rTrace
          (ORA.op wPure wPReg))))))))))))
    let wSI' : X86WorldUR :=
      (authState sf, (AtomSep.authStopTraceEffCore box.val tr trackEff eff false memCap horizon synced,
        (UORA.unit : GhostUR)))
    let wStop' : X86WorldUR := stopTraceWorld (AtomSep.fragStopTraceCore (DivW := X86.X86DivW) onStop)
    let wFr' : X86WorldUR := groundWorld h_frame hm_frame.2
    let wRegs' : X86WorldUR := fragWorld (fragRegs rb')
    have hw_eq : w =
        ORA.op wSI' (ORA.op wStop' (ORA.op wFr' (ORA.op wRegs' (ORA.op wRPost rRest)))) := by
      have d0 := OFE.Discrete.discrete_0 e0
      have d1 := OFE.Discrete.discrete_0 e1
      have d2 := OFE.Discrete.discrete_0 e2
      have d3 := OFE.Discrete.discrete_0 e3
      have d4 := OFE.Discrete.discrete_0 e4
      have d5 := OFE.Discrete.discrete_0 e5
      have d6 := OFE.Discrete.discrete_0 e6
      have dRegs := OFE.Discrete.discrete_0 eRegs
      have dStop := OFE.Discrete.discrete_0 eStop
      have dFr := OFE.Discrete.discrete_0 eFr
      have dState := OFE.Discrete.discrete_0 eState
      have dTrace := OFE.Discrete.discrete_0 eTrace
      dsimp only [StateInterp, StopTraceEffInterp, ownFrag, ownStopTrace] at d0 d1 d2 d3 d4 d5 d6 dRegs dStop dFr dState dTrace
      have hsi_eq :
          wSI' =
          ORA.op (authState sf, ((UORA.unit : X86StopTraceUR), (UORA.unit : GhostUR)))
            (stopTraceWorld (AtomSep.authStopTraceEffCore box.val tr trackEff eff false memCap horizon synced)) :=
        Prod.ext ucmra_unit_right_id.symm (Prod.ext UORA.unit_left_id.symm UORA.unit_left_id.symm)
      rw [d0, d1, d2, d3, d4, d5, d6, dRegs, dStop, dFr, dState, dTrace, hsi_eq]
      dsimp only [rRest, wStop', wFr', wRegs']; ac_rfl
    have hw0 : ✓{0} w := hw0_v
    rw [hw_eq] at hw0
    have hst_v : ✓{0} (ORA.op (AtomSep.authStopTraceEffCore box.val tr trackEff eff false memCap horizon synced)
        (AtomSep.fragStopTraceCore (DivW := X86.X86DivW) onStop)) := by
      have hv_st := hw0.2.1
      change ✓{0} (ORA.op (AtomSep.authStopTraceEffCore box.val tr trackEff eff false memCap horizon synced)
        (ORA.op (AtomSep.fragStopTraceCore (DivW := X86.X86DivW) onStop)
          (ORA.op (UORA.unit : X86StopTraceUR)
            (ORA.op (UORA.unit : X86StopTraceUR) (ORA.op wRPost.2.1 rRest.2.1))))) at hv_st
      have hre :
          ORA.op (AtomSep.authStopTraceEffCore box.val tr trackEff eff false memCap horizon synced)
            (ORA.op (AtomSep.fragStopTraceCore (DivW := X86.X86DivW) onStop)
              (ORA.op (UORA.unit : X86StopTraceUR)
                (ORA.op (UORA.unit : X86StopTraceUR) (ORA.op wRPost.2.1 rRest.2.1)))) =
          ORA.op (ORA.op (AtomSep.authStopTraceEffCore box.val tr trackEff eff false memCap horizon synced)
            (AtomSep.fragStopTraceCore (DivW := X86.X86DivW) onStop))
            (ORA.op (UORA.unit : X86StopTraceUR)
              (ORA.op (UORA.unit : X86StopTraceUR) (ORA.op wRPost.2.1 rRest.2.1))) := by ac_rfl
      exact ORA.validN_op_left (hre ▸ hv_st)
    have hstop_r := ((View.auth_one_op_frag_validN_iff
      (R := StopTraceViewRelCore X86.State X86.X86DivW) (n := 0)).mp hst_v).1
    have hbox_eq : box.val = onStop := by
      have hag := hstop_r (toAgree ⟨Sum.inl (fun _ => onStop)⟩) rfl
      have heq :
          (Sum.inl (fun _ => box.val) : Sum (AtomSep.StopPredMonCore X86.State) (Bool → X86.State → Prop)) =
            Sum.inl (fun _ => onStop) :=
        congrArg DiscreteVal.val (toAgree.inj hag.symm)
      injection heq with hfun
      exact congrFun hfun false
    rcases wRPost with ⟨mPost, stPost, gPost⟩
    have hm_tot : ✓{0} (ORA.op (authState sf)
        (ORA.op (◯V (groundPhysFrag h_frame.phys) : X86MachineUR)
          (ORA.op (◯V (fragRegs rb') : X86MachineUR) mPost))) := by
      have hv_m := hw0.1
      change ✓{0} (ORA.op (authState sf) (ORA.op (UORA.unit : X86MachineUR)
        (ORA.op (◯V (groundPhysFrag h_frame.phys) : X86MachineUR)
          (ORA.op (◯V (fragRegs rb') : X86MachineUR) (ORA.op mPost rRest.1))))) at hv_m
      have hre :
          ORA.op (authState sf) (ORA.op (UORA.unit : X86MachineUR)
            (ORA.op (◯V (groundPhysFrag h_frame.phys) : X86MachineUR)
              (ORA.op (◯V (fragRegs rb') : X86MachineUR) (ORA.op mPost rRest.1)))) =
          ORA.op (ORA.op (authState sf)
            (ORA.op (◯V (groundPhysFrag h_frame.phys) : X86MachineUR)
              (ORA.op (◯V (fragRegs rb') : X86MachineUR) mPost))) rRest.1 := by
        rw [UORA.unit_left_id]; ac_rfl
      exact ORA.validN_op_left (hre ▸ hv_m)
    rcases mPost with ⟨maPost, fPost⟩
    have hmaPost_none : maPost = none := by
      cases maPost with
      | none => rfl
      | some pa =>
        rcases pa with ⟨dq, _⟩
        dsimp only [ORA.ValidN, View.ValidN, ORA.op, View.Op, authState, optionOp] at hm_tot
        exact False.elim (dfrac_not_validN_own_one_op dq hm_tot.1)
    subst hmaPost_none
    obtain ⟨hsf_va, hsf_sig, hrel_all⟩ :=
      (View.auth_one_op_frag_validN_iff (R := X86WorldViewRel) (n := 0)).mp hm_tot
    have hrel_regs_post : X86MachineRel sf (fragRegs rb' • fPost) :=
      x86MachineRel_mono_left (ORA.comm (x := groundPhysFrag h_frame.phys) (y := fragRegs rb' • fPost) ▸ hrel_all)
    have hregs_post : fPost.regs = none := by
      cases hrf : fPost.regs with
      | none => rfl
      | some _ =>
        have h1 := hrel_regs_post.1
        change ExclOptRel _ (some (Excl.excl ⟨rb'⟩) • fPost.regs) at h1
        rw [hrf] at h1; exact False.elim h1
    have hrb'_eq : rb' = X86Regs.ofState sf := by
      have h1 := hrel_regs_post.1
      change ExclOptRel _ (some (Excl.excl ⟨rb'⟩) • fPost.regs) at h1
      rw [hregs_post, opt_op_none_id] at h1; exact h1.symm
    have hrel_post_fr : X86MachineRel sf (fPost • groundPhysFrag h_frame.phys) :=
      x86MachineRel_mono_left
        (f2 := fragRegs rb')
        ((by ac_rfl : groundPhysFrag h_frame.phys • (fragRegs rb' • fPost) =
          (fPost • groundPhysFrag h_frame.phys) • fragRegs rb') ▸ hrel_all)
    have hrel_post : X86MachineRel sf fPost := x86MachineRel_mono_left hrel_post_fr
    have hg_post_fr : ✓{0} (gPost • groundGhostUR h_frame hm_frame.2) := by
      have hv_g := hw0.2.2
      change ✓{0} (ORA.op (UORA.unit : GhostUR) (ORA.op (UORA.unit : GhostUR)
        (ORA.op (groundGhostUR h_frame hm_frame.2)
          (ORA.op (UORA.unit : GhostUR) (ORA.op gPost rRest.2.2))))) at hv_g
      have hre :
          ORA.op (UORA.unit : GhostUR) (ORA.op (UORA.unit : GhostUR)
            (ORA.op (groundGhostUR h_frame hm_frame.2)
              (ORA.op (UORA.unit : GhostUR) (ORA.op gPost rRest.2.2)))) =
          ORA.op (ORA.op gPost (groundGhostUR h_frame hm_frame.2)) rRest.2.2 := by
        rw [UORA.unit_left_id, UORA.unit_left_id, UORA.unit_left_id]; ac_rfl
      exact ORA.validN_op_left (hre ▸ hv_g)
    have hg_post : ✓{0} gPost := ORA.validN_op_left hg_post_fr
    have hwRPost_v : ✓{0} ((◯V fPost : X86MachineUR), (stPost, gPost)) := by
      have hre :
          ORA.op wSI' (ORA.op wStop' (ORA.op wFr' (ORA.op wRegs'
            (ORA.op ((◯V fPost : X86MachineUR), (stPost, gPost)) rRest)))) =
          ORA.op ((◯V fPost : X86MachineUR), (stPost, gPost))
            (ORA.op wSI' (ORA.op wStop' (ORA.op wFr' (ORA.op wRegs' rRest)))) := by ac_rfl
      exact ORA.validN_op_left (hre ▸ hw0)
    have hRPost_clean : R_post pc' rb' 0
        ⟨(◯V fPost, ((UORA.unit : X86StopTraceUR), gPost)),
         x86WorldUR_validN_of_rel_ghost hsf_va hsf_sig hrel_post hg_post⟩ :=
      hns pc' rb' 0 ((◯V fPost : X86MachineUR), (stPost, gPost)) hwRPost_v hRPost
    let h_post : GroundHeap := extractGroundHeap sf.mem fPost gPost
    have hd_post : h_post.Disjoint h_frame :=
      extractGroundHeap_disjoint_groundWorld hrel_post_fr hg_post_fr
    have hm_post : h_post.Matches sf.mem := extractGroundHeap_matches hrel_post hg_post
    have hm_frame_sf : h_frame.Matches sf.mem := by
      have hrel_fr : X86MachineRel sf (groundPhysFrag h_frame.phys) :=
        x86MachineRel_mono_left (ORA.comm (x := fPost) (y := groundPhysFrag h_frame.phys) ▸ hrel_post_fr)
      refine ⟨fun a c hc => ?_, hm_frame.2⟩
      have hcell := hrel_fr.2.2.2.2.2.1 a (groundCellToDataCell c) (by
        dsimp only [groundPhysFrag, ofLinux]; rw [hc]; rfl)
      cases c with
      | rw b | ro b =>
        obtain ⟨_, b', hag, hnlf, hr8, hperm⟩ := hcell
        have : b' = b := congrArg DiscreteVal.val (Agree.toAgree_inj hag.symm)
        subst this; exact ⟨hr8, hperm, hnlf⟩
      | protNone | lazy => exact hcell
    refine ⟨hsf_run, fun _ => ?_⟩
    rw [hbox_eq]
    refine ⟨h_post, hsf_run, ?_, hd_post, GroundHeap.union_matches hd_post hm_post hm_frame_sf, ?_⟩
    · rw [hsf_pc, ← hrb'_eq]; exact hPreg
    · rw [hsf_pc, ← hrb'_eq]
      exact ⟨fPost, gPost, hg_post, hsf_va, hsf_sig, hregs_post, hrel_post, rfl, hRPost_clean⟩
  have hreach_F := ReachesRaw.frame F hreach
  have hpre_bupd :
      iprop((ownFrag (fragMemPool s0.mem frozenDom) ∗ ownFrag (fragRegs (X86Regs.ofState s0)) ∗
          ownFrag (fragCpu s0.cpu) ∗ P_pre) ∗ F) ⊢
        |==> iprop((ctx ∗ ownFrag (fragRegs (X86Regs.ofState s0)) ∗
          ownFrag (fragCpu s0.cpu) ∗ P_pre) ∗ F) :=
    (BI.sep_mono (BI.sep_mono hctx .rfl) .rfl).trans
      ((BI.sep_mono BIUpdate.frame_right .rfl).trans BIUpdate.frame_right)
  have hexec :
      iprop((ownFrag (fragMemPool s0.mem frozenDom) ∗ ownFrag (fragRegs (X86Regs.ofState s0)) ∗
          ownFrag (fragCpu s0.cpu) ∗ P_pre) ∗ F) ⊢
        ExecAtRaw prog (fun _ => False) (fun _ => False) (fun _ => False) entryPc :=
    BI.sep_emp.mpr.trans
      ((BI.sep_mono .rfl (BI.forall_intro fun pc' => BI.wand_intro (BI.emp_sep.mp.trans (hcont pc')))).trans
        (BI.wand_elim (ReachesRaw.bupd_left hpre_bupd hreach_F)))
  have h1 :
      iprop((ownFrag (fragMemPool s0.mem frozenDom) ∗ ownFrag (fragRegs (X86Regs.ofState s0)) ∗
          ownFrag (fragCpu s0.cpu) ∗ P_pre) ∗ F) ⊢
        iprop((StateInterp s0 ∗ StopTraceEffInterp onStop [s0] false [] none none false) -∗
          |==> ⌜SafeRun prog (fun _ => False) (fun _ => False) (fun _ => False)
            (fun st => ∀ tr', onStop tr' st) s0⌝) := by
    have he := ((((((((hexec.trans (BI.forall_elim (DiscreteVal.mk onStop))).trans
      (BI.forall_elim [s0])).trans (BI.forall_elim false)).trans
      (BI.forall_elim [])).trans (BI.forall_elim (none : Option Nat))).trans
      (BI.forall_elim (none : Option Nat))).trans (BI.forall_elim false)).trans
      (BI.forall_elim s0))
    exact (pure_sep_intro_l ⟨hrun, hpc⟩ he).trans (BI.sep_symm.trans (BI.wand_elim .rfl))
  have h3 :
      iprop((StateInterp s0 ∗ StopTraceEffInterp onStop [s0] false [] none none false) ∗
        ((ownFrag (fragMemPool s0.mem frozenDom) ∗ ownFrag (fragRegs (X86Regs.ofState s0)) ∗
          ownFrag (fragCpu s0.cpu) ∗ P_pre) ∗ F)) ⊢
        ⌜SafeRun prog (fun _ => False) (fun _ => False) (fun _ => False) donePred s0⌝ := by
    refine ((BI.sep_symm.trans ((BI.sep_mono h1 .rfl).trans (BI.wand_elim .rfl))).trans bupd_pure_elim).trans
      (BI.pure_mono fun h => ?_)
    have heq : (fun st => ∀ tr', onStop tr' st) = donePred :=
      funext fun _ => propext ⟨fun hf => hf [], fun hd _ => hd⟩
    exact heq ▸ h
  obtain ⟨f_pre, g_pre, hvg_pre, _, _, hregs_pre, hrel_pre, rfl, hP_pre⟩ := hpre
  have hrel_pre_fr : X86MachineRel s0 (f_pre • groundPhysFrag h_frame.phys) :=
    x86MachineRel_op_groundPhys hrel_pre hm_frame.1 hd.1
  have hrel_cpu_pre_fr : X86MachineRel s0 (fragCpu s0.cpu • (f_pre • groundPhysFrag h_frame.phys)) :=
    x86MachineRel_op_cpu hrel_pre_fr
  have hregs_cpu_pre_fr : (fragCpu s0.cpu • (f_pre • groundPhysFrag h_frame.phys)).regs = none := by
    change (none : Option (Excl (DiscreteVal X86Regs))) •
      (f_pre.regs • (none : Option (Excl (DiscreteVal X86Regs)))) = none
    rw [hregs_pre]; rfl
  have hrel_regs_cpu_pre_fr :
      X86MachineRel s0 (fragRegs (X86Regs.ofState s0) • (fragCpu s0.cpu • (f_pre • groundPhysFrag h_frame.phys))) :=
    x86MachineRel_op_regs hregs_cpu_pre_fr hrel_cpu_pre_fr
  let f0 : X86MachineFrag :=
    fragMemPool s0.mem frozenDom •
      (fragRegs (X86Regs.ofState s0) • (fragCpu s0.cpu • (f_pre • groundPhysFrag h_frame.phys)))
  have hrel0 : X86MachineRel s0 f0 :=
    x86MachineRel_op_frozenMemPool hrel_regs_cpu_pre_fr hfrozen
  let g0 : GhostUR := g_pre • groundGhostUR h_frame hm_frame.2
  have hg0 : ✓{0} g0 :=
    ghostUR_validN_op_groundGhost hvg_pre hm_frame.2 hd.2.1 hd.2.2.1 hd.2.2.2
  let x0 : X86WorldUR :=
    (ORA.op (authState s0) (◯V f0),
      (ORA.op (AtomSep.authStopTraceEffCore onStop [s0] false [] false none none false)
        (AtomSep.fragStopTraceCore (DivW := X86.X86DivW) onStop), g0))
  have hv0 : ✓{0} x0 := by
    refine ⟨(View.auth_one_op_frag_validN_iff (R := X86WorldViewRel) (n := 0)).mpr ⟨hva, hsig, hrel0⟩,
      ?_, hg0⟩
    refine (View.auth_one_op_frag_validN_iff
      (R := StopTraceViewRelCore X86.State X86.X86DivW) (n := 0)).mpr
      ⟨?_, (fun _ h => nomatch h), (fun _ _ h => nomatch h), AtomSep.EffFragCore.isErasedOnly_unit⟩
    intro ag hag; injection hag with heq; subst heq; exact .rfl
  let wSI : X86WorldUR :=
    (authState s0, (AtomSep.authStopTraceEffCore onStop [s0] false [] false none none false,
      (UORA.unit : GhostUR)))
  let wPool : X86WorldUR := fragWorld (fragMemPool s0.mem frozenDom)
  let wRegs : X86WorldUR := fragWorld (fragRegs (X86Regs.ofState s0))
  let wCpu : X86WorldUR := fragWorld (fragCpu s0.cpu)
  let wPre : X86WorldUR := (◯V f_pre, ((UORA.unit : X86StopTraceUR), g_pre))
  let wStop : X86WorldUR := stopTraceWorld (AtomSep.fragStopTraceCore (DivW := X86.X86DivW) onStop)
  let wFr : X86WorldUR := groundWorld h_frame hm_frame.2
  have hx0_eq : x0 = ORA.op wSI (ORA.op (ORA.op wPool (ORA.op wRegs (ORA.op wCpu wPre)))
      (ORA.op wStop wFr)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change ORA.op (authState s0) (◯V f0) =
        ORA.op (authState s0) (ORA.op (ORA.op (◯V (fragMemPool s0.mem frozenDom))
          (ORA.op (◯V (fragRegs (X86Regs.ofState s0))) (ORA.op (◯V (fragCpu s0.cpu)) (◯V f_pre))))
          (ORA.op (UORA.unit : X86MachineUR) (◯V (groundPhysFrag h_frame.phys))))
      rw [UORA.unit_left_id]
      dsimp only [f0]; congr 1
      change ORA.op (◯V (fragMemPool s0.mem frozenDom) : X86MachineUR)
          (ORA.op (◯V (fragRegs (X86Regs.ofState s0)) : X86MachineUR)
            (ORA.op (◯V (fragCpu s0.cpu) : X86MachineUR)
              (ORA.op (◯V f_pre : X86MachineUR) (◯V (groundPhysFrag h_frame.phys))))) = _
      ac_rfl
    · change ORA.op (AtomSep.authStopTraceEffCore onStop [s0] false [] false none none false)
          (AtomSep.fragStopTraceCore (DivW := X86.X86DivW) onStop) =
        ORA.op (AtomSep.authStopTraceEffCore onStop [s0] false [] false none none false)
          (ORA.op (ORA.op (UORA.unit : X86StopTraceUR) (ORA.op (UORA.unit : X86StopTraceUR)
            (ORA.op (UORA.unit : X86StopTraceUR) (UORA.unit : X86StopTraceUR))))
            (ORA.op (AtomSep.fragStopTraceCore (DivW := X86.X86DivW) onStop) (UORA.unit : X86StopTraceUR)))
      simp only [UORA.unit_left_id, ucmra_unit_right_id]
    · change ORA.op g_pre (groundGhostUR h_frame hm_frame.2) =
        ORA.op (UORA.unit : GhostUR) (ORA.op (ORA.op (UORA.unit : GhostUR) (ORA.op (UORA.unit : GhostUR)
          (ORA.op (UORA.unit : GhostUR) g_pre)))
          (ORA.op (UORA.unit : GhostUR) (groundGhostUR h_frame hm_frame.2)))
      simp only [UORA.unit_left_id]
  have hsat0 :
      iprop((StateInterp s0 ∗ StopTraceEffInterp onStop [s0] false [] none none false) ∗
        ((ownFrag (fragMemPool s0.mem frozenDom) ∗ ownFrag (fragRegs (X86Regs.ofState s0)) ∗
          ownFrag (fragCpu s0.cpu) ∗ P_pre) ∗ F)) 0 ⟨x0, hv0⟩ := by
    refine ⟨wSI, ORA.op (ORA.op wPool (ORA.op wRegs (ORA.op wCpu wPre))) (ORA.op wStop wFr),
      IncOrd.incN_ordN ⟨UORA.unit, OFE.Dist.of_eq (hx0_eq.trans ucmra_unit_right_id.symm)⟩, ?_, ?_⟩
    · refine ⟨(authState s0, ((UORA.unit : X86StopTraceUR), (UORA.unit : GhostUR))),
        stopTraceWorld (AtomSep.authStopTraceEffCore onStop [s0] false [] false none none false),
        IncOrd.incN_ordN ⟨UORA.unit, OFE.Dist.of_eq ?_⟩, ORA.ordN_refl _, ORA.ordN_refl _⟩
      change wSI = _
      rw [ucmra_unit_right_id]
      exact Prod.ext ucmra_unit_right_id.symm (Prod.ext UORA.unit_left_id.symm UORA.unit_left_id.symm)
    · refine ⟨ORA.op wPool (ORA.op wRegs (ORA.op wCpu wPre)), ORA.op wStop wFr,
        ORA.ordN_refl _, ?_, ?_⟩
      · refine ⟨wPool, ORA.op wRegs (ORA.op wCpu wPre), ORA.ordN_refl _, ORA.ordN_refl _,
          ⟨wRegs, ORA.op wCpu wPre, ORA.ordN_refl _, ORA.ordN_refl _,
            ⟨wCpu, wPre, ORA.ordN_refl _, ORA.ordN_refl _, hP_pre⟩⟩⟩
      · exact ⟨wStop, wFr, ORA.ordN_refl _, ORA.ordN_refl _, ORA.ordN_refl _⟩
  exact (h3 0 ⟨x0, hv0⟩ hsat0).to_stepReaches_stop

end X86.GroundBridge
