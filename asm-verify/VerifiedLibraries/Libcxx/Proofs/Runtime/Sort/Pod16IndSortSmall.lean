/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.Libcxx.Proofs.Pure.Introsort
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16IndAtoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16Defs
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16IndDefs
import ProofLib.Arm64.V5
import ProofLib.Arm64.IPM
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16V5Helpers
import VerifiedLibraries.Libcxx.Generated.StdSort4Pod16IndDecomp
import VerifiedLibraries.Libcxx.Generated.StdSort5Pod16IndDecomp

/-!
# V5 Proofs of `std::__1::__sort4` and `std::__1::__sort5` for 16-Byte POD Indirect Comparator

Verifies `std::__1::__sort4<..., bool (*&)(T, T), T*>` (`89` insns, `0` allocas, `7` `BLR`
indirect comparator calls) and `std::__1::__sort5<..., bool (*&)(T, T), T*>` (`56` insns, `0`
allocas, `1` `BL __sort4` + `4` `BLR` indirect comparator calls) on ProofLib V5 Tier 0 (`MidProg`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdSort4Pod16IndDecomp
open VerifiedLibraries.Libcxx.Generated.StdSort5Pod16IndDecomp

/-! ## 1. Pure Sorting, Bit-Test, & Stepping Helpers -/

private theorem sortedBy_triple {α : Type} {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {a b c : α} (h01 : lt b a = false) (h12 : lt c b = false) :
    SortedBy lt [a, b, c] :=
  sortedBy_of_adjacent hord fun i hi => by
    match i with
    | 0 => exact h01
    | 1 => exact h12
    | _ + 2 => simp at hi; omega

private theorem sortedBy_quad {α : Type} {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {a b c d : α} (h01 : lt b a = false) (h12 : lt c b = false) (h23 : lt d c = false) :
    SortedBy lt [a, b, c, d] :=
  sortedBy_of_adjacent hord fun i hi => by
    match i with
    | 0 => exact h01
    | 1 => exact h12
    | 2 => exact h23
    | _ + 3 => simp at hi; omega

private theorem sortedBy_quint {α : Type} {lt : α → α → Bool} (hord : StrictWeakOrder lt)
    {a b c d e : α} (h01 : lt b a = false) (h12 : lt c b = false)
    (h23 : lt d c = false) (h34 : lt e d = false) :
    SortedBy lt [a, b, c, d, e] :=
  sortedBy_of_adjacent hord fun i hi => by
    match i with
    | 0 => exact h01
    | 1 => exact h12
    | 2 => exact h23
    | 3 => exact h34
    | _ + 4 => simp at hi; omega

private theorem sortedBy_triple_adj {α : Type} {lt : α → α → Bool} {x0 x1 x2 : α}
    (h : SortedBy lt [x0, x1, x2]) :
    lt x1 x0 = false ∧ lt x2 x1 = false := by
  rw [sortedBy_iff_forall_lt] at h
  exact ⟨h 0 1 (by simp) (by simp) (by omega), h 1 2 (by simp) (by simp) (by omega)⟩

private theorem sortedBy_quad_adj {α : Type} {lt : α → α → Bool} {x0 x1 x2 x3 : α}
    (h : SortedBy lt [x0, x1, x2, x3]) :
    lt x1 x0 = false ∧ lt x2 x1 = false ∧ lt x3 x2 = false := by
  rw [sortedBy_iff_forall_lt] at h
  exact ⟨h 0 1 (by simp) (by simp) (by omega),
    h 1 2 (by simp) (by simp) (by omega),
    h 2 3 (by simp) (by simp) (by omega)⟩

private theorem valid3_of_perm {α : Type} {valid : α → Prop} {x0 x1 x2 a0 a1 a2 : α}
    (hv : valid a0 ∧ valid a1 ∧ valid a2) (hp : [x0, x1, x2].Perm [a0, a1, a2]) :
    valid x0 ∧ valid x1 ∧ valid x2 := by
  have h' := valid_of_perm (xs := [a0, a1, a2]) (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hv.1
    · exact hv.2.1
    · exact hv.2.2) hp
  exact ⟨h' x0 (by simp), h' x1 (by simp), h' x2 (by simp)⟩

private theorem valid4_of_perm {α : Type} {valid : α → Prop} {x0 x1 x2 x3 a0 a1 a2 a3 : α}
    (hv : valid a0 ∧ valid a1 ∧ valid a2 ∧ valid a3)
    (hp : [x0, x1, x2, x3].Perm [a0, a1, a2, a3]) :
    valid x0 ∧ valid x1 ∧ valid x2 ∧ valid x3 := by
  have h' := valid_of_perm (xs := [a0, a1, a2, a3]) (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hv.1
    · exact hv.2.1
    · exact hv.2.2.1
    · exact hv.2.2.2) hp
  exact ⟨h' x0 (by simp), h' x1 (by simp), h' x2 (by simp), h' x3 (by simp)⟩

private theorem bv64_and1_eq_zero_iff {r : BitVec 64} {b : Bool} (h : r.getLsbD 0 = b) :
    ((r &&& 1#64) == 0#64) = !b := by
  have hlsb : (r &&& 1#64).getLsbD 0 = b := by rw [BitVec.getLsbD_and, h]; simp
  cases b with
  | false =>
    rw [Bool.not_false, beq_iff_eq]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rcases i with _ | i
    · simpa using hlsb
    · simp [BitVec.getLsbD_and]
  | true =>
    rw [Bool.not_true, beq_eq_false_iff_ne]
    intro hEq; rw [hEq] at hlsb; simp at hlsb

private theorem bv64_zext32_and1_eq_zero_iff {r : BitVec 64} {b : Bool} (h : r.getLsbD 0 = b) :
    (((r.truncate 32).zeroExtend 64 &&& 1#64) == 0#64) = !b := by
  apply bv64_and1_eq_zero_iff
  simpa [BitVec.truncate_eq_setWidth, BitVec.getLsbD_eq_getElem] using h

private theorem ptsToPod16_eq_le128 (p : BitVec 64) (dq : Dfrac) (x : Pod16) :
    ptsTo p dq (pod16Bytes x) = ptsTo p dq (Arm64.leBytes128 (pod16ToU128 x)) := by
  rw [leBytes128_pod16ToU128]

private theorem val_encodeLE_pod16 (x : Pod16) :
    Val.encodeLE MemW.w128 (.v128 (pod16ToU128 x)) = pod16Bytes x := by
  simp [Val.encodeLE, leBytes128_pod16ToU128]

private theorem sepExists_sepConj_elim {α : Type} {Φ : α → SepProp} {F Q : SepProp}
    (h : ∀ x, Φ x ∗ F ⊢ Q) : (∃ₛ x, Φ x) ∗ F ⊢ Q := by
  ipm enter as [⟨x, hx⟩, hf]
  ipm exit
  exact Entails.trans (sepConj_elim_right _ _) (h x)

local macro "step_pod16_swap " pa:term ", " xa:term ", " pb:term ", " xb:term : tactic =>
  `(tactic| (
    rw [ptsToPod16_eq_le128 $pa .full $xa, ptsToPod16_eq_le128 $pb .full $xb]
    prog_steps_block
    rw [val_encodeLE_pod16, val_encodeLE_pod16]))

local macro "step_pod16_cmp " hInd:ident ", " pa:term ", " xa:term ", " pb:term ", " xb:term
    ", " r:ident ", " hr:ident : tactic =>
  `(tactic| (
    rw [ptsToPod16_eq_pair64 $pa .full $xa, ptsToPod16_eq_pair64 $pb .full $xb]
    prog_steps_block
    prog_ind_call! $hInd => $r
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun $hr => ?_
    dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map] at $hr:ident
    rw [← ptsToPod16_eq_pair64 $pa .full $xa, ← ptsToPod16_eq_pair64 $pb .full $xb]))

/-! ## 2. Retagging & Symbolic-Stack L2 Lowering Helpers -/

private theorem sort4_canon_id : stdSort4Pod16IndCanonAtom.id = canonStdSort4Pod16IndId := rfl
private theorem sort4_canon_relocs : stdSort4Pod16IndCanonAtom.relocs = [] := rfl
private theorem sort5_canon_id : stdSort5Pod16IndCanonAtom.id = canonStdSort5Pod16IndId := rfl

private theorem sort4_retag_parts {atom : CodeAtom} (hMatch : isStdSort4Pod16IndAtom atom = true) :
    atom.bytes = stdSort4Pod16IndCanonAtom.bytes ∧
    atom.relocs = stdSort4Pod16IndCanonAtom.relocs.map
      (remapReloc0 (sortIdMap1 canonStdSort4Pod16IndId atom.id) id) ∧
    Nat.max atom.align 4 % 4 = 0 := by
  unfold isStdSort4Pod16IndAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hMatch
  rw [sort4_canon_relocs, List.map_nil]
  exact ⟨hMatch.1.1, hMatch.1.2, hMatch.2⟩

private theorem sort4_pullPlacement_atomAddr (pl : LinkPlacement) (atomId : AtomId) :
    (pullPlacement0 pl (sortIdMap1 canonStdSort4Pod16IndId atomId) id).atomAddr
      stdSort4Pod16IndCanonAtom.id = pl.atomAddr atomId := by
  rw [sort4_canon_id]; simp [pullPlacement0, sortIdMap1]

private theorem sort5_pullPlacement_atomAddr (pl : LinkPlacement) (atomId : AtomId)
    (sort4Sym : String) :
    (pullPlacement0 pl (sortIdMap1 canonStdSort5Pod16IndId atomId)
      (pod16IndSymMap (sort4Sym := sort4Sym))).atomAddr stdSort5Pod16IndCanonAtom.id =
      pl.atomAddr atomId := by
  rw [sort5_canon_id]; simp [pullPlacement0, sortIdMap1]

private theorem sort5_pullPlacement_symAddr (pl : LinkPlacement) (atomId : AtomId)
    (sort4Sym : String) :
    (pullPlacement0 pl (sortIdMap1 canonStdSort5Pod16IndId atomId)
      (pod16IndSymMap (sort4Sym := sort4Sym))).symAddr stdSort4Pod16IndSym =
      pl.symAddr sort4Sym := by
  simp [pullPlacement0, pod16IndSymMap, stdIntrosortPod16IndSym, stdSort4Pod16IndSym]

private theorem sort5_pullPlacement_undefWeak (pl : LinkPlacement) (atomId : AtomId)
    (sort4Sym : String) :
    (pullPlacement0 pl (sortIdMap1 canonStdSort5Pod16IndId atomId)
      (pod16IndSymMap (sort4Sym := sort4Sym))).isUndefWeakTarget
      (.sym stdSort4Pod16IndSym true) =
      pl.isUndefWeakTarget (.sym sort4Sym true) := by
  simp [pullPlacement0, pod16IndSymMap, stdIntrosortPod16IndSym, stdSort4Pod16IndSym,
    LinkPlacement.isUndefWeakTarget]

private theorem stdSort4Pod16Ind_lowerSound_withStack
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [hPers : SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (cmpStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded stdSort4Pod16IndCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded stdSort4Pod16IndCanonAtom pl)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ stdSort4Pod16Ind_hints.indCalls →
      stdSort4Pod16Ind_ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then stdSort4Pod16Ind_hints.frameSize + cmpStack else cmpStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr stdSort4Pod16IndCanonAtom.id) ctx envCtx
      stdSort4Pod16Ind_cc (stdSort4Pod16Ind_hints.frameSize + cmpStack) .sysv
      stdSort4Pod16Ind_l2 := by
  have hL1 :=
    arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit stdSort4Pod16IndCanonAtom pl ctx
      stdSort4Pod16Ind_ccTable stdSort4Pod16Ind_cc stdSort4Pod16Ind_hints stdSort4Pod16Ind_l1
      envCtx cmpStack (fun _ => 0)
      (by decide) (fun _ h => h) hCode hVen stdSort4Pod16Ind_atom_ok stdSort4Pod16Ind_no_tpidr
      (by intro _ h; cases h) (by intro _ _ _ _ h; cases h) (hIndCalls := hIndCalls)
  have hPersL : arm64V4Arch.logic.Persistent ctx := ⟨hPers.persistent⟩
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx hPersL
      stdSort4Pod16Ind_l2 stdSort4Pod16Ind_l1 :=
    L2.raiseFn_refines_term arm64V4Arch .erased ctx hPersL
      stdSort4Pod16Ind_l1 L2.L2Hints.default
      (fun _ _ h => by cases h) (fun _ _ h => by simp [L2.L2Hints.default, L2.rawTableLookup] at h)
  exact (Arm64AbiLowerSoundTermNoTpidrWith.of_refines (by decide) (Entails.refl ctx) hRef hL1).forget

/-! ## 3. Proof of `std::__1::__sort4` (16-Byte POD Indirect Comparator) -/

private abbrev sort4Prog : MidProg :=
  MidProg.add MidProg.empty 0 { fn := stdSort4Pod16Ind_l2, cc := 0 }

private abbrev wpSort4Blk (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (blk : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased sort4Prog ext { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased ext { tlsBase := 0#64 } stdSort4Pod16Ind_l2 ab post post (fun o _ => onExit o) blk args

private abbrev sort4Post (lt : Pod16 → Pod16 → Bool) (cmpMem : SepProp) (dqComp : Dfrac)
    (cmpFn p0 p1 p2 p3 compSlot : BitVec 64) (a0 a1 a2 a3 : Pod16) : List Val → SepProp :=
  fun rets =>
    matchGprList 0 rets fun _ =>
      ∃ₛ (b0 b1 b2 b3 : Pod16),
        ⌜[b0, b1, b2, b3].Perm [a0, a1, a2, a3] ∧ SortedBy lt [b0, b1, b2, b3]⌝ ∗
        ptsTo p0 .full (pod16Bytes b0) ∗ ptsTo p1 .full (pod16Bytes b1) ∗
        ptsTo p2 .full (pod16Bytes b2) ∗ ptsTo p3 .full (pod16Bytes b3) ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem

private theorem sort4_B13_finish {onExit : ProcessOutcome → Prop}
    {lt : Pod16 → Pod16 → Bool} {cmpMem : SepProp} {dqComp : Dfrac}
    {cmpFn p0 p1 p2 p3 compSlot : BitVec 64} {a0 a1 a2 a3 b0 b1 b2 b3 : Pod16}
    {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (hPerm : [b0, b1, b2, b3].Perm [a0, a1, a2, a3]) (hSort : SortedBy lt [b0, b1, b2, b3]) :
    (ptsTo p0 .full (pod16Bytes b0) ∗ ptsTo p1 .full (pod16Bytes b1) ∗
      ptsTo p2 .full (pod16Bytes b2) ∗ ptsTo p3 .full (pod16Bytes b3) ∗
      ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ⊢
      wpSort4Blk ext onExit ab (sort4Post lt cmpMem dqComp cmpFn p0 p1 p2 p3 compSlot a0 a1 a2 a3)
        13 [] := by
  prog_enter; prog_steps_block
  dsimp only [sort4Post, matchGprList]
  refine Entails.trans ?_ (sepExists_intro _ b0)
  refine Entails.trans ?_ (sepExists_intro _ b1)
  refine Entails.trans ?_ (sepExists_intro _ b2)
  refine Entails.trans ?_ (sepExists_intro _ b3)
  exact pure_sepConj_intro_left ⟨hPerm, hSort⟩ (Entails.refl _)

private theorem sort4_B9_insert4 {onExit : ProcessOutcome → Prop}
    {lt : Pod16 → Pod16 → Bool} (hord : StrictWeakOrder lt)
    {valid : Pod16 → Prop} {cmpMem : SepProp} {dqComp : Dfrac} {cmpFn : BitVec 64}
    {cmpStack : Nat} {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {p0 p1 p2 p3 compSlot : BitVec 64} {a0 a1 a2 a3 x0 x1 x2 : Pod16}
    (hExtInd : ext.callsInd cmpFn 1 (pod16IndCmpV4Spec 1 lt valid cmpMem cmpStack))
    (hPerm3 : [x0, x1, x2].Perm [a0, a1, a2]) (hSort3 : SortedBy lt [x0, x1, x2])
    (hValid : valid a0 ∧ valid a1 ∧ valid a2 ∧ valid a3) :
    (ptsTo p0 .full (pod16Bytes x0) ∗ ptsTo p1 .full (pod16Bytes x1) ∗
      ptsTo p2 .full (pod16Bytes x2) ∗ ptsTo p3 .full (pod16Bytes a3) ∗
      ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ⊢
      wpSort4Blk ext onExit ab (sort4Post lt cmpMem dqComp cmpFn p0 p1 p2 p3 compSlot a0 a1 a2 a3)
        9 [.int .w64 p1, .int .w64 p0, .int .w64 compSlot, .int .w64 p2, .int .w64 p3] := by
  have ⟨hx01, hx12⟩ := sortedBy_triple_adj hSort3
  have ⟨hv0, hv1, hv2⟩ := valid3_of_perm ⟨hValid.1, hValid.2.1, hValid.2.2.1⟩ hPerm3
  have hv3 := hValid.2.2.2
  have hP3 : [x0, x1, x2, a3].Perm [a0, a1, a2, a3] := by simpa using List.Perm.append_right [a3] hPerm3
  prog_enter
  step_pod16_cmp hExtInd, p3, a3, p2, x2, r0, hr0
  prog_steps_block; rw [bv64_and1_eq_zero_iff hr0]
  cases hc2 : lt a3 x2 with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    exact Entails.trans (by sep_perm) (sort4_B13_finish hP3 (sortedBy_quad hord hx01 hx12 hc2))
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    prog_enter
    step_pod16_swap p3, a3, p2, x2
    step_pod16_cmp hExtInd, p2, a3, p1, x1, r1, hr1
    prog_steps_block; rw [bv64_and1_eq_zero_iff hr1]
    have hP2 : [x0, x1, a3, x2].Perm [a0, a1, a2, a3] :=
      (List.Perm.cons x0 (List.Perm.cons x1 (List.Perm.swap x2 a3 []))).trans hP3
    cases hc1 : lt a3 x1 with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact Entails.trans (by sep_perm)
        (sort4_B13_finish hP2 (sortedBy_quad hord hx01 hc1 (hord.asymm _ _ hc2)))
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      prog_enter
      step_pod16_swap p2, a3, p1, x1
      step_pod16_cmp hExtInd, p1, a3, p0, x0, r2, hr2
      prog_steps_block; rw [bv64_and1_eq_zero_iff hr2]
      have hP1 : [x0, a3, x1, x2].Perm [a0, a1, a2, a3] :=
        (List.Perm.cons x0 (List.Perm.swap x1 a3 [x2])).trans hP2
      cases hc0 : lt a3 x0 with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact Entails.trans (by sep_perm)
          (sort4_B13_finish hP1 (sortedBy_quad hord hc0 (hord.asymm _ _ hc1) hx12))
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        prog_enter
        step_pod16_swap p1, a3, p0, x0
        have hP0 : [a3, x0, x1, x2].Perm [a0, a1, a2, a3] :=
          (List.Perm.swap x0 a3 [x1, x2]).trans hP1
        exact Entails.trans (by sep_perm)
          (sort4_B13_finish hP0 (sortedBy_quad hord (hord.asymm _ _ hc0) hx01 hx12))

public section

/-- Placement-generic `FnSpecAt` for `std::__1::__sort4<..., bool (*&)(T, T), T*>`,
    verified on ProofLib V5 Tier 0 (`MidProg`). -/
theorem libcxx_std_sort4_pod16_ind_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {lt : Pod16 → Pod16 → Bool} (hord : StrictWeakOrder lt)
    (valid : Pod16 → Prop) (cmpMem : SepProp) (dqComp : Dfrac) (cmpFn : BitVec 64)
    (a0 a1 a2 a3 : Pod16) (cmpStack : Nat)
    {real : CodeAtom}
    (hMatch : isStdSort4Pod16IndAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hCmp : ctx ⊢ FnSpecAt onExit cmpFn (pod16IndCmpSpec lt valid cmpMem cmpStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stdSort4Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 cmpStack) := by
  let idMap := sortIdMap1 canonStdSort4Pod16IndId real.id
  let pl' := pullPlacement0 pl idMap id
  have ⟨hBytes, hRels, hAlign⟩ := sort4_retag_parts hMatch
  have hCode' : ctx ⊢ CodeAtomLoaded stdSort4Pod16IndCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_retag0_match
      (by rw [sort4_canon_id]; simp [idMap, sortIdMap1]) rfl hAlign hBytes hRels (by decide))
  have hVen' : ctx ⊢ AtomVeneersLoaded stdSort4Pod16IndCanonAtom pl' :=
    Entails.trans (Entails.trans (by sep_perm : ctx ⊢ ctx ∗ emp) (sepConj_elim_right ctx emp))
      (atomVeneersLoaded_of_noRelocs sort4_canon_relocs)
  have hLookup0 : stdSort4Pod16Ind_ccTable.lookup 0 = some (aapcs64CallConv 5 0 0 0 false) := by decide
  have hLookup1 : stdSort4Pod16Ind_ccTable.lookup 1 = some (aapcs64CallConv 4 1 0 0 false) := by decide
  let symAddr : SymId → BitVec 64 := fun _ => pl.atomAddr real.id
  let cmpV4 := pod16IndCmpV4Spec 1 lt valid cmpMem cmpStack
  let ext : Arm64EnvCtx :=
    (Arm64EnvCtx.empty symAddr stdSort4Pod16Ind_ccTable).withCallInd cmpFn 1 cmpV4
  let stackOf : SymId → Nat := fun _ => 192 + cmpStack
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := fun _ _ _ _ _ h => nomatch h
  have hExtInd : ext.callsInd cmpFn 1 cmpV4 := Arm64EnvCtx.withCallInd_hasCallInd_self _ _ _ _
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 0) ctx envCtx
        (aapcs64CallConv 5 0 0 0 false) (stackOf 0) .sysv stdSort4Pod16Ind_l2 := by
    intro envCtx _ hIndEq _ _
    have hLo := stdSort4Pod16Ind_lowerSound_withStack onExit pl' ctx envCtx cmpStack hCode' hVen'
      (by
        intro desc calleeCc targetPc spec hMem hLk hInd
        rw [hIndEq] at hInd
        rcases hInd with ⟨rfl, _, rfl⟩ | hEmpty
        · have hDesc : desc.ccId = 1 ∧ desc.isTail = false ∧ desc.flavor = .sysv := by
            simp only [stdSort4Pod16Ind_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
          rcases hDesc with ⟨hCc1, hTail, hFlav⟩
          rw [hCc1, hLookup1] at hLk; injection hLk with hCcEq; subst hCcEq
          exact ⟨cmpStack, CallSig.c 4 1 cmpStack .sysv, by simp [hTail], by rw [hFlav]; rfl,
            fnSpecAt_toCallSpec_pod16IndCmp (Nat.le_refl _) hCmp⟩
        · cases hEmpty)
    have hEntryEq : pl'.atomAddr stdSort4Pod16IndCanonAtom.id = ext.symAddr 0 :=
      sort4_pullPlacement_atomAddr pl real.id
    have hCcEq : stdSort4Pod16Ind_cc = aapcs64CallConv 5 0 0 0 false := by decide
    have hSnEq : stdSort4Pod16Ind_hints.frameSize + cmpStack = stackOf 0 := by
      simp [stdSort4Pod16Ind_hints, stackOf]
    simpa [hEntryEq, hCcEq, hSnEq] using hLo
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 0) (ccId := 0) (nArgs := 5) (nRets := 0) (sn := 192 + cmpStack)
    (fn := stdSort4Pod16Ind_l2)
    (spec := stdSort4Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 cmpStack)
    hExt hLookup0 rfl (Nat.le_refl _) hLower ?_
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdSort4Pod16IndSpec, CallSpec.fn5_void]
  refine matchGprList_elim 5 args _
    (fun a =>
      wpProgCall arm64V4Arch .erased sort4Prog ext { tlsBase := 0#64 } (fun o _ => onExit o) 0 0 a
        (fun rets => matchGprList 5 a fun xs => matchGprList 0 rets fun _ =>
          ∃ₛ (b0 b1 b2 b3 : Pod16),
            ⌜[b0, b1, b2, b3].Perm [a0, a1, a2, a3] ∧ SortedBy lt [b0, b1, b2, b3]⌝ ∗
            ptsTo (CallSpec.a64 (xs.map AbiVal.gpr) 0) .full (pod16Bytes b0) ∗
            ptsTo (CallSpec.a64 (xs.map AbiVal.gpr) 1) .full (pod16Bytes b1) ∗
            ptsTo (CallSpec.a64 (xs.map AbiVal.gpr) 2) .full (pod16Bytes b2) ∗
            ptsTo (CallSpec.a64 (xs.map AbiVal.gpr) 3) .full (pod16Bytes b3) ∗
            ptsToU64 (CallSpec.a64 (xs.map AbiVal.gpr) 4) dqComp cmpFn ∗ cmpMem))
    fun xs hLen => ?_
  rcases xs with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨compSlot, _ | _⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hLen <;> try omega
  dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, matchGprList]
  refine pure_sepConj_elim_left fun hValid => ?_
  have ⟨hv0, hv1, hv2, hv3⟩ := hValid
  prog_inline; intro ab _
  step_pod16_cmp hExtInd, p0, a0, p1, a1, r0, hr0
  step_pod16_cmp hExtInd, p2, a2, p1, a1, r1, hr1
  prog_steps_block; rw [bv64_zext32_and1_eq_zero_iff hr0]
  cases h10 : lt a1 a0 with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    prog_enter; prog_steps_block; rw [bv64_and1_eq_zero_iff hr1]
    cases h21 : lt a2 a1 with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact Entails.trans (by sep_perm)
        (sort4_B9_insert4 hord hExtInd (List.Perm.refl _) (sortedBy_triple hord h10 h21) hValid)
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      prog_enter
      step_pod16_swap p2, a2, p1, a1
      step_pod16_cmp hExtInd, p1, a2, p0, a0, r2, hr2
      prog_steps_block; rw [bv64_and1_eq_zero_iff hr2]
      have hP : [a0, a2, a1].Perm [a0, a1, a2] := List.Perm.cons a0 (List.Perm.swap a1 a2 [])
      cases h20 : lt a2 a0 with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact Entails.trans (by sep_perm)
          (sort4_B9_insert4 hord hExtInd hP (sortedBy_triple hord h20 (hord.asymm _ _ h21)) hValid)
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        prog_enter
        step_pod16_swap p1, a2, p0, a0
        exact Entails.trans (by sep_perm)
          (sort4_B9_insert4 hord hExtInd ((List.Perm.swap a0 a2 [a1]).trans hP)
            (sortedBy_triple hord (hord.asymm _ _ h20) h10) hValid)
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block; rw [bv64_and1_eq_zero_iff hr1]
    have hP01 : [a1, a0, a2].Perm [a0, a1, a2] := List.Perm.swap a0 a1 [a2]
    cases h21 : lt a2 a1 with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      prog_enter
      step_pod16_swap p1, a1, p0, a0
      step_pod16_cmp hExtInd, p2, a2, p1, a0, r2, hr2
      prog_steps_block; rw [bv64_and1_eq_zero_iff hr2]
      cases h20 : lt a2 a0 with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact Entails.trans (by sep_perm)
          (sort4_B9_insert4 hord hExtInd hP01 (sortedBy_triple hord (hord.asymm _ _ h10) h20) hValid)
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        prog_enter
        rw [ptsToPod16_eq_le128 p2 .full a2, ptsToPod16_eq_le128 p1 .full a0]
        prog_steps_block; prog_enter; prog_steps_block
        rw [val_encodeLE_pod16, val_encodeLE_pod16]
        exact Entails.trans (by sep_perm)
          (sort4_B9_insert4 hord hExtInd ((List.Perm.cons a1 (List.Perm.swap a0 a2 [])).trans hP01)
            (sortedBy_triple hord h21 (hord.asymm _ _ h20)) hValid)
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      prog_enter
      rw [ptsToPod16_eq_le128 p2 .full a2, ptsToPod16_eq_le128 p0 .full a0]
      prog_steps_block; prog_enter; prog_steps_block
      rw [val_encodeLE_pod16, val_encodeLE_pod16]
      have hP : [a2, a1, a0].Perm [a0, a1, a2] :=
        (List.Perm.swap a1 a2 [a0]).trans ((List.Perm.cons a1 (List.Perm.swap a0 a2 [])).trans hP01)
      exact Entails.trans (by sep_perm)
        (sort4_B9_insert4 hord hExtInd hP
          (sortedBy_triple hord (hord.asymm _ _ h21) (hord.asymm _ _ h10)) hValid)

/-- Placement-generic `AbiCallOk` for `std::__1::__sort4<..., bool (*&)(T, T), T*>`. -/
theorem libcxx_std_sort4_pod16_ind_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {lt : Pod16 → Pod16 → Bool} (hord : StrictWeakOrder lt)
    (valid : Pod16 → Prop) (cmpMem : SepProp) (dqComp : Dfrac) (cmpFn : BitVec 64)
    (a0 a1 a2 a3 : Pod16) (cmpStack : Nat)
    {real : CodeAtom}
    (hMatch : isStdSort4Pod16IndAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hCmp : ctx ⊢ FnSpecAt onExit cmpFn (pod16IndCmpSpec lt valid cmpMem cmpStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stdSort4Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 cmpStack).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_sort4_pod16_ind_fnSpecAt hord valid cmpMem dqComp cmpFn a0 a1 a2 a3 cmpStack
      hMatch hCode hCmp)

end

/-! ## 4. Proof of `std::__1::__sort5` (16-Byte POD Indirect Comparator) -/

private abbrev sort5Prog : MidProg :=
  MidProg.add MidProg.empty 1 { fn := stdSort5Pod16Ind_l2, cc := 0 }

private abbrev wpSort5Blk (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (blk : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased sort5Prog ext { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased ext { tlsBase := 0#64 } stdSort5Pod16Ind_l2 ab post post (fun o _ => onExit o) blk args

private abbrev sort5Post (lt : Pod16 → Pod16 → Bool) (cmpMem : SepProp) (dqComp : Dfrac)
    (cmpFn p0 p1 p2 p3 p4 compSlot : BitVec 64) (a0 a1 a2 a3 a4 : Pod16) : List Val → SepProp :=
  fun rets =>
    matchGprList 0 rets fun _ =>
      ∃ₛ (b0 b1 b2 b3 b4 : Pod16),
        ⌜[b0, b1, b2, b3, b4].Perm [a0, a1, a2, a3, a4] ∧ SortedBy lt [b0, b1, b2, b3, b4]⌝ ∗
        ptsTo p0 .full (pod16Bytes b0) ∗ ptsTo p1 .full (pod16Bytes b1) ∗
        ptsTo p2 .full (pod16Bytes b2) ∗ ptsTo p3 .full (pod16Bytes b3) ∗
        ptsTo p4 .full (pod16Bytes b4) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem

private theorem sort5_B5_finish {onExit : ProcessOutcome → Prop}
    {lt : Pod16 → Pod16 → Bool} {cmpMem : SepProp} {dqComp : Dfrac}
    {cmpFn p0 p1 p2 p3 p4 compSlot : BitVec 64} {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Pod16}
    {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    (hPerm : [b0, b1, b2, b3, b4].Perm [a0, a1, a2, a3, a4])
    (hSort : SortedBy lt [b0, b1, b2, b3, b4]) :
    (ptsTo p0 .full (pod16Bytes b0) ∗ ptsTo p1 .full (pod16Bytes b1) ∗
      ptsTo p2 .full (pod16Bytes b2) ∗ ptsTo p3 .full (pod16Bytes b3) ∗
      ptsTo p4 .full (pod16Bytes b4) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ⊢
      wpSort5Blk ext onExit ab
        (sort5Post lt cmpMem dqComp cmpFn p0 p1 p2 p3 p4 compSlot a0 a1 a2 a3 a4) 5 [] := by
  prog_enter; prog_steps_block
  dsimp only [sort5Post, matchGprList]
  refine Entails.trans ?_ (sepExists_intro _ b0)
  refine Entails.trans ?_ (sepExists_intro _ b1)
  refine Entails.trans ?_ (sepExists_intro _ b2)
  refine Entails.trans ?_ (sepExists_intro _ b3)
  refine Entails.trans ?_ (sepExists_intro _ b4)
  exact pure_sepConj_intro_left ⟨hPerm, hSort⟩ (Entails.refl _)

private theorem libcxx_std_sort5_pod16_ind_fnSpecAt_core
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {lt : Pod16 → Pod16 → Bool} (hord : StrictWeakOrder lt)
    (valid : Pod16 → Prop) (cmpMem : SepProp) (dqComp : Dfrac) (cmpFn : BitVec 64)
    (a0 a1 a2 a3 a4 : Pod16) (cmpStack : Nat)
    (sort4Sym : String) {real : CodeAtom}
    (hBytes : real.bytes = stdSort5Pod16IndCanonAtom.bytes)
    (hRels : real.relocs = stdSort5Pod16IndCanonAtom.relocs.map
      (remapReloc0 (sortIdMap1 canonStdSort5Pod16IndId real.id)
        (pod16IndSymMap (sort4Sym := sort4Sym))))
    (hAlign : Nat.max real.align 4 % 4 = 0)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hWeak : pl.isUndefWeakTarget (.sym sort4Sym true) = false)
    (hCmp : ctx ⊢ FnSpecAt onExit cmpFn (pod16IndCmpSpec lt valid cmpMem cmpStack))
    (hSort4 : ∀ x0 x1 x2 x3,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort4Sym)
        (stdSort4Pod16IndSpec lt valid cmpMem dqComp cmpFn x0 x1 x2 x3 cmpStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stdSort5Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 a4 cmpStack) := by
  let idMap := sortIdMap1 canonStdSort5Pod16IndId real.id
  let symMap := pod16IndSymMap (sort4Sym := sort4Sym)
  let pl' := pullPlacement0 pl idMap symMap
  have hCode' : ctx ⊢ CodeAtomLoaded stdSort5Pod16IndCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_retag0_match
      (by rw [sort5_canon_id]; simp [idMap, sortIdMap1]) rfl hAlign hBytes hRels (by decide))
  have hVen' : ctx ⊢ AtomVeneersLoaded stdSort5Pod16IndCanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_retag0
      (by rw [sort5_canon_id]; simp [idMap, sortIdMap1]) hRels)
  have hLookup0 : stdSort5Pod16Ind_ccTable.lookup 0 = some (aapcs64CallConv 6 0 0 0 false) := by decide
  have hLookup1 : stdSort5Pod16Ind_ccTable.lookup 1 = some (aapcs64CallConv 5 0 0 0 false) := by decide
  have hLookup2 : stdSort5Pod16Ind_ccTable.lookup 2 = some (aapcs64CallConv 4 1 0 0 false) := by decide
  let symAddr : SymId → BitVec 64 := fun s =>
    if s == 0 then pl.symAddr sort4Sym else pl.atomAddr real.id
  let sort4V4 := V4CallSpec.ofCallSpecExact 1 5 0
    (stdSort4Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 cmpStack)
  let cmpV4 := pod16IndCmpV4Spec 2 lt valid cmpMem cmpStack
  let ext0 : Arm64EnvCtx :=
    (Arm64EnvCtx.empty symAddr stdSort5Pod16Ind_ccTable).withCallInd cmpFn 2 cmpV4
  let ext : Arm64EnvCtx := ext0.withCall 0 1 sort4V4
  let stackOf : SymId → Nat := fun s => if s == 0 then 192 + cmpStack else 320 + cmpStack
  have hExt0 : Arm64ExtSound onExit ctx ext0 stackOf .sysv := fun _ _ _ _ _ h => nomatch h
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_callSpec hExt0 hLookup1 rfl (by simp [stackOf]) (hSort4 a0 a1 a2 a3)
  have hExtInd : ext.callsInd cmpFn 2 cmpV4 := Arm64EnvCtx.withCallInd_hasCallInd_self _ _ _ _
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 1) ctx envCtx
        (aapcs64CallConv 6 0 0 0 false) (stackOf 1) .sysv stdSort5Pod16Ind_l2 := by
    intro envCtx _ hIndEq _ hEnvCalls
    have hLo := stdSort5Pod16Ind_lowerSoundWith onExit pl' ctx envCtx
      (192 + cmpStack) (fun _ => 192 + cmpStack) hCode' hVen' (fun _ _ => Nat.le_refl _)
      (by
        intro desc calleeCc sig spec hMem hLk hSig hCall
        simp only [stdSort5Pod16Ind_hints, List.mem_singleton] at hMem; subst hMem
        refine ⟨(sort5_pullPlacement_undefWeak pl real.id sort4Sym).trans hWeak, ?_⟩
        have hAddr : pl'.resolveTarget (.sym stdSort4Pod16IndSym true) 0 = ext.symAddr 0 := by
          change pl'.symAddr stdSort4Pod16IndSym + 0#64 = pl.symAddr sort4Sym
          rw [BitVec.add_zero]; exact sort5_pullPlacement_symAddr pl real.id sort4Sym
        change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym stdSort4Pod16IndSym true) 0)
          (V4CallSpec.toCallSpec sig spec)
        rw [hAddr]; exact hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall)
      (by
        intro desc calleeCc targetPc spec hMem hLk hInd
        rw [hIndEq] at hInd
        rcases hInd with ⟨rfl, _, rfl⟩ | hEmpty
        · have hDesc : desc.ccId = 2 ∧ desc.isTail = false ∧ desc.flavor = .sysv := by
            simp only [stdSort5Pod16Ind_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
            rcases hMem with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
          rcases hDesc with ⟨hCc2, hTail, hFlav⟩
          rw [hCc2, hLookup2] at hLk; injection hLk with hCcEq; subst hCcEq
          exact ⟨cmpStack, CallSig.c 4 1 cmpStack .sysv, by simp [hTail], by rw [hFlav]; rfl,
            fnSpecAt_toCallSpec_pod16IndCmp (Nat.le_refl _) hCmp⟩
        · cases hEmpty)
    have hEntryEq : pl'.atomAddr stdSort5Pod16IndCanonAtom.id = ext.symAddr 1 :=
      sort5_pullPlacement_atomAddr pl real.id sort4Sym
    have hCcEq : stdSort5Pod16Ind_cc = aapcs64CallConv 6 0 0 0 false := by decide
    have hSnEq : stdSort5Pod16Ind_hints.frameSize + (192 + cmpStack) = stackOf 1 := by
      simp [stdSort5Pod16Ind_hints, stackOf]; omega
    simpa [hEntryEq, hCcEq, hSnEq] using hLo.forget
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (sym := 1) (ccId := 0) (nArgs := 6) (nRets := 0) (sn := 320 + cmpStack)
    (fn := stdSort5Pod16Ind_l2)
    (spec := stdSort5Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 a4 cmpStack)
    hExt hLookup0 rfl (by simp [stackOf]) hLower ?_
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdSort5Pod16IndSpec, CallSpec.fn6_void]
  refine matchGprList_elim 6 args _
    (fun a =>
      wpProgCall arm64V4Arch .erased sort5Prog ext { tlsBase := 0#64 } (fun o _ => onExit o) 1 0 a
        (fun rets => matchGprList 6 a fun xs => matchGprList 0 rets fun _ =>
          ∃ₛ (b0 b1 b2 b3 b4 : Pod16),
            ⌜[b0, b1, b2, b3, b4].Perm [a0, a1, a2, a3, a4] ∧ SortedBy lt [b0, b1, b2, b3, b4]⌝ ∗
            ptsTo (CallSpec.a64 (xs.map AbiVal.gpr) 0) .full (pod16Bytes b0) ∗
            ptsTo (CallSpec.a64 (xs.map AbiVal.gpr) 1) .full (pod16Bytes b1) ∗
            ptsTo (CallSpec.a64 (xs.map AbiVal.gpr) 2) .full (pod16Bytes b2) ∗
            ptsTo (CallSpec.a64 (xs.map AbiVal.gpr) 3) .full (pod16Bytes b3) ∗
            ptsTo (CallSpec.a64 (xs.map AbiVal.gpr) 4) .full (pod16Bytes b4) ∗
            ptsToU64 (CallSpec.a64 (xs.map AbiVal.gpr) 5) dqComp cmpFn ∗ cmpMem))
    fun xs hLen => ?_
  rcases xs with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨compSlot, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hLen <;> try omega
  dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, matchGprList]
  refine pure_sepConj_elim_left fun hValid => ?_
  have ⟨hv0, hv1, hv2, hv3, hv4⟩ := hValid
  prog_inline; intro ab _
  prog_steps_block
  prog_ext_call! => _
  dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map]
  refine sepExists_sepConj_elim fun x0 => sepExists_sepConj_elim fun x1 =>
    sepExists_sepConj_elim fun x2 => sepExists_sepConj_elim fun x3 => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hPerm4, hSort4⟩ => ?_
  have ⟨hx01, hx12, hx23⟩ := sortedBy_quad_adj hSort4
  have ⟨hvx0, hvx1, hvx2, hvx3⟩ := valid4_of_perm ⟨hv0, hv1, hv2, hv3⟩ hPerm4
  have hP4 : [x0, x1, x2, x3, a4].Perm [a0, a1, a2, a3, a4] := by
    simpa using List.Perm.append_right [a4] hPerm4
  step_pod16_cmp hExtInd, p4, a4, p3, x3, r0, hr0
  prog_steps_block; rw [bv64_and1_eq_zero_iff hr0]
  cases hc3 : lt a4 x3 with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    exact Entails.trans (by sep_perm) (sort5_B5_finish hP4 (sortedBy_quint hord hx01 hx12 hx23 hc3))
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    prog_enter
    step_pod16_swap p4, a4, p3, x3
    step_pod16_cmp hExtInd, p3, a4, p2, x2, r1, hr1
    prog_steps_block; rw [bv64_and1_eq_zero_iff hr1]
    have hP3 : [x0, x1, x2, a4, x3].Perm [a0, a1, a2, a3, a4] :=
      (List.Perm.cons x0 (List.Perm.cons x1 (List.Perm.cons x2 (List.Perm.swap x3 a4 [])))).trans hP4
    cases hc2 : lt a4 x2 with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact Entails.trans (by sep_perm)
        (sort5_B5_finish hP3 (sortedBy_quint hord hx01 hx12 hc2 (hord.asymm _ _ hc3)))
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      prog_enter
      step_pod16_swap p3, a4, p2, x2
      step_pod16_cmp hExtInd, p2, a4, p1, x1, r2, hr2
      prog_steps_block; rw [bv64_and1_eq_zero_iff hr2]
      have hP2 : [x0, x1, a4, x2, x3].Perm [a0, a1, a2, a3, a4] :=
        (List.Perm.cons x0 (List.Perm.cons x1 (List.Perm.swap x2 a4 [x3]))).trans hP3
      cases hc1 : lt a4 x1 with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact Entails.trans (by sep_perm)
          (sort5_B5_finish hP2 (sortedBy_quint hord hx01 hc1 (hord.asymm _ _ hc2) hx23))
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        prog_enter
        step_pod16_swap p2, a4, p1, x1
        step_pod16_cmp hExtInd, p1, a4, p0, x0, r3, hr3
        prog_steps_block; rw [bv64_and1_eq_zero_iff hr3]
        have hP1 : [x0, a4, x1, x2, x3].Perm [a0, a1, a2, a3, a4] :=
          (List.Perm.cons x0 (List.Perm.swap x1 a4 [x2, x3])).trans hP2
        cases hc0 : lt a4 x0 with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          exact Entails.trans (by sep_perm)
            (sort5_B5_finish hP1 (sortedBy_quint hord hc0 (hord.asymm _ _ hc1) hx12 hx23))
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          prog_enter
          step_pod16_swap p1, a4, p0, x0
          have hP0 : [a4, x0, x1, x2, x3].Perm [a0, a1, a2, a3, a4] :=
            (List.Perm.swap x0 a4 [x1, x2, x3]).trans hP1
          exact Entails.trans (by sep_perm)
            (sort5_B5_finish hP0 (sortedBy_quint hord (hord.asymm _ _ hc0) hx01 hx12 hx23))

public section

/-- Decidable (`by decide`) matcher for `std::__1::__sort5<..., bool (*&)(T, T), T*>`
    parameterized by the downstream mangled symbol name of `__sort4`. -/
@[expose] def isStdSort5Pod16IndAtomSym (atom : CodeAtom)
    (sort4Sym : String := stdSort4Pod16IndSym) : Bool :=
  let idMap := sortIdMap1 canonStdSort5Pod16IndId atom.id
  let symMap := pod16IndSymMap (sort4Sym := sort4Sym)
  atom.bytes == stdSort5Pod16IndCanonAtom.bytes &&
  atom.relocs == stdSort5Pod16IndCanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Placement-generic `FnSpecAt` for `std::__1::__sort5<..., bool (*&)(T, T), T*>`
    parameterized by an arbitrary downstream `sort4Sym`. -/
theorem libcxx_std_sort5_pod16_ind_fnSpecAt_sym
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {lt : Pod16 → Pod16 → Bool} (hord : StrictWeakOrder lt)
    (valid : Pod16 → Prop) (cmpMem : SepProp) (dqComp : Dfrac) (cmpFn : BitVec 64)
    (a0 a1 a2 a3 a4 : Pod16) (cmpStack : Nat)
    (sort4Sym : String := stdSort4Pod16IndSym)
    {real : CodeAtom}
    (hMatch : isStdSort5Pod16IndAtomSym real sort4Sym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hWeak : pl.isUndefWeakTarget (.sym sort4Sym true) = false)
    (hCmp : ctx ⊢ FnSpecAt onExit cmpFn (pod16IndCmpSpec lt valid cmpMem cmpStack))
    (hSort4 : ∀ x0 x1 x2 x3,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort4Sym)
        (stdSort4Pod16IndSpec lt valid cmpMem dqComp cmpFn x0 x1 x2 x3 cmpStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stdSort5Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 a4 cmpStack) := by
  unfold isStdSort5Pod16IndAtomSym at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  exact libcxx_std_sort5_pod16_ind_fnSpecAt_core hord valid cmpMem dqComp cmpFn
    a0 a1 a2 a3 a4 cmpStack sort4Sym hMatch.1.1 hMatch.1.2 hMatch.2 hCode hVen hWeak hCmp hSort4

/-- Placement-generic `AbiCallOk` for `std::__1::__sort5<..., bool (*&)(T, T), T*>`
    parameterized by an arbitrary downstream `sort4Sym`. -/
theorem libcxx_std_sort5_pod16_ind_abi_ok_sym
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {lt : Pod16 → Pod16 → Bool} (hord : StrictWeakOrder lt)
    (valid : Pod16 → Prop) (cmpMem : SepProp) (dqComp : Dfrac) (cmpFn : BitVec 64)
    (a0 a1 a2 a3 a4 : Pod16) (cmpStack : Nat)
    (sort4Sym : String := stdSort4Pod16IndSym)
    {real : CodeAtom}
    (hMatch : isStdSort5Pod16IndAtomSym real sort4Sym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hWeak : pl.isUndefWeakTarget (.sym sort4Sym true) = false)
    (hCmp : ctx ⊢ FnSpecAt onExit cmpFn (pod16IndCmpSpec lt valid cmpMem cmpStack))
    (hSort4 : ∀ x0 x1 x2 x3,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort4Sym)
        (stdSort4Pod16IndSpec lt valid cmpMem dqComp cmpFn x0 x1 x2 x3 cmpStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stdSort5Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 a4 cmpStack).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_sort5_pod16_ind_fnSpecAt_sym hord valid cmpMem dqComp cmpFn
      a0 a1 a2 a3 a4 cmpStack sort4Sym hMatch hCode hVen hWeak hCmp hSort4)

/-- Placement-generic `FnSpecAt` for `std::__1::__sort5<..., bool (*&)(T, T), T*>`,
    matching `isStdSort5Pod16IndAtom`. -/
theorem libcxx_std_sort5_pod16_ind_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {lt : Pod16 → Pod16 → Bool} (hord : StrictWeakOrder lt)
    (valid : Pod16 → Prop) (cmpMem : SepProp) (dqComp : Dfrac) (cmpFn : BitVec 64)
    (a0 a1 a2 a3 a4 : Pod16) (cmpStack : Nat)
    {real : CodeAtom}
    (hMatch : isStdSort5Pod16IndAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hWeak : pl.isUndefWeakTarget (.sym stdSort4Pod16IndSym true) = false)
    (hCmp : ctx ⊢ FnSpecAt onExit cmpFn (pod16IndCmpSpec lt valid cmpMem cmpStack))
    (hSort4 : ∀ x0 x1 x2 x3,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdSort4Pod16IndSym)
        (stdSort4Pod16IndSpec lt valid cmpMem dqComp cmpFn x0 x1 x2 x3 cmpStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stdSort5Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 a4 cmpStack) := by
  unfold isStdSort5Pod16IndAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  exact libcxx_std_sort5_pod16_ind_fnSpecAt_core hord valid cmpMem dqComp cmpFn
    a0 a1 a2 a3 a4 cmpStack stdSort4Pod16IndSym hMatch.1.1 hMatch.1.2 hMatch.2 hCode hVen hWeak hCmp hSort4

/-- Placement-generic `AbiCallOk` for `std::__1::__sort5<..., bool (*&)(T, T), T*>`. -/
theorem libcxx_std_sort5_pod16_ind_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {lt : Pod16 → Pod16 → Bool} (hord : StrictWeakOrder lt)
    (valid : Pod16 → Prop) (cmpMem : SepProp) (dqComp : Dfrac) (cmpFn : BitVec 64)
    (a0 a1 a2 a3 a4 : Pod16) (cmpStack : Nat)
    {real : CodeAtom}
    (hMatch : isStdSort5Pod16IndAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hWeak : pl.isUndefWeakTarget (.sym stdSort4Pod16IndSym true) = false)
    (hCmp : ctx ⊢ FnSpecAt onExit cmpFn (pod16IndCmpSpec lt valid cmpMem cmpStack))
    (hSort4 : ∀ x0 x1 x2 x3,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdSort4Pod16IndSym)
        (stdSort4Pod16IndSpec lt valid cmpMem dqComp cmpFn x0 x1 x2 x3 cmpStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stdSort5Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 a4 cmpStack).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_sort5_pod16_ind_fnSpecAt hord valid cmpMem dqComp cmpFn
      a0 a1 a2 a3 a4 cmpStack hMatch hCode hVen hWeak hCmp hSort4)

end

end VerifiedLibraries.Libcxx.Sort
