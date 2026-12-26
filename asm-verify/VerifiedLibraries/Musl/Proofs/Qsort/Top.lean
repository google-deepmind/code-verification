/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Pure.Qsort
public import VerifiedLibraries.Musl.Proofs.Qsort.Atoms
public import VerifiedLibraries.Musl.Proofs.Qsort.Defs
public import VerifiedLibraries.Musl.Proofs.Qsort.WrapBreak
public import VerifiedLibraries.Musl.Proofs.Qsort.PartialInsertionSort
import VerifiedLibraries.Musl.Proofs.AtomTemplate
import VerifiedLibraries.Musl.Proofs.Qsort.CcTable
import VerifiedLibraries.Musl.Proofs.Qsort.BodyAtom
import VerifiedLibraries.Musl.Proofs.Qsort.BodyBridge
import VerifiedLibraries.Musl.Proofs.Qsort.Swap
import VerifiedLibraries.Musl.Proofs.Qsort.OuterLoop
import VerifiedLibraries.Musl.Generated.QsortBodyV4
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics

/-!
# Verified Stock Zig 0.17.1 / Musl `qsort` (`VerifiedLibraries.Musl.Proofs.Qsort.Top`)

Placement-generic end-to-end AArch64 machine-code soundness theorems for the 4-atom
musl / Zig 0.17.1 PDQ `qsort(base, nmemb, size, compar)` implementation:

- `qsort_canon_ok`: canonical 4-atom template bundle (`qsortCanonCtx`)
- `qsort_bundle_ok` / `qsort_bundle_sym_ok`: arbitrary matched `QsortAtomBundle`
- `qsort_atom_ok` / `qsort_sym_ok`: `QsortIds`-parametric bundle (`qsortCtxOf`)
- `qsort_codeAtom_ok`: 4 individual `CodeAtom`s convenience alias
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure VerifiedLibraries.Musl.Generated.QsortBodyV4

/-! ### 1. Certified Hint & Layout Checks -/

private theorem qsortBody_layout_ok :
    qsortBodyLayoutOk qsortBody_hints qsortBody_l1 qsortBody_l2 = true := by
  decide +kernel

private theorem qsortBody_hints_dataRefs_ok :
    qsortBody_hints.dataRefs.all (fun d =>
      decide (d.sym = qsortWrapSymId ∧ d.symAddend = 0 ∧
              d.target = .atom qsortWrapCanonId 0 ∧ d.addend = 0)) = true := by
  decide

private theorem qsortBody_hints_callees_ok :
    qsortBody_hints.callees.all (fun d =>
      decide ((d.sym = breakPatternsSymId ∧ d.ccId = 2 ∧
               d.target = .atom breakPatternsCanonId 0 ∧ d.addend = 0 ∧ d.flavor = .sysv) ∨
              (d.sym = partialInsertionSortSymId ∧ d.ccId = 3 ∧
               d.target = .atom partialInsertionSortCanonId 0 ∧ d.addend = 0 ∧ d.flavor = .sysv))) = true := by
  decide

private theorem qsortBody_hints_indCalleesExt_ok :
    qsortBody_hints.indCalleesExt.all (fun d =>
      decide (d.ccId = 1 ∧ d.flavor = .sysv)) = true := by
  decide

/-! ### 2. Placement & Veneer Transport Helpers -/

/-- Discharge `AtomVeneersLoaded qsortCanonAtom pl` from `QsortCanonPlacement pl`. -/
public theorem QsortCanonPlacement.atomVeneersLoaded {pl : LinkPlacement}
    (hpl : QsortCanonPlacement pl) :
    emp ⊢ AtomVeneersLoaded qsortCanonAtom pl := by
  refine atomVeneersLoaded_of_relocs fun r hmem hkind => ?_
  change r ∈ qsortCanonAtom.relocs at hmem
  have hRel : qsortCanonAtom.relocs = [
      { offset := 0x24, kind := .adrpHi21, target := .atom qsortWrapCanonId 0, addend := 0 },
      { offset := 0x28, kind := .addLo12, target := .atom qsortWrapCanonId 0, addend := 0 },
      { offset := 0x598, kind := .call26, target := .atom breakPatternsCanonId 0, addend := 0 },
      { offset := 0xc94, kind := .call26, target := .atom partialInsertionSortCanonId 0, addend := 0 }
    ] := rfl
  rw [hRel] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · rcases hkind with hc | hj
    · cases hc
    · cases hj
  · rcases hkind with hc | hj
    · cases hc
    · cases hj
  · exact hpl.ven_break
  · exact hpl.ven_pis

/-- Discharge `AtomVeneersLoaded (qsortAtomOf ids) pl` from `QsortPlacementOf ids pl`. -/
public theorem QsortPlacementOf.atomVeneersLoaded {ids : QsortIds} {pl : LinkPlacement}
    (hpl : QsortPlacementOf ids pl) :
    emp ⊢ AtomVeneersLoaded (qsortAtomOf ids) pl := by
  refine atomVeneersLoaded_of_relocs fun r hmem hkind => ?_
  dsimp only [qsortAtomOf] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · rcases hkind with hc | hj
    · cases hc
    · cases hj
  · rcases hkind with hc | hj
    · cases hc
    · cases hj
  · exact hpl.ven_break
  · exact hpl.ven_pis

/-- Transport `AtomVeneersLoaded b.qsort pl` onto canonical `qsortCanonAtom` under
    `remapAtomPlacement b.idMap pl`. -/
private theorem atomVeneersLoaded_qsortCanon_of_bundle {b : QsortAtomBundle} {pl : LinkPlacement}
    (hMatch : b.matches = true) :
    AtomVeneersLoaded b.qsort pl ⊢
      AtomVeneersLoaded qsortCanonAtom (remapAtomPlacement b.idMap pl) := by
  unfold QsortAtomBundle.matches at hMatch
  simp only [Bool.and_eq_true] at hMatch
  have hQ := hMatch.1.1.1
  unfold matchesCodeAtomTemplate at hQ
  simp only [Bool.and_eq_true, beq_iff_eq] at hQ
  obtain ⟨⟨⟨⟨hId, _⟩, hRelocs⟩, _⟩, _⟩ := hQ
  unfold AtomVeneersLoaded
  refine pers_mono ?_
  refine sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_
  refine pure_sepConj_elim_right fun ⟨hMem, hKind, hVen⟩ => ?_
  have hMem' : remapReloc b.idMap r ∈ b.qsort.relocs := by
    rw [hRelocs]; exact List.mem_map.mpr ⟨r, hMem, rfl⟩
  have hKind' : (remapReloc b.idMap r).kind = .call26 ∨
      (remapReloc b.idMap r).kind = .jump26 := hKind
  have hVen' : pl.veneerAt b.qsort.id (remapReloc b.idMap r).offset = some v := by
    rw [← hId]; exact hVen
  have hTargetEq : (remapAtomPlacement b.idMap pl).resolveTarget r.target r.addend =
      pl.resolveTarget (remapReloc b.idMap r).target (remapReloc b.idMap r).addend := by
    rcases r with ⟨off, kind, tgt, add⟩
    cases tgt with
    | atom cid secOff =>
      simp [remapReloc, remapTargetRef, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
        remapAtomPlacement]
    | sym name weak =>
      simp [remapReloc, remapTargetRef, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
        remapAtomPlacement]
  rw [hTargetEq]
  refine Entails.trans (sepForall_elim _ (remapReloc b.idMap r)) ?_
  refine Entails.trans (sepForall_elim _ v) ?_
  exact Entails.trans (pure_sepConj_intro_right ⟨hMem', hKind', hVen'⟩ Entails.rfl)
    (sepImp_elim Entails.rfl)

/-- Discharge `AtomVeneersLoaded b.qsort pl` from `QsortBundlePlacement b pl`. -/
public theorem QsortBundlePlacement.atomVeneersLoaded {b : QsortAtomBundle} {pl : LinkPlacement}
    (hpl : QsortBundlePlacement b pl) (hMatch : b.matches = true := by decide) :
    emp ⊢ AtomVeneersLoaded b.qsort pl := by
  unfold QsortAtomBundle.matches at hMatch
  simp only [Bool.and_eq_true] at hMatch
  have hQ := hMatch.1.1.1
  unfold matchesCodeAtomTemplate at hQ
  simp only [Bool.and_eq_true, beq_iff_eq] at hQ
  obtain ⟨⟨⟨⟨_, _⟩, hRelocs⟩, _⟩, _⟩ := hQ
  refine atomVeneersLoaded_of_relocs fun r hmem hkind => ?_
  rw [hRelocs] at hmem
  rcases List.mem_map.mp hmem with ⟨rc, hrc, rfl⟩
  have hRel : qsortCanonAtom.relocs = [
      { offset := 0x24, kind := .adrpHi21, target := .atom qsortWrapCanonId 0, addend := 0 },
      { offset := 0x28, kind := .addLo12, target := .atom qsortWrapCanonId 0, addend := 0 },
      { offset := 0x598, kind := .call26, target := .atom breakPatternsCanonId 0, addend := 0 },
      { offset := 0xc94, kind := .call26, target := .atom partialInsertionSortCanonId 0, addend := 0 }
    ] := rfl
  rw [hRel] at hrc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrc
  rcases hrc with rfl | rfl | rfl | rfl
  · rcases hkind with hc | hj
    · cases hc
    · cases hj
  · rcases hkind with hc | hj
    · cases hc
    · cases hj
  · exact hpl.ven_break
  · exact hpl.ven_pis

/-! ### 3. Public End-to-End `qsort` Soundness Theorems -/

private def termHasNoTailCall : Term → Bool
  | .tailCall .. | .tailCallInd .. => false
  | _ => true

private theorem qsortBody_noTailCall :
    qsortBodyFn.blocks.all (fun blk => termHasNoTailCall blk.term) = true := by
  decide +kernel

private theorem wpBlockTerm_tailPost_irrel
    {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost₁ tailPost₂ : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (hNoTail : fn.blocks.all (fun blk => termHasNoTailCall blk.term) = true)
    (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockTerm A lm envCtx cfg fn ab post tailPost₁ onExit blkId args)
      (wpBlockTerm A lm envCtx cfg fn ab post tailPost₂ onExit blkId args) := by
  refine wpBlockTerm_ind A lm envCtx cfg fn ab post tailPost₁ onExit
    (wpBlockTerm A lm envCtx cfg fn ab post tailPost₂ onExit) (fun b vs => ?_) blkId args
  have hEq :
      wpBlockStep A lm envCtx cfg fn ab post tailPost₁ onExit
        (wpBlockTerm A lm envCtx cfg fn ab post tailPost₂ onExit) b vs =
      wpBlockStep A lm envCtx cfg fn ab post tailPost₂ onExit
        (wpBlockTerm A lm envCtx cfg fn ab post tailPost₂ onExit) b vs := by
    simp only [wpBlockStep]
    cases hBlk : fn.blocks[b]? with
    | none => rfl
    | some blk =>
      have hMem : blk ∈ fn.blocks := List.mem_of_getElem? hBlk
      have hT : termHasNoTailCall blk.term = true := List.all_eq_true.mp hNoTail blk hMem
      have hTermEq :
          (fun env' => wpTerm A lm envCtx b
            (wpBlockTerm A lm envCtx cfg fn ab post tailPost₂ onExit) post tailPost₁ blk.term env') =
          (fun env' => wpTerm A lm envCtx b
            (wpBlockTerm A lm envCtx cfg fn ab post tailPost₂ onExit) post tailPost₂ blk.term env') := by
        funext env'
        cases hTerm : blk.term with
        | br _ _ => rfl
        | condBr _ _ _ _ _ => rfl
        | switch _ _ _ => rfl
        | ret _ => rfl
        | unreachable => rfl
        | tailCall _ _ _ => simp [hTerm, termHasNoTailCall] at hT
        | tailCallInd _ _ _ => simp [hTerm, termHasNoTailCall] at hT
      simp only [hTermEq]
  rw [hEq]
  exact wpBlockTerm_unfold A lm envCtx cfg fn ab post tailPost₂ onExit b vs

/-- Canonical placement-generic soundness theorem for musl / Zig 0.17.1
    `qsort(base, nmemb, size, compar)` (`qsortCanonAtom` + its 3 internal helpers). -/
public theorem qsort_canon_ok {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {esPtr : BitVec 64} {rows : List α}
    (hcode : ctx ⊢ qsortCanonCtx pl)
    (hVen : ctx ⊢ AtomVeneersLoaded qsortCanonAtom pl)
    (cmpCtx : QsortCmpCtx E onExit ctx esPtr rows) :
    AbiCallOk onExit (pl.atomAddr qsortCanonId) ctx
      (qsortSpec E esPtr cmpCtx.cmpAddr cmpCtx.cmpRes cmpCtx.cmpStack rows) .sysv := by
  have hCodeQsort : ctx ⊢ CodeAtomLoaded qsortCanonAtom pl :=
    Entails.trans hcode (sepConj_elim_left _ _)
  have hCodeWrap : ctx ⊢ CodeAtomLoaded qsortWrapCanonAtom pl :=
    Entails.trans hcode (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
  have hCodeBp : ctx ⊢ CodeAtomLoaded breakPatternsCanonAtom pl :=
    Entails.trans hcode (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)))
  have hCodePis : ctx ⊢ CodeAtomLoaded partialInsertionSortCanonAtom pl :=
    Entails.trans hcode (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)))
  let wrapAddr := pl.atomAddr qsortWrapCanonId
  let bpAddr := pl.atomAddr breakPatternsCanonId
  let pisAddr := pl.atomAddr partialInsertionSortCanonId
  let stackOf : SymId → Nat := fun s =>
    if s == breakPatternsSymId then 16 else 128 + max 16 cmpCtx.cmpStack
  let baseExt : Arm64EnvCtx :=
    qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpCtx.cmpAddr 0#64 cmpCtx.cmpRes rows
  let envCtx : Arm64EnvCtx := machEnvCtx onExit ctx baseExt stackOf .sysv
  let postMem : MachineRegs → SepProp := fun _ =>
    ∃ₛ sorted : List α,
      ⌜sorted.Perm rows ∧ sorted.Pairwise (fun a b => E.le a b)⌝ ∗
      ptsTo esPtr .full (E.rowsBytes sorted) ∗ cmpCtx.cmpRes
  refine qsort_abiCallOk_of_body_wp
    (pl := pl) (ctx := ctx)
    (hints := qsortBody_hints) (fn1 := qsortBody_l1) (fn2 := qsortBody_l2)
    (onExit := onExit) (envCtx := envCtx)
    (spec := qsortSpec E esPtr cmpCtx.cmpAddr cmpCtx.cmpRes cmpCtx.cmpStack rows)
    (postMem := postMem)
    (maxCalleeStack := 128 + max 16 cmpCtx.cmpStack)
    (calleeStack := fun d => stackOf d.sym)
    (indCalleeExtStack := fun _ => cmpCtx.cmpStack)
    (hStack := by dsimp only [qsortSpec]; omega)
    (hStackLe := fun d _ => by dsimp only [stackOf]; split <;> omega)
    (hIndExtStackLe := fun _ _ => by omega)
    (hCode := hCodeQsort)
    (hVen := hVen)
    (hCert1 := qsortBody_cert1)
    (hNoTp := qsortBody_no_tpidr)
    (hCert2 := qsortBody_cert2)
    (hLayout := qsortBody_layout_ok)
    (hDataRefs := fun desc hMem => by
      have h := List.all_eq_true.mp qsortBody_hints_dataRefs_ok desc hMem
      simp only [decide_eq_true_eq] at h
      obtain ⟨hSym, hSAdd, hTgt, hAdd⟩ := h
      rw [hSym, hSAdd, hTgt, hAdd]
      simp [envCtx, machEnvCtx, baseExt, qsortBodyEnvCtx, qsortWrapSymId,
        LinkPlacement.resolveTarget, wrapAddr])
    (hCalls := fun desc calleeCc sig specC hMem hCc hSig hCall => by
      have h := List.all_eq_true.mp qsortBody_hints_callees_ok desc hMem
      simp only [decide_eq_true_eq] at h
      rcases h with ⟨hSym, hCcId, hTgt, hAdd, hFl⟩ | ⟨hSym, hCcId, hTgt, hAdd, hFl⟩
      · rw [hFl] at hSig
        refine ⟨by rw [hTgt]; rfl, ?_⟩
        have hFn := machEnvCtx_fnSpecAt (onExit := onExit) (ctx := ctx) (ext := baseExt)
          (stackOf := stackOf) (flavor := .sysv) hCc hSig hCall
        have hAddr : pl.resolveTarget desc.target desc.addend = baseExt.symAddr desc.sym := by
          rw [hTgt, hAdd, hSym]
          simp [baseExt, qsortBodyEnvCtx, LinkPlacement.resolveTarget, bpAddr,
            breakPatternsSymId]
        rw [hAddr]; exact hFn
      · rw [hFl] at hSig
        refine ⟨by rw [hTgt]; rfl, ?_⟩
        have hFn := machEnvCtx_fnSpecAt (onExit := onExit) (ctx := ctx) (ext := baseExt)
          (stackOf := stackOf) (flavor := .sysv) hCc hSig hCall
        have hAddr : pl.resolveTarget desc.target desc.addend = baseExt.symAddr desc.sym := by
          rw [hTgt, hAdd, hSym]
          simp [baseExt, qsortBodyEnvCtx, LinkPlacement.resolveTarget, pisAddr,
            partialInsertionSortSymId, breakPatternsSymId]
        rw [hAddr]; exact hFn)
    (hCallsIndExt := fun desc calleeCc sig fnPtr specC hMem hCc hSig hCall => by
      have h := List.all_eq_true.mp qsortBody_hints_indCalleesExt_ok desc hMem
      simp only [decide_eq_true_eq] at h
      obtain ⟨hCcId, hFl⟩ := h
      rw [hFl] at hSig
      dsimp only [envCtx, machEnvCtx, baseExt, qsortBodyEnvCtx] at hCall
      obtain ⟨rfl, _, cur, i, j, hPerm, rfl⟩ := hCall
      rw [hCcId] at hCc
      have hCcEq : calleeCc = qsortCmpCc := by
        have hL : qsortBodyCcTable.lookup 1 = some qsortCmpCc := rfl
        rw [hL] at hCc; exact Option.some.inj hCc.symm
      subst hCcEq
      exact fnSpecAt_qsortCmpV4Spec E hSig (cmpCtx.cmp_ok .full cur i j hPerm))
    (hPost := fun _ _ _ => Entails.rfl)
    (hBodyWp := fun rb sp1 _ _ => by
      dsimp only [qsortSpec]
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hRowsLen, hbnd⟩ => ?_
      rw [hx0, hx1, hx2, hx3]
      have hExt : Arm64ExtSound onExit ctx
          (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpCtx.cmpAddr sp1 cmpCtx.cmpRes rows)
          stackOf .sysv :=
        arm64ExtSound_qsortBodyEnvCtx E
          (cmpStack := cmpCtx.cmpStack)
          (hStkBp := rfl)
          (hStkPis := rfl)
          (hBp := fun cur a b _ =>
            breakPatterns_canon_ok E hCodeBp esPtr (sp1 + 0xe0#64) wrapAddr cmpCtx.cmpAddr .full cur a b)
          (hPis := fun cur a b hPerm =>
            partialInsertionSort_canon_ok E hCodePis esPtr (sp1 + 0xe0#64) wrapAddr cmpCtx.cmpAddr
              .full cmpCtx.cmpRes cur a b cmpCtx.cmpStack fun cur' i j hP' =>
              qsortWrap_canon_ok E hCodeWrap esPtr cmpCtx.cmpAddr .full cmpCtx.cmpRes cur' i j
                cmpCtx.cmpStack (cmpCtx.cmp_ok .full cur' i j (hP'.trans hPerm)))
      have hWp := qsort_body_wp E (onExit := onExit) (wrapAddr := wrapAddr) (bpAddr := bpAddr)
        (pisAddr := pisAddr) (cmpAddr := cmpCtx.cmpAddr) (sp1 := sp1) (cmpRes := cmpCtx.cmpRes)
        (cfg := { tlsBase := 0#64 }) hRowsLen hbnd
      have hBridge := wpBlockTerm_arm64_of_progArch_empty (tp := 0#64)
        (fn := qsortBodyFn) (ab := fun _ => sp1)
        (post := fun _ => |==> (ptsToUninit (sp1 + 0x60#64) 0x9a0 ∗ postMem rb))
        (tailPost := fun _ => |==> (ptsToUninit (sp1 + 0x60#64) 0x9a0 ∗ postMem rb))
        hExt 1
        [.int .w64 esPtr, .int .w64 (BitVec.ofNat 64 rows.length),
         .int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 cmpCtx.cmpAddr]
      have hTail := wpBlockTerm_tailPost_irrel arm64V4Arch .erased
        (machEnvCtx onExit ctx
          (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpCtx.cmpAddr sp1 cmpCtx.cmpRes rows)
          stackOf .sysv)
        { tlsBase := 0#64 } qsortBodyFn (fun _ => sp1)
        (fun _ => |==> (ptsToUninit (sp1 + 0x60#64) 0x9a0 ∗ postMem rb))
        (fun _ => |==> (ptsToUninit (sp1 + 0x60#64) 0x9a0 ∗ postMem rb))
        (fun _ => ⌜False⌝) (fun o _ => onExit o) qsortBody_noTailCall 1
        [.int .w64 esPtr, .int .w64 (BitVec.ofNat 64 rows.length),
         .int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 cmpCtx.cmpAddr]
      have hFnEq : qsortBodyFn = patchExitRet qsortBody_l2 := rfl
      have hEnvEq : machEnvCtx onExit ctx
          (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpCtx.cmpAddr sp1 cmpCtx.cmpRes rows)
          stackOf .sysv = envCtx := rfl
      dsimp only [QsortWpBlk, qsortBodyMidCtx, MidBlockCtx.wpBlk] at hWp
      have hPostEq :
          (fun (_ : List Val) => |==> (ptsToUninit (sp1 + 0x60#64) 0x9a0 ∗
            (∃ₛ sorted : List α,
              ⌜sorted.Perm rows ∧ sorted.Pairwise (fun a b => E.le a b)⌝ ∗
              ptsTo esPtr .full (E.rowsBytes sorted) ∗ cmpCtx.cmpRes))) =
          (fun (_ : List Val) => |==> (ptsToUninit (sp1 + 0x60#64) 0x9a0 ∗ postMem rb)) := rfl
      rw [hPostEq] at hWp
      have hPermPre :
          (ptsTo esPtr .full (E.rowsBytes rows) ∗ cmpCtx.cmpRes) ∗
            ptsToUninit (sp1 + 0x60#64) 0x9a0 ⊢
          ptsTo esPtr .full (E.rowsBytes rows) ∗ cmpCtx.cmpRes ∗
            ptsToUninit (sp1 + 0x60#64) 0x9a0 := by sep_perm
      have hComb := Entails.trans (Entails.trans (Entails.trans hPermPre hWp) hBridge) hTail
      rw [hFnEq, hEnvEq] at hComb
      exact hComb)

/-- Placement-generic soundness theorem for any matched caller `QsortAtomBundle` at
    `pl.atomAddr b.qsort.id`. -/
public theorem qsort_bundle_ok {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {esPtr : BitVec 64} {rows : List α}
    (b : QsortAtomBundle)
    (hcode : ctx ⊢ QsortBundleCtx b pl)
    (hVen : ctx ⊢ AtomVeneersLoaded b.qsort pl)
    (cmpCtx : QsortCmpCtx E onExit ctx esPtr rows)
    (hMatch : b.matches = true := by decide) :
    AbiCallOk onExit (pl.atomAddr b.qsort.id) ctx
      (qsortSpec E esPtr cmpCtx.cmpAddr cmpCtx.cmpRes cmpCtx.cmpStack rows) .sysv := by
  have hCanonCode : ctx ⊢ qsortCanonCtx (remapAtomPlacement b.idMap pl) :=
    Entails.trans hcode (qsortCanonCtx_of_bundle hMatch)
  have hCanonVen : ctx ⊢ AtomVeneersLoaded qsortCanonAtom (remapAtomPlacement b.idMap pl) :=
    Entails.trans hVen (atomVeneersLoaded_qsortCanon_of_bundle hMatch)
  have hAddr : (remapAtomPlacement b.idMap pl).atomAddr qsortCanonId = pl.atomAddr b.qsort.id := by
    simp [remapAtomPlacement, QsortAtomBundle.idMap]
  rw [← hAddr]
  exact qsort_canon_ok E hCanonCode hCanonVen cmpCtx

/-- Placement-generic soundness theorem for any matched caller `QsortAtomBundle` at
    `pl.symAddr sym`. -/
public theorem qsort_bundle_sym_ok {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {esPtr : BitVec 64} {rows : List α}
    (b : QsortAtomBundle) (sym : String)
    (hSym : pl.symAddr sym = pl.atomAddr b.qsort.id)
    (hcode : ctx ⊢ QsortBundleCtx b pl)
    (hVen : ctx ⊢ AtomVeneersLoaded b.qsort pl)
    (cmpCtx : QsortCmpCtx E onExit ctx esPtr rows)
    (hMatch : b.matches = true := by decide) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (qsortSpec E esPtr cmpCtx.cmpAddr cmpCtx.cmpRes cmpCtx.cmpStack rows) .sysv := by
  rw [hSym]
  exact qsort_bundle_ok E b hcode hVen cmpCtx hMatch

/-- Placement-generic soundness theorem for `QsortIds`-parametric `qsortCtxOf ids pl` at
    `pl.atomAddr ids.qsort`. -/
public theorem qsort_atom_ok {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {esPtr : BitVec 64} {rows : List α}
    (ids : QsortIds)
    (hcode : ctx ⊢ qsortCtxOf ids pl)
    (hVen : ctx ⊢ AtomVeneersLoaded (qsortAtomOf ids) pl)
    (cmpCtx : QsortCmpCtx E onExit ctx esPtr rows)
    (hMatch : (QsortAtomBundle.ofIds ids).matches = true := by decide) :
    AbiCallOk onExit (pl.atomAddr ids.qsort) ctx
      (qsortSpec E esPtr cmpCtx.cmpAddr cmpCtx.cmpRes cmpCtx.cmpStack rows) .sysv :=
  qsort_bundle_ok E (QsortAtomBundle.ofIds ids) hcode hVen cmpCtx hMatch

/-- Placement-generic soundness theorem for `QsortIds`-parametric `qsortCtxOf ids pl` at
    `pl.symAddr sym`. -/
public theorem qsort_sym_ok {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {esPtr : BitVec 64} {rows : List α}
    (ids : QsortIds) (sym : String)
    (hSym : pl.symAddr sym = pl.atomAddr ids.qsort)
    (hcode : ctx ⊢ qsortCtxOf ids pl)
    (hVen : ctx ⊢ AtomVeneersLoaded (qsortAtomOf ids) pl)
    (cmpCtx : QsortCmpCtx E onExit ctx esPtr rows)
    (hMatch : (QsortAtomBundle.ofIds ids).matches = true := by decide) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (qsortSpec E esPtr cmpCtx.cmpAddr cmpCtx.cmpRes cmpCtx.cmpStack rows) .sysv := by
  rw [hSym]
  exact qsort_atom_ok E ids hcode hVen cmpCtx hMatch

/-- Convenience alias taking 4 individual `CodeAtom`s directly (`qsort`, `qsort_wrap`,
    `breakPatterns`, `partialInsertionSort`). -/
public theorem qsort_codeAtom_ok {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {esPtr : BitVec 64} {rows : List α}
    (qsortA wrapA bpA pisA : CodeAtom)
    (hcode : ctx ⊢ CodeAtomLoaded qsortA pl ∗ CodeAtomLoaded wrapA pl ∗
      CodeAtomLoaded bpA pl ∗ CodeAtomLoaded pisA pl)
    (hVen : ctx ⊢ AtomVeneersLoaded qsortA pl)
    (cmpCtx : QsortCmpCtx E onExit ctx esPtr rows)
    (hMatch : (QsortAtomBundle.mk qsortA wrapA bpA pisA).matches = true := by decide) :
    AbiCallOk onExit (pl.atomAddr qsortA.id) ctx
      (qsortSpec E esPtr cmpCtx.cmpAddr cmpCtx.cmpRes cmpCtx.cmpStack rows) .sysv :=
  qsort_bundle_ok E ⟨qsortA, wrapA, bpA, pisA⟩ hcode hVen cmpCtx hMatch

end VerifiedLibraries.Musl
