/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.V4.Arm64AtomBridge
public import ProofLib.Core.V4.L2.Raise
public import VerifiedLibraries.Musl.Proofs.Qsort.BodyAtom
public import VerifiedLibraries.Musl.Proofs.Qsort.CcTable
public import VerifiedLibraries.Musl.Proofs.Qsort.BodyBridgeCore

import ProofLib.Arm64.V4.Arm64L0Machine
import ProofLib.Arm64.V4.Arm64RulesCtrl
import ProofLib.Arm64.V5.Arm64Bridge
import ProofLib.Arm64.Core.ObjUnit
import ProofLib.Core.V4.WP.Refinement
import ProofLib.Arm64.Effects.Hoare
import ProofLib.Arm64.Logic.ABI
import ProofLib.Arm64.Logic.Core
import ProofLib.Arm64.Logic.World
import ProofLib.Core.Pure.Bytes
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.SymExec.Stepper
import VerifiedLibraries.Musl.Generated.QsortBodyV4

/-!
# Placement-Generic V5 Bridge for musl `qsort` (`BodyBridge`)

Connects the 9-instruction dynamic-realignment prologue (`+0x00..+0x24`), the 1,066-instruction
certified body (`+0x24..+0x10cc`), and the 8-instruction epilogue (`+0x10cc..+0x10ec`) of
`qsortCanonAtom` into a single placement-generic `AbiCallOk` soundness theorem
`qsort_abiCallOk_of_body_wp`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.Effects
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.Arm64.V4

/-! ## 1. Structural & Certificate Helpers -/

private theorem v4_sepConj (P Q : SepProp) : arm64V4Arch.logic.sepConj P Q = (P ∗ Q) := rfl
private theorem v4_pure (φ : Prop) : arm64V4Arch.logic.pure φ = ⌜φ⌝ := rfl
private theorem v4_emp : arm64V4Arch.logic.emp = emp := rfl
private theorem v4_ptsTo (a : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    arm64V4Arch.logic.ptsTo a dq bs = ptsTo a dq bs := rfl
private theorem v4_pers (P : SepProp) : arm64V4Arch.logic.pers P = □ P := rfl
private theorem v4_sepImp (P Q : SepProp) : arm64V4Arch.logic.sepImp P Q = (P -∗ Q) := rfl
private theorem v4_sepForallT {α : Type} (Φ : α → SepProp) :
    arm64V4Arch.logic.sepForallT Φ = (∀ₛ x, Φ x) := rfl
private theorem v4_tlsBase (cfg : Arm64CallCfg) : arm64V4Arch.tlsBase cfg = cfg.tlsBase := rfl
private theorem l0_readLoc (s : _root_.Arm64.State) (l : Arm64Loc) :
    (arm64L0MachineOpt false).readLoc s l = Arm64Loc.readLoc s l := rfl
private theorem l0_readSp (s : _root_.Arm64.State) :
    (arm64L0MachineOpt false).readSp s = s.sp := rfl
private theorem l0_readTls (s : _root_.Arm64.State) :
    (arm64L0MachineOpt false).readTls s = s.tpidrEl0 := rfl
private theorem l0_stateOwn (s : _root_.Arm64.State) :
    (arm64L0MachineOpt false).stateOwn s = arm64StateOwnOpt false s := rfl
private theorem l0_leakRes_erased (tr : List (AsmCore.Effect arm64V4Arch.DivW)) :
    (arm64L0MachineOpt false).leakRes .erased tr = emp := rfl
private theorem bodyBase_add_off (base : BitVec 64) (off : Nat) :
    (base + 0x20#64) + BitVec.ofNat 64 off = base + BitVec.ofNat 64 (off + 0x20) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem arm64LocEq_eq {l1 l2 : Arm64Loc} (h : arm64LocEq l1 l2 = true) : l1 = l2 :=
  arm64LocIdx_inj (eq_of_beq h)

private theorem savedLocState_beq_eq {s1 s2 : SavedLocState} (h : SavedLocState.beq s1 s2 = true) :
    s1 = s2 := by
  cases s1 <;> cases s2 <;> simp [SavedLocState.beq] at h ⊢
  rcases h with ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  cases ‹MemW› <;> cases ‹MemW› <;> simp [memWEq] at h2 ⊢

private theorem arm64LocMapEq_eq : ∀ {m1 m2 : LocMap Arm64Loc},
    arm64LocMapEq m1 m2 = true → m1 = m2
  | [], [], _ => rfl
  | (l1, v1) :: xs, (l2, v2) :: ys, h => by
      simp only [arm64LocMapEq, Bool.and_eq_true, beq_iff_eq] at h
      rw [arm64LocEq_eq h.1.1, h.1.2, arm64LocMapEq_eq h.2]
  | [], _ :: _, h => by simp [arm64LocMapEq] at h
  | _ :: _, [], h => by simp [arm64LocMapEq] at h

private theorem arm64SavedMapEq_eq : ∀ {m1 m2 : PreservedMap Arm64Loc},
    arm64SavedMapEq m1 m2 = true → m1 = m2
  | [], [], _ => rfl
  | (l1, s1) :: xs, (l2, s2) :: ys, h => by
      simp only [arm64SavedMapEq, Bool.and_eq_true] at h
      rw [arm64LocEq_eq h.1.1, savedLocState_beq_eq h.1.2, arm64SavedMapEq_eq h.2]
  | [], _ :: _, h => by simp [arm64SavedMapEq] at h
  | _ :: _, [], h => by simp [arm64SavedMapEq] at h

private theorem body_checkArm64AtomBlocksAux_getElem?
    {atom : CodeAtom} {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {mcfg0 : MachCFG Instr} {initFreeSlots : List Int} :
    ∀ {hs : List Arm64AtomBlockHint} {bs : List V4Block} {i : Nat}
      {bh : Arm64AtomBlockHint} {blk : V4Block},
      checkArm64AtomBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hs bs = true →
      hs[i]? = some bh → bs[i]? = some blk →
      checkArm64AtomBlock atom ccTable cc hints mcfg0 initFreeSlots bh blk = true
  | [], [], _, _, _, _, h1, _ => by simp at h1
  | h :: hs, b :: bs, 0, bh, blk, hAux, h1, h2 => by
      simp only [checkArm64AtomBlocksAux, Bool.and_eq_true] at hAux
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
      subst h1; subst h2; exact hAux.1
  | _ :: hs, _ :: bs, i + 1, bh, blk, hAux, h1, h2 => by
      simp only [checkArm64AtomBlocksAux, Bool.and_eq_true] at hAux
      simp only [List.getElem?_cons_succ] at h1 h2
      exact body_checkArm64AtomBlocksAux_getElem? hAux.2 h1 h2
  | [], _ :: _, _, _, _, hAux, _, _ => by simp [checkArm64AtomBlocksAux] at hAux
  | _ :: _, [], _, _, _, hAux, _, _ => by simp [checkArm64AtomBlocksAux] at hAux

private theorem body_qsortBodyBlocksOkAux_getElem? :
    ∀ {k : Nat} {hs : List Arm64AtomBlockHint} {bs : List V4Block} {i : Nat}
      {bh : Arm64AtomBlockHint} {blk : V4Block},
      qsortBodyBlocksOkAux k hs bs = true →
      hs[i]? = some bh → bs[i]? = some blk →
      k + i ≠ 0 → k + i ≠ 260 →
      bh.dead = false ∧
      (4 ≤ bh.off ∧ bh.off ≠ 8 ∧ bh.off % 4 = 0 ∧ bh.off + 4 * bh.insnsLen ≤ 4268) ∧
      bh.spOff = -16 ∧
      bh.freeSlots = [] ∧
      bh.d64Spills = [] ∧
      bh.undefLocs = [] ∧
      qsortBodyTermOk blk.term = true
  | _, [], [], _, _, _, _, h1, _, _, _ => by simp at h1
  | k, h :: hs, b :: bs, 0, bh, blk, hAux, h1, h2, hNe0, hNe260 => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
      subst h1; subst h2
      simp only [qsortBodyBlocksOkAux, Bool.and_eq_true] at hAux
      have hFlag : (k == 0 || k == 260) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨by omega, by omega⟩
      have hOk := hAux.1
      rw [hFlag] at hOk
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, List.isEmpty_iff] at hOk
      rcases hOk with ⟨⟨⟨⟨⟨⟨hDead, hOff⟩, hSp⟩, hFs⟩, hD64⟩, hUndef⟩, hTerm⟩
      exact ⟨hDead, hOff, hSp, hFs, hD64, hUndef, hTerm⟩
  | k, _ :: hs, _ :: bs, i + 1, bh, blk, hAux, h1, h2, hNe0, hNe260 => by
      simp only [qsortBodyBlocksOkAux, Bool.and_eq_true] at hAux
      simp only [List.getElem?_cons_succ] at h1 h2
      exact body_qsortBodyBlocksOkAux_getElem? (k := k + 1) hAux.2 h1 h2 (by omega) (by omega)
  | _, [], _ :: _, _, _, _, hAux, _, _, _, _ => by simp [qsortBodyBlocksOkAux] at hAux
  | _, _ :: _, [], _, _, _, hAux, _, _, _, _ => by simp [qsortBodyBlocksOkAux] at hAux

private theorem qsortBodyTermOk_target_range {term : Term} {tgt : BlockId}
    (hOk : qsortBodyTermOk term = true) (hMem : tgt ∈ termTargets term) :
    1 ≤ tgt ∧ tgt ≤ 260 := by
  cases term with
  | br t _ =>
      simp only [termTargets, List.mem_singleton] at hMem; subst hMem
      simpa [qsortBodyTermOk] using hOk
  | condBr _ t _ e _ =>
      simp only [termTargets, List.mem_cons, List.not_mem_nil, or_false] at hMem
      simp only [qsortBodyTermOk, decide_eq_true_eq] at hOk
      rcases hMem with rfl | rfl
      · exact ⟨hOk.1, hOk.2.1⟩
      · exact ⟨hOk.2.2.1, hOk.2.2.2⟩
  | unreachable => simp [termTargets] at hMem
  | ret _ | switch _ _ _ | tailCall _ _ _ | tailCallInd _ _ _ =>
      simp [qsortBodyTermOk] at hOk

private theorem patchExitRet_blocks_getElem? (fn : V4Fn) (i : Nat) :
    (patchExitRet fn).blocks[i]? =
      (fn.blocks[i]?).map fun b => if i == 260 then { b with ops := [], term := .ret [] } else b := by
  simp [patchExitRet]

private theorem checkRaise_withEntry1 (fn1 fn2 : V4Fn)
    (hCert2 : L2.checkRaise .erased fn1 (L2.L2Hints.canonical .erased) fn2 = true) :
    L2.checkRaise .erased { fn1 with entry := 1 } (L2.L2Hints.canonical .erased)
      { fn2 with entry := 1 } = true := by
  unfold L2.checkRaise at hCert2
  have hRo1 : (L2Hints.canonical .erased).rodata = [] ∨ fnHasSyscall fn1 = false := Or.inl rfl
  have hRo1' : (L2Hints.canonical .erased).rodata = [] ∨ fnHasSyscall { fn1 with entry := 1 } = false := Or.inl rfl
  have hMeta := raiseFn_meta .erased fn1 (L2.L2Hints.canonical .erased)
  have hBlksEq := raiseFn_blocks_eq_map .erased fn1 (L2.L2Hints.canonical .erased) hRo1
  unfold beqV4Fn at hCert2
  rw [hMeta.1, hMeta.2.1, hMeta.2.2, hBlksEq] at hCert2
  simp only [Bool.and_eq_true] at hCert2
  apply checkRaise_of_block_eq .erased { fn1 with entry := 1 } (L2.L2Hints.canonical .erased)
    { fn2 with entry := 1 } hRo1'
  · simp only [Bool.and_eq_true]
    exact ⟨⟨hCert2.1.1.1, rfl⟩, hCert2.1.2⟩
  · exact hCert2.2

private theorem patchExitRet_refines_block1
    {ctx : SepProp} [SepPersistent ctx]
    {fn1 fn2 : V4Fn}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {args : List Val}
    (hCert2 : L2.checkRaise .erased fn1 (L2.L2Hints.canonical .erased) fn2 = true)
    (hB1 : fn1.blocks[260]? = some { params := [], ops := [], term := .unreachable })
    (hB2 : fn2.blocks[260]? = some { params := [], ops := [], term := .unreachable }) :
    (ctx ∗ wpBlockTerm arm64V4Arch .erased envCtx cfg (patchExitRet fn2) ab post tailPost onExit 1 args) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg (patchExitRet fn1) ab post tailPost onExit 1 args := by
  have hCert2' := checkRaise_withEntry1 fn1 fn2 hCert2
  have hRef := patchExitRet_refines_term (ctx := ctx) { fn1 with entry := 1 } { fn2 with entry := 1 }
    hCert2' hB1 hB2
  have hStep := hRef envCtx cfg ab post tailPost onExit args
  change (□ ctx ∗ wpBlockTerm arm64V4Arch .erased envCtx cfg (patchExitRet { fn2 with entry := 1 }) ab post tailPost onExit 1 args) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg (patchExitRet { fn1 with entry := 1 }) ab post tailPost onExit 1 args at hStep
  have hPers : ctx = □ ctx := (pers_eq_self ctx).symm
  rw [hPers]
  exact hStep

/-! ## 2. Preserved-Map & Body-Entry Helpers -/

private theorem allInReg_interp_refl (fs : FrameState Arm64Loc) (s : _root_.Arm64.State)
    (hSelf : ∀ l : Arm64Loc, fs.savedPreserved l = Arm64Loc.readLoc s l) :
    emp ⊢ PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset (-16))
      (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp qsortBodyCc) s := by
  have hAux : ∀ locs : List Arm64Loc,
      emp ⊢ PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset (-16))
        (locs.filterMap fun l => if @decide (l = .sp) (arm64LocDecEq _ _) then none else some (l, .inReg)) s := by
    intro locs
    induction locs with
    | nil => exact Entails.rfl
    | cons l ls ih =>
        by_cases hSp : l = .sp
        · subst hSp
          simp only [List.filterMap_cons]
          exact ih
        · have hF : @decide (l = .sp) (arm64LocDecEq _ _) = false :=
            @decide_eq_false _ (arm64LocDecEq _ _) hSp
          simp only [List.filterMap_cons, hF, Bool.false_eq_true, ↓reduceIte,
            PreservedMap.interp, PreservedMap.entryRes, l0_readLoc, v4_sepConj, v4_pure]
          exact pure_sepConj_intro_left (hSelf l).symm ih
  exact hAux qsortBodyCc.preservedLocs

private theorem allInReg_interp_extract_x29_v815
    {rbBody : MachineRegs} {sp1 fakeRet : BitVec 64}
    {fs : FrameState Arm64Loc} {s : _root_.Arm64.State}
    (hCompat : BodyFsCompat rbBody sp1 fakeRet fs) :
    PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset (-16))
      (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp qsortBodyCc) s ⊢
    ⌜(MachineRegs.ofState s).x29 = rbBody.x29 ∧
      (∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 →
        ((MachineRegs.ofState s).readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 =
          (rbBody.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64)⌝ := by
  have hAllEq :
      PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset (-16))
        (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp qsortBodyCc) s ⊢
      ⌜∀ l : Arm64Loc, (l, .inReg) ∈ (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp qsortBodyCc) →
        Arm64Loc.readLoc s l = fs.savedPreserved l⌝ := by
    have hAux : ∀ pm : PreservedMap Arm64Loc,
        PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset (-16)) pm s ⊢
        ⌜∀ l : Arm64Loc, (l, .inReg) ∈ pm → Arm64Loc.readLoc s l = fs.savedPreserved l⌝ := by
      intro pm
      induction pm with
      | nil => exact pure_intro (fun _ h => nomatch h)
      | cons p rest ih =>
          rcases p with ⟨l0, sl⟩
          cases sl with
          | spilled _ _ =>
              simp only [PreservedMap.interp, v4_sepConj]
              refine Entails.trans (sepConj_elim_right _ _) (Entails.trans ih ?_)
              exact Entails.trans (Entails.of_eq (sepConj_emp _).symm)
                (pure_sepConj_elim_left fun hRest =>
                  pure_intro fun l hm => by cases hm with | tail _ hm' => exact hRest l hm')
          | inReg =>
              simp only [PreservedMap.interp, PreservedMap.entryRes, l0_readLoc, v4_sepConj, v4_pure]
              refine pure_sepConj_elim_left fun h0 => ?_
              refine Entails.trans ih (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
                (pure_sepConj_elim_left fun hRest => pure_intro fun l hm => by
                  cases hm with
                  | head => exact h0
                  | tail _ hm' => exact hRest l hm'))
    exact hAux _
  refine Entails.trans hAllEq (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (pure_sepConj_elim_left fun hAll => pure_intro ⟨?_, ?_⟩))
  · have hx29Mem : (Arm64Loc.x29, SavedLocState.inReg) ∈
        (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp qsortBodyCc) := by
      unfold PreservedMap.allInReg PreservedMap.allInRegList
      exact List.mem_map.mpr ⟨.x29, List.mem_filter.mpr ⟨by simp [qsortBodyCc], rfl⟩, rfl⟩
    have h1 := hAll .x29 hx29Mem
    rw [hCompat.2.2.2.2.2.1] at h1
    have h2 := congrArg Val.as64 h1
    simpa [Arm64Loc.readLoc, Arm64Loc.x29, MachineRegs.ofState] using h2
  · intro n h8 h15
    rcases n with ⟨v, hv⟩
    have hvMem : (Arm64Loc.v ⟨v, hv⟩, SavedLocState.inReg) ∈
        (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp qsortBodyCc) := by
      unfold PreservedMap.allInReg PreservedMap.allInRegList
      refine List.mem_map.mpr ⟨.v ⟨v, hv⟩, List.mem_filter.mpr ⟨?_, by simp⟩, rfl⟩
      dsimp only at h8 h15
      have hCases : v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 ∨ v = 14 ∨ v = 15 := by omega
      rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [qsortBodyCc]
    have h1 := hAll (.v ⟨v, hv⟩) hvMem
    have h2 := congrArg Val.as128 h1
    have h3 : (MachineRegs.ofState s).readVReg128 (BitVec.ofNat 5 v) =
        (fs.savedPreserved (.v ⟨v, hv⟩)).as128 := by
      simpa [Arm64Loc.readLoc, MachineRegs.readVReg128_ofState, CpuState.readVReg128, Val.as128] using h2
    rw [h3]
    exact hCompat.2.2.2.2.2.2 ⟨v, hv⟩ h8 h15

private theorem envMatches_ofParams_qsortBody (s : _root_.Arm64.State) (rb : MachineRegs)
    (h0 : (MachineRegs.ofState s).x0 = rb.x0) (h1 : (MachineRegs.ofState s).x1 = rb.x1)
    (h2 : (MachineRegs.ofState s).x2 = rb.x2) (h3 : (MachineRegs.ofState s).x3 = rb.x3) :
    @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (@LocMap.ofParams Arm64Loc arm64LocDecEq qsortBodyCc.argLocs)
      [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3].reverse s := by
  intro l v hlu
  have hMap : @LocMap.ofParams Arm64Loc arm64LocDecEq qsortBodyCc.argLocs =
      [(.x 3, 0), (.x 2, 1), (.x 1, 2), (.x 0, 3)] := by decide
  rw [hMap] at hlu
  simp only [LocMap.lookup] at hlu
  by_cases hl3 : l = .x 3
  · subst hl3
    simp only [↓reduceIte, Option.some.injEq] at hlu
    subst v
    change Val.int .w64 (s.regs.read 3#5) = Val.int .w64 rb.x3
    exact congrArg (Val.int .w64) (by simpa [MachineRegs.ofState] using h3)
  · simp only [Ne.symm hl3, ↓reduceIte] at hlu
    by_cases hl2 : l = .x 2
    · subst hl2
      simp only [↓reduceIte, Option.some.injEq] at hlu
      subst v
      change Val.int .w64 (s.regs.read 2#5) = Val.int .w64 rb.x2
      exact congrArg (Val.int .w64) (by simpa [MachineRegs.ofState] using h2)
    · simp only [Ne.symm hl2, ↓reduceIte] at hlu
      by_cases hl1 : l = .x 1
      · subst hl1
        simp only [↓reduceIte, Option.some.injEq] at hlu
        subst v
        change Val.int .w64 (s.regs.read 1#5) = Val.int .w64 rb.x1
        exact congrArg (Val.int .w64) (by simpa [MachineRegs.ofState] using h1)
      · simp only [Ne.symm hl1, ↓reduceIte] at hlu
        by_cases hl0 : l = .x 0
        · subst hl0
          simp only [↓reduceIte, Option.some.injEq] at hlu
          subst v
          change Val.int .w64 (s.regs.read 0#5) = Val.int .w64 rb.x0
          exact congrArg (Val.int .w64) (by simpa [MachineRegs.ofState] using h0)
        · simp only [Ne.symm hl0, ↓reduceIte] at hlu
          cases hlu

/-! ## 3. Body Soundness (`qsortBody_reaches_of_wp`) -/

private theorem qsortBody_reaches_of_wp
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {hints : Arm64AtomHints} {fn1 fn2 : V4Fn}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {rbBody : MachineRegs} {sp1 fakeRet : BitVec 64}
    {remCap maxCalleeStack : Nat}
    {calleeStack : Arm64AtomCalleeDesc → Nat}
    {indCalleeExtStack : Arm64IndCalleeDesc → Nat}
    {postMem : SepProp} {cont : BitVec 64 → SepProp}
    (hSp1Al : sp1.toNat % 16 = 0)
    (hRbBodySp : rbBody.sp = sp1)
    (hRemCap : maxCalleeStack ≤ remCap)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hIndExtStackLe : ∀ d ∈ hints.indCalleesExt, indCalleeExtStack d ≤ maxCalleeStack)
    (hCode : ctx ⊢ CodeAtomLoaded qsortCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded qsortCanonAtom pl)
    (hCert1 : checkArm64Atom qsortBodySynthAtom qsortBodyCcTable hints fn1 = true)
    (hNoTp : checkAtomNoTpidr qsortBodySynthAtom hints = true)
    (hCert2 : L2.checkRaise .erased fn1 (L2.L2Hints.canonical .erased) fn2 = true)
    (hLayout : qsortBodyLayoutOk hints fn1 fn2 = true)
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (specC : V4CallSpec SepProp),
      desc ∈ hints.callees →
      qsortBodyCcTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId specC →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig specC)))
    (hCallsIndExt : ∀ (desc : Arm64IndCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (specC : V4CallSpec SepProp),
      desc ∈ hints.indCalleesExt →
      qsortBodyCcTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeExtStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId specC →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig specC))
    (hExit : ∀ (rbEnd : MachineRegs),
      rbEnd.x29 = rbBody.x29 →
      (∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 →
        (rbEnd.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 =
          (rbBody.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64) →
      (ctx ∗ effErased ∗ regsOwn rbEnd ∗ StackBelow sp1 remCap ∗
        ptsToUninit sp1 8 ∗ ptsToUninit (sp1 + 0x60#64) 0x9a0 ∗ postMem) ⊢
      WpAtEff (fun out _ => onExit out) (pl.atomAddr qsortCanonId + 0x10cc#64) cont) :
    (ctx ∗ effErased ∗ arm64ModeCtx .erased ∗
      regsOwn rbBody ∗ StackBelow sp1 remCap ∗
      ptsTo sp1 .full (Val.encodeLE .w64 (.int .w64 fakeRet)) ∗
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } (patchExitRet fn2) (fun _ => sp1)
        (fun _ => |==> (ptsToUninit (sp1 + 0x60#64) 0x9a0 ∗ postMem))
        (fun _ => ⌜False⌝)
        (fun out _ => onExit out)
        1 [.int .w64 rbBody.x0, .int .w64 rbBody.x1, .int .w64 rbBody.x2, .int .w64 rbBody.x3]) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr qsortCanonId + 0x24#64) cont := by
  have hLayout' := hLayout
  unfold qsortBodyLayoutOk at hLayout'
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, List.all_eq_true,
    bne_iff_ne] at hLayout'
  rcases hLayout' with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hFn1Cc, _⟩, hFrame16⟩, hChunks⟩, hSpillsNil⟩, _⟩, _⟩, _⟩,
      hSymsNil⟩, hIndCallsNil⟩, hIndCalleesNil⟩, _⟩, _⟩, _⟩, hJtExtNil⟩,
      hNoPresD⟩, hNoSelfData⟩, hHintsLen⟩, hFn1Len⟩, _⟩, hBh1Match⟩, hBh260Match⟩, hBlksOk⟩
  have hNoPresD' : ∀ c ∈ hints.callees, c.preserveDRegs = [] ∧ c.target ≠ .atom qsortBodySynthId 0 := by
    intro c hc
    have := hNoPresD c hc
    simpa [Bool.and_eq_true, List.isEmpty_iff, bne_iff_ne] using this
  have hNoSelfData' : ∀ d ∈ hints.dataRefs, d.target ≠ .atom qsortBodySynthId 0 := fun d hd =>
    hNoSelfData d hd
  cases hBh1 : hints.blocks[1]? with
  | none => rw [hBh1] at hBh1Match; cases hBh1Match
  | some bh1 =>
    rw [hBh1] at hBh1Match; dsimp only at hBh1Match
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq,
      List.isEmpty_iff] at hBh1Match
    rcases hBh1Match with ⟨⟨⟨⟨⟨⟨⟨hBh1Off, _⟩, hBh1SpOff⟩, hBh1Locs⟩, hBh1Saved⟩, hBh1Ret⟩, hBh1Fs⟩, _⟩
    have hBh1LocsEq := arm64LocMapEq_eq hBh1Locs
    have hBh1SavedEq := arm64SavedMapEq_eq hBh1Saved
    have hBh1RetEq := savedLocState_beq_eq hBh1Ret
    cases hBh260 : hints.blocks[260]? with
    | none => rw [hBh260] at hBh260Match; cases hBh260Match
    | some bh260 =>
      cases hB1_260 : fn1.blocks[260]? with
      | none => rw [hBh260, hB1_260] at hBh260Match; cases hBh260Match
      | some b1_260 =>
        cases hB2_260 : fn2.blocks[260]? with
        | none => rw [hBh260, hB1_260, hB2_260] at hBh260Match; cases hBh260Match
        | some b2_260 =>
          rw [hBh260, hB1_260, hB2_260] at hBh260Match; dsimp only at hBh260Match
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isEmpty_iff] at hBh260Match
          rcases hBh260Match with
            ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hBh260Off, _⟩, hBh260SpOff⟩, hBh260Saved⟩, hBh260Ret⟩, hBh260Fs⟩, hBh260D64⟩,
              hB1P⟩, hB1O⟩, hB1T⟩, hB2P⟩, hB2O⟩, hB2T⟩
          have hBh260SavedEq := arm64SavedMapEq_eq hBh260Saved
          have hBh260RetEq := savedLocState_beq_eq hBh260Ret
          have hB1_260_eq : fn1.blocks[260]? = some { params := [], ops := [], term := .unreachable } := by
            rw [hB1_260]; congr 1; cases b1_260; simp_all
          have hB2_260_eq : fn2.blocks[260]? = some { params := [], ops := [], term := .unreachable } := by
            rw [hB2_260]; congr 1; cases b2_260; simp_all
          have hCert1' := hCert1
          unfold checkArm64Atom at hCert1'
          have hCc0 : qsortBodyCcTable.lookup fn1.cc = some qsortBodyCc := by
            rw [hFn1Cc]; rfl
          rw [hCc0] at hCert1'; dsimp only at hCert1'
          simp only [Bool.and_eq_true] at hCert1'
          rcases hCert1' with ⟨hHdr, hBlksCert⟩
          have hNoGoFp : hints.goFpRedZone = false := by
            have hHdr' := hHdr
            unfold checkArm64AtomHeaderFor at hHdr'
            cases hG : hints.goFpRedZone <;> simp [hG] at hHdr' ⊢
          have hNoD64All : hints.blocks.all (fun b => b.d64Spills.isEmpty) = true := by
            rw [List.all_eq_true]
            intro b hbMem
            rcases List.getElem_of_mem hbMem with ⟨i, hiLt, rfl⟩
            have hi261 : i < 261 := by omega
            by_cases hi0 : i = 0
            · subst hi0
              unfold checkArm64AtomHeaderFor at hHdr
              simp only [Bool.and_eq_true] at hHdr
              have hEnt := hHdr.2
              cases hEh : hints.blocks[fn1.entry]? with
              | none => rw [hEh] at hEnt; cases hEnt
              | some eh =>
                cases hEb : fn1.blocks[fn1.entry]? with
                | none => rw [hEh, hEb] at hEnt; cases hEnt
                | some eb =>
                  rw [hEh, hEb] at hEnt; dsimp only at hEnt
                  simp only [Bool.and_eq_true, beq_iff_eq] at hEnt
                  have hEhOff : eh.off = 0 := hEnt.1.1.1.1.1.1.1.2
                  have hEhD64 : eh.d64Spills.isEmpty = true := hEnt.2
                  have hEnt0 : fn1.entry = 0 := by
                    have hLt : fn1.entry < hints.blocks.length := (List.getElem?_eq_some_iff.mp hEh).1
                    by_cases hE0 : fn1.entry = 0
                    · exact hE0
                    · by_cases hE260 : fn1.entry = 260
                      · rw [hE260, hBh260] at hEh; injection hEh with hEq; subst hEq; omega
                      · have hOk := body_qsortBodyBlocksOkAux_getElem? (k := 0) hBlksOk hEh hEb
                          (by rw [Nat.zero_add]; exact hE0) (by rw [Nat.zero_add]; exact hE260)
                        omega
                  rw [hEnt0] at hEh
                  have hEq0 : hints.blocks[0] = eh := by
                    have : hints.blocks[0]? = some hints.blocks[0] := List.getElem?_eq_getElem hiLt
                    rw [this] at hEh; exact Option.some.inj hEh
                  rw [hEq0]; exact hEhD64
            · by_cases hi260 : i = 260
              · subst hi260
                have hEq260 : hints.blocks[260] = bh260 := by
                  have : hints.blocks[260]? = some hints.blocks[260] := List.getElem?_eq_getElem hiLt
                  rw [this] at hBh260; exact Option.some.inj hBh260
                rw [hEq260, hBh260D64]; rfl
              · have hB1i : fn1.blocks[i]? = some (fn1.blocks[i]'(by omega)) :=
                  List.getElem?_eq_getElem (by omega)
                have hH1i : hints.blocks[i]? = some hints.blocks[i] := List.getElem?_eq_getElem hiLt
                have hOk := body_qsortBodyBlocksOkAux_getElem? (k := 0) hBlksOk hH1i hB1i
                  (by omega) (by omega)
                rw [hOk.2.2.2.2.1]; rfl
          let bodyBase := pl.atomAddr qsortCanonId + 0x20#64
          let post1 : List Val → SepProp := fun _ => |==> (ptsToUninit (sp1 + 0x60#64) 0x9a0 ∗ postMem)
          let Φ : BlockId → List Val → SepProp := fun b vs =>
            ⌜1 ≤ b ∧ b ≤ 260⌝ -∗
            ∀ₛ (bh : Arm64AtomBlockHint), ⌜hints.blocks[b]? = some bh⌝ -∗
            ∀ₛ (fs : FrameState Arm64Loc), ∀ₛ (tr : List (AsmCore.Effect RegWidth)),
            ∀ₛ (s : _root_.Arm64.State),
              ⌜BodyFsCompat rbBody sp1 fakeRet fs⌝ -∗
              l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) -∗
              L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
                (fs.withSpOffset bh.spOff) bh.entryLocs bh.saved bh.retState vs.reverse tr s -∗
              StackBelow sp1 remCap -∗
              freeSlotsRes (sp1 + 0x10#64) bh.freeSlots -∗
              WpAtEff (fun out _ => onExit out) (bodyBase + BitVec.ofNat 64 bh.off) cont
          have hInd : ∀ b vs,
              wpBlockStep arm64V4Arch .erased envCtx { tlsBase := 0#64 } (patchExitRet fn1)
                (fun _ => sp1) post1 (fun _ => ⌜False⌝) (fun out _ => onExit out) Φ b vs ⊢ Φ b vs := by
            intro b vs
            dsimp only [Φ]
            apply sepImp_intro; rw [sepConj_comm]; refine pure_sepConj_elim_left fun ⟨hGe1, hLe260⟩ => ?_
            apply sepForall_intro; intro bh
            apply sepImp_intro; rw [sepConj_comm]; refine pure_sepConj_elim_left fun hBh => ?_
            apply sepForall_intro; intro fs
            apply sepForall_intro; intro tr
            apply sepForall_intro; intro s
            apply sepImp_intro; rw [sepConj_comm]; refine pure_sepConj_elim_left fun hCompat => ?_
            apply sepImp_intro; apply sepImp_intro; apply sepImp_intro; apply sepImp_intro
            by_cases hb260 : b = 260
            · -- Exit block `b = 260`
              subst hb260
              rw [hBh260] at hBh; injection hBh with hBhEq; subst hBhEq
              have hPat260 : (patchExitRet fn1).blocks[260]? = some { params := [], ops := [], term := .ret [] } := by
                rw [patchExitRet_blocks_getElem?, hB1_260_eq]; rfl
              simp only [wpBlockStep, hPat260, arm64V4Arch_emitLeak_erased, v4_sepConj, emp_sepConj,
                wpOps, wpTerm, post1]
              have hPcExit : bodyBase + BitVec.ofNat 64 bh260.off = pl.atomAddr qsortCanonId + 0x10cc#64 := by
                rw [hBh260Off]
                exact bodyBase_add_off (pl.atomAddr qsortCanonId) 4268
              rw [hPcExit]
              have hRetSlot : retAddrRes (arm64L0MachineOpt false) qsortBodyCc
                  (fs.withSpOffset bh260.spOff) bh260.retState s =
                  ptsTo sp1 .full (Val.encodeLE .w64 (.int .w64 fakeRet)) := by
                rw [hBh260RetEq]
                simp only [retAddrRes, qsortBodyCc, Bool.false_eq_true, ↓reduceIte,
                  FrameState.withSpOffset, hCompat.1, hCompat.2.2.2.1, v4_ptsTo]
                have hAddr : (sp1 + 0x10#64) + intToBv64 (-16 : Int) = sp1 := by
                  dsimp only [intToBv64]; bv_omega
                rw [hAddr]
              have hFakeLen : (Val.encodeLE .w64 (.int .w64 fakeRet)).length = 8 := by
                rw [Val.encodeLE_length]
              have hUninitFake : ptsTo sp1 .full (Val.encodeLE .w64 (.int .w64 fakeRet)) ⊢
                  |==> ptsToUninit sp1 8 := by
                rw [← hFakeLen]; exact ptsTo_uninit_of_full _ _
              have hPres : PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset bh260.spOff)
                  bh260.saved s ⊢
                  ⌜(MachineRegs.ofState s).x29 = rbBody.x29 ∧
                    (∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 →
                      ((MachineRegs.ofState s).readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 =
                        (rbBody.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64)⌝ := by
                rw [hBh260SpOff, hBh260SavedEq]
                exact allInReg_interp_extract_x29_v815 hCompat
              have hL1Out : L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
                  (fs.withSpOffset bh260.spOff) bh260.entryLocs bh260.saved bh260.retState vs.reverse tr s ⊢
                  (⌜(MachineRegs.ofState s).x29 = rbBody.x29 ∧
                    (∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 →
                      ((MachineRegs.ofState s).readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 =
                        (rbBody.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64)⌝ ∗
                   regsOwn (MachineRegs.ofState s) ∗ |==> ptsToUninit sp1 8) := by
                simp only [L1StepRel, l0_stateOwn, v4_sepConj, v4_pure,
                  arm64StateOwnOpt, arm64TpidrOwnOpt, Bool.false_eq_true, ↓reduceIte, sepConj_emp]
                rw [hRetSlot]
                refine Entails.trans (Q := PreservedMap.interp (arm64L0MachineOpt false)
                    (fs.withSpOffset bh260.spOff) bh260.saved s ∗
                    regsOwn (MachineRegs.ofState s) ∗
                    ptsTo sp1 .full (Val.encodeLE .w64 (.int .w64 fakeRet)))
                  (Entails.trans (sepConj_elim_right _ _) (by sep_perm))
                  (sepConj_mono hPres (sepConj_mono_right _ hUninitFake))
              have hCtxEffOfL1 : l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ⊢ (ctx ∗ effErased) := by
                rw [l1Ctx_erased, v4_pers]
                exact Entails.trans (pers_elim _) (by sep_perm)
              refine Entails.trans
                (Q := (|==> (ptsToUninit (sp1 + 0x60#64) 0x9a0 ∗ postMem)) ∗
                  (ctx ∗ effErased) ∗
                  (⌜(MachineRegs.ofState s).x29 = rbBody.x29 ∧
                    (∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 →
                      ((MachineRegs.ofState s).readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 =
                        (rbBody.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64)⌝ ∗
                   regsOwn (MachineRegs.ofState s) ∗ |==> ptsToUninit sp1 8) ∗
                  StackBelow sp1 remCap)
                (by
                  refine Entails.trans
                    (Q := ((|==> (ptsToUninit (sp1 + 0x60#64) 0x9a0 ∗ postMem)) ∗
                      l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
                        (fs.withSpOffset bh260.spOff) bh260.entryLocs bh260.saved bh260.retState vs.reverse tr s ∗
                      StackBelow sp1 remCap) ∗ freeSlotsRes (sp1 + 0x10#64) bh260.freeSlots)
                    (by sep_perm)
                    (Entails.trans (sepConj_elim_left _ _)
                      (sepConj_mono_right _ (sepConj_mono hCtxEffOfL1 (sepConj_mono_left _ hL1Out))))) ?_
              refine Entails.trans (bupd_frame_r _ _) ?_
              refine Entails.trans (bupd_mono ?_) (L0Machine.wpAtEff_bupd (arm64L0MachineOpt false))
              refine Entails.trans (Q := (|==> ptsToUninit sp1 8) ∗
                  (⌜(MachineRegs.ofState s).x29 = rbBody.x29 ∧
                    (∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 →
                      ((MachineRegs.ofState s).readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 =
                        (rbBody.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64)⌝ ∗
                   ctx ∗ effErased ∗ regsOwn (MachineRegs.ofState s) ∗ StackBelow sp1 remCap ∗
                   ptsToUninit (sp1 + 0x60#64) 0x9a0 ∗ postMem))
                (by sep_perm) ?_
              refine Entails.trans (bupd_frame_r _ _) ?_
              refine Entails.trans (bupd_mono ?_) (L0Machine.wpAtEff_bupd (arm64L0MachineOpt false))
              refine Entails.trans (Q := ⌜(MachineRegs.ofState s).x29 = rbBody.x29 ∧
                  (∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 →
                    ((MachineRegs.ofState s).readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 =
                      (rbBody.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64)⌝ ∗
                (ctx ∗ effErased ∗ regsOwn (MachineRegs.ofState s) ∗ StackBelow sp1 remCap ∗
                 ptsToUninit sp1 8 ∗ ptsToUninit (sp1 + 0x60#64) 0x9a0 ∗ postMem))
                (by sep_perm)
                (pure_sepConj_elim_left fun ⟨hX29, hV815⟩ => hExit (MachineRegs.ofState s) hX29 hV815)
            · -- Live body block `1 ≤ b < 260`
              have hbLt : b < fn1.blocks.length := Nat.lt_of_le_of_lt hLe260 (by rw [hFn1Len]; decide)
              cases hBlk : fn1.blocks[b]? with
              | none => rw [List.getElem?_eq_getElem hbLt] at hBlk; cases hBlk
              | some blk =>
                have hPatB : (patchExitRet fn1).blocks[b]? = some blk := by
                  rw [patchExitRet_blocks_getElem?, hBlk]
                  have hbNe : (b == 260) = false := beq_false_of_ne hb260
                  simp [hbNe]
                have hOk := body_qsortBodyBlocksOkAux_getElem? (k := 0) hBlksOk hBh hBlk
                  (by rw [Nat.zero_add]; exact Nat.ne_of_gt hGe1)
                  (by rw [Nat.zero_add]; exact hb260)
                rcases hOk with ⟨hDeadF, ⟨hOffGe4, hOffNe8, hOffMod4, hOffEnd⟩, hSpOff16,
                  hFsNil, hD64Nil, hUndefNil, hTermOk⟩
                have hBlkCert := body_checkArm64AtomBlocksAux_getElem? hBlksCert hBh hBlk
                unfold checkArm64AtomBlock at hBlkCert
                rw [hDeadF, hUndefNil, hFsNil, hD64Nil, hSpillsNil] at hBlkCert
                have hStopF : bh.stop = false := by
                  cases hS : bh.stop
                  · rfl
                  · rw [hS] at hBlkCert; simp at hBlkCert
                rw [hStopF] at hBlkCert
                simp only [Bool.false_eq_true, ↓reduceIte, checkArm64AtomUndefLocs] at hBlkCert
                have hBlkSlow := ((checkArm64AtomBlockInsns_eq_true_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp hBlkCert).2
                have hNoTpBlk : checkAtomNoTpidrBlockInsnsSlow qsortBodySynthAtom bh.insnsLen bh.off = true := by
                  unfold checkAtomNoTpidr at hNoTp
                  have hMemBh : bh ∈ hints.blocks := List.mem_of_getElem? hBh
                  have h1 := List.all_eq_true.mp hNoTp bh hMemBh
                  rw [hDeadF] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
                  exact ((checkAtomNoTpidrBlockInsns_eq_true_iff _ _ _).mp h1).2
                simp only [wpBlockStep, hPatB, arm64V4Arch_emitLeak_erased, v4_sepConj, emp_sepConj]
                have hBodyRun := qsortBody_blockInsns_sound (pl := pl) (ctx := ctx)
                  (hints := hints) (fn1 := fn1) (onExit := onExit) (envCtx := envCtx)
                  (rbBody := rbBody) (sp1 := sp1) (fakeRet := fakeRet)
                  (remCap := remCap) (maxCalleeStack := maxCalleeStack)
                  (calleeStack := calleeStack) (indCalleeExtStack := indCalleeExtStack)
                  (blkId := b) (term := blk.term) (post := post1) (tailPost := fun _ => ⌜False⌝)
                  (jump := Φ) (cont := cont)
                  hSp1Al hRemCap hStackLe hIndExtStackLe hCode hVen hNoGoFp hFrame16 hChunks
                  hSymsNil hIndCallsNil hIndCalleesNil hJtExtNil hNoPresD' hNoSelfData'
                  hNoD64All hTermOk hDataRefs hCalls hCallsIndExt
                  (fun tgt bhT tgtArgs fs' tr' s' hMem hBhT hCompat' => by
                    have hRange := qsortBodyTermOk_target_range hTermOk hMem
                    have hElim : Φ tgt tgtArgs ⊢
                        (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) -∗
                         L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
                           (fs'.withSpOffset bhT.spOff) bhT.entryLocs bhT.saved bhT.retState tgtArgs.reverse tr' s' -∗
                         StackBelow sp1 remCap -∗
                         freeSlotsRes (sp1 + 0x10#64) bhT.freeSlots -∗
                         WpAtEff (fun out _ => onExit out) (bodyBase + BitVec.ofNat 64 bhT.off) cont) := by
                      dsimp only [Φ]
                      refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
                      refine Entails.trans (sepConj_mono_right _ (pure_sepConj_intro_left hRange Entails.rfl)) ?_
                      refine Entails.trans (sepConj_mono_right _ (Entails.of_eq (sepConj_emp _))) ?_
                      refine Entails.trans (sepImp_elim Entails.rfl) ?_
                      refine Entails.trans (sepForall_elim _ bhT) ?_
                      refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
                      refine Entails.trans (sepConj_mono_right _ (pure_sepConj_intro_left hBhT Entails.rfl)) ?_
                      refine Entails.trans (sepConj_mono_right _ (Entails.of_eq (sepConj_emp _))) ?_
                      refine Entails.trans (sepImp_elim Entails.rfl) ?_
                      refine Entails.trans (sepForall_elim _ fs') ?_
                      refine Entails.trans (sepForall_elim _ tr') ?_
                      refine Entails.trans (sepForall_elim _ s') ?_
                      refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
                      refine Entails.trans (sepConj_mono_right _ (pure_sepConj_intro_left hCompat' Entails.rfl)) ?_
                      refine Entails.trans (sepConj_mono_right _ (Entails.of_eq (sepConj_emp _))) ?_
                      exact sepImp_elim Entails.rfl
                    have hApp := sepImp_elim (sepImp_elim (sepImp_elim (sepImp_elim hElim)))
                    exact Entails.trans (by sep_perm) hApp)
                  bh.insnsLen bh.off
                  { locMap := bh.entryLocs, spOffset := bh.spOff, savedMap := bh.saved,
                    retState := bh.retState, spills := [] }
                  [] blk.ops fs vs.reverse tr s
                  hCompat hOffGe4 hOffNe8 hOffMod4 hOffEnd hNoTpBlk hBlkSlow
                rw [hFsNil]
                dsimp only at hBodyRun
                rw [hCompat.2.2.1] at hBodyRun
                dsimp only [Φ] at hBodyRun
                exact Entails.trans (by sep_perm) hBodyRun
          -- Instantiate `wpBlockTerm_ind` at `b = 1` and compose with `patchExitRet_refines_block1`
          let entryArgs : List Val :=
            [.int .w64 rbBody.x0, .int .w64 rbBody.x1, .int .w64 rbBody.x2, .int .w64 rbBody.x3]
          have hWp1 := wpBlockTerm_ind arm64V4Arch .erased envCtx { tlsBase := 0#64 }
            (patchExitRet fn1) (fun _ => sp1) post1 (fun _ => ⌜False⌝) (fun out _ => onExit out)
            Φ hInd 1 entryArgs
          have hRef := patchExitRet_refines_block1 (ctx := ctx) (envCtx := envCtx) (cfg := { tlsBase := 0#64 })
            (ab := fun _ => sp1) (post := post1) (tailPost := fun _ => ⌜False⌝)
            (onExit := fun out _ => onExit out) (args := entryArgs)
            hCert2 hB1_260_eq hB2_260_eq
          -- Construct initial `s0` and `fs0` for Block 1
          let s0 : _root_.Arm64.State := arm64ApplyRegs rbBody { (default : _root_.Arm64.State) with tpidrEl0 := 0#64 }
          have hRb0Eq : MachineRegs.ofState s0 = rbBody := arm64ApplyRegs_ofState rbBody _
          have hTls0 : s0.tpidrEl0 = 0#64 := arm64ApplyRegs_tpidr rbBody _
          have hSp0 : s0.sp = sp1 := by
            have := congrArg MachineRegs.sp hRb0Eq
            simpa [MachineRegs.ofState, hRbBodySp] using this
          let fs0 : FrameState Arm64Loc :=
            { entrySp := sp1 + 0x10#64
              spOffset := 0
              ab := fun _ => sp1
              retAddr := fakeRet
              savedPreserved := fun l => Arm64Loc.readLoc s0 l }
          have hCompat0 : BodyFsCompat rbBody sp1 fakeRet fs0 := by
            refine ⟨rfl, rfl, rfl, rfl, fun l => Arm64Loc.readLoc_ty s0 l, ?_, ?_⟩
            · have := congrArg MachineRegs.x29 hRb0Eq
              simpa [fs0, Arm64Loc.readLoc, Arm64Loc.x29, MachineRegs.ofState] using this
            · intro n _ _
              rcases n with ⟨v, hv⟩
              have hBv : BitVec.ofNat 5 v = ⟨⟨v, hv⟩⟩ := by
                apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt hv]
              have hV1 : (fs0.savedPreserved (.v ⟨v, hv⟩)).as128 =
                  (MachineRegs.ofState s0).readVReg128 (BitVec.ofNat 5 v) := by
                rw [MachineRegs.readVReg128_ofState, hBv]
                simp [fs0, Arm64Loc.readLoc, CpuState.readVReg128, Val.as128, hBv]
              rw [hV1]
              exact congrArg (fun r => (r.readVReg128 (BitVec.ofNat 5 v)).truncate 64) hRb0Eq
          have hL1Ctx0 : (arm64ModeCtx .erased ∗ effErased ∗ ctx) ⊢
              l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) := by
            rw [l1Ctx_erased, v4_pers, pers_eq_self]
            exact sepConj_elim_right _ _
          have hStepRel0 :
              (regsOwn rbBody ∗ ptsTo sp1 .full (Val.encodeLE .w64 (.int .w64 fakeRet))) ⊢
              L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
                (fs0.withSpOffset bh1.spOff) bh1.entryLocs bh1.saved bh1.retState entryArgs.reverse [] s0 := by
            rw [hBh1SpOff, hBh1LocsEq, hBh1SavedEq, hBh1RetEq]
            simp only [L1StepRel, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
              l0_leakRes_erased, v4_sepConj, v4_pure,
              arm64StateOwnOpt, arm64TpidrOwnOpt, Bool.false_eq_true, ↓reduceIte,
              sepConj_emp, emp_sepConj]
            have hRet0 : retAddrRes (arm64L0MachineOpt false) qsortBodyCc (fs0.withSpOffset (-16))
                (.spilled (-16) .w64) s0 = ptsTo sp1 .full (Val.encodeLE .w64 (.int .w64 fakeRet)) := by
              simp only [retAddrRes, qsortBodyCc, Bool.false_eq_true, ↓reduceIte,
                FrameState.withSpOffset, fs0, v4_ptsTo]
              have hA : (sp1 + 0x10#64) + intToBv64 (-16 : Int) = sp1 := by
                dsimp only [intToBv64]; bv_omega
              rw [hA]
            rw [hRet0, hRb0Eq]
            have hX0 : (MachineRegs.ofState s0).x0 = rbBody.x0 := congrArg MachineRegs.x0 hRb0Eq
            have hX1 : (MachineRegs.ofState s0).x1 = rbBody.x1 := congrArg MachineRegs.x1 hRb0Eq
            have hX2 : (MachineRegs.ofState s0).x2 = rbBody.x2 := congrArg MachineRegs.x2 hRb0Eq
            have hX3 : (MachineRegs.ofState s0).x3 = rbBody.x3 := congrArg MachineRegs.x3 hRb0Eq
            have hMatch0 := envMatches_ofParams_qsortBody s0 rbBody hX0 hX1 hX2 hX3
            have hSpCur : s0.sp = (fs0.withSpOffset (-16)).currentSp := by
              rw [hSp0]; dsimp only [FrameState.withSpOffset, FrameState.currentSp, fs0, intToBv64]; bv_omega
            refine pure_sepConj_intro_left ⟨hMatch0, hSpCur, hTls0⟩ ?_
            refine Entails.trans (Q := emp ∗ (regsOwn rbBody ∗ ptsTo sp1 .full (Val.encodeLE .w64 (.int .w64 fakeRet))))
              (by sep_perm) ?_
            refine Entails.trans (sepConj_mono_left _ (allInReg_interp_refl fs0 s0 (fun _ => rfl))) ?_
            sep_perm
          have hPhi1 : Φ 1 entryArgs ⊢
              (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) -∗
               L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
                 (fs0.withSpOffset bh1.spOff) bh1.entryLocs bh1.saved bh1.retState entryArgs.reverse [] s0 -∗
               StackBelow sp1 remCap -∗
               freeSlotsRes (sp1 + 0x10#64) bh1.freeSlots -∗
               WpAtEff (fun out _ => onExit out) (pl.atomAddr qsortCanonId + 0x24#64) cont) := by
            have hPc1 : bodyBase + BitVec.ofNat 64 bh1.off = pl.atomAddr qsortCanonId + 0x24#64 := by
              rw [hBh1Off]
              exact bodyBase_add_off (pl.atomAddr qsortCanonId) 4
            rw [← hPc1]
            dsimp only [Φ]
            refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
            refine Entails.trans (sepConj_mono_right _ (pure_sepConj_intro_left (φ := 1 ≤ 1 ∧ 1 ≤ 260) ⟨by omega, by omega⟩ Entails.rfl)) ?_
            refine Entails.trans (sepConj_mono_right _ (Entails.of_eq (sepConj_emp _))) ?_
            refine Entails.trans (sepImp_elim Entails.rfl) ?_
            refine Entails.trans (sepForall_elim _ bh1) ?_
            refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
            refine Entails.trans (sepConj_mono_right _ (pure_sepConj_intro_left hBh1 Entails.rfl)) ?_
            refine Entails.trans (sepConj_mono_right _ (Entails.of_eq (sepConj_emp _))) ?_
            refine Entails.trans (sepImp_elim Entails.rfl) ?_
            refine Entails.trans (sepForall_elim _ fs0) ?_
            refine Entails.trans (sepForall_elim _ ([] : List (AsmCore.Effect RegWidth))) ?_
            refine Entails.trans (sepForall_elim _ s0) ?_
            refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
            refine Entails.trans (sepConj_mono_right _ (pure_sepConj_intro_left hCompat0 Entails.rfl)) ?_
            refine Entails.trans (sepConj_mono_right _ (Entails.of_eq (sepConj_emp _))) ?_
            exact sepImp_elim Entails.rfl
          have hApp1 := sepImp_elim (sepImp_elim (sepImp_elim (sepImp_elim
            (Entails.trans hRef (Entails.trans hWp1 hPhi1)))))
          have hCtxDup : ctx ⊢ (ctx ∗ ctx) := Entails.of_eq (pers_dup ctx)
          refine Entails.trans
            (Q := (((ctx ∗ wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } (patchExitRet fn2)
                  (fun _ => sp1) post1 (fun _ => ⌜False⌝) (fun out _ => onExit out) 1 entryArgs) ∗
                l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx)) ∗
                L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
                  (fs0.withSpOffset bh1.spOff) bh1.entryLocs bh1.saved bh1.retState entryArgs.reverse [] s0) ∗
                StackBelow sp1 remCap ∗ freeSlotsRes (sp1 + 0x10#64) bh1.freeSlots)
            (by
              rw [hBh1Fs]; dsimp only [freeSlotsRes]
              refine Entails.trans (sepConj_mono_left _ hCtxDup) ?_
              refine Entails.trans
                (Q := (((ctx ∗ wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } (patchExitRet fn2)
                      (fun _ => sp1) post1 (fun _ => ⌜False⌝) (fun out _ => onExit out) 1 entryArgs) ∗
                    (arm64ModeCtx .erased ∗ effErased ∗ ctx)) ∗
                    (regsOwn rbBody ∗ ptsTo sp1 .full (Val.encodeLE .w64 (.int .w64 fakeRet)))) ∗
                  StackBelow sp1 remCap ∗ emp)
                (by sep_perm) ?_
              exact sepConj_mono_left _ (sepConj_mono (sepConj_mono_right _ hL1Ctx0) hStepRel0)) ?_
          exact Entails.trans (by sep_perm) hApp1

/-! ## 4. Stack Geometry, 9-Insn Prologue, & 8-Insn Epilogue -/

private theorem qsortCanonAtom_id : qsortCanonAtom.id = qsortCanonId := rfl

private theorem decodeMemSizedPure_x64_pair_lo (v1 v2 : BitVec 64) :
    decodeMemSizedPure .X64 false (AsmCore.leBytes64 v1 ++ AsmCore.leBytes64 v2) 0 = v1 := by
  change AsmCore.word64OfBytesLE (AsmCore.leBytes64 v1 ++ AsmCore.leBytes64 v2) 0 = v1
  have h1 := AtomSep.Pure.word64OfBytesLE_leBytes64 v1
  have hEq : AsmCore.word64OfBytesLE (AsmCore.leBytes64 v1 ++ AsmCore.leBytes64 v2) 0 =
      AsmCore.word64OfBytesLE (AsmCore.leBytes64 v1) 0 := by
    simp [AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE, AsmCore.leBytes64]
  rw [hEq, h1]

private theorem decodeMemSizedPure_x64_pair_hi (v1 v2 : BitVec 64) :
    decodeMemSizedPure .X64 false (AsmCore.leBytes64 v1 ++ AsmCore.leBytes64 v2) 8 = v2 := by
  change AsmCore.word64OfBytesLE (AsmCore.leBytes64 v1 ++ AsmCore.leBytes64 v2) 8 = v2
  have h2 := AtomSep.Pure.word64OfBytesLE_leBytes64 v2
  have hEq : AsmCore.word64OfBytesLE (AsmCore.leBytes64 v1 ++ AsmCore.leBytes64 v2) 8 =
      AsmCore.word64OfBytesLE (AsmCore.leBytes64 v2) 0 := by
    simp [AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE, AsmCore.leBytes64]
  rw [hEq, h2]

private theorem sp_mod16_of_sub_0x60 {sp : BitVec 64} (hAl : sp.toNat % 16 = 0) (hGe : 0x60 ≤ sp.toNat) :
    (sp - 0x60#64).toNat % 16 = 0 := by
  have hLt : sp.toNat < 2 ^ 64 := sp.isLt
  have hSub : (sp - 0x60#64).toNat = sp.toNat - 0x60 := by
    rw [BitVec.toNat_sub]; change (2 ^ 64 - 0x60 + sp.toNat) % 2 ^ 64 = sp.toNat - 0x60; omega
  rw [hSub]; omega

private theorem align128_sub_eq {sp_fp : BitVec 64}
    (hAl : sp_fp.toNat % 16 = 0) (hGe : 0xa20 + (sp_fp.toNat - 0xa20) % 128 ≤ sp_fp.toNat) :
    let alignPad := (sp_fp.toNat - 0xa20) % 128
    let bodyFrame := 0xa20 + alignPad
    ((sp_fp - 0xa20#64) &&& 0xffffffffffffff80#64) = sp_fp - BitVec.ofNat 64 bodyFrame ∧
    ((sp_fp - 0xa20#64) &&& 0xffffffffffffff80#64).toNat % 128 = 0 ∧
    ((sp_fp - 0xa20#64) &&& 0xffffffffffffff80#64).toNat + 0xa20 ≤ 2 ^ 64 ∧
    alignPad ≤ 112 := by
  dsimp only
  have hLtFp : sp_fp.toNat < 2 ^ 64 := sp_fp.isLt
  have hPadLe : (sp_fp.toNat - 0xa20) % 128 ≤ 112 := by omega
  have hSub1 : (sp_fp - 0xa20#64).toNat = sp_fp.toNat - 0xa20 := by
    rw [BitVec.toNat_sub]; change (2 ^ 64 - 0xa20 + sp_fp.toNat) % 2 ^ 64 = sp_fp.toNat - 0xa20; omega
  have hMask : ∀ x : BitVec 64, (x &&& 0xffffffffffffff80#64).toNat = x.toNat - x.toNat % 128 := by
    intro x
    have h1 : (x &&& 0xffffffffffffff80#64) = (x >>> 7) <<< 7 := by
      have hM : ∀ j : Fin 64, (0xffffffffffffff80#64 : BitVec 64).getLsbD j.val = decide (7 ≤ j.val) := by
        decide
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hM ⟨i, hi⟩]
      by_cases h7 : 7 ≤ i
      · simp [h7, hi]
      · simp [h7]
    rw [h1]
    have hShl : ((x >>> 7) <<< 7).toNat = ((x.toNat / 128) * 128) % 2 ^ 64 := by
      simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    rw [hShl]
    have hLt : x.toNat < 2 ^ 64 := x.isLt
    have hDiv : (x.toNat / 128) * 128 = x.toNat - x.toNat % 128 := by omega
    rw [hDiv, Nat.mod_eq_of_lt (by omega)]
  have hLhsNat : ((sp_fp - 0xa20#64) &&& 0xffffffffffffff80#64).toNat =
      sp_fp.toNat - (0xa20 + (sp_fp.toNat - 0xa20) % 128) := by
    rw [hMask, hSub1]; omega
  have hRhsNat : (sp_fp - BitVec.ofNat 64 (0xa20 + (sp_fp.toNat - 0xa20) % 128)).toNat =
      sp_fp.toNat - (0xa20 + (sp_fp.toNat - 0xa20) % 128) := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have hMod : (0xa20 + (sp_fp.toNat - 0xa20) % 128) % 2 ^ 64 = 0xa20 + (sp_fp.toNat - 0xa20) % 128 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hMod]; omega
  have hEq : ((sp_fp - 0xa20#64) &&& 0xffffffffffffff80#64) =
      sp_fp - BitVec.ofNat 64 (0xa20 + (sp_fp.toNat - 0xa20) % 128) :=
    BitVec.eq_of_toNat_eq (hLhsNat.trans hRhsNat.symm)
  refine ⟨hEq, ?_, ?_, hPadLe⟩
  · rw [hLhsNat]; omega
  · rw [hLhsNat]; omega

private theorem spAligned_of_mod16 {rb : MachineRegs} (h : rb.sp.toNat % 16 = 0) :
    rb.spAligned = true := by
  unfold MachineRegs.spAligned
  rw [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have hM : (0xf#64 : BitVec 64).toNat = 15 := rfl
  rw [hM, Nat.and_two_pow_sub_one_eq_mod _ 4]
  simpa using h

private theorem checkMemSPAligned_stp_pre {rt1 rt2 : Reg} {imm : BitVec 64} {rb : MachineRegs}
    (h : rb.sp.toNat % 16 = 0) :
    checkMemSPAligned (.stp .W64 rt1 rt2 (.PreIndex .sp imm)) rb = true :=
  spAligned_of_mod16 h

private theorem checkMemSPAligned_stp_off {rt1 rt2 : Reg} {imm : BitVec 64} {rb : MachineRegs}
    (h : rb.sp.toNat % 16 = 0) :
    checkMemSPAligned (.stp .W64 rt1 rt2 (.Offset .sp imm)) rb = true :=
  spAligned_of_mod16 h

private theorem checkMemSPAligned_ldp_off {rt1 rt2 : Reg} {imm : BitVec 64} {rb : MachineRegs}
    (h : rb.sp.toNat % 16 = 0) :
    checkMemSPAligned (.ldp .W64 false rt1 rt2 (.Offset .sp imm)) rb = true :=
  spAligned_of_mod16 h

private theorem checkMemSPAligned_ldp_post {rt1 rt2 : Reg} {imm : BitVec 64} {rb : MachineRegs}
    (h : rb.sp.toNat % 16 = 0) :
    checkMemSPAligned (.ldp .W64 false rt1 rt2 (.PostIndex .sp imm)) rb = true :=
  spAligned_of_mod16 h

private theorem ptsToUninit_split_0x60 (base : BitVec 64) :
    ptsToUninit base 0x60 =
      (ptsToUninit base 16 ∗ ptsToUninit (base + 0x10#64) 16 ∗
       ptsToUninit (base + 0x20#64) 16 ∗ ptsToUninit (base + 0x30#64) 16 ∗
       ptsToUninit (base + 0x40#64) 16 ∗ ptsToUninit (base + 0x50#64) 16) := by
  have h1 := ptsToUninit_split base 16 80 (by omega)
  have h2 := ptsToUninit_split_at base 16 16 64 (by omega)
  have h3 := ptsToUninit_split_at base 32 16 48 (by omega)
  have h4 := ptsToUninit_split_at base 48 16 32 (by omega)
  have h5 := ptsToUninit_split_at base 64 16 16 (by omega)
  change ptsToUninit base (16 + 80) = _
  rw [h1]
  change ptsToUninit base 16 ∗ ptsToUninit (base + BitVec.ofNat 64 16) (16 + 64) = _
  rw [h2]
  change ptsToUninit base 16 ∗ (ptsToUninit (base + BitVec.ofNat 64 16) 16 ∗
    ptsToUninit (base + BitVec.ofNat 64 32) (16 + 48)) = _
  rw [h3]
  change ptsToUninit base 16 ∗ (ptsToUninit (base + BitVec.ofNat 64 16) 16 ∗
    (ptsToUninit (base + BitVec.ofNat 64 32) 16 ∗
      ptsToUninit (base + BitVec.ofNat 64 48) (16 + 32))) = _
  rw [h4]
  change ptsToUninit base 16 ∗ (ptsToUninit (base + BitVec.ofNat 64 16) 16 ∗
    (ptsToUninit (base + BitVec.ofNat 64 32) 16 ∗
      (ptsToUninit (base + BitVec.ofNat 64 48) 16 ∗
        ptsToUninit (base + BitVec.ofNat 64 64) (16 + 16)))) = _
  rw [h5]

private theorem qsortPrologue_reaches
    {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
    {onExit : ProcessOutcome → Prop} {post : BitVec 64 → SepProp}
    {rb : MachineRegs}
    (hCode : ctx ⊢ CodeAtomLoaded qsortCanonAtom pl)
    (hSpAl : rb.sp.toNat % 16 = 0)
    (hGe60 : 0x60 ≤ rb.sp.toNat)
    (hCont :
      let sp_fp := rb.sp - 0x60#64
      let sp1 := (sp_fp - 0xa20#64) &&& 0xffffffffffffff80#64
      let rbBody := (((rb.writeReg64 .sp sp_fp).writeReg64 (.gpr 29#5) sp_fp).writeReg64 (.gpr 9#5) (sp_fp - 0xa20#64)).writeReg64 .sp sp1
      Reaches onExit (pl.atomAddr qsortCanonId + 0x24#64)
        (ctx ∗ regsOwn rbBody ∗
          ptsTo sp_fp .full (AsmCore.leBytes64 rb.x29 ++ AsmCore.leBytes64 rb.x30) ∗
          ptsTo (sp_fp + 0x10#64) .full (AsmCore.leBytes64 rb.x28 ++ AsmCore.leBytes64 rb.x27) ∗
          ptsTo (sp_fp + 0x20#64) .full (AsmCore.leBytes64 rb.x26 ++ AsmCore.leBytes64 rb.x25) ∗
          ptsTo (sp_fp + 0x30#64) .full (AsmCore.leBytes64 rb.x24 ++ AsmCore.leBytes64 rb.x23) ∗
          ptsTo (sp_fp + 0x40#64) .full (AsmCore.leBytes64 rb.x22 ++ AsmCore.leBytes64 rb.x21) ∗
          ptsTo (sp_fp + 0x50#64) .full (AsmCore.leBytes64 rb.x20 ++ AsmCore.leBytes64 rb.x19) ∗ R)
        post) :
    Reaches onExit (pl.atomAddr qsortCanonId)
      (ctx ∗ regsOwn rb ∗ ptsToUninit (rb.sp - 0x60#64) 0x60 ∗ R) post := by
  let sp_fp := rb.sp - 0x60#64
  have hFpAl : sp_fp.toNat % 16 = 0 := sp_mod16_of_sub_0x60 hSpAl hGe60
  have hLen16 : ∀ a b : BitVec 64, (AsmCore.leBytes64 a ++ AsmCore.leBytes64 b).length = 16 := by
    intro a b; simp [AtomSep.Pure.leBytes64_length]
  have hPc0 : pl.atomAddr qsortCanonId = pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 0 := by
    rw [qsortCanonAtom_id]; bv_omega
  rw [hPc0, show rb.sp - 0x60#64 = sp_fp from rfl, ptsToUninit_split_0x60 sp_fp]
  let s0 := ptsTo sp_fp .full (AsmCore.leBytes64 rb.x29 ++ AsmCore.leBytes64 rb.x30)
  let s1 := ptsTo (sp_fp + 0x10#64) .full (AsmCore.leBytes64 rb.x28 ++ AsmCore.leBytes64 rb.x27)
  let s2 := ptsTo (sp_fp + 0x20#64) .full (AsmCore.leBytes64 rb.x26 ++ AsmCore.leBytes64 rb.x25)
  let s3 := ptsTo (sp_fp + 0x30#64) .full (AsmCore.leBytes64 rb.x24 ++ AsmCore.leBytes64 rb.x23)
  let s4 := ptsTo (sp_fp + 0x40#64) .full (AsmCore.leBytes64 rb.x22 ++ AsmCore.leBytes64 rb.x21)
  let s5 := ptsTo (sp_fp + 0x50#64) .full (AsmCore.leBytes64 rb.x20 ++ AsmCore.leBytes64 rb.x19)
  let u1 := ptsToUninit (sp_fp + 0x10#64) 16
  let u2 := ptsToUninit (sp_fp + 0x20#64) 16
  let u3 := ptsToUninit (sp_fp + 0x30#64) 16
  let u4 := ptsToUninit (sp_fp + 0x40#64) 16
  let u5 := ptsToUninit (sp_fp + 0x50#64) 16
  -- +0x00: stp x29, x30, [sp, #-0x60]!
  have hDec0 : Arm64.decode (word32OfBytesLE qsortCanonAtom.bytes 0) =
      some (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-96#64))) := by decide +kernel
  have hSub96 : rb.sp + (-96#64) = sp_fp := by dsimp only [sp_fp]; bv_omega
  let rb1 : MachineRegs := rb.writeReg64 .sp sp_fp
  have hRb1Sp : rb1.sp = sp_fp := by simp [rb1, writeReg64_sp]
  have hRb1FpAl : rb1.sp.toNat % 16 = 0 := by rw [hRb1Sp]; exact hFpAl
  refine Reaches.mono_pre ?_
    (step_atom_memWrite_uninit_noReloc (atom := qsortCanonAtom) (pl := pl) (off := 0)
      (newBs := AsmCore.leBytes64 rb.x29 ++ AsmCore.leBytes64 rb.x30)
      (addr := sp_fp) (rb := rb) (rb' := rb1)
      (R := u1 ∗ u2 ∗ u3 ∗ u4 ∗ u5 ∗ R)
      (nextPc := (pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 0) + 4#64)
      hCode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hDec0
      (checkMemSPAligned_stp_pre hSpAl)
      (by simp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure, encodeMemSizedPure,
            MachineRegs.readReg64, MachineRegs.readGpr, hSub96, rb1]; rfl) ?_)
  · rw [hLen16 rb.x29 rb.x30]; dsimp only [u1, u2, u3, u4, u5]; sep_perm
  -- +0x04: stp x28, x27, [sp, #0x10]
  have hDec1 : Arm64.decode (word32OfBytesLE qsortCanonAtom.bytes 4) =
      some (.stp .W64 (.gpr 28#5) (.gpr 27#5) (.Offset .sp 16#64)) := by decide +kernel
  rw [show (pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 0) + 4#64 =
      pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 4 by bv_omega]
  refine Reaches.mono_pre ?_
    (step_atom_memWrite_uninit_noReloc (atom := qsortCanonAtom) (pl := pl) (off := 4)
      (newBs := AsmCore.leBytes64 rb.x28 ++ AsmCore.leBytes64 rb.x27)
      (addr := sp_fp + 0x10#64) (rb := rb1) (rb' := rb1)
      (R := s0 ∗ u2 ∗ u3 ∗ u4 ∗ u5 ∗ R)
      (nextPc := (pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 4) + 4#64)
      hCode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hDec1
      (checkMemSPAligned_stp_off hRb1FpAl)
      (by simp [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure, encodeMemSizedPure,
            MachineRegs.readReg64, MachineRegs.readGpr, writeReg64_sp, rb1]) ?_)
  · rw [hLen16 rb.x28 rb.x27]; dsimp only [s0, u1]; sep_perm
  -- +0x08: stp x26, x25, [sp, #0x20]
  have hDec2 : Arm64.decode (word32OfBytesLE qsortCanonAtom.bytes 8) =
      some (.stp .W64 (.gpr 26#5) (.gpr 25#5) (.Offset .sp 32#64)) := by decide +kernel
  rw [show (pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 4) + 4#64 =
      pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 8 by bv_omega]
  refine Reaches.mono_pre ?_
    (step_atom_memWrite_uninit_noReloc (atom := qsortCanonAtom) (pl := pl) (off := 8)
      (newBs := AsmCore.leBytes64 rb.x26 ++ AsmCore.leBytes64 rb.x25)
      (addr := sp_fp + 0x20#64) (rb := rb1) (rb' := rb1)
      (R := s0 ∗ s1 ∗ u3 ∗ u4 ∗ u5 ∗ R)
      (nextPc := (pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 8) + 4#64)
      hCode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hDec2
      (checkMemSPAligned_stp_off hRb1FpAl)
      (by simp [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure, encodeMemSizedPure,
            MachineRegs.readReg64, MachineRegs.readGpr, writeReg64_sp, rb1]) ?_)
  · rw [hLen16 rb.x26 rb.x25]; dsimp only [s1, u2]; sep_perm
  -- +0x0c: stp x24, x23, [sp, #0x30]
  have hDec3 : Arm64.decode (word32OfBytesLE qsortCanonAtom.bytes 12) =
      some (.stp .W64 (.gpr 24#5) (.gpr 23#5) (.Offset .sp 48#64)) := by decide +kernel
  rw [show (pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 8) + 4#64 =
      pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 12 by bv_omega]
  refine Reaches.mono_pre ?_
    (step_atom_memWrite_uninit_noReloc (atom := qsortCanonAtom) (pl := pl) (off := 12)
      (newBs := AsmCore.leBytes64 rb.x24 ++ AsmCore.leBytes64 rb.x23)
      (addr := sp_fp + 0x30#64) (rb := rb1) (rb' := rb1)
      (R := s0 ∗ s1 ∗ s2 ∗ u4 ∗ u5 ∗ R)
      (nextPc := (pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 12) + 4#64)
      hCode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hDec3
      (checkMemSPAligned_stp_off hRb1FpAl)
      (by simp [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure, encodeMemSizedPure,
            MachineRegs.readReg64, MachineRegs.readGpr, writeReg64_sp, rb1]) ?_)
  · rw [hLen16 rb.x24 rb.x23]; dsimp only [s2, u3]; sep_perm
  -- +0x10: stp x22, x21, [sp, #0x40]
  have hDec4 : Arm64.decode (word32OfBytesLE qsortCanonAtom.bytes 16) =
      some (.stp .W64 (.gpr 22#5) (.gpr 21#5) (.Offset .sp 64#64)) := by decide +kernel
  rw [show (pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 12) + 4#64 =
      pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 16 by bv_omega]
  refine Reaches.mono_pre ?_
    (step_atom_memWrite_uninit_noReloc (atom := qsortCanonAtom) (pl := pl) (off := 16)
      (newBs := AsmCore.leBytes64 rb.x22 ++ AsmCore.leBytes64 rb.x21)
      (addr := sp_fp + 0x40#64) (rb := rb1) (rb' := rb1)
      (R := s0 ∗ s1 ∗ s2 ∗ s3 ∗ u5 ∗ R)
      (nextPc := (pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 16) + 4#64)
      hCode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hDec4
      (checkMemSPAligned_stp_off hRb1FpAl)
      (by simp [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure, encodeMemSizedPure,
            MachineRegs.readReg64, MachineRegs.readGpr, writeReg64_sp, rb1]) ?_)
  · rw [hLen16 rb.x22 rb.x21]; dsimp only [s3, u4]; sep_perm
  -- +0x14: stp x20, x19, [sp, #0x50]
  have hDec5 : Arm64.decode (word32OfBytesLE qsortCanonAtom.bytes 20) =
      some (.stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 80#64)) := by decide +kernel
  rw [show (pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 16) + 4#64 =
      pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 20 by bv_omega]
  refine Reaches.mono_pre ?_
    (step_atom_memWrite_uninit_noReloc (atom := qsortCanonAtom) (pl := pl) (off := 20)
      (newBs := AsmCore.leBytes64 rb.x20 ++ AsmCore.leBytes64 rb.x19)
      (addr := sp_fp + 0x50#64) (rb := rb1) (rb' := rb1)
      (R := s0 ∗ s1 ∗ s2 ∗ s3 ∗ s4 ∗ R)
      (nextPc := (pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 20) + 4#64)
      hCode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hDec5
      (checkMemSPAligned_stp_off hRb1FpAl)
      (by simp [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure, encodeMemSizedPure,
            MachineRegs.readReg64, MachineRegs.readGpr, writeReg64_sp, rb1]) ?_)
  · rw [hLen16 rb.x20 rb.x19]; dsimp only [s4, u5]; sep_perm
  -- +0x18: mov x29, sp (add x29, sp, #0)
  let savedAll := s0 ∗ s1 ∗ s2 ∗ s3 ∗ s4 ∗ s5 ∗ R
  have hDec6 : Arm64.decode (word32OfBytesLE qsortCanonAtom.bytes 24) =
      some (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) := by decide +kernel
  rw [show (pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 20) + 4#64 =
      pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 24 by bv_omega]
  let rb2 := rb1.writeReg64 (.gpr 29#5) sp_fp
  refine Reaches.mono_pre ?_
    (step_atom_pure_noReloc (atom := qsortCanonAtom) (pl := pl) (off := 24)
      (rb := rb1) (rb' := rb2) (R := savedAll)
      (nextPc := (pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 24) + 4#64)
      hCode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hDec6
      (by
        rw [evalPureInstr?_addSubImm]
        simp [evalAddSubImmPure, evalAddSubNoCarry, applyOptPState, MachineRegs.readReg,
          MachineRegs.readReg64, writeReg_W64, hRb1Sp, rb2]) ?_)
  · dsimp only [savedAll, s5]; sep_perm
  -- +0x1c: sub x9, sp, #0xa20
  have hDec7 : Arm64.decode (word32OfBytesLE qsortCanonAtom.bytes 28) =
      some (.addSubImm .W64 .SUB (.gpr 9#5) .sp 0xa20#12 false) := by decide +kernel
  rw [show (pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 24) + 4#64 =
      pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 28 by bv_omega]
  let rb3 := rb2.writeReg64 (.gpr 9#5) (sp_fp - 0xa20#64)
  have hRb2Sp : rb2.sp = sp_fp := by simp [rb2, writeReg64_gpr, MachineRegs.writeGpr, hRb1Sp]
  refine Reaches.mono_pre ?_
    (step_atom_pure_noReloc (atom := qsortCanonAtom) (pl := pl) (off := 28)
      (rb := rb2) (rb' := rb3) (R := savedAll)
      (nextPc := (pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 28) + 4#64)
      hCode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hDec7
      (by
        rw [evalPureInstr?_addSubImm]
        simp [evalAddSubImmPure, evalAddSubNoCarry, applyOptPState, MachineRegs.readReg,
          MachineRegs.readReg64, writeReg_W64, hRb2Sp, rb3]) ?_)
  · sep_perm
  -- +0x20: and sp, x9, #0xffffffffffffff80
  have hDec8 : Arm64.decode (word32OfBytesLE qsortCanonAtom.bytes 32) =
      some (.logicalImm .W64 .AND .sp (.gpr 9#5) 0xffffffffffffff80#64) := by decide +kernel
  rw [show (pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 28) + 4#64 =
      pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 32 by bv_omega]
  let sp1 := (sp_fp - 0xa20#64) &&& 0xffffffffffffff80#64
  let rbBody := rb3.writeReg64 .sp sp1
  refine Reaches.mono_pre ?_
    (step_atom_pure_noReloc (atom := qsortCanonAtom) (pl := pl) (off := 32)
      (rb := rb3) (rb' := rbBody) (R := savedAll)
      (nextPc := (pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 32) + 4#64)
      hCode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hDec8
      (by
        have hRead9 : rb3.readReg64 (.gpr 9#5) = sp_fp - 0xa20#64 := by
          simp [rb3, MachineRegs.readReg64, writeReg64_gpr, MachineRegs.readGpr_writeGpr]
        rw [evalPureInstr?_logicalImm]
        simp [evalLogicalImmPure, evalLogicalPure, applyOptPState, MachineRegs.readReg,
          hRead9, writeReg_W64, sp1, rbBody]) ?_)
  · sep_perm
  rw [show (pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 32) + 4#64 =
      pl.atomAddr qsortCanonId + 0x24#64 by rw [qsortCanonAtom_id]; bv_omega]
  exact Reaches.mono_pre (by dsimp only [savedAll, s0, s1, s2, s3, s4, s5]; sep_perm) hCont

private theorem evalMemReadAddr?_ldp64 (pc : BitVec 64) (rt1 rt2 : Reg) (addr : AddrMode)
    (rb : MachineRegs) :
    evalMemReadAddr? pc (.ldp .W64 false rt1 rt2 addr) rb =
      some ((evalAddrModePure rb addr).1, 16) := rfl

private theorem evalMemReadFinish?_ldp64 (pc : BitVec 64) (rt1 rt2 : Reg) (addr : AddrMode)
    (rb : MachineRegs) (bs : List (BitVec 8)) :
    evalMemReadFinish? pc (.ldp .W64 false rt1 rt2 addr) rb bs =
      some (pc + 4#64,
        ((applyAddrWritebackPure rb (evalAddrModePure rb addr).2).writeReg .W64 rt1
          (decodeMemSizedPure .X64 false bs 0)).writeReg .W64 rt2
          (decodeMemSizedPure .X64 false bs 8)) := rfl

private theorem evalPureInstr?_ret (pc : BitVec 64) (rn : Reg) (rb : MachineRegs) :
    evalPureInstr? pc (.ret rn) rb = some (rb.readReg64 rn, rb) := rfl

private theorem epilogue_calleeSaved (rb rbEnd : MachineRegs) (sp_fp : BitVec 64)
    (hV815 : ∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 →
      (rbEnd.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 =
        (rb.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64) :
    let r0 := rbEnd.writeReg64 .sp sp_fp
    let r1 := (r0.writeReg64 (.gpr 20#5) rb.x20).writeReg64 (.gpr 19#5) rb.x19
    let r2 := (r1.writeReg64 (.gpr 22#5) rb.x22).writeReg64 (.gpr 21#5) rb.x21
    let r3 := (r2.writeReg64 (.gpr 24#5) rb.x24).writeReg64 (.gpr 23#5) rb.x23
    let r4 := (r3.writeReg64 (.gpr 26#5) rb.x26).writeReg64 (.gpr 25#5) rb.x25
    let r5 := (r4.writeReg64 (.gpr 28#5) rb.x28).writeReg64 (.gpr 27#5) rb.x27
    let r6 := ((r5.writeReg64 .sp rb.sp).writeReg64 (.gpr 29#5) rb.x29).writeReg64 (.gpr 30#5) rb.x30
    CalleeSavedPreserved rb r6 := by
  intro r0 r1 r2 r3 r4 r5 r6
  have hr0 : r0 = { rbEnd with sp := sp_fp } := rfl
  have hr1a : r0.writeReg64 (.gpr 20#5) rb.x20 = { rbEnd with sp := sp_fp, x20 := rb.x20 } := by
    rw [hr0]; rfl
  have hr1 : r1 = { rbEnd with sp := sp_fp, x20 := rb.x20, x19 := rb.x19 } := by
    change (r0.writeReg64 (.gpr 20#5) rb.x20).writeReg64 (.gpr 19#5) rb.x19 = _; rw [hr1a]; rfl
  have hr2a : r1.writeReg64 (.gpr 22#5) rb.x22 =
      { rbEnd with sp := sp_fp, x20 := rb.x20, x19 := rb.x19, x22 := rb.x22 } := by
    rw [hr1]; rfl
  have hr2 : r2 = { rbEnd with sp := sp_fp, x20 := rb.x20, x19 := rb.x19, x22 := rb.x22, x21 := rb.x21 } := by
    change (r1.writeReg64 (.gpr 22#5) rb.x22).writeReg64 (.gpr 21#5) rb.x21 = _; rw [hr2a]; rfl
  have hr3a : r2.writeReg64 (.gpr 24#5) rb.x24 =
      { rbEnd with sp := sp_fp, x20 := rb.x20, x19 := rb.x19, x22 := rb.x22, x21 := rb.x21, x24 := rb.x24 } := by
    rw [hr2]; rfl
  have hr3 : r3 = { rbEnd with
      sp := sp_fp, x20 := rb.x20, x19 := rb.x19, x22 := rb.x22, x21 := rb.x21,
      x24 := rb.x24, x23 := rb.x23 } := by
    change (r2.writeReg64 (.gpr 24#5) rb.x24).writeReg64 (.gpr 23#5) rb.x23 = _; rw [hr3a]; rfl
  have hr4a : r3.writeReg64 (.gpr 26#5) rb.x26 = { rbEnd with
      sp := sp_fp, x20 := rb.x20, x19 := rb.x19, x22 := rb.x22, x21 := rb.x21,
      x24 := rb.x24, x23 := rb.x23, x26 := rb.x26 } := by
    rw [hr3]; rfl
  have hr4 : r4 = { rbEnd with
      sp := sp_fp, x20 := rb.x20, x19 := rb.x19, x22 := rb.x22, x21 := rb.x21,
      x24 := rb.x24, x23 := rb.x23, x26 := rb.x26, x25 := rb.x25 } := by
    change (r3.writeReg64 (.gpr 26#5) rb.x26).writeReg64 (.gpr 25#5) rb.x25 = _; rw [hr4a]; rfl
  have hr5a : r4.writeReg64 (.gpr 28#5) rb.x28 = { rbEnd with
      sp := sp_fp, x20 := rb.x20, x19 := rb.x19, x22 := rb.x22, x21 := rb.x21,
      x24 := rb.x24, x23 := rb.x23, x26 := rb.x26, x25 := rb.x25, x28 := rb.x28 } := by
    rw [hr4]; rfl
  have hr5 : r5 = { rbEnd with
      sp := sp_fp, x20 := rb.x20, x19 := rb.x19, x22 := rb.x22, x21 := rb.x21,
      x24 := rb.x24, x23 := rb.x23, x26 := rb.x26, x25 := rb.x25, x28 := rb.x28, x27 := rb.x27 } := by
    change (r4.writeReg64 (.gpr 28#5) rb.x28).writeReg64 (.gpr 27#5) rb.x27 = _; rw [hr5a]; rfl
  have hr6a : r5.writeReg64 .sp rb.sp = { rbEnd with
      sp := rb.sp, x20 := rb.x20, x19 := rb.x19, x22 := rb.x22, x21 := rb.x21,
      x24 := rb.x24, x23 := rb.x23, x26 := rb.x26, x25 := rb.x25, x28 := rb.x28, x27 := rb.x27 } := by
    rw [hr5]; rfl
  have hr6b : (r5.writeReg64 .sp rb.sp).writeReg64 (.gpr 29#5) rb.x29 = { rbEnd with
      sp := rb.sp, x20 := rb.x20, x19 := rb.x19, x22 := rb.x22, x21 := rb.x21,
      x24 := rb.x24, x23 := rb.x23, x26 := rb.x26, x25 := rb.x25, x28 := rb.x28, x27 := rb.x27,
      x29 := rb.x29 } := by
    rw [hr6a]; rfl
  have hr6 : r6 = { rbEnd with
      sp := rb.sp, x20 := rb.x20, x19 := rb.x19, x22 := rb.x22, x21 := rb.x21,
      x24 := rb.x24, x23 := rb.x23, x26 := rb.x26, x25 := rb.x25, x28 := rb.x28, x27 := rb.x27,
      x29 := rb.x29, x30 := rb.x30 } := by
    change ((r5.writeReg64 .sp rb.sp).writeReg64 (.gpr 29#5) rb.x29).writeReg64 (.gpr 30#5) rb.x30 = _
    rw [hr6b]; rfl
  rw [hr6]
  exact
    { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
      x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
      x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
      d8_eq  := by simpa [MachineRegs.readVReg128, SimdRegs.read] using hV815 ⟨8, by decide⟩ (by decide) (by decide),
      d9_eq  := by simpa [MachineRegs.readVReg128, SimdRegs.read] using hV815 ⟨9, by decide⟩ (by decide) (by decide),
      d10_eq := by simpa [MachineRegs.readVReg128, SimdRegs.read] using hV815 ⟨10, by decide⟩ (by decide) (by decide),
      d11_eq := by simpa [MachineRegs.readVReg128, SimdRegs.read] using hV815 ⟨11, by decide⟩ (by decide) (by decide),
      d12_eq := by simpa [MachineRegs.readVReg128, SimdRegs.read] using hV815 ⟨12, by decide⟩ (by decide) (by decide),
      d13_eq := by simpa [MachineRegs.readVReg128, SimdRegs.read] using hV815 ⟨13, by decide⟩ (by decide) (by decide),
      d14_eq := by simpa [MachineRegs.readVReg128, SimdRegs.read] using hV815 ⟨14, by decide⟩ (by decide) (by decide),
      d15_eq := by simpa [MachineRegs.readVReg128, SimdRegs.read] using hV815 ⟨15, by decide⟩ (by decide) (by decide) }

private theorem qsortEpilogue_reaches
    {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
    {onExit : ProcessOutcome → Prop} {post : BitVec 64 → SepProp}
    {rb rbEnd : MachineRegs} {cap : Nat}
    (hCode : ctx ⊢ CodeAtomLoaded qsortCanonAtom pl)
    (hSpAl : rb.sp.toNat % 16 = 0)
    (hGe60 : 0x60 ≤ rb.sp.toNat)
    (hCap60 : 0x60 ≤ cap)
    (hX29 : rbEnd.x29 = rb.sp - 0x60#64)
    (hV815 : ∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 →
      (rbEnd.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 =
        (rb.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64)
    (hCont : ∀ rbRet : MachineRegs,
      CalleeSavedPreserved rb rbRet →
      (ctx ∗ regsOwn rbRet ∗ StackBelow rb.sp cap ∗ R) ⊢ post rb.x30) :
    let sp_fp := rb.sp - 0x60#64
    Reaches onExit (pl.atomAddr qsortCanonId + 0x10cc#64)
      (ctx ∗ regsOwn rbEnd ∗ StackBelow sp_fp (cap - 0x60) ∗
        ptsTo sp_fp .full (AsmCore.leBytes64 rb.x29 ++ AsmCore.leBytes64 rb.x30) ∗
        ptsTo (sp_fp + 0x10#64) .full (AsmCore.leBytes64 rb.x28 ++ AsmCore.leBytes64 rb.x27) ∗
        ptsTo (sp_fp + 0x20#64) .full (AsmCore.leBytes64 rb.x26 ++ AsmCore.leBytes64 rb.x25) ∗
        ptsTo (sp_fp + 0x30#64) .full (AsmCore.leBytes64 rb.x24 ++ AsmCore.leBytes64 rb.x23) ∗
        ptsTo (sp_fp + 0x40#64) .full (AsmCore.leBytes64 rb.x22 ++ AsmCore.leBytes64 rb.x21) ∗
        ptsTo (sp_fp + 0x50#64) .full (AsmCore.leBytes64 rb.x20 ++ AsmCore.leBytes64 rb.x19) ∗ R)
      post := by
  dsimp only
  let sp_fp := rb.sp - 0x60#64
  have hFpAl : sp_fp.toNat % 16 = 0 := sp_mod16_of_sub_0x60 hSpAl hGe60
  have hLen16 : ∀ a b : BitVec 64, (AsmCore.leBytes64 a ++ AsmCore.leBytes64 b).length = 16 := by
    intro a b; simp [AtomSep.Pure.leBytes64_length]
  rw [show pl.atomAddr qsortCanonId + 0x10cc#64 =
      pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 0x10cc by rw [qsortCanonAtom_id]]
  let s0 := ptsTo sp_fp .full (AsmCore.leBytes64 rb.x29 ++ AsmCore.leBytes64 rb.x30)
  let s1 := ptsTo (sp_fp + 0x10#64) .full (AsmCore.leBytes64 rb.x28 ++ AsmCore.leBytes64 rb.x27)
  let s2 := ptsTo (sp_fp + 0x20#64) .full (AsmCore.leBytes64 rb.x26 ++ AsmCore.leBytes64 rb.x25)
  let s3 := ptsTo (sp_fp + 0x30#64) .full (AsmCore.leBytes64 rb.x24 ++ AsmCore.leBytes64 rb.x23)
  let s4 := ptsTo (sp_fp + 0x40#64) .full (AsmCore.leBytes64 rb.x22 ++ AsmCore.leBytes64 rb.x21)
  let s5 := ptsTo (sp_fp + 0x50#64) .full (AsmCore.leBytes64 rb.x20 ++ AsmCore.leBytes64 rb.x19)
  let stRem := StackBelow sp_fp (cap - 0x60)
  -- +0x10cc: mov sp, x29
  have hDec0 : Arm64.decode (word32OfBytesLE qsortCanonAtom.bytes 0x10cc) =
      some (.addSubImm .W64 .ADD .sp (.gpr 29#5) 0#12 false) := by decide +kernel
  let r0 := rbEnd.writeReg64 .sp sp_fp
  have hR0Sp : r0.sp = sp_fp := by simp [r0, writeReg64_sp]
  refine Reaches.mono_pre ?_
    (step_atom_pure_noReloc (atom := qsortCanonAtom) (pl := pl) (off := 0x10cc)
      (rb := rbEnd) (rb' := r0) (R := stRem ∗ s0 ∗ s1 ∗ s2 ∗ s3 ∗ s4 ∗ s5 ∗ R)
      (nextPc := (pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 0x10cc) + 4#64)
      hCode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hDec0
      (by
        rw [evalPureInstr?_addSubImm]
        simp [evalAddSubImmPure, evalAddSubNoCarry, applyOptPState, MachineRegs.readReg,
          MachineRegs.readReg64, MachineRegs.readGpr, writeReg_W64, hX29, sp_fp, r0]) ?_)
  · dsimp only [stRem, s0, s1, s2, s3, s4, s5, sp_fp]; sep_perm
  -- +0x10d0: ldp x20, x19, [sp, #0x50]
  have hDec1 : Arm64.decode (word32OfBytesLE qsortCanonAtom.bytes 0x10d0) =
      some (.ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset .sp 80#64)) := by decide +kernel
  rw [show (pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 0x10cc) + 4#64 =
      pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 0x10d0 by bv_omega]
  let r1 := (r0.writeReg64 (.gpr 20#5) rb.x20).writeReg64 (.gpr 19#5) rb.x19
  have hR1Sp : r1.sp = sp_fp := by simp [r1, writeReg64_gpr, MachineRegs.writeGpr, hR0Sp]
  refine Reaches.mono_pre ?_
    (step_atom_memRead_noReloc (atom := qsortCanonAtom) (pl := pl) (off := 0x10d0)
      (addr := sp_fp + 0x50#64) (dq := .full) (rb := r0) (rb' := r1)
      (R := stRem ∗ s0 ∗ s1 ∗ s2 ∗ s3 ∗ s4 ∗ R)
      (nextPc := (pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 0x10d0) + 4#64)
      hCode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hDec1
      (checkMemSPAligned_ldp_off (by rw [hR0Sp]; exact hFpAl))
      (by rw [evalMemReadAddr?_ldp64]; simp [evalAddrModePure, MachineRegs.readReg64, hR0Sp])
      (hLen16 rb.x20 rb.x19)
      (by
        rw [evalMemReadFinish?_ldp64]
        simp [evalAddrModePure, applyAddrWritebackPure, decodeMemSizedPure_x64_pair_lo,
          decodeMemSizedPure_x64_pair_hi, writeReg_W64, r1]) ?_)
  · dsimp only [s5]; sep_perm
  -- +0x10d4: ldp x22, x21, [sp, #0x40]
  have hDec2 : Arm64.decode (word32OfBytesLE qsortCanonAtom.bytes 0x10d4) =
      some (.ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset .sp 64#64)) := by decide +kernel
  rw [show (pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 0x10d0) + 4#64 =
      pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 0x10d4 by bv_omega]
  let r2 := (r1.writeReg64 (.gpr 22#5) rb.x22).writeReg64 (.gpr 21#5) rb.x21
  have hR2Sp : r2.sp = sp_fp := by simp [r2, writeReg64_gpr, MachineRegs.writeGpr, hR1Sp]
  refine Reaches.mono_pre ?_
    (step_atom_memRead_noReloc (atom := qsortCanonAtom) (pl := pl) (off := 0x10d4)
      (addr := sp_fp + 0x40#64) (dq := .full) (rb := r1) (rb' := r2)
      (R := stRem ∗ s0 ∗ s1 ∗ s2 ∗ s3 ∗ s5 ∗ R)
      (nextPc := (pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 0x10d4) + 4#64)
      hCode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hDec2
      (checkMemSPAligned_ldp_off (by rw [hR1Sp]; exact hFpAl))
      (by rw [evalMemReadAddr?_ldp64]; simp [evalAddrModePure, MachineRegs.readReg64, hR1Sp])
      (hLen16 rb.x22 rb.x21)
      (by
        rw [evalMemReadFinish?_ldp64]
        simp [evalAddrModePure, applyAddrWritebackPure, decodeMemSizedPure_x64_pair_lo,
          decodeMemSizedPure_x64_pair_hi, writeReg_W64, r2]) ?_)
  · dsimp only [s4, s5]; sep_perm
  -- +0x10d8: ldp x24, x23, [sp, #0x30]
  have hDec3 : Arm64.decode (word32OfBytesLE qsortCanonAtom.bytes 0x10d8) =
      some (.ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset .sp 48#64)) := by decide +kernel
  rw [show (pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 0x10d4) + 4#64 =
      pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 0x10d8 by bv_omega]
  let r3 := (r2.writeReg64 (.gpr 24#5) rb.x24).writeReg64 (.gpr 23#5) rb.x23
  have hR3Sp : r3.sp = sp_fp := by simp [r3, writeReg64_gpr, MachineRegs.writeGpr, hR2Sp]
  refine Reaches.mono_pre ?_
    (step_atom_memRead_noReloc (atom := qsortCanonAtom) (pl := pl) (off := 0x10d8)
      (addr := sp_fp + 0x30#64) (dq := .full) (rb := r2) (rb' := r3)
      (R := stRem ∗ s0 ∗ s1 ∗ s2 ∗ s4 ∗ s5 ∗ R)
      (nextPc := (pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 0x10d8) + 4#64)
      hCode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hDec3
      (checkMemSPAligned_ldp_off (by rw [hR2Sp]; exact hFpAl))
      (by rw [evalMemReadAddr?_ldp64]; simp [evalAddrModePure, MachineRegs.readReg64, hR2Sp])
      (hLen16 rb.x24 rb.x23)
      (by
        rw [evalMemReadFinish?_ldp64]
        simp [evalAddrModePure, applyAddrWritebackPure, decodeMemSizedPure_x64_pair_lo,
          decodeMemSizedPure_x64_pair_hi, writeReg_W64, r3]) ?_)
  · dsimp only [s3, s4]; sep_perm
  -- +0x10dc: ldp x26, x25, [sp, #0x20]
  have hDec4 : Arm64.decode (word32OfBytesLE qsortCanonAtom.bytes 0x10dc) =
      some (.ldp .W64 false (.gpr 26#5) (.gpr 25#5) (.Offset .sp 32#64)) := by decide +kernel
  rw [show (pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 0x10d8) + 4#64 =
      pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 0x10dc by bv_omega]
  let r4 := (r3.writeReg64 (.gpr 26#5) rb.x26).writeReg64 (.gpr 25#5) rb.x25
  have hR4Sp : r4.sp = sp_fp := by simp [r4, writeReg64_gpr, MachineRegs.writeGpr, hR3Sp]
  refine Reaches.mono_pre ?_
    (step_atom_memRead_noReloc (atom := qsortCanonAtom) (pl := pl) (off := 0x10dc)
      (addr := sp_fp + 0x20#64) (dq := .full) (rb := r3) (rb' := r4)
      (R := stRem ∗ s0 ∗ s1 ∗ s3 ∗ s4 ∗ s5 ∗ R)
      (nextPc := (pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 0x10dc) + 4#64)
      hCode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hDec4
      (checkMemSPAligned_ldp_off (by rw [hR3Sp]; exact hFpAl))
      (by rw [evalMemReadAddr?_ldp64]; simp [evalAddrModePure, MachineRegs.readReg64, hR3Sp])
      (hLen16 rb.x26 rb.x25)
      (by
        rw [evalMemReadFinish?_ldp64]
        simp [evalAddrModePure, applyAddrWritebackPure, decodeMemSizedPure_x64_pair_lo,
          decodeMemSizedPure_x64_pair_hi, writeReg_W64, r4]) ?_)
  · dsimp only [s2, s3]; sep_perm
  -- +0x10e0: ldp x28, x27, [sp, #0x10]
  have hDec5 : Arm64.decode (word32OfBytesLE qsortCanonAtom.bytes 0x10e0) =
      some (.ldp .W64 false (.gpr 28#5) (.gpr 27#5) (.Offset .sp 16#64)) := by decide +kernel
  rw [show (pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 0x10dc) + 4#64 =
      pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 0x10e0 by bv_omega]
  let r5 := (r4.writeReg64 (.gpr 28#5) rb.x28).writeReg64 (.gpr 27#5) rb.x27
  have hR5Sp : r5.sp = sp_fp := by simp [r5, writeReg64_gpr, MachineRegs.writeGpr, hR4Sp]
  refine Reaches.mono_pre ?_
    (step_atom_memRead_noReloc (atom := qsortCanonAtom) (pl := pl) (off := 0x10e0)
      (addr := sp_fp + 0x10#64) (dq := .full) (rb := r4) (rb' := r5)
      (R := stRem ∗ s0 ∗ s2 ∗ s3 ∗ s4 ∗ s5 ∗ R)
      (nextPc := (pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 0x10e0) + 4#64)
      hCode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hDec5
      (checkMemSPAligned_ldp_off (by rw [hR4Sp]; exact hFpAl))
      (by rw [evalMemReadAddr?_ldp64]; simp [evalAddrModePure, MachineRegs.readReg64, hR4Sp])
      (hLen16 rb.x28 rb.x27)
      (by
        rw [evalMemReadFinish?_ldp64]
        simp [evalAddrModePure, applyAddrWritebackPure, decodeMemSizedPure_x64_pair_lo,
          decodeMemSizedPure_x64_pair_hi, writeReg_W64, r5]) ?_)
  · dsimp only [s1, s2]; sep_perm
  -- +0x10e4: ldp x29, x30, [sp], #0x60
  have hDec6 : Arm64.decode (word32OfBytesLE qsortCanonAtom.bytes 0x10e4) =
      some (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 96#64)) := by decide +kernel
  rw [show (pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 0x10e0) + 4#64 =
      pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 0x10e4 by bv_omega]
  let r6 := ((r5.writeReg64 .sp rb.sp).writeReg64 (.gpr 29#5) rb.x29).writeReg64 (.gpr 30#5) rb.x30
  have hFpPlus60 : sp_fp + 96#64 = rb.sp := by dsimp only [sp_fp]; bv_omega
  refine Reaches.mono_pre ?_
    (step_atom_memRead_noReloc (atom := qsortCanonAtom) (pl := pl) (off := 0x10e4)
      (addr := sp_fp) (dq := .full) (rb := r5) (rb' := r6)
      (R := stRem ∗ s1 ∗ s2 ∗ s3 ∗ s4 ∗ s5 ∗ R)
      (nextPc := (pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 0x10e4) + 4#64)
      hCode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hDec6
      (checkMemSPAligned_ldp_post (by rw [hR5Sp]; exact hFpAl))
      (by rw [evalMemReadAddr?_ldp64]; simp [evalAddrModePure, MachineRegs.readReg64, hR5Sp])
      (hLen16 rb.x29 rb.x30)
      (by
        rw [evalMemReadFinish?_ldp64]
        simp [evalAddrModePure, applyAddrWritebackPure, decodeMemSizedPure_x64_pair_lo,
          decodeMemSizedPure_x64_pair_hi, MachineRegs.readReg64, writeReg_W64, hR5Sp, hFpPlus60, r6]) ?_)
  · dsimp only [s0, s1]; sep_perm
  -- +0x10e8: ret (jumps to `rb.x30`)
  have hDec7 : Arm64.decode (word32OfBytesLE qsortCanonAtom.bytes 0x10e8) =
      some (.ret (.gpr 30#5)) := by decide +kernel
  rw [show (pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 0x10e4) + 4#64 =
      pl.atomAddr qsortCanonAtom.id + BitVec.ofNat 64 0x10e8 by bv_omega]
  refine Reaches.mono_pre ?_
    (step_atom_pure_noReloc (atom := qsortCanonAtom) (pl := pl) (off := 0x10e8)
      (rb := r6) (rb' := r6) (R := stRem ∗ s0 ∗ s1 ∗ s2 ∗ s3 ∗ s4 ∗ s5 ∗ R) (nextPc := rb.x30)
      hCode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hDec7
      (by
        have hRead30 : r6.readReg64 (.gpr 30#5) = rb.x30 := rfl
        rw [evalPureInstr?_ret, hRead30]) ?_)
  · dsimp only [s0]; sep_perm
  -- Reclaim the 6 saved 16-byte slots back into `StackBelow rb.sp cap`
  have hReclaim60 :
      (StackBelow sp_fp (cap - 0x60) ∗
        ptsTo sp_fp .full (AsmCore.leBytes64 rb.x29 ++ AsmCore.leBytes64 rb.x30) ∗
        ptsTo (sp_fp + 0x10#64) .full (AsmCore.leBytes64 rb.x28 ++ AsmCore.leBytes64 rb.x27) ∗
        ptsTo (sp_fp + 0x20#64) .full (AsmCore.leBytes64 rb.x26 ++ AsmCore.leBytes64 rb.x25) ∗
        ptsTo (sp_fp + 0x30#64) .full (AsmCore.leBytes64 rb.x24 ++ AsmCore.leBytes64 rb.x23) ∗
        ptsTo (sp_fp + 0x40#64) .full (AsmCore.leBytes64 rb.x22 ++ AsmCore.leBytes64 rb.x21) ∗
        ptsTo (sp_fp + 0x50#64) .full (AsmCore.leBytes64 rb.x20 ++ AsmCore.leBytes64 rb.x19)) ⊢
      |==> StackBelow rb.sp cap := by
    have hu : ∀ (a : BitVec 64) (v1 v2 : BitVec 64),
        ptsTo a .full (AsmCore.leBytes64 v1 ++ AsmCore.leBytes64 v2) ⊢ |==> ptsToUninit a 16 := by
      intro a v1 v2
      rw [← hLen16 v1 v2]; exact ptsTo_uninit_of_full _ _
    have hMerge : (StackBelow sp_fp (cap - 0x60) ∗
        ptsToUninit sp_fp 16 ∗ ptsToUninit (sp_fp + 0x10#64) 16 ∗
        ptsToUninit (sp_fp + 0x20#64) 16 ∗ ptsToUninit (sp_fp + 0x30#64) 16 ∗
        ptsToUninit (sp_fp + 0x40#64) 16 ∗ ptsToUninit (sp_fp + 0x50#64) 16) ⊢
        StackBelow rb.sp cap := by
      have hFree := stackBelow_free_uninit (sp := rb.sp) (rem := cap - 0x60) (frame := 0x60) hGe60
      rw [show (cap - 0x60) + 0x60 = cap by omega] at hFree
      refine Entails.trans (Q := StackBelow sp_fp (cap - 0x60) ∗ ptsToUninit sp_fp 0x60)
        (by rw [ptsToUninit_split_0x60 sp_fp]; sep_perm) (Entails.of_eq hFree)
    refine Entails.trans (sepConj_mono_right _
      (sepConj_mono (hu _ _ _)
        (sepConj_mono (hu _ _ _)
          (sepConj_mono (hu _ _ _)
            (sepConj_mono (hu _ _ _)
              (sepConj_mono (hu _ _ _) (hu _ _ _))))))) ?_
    refine Entails.trans (sepConj_mono_right _
      (Entails.trans (sepConj_mono_right _
        (Entails.trans (sepConj_mono_right _
          (Entails.trans (sepConj_mono_right _
            (Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) (bupd_sepConj _ _)))
            (bupd_sepConj _ _)))
          (bupd_sepConj _ _)))
        (bupd_sepConj _ _))) ?_
    exact Entails.trans (bupd_frame_l _ _) (bupd_mono hMerge)
  have hCs : CalleeSavedPreserved rb r6 := epilogue_calleeSaved rb rbEnd sp_fp hV815
  refine Reaches.bupd_left
    (Q := ctx ∗ regsOwn r6 ∗ StackBelow rb.sp cap ∗ R)
    (by
      refine Entails.trans (Q := (StackBelow sp_fp (cap - 0x60) ∗
          ptsTo sp_fp .full (AsmCore.leBytes64 rb.x29 ++ AsmCore.leBytes64 rb.x30) ∗
          ptsTo (sp_fp + 0x10#64) .full (AsmCore.leBytes64 rb.x28 ++ AsmCore.leBytes64 rb.x27) ∗
          ptsTo (sp_fp + 0x20#64) .full (AsmCore.leBytes64 rb.x26 ++ AsmCore.leBytes64 rb.x25) ∗
          ptsTo (sp_fp + 0x30#64) .full (AsmCore.leBytes64 rb.x24 ++ AsmCore.leBytes64 rb.x23) ∗
          ptsTo (sp_fp + 0x40#64) .full (AsmCore.leBytes64 rb.x22 ++ AsmCore.leBytes64 rb.x21) ∗
          ptsTo (sp_fp + 0x50#64) .full (AsmCore.leBytes64 rb.x20 ++ AsmCore.leBytes64 rb.x19)) ∗
          (ctx ∗ regsOwn r6 ∗ R))
        (by dsimp only [stRem, s0, s1, s2, s3, s4, s5]; sep_perm) ?_
      exact Entails.trans (sepConj_mono_left _ hReclaim60)
        (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm)))) ?_
  exact Reaches.mono_pre (hCont r6 hCs) (Reaches.refl_post onExit rb.x30 post)

/-! ## 5. Top-Level Soundness Theorem (`qsort_abiCallOk_of_body_wp`) -/

/-- Placement-generic end-to-end soundness theorem for musl `qsort` (`qsortCanonAtom`):
    combines the 9-instruction dynamic 128-byte-realignment prologue (`+0x00..+0x24`),
    the 1,066-instruction certified V5/L2 body (`+0x24..+0x10cc`), and the 8-instruction
    epilogue (`+0x10cc..+0x10ec`) into `AbiCallOk onExit (pl.atomAddr qsortCanonId) ctx spec .sysv`. -/
public theorem qsort_abiCallOk_of_body_wp
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {hints : Arm64AtomHints} {fn1 fn2 : V4Fn}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {spec : AbiSpec}
    {postMem : MachineRegs → SepProp}
    {maxCalleeStack : Nat}
    {calleeStack : Arm64AtomCalleeDesc → Nat}
    {indCalleeExtStack : Arm64IndCalleeDesc → Nat}
    (hStack : 2800 + maxCalleeStack ≤ spec.stackNeed)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hIndExtStackLe : ∀ d ∈ hints.indCalleesExt, indCalleeExtStack d ≤ maxCalleeStack)
    (hCode : ctx ⊢ CodeAtomLoaded qsortCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded qsortCanonAtom pl)
    (hCert1 : checkArm64Atom qsortBodySynthAtom qsortBodyCcTable hints fn1 = true)
    (hNoTp : checkAtomNoTpidr qsortBodySynthAtom hints = true)
    (hCert2 : L2.checkRaise .erased fn1 (L2.L2Hints.canonical .erased) fn2 = true)
    (hLayout : qsortBodyLayoutOk hints fn1 fn2 = true)
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (specC : V4CallSpec SepProp),
      desc ∈ hints.callees →
      qsortBodyCcTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId specC →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig specC)))
    (hCallsIndExt : ∀ (desc : Arm64IndCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (specC : V4CallSpec SepProp),
      desc ∈ hints.indCalleesExt →
      qsortBodyCcTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeExtStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId specC →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig specC))
    (hPost : ∀ (rb rb' : MachineRegs),
      CalleeSavedPreservedFor .sysv rb rb' → postMem rb ⊢ spec.post rb rb')
    (hBodyWp : ∀ (rb : MachineRegs) (sp1 : BitVec 64),
      sp1.toNat % 128 = 0 →
      sp1.toNat + 0xa20 ≤ 2 ^ 64 →
      (spec.pre rb ∗ ptsToUninit (sp1 + 0x60#64) 0x9a0) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } (patchExitRet fn2) (fun _ => sp1)
        (fun _ => |==> (ptsToUninit (sp1 + 0x60#64) 0x9a0 ∗ postMem rb))
        (fun _ => ⌜False⌝)
        (fun out _ => onExit out)
        1 [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3]) :
    AbiCallOk onExit (pl.atomAddr qsortCanonId) ctx spec .sysv := by
  intro rb cap hSpAl hCap
  have hCap2800 : 2800 + maxCalleeStack ≤ cap := Nat.le_trans hStack hCap
  have hCap60 : 0x60 ≤ cap := by omega
  let sp_fp := rb.sp - 0x60#64
  -- 1. Carve the 0x60-byte callee-saved frame from `StackBelow rb.sp cap`
  refine Reaches.mono_pre
    (show (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb) ⊢
      (⌜0x60 ≤ rb.sp.toNat⌝ ∗
        (ctx ∗ regsOwn rb ∗ ptsToUninit sp_fp 0x60 ∗
         (StackBelow sp_fp (cap - 0x60) ∗ spec.pre rb))) by
      refine Entails.trans (Q := StackBelow rb.sp cap ∗ (ctx ∗ regsOwn rb ∗ spec.pre rb)) (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ (stackBelow_alloc (frame := 0x60) hCap60)) ?_
      sep_perm)
    (Reaches.pure_left fun hGe60 => ?_)
  -- 2. Execute the 9-instruction prologue (`+0x00..+0x24`)
  refine qsortPrologue_reaches hCode hSpAl hGe60 ?_
  dsimp only
  have hFpAl : sp_fp.toNat % 16 = 0 := sp_mod16_of_sub_0x60 hSpAl hGe60
  let alignPad := (sp_fp.toNat - 0xa20) % 128
  let bodyFrame := 0xa20 + alignPad
  have hPadLe : alignPad ≤ 112 := by dsimp only [alignPad]; omega
  have hBodyFrameLe : bodyFrame ≤ cap - 0x60 := by dsimp only [bodyFrame]; omega
  let sp1 := (sp_fp - 0xa20#64) &&& 0xffffffffffffff80#64
  let rbBody : MachineRegs :=
    (((rb.writeReg64 .sp sp_fp).writeReg64 (.gpr 29#5) sp_fp).writeReg64 (.gpr 9#5) (sp_fp - 0xa20#64)).writeReg64 .sp sp1
  let savedSlots :=
    ptsTo sp_fp .full (AsmCore.leBytes64 rb.x29 ++ AsmCore.leBytes64 rb.x30) ∗
    ptsTo (sp_fp + 0x10#64) .full (AsmCore.leBytes64 rb.x28 ++ AsmCore.leBytes64 rb.x27) ∗
    ptsTo (sp_fp + 0x20#64) .full (AsmCore.leBytes64 rb.x26 ++ AsmCore.leBytes64 rb.x25) ∗
    ptsTo (sp_fp + 0x30#64) .full (AsmCore.leBytes64 rb.x24 ++ AsmCore.leBytes64 rb.x23) ∗
    ptsTo (sp_fp + 0x40#64) .full (AsmCore.leBytes64 rb.x22 ++ AsmCore.leBytes64 rb.x21) ∗
    ptsTo (sp_fp + 0x50#64) .full (AsmCore.leBytes64 rb.x20 ++ AsmCore.leBytes64 rb.x19)
  -- 3. Carve `bodyFrame = 0xa20 + alignPad` from `StackBelow sp_fp (cap - 0x60)`
  refine Reaches.mono_pre
    (show _ ⊢
      (⌜bodyFrame ≤ sp_fp.toNat⌝ ∗
        (ctx ∗ regsOwn rbBody ∗ StackBelow (sp_fp - BitVec.ofNat 64 bodyFrame) (cap - 0x60 - bodyFrame) ∗
         ptsToUninit (sp_fp - BitVec.ofNat 64 bodyFrame) bodyFrame ∗ savedSlots ∗ spec.pre rb)) by
      refine Entails.trans (Q := StackBelow sp_fp (cap - 0x60) ∗ (ctx ∗ regsOwn rbBody ∗ savedSlots ∗ spec.pre rb))
        (by dsimp only [savedSlots, sp_fp]; sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ (stackBelow_alloc (frame := bodyFrame) hBodyFrameLe)) ?_
      sep_perm)
    (Reaches.pure_left fun hGeBody => ?_)
  have hAlign := align128_sub_eq hFpAl hGeBody
  rcases hAlign with ⟨hSp1Eq, hSp1Mod128, hSp1Bound, _⟩
  have hSp1Mod16 : sp1.toNat % 16 = 0 := by dsimp only [sp1]; omega
  have hRemCap : maxCalleeStack ≤ cap - 0x60 - bodyFrame := by dsimp only [bodyFrame]; omega
  rw [← hSp1Eq]
  -- 4. Split `ptsToUninit sp1 bodyFrame` into `[0,8)`, `[8,0x60)`, `[0x60,0xa00)`, `[0xa00,bodyFrame)`
  have hSplitBody : ptsToUninit sp1 bodyFrame =
      (ptsToUninit sp1 8 ∗ ptsToUninit (sp1 + 8#64) 0x58 ∗
       ptsToUninit (sp1 + 0x60#64) 0x9a0 ∗ ptsToUninit (sp1 + 0xa00#64) (0x20 + alignPad)) := by
    have h1 := ptsToUninit_split sp1 8 (0x58 + 0x9a0 + (0x20 + alignPad)) (by omega)
    have h2 := ptsToUninit_split_at sp1 8 0x58 (0x9a0 + (0x20 + alignPad)) (by omega)
    have h3 := ptsToUninit_split_at sp1 0x60 0x9a0 (0x20 + alignPad) (by omega)
    have hSum : bodyFrame = 8 + (0x58 + 0x9a0 + (0x20 + alignPad)) := by dsimp only [bodyFrame]; omega
    rw [hSum, h1]
    rw [show (0x58 + 0x9a0 + (0x20 + alignPad) : Nat) = 0x58 + (0x9a0 + (0x20 + alignPad)) by omega, h2]
    rw [show (8 + 0x58 : Nat) = 0x60 from rfl, h3]
  rw [hSplitBody]
  -- 5. Enter `WpAtEff` via `reaches_iff_reachesEff_erased`, materialize `[sp1, sp1+8)`, and run body + epilogue
  rw [reaches_iff_reachesEff_erased]
  apply reachesEff_of_wpAtEff
  refine Entails.trans (Q := ptsToUninit sp1 8 ∗
      (effErased ∗ ctx ∗ regsOwn rbBody ∗ StackBelow sp1 (cap - 0x60 - bodyFrame) ∗
       ptsToUninit (sp1 + 8#64) 0x58 ∗ ptsToUninit (sp1 + 0x60#64) 0x9a0 ∗
       ptsToUninit (sp1 + 0xa00#64) (0x20 + alignPad) ∗ savedSlots ∗ spec.pre rb))
    (by sep_perm) ?_
  refine WpAtEff.materialize_uninit sp1 8 fun bs hbs => ?_
  let fakeRet : BitVec 64 := (Val.decodeLE .w64 bs).as64
  have hFakeEnc : Val.encodeLE .w64 (.int .w64 fakeRet) = bs := by
    have hDecTy : Val.decodeLE .w64 bs = .int .w64 fakeRet := by
      unfold Val.decodeLE; rfl
    rw [← hDecTy]
    exact Val.encodeLE_decodeLE .w64 hbs
  have hArgsEq : [Val.int .w64 rbBody.x0, .int .w64 rbBody.x1, .int .w64 rbBody.x2, .int .w64 rbBody.x3] =
      [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3] := by
    simp [rbBody, MachineRegs.writeReg64, MachineRegs.writeGpr]
  have hBodyX29 : rbBody.x29 = sp_fp := by
    simp [rbBody, MachineRegs.writeReg64, MachineRegs.writeGpr]
  have hBodyV : ∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 →
      (rbBody.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 =
        (rb.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 := by
    intro n _ _
    simp [rbBody, MachineRegs.writeReg64, MachineRegs.writeGpr,
      MachineRegs.readVReg128]
  have hModeOfEff : effErased ⊢ (effErased ∗ arm64ModeCtx .erased) := by
    have hPers : effErased ⊢ (effErased ∗ effErased) := Entails.of_eq (pers_dup effErased)
    have hCh : effErased ⊢ arm64ModeCtx .erased := by
      unfold arm64ModeCtx; exact effErased_to_channels
    exact Entails.trans hPers (sepConj_mono_right _ hCh)
  let PadFrame := ptsToUninit (sp1 + 8#64) 0x58 ∗ ptsToUninit (sp1 + 0xa00#64) (0x20 + alignPad) ∗ savedSlots
  have hBodyCall := qsortBody_reaches_of_wp (pl := pl) (ctx := ctx)
    (hints := hints) (fn1 := fn1) (fn2 := fn2) (onExit := onExit) (envCtx := envCtx)
    (rbBody := rbBody) (sp1 := sp1) (fakeRet := fakeRet)
    (remCap := cap - 0x60 - bodyFrame) (maxCalleeStack := maxCalleeStack)
    (calleeStack := calleeStack) (indCalleeExtStack := indCalleeExtStack)
    (postMem := postMem rb ∗ PadFrame)
    (cont := fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb')
    hSp1Mod16 rfl hRemCap hStackLe hIndExtStackLe hCode hVen hCert1 hNoTp hCert2 hLayout
    hDataRefs hCalls hCallsIndExt
    (fun rbEnd hEndX29 hEndV815 => by
      have hEndX29' : rbEnd.x29 = rb.sp - 0x60#64 := hEndX29.trans hBodyX29
      have hEndV815' : ∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 →
          (rbEnd.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 =
            (rb.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 := fun n h8 h15 =>
        (hEndV815 n h8 h15).trans (hBodyV n h8 h15)
      -- Reassemble `StackBelow sp_fp (cap - 0x60)` from `sp1`'s 4 uninit pieces + `StackBelow sp1 ...`
      have hMergeBody :
          (StackBelow sp1 (cap - 0x60 - bodyFrame) ∗
           ptsToUninit sp1 8 ∗ ptsToUninit (sp1 + 8#64) 0x58 ∗
           ptsToUninit (sp1 + 0x60#64) 0x9a0 ∗ ptsToUninit (sp1 + 0xa00#64) (0x20 + alignPad)) ⊢
          StackBelow sp_fp (cap - 0x60) := by
        have hFree := stackBelow_free_uninit (sp := sp_fp) (rem := cap - 0x60 - bodyFrame) (frame := bodyFrame) hGeBody
        rw [show (cap - 0x60 - bodyFrame) + bodyFrame = cap - 0x60 by omega, ← hSp1Eq] at hFree
        refine Entails.trans (Q := StackBelow sp1 (cap - 0x60 - bodyFrame) ∗ ptsToUninit sp1 bodyFrame)
          (by rw [hSplitBody]; sep_perm) (Entails.of_eq hFree)
      have hEpi := qsortEpilogue_reaches (pl := pl) (ctx := ctx) (R := postMem rb)
        (onExit := onExit)
        (post := fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb')
        (rb := rb) (rbEnd := rbEnd) (cap := cap)
        hCode hSpAl hGe60 hCap60 hEndX29' hEndV815'
        (fun rbRet hCs => by
          refine pure_sepConj_intro_left rfl ?_
          refine Entails.trans ?_ (sepExists_intro _ rbRet)
          refine pure_sepConj_intro_left hCs ?_
          refine Entails.trans (Q := (regsOwn rbRet ∗ StackBelow rb.sp cap ∗ postMem rb) ∗ ctx)
            (by sep_perm) (Entails.trans (sepConj_elim_left _ _) ?_)
          exact sepConj_mono_right _ (sepConj_mono_right _ (hPost rb rbRet hCs)))
      rw [reaches_iff_reachesEff_erased] at hEpi
      refine Entails.trans ?_ (wpAtEff_of_reachesEff hEpi)
      refine Entails.trans
        (Q := effErased ∗ ctx ∗ regsOwn rbEnd ∗
          (StackBelow sp1 (cap - 0x60 - bodyFrame) ∗
           ptsToUninit sp1 8 ∗ ptsToUninit (sp1 + 8#64) 0x58 ∗
           ptsToUninit (sp1 + 0x60#64) 0x9a0 ∗ ptsToUninit (sp1 + 0xa00#64) (0x20 + alignPad)) ∗
          savedSlots ∗ postMem rb)
        (by dsimp only [PadFrame]; sep_perm) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hMergeBody)))
      |> fun h => Entails.trans h (by dsimp only [savedSlots]; sep_perm))
  -- Frame `PadFrame` into `hBodyWp rb sp1` via `wpBlockTerm_frame_l`
  have hBodyWpFramed :
      (spec.pre rb ∗ ptsToUninit (sp1 + 0x60#64) 0x9a0 ∗ PadFrame) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } (patchExitRet fn2) (fun _ => sp1)
        (fun _ => |==> (ptsToUninit (sp1 + 0x60#64) 0x9a0 ∗ (postMem rb ∗ PadFrame)))
        (fun _ => ⌜False⌝)
        (fun out _ => onExit out)
        1 [.int .w64 rbBody.x0, .int .w64 rbBody.x1, .int .w64 rbBody.x2, .int .w64 rbBody.x3] := by
    rw [hArgsEq]
    have hWp0 := hBodyWp rb sp1 hSp1Mod128 hSp1Bound
    have hFr := ProofLib.Core.V5.wpBlockTerm_frame_l arm64V4Arch .erased envCtx { tlsBase := 0#64 } (patchExitRet fn2)
      (fun _ => sp1) (fun _ => |==> (ptsToUninit (sp1 + 0x60#64) 0x9a0 ∗ postMem rb))
      (fun _ => ⌜False⌝) (fun out _ => onExit out)
      (ProofLib.Arm64.V5.arm64WpSyscall_frame_l .erased { tlsBase := 0#64 } (fun out _ => onExit out))
      PadFrame 1 [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3]
    refine Entails.trans (Q := PadFrame ∗ (spec.pre rb ∗ ptsToUninit (sp1 + 0x60#64) 0x9a0)) (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_right _ hWp0) (Entails.trans hFr ?_)
    exact wpBlockTerm_mono arm64V4Arch .erased envCtx { tlsBase := 0#64 } (patchExitRet fn2) (fun _ => sp1)
      (fun _ => Entails.trans (bupd_frame_l _ _) (bupd_mono (by sep_perm)))
      (fun _ => Entails.trans (Entails.of_eq (sepConj_comm PadFrame ⌜False⌝)) (pure_sepConj_elim_left False.elim))
      (fun _ _ h => h)
      1 [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3]
  refine Entails.trans ?_ hBodyCall
  rw [hFakeEnc]
  refine Entails.trans
    (Q := ctx ∗ (effErased ∗ arm64ModeCtx .erased) ∗
      regsOwn rbBody ∗ StackBelow sp1 (cap - 0x60 - bodyFrame) ∗
      ptsTo sp1 .full bs ∗
      (spec.pre rb ∗ ptsToUninit (sp1 + 0x60#64) 0x9a0 ∗ PadFrame))
    (by
      refine Entails.trans (Q := effErased ∗ (ctx ∗ regsOwn rbBody ∗ StackBelow sp1 (cap - 0x60 - bodyFrame) ∗
          ptsTo sp1 .full bs ∗ (spec.pre rb ∗ ptsToUninit (sp1 + 0x60#64) 0x9a0 ∗ PadFrame)))
        (by dsimp only [PadFrame]; sep_perm) ?_
      exact Entails.trans (sepConj_mono_left _ hModeOfEff) (by sep_perm)) ?_
  exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ hBodyWpFramed))))) (by sep_perm)

/-! ## 6. Private Instantiation Sanity Checks Against `Generated.QsortBodyV4` -/

open VerifiedLibraries.Musl.Generated.QsortBodyV4 in
private theorem qsortBody_layout_ok :
    qsortBodyLayoutOk qsortBody_hints qsortBody_l1 qsortBody_l2 = true := by
  decide +kernel

open VerifiedLibraries.Musl.Generated.QsortBodyV4 in
private theorem qsort_abiCallOk_instantiation_check
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {spec : AbiSpec}
    {postMem : MachineRegs → SepProp}
    {maxCalleeStack : Nat}
    {calleeStack : Arm64AtomCalleeDesc → Nat}
    {indCalleeExtStack : Arm64IndCalleeDesc → Nat}
    (hStack : 2800 + maxCalleeStack ≤ spec.stackNeed)
    (hStackLe : ∀ d ∈ qsortBody_hints.callees, calleeStack d ≤ maxCalleeStack)
    (hIndExtStackLe : ∀ d ∈ qsortBody_hints.indCalleesExt, indCalleeExtStack d ≤ maxCalleeStack)
    (hCode : ctx ⊢ CodeAtomLoaded qsortCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded qsortCanonAtom pl)
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ qsortBody_hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (specC : V4CallSpec SepProp),
      desc ∈ qsortBody_hints.callees →
      qsortBodyCcTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId specC →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig specC)))
    (hCallsIndExt : ∀ (desc : Arm64IndCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (specC : V4CallSpec SepProp),
      desc ∈ qsortBody_hints.indCalleesExt →
      qsortBodyCcTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeExtStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId specC →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig specC))
    (hPost : ∀ (rb rb' : MachineRegs),
      CalleeSavedPreservedFor .sysv rb rb' → postMem rb ⊢ spec.post rb rb')
    (hBodyWp : ∀ (rb : MachineRegs) (sp1 : BitVec 64),
      sp1.toNat % 128 = 0 →
      sp1.toNat + 0xa20 ≤ 2 ^ 64 →
      (spec.pre rb ∗ ptsToUninit (sp1 + 0x60#64) 0x9a0) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } (patchExitRet qsortBody_l2) (fun _ => sp1)
        (fun _ => |==> (ptsToUninit (sp1 + 0x60#64) 0x9a0 ∗ postMem rb))
        (fun _ => ⌜False⌝)
        (fun out _ => onExit out)
        1 [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3]) :
    AbiCallOk onExit (pl.atomAddr qsortCanonId) ctx spec .sysv :=
  qsort_abiCallOk_of_body_wp hStack hStackLe hIndExtStackLe hCode hVen
    qsortBody_cert1 qsortBody_no_tpidr qsortBody_cert2 qsortBody_layout_ok
    hDataRefs hCalls hCallsIndExt hPost hBodyWp

end VerifiedLibraries.Musl
