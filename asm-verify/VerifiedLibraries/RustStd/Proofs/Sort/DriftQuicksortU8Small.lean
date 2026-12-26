/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortDefs
public import VerifiedLibraries.RustStd.Generated.Sort.DriftQuicksortU8Decomp
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortV5Helpers

/-!
# Small-Sort Path Proofs for `core::slice::sort::stable::quicksort::quicksort::<u8>`

Proves the inlined `small_sort_general_with_scratch` CFG (`len ≤ 32`, starting at block `1` of
`driftQuicksortU8_l2`):
- `len < 2`: immediate return.
- `2 ≤ len ≤ 7`: 1-element seed + left/right insertion sort + bidirectional merge.
- `8 ≤ len ≤ 15`: inline 4-element sorting networks (`blk 50`) + left/right insertion sort +
  bidirectional merge.
- `16 ≤ len ≤ 32`: two calls to `sort8_stable<u8>` (`blk 4`) + left/right insertion sort +
  bidirectional merge.

Also exports `dq8_wpBlockTerm_of_bufReaches_empty`, `dq8_bufReaches_bind`, and
`ptsToUninit_elim_u8List` for reuse in `DriftQuicksortU8Part.lean`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure VerifiedLibraries.RustStd.Pure.Driftsort
open VerifiedLibraries.RustStd.Generated.Sort.DriftQuicksortU8Decomp

/-! ## 1. Shared Tier-1 ↔ Tier-0 Bridge & Uninit Materialization Helpers -/

private theorem slotFieldsRes_of_no_fields {Prop_ : Type} (L : AtomSep.IPM.IpmLogic Prop_)
    (base : BitVec 64) (regs : RegEnv) (ps : List SlotPiece)
    (hNo : ∀ p ∈ ps, match p with | .field _ _ _ => False | _ => True) :
    slotFieldsRes L base regs ps = L.emp := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    have hp := hNo p (List.mem_cons_self ..)
    have hrest := ih (fun q hq => hNo q (List.mem_cons_of_mem _ hq))
    cases p with
    | field _ _ _ => exact hp.elim
    | kept _ _ => simpa [slotFieldsRes] using hrest
    | pad _ _ => simpa [slotFieldsRes] using hrest

private theorem planFieldsRes_empty_eq {Prop_ : Type} (L : AtomSep.IPM.IpmLogic Prop_)
    (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64) (regs : RegEnv) :
    planFieldsRes L allocas Mem2RegPlan.empty ab regs = L.emp := by
  unfold planFieldsRes allSlotPartitions
  have hGo : ∀ (xs : List (AllocaSlot × Nat)),
      (xs.map fun (d, s) => (s, (buildSlotPartition s d.size Mem2RegPlan.empty).getD [])).foldr
        (fun (s, ps) acc => L.sepConj (slotFieldsRes L (ab s) regs ps) acc) L.emp = L.emp := by
    intro xs
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨d, s⟩
      simp only [List.map_cons, List.foldr_cons, ih]
      have hPart : (buildSlotPartition s d.size Mem2RegPlan.empty).getD [] =
          if d.size = 0 then [] else [.pad 0 d.size] := by
        cases hsz : d.size with
        | zero => rfl
        | succ m => rfl
      rw [hPart]
      split
      · simp [slotFieldsRes, L.emp_sepConj]
      · simp [slotFieldsRes, L.emp_sepConj]
  exact hGo (allocas.zipIdx)

/-- Lift a call-free `BufReaches` derivation under `Mem2RegPlan.empty` directly into Tier-0
    `wpBlockTerm` with an arbitrary SL frame `F`. -/
public theorem dq8_wpBlockTerm_of_bufReaches_empty {P : MidProg} {ext : Arm64EnvCtx}
    {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {d : Nat} {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {Stop : StepOutcome → BufMem → Prop} {F : SepProp}
    {b : BlockId} {vs : List Val} {m : BufMem}
    (hReach : BufReaches (promoteFn fn Mem2RegPlan.empty) ext.symAddr ab cfg.tlsBase Stop b vs [] m)
    (hJump : ∀ nb nvs nrs m', Stop (.jump nb nvs nrs) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          fn ab post tailPost onExit nb nvs)
    (hRet : ∀ vals nrs m', Stop (.ret vals nrs) m' →
      (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ post vals) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        fn ab post tailPost onExit b vs := by
  have hEmpty : ∀ {rs : RegEnv} {b0 : BlockId} {vs0 : List Val} {m0 : BufMem},
      rs = [] →
      BufReaches (promoteFn fn Mem2RegPlan.empty) ext.symAddr ab cfg.tlsBase Stop b0 vs0 rs m0 →
      (interpBufMem arm64V4Arch.logic m0 ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          fn ab post tailPost onExit b0 vs0 := by
    intro rs b0 vs0 m0 hrs hR
    induction hR with
    | done _ _ _ _ h => exact hJump _ _ _ _ h
    | stepMid b' vs' rs' _ _ hStep hRetStop _ ih =>
      subst hrs
      have hSys : ∀ (R : SepProp) (nr : BitVec 64) (args : List Val) (k : Val → SepProp),
          (R ∗ (progArchN arm64V4Arch .erased P ext cfg onExit d).wpSyscall .erased cfg onExit nr args k) ⊢
            (progArchN arm64V4Arch .erased P ext cfg onExit d).wpSyscall .erased cfg onExit nr args
              (fun r => R ∗ k r) :=
        fun R nr args k => (HasSyscallFrame.frame_l (A := arm64V4Arch) (lm := .erased) cfg onExit) R nr args k
      have hWf0 : RegEnvWf Mem2RegPlan.empty.fields [] := ⟨rfl, fun _ _ _ h => by simp at h⟩
      have hAbs0 : AbsEnvMatches ab (entryAbsAt Mem2RegPlan.empty b').reverse vs'.reverse := by
        simpa [entryAbsAt, Mem2RegPlan.empty] using absEnvMatches_nil ab vs'.reverse
      have hBlkStep := mem2reg_blockStep_sound
        (progArchN arm64V4Arch .erased P ext cfg onExit d) ext cfg ab onExit hSys
        fn Mem2RegPlan.empty (checkMem2Reg_empty fn)
        (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg fn ab post tailPost onExit)
        post tailPost b' vs' [] hWf0 hAbs0
      have hFieldsEmp : planFieldsRes arm64V4Arch.logic fn.allocas Mem2RegPlan.empty ab [] = emp :=
        planFieldsRes_empty_eq arm64V4Arch.logic fn.allocas ab []
      change (planFieldsRes arm64V4Arch.logic fn.allocas Mem2RegPlan.empty ab [] ∗ _) ⊢ _ at hBlkStep
      rw [hFieldsEmp, emp_sepConj] at hBlkStep
      refine Entails.trans ?_ (wpBlockTerm_unfold (progArchN arm64V4Arch .erased P ext cfg onExit d)
        .erased ext cfg fn ab post tailPost onExit b' vs')
      refine Entails.trans ?_ hBlkStep
      letI : BufRawSound BufRawSem.empty (progArchN arm64V4Arch .erased P ext cfg onExit d) cfg :=
        instBufRawSoundEmpty _ _
      refine wpFuncM_of_bufFuncMReaches (progArchN arm64V4Arch .erased P ext cfg onExit d)
        ext cfg onExit hStep ?_
      rintro (⟨nb, nvs, nrs⟩ | ⟨vals, nrs⟩) m₁ hM
      · refine sepImp_intro ?_
        refine pure_sepConj_elim_right fun ⟨hWf, _⟩ => ?_
        have hnrs : nrs = [] := by
          cases nrs with
          | nil => rfl
          | cons _ _ => simp [RegEnvWf, Mem2RegPlan.empty] at hWf
        subst hnrs
        refine sepImp_intro ?_
        change (_ ∗ planFieldsRes arm64V4Arch.logic fn.allocas Mem2RegPlan.empty ab []) ⊢ _
        rw [hFieldsEmp, sepConj_emp]
        exact ih nb nvs [] m₁ hM rfl
      · refine sepImp_intro ?_
        have hF2 : planFieldsRes arm64V4Arch.logic fn.allocas Mem2RegPlan.empty ab nrs = emp :=
          planFieldsRes_empty_eq arm64V4Arch.logic fn.allocas ab nrs
        change (_ ∗ planFieldsRes arm64V4Arch.logic fn.allocas Mem2RegPlan.empty ab nrs) ⊢ _
        rw [hF2, sepConj_emp]
        exact hRet vals nrs m₁ (hRetStop vals nrs m₁ hM)
  exact hEmpty rfl hReach

/-- Sequential composition of `BufReaches` derivations. -/
public theorem dq8_bufReaches_bind {pfn : PromotedFn} {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop₁ Stop₂ : StepOutcome → BufMem → Prop}
    {b : BlockId} {vs : List Val} {rs : RegEnv} {m : BufMem}
    (h1 : BufReaches pfn symAddr ab tls Stop₁ b vs rs m)
    (hRet : ∀ vals nrs m₁, Stop₁ (.ret vals nrs) m₁ → Stop₂ (.ret vals nrs) m₁)
    (hJump : ∀ nb nvs nrs m₁, Stop₁ (.jump nb nvs nrs) m₁ →
      BufReaches pfn symAddr ab tls Stop₂ nb nvs nrs m₁) :
    BufReaches pfn symAddr ab tls Stop₂ b vs rs m := by
  induction h1 with
  | done _ _ _ _ h => exact hJump _ _ _ _ h
  | stepMid b' vs' rs' _ _ hStep hR _ ih =>
    exact BufReachesAux.stepMid b' vs' rs' _ _ hStep
      (fun vals nrs m₁ hM => hRet vals nrs m₁ (hR vals nrs m₁ hM)) ih

/-- Materialize `ptsToUninit base n` into an arbitrary `List (BitVec 8)` of length `n` under
    an `ElimUninit` goal. -/
public theorem ptsToUninit_elim_u8List {base : BitVec 64} {n : Nat} {F Q : SepProp}
    [AtomSep.IPM.ElimUninit Q]
    (h : ∀ sc : List (BitVec 8), sc.length = n →
      (ptsTo base .full (u8ListBytes sc) ∗ F) ⊢ Q) :
    (ptsToUninit base n ∗ F) ⊢ Q :=
  AtomSep.IPM.ElimUninit.elim_uninit base n F fun bs hbs => h bs hbs

@[expose] public def opsReachesLoadOrCall : List Op → Bool
  | .load _ _ :: _ => true
  | .call _ _ _ :: _ => true
  | .pure _ _ :: rest => opsReachesLoadOrCall rest
  | _ => false

private theorem elimUninit_wpOps_of_reachesLoadOrCall
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {d : Nat} {ab : AllocaId → BitVec 64} {ops : List Op} {env : List Val} {k : List Val → SepProp}
    (hOk : opsReachesLoadOrCall ops = true) :
    AtomSep.IPM.ElimUninit
      (wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit ops env k) := by
  induction ops generalizing env with
  | nil => simp [opsReachesLoadOrCall] at hOk
  | cons op rest ih =>
    cases op with
    | load w a => exact instElimUninitArm64MidWpOpsLoad ..
    | call s c aVars =>
      exact instElimUninitWpOpsProgCallN arm64V4Arch P ext cfg ab onExit d s c aVars rest env k
    | pure pop aVars =>
      have hR : opsReachesLoadOrCall rest = true := hOk
      exact @instElimUninitArm64MidWpOpsPure _ ext cfg ab onExit pop aVars rest env k (ih hR)
    | _ => simp [opsReachesLoadOrCall] at hOk

/-- Materialize `ptsToUninit uAddr uLen` while keeping the goal in `wpBlockTerm` form,
    with O(1) proof term size (no block-AST duplication). -/
public theorem dq8_wpBlockTerm_elim_uninit {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {d : Nat} {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {blkId : BlockId} {args : List Val} {uAddr : BitVec 64} {uLen : Nat} {R : SepProp}
    (hOk : (fn.blocks[blkId]?.map fun b => opsReachesLoadOrCall b.ops) = some true)
    (h : ∀ sc : List (BitVec 8), sc.length = uLen →
      (ptsTo uAddr .full (u8ListBytes sc) ∗ R) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg fn ab
          post tailPost onExit blkId args) :
    (ptsToUninit uAddr uLen ∗ R) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg fn ab
        post tailPost onExit blkId args := by
  cases hBlk : fn.blocks[blkId]? with
  | none => simp [hBlk] at hOk
  | some blk =>
    simp only [hBlk, Option.map_some, Option.some.injEq] at hOk
    have hElim := elimUninit_wpOps_of_reachesLoadOrCall (P := P) (ext := ext) (cfg := cfg)
      (onExit := onExit) (d := d) (ab := ab) (ops := blk.ops) (env := args.reverse)
      (k := fun env' => wpTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext blkId
        (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg fn ab post tailPost onExit)
        post tailPost blk.term env') hOk
    refine @wpBlockTerm_elim_uninit _ (progArchN arm64V4Arch .erased P ext cfg onExit d)
      ext cfg fn ab post tailPost onExit blkId args blk uAddr uLen R hBlk hElim fun bs hbs => ?_
    have h1 := h bs hbs
    have hStep := wpBlockTerm_eq_step (progArchN arm64V4Arch .erased P ext cfg onExit d)
      .erased ext cfg fn ab post tailPost onExit blkId args
    rw [hStep] at h1
    dsimp only [wpBlockStep] at h1
    rw [hBlk] at h1
    dsimp only at h1
    rw [(progArchN arm64V4Arch .erased P ext cfg onExit d).emitLeak_erased] at h1
    exact Entails.trans h1 (by sep_perm : (emp ∗ _) ⊢ _)

/-- Materialize `ptsToUninit uAddr uLen` at a `.call` op under `progArchN`. -/
public theorem dq8_elim_uninit_callN {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {d : Nat} {ab : AllocaId → BitVec 64} {sym : SymId} {cc : CallConvId}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {uAddr : BitVec 64} {uLen : Nat} {R : SepProp}
    (h : ∀ sc : List (BitVec 8), sc.length = uLen →
      (ptsTo uAddr .full (u8ListBytes sc) ∗ R) ⊢
        wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit
          (.call sym cc argVars :: rest) env k) :
    (ptsToUninit uAddr uLen ∗ R) ⊢
      wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit
        (.call sym cc argVars :: rest) env k :=
  (instElimUninitWpOpsProgCallN arm64V4Arch P ext cfg ab onExit d sym cc argVars rest env k).elim_uninit
    uAddr uLen R fun bs hbs => h bs hbs

/-- Direct O(1) stepping lemma for an external `sort8_stable<u8>` call (`sym = 2, cc = 15`). -/
private theorem dq8_sort8_call {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {d : Nat} {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {src dst scr : BitVec 64} {sub : List (BitVec 8)} {F : SepProp}
    (hP2 : P.fns 2 = none)
    (hSort8 : ext.calls 2 15 (V4CallSpec.ofCallSpecExact 15 3 0 (sort8StableU8Spec .full sub)))
    (hArgs : envGetList env argVars = [.int .w64 src, .int .w64 dst, .int .w64 scr])
    (hSubLen : sub.length = 8)
    (hCont : ∀ ys : List (BitVec 8), StableSortedByKey BitVec.toNat sub ys →
      (ptsTo src .full (u8ListBytes sub) ∗ ptsTo dst .full (u8ListBytes ys) ∗
       ptsToUninit scr 8 ∗ F) ⊢
        wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit
          rest env k) :
    (ptsTo src .full (u8ListBytes sub) ∗ ptsToUninit dst 8 ∗ ptsToUninit scr 8 ∗ F) ⊢
      wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit
        (.call 2 15 argVars :: rest) env k := by
  dsimp only [wpOps, wpOp]
  rw [hArgs]
  let sp := V4CallSpec.ofCallSpecExact 15 3 0 (sort8StableU8Spec .full sub)
  refine Entails.trans ?_ (arm64V4Arch.logic.sepExistsT_intro _ sp)
  have hCall : ∀ args : List Val, sp.pre args ⊢
      wpProgCallN arm64V4Arch .erased P ext cfg onExit d 2 15 args (sp.post args) := fun args =>
    wpProgCallN_ext (A := arm64V4Arch) hP2 hSort8 (F := emp)
      (by change sp.pre args ⊢ sp.pre args ∗ emp; rw [sepConj_emp]; exact Entails.rfl)
      (fun _ => by change sp.post args _ ∗ emp ⊢ sp.post args _; rw [sepConj_emp]; exact Entails.rfl)
  refine Entails.trans (by sep_perm : _ ⊢
    emp ∗ (ptsTo src .full (u8ListBytes sub) ∗ ptsToUninit dst 8 ∗ ptsToUninit scr 8) ∗ F) ?_
  refine sepConj_mono (pure_intro hCall) (sepConj_mono ?_ ?_)
  · dsimp only [sp, V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, sort8StableU8Spec,
      CallSpec.fn3_void, CallSpec.fn3, CallSpec.a64, List.map, matchGprList]
    refine Entails.trans (by sep_perm : _ ⊢
      emp ∗ (ptsTo src .full (u8ListBytes sub) ∗ ptsToUninit dst 8 ∗ ptsToUninit scr 8)) ?_
    exact sepConj_mono (pure_intro hSubLen) Entails.rfl
  · refine arm64V4Arch.logic.sepForallT_intro fun rets => sepImp_intro ?_
    cases rets with
    | cons r rs =>
      dsimp only [sp, V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, sort8StableU8Spec,
        CallSpec.fn3_void, CallSpec.fn3, CallSpec.a64, List.map, matchGprList]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ F) (pure_sepConj_elim_left False.elim)
    | nil =>
      dsimp only [sp, V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, sort8StableU8Spec,
        CallSpec.fn3_void, CallSpec.fn3, CallSpec.a64, List.map, matchGprList]
      refine Entails.trans (by sep_perm : _ ⊢
        (∃ₛ ys : List (BitVec 8),
          ⌜StableSortedByKey BitVec.toNat sub ys⌝ ∗
          ptsTo src .full (u8ListBytes sub) ∗
          ptsTo dst .full (u8ListBytes ys) ∗
          ptsToUninit scr 8) ∗ F) ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun ys => ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜StableSortedByKey BitVec.toNat sub ys⌝ ∗
        (ptsTo src .full (u8ListBytes sub) ∗ ptsTo dst .full (u8ListBytes ys) ∗
         ptsToUninit scr 8 ∗ F)) ?_
      exact pure_sepConj_elim_left fun hSt => hCont ys hSt

/-! ## 2. Pure Helpers for `u8` Small Sort -/

private abbrev dq8Pfn : PromotedFn := promoteFn driftQuicksortU8_l2 Mem2RegPlan.empty

private theorem bv8_zext32_toNat (a : BitVec 8) :
    (BitVec.setWidth 32 a).toNat = a.toNat := by
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide))

private theorem bv8_zext64_toNat (a : BitVec 8) :
    (BitVec.setWidth 64 a).toNat = a.toNat := by
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide))

private theorem bv8_zext32_lt_iff (a b : BitVec 8) :
    BitVec.setWidth 32 a < BitVec.setWidth 32 b ↔ a.toNat < b.toNat := by
  rw [BitVec.lt_def, bv8_zext32_toNat, bv8_zext32_toNat]

private theorem bv8_zext32_le_iff (a b : BitVec 8) :
    BitVec.setWidth 32 a ≤ BitVec.setWidth 32 b ↔ a.toNat ≤ b.toNat := by
  rw [BitVec.le_def, bv8_zext32_toNat, bv8_zext32_toNat]

private theorem bv8_zext64_trunc8 (a : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 a) = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, bv8_zext64_toNat]
  exact Nat.mod_eq_of_lt a.isLt

private theorem bv8_zext32_trunc8 (a : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 32 a) = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, bv8_zext32_toNat]
  exact Nat.mod_eq_of_lt a.isLt

private theorem bv8_zext64_trunc32 (a : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 a) = BitVec.zeroExtend 32 a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, bv8_zext64_toNat, bv8_zext32_toNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide))

private theorem bv64_add_neg1 (base : BitVec 64) {i : Nat} (hi : 1 ≤ i) :
    (base + BitVec.ofNat 64 i) + 0xffffffffffffffff#64 = base + BitVec.ofNat 64 (i - 1) := by
  have h1 : BitVec.ofNat 64 i = BitVec.ofNat 64 (i - 1) + 1#64 := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [h1, BitVec.add_assoc, BitVec.add_assoc]
  have h0 : (1#64 : BitVec 64) + 0xffffffffffffffff#64 = 0#64 := by decide
  rw [h0, BitVec.add_zero]

private theorem bv64_add_neg2 (base : BitVec 64) {i : Nat} (hi : 2 ≤ i) :
    (base + BitVec.ofNat 64 i) + 0xfffffffffffffffe#64 = base + BitVec.ofNat 64 (i - 2) := by
  have h1 : BitVec.ofNat 64 i = BitVec.ofNat 64 (i - 2) + 2#64 := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [h1, BitVec.add_assoc, BitVec.add_assoc]
  have h0 : (2#64 : BitVec 64) + 0xfffffffffffffffe#64 = 0#64 := by decide
  rw [h0, BitVec.add_zero]

/-! ## 3. Left Insertion Sort (`blk 52` → `blk 62`) -/

/-- Helper: setting index `j` of a list `sc` (where `j < mid`) preserves `sc.drop mid`. -/
private theorem list_drop_set_of_lt {α : Type} (sc : List α) {j mid : Nat} (v : α) (h : j < mid) :
    (sc.set j v).drop mid = sc.drop mid :=
  drift_list_drop_set_lt sc j mid v h

/-- Helper: inserting `v` at position `j ≤ i` after shifting `pref[j..i)` right by 1 inside
    `sc` (with `pref = sc.take i`) produces `insertSorted` in `take (i + 1)`. -/
private theorem sc_insert_at_take {sc pref : List (BitVec 8)} {i j : Nat} {v : BitVec 8}
    (hi : i < sc.length) (hprefLen : pref.length = i) (hj : j ≤ i)
    (hLeft : sc.take j = pref.take j)
    (hRight : (sc.drop (j + 1)).take (i - j) = pref.drop j) :
    (sc.set j v).take (i + 1) = pref.take j ++ v :: pref.drop j := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop, hprefLen]; omega
  · intro k hk1 hk2
    rw [List.getElem_take, List.getElem_set]
    by_cases hkj : k = j
    · subst hkj
      simp only [↓reduceIte]
      have hlenT : (pref.take k).length = k := by rw [List.length_take]; omega
      rw [List.getElem_append_right (by omega)]
      simp [hlenT]
    · simp only [Ne.symm hkj, ↓reduceIte]
      by_cases hlt : k < j
      · have hlenT : (pref.take j).length = j := by rw [List.length_take]; omega
        rw [List.getElem_append_left (by omega)]
        have h1 : (sc.take j)[k]'(by rw [List.length_take]; omega) =
            (pref.take j)[k]'(by rw [List.length_take]; omega) := by
          simp only [hLeft]
        simpa [List.getElem_take] using h1
      · have hgt : j < k := by omega
        have hkLt : k < i + 1 := by simp only [List.length_take, List.length_set] at hk1; omega
        have hlenT : (pref.take j).length = j := by rw [List.length_take]; omega
        rw [List.getElem_append_right (by omega)]
        have hsub : k - (pref.take j).length = (k - j - 1) + 1 := by omega
        have hstep : (v :: pref.drop j)[k - (pref.take j).length]'(by simp [hprefLen, hlenT]; omega) =
            (pref.drop j)[k - j - 1]'(by rw [List.length_drop]; omega) := by
          simp only [hsub, List.getElem_cons_succ]
        rw [hstep]
        have hkR : k - j - 1 < ((sc.drop (j + 1)).take (i - j)).length := by
          rw [List.length_take, List.length_drop]; omega
        have h1 : ((sc.drop (j + 1)).take (i - j))[k - j - 1]'hkR =
            (pref.drop j)[k - j - 1]'(by rw [List.length_drop]; omega) := by
          simp only [hRight]
        simp only [List.getElem_take, List.getElem_drop] at h1
        calc sc[k] = sc[j + 1 + (k - j - 1)]'(by omega) := by congr 1; omega
          _ = pref[j + (k - j - 1)]'(by omega) := h1
          _ = (pref.drop j)[k - j - 1]'(by rw [List.length_drop]; omega) := by
                rw [List.getElem_drop]

/-- Pure `BufReaches` proof for the left insertion-sort loop (`blk 52` → `blk 62`). -/
private theorem dq8_small_left_insert_buf
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr scPtr : BitVec 64) (xs sc0 : List (BitVec 8)) (initLen : Nat)
    (hLenLo : 2 ≤ xs.length) (hLenHi : xs.length ≤ 32)
    (hScLen : xs.length ≤ sc0.length) (hScBound : sc0.length ≤ 2 ^ 63)
    (hInitPos : 1 ≤ initLen) (hInitLe : initLen ≤ xs.length / 2)
    (hInitSorted : StableSortedByKey BitVec.toNat (xs.take initLen) (sc0.take initLen)) :
    let mid := xs.length / 2
    BufReaches dq8Pfn symAddr ab tls
      (fun out m' => ∃ sc1 : List (BitVec 8),
        sc1.length = sc0.length ∧
        sc1.drop mid = sc0.drop mid ∧
        StableSortedByKey BitVec.toNat (xs.take mid) (sc1.take mid) ∧
        out = .jump 62 [.int .w64 (BitVec.ofNat 64 initLen),
          .int .w64 (BitVec.ofNat 64 (xs.length - mid)),
          .int .w64 scPtr, .int .w64 ptr,
          .int .w64 (BitVec.ofNat 64 xs.length),
          .int .w64 (BitVec.ofNat 64 mid)] [] ∧
        m' = [BufCell.init ptr .full (u8ListBytes xs),
              BufCell.init scPtr .full (u8ListBytes sc1)])
      52 [.int .w64 (BitVec.ofNat 64 initLen), .int .w64 scPtr, .int .w64 ptr,
          .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 (BitVec.ofNat 64 mid)] []
      [BufCell.init ptr .full (u8ListBytes xs),
       BufCell.init scPtr .full (u8ListBytes sc0)] := by
  intro mid
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ sc1 : List (BitVec 8),
      sc1.length = sc0.length ∧ sc1.drop mid = sc0.drop mid ∧
      StableSortedByKey BitVec.toNat (xs.take mid) (sc1.take mid) ∧
      out = .jump 62 [.int .w64 (BitVec.ofNat 64 initLen),
        .int .w64 (BitVec.ofNat 64 (xs.length - mid)),
        .int .w64 scPtr, .int .w64 ptr,
        .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 (BitVec.ofNat 64 mid)] [] ∧
      m' = [BufCell.init ptr .full (u8ListBytes xs), BufCell.init scPtr .full (u8ListBytes sc1)]
  show BufReaches dq8Pfn symAddr ab tls Stop _ _ _ _
  buf_enter; buf_pure 2; buf_branch
  · rename_i hGe
    have hEq : initLen = mid := by
      simp only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat] at hGe
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hGe; omega
    have hSub : BitVec.ofNat 64 xs.length - BitVec.ofNat 64 mid = BitVec.ofNat 64 (xs.length - mid) := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [hSub]; exact BufReachesAux.done _ _ _ _ ⟨sc0, rfl, rfl, hEq ▸ hInitSorted, rfl, rfl⟩
  · rename_i hGe
    have hInitLt : initLen < mid := by
      simp only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat] at hGe
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hGe; omega
    have hSub : BitVec.ofNat 64 xs.length - BitVec.ofNat 64 mid = BitVec.ofNat 64 (xs.length - mid) := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [hSub]; buf_enter; buf_pure 2; buf_br
    have hLoop : ∀ (rem i : Nat) (sc : List (BitVec 8)),
        rem = mid - i → initLen ≤ i → i < mid →
        sc.length = sc0.length → sc.drop mid = sc0.drop mid →
        StableSortedByKey BitVec.toNat (xs.take i) (sc.take i) →
        BufReaches dq8Pfn symAddr ab tls Stop
          57 [.int .w64 (BitVec.ofNat 64 i), .int .w64 (BitVec.ofNat 64 initLen),
              .int .w64 (BitVec.ofNat 64 (xs.length - mid)),
              .int .w64 scPtr, .int .w64 ptr,
              .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 (BitVec.ofNat 64 mid)] []
          [BufCell.init ptr .full (u8ListBytes xs), BufCell.init scPtr .full (u8ListBytes sc)] := by
      intro rem; induction rem with
      | zero => intro i _ hrem _ hi; omega
      | succ rem' ih =>
        intro i sc hrem hiLo hiMid hScL hScDrop hSt
        have hiXs : i < xs.length := by omega
        have hiSc : i < sc.length := by omega
        have himSc : i - 1 < sc.length := by omega
        buf_enter; buf_pure 2
        buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs rfl hiXs (by omega)
        buf_pure 3
        buf_load 1; · exact bufCell_read_u8List_addr scPtr _ .full sc (bv64_add_neg1 scPtr (by omega)) himSc (by omega)
        buf_pure 1
        buf_store 1; · exact bufCell_write_u8List_addr scPtr _ sc xs[i] rfl hiSc (by omega)
        buf_pure 3
        have hStep56 : ∀ (scNext : List (BitVec 8)),
            scNext.length = sc0.length → scNext.drop mid = sc0.drop mid →
            StableSortedByKey BitVec.toNat (xs.take (i + 1)) (scNext.take (i + 1)) →
            BufReaches dq8Pfn symAddr ab tls Stop
              56 [.int .w64 (BitVec.ofNat 64 i), .int .w64 (BitVec.ofNat 64 initLen),
                  .int .w64 (BitVec.ofNat 64 (xs.length - mid)),
                  .int .w64 scPtr, .int .w64 ptr,
                  .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 (BitVec.ofNat 64 mid)] []
              [BufCell.init ptr .full (u8ListBytes xs), BufCell.init scPtr .full (u8ListBytes scNext)] := by
          intro scNext hL hD hS; buf_enter; buf_pure 3
          have hAdd1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by apply BitVec.eq_of_toNat_eq; simp
          rw [hAdd1]; buf_branch
          · rename_i hEq
            have hiEq : i + 1 = mid := by
              simp only [beq_iff_eq] at hEq; have := congrArg BitVec.toNat hEq
              simp only [BitVec.toNat_ofNat] at this
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; exact this
            exact BufReachesAux.done _ _ _ _ ⟨scNext, hL, hD, hiEq ▸ hS, rfl, rfl⟩
          · rename_i hNe
            have hiNe : i + 1 ≠ mid := fun h => hNe (by simp [h])
            exact ih (i + 1) scNext (by omega) (by omega) (by omega) hL hD hS
        buf_branch
        · rename_i hGe
          have hLeNat : sc[i - 1].toNat ≤ xs[i].toNat := by
            simp only [BitVec.ule_iff_le, bv8_zext32_le_iff] at hGe; exact hGe
          refine hStep56 (sc.set i xs[i]) (by simp [hScL])
            (by rw [list_drop_set_of_lt sc xs[i] (by omega), hScDrop]) ?_
          rw [List.take_succ_eq_append_getElem hiXs, drift_list_take_set_eq_append sc i xs[i] hiSc]
          have hPrefLen : (sc.take i).length = i := by rw [List.length_take]; omega
          have hIns := stableSortedByKey_insert_split (key := BitVec.toNat)
            (xs := xs.take i) (ys := sc.take i) xs[i] i hSt (by omega)
            (Or.inr fun _ => by simp [List.getElem_take]; exact hLeNat) (fun _ _ _ => by omega)
          simpa [List.take_of_length_le (Nat.le_of_eq hPrefLen),
            List.drop_of_length_le (Nat.le_of_eq hPrefLen)] using hIns
        · rename_i hLt
          have hLtNat : xs[i].toNat < sc[i - 1].toNat := by
            simp only [BitVec.ule_iff_le, bv8_zext32_le_iff] at hLt; omega
          buf_enter; buf_pure 2; buf_br
          have hInner : ∀ (j : Nat) (scCur : List (BitVec 8)) (prevVal : BitVec 8)
              (_ : 1 ≤ j) (_ : j ≤ i),
              scCur.length = sc0.length → scCur.drop mid = sc0.drop mid →
              scCur.take j = (sc.take i).take j →
              (scCur.drop (j + 1)).take (i - j) = (sc.take i).drop j →
              prevVal = sc[j - 1]'(by omega) → xs[i].toNat < prevVal.toNat →
              (∀ k (hk : k < i), j ≤ k → xs[i].toNat < ((sc.take i)[k]'(by rw [List.length_take]; omega)).toNat) →
              BufReaches dq8Pfn symAddr ab tls Stop
                59 [.int .w64 (BitVec.ofNat 64 i), .int .w64 (BitVec.ofNat 64 initLen),
                    .int .w64 (BitVec.ofNat 64 (xs.length - mid)),
                    .int .w64 (BitVec.zeroExtend 64 xs[i]), .int .w64 (BitVec.zeroExtend 64 prevVal),
                    .int .w64 (BitVec.ofNat 64 j), .int .w64 scPtr, .int .w64 ptr,
                    .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 (BitVec.ofNat 64 mid)] []
                [BufCell.init ptr .full (u8ListBytes xs), BufCell.init scPtr .full (u8ListBytes scCur)] := by
            intro j; induction j with
            | zero => intro _ _ h1; omega
            | succ jm ihJ =>
              intro scCur prevVal _ hle hCurL hCurD hCurTake hCurDrop hPrev hLtPrev hAllGt
              have hjmSc : jm + 1 < scCur.length := by omega
              buf_enter; buf_pure 5
              buf_store 1; · exact bufCell_write_u8List_addr scPtr _ scCur prevVal rfl hjmSc (by omega)
              have hSub1 : BitVec.ofNat 64 (jm + 1) - 1#64 = BitVec.ofNat 64 jm := by
                apply BitVec.eq_of_toNat_eq; simp; omega
              rw [hSub1]
              let scShift := scCur.set (jm + 1) prevVal
              have hShiftL : scShift.length = sc0.length := by simp [scShift, hCurL]
              have hShiftD : scShift.drop mid = sc0.drop mid := by
                rw [list_drop_set_of_lt scCur prevVal (by omega), hCurD]
              have hShiftTake : scShift.take jm = (sc.take i).take jm := by
                have h1 : scShift.take (jm + 1) = (sc.take i).take (jm + 1) := by
                  rw [drift_list_take_set_ge scCur (jm + 1) (jm + 1) prevVal (Nat.le_refl _)]; exact hCurTake
                have h2 := congrArg (List.take jm) h1
                rw [List.take_take, List.take_take, Nat.min_eq_left (Nat.le_succ jm)] at h2; exact h2
              have hShiftDrop : (scShift.drop (jm + 1)).take (i - jm) = (sc.take i).drop jm := by
                have hcons : (scShift.drop (jm + 1)).take (i - jm) =
                    prevVal :: (scCur.drop (jm + 2)).take (i - (jm + 1)) := by
                  rw [drift_list_drop_set_eq_cons scCur (jm + 1) prevVal hjmSc]
                  have hne : i - jm = (i - (jm + 1)) + 1 := by omega
                  rw [hne, List.take_succ_cons]
                rw [hcons, hCurDrop, hPrev]
                have hjmLt : jm < (sc.take i).length := by rw [List.length_take]; omega
                rw [List.drop_eq_getElem_cons hjmLt]; simp [List.getElem_take]
              have hAllGt' : ∀ k (hk : k < i), jm ≤ k →
                  xs[i].toNat < ((sc.take i)[k]'(by rw [List.length_take]; omega)).toNat := by
                intro k hk hge; by_cases hkeq : k = jm
                · subst hkeq; simp [List.getElem_take]; exact hPrev ▸ hLtPrev
                · exact hAllGt k hk (by omega)
              buf_branch
              · rename_i hEq1
                have hjm0 : jm = 0 := by
                  simp only [beq_iff_eq] at hEq1; have := congrArg BitVec.toNat hEq1
                  simp only [BitVec.toNat_ofNat] at this
                  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
                subst hjm0; buf_enter; buf_pure 2; buf_br; buf_enter; buf_pure 1
                buf_store 1; · exact bufCell_write_u8List_addr scPtr scPtr scShift xs[i] (i := 0) (by simp) (by omega) (by omega)
                buf_br
                refine hStep56 (scShift.set 0 xs[i]) (by simp [hShiftL])
                  (by rw [list_drop_set_of_lt scShift xs[i] (by omega), hShiftD]) ?_
                rw [List.take_succ_eq_append_getElem hiXs,
                  sc_insert_at_take (pref := sc.take i) (by omega) (by rw [List.length_take]; omega)
                    (by omega) hShiftTake hShiftDrop]
                exact stableSortedByKey_insert_split xs[i] 0 hSt (by rw [List.length_take]; omega)
                  (Or.inl rfl) (fun k hk _ => hAllGt' k (by rw [List.length_take] at hk; omega) (by omega))
              · rename_i hNe1
                have hjmPos : 1 ≤ jm := by
                  rcases Nat.eq_zero_or_pos jm with rfl | hpos
                  · exfalso; apply hNe1; simp
                  · exact hpos
                buf_enter; buf_pure 5
                have hIdxPrev : scShift[jm - 1]'(by omega) = sc[jm - 1]'(by omega) := by
                  have h1 : (scShift.take jm)[jm - 1]'(by rw [List.length_take]; omega) =
                      ((sc.take i).take jm)[jm - 1]'(by rw [List.length_take, List.length_take]; omega) := by
                    simp [hShiftTake]
                  simpa [List.getElem_take] using h1
                buf_load 1
                · exact bufCell_read_u8List_addr scPtr _ .full scShift
                    (bv64_add_neg2 scPtr (i := jm + 1) (by omega)) (by omega) (by omega)
                buf_pure 4; buf_branch
                · rename_i hLtNext
                  have hJmSub : jm + 1 - 2 = jm - 1 := by omega
                  simp only [hJmSub, hIdxPrev] at hLtNext ⊢
                  have hLtNextNat : xs[i].toNat < (sc[jm - 1]'(by omega)).toNat := by
                    simp only [BitVec.ult_iff_lt, bv8_zext64_trunc32, bv8_zext32_lt_iff] at hLtNext; exact hLtNext
                  exact ihJ scShift (sc[jm - 1]'(by omega)) hjmPos (by omega)
                    hShiftL hShiftD hShiftTake hShiftDrop rfl hLtNextNat hAllGt'
                · rename_i hGeNext
                  have hJmSub : jm + 1 - 2 = jm - 1 := by omega
                  simp only [hJmSub, hIdxPrev] at hGeNext
                  have hGeNextNat : (sc[jm - 1]'(by omega)).toNat ≤ xs[i].toNat := by
                    simp only [BitVec.ult_iff_lt, bv8_zext64_trunc32, bv8_zext32_lt_iff] at hGeNext; omega
                  buf_enter; buf_pure 1; buf_br; buf_enter; buf_pure 1
                  buf_store 1; · exact bufCell_write_u8List_addr scPtr _ scShift xs[i] rfl (by omega) (by omega)
                  buf_br
                  refine hStep56 (scShift.set jm xs[i]) (by simp [hShiftL])
                    (by rw [list_drop_set_of_lt scShift xs[i] (by omega), hShiftD]) ?_
                  rw [List.take_succ_eq_append_getElem hiXs,
                    sc_insert_at_take (pref := sc.take i) (by omega) (by rw [List.length_take]; omega)
                      (by omega) hShiftTake hShiftDrop]
                  exact stableSortedByKey_insert_split xs[i] jm hSt (by rw [List.length_take]; omega)
                    (Or.inr fun _ => by simp [List.getElem_take]; exact hGeNextNat)
                    (fun k hk hge => hAllGt' k (by rw [List.length_take] at hk; omega) hge)
          exact hInner i (sc.set i xs[i]) sc[i - 1] (by omega) (Nat.le_refl i)
            (by simp [hScL]) (by rw [list_drop_set_of_lt sc xs[i] (by omega), hScDrop])
            (by rw [drift_list_take_set_ge sc i i xs[i] (Nat.le_refl i)]; simp [List.take_take])
            (by simp) rfl hLtNat (fun _ _ _ => by omega)
    exact hLoop (mid - initLen) initLen sc0 rfl (Nat.le_refl _) hInitLt rfl rfl hInitSorted

/-! ## 4. Right Insertion Sort (`blk 62` → `blk 72`) -/

private theorem bv64_add_add_ofNat (base : BitVec 64) (a b : Nat) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp

private theorem bv64_sub1_add1 (a : BitVec 64) : (a - 1#64) + 1#64 = a := by
  rw [BitVec.sub_add_cancel]

private theorem bv64_add_ofNat_sub1 (base : BitVec 64) {k : Nat} (hk : 1 ≤ k) :
    (base + BitVec.ofNat 64 k) - 1#64 = base + BitVec.ofNat 64 (k - 1) := by
  have h1 : BitVec.ofNat 64 k = BitVec.ofNat 64 (k - 1) + 1#64 := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [h1, ← BitVec.add_assoc, BitVec.add_sub_cancel]

private theorem list_drop_set_ge {α : Type} (sc : List α) {mid k : Nat} (v : α) (h : mid ≤ k) :
    (sc.set k v).drop mid = (sc.drop mid).set (k - mid) v := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    rw [List.getElem_drop, List.getElem_set, List.getElem_set]
    by_cases heq : k = mid + i
    · have h2 : k - mid = i := by omega
      simp only [heq, ↓reduceIte, Nat.add_sub_cancel_left]
    · have h2 : k - mid ≠ i := by omega
      simp only [heq, h2, ↓reduceIte, List.getElem_drop]

/-- Pure `BufReaches` proof for the right insertion-sort loop (`blk 62` → `blk 72`). -/
private theorem dq8_small_right_insert_buf
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr scPtr : BitVec 64) (xs sc0 : List (BitVec 8)) (initLen : Nat)
    (hLenLo : 2 ≤ xs.length) (hLenHi : xs.length ≤ 32)
    (hScLen : xs.length ≤ sc0.length) (hScBound : sc0.length ≤ 2 ^ 63)
    (hInitPos : 1 ≤ initLen) (hInitLe : initLen ≤ xs.length - xs.length / 2)
    (hInitSorted : StableSortedByKey BitVec.toNat
      ((xs.drop (xs.length / 2)).take initLen) ((sc0.drop (xs.length / 2)).take initLen)) :
    let mid := xs.length / 2
    let rLen := xs.length - mid
    BufReaches dq8Pfn symAddr ab tls
      (fun out m' => ∃ sc1 : List (BitVec 8),
        sc1.length = sc0.length ∧
        sc1.take mid = sc0.take mid ∧
        StableSortedByKey BitVec.toNat (xs.drop mid) ((sc1.drop mid).take rLen) ∧
        out = .jump 72 [.int .w64 (scPtr + BitVec.ofNat 64 mid),
          .int .w64 scPtr, .int .w64 ptr,
          .int .w64 (BitVec.ofNat 64 xs.length),
          .int .w64 (BitVec.ofNat 64 mid)] [] ∧
        m' = [BufCell.init ptr .full (u8ListBytes xs),
              BufCell.init scPtr .full (u8ListBytes sc1)])
      62 [.int .w64 (BitVec.ofNat 64 initLen), .int .w64 (BitVec.ofNat 64 rLen),
          .int .w64 scPtr, .int .w64 ptr,
          .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 (BitVec.ofNat 64 mid)] []
      [BufCell.init ptr .full (u8ListBytes xs),
       BufCell.init scPtr .full (u8ListBytes sc0)] := by
  intro mid rLen
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ sc1 : List (BitVec 8),
      sc1.length = sc0.length ∧ sc1.take mid = sc0.take mid ∧
      StableSortedByKey BitVec.toNat (xs.drop mid) ((sc1.drop mid).take rLen) ∧
      out = .jump 72 [.int .w64 (scPtr + BitVec.ofNat 64 mid),
        .int .w64 scPtr, .int .w64 ptr,
        .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 (BitVec.ofNat 64 mid)] [] ∧
      m' = [BufCell.init ptr .full (u8ListBytes xs), BufCell.init scPtr .full (u8ListBytes sc1)]
  show BufReaches dq8Pfn symAddr ab tls Stop _ _ _ _
  buf_enter; buf_pure 2; buf_branch
  · rename_i hGe
    have hEq : initLen = rLen := by
      simp only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat] at hGe
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hGe; omega
    have hTakeAll : (xs.drop mid).take rLen = xs.drop mid :=
      List.take_of_length_le (by simp [rLen])
    exact BufReachesAux.done _ _ _ _ ⟨sc0, rfl, rfl, by rw [← hTakeAll, ← hEq]; exact hInitSorted, rfl, rfl⟩
  · rename_i hGe
    have hInitLt : initLen < rLen := by
      simp only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat] at hGe
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hGe; omega
    buf_enter; buf_pure 5; buf_br
    have hAddIM : BitVec.ofNat 64 initLen + BitVec.ofNat 64 mid = BitVec.ofNat 64 (mid + initLen) := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    have hSubI1 : BitVec.ofNat 64 initLen - 1#64 = BitVec.ofNat 64 (initLen - 1) := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [hAddIM, hSubI1]
    have hLoop : ∀ (rem i : Nat) (sc : List (BitVec 8)),
        rem = rLen - i → initLen ≤ i → i < rLen →
        sc.length = sc0.length → sc.take mid = sc0.take mid →
        StableSortedByKey BitVec.toNat ((xs.drop mid).take i) ((sc.drop mid).take i) →
        BufReaches dq8Pfn symAddr ab tls Stop
          67 [.int .w64 (scPtr + BitVec.ofNat 64 mid), .int .w64 (BitVec.ofNat 64 i),
              .int .w64 (BitVec.ofNat 64 rLen), .int .w64 (ptr + BitVec.ofNat 64 mid),
              .int .w64 (BitVec.ofNat 64 (i - 1)), .int .w64 (scPtr + BitVec.ofNat 64 (mid + i)),
              .int .w64 scPtr, .int .w64 ptr,
              .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 (BitVec.ofNat 64 mid)] []
          [BufCell.init ptr .full (u8ListBytes xs), BufCell.init scPtr .full (u8ListBytes sc)] := by
      intro rem; induction rem with
      | zero => intro i _ hrem _ hi; omega
      | succ rem' ih =>
        intro i sc hrem hiLo hiRLen hScL hScTake hSt
        have hiXs : mid + i < xs.length := by omega
        have hiSc : mid + i < sc.length := by omega
        have himSc : mid + i - 1 < sc.length := by omega
        buf_enter; buf_pure 2
        buf_load 0
        · exact bufCell_read_u8List_addr ptr _ .full xs (bv64_add_add_ofNat ptr mid i) hiXs (by omega)
        buf_pure 3
        buf_load 1
        · exact bufCell_read_u8List_addr scPtr _ .full sc
            (by rw [bv64_add_add_ofNat scPtr mid i, bv64_add_neg1 scPtr (by omega)]) himSc (by omega)
        buf_pure 1
        buf_store 1
        · exact bufCell_write_u8List_addr scPtr _ sc xs[mid + i] (bv64_add_add_ofNat scPtr mid i) hiSc (by omega)
        buf_pure 3
        have hStep66 : ∀ (scNext : List (BitVec 8)),
            scNext.length = sc0.length → scNext.take mid = sc0.take mid →
            StableSortedByKey BitVec.toNat ((xs.drop mid).take (i + 1)) ((scNext.drop mid).take (i + 1)) →
            BufReaches dq8Pfn symAddr ab tls Stop
              66 [.int .w64 (scPtr + BitVec.ofNat 64 mid), .int .w64 (BitVec.ofNat 64 i),
                  .int .w64 (BitVec.ofNat 64 rLen), .int .w64 (ptr + BitVec.ofNat 64 mid),
                  .int .w64 (BitVec.ofNat 64 (i - 1)), .int .w64 (scPtr + BitVec.ofNat 64 (mid + i)),
                  .int .w64 scPtr, .int .w64 ptr,
                  .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 (BitVec.ofNat 64 mid)] []
              [BufCell.init ptr .full (u8ListBytes xs), BufCell.init scPtr .full (u8ListBytes scNext)] := by
          intro scNext hL hT hS; buf_enter; buf_pure 7
          have hI1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by apply BitVec.eq_of_toNat_eq; simp
          have hIm1 : BitVec.ofNat 64 (i - 1) + 1#64 = BitVec.ofNat 64 i := by apply BitVec.eq_of_toNat_eq; simp; omega
          have hMI1 : (scPtr + BitVec.ofNat 64 (mid + i)) + 1#64 = scPtr + BitVec.ofNat 64 (mid + (i + 1)) := by
            rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
          rw [hI1, hIm1, hMI1]; buf_branch
          · rename_i hEq
            have hiEq : i + 1 = rLen := by
              simp only [beq_iff_eq] at hEq; have := congrArg BitVec.toNat hEq
              simp only [BitVec.toNat_ofNat] at this
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; exact this
            have hTakeAll : (xs.drop mid).take rLen = xs.drop mid := List.take_of_length_le (by simp [rLen])
            exact BufReachesAux.done _ _ _ _ ⟨scNext, hL, hT, by rw [← hTakeAll, ← hiEq]; exact hS, rfl, rfl⟩
          · rename_i hNe
            have hiNe : i + 1 ≠ rLen := fun h => hNe (by simp [h])
            exact ih (i + 1) scNext (by omega) (by omega) (by omega) hL hT hS
        have hXsDropI : (xs.drop mid)[i]'(by rw [List.length_drop]; omega) = xs[mid + i] := by
          rw [List.getElem_drop]
        have hScDropIm : (sc.drop mid)[i - 1]'(by rw [List.length_drop]; omega) = sc[mid + i - 1] := by
          rw [List.getElem_drop]; congr 1; omega
        buf_branch
        · rename_i hGe
          have hLeNat : sc[mid + i - 1].toNat ≤ xs[mid + i].toNat := by
            simp only [BitVec.ule_iff_le, bv8_zext32_le_iff] at hGe; exact hGe
          refine hStep66 (sc.set (mid + i) xs[mid + i]) (by simp [hScL])
            (by rw [drift_list_take_set_ge sc (mid + i) mid xs[mid + i] (by omega), hScTake]) ?_
          rw [list_drop_set_ge sc xs[mid + i] (by omega)]
          have hSubMid : mid + i - mid = i := by omega
          rw [hSubMid, List.take_succ_eq_append_getElem (by rw [List.length_drop]; omega),
            hXsDropI, drift_list_take_set_eq_append (sc.drop mid) i xs[mid + i] (by rw [List.length_drop]; omega)]
          have hPrefLen : ((sc.drop mid).take i).length = i := by rw [List.length_take, List.length_drop]; omega
          have hIns := stableSortedByKey_insert_split (key := BitVec.toNat)
            (xs := (xs.drop mid).take i) (ys := (sc.drop mid).take i) xs[mid + i] i hSt (by omega)
            (Or.inr fun _ => by simp [List.getElem_take, hScDropIm]; exact hLeNat) (fun _ _ _ => by omega)
          simpa [List.take_of_length_le (Nat.le_of_eq hPrefLen),
            List.drop_of_length_le (Nat.le_of_eq hPrefLen)] using hIns
        · rename_i hLt
          have hLtNat : xs[mid + i].toNat < sc[mid + i - 1].toNat := by
            simp only [BitVec.ule_iff_le, bv8_zext32_le_iff] at hLt; omega
          buf_enter; buf_pure 4; buf_br
          let scR := sc.drop mid
          have hInner : ∀ (j : Nat) (scCur : List (BitVec 8)) (prevVal : BitVec 8)
              (_ : 1 ≤ j) (_ : j ≤ i),
              scCur.length = sc0.length → scCur.take mid = sc0.take mid →
              (scCur.drop mid).take j = (scR.take i).take j →
              ((scCur.drop mid).drop (j + 1)).take (i - j) = (scR.take i).drop j →
              prevVal = sc[mid + j - 1]'(by omega) → xs[mid + i].toNat < prevVal.toNat →
              (∀ k (hk : k < i), j ≤ k → xs[mid + i].toNat < ((scR.take i)[k]'(by simp [scR]; omega)).toNat) →
              BufReaches dq8Pfn symAddr ab tls Stop
                69 [.int .w64 (scPtr + BitVec.ofNat 64 mid), .int .w64 (BitVec.ofNat 64 i),
                    .int .w64 (BitVec.ofNat 64 rLen), .int .w64 (ptr + BitVec.ofNat 64 mid),
                    .int .w64 (BitVec.ofNat 64 (i - 1)), .int .w64 (scPtr + BitVec.ofNat 64 (mid + i)),
                    .int .w64 (BitVec.zeroExtend 64 xs[mid + i]), .int .w64 (BitVec.zeroExtend 64 prevVal),
                    .int .w64 (scPtr + BitVec.ofNat 64 (mid + j)), .int .w64 (BitVec.ofNat 64 (j - 1)),
                    .int .w64 scPtr, .int .w64 ptr,
                    .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 (BitVec.ofNat 64 mid)] []
                [BufCell.init ptr .full (u8ListBytes xs), BufCell.init scPtr .full (u8ListBytes scCur)] := by
            intro j; induction j with
            | zero => intro _ _ h1; omega
            | succ jm ihJ =>
              intro scCur prevVal _ hle hCurL hCurT hCurTake hCurDrop hPrev hLtPrev hAllGt
              have hjmSc : mid + (jm + 1) < scCur.length := by omega
              buf_enter; buf_pure 1
              buf_store 1; · exact bufCell_write_u8List_addr scPtr _ scCur prevVal rfl hjmSc (by omega)
              buf_pure 2
              let scShift := scCur.set (mid + (jm + 1)) prevVal
              have hShiftL : scShift.length = sc0.length := by simp [scShift, hCurL]
              have hShiftT : scShift.take mid = sc0.take mid := by
                rw [drift_list_take_set_ge scCur (mid + (jm + 1)) mid prevVal (by omega), hCurT]
              have hShiftDropMid : scShift.drop mid = (scCur.drop mid).set (jm + 1) prevVal := by
                rw [list_drop_set_ge scCur prevVal (by omega)]; congr 1; omega
              have hShiftTake : (scShift.drop mid).take jm = (scR.take i).take jm := by
                have h1 : (scShift.drop mid).take (jm + 1) = (scR.take i).take (jm + 1) := by
                  rw [hShiftDropMid, drift_list_take_set_ge (scCur.drop mid) (jm + 1) (jm + 1) prevVal (Nat.le_refl _)]
                  exact hCurTake
                have h2 := congrArg (List.take jm) h1
                rw [List.take_take, List.take_take, Nat.min_eq_left (Nat.le_succ jm)] at h2; exact h2
              have hShiftDrop : ((scShift.drop mid).drop (jm + 1)).take (i - jm) = (scR.take i).drop jm := by
                have hcons : ((scShift.drop mid).drop (jm + 1)).take (i - jm) =
                    prevVal :: ((scCur.drop mid).drop (jm + 2)).take (i - (jm + 1)) := by
                  rw [hShiftDropMid, drift_list_drop_set_eq_cons (scCur.drop mid) (jm + 1) prevVal (by rw [List.length_drop]; omega)]
                  have hne : i - jm = (i - (jm + 1)) + 1 := by omega
                  rw [hne, List.take_succ_cons]
                rw [hcons, hCurDrop, hPrev]
                have hjmLt : jm < (scR.take i).length := by simp [scR]; omega
                rw [List.drop_eq_getElem_cons hjmLt]
                simp only [scR, List.getElem_take, List.getElem_drop]
                congr 2
              have hAllGt' : ∀ k (hk : k < i), jm ≤ k →
                  xs[mid + i].toNat < ((scR.take i)[k]'(by simp [scR]; omega)).toNat := by
                intro k hk hge; by_cases hkeq : k = jm
                · subst hkeq; simp only [scR, List.getElem_take, List.getElem_drop]
                  change xs[mid + i].toNat < (sc[mid + (k + 1) - 1]'(by omega)).toNat
                  rw [← hPrev]; exact hLtPrev
                · exact hAllGt k hk (by omega)
              buf_branch
              · rename_i hEq0
                have hjm0 : jm = 0 := by
                  simp only [beq_iff_eq] at hEq0; have := congrArg BitVec.toNat hEq0
                  simp only [BitVec.toNat_ofNat] at this; omega
                subst hjm0; buf_enter; buf_pure 1; buf_br; buf_enter; buf_pure 1
                buf_store 1; · exact bufCell_write_u8List_addr scPtr _ scShift xs[mid + i] rfl (by omega) (by omega)
                buf_br
                refine hStep66 (scShift.set mid xs[mid + i]) (by simp [hShiftL])
                  (by rw [drift_list_take_set_ge scShift mid mid xs[mid + i] (Nat.le_refl _), hShiftT]) ?_
                rw [list_drop_set_ge scShift xs[mid + i] (Nat.le_refl _), Nat.sub_self,
                  List.take_succ_eq_append_getElem (by rw [List.length_drop]; omega), hXsDropI,
                  sc_insert_at_take (pref := scR.take i) (by rw [List.length_drop]; omega)
                    (by simp [scR]; omega) (by omega) hShiftTake hShiftDrop]
                exact stableSortedByKey_insert_split xs[mid + i] 0 hSt (Nat.zero_le _)
                  (Or.inl rfl) (fun k hk _ => hAllGt' k (by simp [scR] at hk; omega) (by omega))
              · rename_i hNe0
                have hjmPos : 1 ≤ jm := by
                  rcases Nat.eq_zero_or_pos jm with rfl | hpos
                  · exfalso; apply hNe0; simp
                  · exact hpos
                buf_enter; buf_pure 2
                have hIdxPrev : scShift[mid + jm - 1]'(by omega) = sc[mid + jm - 1]'(by omega) := by
                  have h1 : ((scShift.drop mid).take jm)[jm - 1]'(by rw [List.length_take, List.length_drop]; omega) =
                      ((scR.take i).take jm)[jm - 1]'(by simp [scR]; omega) := by
                    simp [hShiftTake]
                  simp only [scR, List.getElem_take, List.getElem_drop] at h1
                  calc scShift[mid + jm - 1]'(by omega)
                      = scShift[mid + (jm - 1)]'(by omega) := by congr 1; omega
                    _ = sc[mid + (jm - 1)]'(by omega) := h1
                    _ = sc[mid + jm - 1]'(by omega) := by congr 1; omega
                buf_load 1
                · exact bufCell_read_u8List_addr scPtr _ .full scShift
                    (bv64_add_neg2 scPtr (i := mid + (jm + 1)) (by omega)) (by omega) (by omega)
                buf_pure 8
                have hSubJm : BitVec.ofNat 64 jm - 1#64 = BitVec.ofNat 64 (jm - 1) := by
                  apply BitVec.eq_of_toNat_eq; simp; omega
                have hSubPtr : (scPtr + BitVec.ofNat 64 (mid + (jm + 1))) - 1#64 =
                    scPtr + BitVec.ofNat 64 (mid + jm) :=
                  bv64_add_ofNat_sub1 scPtr (k := mid + (jm + 1)) (by omega)
                have hSub2 : mid + (jm + 1) - 2 = mid + jm - 1 := by omega
                simp only [Nat.add_sub_cancel, hSubJm, hSubPtr, hSub2, hIdxPrev]
                buf_branch
                · rename_i hLtNext
                  have hLtNextNat : xs[mid + i].toNat < (sc[mid + jm - 1]'(by omega)).toNat := by
                    simp only [BitVec.ult_iff_lt, bv8_zext64_trunc32, bv8_zext32_lt_iff] at hLtNext; exact hLtNext
                  exact ihJ scShift (sc[mid + jm - 1]'(by omega)) hjmPos (by omega)
                    hShiftL hShiftT hShiftTake hShiftDrop rfl hLtNextNat hAllGt'
                · rename_i hGeNext
                  have hGeNextNat : (sc[mid + jm - 1]'(by omega)).toNat ≤ xs[mid + i].toNat := by
                    simp only [BitVec.ult_iff_lt, bv8_zext64_trunc32, bv8_zext32_lt_iff] at hGeNext; omega
                  buf_enter; buf_br; buf_enter; buf_pure 1
                  buf_store 1; · exact bufCell_write_u8List_addr scPtr _ scShift xs[mid + i] rfl (by omega) (by omega)
                  buf_br
                  refine hStep66 (scShift.set (mid + jm) xs[mid + i]) (by simp [hShiftL])
                    (by rw [drift_list_take_set_ge scShift (mid + jm) mid xs[mid + i] (by omega), hShiftT]) ?_
                  rw [list_drop_set_ge scShift xs[mid + i] (by omega)]
                  have hSm : mid + jm - mid = jm := by omega
                  rw [hSm, List.take_succ_eq_append_getElem (by rw [List.length_drop]; omega), hXsDropI,
                    sc_insert_at_take (pref := scR.take i) (by rw [List.length_drop]; omega)
                      (by simp [scR]; omega) (by omega) hShiftTake hShiftDrop]
                  exact stableSortedByKey_insert_split xs[mid + i] jm hSt (by simp [scR]; omega)
                    (Or.inr fun _ => by
                      simp only [scR, List.getElem_take, List.getElem_drop]
                      have hE : sc[mid + (jm - 1)]'(by omega) = sc[mid + jm - 1]'(by omega) := by congr 1; omega
                      rw [hE]; exact hGeNextNat)
                    (fun k hk hge => hAllGt' k (by simp [scR] at hk; omega) hge)
          exact hInner i (sc.set (mid + i) xs[mid + i]) sc[mid + i - 1] (by omega) (Nat.le_refl i)
            (by simp [hScL])
            (by rw [drift_list_take_set_ge sc (mid + i) mid xs[mid + i] (by omega), hScTake])
            (by
              rw [list_drop_set_ge sc xs[mid + i] (by omega)]
              have hSm : mid + i - mid = i := by omega
              rw [hSm, drift_list_take_set_ge (sc.drop mid) i i xs[mid + i] (Nat.le_refl i)]
              simp [scR, List.take_take])
            (by simp) rfl hLtNat (fun _ _ _ => by omega)
    exact hLoop (rLen - initLen) initLen sc0 rfl (Nat.le_refl _) hInitLt rfl rfl hInitSorted

/-! ## 5. Bidirectional Merge (`blk 72` → `blk 78`) -/

private theorem bv8_max_hi_eq (a b : BitVec 8) :
    (if b.toNat < a.toNat then a else b) = (if a.toNat < b.toNat then b else a) := by
  by_cases h1 : b.toNat < a.toNat
  · have h2 : ¬ a.toNat < b.toNat := by omega
    simp [h1, h2]
  · by_cases h2 : a.toNat < b.toNat
    · simp [h1, h2]
    · have heq : a = b := BitVec.eq_of_toNat_eq (by omega)
      simp [heq]

private theorem list_eq_of_take_mid_drop {α : Type} {xs ys : List α} {mid : Nat}
    (hxs : xs.length = 2 * mid + 1) (hys : ys.length = 2 * mid + 1)
    (hTake : xs.take mid = ys.take mid)
    (hMid : xs[mid]'(by omega) = ys[mid]'(by omega))
    (hDrop : xs.drop (mid + 1) = ys.drop (mid + 1)) : xs = ys := by
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  by_cases hlt : i < mid
  · have h1 : (xs.take mid)[i]'(by rw [List.length_take]; omega) =
        (ys.take mid)[i]'(by rw [List.length_take]; omega) := by simp [hTake]
    simpa [List.getElem_take] using h1
  · by_cases heq : i = mid
    · subst heq; exact hMid
    · have h1 : (xs.drop (mid + 1))[i - (mid + 1)]'(by rw [List.length_drop]; omega) =
          (ys.drop (mid + 1))[i - (mid + 1)]'(by rw [List.length_drop]; omega) := by simp [hDrop]
      simp only [List.getElem_drop] at h1
      calc xs[i] = xs[mid + 1 + (i - (mid + 1))]'(by omega) := by congr 1; omega
        _ = ys[mid + 1 + (i - (mid + 1))]'(by omega) := h1
        _ = ys[i] := by congr 1; omega

private theorem list_eq_of_take_drop_even {α : Type} {xs ys : List α} {mid : Nat}
    (hTake : xs.take mid = ys.take mid)
    (hDrop : xs.drop mid = ys.drop mid) : xs = ys := by
  rw [← List.take_append_drop mid xs, ← List.take_append_drop mid ys, hTake, hDrop]

private theorem bv64_add_lt_iff_of_no_wrap {base : BitVec 64} {a b lim : Nat}
    (hVa : base.toNat + lim < 2 ^ 64) (ha : a ≤ lim) (hb : b ≤ lim) :
    (base + BitVec.ofNat 64 a) < (base + BitVec.ofNat 64 b) ↔ a < b := by
  have h1 : (base + BitVec.ofNat 64 a).toNat = base.toNat + a := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have h2 : (base + BitVec.ofNat 64 b).toNat = base.toNat + b := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.lt_def, h1, h2]; omega

/-- Shared check-and-return epilogue (`blk 76` → `blk 77` → `blk 78`) for bidirectional merge. -/
private theorem dq8_small_bimerge_check_buf
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr scPtr : BitVec 64) (xs ys sc : List (BitVec 8)) (a b : BitVec 64)
    (hSt : StableSortedByKey BitVec.toNat xs ys) :
    BufReaches dq8Pfn symAddr ab tls
      (fun out m' => ∃ ys' : List (BitVec 8),
        StableSortedByKey BitVec.toNat xs ys' ∧ out = .ret [] [] ∧
        m' = [BufCell.init ptr .full (u8ListBytes ys'), BufCell.init scPtr .full (u8ListBytes sc)])
      76 [.int .w64 b, .int .w64 (b - 1#64), .int .w64 a, .int .w64 a] []
      [BufCell.init ptr .full (u8ListBytes ys), BufCell.init scPtr .full (u8ListBytes sc)] := by
  buf_enter; buf_pure 1; buf_branch
  · rename_i hC; exfalso; simp at hC
  · rename_i _
    buf_enter; buf_pure 3; buf_branch
    · rename_i hC; exfalso; simp at hC
    · rename_i _
      buf_enter; buf_ret
      exact ⟨ys, hSt, rfl, rfl⟩

/-- Post-loop odd-tail + check (`blk 74` → `blk 78`) for bidirectional merge. -/
private theorem dq8_small_bimerge_tail_buf
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr scPtr : BitVec 64) (xs curXs sc : List (BitVec 8))
    (hLenLo : 2 ≤ xs.length) (hLenHi : xs.length ≤ 32)
    (hScLen : xs.length ≤ sc.length) (hScBound : sc.length ≤ 2 ^ 63)
    (hScVa : scPtr.toNat + sc.length < 2 ^ 64)
    (hL : StableSortedByKey BitVec.toNat (xs.take (xs.length / 2)) (sc.take (xs.length / 2)))
    (hR : StableSortedByKey BitVec.toNat (xs.drop (xs.length / 2))
      ((sc.drop (xs.length / 2)).take (xs.length - xs.length / 2)))
    (hCurLen : curXs.length = xs.length)
    (hTake : curXs.take (xs.length / 2) =
      ((mergeTagged BitVec.toNat (sc.take (xs.length / 2))
        ((sc.drop (xs.length / 2)).take (xs.length - xs.length / 2))).map Prod.snd).take (xs.length / 2))
    (hDrop : curXs.drop (xs.length - xs.length / 2) =
      ((mergeTagged BitVec.toNat (sc.take (xs.length / 2))
        ((sc.drop (xs.length / 2)).take (xs.length - xs.length / 2))).map Prod.snd).drop (xs.length - xs.length / 2)) :
    let mid := xs.length / 2
    let M := mergeTagged BitVec.toNat (sc.take mid) ((sc.drop mid).take (xs.length - mid))
    let iL := (M.take mid).countP (fun p => !p.1)
    let iR := (M.take mid).countP (fun p => p.1)
    let jL := (M.take (xs.length - mid)).countP (fun p => !p.1)
    let jR := (M.take (xs.length - mid)).countP (fun p => p.1)
    BufReaches dq8Pfn symAddr ab tls
      (fun out m' => ∃ ys' : List (BitVec 8),
        StableSortedByKey BitVec.toNat xs ys' ∧ out = .ret [] [] ∧
        m' = [BufCell.init ptr .full (u8ListBytes ys'), BufCell.init scPtr .full (u8ListBytes sc)])
      74 [.int .w64 (scPtr + BitVec.ofNat 64 (mid + iR)),
          .int .w64 ((scPtr + BitVec.ofNat 64 (mid + jR)) - 1#64),
          .int .w64 ((scPtr + BitVec.ofNat 64 jL) - 1#64),
          .int .w64 (scPtr + BitVec.ofNat 64 iL),
          .int .w64 (ptr + BitVec.ofNat 64 mid),
          .int .w64 (BitVec.ofNat 64 xs.length)] []
      [BufCell.init ptr .full (u8ListBytes curXs), BufCell.init scPtr .full (u8ListBytes sc)] := by
  intro mid M iL iR jL jR
  let L := sc.take mid
  let R := (sc.drop mid).take (xs.length - mid)
  let ys := M.map Prod.snd
  have hLLen : L.length = mid := by simp [L]; omega
  have hRLen : R.length = xs.length - mid := by simp [R]; omega
  have hMLen : M.length = xs.length := by rw [mergeTagged_length, hLLen, hRLen]; omega
  have hYsLen : ys.length = xs.length := by simp [ys, hMLen]
  have hYsStable : StableSortedByKey BitVec.toNat xs ys := by
    have h1 := StableSortedByKey.of_stableMerge hL hR
    rw [List.take_append_drop mid xs, ← mergeTagged_snd_eq_stableMerge] at h1; exact h1
  change curXs.take mid = ys.take mid at hTake
  change curXs.drop (xs.length - mid) = ys.drop (xs.length - mid) at hDrop
  buf_enter; buf_pure 6; buf_branch
  · rename_i hEvenBv
    have hEven : xs.length = 2 * mid := by
      simp only [beq_iff_eq] at hEvenBv
      have h1 := congrArg BitVec.toNat hEvenBv
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show xs.length < 2 ^ 64 by omega),
        Nat.one_mod, Nat.zero_mod, Nat.and_one_is_mod] at h1
      omega
    have hSubMid : xs.length - mid = mid := by omega
    have hiLjL : iL = jL := by simp [iL, jL, hSubMid]
    have hiRjR : iR = jR := by simp [iR, jR, hSubMid]
    have hEqYs : curXs = ys := list_eq_of_take_drop_even hTake (by simpa [hSubMid] using hDrop)
    rw [hEqYs, hiLjL, hiRjR]
    exact dq8_small_bimerge_check_buf symAddr ab tls ptr scPtr xs ys sc
      (scPtr + BitVec.ofNat 64 jL) (scPtr + BitVec.ofNat 64 (mid + jR)) hYsStable
  · rename_i hOddBv
    have hOdd : xs.length = 2 * mid + 1 := by
      have h1 : (BitVec.ofNat 64 xs.length &&& 1#64).toNat ≠ 0 := by
        intro h0; apply hOddBv
        simp only [beq_iff_eq]; apply BitVec.eq_of_toNat_eq; simpa using h0
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show xs.length < 2 ^ 64 by omega),
        Nat.one_mod, Nat.and_one_is_mod] at h1
      omega
    have hSubMid : xs.length - mid = mid + 1 := by omega
    have hOddRes := mergeTagged_biMerge_odd hL.2.1 hR.2.1 mid (by rw [hLLen, hRLen]; omega)
    obtain ⟨_, hjLLe0, _, _⟩ := mergeTagged_take_eq hL.2.1 hR.2.1 (mid + 1) (by rw [hLLen, hRLen]; omega)
    have hjLLe : jL ≤ mid := by
      have h1 : (M.take (mid + 1)).countP (fun p => !p.1) ≤ L.length := hjLLe0
      simpa [jL, hSubMid, hLLen] using h1
    obtain ⟨_, hiLLe0, _, _⟩ := mergeTagged_drop_eq (key := BitVec.toNat) L R mid (by omega)
    have hiLLe : iL ≤ mid := by
      have h1 : (M.take mid).countP (fun p => !p.1) ≤ L.length := hiLLe0
      simpa [iL, hLLen] using h1
    buf_enter; buf_pure 10
    rcases hOddRes with ⟨hiLt, hjLEq, hjREq, hiLLt', hMidEq⟩ | ⟨hiEq, hjREq, hiRLt', hMidEq⟩
    · have hCmp : (scPtr + BitVec.ofNat 64 iL) < (scPtr + BitVec.ofNat 64 jL) :=
        (bv64_add_lt_iff_of_no_wrap hScVa (by omega) (by omega)).mpr (by simpa [iL, jL, hSubMid] using hiLt)
      have hUlt : (scPtr + BitVec.ofNat 64 iL).ult (scPtr + BitVec.ofNat 64 jL) = true := by
        simpa [BitVec.ult_iff_lt] using hCmp
      have hUge : ¬ (scPtr + BitVec.ofNat 64 jL).ule (scPtr + BitVec.ofNat 64 iL) = true := by
        intro h; rw [BitVec.ule_iff_le, BitVec.le_def] at h; rw [BitVec.lt_def] at hCmp; omega
      have hiLSc : iL < sc.length := by omega
      simp only [hUlt, hUge, ↓reduceIte]
      buf_load 1; · exact bufCell_read_u8List_addr scPtr _ .full sc rfl hiLSc (by omega)
      buf_store 0; · exact bufCell_write_u8List_addr ptr _ curXs sc[iL] rfl (by omega) (by omega)
      buf_br
      have hILInc : (scPtr + BitVec.ofNat 64 iL) + 1#64 = scPtr + BitVec.ofNat 64 jL := by
        have hje : jL = iL + 1 := by simpa [iL, jL, hSubMid] using hjLEq
        rw [hje, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
      have hIREq : iR = jR := by simpa [iR, jR, hSubMid] using hjREq.symm
      have hEqYs : curXs.set mid sc[iL] = ys := list_eq_of_take_mid_drop
        (by rw [List.length_set, hCurLen, hOdd]) (by rw [hYsLen, hOdd])
        (by rw [drift_list_take_set_ge curXs mid mid _ (Nat.le_refl _)]; exact hTake)
        (by
          simp only [List.getElem_set_self]
          have hScL : sc[iL]'hiLSc = L[iL]'hiLLt' := by simp [L]
          have hYsM : ys[mid]'(by omega) = (M[mid]'(by omega)).2 := by simp [ys]
          rw [hScL, hYsM, hMidEq])
        (by rw [drift_list_drop_set_lt curXs mid (mid + 1) _ (by omega)]; simpa [hSubMid] using hDrop)
      change BufReaches dq8Pfn symAddr ab tls _ 76 _ []
        [BufCell.init ptr .full (u8ListBytes (curXs.set mid sc[iL])), BufCell.init scPtr .full (u8ListBytes sc)]
      rw [hILInc, hIREq, hEqYs]
      exact dq8_small_bimerge_check_buf symAddr ab tls ptr scPtr xs ys sc
        (scPtr + BitVec.ofNat 64 jL) (scPtr + BitVec.ofNat 64 (mid + jR)) hYsStable
    · have hiEq' : iL = jL := by simpa [iL, jL, hSubMid] using hiEq
      have hUlt : ¬ (scPtr + BitVec.ofNat 64 iL).ult (scPtr + BitVec.ofNat 64 jL) = true := by
        rw [hiEq', BitVec.ult_iff_lt]; exact BitVec.lt_irrefl _
      have hUge : (scPtr + BitVec.ofNat 64 jL).ule (scPtr + BitVec.ofNat 64 iL) = true := by
        rw [hiEq', BitVec.ule_iff_le]; exact BitVec.le_refl _
      have hiRLt'' : iR < xs.length - mid := by
        have h1 : iR < R.length := hiRLt'
        omega
      have hiRSc : mid + iR < sc.length := by omega
      simp only [hUlt, hUge, ↓reduceIte]
      buf_load 1; · exact bufCell_read_u8List_addr scPtr _ .full sc rfl hiRSc (by omega)
      buf_store 0; · exact bufCell_write_u8List_addr ptr _ curXs sc[mid + iR] rfl (by omega) (by omega)
      buf_br
      have hIRInc : (scPtr + BitVec.ofNat 64 (mid + iR)) + 1#64 = scPtr + BitVec.ofNat 64 (mid + jR) := by
        have hje : jR = iR + 1 := by simpa [iR, jR, hSubMid] using hjREq
        rw [hje, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      have hEqYs : curXs.set mid sc[mid + iR] = ys := list_eq_of_take_mid_drop
        (by rw [List.length_set, hCurLen, hOdd]) (by rw [hYsLen, hOdd])
        (by rw [drift_list_take_set_ge curXs mid mid _ (Nat.le_refl _)]; exact hTake)
        (by
          simp only [List.getElem_set_self]
          have hScR : sc[mid + iR]'hiRSc = R[iR]'hiRLt' := by simp [R]
          have hYsM : ys[mid]'(by omega) = (M[mid]'(by omega)).2 := by simp [ys]
          rw [hScR, hYsM, hMidEq])
        (by rw [drift_list_drop_set_lt curXs mid (mid + 1) _ (by omega)]; simpa [hSubMid] using hDrop)
      change BufReaches dq8Pfn symAddr ab tls _ 76 _ []
        [BufCell.init ptr .full (u8ListBytes (curXs.set mid sc[mid + iR])), BufCell.init scPtr .full (u8ListBytes sc)]
      rw [hiEq', hIRInc, hEqYs]
      exact dq8_small_bimerge_check_buf symAddr ab tls ptr scPtr xs ys sc
        (scPtr + BitVec.ofNat 64 jL) (scPtr + BitVec.ofNat 64 (mid + jR)) hYsStable

/-- Pure `BufReaches` proof for bidirectional merge + odd-tail + sanity check (`blk 72` → `blk 78`). -/
private theorem dq8_small_bimerge_buf
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr scPtr : BitVec 64) (xs sc : List (BitVec 8))
    (hLenLo : 2 ≤ xs.length) (hLenHi : xs.length ≤ 32)
    (hScLen : xs.length ≤ sc.length) (hScBound : sc.length ≤ 2 ^ 63)
    (hScVa : scPtr.toNat + sc.length < 2 ^ 64)
    (hL : StableSortedByKey BitVec.toNat (xs.take (xs.length / 2)) (sc.take (xs.length / 2)))
    (hR : StableSortedByKey BitVec.toNat (xs.drop (xs.length / 2))
      ((sc.drop (xs.length / 2)).take (xs.length - xs.length / 2))) :
    let mid := xs.length / 2
    BufReaches dq8Pfn symAddr ab tls
      (fun out m' => ∃ ys : List (BitVec 8),
        StableSortedByKey BitVec.toNat xs ys ∧
        out = .ret [] [] ∧
        m' = [BufCell.init ptr .full (u8ListBytes ys),
              BufCell.init scPtr .full (u8ListBytes sc)])
      72 [.int .w64 (scPtr + BitVec.ofNat 64 mid), .int .w64 scPtr, .int .w64 ptr,
          .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 (BitVec.ofNat 64 mid)] []
      [BufCell.init ptr .full (u8ListBytes xs),
       BufCell.init scPtr .full (u8ListBytes sc)] := by
  intro mid
  let L := sc.take mid
  let R := (sc.drop mid).take (xs.length - mid)
  let M := mergeTagged BitVec.toNat L R
  let ys := M.map Prod.snd
  have hLLen : L.length = mid := by simp [L]; omega
  have hRLen : R.length = xs.length - mid := by simp [R]; omega
  have hMLen : M.length = xs.length := by rw [mergeTagged_length, hLLen, hRLen]; omega
  have hYsLen : ys.length = xs.length := by simp [ys, hMLen]
  have hYsStable : StableSortedByKey BitVec.toNat xs ys := by
    have h1 := StableSortedByKey.of_stableMerge hL hR
    rw [List.take_append_drop mid xs, ← mergeTagged_snd_eq_stableMerge] at h1
    exact h1
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ ys' : List (BitVec 8),
      StableSortedByKey BitVec.toNat xs ys' ∧ out = .ret [] [] ∧
      m' = [BufCell.init ptr .full (u8ListBytes ys'), BufCell.init scPtr .full (u8ListBytes sc)]
  show BufReaches dq8Pfn symAddr ab tls Stop _ _ _ _
  buf_enter; buf_pure 6; buf_br
  have hLenSub1 : BitVec.ofNat 64 xs.length - 1#64 = BitVec.ofNat 64 (xs.length - 1) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [hLenSub1]
  have hLoop : ∀ (rem k : Nat) (curXs : List (BitVec 8)),
      rem = mid - k → k < mid →
      curXs.length = xs.length →
      curXs.take k = ys.take k →
      curXs.drop (xs.length - k) = ys.drop (xs.length - k) →
      let iL := (M.take k).countP (fun p => !p.1)
      let iR := (M.take k).countP (fun p => p.1)
      let jL := (M.take (xs.length - k)).countP (fun p => !p.1)
      let jR := (M.take (xs.length - k)).countP (fun p => p.1)
      BufReaches dq8Pfn symAddr ab tls Stop
        73 [.int .w64 (scPtr + BitVec.ofNat 64 (mid + iR)),
            .int .w64 ((scPtr + BitVec.ofNat 64 (mid + jR)) - 1#64),
            .int .w64 (ptr + BitVec.ofNat 64 (xs.length - 1 - k)),
            .int .w64 ((scPtr + BitVec.ofNat 64 jL) - 1#64),
            .int .w64 (scPtr + BitVec.ofNat 64 iL),
            .int .w64 (ptr + BitVec.ofNat 64 k),
            .int .w64 (BitVec.ofNat 64 xs.length),
            .int .w64 (BitVec.ofNat 64 (mid - k))] []
        [BufCell.init ptr .full (u8ListBytes curXs),
         BufCell.init scPtr .full (u8ListBytes sc)] := by
    intro rem; induction rem with
    | zero => intro k _ hrem hk; omega
    | succ rem' ih =>
      intro k curXs hrem hk hCurLen hTakeK hDropK
      intro iL iR jL jR
      have hLLen' : (List.take (xs.length / 2) sc).length = mid := hLLen
      have hRLen' : (List.take (xs.length - xs.length / 2) (List.drop (xs.length / 2) sc)).length = xs.length - mid := hRLen
      obtain ⟨hiSum, _, _, _⟩ := mergeTagged_drop_eq (key := BitVec.toNat) L R k (by omega)
      obtain ⟨hjSum, hjLLe, hjRLe, _⟩ := mergeTagged_take_eq hL.2.1 hR.2.1 (xs.length - k) (by rw [hLLen', hRLen']; omega)
      change iL + iR = k at hiSum
      change jL + jR = xs.length - k at hjSum
      change jL ≤ L.length at hjLLe
      change jR ≤ R.length at hjRLe
      have hiLLt : iL < L.length := by omega
      have hiRLt : iR < R.length := by omega
      have hjLPos : 0 < jL := by omega
      have hjRPos : 0 < jR := by omega
      have hSc_iL : sc[iL]'(by omega) = L[iL]'hiLLt := by simp [L]
      have hSc_iR : sc[mid + iR]'(by omega) = R[iR]'hiRLt := by simp [R]
      have hSc_jL : sc[jL - 1]'(by omega) = L[jL - 1]'(by omega) := by simp [L]
      have hSc_jR : sc[mid + jR - 1]'(by omega) = R[jR - 1]'(by omega) := by
        simp only [R, List.getElem_take, List.getElem_drop]; congr 1; omega
      obtain ⟨hFwdAt, hFwdL, hFwdR⟩ := mergeTagged_fwd_step (key := BitVec.toNat) L R k hiLLt hiRLt
      obtain ⟨hBwdAt, hBwdL, hBwdR⟩ := mergeTagged_bwd_step hL.2.1 hR.2.1 (xs.length - k) (by rw [hLLen', hRLen']; omega) hjLPos hjRPos
      change M[k]'(by omega) = _ at hFwdAt
      change (M.take (k + 1)).countP (fun p => !p.1) =
        iL + (if (R[iR]'hiRLt).toNat < (L[iL]'hiLLt).toNat then 0 else 1) at hFwdL
      change (M.take (k + 1)).countP (fun p => p.1) =
        iR + (if (R[iR]'hiRLt).toNat < (L[iL]'hiLLt).toNat then 1 else 0) at hFwdR
      change M[xs.length - k - 1]'(by omega) = _ at hBwdAt
      change (M.take (xs.length - k - 1)).countP (fun p => !p.1) =
        jL - (if (R[jR - 1]'(by omega)).toNat < (L[jL - 1]'(by omega)).toNat then 1 else 0) at hBwdL
      change (M.take (xs.length - k - 1)).countP (fun p => p.1) =
        jR - (if (R[jR - 1]'(by omega)).toNat < (L[jL - 1]'(by omega)).toNat then 0 else 1) at hBwdR
      buf_enter; buf_pure 4
      buf_load 1
      · exact bufCell_read_u8List_addr scPtr _ .full sc
          (bv64_add_ofNat_sub1 scPtr (k := mid + jR) (by omega)) (by omega) (by omega)
      buf_pure 2
      buf_load 1; · exact bufCell_read_u8List_addr scPtr _ .full sc rfl (by omega) (by omega)
      buf_load 1
      · exact bufCell_read_u8List_addr scPtr _ .full sc
          (bv64_add_ofNat_sub1 scPtr (k := jL) (by omega)) (by omega) (by omega)
      buf_pure 2
      buf_load 1; · exact bufCell_read_u8List_addr scPtr _ .full sc rfl (by omega) (by omega)
      buf_pure 6; buf_pure 6; buf_pure 3
      let fwdVal := BitVec.truncate 8
        (if (BitVec.zeroExtend 32 sc[mid + iR]).ult (BitVec.zeroExtend 32 sc[iL]) = true
         then BitVec.zeroExtend 32 sc[mid + iR] else BitVec.zeroExtend 32 sc[iL])
      have hFwdValEq : fwdVal = ys[k]'(by omega) := by
        have h1 : fwdVal = if (R[iR]'hiRLt).toNat < (L[iL]'hiLLt).toNat then R[iR]'hiRLt else L[iL]'hiLLt := by
          simp only [fwdVal, BitVec.ult_iff_lt, bv8_zext32_lt_iff, hSc_iR, hSc_iL]
          split <;> exact bv8_zext32_trunc8 _
        rw [h1]
        have h2 : ys[k]'(by omega) = (M[k]'(by omega)).2 := by simp [ys]
        rw [h2, hFwdAt]; split <;> rfl
      buf_store 0; · exact bufCell_write_u8List_addr ptr _ curXs fwdVal rfl (by omega) (by omega)
      buf_pure 6; buf_pure 6; buf_pure 6
      let bwdVal := BitVec.truncate 8
        (if (BitVec.zeroExtend 32 sc[jL - 1]).ult (BitVec.zeroExtend 32 sc[mid + jR - 1]) = true
         then BitVec.zeroExtend 32 sc[mid + jR - 1] else BitVec.zeroExtend 32 sc[jL - 1])
      have hBwdValEq : bwdVal = ys[xs.length - 1 - k]'(by omega) := by
        have h1 : bwdVal = if (L[jL - 1]'(by omega)).toNat < (R[jR - 1]'(by omega)).toNat
            then R[jR - 1]'(by omega) else L[jL - 1]'(by omega) := by
          simp only [bwdVal, BitVec.ult_iff_lt, bv8_zext32_lt_iff, hSc_jR, hSc_jL]
          split <;> exact bv8_zext32_trunc8 _
        rw [h1, bv8_max_hi_eq]
        have h2 : ys[xs.length - 1 - k]'(by omega) = (M[xs.length - k - 1]'(by omega)).2 := by
          simp only [ys, List.getElem_map]; congr 2; omega
        rw [h2, hBwdAt]; split <;> rfl
      buf_store 0
      · exact bufCell_write_u8List_addr ptr _ (curXs.set k fwdVal) bwdVal rfl
          (by simp [hCurLen]; omega) (by simp [hCurLen]; omega)
      buf_pure 1
      let nextXs := (curXs.set k fwdVal).set (xs.length - 1 - k) bwdVal
      have hNextLen : nextXs.length = xs.length := by simp [nextXs, hCurLen]
      have hNextTake : nextXs.take (k + 1) = ys.take (k + 1) := by
        rw [drift_list_take_set_ge (curXs.set k fwdVal) (xs.length - 1 - k) (k + 1) bwdVal (by omega),
          drift_list_take_set_eq_append curXs k fwdVal (by omega), hTakeK, hFwdValEq,
          List.take_succ_eq_append_getElem (by omega)]
      have hNextDrop : nextXs.drop (xs.length - (k + 1)) = ys.drop (xs.length - (k + 1)) := by
        have hIdxEq : xs.length - (k + 1) = xs.length - 1 - k := by omega
        rw [hIdxEq, drift_list_drop_set_eq_cons (curXs.set k fwdVal) (xs.length - 1 - k) bwdVal
          (by simp [hCurLen]; omega),
          drift_list_drop_set_lt curXs k (xs.length - 1 - k + 1) fwdVal (by omega)]
        have hIdx1 : xs.length - 1 - k + 1 = xs.length - k := by omega
        rw [hIdx1, hDropK, hBwdValEq, ← hIdx1, ← List.drop_eq_getElem_cons (by omega)]
      have hNextIL : (if (BitVec.zeroExtend 32 sc[mid + iR]).ult (BitVec.zeroExtend 32 sc[iL]) = true
          then scPtr + BitVec.ofNat 64 iL else (scPtr + BitVec.ofNat 64 iL) + 1#64) =
          scPtr + BitVec.ofNat 64 ((M.take (k + 1)).countP (fun p => !p.1)) := by
        rw [hFwdL]; simp only [BitVec.ult_iff_lt, bv8_zext32_lt_iff, hSc_iR, hSc_iL]
        split
        · simp
        · rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
      have hNextIR : (if (BitVec.zeroExtend 32 sc[iL]).ule (BitVec.zeroExtend 32 sc[mid + iR]) = true
          then scPtr + BitVec.ofNat 64 (mid + iR) else (scPtr + BitVec.ofNat 64 (mid + iR)) + 1#64) =
          scPtr + BitVec.ofNat 64 (mid + (M.take (k + 1)).countP (fun p => p.1)) := by
        rw [hFwdR]; simp only [BitVec.ule_iff_le, bv8_zext32_le_iff, hSc_iR, hSc_iL]
        by_cases hcmp : (R[iR]'hiRLt).toNat < (L[iL]'hiLLt).toNat
        · have hnot : ¬ (L[iL]'hiLLt).toNat ≤ (R[iR]'hiRLt).toNat := by omega
          simp only [hnot, hcmp, ↓reduceIte]; rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq; simp; omega
        · have hle : (L[iL]'hiLLt).toNat ≤ (R[iR]'hiRLt).toNat := by omega
          simp only [hle, hcmp, ↓reduceIte]; simp
      have hNextJL : evalSbb W.w64 ((scPtr + BitVec.ofNat 64 jL) - 1#64) (0#64)
          ((BitVec.zeroExtend 32 sc[mid + jR - 1]).ult (BitVec.zeroExtend 32 sc[jL - 1])) =
          (scPtr + BitVec.ofNat 64 ((M.take (xs.length - (k + 1))).countP (fun p => !p.1))) - 1#64 := by
        have hSub : xs.length - (k + 1) = xs.length - k - 1 := by omega
        rw [hSub, hBwdL]
        simp only [evalSbb, BitVec.sub_zero, BitVec.ult_iff_lt, bv8_zext32_lt_iff, hSc_jR, hSc_jL]
        split
        · have h1 : BitVec.ofNat 64 jL = BitVec.ofNat 64 (jL - 1) + 1#64 := by
            apply BitVec.eq_of_toNat_eq; simp; omega
          rw [h1, ← BitVec.add_assoc, BitVec.add_sub_cancel]
        · simp
      have hNextJR : ((scPtr + BitVec.ofNat 64 (mid + jR)) - 1#64) -
          BitVec.zeroExtend 64
            (if (BitVec.zeroExtend 32 sc[mid + jR - 1]).ult (BitVec.zeroExtend 32 sc[jL - 1]) = true
             then 0#32 else 1#32) =
          (scPtr + BitVec.ofNat 64 (mid + (M.take (xs.length - (k + 1))).countP (fun p => p.1))) - 1#64 := by
        have hSub : xs.length - (k + 1) = xs.length - k - 1 := by omega
        rw [hSub, hBwdR]; simp only [BitVec.ult_iff_lt, bv8_zext32_lt_iff, hSc_jR, hSc_jL]
        split
        · simp
        · have h1 : BitVec.ofNat 64 (mid + jR) = BitVec.ofNat 64 (mid + (jR - 1)) + 1#64 := by
            apply BitVec.eq_of_toNat_eq; simp; omega
          rw [h1, ← BitVec.add_assoc, BitVec.add_sub_cancel]; rfl
      have hNextPtr : (ptr + BitVec.ofNat 64 k) + 1#64 = ptr + BitVec.ofNat 64 (k + 1) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
      have hNextRem : BitVec.ofNat 64 (mid - k) - 1#64 = BitVec.ofNat 64 (mid - (k + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp; omega
      buf_branch
      · rename_i hNe1
        have hkNext : k + 1 < mid := by
          rcases Nat.lt_or_eq_of_le (show k + 1 ≤ mid by omega) with hlt | heq
          · exact hlt
          · exfalso; simp [show mid - k = 1 by omega] at hNe1
        have hNextDstEnd : (ptr + BitVec.ofNat 64 (xs.length - 1 - k)) + 0xffffffffffffffff#64 =
            ptr + BitVec.ofNat 64 (xs.length - 1 - (k + 1)) := by
          have := bv64_add_neg1 ptr (i := xs.length - 1 - k) (by omega)
          simpa [show xs.length - 1 - k - 1 = xs.length - 1 - (k + 1) by omega] using this
        rw [hNextIL, hNextIR, hNextJL, hNextJR, hNextPtr, hNextDstEnd, hNextRem]
        exact ih (k + 1) nextXs (by omega) hkNext hNextLen hNextTake hNextDrop
      · rename_i hEq1
        have hkMid : k + 1 = mid := by
          have h1 : BitVec.ofNat 64 (mid - k) = 1#64 := by
            by_cases h : (BitVec.ofNat 64 (mid - k) != 1#64) = true
            · exact (hEq1 h).elim
            · simpa using h
          have := congrArg BitVec.toNat h1
          simp only [BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt (by omega)] at this; omega
        rw [hNextIL, hNextIR, hNextJL, hNextJR, hNextPtr, hkMid]
        exact dq8_small_bimerge_tail_buf symAddr ab tls ptr scPtr xs nextXs sc
          hLenLo hLenHi hScLen hScBound hScVa hL hR hNextLen
          (by simpa [hkMid] using hNextTake) (by simpa [hkMid] using hNextDrop)
  have hInitIL : (M.take 0).countP (fun p => !p.1) = 0 := rfl
  have hInitIR : (M.take 0).countP (fun p => p.1) = 0 := rfl
  have hInitJL : (M.take xs.length).countP (fun p => !p.1) = mid := by
    simp only [← hMLen, List.take_length, M, mergeTagged_countP_false, hLLen]
  have hInitJR : (M.take xs.length).countP (fun p => p.1) = xs.length - mid := by
    simp only [← hMLen, List.take_length, M, mergeTagged_countP_true, hRLen]
  have hInitREnd : (scPtr + BitVec.ofNat 64 (mid + (xs.length - mid))) - 1#64 =
      scPtr + BitVec.ofNat 64 (xs.length - 1) := by
    rw [show mid + (xs.length - mid) = xs.length by omega]
    exact bv64_add_ofNat_sub1 scPtr (k := xs.length) (by omega)
  have h0 := hLoop mid 0 xs (by omega) (by omega) rfl rfl (by simp [hYsLen])
  have hOf0 : BitVec.ofNat 64 0 = 0#64 := rfl
  simpa only [Nat.sub_zero, hInitIL, hInitIR, hInitJL, hInitJR, Nat.add_zero, hOf0,
    BitVec.add_zero, hInitREnd] using h0

/-! ## 6. Inline 4-Element Sorting Networks (`blk 50` → `blk 52`) -/

private theorem bv8_min_lo_eq (a b : BitVec 8) :
    (if a.toNat < b.toNat then a else b) = (if b.toNat < a.toNat then b else a) := by
  by_cases h1 : a.toNat < b.toNat
  · have h2 : ¬ b.toNat < a.toNat := by omega
    simp [h1, h2]
  · by_cases h2 : b.toNat < a.toNat
    · simp [h1, h2]
    · have heq : a = b := BitVec.eq_of_toNat_eq (by omega)
      simp [heq]

private theorem u8_get4_eq (xs : List (BitVec 8)) {off i : Nat} (hOff : off + 4 ≤ xs.length) (hi : i < 4) :
    xs[off + i]'(by omega) =
      match i with
      | 0 => xs[off]'(by omega)
      | 1 => xs[off + 1]'(by omega)
      | 2 => xs[off + 2]'(by omega)
      | _ => xs[off + 3]'(by omega) := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | n + 4 => omega

private theorem list_take4_of_set4 (sc : List (BitVec 8)) {s0 s1 s2 s3 : BitVec 8}
    (hLen : 4 ≤ sc.length) :
    ((((sc.set 3 s3).set 0 s0).set 1 s1).set 2 s2).take 4 = [s0, s1, s2, s3] := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    have hi : i < 4 := by simpa using hi2
    match i with
    | 0 => simp [List.getElem_take]
    | 1 => simp [List.getElem_take]
    | 2 => simp [List.getElem_take]
    | 3 => simp [List.getElem_take]
    | n + 4 => omega

private theorem list_drop_take4_of_set4 (sc : List (BitVec 8)) {mid : Nat} {s0 s1 s2 s3 : BitVec 8}
    (hLen : mid + 4 ≤ sc.length) :
    (((((sc.set mid s0).set (mid + 1) s1).set (mid + 2) s2).set (mid + 3) s3).drop mid).take 4 =
      [s0, s1, s2, s3] := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    have hi : i < 4 := by simpa using hi2
    match i with
    | 0 => simp [List.getElem_take, List.getElem_drop]
    | 1 => simp [List.getElem_take, List.getElem_drop]
    | 2 => simp [List.getElem_take, List.getElem_drop]
    | 3 => simp [List.getElem_take, List.getElem_drop]
    | n + 4 => omega

private theorem list_take4_xs (xs : List (BitVec 8)) (h : 4 ≤ xs.length) :
    xs.take 4 = [xs[0], xs[1], xs[2], xs[3]] := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    have hi : i < 4 := by simpa using hi2
    match i with
    | 0 | 1 | 2 | 3 => simp [List.getElem_take]
    | n + 4 => omega

private theorem list_drop_take4_xs (xs : List (BitVec 8)) {mid : Nat} (h : mid + 4 ≤ xs.length) :
    (xs.drop mid).take 4 = [xs[mid], xs[mid + 1], xs[mid + 2], xs[mid + 3]] := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    have hi : i < 4 := by simpa using hi2
    match i with
    | 0 | 1 | 2 | 3 => simp [List.getElem_take, List.getElem_drop]
    | n + 4 => omega

private theorem encodeLE_w16_pair (a b : BitVec 8) :
    Val.encodeLE .w16 (.int .w16 (bvInsertBits 8 8 (BitVec.zeroExtend 16 a) (BitVec.zeroExtend 16 b))) =
      [a, b] := by
  simp only [Val.encodeLE, Val.asInt, W.bits, Arm64.leBytes16, bvInsertBits, BitVec.zeroExtend]
  refine List.cons.injEq .. |>.mpr ⟨?_, List.cons.injEq .. |>.mpr ⟨?_, rfl⟩⟩
  · apply BitVec.eq_of_getElem_eq; intro i hi
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp
  · apply BitVec.eq_of_getElem_eq; intro i hi
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp

private theorem encodeLE_w32_quad (a b c d : BitVec 8) :
    Val.encodeLE .w32 (.int .w32
      (bvInsertBits 16 16
        (BitVec.zeroExtend 32 (bvInsertBits 8 8 (BitVec.zeroExtend 16 a) (BitVec.zeroExtend 16 b)))
        (BitVec.zeroExtend 32 (bvInsertBits 8 8 (BitVec.zeroExtend 16 c) (BitVec.zeroExtend 16 d))))) =
      [a, b, c, d] := by
  simp only [Val.encodeLE, Val.asInt, W.bits, Arm64.leBytes32, bvInsertBits, BitVec.zeroExtend]
  refine List.cons.injEq .. |>.mpr ⟨?_, List.cons.injEq .. |>.mpr ⟨?_,
    List.cons.injEq .. |>.mpr ⟨?_, List.cons.injEq .. |>.mpr ⟨?_, rfl⟩⟩⟩⟩
  · apply BitVec.eq_of_getElem_eq; intro i hi
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp
  · apply BitVec.eq_of_getElem_eq; intro i hi
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp
  · apply BitVec.eq_of_getElem_eq; intro i hi
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp
  · apply BitVec.eq_of_getElem_eq; intro i hi
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp

private theorem updateBytes_u8_pair (sc : List (BitVec 8)) (a b : BitVec 8) (hLen : 2 ≤ sc.length) :
    updateBytes (u8ListBytes sc) 0 [a, b] = u8ListBytes ((sc.set 0 a).set 1 b) := by
  unfold updateBytes u8ListBytes
  apply List.ext_getElem (by simp; omega)
  intro i hi1 hi2
  have hi : i < sc.length := by simp at hi2; exact hi2
  match i with
  | 0 => simp []
  | 1 => simp []
  | k + 2 =>
    simp only [List.take_zero, List.nil_append, Nat.zero_add, List.length_cons, List.length_nil]
    rw [List.getElem_append_right (by simp), List.getElem_drop]
    rw [List.getElem_set_ne (by omega : 1 ≠ k + 2), List.getElem_set_ne (by omega : 0 ≠ k + 2)]
    congr 1; simp; omega

private theorem updateBytes_u8_quad (sc : List (BitVec 8)) {mid : Nat} (a b c d : BitVec 8)
    (hLen : mid + 4 ≤ sc.length) :
    updateBytes (u8ListBytes sc) mid [a, b, c, d] =
      u8ListBytes ((((sc.set mid a).set (mid + 1) b).set (mid + 2) c).set (mid + 3) d) := by
  unfold updateBytes u8ListBytes
  apply List.ext_getElem (by simp; omega)
  intro i hi1 hi2
  have hi : i < sc.length := by simp at hi2; exact hi2
  have hTakeLen : (sc.take mid).length = mid := by rw [List.length_take]; omega
  by_cases hlt : i < mid
  · rw [List.getElem_append_left (by simp [hTakeLen]; omega),
      List.getElem_append_left (by omega), List.getElem_take]
    simp [List.getElem_set_ne (by omega : mid + 3 ≠ i), List.getElem_set_ne (by omega : mid + 2 ≠ i),
      List.getElem_set_ne (by omega : mid + 1 ≠ i), List.getElem_set_ne (by omega : mid ≠ i)]
  · by_cases hmid4 : i < mid + 4
    · rw [List.getElem_append_left (by simp [hTakeLen]; omega),
        List.getElem_append_right (by omega)]
      have hsub : i - mid = 0 ∨ i - mid = 1 ∨ i - mid = 2 ∨ i - mid = 3 := by omega
      rcases hsub with h | h | h | h
      · have hiEq : i = mid := by omega
        subst i; simp [hTakeLen, List.getElem_set_ne (by omega : mid + 3 ≠ mid),
          List.getElem_set_ne (by omega : mid + 2 ≠ mid), List.getElem_set_ne (by omega : mid + 1 ≠ mid)]
      · have hiEq : i = mid + 1 := by omega
        subst i; simp [hTakeLen, List.getElem_set_ne (by omega : mid + 3 ≠ mid + 1),
          List.getElem_set_ne (by omega : mid + 2 ≠ mid + 1)]
      · have hiEq : i = mid + 2 := by omega
        subst i; simp [hTakeLen, List.getElem_set_ne (by omega : mid + 3 ≠ mid + 2)]
      · have hiEq : i = mid + 3 := by omega
        subst i; simp [hTakeLen]
    · rw [List.getElem_append_right (by simp [hTakeLen]; omega), List.getElem_drop]
      rw [List.getElem_set_ne (by omega : mid + 3 ≠ i), List.getElem_set_ne (by omega : mid + 2 ≠ i),
        List.getElem_set_ne (by omega : mid + 1 ≠ i), List.getElem_set_ne (by omega : mid ≠ i)]
      congr 1; simp [hTakeLen]; omega

private theorem bufCell_write_u8List_w16_pair (base : BitVec 64) (sc : List (BitVec 8))
    (a b : BitVec 8) (hLen : 2 ≤ sc.length) (hBound : sc.length ≤ 2 ^ 64) :
    (BufCell.init base .full (u8ListBytes sc)).write base .w16
      (.int .w16 (bvInsertBits 8 8 (BitVec.zeroExtend 16 a) (BitVec.zeroExtend 16 b))) =
      some [BufCell.init base .full (u8ListBytes ((sc.set 0 a).set 1 b))] := by
  unfold BufCell.write
  simp only [BitVec.sub_self, BitVec.toNat_ofNat, Nat.zero_mod, MemW.bytes, u8ListBytes_length,
    show sc.length ≤ 2 ^ 64 ∧ 0 + 2 ≤ sc.length from ⟨hBound, hLen⟩, and_self, ↓reduceIte,
    encodeLE_w16_pair, updateBytes_u8_pair sc a b hLen]

private theorem bufCell_write_u8List_w32_quad (base : BitVec 64) (sc : List (BitVec 8))
    {mid : Nat} (a b c d : BitVec 8) (hLen : mid + 4 ≤ sc.length) (hBound : sc.length ≤ 2 ^ 64) :
    (BufCell.init base .full (u8ListBytes sc)).write (base + BitVec.ofNat 64 mid) .w32
      (.int .w32 (bvInsertBits 16 16
        (BitVec.zeroExtend 32 (bvInsertBits 8 8 (BitVec.zeroExtend 16 a) (BitVec.zeroExtend 16 b)))
        (BitVec.zeroExtend 32 (bvInsertBits 8 8 (BitVec.zeroExtend 16 c) (BitVec.zeroExtend 16 d))))) =
      some [BufCell.init base .full
        (u8ListBytes ((((sc.set mid a).set (mid + 1) b).set (mid + 2) c).set (mid + 3) d))] := by
  unfold BufCell.write
  have hoff : ((base + BitVec.ofNat 64 mid) - base).toNat = mid := by
    simpa only [Nat.one_mul] using bv64_sub_base_stride_mul base (stride := 1) (i := mid) (by omega)
  simp only [hoff, MemW.bytes, u8ListBytes_length,
    show sc.length ≤ 2 ^ 64 ∧ mid + 4 ≤ sc.length from ⟨hBound, hLen⟩, and_self, ↓reduceIte,
    encodeLE_w32_quad, updateBytes_u8_quad sc a b c d hLen]

/-- Pure `BufReaches` proof for `blk 50` (inline 4-element stable sorting networks on both halves,
    for `8 ≤ xs.length ≤ 15`). -/
private theorem dq8_small_blk50_buf
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr scPtr : BitVec 64) (xs sc0 : List (BitVec 8))
    (hLenLo : 8 ≤ xs.length) (hLenHi : xs.length ≤ 15)
    (hScLen : xs.length ≤ sc0.length) (hScBound : sc0.length ≤ 2 ^ 63) :
    let mid := xs.length / 2
    BufReaches dq8Pfn symAddr ab tls
      (fun out m' => ∃ sc1 : List (BitVec 8),
        sc1.length = sc0.length ∧
        StableSortedByKey BitVec.toNat (xs.take 4) (sc1.take 4) ∧
        StableSortedByKey BitVec.toNat ((xs.drop mid).take 4) ((sc1.drop mid).take 4) ∧
        out = .jump 52 [.int .w64 4#64, .int .w64 scPtr, .int .w64 ptr,
          .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 (BitVec.ofNat 64 mid)] [] ∧
        m' = [BufCell.init ptr .full (u8ListBytes xs),
              BufCell.init scPtr .full (u8ListBytes sc1)])
      50 [.int .w64 scPtr, .int .w64 ptr,
          .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 (BitVec.ofNat 64 mid)] []
      [BufCell.init ptr .full (u8ListBytes xs),
       BufCell.init scPtr .full (u8ListBytes sc0)] := by
  intro mid
  have hMidLo : 4 ≤ mid := by omega
  have hMid4 : mid + 4 ≤ xs.length := by omega
  -- Define index variables matching `sort4NetIdx` for both right (`r_*`) and left (`l_*`) halves
  let r0 := xs[mid]'(by omega); let r1 := xs[mid + 1]'(by omega)
  let r2 := xs[mid + 2]'(by omega); let r3 := xs[mid + 3]'(by omega)
  let l0 := xs[0]'(by omega); let l1 := xs[1]'(by omega)
  let l2 := xs[2]'(by omega); let l3 := xs[3]'(by omega)
  let getR (i : Nat) : BitVec 8 := match i with | 0 => r0 | 1 => r1 | 2 => r2 | _ => r3
  let getL (i : Nat) : BitVec 8 := match i with | 0 => l0 | 1 => l1 | 2 => l2 | _ => l3
  let rb01 : Bool := decide (r1.toNat < r0.toNat)
  let r_hi01 : Nat := if !rb01 then 1 else 0
  let r_lo01 : Nat := if rb01 then 1 else 0
  let rb23 : Bool := decide (r3.toNat < r2.toNat)
  let r_hi23 : Nat := if !rb23 then 3 else 2
  let r_lo23 : Nat := if rb23 then 3 else 2
  let rp0 := getR r_lo01; let rp1 := getR r_hi01; let rp2 := getR r_lo23; let rp3 := getR r_hi23
  let rb_hi : Bool := decide (rp3.toNat < rp1.toNat)
  let rb_lo : Bool := decide (rp2.toNat < rp0.toNat)
  let r_x4 : Nat := if rb_hi then r_lo23 else r_hi01
  let r_m1 : Nat := if rb_lo then r_lo01 else r_x4
  let r_x8 : Nat := if rb_lo then r_hi01 else r_lo23
  let r_m2 : Nat := if rb_hi then r_hi23 else r_x8
  let rm1 := getR r_m1; let rm2 := getR r_m2
  let lb01 : Bool := decide (l1.toNat < l0.toNat)
  let l_hi01 : Nat := if !lb01 then 1 else 0
  let l_lo01 : Nat := if lb01 then 1 else 0
  let lb23 : Bool := decide (l3.toNat < l2.toNat)
  let l_hi23 : Nat := if !lb23 then 3 else 2
  let l_lo23 : Nat := if lb23 then 3 else 2
  let lp0 := getL l_lo01; let lp1 := getL l_hi01; let lp2 := getL l_lo23; let lp3 := getL l_hi23
  let lb_hi : Bool := decide (lp3.toNat < lp1.toNat)
  let lb_lo : Bool := decide (lp2.toNat < lp0.toNat)
  let l_x4 : Nat := if lb_hi then l_lo23 else l_hi01
  let l_m1 : Nat := if lb_lo then l_lo01 else l_x4
  let l_x8 : Nat := if lb_lo then l_hi01 else l_lo23
  let l_m2 : Nat := if lb_hi then l_hi23 else l_x8
  let lm1 := getL l_m1; let lm2 := getL l_m2
  have hRAdd : ∀ k : Nat, (ptr + BitVec.ofNat 64 mid) + BitVec.ofNat 64 k = ptr + BitVec.ofNat 64 (mid + k) :=
    fun k => bv64_add_add_ofNat ptr mid k
  have hScAdd : ∀ k : Nat, (scPtr + BitVec.ofNat 64 mid) + BitVec.ofNat 64 k = scPtr + BitVec.ofNat 64 (mid + k) :=
    fun k => bv64_add_add_ofNat scPtr mid k
  have hGetR : ∀ i (hi : i < 4), xs[mid + i]'(by omega) = getR i := fun i hi => by
    match i with | 0 | 1 | 2 | 3 => rfl | n + 4 => omega
  have hGetL : ∀ i (hi : i < 4), xs[i]'(by omega) = getL i := fun i hi => by
    match i with | 0 | 1 | 2 | 3 => rfl | n + 4 => omega
  have hR_lo01 : (if (BitVec.zeroExtend 32 r0).ule (BitVec.zeroExtend 32 r1) = true
      then ptr + BitVec.ofNat 64 mid else (ptr + BitVec.ofNat 64 mid) + 1#64) =
      ptr + BitVec.ofNat 64 (mid + r_lo01) := by
    simp only [r_lo01, rb01, BitVec.ule_iff_le, bv8_zext32_le_iff]
    by_cases h : r1.toNat < r0.toNat
    · have hnot : ¬ r0.toNat ≤ r1.toNat := by omega
      simp only [hnot, h, decide_true, ↓reduceIte]; exact hRAdd 1
    · have hle : r0.toNat ≤ r1.toNat := by omega
      simp [hle, h]
  have hR_hi01 : (if (BitVec.zeroExtend 32 r1).ult (BitVec.zeroExtend 32 r0) = true
      then ptr + BitVec.ofNat 64 mid else (ptr + BitVec.ofNat 64 mid) + 1#64) =
      ptr + BitVec.ofNat 64 (mid + r_hi01) := by
    simp only [r_hi01, rb01, BitVec.ult_iff_lt, bv8_zext32_lt_iff]
    by_cases h : r1.toNat < r0.toNat
    · simp [h]
    · simp only [h, decide_false, Bool.not_false, ↓reduceIte]; exact hRAdd 1
  have hR_hi23 : (if (BitVec.zeroExtend 32 r3).ult (BitVec.zeroExtend 32 r2) = true
      then 2#64 else 3#64) = BitVec.ofNat 64 r_hi23 := by
    simp only [r_hi23, rb23, BitVec.ult_iff_lt, bv8_zext32_lt_iff]
    by_cases h : r3.toNat < r2.toNat <;> simp [h]
  have hR_lo23 : (if (BitVec.zeroExtend 32 r2).ule (BitVec.zeroExtend 32 r3) = true
      then 2#64 else 3#64) = BitVec.ofNat 64 r_lo23 := by
    simp only [r_lo23, rb23, BitVec.ule_iff_le, bv8_zext32_le_iff]
    by_cases h : r3.toNat < r2.toNat
    · have hnot : ¬ r2.toNat ≤ r3.toNat := by omega
      simp [hnot, h]
    · have hle : r2.toNat ≤ r3.toNat := by omega
      simp [hle, h]
  have hL_lo01 : (if (BitVec.zeroExtend 32 l0).ule (BitVec.zeroExtend 32 l1) = true
      then ptr else ptr + 1#64) = ptr + BitVec.ofNat 64 l_lo01 := by
    simp only [l_lo01, lb01, BitVec.ule_iff_le, bv8_zext32_le_iff]
    by_cases h : l1.toNat < l0.toNat
    · have hnot : ¬ l0.toNat ≤ l1.toNat := by omega
      simp [hnot, h]
    · have hle : l0.toNat ≤ l1.toNat := by omega
      simp [hle, h]
  have hL_hi01 : (if (BitVec.zeroExtend 32 l1).ult (BitVec.zeroExtend 32 l0) = true
      then ptr else ptr + 1#64) = ptr + BitVec.ofNat 64 l_hi01 := by
    simp only [l_hi01, lb01, BitVec.ult_iff_lt, bv8_zext32_lt_iff]
    by_cases h : l1.toNat < l0.toNat <;> simp [h]
  have hL_hi23 : (if (BitVec.zeroExtend 32 l3).ult (BitVec.zeroExtend 32 l2) = true
      then 2#64 else 3#64) = BitVec.ofNat 64 l_hi23 := by
    simp only [l_hi23, lb23, BitVec.ult_iff_lt, bv8_zext32_lt_iff]
    by_cases h : l3.toNat < l2.toNat <;> simp [h]
  have hL_lo23 : (if (BitVec.zeroExtend 32 l2).ule (BitVec.zeroExtend 32 l3) = true
      then 2#64 else 3#64) = BitVec.ofNat 64 l_lo23 := by
    simp only [l_lo23, lb23, BitVec.ule_iff_le, bv8_zext32_le_iff]
    by_cases h : l3.toNat < l2.toNat
    · have hnot : ¬ l2.toNat ≤ l3.toNat := by omega
      simp [hnot, h]
    · have hle : l2.toNat ≤ l3.toNat := by omega
      simp [hle, h]
  have hr_hi01_lt : r_hi01 < 4 := by dsimp [r_hi01]; split <;> omega
  have hr_lo01_lt : r_lo01 < 4 := by dsimp [r_lo01]; split <;> omega
  have hr_hi23_lt : r_hi23 < 4 := by dsimp [r_hi23]; split <;> omega
  have hr_lo23_lt : r_lo23 < 4 := by dsimp [r_lo23]; split <;> omega
  have hl_hi01_lt : l_hi01 < 4 := by dsimp [l_hi01]; split <;> omega
  have hl_lo01_lt : l_lo01 < 4 := by dsimp [l_lo01]; split <;> omega
  have hl_hi23_lt : l_hi23 < 4 := by dsimp [l_hi23]; split <;> omega
  have hl_lo23_lt : l_lo23 < 4 := by dsimp [l_lo23]; split <;> omega
  have hr_m1_lt : r_m1 < 4 := by dsimp [r_m1, r_x4]; split; exact hr_lo01_lt; split; exact hr_lo23_lt; exact hr_hi01_lt
  have hr_m2_lt : r_m2 < 4 := by dsimp [r_m2, r_x8]; split; exact hr_hi23_lt; split; exact hr_hi01_lt; exact hr_lo23_lt
  have hl_m1_lt : l_m1 < 4 := by dsimp [l_m1, l_x4]; split; exact hl_lo01_lt; split; exact hl_lo23_lt; exact hl_hi01_lt
  have hl_m2_lt : l_m2 < 4 := by dsimp [l_m2, l_x8]; split; exact hl_hi23_lt; split; exact hl_hi01_lt; exact hl_lo23_lt
  buf_enter
  buf_pure
  -- Loads 1..6: r1, r0, r3, r2, l0, l3
  buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs (hRAdd 1) (by omega) (by omega)
  buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs rfl (by omega) (by omega)
  buf_pure
  buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs (hRAdd 3) (by omega) (by omega)
  buf_pure
  buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs (hRAdd 2) (by omega) (by omega)
  buf_load 0; · exact bufCell_read_u8List_addr ptr ptr .full xs (i := 0) (by simp) (by omega) (by omega)
  buf_pure
  buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs rfl (by omega) (by omega)
  buf_pure
  -- Loads 7..10: rp0, rp1, rp3, rp2
  buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs hR_lo01 (by omega) (by omega)
  buf_pure
  buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs hR_hi01 (by omega) (by omega)
  buf_pure
  buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs (by rw [hR_hi23]; exact hRAdd r_hi23) (by omega) (by omega)
  buf_pure
  buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs (by rw [hR_lo23]; exact hRAdd r_lo23) (by omega) (by omega)
  buf_pure
  -- Loads 11..16: l1, l2, lp0, lp1, lp3, lp2
  buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs rfl (by omega) (by omega)
  buf_pure
  buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs rfl (by omega) (by omega)
  buf_pure
  buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs hL_lo01 (by omega) (by omega)
  buf_pure
  buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs hL_hi01 (by omega) (by omega)
  buf_pure
  buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs (by rw [hL_hi23]) (by omega) (by omega)
  buf_pure
  buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs (by rw [hL_lo23]) (by omega) (by omega)
  buf_pure
  -- Normalize the 4 loaded values to `rp0..rp3`, `lp0..lp3` and step loads 17..20 + stores 1..8
  simp only [hGetR r_lo01 hr_lo01_lt, hGetR r_hi01 hr_hi01_lt, hGetR r_hi23 hr_hi23_lt, hGetR r_lo23 hr_lo23_lt,
    hGetL l_lo01 hl_lo01_lt, hGetL l_hi01 hl_hi01_lt, hGetL l_hi23 hl_hi23_lt, hGetL l_lo23 hl_lo23_lt]
  -- Normalize `r_hi01`, `r_lo01`, `l_hi01`, `l_lo01`, `r_hi23`, `r_lo23`, `l_hi23`, `l_lo23`
  have hR_hi01_bv : BitVec.zeroExtend 64
      (if (BitVec.zeroExtend 32 r1).ult (BitVec.zeroExtend 32 r0) = true then 0#32 else 1#32) =
      BitVec.ofNat 64 r_hi01 := by
    simp only [r_hi01, rb01, BitVec.ult_iff_lt, bv8_zext32_lt_iff]
    by_cases h : r1.toNat < r0.toNat <;> simp [h] <;> decide
  have hR_lo01_bv : BitVec.zeroExtend 64
      (if (BitVec.zeroExtend 32 r0).ule (BitVec.zeroExtend 32 r1) = true then 0#32 else 1#32) =
      BitVec.ofNat 64 r_lo01 := by
    simp only [r_lo01, rb01, BitVec.ule_iff_le, bv8_zext32_le_iff]
    by_cases h : r1.toNat < r0.toNat
    · have hnot : ¬ r0.toNat ≤ r1.toNat := by omega
      simp [hnot, h]
    · have hle : r0.toNat ≤ r1.toNat := by omega
      simp [hle, h]
  have hL_hi01_bv : BitVec.zeroExtend 64
      (if (BitVec.zeroExtend 32 l1).ult (BitVec.zeroExtend 32 l0) = true then 0#32 else 1#32) =
      BitVec.ofNat 64 l_hi01 := by
    simp only [l_hi01, lb01, BitVec.ult_iff_lt, bv8_zext32_lt_iff]
    by_cases h : l1.toNat < l0.toNat <;> simp [h] <;> decide
  have hL_lo01_bv : BitVec.zeroExtend 64
      (if (BitVec.zeroExtend 32 l0).ule (BitVec.zeroExtend 32 l1) = true then 0#32 else 1#32) =
      BitVec.ofNat 64 l_lo01 := by
    simp only [l_lo01, lb01, BitVec.ule_iff_le, bv8_zext32_le_iff]
    by_cases h : l1.toNat < l0.toNat
    · have hnot : ¬ l0.toNat ≤ l1.toNat := by omega
      simp [hnot, h]
    · have hle : l0.toNat ≤ l1.toNat := by omega
      simp [hle, h]
  dsimp only [r0, r1, r2, r3, l0, l1, l2, l3] at hR_hi01_bv hR_lo01_bv hR_hi23 hR_lo23 hL_hi01_bv hL_lo01_bv hL_hi23 hL_lo23
  simp only [hR_hi01_bv, hR_lo01_bv, hR_hi23, hR_lo23, hL_hi01_bv, hL_lo01_bv, hL_hi23, hL_lo23]
  have hIfNatBv : ∀ (c : Bool) (a b : Nat),
      (if c = true then BitVec.ofNat 64 a else BitVec.ofNat 64 b) = BitVec.ofNat 64 (if c = true then a else b) := by
    intro c a b; cases c <;> rfl
  have hUltToDec : ∀ (a b : BitVec 8),
      (BitVec.zeroExtend 32 a).ult (BitVec.zeroExtend 32 b) = decide (a.toNat < b.toNat) := by
    intro a b; apply Bool.eq_iff_iff.mpr; simp [BitVec.ult_iff_lt, bv8_zext32_lt_iff]
  simp only [hUltToDec, hIfNatBv]
  -- Now Load 17 (l_m1), Store 1 (l_s3 @ sc[3]), Loads 18..20 (r_m1, r_m2, l_m2), Stores 2..8!
  buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs rfl (Nat.lt_trans hl_m1_lt (by omega)) (by omega)
  buf_pure
  simp only [hUltToDec, hIfNatBv]
  buf_store 1
  · exact bufCell_write_u8List_addr scPtr _ sc0 _ rfl (by omega) (by omega)
  buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs (hRAdd r_m1) (by omega) (by omega)
  buf_pure
  buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs (hRAdd r_m2) (by omega) (by omega)
  buf_pure
  buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs rfl (Nat.lt_trans hl_m2_lt (by omega)) (by omega)
  buf_pure
  simp only [hGetR r_m1 hr_m1_lt, hGetR r_m2 hr_m2_lt, hGetL l_m1 hl_m1_lt, hGetL l_m2 hl_m2_lt]
  -- Coalesced L2 stores: w16 @ sc[0..1], w8 @ sc[2], w32 @ sc[mid..mid+3]
  buf_store 1
  · exact bufCell_write_u8List_w16_pair scPtr _ _ _ (by simp; omega) (by simp; omega)
  buf_store 1
  · exact bufCell_write_u8List_addr scPtr _ _ _ rfl (by simp; omega) (by simp; omega)
  buf_pure 3
  buf_store 1
  · exact bufCell_write_u8List_w32_quad scPtr _ _ _ _ _ (by simp; omega) (by simp; omega)
  buf_br
  refine BufReachesAux.done _ _ _ _ ⟨_, by simp, ?_, ?_, rfl, rfl⟩
  · -- Left 4 elements = sort4NetIdx BitVec.toNat l0 l1 l2 l3
    rw [drift_list_take_set_ge _ (mid + 3) 4 _ (by omega),
      drift_list_take_set_ge _ (mid + 2) 4 _ (by omega),
      drift_list_take_set_ge _ (mid + 1) 4 _ (by omega),
      drift_list_take_set_ge _ mid 4 _ (by omega),
      list_take4_of_set4 sc0 (by omega), list_take4_xs xs (by omega)]
    have hNet := StableSortedByKey.of_sort4NetIdx (key := BitVec.toNat) l0 l1 l2 l3
    have hEq : [BitVec.truncate 8 (if decide (lp2.toNat < lp0.toNat) = true
          then BitVec.zeroExtend 32 lp2 else BitVec.zeroExtend 32 lp0),
        BitVec.truncate 8 (if (BitVec.zeroExtend 32 lm2).ult (BitVec.zeroExtend 32 lm1) = true
          then BitVec.zeroExtend 32 lm2 else BitVec.zeroExtend 32 lm1),
        BitVec.truncate 8 (if (BitVec.zeroExtend 32 lm1).ult (BitVec.zeroExtend 32 lm2) = true
          then BitVec.zeroExtend 32 lm2 else BitVec.zeroExtend 32 lm1),
        BitVec.truncate 8 (if decide (lp1.toNat < lp3.toNat) = true
          then BitVec.zeroExtend 32 lp3 else BitVec.zeroExtend 32 lp1)] =
        sort4NetIdx BitVec.toNat l0 l1 l2 l3 := by
      change _ = [if lb_lo = true then lp2 else lp0,
        if decide (lm2.toNat < lm1.toNat) = true then lm2 else lm1,
        if decide (lm2.toNat < lm1.toNat) = true then lm1 else lm2,
        if lb_hi = true then lp1 else lp3]
      simp only [lb_lo, lb_hi, BitVec.ult_iff_lt, bv8_zext32_lt_iff, decide_eq_true_eq]
      refine List.cons.injEq .. |>.mpr ⟨?_, List.cons.injEq .. |>.mpr ⟨?_, List.cons.injEq .. |>.mpr ⟨?_, List.cons.injEq .. |>.mpr ⟨?_, rfl⟩⟩⟩⟩
      · split <;> exact bv8_zext32_trunc8 _
      · split <;> exact bv8_zext32_trunc8 _
      · rw [show BitVec.truncate 8 (if lm1.toNat < lm2.toNat then BitVec.zeroExtend 32 lm2 else BitVec.zeroExtend 32 lm1) =
            if lm1.toNat < lm2.toNat then lm2 else lm1 by split <;> exact bv8_zext32_trunc8 _, bv8_max_hi_eq]
      · rw [show BitVec.truncate 8 (if lp1.toNat < lp3.toNat then BitVec.zeroExtend 32 lp3 else BitVec.zeroExtend 32 lp1) =
            if lp1.toNat < lp3.toNat then lp3 else lp1 by split <;> exact bv8_zext32_trunc8 _, bv8_max_hi_eq]
    rw [hEq]; exact hNet
  · -- Right 4 elements = sort4NetIdx BitVec.toNat r0 r1 r2 r3
    rw [list_drop_take4_of_set4 _ (by simp; omega), list_drop_take4_xs xs hMid4]
    have hNet := StableSortedByKey.of_sort4NetIdx (key := BitVec.toNat) r0 r1 r2 r3
    have hEq : [BitVec.truncate 8 (if decide (rp2.toNat < rp0.toNat) = true
          then BitVec.zeroExtend 32 rp2 else BitVec.zeroExtend 32 rp0),
        BitVec.truncate 8 (if (BitVec.zeroExtend 32 rm2).ult (BitVec.zeroExtend 32 rm1) = true
          then BitVec.zeroExtend 32 rm2 else BitVec.zeroExtend 32 rm1),
        BitVec.truncate 8 (if (BitVec.zeroExtend 32 rm1).ult (BitVec.zeroExtend 32 rm2) = true
          then BitVec.zeroExtend 32 rm2 else BitVec.zeroExtend 32 rm1),
        BitVec.truncate 8 (if decide (rp1.toNat < rp3.toNat) = true
          then BitVec.zeroExtend 32 rp3 else BitVec.zeroExtend 32 rp1)] =
        sort4NetIdx BitVec.toNat r0 r1 r2 r3 := by
      change _ = [if rb_lo = true then rp2 else rp0,
        if decide (rm2.toNat < rm1.toNat) = true then rm2 else rm1,
        if decide (rm2.toNat < rm1.toNat) = true then rm1 else rm2,
        if rb_hi = true then rp1 else rp3]
      simp only [rb_lo, rb_hi, BitVec.ult_iff_lt, bv8_zext32_lt_iff, decide_eq_true_eq]
      refine List.cons.injEq .. |>.mpr ⟨?_, List.cons.injEq .. |>.mpr ⟨?_, List.cons.injEq .. |>.mpr ⟨?_, List.cons.injEq .. |>.mpr ⟨?_, rfl⟩⟩⟩⟩
      · split <;> exact bv8_zext32_trunc8 _
      · split <;> exact bv8_zext32_trunc8 _
      · rw [show BitVec.truncate 8 (if rm1.toNat < rm2.toNat then BitVec.zeroExtend 32 rm2 else BitVec.zeroExtend 32 rm1) =
            if rm1.toNat < rm2.toNat then rm2 else rm1 by split <;> exact bv8_zext32_trunc8 _, bv8_max_hi_eq]
      · rw [show BitVec.truncate 8 (if rp1.toNat < rp3.toNat then BitVec.zeroExtend 32 rp3 else BitVec.zeroExtend 32 rp1) =
            if rp1.toNat < rp3.toNat then rp3 else rp1 by split <;> exact bv8_zext32_trunc8 _, bv8_max_hi_eq]
    rw [hEq]; exact hNet

/-! ## 7. Combined `blk 52 → blk 78`, `blk 51 → blk 52`, and Tier-0 `driftQuicksortU8_small_wp` -/

/-- Chained `BufReaches` from `blk 52` through left insertion sort, right insertion sort,
    and bidirectional merge to `blk 78` (`ret []`). -/
private theorem dq8_small_from_blk52_buf
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr scPtr : BitVec 64) (xs sc0 : List (BitVec 8)) (initLen : Nat)
    (hLenLo : 2 ≤ xs.length) (hLenHi : xs.length ≤ 32)
    (hScLen : xs.length ≤ sc0.length) (hScBound : sc0.length ≤ 2 ^ 63)
    (hScVa : scPtr.toNat + sc0.length < 2 ^ 64)
    (hInitPos : 1 ≤ initLen) (hInitLe : initLen ≤ xs.length / 2)
    (hL0 : StableSortedByKey BitVec.toNat (xs.take initLen) (sc0.take initLen))
    (hR0 : StableSortedByKey BitVec.toNat ((xs.drop (xs.length / 2)).take initLen)
      ((sc0.drop (xs.length / 2)).take initLen)) :
    BufReaches dq8Pfn symAddr ab tls
      (fun out m' => ∃ ys scF : List (BitVec 8),
        scF.length = sc0.length ∧
        StableSortedByKey BitVec.toNat xs ys ∧
        out = .ret [] [] ∧
        m' = [BufCell.init ptr .full (u8ListBytes ys),
              BufCell.init scPtr .full (u8ListBytes scF)])
      52 [.int .w64 (BitVec.ofNat 64 initLen), .int .w64 scPtr, .int .w64 ptr,
          .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 (BitVec.ofNat 64 (xs.length / 2))] []
      [BufCell.init ptr .full (u8ListBytes xs),
       BufCell.init scPtr .full (u8ListBytes sc0)] := by
  let mid := xs.length / 2
  refine dq8_bufReaches_bind
    (dq8_small_left_insert_buf symAddr ab tls ptr scPtr xs sc0 initLen
      hLenLo hLenHi hScLen hScBound hInitPos hInitLe hL0)
    (fun _ _ _ ⟨_, _, _, _, hOut, _⟩ => by cases hOut)
    (fun nb nvs nrs m1 ⟨sc1, h1Len, h1Drop, h1L, hOut, hm1⟩ => ?_)
  cases hOut; subst hm1
  have hR1 : StableSortedByKey BitVec.toNat ((xs.drop mid).take initLen)
      ((sc1.drop mid).take initLen) := by rw [h1Drop]; exact hR0
  refine dq8_bufReaches_bind
    (dq8_small_right_insert_buf symAddr ab tls ptr scPtr xs sc1 initLen
      hLenLo hLenHi (by omega) (by omega) hInitPos (by omega) hR1)
    (fun _ _ _ ⟨_, _, _, _, hOut, _⟩ => by cases hOut)
    (fun nb nvs nrs m2 ⟨sc2, h2Len, h2Take, h2R, hOut, hm2⟩ => ?_)
  cases hOut; subst hm2
  have h2L : StableSortedByKey BitVec.toNat (xs.take mid) (sc2.take mid) := by
    rw [h2Take]; exact h1L
  refine dq8_bufReaches_bind
    (dq8_small_bimerge_buf symAddr ab tls ptr scPtr xs sc2
      hLenLo hLenHi (by omega) (by omega) (by omega) h2L h2R)
    (fun vals nrs m3 ⟨ys, hSt, hOut, hm3⟩ => ⟨ys, sc2, by omega, hSt, hOut, hm3⟩)
    (fun _ _ _ _ ⟨_, _, hOut, _⟩ => by cases hOut)

/-- Pure `BufReaches` proof for `blk 51` (`2 ≤ len ≤ 7`, 1-element left/right seed → `blk 52`). -/
private theorem dq8_small_blk51_buf
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr scPtr : BitVec 64) (xs sc0 : List (BitVec 8))
    (hLenLo : 2 ≤ xs.length) (hLenHi : xs.length ≤ 7)
    (hScLen : xs.length ≤ sc0.length) (hScBound : sc0.length ≤ 2 ^ 63) :
    let mid := xs.length / 2
    BufReaches dq8Pfn symAddr ab tls
      (fun out m' => ∃ sc1 : List (BitVec 8),
        sc1.length = sc0.length ∧
        StableSortedByKey BitVec.toNat (xs.take 1) (sc1.take 1) ∧
        StableSortedByKey BitVec.toNat ((xs.drop mid).take 1) ((sc1.drop mid).take 1) ∧
        out = .jump 52 [.int .w64 1#64, .int .w64 scPtr, .int .w64 ptr,
          .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 (BitVec.ofNat 64 mid)] [] ∧
        m' = [BufCell.init ptr .full (u8ListBytes xs),
              BufCell.init scPtr .full (u8ListBytes sc1)])
      51 [.int .w64 scPtr, .int .w64 ptr,
          .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 (BitVec.ofNat 64 mid)] []
      [BufCell.init ptr .full (u8ListBytes xs),
       BufCell.init scPtr .full (u8ListBytes sc0)] := by
  intro mid
  have hMidLo : 1 ≤ mid := by omega
  have hMidLt : mid < xs.length := by omega
  buf_enter
  buf_load 0; · exact bufCell_read_u8List_addr ptr ptr .full xs (i := 0) (by simp) (by omega) (by omega)
  buf_pure 1
  buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs rfl hMidLt (by omega)
  buf_store 1; · exact bufCell_write_u8List_addr scPtr scPtr sc0 _ (i := 0) (by simp) (by omega) (by omega)
  buf_pure 1
  buf_store 1; · exact bufCell_write_u8List_addr scPtr _ (sc0.set 0 xs[0]) _ rfl (by simp; omega) (by simp; omega)
  buf_pure 1; buf_br
  refine BufReachesAux.done _ _ _ _ ⟨(sc0.set 0 xs[0]).set mid xs[mid], by simp, ?_, ?_, rfl, rfl⟩
  · have h1 : ((sc0.set 0 xs[0]).set mid xs[mid]).take 1 = [xs[0]] := by
      rw [drift_list_take_set_ge _ mid 1 _ (by omega)]
      apply List.ext_getElem (by simp; omega)
      intro i hi1 hi2; have : i = 0 := by simp at hi2; omega
      subst this; simp [List.getElem_take]
    have h2 : xs.take 1 = [xs[0]] := by
      apply List.ext_getElem (by simp; omega)
      intro i hi1 hi2; have : i = 0 := by simp at hi2; omega
      subst this; simp [List.getElem_take]
    rw [h1, h2]; exact StableSortedByKey.singleton _
  · have h1 : (((sc0.set 0 xs[0]).set mid xs[mid]).drop mid).take 1 = [xs[mid]] := by
      rw [list_drop_set_ge _ xs[mid] (Nat.le_refl _), Nat.sub_self]
      apply List.ext_getElem (by simp; omega)
      intro i hi1 hi2; have : i = 0 := by simp at hi2; omega
      subst this; simp [List.getElem_take]
    have h2 : (xs.drop mid).take 1 = [xs[mid]] := by
      apply List.ext_getElem (by simp; omega)
      intro i hi1 hi2; have : i = 0 := by simp at hi2; omega
      subst this; simp [List.getElem_take, List.getElem_drop]
    rw [h1, h2]; exact StableSortedByKey.singleton _

private theorem bv64_lshr_one_ofNat (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n) >>> 1 = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]
  exact Nat.shiftRight_eq_div_pow n 1

private theorem dq8_ptsToUninit_split4 (scPtr : BitVec 64) (len scLen : Nat)
    (hLen : 16 ≤ len) (hCap : len + 16 ≤ scLen) (hBound : scLen ≤ 2 ^ 63) :
    let mid := len / 2
    ptsToUninit scPtr scLen ⊢
      ptsToUninit scPtr 8 ∗
      ptsToUninit (scPtr + 8#64) (mid - 8) ∗
      ptsToUninit (scPtr + BitVec.ofNat 64 mid) 8 ∗
      ptsToUninit (scPtr + BitVec.ofNat 64 (mid + 8)) (len - (mid + 8)) ∗
      ptsToUninit (scPtr + BitVec.ofNat 64 len) 8 ∗
      ptsToUninit (scPtr + BitVec.ofNat 64 len + 8#64) 8 ∗
      ptsToUninit (scPtr + BitVec.ofNat 64 (len + 16)) (scLen - (len + 16)) := by
  intro mid
  have h1 := ptsToUninit_split_ent scPtr len scLen (by omega) (by omega)
  have h2 := ptsToUninit_split_ent scPtr mid len (by omega) (by omega)
  have h3 := ptsToUninit_split_ent scPtr 8 mid (by omega) (by omega)
  have h4 := ptsToUninit_split_ent (scPtr + BitVec.ofNat 64 mid) 8 (len - mid) (by omega) (by omega)
  have h5 := ptsToUninit_split_ent (scPtr + BitVec.ofNat 64 len) 16 (scLen - len) (by omega) (by omega)
  have h6 := ptsToUninit_split_ent (scPtr + BitVec.ofNat 64 len) 8 16 (by omega) (by omega)
  have hSubMid : len - mid - 8 = len - (mid + 8) := by omega
  have hSub16 : scLen - len - 16 = scLen - (len + 16) := by omega
  rw [bv64_add_add_ofNat scPtr mid 8, hSubMid] at h4
  rw [bv64_add_add_ofNat scPtr len 16, hSub16] at h5
  refine Entails.trans h1 ?_
  refine Entails.trans (sepConj_mono h2 h5) ?_
  refine Entails.trans (sepConj_mono (sepConj_mono h3 h4) (sepConj_mono h6 Entails.rfl)) ?_
  sep_perm

private theorem dq8_ptsTo_join4 (scPtr : BitVec 64) (ysL g1 ysR g2 : List (BitVec 8))
    (mid len : Nat)
    (hL : ysL.length = 8) (hG1 : g1.length = mid - 8)
    (hR : ysR.length = 8) (hG2 : g2.length = len - (mid + 8))
    (hMid : 8 ≤ mid) (hLen : mid + 8 ≤ len) (hBound : len ≤ 2 ^ 63) :
    (ptsTo scPtr .full (u8ListBytes ysL) ∗
     ptsTo (scPtr + 8#64) .full (u8ListBytes g1) ∗
     ptsTo (scPtr + BitVec.ofNat 64 mid) .full (u8ListBytes ysR) ∗
     ptsTo (scPtr + BitVec.ofNat 64 (mid + 8)) .full (u8ListBytes g2)) ⊢
      ptsTo scPtr .full (u8ListBytes (ysL ++ g1 ++ ysR ++ g2)) := by
  have h12 : ptsTo scPtr .full (u8ListBytes (ysL ++ g1)) =
      ptsTo scPtr .full (u8ListBytes ysL) ∗ ptsTo (scPtr + 8#64) .full (u8ListBytes g1) := by
    rw [u8ListBytes_append, AtomSep.ptsTo_append (by simp [u8ListBytes_length, hL, hG1]; omega)]
    simp [u8ListBytes_length, hL]
  have h34 : ptsTo (scPtr + BitVec.ofNat 64 mid) .full (u8ListBytes (ysR ++ g2)) =
      ptsTo (scPtr + BitVec.ofNat 64 mid) .full (u8ListBytes ysR) ∗
      ptsTo (scPtr + BitVec.ofNat 64 (mid + 8)) .full (u8ListBytes g2) := by
    rw [u8ListBytes_append, AtomSep.ptsTo_append (by simp [u8ListBytes_length, hR, hG2]; omega)]
    simp only [u8ListBytes_length, hR]
    rw [bv64_add_add_ofNat scPtr mid 8]
  have hAll : ptsTo scPtr .full (u8ListBytes ((ysL ++ g1) ++ (ysR ++ g2))) =
      ptsTo scPtr .full (u8ListBytes (ysL ++ g1)) ∗
      ptsTo (scPtr + BitVec.ofNat 64 mid) .full (u8ListBytes (ysR ++ g2)) := by
    rw [u8ListBytes_append, AtomSep.ptsTo_append (by simp [u8ListBytes_length, hL, hG1, hR, hG2]; omega)]
    have hLen12 : (u8ListBytes (ysL ++ g1)).length = mid := by
      simp [u8ListBytes_length, hL, hG1]; omega
    rw [hLen12]
  have hAssoc : ysL ++ g1 ++ ysR ++ g2 = (ysL ++ g1) ++ (ysR ++ g2) := by simp [List.append_assoc]
  rw [hAssoc, hAll, h12, h34]
  sep_perm

private theorem dq8_reclaim_sc4 (scPtr : BitVec 64) (scF : List (BitVec 8)) (len scLen : Nat)
    (hLenF : scF.length = len) (hCap : len + 16 ≤ scLen) (hBound : scLen ≤ 2 ^ 63) :
    (ptsTo scPtr .full (u8ListBytes scF) ∗
     ptsToUninit (scPtr + BitVec.ofNat 64 len) 8 ∗
     ptsToUninit (scPtr + BitVec.ofNat 64 len + 8#64) 8 ∗
     ptsToUninit (scPtr + BitVec.ofNat 64 (len + 16)) (scLen - (len + 16))) ⊢
      |==> ptsToUninit scPtr scLen := by
  have hU1 : ptsTo scPtr .full (u8ListBytes scF) ⊢ |==> ptsToUninit scPtr len := by
    rw [← hLenF]; exact ptsTo_u8List_to_uninit scPtr scF
  have hM16 : (ptsToUninit (scPtr + BitVec.ofNat 64 len) 8 ∗
      ptsToUninit (scPtr + BitVec.ofNat 64 len + 8#64) 8) ⊢
      ptsToUninit (scPtr + BitVec.ofNat 64 len) 16 :=
    ptsToUninit_merge_ent (scPtr + BitVec.ofNat 64 len) 8 16 (by omega) (by omega)
  have hMtail : (ptsToUninit (scPtr + BitVec.ofNat 64 len) 16 ∗
      ptsToUninit (scPtr + BitVec.ofNat 64 (len + 16)) (scLen - (len + 16))) ⊢
      ptsToUninit (scPtr + BitVec.ofNat 64 len) (scLen - len) := by
    have h := ptsToUninit_merge_ent (scPtr + BitVec.ofNat 64 len) 16 (scLen - len) (by omega) (by omega)
    rw [bv64_add_add_ofNat scPtr len 16, show scLen - len - 16 = scLen - (len + 16) by omega] at h
    exact h
  have hMall : (ptsToUninit scPtr len ∗ ptsToUninit (scPtr + BitVec.ofNat 64 len) (scLen - len)) ⊢
      ptsToUninit scPtr scLen :=
    ptsToUninit_merge_ent scPtr len scLen (by omega) (by omega)
  refine Entails.trans (sepConj_mono hU1 (bupd_intro _)) ?_
  refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToUninit scPtr len ∗
    ((ptsToUninit (scPtr + BitVec.ofNat 64 len) 8 ∗ ptsToUninit (scPtr + BitVec.ofNat 64 len + 8#64) 8) ∗
      ptsToUninit (scPtr + BitVec.ofNat 64 (len + 16)) (scLen - (len + 16)))) ?_
  exact Entails.trans (sepConj_mono Entails.rfl (Entails.trans (sepConj_mono hM16 Entails.rfl) hMtail)) hMall

private theorem dq8_reclaim_sc2 (scPtr : BitVec 64) (scF : List (BitVec 8)) (len scLen : Nat)
    (hLenF : scF.length = len) (hCap : len ≤ scLen) (hBound : scLen ≤ 2 ^ 63) :
    (ptsTo scPtr .full (u8ListBytes scF) ∗
     ptsToUninit (scPtr + BitVec.ofNat 64 len) (scLen - len)) ⊢
      |==> ptsToUninit scPtr scLen := by
  have hU1 : ptsTo scPtr .full (u8ListBytes scF) ⊢ |==> ptsToUninit scPtr len := by
    rw [← hLenF]; exact ptsTo_u8List_to_uninit scPtr scF
  refine Entails.trans (sepConj_mono hU1 (bupd_intro _)) ?_
  refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
  exact ptsToUninit_merge_ent scPtr len scLen hCap (by omega)

/-- Branch `2 ≤ xs.length ≤ 7` (`blk 51 → blk 78`). -/
private theorem dq8_small_blk51_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {d : Nat} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (hPostBupd : (|==> post []) ⊢ post [])
    (ptr scPtr : BitVec 64) (xs : List (BitVec 8)) (scLen : Nat) (F : SepProp)
    (hGe2 : 2 ≤ xs.length) (hLe7 : xs.length ≤ 7)
    (hCap : xs.length + 16 ≤ scLen) (hScBound : scLen ≤ 2 ^ 63)
    (hScVaAll : scPtr.toNat + scLen < 2 ^ 64)
    (hPost : ∀ ys : List (BitVec 8), StableSortedByKey BitVec.toNat xs ys →
      (ptsTo ptr .full (u8ListBytes ys) ∗ ptsToUninit scPtr scLen ∗ F) ⊢ post []) :
    (ptsTo ptr .full (u8ListBytes xs) ∗ ptsToUninit scPtr scLen ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU8_l2 ab post tailPost onExit
        51 [.int .w64 scPtr, .int .w64 ptr,
            .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 (BitVec.ofNat 64 (xs.length / 2))] := by
  refine Entails.trans (sepConj_mono Entails.rfl
    (sepConj_mono (ptsToUninit_split_ent scPtr xs.length scLen (by omega) (by omega)) Entails.rfl)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToUninit scPtr xs.length ∗ (ptsTo ptr .full (u8ListBytes xs) ∗
      ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) (scLen - xs.length) ∗ F)) ?_
  refine dq8_wpBlockTerm_elim_uninit (by decide) fun sc0 hSc0Len => ?_
  have hScVa : scPtr.toNat + sc0.length < 2 ^ 64 := by omega
  have hReach := dq8_bufReaches_bind
    (dq8_small_blk51_buf ext.symAddr ab cfg.tlsBase ptr scPtr xs sc0
      hGe2 hLe7 (by omega) (by omega))
    (fun _ _ _ ⟨_, _, _, _, hOut, _⟩ => by cases hOut)
    (fun nb nvs nrs m1 ⟨sc1, h1Len, h1L, h1R, hOut, hm1⟩ => by
      cases hOut; subst hm1
      have h := dq8_small_from_blk52_buf ext.symAddr ab cfg.tlsBase ptr scPtr xs sc1 1
        hGe2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1L h1R
      rw [h1Len] at h; exact h)
  have hWp := dq8_wpBlockTerm_of_bufReaches_empty (P := P) (ext := ext) (cfg := cfg)
    (onExit := onExit) (d := d) (post := post) (tailPost := tailPost)
    (F := ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) (scLen - xs.length) ∗ F)
    hReach
    (fun _ _ _ _ ⟨_, _, _, _, hOut, _⟩ => by cases hOut)
    (fun vals _ m' ⟨ys, scF, hFLen, hSt, hOut, hm'⟩ => by
      cases hOut; subst hm'
      change ((ptsTo ptr .full (u8ListBytes ys) ∗
        (ptsTo scPtr .full (u8ListBytes scF) ∗ emp)) ∗
        (ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) (scLen - xs.length) ∗ F)) ⊢ _
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo scPtr .full (u8ListBytes scF) ∗
          ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) (scLen - xs.length)) ∗
        (ptsTo ptr .full (u8ListBytes ys) ∗ F)) ?_
      refine Entails.trans (sepConj_mono
        (dq8_reclaim_sc2 scPtr scF xs.length scLen (by omega) (by omega) hScBound)
        (bupd_intro _)) ?_
      refine Entails.trans (bupd_sepConj _ _) (Entails.trans (bupd_mono ?_) hPostBupd)
      refine Entails.trans (by sep_perm : _ ⊢
        ptsTo ptr .full (u8ListBytes ys) ∗ ptsToUninit scPtr scLen ∗ F) ?_
      exact hPost ys hSt)
  change ((ptsTo ptr .full (u8ListBytes xs) ∗
    (ptsTo scPtr .full (u8ListBytes sc0) ∗ emp)) ∗
    (ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) (scLen - xs.length) ∗ F)) ⊢ _ at hWp
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo ptr .full (u8ListBytes xs) ∗ (ptsTo scPtr .full (u8ListBytes sc0) ∗ emp)) ∗
    (ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) (scLen - xs.length) ∗ F)) ?_
  exact hWp

/-- Branch `8 ≤ xs.length ≤ 15` (`blk 50 → blk 78`). -/
private theorem dq8_small_blk50_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {d : Nat} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (hPostBupd : (|==> post []) ⊢ post [])
    (ptr scPtr : BitVec 64) (xs : List (BitVec 8)) (scLen : Nat) (F : SepProp)
    (hGe8 : 8 ≤ xs.length) (hLe15 : xs.length ≤ 15)
    (hCap : xs.length + 16 ≤ scLen) (hScBound : scLen ≤ 2 ^ 63)
    (hScVaAll : scPtr.toNat + scLen < 2 ^ 64)
    (hPost : ∀ ys : List (BitVec 8), StableSortedByKey BitVec.toNat xs ys →
      (ptsTo ptr .full (u8ListBytes ys) ∗ ptsToUninit scPtr scLen ∗ F) ⊢ post []) :
    (ptsTo ptr .full (u8ListBytes xs) ∗ ptsToUninit scPtr scLen ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU8_l2 ab post tailPost onExit
        50 [.int .w64 scPtr, .int .w64 ptr,
            .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 (BitVec.ofNat 64 (xs.length / 2))] := by
  refine Entails.trans (sepConj_mono Entails.rfl
    (sepConj_mono (ptsToUninit_split_ent scPtr xs.length scLen (by omega) (by omega)) Entails.rfl)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToUninit scPtr xs.length ∗ (ptsTo ptr .full (u8ListBytes xs) ∗
      ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) (scLen - xs.length) ∗ F)) ?_
  refine dq8_wpBlockTerm_elim_uninit (by decide) fun sc0 hSc0Len => ?_
  have hScVa : scPtr.toNat + sc0.length < 2 ^ 64 := by omega
  have hReach := dq8_bufReaches_bind
    (dq8_small_blk50_buf ext.symAddr ab cfg.tlsBase ptr scPtr xs sc0
      hGe8 hLe15 (by omega) (by omega))
    (fun _ _ _ ⟨_, _, _, _, hOut, _⟩ => by cases hOut)
    (fun nb nvs nrs m1 ⟨sc1, h1Len, h1L, h1R, hOut, hm1⟩ => by
      cases hOut; subst hm1
      have h := dq8_small_from_blk52_buf ext.symAddr ab cfg.tlsBase ptr scPtr xs sc1 4
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1L h1R
      rw [h1Len] at h; exact h)
  have hWp := dq8_wpBlockTerm_of_bufReaches_empty (P := P) (ext := ext) (cfg := cfg)
    (onExit := onExit) (d := d) (post := post) (tailPost := tailPost)
    (F := ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) (scLen - xs.length) ∗ F)
    hReach
    (fun _ _ _ _ ⟨_, _, _, _, hOut, _⟩ => by cases hOut)
    (fun vals _ m' ⟨ys, scF, hFLen, hSt, hOut, hm'⟩ => by
      cases hOut; subst hm'
      change ((ptsTo ptr .full (u8ListBytes ys) ∗
        (ptsTo scPtr .full (u8ListBytes scF) ∗ emp)) ∗
        (ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) (scLen - xs.length) ∗ F)) ⊢ _
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo scPtr .full (u8ListBytes scF) ∗
          ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) (scLen - xs.length)) ∗
        (ptsTo ptr .full (u8ListBytes ys) ∗ F)) ?_
      refine Entails.trans (sepConj_mono
        (dq8_reclaim_sc2 scPtr scF xs.length scLen (by omega) (by omega) hScBound)
        (bupd_intro _)) ?_
      refine Entails.trans (bupd_sepConj _ _) (Entails.trans (bupd_mono ?_) hPostBupd)
      refine Entails.trans (by sep_perm : _ ⊢
        ptsTo ptr .full (u8ListBytes ys) ∗ ptsToUninit scPtr scLen ∗ F) ?_
      exact hPost ys hSt)
  change ((ptsTo ptr .full (u8ListBytes xs) ∗
    (ptsTo scPtr .full (u8ListBytes sc0) ∗ emp)) ∗
    (ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) (scLen - xs.length) ∗ F)) ⊢ _ at hWp
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo ptr .full (u8ListBytes xs) ∗ (ptsTo scPtr .full (u8ListBytes sc0) ∗ emp)) ∗
    (ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) (scLen - xs.length) ∗ F)) ?_
  exact hWp

/-- Branch `16 ≤ xs.length ≤ 32` (`blk 4 → blk 78`, two `sort8_stable<u8>` calls). -/
private theorem dq8_small_blk4_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {d : Nat} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (hP2 : P.fns 2 = none)
    (hSort8 : ∀ dq (sub : List (BitVec 8)),
      ext.calls 2 15 (V4CallSpec.ofCallSpecExact 15 3 0 (sort8StableU8Spec dq sub)))
    (hPostBupd : (|==> post []) ⊢ post [])
    (ptr scPtr : BitVec 64) (xs : List (BitVec 8)) (scLen : Nat) (F : SepProp)
    (hGe16 : 16 ≤ xs.length) (hLe32 : xs.length ≤ 32)
    (hCap : xs.length + 16 ≤ scLen) (hScBound : scLen ≤ 2 ^ 63)
    (hScVaAll : scPtr.toNat + scLen < 2 ^ 64)
    (hPost : ∀ ys : List (BitVec 8), StableSortedByKey BitVec.toNat xs ys →
      (ptsTo ptr .full (u8ListBytes ys) ∗ ptsToUninit scPtr scLen ∗ F) ⊢ post []) :
    (ptsTo ptr .full (u8ListBytes xs) ∗ ptsToUninit scPtr scLen ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU8_l2 ab post tailPost onExit
        4 [.int .w64 scPtr, .int .w64 ptr,
           .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 (BitVec.ofNat 64 (xs.length / 2))] := by
  let mid := xs.length / 2
  have hMidGe8 : 8 ≤ mid := by omega
  have hMid8Le : mid + 8 ≤ xs.length := by omega
  refine Entails.trans (sepConj_mono Entails.rfl
    (sepConj_mono (dq8_ptsToUninit_split4 scPtr xs.length scLen hGe16 hCap hScBound) Entails.rfl)) ?_
  prog_steps
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToUninit (scPtr + 8#64) (mid - 8) ∗
    (ptsToUninit (scPtr + BitVec.ofNat 64 (mid + 8)) (xs.length - (mid + 8)) ∗
      ptsTo ptr .full (u8ListBytes xs) ∗
      ptsToUninit scPtr 8 ∗
      ptsToUninit (scPtr + BitVec.ofNat 64 mid) 8 ∗
      ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) 8 ∗
      ptsToUninit (scPtr + BitVec.ofNat 64 xs.length + 8#64) 8 ∗
      ptsToUninit (scPtr + BitVec.ofNat 64 (xs.length + 16)) (scLen - (xs.length + 16)) ∗ F)) ?_
  refine dq8_elim_uninit_callN fun g1 hG1Len => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToUninit (scPtr + BitVec.ofNat 64 (mid + 8)) (xs.length - (mid + 8)) ∗
    (ptsTo (scPtr + 8#64) .full (u8ListBytes g1) ∗
      ptsTo ptr .full (u8ListBytes xs) ∗
      ptsToUninit scPtr 8 ∗
      ptsToUninit (scPtr + BitVec.ofNat 64 mid) 8 ∗
      ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) 8 ∗
      ptsToUninit (scPtr + BitVec.ofNat 64 xs.length + 8#64) 8 ∗
      ptsToUninit (scPtr + BitVec.ofNat 64 (xs.length + 16)) (scLen - (xs.length + 16)) ∗ F)) ?_
  refine dq8_elim_uninit_callN fun g2 hG2Len => ?_
  have hXsSplit : ptsTo ptr .full (u8ListBytes xs) =
      ptsTo ptr .full (u8ListBytes (xs.take 8)) ∗
      ptsTo (ptr + 8#64) .full (u8ListBytes ((xs.take mid).drop 8)) ∗
      ptsTo (ptr + BitVec.ofNat 64 mid) .full (u8ListBytes ((xs.drop mid).take 8)) ∗
      ptsTo (ptr + BitVec.ofNat 64 (mid + 8)) .full (u8ListBytes ((xs.drop mid).drop 8)) := by
    rw [u8Array_split_at ptr .full xs mid (by omega) (by omega),
      u8Array_split_at ptr .full (xs.take mid) 8 (by simp; omega) (by simp; omega),
      u8Array_split_at (ptr + BitVec.ofNat 64 mid) .full (xs.drop mid) 8
        (by simp; omega) (by simp; omega),
      List.take_take, Nat.min_eq_left hMidGe8, bv64_add_add_ofNat ptr mid 8]
    ac_rfl
  rw [hXsSplit]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo ptr .full (u8ListBytes (xs.take 8)) ∗
    ptsToUninit scPtr 8 ∗
    ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) 8 ∗
    (ptsTo (ptr + 8#64) .full (u8ListBytes ((xs.take mid).drop 8)) ∗
     ptsTo (ptr + BitVec.ofNat 64 mid) .full (u8ListBytes ((xs.drop mid).take 8)) ∗
     ptsTo (ptr + BitVec.ofNat 64 (mid + 8)) .full (u8ListBytes ((xs.drop mid).drop 8)) ∗
     ptsTo (scPtr + 8#64) .full (u8ListBytes g1) ∗
     ptsTo (scPtr + BitVec.ofNat 64 (mid + 8)) .full (u8ListBytes g2) ∗
     ptsToUninit (scPtr + BitVec.ofNat 64 mid) 8 ∗
     ptsToUninit (scPtr + BitVec.ofNat 64 xs.length + 8#64) 8 ∗
     ptsToUninit (scPtr + BitVec.ofNat 64 (xs.length + 16)) (scLen - (xs.length + 16)) ∗ F)) ?_
  refine dq8_sort8_call hP2 (hSort8 .full (xs.take 8)) rfl (by simp; omega) fun ysL hStL => ?_
  prog_steps
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo (ptr + BitVec.ofNat 64 mid) .full (u8ListBytes ((xs.drop mid).take 8)) ∗
    ptsToUninit (scPtr + BitVec.ofNat 64 mid) 8 ∗
    ptsToUninit (scPtr + BitVec.ofNat 64 xs.length + 8#64) 8 ∗
    (ptsTo ptr .full (u8ListBytes (xs.take 8)) ∗
     ptsTo (ptr + 8#64) .full (u8ListBytes ((xs.take mid).drop 8)) ∗
     ptsTo (ptr + BitVec.ofNat 64 (mid + 8)) .full (u8ListBytes ((xs.drop mid).drop 8)) ∗
     ptsTo scPtr .full (u8ListBytes ysL) ∗
     ptsTo (scPtr + 8#64) .full (u8ListBytes g1) ∗
     ptsTo (scPtr + BitVec.ofNat 64 (mid + 8)) .full (u8ListBytes g2) ∗
     ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) 8 ∗
     ptsToUninit (scPtr + BitVec.ofNat 64 (xs.length + 16)) (scLen - (xs.length + 16)) ∗ F)) ?_
  refine dq8_sort8_call hP2 (hSort8 .full ((xs.drop mid).take 8)) rfl (by simp; omega) fun ysR hStR => ?_
  prog_steps_block
  let sc0 := ysL ++ g1 ++ ysR ++ g2
  have hYsLLen : ysL.length = 8 := by rw [hStL.1.length_eq]; simp; omega
  have hYsRLen : ysR.length = 8 := by rw [hStR.1.length_eq]; simp; omega
  have hSc0Len : sc0.length = xs.length := by
    simp [sc0, hYsLLen, hG1Len, hYsRLen, hG2Len]; omega
  have hSc0Take8 : sc0.take 8 = ysL := by
    have hA : sc0 = ysL ++ (g1 ++ ysR ++ g2) := by simp [sc0, List.append_assoc]
    rw [hA, List.take_left' hYsLLen]
  have hSc0DropTake8 : (sc0.drop mid).take 8 = ysR := by
    have hA : sc0 = (ysL ++ g1) ++ (ysR ++ g2) := by simp [sc0, List.append_assoc]
    have hLen1 : (ysL ++ g1).length = mid := by simp [hYsLLen, hG1Len]; omega
    rw [hA, List.drop_left' hLen1, List.take_left' hYsRLen]
  have hScJoin := dq8_ptsTo_join4 scPtr ysL g1 ysR g2 mid xs.length
    hYsLLen hG1Len hYsRLen hG2Len hMidGe8 hMid8Le (by omega)
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo scPtr .full (u8ListBytes ysL) ∗
     ptsTo (scPtr + 8#64) .full (u8ListBytes g1) ∗
     ptsTo (scPtr + BitVec.ofNat 64 mid) .full (u8ListBytes ysR) ∗
     ptsTo (scPtr + BitVec.ofNat 64 (mid + 8)) .full (u8ListBytes g2)) ∗
    (ptsTo ptr .full (u8ListBytes (xs.take 8)) ∗
     ptsTo (ptr + 8#64) .full (u8ListBytes ((xs.take mid).drop 8)) ∗
     ptsTo (ptr + BitVec.ofNat 64 mid) .full (u8ListBytes ((xs.drop mid).take 8)) ∗
     ptsTo (ptr + BitVec.ofNat 64 (mid + 8)) .full (u8ListBytes ((xs.drop mid).drop 8))) ∗
    (ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) 8 ∗
     ptsToUninit (scPtr + BitVec.ofNat 64 xs.length + 8#64) 8 ∗
     ptsToUninit (scPtr + BitVec.ofNat 64 (xs.length + 16)) (scLen - (xs.length + 16)) ∗ F)) ?_
  refine Entails.trans (sepConj_mono hScJoin Entails.rfl) ?_
  rw [← hXsSplit]
  have hScVa : scPtr.toNat + sc0.length < 2 ^ 64 := by omega
  have hReach := dq8_small_from_blk52_buf ext.symAddr ab cfg.tlsBase ptr scPtr xs sc0 8
    (by omega) hLe32 (by omega) (by omega) hScVa (by omega) hMidGe8
    (by rw [hSc0Take8]; exact hStL) (by rw [hSc0DropTake8]; exact hStR)
  have hWp := dq8_wpBlockTerm_of_bufReaches_empty (P := P) (ext := ext) (cfg := cfg)
    (onExit := onExit) (d := d) (post := post) (tailPost := tailPost)
    (F := ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) 8 ∗
      ptsToUninit (scPtr + BitVec.ofNat 64 xs.length + 8#64) 8 ∗
      ptsToUninit (scPtr + BitVec.ofNat 64 (xs.length + 16)) (scLen - (xs.length + 16)) ∗ F)
    hReach
    (fun _ _ _ _ ⟨_, _, _, _, hOut, _⟩ => by cases hOut)
    (fun vals _ m' ⟨ys, scF, hFLen, hSt, hOut, hm'⟩ => by
      cases hOut; subst hm'
      change ((ptsTo ptr .full (u8ListBytes ys) ∗
        (ptsTo scPtr .full (u8ListBytes scF) ∗ emp)) ∗
        (ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) 8 ∗
         ptsToUninit (scPtr + BitVec.ofNat 64 xs.length + 8#64) 8 ∗
         ptsToUninit (scPtr + BitVec.ofNat 64 (xs.length + 16)) (scLen - (xs.length + 16)) ∗ F)) ⊢ _
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo scPtr .full (u8ListBytes scF) ∗
         ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) 8 ∗
         ptsToUninit (scPtr + BitVec.ofNat 64 xs.length + 8#64) 8 ∗
         ptsToUninit (scPtr + BitVec.ofNat 64 (xs.length + 16)) (scLen - (xs.length + 16))) ∗
        (ptsTo ptr .full (u8ListBytes ys) ∗ F)) ?_
      refine Entails.trans (sepConj_mono
        (dq8_reclaim_sc4 scPtr scF xs.length scLen (by omega) hCap hScBound)
        (bupd_intro _)) ?_
      refine Entails.trans (bupd_sepConj _ _) (Entails.trans (bupd_mono ?_) hPostBupd)
      refine Entails.trans (by sep_perm : _ ⊢
        ptsTo ptr .full (u8ListBytes ys) ∗ ptsToUninit scPtr scLen ∗ F) ?_
      exact hPost ys hSt)
  change ((ptsTo ptr .full (u8ListBytes xs) ∗
    (ptsTo scPtr .full (u8ListBytes sc0) ∗ emp)) ∗
    (ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) 8 ∗
     ptsToUninit (scPtr + BitVec.ofNat 64 xs.length + 8#64) 8 ∗
     ptsToUninit (scPtr + BitVec.ofNat 64 (xs.length + 16)) (scLen - (xs.length + 16)) ∗ F)) ⊢ _ at hWp
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo ptr .full (u8ListBytes xs) ∗ (ptsTo scPtr .full (u8ListBytes sc0) ∗ emp)) ∗
    (ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) 8 ∗
     ptsToUninit (scPtr + BitVec.ofNat 64 xs.length + 8#64) 8 ∗
     ptsToUninit (scPtr + BitVec.ofNat 64 (xs.length + 16)) (scLen - (xs.length + 16)) ∗ F)) ?_
  exact hWp

/-- Tier-0 `wpBlockTerm` proof for the inlined `small_sort_general_with_scratch` path (`blk 1`,
    `xs.length ≤ 32`). Requires ONLY external `sort8_stable<u8>` (`sym = 2, cc = 15`). -/
public theorem driftQuicksortU8_small_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {d : Nat} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (hP2 : P.fns 2 = none)
    (hSort8 : ∀ dq (sub : List (BitVec 8)),
      ext.calls 2 15 (V4CallSpec.ofCallSpecExact 15 3 0 (sort8StableU8Spec dq sub)))
    (hPostBupd : (|==> post []) ⊢ post [])
    (ptr scPtr : BitVec 64) (xs : List (BitVec 8)) (scLen : Nat) (F : SepProp)
    (hLen : xs.length ≤ 32)
    (hScCap : 2 ≤ xs.length → xs.length + 16 ≤ scLen)
    (hScBound : scLen ≤ 2 ^ 63)
    (hPost : ∀ ys : List (BitVec 8), StableSortedByKey BitVec.toNat xs ys →
      (ptsTo ptr .full (u8ListBytes ys) ∗ ptsToUninit scPtr scLen ∗ F) ⊢ post []) :
    (ptsTo ptr .full (u8ListBytes xs) ∗ ptsToUninit scPtr scLen ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU8_l2 ab post tailPost onExit
        1 [.int .w64 scPtr, .int .w64 ptr,
           .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 (BitVec.ofNat 64 scLen)] := by
  by_cases hLt2 : xs.length < 2
  · have hUlt2 : (BitVec.ofNat 64 xs.length).ult 2#64 = true := by
      simp only [BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]; exact hLt2
    prog_steps
    simp only [hUlt2, ↓reduceIte]
    prog_steps
    exact hPost xs (stableSortedByKey_of_lt_two hLt2)
  · have hGe2 : 2 ≤ xs.length := by omega
    have hCap := hScCap hGe2
    refine Entails.trans (sepConj_mono Entails.rfl
      (sepConj_mono (assert_pure_left (ptsToUninit_va_bound (addr := scPtr) (len := scLen) (by omega))) Entails.rfl)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜scPtr.toNat + scLen ≤ USER_VA_LIMIT⌝ ∗ (ptsTo ptr .full (u8ListBytes xs) ∗ ptsToUninit scPtr scLen ∗ F)) ?_
    refine pure_sepConj_elim_left fun hScVaLimit => ?_
    have hScVaAll : scPtr.toNat + scLen < 2 ^ 64 := by unfold USER_VA_LIMIT at hScVaLimit; omega
    have hNUlt2 : ¬ (BitVec.ofNat 64 xs.length).ult 2#64 = true := by
      simp only [BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hNBad : ¬ (BitVec.ofNat 64 scLen).ult (BitVec.ofNat 64 xs.length + 16#64) = true := by
      simp only [BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    prog_steps; simp only [hNUlt2, Bool.false_eq_true, ↓reduceIte]
    prog_steps; simp only [hNBad, Bool.false_eq_true, ↓reduceIte]
    have hMidBv : BitVec.ofNat 64 xs.length >>> 1 = BitVec.ofNat 64 (xs.length / 2) :=
      bv64_lshr_one_ofNat xs.length (by omega)
    prog_steps
    split
    · rename_i hLe15
      have hLe15Nat : xs.length ≤ 15 := by
        simp only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat] at hLe15
        rw [Nat.mod_eq_of_lt (by omega)] at hLe15; omega
      prog_steps
      split
      · rename_i hLe7
        have hLe7Nat : xs.length ≤ 7 := by
          simp only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat] at hLe7
          rw [Nat.mod_eq_of_lt (by omega)] at hLe7; omega
        rw [hMidBv]
        exact dq8_small_blk51_wp hPostBupd ptr scPtr xs scLen F hGe2 hLe7Nat hCap hScBound hScVaAll hPost
      · rename_i hGt7
        have hGe8Nat : 8 ≤ xs.length := by
          simp only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat] at hGt7
          rw [Nat.mod_eq_of_lt (by omega)] at hGt7; omega
        rw [hMidBv]
        exact dq8_small_blk50_wp hPostBupd ptr scPtr xs scLen F hGe8Nat hLe15Nat hCap hScBound hScVaAll hPost
    · rename_i hGt15
      have hGe16Nat : 16 ≤ xs.length := by
        simp only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat] at hGt15
        rw [Nat.mod_eq_of_lt (by omega)] at hGt15; omega
      rw [hMidBv]
      exact dq8_small_blk4_wp hP2 hSort8 hPostBupd ptr scPtr xs scLen F hGe16Nat hLen hCap hScBound hScVaAll hPost

end VerifiedLibraries.RustStd.Sort
