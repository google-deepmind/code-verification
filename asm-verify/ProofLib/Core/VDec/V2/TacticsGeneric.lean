/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import AsmCore.Pure.Bytes
public import AsmCore.Pure.BitVecOps
public import ProofLib.Core.Pure.Bytes
public import ProofLib.Core.IPM.CorePkg
public import ProofLib.Core.VDec.V2.WPGeneric
public import ProofLib.Core.Solvers.NatMaxLe
public meta import AsmCore.Pure.Bytes
public meta import AsmCore.Pure.BitVecOps
public meta import ProofLib.Core.IPM.CorePkg
public meta import ProofLib.Core.Solvers.NatMaxLe
import ProofLib.Core.BV.Solve
meta import ProofLib.Core.BV.Solve

/-!
# Architecture-Neutral IPM-Native Tactics for VDec V2 (`ProofLib.VDec.V2.TacticsGeneric`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, zero ISA-specific imports).
-/

public section

set_option autoImplicit false

namespace VDec.V2

open AsmCore AtomSep AtomSep.ABI.V2 AtomSep.IPM VDec.IR

/-! ## 1. Generic IPM Framing & Call-Continuation Helpers -/

theorem ipm_step_spatialG {Prop_ : Type} [L : IpmLogic Prop_] (name : String)
    {Δp Δs Δs' : Env Prop_} {P R Q G : Prop_}
    (hpull : Δs.interp = L.sepConj P Δs'.interp)
    (hstep : L.Entails (L.sepConj P (L.sepImp R Q)) G)
    (hnext : EnvsEntails Δp (.mkNode Δs' (.leaf name R)) Q) :
    EnvsEntails Δp Δs G :=
  EnvsEntails.conseq_goal hstep
    (EnvsEntails.frame_spatial_left hpull L.entails_rfl (EnvsEntails.wand_intro_spatial name hnext))

theorem ipm_step_persG {Prop_ : Type} [L : IpmLogic Prop_]
    {Δp Δp' Δs : Env Prop_} {P Q G : Prop_}
    (hpull : Δp.interp = L.sepConj P Δp'.interp)
    (hstep : L.Entails (L.sepConj P (L.sepImp P Q)) G)
    (hnext : EnvsEntails Δp Δs Q) :
    EnvsEntails Δp Δs G :=
  EnvsEntails.conseq_goal hstep
    (EnvsEntails.frame_pers_left hpull L.entails_rfl (EnvsEntails.wand_intro_drop hnext))

/-- Zero-rebuild spatial read step: reads leaf at `path` in `Δs` without modifying `Δs`. -/
theorem ipm_step_spatial_readG {Prop_ : Type} [L : IpmLogic Prop_]
    {Δp Δs : Env Prop_} (path : EnvPath) {Q G : Prop_}
    (hstep : L.Entails (L.sepConj (path.get Δs) (L.sepImp (path.get Δs) Q)) G)
    (hnext : EnvsEntails Δp Δs Q) :
    EnvsEntails Δp Δs G := by
  unfold EnvsEntails at hnext ⊢
  refine L.entails_trans ?_ hstep
  rw [Env.pull_path Δs path] at hnext ⊢
  rw [IpmLogic.sepConj_left_comm]
  refine IpmLogic.sepConj_mono_right (path.get Δs) (L.sepImp_intro ?_)
  rw [L.sepConj_comm _ (path.get Δs), ← IpmLogic.sepConj_left_comm]
  exact hnext

/-- Zero-rebuild persistent read step along `path : EnvPath` (no `Δp'` or `hpull` in proof term). -/
theorem ipm_step_pers_pathG {Prop_ : Type} [L : IpmLogic Prop_]
    {Δp Δs : Env Prop_} (path : EnvPath) {Q G : Prop_}
    (hstep : L.Entails (L.sepConj (path.get Δp) (L.sepImp (path.get Δp) Q)) G)
    (hnext : EnvsEntails Δp Δs Q) :
    EnvsEntails Δp Δs G :=
  ipm_step_persG (Env.pull_path Δp path) hstep hnext

/-- In-place spatial store step replacing the leaf at `path` in `Δs` with `.leaf name R`
    (preserves tree balance, zero `Env.mkNode`, zero `Δs'`/`hpull` in proof term). -/
theorem ipm_step_spatial_replaceG {Prop_ : Type} [L : IpmLogic Prop_] (name : String)
    {Δp Δs : Env Prop_} (path : EnvPath) {R Q G : Prop_}
    (hstep : L.Entails (L.sepConj (path.get Δs) (L.sepImp R Q)) G)
    (hnext : EnvsEntails Δp (path.replace name R Δs) Q) :
    EnvsEntails Δp Δs G := by
  unfold EnvsEntails at hnext ⊢
  rw [Env.interp_replace_path Δs path name R] at hnext
  refine L.entails_trans ?_ hstep
  rw [Env.pull_path Δs path, IpmLogic.sepConj_left_comm]
  refine IpmLogic.sepConj_mono_right (path.get Δs) (L.sepImp_intro ?_)
  rw [L.sepConj_comm _ R, ← IpmLogic.sepConj_left_comm]
  exact hnext

/-- Zero-rebuild spatial pair read step: reads two distinct leaves at `path1` in `Δs` and
    `path2` in `path1.remove Δs` without modifying `Δs`. -/
theorem ipm_step_spatial_read_pairG {Prop_ : Type} [L : IpmLogic Prop_]
    {Δp Δs : Env Prop_} (path1 path2 : EnvPath) {Q G : Prop_}
    (hstep : L.Entails
      (L.sepConj (path1.get Δs)
        (L.sepConj (path2.get (path1.remove Δs))
          (L.sepImp (L.sepConj (path1.get Δs) (path2.get (path1.remove Δs))) Q))) G)
    (hnext : EnvsEntails Δp Δs Q) :
    EnvsEntails Δp Δs G := by
  unfold EnvsEntails at hnext ⊢
  have h1 := Env.pull_path Δs path1
  have h2 := Env.pull_path (path1.remove Δs) path2
  rw [h1, h2] at hnext ⊢
  refine L.entails_trans ?_ hstep
  rw [IpmLogic.sepConj_left_comm (L.pers Δp.interp) (path1.get Δs)]
  refine IpmLogic.sepConj_mono_right (path1.get Δs) ?_
  rw [IpmLogic.sepConj_left_comm (L.pers Δp.interp) (path2.get (path1.remove Δs))]
  refine IpmLogic.sepConj_mono_right (path2.get (path1.remove Δs)) (L.sepImp_intro ?_)
  rw [L.sepConj_comm _ (L.sepConj (path1.get Δs) _), L.sepConj_assoc,
      ← IpmLogic.sepConj_left_comm (L.pers Δp.interp) (path2.get (path1.remove Δs)),
      ← IpmLogic.sepConj_left_comm (L.pers Δp.interp) (path1.get Δs)]
  exact hnext

/-- Zero-rebuild persistent pair read step along `path1`, `path2` in `Δp`. -/
theorem ipm_step_pers_read_pairG {Prop_ : Type} [L : IpmLogic Prop_]
    {Δp Δs : Env Prop_} (path1 path2 : EnvPath) {Q G : Prop_}
    (hstep : L.Entails
      (L.sepConj (path1.get Δp)
        (L.sepConj (path2.get Δp)
          (L.sepImp (L.sepConj (path1.get Δp) (path2.get Δp)) Q))) G)
    (hnext : EnvsEntails Δp Δs Q) :
    EnvsEntails Δp Δs G :=
  EnvsEntails.conseq_goal hstep
    (EnvsEntails.frame_pers_left (Env.pull_path Δp path1) L.entails_rfl
      (EnvsEntails.frame_pers_left (Env.pull_path Δp path2) L.entails_rfl
        (EnvsEntails.wand_intro_drop hnext)))

theorem ipm_step_spatial_pairG {Prop_ : Type} [L : IpmLogic Prop_] (n1 n2 : String)
    {Δp Δs Δs1 Δs2 : Env Prop_} {P1 P2 R1 R2 Q G : Prop_}
    (hpull1 : Δs.interp = L.sepConj P1 Δs1.interp)
    (hpull2 : Δs1.interp = L.sepConj P2 Δs2.interp)
    (hstep : L.Entails (L.sepConj P1 (L.sepConj P2 (L.sepImp (L.sepConj R1 R2) Q))) G)
    (hnext : EnvsEntails Δp (.mkNode (.mkNode Δs2 (.leaf n1 R1)) (.leaf n2 R2)) Q) :
    EnvsEntails Δp Δs G := by
  refine EnvsEntails.conseq_goal hstep ?_
  refine EnvsEntails.frame_spatial_left hpull1 L.entails_rfl ?_
  refine EnvsEntails.frame_spatial_left hpull2 L.entails_rfl ?_
  unfold EnvsEntails at hnext ⊢
  rw [Env.interp_mkNode, Env.interp_mkNode, Env.interp, Env.interp] at hnext
  apply L.sepImp_intro
  rw [L.sepConj_assoc, ← L.sepConj_assoc Δs2.interp R1 R2]
  exact hnext

theorem ipm_step_pers_pairG {Prop_ : Type} [L : IpmLogic Prop_]
    {Δp Δp1 Δp2 Δs : Env Prop_} {P1 P2 Q G : Prop_}
    (hpull1 : Δp.interp = L.sepConj P1 Δp1.interp)
    (hpull2 : Δp.interp = L.sepConj P2 Δp2.interp)
    (hstep : L.Entails (L.sepConj P1 (L.sepConj P2 (L.sepImp (L.sepConj P1 P2) Q))) G)
    (hnext : EnvsEntails Δp Δs Q) :
    EnvsEntails Δp Δs G :=
  EnvsEntails.conseq_goal hstep
    (EnvsEntails.frame_pers_left hpull1 L.entails_rfl
      (EnvsEntails.frame_pers_left hpull2 L.entails_rfl (EnvsEntails.wand_intro_drop hnext)))

theorem ipm_step_stxrG {Prop_ : Type} [L : IpmLogic Prop_] (n1 n2 : String)
    {Δp Δs Δs1 Δs2 : Env Prop_} {P1 P2 R1 R2 Q1 Q2 G : Prop_} {φ : Prop}
    (hpull1 : Δs.interp = L.sepConj P1 Δs1.interp)
    (hpull2 : Δs1.interp = L.sepConj P2 Δs2.interp)
    (hstep : L.Entails
      (L.sepConj P1 (L.sepConj P2
        (L.sepAnd (L.sepImp (L.sepConj R1 P2) Q1)
          (L.sepImp (L.pure φ) (L.sepImp (L.sepConj P1 R2) Q2))))) G)
    (hsucc : EnvsEntails Δp (.mkNode (.mkNode Δs2 (.leaf n1 R1)) (.leaf n2 P2)) Q1)
    (hfail : φ → EnvsEntails Δp (.mkNode (.mkNode Δs2 (.leaf n1 P1)) (.leaf n2 R2)) Q2) :
    EnvsEntails Δp Δs G := by
  refine EnvsEntails.conseq_goal hstep ?_
  refine EnvsEntails.frame_spatial_left hpull1 L.entails_rfl ?_
  refine EnvsEntails.frame_spatial_left hpull2 L.entails_rfl ?_
  unfold EnvsEntails at hsucc hfail ⊢
  refine L.sepAnd_intro ?_ ?_
  · rw [Env.interp_mkNode, Env.interp_mkNode, Env.interp, Env.interp] at hsucc
    apply L.sepImp_intro
    rw [L.sepConj_assoc, ← L.sepConj_assoc Δs2.interp R1 P2]
    exact hsucc
  · apply L.sepImp_intro
    rw [L.sepConj_comm]
    refine L.pure_sepConj_elim_left fun hφ => ?_
    have hf := hfail hφ
    rw [Env.interp_mkNode, Env.interp_mkNode, Env.interp, Env.interp] at hf
    apply L.sepImp_intro
    rw [L.sepConj_assoc, ← L.sepConj_assoc Δs2.interp P1 R2]
    exact hf

theorem ptsToUninit_split3G {Prop_ : Type} [L : IpmLogic Prop_]
    {base : BitVec 64} {off len total : Nat} (hbound : off + len ≤ total) :
    L.Entails (L.ptsToUninit base total)
      (L.sepConj (L.ptsToUninit (base + BitVec.ofNat 64 off) len)
        (L.sepConj (L.ptsToUninit base off)
          (L.ptsToUninit (base + BitVec.ofNat 64 (off + len)) (total - (off + len))))) := by
  refine L.entails_trans (L.assert_pure_left (L.ptsToUninit_length_le base total)) ?_
  refine L.pure_sepConj_elim_left fun hle => ?_
  have h1 : total = off + (len + (total - (off + len))) := by omega
  have hadd1 := @IpmLogic.ptsToUninit_add Prop_ L base off (len + (total - (off + len))) (by omega)
  have hadd2 := @IpmLogic.ptsToUninit_add Prop_ L (base + BitVec.ofNat 64 off) len (total - (off + len)) (by omega)
  rw [← h1] at hadd1
  rw [hadd1, hadd2, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [IpmLogic.sepConj_left_comm (L.ptsToUninit base off) (L.ptsToUninit (base + BitVec.ofNat 64 off) len)]
  exact L.entails_rfl

theorem ptsToUninit_split2_zeroG {Prop_ : Type} [L : IpmLogic Prop_]
    {base : BitVec 64} {len total : Nat} (hbound : len ≤ total) :
    L.Entails (L.ptsToUninit base total)
      (L.sepConj (L.ptsToUninit base len) (L.ptsToUninit (base + BitVec.ofNat 64 len) (total - len))) := by
  refine L.entails_trans (L.assert_pure_left (L.ptsToUninit_length_le base total)) ?_
  refine L.pure_sepConj_elim_left fun _ => ?_
  have h1 : total = len + (total - len) := by omega
  have hadd := @IpmLogic.ptsToUninit_add Prop_ L base len (total - len) (by omega)
  rw [← h1] at hadd
  rw [hadd]
  exact L.entails_rfl

private theorem wpCallContG_0 {Prop_ : Type} {A : V2Arch Prop_} {argVals : List AbiVal}
    {spec : GenericCallSpec A.CallSig Prop_} {env : List Val}
    {K : List Val → Prop_} :
    A.logic.Entails
      (A.logic.sepImp (spec.post argVals []) (K env))
      (A.logic.sepForallT fun retVals : List Val =>
        A.logic.sepImp (A.logic.pure (retValsValid 0 0 retVals))
          (A.logic.sepImp (spec.post argVals (abiValsOfVals retVals))
            (K (retVals.reverse ++ env)))) := by
  apply A.logic.sepForallT_intro; intro retVals
  apply A.logic.sepImp_intro; rw [A.logic.sepConj_comm]
  refine A.logic.pure_sepConj_elim_left fun ⟨hlen, _⟩ => ?_
  cases retVals with
  | nil => exact A.logic.entails_rfl
  | cons _ _ => simp at hlen

private theorem wpCallContG_1 {Prop_ : Type} {A : V2Arch Prop_} {argVals : List AbiVal}
    {spec : GenericCallSpec A.CallSig Prop_} {env : List Val}
    {K : List Val → Prop_} :
    A.logic.Entails
      (A.logic.sepForallT fun r0 : BitVec 64 =>
        A.logic.sepImp (spec.post argVals [.gpr r0]) (K (.i64 r0 :: env)))
      (A.logic.sepForallT fun retVals : List Val =>
        A.logic.sepImp (A.logic.pure (retValsValid 1 0 retVals))
          (A.logic.sepImp (spec.post argVals (abiValsOfVals retVals))
            (K (retVals.reverse ++ env)))) := by
  apply A.logic.sepForallT_intro; intro retVals
  apply A.logic.sepImp_intro; rw [A.logic.sepConj_comm]
  refine A.logic.pure_sepConj_elim_left fun ⟨hlen, h64⟩ => ?_
  rcases retVals with _ | ⟨v0, _ | _⟩
  · simp at hlen
  · rcases h64 v0 (by simp) with ⟨r0, rfl⟩
    exact A.logic.sepForallT_elim _ r0
  · simp at hlen

private theorem wpCallContG_2 {Prop_ : Type} {A : V2Arch Prop_} {argVals : List AbiVal}
    {spec : GenericCallSpec A.CallSig Prop_} {env : List Val}
    {K : List Val → Prop_} :
    A.logic.Entails
      (A.logic.sepForallT fun r0 : BitVec 64 => A.logic.sepForallT fun r1 : BitVec 64 =>
        A.logic.sepImp (spec.post argVals [.gpr r0, .gpr r1]) (K (.i64 r1 :: .i64 r0 :: env)))
      (A.logic.sepForallT fun retVals : List Val =>
        A.logic.sepImp (A.logic.pure (retValsValid 2 0 retVals))
          (A.logic.sepImp (spec.post argVals (abiValsOfVals retVals))
            (K (retVals.reverse ++ env)))) := by
  apply A.logic.sepForallT_intro; intro retVals
  apply A.logic.sepImp_intro; rw [A.logic.sepConj_comm]
  refine A.logic.pure_sepConj_elim_left fun ⟨hlen, h64⟩ => ?_
  rcases retVals with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
  · simp at hlen
  · simp at hlen
  · rcases h64 v0 (by simp) with ⟨r0, rfl⟩
    rcases h64 v1 (by simp) with ⟨r1, rfl⟩
    exact A.logic.entails_trans (A.logic.sepForallT_elim _ r0) (A.logic.sepForallT_elim _ r1)
  · simp at hlen

private theorem wpCallContG_v1 {Prop_ : Type} {A : V2Arch Prop_} {argVals : List AbiVal}
    {spec : GenericCallSpec A.CallSig Prop_} {env : List Val}
    {K : List Val → Prop_} :
    A.logic.Entails
      (A.logic.sepForallT fun v0 : BitVec 128 =>
        A.logic.sepImp (spec.post argVals [.simd v0]) (K (.v128 v0 :: env)))
      (A.logic.sepForallT fun retVals : List Val =>
        A.logic.sepImp (A.logic.pure (retValsValid 0 1 retVals))
          (A.logic.sepImp (spec.post argVals (abiValsOfVals retVals))
            (K (retVals.reverse ++ env)))) := by
  apply A.logic.sepForallT_intro; intro retVals
  apply A.logic.sepImp_intro; rw [A.logic.sepConj_comm]
  refine A.logic.pure_sepConj_elim_left fun ⟨hlen, _, h128⟩ => ?_
  rcases retVals with _ | ⟨u0, _ | _⟩
  · simp at hlen
  · rcases h128 u0 (by simp) with ⟨v0, rfl⟩
    exact A.logic.sepForallT_elim _ v0
  · simp at hlen

private theorem wpCallContG_v2 {Prop_ : Type} {A : V2Arch Prop_} {argVals : List AbiVal}
    {spec : GenericCallSpec A.CallSig Prop_} {env : List Val}
    {K : List Val → Prop_} :
    A.logic.Entails
      (A.logic.sepForallT fun v0 : BitVec 128 => A.logic.sepForallT fun v1 : BitVec 128 =>
        A.logic.sepImp (spec.post argVals [.simd v0, .simd v1]) (K (.v128 v1 :: .v128 v0 :: env)))
      (A.logic.sepForallT fun retVals : List Val =>
        A.logic.sepImp (A.logic.pure (retValsValid 0 2 retVals))
          (A.logic.sepImp (spec.post argVals (abiValsOfVals retVals))
            (K (retVals.reverse ++ env)))) := by
  apply A.logic.sepForallT_intro; intro retVals
  apply A.logic.sepImp_intro; rw [A.logic.sepConj_comm]
  refine A.logic.pure_sepConj_elim_left fun ⟨hlen, _, h128⟩ => ?_
  rcases retVals with _ | ⟨u0, _ | ⟨u1, _ | _⟩⟩
  · simp at hlen
  · simp at hlen
  · rcases h128 u0 (by simp) with ⟨v0, rfl⟩
    rcases h128 u1 (by simp) with ⟨v1, rfl⟩
    exact A.logic.entails_trans (A.logic.sepForallT_elim _ v0) (A.logic.sepForallT_elim _ v1)
  · simp at hlen

private theorem wpCallContG_1_v1 {Prop_ : Type} {A : V2Arch Prop_} {argVals : List AbiVal}
    {spec : GenericCallSpec A.CallSig Prop_} {env : List Val}
    {K : List Val → Prop_} :
    A.logic.Entails
      (A.logic.sepForallT fun r0 : BitVec 64 => A.logic.sepForallT fun v0 : BitVec 128 =>
        A.logic.sepImp (spec.post argVals [.gpr r0, .simd v0]) (K (.v128 v0 :: .i64 r0 :: env)))
      (A.logic.sepForallT fun retVals : List Val =>
        A.logic.sepImp (A.logic.pure (retValsValid 1 1 retVals))
          (A.logic.sepImp (spec.post argVals (abiValsOfVals retVals))
            (K (retVals.reverse ++ env)))) := by
  apply A.logic.sepForallT_intro; intro retVals
  apply A.logic.sepImp_intro; rw [A.logic.sepConj_comm]
  refine A.logic.pure_sepConj_elim_left fun ⟨hlen, h64, h128⟩ => ?_
  rcases retVals with _ | ⟨u0, _ | ⟨u1, _ | _⟩⟩
  · simp at hlen
  · simp at hlen
  · rcases h64 u0 (by simp) with ⟨r0, rfl⟩
    rcases h128 u1 (by simp) with ⟨v0, rfl⟩
    exact A.logic.entails_trans (A.logic.sepForallT_elim _ r0) (A.logic.sepForallT_elim _ v0)
  · simp at hlen

theorem wpOpsG_call_0 {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {sym : SymId} {argIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_}
    (spec : GenericCallSpec A.CallSig Prop_)
    (hchk : A.checkCall cfg (some sym) argIdxs.length 0 spec.sig false (A.symSimdSig cfg sym).1 0 = true) :
    A.logic.Entails
      (A.logic.sepConj (A.FnSpecAt envCtx (A.symAddr cfg sym) spec)
        (A.logic.sepConj (spec.pre (abiValsOfVals (envGetList env argIdxs)))
          (A.logic.sepImp (spec.post (abiValsOfVals (envGetList env argIdxs)) [])
            (wpOpsG A envCtx cfg allocaBase rest env K))))
      (wpOpsG A envCtx cfg allocaBase (.call sym argIdxs 0 0 :: rest) env K) :=
  A.logic.entails_trans
    (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
      (wpCallContG_0 (A := A) (K := fun ev => wpOpsG A envCtx cfg allocaBase rest ev K))))
    (wpOpsG_call spec hchk)

theorem wpOpsG_call_1 {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {sym : SymId} {argIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_}
    (spec : GenericCallSpec A.CallSig Prop_)
    (hchk : A.checkCall cfg (some sym) argIdxs.length 1 spec.sig false (A.symSimdSig cfg sym).1 0 = true) :
    A.logic.Entails
      (A.logic.sepConj (A.FnSpecAt envCtx (A.symAddr cfg sym) spec)
        (A.logic.sepConj (spec.pre (abiValsOfVals (envGetList env argIdxs)))
          (A.logic.sepForallT fun r0 : BitVec 64 =>
            A.logic.sepImp (spec.post (abiValsOfVals (envGetList env argIdxs)) [.gpr r0])
              (wpOpsG A envCtx cfg allocaBase rest (.i64 r0 :: env) K))))
      (wpOpsG A envCtx cfg allocaBase (.call sym argIdxs 1 0 :: rest) env K) :=
  A.logic.entails_trans
    (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
      (wpCallContG_1 (A := A) (K := fun ev => wpOpsG A envCtx cfg allocaBase rest ev K))))
    (wpOpsG_call spec hchk)

theorem wpOpsG_call_2 {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {sym : SymId} {argIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_}
    (spec : GenericCallSpec A.CallSig Prop_)
    (hchk : A.checkCall cfg (some sym) argIdxs.length 2 spec.sig false (A.symSimdSig cfg sym).1 0 = true) :
    A.logic.Entails
      (A.logic.sepConj (A.FnSpecAt envCtx (A.symAddr cfg sym) spec)
        (A.logic.sepConj (spec.pre (abiValsOfVals (envGetList env argIdxs)))
          (A.logic.sepForallT fun r0 : BitVec 64 => A.logic.sepForallT fun r1 : BitVec 64 =>
            A.logic.sepImp (spec.post (abiValsOfVals (envGetList env argIdxs)) [.gpr r0, .gpr r1])
              (wpOpsG A envCtx cfg allocaBase rest (.i64 r1 :: .i64 r0 :: env) K))))
      (wpOpsG A envCtx cfg allocaBase (.call sym argIdxs 2 0 :: rest) env K) :=
  A.logic.entails_trans
    (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
      (wpCallContG_2 (A := A) (K := fun ev => wpOpsG A envCtx cfg allocaBase rest ev K))))
    (wpOpsG_call spec hchk)

theorem wpOpsG_call_v1 {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {sym : SymId} {argIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_}
    (spec : GenericCallSpec A.CallSig Prop_)
    (hchk : A.checkCall cfg (some sym) argIdxs.length 0 spec.sig false (A.symSimdSig cfg sym).1 1 = true) :
    A.logic.Entails
      (A.logic.sepConj (A.FnSpecAt envCtx (A.symAddr cfg sym) spec)
        (A.logic.sepConj (spec.pre (abiValsOfVals (envGetList env argIdxs)))
          (A.logic.sepForallT fun v0 : BitVec 128 =>
            A.logic.sepImp (spec.post (abiValsOfVals (envGetList env argIdxs)) [.simd v0])
              (wpOpsG A envCtx cfg allocaBase rest (.v128 v0 :: env) K))))
      (wpOpsG A envCtx cfg allocaBase (.call sym argIdxs 0 1 :: rest) env K) :=
  A.logic.entails_trans
    (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
      (wpCallContG_v1 (A := A) (K := fun ev => wpOpsG A envCtx cfg allocaBase rest ev K))))
    (wpOpsG_call spec hchk)

theorem wpOpsG_call_v2 {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {sym : SymId} {argIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_}
    (spec : GenericCallSpec A.CallSig Prop_)
    (hchk : A.checkCall cfg (some sym) argIdxs.length 0 spec.sig false (A.symSimdSig cfg sym).1 2 = true) :
    A.logic.Entails
      (A.logic.sepConj (A.FnSpecAt envCtx (A.symAddr cfg sym) spec)
        (A.logic.sepConj (spec.pre (abiValsOfVals (envGetList env argIdxs)))
          (A.logic.sepForallT fun v0 : BitVec 128 => A.logic.sepForallT fun v1 : BitVec 128 =>
            A.logic.sepImp (spec.post (abiValsOfVals (envGetList env argIdxs)) [.simd v0, .simd v1])
              (wpOpsG A envCtx cfg allocaBase rest (.v128 v1 :: .v128 v0 :: env) K))))
      (wpOpsG A envCtx cfg allocaBase (.call sym argIdxs 0 2 :: rest) env K) :=
  A.logic.entails_trans
    (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
      (wpCallContG_v2 (A := A) (K := fun ev => wpOpsG A envCtx cfg allocaBase rest ev K))))
    (wpOpsG_call spec hchk)

theorem wpOpsG_call_1_v1 {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {sym : SymId} {argIdxs : List Nat}
    {rest : List Op} {env : List Val} {K : List Val → Prop_}
    (spec : GenericCallSpec A.CallSig Prop_)
    (hchk : A.checkCall cfg (some sym) argIdxs.length 1 spec.sig false (A.symSimdSig cfg sym).1 1 = true) :
    A.logic.Entails
      (A.logic.sepConj (A.FnSpecAt envCtx (A.symAddr cfg sym) spec)
        (A.logic.sepConj (spec.pre (abiValsOfVals (envGetList env argIdxs)))
          (A.logic.sepForallT fun r0 : BitVec 64 => A.logic.sepForallT fun v0 : BitVec 128 =>
            A.logic.sepImp (spec.post (abiValsOfVals (envGetList env argIdxs)) [.gpr r0, .simd v0])
              (wpOpsG A envCtx cfg allocaBase rest (.v128 v0 :: .i64 r0 :: env) K))))
      (wpOpsG A envCtx cfg allocaBase (.call sym argIdxs 1 1 :: rest) env K) :=
  A.logic.entails_trans
    (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
      (wpCallContG_1_v1 (A := A) (K := fun ev => wpOpsG A envCtx cfg allocaBase rest ev K))))
    (wpOpsG_call spec hchk)

theorem wpOpsG_callIndirect_0 {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {targetIdx : VarId} {argIdxs : List VarId}
    {isSret : Bool} {vargCount : Nat} {rest : List Op} {env : List Val} {K : List Val → Prop_}
    (spec : GenericCallSpec A.CallSig Prop_)
    (hchk : A.checkCall cfg none argIdxs.length 0 spec.sig isSret vargCount 0 = true)
    (hvargs : callVArgsValid argIdxs.length vargCount (envGetList env argIdxs) :=
      by simp [callVArgsValid]) :
    A.logic.Entails
      (A.logic.sepConj (A.FnSpecAt envCtx (envGet env targetIdx).as64 spec)
        (A.logic.sepConj (spec.pre (abiValsOfVals (envGetList env argIdxs)))
          (A.logic.sepImp (spec.post (abiValsOfVals (envGetList env argIdxs)) [])
            (wpOpsG A envCtx cfg allocaBase rest env K))))
      (wpOpsG A envCtx cfg allocaBase (.callIndirect targetIdx argIdxs 0 isSret vargCount 0 :: rest) env K) :=
  A.logic.entails_trans
    (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
      (wpCallContG_0 (A := A) (K := fun ev => wpOpsG A envCtx cfg allocaBase rest ev K))))
    (wpOpsG_callIndirect spec hchk hvargs)

theorem wpOpsG_callIndirect_1 {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {targetIdx : VarId} {argIdxs : List VarId}
    {isSret : Bool} {vargCount : Nat} {rest : List Op} {env : List Val} {K : List Val → Prop_}
    (spec : GenericCallSpec A.CallSig Prop_)
    (hchk : A.checkCall cfg none argIdxs.length 1 spec.sig isSret vargCount 0 = true)
    (hvargs : callVArgsValid argIdxs.length vargCount (envGetList env argIdxs) :=
      by simp [callVArgsValid]) :
    A.logic.Entails
      (A.logic.sepConj (A.FnSpecAt envCtx (envGet env targetIdx).as64 spec)
        (A.logic.sepConj (spec.pre (abiValsOfVals (envGetList env argIdxs)))
          (A.logic.sepForallT fun r0 : BitVec 64 =>
            A.logic.sepImp (spec.post (abiValsOfVals (envGetList env argIdxs)) [.gpr r0])
              (wpOpsG A envCtx cfg allocaBase rest (.i64 r0 :: env) K))))
      (wpOpsG A envCtx cfg allocaBase (.callIndirect targetIdx argIdxs 1 isSret vargCount 0 :: rest) env K) :=
  A.logic.entails_trans
    (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
      (wpCallContG_1 (A := A) (K := fun ev => wpOpsG A envCtx cfg allocaBase rest ev K))))
    (wpOpsG_callIndirect spec hchk hvargs)

theorem wpOpsG_callIndirect_2 {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {targetIdx : VarId} {argIdxs : List VarId}
    {isSret : Bool} {vargCount : Nat} {rest : List Op} {env : List Val} {K : List Val → Prop_}
    (spec : GenericCallSpec A.CallSig Prop_)
    (hchk : A.checkCall cfg none argIdxs.length 2 spec.sig isSret vargCount 0 = true)
    (hvargs : callVArgsValid argIdxs.length vargCount (envGetList env argIdxs) :=
      by simp [callVArgsValid]) :
    A.logic.Entails
      (A.logic.sepConj (A.FnSpecAt envCtx (envGet env targetIdx).as64 spec)
        (A.logic.sepConj (spec.pre (abiValsOfVals (envGetList env argIdxs)))
          (A.logic.sepForallT fun r0 : BitVec 64 => A.logic.sepForallT fun r1 : BitVec 64 =>
            A.logic.sepImp (spec.post (abiValsOfVals (envGetList env argIdxs)) [.gpr r0, .gpr r1])
              (wpOpsG A envCtx cfg allocaBase rest (.i64 r1 :: .i64 r0 :: env) K))))
      (wpOpsG A envCtx cfg allocaBase (.callIndirect targetIdx argIdxs 2 isSret vargCount 0 :: rest) env K) :=
  A.logic.entails_trans
    (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
      (wpCallContG_2 (A := A) (K := fun ev => wpOpsG A envCtx cfg allocaBase rest ev K))))
    (wpOpsG_callIndirect spec hchk hvargs)

theorem wpOpsG_callIndirect_v1 {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {targetIdx : VarId} {argIdxs : List VarId}
    {isSret : Bool} {vargCount : Nat} {rest : List Op} {env : List Val} {K : List Val → Prop_}
    (spec : GenericCallSpec A.CallSig Prop_)
    (hchk : A.checkCall cfg none argIdxs.length 0 spec.sig isSret vargCount 1 = true)
    (hvargs : callVArgsValid argIdxs.length vargCount (envGetList env argIdxs) :=
      by simp [callVArgsValid]) :
    A.logic.Entails
      (A.logic.sepConj (A.FnSpecAt envCtx (envGet env targetIdx).as64 spec)
        (A.logic.sepConj (spec.pre (abiValsOfVals (envGetList env argIdxs)))
          (A.logic.sepForallT fun v0 : BitVec 128 =>
            A.logic.sepImp (spec.post (abiValsOfVals (envGetList env argIdxs)) [.simd v0])
              (wpOpsG A envCtx cfg allocaBase rest (.v128 v0 :: env) K))))
      (wpOpsG A envCtx cfg allocaBase (.callIndirect targetIdx argIdxs 0 isSret vargCount 1 :: rest) env K) :=
  A.logic.entails_trans
    (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
      (wpCallContG_v1 (A := A) (K := fun ev => wpOpsG A envCtx cfg allocaBase rest ev K))))
    (wpOpsG_callIndirect spec hchk hvargs)

theorem wpOpsG_callIndirect_v2 {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {targetIdx : VarId} {argIdxs : List VarId}
    {isSret : Bool} {vargCount : Nat} {rest : List Op} {env : List Val} {K : List Val → Prop_}
    (spec : GenericCallSpec A.CallSig Prop_)
    (hchk : A.checkCall cfg none argIdxs.length 0 spec.sig isSret vargCount 2 = true)
    (hvargs : callVArgsValid argIdxs.length vargCount (envGetList env argIdxs) :=
      by simp [callVArgsValid]) :
    A.logic.Entails
      (A.logic.sepConj (A.FnSpecAt envCtx (envGet env targetIdx).as64 spec)
        (A.logic.sepConj (spec.pre (abiValsOfVals (envGetList env argIdxs)))
          (A.logic.sepForallT fun v0 : BitVec 128 => A.logic.sepForallT fun v1 : BitVec 128 =>
            A.logic.sepImp (spec.post (abiValsOfVals (envGetList env argIdxs)) [.simd v0, .simd v1])
              (wpOpsG A envCtx cfg allocaBase rest (.v128 v1 :: .v128 v0 :: env) K))))
      (wpOpsG A envCtx cfg allocaBase (.callIndirect targetIdx argIdxs 0 isSret vargCount 2 :: rest) env K) :=
  A.logic.entails_trans
    (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
      (wpCallContG_v2 (A := A) (K := fun ev => wpOpsG A envCtx cfg allocaBase rest ev K))))
    (wpOpsG_callIndirect spec hchk hvargs)

theorem wpOpsG_callIndirect_1_v1 {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {allocaBase : AllocaId → BitVec 64} {targetIdx : VarId} {argIdxs : List VarId}
    {isSret : Bool} {vargCount : Nat} {rest : List Op} {env : List Val} {K : List Val → Prop_}
    (spec : GenericCallSpec A.CallSig Prop_)
    (hchk : A.checkCall cfg none argIdxs.length 1 spec.sig isSret vargCount 1 = true)
    (hvargs : callVArgsValid argIdxs.length vargCount (envGetList env argIdxs) :=
      by simp [callVArgsValid]) :
    A.logic.Entails
      (A.logic.sepConj (A.FnSpecAt envCtx (envGet env targetIdx).as64 spec)
        (A.logic.sepConj (spec.pre (abiValsOfVals (envGetList env argIdxs)))
          (A.logic.sepForallT fun r0 : BitVec 64 => A.logic.sepForallT fun v0 : BitVec 128 =>
            A.logic.sepImp (spec.post (abiValsOfVals (envGetList env argIdxs)) [.gpr r0, .simd v0])
              (wpOpsG A envCtx cfg allocaBase rest (.v128 v0 :: .i64 r0 :: env) K))))
      (wpOpsG A envCtx cfg allocaBase (.callIndirect targetIdx argIdxs 1 isSret vargCount 1 :: rest) env K) :=
  A.logic.entails_trans
    (A.logic.sepConj_mono_right _ (A.logic.sepConj_mono_right _
      (wpCallContG_1_v1 (A := A) (K := fun ev => wpOpsG A envCtx cfg allocaBase rest ev K))))
    (wpOpsG_callIndirect spec hchk hvargs)

theorem wpTermG_condBr_ipm {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {onJump : BlockId → List Val → Prop_} {onRet : List Val → Prop_}
    {c : Cond} {tBid : BlockId} {tArgs : List Nat} {eBid : BlockId} {eArgs : List Nat}
    {env : List Val} {allocas : List Nat} {allocaBase : AllocaId → BitVec 64}
    {onTailRet : List Val → Prop_} {Δp Δs : Env Prop_}
    (ht : evalCond env c = true →
      @EnvsEntails Prop_ A.logic Δp Δs (onJump tBid (envGetList env tArgs)))
    (hf : evalCond env c = false →
      @EnvsEntails Prop_ A.logic Δp Δs (onJump eBid (envGetList env eArgs))) :
    @EnvsEntails Prop_ A.logic Δp Δs
      (wpTermG A envCtx cfg onJump onRet (.condBr c tBid tArgs eBid eArgs)
        env allocas allocaBase onTailRet) :=
  wpTermG_condBr ht hf

theorem wpTermG_switch_step {Prop_ : Type} {A : V2Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {onJump : BlockId → List Val → Prop_} {onRet : List Val → Prop_}
    {scrut : Nat} {cases : List (BitVec 64 × BlockId × List Nat)} {env : List Val}
    {allocas : List Nat} {allocaBase : AllocaId → BitVec 64}
    {onTailRet : List Val → Prop_} {Δp Δs : Env Prop_}
    (h : @EnvsEntails Prop_ A.logic Δp Δs
      (@wpSwitchG Prop_ A.logic onJump env (envGet env scrut).as64 cases)) :
    @EnvsEntails Prop_ A.logic Δp Δs
      (wpTermG A envCtx cfg onJump onRet (.switch scrut cases) env allocas allocaBase onTailRet) :=
  @EnvsEntails.conseq_goal Prop_ A.logic _ _ _ _ (wpTermG_switch A.logic.entails_rfl) h

theorem wpSwitchG_cons_ipm {Prop_ : Type} [L : IpmLogic Prop_]
    {onJump : BlockId → List Val → Prop_}
    {env : List Val} {v k : BitVec 64} {tgt : BlockId} {args : List Nat}
    {rest : List (BitVec 64 × BlockId × List Nat)} {Δp Δs : Env Prop_}
    (heq : v = k → EnvsEntails Δp Δs (onJump tgt (envGetList env args)))
    (hne : v ≠ k → EnvsEntails Δp Δs (wpSwitchG onJump env v rest)) :
    EnvsEntails Δp Δs (wpSwitchG onJump env v ((k, tgt, args) :: rest)) :=
  wpSwitchG_cons heq hne

theorem wpSwitchG_nil_ipm {Prop_ : Type} [L : IpmLogic Prop_]
    {onJump : BlockId → List Val → Prop_}
    {env : List Val} {v : BitVec 64} {Δp Δs : Env Prop_}
    (hfalse : False) :
    EnvsEntails Δp Δs (wpSwitchG onJump env v []) :=
  L.pure_intro hfalse

/-! ### Bit-Vector Normalization Simp Lemmas -/

theorem bv_ofInt_ofNat (n : Nat) :
    BitVec.ofInt 64 (Int.ofNat n) = BitVec.ofNat 64 n := rfl

theorem bv_ofInt_zero :
    BitVec.ofInt 64 0 = BitVec.ofNat 64 0 := rfl

theorem bv_ofInt_one :
    BitVec.ofInt 64 1 = BitVec.ofNat 64 1 := rfl

theorem bv_ofInt_ofNatLit (n : Nat) :
    BitVec.ofInt 64 (OfNat.ofNat (α := Int) n) = BitVec.ofNat 64 n := rfl

theorem bv_add_ofInt_zero (x : BitVec 64) :
    x + BitVec.ofInt 64 0 = x := by simp

theorem bv_add_ofNat_zero (x : BitVec 64) :
    x + BitVec.ofNat 64 0 = x := by simp

theorem bv_add_ofNat_ofNat (x : BitVec 64) (a b : Nat) :
    (x + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem length_writeSlice_uncond (bs : List (BitVec 8)) (off : Nat) (patch : List (BitVec 8)) :
    (AtomSep.Pure.writeSlice bs off patch).length =
      min off bs.length + patch.length + (bs.length - (off + patch.length)) := by
  simp only [AtomSep.Pure.writeSlice, List.length_append, List.length_take, List.length_drop]

theorem bv_trunc8_zext32 (b : BitVec 8) :
    (b.zeroExtend 32).truncate 8 = b := by
  bv_omega

theorem bv_trunc8_zext64 (b : BitVec 8) :
    (b.zeroExtend 64).truncate 8 = b := by
  bv_omega

theorem bv_trunc8_trunc32 (x : BitVec 64) :
    (x.truncate 32).truncate 8 = x.truncate 8 := by
  bv_omega

end VDec.V2

declare_syntax_cat ipat
syntax ident : ipat
syntax "#" ident : ipat
syntax "%" ident : ipat
syntax "_" : ipat
syntax "[" ipat+ "]" : ipat
syntax "⟨" sepBy1(ipat, ",") "⟩" : ipat
syntax "(" ipat " | " ipat ")" : ipat
syntax ">" ipat : ipat

end

public meta section

set_option autoImplicit false

namespace VDec.V2.Tactics

open Lean Meta Elab Tactic
open AsmCore AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.IPM.Engine VDec.IR VDec.V2

/-! ## 2. Multi-Architecture VDec V2 Registry (`V2ArchOps`) -/

/-- Constant-name descriptor registering a `V2Arch` backend (e.g. AArch64 or another ISA) with the
    shared VDec V2 tactic suite (`v2_start`, `wp_steps`, `wp_call`, `wp_tail_call`, ...). -/
structure V2ArchOps where
  archConst           : Name
  propTy              : Name
  fnSpecAtConst       : Name
  callSpecType        : Name
  symAddrConst        : Name
  argsMatchLocsConst  : Name
  matchesValConst     : Name
  allocasUninitConst  : Name
  exclFuelConst       : Name := .anonymous
  wpBlockConst?       : Option Name := none
  extraIrSimpConsts   : Array Name
  checkCallSimpConsts : Array Name
  deriving Inhabited

initialize v2ArchOpsExt : SimplePersistentEnvExtension V2ArchOps (Array V2ArchOps) ←
  registerSimplePersistentEnvExtension {
    name := `v2ArchOpsExt
    addImportedFn := fun arrs => arrs.foldl (· ++ ·) #[]
    addEntryFn := fun s e =>
      match s.findIdx? (fun x => x.archConst == e.archConst) with
      | some idx => s.set! idx e
      | none => s.push e
  }

/-- Register an architecture backend with the shared VDec V2 tactics. -/
def registerV2ArchOps (ops : V2ArchOps) : CoreM Unit :=
  modifyEnv fun env => v2ArchOpsExt.addEntry env ops

/-- Return all registered `V2ArchOps` descriptors in registration order. -/
def getAllV2ArchOps : CoreM (Array V2ArchOps) := do
  let env ← getEnv
  return v2ArchOpsExt.getState env

/-- Find the `V2ArchOps` descriptor matching `archExpr` or `propTy`. -/
def findV2ArchOps? (archExpr? : Option Expr) (propTy? : Option Expr := none) : MetaM V2ArchOps := do
  let all ← getAllV2ArchOps
  if let some a := archExpr? then
    let a0 := (← instantiateMVars a).cleanupAnnotations
    if let some nm := a0.getAppFn.constName? then
      for ops in all do
        if ops.archConst == nm then return ops
    let aR ← whnfR a0
    if let some nm := aR.getAppFn.constName? then
      for ops in all do
        if ops.archConst == nm then return ops
  if let some p := propTy? then
    let p0 := (← instantiateMVars p).cleanupAnnotations
    if let some nm := p0.getAppFn.constName? then
      for ops in all do
        if ops.propTy == nm then return ops
    let pR ← whnfR p0
    if let some nm := pR.getAppFn.constName? then
      for ops in all do
        if ops.propTy == nm then return ops
  if h : 0 < all.size then
    return all[0]
  throwError "VDec.V2: no registered `V2ArchOps` backend found (import `ProofLib.VDec.V2.Tactics`)"

private def archExprFromGoalQ? (Q : Expr) : MetaM (Option Expr) := do
  let Q ← whnfR (← instantiateMVars Q)
  match Q.getAppFnArgs with
  | (``VDec.V2.wpOpsG, args) => return args[1]?
  | (``VDec.V2.wpTermG, args) => return args[1]?
  | (``VDec.V2.wpBlockG, args) => return args[1]?
  | (``VDec.V2.wpOpG, args) => return args[1]?
  | _ => return none

/-! ## 3. Definitional IR State & `Env` Normalization -/

private def irSimpConsts : Array Name := #[
  ``VDec.IR.envGet,
  ``VDec.IR.envGetList,
  ``VDec.IR.evalPureOp,
  ``VDec.IR.evalCond,
  ``VDec.IR.Val.as64,
  ``VDec.IR.Val.as32,
  ``VDec.IR.Val.as128,
  ``VDec.IR.Val.asFlags,
  ``VDec.IR.decodeLoadVal,
  ``VDec.V2.decodeLoadValAt,
  ``VDec.IR.encodeStoreVal,
  ``VDec.IR.decodeUnsigned64,
  ``VDec.IR.encodeAtomicRmwBytes,
  ``VDec.IR.casExpectedVal,
  ``VDec.IR.encodeCasBytes,
  ``AsmCore.MemWidth.bytes,
  ``VDec.V2.abiValOfVal,
  ``VDec.V2.abiValsOfVals,
  ``VDec.V2.evalPurePrefix,
  ``VDec.V2.V2Arch.symAddr,
  ``VDec.V2.V2Arch.retCount,
  ``VDec.V2.V2Arch.vretCount,
  ``VDec.V2.V2Arch.sigRetCount,
  ``VDec.V2.V2Arch.symRetCount,
  ``VDec.V2.V2Arch.symSimdSig,
  ``VDec.V2.V2Arch.checkCall,
  ``AtomSep.ABI.V2.AbiVal.as64,
  ``AtomSep.ABI.V2.AbiVal.as128,
  ``AtomSep.ABI.V2.GenericCallSpec.sig,
  ``AtomSep.ABI.V2.GenericCallSpec.pre,
  ``AtomSep.ABI.V2.GenericCallSpec.post,
  ``AtomSep.ABI.V2.CallSpec.listGetD,
  ``AtomSep.ABI.V2.CallSpec.a64,
  ``AtomSep.ABI.V2.CallSpec.a128,
  ``List.reverse,
  ``List.reverseAux,
  ``List.map
]

/-- Check whether `e` is a `List.cons` spine of length ≥ `limit` (including Lean's chunked
    `have y := ...` long list literals) in O(limit) steps. -/
private def isLongListCons (e : Expr) (limit : Nat := 24) : Bool :=
  let rec go (steps count : Nat) (work : List Expr) : Bool :=
    if count ≥ limit then true
    else match steps, work with
    | 0, _ | _, [] => false
    | s + 1, cur :: rest =>
      let c := cur.cleanupAnnotations
      if c.isAppOfArity ``List.cons 3 then
        go s (count + 1) (c.appArg! :: rest)
      else
        match c with
        | .letE _ _ val body _ => go s count (body :: val :: rest)
        | _ => go s count rest
  go (limit * 4) 0 [e]

/-- Bounded AST node counter (stops at `cap` and skips long `List.cons` spines). -/
private def astSizeBounded (e : Expr) (acc cap : Nat) : Nat :=
  if acc ≥ cap then cap
  else if isLongListCons e 24 then cap
  else
    let acc := acc + 1
    match e with
    | .app f a => astSizeBounded a (astSizeBounded f acc cap) cap
    | .lam _ t b _ | .forallE _ t b _ => astSizeBounded b (astSizeBounded t acc cap) cap
    | .letE _ t v b _ => astSizeBounded b (astSizeBounded v (astSizeBounded t acc cap) cap) cap
    | .mdata _ b | .proj _ _ b => astSizeBounded b acc cap
    | _ => acc

/-- Run `act` under a dedicated heartbeat cap (in `maxHeartbeats` option units), catching both
    tactic and runtime exceptions cleanly and restoring state on failure. -/
private def withHeartbeatCap {α : Type} (maxHB : Nat) (act : TacticM α) (fallback : α) :
    TacticM α := do
  let saved ← saveState
  let msgs ← Core.getMessageLog
  let curr ← IO.getNumHeartbeats
  let ctx0 ← readThe Core.Context
  let outerMax := ctx0.toCold.maxHeartbeats
  let outerInit := ctx0.toCold.initHeartbeats
  if outerMax > 0 && curr - outerInit ≥ outerMax then return fallback
  let localLim := maxHB * 1000
  let rem := if outerMax == 0 then localLim else outerMax - (curr - outerInit)
  let cap := Nat.min rem localLim
  if cap == 0 then return fallback
  let res? ← MonadRuntimeException.tryCatchRuntimeEx
    (do
      withOptions (fun opts => maxHeartbeats.set opts (cap / 1000)) do
        withTheReader Core.Context
          (fun ctx => { ctx with toCold := { ctx.toCold with initHeartbeats := curr, maxHeartbeats := cap } }) do
          try
            let v ← withoutRecover act
            return some v
          catch _ =>
            return none)
    (fun _ => return none)
  match res? with
  | some v => return v
  | none =>
    restoreState saved
    Core.setMessageLog msgs
    return fallback

private def isObjDataAtomStruct (nm : Name) : Bool :=
  nm == `AtomSep.ObjLink.ObjDataAtom || nm == `AtomSep.ObjLink.ObjDataAtomFor

private def isObjDataAtomBytesFn (nm : Name) : Bool :=
  nm == `AtomSep.ObjLink.ObjDataAtom.bytes || nm == `AtomSep.ObjLink.ObjDataAtomFor.bytes

/-- True when `e` is headed by a WP continuation (`wpOpsG`/`wpTermG`/`wpBlockG`/`wpOps`/
    `wpTerm`/`wpBlock`) or `FnSpecAt`. Used to prevent call-boundary
    `dsimp`/`simp` from descending into the remaining continuation `wpOpsG ... K`. -/
private def isWpOrFnSpecConst (e : Expr) (fnSpecAtConst? : Option Name := none)
    (wpBlockConst? : Option Name := none) : Bool :=
  e.isAppOf ``VDec.V2.wpOpsG || e.isAppOf ``VDec.V2.wpTermG || e.isAppOf ``VDec.V2.wpBlockG ||
  e.isAppOf `VDec.V2.wpOps || e.isAppOf `VDec.V2.wpTerm || e.isAppOf `VDec.V2.wpBlock ||
  e.isAppOf `AtomSep.ABI.V2.FnSpecAt || e.isAppOf ``VDec.V2.V2Arch.FnSpecAt ||
  (match fnSpecAtConst? with | some nm => e.isAppOf nm | none => false) ||
  (match wpBlockConst? with | some nm => e.isAppOf nm | none => false)

partial def evalNatExpr? (e : Expr) : MetaM (Option Nat) := do
  let c := e.cleanupAnnotations
  match c with
  | .lit (.natVal n) => return some n
  | _ =>
    match c.getAppFnArgs with
    | (``OfNat.ofNat, #[_, .lit (.natVal n), _]) => return some n
    | (``Nat.zero, #[]) => return some 0
    | _ =>
      let e ← withTransparency .reducible (whnf c)
      match e with
      | .lit (.natVal n) => return some n
      | _ => match e.getAppFnArgs with
        | (``Nat.zero, #[]) => return some 0
        | (``Nat.succ, #[x]) => return (← evalNatExpr? x).map (· + 1)
        | (``OfNat.ofNat, #[_, n, _]) => evalNatExpr? n
        | _ => return none

/-- Reduce `symAddrOfSigs pl symSigs sym` (even when `symSigs` is `myCfg.symSigs` for a concrete
    `FnMachCFG` constant) directly to `pl.symAddr name` / `pl.atomAddr id + off`.
    When `stripZero` is `true`, omits `+ BitVec.ofNat 64 0` for `secOff == 0` (propositional
    normalization for lookup/matching; keep `false` when preserving definitional equality). -/
private def reduceSymAddr? (e : Expr) (stripZero : Bool := false) : MetaM (Option Expr) := do
  let (pl, symSigs, sym) ← match e.getAppFnArgs with
    | (``VDec.V2.V2Arch.symAddr, #[_, _, cfg, sym])
    | (`VDec.V2.CallCfg.symAddr, #[cfg, sym]) =>
      let cfg ← whnfR cfg
      match cfg.getAppFnArgs with
      | (`VDec.V2.CallCfg.ofFn, #[pl, m, _, _, _]) =>
        Pure.pure (pl, ← mkAppM `VDec.Lift.FnMachCFG.symSigs #[m], sym)
      | (`VDec.V2.CallCfg.mk, args) =>
        if h : 0 < args.size then
          match args[0].getAppFnArgs with
          | (`VDec.V2.symAddrOfSigs, #[pl, symSigs]) => Pure.pure (pl, symSigs, sym)
          | _ => return none
        else
          return none
      | _ => return none
    | (`VDec.V2.symAddrOfSigs, #[pl, symSigs, sym]) =>
      Pure.pure (pl, symSigs, sym)
    | _ => return none
  let some idx ← evalNatExpr? sym | return none
  let mut cur ← whnf symSigs
  for _ in [:idx] do
    match cur.getAppFnArgs with
    | (``List.cons, #[_, _, tail]) => cur ← whnf tail
    | _ => return none
  match cur.getAppFnArgs with
  | (``List.cons, #[_, hd, _]) =>
    let hd ← whnf hd
    match hd.getAppFnArgs with
    | (``Prod.mk, #[_, _, tgt, _]) =>
      let tgt ← whnf tgt
      match tgt.getAppFnArgs with
      | (`AtomSep.ObjLink.TargetRef.sym, #[name, _]) =>
        return some (← mkAppM `AtomSep.ObjLink.LinkPlacement.symAddr #[pl, name])
      | (`AtomSep.ObjLink.TargetRef.atom, #[id, secOff]) =>
        let base ← mkAppM `AtomSep.ObjLink.LinkPlacement.atomAddr #[pl, id]
        if stripZero && (← evalNatExpr? secOff) == some 0 then
          return some base
        let offBv := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) secOff
        return some (← mkAppM ``HAdd.hAdd #[base, offBv])
      | _ => return none
    | _ => return none
  | _ => return none

private def isByteElemType (ty : Expr) : Bool :=
  let t := ty.cleanupAnnotations
  match t.getAppFnArgs with
  | (``BitVec, #[w]) =>
    match w.cleanupAnnotations with
    | .lit (.natVal 8) => true
    | e =>
      match e.getAppFnArgs with
      | (``OfNat.ofNat, #[_, .lit (.natVal 8), _]) => true
      | _ => false
  | (``UInt8, #[]) => true
  | _ => false

/-- Check whether `e` is a long `List (BitVec 8)` / `List UInt8` `List.cons` spine of length ≥ `limit`
    (never matching `List Val` SSA environments or `List Op` op-lists!). -/
private def isLongByteListCons (e : Expr) (limit : Nat := 24) : Bool :=
  let c0 := e.cleanupAnnotations
  let elemTyOk :=
    if c0.isAppOfArity ``List.cons 3 then isByteElemType (c0.getArg! 0)
    else match c0 with
      | .letE _ _ _ _ _ => true
      | _ => false
  if !elemTyOk then false
  else
    let rec go (steps count : Nat) (work : List Expr) : Bool :=
      if count ≥ limit then true
      else match steps, work with
      | 0, _ | _, [] => false
      | s + 1, cur :: rest =>
        let c := cur.cleanupAnnotations
        if c.isAppOfArity ``List.cons 3 then
          if isByteElemType (c.getArg! 0) then
            go s (count + 1) (c.appArg! :: rest)
          else false
        else
          match c with
          | .letE _ _ val body _ => go s count (body :: val :: rest)
          | _ => go s count rest
    go (limit * 4) 0 [e]

/-- Check whether `e` is an opaque byte-table expression (`ObjDataAtom.bytes`, a reducible
    `abbrev` expanding to `ObjDataAtom.bytes` or a long `List (BitVec 8)` literal, or a direct long
    `List (BitVec 8)` `List.cons` chain) that IR simplification must never unfold or traverse. -/
private def isOpaqueByteTableExpr (e : Expr) : MetaM Bool := do
  let c := e.cleanupAnnotations
  if isLongByteListCons c 24 then return true
  match c with
  | .proj structName _ _ =>
    if isObjDataAtomStruct structName then return true
    return false
  | _ => Pure.pure ()
  let some nm := c.getAppFn.constName? | return false
  if isObjDataAtomBytesFn nm then return true
  -- Only inspect zero-arg/applied reducible constants (e.g. `abbrev bigTable := bigAtom.bytes`).
  let env ← getEnv
  let mut curNm := nm
  for _ in [:3] do
    let some (.defnInfo info) := env.find? curNm | return false
    unless ← isReducible curNm do return false
    let mut body := info.value
    while body.isLambda do
      body := body.bindingBody!
    body := body.cleanupAnnotations
    if isLongByteListCons body 24 then return true
    match body with
    | .proj structName _ _ =>
      if isObjDataAtomStruct structName then return true
      return false
    | _ =>
      match body.getAppFn.constName? with
      | some nextNm =>
        if isObjDataAtomBytesFn nextNm then return true
        curNm := nextNm
      | none => return false
  return false

/-- Run `Simp.dsimpMain` while skipping opaque byte-table constants (`ObjDataAtom.bytes`,
    reducible aliases to them, and long `List.cons` chains) so `dsimp` never unfolds 200-byte
    tables or triggers `maxRecDepth` inside `List.getD` / `List.casesOn`. -/
private def dsimpGuarded (e : Expr) (sctx : Simp.Context) (skipWp : Bool := false) : MetaM Expr := do
  let baseMethods := Simp.mkDefaultMethodsCore #[]
  let methods : Simp.Methods := {
    baseMethods with
    dpre := fun sub => do
      if skipWp && isWpOrFnSpecConst sub then
        return .done sub
      if ← isOpaqueByteTableExpr sub then
        return .done sub
      if sub.isAppOfArity ``List.getD 4 then
        if ← isOpaqueByteTableExpr (sub.getArg! 1) then
          return .done sub
      if sub.isAppOf ``List.casesOn || sub.isAppOf ``List.rec then
        if ← sub.getAppArgs.anyM (fun a => liftM (m := MetaM) (isOpaqueByteTableExpr a)) then
          return .done sub
      baseMethods.dpre sub
  }
  let (e', _) ← Simp.dsimpMain e sctx (methods := methods)
  return e'

/-- Add a global theorem `declName` to a `SimpTheorems` set without invoking `mkAuxLemma`
    (which emits declaration-scoped `_private...<Decl>._simp_*` constants that cannot be cached
    safely across async-elaborated theorems in `IO.Ref`). Plain `Eq` theorems never invoke
    `mkAuxLemma` and use `addConst` directly so `rfl := true` is preserved for `dsimp`. -/
private def addConstNoAux (s : SimpTheorems) (declName : Name)
    (prio : Nat := eval_prio default) : MetaM SimpTheorems := do
  let cinfo ← getConstVal declName
  let isEq ← forallTelescopeReducing cinfo.type fun _ result => return result.eq?.isSome
  if isEq then
    s.addConst declName (prio := prio)
  else
    let us := cinfo.levelParams.map mkLevelParam
    let proof := mkMData {} (mkConst declName us)
    s.add (.decl declName true false) cinfo.levelParams.toArray proof (prio := prio)

/-- Add a theorem constant to `SimpTheorems` without creating declaration-scoped `_simp_*`
    auxiliary constants on non-`Eq` lemmas, tracking any non-imported dependencies. -/
private def addSideSimpConst (env0 : Environment) (thms : SimpTheorems)
    (auxDeps : Array Name) (nm : Name) : MetaM (SimpTheorems × Array Name) := do
  let cinfo ← getConstVal nm
  let isEq ← forallTelescopeReducing cinfo.type fun _ result => return result.eq?.isSome
  let entries ←
    if isEq then
      Lean.Meta.mkSimpTheoremFromConst nm (post := true) (inv := false) (prio := eval_prio default)
    else
      let us := cinfo.levelParams.map mkLevelParam
      let proof := mkMData {} (mkConst nm us)
      Lean.Meta.mkSimpTheoremFromExpr (.decl nm true false) cinfo.levelParams.toArray proof
        (inv := false) (post := true) (prio := eval_prio default)
  let mut thms' := thms
  let mut aux' := auxDeps
  for st in entries do
    for c in st.proof.getUsedConstants do
      if !env0.isImportedConst c && !aux'.contains c then
        aux' := aux'.push c
    thms' := thms'.addSimpTheorem st
  return (thms', aux')

/-- Build a `SimpTheorems` table from definition names (using equation lemmas when present,
    falling back to `addDeclToUnfoldCore`) and theorem names, tracking non-imported `auxDeps`. -/
private def buildSideSimpTheorems (env0 : Environment) (auxDeps : Array Name)
    (unfolds consts : Array Name) : MetaM (SimpTheorems × Array Name) := do
  let mut thms : SimpTheorems := {}
  let mut aux := auxDeps
  for nm in unfolds do
    if env0.contains nm then
      match ← Lean.Meta.getEqnsFor? nm with
      | some eqns =>
        if eqns.isEmpty then
          thms := thms.addDeclToUnfoldCore nm
        else
          for eqNm in eqns do
            if !env0.isImportedConst eqNm && !aux.contains eqNm then
              aux := aux.push eqNm
            let (t', a') ← addSideSimpConst env0 thms aux eqNm
            thms := t'
            aux := a'
      | none =>
        thms := thms.addDeclToUnfoldCore nm
  for nm in consts do
    if env0.contains nm then
      let (t', a') ← addSideSimpConst env0 thms aux nm
      thms := t'
      aux := a'
  return (thms, aux)

private structure IrSimpCacheKey where
  mainModule : Name
  numModules : Nat
  numImports : Nat
  isExporting : Bool
  archConst : Name
  ipmInst : Name
  deriving BEq

private initialize irSimpTheoremsCacheRef :
    IO.Ref (Array (IrSimpCacheKey × SimpTheorems)) ←
  IO.mkRef #[]

/-- Build and cache the base IR `SimpTheorems` once per environment/architecture
    (without calling `env.constants`, preserving `Elab.async`). -/
private def getIrSimpTheorems (ctx : IpmCtx) (v2Ops : V2ArchOps) :
    MetaM SimpTheorems := do
  let env ← getEnv
  let key : IrSimpCacheKey := {
    mainModule := env.header.mainModule
    numModules := env.header.moduleNames.size
    numImports := env.header.imports.size
    isExporting := env.isExporting
    archConst := v2Ops.archConst
    ipmInst := (ctx.ops.map (·.ipmInst)).getD .anonymous
  }
  let cache ← irSimpTheoremsCacheRef.get
  if let some (_, cached) := cache.find? (fun (k, _) => k == key) then
    return cached
  let mut t : SimpTheorems := {}
  for c in irSimpConsts do
    if env.contains c then t ← t.addDeclToUnfold c
  if env.contains ``List.getD then t ← t.addDeclToUnfold ``List.getD
  for c in v2Ops.extraIrSimpConsts do
    if env.contains c then t ← t.addDeclToUnfold c
  for c in #[``VDec.V2.V2Arch.logic, ``VDec.V2.V2Arch.FnSpecAt,
      ``IpmLogic.sepConj, ``IpmLogic.sepImp, ``IpmLogic.sepAnd, ``IpmLogic.sepOr,
      ``IpmLogic.pers, ``IpmLogic.bupd, ``IpmLogic.pure, ``IpmLogic.emp,
      ``IpmLogic.ptsTo, ``IpmLogic.ptsToUninit,
      ``IpmLogic.sepForallT, ``IpmLogic.sepExistsT, (ctx.ops.map (·.ipmInst)).getD .anonymous] do
    if env.contains c then t ← t.addDeclToUnfold c
  for c in #[``List.headD_cons, ``List.getElem?_cons_zero, ``List.getElem?_cons_succ,
      `VDec.V2.regLoc_gprs_0, `VDec.V2.regLoc_gprs_1, `VDec.V2.regLoc_gprs_2,
      `VDec.V2.regLoc_gprs_3, `VDec.V2.regLoc_gprs_4, `VDec.V2.regLoc_gprs_5,
      `VDec.V2.regLoc_gprs_6, `VDec.V2.regLoc_gprs_7, `VDec.V2.regLoc_gprs_8,
      `VDec.V2.regLoc_simds_0, `VDec.V2.regLoc_simds_1, `VDec.V2.regLoc_simds_2,
      `VDec.V2.regLoc_simds_3, `VDec.V2.regLoc_simds_4, `VDec.V2.regLoc_simds_5,
      `VDec.V2.regLoc_simds_6, `VDec.V2.regLoc_simds_7, `VDec.V2.regLoc_simds_8] do
    if env.contains c then t ← addConstNoAux t c
  irSimpTheoremsCacheRef.modify fun arr =>
    let filtered := arr.filter (fun (k, _) => k != key)
    let trimmed := if filtered.size >= 8 then filtered.extract 1 filtered.size else filtered
    trimmed.push (key, t)
  return t

/-- Build the reusable definitional-reduction `Simp.Context` for IR expressions once per step. -/
def mkIrSimpContext (ctx : IpmCtx) (v2Ops : V2ArchOps) :
    MetaM Simp.Context := do
  let thms ← getIrSimpTheorems ctx v2Ops
  Simp.mkContext
    (config := { zeta := false, beta := true, iota := true, proj := true })
    (simpTheorems := #[thms])
    (congrTheorems := ← getSimpCongrTheorems)

/-- Definitionally reduce IR evaluators and list indexing in `e` using a prebuilt `Simp.Context`,
    without unfolding sealed `SepProp` or opaque byte-table constants. When `skipWp` is `true`,
    stops at nested `wpOpsG`/`wpTermG`/`wpBlockG`/`FnSpecAt` subterms. -/
partial def dsimpIrExprWith (ctx : IpmCtx) (v2Ops : V2ArchOps) (sctx : Simp.Context)
    (e : Expr) (skipWp : Bool := false) : MetaM Expr := do
  if ← isOpaqueByteTableExpr e then
    return e
  if let some reduced ← reduceSymAddr? e then
    return reduced
  if let some (a, b) := ctx.isSepConj? e then
    return ctx.mkSepConj
      (← dsimpIrExprWith ctx v2Ops sctx a skipWp) (← dsimpIrExprWith ctx v2Ops sctx b skipWp)
  if let some (a, b) := ctx.isSepAnd? e then
    return ctx.mkSepAnd
      (← dsimpIrExprWith ctx v2Ops sctx a skipWp) (← dsimpIrExprWith ctx v2Ops sctx b skipWp)
  if let some (a, b) := ctx.isSepOr? e then
    return ctx.mkSepOr
      (← dsimpIrExprWith ctx v2Ops sctx a skipWp) (← dsimpIrExprWith ctx v2Ops sctx b skipWp)
  if let some (a, b) := ctx.isSepImp? e then
    return ctx.mkSepImp
      (← dsimpIrExprWith ctx v2Ops sctx a skipWp) (← dsimpIrExprWith ctx v2Ops sctx b skipWp)
  if let some (_, _, Φ) := ctx.isSepForall? e then
    let e0 := e.cleanupAnnotations
    let Φ' ← lambdaTelescope Φ fun xs body => do
      let body' ← dsimpIrExprWith ctx v2Ops sctx body skipWp
      mkLambdaFVars xs body'
    let args := e0.getAppArgs
    return mkAppN e0.getAppFn (args.set! (args.size - 1) Φ')
  if let some a := ctx.isPers? e then
    return ctx.mkPers (← dsimpIrExprWith ctx v2Ops sctx a skipWp)
  if let some a := ctx.isBupd? e then
    return ctx.mkBupd (← dsimpIrExprWith ctx v2Ops sctx a skipWp)
  if let some p := ctx.isPure? e then
    return ctx.mkPure (← dsimpIrExprWith ctx v2Ops sctx p skipWp)
  if let some (a, dq, bs) := ctx.isPtsTo? e then
    return ctx.mkPtsTo
      (← dsimpIrExprWith ctx v2Ops sctx a skipWp) dq (← dsimpIrExprWith ctx v2Ops sctx bs skipWp)
  if let some (a, len) := ctx.isPtsToUninit? e then
    return ctx.mkPtsToUninit
      (← dsimpIrExprWith ctx v2Ops sctx a skipWp) (← dsimpIrExprWith ctx v2Ops sctx len skipWp)
  match e.getAppFnArgs with
  | (``VDec.V2.V2Arch.FnSpecAt, #[_, arch, oe, entry, sp]) =>
    let archOps ← findV2ArchOps? (some arch) (some ctx.propTy)
    return mkApp3 (mkConst archOps.fnSpecAtConst) oe (← dsimpIrExprWith ctx archOps sctx entry skipWp) sp
  | (nm, #[oe, entry, sp]) =>
    if nm == v2Ops.fnSpecAtConst || (← getAllV2ArchOps).any (fun o => o.fnSpecAtConst == nm) then
      return mkApp3 e.getAppFn oe (← dsimpIrExprWith ctx v2Ops sctx entry skipWp) sp
  | _ => Pure.pure ()
  if skipWp && isWpOrFnSpecConst e (some v2Ops.fnSpecAtConst) v2Ops.wpBlockConst? then
    return e
  dsimpGuarded e sctx skipWp

/-- Definitionally reduce IR evaluators and list indexing in `e` without unfolding sealed `SepProp`. -/
private def dsimpIrExpr (ctx : IpmCtx) (v2Ops : V2ArchOps) (e : Expr) :
    MetaM Expr := do
  let sctx ← mkIrSimpContext ctx v2Ops
  dsimpIrExprWith ctx v2Ops sctx e

private partial def dsimpWithSpecExprGo (ctx : IpmCtx) (v2Ops : V2ArchOps) (sctx : Simp.Context)
    (cur : Expr) (skipWp : Bool := false) : MetaM Expr := do
  if ← isOpaqueByteTableExpr cur then
    return cur
  if let some (a, b) := ctx.isSepConj? cur then
    return ctx.mkSepConj
      (← dsimpWithSpecExprGo ctx v2Ops sctx a skipWp) (← dsimpWithSpecExprGo ctx v2Ops sctx b skipWp)
  if let some (a, b) := ctx.isSepImp? cur then
    return ctx.mkSepImp
      (← dsimpWithSpecExprGo ctx v2Ops sctx a skipWp) (← dsimpWithSpecExprGo ctx v2Ops sctx b skipWp)
  if let some (_, _, Φ) := ctx.isSepForall? cur then
    let c0 := cur.cleanupAnnotations
    let Φ' ← lambdaTelescope Φ fun xs body => do
      let body' ← dsimpWithSpecExprGo ctx v2Ops sctx body skipWp
      mkLambdaFVars xs body'
    let args := c0.getAppArgs
    return mkAppN c0.getAppFn (args.set! (args.size - 1) Φ')
  if cur.isAppOf v2Ops.fnSpecAtConst || cur.isAppOf ``VDec.V2.V2Arch.FnSpecAt ||
      (← getAllV2ArchOps).any (fun o => cur.isAppOf o.fnSpecAtConst) then
    return cur
  if skipWp && isWpOrFnSpecConst cur (some v2Ops.fnSpecAtConst) v2Ops.wpBlockConst? then
    return cur
  dsimpGuarded cur sctx skipWp

/-- Unfold `CallSpec`/`AbiSpec` wrapper names `specNames` inside `spec.pre`/`spec.post`, keeping
    `FnSpecAt` intact so persistent `FnSpecAt` hypotheses continue matching syntactically. -/
private def dsimpWithSpecExpr (ctx : IpmCtx) (v2Ops : V2ArchOps) (specNames : Array Name)
    (e : Expr) : MetaM Expr := do
  let mut thms ← getIrSimpTheorems ctx v2Ops
  let env ← getEnv
  for sn in specNames do
    if env.contains sn then thms ← thms.addDeclToUnfold sn
  let sctx ← Simp.mkContext (config := { zeta := false, beta := true, iota := true, proj := true })
    (simpTheorems := #[thms])
  dsimpWithSpecExprGo ctx v2Ops sctx e (skipWp := false)

/-- Normalize every leaf predicate in an `Env` expression using a prebuilt `Simp.Context`. -/
private partial def dsimpIrEnvWith (ctx : IpmCtx) (v2Ops : V2ArchOps) (sctx : Simp.Context)
    (env : Expr) : MetaM Expr := do
  let env ← whnfR env
  match env.getAppFnArgs with
  | (``Env.empty, #[_]) => return ctx.mkEnvEmpty
  | (``Env.leaf, #[_, nameExpr, p]) =>
    let p' ← dsimpIrExprWith ctx v2Ops sctx p
    return ctx.mkEnvLeaf nameExpr p'
  | (``Env.node, #[_, l, r]) =>
    let l' ← dsimpIrEnvWith ctx v2Ops sctx l
    let r' ← dsimpIrEnvWith ctx v2Ops sctx r
    return ctx.mkEnvNode l' r'
  | (``Env.mkNode, #[_, l, r]) =>
    let l' ← dsimpIrEnvWith ctx v2Ops sctx l
    let r' ← dsimpIrEnvWith ctx v2Ops sctx r
    return mkApp3 (mkConst ``Env.mkNode) ctx.propTy l' r'
  | _ => dsimpIrExprWith ctx v2Ops sctx env

/-- Normalize every leaf predicate in an `Env` expression via `dsimpIrExpr`, canonicalizing
    its proposition carrier to `ctx.propTy`. -/
private def dsimpIrEnv (ctx : IpmCtx) (v2Ops : V2ArchOps) (env : Expr) : MetaM Expr := do
  let sctx ← mkIrSimpContext ctx v2Ops
  dsimpIrEnvWith ctx v2Ops sctx env

/-- Rewrite `wpBlockG <arch> ...` back to the architecture's concrete `wpBlock` abbreviation when
    registered on `v2Ops`, preserving definitional equality while keeping goals in concrete form. -/
private partial def foldWpBlock (v2Ops : V2ArchOps) (e : Expr) : Expr :=
  match v2Ops.wpBlockConst? with
  | none => e
  | some wpName =>
    e.replace fun sub =>
      match sub.getAppFnArgs with
      | (``VDec.V2.wpBlockG, #[_, arch, envCtx, cfg, fn, allocaBase, post, bid, args, tailPost]) =>
        if arch.isAppOf v2Ops.archConst then
          some (mkAppN (mkConst wpName)
            #[envCtx, cfg, fn, allocaBase,
              foldWpBlock v2Ops post, bid, args, foldWpBlock v2Ops tailPost])
        else none
      | _ => none

/-- Cached `SimpTheorems` + `Simp.Simprocs` bundle for `dsimpIrGoal`'s propositional normalization
    pass (built once per module/environment, safe under `Elab.async` and `saveState`). -/
private structure IrGoalSimpCache where
  mainModule : Name := .anonymous
  numModules : Nat := 0
  numImported : Nat := 0
  isExporting : Bool := false
  auxDeps : Array Name := #[]
  thms? : Option SimpTheorems := none
  simprocs? : Option Simp.Simprocs := none
  deriving Nonempty

private initialize irGoalSimpCache : IO.Ref IrGoalSimpCache ← IO.mkRef {}

/-- Return the cached `(SimpTheorems, Simp.Simprocs)` bundle for `dsimpIrGoal`. -/
private def getCachedIrGoalSimpTables : MetaM (SimpTheorems × Simp.Simprocs) := do
  let env0 ← getEnv
  let mainMod := env0.header.mainModule
  let numMods := env0.header.moduleNames.size
  let numImp := env0.header.imports.size
  let isExp := env0.isExporting
  let cur ← irGoalSimpCache.get
  if cur.mainModule == mainMod && cur.numModules == numMods && cur.numImported == numImp &&
      cur.isExporting == isExp && cur.auxDeps.all (fun nm => env0.containsOnBranch nm) then
    if let (some thms, some sp) := (cur.thms?, cur.simprocs?) then
      return (thms, sp)
  let (thms, aux) ← buildSideSimpTheorems env0 #[]
    #[``VDec.IR.decodeVecN, ``VDec.IR.decodeVecNAux, ``VDec.IR.encodeVecN,
      ``VDec.IR.Val.as128, ``VDec.IR.Val.as64, ``VDec.IR.Val.as32]
    #[``VDec.V2.bv_ofInt_ofNat, ``VDec.V2.bv_ofInt_zero, ``VDec.V2.bv_ofInt_one,
      ``VDec.V2.bv_ofInt_ofNatLit, ``VDec.V2.bv_add_ofInt_zero,
      ``VDec.V2.bv_add_ofNat_zero, ``VDec.V2.bv_add_ofNat_ofNat,
      ``VDec.V2.bv_trunc8_zext32, ``VDec.V2.bv_trunc8_zext64, ``VDec.V2.bv_trunc8_trunc32,
      ``AtomSep.Pure.word16OfBytesLE_leBytes16, ``AtomSep.Pure.word32OfBytesLE_leBytes32,
      ``AtomSep.Pure.word64OfBytesLE_leBytes64,
      ``List.headD_cons, ``List.getElem?_cons_zero, ``List.getElem?_cons_succ,
      ``BitVec.zero_or, ``BitVec.or_zero, ``eq_self, ``iff_self]
  let mut sp : Simp.Simprocs := {}
  for spNm in #[``Nat.reduceMod, ``BitVec.reduceOfInt] do
    try
      sp ← sp.add spNm (post := true)
    catch _ => Pure.pure ()
  irGoalSimpCache.set {
    mainModule := mainMod, numModules := numMods, numImported := numImp, isExporting := isExp,
    auxDeps := aux, thms? := some thms, simprocs? := some sp
  }
  return (thms, sp)

/-- True if `e` is a syntactic `Nat` zero literal (`0`, `Nat.zero`, or `OfNat.ofNat Nat 0 _`). -/
private def isNatZeroLit (e : Expr) : Bool :=
  let c := e.cleanupAnnotations
  match c with
  | .lit (.natVal 0) => true
  | _ =>
    if c.isConstOf ``Nat.zero then true
    else match c.getAppFnArgs with
    | (``OfNat.ofNat, #[_, n, _]) =>
      match n.cleanupAnnotations with
      | .lit (.natVal 0) => true
      | n' => n'.isConstOf ``Nat.zero
    | _ => false

/-- True if `e` is a syntactic zero literal (`0#w`, `BitVec.ofNat _ 0`, `OfNat.ofNat _ 0 _`,
    `BitVec.ofInt _ _`, or `Nat.zero`) that could match `bv_add_*_zero`, `zero_or`, or `or_zero`. -/
private def isZeroOrOfIntLit (e : Expr) : Bool :=
  let c := e.cleanupAnnotations
  match c.getAppFnArgs with
  | (``BitVec.ofInt, _) => true
  | (``BitVec.ofNat, #[_, n]) => isNatZeroLit n
  | (``OfNat.ofNat, #[_, n, _]) => isNatZeroLit n
  | (``Nat.zero, #[]) => true
  | _ => false

/-- Fast O(AST) syntactic trigger check for `dsimpIrGoal`'s cached propositional simp pass.
    Skips `FnSpecAt` leaves, opaque byte tables, and static `wpOpsG`/`wpTermG`/`wpBlockG` metadata
    so goals with no matching redex skip `Lean.Meta.simp` in `< 0.1 ms`. -/
private partial def hasIrGoalSimpTrigger (e : Expr) (fnSpecAtConst? : Option Name := none) : Bool :=
  let rec go (cur : Expr) : Bool :=
    let c := cur.cleanupAnnotations
    if isLongByteListCons c 24 then false
    else
      match c with
      | .proj structName _ b =>
        if isObjDataAtomStruct structName then false else go b
      | _ =>
        match c.getAppFn.constName? with
        | some nm =>
          if isObjDataAtomBytesFn nm then
            false
          else if nm == ``VDec.V2.V2Arch.FnSpecAt && c.getAppNumArgs == 5 then
            -- Skip huge `CallSpec` (`arg 4`), but still check `entry` (`arg 3`, e.g. `addr + 0#64`).
            go (c.getArg! 3)
          else if (nm == `AtomSep.ABI.V2.FnSpecAt ||
              (match fnSpecAtConst? with | some f => nm == f | none => false)) &&
              c.getAppNumArgs == 3 then
            -- Skip huge `CallSpec` (`arg 2`), but still check `entry` (`arg 1`, e.g. `addr + 0#64`).
            go (c.getArg! 1)
          else if nm == ``VDec.V2.V2Arch.FnSpecAt || nm == `AtomSep.ABI.V2.FnSpecAt ||
              (match fnSpecAtConst? with | some f => nm == f | none => false) then
            false
          else if nm == ``BitVec.ofInt ||
              nm == ``VDec.IR.decodeVecN || nm == ``VDec.IR.decodeVecNAux ||
              nm == ``VDec.IR.encodeVecN ||
              nm == ``VDec.IR.Val.as128 || nm == ``VDec.IR.Val.as64 ||
              nm == ``VDec.IR.Val.as32 then
            true
          else if nm == ``HAdd.hAdd && c.getAppNumArgs == 6 then
            let lhs := (c.getArg! 4).cleanupAnnotations
            let rhs := (c.getArg! 5).cleanupAnnotations
            if lhs.isAppOf ``HAdd.hAdd || isZeroOrOfIntLit rhs then true
            else go lhs || go rhs
          else if (nm == ``BitVec.truncate || nm == ``BitVec.setWidth) && c.getAppNumArgs ≥ 3 then
            let inner := (c.getArg! (c.getAppNumArgs - 1)).cleanupAnnotations
            if inner.isAppOf ``BitVec.zeroExtend || inner.isAppOf ``BitVec.truncate ||
                inner.isAppOf ``BitVec.setWidth then
              true
            else go inner
          else if nm == ``AsmCore.word16OfBytesLE && c.getAppNumArgs == 2 then
            let a := (c.getArg! 0).cleanupAnnotations
            a.isAppOf ``AsmCore.leBytes16 || go a || go (c.getArg! 1)
          else if nm == ``AsmCore.word32OfBytesLE && c.getAppNumArgs == 2 then
            let a := (c.getArg! 0).cleanupAnnotations
            a.isAppOf ``AsmCore.leBytes32 || go a || go (c.getArg! 1)
          else if nm == ``AsmCore.word64OfBytesLE && c.getAppNumArgs == 2 then
            let a := (c.getArg! 0).cleanupAnnotations
            a.isAppOf ``AsmCore.leBytes64 || go a || go (c.getArg! 1)
          else if nm == ``List.headD && c.getAppNumArgs == 3 then
            let xs := (c.getArg! 1).cleanupAnnotations
            xs.isAppOf ``List.cons || go xs || go (c.getArg! 2)
          else if nm == ``GetElem?.getElem? then
            c.getAppArgs.any (fun a => a.cleanupAnnotations.isAppOf ``List.cons || go a)
          else if nm == ``HOr.hOr && c.getAppNumArgs == 6 then
            let lhs := (c.getArg! 4).cleanupAnnotations
            let rhs := (c.getArg! 5).cleanupAnnotations
            if isZeroOrOfIntLit lhs || isZeroOrOfIntLit rhs then true
            else go lhs || go rhs
          else if nm == ``HMod.hMod && c.getAppNumArgs == 6 then
            if (c.getArg! 0).cleanupAnnotations.isConstOf ``Nat then true
            else go (c.getArg! 4) || go (c.getArg! 5)
          else if nm == ``VDec.V2.wpOpsG && c.getAppNumArgs == 8 then
            -- Skip static `Prop_`, `A`, `envCtx`, `cfg`; check `allocaBase`, `ops`, `env`, `K`.
            go (c.getArg! 4) || go (c.getArg! 5) || go (c.getArg! 6) || go (c.getArg! 7)
          else if nm == ``VDec.V2.wpTermG && c.getAppNumArgs ≥ 8 then
            -- Skip static `Prop_`, `A`, `envCtx`, `cfg`.
            let args := c.getAppArgs
            Id.run do
              for i in [4:args.size] do
                if go args[i]! then return true
              return false
          else if nm == ``VDec.V2.wpBlockG && c.getAppNumArgs ≥ 9 then
            -- Skip static `Prop_`, `A`, `envCtx`, `cfg`, `fn`.
            let args := c.getAppArgs
            Id.run do
              for i in [5:args.size] do
                if go args[i]! then return true
              return false
          else
            c.getAppArgs.any go
        | none =>
          match c with
          | .app f a => go f || go a
          | .lam _ t b _ | .forallE _ t b _ => go t || go b
          | .letE _ t v b _ => go t || go v || go b
          | _ => false
  go e

/-- True when a non-WP postcondition `e` contains a reflexive equality/iff (`a = a` or `p ↔ p`)
    that `simp only [...]` reduces to `True` via `eq_self`/`iff_self` (checked only after
    `wp_ret` / `wp_ret_raw` / `wp_call` when `Q` is not `wpOpsG`/`wpTermG`/`wpBlockG`). -/
private partial def hasTrivialPropRedex (e : Expr) : Bool :=
  let rec go (cur : Expr) : Bool :=
    let c := cur.cleanupAnnotations
    if isLongByteListCons c 24 then false
    else
      match c.getAppFnArgs with
      | (``Eq, #[_, a, b]) => a == b || go a || go b
      | (``Iff, #[a, b]) => a == b || go a || go b
      | _ =>
        match c with
        | .app f a => go f || go a
        | .lam _ t b _ | .forallE _ t b _ => go t || go b
        | .letE _ t v b _ => go t || go v || go b
        | .proj _ _ b => go b
        | _ => false
  go e

/-- Run `dsimpIrGoal`'s cached propositional simp pass directly in `MetaM` (zero tactic syntax
    reparsing), short-circuiting in `< 0.1 ms` when no trigger exists and skipping `FnSpecAt`,
    opaque byte tables, static `CallCfg`, and untouched `Env.leaf` / postcondition subtrees. -/
private structure IrSimpSkipCfg where
  fnSpecConst? : Option Name
  trigP : Bool
  trigS : Bool
  trigQ : Bool
  ΔpExpr? : Option Expr
  ΔsExpr? : Option Expr
  qExpr? : Option Expr
  skipSubExprs : Array Expr

private def parseFnSpecEntry? (fnSpecConst? : Option Name) (sub : Expr) :
    Option (Expr × Expr × Expr) :=
  let c := sub.cleanupAnnotations
  match c.getAppFnArgs with
  | (``VDec.V2.V2Arch.FnSpecAt, #[propTy, arch, oe, entry, sp]) =>
    some (mkAppN c.getAppFn #[propTy, arch, oe], entry, sp)
  | (nm, #[oe, entry, sp]) =>
    if nm == `AtomSep.ABI.V2.FnSpecAt ||
        (match fnSpecConst? with | some f => nm == f | none => false) then
      some (mkApp c.getAppFn oe, entry, sp)
    else none
  | _ => none

private def shouldSkipIrSimpBeforeFnSpec (sc : IrSimpSkipCfg) (sub : Expr) : Bool :=
  (match sc.ΔpExpr? with | some Δp => !sc.trigP && sub == Δp | none => false) ||
  (match sc.ΔsExpr? with | some Δs => !sc.trigS && sub == Δs | none => false) ||
  (match sc.qExpr? with | some Q => !sc.trigQ && sub == Q | none => false) ||
  sc.skipSubExprs.any (fun sk => sub == sk)

private def shouldSkipIrSimpAfterFnSpec (fnSpecConst? : Option Name) (sub : Expr) : MetaM Bool := do
  if sub.isAppOf ``VDec.V2.V2Arch.FnSpecAt || sub.isAppOf `AtomSep.ABI.V2.FnSpecAt ||
      (match fnSpecConst? with | some nm => sub.isAppOf nm | none => false) then
    return true
  if ← isOpaqueByteTableExpr sub then
    return true
  if sub.isAppOfArity ``Env.leaf 3 then
    if !hasIrGoalSimpTrigger (sub.getArg! 2) fnSpecConst? then
      return true
  return false

@[noinline] private def simplifyFnSpecEntry? (fnSpecConst? : Option Name) (sub : Expr) :
    SimpM (Option Simp.Step) := do
  let some (prefixFn, entry, sp) := parseFnSpecEntry? fnSpecConst? sub | return none
  if !hasIrGoalSimpTrigger entry fnSpecConst? then
    return some (.done { expr := sub })
  let rEntry ← Simp.simp entry
  if rEntry.expr == entry then
    return some (.done { expr := sub })
  let newE := mkApp2 prefixFn rEntry.expr sp
  let h? ← match rEntry.proof? with
    | none => pure none
    | some hE =>
      let h1 ← mkCongrArg prefixFn hE
      pure (some (← mkCongrFun h1 sp))
  return some (.done { expr := newE, proof? := h? })

@[noinline] private def dsimplifyFnSpecEntry? (fnSpecConst? : Option Name) (sub : Expr) :
    SimpM (Option Simp.DStep) := do
  let some (prefixFn, entry, sp) := parseFnSpecEntry? fnSpecConst? sub | return none
  if !hasIrGoalSimpTrigger entry fnSpecConst? then
    return some (.done sub)
  let entry' ← Simp.dsimp entry
  if entry' == entry then
    return some (.done sub)
  return some (.done (mkApp2 prefixFn entry' sp))

private def simpIrGoalCached (g : MVarId) (qOnly : Bool := false) : MetaM MVarId := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let parsed? ← parseEnvsEntailsCtx? ty
  let (fnSpecConst?, trigP, trigS, trigQ, ΔpExpr?, ΔsExpr?, qExpr?, skipSubExprs) ←
    match parsed? with
    | some (ctx, Δp, Δs, Q) =>
      let v2Ops ← findV2ArchOps? (← archExprFromGoalQ? Q) (some ctx.propTy)
      let fnSpecConst? := some v2Ops.fnSpecAtConst
      let trigP := if qOnly then false else hasIrGoalSimpTrigger Δp fnSpecConst?
      let trigS := if qOnly then false else hasIrGoalSimpTrigger Δs fnSpecConst?
      let trigQ := hasIrGoalSimpTrigger Q fnSpecConst? ||
        (!isWpOrFnSpecConst Q fnSpecConst? v2Ops.wpBlockConst? && hasTrivialPropRedex Q)
      let mut skips : Array Expr := #[]
      if trigQ then
        let q0 := Q.cleanupAnnotations
        match q0.getAppFnArgs with
        | (``VDec.V2.wpOpsG, args) =>
          if h : 7 < args.size then
            skips := skips.push args[3]
            if !hasIrGoalSimpTrigger args[5] fnSpecConst? then skips := skips.push args[5]
            if !hasIrGoalSimpTrigger args[7] fnSpecConst? then skips := skips.push args[7]
        | (``VDec.V2.wpTermG, args) =>
          if h : 5 < args.size then
            skips := skips.push args[3]
            if !hasIrGoalSimpTrigger args[4] fnSpecConst? then skips := skips.push args[4]
            if !hasIrGoalSimpTrigger args[5] fnSpecConst? then skips := skips.push args[5]
        | (``VDec.V2.wpBlockG, args) =>
          if h : 6 < args.size then
            skips := skips.push args[3]
            skips := skips.push args[4]
            if !hasIrGoalSimpTrigger args[6] fnSpecConst? then skips := skips.push args[6]
        | _ => Pure.pure ()
      Pure.pure (fnSpecConst?, trigP, trigS, trigQ, some Δp, some Δs, some Q, skips)
    | none =>
      let trig := hasIrGoalSimpTrigger ty none
      Pure.pure (none, false, false, trig, none, none, none, #[])
  if !trigP && !trigS && !trigQ then
    return g
  let (thms, simprocs) ← getCachedIrGoalSimpTables
  let sctx ← Simp.mkContext (config := {}) (simpTheorems := #[thms])
    (congrTheorems := ← getSimpCongrTheorems)
  let sc : IrSimpSkipCfg :=
    ⟨fnSpecConst?, trigP, trigS, trigQ, ΔpExpr?, ΔsExpr?, qExpr?, skipSubExprs⟩
  let baseMethods := Simp.mkDefaultMethodsCore #[simprocs]
  let methods : Simp.Methods := {
    baseMethods with
    pre := fun sub => do
      if shouldSkipIrSimpBeforeFnSpec sc sub then return .done { expr := sub }
      if let some step ← simplifyFnSpecEntry? sc.fnSpecConst? sub then return step
      if ← shouldSkipIrSimpAfterFnSpec sc.fnSpecConst? sub then return .done { expr := sub }
      baseMethods.pre sub
    dpre := fun sub => do
      if shouldSkipIrSimpBeforeFnSpec sc sub then return .done sub
      if let some step ← dsimplifyFnSpecEntry? sc.fnSpecConst? sub then return step
      if ← shouldSkipIrSimpAfterFnSpec sc.fnSpecConst? sub then return .done sub
      baseMethods.dpre sub
  }
  let (res, _) ← Simp.main ty sctx (methods := methods)
  if res.expr == ty then
    return g
  applySimpResultToTarget g ty res

/-- Fast Q-only definitional reduction: normalizes only the `Q` target of `EnvsEntails Δp Δs Q`
    without scanning untouched `Δp`/`Δs` leaves (used inside tight pure/block stepping loops).
    When `Q` is `wpOpsG _ _ _ _ _ ops env K` with a concrete `ops` spine (`cons`/`nil`), only
    normalizes `env` (leaving untouched `cfg`, `ops`, and postcondition `K` alone). -/
private def dsimpIrGoalQOnly (g : MVarId) : TacticM MVarId := do
  let g ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? ty | return g
    let v2Ops ← findV2ArchOps? (← archExprFromGoalQ? Q) (some ctx.propTy)
    let sctx ← mkIrSimpContext ctx v2Ops
    let Q2 ← match Q.cleanupAnnotations.getAppFnArgs with
      | (``VDec.V2.wpOpsG, #[propTy, arch, envCtx, cfg, allocaBase, ops, env, K]) =>
        let opsC := ops.cleanupAnnotations
        if opsC.isAppOf ``List.cons || opsC.isAppOf ``List.nil then
          let env' ← match env.cleanupAnnotations.getAppFnArgs with
            | (``List.cons, #[elemTy, hd, tl]) =>
              let hd' ← dsimpIrExprWith ctx v2Ops sctx hd
              pure (mkApp3 (mkConst ``List.cons [Level.zero]) elemTy hd' tl)
            | _ => dsimpIrExprWith ctx v2Ops sctx env
          pure (mkAppN (mkConst ``VDec.V2.wpOpsG) #[propTy, arch, envCtx, cfg, allocaBase, ops, env', K])
        else
          dsimpIrExprWith ctx v2Ops sctx Q
      | _ => dsimpIrExprWith ctx v2Ops sctx Q
    let Q' := foldWpBlock v2Ops (unfoldIpmProj ctx Q2)
    let newTy := ctx.mkEnvsEntails Δp Δs Q'
    if newTy == ty then
      return g
    g.replaceTargetDefEq newTy
  simpIrGoalCached g (qOnly := true)

/-- Normalize the goal expression via definitional reduction and cached trivial `+ 0` /
    `BitVec.ofInt (Int.ofNat _)` normalization. -/
private def dsimpIrGoal (g : MVarId) : TacticM MVarId := do
  let g ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? ty | return g
    let v2Ops ← findV2ArchOps? (← archExprFromGoalQ? Q) (some ctx.propTy)
    let sctx ← mkIrSimpContext ctx v2Ops
    let Δp' ← dsimpIrEnvWith ctx v2Ops sctx Δp
    let Δs' ← dsimpIrEnvWith ctx v2Ops sctx Δs
    let Q' := foldWpBlock v2Ops (unfoldIpmProj ctx (← dsimpIrExprWith ctx v2Ops sctx Q))
    let Δp'' ← normEnvExprCtx ctx Δp'
    let Δs'' ← normEnvExprCtx ctx Δs'
    let newTy := ctx.mkEnvsEntails Δp'' Δs'' Q'
    if newTy == ty then
      return g
    g.replaceTargetDefEq newTy
  simpIrGoalCached g (qOnly := false)

/-- Close `g` directly from a single local hypothesis `hypName` whose WHNF type is `False`,
    avoiding full-context `contradiction` scans over large `FnSpecAt`/`CodeAtomLoaded` hyps. -/
private def closeByFalseHyp? (g : MVarId) (hypName : Name) : TacticM Bool := do
  let saved ← saveState
  let closed ← g.withContext do
    let some decl := (← getLCtx).findFromUserName? hypName | return false
    let hTy ← whnf (← instantiateMVars decl.type)
    if hTy.isConstOf ``False then
      let tgt ← instantiateMVars (← g.getType)
      let u ← getLevel tgt
      g.assign (mkApp2 (mkConst ``False.elim [u]) tgt decl.toExpr)
      return true
    return false
  if closed then
    return true
  restoreState saved
  return false

/-- Unpack `args` against concrete `spec.sig.argLocs` and `v2Ops.argsMatchLocsConst` at entry. -/
private def unpackEntryArgs (v2Ops : V2ArchOps) (g : MVarId) (argsName hmatchName : Name) :
    TacticM MVarId := do
  let mut g := g
  let mut curArgsName := argsName
  let mut curHmName := hmatchName
  let argsMatchId := mkIdent v2Ops.argsMatchLocsConst
  let matchesValId := mkIdent v2Ops.matchesValConst
  for idx in [:16] do
    let lookup? ← g.withContext do
      let lctx ← getLCtx
      let some aDecl := lctx.findFromUserName? curArgsName | return none
      let some mDecl := lctx.findFromUserName? curHmName | return none
      return some (aDecl.fvarId, mDecl.fvarId, (← whnf mDecl.type))
    let some (argsFVar, _hmFVar, mTy) := lookup? | break
    let done ← g.withContext do
      match mTy.getAppFnArgs with
      | (nm, #[locs, _]) =>
        if nm != v2Ops.argsMatchLocsConst then return none
        let locs ← whnf locs
        match locs.getAppFnArgs with
        | (``List.nil, _) => return some true
        | (``List.cons, _) => return some false
        | _ => return none
      | _ => return none
    match done with
    | none => break
    | some true =>
      let subs ← g.cases argsFVar #[{ varNames := [] }, { varNames := [] }]
      let #[sNil, sCons] := subs | break
      let gNil ← sNil.mvarId.withContext do
        if let some mDecl := (← getLCtx).findFromUserName? curHmName then
          sNil.mvarId.tryClear mDecl.fvarId
        else
          return sNil.mvarId
      if !(← closeByFalseHyp? sCons.mvarId curHmName) then
        let _ ← evalTacticAt (← `(tactic| contradiction)) sCons.mvarId
      g := gNil
      break
    | some false =>
      let argName := Name.mkSimple s!"a{idx}"
      let restName := Name.mkSimple s!"args{idx}"
      let hm0Name := Name.mkSimple s!"_hm0_{idx}"
      let hmRestName := Name.mkSimple s!"_hmRest{idx}"
      let subs ← g.cases argsFVar
        #[{ varNames := [] }, { varNames := [`_v_tmp, restName] }]
      let #[sNil, sCons] := subs | break
      if !(← closeByFalseHyp? sNil.mvarId curHmName) then
        let _ ← evalTacticAt (← `(tactic| contradiction)) sNil.mvarId
      let vSubs ← sCons.mvarId.withContext do
        let some vDecl := (← getLCtx).findFromUserName? `_v_tmp
          | throwError "unpackEntryArgs: missing `_v_tmp`"
        sCons.mvarId.cases vDecl.fvarId
          #[{ varNames := [argName] }, { varNames := [argName] },
            { varNames := [argName] }, { varNames := [argName] }]
      let mut nextGoal? : Option MVarId := none
      let hm0Id := mkIdent hm0Name
      let hmRestId := mkIdent hmRestName
      for vs in vSubs do
        let hmSubs ← vs.mvarId.withContext do
          let some mDecl := (← getLCtx).findFromUserName? curHmName
            | throwError "unpackEntryArgs: missing `{curHmName}`"
          vs.mvarId.cases mDecl.fvarId #[{ varNames := [hm0Name, hmRestName] }]
        let #[sAnd] := hmSubs
          | throwError "unpackEntryArgs: unexpected `ArgsMatchLocs` cases result"
        let gsSimp ← evalTacticAt (← `(tactic|
          try dsimp only [$argsMatchId:ident, $matchesValId:ident] at $hm0Id:ident $hmRestId:ident))
          sAnd.mvarId
        let [gSimp] := gsSimp | continue
        if ← closeByFalseHyp? gSimp hm0Name then
          continue
        let hm0IsTrue ← gSimp.withContext do
          if let some hm0Decl := (← getLCtx).findFromUserName? hm0Name then
            return (← whnf (← instantiateMVars hm0Decl.type)).isConstOf ``True
          return false
        if !hm0IsTrue then
          let saved ← saveState
          let closed ← try
            let rem ← evalTacticAt (← `(tactic| nomatch $hm0Id:ident)) gSimp
            if rem.isEmpty then
              Pure.pure true
            else
              restoreState saved
              Pure.pure false
          catch _ =>
            restoreState saved
            try
              let rem ← evalTacticAt (← `(tactic| contradiction)) gSimp
              if rem.isEmpty then
                Pure.pure true
              else
                restoreState saved
                Pure.pure false
            catch _ =>
              restoreState saved
              Pure.pure false
          if closed then
            continue
        let gClean ← gSimp.withContext do
          if let some hm0Decl := (← getLCtx).findFromUserName? hm0Name then
            gSimp.tryClear hm0Decl.fvarId
          else
            return gSimp
        if nextGoal?.isSome then
          throwError "unpackEntryArgs: multiple non-contradictory `Val` branches remained"
        nextGoal? := some gClean
      let some gNext := nextGoal? | break
      g := gNext
      curArgsName := restName
      curHmName := hmRestName
  return g

/-! ## 4. Entry & Basic-Block / Pure Stepping Tactics -/

/-- Parse `v2_start as <ipat>` patterns into the shared `CoreOps.IPat` AST. -/
private partial def parseV2StartPat (stx : TSyntax `ipat) : MacroM AtomSep.IPM.CoreOps.IPat := do
  match stx with
  | `(ipat| $id:ident) => return .ident id.getId
  | `(ipat| #$id:ident) => return .pers id.getId
  | `(ipat| %$id:ident) => return .pure id.getId
  | `(ipat| _) => return .wild
  | `(ipat| [$ps:ipat*]) => return .conj (← ps.toList.mapM parseV2StartPat)
  | `(ipat| ⟨$ps:ipat,*⟩) => return .tuple (← ps.getElems.toList.mapM parseV2StartPat)
  | `(ipat| ($l:ipat | $r:ipat)) => return .disj (← parseV2StartPat l) (← parseV2StartPat r)
  | `(ipat| >$p:ipat) => return .mod (← parseV2StartPat p)
  | _ => Macro.throwErrorAt stx "unsupported `v2_start as` intro pattern"

/-- Core implementation of `v2_start` (with optional `as pat`). -/
private def v2StartCore (patOpt : Option (TSyntax `ipat)) : TacticM Unit := do
  let g0 ← getMainGoal
  let mut g := g0
  let fnInfo? ← g.withContext do
    let ty := (← whnfR (← instantiateMVars (← g.getType))).consumeMData
    match ty.getAppFnArgs with
    | (`VDec.V2.FnV2Ok, #[_, _, _, fnExpr, specExpr]) =>
      let v2Ops ← findV2ArchOps? (some (mkConst `VDec.V2.arm64V2Arch)) none
      return some (mkConst v2Ops.archConst, v2Ops, fnExpr, specExpr)
    | (`VDec.V2.FnV2OkWith, #[_, _, _, _, fnExpr, specExpr]) =>
      let v2Ops ← findV2ArchOps? (some (mkConst `VDec.V2.arm64V2Arch)) none
      return some (mkConst v2Ops.archConst, v2Ops, fnExpr, specExpr)
    | (`VDec.V2.FnV2OkG, #[propTy, archExpr, _, _, _, fnExpr, specExpr]) =>
      let v2Ops ← findV2ArchOps? (some archExpr) (some propTy)
      return some (archExpr, v2Ops, fnExpr, specExpr)
    | _ => return none
  let mut v2Ops : V2ArchOps := default
  let mut specUnfold? : Option Name := none
  if let some (_archExpr, ops, fnExpr, specExpr) := fnInfo? then
    v2Ops := ops
    specUnfold? ← g.withContext do
      match specExpr.getAppFn.constName? with
      | some sn =>
        if ← isReducible sn then
          return some sn
        else
          return none
      | none => return none
    let (_, g1) ← g.intro `allocaBase
    let (_, g2) ← g1.intro `args
    let (_, g3) ← g2.intro `hab
    let (_, g4) ← g3.intro `hmatch
    let g5 ← unpackEntryArgs v2Ops g4 `args `hmatch
    g ← g5.withContext do
      let proj ← mkAppM ``VDec.IR.IRFn.allocas #[fnExpr]
      let allocasVal ← whnf proj
      let ty5 ← instantiateMVars (← g5.getType)
      let ty5' := ty5.replace fun e => if e == proj then some allocasVal else none
      if ty5' != ty5 then
        g5.replaceTargetDefEq ty5'
      else
        return g5
    if let some sn := specUnfold? then
      g ← g.withContext do
        let mut thms : SimpTheorems := {}
        thms ← thms.addDeclToUnfold sn
        let sctx ← Simp.mkContext (config := { zeta := false, beta := true, iota := true, proj := true })
          (simpTheorems := #[thms])
        let ty ← instantiateMVars (← g.getType)
        let ty' ← dsimpGuarded ty sctx
        if ty' != ty then g.replaceTargetDefEq ty' else return g
  else
    -- Non-`FnV2OkG` goal (already `P ⊢ wpBlockG ...` or `EnvsEntails ...`): infer `v2Ops` from goal.
    v2Ops ← g.withContext do
      let ty ← instantiateMVars (← g.getType)
      if let some (ctx, _, _, Q) ← parseEnvsEntailsCtx? ty then
        findV2ArchOps? (← archExprFromGoalQ? Q) (some ctx.propTy)
      else
        let all ← getAllV2ArchOps
        for ops in all do
          let ipmOps? ← findIpmOpsForProp? (mkConst ops.propTy)
          if let some ipmOps := ipmOps? then
            if ty.isAppOf ipmOps.entails then
              return ← findV2ArchOps? (← archExprFromGoalQ? ty.appArg!) (some (mkConst ops.propTy))
        findV2ArchOps? none none
  -- Definitionally expand `allocasUninit` / `CallSpec.fn*` / `abiValsOfVals` without unfolding sealed `SepProp`.
  g ← g.withContext do
    let env ← getEnv
    let mut thms : SimpTheorems := {}
    for c in #[v2Ops.allocasUninitConst, `VDec.IR.allocasUninit, `VDec.IR.allocasUninitW,
        ``VDec.V2.V2Arch.allocasUninit, ``VDec.V2.V2Arch.logic,
        ``IpmLogic.Entails, ``IpmLogic.sepConj, ``IpmLogic.emp, ``IpmLogic.ptsToUninit,
        ``VDecWorld.sepConj, ``VDecWorld.emp, ``VDecWorld.ptsToUninit,
        ``AtomSep.ABI.V2.GenericCallSpec.pre, ``AtomSep.ABI.V2.GenericCallSpec.post,
        ``AtomSep.ABI.V2.CallSpec.a64, ``AtomSep.ABI.V2.CallSpec.a128, ``AtomSep.ABI.V2.CallSpec.listGetD,
        ``AtomSep.ABI.V2.AbiVal.as64, ``AtomSep.ABI.V2.AbiVal.as128,
        ``VDec.IR.envGetList, ``VDec.IR.envGet, ``VDec.V2.abiValsOfVals, ``VDec.V2.abiValOfVal,
        ``List.map] ++ v2Ops.extraIrSimpConsts do
      if env.contains c then
        thms ← thms.addDeclToUnfold c
    if let some ipmOps ← findIpmOpsForProp? (mkConst v2Ops.propTy) then
      if env.contains ipmOps.ipmInst then
        thms ← thms.addDeclToUnfold ipmOps.ipmInst
    let sctx ← Simp.mkContext (config := { zeta := false, beta := true, iota := true, proj := true })
      (simpTheorems := #[thms])
    let ty ← instantiateMVars (← g.getType)
    let (ty', _) ← dsimp ty sctx
    if ty' != ty then g.replaceTargetDefEq ty' else pure g
  let gs1 ← match ← findIpmOpsForProp? (mkConst v2Ops.propTy) with
    | some ipmOps =>
      let sSepEmp := mkIdent ipmOps.sepConjEmpSimp
      let sEmpSep := mkIdent ipmOps.empSepConjSimp
      evalTacticAt (← `(tactic| try simp only [$sSepEmp:ident, $sEmpSep:ident])) g
    | none => pure [g]
  let [g2] := gs1 | replaceMainGoal gs1; return
  let gs2 ← match patOpt with
    | none => evalTacticAt (← `(tactic| ipm enter)) g2
    | some pat =>
      let parsed ← liftMacroM <| parseV2StartPat pat
      AtomSep.IPM.CoreOps.startCore g2 (some parsed)
  let gs3 ← gs2.mapM dsimpIrGoal
  replaceMainGoal gs3

/-- Enter a `FnV2Ok` / `FnV2OkWith` / `FnV2OkG` or `P ⊢ wpBlock` goal in IPM mode:
    introduces `allocaBase args hab hmatch`, unpacks entry `args` against `spec.sig.argLocs`,
    expands concrete `allocasUninit`, enters IPM (`ipm enter`), and reduces IR expressions. -/
elab "v2_start" : tactic => v2StartCore none

/-- Enter a `FnV2Ok` / `FnV2OkWith` / `FnV2OkG` or `P ⊢ wpBlock` goal in IPM mode with explicit
    hypothesis naming (e.g., `v2_start as [#hctx [h1 h2]]`). -/
elab "v2_start" " as " pat:ipat : tactic => v2StartCore (some pat)

/-- Resolve the `V2ArchOps` (and its `archConst` identifier) for an IPM or plain `Entails` goal. -/
private def goalV2ArchOps (g : MVarId) : MetaM V2ArchOps := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  if let some (ctx, _, _, Q) ← parseEnvsEntailsCtx? ty then
    findV2ArchOps? (← archExprFromGoalQ? Q) (some ctx.propTy)
  else
    let all ← getAllV2ArchOps
    for ops in all do
      if let some ipmOps ← findIpmOpsForProp? (mkConst ops.propTy) then
        if ty.isAppOf ipmOps.entails then
          return ops
    findV2ArchOps? none none

/-- Unfold one `wpBlockG` goal into `wpOpsG` for its current block `bid` via `wpBlockG_step`. -/
elab "wp_block" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let archId := mkIdent (← goalV2ArchOps g).archConst
  let gs ← evalTacticAt (← `(tactic|
    refine AtomSep.IPM.EnvsEntails.conseq_goal (L := ($archId).logic)
      (VDec.V2.wpBlockG_step (A := $archId) rfl) ?_)) g
  let [g'] := gs | throwError "wp_block: `fn.blocks[bid]?` did not reduce by `rfl`"
  let g' ← dsimpIrGoal g'
  replaceMainGoal [g']

/-- Step a single `.pure` instruction in `wpOpsG` (unfolding `wpBlockG` first if needed). -/
elab "wp_pure" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let g ← g.withContext do
    let some (_, _, _, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "wp_pure: expected `EnvsEntails` goal"
    if (← whnfR Q).isAppOf ``VDec.V2.wpBlockG then
      let [g'] ← evalTacticAt (← `(tactic| wp_block)) g | return g
      return g'
    return g
  let archId := mkIdent (← goalV2ArchOps g).archConst
  let gs ← evalTacticAt (← `(tactic|
    refine AtomSep.IPM.EnvsEntails.conseq_goal (L := ($archId).logic)
      (VDec.V2.wpOpsG_pure (A := $archId)) ?_)) g
  let [g'] := gs | throwError "wp_pure: head op is not `Op.pure`"
  let g' ← dsimpIrGoalQOnly g'
  replaceMainGoal [g']

/-- Step `.undef64` by introducing an arbitrary `BitVec 64`. -/
elab "wp_undef" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let archId := mkIdent (← goalV2ArchOps g).archConst
  let gs ← evalTacticAt (← `(tactic|
    refine AtomSep.IPM.EnvsEntails.conseq_goal (L := ($archId).logic)
      (VDec.V2.wpOpsG_undef64 (A := $archId)) ?_;
    ipm intro _)) g
  let gs' ← gs.mapM dsimpIrGoalQOnly
  replaceMainGoal gs'

/-! ## 5. Memory & Pure Step Automation (`wp_step` / `wp_steps`) -/

def parseEnvAndHeadOp? (Q : Expr) :
    MetaM (Option (Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr)) := do
  let Q ← whnfR (← instantiateMVars Q)
  match Q.getAppFnArgs with
  | (``VDec.V2.wpOpsG, #[_, arch, envCtx, cfg, allocaBase, ops, env, K]) =>
    let ops ← whnf ops
    match ops.getAppFnArgs with
    | (``List.cons, #[_, op, rest]) =>
      return some (arch, envCtx, cfg, allocaBase, op, rest, env, K)
    | _ => return none
  | _ => return none

/-- Safe address equality check for memory ops: stays at `.reducible` transparency and catches
    recursion-depth / kernel blowups on unrewritten symbolic or negative two's-complement addresses
    so `wp_steps` stops cleanly instead of aborting. -/
private def addrMatches (a b : Expr) : MetaM Bool := do
  try
    if ← atomsMatch a b then return true
    withTransparency .reducible (isDefEq a b)
  catch _ =>
    return false

private def isPtsToUninitMatching? (ctx : IpmCtx) (addr target : Expr) : MetaM (Option Expr) := do
  match ctx.isPtsToUninit? target with
  | some (a, len) =>
    if ← addrMatches a addr then return some len else return none
  | none => return none

private def isPtsToMatching? (ctx : IpmCtx) (addr target : Expr) : MetaM (Option (Expr × Expr)) := do
  match ctx.isPtsTo? target with
  | some (a, dq, bs) =>
    if ← addrMatches a addr then return some (dq, bs) else return none
  | none => return none

private def isExclFuel? (v2Ops : V2ArchOps) (target : Expr) : MetaM (Option Expr) := do
  match target.getAppFnArgs with
  | (nm, #[fuel]) =>
    if nm == v2Ops.exclFuelConst then return some fuel else return none
  | _ => return none

/-- Construct a standard `Nat` literal (already wrapped as `OfNat.ofNat Nat n` by `Lean.mkNatLit`). -/
private def mkOfNat (n : Nat) : Expr :=
  mkNatLit n

/-- Check whether `goalTy` contains a `List.length xs` where `xs` is NOT a small literal list
    (e.g. a long `List.cons` spine, a global constant, or a `.proj` of a constant like
    `ObjDataAtom.bytes`), so `solvePureSideGoal` avoids elaborator `List.length_cons` / `decide`
    recursion and uses `omega` / `decide +kernel` instead. -/
private def hasNonSmallListLengthArg (goalTy : Expr) : MetaM Bool := do
  let rec go (f : Nat) (cur : Expr) : MetaM Bool := do
    match f with
    | 0 => return false
    | f' + 1 =>
      let c := cur.cleanupAnnotations
      if isLongListCons c 24 then return true
      match c.getAppFnArgs with
      | (``List.length, #[_, xs]) =>
        let xs0 := xs.cleanupAnnotations
        if isLongListCons xs0 24 then return true
        match xs0 with
        | .const nm _ =>
          if nm != ``List.nil then return true
        | .proj _ _ _ => return true
        | _ => Pure.pure ()
        if !xs0.hasLooseBVars then
          try
            let xsR ← withTransparency .reducible (whnf xs0)
            let xsR := xsR.cleanupAnnotations
            if isLongListCons xsR 24 then return true
            match xsR with
            | .proj _ _ major =>
              if major.cleanupAnnotations.isConst then return true
            | .const nm _ =>
              if nm != ``List.nil then return true
            | _ =>
              if let some fn := xsR.getAppFn.constName? then
                if let some info := (← getEnv).getProjectionFnInfo? fn then
                  if !info.fromClass && xsR.getAppNumArgs > info.numParams then
                    if (xsR.getArg! info.numParams).cleanupAnnotations.isConst then
                      return true
          catch _ => Pure.pure ()
        return false
      | _ =>
        match c with
        | .app fn arg =>
          if ← go f' fn then return true
          go f' arg
        | .proj _ _ b => go f' b
        | _ => return false
  go 64 goalTy

/-- Fast O(1) concrete byte-length / Nat evaluator for `List.length` and small arithmetic terms
    used to short-circuit provably-false side goals (e.g. `4 = 8` or `16 ≤ 8`) before running
    expensive `simp_all` / `omega` / `bv_omega` searches. -/
private partial def evalKnownNatLen? (e : Expr) (fuel : Nat := 24) : MetaM (Option Nat) := do
  if fuel == 0 then return none
  let e := e.cleanupAnnotations
  if let some n ← evalNatExpr? e then
    return some n
  match e.getAppFnArgs with
  | (``AsmCore.MemWidth.bytes, #[w]) =>
    match w.cleanupAnnotations.constName? with
    | some ``AsmCore.MemWidth.B8 => return some 1
    | some ``AsmCore.MemWidth.H16 => return some 2
    | some ``AsmCore.MemWidth.W32 => return some 4
    | some ``AsmCore.MemWidth.X64 => return some 8
    | _ => return none
  | (``List.length, #[_, xs]) =>
    let xs := xs.cleanupAnnotations
    match xs.getAppFnArgs with
    | (``AsmCore.leBytes16, _) => return some 2
    | (``AsmCore.leBytes32, _) => return some 4
    | (``AsmCore.leBytes64, _) => return some 8
    | (``AsmCore.leBytes128, _) => return some 16
    | (``VDec.IR.encodeStoreVal, #[w, _]) =>
      evalKnownNatLen? (mkApp (mkConst ``AsmCore.MemWidth.bytes) w) (fuel - 1)
    | (``List.nil, _) => return some 0
    | (``List.cons, #[_, _, tail]) =>
      let some n ← evalKnownNatLen? (← mkAppM ``List.length #[tail]) (fuel - 1) | return none
      return some (n + 1)
    | (``List.replicate, #[_, n, _]) => evalKnownNatLen? n (fuel - 1)
    | (``List.append, #[_, a, b]) =>
      let some na ← evalKnownNatLen? (← mkAppM ``List.length #[a]) (fuel - 1) | return none
      let some nb ← evalKnownNatLen? (← mkAppM ``List.length #[b]) (fuel - 1) | return none
      return some (na + nb)
    | (``List.set, #[_, a, _, _]) =>
      evalKnownNatLen? (← mkAppM ``List.length #[a]) (fuel - 1)
    | (``List.map, #[_, _, _, a]) =>
      evalKnownNatLen? (← mkAppM ``List.length #[a]) (fuel - 1)
    | _ => return none
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``Nat.add, #[a, b]) =>
    let some na ← evalKnownNatLen? a (fuel - 1) | return none
    let some nb ← evalKnownNatLen? b (fuel - 1) | return none
    return some (na + nb)
  | (``HSub.hSub, #[_, _, _, _, a, b]) | (``Nat.sub, #[a, b]) =>
    let some na ← evalKnownNatLen? a (fuel - 1) | return none
    let some nb ← evalKnownNatLen? b (fuel - 1) | return none
    return some (na - nb)
  | _ => return none

/-- Cached `SimpTheorems` bundles for `solvePureSideGoal` (built once per module/environment,
    never reparsing 20-lemma `simp only [...]` syntax per call). Tracks any non-imported
    auxiliary constants in `auxDeps` and validates `env.containsOnBranch` so cached entries are
    always safe under parallel elaboration (`Elab.async`) and `saveState` backtracking. -/
private structure PureSideGoalSimpCache where
  mainModule : Name := .anonymous
  numModules : Nat := 0
  numImported : Nat := 0
  isExporting : Bool := false
  auxDeps : Array Name := #[]
  lenBase? : Option SimpTheorems := none
  lenConsExtra? : Option SimpTheorems := none
  align? : Option SimpTheorems := none
  bvSide? : Option SimpTheorems := none
  divMod? : Option SimpTheorems := none
  divModSimprocs? : Option Simp.Simprocs := none
  deriving Nonempty

private initialize pureSideGoalSimpCache : IO.Ref PureSideGoalSimpCache ← IO.mkRef {}

/-- Return the cached `(lenBase, lenConsExtra, align, bvSide, divMod, divModSimprocs)` tables. -/
private def getCachedSideSimpTables :
    MetaM (SimpTheorems × SimpTheorems × SimpTheorems × SimpTheorems × SimpTheorems × Simp.Simprocs) := do
  let env0 ← getEnv
  let mainMod := env0.header.mainModule
  let numMods := env0.header.moduleNames.size
  let numImp := env0.header.imports.size
  let isExp := env0.isExporting
  let cur ← pureSideGoalSimpCache.get
  if cur.mainModule == mainMod && cur.numModules == numMods && cur.numImported == numImp &&
      cur.isExporting == isExp && cur.auxDeps.all (fun nm => env0.containsOnBranch nm) then
    if let (some lb, some lc, some al, some bv, some dm, some dmSp) :=
        (cur.lenBase?, cur.lenConsExtra?, cur.align?, cur.bvSide?, cur.divMod?, cur.divModSimprocs?) then
      return (lb, lc, al, bv, dm, dmSp)
  let mut aux : Array Name := #[]
  let (lenBase, aux1) ← buildSideSimpTheorems env0 aux
    #[``AsmCore.MemWidth.bytes, ``VDec.IR.encodeStoreVal]
    #[``eq_self, ``iff_self, ``not_true_eq_false, ``not_false_eq_true, ``and_self, ``or_self,
      ``VDec.IR.length_encodeVecN, ``AtomSep.Pure.leBytes16_length,
      ``AtomSep.Pure.leBytes32_length, ``AtomSep.Pure.leBytes64_length,
      ``AtomSep.Pure.leBytes128_length, ``VDec.V2.length_writeSlice_uncond,
      ``List.length_replicate, ``List.length_take, ``List.length_drop,
      ``List.length_append, ``List.length_set, ``List.length_map,
      ``Bool.true_eq_false, ``Bool.false_eq_true, ``ite_true, ``ite_false]
  aux := aux1
  let (lenConsExtra, aux2) ← buildSideSimpTheorems env0 aux
    #[] #[``List.length_cons, ``List.length_nil]
  aux := aux2
  let (align, aux3) ← buildSideSimpTheorems env0 aux
    #[``AsmCore.MemWidth.isAligned] #[``eq_self, ``beq_iff_eq]
  aux := aux3
  let (bvSide, aux4) ← buildSideSimpTheorems env0 aux
    #[``AsmCore.MemWidth.bytes]
    #[``eq_self, ``beq_iff_eq, ``beq_eq_false_iff_ne, ``bne_iff_ne, ``bne_eq_false_iff_eq,
      ``VDec.V2.length_writeSlice_uncond,
      ``List.length_set, ``List.length_map, ``List.length_take, ``List.length_drop,
      ``List.length_append, ``List.length_replicate, ``List.length_cons, ``List.length_nil]
  aux := aux4
  let (divMod, aux5) ← buildSideSimpTheorems env0 aux
    #[``AsmCore.MemWidth.bytes]
    #[``eq_self, ``BitVec.zeroExtend_eq_setWidth, ``BitVec.truncate_eq_setWidth,
      ``BitVec.toNat_shiftLeft, ``BitVec.toNat_setWidth, ``BitVec.toNat_udiv, ``BitVec.toNat_umod,
      ``BitVec.toNat_and, ``BitVec.toNat_ofNat,
      ``Nat.shiftLeft_eq, ``Nat.and_two_pow_sub_one_eq_mod,
      ``VDec.V2.length_writeSlice_uncond,
      ``List.length_replicate, ``List.length_take, ``List.length_drop, ``List.length_append,
      ``List.length_set, ``List.length_map]
  let mut dmSp : Simp.Simprocs := {}
  for spNm in #[``BitVec.reduceToNat, ``Nat.reducePow, ``Nat.reduceMod] do
    try
      dmSp ← dmSp.add spNm (post := true)
    catch _ => Pure.pure ()
  pureSideGoalSimpCache.set {
    mainModule := mainMod, numModules := numMods, numImported := numImp, isExporting := isExp,
    auxDeps := aux5, lenBase? := some lenBase, lenConsExtra? := some lenConsExtra,
    align? := some align, bvSide? := some bvSide, divMod? := some divMod,
    divModSimprocs? := some dmSp
  }
  return (lenBase, lenConsExtra, align, bvSide, divMod, dmSp)

/-- Known spatial/program heads that are never relevant to pure side goals. -/
private def isSpatialOrProgramHead (nm : Name) : Bool :=
  nm == ``AtomSep.IPM.EnvsEntails || nm == ``AtomSep.IPM.IpmLogic.Entails ||
  nm == `AtomSep.Entails || nm == `AtomSep.Reaches || nm == `AtomSep.WpAt ||
  nm == `AtomSep.ABI.V2.FnSpecAt || nm == `AtomSep.ABI.V2.CallSpec ||
  nm == `AtomSep.AbiCallOk || nm == `Arm64.Process.ElfRunsTo ||
  nm == `VDec.V2.wpBlockG || nm == `VDec.V2.wpOpsG || nm == `VDec.V2.wpTermG

/-- Equivalence-family IDs for rigid logical/arithmetic heads. Definitionally equal head families
    (`LE.le`/`Nat.le`/`GE.ge`, `LT.lt`/`Nat.lt`/`GT.gt`, `Ne`/`Not`) share an ID so only genuinely
    incompatible pairs (`Eq` vs `LE.le`, `And` vs `Or`, etc.) are filtered out without `isDefEq`. -/
private def rigidSidePropFamily? (nm : Name) : Option Nat :=
  if nm == ``Eq then some 0
  else if nm == ``LE.le || nm == ``Nat.le || nm == ``GE.ge then some 1
  else if nm == ``LT.lt || nm == ``Nat.lt || nm == ``GT.gt then some 2
  else if nm == ``Ne || nm == ``Not then some 3
  else if nm == ``And then some 4
  else if nm == ``Or then some 5
  else if nm == ``Iff then some 6
  else if nm == ``False then some 7
  else if nm == ``True then some 8
  else none

private def incompatibleSidePropHeads (gh nm : Name) : Bool :=
  match rigidSidePropFamily? gh, rigidSidePropFamily? nm with
  | some f1, some f2 => f1 != f2
  | _, _ => false

/-- Return `true` if `e` mentions `List.cons`/`List.nil` syntactically, or contains a
    `List.length xs` whose `xs` reducibly unfolds (`whnfR`, e.g. `abbrev` or `let`) to
    `List.cons`/`List.nil`. -/
private partial def hasListConsOrNilM (e : Expr) (fuel : Nat := 64) : MetaM Bool := do
  if (e.find? fun s => s.isConstOf ``List.cons || s.isConstOf ``List.nil).isSome then
    return true
  let rec go (f : Nat) (cur : Expr) : MetaM Bool := do
    match f with
    | 0 => return false
    | f' + 1 =>
      let c := cur.cleanupAnnotations
      if c.isAppOfArity ``List.length 2 then
        let xs := c.getArg! 1
        if !xs.hasLooseBVars then
          let xsR ← whnfR xs
          if xsR.isAppOfArity ``List.cons 3 || xsR.isAppOfArity ``List.nil 1 then
            return true
        go f' xs
      else
        match c with
        | .app fn arg =>
          if ← go f' fn then return true
          go f' arg
        | .lam _ t b _ | .forallE _ t b _ =>
          if ← go f' t then return true
          go f' b
        | .letE _ t v b _ =>
          if ← go f' t then return true
          if ← go f' v then return true
          go f' b
        | .proj _ _ b => go f' b
        | _ => return false
  go fuel e

private def collectFVarsWithLets (lctx : LocalContext) (e : Expr) (init : FVarIdSet) :
    Nat → FVarIdSet
  | 0 =>
    (Lean.collectFVars {} e).fvarIds.foldl (fun acc fv => acc.insert fv) init
  | d + 1 =>
    let direct := (Lean.collectFVars {} e).fvarIds
    let s := direct.foldl (fun acc fv => acc.insert fv) init
    direct.foldl (init := s) fun acc fv =>
      match lctx.find? fv with
      | some decl =>
        match decl.value? (allowNondep := true) with
        | some v => collectFVarsWithLets lctx v acc d
        | none => acc
      | none => acc

/-- True when `e` is a bare FVar in `active`, a structure field projection chain (`.proj` or
    non-class projection function) of an active FVar, or `List.length` of one. -/
private partial def isActiveAtomicOrProj (env : Environment) (e : Expr) (active : FVarIdSet) :
    Bool :=
  let c := e.cleanupAnnotations
  match c with
  | .fvar fv => active.contains fv
  | .proj _ _ b => isActiveAtomicOrProj env b active
  | _ =>
    if c.isAppOfArity ``List.length 2 then
      isActiveAtomicOrProj env (c.getArg! 1) active
    else
      match c.getAppFn.constName? with
      | some fn =>
        match env.getProjectionFnInfo? fn with
        | some info =>
          !info.fromClass && c.getAppNumArgs > info.numParams &&
            isActiveAtomicOrProj env (c.getArg! info.numParams) active
        | none => false
      | none => false

/-- Check whether `ty` is a directed defining equality `lhs = rhs` where either side is an active
    FVar, a structure field projection of an active FVar (e.g. `st.pos = p + 1`), or
    `xs.length` for an active list `xs`. -/
private def isDefiningEqForActive (env : Environment) (ty : Expr) (active : FVarIdSet) : Bool :=
  match ty.eq? with
  | some (_, lhs, rhs) =>
    isActiveAtomicOrProj env lhs active || isActiveAtomicOrProj env rhs active
  | none => false

/-- Select the small cone of pure local `Prop` hypotheses relevant to `goalClean` (excluding
    spatial/VDec/program hypotheses, oversized terms, and unrelated register definitions) so
    `omega`, `simp_all`, `assumption`, and `bv_omega` operate on ~2–10 hypotheses instead of 150+. -/
private def selectRelevantPureHyps (goalClean : Expr) : MetaM FVarIdSet := do
  let env ← getEnv
  let lctx ← getLCtx
  let seedFVars := collectFVarsWithLets lctx goalClean {} 2
  -- First pass: collect compact pure `Prop` candidates and FVar frequencies.
  let mut cands : Array (FVarId × Expr × Array FVarId) := #[]
  let mut fvarFreq : Std.HashMap FVarId Nat := {}
  let mut keep : FVarIdSet := {}
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty := (← instantiateMVars decl.type).cleanupAnnotations
    if let some nm := ty.getAppFn.constName? then
      if isSpatialOrProgramHead nm then continue
    if astSizeBounded ty 0 601 > 600 then continue
    if !(← isProp ty) then continue
    if ty.isConstOf ``True then continue
    if ty.isConstOf ``False then
      keep := keep.insert decl.fvarId
      continue
    let fvs := (Lean.collectFVars {} ty).fvarIds
    for fv in fvs do
      fvarFreq := fvarFreq.insert fv (fvarFreq.getD fv 0 + 1)
    cands := cands.push (decl.fvarId, ty, fvs)
  -- Prioritize most-recent hypotheses first so local branch/step facts are never evicted by
  -- stale hypotheses earlier in `lctx`.
  let candsRev := cands.reverse
  let mut active := seedFVars
  let mut keptCount := keep.size
  let maxKept := 48
  -- Reserve headroom for defining-equality / subset hops and 0-FVar table facts so large blocks
  -- of unrelated `fvs ⊆ seedFVars` or 0-FVar noise never starve transitive chains like
  -- `st.pos = p + 1` -> `p + 1 < inBytes.length`.
  let seedSubsetCap := 28
  for (fid, _, fvs) in candsRev do
    if keptCount ≥ seedSubsetCap then break
    if !keep.contains fid && !fvs.isEmpty && fvs.all (fun fv => active.contains fv) then
      keep := keep.insert fid
      keptCount := keptCount + 1
  -- Pass 2a (priority): up to 3 hops of defining equalities (`isDefiningEqForActive`, including
  -- struct projections like `st.pos = p + 1` even when `st` or `inBytes` is a high-frequency hub)
  -- and exact-subset (`allIn`) hypotheses before general non-hub (`freq ≤ 12`) or 0-FVar noise.
  if !active.isEmpty then
    for _ in [:3] do
      if keptCount ≥ maxKept then break
      let mut added := false
      let mut nextActive := active
      for (fid, ty, fvs) in candsRev do
        if keptCount ≥ maxKept then break
        if keep.contains fid || fvs.isEmpty then continue
        let allIn := fvs.all (fun fv => active.contains fv)
        let isDefEq := isDefiningEqForActive env ty active
        if allIn || isDefEq then
          keep := keep.insert fid
          keptCount := keptCount + 1
          added := true
          for fv in fvs do
            nextActive := nextActive.insert fv
      active := nextActive
      if !added then break
  -- Pass 2b: compact 0-FVar facts (such as global byte-table length hypotheses
  -- `myDataAtom.bytes.length = 200`), prioritizing those sharing a constant with `goalClean`.
  let goalConsts := goalClean.getUsedConstantsAsSet
  for (fid, ty, fvs) in candsRev do
    if keptCount ≥ maxKept then break
    if !keep.contains fid && fvs.isEmpty &&
        ty.getUsedConstants.any (fun c => goalConsts.contains c) then
      keep := keep.insert fid
      keptCount := keptCount + 1
  -- Pass 2c: up to 3 hops along non-hub FVars (`freq ≤ 12`) and newly closed subsets.
  if !active.isEmpty then
    for _ in [:3] do
      if keptCount ≥ maxKept then break
      let mut added := false
      let mut nextActive := active
      for (fid, ty, fvs) in candsRev do
        if keptCount ≥ maxKept then break
        if keep.contains fid || fvs.isEmpty then continue
        let allIn := fvs.all (fun fv => active.contains fv)
        let sharesNonHub := fvs.any (fun fv => active.contains fv && fvarFreq.getD fv 0 ≤ 12)
        let isDefEq := isDefiningEqForActive env ty active
        if allIn || sharesNonHub || isDefEq then
          keep := keep.insert fid
          keptCount := keptCount + 1
          added := true
          for fv in fvs do
            nextActive := nextActive.insert fv
      active := nextActive
      if !added then break
  -- Pass 2d: remaining compact 0-FVar facts if budget remains.
  for (fid, _, fvs) in candsRev do
    if keptCount ≥ maxKept then break
    if !keep.contains fid && fvs.isEmpty then
      keep := keep.insert fid
      keptCount := keptCount + 1
  return keep

/-- Fast `rfl` check at reducible transparency (zero tactic syntax parsing). -/
private def tryReflReducible (g : MVarId) (goalClean : Expr) : MetaM Bool := do
  match goalClean.eq? with
  | some (_, lhs, rhs) =>
    if lhs == rhs then
      try g.refl; return true catch _ => return false
    let ok ← withTransparency .reducible do isDefEq lhs rhs
    if ok then
      try g.refl; return true catch _ => return false
    return false
  | none => return false

/-- Check whether a constant name is a `checkCall` or `checkTailCall` head (generic or arch). -/
private def isCheckCallHead (nm : Name) : Bool :=
  nm == ``VDec.V2.V2Arch.checkCall || nm == ``VDec.V2.V2Arch.checkTailCall ||
  nm == `VDec.V2.CallCfg.checkCall || nm == `VDec.V2.CallCfg.checkTailCall ||
  nm.getString! == "checkCall" || nm.getString! == "checkTailCall"

/-- Fast rigid filter for `Eq` hypotheses against an `Eq` goal: skips mismatched equality types
    (e.g. `BitVec`/`Nat`/`SepProp`/`List` vs `Bool`) and `true` vs `false` RHS mismatches. -/
private def incompatibleEqShapes (goalClean ty : Expr) : Bool :=
  match goalClean.eq?, ty.eq? with
  | some (gEqTy, _, gRhs), some (tEqTy, _, tRhs) =>
    let gTyHead? := gEqTy.cleanupAnnotations.getAppFn.constName?
    let tTyHead? := tEqTy.cleanupAnnotations.getAppFn.constName?
    let tyMismatch := match gTyHead?, tTyHead? with
      | some gn, some tn =>
        gn != tn &&
        (gn == ``Bool || tn == ``Bool || gn == ``Nat || tn == ``Nat ||
         gn == ``BitVec || tn == ``BitVec || gn == ``List || tn == ``List ||
         gn == `AtomSep.SepProp || tn == `AtomSep.SepProp)
      | _, _ => false
    let boolRhsMismatch :=
      (gRhs.cleanupAnnotations.isConstOf ``Bool.true && tRhs.cleanupAnnotations.isConstOf ``Bool.false) ||
      (gRhs.cleanupAnnotations.isConstOf ``Bool.false && tRhs.cleanupAnnotations.isConstOf ``Bool.true)
    tyMismatch || boolRhsMismatch
  | _, _ => false

/-- Fast reducible-transparency `assumption` scan skipping spatial/program hypotheses and
    checking syntactic equality before `isDefEq` (newest hypotheses first). -/
private def tryAssumptionReducible (g : MVarId) (goalClean : Expr) : MetaM Bool := do
  g.withContext do
    let lctx ← getLCtx
    let mut decls : Array LocalDecl := #[]
    for decl in lctx do
      if !decl.isImplementationDetail then
        decls := decls.push decl
    for decl in decls.reverse do
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      if ty == goalClean then
        g.assign decl.toExpr
        return true
    let goalHead? := goalClean.getAppFn.constName?
    for decl in decls.reverse do
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      if let some nm := ty.getAppFn.constName? then
        if isSpatialOrProgramHead nm then continue
        if let some gh := goalHead? then
          if incompatibleSidePropHeads gh nm then continue
      if incompatibleEqShapes goalClean ty then continue
      if ← withTransparency .reducible (isDefEq ty goalClean) then
        g.assign decl.toExpr
        return true
    return false

/-- Bounded default-transparency `assumption` on an already-pruned goal, scanning newest
    hypotheses first, skipping rigid prop-head / `Eq`-type mismatches, and prioritizing
    `checkCall`/`checkTailCall` hypotheses with per-candidate heartbeat caps so unrelated
    earlier hypotheses cannot starve a matching `hchk` hypothesis. -/
private def tryAssumptionDefaultPruned (g : MVarId) : TacticM Bool := do
  g.withContext do
    let goalClean := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let goalHead? := goalClean.getAppFn.constName?
    let goalIsCheckCall := match goalClean.eq? with
      | some (_, lhs, rhs) =>
        rhs.cleanupAnnotations.isConstOf ``Bool.true &&
        match lhs.cleanupAnnotations.getAppFn.constName? with
        | some nm => isCheckCallHead nm
        | none => false
      | none => false
    let lctx ← getLCtx
    let mut tier1 : Array (LocalDecl × Expr) := #[]
    let mut tier2 : Array (LocalDecl × Expr) := #[]
    for decl in lctx do
      if decl.isImplementationDetail then continue
      let ty := (← instantiateMVars decl.type).cleanupAnnotations
      if let some nm := ty.getAppFn.constName? then
        if isSpatialOrProgramHead nm then continue
        if let some gh := goalHead? then
          if incompatibleSidePropHeads gh nm then continue
      if incompatibleEqShapes goalClean ty then continue
      let isTier1 := goalIsCheckCall && match ty.eq? with
        | some (_, lhs, rhs) =>
          rhs.cleanupAnnotations.isConstOf ``Bool.true &&
          match lhs.cleanupAnnotations.getAppFn.constName? with
          | some nm => isCheckCallHead nm
          | none => false
        | none => false
      if isTier1 then
        tier1 := tier1.push (decl, ty)
      else
        tier2 := tier2.push (decl, ty)
    for (decl, ty) in tier1.reverse do
      let ok ← withHeartbeatCap 20000 (do
        if ← isDefEq ty goalClean then
          g.assign decl.toExpr
          return true
        return false) false
      if ok then return true
    let mut checked2 : Nat := 0
    for (decl, ty) in tier2.reverse do
      if checked2 >= 24 then break
      if ← isProp ty then
        checked2 := checked2 + 1
        let ok ← withHeartbeatCap 2000 (do
          if ← isDefEq ty goalClean then
            g.assign decl.toExpr
            return true
          return false) false
        if ok then return true
    return false

/-- Run `omega` directly in `MetaM` on an already-pruned goal (zero syntax parsing). -/
private def tryOmegaPruned (g : MVarId) : MetaM Bool := do
  let saved ← saveState
  try
    match ← g.falseOrByContra with
    | none => return true
    | some gFalse =>
      gFalse.withContext do
        let lctx ← getLCtx
        let mut facts : Array Expr := #[]
        for decl in lctx do
          if !decl.isImplementationDetail then
            if ← isProp decl.type then
              facts := facts.push decl.toExpr
        Lean.Elab.Tactic.Omega.omega facts.toList gFalse
        if ← gFalse.isAssigned then
          return true
        restoreState saved
        return false
  catch _ =>
    restoreState saved
    return false

/-- Collect non-implementation `Prop` `FVarId`s in the pruned goal's local context. -/
private def prunedPropFVarIds (g : MVarId) : MetaM (Array FVarId) := do
  g.withContext do
    let lctx ← getLCtx
    let mut out : Array FVarId := #[]
    for decl in lctx do
      if !decl.isImplementationDetail then
        if ← isProp decl.type then
          out := out.push decl.fvarId
    return out

/-- Return `true` if `goal` or any `Prop` hypothesis in `g` mentions `List.cons`/`List.nil`
    (syntactically or via a reducible `List.length` argument). -/
private def goalOrHypsHaveListConsNil (g : MVarId) : MetaM Bool := do
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    if ← hasListConsOrNilM tgt then return true
    let lctx ← getLCtx
    for decl in lctx do
      if !decl.isImplementationDetail then
        if ← isProp decl.type then
          if ← hasListConsOrNilM (← instantiateMVars decl.type) then
            return true
    return false

/-- Solve pure equality/inequality/alignment side goals (`bs.length = w.bytes`, `off + len ≤ total`,
    `((bs.drop off).take len).length = len`, `w.isAligned addr = true`).
    Prunes irrelevant spatial/VDec hypotheses once, reuses cached `SimpTheorems` tables directly
    via `Lean.Meta.simpGoal`/`Lean.Meta.simpAll` (zero tactic-syntax reparsing), guards default
    `assumption` to the pruned context under a tight heartbeat cap, and uses `decide +kernel`
    for closed ground bounds on large constant tables. -/
@[noinline] private def isConcreteFalseSideGoal (goalClean : Expr) : MetaM Bool := do
  if let some (eqTy, lhs, rhs) := goalClean.eq? then
    if eqTy.cleanupAnnotations.isConstOf ``Nat then
      if let (some nl, some nr) := (← evalKnownNatLen? lhs, ← evalKnownNatLen? rhs) then
        if nl != nr then return true
  else
    match goalClean.getAppFnArgs with
    | (``LE.le, #[leTy, _, lhs, rhs]) =>
      if leTy.cleanupAnnotations.isConstOf ``Nat then
        if let (some nl, some nr) := (← evalKnownNatLen? lhs, ← evalKnownNatLen? rhs) then
          if nl > nr then return true
    | _ => Pure.pure ()
  return false

private def finishSideMVar (goalsBefore : List MVarId) (mvar : Expr) : TacticM (Option Expr) := do
  let prf ← instantiateMVars mvar
  if prf.hasMVar then return none
  setGoals goalsBefore
  return some prf

@[noinline] private def solveSideStageLen (goalsBefore : List MVarId) (mvar : Expr)
    (mPruned : MVarId) (goalClean : Expr) (saved : Tactic.SavedState)
    (lenBaseThms lenConsExtraThms : SimpTheorems) (congrThms : SimpCongrTheorems) :
    TacticM (Option Expr) := do
  -- Stage 2: cached target length-simplification + `omega` (without `List.length_cons` first).
  let lenBaseCtx ← Lean.Meta.Simp.mkContext {} #[lenBaseThms] congrThms
  let mut goalAfterBase := goalClean
  try
    let (res?, _) ← Lean.Meta.simpGoal mPruned lenBaseCtx (simplifyTarget := true)
    match res? with
    | none =>
      if let some prf ← finishSideMVar goalsBefore mvar then return some prf
    | some (_, g') =>
      let tgt' ← g'.withContext do instantiateMVars (← g'.getType)
      goalAfterBase := tgt'
      if tgt' != goalClean then
        if ← tryOmegaPruned g' then
          if let some prf ← finishSideMVar goalsBefore mvar then return some prf
  catch _ => Pure.pure ()
  restoreState saved
  -- Stage 2b: include `List.length_cons`/`List.length_nil` when `cons`/`nil` appears
  -- syntactically or via a reducible `List.length` argument (e.g. `abbrev pair := [b0, b1]`).
  if ← mPruned.withContext (hasListConsOrNilM goalAfterBase) then
    let lenConsCtx ← Lean.Meta.Simp.mkContext {} #[lenBaseThms, lenConsExtraThms] congrThms
    try
      let (res?, _) ← Lean.Meta.simpGoal mPruned lenConsCtx (simplifyTarget := true)
      match res? with
      | none =>
        if let some prf ← finishSideMVar goalsBefore mvar then return some prf
      | some (_, g') =>
        if ← tryOmegaPruned g' then
          if let some prf ← finishSideMVar goalsBefore mvar then return some prf
    catch _ => Pure.pure ()
    restoreState saved
  return none

@[noinline] private def solveSideStageAlign (goalsBefore : List MVarId) (mvar : Expr)
    (mPruned : MVarId) (alignThms : SimpTheorems) (congrThms : SimpCongrTheorems) :
    TacticM (Option Expr) := do
  let alignCtx ← Lean.Meta.Simp.mkContext {} #[alignThms] congrThms
  withHeartbeatCap 4000
    (do
      let propFVars ← prunedPropFVarIds mPruned
      let (res?, _) ← Lean.Meta.simpGoal mPruned alignCtx (simplifyTarget := true)
        (fvarIdsToSimp := propFVars)
      match res? with
      | none => finishSideMVar goalsBefore mvar
      | some (_, g') =>
        let gTy' := (← g'.withContext do instantiateMVars (← g'.getType)).cleanupAnnotations
        if ← tryAssumptionReducible g' gTy' then
          return ← finishSideMVar goalsBefore mvar
        if ← tryAssumptionDefaultPruned g' then
          return ← finishSideMVar goalsBefore mvar
        if !gTy'.hasFVar then
          try
            let rest ← evalTacticAt (← `(tactic| decide)) g'
            if rest.isEmpty then return ← finishSideMVar goalsBefore mvar
          catch _ => Pure.pure ()
        let rest ← evalTacticAt (← `(tactic| bv_omega)) g'
        if rest.isEmpty then finishSideMVar goalsBefore mvar else return none)
    none

@[noinline] private def solveSideStageSimpAll (goalsBefore : List MVarId) (mvar : Expr)
    (mPruned : MVarId) (saved : Tactic.SavedState)
    (lenBaseThms lenConsExtraThms : SimpTheorems) (congrThms : SimpCongrTheorems) :
    TacticM (Option Expr) := do
  let lenBaseCtx ← Lean.Meta.Simp.mkContext {} #[lenBaseThms] congrThms
  let saBase ← withHeartbeatCap 6000
    (do
      let (res?, _) ← Lean.Meta.simpAll mPruned lenBaseCtx
      match res? with
      | none => finishSideMVar goalsBefore mvar
      | some g' =>
        if ← tryOmegaPruned g' then finishSideMVar goalsBefore mvar
        else return none)
    none
  if let some prf := saBase then return some prf
  restoreState saved
  if ← goalOrHypsHaveListConsNil mPruned then
    let lenConsCtx ← Lean.Meta.Simp.mkContext {} #[lenBaseThms, lenConsExtraThms] congrThms
    let saCons ← withHeartbeatCap 6000
      (do
        let (res?, _) ← Lean.Meta.simpAll mPruned lenConsCtx
        match res? with
        | none => finishSideMVar goalsBefore mvar
        | some g' =>
          if ← tryOmegaPruned g' then finishSideMVar goalsBefore mvar
          else return none)
      none
    if let some prf := saCons then return some prf
    restoreState saved
  return none

@[noinline] private def solveSideStageBvOmega (goalsBefore : List MVarId) (mvar : Expr)
    (mPruned : MVarId) (bvSideThms : SimpTheorems) (congrThms : SimpCongrTheorems) :
    TacticM (Option Expr) := do
  let bvSideCtx ← Lean.Meta.Simp.mkContext {} #[bvSideThms] congrThms
  withHeartbeatCap 8000
    (do
      let propFVars ← prunedPropFVarIds mPruned
      let gAfter ←
        try
          let (res?, _) ← Lean.Meta.simpGoal mPruned bvSideCtx (simplifyTarget := true)
            (fvarIdsToSimp := propFVars)
          match res? with
          | none => return ← finishSideMVar goalsBefore mvar
          | some (_, g') => pure g'
        catch _ => pure mPruned
      let rest ← evalTacticAt (← `(tactic| bv_omega)) gAfter
      if rest.isEmpty then finishSideMVar goalsBefore mvar else return none)
    none

@[noinline] private def solveSideStageDivMod (goalsBefore : List MVarId) (mvar : Expr)
    (mPruned : MVarId) (divModThms : SimpTheorems) (divModSimprocs : Simp.Simprocs)
    (congrThms : SimpCongrTheorems) : TacticM (Option Expr) := do
  let divModCtx ← Lean.Meta.Simp.mkContext {} #[divModThms] congrThms
  withHeartbeatCap 8000
    (do
      let gAfter ←
        try
          let (res?, _) ← Lean.Meta.simpGoal mPruned divModCtx (simprocs := #[divModSimprocs])
            (simplifyTarget := true)
          match res? with
          | none => return ← finishSideMVar goalsBefore mvar
          | some (_, g') => pure g'
        catch _ => pure mPruned
      if ← tryOmegaPruned gAfter then finishSideMVar goalsBefore mvar
      else return none)
    none

@[noinline] private def solveSideStageDecide (goalsBefore : List MVarId) (mvar : Expr)
    (mPruned : MVarId) (useKernel : Bool) : TacticM (Option Expr) := do
  try
    let stx ← if useKernel then `(tactic| decide +kernel) else `(tactic| decide)
    let rest ← evalTacticAt stx mPruned
    if rest.isEmpty then return ← finishSideMVar goalsBefore mvar
  catch _ => Pure.pure ()
  return none

@[noinline] private def solveSideSmallStages (goalsBefore : List MVarId) (mvar : Expr)
    (mPruned : MVarId) (goalClean : Expr) (keepProps : FVarIdSet) (saved : Tactic.SavedState)
    (lenBaseThms lenConsExtraThms alignThms bvSideThms : SimpTheorems)
    (congrThms : SimpCongrTheorems) : TacticM (Option Expr) := do
  if let some prf ← solveSideStageLen goalsBefore mvar mPruned goalClean saved
      lenBaseThms lenConsExtraThms congrThms then
    return some prf
  -- Stage 3: alignment / `BEq` fast path (ONLY when `isAligned` or `BEq.beq` appears in goal).
  let hasAlignOrBeq :=
    (goalClean.find? fun e =>
      e.isConstOf ``AsmCore.MemWidth.isAligned || e.isConstOf ``BEq.beq).isSome
  if hasAlignOrBeq then
    if let some prf ← solveSideStageAlign goalsBefore mvar mPruned alignThms congrThms then
      return some prf
    restoreState saved
  -- Stage 4: closed small ground `decide` (ONLY when goal has no FVars).
  if !goalClean.hasFVar then
    if let some prf ← solveSideStageDecide goalsBefore mvar mPruned (useKernel := false) then
      return some prf
    restoreState saved
  -- Stage 5: pruned, head-guarded, heartbeat-capped default-transparency `assumption`.
  if !keepProps.isEmpty then
    if ← tryAssumptionDefaultPruned mPruned then
      if let some prf ← finishSideMVar goalsBefore mvar then return some prf
    restoreState saved
  -- Stage 6: cached `simpAll` on the pruned context + `omega` (ONLY when pruned hyps exist).
  if !keepProps.isEmpty then
    if let some prf ← solveSideStageSimpAll goalsBefore mvar mPruned saved
        lenBaseThms lenConsExtraThms congrThms then
      return some prf
  -- Stage 7: bounded `bv_omega` fallback on pruned context ONLY for small linear BitVec
  -- pointer/length bounds (e.g. `(sPtr + BitVec.ofNat 64 bs.length == sPtr) = false`
  -- implying `0 + 1 ≤ bs.length`).
  let isNonlinearOrBig :=
    (goalClean.find? fun e =>
      e.isConstOf ``HMul.hMul || e.isConstOf ``BitVec.mul ||
      e.isConstOf ``HDiv.hDiv || e.isConstOf ``BitVec.udiv ||
      e.isConstOf ``AsmCore.evalBitfield).isSome ||
    astSizeBounded goalClean 0 65 > 64
  if !isNonlinearOrBig then
    if let some prf ← solveSideStageBvOmega goalsBefore mvar mPruned bvSideThms congrThms then
      return some prf
    restoreState saved
  return none

def solvePureSideGoal (goalTy : Expr) : TacticM (Option Expr) := do
  -- Fast O(1) concrete refutation: never run `simp_all` / `omega` / `bv_omega` on ground-false
  -- Nat equalities/inequalities such as `4 = 8` or `16 ≤ 8`.
  let goalClean := (← instantiateMVars goalTy).cleanupAnnotations
  if ← isConcreteFalseSideGoal goalClean then return none
  let savedTop ← saveState
  let goalsBefore ← getGoals
  try
    let mvar ← mkFreshExprMVar goalTy .syntheticOpaque `hpure
    let saved0 ← saveState
    -- Stage 0: `O(1)` reducible `rfl` and fast reducible `assumption` (no pruning needed).
    if ← tryReflReducible mvar.mvarId! goalClean then
      if let some prf ← finishSideMVar goalsBefore mvar then return some prf
    restoreState saved0
    if ← tryAssumptionReducible mvar.mvarId! goalClean then
      if let some prf ← finishSideMVar goalsBefore mvar then return some prf
    restoreState saved0
    -- Prune the local context ONCE to the compact cone of pure hypotheses relevant to `goalClean`.
    let keepProps ← selectRelevantPureHyps goalClean
    let mPruned ← AtomSep.BV.Addr.pruneGoalContext mvar.mvarId! keepProps
    let saved ← saveState
    let nonSmallList ← hasNonSmallListLengthArg goalTy
    -- Stage 1: direct `omega` on the pruned context.
    if ← tryOmegaPruned mPruned then
      if let some prf ← finishSideMVar goalsBefore mvar then return some prf
    restoreState saved
    let (lenBaseThms, lenConsExtraThms, alignThms, bvSideThms, divModThms, divModSimprocs) ←
      getCachedSideSimpTables
    let congrThms ← Lean.Meta.getSimpCongrTheorems
    if !nonSmallList then
      if let some prf ← solveSideSmallStages goalsBefore mvar mPruned goalClean keepProps saved
          lenBaseThms lenConsExtraThms alignThms bvSideThms congrThms then
        return some prf
    -- Stage 8: fast `udiv`/`umod`/shift/mask table-index bound path (runs EVEN when
    -- `nonSmallList = true`, e.g. `((zeroExtend 64 ((x % 10000#32) / 100#32)) <<< 1).toNat + 2 ≤ tableBytes.length`
    -- where `htable : tableBytes.length = 200` is in context — never unfolds `tableBytes`!).
    let hasDivModShift :=
      (goalClean.find? fun e =>
        e.isConstOf ``HDiv.hDiv || e.isConstOf ``BitVec.udiv ||
        e.isConstOf ``HMod.hMod || e.isConstOf ``BitVec.umod ||
        e.isConstOf ``HShiftLeft.hShiftLeft || e.isConstOf ``BitVec.shiftLeft).isSome
    if hasDivModShift then
      if let some prf ← solveSideStageDivMod goalsBefore mvar mPruned divModThms divModSimprocs congrThms then
        return some prf
      restoreState saved
    -- Stage 9: closed ground bounds/equalities (e.g. `off + 2 ≤ bigTable.length` on a 200-byte
    -- constant table) close cleanly in the kernel without hitting elaborator recursion depth.
    if !goalClean.hasFVar then
      if let some prf ← solveSideStageDecide goalsBefore mvar mPruned (useKernel := true) then
        return some prf
    restoreState savedTop
    return none
  catch _ =>
    restoreState savedTop
    return none

/-- Legacy `Env.pull_node_*` fallback for `pullEnvTacticCtxWith?`. -/
private partial def pullEnvTacticCtxWithLegacy? {α : Type} (ctx : IpmCtx) (env : Expr)
    (pred : String → Expr → TacticM (Option α)) :
    TacticM (Option (String × Expr × Expr × Expr × α)) := do
  let env ← whnfR env
  match env.getAppFnArgs with
  | (``Env.empty, #[_]) => return none
  | (``Env.leaf, #[_, nameExpr, p]) =>
    let name := match nameExpr with
      | .lit (.strVal s) => s
      | _ => "?"
    if let some payload ← pred name p then
      let empEnv := ctx.mkEnvEmpty
      let prf := ctx.mkApp ``Env.pull_leaf #[nameExpr, p]
      return some (name, p, empEnv, prf, payload)
    else
      return none
  | (``Env.node, #[_, l, r]) =>
    if let some (name, p, l', hl, payload) ← pullEnvTacticCtxWithLegacy? ctx l pred then
      if ← isEnvEmpty l' then
        let prf := ctx.mkApp ``Env.pull_node_left_empty #[l, r, p, hl]
        return some (name, p, r, prf, payload)
      else
        let env' := ctx.mkEnvNode l' r
        let prf := ctx.mkApp ``Env.pull_node_left #[l, l', r, p, hl]
        return some (name, p, env', prf, payload)
    else if let some (name, p, r', hr, payload) ← pullEnvTacticCtxWithLegacy? ctx r pred then
      if ← isEnvEmpty r' then
        let prf := ctx.mkApp ``Env.pull_node_right_empty #[l, r, p, hr]
        return some (name, p, l, prf, payload)
      else
        let env' := ctx.mkEnvNode l r'
        let prf := ctx.mkApp ``Env.pull_node_right #[l, r, r', p, hr]
        return some (name, p, env', prf, payload)
    else
      return none
  | _ => return none

/-- Path-tracking `TacticM` pull returning `(name, p, rem, pathBits, remConc, pathOk, payload)`. -/
private partial def pullEnvPathTacticAux? {α : Type} (ctx : IpmCtx) (env : Expr)
    (pred : String → Expr → TacticM (Option α)) :
    TacticM (Option (String × Expr × Expr × List Bool × Bool × Bool × α)) := do
  let env ← whnfR env
  match env.getAppFnArgs with
  | (``Env.empty, #[_]) => return none
  | (``Env.leaf, #[_, nameExpr, p]) =>
    let name := match nameExpr with
      | .lit (.strVal s) => s
      | _ => "?"
    if let some payload ← pred name p then
      return some (name, p, ctx.mkEnvEmpty, [], true, true, payload)
    else
      return none
  | (``Env.node, #[_, l, r]) =>
    if let some (name, p, l', path, lConc, lOk, payload) ← pullEnvPathTacticAux? ctx l pred then
      if l'.isAppOfArity ``Env.empty 1 then
        return some (name, p, r, false :: path, isConcreteEnvHead r, lOk && lConc, payload)
      else
        return some (name, p, ctx.mkEnvNode l' r, false :: path, true, lOk && lConc, payload)
    else if let some (name, p, r', path, rConc, rOk, payload) ← pullEnvPathTacticAux? ctx r pred then
      if r'.isAppOfArity ``Env.empty 1 then
        return some (name, p, l, true :: path, isConcreteEnvHead l, rOk && rConc, payload)
      else
        return some (name, p, ctx.mkEnvNode l r', true :: path, true, rOk && rConc, payload)
    else
      return none
  | _ => return none

/-- `TacticM` variant of `pullEnvCtxBy?` returning an auxiliary proof payload alongside the pulled
    leaf so side-goal proofs computed during leaf scanning are never discarded and re-proved.
    Emits a single reflected `Env.pull_path` proof term (zero `pull_node_*` chains). -/
private def pullEnvTacticCtxWith? {α : Type} (ctx : IpmCtx) (env : Expr)
    (pred : String → Expr → TacticM (Option α)) :
    TacticM (Option (String × Expr × Expr × Expr × α)) := do
  match ← pullEnvPathTacticAux? ctx env pred with
  | none => return none
  | some (name, p, rem, path, _, pathOk, payload) =>
    if pathOk then
      let prf := ctx.mkApp ``Env.pull_path #[env, mkEnvPathExpr path]
      return some (name, p, rem, prf, payload)
    else
      pullEnvTacticCtxWithLegacy? ctx env pred

/-- `TacticM` variant of `pullEnvCtxBy?` allowing pure side-goal tactical predicates. -/
private def pullEnvTacticCtxBy? (ctx : IpmCtx) (env : Expr)
    (pred : String → Expr → TacticM Bool) :
    TacticM (Option (String × Expr × Expr × Expr)) := do
  let res ← pullEnvTacticCtxWith? ctx env (fun nm p => do
    if ← pred nm p then return some () else return none)
  return res.map fun (nm, p, rem, hpull, _) => (nm, p, rem, hpull)

/-- Try carving `ptsToUninit base total` covering `addr = base + off` using syntactic
    `base + BitVec.ofNat 64 off` / `0` matching. -/
private def tryCarveUninit? (g : MVarId) (addr : Expr) (needBytes : Nat) :
    TacticM (Option MVarId) := g.withContext do
  let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType) | return none
  let lenExpr := mkOfNat needBytes
  let (base, offNat) : Expr × Nat :=
    match addr.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, b, offExpr]) =>
      match offExpr.getAppFnArgs with
      | (``BitVec.ofNat, #[_, nExpr]) =>
        match nExpr.nat? with
        | some o => (b, o)
        | none => (addr, 0)
      | (``BitVec.ofInt, #[_, iExpr]) =>
        match iExpr.getAppFnArgs with
        | (``Int.ofNat, #[nExpr]) =>
          match nExpr.nat? with
          | some o => (b, o)
          | none => (addr, 0)
        | _ => (addr, 0)
      | _ => (addr, 0)
    | _ => (addr, 0)
  let offExpr := mkOfNat offNat
  let some (hName, p, rem, hpull) ← pullEnvTacticCtxBy? ctx Δs (fun _ p => do
      let some (a, totalExpr) := ctx.isPtsToUninit? p | return false
      if !(← addrMatches a base) then return false
      if offNat == 0 && (← isDefEq lenExpr totalExpr) then return false
      let boundTy ← mkAppM ``LE.le #[mkOfNat (offNat + needBytes), totalExpr]
      return (← solvePureSideGoal boundTy).isSome) | return none
  let some (a, totalExpr) := ctx.isPtsToUninit? p | return none
  let boundTy ← mkAppM ``LE.le #[mkOfNat (offNat + needBytes), totalExpr]
  let some hbound ← solvePureSideGoal boundTy | return none
  let splitPrf :=
    if offNat == 0 then
      ctx.mkApp ``VDec.V2.ptsToUninit_split2_zeroG #[a, lenExpr, totalExpr, hbound]
    else
      ctx.mkApp ``VDec.V2.ptsToUninit_split3G #[a, offExpr, lenExpr, totalExpr, hbound]
  let splitTy ← inferType splitPrf
  let pDst := splitTy.appArg!
  let tmp ← freshName Δp rem "__carve"
  let prf := ctx.mkApp ``EnvsEntails.elim_spatial_entails
    #[mkStrLit tmp, Δp, Δs, rem, p, pDst, Q, hpull, splitPrf]
  let [g1] ← g.apply prf | return none
  let sufName ← freshName Δp rem s!"{hName}_suf"
  let gs2 ←
    if offNat == 0 then
      AtomSep.IPM.CoreOps.destructSpatialHyp g1 tmp (.conj [.ident (Name.mkSimple hName), .ident (Name.mkSimple sufName)])
    else
      let preName ← freshName Δp rem s!"{hName}_pre"
      AtomSep.IPM.CoreOps.destructSpatialHyp g1 tmp (.conj [.ident (Name.mkSimple hName),
        .conj [.ident (Name.mkSimple preName), .ident (Name.mkSimple sufName)]])
  let [g2] := gs2 | return none
  let g2 ← normIpmGoal g2
  return some (← dsimpIrGoalQOnly g2)

/-- Pull one `ptsTo addr dq bs` with `bs.length = expectedLen` from `Δs` or `Δp` (exact defeq address),
    returning `(isPers, hName, p, path, dq, bs, hlen)`. -/
private def findPtsToHypPath? (ctx : IpmCtx) (Δp Δs addr expectedLen : Expr) :
    TacticM (Option (Bool × String × Expr × List Bool × Expr × Expr × Expr)) := do
  let checkLeaf (_ : String) (p : Expr) : TacticM (Option (Expr × Expr × Expr)) := do
    let some (dq, bs) ← isPtsToMatching? ctx addr p | return none
    let some hlen ← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs]) expectedLen)
      | return none
    return some (dq, bs, hlen)
  if let some (hName, p, _, path, _, _, (dq, bs, hlen)) ← pullEnvPathTacticAux? ctx Δs checkLeaf then
    return some (false, hName, p, path, dq, bs, hlen)
  if let some (hName, p, _, path, _, _, (dq, bs, hlen)) ← pullEnvPathTacticAux? ctx Δp checkLeaf then
    return some (true, hName, p, path, dq, bs, hlen)
  return none

/-- Extract `(rNew, nextQ)` from a single-resource step lemma type `Entails (P ∗ (rNew -∗ nextQ)) G`. -/
private def extractSingleStepCont (ctx : IpmCtx) (pFallback hstepTy : Expr) : Expr × Expr :=
  match ctx.isEntails? hstepTy with
  | some (lhs, _) =>
    match ctx.isSepConj? lhs with
    | some (_, imp) =>
      match ctx.isSepImp? imp with
      | some (r, nextQ) => (r, nextQ)
      | none => (pFallback, ctx.mkEmp)
    | none => (pFallback, ctx.mkEmp)
  | none => (pFallback, ctx.mkEmp)

/-- Extract `nextQ` from a pair-resource step lemma type `Entails (P1 ∗ P2 ∗ (R1 ∗ R2 -∗ nextQ)) G`. -/
private def extractPairStepNextQ (ctx : IpmCtx) (hstepTy : Expr) : Expr :=
  match ctx.isEntails? hstepTy with
  | some (lhs, _) =>
    match ctx.isSepConj? lhs with
    | some (_, rest) =>
      match ctx.isSepConj? rest with
      | some (_, imp) =>
        match ctx.isSepImp? imp with
        | some (_, nextQ) => nextQ
        | none => ctx.mkEmp
      | none => ctx.mkEmp
    | none => ctx.mkEmp
  | none => ctx.mkEmp

/-- Execute one single-resource read step (`load`, `loadD`, `loadQ`) via zero-rebuild
    `ipm_step_spatial_readG` / `ipm_step_pers_pathG` (leaves `Δs` unchanged, zero `Env.mkNode`). -/
private def applySingleLoadStepPath (g : MVarId) (isPers : Bool)
    (p : Expr) (path : List Bool) (hstep : Expr) (_fullSimp : Bool := true) :
    TacticM (Option (List MVarId)) := g.withContext do
  let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType) | return none
  let (_, newK) := extractSingleStepCont ctx p (← inferType hstep)
  let pathExpr := mkEnvPathExpr path
  let prf :=
    if isPers then
      ctx.mkApp ``VDec.V2.ipm_step_pers_pathG #[Δp, Δs, pathExpr, newK, Q, hstep]
    else
      ctx.mkApp ``VDec.V2.ipm_step_spatial_readG #[Δp, Δs, pathExpr, newK, Q, hstep]
  let [g'] ← g.apply prf | return none
  let g' ← dsimpIrGoalQOnly g'
  return some [g']

/-- Execute one single-resource store step (`store`, `storeD`, `storeQ`) updating `ptsTo` in place
    at `path` via `ipm_step_spatial_replaceG` (preserves tree balance, zero `Env.mkNode`). -/
private def applySingleStoreStepPath (g : MVarId) (hName : String)
    (p : Expr) (path : List Bool) (hstep : Expr) (fullSimp : Bool := true) :
    TacticM (Option (List MVarId)) := g.withContext do
  let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType) | return none
  let v2Ops ← findV2ArchOps? (← archExprFromGoalQ? Q) (some ctx.propTy)
  let (rNewRaw, newK) := extractSingleStepCont ctx p (← inferType hstep)
  let rNew ← dsimpIrExpr ctx v2Ops rNewRaw
  let nameExpr := mkStrLit hName
  let pathExpr := mkEnvPathExpr path
  let prf := ctx.mkApp ``VDec.V2.ipm_step_spatial_replaceG
    #[nameExpr, Δp, Δs, pathExpr, rNew, newK, Q, hstep]
  let [g'] ← g.apply prf | return none
  let ΔsNext := replaceEnvAtPathMeta ctx nameExpr rNew Δs path
  let g' ← g'.change (ctx.mkEnvsEntails Δp ΔsNext newK)
  let g' ← if fullSimp then dsimpIrGoal g' else dsimpIrGoalQOnly g'
  return some [g']

/-- Parsed context shared across all per-op handlers of `stepMemOpCore?`. -/
private structure MemStepCtx where
  g : MVarId
  fullSimp : Bool
  allowCarve : Bool
  ctx : IpmCtx
  Δp : Expr
  Δs : Expr
  Q : Expr
  arch : Expr
  envCtx : Expr
  cfg : Expr
  allocaBase : Expr
  rest : Expr
  env : Expr
  K : Expr
  v2Ops : V2ArchOps
  sctx : Simp.Context

private inductive MemStepRes where
  | done (gs : List MVarId)
  | retry (gCarved : MVarId)
  | none

private def MemStepRes.ofOption : Option (List MVarId) → MemStepRes
  | Option.some gs => .done gs
  | Option.none => .none

private def evalMemAddr (mc : MemStepCtx) (addrIdx : Expr) : MetaM (Expr × Expr) := do
  let rawAddr := mkApp (mkConst ``VDec.IR.Val.as64) (mkApp2 (mkConst ``VDec.IR.envGet) mc.env addrIdx)
  let addr ← dsimpIrExprWith mc.ctx mc.v2Ops mc.sctx rawAddr
  return (rawAddr, addr)

private def evalMemAddrOff (mc : MemStepCtx) (addr1 : Expr) (offset : Nat) : MetaM Expr := do
  dsimpIrExprWith mc.ctx mc.v2Ops mc.sctx
    (← mkAppM ``HAdd.hAdd #[addr1, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit offset)])

private def findFullPtsToPathInEnv? (ctx : IpmCtx) (env addr expectedLen : Expr) :
    TacticM (Option (String × Expr × List Bool × Expr × Expr)) := do
  let res ← pullEnvPathTacticAux? ctx env (fun _ p => do
    let some (dq, bs) ← isPtsToMatching? ctx addr p | return none
    if !(← isDefEq dq (mkConst ``Dfrac.full)) then return none
    let some hlen ← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs]) expectedLen)
      | return none
    return some (bs, hlen))
  return res.map fun (hName, p, _, path, _, _, (bs, hlen)) => (hName, p, path, bs, hlen)

private def findFullPtsToInEnv? (ctx : IpmCtx) (env addr expectedLen : Expr) :
    TacticM (Option (String × Expr × Expr × Expr × Expr × Expr)) := do
  let res ← pullEnvTacticCtxWith? ctx env (fun _ p => do
    let some (dq, bs) ← isPtsToMatching? ctx addr p | return none
    if !(← isDefEq dq (mkConst ``Dfrac.full)) then return none
    let some hlen ← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs]) expectedLen)
      | return none
    return some (bs, hlen))
  return res.map fun (hName, p, rem, hpull, (bs, hlen)) => (hName, p, rem, hpull, bs, hlen)

private def findPtsToPathInEnv? (ctx : IpmCtx) (env addr expectedLen : Expr) :
    TacticM (Option (String × Expr × Expr × List Bool × Bool × Expr × Expr × Expr)) := do
  let res ← pullEnvPathTacticAux? ctx env (fun _ p => do
    let some (dq, bs) ← isPtsToMatching? ctx addr p | return none
    let some hlen ← solvePureSideGoal (← mkEq (← mkAppM ``List.length #[bs]) expectedLen)
      | return none
    return some (dq, bs, hlen))
  return res.map fun (hName, p, rem, path, _, pathOk, (dq, bs, hlen)) =>
    (hName, p, rem, path, pathOk, dq, bs, hlen)

private def findUninitDefEqPathInEnv? (ctx : IpmCtx) (env addr expectedLen : Expr) :
    TacticM (Option (String × Expr × List Bool)) := do
  let res ← pullEnvPathTacticAux? ctx env (fun _ p => do
    let some len ← isPtsToUninitMatching? ctx addr p | return none
    if ← isDefEq len expectedLen then return some () else return none)
  return res.map fun (hName, p, _, path, _, _, _) => (hName, p, path)

private def findUninitDefEqInEnv? (ctx : IpmCtx) (env addr expectedLen : Expr) :
    TacticM (Option (String × Expr × Expr × Expr)) :=
  pullEnvCtxBy? ctx env (fun _ p => do
    let some len ← isPtsToUninitMatching? ctx addr p | return false
    isDefEq len expectedLen)

private def findUninitPurePathInEnv? (ctx : IpmCtx) (env addr expectedLen : Expr) :
    TacticM (Option (String × Expr × List Bool)) := do
  let res ← pullEnvPathTacticAux? ctx env (fun _ p => do
    let some len ← isPtsToUninitMatching? ctx addr p | return none
    if (← solvePureSideGoal (← mkEq len expectedLen)).isSome then return some () else return none)
  return res.map fun (hName, p, _, path, _, _, _) => (hName, p, path)

private def solveAlignSideGoal? (w rawAddr : Expr) : TacticM (Option Expr) := do
  let alignTy ← mkEq (mkApp2 (mkConst ``AsmCore.MemWidth.isAligned) w rawAddr) (mkConst ``Bool.true)
  solvePureSideGoal alignTy

@[noinline] private def applyPairStep (mc : MemStepCtx) (isPers : Bool) (n1 n2 : String)
    (rem1 rem2 p1 p2 r1 r2 hpull1 hpull2 hstep : Expr) : TacticM MemStepRes := do
  let newK := extractPairStepNextQ mc.ctx (← inferType hstep)
  let prf :=
    if isPers then
      mc.ctx.mkApp ``VDec.V2.ipm_step_pers_pairG
        #[mc.Δp, rem1, rem2, mc.Δs, p1, p2, newK, mc.Q, hpull1, hpull2, hstep]
    else
      mc.ctx.mkApp ``VDec.V2.ipm_step_spatial_pairG
        #[mkStrLit n1, mkStrLit n2, mc.Δp, mc.Δs, rem1, rem2, p1, p2, r1, r2, newK, mc.Q,
          hpull1, hpull2, hstep]
  let [g'] ← mc.g.apply prf | return .none
  let g' ← normIpmGoal g'
  return .done [← if mc.fullSimp then dsimpIrGoal g' else dsimpIrGoalQOnly g']

@[noinline] private def stepMemLoad (mc : MemStepCtx) (addrIdx expectedLen : Expr)
    (stepLem : Name) (opArgs : Array Expr) : TacticM MemStepRes := do
  let (_, addr) ← evalMemAddr mc addrIdx
  let some (isPers, _, p, path, dq, bs, hlen) ←
    findPtsToHypPath? mc.ctx mc.Δp mc.Δs addr expectedLen | return .none
  let hstep := mkAppN (mkConst stepLem)
    (#[mc.ctx.propTy, mc.arch, mc.envCtx, mc.cfg, mc.allocaBase] ++ opArgs ++
      #[mc.rest, mc.env, mc.K, dq, bs, hlen])
  return MemStepRes.ofOption (← applySingleLoadStepPath mc.g isPers p path hstep mc.fullSimp)

@[noinline] private def stepMemLoadPair (mc : MemStepCtx) (addrIdx : Expr)
    (elemBytes : Nat) (stepLem : Name) : TacticM MemStepRes := do
  let (_, addr1) ← evalMemAddr mc addrIdx
  let addr2 ← evalMemAddrOff mc addr1 elemBytes
  let lenE := mkOfNat elemBytes
  if let some (n1, p1, rem1, path1, ok1, dq1, bs1, h1) ← findPtsToPathInEnv? mc.ctx mc.Δs addr1 lenE then
    if let some (n2, p2, rem2, path2, _, dq2, bs2, h2) ← findPtsToPathInEnv? mc.ctx rem1 addr2 lenE then
      if !(← isDefEq dq1 dq2) then return .none
      let hstep := mkAppN (mkConst stepLem)
        #[mc.ctx.propTy, mc.arch, mc.envCtx, mc.cfg, mc.allocaBase, addrIdx, mc.rest, mc.env, mc.K,
          dq1, bs1, bs2, h1, h2]
      if ok1 then
        let newK := extractPairStepNextQ mc.ctx (← inferType hstep)
        let prf := mc.ctx.mkApp ``VDec.V2.ipm_step_spatial_read_pairG
          #[mc.Δp, mc.Δs, mkEnvPathExpr path1, mkEnvPathExpr path2, newK, mc.Q, hstep]
        let [g'] ← mc.g.apply prf | return .none
        return .done [← dsimpIrGoalQOnly g']
      let some (_, _, _, hpull1, _) ← pullEnvTacticCtxWith? mc.ctx mc.Δs (fun _ p => do
          return if p == p1 then some () else none) | return .none
      let some (_, _, _, hpull2, _) ← pullEnvTacticCtxWith? mc.ctx rem1 (fun _ p => do
          return if p == p2 then some () else none) | return .none
      return ← applyPairStep mc false n1 n2 rem1 rem2 p1 p2 p1 p2 hpull1 hpull2 hstep
  if let some (_, _, _, path1, _, dq1, bs1, h1) ← findPtsToPathInEnv? mc.ctx mc.Δp addr1 lenE then
    if let some (_, _, _, path2, _, dq2, bs2, h2) ← findPtsToPathInEnv? mc.ctx mc.Δp addr2 lenE then
      if !(← isDefEq dq1 dq2) then return .none
      let hstep := mkAppN (mkConst stepLem)
        #[mc.ctx.propTy, mc.arch, mc.envCtx, mc.cfg, mc.allocaBase, addrIdx, mc.rest, mc.env, mc.K,
          dq1, bs1, bs2, h1, h2]
      let newK := extractPairStepNextQ mc.ctx (← inferType hstep)
      let prf := mc.ctx.mkApp ``VDec.V2.ipm_step_pers_read_pairG
        #[mc.Δp, mc.Δs, mkEnvPathExpr path1, mkEnvPathExpr path2, newK, mc.Q, hstep]
      let [g'] ← mc.g.apply prf | return .none
      return .done [← dsimpIrGoalQOnly g']
  return .none

@[noinline] private def stepMemStore (mc : MemStepCtx) (w addrIdx valIdx : Expr) :
    TacticM MemStepRes := do
  let (_, addr) ← evalMemAddr mc addrIdx
  let expectedLen ← dsimpIrExprWith mc.ctx mc.v2Ops mc.sctx (mkApp (mkConst ``AsmCore.MemWidth.bytes) w)
  if let some (hName, p, path) ← findUninitPurePathInEnv? mc.ctx mc.Δs addr expectedLen then
    let p' := mc.ctx.mkPtsToUninit addr expectedLen
    let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_store_uninit)
      #[mc.ctx.propTy, mc.arch, mc.envCtx, mc.cfg, mc.allocaBase, w, addrIdx, valIdx,
        mc.rest, mc.env, mc.K]
    if ← isDefEq p p' then
      return MemStepRes.ofOption (← applySingleStoreStepPath mc.g hName p path hstep mc.fullSimp)
  if let some (hName, p, path, bs, hlen) ← findFullPtsToPathInEnv? mc.ctx mc.Δs addr expectedLen then
    let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_store_full)
      #[mc.ctx.propTy, mc.arch, mc.envCtx, mc.cfg, mc.allocaBase, w, addrIdx, valIdx,
        mc.rest, mc.env, mc.K, bs, hlen]
    return MemStepRes.ofOption (← applySingleStoreStepPath mc.g hName p path hstep mc.fullSimp)
  if mc.allowCarve then
    if let some wBytes := expectedLen.nat? then
      if let some gCarved ← tryCarveUninit? mc.g addr wBytes then
        return .retry gCarved
  return .none

@[noinline] private def stepMemStoreFixed (mc : MemStepCtx) (addrIdx valIdx : Expr)
    (elemBytes : Nat) (uninitLem fullLem : Name) : TacticM MemStepRes := do
  let (_, addr) ← evalMemAddr mc addrIdx
  let lenE := mkOfNat elemBytes
  if let some (hName, p, path) ← findUninitDefEqPathInEnv? mc.ctx mc.Δs addr lenE then
    let hstep := mkAppN (mkConst uninitLem)
      #[mc.ctx.propTy, mc.arch, mc.envCtx, mc.cfg, mc.allocaBase, addrIdx, valIdx,
        mc.rest, mc.env, mc.K]
    return MemStepRes.ofOption (← applySingleStoreStepPath mc.g hName p path hstep mc.fullSimp)
  if let some (hName, p, path, bs, hlen) ← findFullPtsToPathInEnv? mc.ctx mc.Δs addr lenE then
    let hstep := mkAppN (mkConst fullLem)
      #[mc.ctx.propTy, mc.arch, mc.envCtx, mc.cfg, mc.allocaBase, addrIdx, valIdx,
        mc.rest, mc.env, mc.K, bs, hlen]
    return MemStepRes.ofOption (← applySingleStoreStepPath mc.g hName p path hstep mc.fullSimp)
  if mc.allowCarve then
    if let some gCarved ← tryCarveUninit? mc.g addr elemBytes then
      return .retry gCarved
  return .none

@[noinline] private def stepMemStorePair (mc : MemStepCtx) (addrIdx val1Idx val2Idx : Expr)
    (elemBytes : Nat) (leBytesFn asValFn splitUninitLem fullLem uninitLem : Name) :
    TacticM MemStepRes := do
  let (_, addr1) ← evalMemAddr mc addrIdx
  let addr2 ← evalMemAddrOff mc addr1 elemBytes
  let lenE := mkOfNat elemBytes
  let len2E := mkOfNat (elemBytes * 2)
  let mkR12 := do
    let r1 := mc.ctx.mkPtsTo addr1 (mkConst ``Dfrac.full)
      (mkApp (mkConst leBytesFn) (mkApp (mkConst asValFn)
        (mkApp2 (mkConst ``VDec.IR.envGet) mc.env val1Idx)))
    let r2 := mc.ctx.mkPtsTo addr2 (mkConst ``Dfrac.full)
      (mkApp (mkConst leBytesFn) (mkApp (mkConst asValFn)
        (mkApp2 (mkConst ``VDec.IR.envGet) mc.env val2Idx)))
    return (← dsimpIrExprWith mc.ctx mc.v2Ops mc.sctx r1, ← dsimpIrExprWith mc.ctx mc.v2Ops mc.sctx r2)
  if let some (n1, p1, rem1, hpull1) ← findUninitDefEqInEnv? mc.ctx mc.Δs addr1 lenE then
    if let some (n2, p2, rem2, hpull2) ← findUninitDefEqInEnv? mc.ctx rem1 addr2 lenE then
      let hstep := mkAppN (mkConst splitUninitLem)
        #[mc.ctx.propTy, mc.arch, mc.envCtx, mc.cfg, mc.allocaBase, addrIdx, val1Idx, val2Idx,
          mc.rest, mc.env, mc.K]
      let (r1, r2) ← mkR12
      return ← applyPairStep mc false n1 n2 rem1 rem2 p1 p2 r1 r2 hpull1 hpull2 hstep
  if let some (n1, p1, rem1, hpull1, bs1, h1) ← findFullPtsToInEnv? mc.ctx mc.Δs addr1 lenE then
    if let some (n2, p2, rem2, hpull2, bs2, h2) ← findFullPtsToInEnv? mc.ctx rem1 addr2 lenE then
      let hstep := mkAppN (mkConst fullLem)
        #[mc.ctx.propTy, mc.arch, mc.envCtx, mc.cfg, mc.allocaBase, addrIdx, val1Idx, val2Idx,
          mc.rest, mc.env, mc.K, bs1, bs2, h1, h2]
      let (r1, r2) ← mkR12
      return ← applyPairStep mc false n1 n2 rem1 rem2 p1 p2 r1 r2 hpull1 hpull2 hstep
  if let some (hName, _, _, _) ← findUninitDefEqInEnv? mc.ctx mc.Δs addr1 len2E then
    let hstep := mkAppN (mkConst uninitLem)
      #[mc.ctx.propTy, mc.arch, mc.envCtx, mc.cfg, mc.allocaBase, addrIdx, val1Idx, val2Idx,
        mc.rest, mc.env, mc.K]
    let some (stepLhs, _) := mc.ctx.isEntails? (← inferType hstep) | return .none
    let prf := mc.ctx.mkApp ``EnvsEntails.conseq_goal #[mc.Δp, mc.Δs, mc.Q, stepLhs, hstep]
    let [g1] ← mc.g.apply prf | return .none
    let [g2] ← evalTacticAt (← `(tactic| ipm frame [$(mkIdent (Name.mkSimple hName))])) g1
      | return .none
    let introStx ←
      if elemBytes == 8 then `(tactic| ipm intro [h_sp0, h_sp1])
      else `(tactic| ipm intro [h_spq0, h_spq1])
    let [g3] ← evalTacticAt introStx g2
      | return .none
    return .done [← dsimpIrGoal (← normIpmGoal g3)]
  if mc.allowCarve then
    if let some gCarved ← tryCarveUninit? mc.g addr1 (elemBytes * 2) then
      return .retry gCarved
  return .none

@[noinline] private def stepMemLoadVecN (mc : MemStepCtx) (q n addrIdx : Expr) :
    TacticM MemStepRes := do
  let (_, addr) ← evalMemAddr mc addrIdx
  let elemSize ← mkAppM ``ite #[← mkEq q (mkConst ``Bool.true), mkOfNat 16, mkOfNat 8]
  let totalRaw ← mkAppM ``HMul.hMul #[n, elemSize]
  let expectedLen ← whnf totalRaw
  let some (isPers, _, p, path, dq, bs, hlen) ←
    findPtsToHypPath? mc.ctx mc.Δp mc.Δs addr expectedLen | return .none
  let hlenTy ← mkEq (← mkAppM ``List.length #[bs]) totalRaw
  let some hlenExact ← solvePureSideGoal hlenTy | return .none
  let _ := hlen
  let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_loadVecN)
    #[mc.ctx.propTy, mc.arch, mc.envCtx, mc.cfg, mc.allocaBase, q, n, addrIdx,
      mc.rest, mc.env, mc.K, dq, bs, hlenExact]
  let some gs1 ← applySingleLoadStepPath mc.g isPers p path hstep mc.fullSimp | return .none
  let gs' ← gs1.mapM fun g1 => do
    let gs ← evalTacticAt (← `(tactic|
      try simp only [VDec.IR.decodeVecN, VDec.IR.decodeVecNAux, List.reverse, List.reverseAux,
        List.cons_append, List.nil_append, ite_true, ite_false, Bool.true_eq_false,
        Nat.zero_add, Nat.add_zero])) g1
    return gs.headD g1
  return .done gs'

private def simpStoreVecNGoals (gs1 : List MVarId) : TacticM (List MVarId) :=
  gs1.mapM fun g1 => do
    let gs ← evalTacticAt (← `(tactic|
      try simp only [VDec.IR.encodeVecN, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.append_nil, ite_true, ite_false, Bool.true_eq_false])) g1
    return gs.headD g1

@[noinline] private def stepMemStoreVecN (mc : MemStepCtx) (q addrIdx valIdxs : Expr) :
    TacticM MemStepRes := do
  let (_, addr) ← evalMemAddr mc addrIdx
  let nExpr ← mkAppM ``List.length #[valIdxs]
  let elemSize ← mkAppM ``ite #[← mkEq q (mkConst ``Bool.true), mkOfNat 16, mkOfNat 8]
  let totalRaw ← mkAppM ``HMul.hMul #[nExpr, elemSize]
  let expectedLen ← whnf totalRaw
  if let some (hName, p, path) ← findUninitDefEqPathInEnv? mc.ctx mc.Δs addr expectedLen then
    let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_storeVecN_uninit)
      #[mc.ctx.propTy, mc.arch, mc.envCtx, mc.cfg, mc.allocaBase, q, addrIdx, valIdxs,
        mc.rest, mc.env, mc.K]
    let some gs1 ← applySingleStoreStepPath mc.g hName p path hstep mc.fullSimp | return .none
    return .done (← simpStoreVecNGoals gs1)
  if let some (hName, p, path, bs, hlen) ← findFullPtsToPathInEnv? mc.ctx mc.Δs addr totalRaw then
    let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_storeVecN_full)
      #[mc.ctx.propTy, mc.arch, mc.envCtx, mc.cfg, mc.allocaBase, q, addrIdx, valIdxs,
        mc.rest, mc.env, mc.K, bs, hlen]
    let some gs1 ← applySingleStoreStepPath mc.g hName p path hstep mc.fullSimp | return .none
    return .done (← simpStoreVecNGoals gs1)
  if mc.allowCarve then
    if let some totalNat ← evalNatExpr? expectedLen then
      if let some gCarved ← tryCarveUninit? mc.g addr totalNat then
        return .retry gCarved
  return .none

@[noinline] private def stepMemLoadAtomic (mc : MemStepCtx) (w out64 addrIdx : Expr) :
    TacticM MemStepRes := do
  let (rawAddr, addr) ← evalMemAddr mc addrIdx
  let expectedLen ← dsimpIrExprWith mc.ctx mc.v2Ops mc.sctx (mkApp (mkConst ``AsmCore.MemWidth.bytes) w)
  let some halign ← solveAlignSideGoal? w rawAddr | return .none
  let some (isPers, _, p, path, dq, bs, hlen) ←
    findPtsToHypPath? mc.ctx mc.Δp mc.Δs addr expectedLen | return .none
  let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_loadAtomic)
    #[mc.ctx.propTy, mc.arch, mc.envCtx, mc.cfg, mc.allocaBase, w, out64, addrIdx,
      mc.rest, mc.env, mc.K, dq, bs, halign, hlen]
  return MemStepRes.ofOption (← applySingleLoadStepPath mc.g isPers p path hstep mc.fullSimp)

@[noinline] private def stepMemStoreAtomic (mc : MemStepCtx) (w addrIdx valIdx : Expr) :
    TacticM MemStepRes := do
  let (rawAddr, addr) ← evalMemAddr mc addrIdx
  let expectedLen ← dsimpIrExprWith mc.ctx mc.v2Ops mc.sctx (mkApp (mkConst ``AsmCore.MemWidth.bytes) w)
  let some halign ← solveAlignSideGoal? w rawAddr | return .none
  if let some (hName, p, path) ← findUninitPurePathInEnv? mc.ctx mc.Δs addr expectedLen then
    let p' := mc.ctx.mkPtsToUninit addr expectedLen
    if ← isDefEq p p' then
      let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_storeAtomic_uninit)
        #[mc.ctx.propTy, mc.arch, mc.envCtx, mc.cfg, mc.allocaBase, w, addrIdx, valIdx,
          mc.rest, mc.env, mc.K, halign]
      return MemStepRes.ofOption (← applySingleStoreStepPath mc.g hName p path hstep mc.fullSimp)
  if let some (hName, p, path, bs, hlen) ← findFullPtsToPathInEnv? mc.ctx mc.Δs addr expectedLen then
    let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_storeAtomic_full)
      #[mc.ctx.propTy, mc.arch, mc.envCtx, mc.cfg, mc.allocaBase, w, addrIdx, valIdx,
        mc.rest, mc.env, mc.K, bs, halign, hlen]
    return MemStepRes.ofOption (← applySingleStoreStepPath mc.g hName p path hstep mc.fullSimp)
  if mc.allowCarve then
    if let some wBytes := expectedLen.nat? then
      if let some gCarved ← tryCarveUninit? mc.g addr wBytes then
        return .retry gCarved
  return .none

@[noinline] private def stepMemAlignedFullOp (mc : MemStepCtx) (w addrIdx : Expr)
    (stepLem : Name) (opArgs : Array Expr) : TacticM MemStepRes := do
  let (rawAddr, addr) ← evalMemAddr mc addrIdx
  let expectedLen ← dsimpIrExprWith mc.ctx mc.v2Ops mc.sctx (mkApp (mkConst ``AsmCore.MemWidth.bytes) w)
  let some halign ← solveAlignSideGoal? w rawAddr | return .none
  if let some (hName, p, path, bs, hlen) ← findFullPtsToPathInEnv? mc.ctx mc.Δs addr expectedLen then
    let hstep := mkAppN (mkConst stepLem)
      (#[mc.ctx.propTy, mc.arch, mc.envCtx, mc.cfg, mc.allocaBase] ++ opArgs ++
        #[mc.rest, mc.env, mc.K, bs, halign, hlen])
    return MemStepRes.ofOption (← applySingleStoreStepPath mc.g hName p path hstep mc.fullSimp)
  return .none

@[noinline] private def stepMemStxr (mc : MemStepCtx) (w addrIdx valIdx : Expr) :
    TacticM MemStepRes := do
  let (rawAddr, addr) ← evalMemAddr mc addrIdx
  let expectedLen ← dsimpIrExprWith mc.ctx mc.v2Ops mc.sctx (mkApp (mkConst ``AsmCore.MemWidth.bytes) w)
  let some halign ← solveAlignSideGoal? w rawAddr | return .none
  if let some (n1, p1, rem1, hpull1, bs, hlen) ← findFullPtsToInEnv? mc.ctx mc.Δs addr expectedLen then
    if let some (n2, p2, rem2, hpull2) ← pullEnvCtxBy? mc.ctx rem1 (fun _ p => do
        return (← isExclFuel? mc.v2Ops p).isSome) then
      let some fuel ← isExclFuel? mc.v2Ops p2 | return .none
      let hstep := mkAppN (mkConst ``VDec.V2.wpOpsG_stxr)
        #[mc.ctx.propTy, mc.arch, mc.envCtx, mc.cfg, mc.allocaBase, w, addrIdx, valIdx,
          mc.rest, mc.env, mc.K, fuel, bs, halign, hlen]
      let hstepTy ← inferType hstep
      let some (lhs, _) := mc.ctx.isEntails? hstepTy | return .none
      let some (_, rhs1) := mc.ctx.isSepConj? lhs | return .none
      let some (_, branches) := mc.ctx.isSepConj? rhs1 | return .none
      let some (brSucc, brFail) := mc.ctx.isSepAnd? branches | return .none
      let some (succPre, qSucc) := mc.ctx.isSepImp? brSucc | return .none
      let some (r1, _) := mc.ctx.isSepConj? succPre | return .none
      let some (pureGuard, failBody) := mc.ctx.isSepImp? brFail | return .none
      let some phi := mc.ctx.isPure? pureGuard | return .none
      let some (failPre, qFail) := mc.ctx.isSepImp? failBody | return .none
      let some (_, r2) := mc.ctx.isSepConj? failPre | return .none
      let r1 ← dsimpIrExprWith mc.ctx mc.v2Ops mc.sctx r1
      let prf := mc.ctx.mkApp ``VDec.V2.ipm_step_stxrG
        #[mkStrLit n1, mkStrLit n2, mc.Δp, mc.Δs, rem1, rem2, p1, p2, r1, r2, qSucc, qFail,
          mc.Q, phi, hpull1, hpull2, hstep]
      let [gSucc, gFail] ← mc.g.apply prf | return .none
      let gSucc' ← dsimpIrGoal (← normIpmGoal gSucc)
      return .done [gSucc', gFail]
  return .none

@[noinline] private def stepMemOpDispatchStd (mc : MemStepCtx) (op : Expr) :
    TacticM MemStepRes := do
  match op.getAppFnArgs with
  | (``VDec.IR.Op.load, #[w, signed, out64, addrIdx]) =>
    let expectedLen ← dsimpIrExprWith mc.ctx mc.v2Ops mc.sctx (mkApp (mkConst ``AsmCore.MemWidth.bytes) w)
    stepMemLoad mc addrIdx expectedLen ``VDec.V2.wpOpsG_load #[w, signed, out64, addrIdx]
  | (``VDec.IR.Op.loadD, #[addrIdx]) =>
    stepMemLoad mc addrIdx (mkOfNat 8) ``VDec.V2.wpOpsG_loadD #[addrIdx]
  | (``VDec.IR.Op.loadQ, #[addrIdx]) =>
    stepMemLoad mc addrIdx (mkOfNat 16) ``VDec.V2.wpOpsG_loadQ #[addrIdx]
  | (``VDec.IR.Op.loadPair64, #[addrIdx]) =>
    stepMemLoadPair mc addrIdx 8 ``VDec.V2.wpOpsG_loadPair64
  | (``VDec.IR.Op.loadPairQ, #[addrIdx]) =>
    stepMemLoadPair mc addrIdx 16 ``VDec.V2.wpOpsG_loadPairQ
  | (``VDec.IR.Op.store, #[w, addrIdx, valIdx]) =>
    stepMemStore mc w addrIdx valIdx
  | (``VDec.IR.Op.storeQ, #[addrIdx, valIdx]) =>
    stepMemStoreFixed mc addrIdx valIdx 16 ``VDec.V2.wpOpsG_storeQ_uninit ``VDec.V2.wpOpsG_storeQ_full
  | (``VDec.IR.Op.storePair64, #[addrIdx, val1Idx, val2Idx]) =>
    stepMemStorePair mc addrIdx val1Idx val2Idx 8 ``AsmCore.leBytes64 ``VDec.IR.Val.as64
      ``VDec.V2.wpOpsG_storePair64_split_uninit ``VDec.V2.wpOpsG_storePair64_full
      ``VDec.V2.wpOpsG_storePair64_uninit
  | (``VDec.IR.Op.storePairQ, #[addrIdx, val1Idx, val2Idx]) =>
    stepMemStorePair mc addrIdx val1Idx val2Idx 16 ``AsmCore.leBytes128 ``VDec.IR.Val.as128
      ``VDec.V2.wpOpsG_storePairQ_split_uninit ``VDec.V2.wpOpsG_storePairQ_full
      ``VDec.V2.wpOpsG_storePairQ_uninit
  | (``VDec.IR.Op.storeD, #[addrIdx, valIdx]) =>
    stepMemStoreFixed mc addrIdx valIdx 8 ``VDec.V2.wpOpsG_storeD_uninit ``VDec.V2.wpOpsG_storeD_full
  | _ => pure .none

@[noinline] private def stepMemOpDispatchVecAtomic (mc : MemStepCtx) (op : Expr) :
    TacticM MemStepRes := do
  match op.getAppFnArgs with
  | (``VDec.IR.Op.loadVecN, #[q, n, addrIdx]) =>
    stepMemLoadVecN mc q n addrIdx
  | (``VDec.IR.Op.storeVecN, #[q, addrIdx, valIdxs]) =>
    stepMemStoreVecN mc q addrIdx valIdxs
  | (``VDec.IR.Op.loadAtomic, #[w, out64, addrIdx]) =>
    stepMemLoadAtomic mc w out64 addrIdx
  | (``VDec.IR.Op.storeAtomic, #[w, addrIdx, valIdx]) =>
    stepMemStoreAtomic mc w addrIdx valIdx
  | (``VDec.IR.Op.atomicRmw, #[aop, w, out64, addrIdx, valIdx]) =>
    stepMemAlignedFullOp mc w addrIdx ``VDec.V2.wpOpsG_atomicRmw #[aop, w, out64, addrIdx, valIdx]
  | (``VDec.IR.Op.cas, #[w, out64, addrIdx, cmpIdx, newValIdx]) =>
    stepMemAlignedFullOp mc w addrIdx ``VDec.V2.wpOpsG_cas #[w, out64, addrIdx, cmpIdx, newValIdx]
  | (``VDec.IR.Op.stxr, #[w, addrIdx, valIdx]) =>
    stepMemStxr mc w addrIdx valIdx
  | _ => pure .none

/-- Core implementation of `stepMemOp?` (wrapped below with full `saveState`/`restoreState`
    guarding so partial carving or failed side-goal searches never mutate `g` on failure). -/
private partial def stepMemOpCore? (g : MVarId) (fullSimp : Bool := true) (allowCarve : Bool := true) :
    TacticM (Option (List MVarId)) := g.withContext do
  let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType) | return none
  let some (arch, envCtx, cfg, allocaBase, op, rest, env, K) ← parseEnvAndHeadOp? Q | return none
  let v2Ops ← findV2ArchOps? (some arch) (some ctx.propTy)
  let sctx ← mkIrSimpContext ctx v2Ops
  let mc : MemStepCtx :=
    ⟨g, fullSimp, allowCarve, ctx, Δp, Δs, Q, arch, envCtx, cfg, allocaBase, rest, env, K, v2Ops, sctx⟩
  let op ← whnf op
  let res ←
    match ← stepMemOpDispatchStd mc op with
    | .none => stepMemOpDispatchVecAtomic mc op
    | r => pure r
  match res with
  | .done gs => return some gs
  | .retry gCarved => stepMemOpCore? gCarved fullSimp false
  | .none => return none

/-- Execute one non-call memory step (`load`, `loadPair64`, `loadD`, `loadQ`,
    `store`, `storePair64`, `storeD`, `storeQ`, `loadVecN`, `storeVecN`, atomics).
    Returns `none` if head op is not a supported memory op, restoring state on failure so partial
    carving or failed side-goal searches never leave `g` assigned or corrupt `Tactic.State.goals`. -/
private def stepMemOp? (g : MVarId) (fullSimp : Bool := true) (allowCarve : Bool := true) :
    TacticM (Option (List MVarId)) := do
  let savedMem ← saveState
  let res? ←
    try
      stepMemOpCore? g fullSimp allowCarve
    catch _ =>
      restoreState savedMem
      return none
  match res? with
  | some gs => return some gs
  | none =>
    restoreState savedMem
    return none

/-- Core single deterministic non-call step (`wp_step`). -/
private def wpStepCore : TacticM Unit := do
  let saved ← saveState
  try
    let (g, _) ← ensureIpmGoal (← getMainGoal)
    let g ← normIpmGoal g
    replaceMainGoal [g]
    let Q ← g.withContext do
      let some (_, _, _, Q) ← parseEnvsEntailsCtx? (← g.getType)
        | throwError "wp_step: expected `EnvsEntails` goal"
      whnfR Q
    if Q.isAppOf ``VDec.V2.wpBlockG then
      evalTactic (← `(tactic| wp_block))
      return
    match Q.getAppFnArgs with
    | (``VDec.V2.wpOpsG, #[_, _, _, _, _, ops, _, _]) =>
      let ops ← g.withContext do whnf ops
      match ops.getAppFnArgs with
      | (``List.nil, _) =>
        let archId := mkIdent (← goalV2ArchOps g).archConst
        let gs ← evalTacticAt (← `(tactic|
          refine AtomSep.IPM.EnvsEntails.conseq_goal (L := ($archId).logic)
            (VDec.V2.wpOpsG_nil (A := $archId)) ?_)) g
        replaceMainGoal (← gs.mapM dsimpIrGoalQOnly)
      | (``List.cons, #[_, op, _]) =>
        let op ← g.withContext do whnf op
        match op.getAppFnArgs with
        | (``VDec.IR.Op.pure, _) =>
          evalTactic (← `(tactic| wp_pure))
        | (``VDec.IR.Op.undef64, _) =>
          evalTactic (← `(tactic| wp_undef))
        | _ =>
          if let some gs ← stepMemOp? g (fullSimp := true) (allowCarve := true) then
            replaceMainGoal gs
          else
            throwError "wp_step: could not step operation `{op}` (check ownership in context)"
      | _ => throwError "wp_step: `ops` list in `wpOpsG` is not concrete"
    | _ => throwError "wp_step: expected `wpBlock` or `wpOps` goal, got `{Q}`"
  catch e =>
    restoreState saved
    throw e

/-- Single deterministic non-call step: unfolds `wpBlockG`, transitions `wpOpsG [] -> wpTermG`,
    evaluates `.pure` / `.undef64`, or steps any matching memory instruction (`load*` / `store*`). -/
elab "wp_step" : tactic => wpStepCore

/-- Repeat `wp_step` until reaching a call (`.call` / `.callIndirect`) or `wpTerm` terminator. -/
elab "wp_steps" : tactic => do
  evalTactic (← `(tactic| repeat wp_step))

/-! ## 6. Call, Branch, Switch, Tail-Call, Return, & Loop Tactics -/

/-- Scan `Δp` then `Δs` for `v2Ops.fnSpecAtConst _ tgt spec` where `tgt` matches `targetExpr`
    syntactically. -/
private def findFnSpecInCtx? (ctx : IpmCtx) (v2Ops : V2ArchOps) (Δp Δs targetExpr : Expr) :
    TacticM (Option Expr) := do
  let matchSyn (_ : String) (p : Expr) : MetaM Bool := do
    match p.getAppFnArgs with
    | (nm, #[_, tgt, _]) =>
      if nm == v2Ops.fnSpecAtConst then atomsMatch tgt targetExpr else return false
    | _ => return false
  if let some (_, p, _, _) ← pullEnvCtxBy? ctx Δp matchSyn then
    return p.getAppArgs[2]?
  if let some (_, p, _, _) ← pullEnvCtxBy? ctx Δs matchSyn then
    return p.getAppArgs[2]?
  return none

/-- Return the head constant name of `specExpr` when it is `@[reducible]`. -/
def collectSpecUnfoldNames (specExpr : Expr) : MetaM (Array Name) := do
  let specExpr := (← instantiateMVars specExpr).cleanupAnnotations
  match specExpr.getAppFn.constName? with
  | some sn => if (← isReducible sn) then return #[sn] else return #[]
  | none => return #[]

/-- Cache entry for `solveCheckCallGoal`'s minimal architecture-specific `SimpTheorems`. -/
private structure CheckCallSimpCacheEntry where
  mainModule : Name
  numModules : Nat
  numImported : Nat
  isExporting : Bool
  archConst : Name
  auxDeps : Array Name
  thms : SimpTheorems

private initialize checkCallSimpCacheRef : IO.Ref (Array CheckCallSimpCacheEntry) ← IO.mkRef #[]

/-- Build and cache a minimal `SimpTheorems` table for `solveCheckCallGoal` containing ONLY
    `v2Ops.checkCallSimpConsts` plus compact Bool/List/Option/Nat simplification lemmas
    (zero global `getSimpTheorems` copy). -/
private def getCachedCheckCallSimpTheorems (v2Ops : V2ArchOps) : MetaM SimpTheorems := do
  let env0 ← getEnv
  let mainMod := env0.header.mainModule
  let numMods := env0.header.moduleNames.size
  let numImp := env0.header.imports.size
  let isExp := env0.isExporting
  let cache ← checkCallSimpCacheRef.get
  if let some entry := cache.find? (fun e =>
      e.mainModule == mainMod && e.numModules == numMods && e.numImported == numImp &&
      e.isExporting == isExp && e.archConst == v2Ops.archConst &&
      e.auxDeps.all (fun nm => env0.containsOnBranch nm)) then
    return entry.thms
  let mut thms : SimpTheorems := {}
  for c in v2Ops.checkCallSimpConsts do
    if env0.contains c then
      thms ← thms.addDeclToUnfold c
  for c in #[``Bool.and_eq_true, ``Bool.or_eq_true, ``decide_eq_true_eq, ``beq_iff_eq,
      ``List.append_nil, ``List.nil_append] do
    if env0.contains c then
      try thms ← addConstNoAux thms c catch _ => Pure.pure ()
  let entry : CheckCallSimpCacheEntry := {
    mainModule := mainMod, numModules := numMods, numImported := numImp,
    isExporting := isExp, archConst := v2Ops.archConst, auxDeps := #[], thms := thms
  }
  checkCallSimpCacheRef.modify fun arr =>
    let filtered := arr.filter (fun e =>
      !(e.mainModule == mainMod && e.archConst == v2Ops.archConst))
    let trimmed := if filtered.size >= 8 then filtered.extract 1 filtered.size else filtered
    trimmed.push entry
  return thms

/-- Check whether an equality hypothesis type can legitimately participate in `checkCall`
    simplification. Excludes `SepProp`, `List (BitVec 8)`, `BitVec 64`, etc., which never affect
    `CallSig`/`CallCfg` checks and can form cyclic rewrite pairs (`line = pfx ++ rest` vs.
    `rest = List.drop _ line`). -/
private partial def isCheckCallSimpEqType (ty : Expr) : Bool :=
  let ty := ty.cleanupAnnotations
  match ty.getAppFn.constName? with
  | some ``Nat | some ``Bool | some `AtomSep.AbiFlavor
  | some `AtomSep.ABI.V2.CallSig | some ``AtomSep.ABI.V2.GenericCallSpec
  | some `AtomSep.ABI.V2.RegLoc | some `VDec.V2.CallCfg => true
  | some nm =>
    if nm == ``Option then
      ty.getAppArgs.size == 1 && isCheckCallSimpEqType ty.getAppArgs[0]!
    else if nm == ``Prod then
      ty.getAppArgs.size == 2 &&
      isCheckCallSimpEqType ty.getAppArgs[0]! && isCheckCallSimpEqType ty.getAppArgs[1]!
    else if nm == ``List then
      ty.getAppArgs.size == 1 &&
      ty.getAppArgs[0]!.cleanupAnnotations.isConstOf `AtomSep.ABI.V2.RegLoc
    else
      nm.getString! == "CallCfg"
  | none => false

/-- Try to close a single conjunct left by `solveCheckCallGoal`:
    1. `O(1)` reducible `rfl` / `assumption`
    2. Default-transparency `rfl` on `Eq` goals (even when unused fields carry FVars) and
       `decide` on closed ground conjuncts
    3. `O(depth)` algebraic `AtomSep.Solvers.tryCloseNatMaxLe?` (zero `omega` `O(2^N)` `max` splits,
       preserving opaque user `CallSpec` definitions for explicit caller side-goal proofs)
    4. Disjunctions (`left; decide` / `right; tryCloseNatMaxLe?` / `right; pruned omega`)
    5. Pruned `omega` (never scanning spatial/`FnSpecAt` local hypotheses)
    6. Pruned default `assumption`. -/
@[noinline] private def tryUnwrapDecideEqTrue (g : MVarId) : TacticM (Option MVarId) := do
  let saved ← saveState
  let unwrapped? ← try
    let gs ← evalTacticAt (← `(tactic| apply decide_eq_true)) g
    if let [gSub] := gs then Pure.pure (some gSub) else Pure.pure none
  catch _ =>
    Pure.pure none
  if unwrapped?.isNone then
    restoreState saved
  return unwrapped?

@[noinline] private def tryCheckCallGroundDecide (g : MVarId) : TacticM Bool := do
  let saved ← saveState
  try
    let rem ← evalTacticAt (← `(tactic| decide)) g
    if rem.isEmpty then return true
    restoreState saved
    return false
  catch _ =>
    restoreState saved
    return false

@[noinline] private def tryCheckCallOrBranch (g : MVarId) (isLeft : Bool)
    (solve : MVarId → TacticM (List MVarId)) : TacticM Bool := do
  let saved ← saveState
  try
    let stx ← if isLeft then `(tactic| left) else `(tactic| right)
    let gs ← evalTacticAt stx g
    if let [gSub] := gs then
      if (← solve gSub).isEmpty then return true
    restoreState saved
    return false
  catch _ =>
    restoreState saved
    return false

@[noinline] private def tryCheckCallPrunedOmega (g : MVarId) (goalClean : Expr) : TacticM Bool := do
  let savedP ← saveState
  let okOmega ← try
    let gPruned ← g.withContext do
      let keepProps ← selectRelevantPureHyps goalClean
      AtomSep.BV.Addr.pruneGoalContext g keepProps
    tryOmegaPruned gPruned
  catch _ =>
    Pure.pure false
  if !okOmega then restoreState savedP
  return okOmega

private partial def solveCheckCallConjunct (v2Ops : V2ArchOps) (g : MVarId)
    (specUnfoldNames : Array Name := #[]) : TacticM (List MVarId) := do
  let goalClean ← g.withContext do
    return (← instantiateMVars (← g.getType)).cleanupAnnotations
  -- Split `And` recursively first.
  if goalClean.isAppOfArity ``And 2 then
    let gs ← evalTacticAt (← `(tactic| apply And.intro)) g
    let mut rem : List MVarId := []
    for sub in gs do
      rem := rem ++ (← solveCheckCallConjunct v2Ops sub specUnfoldNames)
    return rem
  -- 1. Fast reducible `rfl`, `Nat.le_refl`, and `assumption`.
  if ← g.withContext (tryReflReducible g goalClean) then return []
  if goalClean.isAppOfArity ``LE.le 4 &&
      (goalClean.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
    let lhs := goalClean.getArg! 2
    let rhs := goalClean.getArg! 3
    if lhs == rhs then
      g.assign (mkApp (mkConst ``Nat.le_refl) lhs)
      return []
    let savedLe ← saveState
    if ← g.withContext (withReducibleAndInstances <| isDefEq lhs rhs) then
      g.assign (mkApp (mkConst ``Nat.le_refl) lhs)
      return []
    restoreState savedLe
  if ← tryAssumptionReducible g goalClean then return []
  -- 1b. Unwrap `decide P = true` -> `P` unconditionally (keeping `P` even if unclosed so
  --     `nat_max_le`, pruned `omega`, and caller-supplied side-goal proofs see `P` directly).
  if let some (eqTy, lhs, rhs) := goalClean.eq? then
    if eqTy.cleanupAnnotations.isConstOf ``Bool && rhs.cleanupAnnotations.isConstOf ``Bool.true &&
        lhs.cleanupAnnotations.isAppOfArity ``decide 2 then
      if let some gSub ← tryUnwrapDecideEqTrue g then
        return ← solveCheckCallConjunct v2Ops gSub specUnfoldNames
  -- 2a. Default-transparency `rfl` on `Eq` goals (works even when unused fields contain FVars,
  --     e.g. `(myOpaqueCallSpec fvar1 fvar2).sig.flavor == AbiFlavor.sysv = true`).
  if goalClean.eq?.isSome then
    let saved ← saveState
    try
      g.refl
      return []
    catch _ =>
      restoreState saved
  -- 2b. Ground `decide` (skip when free variables are present to avoid pointless reduction).
  if !goalClean.hasFVar then
    if ← tryCheckCallGroundDecide g then return []
  -- 3. `O(depth)` algebraic `Nat` `max`-tree solver (handles `stackNeed ≤ maxStack` directly).
  let extraUnfold :=
    if specUnfoldNames.isEmpty then v2Ops.checkCallSimpConsts
    else v2Ops.checkCallSimpConsts ++ specUnfoldNames
  if ← AtomSep.Solvers.tryCloseNatMaxLe? g extraUnfold (unfoldOpaqueDefs := false) then
    return []
  -- 4. Disjunctions (`A ∨ B`): try left ground `decide`/`nat_max_le`, then right `nat_max_le`/pruned `omega`.
  if goalClean.isAppOfArity ``Or 2 then
    if ← tryCheckCallOrBranch g true (fun sub => solveCheckCallConjunct v2Ops sub specUnfoldNames) then return []
    if ← tryCheckCallOrBranch g false (fun sub => solveCheckCallConjunct v2Ops sub specUnfoldNames) then return []
  -- 5. Pruned `omega` (stripping spatial/`FnSpecAt` hypotheses first).
  if ← tryCheckCallPrunedOmega g goalClean then return []
  -- 6. Bounded pruned default `assumption`.
  if ← tryAssumptionDefaultPruned g then return []
  return [g]

@[noinline] private def tryCheckCallToTail (hchkMv : MVarId) : TacticM Bool := do
  let saved ← saveState
  try
    let gs ← evalTacticAt (← `(tactic| apply VDec.V2.V2Arch.checkCall_to_tail)) hchkMv
    if let [gSub] := gs then
      let subClean ← gSub.withContext do
        return (← instantiateMVars (← gSub.getType)).cleanupAnnotations
      if ← tryAssumptionReducible gSub subClean then return true
      if ← tryAssumptionDefaultPruned gSub then return true
    restoreState saved
    return false
  catch _ =>
    restoreState saved
    return false

@[noinline] private def solveCheckCallStage1 (v2Ops : V2ArchOps) (hchkMv : MVarId)
    (specUnfoldNames : Array Name := #[]) :
    TacticM (Option MVarId) :=
  hchkMv.withContext do
    let mut thms ← getCachedCheckCallSimpTheorems v2Ops
    for sn in specUnfoldNames do
      thms ← thms.addDeclToUnfold sn
    let sctx ← Simp.mkContext
      (config := { zetaDelta := true, beta := true, iota := true, proj := true })
      (simpTheorems := #[thms])
      (congrTheorems := ← getSimpCongrTheorems)
    try
      let (res, _) ← simpGoal hchkMv sctx (simplifyTarget := true)
      match res with
      | none => return none
      | some (_, g') => return some g'
    catch _ =>
      return some hchkMv

@[noinline] private def solveCheckCallStage2Sub (v2Ops : V2ArchOps) (sub : MVarId)
    (specUnfoldNames : Array Name := #[]) :
    TacticM Bool := do
  let saved ← saveState
  let subRem ← try
    let subClean ← sub.withContext do
      return (← instantiateMVars (← sub.getType)).cleanupAnnotations
    let subFVars := (Lean.collectFVars {} subClean).fvarSet
    let subConsts := subClean.getUsedConstantsAsSet
    let g2? ← sub.withContext do
      let mut thms ← getCachedCheckCallSimpTheorems v2Ops
      for sn in specUnfoldNames do
        thms ← thms.addDeclToUnfold sn
      let mut addedLocal := false
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail || ldecl.value?.isSome then continue
        let ty := (← instantiateMVars ldecl.type).cleanupAnnotations
        if let some (eqTy, lhs, rhs) := ty.eq? then
          if !isCheckCallSimpEqType eqTy then continue
          let fvs := (Lean.collectFVars {} ty).fvarSet
          let relevant :=
            fvs.isEmpty ||
            fvs.any (fun fv => subFVars.contains fv) ||
            lhs.getUsedConstants.any (fun c => subConsts.contains c) ||
            rhs.getUsedConstants.any (fun c => subConsts.contains c)
          if relevant then
            try
              thms ← thms.add (.fvar ldecl.fvarId) #[] (mkFVar ldecl.fvarId)
              addedLocal := true
            catch _ => Pure.pure ()
      if !addedLocal then return some sub
      let sctx ← Simp.mkContext
        (config := { zetaDelta := true, beta := true, iota := true, proj := true })
        (simpTheorems := #[thms])
        (congrTheorems := ← getSimpCongrTheorems)
      let (res, _) ← simpGoal sub sctx (simplifyTarget := true)
      match res with
      | none => return none
      | some (_, g') => return some g'
    match g2? with
    | none => Pure.pure []
    | some g2 => solveCheckCallConjunct v2Ops g2 specUnfoldNames
  catch _ =>
    restoreState saved
    Pure.pure [sub]
  if subRem.isEmpty then
    return true
  else
    restoreState saved
    return false

@[noinline] private def solveCheckCallStage3Sub (v2Ops : V2ArchOps) (sub : MVarId)
    (specUnfoldNames : Array Name := #[]) :
    TacticM Bool := do
  let saved ← saveState
  let closed ← try
    let gsSimp ← evalTacticAt (← `(tactic| try simp)) sub
    let mut allClosed := true
    for sg in gsSimp do
      let sgRem ← solveCheckCallConjunct v2Ops sg specUnfoldNames
      if !sgRem.isEmpty then
        allClosed := false
        break
    Pure.pure allClosed
  catch _ =>
    Pure.pure false
  if !closed then restoreState saved
  return closed

/-- Solve a `checkCall ... = true` / `checkTailCall ... = true` side goal for any registered
    `V2ArchOps`, using reducible head-guarded `assumption`, cached minimal `SimpTheorems`,
    `O(depth)` algebraic `nat_max_le` for `max`-tree stack bounds, and pruned `omega`. -/
private def solveCheckCallGoal (v2Ops : V2ArchOps) (hchkMv : MVarId)
    (specUnfoldNames : Array Name := #[]) : TacticM (List MVarId) := do
  let goalClean ← hchkMv.withContext do
    return (← instantiateMVars (← hchkMv.getType)).cleanupAnnotations
  -- Fast path 0: reducible `rfl` / `assumption` (zero default-transparency scan over spatial hyps),
  -- then default-transparency `rfl` on `Eq` goals (closes concrete-`.sig` calls even when unused
  -- `symAddr`/`pre`/`post` fields carry FVars).
  if ← hchkMv.withContext (tryReflReducible hchkMv goalClean) then return []
  if ← tryAssumptionReducible hchkMv goalClean then return []
  if goalClean.eq?.isSome then
    let saved ← saveState
    try
      hchkMv.refl
      return []
    catch _ =>
      restoreState saved
  -- Fast path 1: `checkTailCall ... = true` from `checkCall ... = true` hypothesis.
  if let some fnNm := (goalClean.eq?.bind fun (_, lhs, rhs) =>
      if rhs.cleanupAnnotations.isConstOf ``Bool.true then
        lhs.cleanupAnnotations.getAppFn.constName?
      else none) then
    if fnNm == ``VDec.V2.V2Arch.checkTailCall || fnNm == `VDec.V2.CallCfg.checkTailCall then
      if ← tryCheckCallToTail hchkMv then return []
  -- Fast path 2: ground `decide` (only when goal has no FVars).
  if !goalClean.hasFVar then
    if ← tryCheckCallGroundDecide hchkMv then return []
  -- Fast path 3: bounded pruned default `assumption`.
  if ← tryAssumptionDefaultPruned hchkMv then return []
  -- Stage 1: cached minimal `SimpTheorems` (zero global `getSimpTheorems`, zero local hyps first
  -- so cyclic non-checkCall local equalities like `line = pfx ++ rest` / `rest = List.drop _ line`
  -- can never loop `simp`).
  let g1 ← solveCheckCallStage1 v2Ops hchkMv specUnfoldNames
  let rem1 ← match g1 with
    | none => return []
    | some g' => solveCheckCallConjunct v2Ops g' specUnfoldNames
  if rem1.isEmpty then return []
  -- Stage 2: for any remaining conjuncts, retry with strictly-typed relevant local equalities
  -- (`Nat`/`Bool`/`CallCfg`/`CallSig`/`AbiFlavor`, never `List (BitVec 8)` or `SepProp`).
  let mut rem2 : List MVarId := []
  for sub in rem1 do
    if !(← solveCheckCallStage2Sub v2Ops sub specUnfoldNames) then
      rem2 := rem2 ++ [sub]
  if rem2.isEmpty then return []
  -- Stage 3: compatibility fallback ONLY for unclosed leaves that rely on user `@[simp]` rules:
  let mut finalRem : List MVarId := []
  for sub in rem2 do
    if !(← solveCheckCallStage3Sub v2Ops sub specUnfoldNames) then
      finalRem := finalRem ++ [sub]
  return finalRem

@[noinline] private def wpCallResolveTargetAndSpec (g : MVarId) (specExprOpt : Option Expr) :
    TacticM (V2ArchOps × Expr × Option Nat × Option Nat) := g.withContext do
  let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
    | throwError "wp_call: expected `EnvsEntails` goal"
  let some (arch, _, cfg, _, op, _, env, _) ← parseEnvAndHeadOp? Q
    | throwError "wp_call: expected `wpOps` with head operation"
  let v2Ops ← findV2ArchOps? (some arch) (some ctx.propTy)
  let op ← whnf op
  let (targetExpr, retCountExpr, vretCountExpr) ← match op.getAppFnArgs with
    | (``VDec.IR.Op.call, #[sym, _, rc, vrc]) =>
      let rawTgt := mkApp2 (mkConst v2Ops.symAddrConst) cfg sym
      let tgt ← dsimpIrExpr ctx v2Ops rawTgt
      Pure.pure (tgt, rc, vrc)
    | (``VDec.IR.Op.callIndirect, #[tgtIdx, _, rc, _, _, vrc]) =>
      Pure.pure (← dsimpIrExpr ctx v2Ops
        (mkApp (mkConst ``VDec.IR.Val.as64) (mkApp2 (mkConst ``VDec.IR.envGet) env tgtIdx)), rc, vrc)
    | _ => throwError "wp_call: head op is neither `Op.call` nor `Op.callIndirect`"
  let specVal ← match specExprOpt with
    | some sp => Pure.pure sp
    | none =>
      let some sp ← findFnSpecInCtx? ctx v2Ops Δp Δs targetExpr
        | throwError "wp_call: no matching `FnSpecAt` found for `{targetExpr}`; pass `wp_call <spec>`"
      Pure.pure sp
  return (v2Ops, specVal, ← evalNatExpr? retCountExpr, ← evalNatExpr? vretCountExpr)

@[noinline] private def applyCallStepLemmaCore (tacticName : String) (g : MVarId)
    (ctx : IpmCtx) (Δp Δs goalQ arch : Expr) (v2Ops : V2ArchOps) (specExpr : Expr)
    (hstepLem : Name) (tailCount chkBackOff : Nat) (vretBackOff? vargsBackOff? : Option Nat)
    (specUnfoldNames : Array Name := #[]) :
    TacticM (List MVarId × MVarId) := do
  let lemExpr ← mkConstWithFreshMVarLevels hstepLem
  let (mvs, _, _) ← forallMetaTelescope (← inferType lemExpr)
  if mvs.size < 2 + tailCount then
    throwError "{tacticName}: unexpected arity of `{hstepLem}`"
  let _ ← isDefEq mvs[0]! ctx.propTy
  let _ ← isDefEq mvs[1]! arch
  let specMv := mvs[mvs.size - tailCount]!
  if !(← isDefEq specExpr specMv) then
    throwError "{tacticName}: specification `{specExpr}` has wrong type"
  let hchkMv := mvs[mvs.size - chkBackOff]!.mvarId!
  let hvretMv? := vretBackOff?.map fun k => mvs[mvs.size - k]!.mvarId!
  let hvargsMv? := vargsBackOff?.map fun k => mvs[mvs.size - k]!.mvarId!
  let stepApp ← instantiateMVars (mkAppN lemExpr mvs)
  let stepTy ← inferType stepApp
  let some (stepQ', stepGoalQ) := ctx.isEntails? stepTy
    | throwError "{tacticName}: unexpected step lemma type `{stepTy}`"
  if !(← isDefEq stepGoalQ goalQ) then
    throwError "{tacticName}: step lemma `{hstepLem}` conclusion `{stepGoalQ}` does not match goal `{goalQ}`"
  let stepApp ← instantiateMVars stepApp
  let stepQ' ← instantiateMVars stepQ'
  let hgTy := ctx.mkEnvsEntails Δp Δs stepQ'
  let hgMv ← mkFreshExprMVar hgTy
  let conseqPrf := ctx.mkApp ``AtomSep.IPM.EnvsEntails.conseq_goal
    #[Δp, Δs, goalQ, stepQ', stepApp, hgMv]
  let _ ← g.apply conseqPrf
  let remChk ← solveCheckCallGoal v2Ops hchkMv specUnfoldNames
  let remVret ← match hvretMv? with
    | none => Pure.pure []
    | some mv => evalTacticAt (← `(tactic| first | rfl | decide | omega)) mv
  let remVargs ← match hvargsMv? with
    | none => Pure.pure []
    | some mv =>
      evalTacticAt (← `(tactic|
        first
        | trivial
        | simp [VDec.V2.callVArgsValid, VDec.IR.envGetList, VDec.IR.envGet])) mv
  return (remChk ++ remVret ++ remVargs, hgMv.mvarId!)

@[noinline] private def wpCallApplyStepLemma (g : MVarId) (v2Ops : V2ArchOps) (specExpr : Expr)
    (retCount? vretCount? : Option Nat) (specUnfoldNames : Array Name := #[]) :
    TacticM (List MVarId × MVarId) := g.withContext do
  let some (ctx, Δp, Δs, goalQ) ← parseEnvsEntailsCtx? (← g.getType)
    | throwError "wp_call: lost goal"
  let some (arch, _, _, _, op, _, _, _) ← parseEnvAndHeadOp? goalQ
    | throwError "wp_call: lost op"
  let op ← whnf op
  let isInd := op.isAppOf ``VDec.IR.Op.callIndirect
  let hstepLem := match isInd, retCount?, vretCount? with
    | false, some 0, some 0 => ``VDec.V2.wpOpsG_call_0
    | false, some 1, some 0 => ``VDec.V2.wpOpsG_call_1
    | false, some 2, some 0 => ``VDec.V2.wpOpsG_call_2
    | false, some 0, some 1 => ``VDec.V2.wpOpsG_call_v1
    | false, some 0, some 2 => ``VDec.V2.wpOpsG_call_v2
    | false, some 1, some 1 => ``VDec.V2.wpOpsG_call_1_v1
    | false, _,      _      => ``VDec.V2.wpOpsG_call
    | true,  some 0, some 0 => ``VDec.V2.wpOpsG_callIndirect_0
    | true,  some 1, some 0 => ``VDec.V2.wpOpsG_callIndirect_1
    | true,  some 2, some 0 => ``VDec.V2.wpOpsG_callIndirect_2
    | true,  some 0, some 1 => ``VDec.V2.wpOpsG_callIndirect_v1
    | true,  some 0, some 2 => ``VDec.V2.wpOpsG_callIndirect_v2
    | true,  some 1, some 1 => ``VDec.V2.wpOpsG_callIndirect_1_v1
    | true,  _,      _      => ``VDec.V2.wpOpsG_callIndirect
  applyCallStepLemmaCore "wp_call" g ctx Δp Δs goalQ arch v2Ops specExpr hstepLem
    (if isInd then 3 else 2) (if isInd then 2 else 1) none (if isInd then some 1 else none)
    specUnfoldNames

def wpCallCoreExpr (specExprOpt : Option Expr) : TacticM Unit := do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let (v2Ops, specExpr, retCount?, vretCount?) ← wpCallResolveTargetAndSpec g specExprOpt
  let specUnfoldNames ← g.withContext do collectSpecUnfoldNames specExpr
  let (sideGoals, mainMv) ← wpCallApplyStepLemma g v2Ops specExpr retCount? vretCount? specUnfoldNames
  let dsimpWithSpec (sg : MVarId) : TacticM MVarId := do
    let sg ← dsimpIrGoal sg
    if !specUnfoldNames.isEmpty then
      sg.withContext do
        let ty ← instantiateMVars (← sg.getType)
        let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? ty | return sg
        let Q' ← dsimpWithSpecExpr ctx v2Ops specUnfoldNames Q
        if Q' == Q then return sg
        sg.replaceTargetDefEq (ctx.mkEnvsEntails Δp Δs Q')
    else
      Pure.pure sg
  let mut outGoals : List MVarId := sideGoals
  let frameIfClosed (sg : MVarId) : TacticM (List MVarId) := do
    let sg0 ← dsimpIrGoal sg
    let gs1 ← evalTacticAt (← `(tactic| try ipm frame!)) sg0
    let mut res : List MVarId := []
    for g1 in gs1 do
      let g1' ← dsimpWithSpec g1
      if g1' == g1 then
        res := res ++ [g1']
      else
        let gs2 ← evalTacticAt (← `(tactic| try ipm frame!)) g1'
        res := res ++ gs2
    return res
  let introCont (cg : MVarId) : TacticM (List MVarId) := do
    let pats : List AtomSep.IPM.CoreOps.IPat := match retCount?, vretCount? with
      | some 0, some 0 => [.ident `hCallPost]
      | some 1, some 0 => [.ident `r0, .ident `hCallPost]
      | some 2, some 0 => [.ident `r0, .ident `r1, .ident `hCallPost]
      | some 0, some 1 => [.ident `v0, .ident `hCallPost]
      | some 0, some 2 => [.ident `v0, .ident `v1, .ident `hCallPost]
      | some 1, some 1 => [.ident `r0, .ident `v0, .ident `hCallPost]
      | _,      _      => [.ident `retVals, .pure `hRetShape, .ident `hCallPost]
    let mut gs := [cg]
    for pat in pats do
      gs ← gs.flatMapM fun s => AtomSep.IPM.CoreOps.introOnePat s pat
    gs.mapM dsimpWithSpec
  let framed ← frameIfClosed mainMv
  for s in framed do
    let s ← dsimpIrGoal s
    let isCont ← s.withContext do
      let some (ctx, _, _, fq) ← parseEnvsEntailsCtx? (← s.getType) | return false
      let fq ← whnfR fq
      return (ctx.isSepImp? fq).isSome || (ctx.isSepForall? fq).isSome
    if isCont then
      let contGs ← introCont s
      outGoals := outGoals ++ contGs
    else
      outGoals := outGoals ++ [s]
  replaceMainGoal outGoals

private def wpCallCore (specOpt : Option (TSyntax `term)) : TacticM Unit := do
  let specExprOpt? ← match specOpt with
    | none => Pure.pure none
    | some stx =>
      let (g, _) ← ensureIpmGoal (← getMainGoal)
      g.withContext do
        let v2Ops ← goalV2ArchOps g
        return some (← elabTerm stx (some (mkConst v2Ops.callSpecType)))
  wpCallCoreExpr specExprOpt?

/-- Step `.call` or `.callIndirect` using an explicit `spec`. -/
syntax (name := wpCallSpecStx) "wp_call " colGt term : tactic

elab_rules : tactic
  | `(tactic| wp_call $spec:term) => wpCallCore (some spec)

/-- Step `.call` or `.callIndirect`, automatically finding a syntactically matching `FnSpecAt`
    in the IPM context. -/
elab "wp_call" : tactic => wpCallCore none

private def ensureWpTerm : TacticM Unit := do
  for _ in [:2] do
    let (g, _) ← ensureIpmGoal (← getMainGoal)
    let Q ← g.withContext do
      let some (_, _, _, Q) ← parseEnvsEntailsCtx? (← g.getType) | return mkConst `Unit
      whnfR Q
    if Q.isAppOf ``VDec.V2.wpBlockG then
      evalTactic (← `(tactic| wp_block))
    else
      match Q.getAppFnArgs with
      | (``VDec.V2.wpOpsG, #[_, _, _, _, _, ops, _, _]) =>
        let ops ← g.withContext do whnf ops
        if ops.isAppOf ``List.nil then
          evalTactic (← `(tactic| wp_step))
        else
          break
      | _ => break

/-- Step `Term.jump` into its target block `wpBlockG`. -/
elab "wp_jump" : tactic => do
  ensureWpTerm
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let archId := mkIdent (← goalV2ArchOps g).archConst
  let gs ← evalTacticAt (← `(tactic|
    refine AtomSep.IPM.EnvsEntails.conseq_goal (L := ($archId).logic)
      (VDec.V2.wpTermG_jump (A := $archId)) ?_)) g
  replaceMainGoal (← gs.mapM dsimpIrGoalQOnly)

/-- Core `Term.condBr` branching tactic (`wp_branch`). -/
private def wpBranchCore (hbrOpt : Option (TSyntax `ident)) :
    TacticM Unit := do
  ensureWpTerm
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← dsimpIrGoal (← normIpmGoal g)
  g.withContext do
    if let some (ctx, _, _, Q) ← parseEnvsEntailsCtx? (← g.getType) then
      let Qw ← whnfR Q
      match Qw.getAppFnArgs with
      | (``VDec.V2.wpOpsG, #[_, _, _, _, _, ops, env, _]) =>
        let opsW ← whnf ops
        match opsW.getAppFnArgs with
        | (``List.cons, #[_, op, _]) =>
          let opW ← whnf op
          let addrIdx? : Option Expr := match opW.getAppFnArgs with
            | (``VDec.IR.Op.load, #[_, _, _, idx]) => some idx
            | (``VDec.IR.Op.store, #[_, idx, _]) => some idx
            | (``VDec.IR.Op.loadD, #[idx]) => some idx
            | (``VDec.IR.Op.loadQ, #[idx]) => some idx
            | (``VDec.IR.Op.storeD, #[idx, _]) => some idx
            | (``VDec.IR.Op.storeQ, #[idx, _]) => some idx
            | (``VDec.IR.Op.loadPair64, #[idx]) => some idx
            | (``VDec.IR.Op.storePair64, #[idx, _, _]) => some idx
            | _ => none
          if let some addrIdx := addrIdx? then
            let v2Ops ← goalV2ArchOps g
            let sctx ← mkIrSimpContext ctx v2Ops
            let addr ← dsimpIrExprWith ctx v2Ops sctx
              (mkApp (mkConst ``VDec.IR.Val.as64) (mkApp2 (mkConst ``VDec.IR.envGet) env addrIdx))
            throwError "wp_branch: goal is still at `wpOpsG` stuck on `{opW}` at address `{addr}` (not `Term.condBr`); check address equality, slice bound `off + w ≤ bs.length`, or open the memory predicate before stepping"
          throwError "wp_branch: goal is still at `wpOpsG` stuck on `{opW}` (not `Term.condBr`); check address equality or memory hypothesis before stepping"
        | _ => Pure.pure ()
      | _ => Pure.pure ()
  let archId := mkIdent (← goalV2ArchOps g).archConst
  let gs ← evalTacticAt (← `(tactic|
    refine VDec.V2.wpTermG_condBr_ipm (A := $archId) ?_ ?_)) g
  match hbrOpt with
  | none =>
    replaceMainGoal (← gs.mapM dsimpIrGoal)
  | some hbr =>
    let mut out : List MVarId := []
    for sub in gs do
      let (_, sub1) ← sub.intro hbr.getId
      let hbrStx := mkIdent hbr.getId
      let res ← evalTacticAt (← `(tactic|
        try simp only [VDec.IR.evalCond, VDec.IR.envGet, VDec.IR.Val.as64, VDec.IR.Val.as32,
          VDec.IR.Val.as128, VDec.IR.Val.asFlags] at $hbrStx:ident)) sub1
      for s in res do
        out := out ++ [← dsimpIrGoal s]
    replaceMainGoal out

/-- Step `Term.condBr` into two branches with explicit pure condition hypotheses (`intro heq`). -/
elab "wp_branch" : tactic => wpBranchCore none

/-- Step `Term.condBr` into two branches, introducing `hbr`, reducing `evalCond` / `Val.as*`
    in `hbr` (leaves `ConditionHolds`/`==` untouched), and running `dsimpIrGoal`. -/
elab "wp_branch" hbr:ident : tactic => wpBranchCore (some hbr)

/-- Alias for raw `wp_branch hbr` (leaves `ConditionHolds`/`==` untouched). -/
elab "wp_branch_raw" hbr:ident : tactic => wpBranchCore (some hbr)

private partial def expandSwitchArms (g : MVarId) : TacticM (List MVarId) := do
  let isForall ← g.withContext do
    return (← whnf (← g.getType)).isForall
  if isForall then
    let (fv, gBody) ← g.intro `hSwCond
    let gs ← expandSwitchArms gBody
    gs.mapM fun sg => do
      let (_, sg') ← sg.revert #[fv]
      return sg'
  else
    let g ← dsimpIrGoal (← normIpmGoal g)
    let saved ← saveState
    try
      let archId := mkIdent (← goalV2ArchOps g).archConst
      let [armEq, armNe] ← evalTacticAt
          (← `(tactic| refine VDec.V2.wpSwitchG_cons_ipm (L := ($archId).logic) ?_ ?_)) g
        | restoreState saved; return [g]
      let restArms ← expandSwitchArms armNe
      return armEq :: restArms
    catch _ =>
      restoreState saved
      let closedPrf? ← g.withContext do
        try
          let falseMv ← mkFreshExprMVar (mkConst ``False)
          falseMv.mvarId!.contradiction
          let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType) | return none
          let Q ← whnfR Q
          let (``VDec.V2.wpSwitchG, #[_, _, onJump, env, v, cases]) := Q.getAppFnArgs | return none
          if !((← whnf cases).isAppOf ``List.nil) then return none
          return some (ctx.mkApp ``VDec.V2.wpSwitchG_nil_ipm
            #[onJump, env, v, Δp, Δs, falseMv])
        catch _ =>
          return none
      if let some prf := closedPrf? then
        g.assign prf
        return []
      restoreState saved
      return [g]

/-- Step `Term.switch` across all jump-table arms (`wpSwitchG_cons_ipm` + `wpSwitchG_nil_ipm`). -/
elab "wp_switch" : tactic => do
  ensureWpTerm
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← dsimpIrGoal (← normIpmGoal g)
  let archId := mkIdent (← goalV2ArchOps g).archConst
  let gs1 ← evalTacticAt (← `(tactic| refine VDec.V2.wpTermG_switch_step (A := $archId) ?_)) g
  let gs2 ← gs1.flatMapM expandSwitchArms
  replaceMainGoal (← gs2.mapM dsimpIrGoal)

/-- Step `Term.ret` into the postcondition without running `iFrame!`. -/
elab "wp_ret_raw" : tactic => do
  ensureWpTerm
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let archId := mkIdent (← goalV2ArchOps g).archConst
  let gs ← evalTacticAt (← `(tactic|
    refine AtomSep.IPM.EnvsEntails.conseq_goal (L := ($archId).logic)
      (VDec.V2.wpTermG_ret (A := $archId)) ?_)) g
  replaceMainGoal (← gs.mapM dsimpIrGoal)

/-- Core `Term.ret` tactic (`wp_ret`). -/
def wpRetCore : TacticM Unit := do
  ensureWpTerm
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let archId := mkIdent (← goalV2ArchOps g).archConst
  let gs ← evalTacticAt (← `(tactic|
    refine AtomSep.IPM.EnvsEntails.conseq_goal (L := ($archId).logic)
      (VDec.V2.wpTermG_ret (A := $archId)) ?_)) g
  let mut out : List MVarId := []
  for sub in gs do
    let sub ← dsimpIrGoal sub
    let res ← evalTacticAt (← `(tactic| try ipm frame!)) sub
    out := out ++ res
  replaceMainGoal out

/-- Step `Term.ret` into the postcondition and attempt automatic `iFrame!`. -/
elab "wp_ret" : tactic => wpRetCore

@[noinline] private def wpTailCallResolveSpec (g : MVarId) (specOpt : Option (TSyntax `term)) :
    TacticM (IpmCtx × V2ArchOps × Bool × Expr) := g.withContext do
  let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
    | throwError "wp_tail_call: expected `EnvsEntails` goal"
  let Q ← whnfR Q
  let v2Ops ← findV2ArchOps? (← archExprFromGoalQ? Q) (some ctx.propTy)
  let (isInd, targetExpr) ← match Q.getAppFnArgs with
    | (``VDec.V2.wpTermG, args) =>
      if h : 7 < args.size then
        let cfg := args[3]
        let t ← whnf args[6]
        let env := args[7]
        match t.getAppFnArgs with
        | (``VDec.IR.Term.tailCall, #[sym, _]) =>
          let rawTgt := mkApp2 (mkConst v2Ops.symAddrConst) cfg sym
          let tgt ← dsimpIrExpr ctx v2Ops rawTgt
          Pure.pure (false, tgt)
        | (``VDec.IR.Term.tailCallIndirect, #[tgtIdx, _, _, _]) =>
          let tgt ← dsimpIrExpr ctx v2Ops
            (mkApp (mkConst ``VDec.IR.Val.as64) (mkApp2 (mkConst ``VDec.IR.envGet) env tgtIdx))
          Pure.pure (true, tgt)
        | _ => throwError "wp_tail_call: terminator is neither `Term.tailCall` nor `Term.tailCallIndirect`"
      else
        throwError "wp_tail_call: unexpected `wpTermG` arity"
    | _ => throwError "wp_tail_call: expected `wpTermG` goal"
  let specVal ← match specOpt with
    | some stx => elabTerm stx (some (mkConst v2Ops.callSpecType))
    | none =>
      let some sp ← findFnSpecInCtx? ctx v2Ops Δp Δs targetExpr
        | throwError "wp_tail_call: no matching `FnSpecAt` found for `{targetExpr}`; pass `wp_tail_call <spec>`"
      Pure.pure sp
  return (ctx, v2Ops, isInd, specVal)

@[noinline] private def wpTailCallApplyStepLemma (g : MVarId) (v2Ops : V2ArchOps)
    (isIndirect : Bool) (specExpr : Expr) : TacticM (List MVarId × MVarId) := g.withContext do
  let some (ctx, Δp, Δs, goalQ) ← parseEnvsEntailsCtx? (← g.getType)
    | throwError "wp_tail_call: lost goal"
  let some arch ← archExprFromGoalQ? goalQ
    | throwError "wp_tail_call: lost arch"
  let hstepLem := if isIndirect then ``VDec.V2.wpTermG_tailCallIndirect else ``VDec.V2.wpTermG_tailCall
  let specUnfoldNames ← collectSpecUnfoldNames specExpr
  applyCallStepLemmaCore "wp_tail_call" g ctx Δp Δs goalQ arch v2Ops specExpr hstepLem
    (if isIndirect then 4 else 2) (if isIndirect then 3 else 1)
    (if isIndirect then some 2 else none) (if isIndirect then some 1 else none)
    specUnfoldNames

/-- Core implementation of `wp_tail_call` (with optional explicit `spec`). -/
private def wpTailCallCore (specOpt : Option (TSyntax `term)) :
    TacticM Unit := do
  ensureWpTerm
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let (ctx, v2Ops, isIndirect, specExpr) ← wpTailCallResolveSpec g specOpt
  let (remChk, mainMv) ← wpTailCallApplyStepLemma g v2Ops isIndirect specExpr
  let mut out : List MVarId := remChk
  let sub ← dsimpIrGoal mainMv
  let subA ← evalTacticAt (← `(tactic| try dsimp only [VDec.IR.IRFn.allocas])) sub
  let subB ← match ctx.ops with
    | some ops =>
      let sSepEmp := mkIdent ops.sepConjEmpSimp
      let sEmpSep := mkIdent ops.empSepConjSimp
      subA.flatMapM fun s => do
        evalTacticAt (← `(tactic| try simp only [$sSepEmp:ident, $sEmpSep:ident])) s
    | none => pure subA
  for s0 in subB do
    let res ← evalTacticAt (← `(tactic| try ipm frame!)) s0
    out := out ++ res
  replaceMainGoal out

/-- Step `Term.tailCall` or `Term.tailCallIndirect` using an explicit `spec`. -/
syntax (name := wpTailCallStx) "wp_tail_call " colGt term : tactic

elab_rules : tactic
  | `(tactic| wp_tail_call $spec:term) => wpTailCallCore (some spec)

/-- Step `Term.tailCall` or `Term.tailCallIndirect`, automatically finding a syntactically matching
    `FnSpecAt` in the IPM context. -/
elab "wp_tail_call" : tactic => wpTailCallCore none

/-- Step `Term.callNoRet` using `spec`. -/
syntax (name := wpCallNoRetStx) "wp_call_noret " colGt term : tactic

elab_rules : tactic
  | `(tactic| wp_call_noret $spec:term) => do
    ensureWpTerm
    let (g, _) ← ensureIpmGoal (← getMainGoal)
    let g ← normIpmGoal g
    let v2Ops ← g.withContext do
      let some (ctx, _, _, Q) ← parseEnvsEntailsCtx? (← g.getType)
        | throwError "wp_call_noret: expected `EnvsEntails` goal"
      findV2ArchOps? (← archExprFromGoalQ? Q) (some ctx.propTy)
    let archId := mkIdent v2Ops.archConst
    let gs0 ← evalTacticAt (← `(tactic|
      refine AtomSep.IPM.EnvsEntails.conseq_goal (L := ($archId).logic)
        (VDec.V2.wpTermG_callNoRet (A := $archId) $spec ?_ ?_) ?_)) g
    let [hchkMv, habsMv, mainMv] := gs0 | replaceMainGoal gs0; return
    let remChk ← solveCheckCallGoal v2Ops hchkMv
    replaceMainGoal (remChk ++ [habsMv, ← dsimpIrGoal mainMv])

/-- Step `Term.unreachable` into `False` (auto-discharging via `assumption` / `omega` / `decide`). -/
elab "wp_unreachable" : tactic => do
  ensureWpTerm
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let archId := mkIdent (← goalV2ArchOps g).archConst
  evalTacticAt (← `(tactic|
    refine AtomSep.IPM.EnvsEntails.conseq_goal (L := ($archId).logic)
      (VDec.V2.wpTermG_unreachable (A := $archId)) ?_;
    ipm goal pure;
    try (first | assumption | omega | decide))) g >>= replaceMainGoal

/-- Prove a `wpBlockG` invariant `Inv : Nat → BlockId → List Val → Prop_` by well-founded `Nat.lt`
    induction (`wpBlockG_nat_loop`). Works in IPM mode and on plain `⊢` goals across all `V2Arch`s. -/
syntax (name := wpNatLoopStx) "wp_nat_loop " colGt term (" with " colGt term)? : tactic

elab_rules : tactic
  | `(tactic| wp_nat_loop $inv:term) => do
    let g ← getMainGoal
    let archId := mkIdent (← goalV2ArchOps g).archConst
    let isIpm ← g.withContext do
      return (← parseEnvsEntailsCtx? (← g.getType)).isSome
    let gs ←
      if isIpm then
        evalTacticAt (← `(tactic|
          refine AtomSep.IPM.EnvsEntails.conseq_goal (L := ($archId).logic)
            (VDec.V2.wpBlockG_nat_loop (A := $archId) $inv ?_ _ _ _) ?_)) g
      else
        evalTacticAt (← `(tactic|
          refine AtomSep.IPM.IpmLogic.entails_trans (self := ($archId).logic) ?_
            (VDec.V2.wpBlockG_nat_loop (A := $archId) $inv ?_ _ _ _))) g
    replaceMainGoal gs
  | `(tactic| wp_nat_loop $inv:term with $n:term) => do
    let g ← getMainGoal
    let archId := mkIdent (← goalV2ArchOps g).archConst
    let isIpm ← g.withContext do
      return (← parseEnvsEntailsCtx? (← g.getType)).isSome
    let gs ←
      if isIpm then
        evalTacticAt (← `(tactic|
          refine AtomSep.IPM.EnvsEntails.conseq_goal (L := ($archId).logic)
            (VDec.V2.wpBlockG_nat_loop (A := $archId) $inv ?_ $n _ _) ?_)) g
      else
        evalTacticAt (← `(tactic|
          refine AtomSep.IPM.IpmLogic.entails_trans (self := ($archId).logic) ?_
            (VDec.V2.wpBlockG_nat_loop (A := $archId) $inv ?_ $n _ _))) g
    replaceMainGoal gs

/-- Prove a general well-founded `wpBlockG` loop invariant (`wpBlockG_wf_loop r hr Inv`).
    Works directly in IPM mode (preserving `Δp`/`Δs` leaves via `EnvsEntails.conseq_goal`)
    as well as on plain `⊢` goals across all `V2Arch`s; pass an optional `with measure`
    to pin the initial measure. -/
syntax (name := wpLoopStx) "wp_loop " colGt term:max colGt term:max colGt term (" with " colGt term)? : tactic

elab_rules : tactic
  | `(tactic| wp_loop $r:term $hr:term $inv:term) => do
    let g ← getMainGoal
    let archId := mkIdent (← goalV2ArchOps g).archConst
    let isIpm ← g.withContext do
      return (← parseEnvsEntailsCtx? (← g.getType)).isSome
    let gs ←
      if isIpm then
        evalTacticAt (← `(tactic|
          refine AtomSep.IPM.EnvsEntails.conseq_goal (L := ($archId).logic)
            (VDec.V2.wpBlockG_wf_loop (A := $archId) $r $hr $inv ?_ _ _ _) ?_)) g
      else
        evalTacticAt (← `(tactic|
          refine AtomSep.IPM.IpmLogic.entails_trans (self := ($archId).logic) ?_
            (VDec.V2.wpBlockG_wf_loop (A := $archId) $r $hr $inv ?_ _ _ _))) g
    replaceMainGoal gs
  | `(tactic| wp_loop $r:term $hr:term $inv:term with $x:term) => do
    let g ← getMainGoal
    let archId := mkIdent (← goalV2ArchOps g).archConst
    let isIpm ← g.withContext do
      return (← parseEnvsEntailsCtx? (← g.getType)).isSome
    let gs ←
      if isIpm then
        evalTacticAt (← `(tactic|
          refine AtomSep.IPM.EnvsEntails.conseq_goal (L := ($archId).logic)
            (VDec.V2.wpBlockG_wf_loop (A := $archId) $r $hr $inv ?_ $x _ _) ?_)) g
      else
        evalTacticAt (← `(tactic|
          refine AtomSep.IPM.IpmLogic.entails_trans (self := ($archId).logic) ?_
            (VDec.V2.wpBlockG_wf_loop (A := $archId) $r $hr $inv ?_ $x _ _))) g
    replaceMainGoal gs

end VDec.V2.Tactics

end
