/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import compileRedB appears in the exported generic static-cap theorem
public import Computational.Proofs.WordRAM.Compile.CodeSizeComp  -- proof-setup: allow-public-import ExtLC / ExtWC appear in exported premises
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import ExtWOp / CompOps appear in exported premises
public import Computational.Proofs.WordRAM.Compile.CompileRed  -- proof-setup: allow-public-import RedCode / PhaseCode appear in exported premises

/-!
# Generic `SessStaticOK` for `compileRedB` (#22)

**Not trusted.** Proof-side only.

`SessStaticOK T` is the pair of static fields of `SessAdv1Spec` / `SessCoin1Spec`:
`Σ ramProgramBits ≤ 2 ^ 55` and `Σ length ≤ 2 ^ 42`.

`compileRedB_sessStaticOK_of` derives it for any `compileRedB B w E EC R rc` from named premises:

* extension-code widths and lengths (`ExtWOp N opW E`, `ExtWC N EC`, `ExtL C E`, `ExtLC C EC`);
* phase-code caps (the conclusion shape of `nativeRC_pcCaps`);
* request bounds `compReq ≤ Qr * compNodes`;
* a per-operator width cap `opW o ≤ Wop` on all three phases;
* node / literal-width sums `≤ Nn` / `≤ Lw`;
* three numeric side conditions.

This file abstracts the body of `compileDynOuterDFRed_codeCaps` (`OuterDFBankedCodeCaps`) and
re-exports public copies of its private helpers `exprOpW_le_mul_nodes`, `compOpW_le_mul_nodes` and
`compilePhase_caps_nodes`.
-/

public section

set_option autoImplicit false

open MainSecurity (OracleRAMTransducer RAMInstr ramProgramBits)
open ReductionDsl (Comp CostedReduction Expr GameCodec Iface Ops Sig Ty bits)

namespace Computational.Proofs.WordRAM.Session.SessStaticOKGeneric

open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes exprNodes fmax wideBits
  wideSum wideSum_append wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtLC ExtWC compLen_le_nodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (ExtL)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps ExtWOp compOpW
  compileComp_genW_op exprOpW)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode compilePhase
  compilePhase_length phaseProg ramProgramBits_le_caps)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.Transducer (mkTransducer)
open OracleComp OracleSpec

/-- 1-stage static premise (`SessAdv1Spec.hProgBits` / `.hProgLen`). -/
@[expose] def SessStaticOK (T : OracleRAMTransducer) : Prop :=
  ramProgramBits T.initP + ramProgramBits T.handleP + ramProgramBits T.finishP ≤ 2 ^ 55 ∧
    T.initP.length + T.handleP.length + T.finishP.length ≤ 2 ^ 42

/-! ## §1 Helpers (public copies of `OuterDFBankedCodeCaps` privates) -/

theorem exprOpW_le_mul_nodes {S : Sig} {O : Ops S} {opW : O.Op → ℕ} {W₀ : ℕ} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      ExprOps (fun o => opW o ≤ W₀) e → exprOpW opW e ≤ W₀ * exprNodes e
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => Nat.zero_le _
  | _, _, .op _ a, h => by
      have ho := h.1
      have ih := exprOpW_le_mul_nodes a h.2
      dsimp only [exprOpW, exprNodes]
      rw [Nat.mul_add, Nat.mul_one]
      omega
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h => by
      have ih := exprOpW_le_mul_nodes a h
      dsimp only [exprOpW, exprNodes]
      rw [Nat.mul_add]
      omega
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h
  | _, _, .eqN a b, h | _, _, .and a b, h | _, _, .pair a b, h
  | _, _, .cons a b, h | _, _, .take a b, h | _, _, .appendL _ a b, h
  | _, _, .findB _ a b, h | _, _, .anyB _ a b, h | _, _, .mapB _ a b, h
  | _, _, .tget a b, h | _, _, .letE a b, h => by
      have iha := exprOpW_le_mul_nodes a h.1
      have ihb := exprOpW_le_mul_nodes b h.2
      dsimp only [exprOpW, exprNodes]
      rw [Nat.mul_add, Nat.mul_add]
      omega
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h
  | _, _, .caseSum a b c, h | _, _, .foldrB _ a b c, h
  | _, _, .tset a b c, h => by
      have iha := exprOpW_le_mul_nodes a h.1
      have ihb := exprOpW_le_mul_nodes b h.2.1
      have ihc := exprOpW_le_mul_nodes c h.2.2
      dsimp only [exprOpW, exprNodes]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
      omega

theorem compOpW_le_mul_nodes {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {opW : O.Op → ℕ} {W₀ : ℕ} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      CompOps (fun o => opW o ≤ W₀) c → compOpW opW c ≤ W₀ * compNodes c
  | _, _, .ret e, h | _, _, .sample _ e, h | _, _, .query _ e, h => by
      have ih := exprOpW_le_mul_nodes e h
      dsimp only [compOpW, compNodes]
      rw [Nat.mul_add]
      omega
  | _, _, .bind c k, h => by
      have ihc := compOpW_le_mul_nodes c h.1
      have ihk := compOpW_le_mul_nodes k h.2
      dsimp only [compOpW, compNodes]
      rw [Nat.mul_add, Nat.mul_add]
      omega
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h
  | _, _, .caseSum b c d, h => by
      have ihb := exprOpW_le_mul_nodes b h.1
      have ihc := compOpW_le_mul_nodes c h.2.1
      have ihd := compOpW_le_mul_nodes d h.2.2
      dsimp only [compOpW, compNodes]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
      omega
  | _, _, .iter _ e body, h | _, _, .findM _ e body, h
  | _, _, .anyM _ e body, h | _, _, .mapM _ e body, h => by
      have ihe := exprOpW_le_mul_nodes e h.1
      have ihb := compOpW_le_mul_nodes body h.2
      dsimp only [compOpW, compNodes]
      rw [Nat.mul_add, Nat.mul_add]
      omega
  | _, _, .consumeFirstM _ l p mk, h => by
      have ihl := exprOpW_le_mul_nodes l h.1
      have ihp := compOpW_le_mul_nodes p h.2.1
      have ihmk := exprOpW_le_mul_nodes mk h.2.2
      dsimp only [compOpW, compNodes]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
      omega
  | _, _, .foldM _ l z f, h => by
      have ihl := exprOpW_le_mul_nodes l h.1
      have ihz := exprOpW_le_mul_nodes z h.2.1
      have ihf := compOpW_le_mul_nodes f h.2.2
      dsimp only [compOpW, compNodes]
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
      omega

theorem compilePhase_caps_nodes {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {N w C : ℕ} {opW : O.Op → ℕ} (E : ExtCode O) (EC : ExtCodeC O I)
    (hN : 15 ≤ N) (hw : w ≤ N) (hC52 : 52 ≤ C) (hEW : ExtWOp N opW E) (hECW : ExtWC N EC)
    (hEL : ExtL C E) (hECL : ExtLC C EC) (pc : PhaseCode) {Γ : List (Ty S)} {t : Ty S}
    (cm : Comp O I Γ t) (ho : ∀ k ∈ pc.offs, k ≤ N) (hd : pc.dst + compReq E EC cm ≤ N)
    (hl : pc.pre.length + compLen E EC cm ≤ N) :
    (compilePhase w E EC pc cm).length ≤ pc.pre.length + pc.suf.length + C * compNodes cm + 1 ∧
      wideSum N (compilePhase w E EC pc cm) ≤
        wideSum N pc.pre + wideSum N pc.suf + compLitW cm + compOpW opW cm := by
  obtain ⟨h1, h2⟩ := compileComp_genW_op E EC hN hw hEW hECW cm pc.offs pc.dst pc.pre.length ho
    hd hl
  have h4 := compLen_le_nodes E EC hC52 hEL hECL cm
  have hh : wideBits N (RAMInstr.halt pc.ptr pc.len) = 0 := by
    have hp : pc.ptr.val < 16 := pc.ptr.isLt
    have hq : pc.len.val < 16 := pc.len.isLt
    unfold wideBits
    exact ite_eq_left (by simp only [fmax]; omega)
  have h0 : wideSum N ([] : List (RAMInstr numRegs)) = 0 := rfl
  refine ⟨by rw [compilePhase_length]; omega, ?_⟩
  simp only [compilePhase, phaseProg, wideSum_append, wideSum_cons, hh, h0]
  omega


/-! ## §2 Generic theorem -/

/-- **Generic `SessStaticOK` for `compileRedB`.** -/
theorem compileRedB_sessStaticOK_of {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    {B w N C cP D Qr Nn Lw Wop : ℕ} {opW : O.Op → ℕ}
    (E : ExtCode O) (EC : ExtCodeC O I) (R : CostedReduction O I G Cd rIn aIn aOut out)
    (rc : RedCode)
    (hN15 : 15 ≤ N) (hNb : 2 ^ 42 + 16 + N < 2 ^ 193) (hwN : w ≤ N) (hC52 : 52 ≤ C)
    (hEW : ExtWOp N opW E) (hECW : ExtWC N EC) (hEL : ExtL C E) (hECL : ExtLC C EC)
    (hpc : ∀ pc ∈ [rc.init, rc.step, rc.fin],
      pc.pre.length + pc.suf.length ≤ cP ∧ wideSum N pc.pre + wideSum N pc.suf ≤ 0 ∧
        ∀ k ∈ pc.offs, k ≤ N)
    (hdst : rc.init.dst ≤ D ∧ rc.step.dst ≤ D ∧ rc.fin.dst ≤ D)
    (hReq : compReq E EC R.init ≤ Qr * compNodes R.init ∧
      compReq E EC R.handle ≤ Qr * compNodes R.handle ∧
      compReq E EC R.finish ≤ Qr * compNodes R.finish)
    (hOps : CompOps (fun o => opW o ≤ Wop) R.init ∧ CompOps (fun o => opW o ≤ Wop) R.handle ∧
      CompOps (fun o => opW o ≤ Wop) R.finish)
    (hNodes : compNodes R.init + compNodes R.handle + compNodes R.finish ≤ Nn)
    (hLit : compLitW R.init + compLitW R.handle + compLitW R.finish ≤ Lw)
    (hNumReq : D + Qr * Nn ≤ N) (hNumLen : cP + C * Nn ≤ N)
    (hNumProg : 3 * (cP + 1) + C * Nn ≤ 2 ^ 42)
    (hNumBits : 28 * (3 * (cP + 1) + C * Nn + 6) * 193 + 5 * (Lw + Wop * Nn) ≤ 2 ^ 55) :
    SessStaticOK (compileRedB B w E EC R rc) := by
  obtain ⟨hi1, hi2, hi3⟩ := hpc rc.init (by simp)
  obtain ⟨hs1, hs2, hs3⟩ := hpc rc.step (by simp)
  obtain ⟨hf1, hf2, hf3⟩ := hpc rc.fin (by simp)
  obtain ⟨hdI, hdS, hdF⟩ := hdst
  obtain ⟨hqI, hqS, hqF⟩ := hReq
  -- node-count monotonicity facts (nonlinear atoms for `omega`)
  have hCsum : C * compNodes R.init + C * compNodes R.handle + C * compNodes R.finish ≤ C * Nn := by
    rw [← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ hNodes
  have hQsum : Qr * compNodes R.init + Qr * compNodes R.handle + Qr * compNodes R.finish ≤
      Qr * Nn := by
    rw [← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ hNodes
  have hWsum : Wop * compNodes R.init + Wop * compNodes R.handle + Wop * compNodes R.finish ≤
      Wop * Nn := by
    rw [← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ hNodes
  have hLI := compLen_le_nodes E EC hC52 hEL hECL R.init
  have hLS := compLen_le_nodes E EC hC52 hEL hECL R.handle
  have hLF := compLen_le_nodes E EC hC52 hEL hECL R.finish
  obtain ⟨ci1, ci2⟩ := compilePhase_caps_nodes E EC hN15 hwN hC52 hEW hECW hEL hECL
    rc.init R.init hi3 (by omega) (by omega)
  obtain ⟨cs1, cs2⟩ := compilePhase_caps_nodes E EC hN15 hwN hC52 hEW hECW hEL hECL
    rc.step R.handle hs3 (by omega) (by omega)
  obtain ⟨cf1, cf2⟩ := compilePhase_caps_nodes E EC hN15 hwN hC52 hEW hECW hEL hECL
    rc.fin R.finish hf3 (by omega) (by omega)
  have hWI := compOpW_le_mul_nodes R.init hOps.1
  have hWS := compOpW_le_mul_nodes R.handle hOps.2.1
  have hWF := compOpW_le_mul_nodes R.finish hOps.2.2
  have hpI : (compilePhase w E EC rc.init R.init).length ≤ cP + C * compNodes R.init + 1 := by
    omega
  have hpS : (compilePhase w E EC rc.step R.handle).length ≤ cP + C * compNodes R.handle + 1 := by
    omega
  have hpF : (compilePhase w E EC rc.fin R.finish).length ≤ cP + C * compNodes R.finish + 1 := by
    omega
  have hbI := ramProgramBits_le_caps hpI
    (show wideSum N (compilePhase w E EC rc.init R.init) ≤
      compLitW R.init + compOpW opW R.init by omega)
  have hbS := ramProgramBits_le_caps hpS
    (show wideSum N (compilePhase w E EC rc.step R.handle) ≤
      compLitW R.handle + compOpW opW R.handle by omega)
  have hbF := ramProgramBits_le_caps hpF
    (show wideSum N (compilePhase w E EC rc.fin R.finish) ≤
      compLitW R.finish + compOpW opW R.finish by omega)
  have hb193 : ∀ L : ℕ, L ≤ 2 ^ 42 → bits (L + numRegs + N) ≤ 193 := fun L hL =>
    bits_le_of_lt_two_pow (by decide) (by dsimp only [numRegs]; omega)
  have hmI := Nat.mul_le_mul_left (28 * (cP + C * compNodes R.init + 1 + 2))
    (hb193 (cP + C * compNodes R.init + 1) (by omega))
  have hmS := Nat.mul_le_mul_left (28 * (cP + C * compNodes R.handle + 1 + 2))
    (hb193 (cP + C * compNodes R.handle + 1) (by omega))
  have hmF := Nat.mul_le_mul_left (28 * (cP + C * compNodes R.finish + 1 + 2))
    (hb193 (cP + C * compNodes R.finish + 1) (by omega))
  refine ⟨?_, ?_⟩
  · dsimp only [compileRedB, mkTransducer]
    linarith
  · dsimp only [compileRedB, mkTransducer]
    omega

end Computational.Proofs.WordRAM.Session.SessStaticOKGeneric
