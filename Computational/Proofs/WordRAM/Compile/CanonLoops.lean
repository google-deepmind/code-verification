/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`LoopCanonOK`, `GenCanonC`, `GenCanonCF`, `CompCanonG` in statements)
public import Computational.Proofs.WordRAM.Compile.CanonQueries
-- proof-setup: allow-public-import (`concreteExtCodeC` in statements)
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.CompConsumeFirst
import Computational.Proofs.WordRAM.Compile.CompFoldM
import Computational.Proofs.WordRAM.Compile.CompIter
import Computational.Proofs.WordRAM.Compile.CompListLoop
import Computational.Proofs.WordRAM.Compile.CompLoop
import Computational.Proofs.WordRAM.Compile.CompLoops
import Computational.Proofs.WordRAM.Compile.CompMapM
import Computational.Proofs.WordRAM.Compile.Compose
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.Templates.Branch
import Computational.Proofs.WordRAM.Compile.Templates.ListAppend
import Computational.Proofs.WordRAM.Compile.Templates.Loop
import Computational.Proofs.WordRAM.Compile.Templates.Scalar
import Computational.Proofs.WordRAM.RamLib.Instr
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscCore

/-!
# Canonical query-buffer loop combinators (`Compile/CanonLoops`, C11B)

Untrusted, proof-side only. Discharges `CanonQueries.LoopCanonOK` for `concreteExtCodeC sc qc`
(at `35 ≤ B`) covering all 6 loop holes (`iter`, `findM`, `anyM`, `foldM`, `mapM`, `consumeFirstM`)
and bundles `concreteLoopCanonOK`, `concreteCompileComp_canonOn_on`, and
`concreteCompileComp_canonAtOn_on`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CanonLoops

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMCfg RAMCond RAMInstr RAMMacros RAMProgram RAMStep
  ramStep ramStepWithin)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty anyML consumeFirstML findML foldML iterM mapML)
open Computational.Proofs.WordRAM.Compile.CanonQueries (CompCanonG GenCanonC GenCanonCF
  LoopCanonOK QueryCodeCanonOn RunCanonFuel RunCanonWhere WireQDom exists_mem_support_of_jSpec_map
  runCanonWhere_branch runCanonWhere_det_seq runCanonWhere_jump runCanonWhere_out
  runCanonWhere_sub_spec wireQDom_bind_iff)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compileComp compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompConsumeFirst (CfmSearchInv codeConsumeFirstM
  cfmCopyInit cfmCopyInit_facts cfmCopyInit_length cfmCopyInit_safe cfmListTime cfmListTime_le
  cfmSearchTime cfm_falseNext cfm_stepPre consumeFirstMLen consumeFirstMReq expr_cost_pos foundFin
  foundSetup foundTail foundTail_length listLoopInit_r4 nfCore nfCore_length)
open Computational.Proofs.WordRAM.Compile.CompFoldM (FoldInv codeFoldM foldMLen foldMReq
  fold_bodyFits fold_init fold_post_step fold_pre_body fold_pre_z fits_foldM wireEval_foldM)
open Computational.Proofs.WordRAM.Compile.CompIter (CompOKG_iter IterInv codeIter fits_iter
  iterDec iterDec_length iterInit iterInit_length iter_bodyPre iter_init iter_step mid_upd wireEval_iter)
open Computational.Proofs.WordRAM.Compile.CompListLoop (ChainAt cntDec cntDec_facts cntDec_length
  cntDec_safe drop_sub_succ listLoopInit listLoopInit_chain listLoopInit_length
  stepCursor stepCursor_chain stepCursor_length valFitsW_of_mem_take)
open Computational.Proofs.WordRAM.Compile.CompLoops (CompOKG_anyM CompOKG_findM LoopMInv codeAnyM
  codeFindM codeLoopM codeLoopM_blocks loopM_bodyIn loopM_bodyPre loopM_init
  loopM_step loopM_time_le loopPost loopPost_length loopPre loopPre_length rN rOne)
open Computational.Proofs.WordRAM.Compile.CompMapM (CompOKG_mapM MapInv MapPreJ codeMapM
  fits_mapM mapMExitCode mapMExitLoad mapMHdrFin mapMInitPre mapMInitPre_length
  mapMLen mapMPostA mapMPostA_length mapMPre mapMPre_length mapMPushTail mapMPushTail_length
  mapMReq mapMRevBody mapM_bodyPre mapM_init mapM_postA mapM_push map_sum_le_add wireEval_mapM)
open Computational.Proofs.WordRAM.Compile.Compose (FramePre.mono_head Mid disc_repr pre_of_mid straight_det)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen GenOK blockAt_cast loopX)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode SampCodeOK
  concreteCompMapCfmCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred FrameDiscipline Slots ValFitsW
  exprFitsW gsupp numRegs regFp regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Prims (execs SafeAll)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.Templates.Branch (framePre_congr iteHead iteHead_facts
  iteHead_length iteHead_safe)
open Computational.Proofs.WordRAM.Compile.Templates.ListAppend (appBody)
open Computational.Proofs.WordRAM.Compile.Templates.Loop (loopCode)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin copyFin_length fits_one pre_fits r2 r3 r4)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere_subset_support)
open Computational.Proofs.WordRAM.RamLib.Instr (condHolds goto)
open Computational.Proofs.WordRAM.RamLib.Run (InR mem_support_ramStep_of_ramStepWithin)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)

/-! ## §0. Closed `QFree` tail-region discharge, straight-line wrappers & `WireQDom` loop lemmas -/

section Helpers

private theorem ramStep_next_pc_le {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : ℕ} {p : RAMProgram r} {c c' : RAMCfg r} {instr : RAMInstr r}
    (hp : p[c.pc]? = some instr)
    (hstep : RAMStep.next c' ∈ support (ramStep (spec := spec) w RAMMacros.none p c)) :
    match instr with
    | .jump t => c'.pc = t
    | .branch _ t => c'.pc = t ∨ c'.pc = c.pc + 1
    | .halt _ _ => False
    | _ => c'.pc = c.pc + 1 := by
  unfold ramStep at hstep; rw [hp] at hstep
  cases instr with
  | const _ _ | bin _ _ _ _ | halt _ _ =>
    dsimp only at hstep; split_ifs at hstep <;> simp at hstep; try (cases hstep; rfl)
  | copy _ _ | load _ _ | store _ _ | jump _ => simp at hstep; cases hstep; rfl
  | branch _ _ =>
    simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hstep
    subst hstep; dsimp only; split_ifs <;> simp
  | rand _ _ =>
    dsimp only at hstep; obtain ⟨v, -, hv⟩ := (mem_support_bind_iff _ _ _).1 hstep
    simp only [support_pure, Set.mem_singleton_iff] at hv
    split_ifs at hv with h
    · cases hv; rfl
  | query ptr len _ _ =>
    dsimp only at hstep; split_ifs at hstep
    · cases hd : BitCodec.decode (α := spec.Domain)
          (MainSecurity.unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
      | none => rw [hd] at hstep; simp at hstep
      | some qr =>
        rw [hd] at hstep; obtain ⟨ans, -, hans⟩ := (mem_support_bind_iff _ _ _).1 hstep
        split_ifs at hans
        · simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hans; subst hans; rfl
        · simp at hans
    · simp at hstep
  | «macro» _ _ _ _ _ => simp [RAMMacros.none] at hstep

/-- Closed non-query instruction predicate on sub-region `[a, b)` inside `[lo, hi)`. -/
@[expose] def ClosedInstr {r : ℕ} (lo hi a b : ℕ) (pc : ℕ) (i : RAMInstr r) : Prop :=
  match i with
  | .query _ _ _ _ => False
  | .jump t => InR a b t ∨ ¬ InR lo hi t
  | .branch _ t => (InR a b t ∨ ¬ InR lo hi t) ∧ (InR a b (pc + 1) ∨ ¬ InR lo hi (pc + 1))
  | .halt _ _ => True
  | _ => InR a b (pc + 1) ∨ ¬ InR lo hi (pc + 1)

theorem runCanonWhere_of_closed {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (P : ∀ q : spec.Domain, spec.Range q → Prop)
    {r : ℕ} (w : ℕ) (qBufOK : ℕ → List Bool → Prop) (p : RAMProgram r)
    {lo hi a : ℕ} (is : List (RAMInstr r)) (hb : BlockAt p a is) (maxTime : ℕ)
    (hClosed : ∀ (k : ℕ) (hk : k < is.length), ClosedInstr lo hi a (a + is.length) (a + k) is[k]) :
    ∀ (c : RAMCfg r), InR a (a + is.length) c.pc → RunCanonWhere spec P w qBufOK p lo hi maxTime c := by
  suffices hfuel : ∀ fuel c, InR a (a + is.length) c.pc → RunCanonFuel spec P w qBufOK p lo hi maxTime fuel c from
    fun c hc f => hfuel f c hc
  intro fuel; induction fuel with
  | zero => intro _ _; trivial
  | succ f ih =>
    intro c hca _
    have hk : c.pc - a < is.length := by simp only [InR] at hca; omega
    have hpc_eq : a + (c.pc - a) = c.pc := by simp only [InR] at hca; omega
    have hp : p[c.pc]? = some is[c.pc - a] := by
      have h1 := hb (c.pc - a) hk; rwa [hpc_eq, List.getElem?_eq_getElem hk] at h1
    have hcl := hpc_eq ▸ hClosed (c.pc - a) hk
    refine ⟨by rw [hp]; cases hins : is[c.pc - a] <;> simp [hins, ClosedInstr] at hcl ⊢, fun st hst => ?_⟩
    cases st with
    | halt _ _ | fault => trivial
    | next c' =>
      have hraw := (mem_support_ramStep_of_ramStepWithin w RAMMacros.none maxTime p c c'
        (supportWhere_subset_support P _ hst)).1
      have hreach : InR a (a + is.length) c'.pc ∨ ¬ InR lo hi c'.pc := by
        cases hins : is[c.pc - a] with
        | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | rand _ _ | «macro» _ _ _ _ _ | jump _ =>
          rw [hins] at hp hcl; have hn := ramStep_next_pc_le hp hraw; dsimp only [ClosedInstr] at hcl hn; rwa [hn]
        | branch _ _ =>
          rw [hins] at hp hcl; have hn := ramStep_next_pc_le hp hraw; dsimp only [ClosedInstr] at hcl hn
          rcases hn with h | h
          · exact h ▸ hcl.1
          · exact h ▸ hcl.2
        | query _ _ _ _ => rw [hins] at hcl; exact hcl.elim
        | halt _ _ => rw [hins] at hp; exact (ramStep_next_pc_le hp hraw).elim
      rcases hreach with hin | hout
      · exact ih c' hin
      · exact runCanonWhere_out spec P w qBufOK p lo hi maxTime c' hout f

private def noCtrl {r : ℕ} : RAMInstr r → Bool
  | .query _ _ _ _ | .jump _ | .branch _ _ => false
  | _ => true

private theorem closedInstr_of_noCtrl {r : ℕ} {lo hi a b pc : ℕ} {i : RAMInstr r}
    (h : noCtrl i = true) (hnext : InR a b (pc + 1) ∨ ¬ InR lo hi (pc + 1)) : ClosedInstr lo hi a b pc i := by
  cases i with
  | query _ _ _ _ | jump _ | branch _ _ => simp [noCtrl] at h
  | halt _ _ => trivial
  | _ => exact hnext

private theorem runCanonWhere_tail_noCtrl {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (P : ∀ q : spec.Domain, spec.Range q → Prop) {r : ℕ} (w : ℕ) (qBufOK : ℕ → List Bool → Prop)
    (p : RAMProgram r) {lo hi a : ℕ} (is : List (RAMInstr r)) (hb : BlockAt p a is) (hhi : hi ≤ a + is.length)
    (hnc : ∀ x ∈ is, noCtrl x = true) (maxTime : ℕ) (c : RAMCfg r) (hpc : c.pc = a) (hne : 0 < is.length) :
    RunCanonWhere spec P w qBufOK p lo hi maxTime c :=
  runCanonWhere_of_closed spec P w qBufOK p is hb maxTime
    (fun k hk => closedInstr_of_noCtrl (hnc _ (List.getElem_mem hk))
      (if hlt : k + 1 < is.length then Or.inl (by simp only [InR]; omega) else Or.inr (by simp only [InR]; omega)))
    c (by simp only [InR]; omega)

private theorem noCtrl_copyFin (src dst : ℕ) : ∀ x ∈ copyFin src dst, noCtrl x = true := fun _ hx => by
  simp only [copyFin, Computational.Proofs.WordRAM.Compile.Prims.loadSlot,
    Computational.Proofs.WordRAM.Compile.Prims.storeSlot, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> rfl

private theorem noCtrl_nfCore (dst : ℕ) : ∀ x ∈ nfCore dst, noCtrl x = true := fun _ hx => by
  simp only [nfCore, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem closed_mapMExitCode {lo hi oE : ℕ} (hhi : hi ≤ oE + 11) :
    ∀ (k : ℕ) (hk : k < (mapMExitCode oE).length),
      ClosedInstr lo hi oE (oE + (mapMExitCode oE).length) (oE + k) (mapMExitCode oE)[k] := fun k hk => by
  have hk11 : k < 11 := by simpa using hk
  have hnext : InR oE (oE + 11) (oE + k + 1) ∨ ¬ InR lo hi (oE + k + 1) :=
    if hlt : k + 1 < 11 then Or.inl (by simp only [InR]; omega) else Or.inr (by simp only [InR]; omega)
  simp only [mapMExitCode, mapMExitLoad, mapMRevBody, mapMHdrFin, List.cons_append, List.nil_append] at hk ⊢
  interval_cases k <;> simp [ClosedInstr, InR] at hnext ⊢ <;> omega

private theorem closed_foundTail {lo hi dst o_ft : ℕ} (hhi : hi ≤ o_ft + 39) :
    ∀ (k : ℕ) (hk : k < (foundTail dst o_ft).length),
      ClosedInstr lo hi o_ft (o_ft + (foundTail dst o_ft).length) (o_ft + k) (foundTail dst o_ft)[k] := by
  have hall : ∀ x ∈ foundTail dst o_ft,
      match x with | .query _ _ _ _ => False | .jump t | .branch _ t => InR o_ft (o_ft + 39) t | _ => True := fun _ hx => by
    simp only [foundTail, loopCode, foundSetup, appBody, foundFin, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
      ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl)) | (rfl | rfl | rfl | rfl | rfl) <;>
      first | trivial | (simp [InR]; try omega)
  intro k hk; have hk39 : k < 39 := by simpa [foundTail_length] using hk
  rw [foundTail_length]
  have hnext : InR o_ft (o_ft + 39) (o_ft + k + 1) ∨ ¬ InR lo hi (o_ft + k + 1) :=
    if hlt : k + 1 < 39 then Or.inl (by simp only [InR]; omega) else Or.inr (by simp only [InR]; omega)
  have hx := hall _ (List.getElem_mem hk)
  generalize (foundTail dst o_ft)[k] = ins at hx ⊢
  cases ins <;> simp only [ClosedInstr] at hx ⊢ <;> first | exact hnext | exact Or.inl hx | exact ⟨Or.inl hx, hnext⟩

private theorem runCanon_straight {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (P : ∀ q : spec.Domain, spec.Range q → Prop) {w : ℕ} {qBufOK : ℕ → List Bool → Prop}
    {p : RAMProgram numRegs} {lo hi o l maxTime : ℕ} (is : List (RAMInstr numRegs))
    (hb : BlockAt p o is) (hl : is.length = l) (hsub : lo ≤ o ∧ o + l ≤ hi)
    (c : RAMCfg numRegs) (hpc : c.pc = o) (hsafe : SafeAll w is c)
    (hcont : (execs is c).pc = o + l → RunCanonWhere spec P w qBufOK p lo hi maxTime (execs is c)) :
    RunCanonWhere spec P w qBufOK p lo hi maxTime c := by
  have hS := straight_det (spec := spec) (w := w) (M := RAMMacros.none) is hb
  rw [hl] at hS
  exact runCanonWhere_det_seq spec P w qBufOK p hsub maxTime hS c hpc hsafe fun hpc' _ => hcont hpc'

private theorem framePre_child1 {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {Γ : List (Ty S)} {ρ : Env Γ} {offs : Slots} {hb dst room t1 T : ℕ} {c : RAMCfg numRegs}
    (hpre : FramePre w enc ρ offs hb dst room T c) (hr : 1 ≤ room) (ht : t1 ≤ T) :
    FramePre w enc ρ offs hb (dst + 1) (room - 1) t1 c :=
  FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) hpre (Mid.refl dst room c) (Nat.zero_le _) (by omega) (by omega)) ht

section QDomLoops

variable {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
  {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}

private theorem wireQDom_findML_iff_anyML {α : Type} (p : α → OracleComp (unifSpec + wireSpec I) Bool) :
    ∀ L : List α, WireQDom I A Q (findML p L) ↔ WireQDom I A Q (anyML p L)
  | [] => Iff.rfl
  | x :: xs => by
    simp only [findML, anyML, wireQDom_bind_iff]
    exact and_congr_right fun _ => forall_congr' fun b => by cases b <;> simp [wireQDom_findML_iff_anyML p xs]

private theorem wireQDom_findML_cons {α : Type} (p : α → OracleComp (unifSpec + wireSpec I) Bool)
    (x : α) (xs : List α) (h : WireQDom I A Q (findML p (x :: xs))) :
    WireQDom I A Q (p x) ∧ (false ∈ gsupp I A (p x) → WireQDom I A Q (findML p xs)) := by
  simp only [findML, wireQDom_bind_iff] at h; exact ⟨h.1, fun hf => by simpa using h.2 false hf⟩

private theorem wireQDom_foldML_cons {α β : Type} (f : α → β → OracleComp (unifSpec + wireSpec I) β)
    (acc : β) (x : α) (xs : List α) (h : WireQDom I A Q (foldML f acc (x :: xs))) :
    WireQDom I A Q (f x acc) ∧ ∀ acc' ∈ gsupp I A (f x acc), WireQDom I A Q (foldML f acc' xs) := by
  simpa only [foldML] using (wireQDom_bind_iff I (f x acc) (fun acc' => foldML f acc' xs)).1 h

private theorem wireQDom_mapML_cons {α β : Type} (f : α → OracleComp (unifSpec + wireSpec I) β)
    (x : α) (xs : List α) (h : WireQDom I A Q (mapML f (x :: xs))) :
    WireQDom I A Q (f x) ∧ ∀ y ∈ gsupp I A (f x), WireQDom I A Q (mapML f xs) := by
  simp only [mapML, wireQDom_bind_iff] at h; exact ⟨h.1, fun y hy => (h.2 y hy).1⟩

private theorem wireQDom_consumeFirstML_cons {α : Type} (p : α → OracleComp (unifSpec + wireSpec I) Bool)
    (mark : α → α) (x : α) (xs : List α) (h : WireQDom I A Q (consumeFirstML p mark (x :: xs))) :
    WireQDom I A Q (p x) ∧ (false ∈ gsupp I A (p x) → WireQDom I A Q (consumeFirstML p mark xs)) := by
  simp only [consumeFirstML, wireQDom_bind_iff] at h
  exact ⟨h.1, fun hf => by have h2 := h.2 false hf; simp only [Bool.false_eq_true, ↓reduceIte] at h2; exact ((wireQDom_bind_iff I _ _).1 h2).1⟩

end QDomLoops

end Helpers

/-! ## §1–§5. Concrete `GenCanonC` loop combinators -/

section Loops

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
  {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {qBufOK : ℕ → List Bool → Prop}
  {w B : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}

/-- **`iter` canon generator (`CompIter.codeIter`).** -/
theorem genCanon_iter {Γ : List (Ty S)} {t : Ty S} (n : ℕ) (e : Expr O Γ t)
    (body : Comp O I (t :: Γ) t) {ge gb : Gen} {le re lb rb : ℕ} {Xe : Env Γ → ℕ}
    {Xb : Env (t :: Γ) → ℕ} (Y : Env Γ → ℕ)
    (hE : GenOK w RAMMacros.none enc B ge le re Xe e)
    (hB : GenCanonC (I := I) P Q qBufOK w enc A B gb lb rb Xb body)
    (hY : ∀ ρ, ∀ k < n, ∀ a ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)), Xb (.cons a ρ) ≤ Y ρ)
    (hB17 : 17 ≤ B) :
    GenCanonC P Q qBufOK w enc A B (codeIter n ge le gb lb) (le + lb + 28)
      (max 3 (max (re + 1) (rb + 3))) (fun ρ => Xe ρ + n * Y ρ) (Comp.iter n e body) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE; obtain ⟨hlB, tb, hbB, okB⟩ := hB
  refine ⟨fun offs dst o => by simp [codeIter, hlE, hlB, copyFin_length]; try omega,
    fun ρ => tE ρ + n * ((B * body.cost + Y ρ) + 17) + 12, fun ρ => ?_, ?_⟩
  · have := hbE ρ
    have hn : n * ((B * body.cost + Y ρ) + 17) ≤ n * (B * body.cost + B) + n * Y ρ := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left n (by omega)
    have key : B * (Comp.iter n e body).cost = B * e.cost + n * (B * body.cost + B) + B := by simp only [Comp.cost]; ring
    beta_reduce; omega
  intro p offs dst room o hr hblk; simp only [codeIter] at hblk
  have hI : BlockAt p (o + le) (iterInit n dst) := by blk_get hblk
  have hbr : p[o + (le + 5)]? = some (.branch (.eq r2 r3) (o + (le + 5) + (lb + 15 + 2))) := by blk_get hblk [iterInit_length]
  have hS : BlockAt p (o + (le + 5) + 1 + lb) (copyFin (dst + 3) (dst + 1) ++ iterDec dst) := by blk_get hblk [iterInit_length]
  have hj : p[o + (le + 5) + (lb + 15) + 1]? = some (.jump (o + (le + 5))) := by blk_get hblk [iterInit_length, copyFin_length, iterDec_length]
  have hF : BlockAt p (o + (le + 5) + (lb + 15 + 2)) (copyFin (dst + 1) dst) := by blk_get hblk [iterInit_length, copyFin_length, iterDec_length]
  let tK : Env Γ → ℕ := fun ρ => B * body.cost + Y ρ
  have htk : ∀ ρ, ∀ j < n, ∀ a ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)), tb (.cons a ρ) ≤ tK ρ :=
    fun ρ j hj a ha => by have := hbB (.cons a ρ); have := hY ρ j hj a ha; dsimp only [tK] at *; omega
  have hEok := okE p offs (dst + 1) (room - 1) o (by omega) (by blk_get hblk)
  have hBp := okB p ((dst + 1) :: offs) (dst + 3) (room - 3) (o + (le + 5) + 1) (by omega) (by blk_get hblk [iterInit_length])
  refine ⟨CompOKG_iter n e body offs dst room o le lb tE tb tK (by omega) htk hEok hI hbr hBp.1 hS hj hF, ?_⟩
  intro ρ hb maxTime c₀ hpc hpre hfits hQ; dsimp only at hpre
  obtain ⟨hn, hfe, hfb⟩ := fits_iter.1 hfits
  obtain ⟨gE, hgE⟩ := hEok ρ hb (spec := wireSpec I)
  let f : t.denote → OracleComp (unifSpec + wireSpec I) t.denote := fun a => wireEval body (.cons a ρ)
  let hi := o + (le + lb + 28)
  refine runCanonWhere_det_seq (wireSpec I) P w qBufOK p ⟨le_rfl, by omega⟩ maxTime hgE c₀
    hpc ⟨framePre_child1 hpre (by omega) (by omega), hfe⟩ fun hpc1 hpostE => ?_
  have hII := iter_init (A := A) f (X := tK ρ + 17) (by omega) (by simp only [tK]; omega) hn hpre hpostE.2.2
  refine runCanon_straight (wireSpec I) P (iterInit n dst) hI (iterInit_length ..) ⟨by omega, by omega⟩ (gE c₀) hpc1 hII.1 fun hpc2 => ?_
  have hLoop : ∀ k s c, c.pc = o + (le + 5) → IterInv w enc A f (e.eval ρ) n hb dst room (tE ρ) (tK ρ + 17) c₀ k s c →
      WireQDom I A Q (iterM f k s) → RunCanonWhere (wireSpec I) P w qBufOK p o hi maxTime c := by
    intro k; induction k with
    | zero =>
      intro s c hpcL ⟨_, _, hr2, hr3, _⟩ _
      refine runCanonWhere_branch (wireSpec I) P w qBufOK p hbr c hpcL ?_
      simp only [show condHolds c (.eq r2 r3) = true by simp [condHolds, hr2, hr3], ↓reduceIte]
      exact runCanonWhere_tail_noCtrl (wireSpec I) P w qBufOK p (copyFin (dst + 1) dst) hF
        (by simp [hi, copyFin_length]; omega) (noCtrl_copyFin _ _) maxTime _ rfl (by simp [copyFin_length])
    | succ k' ih =>
      intro s c hpcL hI1 hQk
      refine runCanonWhere_branch (wireSpec I) P w qBufOK p hbr c hpcL ?_
      simp only [show condHolds c (.eq r2 r3) = false by simp [condHolds, hI1.2.2.1, hI1.2.2.2.1], Bool.false_eq_true, ↓reduceIte]
      have hk := hI1.1; have hQsplit := (wireQDom_bind_iff I (f s) (iterM f k')).1 hQk
      have hfit_s := hfb (n - (k' + 1)) (by omega) s hI1.2.1
      have htb_s := htk ρ (n - (k' + 1)) (by omega) s hI1.2.1
      let c1 := goto c (o + (le + 5) + 1)
      have hI1' : IterInv w enc A f (e.eval ρ) n hb dst room (tE ρ) (tK ρ + 17) c₀ (k' + 1) s c1 := IterInv.data rfl hI1
      have hpreB := iter_bodyPre (X := tK ρ + 17) (tb := tb (.cons s ρ)) (by omega) (by simp only [tK]; omega) (by omega) hpre hI1' hfit_s.1
      obtain ⟨Fb, -, hJb⟩ := hBp.1 (.cons s ρ) hb
      refine runCanonWhere_sub_spec (wireSpec I) P w qBufOK p ⟨by omega, by omega⟩ maxTime
        hJb.toBlockSpec c1 rfl ⟨hpreB, hfit_s.2⟩ (hBp.2 (.cons s ρ) hb maxTime c1 rfl hpreB hfit_s.2 hQsplit.1) fun c2 hpc2 hm _ => ?_
      obtain ⟨s', hs'⟩ := exists_mem_support_of_jSpec_map hm
      obtain ⟨hpc2', -, hdB, hgs'⟩ := hJb.post c1 rfl ⟨hpreB, hfit_s.2⟩ s' c2 hs'
      have hstp := iter_step (A := A) f (X := tK ρ + 17) (by omega) (by simp only [tK]; omega) (by omega) hn hpre hI1' hpreB hdB hgs'
      refine runCanon_straight (wireSpec I) P (copyFin (dst + 3) (dst + 1) ++ iterDec dst) hS
        (show (copyFin (dst + 3) (dst + 1) ++ iterDec dst).length = 15 by simp [copyFin_length, iterDec_length])
        ⟨by omega, by omega⟩ c2 hpc2' hstp.1 fun hpc3 => ?_
      exact runCanonWhere_jump (wireSpec I) P w qBufOK p hj _ (by omega) (ih s' (goto _ (o + (le + 5))) rfl (IterInv.data rfl hstp.2) (hQsplit.2 s' hgs'))
  exact hLoop n (e.eval ρ) _ (by omega) hII.2 (by simpa [f, wireEval_iter] using hQ)

private theorem genCanon_loopM_core (isFind : Bool) {Γ : List (Ty S)} {t : Ty S} (K : ℕ)
    (l : Expr O Γ (.list t)) (q : Comp O I (t :: Γ) .bool)
    {gl gp : Gen} {ll lp rl rp : ℕ} {Xl : Env Γ → ℕ} {Xp : Env (t :: Γ) → ℕ}
    (hL : GenOK w RAMMacros.none enc B gl ll rl Xl l)
    (hQ : GenCanonC (I := I) P Q qBufOK w enc A B gp lp rp Xp q) :
    ∀ {p : RAMProgram numRegs} {offs : Slots} {dst room o : ℕ},
      max 6 (max (rl + 1) (rp + 5)) ≤ room → BlockAt p o (codeLoopM isFind K gl ll gp lp offs dst o) →
      let tl := hL.2.choose; let tq := hQ.2.choose
      ∀ ρ hb maxTime c₀, c₀.pc = o →
        FramePre w enc ρ offs hb dst room (tl ρ + 22 + loopX K (l.eval ρ) (fun x => tq (.cons x ρ) + 26)) c₀ →
        Fits w K ∧ exprFitsW w enc l ρ ∧ (∀ x ∈ (l.eval ρ).take K, compFitsW w enc A q (.cons x ρ)) →
        WireQDom I A Q (findML (fun x => wireEval q (.cons x ρ)) ((l.eval ρ).take K)) →
        RunCanonWhere (wireSpec I) P w qBufOK p o (o + (ll + lp + 47)) maxTime c₀ := by
  intro p offs dst room o hr hblk tl tq ρ hb maxTime c₀ hpc hpre hfits hQf
  have htl_eq : hL.2.choose ρ = tl ρ := rfl
  obtain ⟨bL, bPre, bBr, bQ, bPost, bJmp⟩ := codeLoopM_blocks hL.1 hQ.1 hblk
  have hLok := hL.2.choose_spec.2 p offs (dst + 1) (room - 1) o (by omega) bL
  have hQp := hQ.2.choose_spec.2 p ((dst + 4) :: offs) (dst + 5) (room - 5) (o + (ll + 21) + 1) (by omega) bQ
  obtain ⟨hK, hfl, hfq⟩ := hfits; set L := (l.eval ρ).take K
  let f : t.denote → OracleComp (unifSpec + wireSpec I) Bool := fun x => wireEval q (.cons x ρ)
  let tp0 : t.denote → ℕ := fun x => tq (.cons x ρ)
  let Td := tl ρ + 22 + loopX K (l.eval ρ) (fun x => tq (.cons x ρ) + 26)
  have hTd : tl ρ + (L.map tp0).sum ≤ Td := by
    have hsum : (L.map tp0).sum ≤ (L.map (fun x => tp0 x + 26)).sum := by
      clear hblk bL bPre bBr bQ bPost bJmp hLok hQp hpre hQf
      induction L with | nil => simp | cons y ys ih => simp only [List.map_cons, List.sum_cons]; omega
    show tl ρ + (L.map tp0).sum ≤ tl ρ + 22 + (L.map (fun x => tp0 x + 26)).sum; omega
  have hKL : L.length ≤ K := by simp [L]
  obtain ⟨gL, hgL⟩ := hLok ρ hb (spec := wireSpec I)
  let hi := o + (ll + lp + 47)
  refine runCanonWhere_det_seq (wireSpec I) P w qBufOK p ⟨le_rfl, by omega⟩ maxTime hgL c₀
    hpc ⟨framePre_child1 hpre (by omega) (by rw [htl_eq]; omega), hfl⟩ fun hpc1 hpostL => ?_
  have hInit := loopM_init (A := A) isFind f tp0 (by omega) (by rw [htl_eq]; dsimp only [Td] at hTd ⊢; omega) hK hpre hpostL.2.2
  refine runCanon_straight (wireSpec I) P (loopPre K dst) bPre (loopPre_length ..) ⟨by omega, by omega⟩ (gL c₀) hpc1 hInit.1 fun hpc2 => ?_
  have hLoop : ∀ k s c, c.pc = o + (ll + 21) → LoopMInv w enc A isFind f L tp0 hb dst room (tl ρ) c₀ k s c →
      (s.2 = none → WireQDom I A Q (findML f s.1)) → RunCanonWhere (wireSpec I) P w qBufOK p o hi maxTime c := by
    intro k; induction k with
    | zero =>
      intro s c hpcL hI0 _
      refine runCanonWhere_branch (wireSpec I) P w qBufOK p bBr c hpcL ?_
      have hcnd : condHolds c (.lt rN rOne) = true := by rcases s with ⟨_, _ | _⟩ <;> (obtain ⟨-, -, h1, hrN, -⟩ := hI0; simp [condHolds, hrN, h1])
      simp only [hcnd, ↓reduceIte]; exact runCanonWhere_out (wireSpec I) P w qBufOK p o hi maxTime _ (by simp [InR, goto, hi]; omega)
    | succ k' ih =>
      intro ⟨xs, r⟩ c hpcL hI1 hQs
      refine runCanonWhere_branch (wireSpec I) P w qBufOK p bBr c hpcL ?_
      cases r with
      | some _ =>
        obtain ⟨-, -, h1, hrN, -⟩ := hI1
        simp only [show condHolds c (.lt rN rOne) = true by simp [condHolds, hrN, h1], ↓reduceIte]
        exact runCanonWhere_out (wireSpec I) P w qBufOK p o hi maxTime _ (by simp [InR, goto, hi]; omega)
      | none =>
        cases xs with
        | nil => have := hI1.1; simp at this
        | cons x xs' =>
          have hcnd : condHolds c (.lt rN rOne) = false := by simp [condHolds, hI1.2.2.2.1, hI1.2.2.1]
          simp only [hcnd, Bool.false_eq_true, ↓reduceIte]
          have hI1' : LoopMInv w enc A isFind f L tp0 hb dst room (tl ρ) c₀ (k' + 1) (x :: xs', none) (goto c (o + (ll + 21) + 1)) := LoopMInv.data rfl hI1
          obtain ⟨x', xs'', he, hxL, -⟩ := loopM_bodyIn hI1' hcnd
          simp only [Prod.mk.injEq, List.cons.injEq] at he; obtain ⟨⟨rfl, rfl⟩, -⟩ := he
          have hpreQ := loopM_bodyPre (by omega) hTd hpre hI1' (valFitsW_of_mem_take w enc hpre.2.2.2.2.2.2 hfl hxL)
          have hQsplit := wireQDom_findML_cons I f x xs' (hQs rfl)
          obtain ⟨Fq, -, hJq⟩ := hQp.1 (.cons x ρ) hb
          refine runCanonWhere_sub_spec (wireSpec I) P w qBufOK p ⟨by omega, by omega⟩ maxTime
            hJq.toBlockSpec (goto c (o + (ll + 21) + 1)) rfl ⟨hpreQ, hfq x hxL⟩
            (hQp.2 (.cons x ρ) hb maxTime _ rfl hpreQ (hfq x hxL) hQsplit.1) fun c₂ hpc₂ hm _ => ?_
          obtain ⟨b, hb'⟩ := exists_mem_support_of_jSpec_map hm
          obtain ⟨hpc₂', -, hdQ, hgb⟩ := hJq.post _ rfl ⟨hpreQ, hfq x hxL⟩ b c₂ hb'
          have hstp := loopM_step isFind f tp0 (by omega) hTd hK hKL hpre hI1' hdQ hgb
          refine runCanon_straight (wireSpec I) P (loopPost isFind dst) bPost (loopPost_length ..) ⟨by omega, by omega⟩ c₂ hpc₂' hstp.1 fun hpc₃ => ?_
          exact runCanonWhere_jump (wireSpec I) P w qBufOK p bJmp _ (by omega)
            (ih (xs', if b then some x else none) (goto _ (o + (ll + 21))) rfl (LoopMInv.data rfl hstp.2) fun hn => by
              cases b
              · exact hQsplit.2 hgb
              · simp at hn)
  exact hLoop L.length (L, none) _ (by omega) hInit.2 fun _ => hQf

theorem genCanon_findM {Γ : List (Ty S)} {t : Ty S} (K : ℕ) (l : Expr O Γ (.list t))
    (q : Comp O I (t :: Γ) .bool) {gl gp : Gen} {ll rl lp rp : ℕ}
    {Xl : Env Γ → ℕ} {Xp : Env (t :: Γ) → ℕ}
    (hL : GenOK w RAMMacros.none enc B gl ll rl Xl l)
    (hQ : GenCanonC (I := I) P Q qBufOK w enc A B gp lp rp Xp q) (hB26 : 26 ≤ B) :
    GenCanonC P Q qBufOK w enc A B (codeFindM K gl ll gp lp) (ll + lp + 47)
      (max 6 (max (rl + 1) (rp + 5))) (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ))) (Comp.findM K l q) := by
  let tl := hL.2.choose; let tq := hQ.2.choose; have hLs := hL.2.choose_spec; have hQs := hQ.2.choose_spec
  refine ⟨fun offs dst o => by simp [codeFindM, codeLoopM, hL.1, hQ.1]; try omega,
    fun ρ => tl ρ + 22 + loopX K (l.eval ρ) (fun x => tq (.cons x ρ) + 26),
    fun ρ => loopM_time_le (l.eval ρ) ρ (hLs.1 ρ) (fun x => hQs.1 (.cons x ρ)) hB26, fun p offs dst room o hr hblk => ?_⟩
  obtain ⟨bL, bPre, bBr, bQ, bPost, bJmp⟩ := codeLoopM_blocks hL.1 hQ.1 hblk
  exact ⟨CompOKG_findM K l q offs dst room o ll lp tl tq (by omega) (hLs.2 p offs (dst + 1) (room - 1) o (by omega) bL) bPre bBr
      (hQs.2 p ((dst + 4) :: offs) (dst + 5) (room - 5) (o + (ll + 21) + 1) (by omega) bQ).1 bPost bJmp,
    fun ρ hb maxTime c₀ hpc hpre hfits hQf => genCanon_loopM_core true K l q hL hQ hr hblk ρ hb maxTime c₀ hpc hpre
      (by simpa [compFitsW] using hfits) (by simpa [wireEval] using hQf)⟩

theorem genCanon_anyM {Γ : List (Ty S)} {t : Ty S} (K : ℕ) (l : Expr O Γ (.list t))
    (q : Comp O I (t :: Γ) .bool) {gl gp : Gen} {ll rl lp rp : ℕ}
    {Xl : Env Γ → ℕ} {Xp : Env (t :: Γ) → ℕ}
    (hL : GenOK w RAMMacros.none enc B gl ll rl Xl l)
    (hQ : GenCanonC (I := I) P Q qBufOK w enc A B gp lp rp Xp q) (hB26 : 26 ≤ B) :
    GenCanonC P Q qBufOK w enc A B (codeAnyM K gl ll gp lp) (ll + lp + 47)
      (max 6 (max (rl + 1) (rp + 5))) (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ))) (Comp.anyM K l q) := by
  let tl := hL.2.choose; let tq := hQ.2.choose; have hLs := hL.2.choose_spec; have hQs := hQ.2.choose_spec
  refine ⟨fun offs dst o => by simp [codeAnyM, codeLoopM, hL.1, hQ.1]; try omega,
    fun ρ => tl ρ + 22 + loopX K (l.eval ρ) (fun x => tq (.cons x ρ) + 26),
    fun ρ => loopM_time_le (l.eval ρ) ρ (hLs.1 ρ) (fun x => hQs.1 (.cons x ρ)) hB26, fun p offs dst room o hr hblk => ?_⟩
  obtain ⟨bL, bPre, bBr, bQ, bPost, bJmp⟩ := codeLoopM_blocks hL.1 hQ.1 hblk
  exact ⟨CompOKG_anyM K l q offs dst room o ll lp tl tq (by omega) (hLs.2 p offs (dst + 1) (room - 1) o (by omega) bL) bPre bBr
      (hQs.2 p ((dst + 4) :: offs) (dst + 5) (room - 5) (o + (ll + 21) + 1) (by omega) bQ).1 bPost bJmp,
    fun ρ hb maxTime c₀ hpc hpre hfits hQa => genCanon_loopM_core false K l q hL hQ hr hblk ρ hb maxTime c₀ hpc hpre
      (by simpa [compFitsW] using hfits) ((wireQDom_findML_iff_anyML I _ _).2 (by simpa [wireEval] using hQa))⟩

theorem genCanon_foldM {Γ : List (Ty S)} {t u : Ty S} (K : ℕ) (l : Expr O Γ (.list t))
    (z : Expr O Γ u) (f : Comp O I (t :: u :: Γ) u) {gl gz gf : Gen}
    {ll rl lz rz lf rf : ℕ} {Xl Xz : Env Γ → ℕ} {Xf : Env (t :: u :: Γ) → ℕ} (Y : Env Γ → ℕ)
    (hL : GenOK w RAMMacros.none enc B gl ll rl Xl l)
    (hZ : GenOK w RAMMacros.none enc B gz lz rz Xz z)
    (hF : GenCanonC (I := I) P Q qBufOK w enc A B gf lf rf Xf f)
    (hY : ∀ ρ, ∀ k < K, ∀ x ∈ (l.eval ρ).take K, ∀ acc ∈ gsupp I A
      (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take k)), Xf (.cons x (.cons acc ρ)) ≤ Y ρ)
    (hB26 : 26 ≤ B) :
    GenCanonC P Q qBufOK w enc A B (codeFoldM K gl ll gz lz gf lf) (foldMLen K ll lz lf)
      (foldMReq K rl rz rf) (fun ρ => Xl ρ + Xz ρ + K * Y ρ) (Comp.foldM K l z f) := by
  obtain ⟨hlL, tL, hbL, okL⟩ := hL; obtain ⟨hlZ, tZ, hbZ, okZ⟩ := hZ; obtain ⟨hlF, tf, hbF, okF⟩ := hF
  refine ⟨fun offs dst o => by simp [codeFoldM, foldMLen, hlL, hlZ, hlF, copyFin_length]; omega,
    fun ρ => tL ρ + tZ ρ + ((l.eval ρ).take K).length * ((B * f.cost + Y ρ) + 26) + 22, fun ρ => ?_, ?_⟩
  · have := hbL ρ; have := hbZ ρ
    have h1 := Nat.mul_le_mul_right ((B * f.cost + Y ρ) + 26) (show ((l.eval ρ).take K).length ≤ K by rw [List.length_take]; omega)
    have h2 : K * ((B * f.cost + Y ρ) + 26) ≤ K * (B * f.cost + B) + K * Y ρ := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left K (by omega)
    have key : B * (Comp.foldM K l z f).cost = B * l.cost + B * z.cost + K * (B * f.cost + B) + B := by simp only [Comp.cost]; ring
    beta_reduce; omega
  intro p offs dst room o hr hblk; simp only [foldMReq] at hr; simp only [codeFoldM] at hblk
  have hBI : BlockAt p (o + (ll + lz)) (listLoopInit K (dst + 1) (dst + 3)) := by blk_get hblk
  have hbr : p[o + (ll + lz + 15)]? = some (.branch (.eq r2 r3) (o + (ll + lz + 15) + (11 + lf + 13 + 2))) := by blk_get hblk [listLoopInit_length]
  have hBPre : BlockAt p (o + (ll + lz + 15) + 1) (stepCursor (dst + 1) (dst + 4)) := by blk_get hblk [listLoopInit_length]
  have hBStp : BlockAt p (o + (ll + lz + 15) + 12 + lf) (copyFin (dst + 5) (dst + 2) ++ cntDec (dst + 3)) := by blk_get hblk [listLoopInit_length, stepCursor_length]
  have hjmp : p[o + (ll + lz + 15) + (11 + lf + 13) + 1]? = some (.jump (o + (ll + lz + 15))) := by blk_get hblk [listLoopInit_length, stepCursor_length, copyFin_length, cntDec_length]
  have hBFin : BlockAt p (o + (ll + lz + 15) + (11 + lf + 13 + 2)) (copyFin (dst + 2) dst) := by blk_get hblk [listLoopInit_length, stepCursor_length, copyFin_length, cntDec_length]
  let tK : Env Γ → ℕ := fun ρ => B * f.cost + Y ρ
  have htk : ∀ ρ, ∀ j < K, ∀ x ∈ (l.eval ρ).take K, ∀ acc ∈ gsupp I A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take j)), tf (.cons x (.cons acc ρ)) ≤ tK ρ :=
    fun ρ j hj x hx acc hacc => by have := hbF (.cons x (.cons acc ρ)); have := hY ρ j hj x hx acc hacc; dsimp only [tK] at *; omega
  have hLok := okL p offs (dst + 1) (room - 1) o (by omega) (by blk_get hblk)
  have hZok := okZ p offs (dst + 2) (room - 2) (o + ll) (by omega) (by blk_get hblk)
  have hFp := okF p ((dst + 4) :: (dst + 2) :: offs) (dst + 5) (room - 5) (o + (ll + lz + 15) + 12) (by omega) (by blk_get hblk [listLoopInit_length, stepCursor_length])
  refine ⟨CompFoldM.CompOKG_foldM K l z f offs dst room o ll lz lf tL tZ tf tK (by omega) htk hLok hZok hBI hbr hBPre hFp.1 hBStp hjmp hBFin, ?_⟩
  intro ρ hb maxTime c₀ hpc hpre hfits hQ; dsimp only at hpre
  obtain ⟨hK, hfl, hfz, -⟩ := fits_foldM.1 hfits; set L := (l.eval ρ).take K; have hKL : L.length ≤ K := by simp [L]
  let fsem : t.denote → u.denote → OracleComp (unifSpec + wireSpec I) u.denote := fun x acc => wireEval f (.cons x (.cons acc ρ))
  let hi := o + foldMLen K ll lz lf
  obtain ⟨gL, hgL⟩ := hLok ρ hb (spec := wireSpec I); obtain ⟨gZ, hgZ⟩ := hZok ρ hb (spec := wireSpec I)
  refine runCanonWhere_det_seq (wireSpec I) P w qBufOK p ⟨le_rfl, by simp [foldMLen]; omega⟩ maxTime hgL c₀
    hpc ⟨framePre_child1 hpre (by omega) (by omega), hfl⟩ fun hpc1 hpostL => ?_
  refine runCanonWhere_det_seq (wireSpec I) P w qBufOK p ⟨by omega, by simp [foldMLen]; omega⟩ maxTime hgZ
    (gL c₀) hpc1 ⟨fold_pre_z (tZ := tZ ρ) (by omega) (by omega) hpre hpostL.2.2, hfz⟩ fun hpc2 hpostZ => ?_
  have hFI := fold_init (A := A) fsem (K := K) (X := tK ρ + 26) (by omega) hK (by rw [show (l.eval ρ).take K = L from rfl]; dsimp only [tK]; omega) hpre hpostL.2.2 hpostZ.2.2
  refine runCanon_straight (wireSpec I) P (listLoopInit K (dst + 1) (dst + 3)) hBI (listLoopInit_length ..)
    ⟨by omega, by simp [foldMLen]; omega⟩ (gZ (gL c₀)) (by omega) hFI.1 fun hpc3 => ?_
  have hLoop : ∀ k s c, c.pc = o + (ll + lz + 15) →
      FoldInv w enc A fsem L (z.eval ρ) hb dst room (tL ρ + tZ ρ) (tK ρ + 26) c₀ k s c →
      WireQDom I A Q (foldML fsem s.1 s.2) → RunCanonWhere (wireSpec I) P w qBufOK p o hi maxTime c := by
    intro k; induction k with
    | zero =>
      intro s c hpcL ⟨_, _, _, hr2, hr3, _⟩ _
      refine runCanonWhere_branch (wireSpec I) P w qBufOK p hbr c hpcL ?_
      simp only [show condHolds c (.eq r2 r3) = true by simp [condHolds, hr2, hr3], ↓reduceIte]
      exact runCanonWhere_tail_noCtrl (wireSpec I) P w qBufOK p (copyFin (dst + 2) dst) hBFin
        (by simp [hi, foldMLen, copyFin_length]; omega) (noCtrl_copyFin _ _) maxTime _ rfl (by simp [copyFin_length])
    | succ k' ih =>
      intro ⟨acc, xs⟩ c hpcL hI1 hQk
      refine runCanonWhere_branch (wireSpec I) P w qBufOK p hbr c hpcL ?_
      simp only [show condHolds c (.eq r2 r3) = false by simp [condHolds, hI1.2.2.2.1, hI1.2.2.2.2.1], Bool.false_eq_true, ↓reduceIte]
      cases xs with
      | nil => have hk : k' + 1 ≤ L.length := hI1.1; have hxs : [] = L.drop (L.length - (k' + 1)) := hI1.2.1; have hd := drop_sub_succ L hk; rw [← hxs] at hd; simp at hd
      | cons x xs' =>
        have hI1' : FoldInv w enc A fsem L (z.eval ρ) hb dst room (tL ρ + tZ ρ) (tK ρ + 26) c₀ (k' + 1) (acc, x :: xs') (goto c (o + (ll + lz + 15) + 1)) := FoldInv.data rfl hI1
        obtain ⟨hvx, hvacc, hcf, htf⟩ := fold_bodyFits htk hpre hfits hI1'
        have hPB := fold_pre_body (by omega) (by dsimp only [L, tK]; omega) (by omega) hpre hI1' hvx hvacc (tf_val := tf (.cons x (.cons acc ρ)))
        refine runCanon_straight (wireSpec I) P (stepCursor (dst + 1) (dst + 4)) hBPre (stepCursor_length ..)
          ⟨by omega, by simp [hi, foldMLen]; omega⟩ _ rfl hPB.1 fun hpcS => ?_
        have hQsplit := wireQDom_foldML_cons I fsem acc x xs' hQk
        obtain ⟨Fb, -, hJf⟩ := hFp.1 (.cons x (.cons acc ρ)) hb
        refine runCanonWhere_sub_spec (wireSpec I) P w qBufOK p ⟨by omega, by simp [hi, foldMLen]; omega⟩ maxTime
          hJf.toBlockSpec _ (by omega) ⟨hPB.2.1, hcf⟩ (hFp.2 (.cons x (.cons acc ρ)) hb maxTime _ (by omega) hPB.2.1 hcf hQsplit.1) fun c₂ hpc₂ hm _ => ?_
        obtain ⟨acc', hacc'⟩ := exists_mem_support_of_jSpec_map hm
        obtain ⟨hpc₂', -, hdF, hga⟩ := hJf.post _ (by omega) ⟨hPB.2.1, hcf⟩ acc' c₂ hacc'
        have hstp := fold_post_step (A := A) fsem (K := K) (X := tK ρ + 26) (by omega) hK hKL (by simp only [tK]; omega) (by omega) hpre hI1' hvx hvacc hdF hga
        refine runCanon_straight (wireSpec I) P (copyFin (dst + 5) (dst + 2) ++ cntDec (dst + 3)) hBStp
          (show (copyFin (dst + 5) (dst + 2) ++ cntDec (dst + 3)).length = 13 by simp [copyFin_length, cntDec_length])
          ⟨by omega, by simp [hi, foldMLen]; omega⟩ c₂ hpc₂' hstp.1 fun hpc₃ => ?_
        exact runCanonWhere_jump (wireSpec I) P w qBufOK p hjmp _ (by omega) (ih (acc', xs') (goto _ (o + (ll + lz + 15))) rfl (FoldInv.data rfl hstp.2) (hQsplit.2 acc' hga))
  exact hLoop L.length (z.eval ρ, L) _ (by omega) hFI.2 (by simpa [fsem, L, wireEval_foldM] using hQ)

theorem genCanon_mapM {Γ : List (Ty S)} {t u : Ty S} (K : ℕ) (l : Expr O Γ (.list t))
    (f : Comp O I (t :: Γ) u) {gl gf : Gen} {ll rl lf rf : ℕ} {Xl : Env Γ → ℕ} {Xf : Env (t :: Γ) → ℕ}
    (hL : GenOK w RAMMacros.none enc B gl ll rl Xl l)
    (hF : GenCanonC (I := I) P Q qBufOK w enc A B gf lf rf Xf f) (hB35 : 35 ≤ B) :
    GenCanonC P Q qBufOK w enc A B (codeMapM K gl ll gf lf) (mapMLen K ll lf)
      (mapMReq K rl rf) (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xf (.cons x ρ))) (Comp.mapM K l f) := by
  obtain ⟨hlL, tl, hbL, okL⟩ := hL; obtain ⟨hlF, tf, hbF, okF⟩ := hF
  refine ⟨fun offs dst o => by simp [codeMapM, mapMLen, hlL, hlF]; omega,
    fun ρ => tl ρ + 35 * ((l.eval ρ).take K).length + loopX K (l.eval ρ) (fun x => tf (.cons x ρ)) + 35, fun ρ => ?_, ?_⟩
  · have := hbL ρ
    have hsum := map_sum_le_add (fun x => tf (.cons x ρ)) (fun x => Xf (.cons x ρ)) (B * f.cost) (fun x => hbF (.cons x ρ)) ((l.eval ρ).take K)
    have hmul := Nat.mul_le_mul (show ((l.eval ρ).take K).length ≤ K by rw [List.length_take]; omega) (show B * f.cost + 35 ≤ B * f.cost + B by omega)
    have hmul_eq : ((l.eval ρ).take K).length * (B * f.cost + 35) = ((l.eval ρ).take K).length * (B * f.cost) + 35 * ((l.eval ρ).take K).length := by ring
    have key : B * (Comp.mapM K l f).cost = B * l.cost + K * (B * f.cost + B) + B := by simp only [Comp.cost]; ring
    change tl ρ + 35 * ((l.eval ρ).take K).length + (((l.eval ρ).take K).map (fun x => tf (.cons x ρ))).sum + 35 ≤
      B * (Comp.mapM K l f).cost + (Xl ρ + (((l.eval ρ).take K).map (fun x => Xf (.cons x ρ))).sum); omega
  intro p offs dst room o hr hblk; simp only [mapMReq] at hr; simp only [codeMapM] at hblk
  have h2 : BlockAt p (o + ll) (mapMInitPre K dst) := by blk_get hblk
  have h3 : BlockAt p (o + (ll + 15)) mapMPushTail := by blk_get hblk [mapMInitPre_length]
  have h4 : p[o + (ll + 15) + 8]? = some (.branch (.eq r2 r3) (o + (ll + 15) + (lf + 26))) := by blk_get hblk [mapMInitPre_length, mapMPushTail_length]
  have h5 : BlockAt p (o + (ll + 15) + 9) mapMPre := by blk_get hblk [mapMInitPre_length, mapMPushTail_length]
  have h7 : BlockAt p (o + (ll + 15) + 11 + lf) (mapMPostA dst) := by blk_get hblk [mapMInitPre_length, mapMPushTail_length, mapMPre_length]
  have h8 : p[o + (ll + 15) + 9 + (2 + lf + 14)]? = some (.jump (o + (ll + 15))) := by blk_get hblk [mapMInitPre_length, mapMPushTail_length, mapMPre_length, mapMPostA_length]
  have h9 : BlockAt p (o + (ll + 15) + (lf + 26)) (mapMExitCode (o + (ll + 15) + (lf + 26))) := by blk_get hblk [mapMInitPre_length, mapMPushTail_length, mapMPre_length, mapMPostA_length]
  have hLok := okL p offs dst room o (by omega) (by blk_get hblk)
  have hFp := okF p ((dst + 3) :: offs) (dst + 4) (room - 4) (o + (ll + 15) + 11) (by omega) (by blk_get hblk [mapMInitPre_length, mapMPushTail_length, mapMPre_length])
  refine ⟨CompOKG_mapM K l f offs dst room o ll lf tl tf (by omega) hLok h2 h3 h4 h5 hFp.1 h7 h8 h9, ?_⟩
  intro ρ hb maxTime c₀ hpc hpre hfits hQ; dsimp only at hpre
  set L := (l.eval ρ).take K
  set fM : t.denote → OracleComp (unifSpec + wireSpec I) u.denote := fun x => wireEval f (.cons x ρ)
  set tfM : t.denote → ℕ := fun x => tf (.cons x ρ)
  set Ttot := tl ρ + 35 * L.length + loopX K (l.eval ρ) tfM + 35
  have hTb : tl ρ + (L.map tfM).sum + L.length * 4 + 4 ≤ Ttot := by simp only [Ttot, L, loopX]; omega
  obtain ⟨hK_fit, hfl, -⟩ := fits_mapM.1 hfits
  obtain ⟨gL, hgL⟩ := hLok ρ hb (spec := wireSpec I)
  let oJ := o + (ll + 15); let oE := oJ + (lf + 26); let hi := o + mapMLen K ll lf
  refine runCanonWhere_det_seq (wireSpec I) P w qBufOK p ⟨le_rfl, by simp [mapMLen]; omega⟩ maxTime hgL c₀
    hpc ⟨FramePre.mono_head hpre (by omega), hfl⟩ fun hpc1 hpostL => ?_
  have hMI := mapM_init (A := A) (u := u) fM tfM (by omega) (by omega) hK_fit hpre hpostL.2.2
  refine runCanon_straight (wireSpec I) P (mapMInitPre K dst) h2 (mapMInitPre_length ..) ⟨by omega, by simp [mapMLen]; omega⟩ (gL c₀) hpc1 hMI.1 fun hpc2 => ?_
  have hLoop : ∀ k s c, c.pc = oJ → MapPreJ w enc A fM L tfM hb dst room (tl ρ) c₀ k s c →
      WireQDom I A Q (mapML fM s.2) → RunCanonWhere (wireSpec I) P w qBufOK p o hi maxTime c := by
    intro k; induction k with
    | zero =>
      intro s c hpcJ hPJ _
      have hPush := mapM_push (by omega) (by omega) hpre hPJ
      refine runCanon_straight (wireSpec I) P mapMPushTail h3 mapMPushTail_length ⟨by omega, by simp only [hi, mapMLen]; omega⟩ c hpcJ hPush.1 fun hpcB => ?_
      refine runCanonWhere_branch (wireSpec I) P w qBufOK p h4 _ (by omega) ?_
      obtain ⟨-, -, -, -, -, hr2, hr3, -⟩ := hPush.2
      simp only [show condHolds (execs mapMPushTail c) (.eq r2 r3) = true by simp [condHolds, hr2, hr3], ↓reduceIte]
      exact runCanonWhere_of_closed (wireSpec I) P w qBufOK p (mapMExitCode oE) h9 maxTime
        (closed_mapMExitCode (by simp [oE, oJ, hi, mapMLen]; omega)) _ (by simp [InR, goto, oE, oJ])
    | succ k' ih =>
      intro ⟨acc, xs⟩ c hpcJ hPJ hQm
      have hPush := mapM_push (by omega) (by omega) hpre hPJ
      refine runCanon_straight (wireSpec I) P mapMPushTail h3 mapMPushTail_length ⟨by omega, by simp only [hi, mapMLen]; omega⟩ c hpcJ hPush.1 fun hpcB => ?_
      refine runCanonWhere_branch (wireSpec I) P w qBufOK p h4 _ (by omega) ?_
      obtain ⟨hk, -, hxs, -, -, hr2, hr3, -⟩ := hPush.2
      simp only [show condHolds (execs mapMPushTail c) (.eq r2 r3) = false by simp [condHolds, hr2, hr3], Bool.false_eq_true, ↓reduceIte]
      cases xs with
      | nil => have hd := drop_sub_succ L hk; rw [← hxs] at hd; simp at hd
      | cons x xs' =>
        have hI' : MapInv w enc A fM L tfM hb dst room (tl ρ) c₀ (k' + 1) (acc, x :: xs') (goto (execs mapMPushTail c) (oJ + 9)) := MapInv.data rfl hPush.2
        have hBP := mapM_bodyPre (l := l) (f := f) (by omega) (by have := hTb; dsimp only [Ttot, L, loopX] at this ⊢; omega) hpre hfits hI'
        refine runCanon_straight (wireSpec I) P mapMPre h5 mapMPre_length ⟨by omega, by simp [hi, mapMLen]; omega⟩ _ rfl (CompMapM.mapMPre_safe _) fun hpcF => ?_
        have hQsplit := wireQDom_mapML_cons I fM x xs' hQm
        obtain ⟨Ff, -, hJf⟩ := hFp.1 (.cons x ρ) hb
        refine runCanonWhere_sub_spec (wireSpec I) P w qBufOK p ⟨by omega, by simp [hi, mapMLen]; omega⟩ maxTime
          hJf.toBlockSpec _ (by omega) ⟨hBP.2.2.1, hBP.2.2.2.1⟩ (hFp.2 (.cons x ρ) hb maxTime _ (by omega) hBP.2.2.1 hBP.2.2.2.1 hQsplit.1) fun c₂ hpc₂ hm _ => ?_
        obtain ⟨y, hy⟩ := exists_mem_support_of_jSpec_map hm
        obtain ⟨hpc₂', -, hdF, hgy⟩ := hJf.post _ (by omega) ⟨hBP.2.2.1, hBP.2.2.2.1⟩ y c₂ hy
        have hPA := mapM_postA (u := u) fM (by omega) (by omega) hpre hI' hBP.2.2.2.2.1 hBP.2.2.2.2.2.2.1 hBP.2.2.2.2.2.2.2.1 hBP.2.2.2.2.2.2.2.2 hdF hgy
        refine runCanon_straight (wireSpec I) P (mapMPostA dst) h7 (mapMPostA_length ..) ⟨by omega, by simp [hi, mapMLen]; omega⟩ c₂ hpc₂' hPA.1 fun hpcJ' => ?_
        exact runCanonWhere_jump (wireSpec I) P w qBufOK p h8 _ (by omega) (ih (y :: acc, xs') (goto _ oJ) rfl (MapPreJ.data rfl hPA.2) (hQsplit.2 y hgy))
  exact hLoop L.length ([], L) _ (by omega) hMI.2 (by simpa [fM, L, wireEval_mapM] using hQ)

theorem genCanon_consumeFirstM {Γ : List (Ty S)} {t : Ty S} (K : ℕ) (l : Expr O Γ (.list t))
    (pComp : Comp O I (t :: Γ) .bool) (mk : Expr O (t :: Γ) t)
    {gl gp gm : Gen} {ll rl lp rp lm rm : ℕ} {Xl : Env Γ → ℕ} {Xp Xm : Env (t :: Γ) → ℕ}
    (hL : GenOK w RAMMacros.none enc B gl ll rl Xl l)
    (hP : GenCanonC (I := I) P Q qBufOK w enc A B gp lp rp Xp pComp)
    (hM : GenOK w RAMMacros.none enc B gm lm rm Xm mk) (hB35 : 35 ≤ B) :
    GenCanonC P Q qBufOK w enc A B (codeConsumeFirstM K gl ll gp lp gm lm)
      (consumeFirstMLen K ll lp lm) (consumeFirstMReq K rl rp rm)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ) + Xm (.cons x ρ))) (Comp.consumeFirstM K l pComp mk) := by
  obtain ⟨hlL, tL, hbL, okL⟩ := hL; obtain ⟨hlP, tp, hbP, okP⟩ := hP; obtain ⟨hlM, tm, hbM, okM⟩ := hM
  refine ⟨fun offs dst o => by simp [codeConsumeFirstM, consumeFirstMLen, hlL, hlP, hlM]; omega,
    fun ρ => tL ρ + cfmListTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ)) ((l.eval ρ).take K), fun ρ => ?_, ?_⟩
  · have := hbL ρ
    have h2 := cfmListTime_le K (l.eval ρ) (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ))
      (fun u => Xp (.cons u ρ)) (fun u => Xm (.cons u ρ)) B pComp.cost mk.cost hB35 (expr_cost_pos mk) (fun u _ => ⟨hbP (.cons u ρ), hbM (.cons u ρ)⟩)
    have key : B * (Comp.consumeFirstM K l pComp mk).cost = B * l.cost + K * (B * (pComp.cost + mk.cost + 1)) + B := by simp only [Comp.cost]; ring
    dsimp only [Ty.denote] at h2 ⊢; omega
  intro prog offs dst room o hr hblk; simp only [consumeFirstMReq] at hr; simp only [codeConsumeFirstM] at hblk
  let o_loop := o + ll + 23; let o_nf := o + ll + 47 + lp; let o_found := o + ll + 65 + lp; let o_end := o + (ll + lp + lm + 104)
  have b2 : BlockAt prog (o + ll) (listLoopInit K (dst + 1) (dst + 2)) := by blk_get hblk
  have b3 : prog[o + ll + 15]? = some (.branch (.eq r2 r3) o_nf) := by blk_get hblk [listLoopInit_length]
  have b4 : BlockAt prog (o + ll + 16) cfmCopyInit := by blk_get hblk [listLoopInit_length]
  have b5 : BlockAt prog o_loop (stepCursor (dst + 3) (dst + 5)) := by blk_get hblk [listLoopInit_length, cfmCopyInit_length, o_loop]
  have b7 : BlockAt prog (o + ll + 34 + lp) (iteHead (dst + 5)) := by blk_get hblk [listLoopInit_length, cfmCopyInit_length, stepCursor_length]
  have b8 : prog[o + ll + 38 + lp]? = some (.branch (.lt r3 r2) o_found) := by blk_get hblk [listLoopInit_length, cfmCopyInit_length, stepCursor_length, iteHead_length]
  have b9 : BlockAt prog (o + ll + 39 + lp) (cntDec (dst + 4)) := by blk_get hblk [listLoopInit_length, cfmCopyInit_length, stepCursor_length, iteHead_length]
  have b10 : prog[o + ll + 46 + lp]? = some (.branch (.lt r3 r2) o_loop) := by blk_get hblk [listLoopInit_length, cfmCopyInit_length, stepCursor_length, iteHead_length, cntDec_length]
  have b11 : BlockAt prog o_nf (nfCore dst) := by blk_get hblk [listLoopInit_length, cfmCopyInit_length, stepCursor_length, iteHead_length, cntDec_length, o_nf]
  have b12 : prog[o + ll + 64 + lp]? = some (.jump o_end) := by blk_get hblk [listLoopInit_length, cfmCopyInit_length, stepCursor_length, iteHead_length, cntDec_length, nfCore_length]
  have b14 : BlockAt prog (o_found + lm) (foundTail dst (o_found + lm)) := by blk_get hblk [listLoopInit_length, cfmCopyInit_length, stepCursor_length, iteHead_length, cntDec_length, nfCore_length, o_found]
  have hLok := okL prog offs (dst + 1) (room - 1) o (by omega) (by blk_get hblk)
  have hPp := okP prog ((dst + 5) :: offs) (dst + 6) (room - 6) (o + ll + 34) (by omega) (by blk_get hblk [listLoopInit_length, cfmCopyInit_length, stepCursor_length])
  have hMok := okM prog ((dst + 5) :: offs) (dst + 6) (room - 6) o_found (by omega) (by blk_get hblk [listLoopInit_length, cfmCopyInit_length, stepCursor_length, iteHead_length, cntDec_length, nfCore_length, o_found])
  refine ⟨CompConsumeFirst.CompOKG_consumeFirstM K l pComp mk offs dst room o ll lp lm tL tp tm (by omega) hLok b2 b3 b4 b5 hPp.1 b7 b8 b9 b10 b11 b12 hMok b14, ?_⟩
  intro ρ hb maxTime c₀ hpc hpre hfits hQ; dsimp only at hpre
  set Td := tL ρ + cfmListTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ)) ((l.eval ρ).take K)
  have hNfBlock : BlockAt prog o_nf (nfCore dst ++ [RAMInstr.jump o_end]) := fun k hk => by
    have hk' : k < 18 := by simpa [nfCore_length] using hk
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hk') with hlt | rfl
    · rw [List.getElem?_append_left (by rw [nfCore_length]; exact hlt)]; exact b11 k (by rw [nfCore_length]; exact hlt)
    · rw [List.getElem?_append_right (by rw [nfCore_length]), nfCore_length]
      simpa [o_nf, show o + ll + 47 + lp + 17 = o + ll + 64 + lp by omega, o_end] using b12
  have hRunNf : ∀ c : RAMCfg numRegs, c.pc = o_nf → RunCanonWhere (wireSpec I) P w qBufOK prog o o_end maxTime c := fun c hpcN =>
    runCanonWhere_of_closed (wireSpec I) P w qBufOK prog (nfCore dst ++ [RAMInstr.jump o_end]) hNfBlock maxTime (fun k hk => by
      have hlen : (nfCore dst ++ [RAMInstr.jump o_end]).length = 18 := by simp [nfCore_length]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (by rwa [hlen] at hk)) with hlt | rfl
      · rw [List.getElem_append_left (by simp [nfCore_length]; exact hlt)]
        exact closedInstr_of_noCtrl (noCtrl_nfCore dst _ (List.getElem_mem _)) (Or.inl (by simp [InR, hlen]; omega))
      · rw [List.getElem_append_right (by simp [nfCore_length])]; simp [nfCore_length, ClosedInstr, InR, o_end])
      c (by simp [InR, hpcN, nfCore_length])
  have hRunFt : ∀ c : RAMCfg numRegs, c.pc = o_found + lm → RunCanonWhere (wireSpec I) P w qBufOK prog o o_end maxTime c := fun c hpcFt =>
    runCanonWhere_of_closed (wireSpec I) P w qBufOK prog (foundTail dst (o_found + lm)) b14 maxTime
      (closed_foundTail (by simp [o_found, o_end]; omega)) c (by simp [InR, hpcFt, foundTail_length])
  obtain ⟨hK, hfl, hbody_fits⟩ := hfits
  obtain ⟨gL, hgL⟩ := hLok ρ hb (spec := wireSpec I)
  have hL_ge : 15 ≤ cfmListTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ)) ((l.eval ρ).take K) := by
    cases (l.eval ρ).take K <;> simp [cfmListTime]; omega
  refine runCanonWhere_det_seq (wireSpec I) P w qBufOK prog ⟨le_rfl, by simp only [consumeFirstMLen]; omega⟩ maxTime hgL c₀
    hpc ⟨framePre_child1 hpre (by omega) (by omega), hfl⟩ fun hpc1 hpostL => ?_
  have hm_l : Mid dst room (tL ρ) c₀ (gL c₀) := (Mid.ofDisc hpostL.2.2).widen (by omega) (by omega)
  have hr_l := disc_repr hpostL.2.2
  obtain ⟨hsafe_i, hm_i, hc_L, hs2_i, hr2_i, hr3_i, hfp_i, -, -, -⟩ :=
    listLoopInit_chain (curSlot := dst + 1) (cntSlot := dst + 2) (T := Td) hK (by omega : tL ρ ≤ Td)
      (by omega) (by omega) (by omega) (by omega) (by omega) hpre hm_l hr_l
  refine runCanon_straight (wireSpec I) P (listLoopInit K (dst + 1) (dst + 2)) b2 (listLoopInit_length ..)
    ⟨by omega, by simp only [consumeFirstMLen]; omega⟩ (gL c₀) hpc1 hsafe_i fun hpc2 => ?_
  set c_i := execs (listLoopInit K (dst + 1) (dst + 2)) (gL c₀)
  refine runCanonWhere_branch (wireSpec I) P w qBufOK prog b3 c_i (by omega) ?_
  rcases hLk : (l.eval ρ).take K with _ | ⟨y, xs⟩
  · simp only [show condHolds c_i (.eq r2 r3) = true by simp [condHolds, hr2_i, hr3_i, hLk], ↓reduceIte]; exact hRunNf _ rfl
  · simp only [show condHolds c_i (.eq r2 r3) = false by simp [condHolds, hr2_i, hr3_i, hLk], Bool.false_eq_true, ↓reduceIte]
    set c_cp0 := goto c_i (o + ll + 16)
    have hr4_cp0 : c_cp0.data.regs r4 = c_cp0.data.regs regFp + (dst + 2) := by
      change c_i.data.regs r4 = c_i.data.regs regFp + (dst + 2); rw [hfp_i]; exact listLoopInit_r4 K (dst + 1) (dst + 2) (gL c₀)
    have hP_i := pre_of_mid hpre (hm_i : Mid dst room (tL ρ) c₀ c_cp0) (by omega) le_rfl le_rfl
    have hCpSafe := cfmCopyInit_safe (dst := dst) c_cp0 hr4_cp0 (fits_one hP_i) (by have := (pre_fits hP_i).1 4 (by omega); exact this.2)
    refine runCanon_straight (wireSpec I) P cfmCopyInit b4 cfmCopyInit_length ⟨by omega, by simp only [consumeFirstMLen]; omega⟩ c_cp0 rfl hCpSafe fun hpc3 => ?_
    obtain ⟨cm, cfp, chp⟩ := cfmCopyInit_facts (dst := dst) c_cp0 hr4_cp0
    set c_loop := execs cfmCopyInit c_cp0
    have hfp_cp0 : c_cp0.data.regs regFp = c₀.data.regs regFp := hm_i.1
    have hm_loop : Mid dst room (tL ρ) c₀ c_loop :=
      ⟨cfp.trans hm_i.1, chp ▸ hm_i.2.1, chp ▸ hm_i.2.2.1, fun a ha hw => by
        rw [cm, Function.update_of_ne (by rw [hfp_cp0]; cases hw <;> omega),
          Function.update_of_ne (by rw [hfp_cp0]; cases hw <;> omega)]
        exact hm_i.2.2.2 a ha hw⟩
    have hfit_L : Fits w (y :: xs).length := by have := hr_l.2.2.2.2.1; unfold Fits at this ⊢; rw [← hLk, List.length_take]; omega
    rw [hLk] at hc_L hs2_i hr2_i
    have hInv0 : CfmSearchInv (w := w) (enc := enc) (A := A) pComp mk tp tm ρ offs hb dst room (tL ρ) Td [] y xs c₀ c_loop := by
      have htd_eq : Td = tL ρ + (23 + cfmSearchTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ)) 0 y xs) := by simp [Td, hLk, cfmListTime]
      have hpi_b : c_cp0.data.regs regFp + dst + room ≤ hb := hP_i.2.2.2.1
      refine ⟨hpre, hm_loop, by simp only [List.length_nil]; omega, hfit_L,
        by rw [cm, cfp, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hs2_i,
        by rw [cm, cfp, Function.update_self]; exact hr2_i,
        by rw [cm, cfp, chp, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
           exact ChainAt.update w enc (Or.inl (by omega)) (ChainAt.update w enc (Or.inl (by omega)) hc_L),
        by rw [cm, cfp, chp, Function.update_of_ne (by omega), Function.update_self]
           exact ChainAt.update w enc (Or.inl (by omega)) (ChainAt.update w enc (Or.inl (by omega)) hc_L),
        fun u hu => ⟨valFitsW_of_mem_take w enc hpre.2.2.2.2.2.2 hfl (by rw [hLk]; exact hu), (hbody_fits u (by rw [hLk]; exact hu)).1, (hbody_fits u (by rw [hLk]; exact hu)).2⟩⟩
    let pSem : t.denote → OracleComp (unifSpec + wireSpec I) Bool := fun u => wireEval pComp (.cons u ρ)
    let mark : t.denote → t.denote := fun u => mk.eval (.cons u ρ)
    choose Fp hJp_all using fun u : t.denote => hPp.1 (.cons u ρ) hb
    have hJp : ∀ u : t.denote, _ := fun u => (hJp_all u).2
    have hSearch : ∀ (zs pref : List t.denote) (y0 : t.denote) (s : ℕ) (c : RAMCfg numRegs),
        c.pc = o_loop → CfmSearchInv (w := w) (enc := enc) (A := A) pComp mk tp tm ρ offs hb dst room s Td pref y0 zs c₀ c →
        WireQDom I A Q (consumeFirstML pSem mark (y0 :: zs)) → RunCanonWhere (wireSpec I) P w qBufOK prog o o_end maxTime c := by
      have hStep : ∀ (zs pref : List t.denote) (y0 : t.denote) (s : ℕ) (c : RAMCfg numRegs)
          (hpcL : c.pc = o_loop)
          (hInv : CfmSearchInv (w := w) (enc := enc) (A := A) pComp mk tp tm ρ offs hb dst room s Td pref y0 zs c₀ c)
          (hQz : WireQDom I A Q (consumeFirstML pSem mark (y0 :: zs))),
          (∀ c_p (hb' : some (false, c_p) ∈ support (Fp y0 (execs (stepCursor (dst + 3) (dst + 5)) c))),
            (execs (cntDec (dst + 4)) (goto (execs (iteHead (dst + 5)) c_p) (o + ll + 38 + lp + 1))).data.regs r2 = (y0 :: zs).length - 1 →
            (execs (cntDec (dst + 4)) (goto (execs (iteHead (dst + 5)) c_p) (o + ll + 38 + lp + 1))).data.regs r3 = 0 →
            RunCanonWhere (wireSpec I) P w qBufOK prog o o_end maxTime
              (goto (execs (cntDec (dst + 4)) (goto (execs (iteHead (dst + 5)) c_p) (o + ll + 38 + lp + 1)))
                (if condHolds (execs (cntDec (dst + 4)) (goto (execs (iteHead (dst + 5)) c_p) (o + ll + 38 + lp + 1))) (.lt r3 r2)
                 then o + ll + 23 else o + ll + 46 + lp + 1))) →
          RunCanonWhere (wireSpec I) P w qBufOK prog o o_end maxTime c := by
        intro zs pref y0 s c hpcL hInv hQz hCont
        have ⟨hP0, hm, hs, hfitL', hs2, hs4, hcL, hc_cur, hall⟩ := hInv
        obtain ⟨hvy, hcp_y, hmk_y⟩ := hall y0 (List.mem_cons_self ..)
        obtain ⟨hsafe_sc, hm₁, hry₁, -, hfp₁, -, -, hoth₁⟩ :=
          stepCursor_chain (curSlot := dst + 3) (elemSlot := dst + 5) (T := Td) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hP0 hm hc_cur
        refine runCanon_straight (wireSpec I) P (stepCursor (dst + 3) (dst + 5)) b5 (stepCursor_length ..) ⟨by omega, by omega⟩ c hpcL hsafe_sc fun hpcS => ?_
        have hPre_p := cfm_stepPre (by omega) hpcL hInv
        have hQsplit := wireQDom_consumeFirstML_cons I pSem mark y0 zs hQz
        refine runCanonWhere_sub_spec (wireSpec I) P w qBufOK prog ⟨by omega, by omega⟩ maxTime
          (hJp y0).toBlockSpec _ (by omega) ⟨hPre_p.2.1, hPre_p.2.2⟩
          (hPp.2 (.cons y0 ρ) hb maxTime _ (by omega) hPre_p.2.1 hPre_p.2.2 hQsplit.1) fun c_p hpcP hmP _ => ?_
        obtain ⟨b, hb'⟩ := exists_mem_support_of_jSpec_map hmP
        obtain ⟨hpcP', -, hd_p, hgb⟩ := (hJp y0).post _ (by omega) ⟨hPre_p.2.1, hPre_p.2.2⟩ b c_p hb'
        have hP_p := pre_of_mid hPre_p.2.1 (Mid.ofDisc hd_p) le_rfl le_rfl le_rfl
        have hsafe_ite := iteHead_safe (dst + 5) c_p
          (by have := (pre_fits hP_p).1 0 (by omega); exact this.1) (by have := (pre_fits hP_p).1 0 (by omega); exact this.2)
          (by have := fits_one hP_p; unfold Fits at this ⊢; omega)
        refine runCanon_straight (wireSpec I) P (iteHead (dst + 5)) b7 (iteHead_length ..) ⟨by omega, by omega⟩ c_p (by omega) hsafe_ite fun hpcI => ?_
        obtain ⟨im, ifp, ihp, ir2, ir3⟩ := iteHead_facts (dst + 5) c_p
        have hmem_b : c_p.data.mem (c_p.data.regs regFp + (dst + 6)) = if b then 1 else 0 := disc_repr hd_p
        refine runCanonWhere_branch (wireSpec I) P w qBufOK prog b8 _ (by omega) ?_
        cases b with
        | true =>
          simp only [show condHolds (execs (iteHead (dst + 5)) c_p) (.lt r3 r2) = true by simp [condHolds, ir3, ir2, hmem_b], ↓reduceIte]
          obtain ⟨gM, hgM⟩ := hMok (.cons y0 ρ) hb (spec := wireSpec I)
          have htp_m : s + tp (.cons y0 ρ) + tm (.cons y0 ρ) ≤ Td := by cases zs <;> simp only [cfmSearchTime] at hs <;> omega
          have hm_p := hm₁.trans ((Mid.ofDisc hd_p).widen (by omega) (by omega))
          have hF' := pre_of_mid (dst' := dst + 6) (room' := room - 6) hP0 hm_p (by omega) (by omega) (by omega)
          obtain ⟨hF1, -, hb1, hw1, hbh1, hfit1, henv1⟩ := framePre_congr ifp ihp im hF'
          have hpreM' : FramePre w enc (.cons y0 ρ) ((dst + 5) :: offs) hb (dst + 6) (room - 6) (tm (.cons y0 ρ)) (goto (execs (iteHead (dst + 5)) c_p) o_found) :=
            ⟨⟨by dsimp only [goto]; rw [im, ihp, ifp]; exact hP_p.1.1, hF1⟩,
             fun o' ho' => by
               rcases List.mem_cons.mp ho' with h | h
               · omega
               · have := hP0.2.1 o' h; omega,
             hb1, hw1, hbh1, by unfold Fits at hfit1 ⊢; show (execs (iteHead (dst + 5)) c_p).data.regs regHp + tm (.cons y0 ρ) < 2 ^ w; rw [ihp]; have := hF'.2.2.2.2.2.1; omega, ⟨hvy, henv1⟩⟩
          exact runCanonWhere_det_seq (wireSpec I) P w qBufOK prog ⟨by omega, by omega⟩ maxTime hgM _ rfl ⟨hpreM', hmk_y⟩ fun hpcM _ => hRunFt _ hpcM
        | false =>
          simp only [show condHolds (execs (iteHead (dst + 5)) c_p) (.lt r3 r2) = false by simp [condHolds, ir3, ir2, hmem_b], Bool.false_eq_true, ↓reduceIte]
          have hs4_p : c_p.data.mem (c_p.data.regs regFp + (dst + 4)) = (y0 :: zs).length := by
            have h1 := (Mid.ofDisc hd_p).1
            have hlt4 : (execs (stepCursor (dst + 3) (dst + 5)) c).data.regs regFp + (dst + 4) < (execs (stepCursor (dst + 3) (dst + 5)) c).data.regs regHp := by
              have := hPre_p.2.1.2.2.2.1; have := hPre_p.2.1.2.2.2.2.1; omega
            have h4 := (Mid.ofDisc hd_p).2.2.2 _ hlt4 (Or.inl (by omega))
            rw [h1, h4, hfp₁, hoth₁ _ (by omega) (by omega), hs4]
          have hP_c2' := framePre_congr ifp ihp im (pre_of_mid hP0 (hm₁.trans ((Mid.ofDisc hd_p).widen (by omega) (by omega))) (by cases zs <;> simp only [cfmSearchTime] at hs <;> omega) le_rfl le_rfl)
          have hsafe_dec := cntDec_safe (dst + 4) (goto (execs (iteHead (dst + 5)) c_p) (o + ll + 38 + lp + 1))
            (by have := (pre_fits hP_c2').1 4 (by omega); exact this.1) (by have := (pre_fits hP_c2').1 4 (by omega); exact this.2) (fits_one hP_c2')
            (by change Fits w ((execs (iteHead (dst + 5)) c_p).data.mem ((execs (iteHead (dst + 5)) c_p).data.regs regFp + (dst + 4)))
                rw [im, ifp, hs4_p]; unfold Fits at hfitL' ⊢; simp at hfitL' ⊢; omega)
          refine runCanon_straight (wireSpec I) P (cntDec (dst + 4)) b9 (cntDec_length ..) ⟨by omega, by simp only [o_end]; omega⟩ _ (by simp [goto]; omega) hsafe_dec fun hpcD => ?_
          obtain ⟨-, -, -, dr2, dr3⟩ := cntDec_facts (dst + 4) (goto (execs (iteHead (dst + 5)) c_p) (o + ll + 38 + lp + 1))
          refine runCanonWhere_branch (wireSpec I) P w qBufOK prog b10 _ (by omega) ?_
          exact hCont c_p hb' (by rw [dr2]; change (execs (iteHead (dst + 5)) c_p).data.mem ((execs (iteHead (dst + 5)) c_p).data.regs regFp + (dst + 4)) - 1 = _; rw [im, ifp, hs4_p]) dr3
      intro zs; induction zs with
      | nil =>
        intro pref y0 s c hpcL hInv hQz
        refine hStep [] pref y0 s c hpcL hInv hQz fun c_p _ hdr2 dr3 => ?_
        have hcond : condHolds (execs (cntDec (dst + 4)) (goto (execs (iteHead (dst + 5)) c_p) (o + ll + 38 + lp + 1))) (.lt r3 r2) = false := by
          simp [condHolds, dr3, hdr2]
        rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact hRunNf _ (by simp [goto, o_nf]; omega)
      | cons z zs' ih =>
        intro pref y0 s c hpcL hInv hQz
        refine hStep (z :: zs') pref y0 s c hpcL hInv hQz fun c_p hb' hdr2 dr3 => ?_
        have hQsplit := wireQDom_consumeFirstML_cons I pSem mark y0 (z :: zs') hQz
        have hPre_p := cfm_stepPre (by omega) hpcL hInv
        have hgb := ((hJp y0).post _ hPre_p.1 ⟨hPre_p.2.1, hPre_p.2.2⟩ false c_p hb').2.2.2
        have hcond : condHolds (execs (cntDec (dst + 4)) (goto (execs (iteHead (dst + 5)) c_p) (o + ll + 38 + lp + 1))) (.lt r3 r2) = true := by
          simp [condHolds, dr3, hdr2]
        rw [hcond]; simp only [↓reduceIte]
        have heq_pc : o + ll + 38 + lp + 1 = o_loop + 16 + lp := by simp [o_loop]; omega
        rw [heq_pc]
        have hfn := cfm_falseNext (by omega) (fun u => by simpa [o_loop] using hJp u) hpcL hInv hb'
        exact ih (pref ++ [y0]) z (s + tp (.cons y0 ρ)) _ rfl hfn.2 (hQsplit.2 hgb)
    exact hSearch xs [] y (tL ρ) c_loop (by simp [c_loop, c_cp0, o_loop]) hInv0 (by simpa [pSem, mark, wireEval, hLk] using hQ)

/-! ## §6. Assembled `LoopCanonOK` & top-level `concreteExtCodeC` theorems -/

theorem concreteLoopCanonOK (sc : SampCode I) (qc : QueryCode I) (hB : 35 ≤ B) :
    LoopCanonOK (O := O) P Q qBufOK w enc A B (concreteExtCodeC sc qc) where
  iter_ok n e body _ _ _ _ _ _ _ _ Y he ihb hY := genCanon_iter n e body Y he ihb hY (by omega)
  findM_ok K l p _ _ _ _ _ _ _ _ hl ihp := genCanon_findM K l p hl ihp (by omega)
  anyM_ok K l p _ _ _ _ _ _ _ _ hl ihp := genCanon_anyM K l p hl ihp (by omega)
  mapM_ok K l f _ _ _ _ _ _ _ _ hl ihf := genCanon_mapM K l f hl ihf hB
  consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ hl ihp hmk := genCanon_consumeFirstM K l p mk hl ihp hmk hB
  foldM_ok K l z f _ _ _ _ _ _ _ _ _ _ _ _ Y hl hz ihf hY := genCanon_foldM K l z f Y hl hz ihf hY (by omega)

theorem concreteCompileComp_canonOn_on {Uo : O.Op → Prop} {Uq : I.Tag → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (hE : ExtOKOn Uo w RAMMacros.none enc B E) (hsc : SampCodeOK (O := O) w RAMMacros.none enc A B sc)
    (hqc : QueryCodeCanonOn (O := O) P Q qBufOK w enc A B Uq qc) (hB : 35 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E (concreteExtCodeC sc qc) cm X) (hO : CompOps Uo cm) (hU : QueriesIn Uq cm) :
    GenCanonC P Q qBufOK w enc A B (compileComp w E (concreteExtCodeC sc qc) cm)
      (compLen E (concreteExtCodeC sc qc) cm) (compReq E (concreteExtCodeC sc qc) cm) X cm :=
  CanonQueries.asmCompileComp_canonOn_on E sc qc concreteCompMapCfmCode hE hsc hqc (concreteLoopCanonOK sc qc hB) (by omega) hw hX hO hU

end Loops

end Computational.Proofs.WordRAM.Compile.CanonLoops
