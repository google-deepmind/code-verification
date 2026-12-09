/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.Basic  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.RestrictSupport  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompGen  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.GenOKCAt  -- proof-setup: allow-public-import

/-! # Touched-address sidecar: halt-aware region execution (`runInOrHalt`) and `Comp` contracts -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMStep RAMInstr RAMCond
  ramStep ramInstrPreCost ramStepWithin ramRunWithin)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface)
open RamLib.Run (obind runIn runInK InR runIn_eq_ite runIn_out ramRunWithin_succ ramRunWithin_zero
  mem_support_ramStep_of_ramStepWithin ramInstrPreCost_le_of_next)
open RamLib.Spec (BlockSpec BlockAt)
open RamLib.Instr (goto goto_time condHolds ramStep_jump ramStep_branch)
open Interface (numRegs regHp Slots wireSpec wireEval AnsPred gsupp)
open Prims (exec execs Safe SafeAll ramStep_simple)
open Compose (FramePre.mono_head)
open Spec (FramePre compFitsW)
open SpecG (JSpec CompOKG CompOKG.mono_time CompOKG_ret)
open ExprCompile (Gen ExtCode loopX)
open CompCompile (ExtCodeC GenOKC)
open CompGen (PrimOKC)
open ExtAssembleC (QueryCode)
open Form1.RestrictSupport (supportWhere supportWhere_eq_support_simulateQ supportWhere_subset_support
  supportWhere_mono supportWhere_true supportWhere_pure mem_supportWhere_bind)
open Form1.GenOKCAt (GenOKCF)
open Touched.Basic (TouchedBelow isSimpleAll isSimpleAll_cons InstrsTouchedBelow execs_touchedBelow
  ramStep_simple_unsafe runIn_some_mono_T BlockTouched ExprOKT GenOKT)

local notation "Cfg" => RAMCfg
local notation "Prog" => RAMProgram
local notation "TB" => TouchedBelow
local notation "tGL" => TouchedBelow.goto_left
local notation "tGR" => TouchedBelow.goto_right
local macro "Enc" s:term:max : term => `((b : ($s : Sig).Base) → ($s : Sig).den b → List Bool)
local macro "Pred" sp:term:max : term => `(∀ q : ($sp).Domain, ($sp).Range q → Prop)
local macro "OC" sp:term:max a:term:max : term => `(OracleComp (unifSpec + $sp) $a)

abbrev HaltOrExit (r : Nat) : Type := Cfg r ⊕ (List Bool × Cfg r)
@[expose] def outCfg {r : Nat} : HaltOrExit r → Cfg r | .inl c' => c' | .inr (_, c') => c'
@[expose] def projInl {r : Nat} : Option (HaltOrExit r) → Option (Cfg r) | some (.inl c') => some c' | _ => none

section Core

variable {ι : Type} {spec : OracleSpec ι}

theorem mem_supportWhere_map (P : Pred spec) {α β : Type} (f : α → β) (oa : OC spec α) (y : β) :
    y ∈ supportWhere P (f <$> oa) ↔ ∃ x ∈ supportWhere P oa, f x = y := by
  simp only [supportWhere_eq_support_simulateQ, simulateQ_map, support_map, Set.mem_image]

theorem mem_supportWhere_obind (P : Pred spec) {α β : Type} {x : OC spec (Option α)} {g : α → OC spec (Option β)} {b : β} :
    some b ∈ supportWhere P (obind x g) ↔ ∃ a, some a ∈ supportWhere P x ∧ some b ∈ supportWhere P (g a) := by
  unfold obind; rw [mem_supportWhere_bind]
  exact ⟨fun ⟨o, ho, hb⟩ => by cases o with | none => simp at hb | some a => exact ⟨a, ho, hb⟩, fun ⟨a, ha, hb⟩ => ⟨some a, ha, hb⟩⟩

variable [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}

@[expose] def runInOrHalt (w : Nat) (M : RAMMacros) (p : Prog r) (lo hi T : Nat) (c : Cfg r) :
    OC spec (Option (HaltOrExit r)) :=
  if lo ≤ c.pc ∧ c.pc < hi then
    if c.time < T then
      ramStepWithin w M T p c >>= fun s => match s with
        | .next c' => if c.time < c'.time then runInOrHalt w M p lo hi T c' else pure none
        | .halt out c' => pure (some (.inr (out, c')))
        | .fault => pure none
    else pure none
  else pure (some (.inl c))
termination_by T - c.time
decreasing_by omega

@[expose] def runInOrHaltK (w : Nat) (M : RAMMacros) (p : Prog r) (lo hi T : Nat) (c : Cfg r) :
    RAMStep r → OC spec (Option (HaltOrExit r))
  | .next c' => if c.time < c'.time then runInOrHalt w M p lo hi T c' else pure none
  | .halt out c' => pure (some (.inr (out, c')))
  | .fault => pure none

local notation "rH" => runInOrHalt (spec := spec)
local notation "rHK" => runInOrHaltK (spec := spec)

section BasicRun
variable (w : Nat) (M : RAMMacros) (p : Prog r)
local notation "rH'" => runInOrHalt (spec := spec) w M p

theorem runInOrHalt_out lo hi T (c : Cfg r) (h : ¬ InR lo hi c.pc) :
    rH' lo hi T c = pure (some (.inl c)) := by rw [runInOrHalt, ite_eq_right h]
theorem runInOrHalt_deadline lo hi T (c : Cfg r) (h : InR lo hi c.pc) (hT : ¬ c.time < T) :
    rH' lo hi T c = pure none := by rw [runInOrHalt, ite_eq_left h, ite_eq_right hT]
theorem runInOrHalt_step lo hi T (c : Cfg r) (h : InR lo hi c.pc) (hT : c.time < T) :
    rH' lo hi T c = ramStepWithin w M T p c >>= rHK w M p lo hi T c := by
  rw [runInOrHalt, ite_eq_left h, ite_eq_left hT]; rfl
theorem runInOrHalt_eq_ite lo hi T (c : Cfg r) :
    rH' lo hi T c = if InR lo hi c.pc then
      (if c.time < T then ramStepWithin w M T p c >>= rHK w M p lo hi T c else pure none)
      else pure (some (.inl c)) := by
  split_ifs with h hT
  · exact runInOrHalt_step w M p lo hi T c h hT
  · exact runInOrHalt_deadline w M p lo hi T c h hT
  · exact runInOrHalt_out w M p lo hi T c h

theorem runIn_eq_map_runInOrHalt lo hi T :
    ∀ c : Cfg r, runIn (spec := spec) w M p lo hi T c = projInl <$> rH' lo hi T c := by
  intro c; induction h : T - c.time using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    rw [runIn_eq_ite, runInOrHalt_eq_ite]; split_ifs with hR hT
    · rw [map_bind]; congr 1; funext s; cases s with
      | next c₁ => simp only [runInK, runInOrHaltK]; split_ifs with ht; exact ih (T - c₁.time) (by omega) c₁ rfl; simp [projInl]
      | _ => simp [runInK, runInOrHaltK, projInl]
    · simp [projInl]
    · simp [projInl]

end BasicRun

theorem mem_supportWhere_runInOrHalt_inl_iff (P : Pred spec) w M (p : Prog r) lo hi T (c c' : Cfg r) :
    some (.inl c') ∈ supportWhere P (rH w M p lo hi T c) ↔
      some c' ∈ supportWhere P (runIn (spec := spec) w M p lo hi T c) := by
  rw [runIn_eq_map_runInOrHalt, mem_supportWhere_map]
  exact ⟨fun h => ⟨some (.inl c'), h, rfl⟩,
    fun ⟨o, ho, he⟩ => by rcases o with _ | (c'' | _) <;> simp [projInl] at he; cases he; exact ho⟩

theorem mem_runInOrHalt_inl_iff w M (p : Prog r) lo hi T (c c' : Cfg r) :
    some (.inl c') ∈ support (rH w M p lo hi T c) ↔ some c' ∈ support (runIn (spec := spec) w M p lo hi T c) := by
  rw [← supportWhere_true (rH w M p lo hi T c), ← supportWhere_true (runIn w M p lo hi T c)]
  exact mem_supportWhere_runInOrHalt_inl_iff _ w M p lo hi T c c'

theorem none_mem_supportWhere_runIn_of_inr (P : Pred spec) w M (p : Prog r) lo hi T (c : Cfg r) {oc}
    (h : some (.inr oc) ∈ supportWhere P (rH w M p lo hi T c)) :
    none ∈ supportWhere P (runIn (spec := spec) w M p lo hi T c) := by
  rw [runIn_eq_map_runInOrHalt, mem_supportWhere_map]; exact ⟨some (.inr oc), h, rfl⟩

private theorem ramStepWithin_mono_T (P : Pred spec) w M {T T'} (hTT' : T ≤ T') (p : Prog r) (c : Cfg r) {s : RAMStep r}
    (hne : s ≠ .fault) (hs : s ∈ supportWhere P (ramStepWithin (spec := spec) w M T p c)) :
    s ∈ supportWhere P (ramStepWithin (spec := spec) w M T' p c) := by
  unfold ramStepWithin at hs ⊢; rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at hs; exact absurd hs hne
  · simp only [hp] at hs ⊢; split_ifs at hs with hpre
    · obtain ⟨s0, hs0, hs1⟩ := (mem_supportWhere_bind P).1 hs
      rw [ite_eq_left (by omega : c.time + ramInstrPreCost w M instr c.data.regs ≤ T')]
      cases s0 with
      | fault => simp at hs1; exact absurd hs1 hne
      | next _ | halt _ _ =>
        dsimp only at hs1; split_ifs at hs1 with hc₁
        · simp only [supportWhere_pure, Set.mem_singleton_iff] at hs1; cases hs1
          exact (mem_supportWhere_bind P).2 ⟨_, hs0, by dsimp only; rw [ite_eq_left (by omega)]; simp⟩
        · simp at hs1; exact absurd hs1 hne
    · simp at hs; exact absurd hs hne

theorem runInOrHalt_some_supportWhere_mono_T (P : Pred spec) w M (p : Prog r) lo hi {T T'} (hTT' : T ≤ T') :
    ∀ (c : Cfg r) (res : HaltOrExit r),
      some res ∈ supportWhere P (rH w M p lo hi T c) → some res ∈ supportWhere P (rH w M p lo hi T' c) := by
  intro c; induction h : T - c.time using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    intro res hres; rw [runInOrHalt_eq_ite] at hres; split_ifs at hres with hR hT
    · obtain ⟨s, hs, hk⟩ := (mem_supportWhere_bind P).1 hres
      cases s with
      | next c₁ =>
        simp only [runInOrHaltK] at hk; split_ifs at hk with ht
        · rw [runInOrHalt_step w M p lo hi T' c hR (by omega)]
          exact (mem_supportWhere_bind P).2 ⟨.next c₁, ramStepWithin_mono_T P w M hTT' p c (by simp) hs,
            by simp only [runInOrHaltK, ite_eq_left ht]; exact ih (T - c₁.time) (by omega) c₁ rfl res hk⟩
        · simp at hk
      | halt out c₁ =>
        simp only [runInOrHaltK, supportWhere_pure, Set.mem_singleton_iff, Option.some.injEq] at hk; cases hk
        rw [runInOrHalt_step w M p lo hi T' c hR (by omega)]
        exact (mem_supportWhere_bind P).2 ⟨.halt out c₁, ramStepWithin_mono_T P w M hTT' p c (by simp) hs,
          by simp [runInOrHaltK]⟩
      | fault => simp [runInOrHaltK] at hk
    · simp at hres
    · simp only [supportWhere_pure, Set.mem_singleton_iff, Option.some.injEq] at hres; cases hres
      rw [runInOrHalt_out w M p lo hi T' c hR]; simp

theorem runIn_some_supportWhere_mono_T (P : Pred spec) w M (p : Prog r) lo hi {T T'} (hTT' : T ≤ T') (c c' : Cfg r)
    (hc' : some c' ∈ supportWhere P (runIn (spec := spec) w M p lo hi T c)) :
    some c' ∈ supportWhere P (runIn (spec := spec) w M p lo hi T' c) := by
  rw [← mem_supportWhere_runInOrHalt_inl_iff] at hc' ⊢
  exact runInOrHalt_some_supportWhere_mono_T P w M p lo hi hTT' c (.inl c') hc'

section Steps
variable (w : Nat) (M : RAMMacros) (p : Prog r)
local notation "rH'" => runInOrHalt (spec := spec) w M p

theorem runInOrHalt_sub {lo hi a b} T (hsub : lo ≤ a ∧ b ≤ hi) :
    ∀ c : Cfg r, rH' lo hi T c =
      obind (rH' a b T c) fun res => match res with | .inl c₁ => rH' lo hi T c₁ | .inr oc => pure (some (.inr oc)) := by
  intro c; induction h : T - c.time using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    by_cases hab : InR a b c.pc
    · have hR : InR lo hi c.pc := ⟨by omega, by omega⟩
      by_cases hT : c.time < T
      · rw [runInOrHalt_step w M p lo hi T c hR hT, runInOrHalt_step w M p a b T c hab hT]
        unfold obind; rw [bind_assoc]; congr 1; funext s
        cases s with
        | next c₁ => simp only [runInOrHaltK]; split_ifs with ht; exact ih (T - c₁.time) (by omega) c₁ rfl; simp
        | _ => simp [runInOrHaltK]
      · rw [runInOrHalt_deadline w M p lo hi T c hR hT, runInOrHalt_deadline w M p a b T c hab hT]; simp
    · rw [runInOrHalt_out w M p a b T c hab]; simp

private theorem goto_step {lo hi T} {c : Cfg r} {instr : RAMInstr r} {tgt} (hR : InR lo hi c.pc) (hT : c.time < T)
    (hp : p[c.pc]? = some instr) (hpre : ramInstrPreCost w M instr c.data.regs = 1)
    (hstep : ramStep (spec := spec) w M p c = pure (.next (goto c tgt))) :
    rH' lo hi T c = rH' lo hi T (goto c tgt) := by
  rw [runInOrHalt_step w M p lo hi T c hR hT]; unfold ramStepWithin; rw [hp]; dsimp only
  rw [ite_eq_left (by omega : c.time + ramInstrPreCost w M instr c.data.regs ≤ T), hstep, pure_bind]
  dsimp only; rw [ite_eq_left (by simp [goto]; omega), pure_bind]
  simp only [runInOrHaltK, goto_time, Nat.lt_succ_self, ite_true]

theorem runInOrHalt_jump {lo hi T} {c : Cfg r} {tgt} (hR : InR lo hi c.pc) (hT : c.time < T)
    (hp : p[c.pc]? = some (.jump tgt)) : rH' lo hi T c = rH' lo hi T (goto c tgt) :=
  goto_step w M p hR hT hp (by simp [ramInstrPreCost]) (ramStep_jump w M p c tgt hp)

theorem runInOrHalt_branch {lo hi T} {c : Cfg r} {cnd : RAMCond r} {tgt} (hR : InR lo hi c.pc) (hT : c.time < T)
    (hp : p[c.pc]? = some (.branch cnd tgt)) :
    rH' lo hi T c = rH' lo hi T (goto c (if condHolds c cnd then tgt else c.pc + 1)) :=
  goto_step w M p hR hT hp (by simp [ramInstrPreCost]) (ramStep_branch w M p c cnd tgt hp)

theorem runInOrHalt_simple_tail lo T :
    ∀ (fin : List (RAMInstr r)) o' (c₁ : Cfg r) (res : HaltOrExit r), lo ≤ o' → c₁.pc = o' → BlockAt p o' fin →
      isSimpleAll fin = true → some res ∈ support (rH' lo (o' + fin.length) T c₁) →
      SafeAll w fin c₁ ∧ res = .inl (execs fin c₁)
  | [], o', c₁, res, _, hpc, _, _, hres => by
    rw [List.length_nil, Nat.add_zero, runInOrHalt_out w M p lo o' T c₁ (by simp [InR]; omega)] at hres
    exact ⟨trivial, by simpa using hres⟩
  | i :: is, o', c₁, res, hlo, hpc, hb, hsimp, hres => by
    simp only [isSimpleAll_cons, Bool.and_eq_true] at hsimp
    have hi : p[c₁.pc]? = some i := by rw [hpc]; simpa using hb 0 (by simp)
    have hrest : BlockAt p (o' + 1) is := fun k hk => by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hb (k + 1) (by simp; omega)
    rw [runInOrHalt_eq_ite, ite_eq_left (by simp only [InR, List.length_cons]; omega)] at hres; split_ifs at hres with hT
    · unfold ramStepWithin at hres; rw [hi] at hres; dsimp only at hres; split_ifs at hres with hpre
      · by_cases hs : Safe w i c₁
        · rw [ramStep_simple (spec := spec) w M p c₁ i hi hs, pure_bind] at hres; dsimp only at hres; split_ifs at hres with hpost
          · rw [pure_bind] at hres
            simp only [runInOrHaltK, Prims.exec_time, Nat.lt_succ_self, ite_true,
              show o' + (i :: is).length = (o' + 1) + is.length by simp; omega] at hres
            obtain ⟨hr, hres'⟩ := runInOrHalt_simple_tail lo T is (o' + 1) (exec i c₁) res (by omega) (by simp [hpc]) hrest hsimp.2 hres
            exact ⟨⟨hs, hr⟩, hres'⟩
          · simp [runInOrHaltK] at hres
        · rw [ramStep_simple_unsafe (spec := spec) w M p c₁ i hi hsimp.1 hs, pure_bind] at hres; simp [runInOrHaltK] at hres
      · simp [runInOrHaltK] at hres
    · simp at hres

end Steps

theorem ramInstrPreCost_pos w M (i : RAMInstr r) regs : 1 ≤ ramInstrPreCost w M i regs := by
  cases i <;> (simp [ramInstrPreCost]; try omega)

theorem ramStepWithin_ge_maxTime w M maxTime (p : Prog r) (c : Cfg r) (h : ¬ c.time < maxTime) :
    ramStepWithin (spec := spec) w M maxTime p c = pure .fault := by
  unfold ramStepWithin; rcases p[c.pc]? with _ | instr
  · rfl
  · exact ite_eq_right (by have := ramInstrPreCost_pos w M instr c.data.regs; omega)

theorem mem_ramRunWithin_split_runInOrHalt (P : Pred spec) w M (p : Prog r) lo hi maxTime :
    ∀ (c : Cfg r) F, maxTime - c.time ≤ F →
      ∀ {out c_end}, some (out, c_end) ∈ supportWhere P (ramRunWithin (spec := spec) w M p maxTime F c) →
      some (.inr (out, c_end)) ∈ supportWhere P (rH w M p lo hi maxTime c) ∨
        ∃ c' F', maxTime - c'.time ≤ F' ∧ some (.inl c') ∈ supportWhere P (rH w M p lo hi maxTime c) ∧
          some (out, c_end) ∈ supportWhere P (ramRunWithin (spec := spec) w M p maxTime F' c') := by
  intro c F; induction F generalizing c with
  | zero => intro _ _ _ hm; rw [ramRunWithin_zero] at hm; simp at hm
  | succ F' ih =>
    intro hF out c_end hm; by_cases hR : InR lo hi c.pc
    · by_cases hT : c.time < maxTime
      · rw [ramRunWithin_succ] at hm; obtain ⟨s, hs, hk⟩ := (mem_supportWhere_bind P).1 hm
        cases s with
        | next c₁ =>
          obtain ⟨hst, _⟩ := mem_support_ramStep_of_ramStepWithin w M maxTime p c c₁ (supportWhere_subset_support P _ hs)
          have hlt : c.time < c₁.time := by
            rcases hp : p[c.pc]? with _ | instr; simp [ramStep, hp] at hst
            have := ramInstrPreCost_le_of_next w M p hp hst; have := ramInstrPreCost_pos w M instr c.data.regs; omega
          have hstep := runInOrHalt_step (spec := spec) w M p lo hi maxTime c hR hT
          rcases ih c₁ (by omega) hk with hinr | ⟨c', F'', hF'', hinl, hcont⟩
          · exact Or.inl (hstep ▸ (mem_supportWhere_bind P).2 ⟨.next c₁, hs, by simp only [runInOrHaltK, ite_eq_left hlt]; exact hinr⟩)
          · exact Or.inr ⟨c', F'', hF'', hstep ▸ (mem_supportWhere_bind P).2 ⟨.next c₁, hs, by simp only [runInOrHaltK, ite_eq_left hlt]; exact hinl⟩, hcont⟩
        | halt out₁ c₁ =>
          simp only [supportWhere_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hk; obtain ⟨rfl, rfl⟩ := hk
          exact Or.inl (runInOrHalt_step (spec := spec) w M p lo hi maxTime c hR hT ▸
            (mem_supportWhere_bind P).2 ⟨.halt out c_end, hs, by simp [runInOrHaltK]⟩)
        | fault => simp at hk
      · rw [ramRunWithin_succ, ramStepWithin_ge_maxTime w M maxTime p c hT, pure_bind] at hm; simp at hm
    · exact Or.inr ⟨c, F' + 1, hF, by rw [runInOrHalt_out w M p lo hi maxTime c hR]; simp, hm⟩

@[expose] def RunHaltTouchedWhere (P : Pred spec) (w : Nat) (M : RAMMacros) (p : Prog r) (lo hi : Nat)
    (Pre : Cfg r → Prop) (B : Cfg r → Nat) : Prop :=
  ∀ (Td : Nat) (c : Cfg r) (res : HaltOrExit r), Pre c → some res ∈ supportWhere P (rH w M p lo hi Td c) → TB (B c) c (outCfg res)
abbrev BlockHaltTouchedWhere (P : Pred spec) (w : Nat) (M : RAMMacros) (p : Prog r) (o len : Nat)
    (Pre : Cfg r → Prop) (B : Cfg r → Nat) : Prop :=
  RunHaltTouchedWhere (spec := spec) P w M p o (o + len) (fun c => c.pc = o ∧ Pre c) B
@[expose] def BlockExitsHaltTouchedWhere (P : Pred spec) (w : Nat) (M : RAMMacros) (p : Prog r) (o len : Nat)
    (Pre : Cfg r → Prop) (B : Cfg r → Nat) : Prop :=
  ∀ (Td : Nat) (c : Cfg r) (res : HaltOrExit r), c.pc = o → Pre c → some res ∈ supportWhere P (rH w M p o (o + len) Td c) →
    (∀ c', res = .inl c' → c'.pc = o + len) ∧ TB (B c) c (outCfg res)

section HaltCombinators

variable {P P' : Pred spec} {w lo hi o len t la lb le lt tA Td B0 : Nat} {M : RAMMacros} {p : Prog r}
  {Pre Pre₁ Pre₂ Pre' PreA PreA' PreB PreT PreE : Cfg r → Prop} {Post PostA : Cfg r → Cfg r → Prop}
  {B B₁ B₂ BA BB BT BE : Cfg r → Nat} {f fA : Cfg r → OC spec (Option (Cfg r))} {g : Cfg r → Cfg r}

local notation "RHT" => RunHaltTouchedWhere (spec := spec)
local notation "BHT" => BlockHaltTouchedWhere (spec := spec)
local notation "BEHT" => BlockExitsHaltTouchedWhere (spec := spec)
local notation "BS" => BlockSpec (spec := spec) w M p
local notation "JS" => JSpec (spec := spec) w M p
local macro "sw" a:term:max b:term:max t:term:max c:term:max : term => `(supportWhere P (rH w M p $a $b $t $c))

theorem BlockExitsHaltTouchedWhere.toBlockHaltTouchedWhere (h : BEHT P w M p o len Pre B) : BHT P w M p o len Pre B :=
  fun Td c res hc hres => (h Td c res hc.1 hc.2 hres).2
theorem BlockExitsHaltTouchedWhere.mono (h : BEHT P w M p o len Pre₁ B₁) (hPre : ∀ c, c.pc = o → Pre₂ c → Pre₁ c)
    (hB : ∀ c, c.pc = o → Pre₂ c → B₁ c ≤ B₂ c) : BEHT P w M p o len Pre₂ B₂ :=
  fun Td c res hpc hc hres => let ⟨h1, h2⟩ := h Td c res hpc (hPre c hpc hc) hres; ⟨h1, h2.mono (hB c hpc hc)⟩
theorem BlockExitsHaltTouchedWhere.mono_P (hPP : ∀ q a, P' q a → P q a) (h : BEHT P w M p o len Pre B) :
    BEHT P' w M p o len Pre B := fun Td c res hpc hc hres => h Td c res hpc hc (supportWhere_mono hPP _ hres)
theorem RunHaltTouchedWhere.mono (h : RHT P w M p lo hi Pre₁ B₁) (hPre : ∀ c, Pre₂ c → Pre₁ c)
    (hB : ∀ c, Pre₂ c → B₁ c ≤ B₂ c) : RHT P w M p lo hi Pre₂ B₂ :=
  fun Td c res hc hres => (h Td c res (hPre c hc) hres).mono (hB c hc)
theorem RunHaltTouchedWhere.mono_P (hPP : ∀ q a, P' q a → P q a) (h : RHT P w M p lo hi Pre B) :
    RHT P' w M p lo hi Pre B := fun Td c res hc hres => h Td c res hc (supportWhere_mono hPP _ hres)
theorem BlockHaltTouchedWhere.mono (h : BHT P w M p o len Pre₁ B₁) (hPre : ∀ c, c.pc = o → Pre₂ c → Pre₁ c)
    (hB : ∀ c, c.pc = o → Pre₂ c → B₁ c ≤ B₂ c) : BHT P w M p o len Pre₂ B₂ :=
  RunHaltTouchedWhere.mono h (fun c hc => ⟨hc.1, hPre c hc.1 hc.2⟩) (fun c hc => hB c hc.1 hc.2)
theorem BlockHaltTouchedWhere.mono_P (hPP : ∀ q a, P' q a → P q a) (h : BHT P w M p o len Pre B) :
    BHT P' w M p o len Pre B := RunHaltTouchedWhere.mono_P hPP h

theorem inl_of_blockSpec {c c₁ : Cfg r} (hS : BS o len Pre Post t f) (hc : c.pc = o ∧ Pre c)
    (hr : some (.inl c₁) ∈ sw o (o + len) Td c) : some c₁ ∈ supportWhere P (f c) ∧ c₁.pc = o + len ∧ Post c c₁ := by
  have h1 := runIn_some_supportWhere_mono_T P w M p o (o + len) (le_max_left Td (c.time + t)) c c₁
    ((mem_supportWhere_runInOrHalt_inl_iff P w M p o (o + len) Td c c₁).1 hr)
  rw [hS.run c hc _ (le_max_right Td (c.time + t))] at h1
  obtain ⟨⟨hpc₁, hp⟩, -⟩ := hS.post c hc c₁ (supportWhere_subset_support P _ h1); exact ⟨h1, hpc₁, hp⟩

theorem inl_of_jspec {σ : Type} {Post : Cfg r → σ → Cfg r → Prop} {F : Cfg r → OC spec (Option (σ × Cfg r))} {c c₁ : Cfg r}
    (hJ : JS o len Pre Post t F) (hpc : c.pc = o) (hpre : Pre c) (hr : some (.inl c₁) ∈ sw o (o + len) Td c) :
    ∃ s', some (s', c₁) ∈ support (F c) ∧ c₁.pc = o + len ∧ Post c s' c₁ := by
  have h1 := runIn_some_mono_T w M p o (o + len) (le_max_left Td (c.time + t)) c c₁
    (supportWhere_subset_support P _ ((mem_supportWhere_runInOrHalt_inl_iff P w M p o (o + len) Td c c₁).1 hr))
  rw [hJ.run c hpc hpre _ (le_max_right _ _), support_map] at h1
  obtain ⟨_ | ⟨s', c₁'⟩, ho', he⟩ := h1; cases he
  obtain rfl := Option.some.inj he; obtain ⟨hpc₁, -, hp⟩ := hJ.post c hpc hpre s' c₁' ho'; exact ⟨s', ho', hpc₁, hp⟩

theorem sub_exits {a b} {c : Cfg r} {res : HaltOrExit r} (hsub : lo ≤ a ∧ b ≤ hi) (hres : some res ∈ sw lo hi Td c)
    (hT : ∀ r₁, some r₁ ∈ sw a b Td c → TB B0 c (outCfg r₁))
    (hC : ∀ c₁, some (.inl c₁) ∈ sw a b Td c → TB B0 c c₁ → some res ∈ sw lo hi Td c₁ →
      (∀ c', res = .inl c' → c'.pc = hi) ∧ TB B0 c (outCfg res)) :
    (∀ c', res = .inl c' → c'.pc = hi) ∧ TB B0 c (outCfg res) := by
  rw [runInOrHalt_sub (spec := spec) w M p (a := a) (b := b) Td hsub c] at hres
  obtain ⟨r₁, hr₁, hcont⟩ := (mem_supportWhere_obind P).1 hres; have t1 := hT r₁ hr₁
  cases r₁ with
  | inr _ => simp only [supportWhere_pure, Set.mem_singleton_iff, Option.some.injEq] at hcont; cases hcont; exact ⟨fun _ h => (nomatch h), t1⟩
  | inl c₁ => exact hC c₁ hr₁ t1 hcont

theorem out_exits {c₀ c₁ : Cfg r} {res : HaltOrExit r} (hpc : c₁.pc = hi) (ht : TB B0 c₀ c₁)
    (hres : some res ∈ sw lo hi Td c₁) : (∀ c', res = .inl c' → c'.pc = hi) ∧ TB B0 c₀ (outCfg res) := by
  rw [runInOrHalt_out w M p lo hi Td c₁ (by simp only [InR]; omega)] at hres
  simp only [supportWhere_pure, Set.mem_singleton_iff, Option.some.injEq] at hres; cases hres
  exact ⟨fun _ h => by cases h; exact hpc, ht⟩

theorem branch_elim {c : Cfg r} {res : HaltOrExit r} {cnd : RAMCond r} {tgt} (hR : InR lo hi c.pc)
    (hbr : p[c.pc]? = some (.branch cnd tgt)) (hres : some res ∈ sw lo hi Td c) :
    some res ∈ sw lo hi Td (goto c (if condHolds c cnd then tgt else c.pc + 1)) := by
  by_cases hTd : c.time < Td; rwa [runInOrHalt_branch w M p hR hTd hbr] at hres
  rw [runInOrHalt_deadline w M p lo hi Td c hR hTd] at hres; simp at hres

theorem jump_elim {c : Cfg r} {res : HaltOrExit r} {tgt} (hR : InR lo hi c.pc)
    (hj : p[c.pc]? = some (.jump tgt)) (hres : some res ∈ sw lo hi Td c) :
    some res ∈ sw lo hi Td (goto c tgt) := by
  by_cases hTd : c.time < Td; rwa [runInOrHalt_jump w M p hR hTd hj] at hres
  rw [runInOrHalt_deadline w M p lo hi Td c hR hTd] at hres; simp at hres

theorem blockExitsHaltTouchedWhere_of_det (hSpec : BS o len Pre' Post t (fun c => pure (some (g c))))
    (hT : BlockTouched (spec := spec) w M p o len Pre B) (hPre : ∀ c, c.pc = o → Pre c → Pre' c) :
    BEHT P w M p o len Pre B := fun Td c res hpc hc hres => by
  have hpre' := hPre c hpc hc
  cases res with
  | inl c' =>
    have ⟨_, hpc', _⟩ := inl_of_blockSpec hSpec ⟨hpc, hpre'⟩ hres
    exact ⟨fun _ h => by cases h; exact hpc',
      hT Td c c' ⟨hpc, hc⟩ (supportWhere_subset_support P _ ((mem_supportWhere_runInOrHalt_inl_iff P w M p o (o + len) Td c c').1 hres))⟩
  | inr oc =>
    have hnone := none_mem_supportWhere_runIn_of_inr P w M p o (o + len) _ c
      (runInOrHalt_some_supportWhere_mono_T P w M p o (o + len) (le_max_left Td (c.time + t)) c (.inr oc) hres)
    rw [hSpec.run c ⟨hpc, hpre'⟩ _ (le_max_right Td (c.time + t))] at hnone; simp at hnone

theorem simple_blockExitsHaltTouchedWhere (is : List (RAMInstr r)) (hb : BlockAt p o is) (hsimp : isSimpleAll is = true)
    (htch : ∀ c, c.pc = o → Pre c → InstrsTouchedBelow (B c) is c) : BEHT P w M p o is.length Pre B := fun Td c res hpc hc hres => by
  obtain ⟨-, rfl⟩ := runInOrHalt_simple_tail w M p o Td is o c res le_rfl hpc hb hsimp (supportWhere_subset_support P _ hres)
  exact ⟨fun _ h => by cases h; simp [hpc], execs_touchedBelow (htch c hpc hc)⟩

theorem simple_blockHaltTouchedWhere (is : List (RAMInstr r)) (hb : BlockAt p o is) (hsimp : isSimpleAll is = true)
    (htch : ∀ c, c.pc = o → Pre c → InstrsTouchedBelow (B c) is c) : BHT P w M p o is.length Pre B :=
  (simple_blockExitsHaltTouchedWhere is hb hsimp htch).toBlockHaltTouchedWhere

theorem blockExitsHaltTouchedWhere_seq (hSA : BS o la PreA' PostA tA fA) (hTA : BHT P w M p o la PreA BA)
    (hTB : BEHT P w M p (o + la) lb PreB BB) (hPreA : ∀ c, c.pc = o → PreA c → PreA' c) (hBA : ∀ c, c.pc = o → PreA c → BA c ≤ B c)
    (hmid : ∀ c c₁, c.pc = o → PreA c → c₁.pc = o + la → some c₁ ∈ supportWhere P (fA c) → PostA c c₁ → PreB c₁ ∧ BB c₁ ≤ B c) :
    BEHT P w M p o (la + lb) PreA B := fun Td c res hpc hc hres =>
  sub_exits ⟨le_rfl, by omega⟩ hres (fun r₁ hr₁ => (hTA Td c r₁ ⟨hpc, hc⟩ hr₁).mono (hBA c hpc hc)) fun c₁ hr₁ t1 hcont => by
    obtain ⟨hc₁_f, hpc₁, hpA⟩ := inl_of_blockSpec hSA ⟨hpc, hPreA c hpc hc⟩ hr₁
    obtain ⟨hpreB, hBB⟩ := hmid c c₁ hpc hc hpc₁ hc₁_f hpA
    exact (sub_exits (B0 := B c) ⟨by omega, by omega⟩ hcont (fun r₂ hr₂ => (hTB Td c₁ r₂ hpc₁ hpreB hr₂).2.mono hBB)
      fun c₂ hr₂ t2 hcont₂ => out_exits (by have := (hTB Td c₁ (.inl c₂) hpc₁ hpreB hr₂).1 c₂ rfl; omega) t2 hcont₂).imp id (t1.trans ·)

theorem blockHaltTouchedWhere_seq (hSA : BS o la PreA' PostA tA fA) (hTA : BHT P w M p o la PreA BA)
    (hTB : BEHT P w M p (o + la) lb PreB BB) (hPreA : ∀ c, c.pc = o → PreA c → PreA' c) (hBA : ∀ c, c.pc = o → PreA c → BA c ≤ B c)
    (hmid : ∀ c c₁, c.pc = o → PreA c → c₁.pc = o + la → some c₁ ∈ supportWhere P (fA c) → PostA c c₁ → PreB c₁ ∧ BB c₁ ≤ B c) :
    BHT P w M p o (la + lb) PreA B := (blockExitsHaltTouchedWhere_seq hSA hTA hTB hPreA hBA hmid).toBlockHaltTouchedWhere

theorem blockExitsHaltTouchedWhere_ite (cnd : RAMCond r) (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt)))) (hT : BEHT P w M p (o + le + 2) lt PreT BT)
    (hE : BEHT P w M p (o + 1) le PreE BE)
    (hPT : ∀ c, c.pc = o → Pre c → condHolds c cnd = true → PreT (goto c (o + le + 2)) ∧ BT (goto c (o + le + 2)) ≤ B c)
    (hPE : ∀ c, c.pc = o → Pre c → condHolds c cnd = false → PreE (goto c (o + 1)) ∧ BE (goto c (o + 1)) ≤ B c) :
    BEHT P w M p o (le + 2 + lt) Pre B := fun Td c res hpc hc hres => by
  have h1 := branch_elim (by simp only [InR]; omega) (by rwa [hpc]) hres
  cases hcnd : condHolds c cnd
  · simp only [hcnd, Bool.false_eq_true, ↓reduceIte, hpc] at h1; obtain ⟨hpreE, hBE⟩ := hPE c hpc hc hcnd
    exact (sub_exits (B0 := B c) ⟨by omega, by omega⟩ h1 (fun r₁ hr₁ => (hE Td _ r₁ rfl hpreE hr₁).2.mono hBE)
      fun c₁ hr₁ t1 hcont => out_exits rfl (tGR.2 t1)
        (jump_elim (by have := (hE Td _ (.inl c₁) rfl hpreE hr₁).1 c₁ rfl; simp only [InR]; omega)
          (by rw [(hE Td _ (.inl c₁) rfl hpreE hr₁).1 c₁ rfl]; exact hj) hcont)).imp id (tGL.1 ·)
  · simp only [hcnd, ↓reduceIte] at h1; obtain ⟨hpreT, hBT⟩ := hPT c hpc hc hcnd
    exact (sub_exits (B0 := B c) ⟨by omega, by omega⟩ h1 (fun r₁ hr₁ => (hT Td _ r₁ rfl hpreT hr₁).2.mono hBT)
      fun c₁ hr₁ t1 hcont => out_exits (by have := (hT Td _ (.inl c₁) rfl hpreT hr₁).1 c₁ rfl; omega) t1 hcont).imp id (tGL.1 ·)

theorem blockExitsHaltTouchedWhere_midLoop {σ : Type} {lP K : Nat} (cnd : RAMCond r) {PreJ Inv : Nat → σ → Cfg r → Prop}
    {s0 : Cfg r → σ} {gP : Cfg r → Cfg r} {tB : Nat → Nat} {FB : σ → Cfg r → OC spec (Option (σ × Cfg r))} {B : Nat}
    (hP_spec : ∀ k s, BS o lP (PreJ k s) (fun c c' => c' = gP c ∧ Inv k s c') lP (fun c => pure (some (gP c))))
    (hP_tch : ∀ k s, BlockTouched (spec := spec) w M p o lP (PreJ k s) (fun _ => B))
    (hbr : p[o + lP]? = some (.branch cnd (o + (lP + lb + 2)))) (hjmp : p[o + lP + 1 + lb]? = some (.jump o))
    (hPreData : ∀ k s c c', c.data = c'.data → PreJ k s c → PreJ k s c')
    (hInvData : ∀ k s c c', c.data = c'.data → Inv k s c → Inv k s c')
    (h0 : ∀ s c, Inv 0 s c → condHolds c cnd = true)
    (hB_spec : ∀ k s, JS (o + lP + 1) lb (fun c => Inv (k + 1) s c ∧ condHolds c cnd = false) (fun _ s' c' => PreJ k s' c') (tB k) (FB s))
    (hB_tch : ∀ k s, BHT P w M p (o + lP + 1) lb (fun c => Inv (k + 1) s c ∧ condHolds c cnd = false) (fun _ => B)) :
    BEHT P w M p o (lP + lb + 2) (fun c => PreJ K (s0 c) c) (fun _ => B) := by
  suffices hcore : ∀ k s Td (c : Cfg r) res, c.pc = o → PreJ k s c → some res ∈ sw o (o + (lP + lb + 2)) Td c →
      (∀ c', res = .inl c' → c'.pc = o + (lP + lb + 2)) ∧ TB B c (outCfg res) from
    fun Td c res hpc hc hres => hcore K (s0 c) Td c res hpc hc hres
  have runP := fun k s Td c res (hpc : c.pc = o) (hPre : PreJ k s c) (hres : some res ∈ sw o (o + (lP + lb + 2)) Td c)
      (hK : ∀ cP, cP.pc = o + lP → Inv k s cP → TB B c cP → some res ∈ sw o (o + (lP + lb + 2)) Td cP →
        (∀ c', res = .inl c' → c'.pc = o + (lP + lb + 2)) ∧ TB B c (outCfg res)) =>
    sub_exits (B0 := B) ⟨le_rfl, by omega⟩ hres
      (fun rP hrP => (blockExitsHaltTouchedWhere_of_det (P := P) (hP_spec k s) (hP_tch k s) (fun _ _ h => h) Td c rP hpc hPre hrP).2)
      fun cP hrP tP hcontP => let ⟨_, hpcP, _, hI⟩ := inl_of_blockSpec (hP_spec k s) ⟨hpc, hPre⟩ hrP; hK cP hpcP hI tP hcontP
  intro k; induction k with
  | zero =>
    intro s Td c res hpc hPre hres
    refine runP 0 s Td c res hpc hPre hres fun cP hpcP hI tP hcontP => ?_
    have h1 := branch_elim (by simp only [InR]; omega) (by rwa [hpcP]) hcontP
    rw [h0 s cP hI] at h1; exact out_exits rfl (tGR.2 tP) (by simpa using h1)
  | succ k ih =>
    intro s Td c res hpc hPre hres
    refine runP (k + 1) s Td c res hpc hPre hres fun cP hpcP hI tP hcontP => ?_
    have h1 := branch_elim (by simp only [InR]; omega) (by rwa [hpcP]) hcontP
    cases hcnd : condHolds cP cnd
    · simp only [hcnd, Bool.false_eq_true, ↓reduceIte, hpcP] at h1
      have hpreB : Inv (k + 1) s (goto cP (o + lP + 1)) ∧ condHolds (goto cP (o + lP + 1)) cnd = false :=
        ⟨hInvData _ _ cP _ rfl hI, by cases cnd <;> exact hcnd⟩
      exact (sub_exits (B0 := B) ⟨by omega, by omega⟩ h1 (fun rB hrB => hB_tch k s Td _ rB ⟨rfl, hpreB⟩ hrB)
        fun c₁ hrB tB1 hcontB => by
          obtain ⟨s', _, hpc₁, hPreJk⟩ := inl_of_jspec (hB_spec k s) rfl hpreB hrB
          obtain ⟨hex₂, t2⟩ := ih s' Td (goto c₁ o) res rfl (hPreData _ _ c₁ _ rfl hPreJk)
            (jump_elim (by simp only [InR]; omega) (by rw [show c₁.pc = o + lP + 1 + lb by omega]; exact hjmp) hcontB)
          exact ⟨hex₂, tB1.trans (tGL.1 t2)⟩).imp id (fun t => tP.trans (tGL.1 t))
    · simp only [hcnd, ↓reduceIte] at h1; exact out_exits rfl (tGR.2 tP) h1

theorem blockExitsHaltTouchedWhere_loop {σ : Type} {K : Nat} (cnd : RAMCond r) {Inv : Nat → σ → Cfg r → Prop}
    {s0 : Cfg r → σ} {tB : Nat → Nat} {FB : σ → Cfg r → OC spec (Option (σ × Cfg r))} {B : Nat}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2))) (hjmp : p[o + lb + 1]? = some (.jump o))
    (hInvData : ∀ k s c c', c.data = c'.data → Inv k s c → Inv k s c') (h0 : ∀ s c, Inv 0 s c → condHolds c cnd = true)
    (hB_spec : ∀ k s, JS (o + 1) lb (fun c => Inv (k + 1) s c ∧ condHolds c cnd = false) (fun _ s' c' => Inv k s' c') (tB k) (FB s))
    (hB_tch : ∀ k s, BHT P w M p (o + 1) lb (fun c => Inv (k + 1) s c ∧ condHolds c cnd = false) (fun _ => B)) :
    BEHT P w M p o (lb + 2) (fun c => Inv K (s0 c) c) (fun _ => B) := by
  simpa using blockExitsHaltTouchedWhere_midLoop (lP := 0) (K := K) (gP := id) (PreJ := Inv) (Inv := Inv)
    (s0 := s0) (tB := tB) (FB := FB) (B := B) cnd
    (fun _ _ => ⟨fun c _ T _ => runIn_out w M p o (o + 0) T c (by simp only [InR]; omega),
      fun _ hc _ h => by simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at h; subst h; exact ⟨⟨by omega, rfl, hc.2⟩, le_rfl⟩⟩)
    (fun _ _ _ c _ _ h => by rw [runIn_out w M p o (o + 0) _ c (by simp only [InR]; omega)] at h; simp at h; cases h; exact TouchedBelow.refl B c)
    (by simpa [Nat.add_assoc] using hbr) (by convert hjmp using 2; omega) hInvData hInvData h0 (by simpa using hB_spec) (by simpa using hB_tch)

end HaltCombinators
end Core

local macro "WPred" i:term:max : term => `(∀ q : (wireSpec $i).Domain, (wireSpec $i).Range q → Prop)

section CompHaltContracts

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)] [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

@[expose] def CompHaltTouchedWhere (P : WPred I) (w : Nat) (M : RAMMacros) (enc : Enc S) (A : AnsPred I)
    {Γ : List (Ty S)} {t : Ty S} (p : Prog numRegs) (o len : Nat) (cm : Comp O I Γ t) (offs : Slots) (dst room : Nat)
    (time : Env Γ → Nat) : Prop :=
  ∀ (ρ : Env Γ) (hb : Nat), BlockHaltTouchedWhere (spec := wireSpec I) P w M p o len
    (fun c => FramePre w enc ρ offs hb dst room (time ρ) c ∧ compFitsW w enc A cm ρ) (fun c => c.data.regs regHp + time ρ)

@[expose] def CompOKGHT (P : WPred I) (w : Nat) (M : RAMMacros) (enc : Enc S) (A : AnsPred I)
    {Γ : List (Ty S)} {t : Ty S} (p : Prog numRegs) (o len : Nat) (cm : Comp O I Γ t) (offs : Slots) (dst room : Nat)
    (time : Env Γ → Nat) : Prop :=
  CompOKG w M enc A p o len cm offs dst room time ∧ CompHaltTouchedWhere P w M enc A p o len cm offs dst room time

@[expose] def GenCFHaltTouchedWhere (P : WPred I) (w : Nat) (M : RAMMacros) (enc : Enc S) (A : AnsPred I)
    {Γ : List (Ty S)} {t : Ty S} (g : Gen) (len req : Nat) (F : Env Γ → Nat) (cm : Comp O I Γ t) : Prop :=
  ∃ time : Env Γ → Nat, (∀ ρ, time ρ ≤ F ρ) ∧
    ∀ (p : Prog numRegs) (offs : Slots) (dst room o : Nat), req ≤ room → BlockAt p o (g offs dst o) →
      CompHaltTouchedWhere P w M enc A p o len cm offs dst room time

@[expose] def GenOKCFHT (P : WPred I) (w : Nat) (M : RAMMacros) (enc : Enc S) (A : AnsPred I)
    {Γ : List (Ty S)} {t : Ty S} (g : Gen) (len req : Nat) (F : Env Γ → Nat) (cm : Comp O I Γ t) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧ ∃ time : Env Γ → Nat, (∀ ρ, time ρ ≤ F ρ) ∧
    ∀ (p : Prog numRegs) (offs : Slots) (dst room o : Nat), req ≤ room → BlockAt p o (g offs dst o) →
      CompOKGHT P w M enc A p o len cm offs dst room time

abbrev GenOKCHT (P : WPred I) (w : Nat) (M : RAMMacros) (enc : Enc S) (A : AnsPred I) (B : Nat) {Γ : List (Ty S)} {t : Ty S}
    (g : Gen) (len req : Nat) (X : Env Γ → Nat) (cm : Comp O I Γ t) : Prop :=
  GenOKCFHT P w M enc A g len req (fun ρ => B * cm.cost + X ρ) cm

abbrev GenCHaltTouchedWhere (P : WPred I) (w : Nat) (M : RAMMacros) (enc : Enc S) (A : AnsPred I) (B : Nat)
    {Γ : List (Ty S)} {t : Ty S} (g : Gen) (len req : Nat) (X : Env Γ → Nat) (cm : Comp O I Γ t) : Prop :=
  GenCFHaltTouchedWhere P w M enc A g len req (fun ρ => B * cm.cost + X ρ) cm

@[expose] def PrimOKCHT (P : WPred I) (w : Nat) (M : RAMMacros) (enc : Enc S) (A : AnsPred I) (g : Gen) (len req : Nat)
    {d u : Ty S} (cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u) (Y : d.denote → Nat) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧ ∀ Δ : List (Ty S), ∃ time : Env (d :: Δ) → Nat,
    (∀ x ρ, time (.cons x ρ) ≤ Y x) ∧
    ∀ (p : Prog numRegs) (offs : Slots) (dst room o : Nat), req ≤ room → BlockAt p o (g offs dst o) →
      CompOKGHT P w M enc A p o len (cmP Δ) offs dst room time

@[expose] def QueryCodeOKOnHT (P : WPred I) (w : Nat) (M : RAMMacros) (enc : Enc S) (A : AnsPred I) (B : Nat)
    (U : I.Tag → Prop) (qc : QueryCode I) : Prop :=
  ∀ g, U g → PrimOKCHT (O := O) P w M enc A (qc.gQ g) (qc.lQ g) (qc.rQ g)
    (fun _ => Comp.query g (.var .zero)) (fun x => B * I.qCost g + qc.XQ g x)

section ContractLemmas

variable {P P' : WPred I} {w : Nat} {M : RAMMacros} {enc : Enc S} {A : AnsPred I}
  {p : Prog numRegs} {Γ : List (Ty S)} {t : Ty S} {o len req B : Nat}
  {cm cm₁ cm₂ : Comp O I Γ t} {offs : Slots} {dst room : Nat} {time time' : Env Γ → Nat}
  {g : Gen} {F F' X X' : Env Γ → Nat}

local macro "CHT" Q:term:max c:term:max tm:term:max : term => `(CompHaltTouchedWhere $Q w M enc A p o len $c offs dst room $tm)
local macro "OKH" Q:term:max c:term:max tm:term:max : term => `(CompOKGHT $Q w M enc A p o len $c offs dst room $tm)
local macro "GCF" Q:term:max f:term:max : term => `(GenOKCFHT $Q w M enc A g len req $f cm)
local macro "GCH" Q:term:max x:term:max : term => `(GenOKCHT $Q w M enc A B g len req $x cm)

theorem CompHaltTouchedWhere.mono_time (h : CHT P cm time) (ht : ∀ ρ, time ρ ≤ time' ρ) : CHT P cm time' :=
  fun ρ hb => (h ρ hb).mono (fun _ _ hc => ⟨FramePre.mono_head hc.1 (ht ρ), hc.2⟩) (fun _ _ _ => by have := ht ρ; omega)
theorem CompHaltTouchedWhere.mono_P (hPP : ∀ q a, P' q a → P q a) (h : CHT P cm time) : CHT P' cm time :=
  fun ρ hb => (h ρ hb).mono_P hPP
theorem CompOKGHT.mono_time (h : OKH P cm time) (ht : ∀ ρ, time ρ ≤ time' ρ) : OKH P cm time' :=
  ⟨CompOKG.mono_time h.1 ht, h.2.mono_time ht⟩
theorem CompOKGHT.mono_P (hPP : ∀ q a, P' q a → P q a) (h : OKH P cm time) : OKH P' cm time :=
  ⟨h.1, h.2.mono_P hPP⟩

theorem CompOKGHT.blockExits (h : OKH P cm time) ρ hb :
    BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p o len
      (fun c => FramePre w enc ρ offs hb dst room (time ρ) c ∧ compFitsW w enc A cm ρ)
      (fun c => c.data.regs regHp + time ρ) := by
  obtain ⟨_, -, hJ⟩ := h.1 ρ hb
  exact fun Td c res hpc hc hres =>
    ⟨fun c' hr => by subst hr; exact (inl_of_blockSpec hJ.toBlockSpec ⟨hpc, hc⟩ hres).2.1, h.2 ρ hb Td c res ⟨hpc, hc⟩ hres⟩

theorem CompOKGHT_ret (P : WPred I) (e : Expr O Γ t) (h : ExprOKT w M enc p o len e offs dst room time) :
    OKH P (.ret e : Comp O I Γ t) time :=
  ⟨CompOKG_ret e h.1, fun ρ hb => let ⟨_, hg⟩ := h.1 ρ hb (spec := wireSpec I)
    (blockExitsHaltTouchedWhere_of_det hg (h.2 ρ hb (spec := wireSpec I)) (fun _ _ hc => hc)).toBlockHaltTouchedWhere⟩

theorem CompOKGHT.congr (h : OKH P cm₁ time) (hW : ∀ ρ, wireEval cm₁ ρ = wireEval cm₂ ρ)
    (hfit : ∀ ρ, Interface.EnvFitsW w enc ρ → compFitsW w enc A cm₂ ρ → compFitsW w enc A cm₁ ρ) : OKH P cm₂ time :=
  ⟨CompGen.CompOKG.congr h.1 hW hfit, fun ρ hb => (h.2 ρ hb).mono (fun _ _ hc => ⟨hc.1, hfit ρ hc.1.2.2.2.2.2.2 hc.2⟩) (fun _ _ _ => le_rfl)⟩

theorem GenOKCFHT.toGenOKCF (h : GCF P F) : GenOKCF w M enc A g len req F cm :=
  let ⟨hl, time, hb, ok⟩ := h; ⟨hl, time, hb, fun p offs dst room o hr hblk => (ok p offs dst room o hr hblk).1⟩
theorem GenOKCHT.toGenOKC (h : GCH P X) : GenOKC w M enc A B g len req X cm := h.toGenOKCF
theorem GenOKCFHT.mono (h : GCF P F) (hF : ∀ ρ, F ρ ≤ F' ρ) : GCF P F' :=
  let ⟨hl, time, hb, ok⟩ := h; ⟨hl, time, fun ρ => (hb ρ).trans (hF ρ), ok⟩
theorem GenOKCFHT.mono_P (hPP : ∀ q a, P' q a → P q a) (h : GCF P F) : GCF P' F :=
  let ⟨hl, time, hb, ok⟩ := h; ⟨hl, time, hb, fun p offs dst room o hr hblk => (ok p offs dst room o hr hblk).mono_P hPP⟩
theorem GenOKCHT.mono_X (h : GCH P X) (hX : ∀ ρ, X ρ ≤ X' ρ) : GCH P X' :=
  GenOKCFHT.mono h (fun ρ => by have := hX ρ; omega)

theorem GenOKCHT.of_genOKC (hOK : GenOKC w M enc A B g len req X cm) (hT : GenCHaltTouchedWhere P w M enc A B g len req X cm) :
    GCH P X :=
  let ⟨hlen, t₁, hb₁, ok₁⟩ := hOK; let ⟨t₂, hb₂, ok₂⟩ := hT
  ⟨hlen, fun ρ => max (t₁ ρ) (t₂ ρ), fun ρ => max_le (hb₁ ρ) (hb₂ ρ), fun p offs dst room o hr hblk =>
    ⟨CompOKG.mono_time (ok₁ p offs dst room o hr hblk) (fun _ => le_max_left _ _),
     (ok₂ p offs dst room o hr hblk).mono_time (fun _ => le_max_right _ _)⟩⟩

variable {d u : Ty S} {cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u} {Y Y' : d.denote → Nat}
local macro "POKH" Q:term:max y:term:max : term => `(PrimOKCHT $Q w M enc A g len req cmP $y)

theorem PrimOKCHT.toPrimOKC (h : POKH P Y) : PrimOKC w M enc A g len req cmP Y :=
  ⟨h.1, fun Δ => let ⟨time, hb, ok⟩ := h.2 Δ; ⟨time, hb, fun p offs dst room o hr hblk => (ok p offs dst room o hr hblk).1⟩⟩
theorem PrimOKCHT.mono_time (h : POKH P Y) (hY : ∀ x, Y x ≤ Y' x) : POKH P Y' :=
  ⟨h.1, fun Δ => let ⟨time, hb, ok⟩ := h.2 Δ; ⟨time, fun x ρ => (hb x ρ).trans (hY x), ok⟩⟩
theorem PrimOKCHT.mono_P (hPP : ∀ q a, P' q a → P q a) (h : POKH P Y) : POKH P' Y :=
  ⟨h.1, fun Δ => let ⟨time, hb, ok⟩ := h.2 Δ; ⟨time, hb, fun p offs dst room o hr hblk => (ok p offs dst room o hr hblk).mono_P hPP⟩⟩
theorem PrimOKCHT.of_primOKC (hOK : PrimOKC w M enc A g len req cmP Y)
    (hT : ∀ Δ : List (Ty S), ∃ time : Env (d :: Δ) → Nat, (∀ x ρ, time (.cons x ρ) ≤ Y x) ∧
      ∀ (p : Prog numRegs) offs dst room o, req ≤ room → BlockAt p o (g offs dst o) →
        CompHaltTouchedWhere P w M enc A p o len (cmP Δ) offs dst room time) : POKH P Y :=
  ⟨hOK.1, fun Δ => let ⟨t₁, hb₁, ok₁⟩ := hOK.2 Δ; let ⟨t₂, hb₂, ok₂⟩ := hT Δ
    ⟨fun ρ => max (t₁ ρ) (t₂ ρ), fun x ρ => max_le (hb₁ x ρ) (hb₂ x ρ), fun p offs dst room o hr hblk =>
      ⟨CompOKG.mono_time (ok₁ p offs dst room o hr hblk) (fun _ => le_max_left _ _),
       (ok₂ p offs dst room o hr hblk).mono_time (fun _ => le_max_right _ _)⟩⟩⟩
theorem QueryCodeOKOnHT.toQueryCodeOKOn {U : I.Tag → Prop} {qc : QueryCode I} (h : QueryCodeOKOnHT (O := O) P w M enc A B U qc) :
    CompCompileOn.QueryCodeOKOn (O := O) w M enc A B U qc := fun g hg => (h g hg).toPrimOKC

end ContractLemmas
end CompHaltContracts

section ExtHaltContracts

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)] [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  (P : WPred I) (U : I.Tag → Prop) (w : Nat) (M : RAMMacros) (enc : Enc S) (A : AnsPred I) (B : Nat)

local notation "gt" => GenOKT w M enc B
local notation "ght" => GenOKCHT P w M enc A B
local notation "gcf" => GenOKCFHT P w M enc A

structure ExtOKCHaltOn (E : ExtCode O) (EC : ExtCodeC O I) : Prop where
  ite_ok : ∀ {Γ t} (b : Expr O Γ .bool) (c d : Comp O I Γ t) gb lb rb Xb gc lc rc Xc gd ld rd Xd,
    gt gb lb rb Xb b → ght gc lc rc Xc c → ght gd ld rd Xd d →
    ght (EC.ite gb lb gc lc gd ld) (EC.iteLen lb lc ld) (EC.iteReq rb rc rd)
      (fun ρ => Xb ρ + if b.eval ρ then Xc ρ else Xd ρ) (.ite b c d)
  caseOpt_ok : ∀ {Γ t u} (e : Expr O Γ (.opt t)) (n : Comp O I Γ u) (s : Comp O I (t :: Γ) u)
    ge le re Xe gn ln rn Xn gs ls rs Xs, gt ge le re Xe e → ght gn ln rn Xn n → ght gs ls rs Xs s →
    ght (EC.caseOpt ge le gn ln gs ls) (EC.caseOptLen le ln ls) (EC.caseOptReq re rn rs)
      (fun ρ => Xe ρ + Option.elim (e.eval ρ) (Xn ρ) (fun v => Xs (.cons v ρ))) (.caseOpt e n s)
  caseSum_ok : ∀ {Γ t u v} (e : Expr O Γ (.sum t u)) (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v)
    ge le re Xe gl ll rl Xl gr lr rr Xr, gt ge le re Xe e → ght gl ll rl Xl l → ght gr lr rr Xr r →
    ght (EC.caseSum ge le gl ll gr lr) (EC.caseSumLen le ll lr) (EC.caseSumReq re rl rr)
      (fun ρ => Xe ρ + Sum.elim (fun a => Xl (.cons a ρ)) (fun b => Xr (.cons b ρ)) (e.eval ρ)) (.caseSum e l r)
  sample_ok : ∀ {Γ} s (e : Expr O Γ (I.smp.sDom s)) ge le re Xe, gt ge le re Xe e →
    ght (EC.sample s ge le) (EC.sampleLen s le) (EC.sampleReq s re) (fun ρ => Xe ρ + EC.sampX s (e.eval ρ)) (.sample s e)
  query_ok : ∀ {Γ} g (e : Expr O Γ (I.dom g)) ge le re Xe, U g → gt ge le re Xe e →
    ght (EC.query g ge le) (EC.queryLen g le) (EC.queryReq g re) (fun ρ => Xe ρ + EC.queryX g (e.eval ρ)) (.query g e)
  iter_ok : ∀ {Γ t} n (e : Expr O Γ t) (body : Comp O I (t :: Γ) t) ge le re Xe gb lb rb Xb (Y : Env Γ → Nat),
    gt ge le re Xe e → ght gb lb rb Xb body →
    (∀ ρ, ∀ k < n, ∀ a ∈ gsupp I A (ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)), Xb (.cons a ρ) ≤ Y ρ) →
    ght (EC.iter n ge le gb lb) (EC.iterLen n le lb) (EC.iterReq n re rb) (fun ρ => Xe ρ + n * Y ρ) (.iter n e body)
  findM_ok : ∀ {Γ t} K (l : Expr O Γ (.list t)) (p : Comp O I (t :: Γ) .bool) gl ll rl Xl gp lp rp Xp,
    gt gl ll rl Xl l → ght gp lp rp Xp p →
    ght (EC.findM K gl ll gp lp) (EC.findMLen K ll lp) (EC.findMReq K rl rp)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ))) (.findM K l p)
  anyM_ok : ∀ {Γ t} K (l : Expr O Γ (.list t)) (p : Comp O I (t :: Γ) .bool) gl ll rl Xl gp lp rp Xp,
    gt gl ll rl Xl l → ght gp lp rp Xp p →
    ght (EC.anyM K gl ll gp lp) (EC.anyMLen K ll lp) (EC.anyMReq K rl rp)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ))) (.anyM K l p)
  mapM_ok : ∀ {Γ t u} K (l : Expr O Γ (.list t)) (f : Comp O I (t :: Γ) u) gl ll rl Xl gf lf rf Xf,
    gt gl ll rl Xl l → ght gf lf rf Xf f →
    ght (EC.mapM K gl ll gf lf) (EC.mapMLen K ll lf) (EC.mapMReq K rl rf)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xf (.cons x ρ))) (.mapM K l f)
  consumeFirstM_ok : ∀ {Γ t} K (l : Expr O Γ (.list t)) (p : Comp O I (t :: Γ) .bool) (mk : Expr O (t :: Γ) t)
    gl ll rl Xl gp lp rp Xp gm lm rm Xm, gt gl ll rl Xl l → ght gp lp rp Xp p → gt gm lm rm Xm mk →
    ght (EC.consumeFirstM K gl ll gp lp gm lm) (EC.consumeFirstMLen K ll lp lm) (EC.consumeFirstMReq K rl rp rm)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ) + Xm (.cons x ρ))) (.consumeFirstM K l p mk)
  foldM_ok : ∀ {Γ t u} K (l : Expr O Γ (.list t)) (z : Expr O Γ u) (f : Comp O I (t :: u :: Γ) u)
    gl ll rl Xl gz lz rz Xz gf lf rf Xf (Y : Env Γ → Nat), gt gl ll rl Xl l → gt gz lz rz Xz z → ght gf lf rf Xf f →
    (∀ ρ, ∀ k < K, ∀ x ∈ (l.eval ρ).take K,
      ∀ acc ∈ gsupp I A (ReductionDsl.foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take k)),
      Xf (.cons x (.cons acc ρ)) ≤ Y ρ) →
    ght (EC.foldM K gl ll gz lz gf lf) (EC.foldMLen K ll lz lf) (EC.foldMReq K rl rz rf)
      (fun ρ => Xl ρ + Xz ρ + K * Y ρ) (.foldM K l z f)

structure ExtOKCAtHT (EC : ExtCodeC O I) : Prop where
  ite_okF : ∀ {Γ t} (b : Expr O Γ .bool) (c d : Comp O I Γ t) gb lb rb Xb gc lc rc Fc gd ld rd Fd,
    gt gb lb rb Xb b → gcf gc lc rc Fc c → gcf gd ld rd Fd d →
    gcf (EC.ite gb lb gc lc gd ld) (EC.iteLen lb lc ld) (EC.iteReq rb rc rd)
      (fun ρ => B * b.cost + Xb ρ + (if b.eval ρ then Fc ρ else Fd ρ) + B) (.ite b c d)
  caseOpt_okF : ∀ {Γ t u} (e : Expr O Γ (.opt t)) (n : Comp O I Γ u) (s : Comp O I (t :: Γ) u)
    ge le re Xe gn ln rn Fn gs ls rs Fs, gt ge le re Xe e → gcf gn ln rn Fn n → gcf gs ls rs Fs s →
    gcf (EC.caseOpt ge le gn ln gs ls) (EC.caseOptLen le ln ls) (EC.caseOptReq re rn rs)
      (fun ρ => B * e.cost + Xe ρ + Option.elim (e.eval ρ) (Fn ρ) (fun v => Fs (.cons v ρ)) + B) (.caseOpt e n s)
  caseSum_okF : ∀ {Γ t u v} (e : Expr O Γ (.sum t u)) (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v)
    ge le re Xe gl ll rl Fl gr lr rr Fr, gt ge le re Xe e → gcf gl ll rl Fl l → gcf gr lr rr Fr r →
    gcf (EC.caseSum ge le gl ll gr lr) (EC.caseSumLen le ll lr) (EC.caseSumReq re rl rr)
      (fun ρ => B * e.cost + Xe ρ + Sum.elim (fun a => Fl (.cons a ρ)) (fun b => Fr (.cons b ρ)) (e.eval ρ) + B)
      (.caseSum e l r)

end ExtHaltContracts
end Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
