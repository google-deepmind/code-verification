/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.Basic  -- proof-setup: allow-public-import

/-! # Self-contained `BlockPostTouched` combinators (`Touched.Inline.Combinators`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.Inline.Combinators

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMCond ramStepWithin)
open RamLib.Run (mem_support_obind runIn runInK InR runIn_eq_ite runIn_out runIn_sub runIn_some)
open RamLib.Spec (BlockAt)
open RamLib.Instr (goto condHolds ramStep_jump ramStep_branch)
open Prims (execs SafeAll)
open Touched.Basic (TouchedBelow isSimpleAll InstrsTouchedBelow execs_touchedBelow runIn_simple_tail
  BlockTouched BlockExitsTouched)

section Core

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}

local notation "Cfg" => RAMCfg
local notation "Prog" => RAMProgram
local notation "TB" => TouchedBelow

@[expose] def BlockPostTouched (w : Nat) (M : RAMMacros) (p : Prog r) (o len : Nat)
    (Pre : Cfg r → Prop) (Post : Cfg r → Cfg r → Prop) (B : Cfg r → Nat) : Prop :=
  ∀ (T : Nat) (c c' : Cfg r), c.pc = o → Pre c →
    some c' ∈ support (runIn (spec := spec) w M p o (o + len) T c) →
    c'.pc = o + len ∧ Post c c' ∧ TB (B c) c c'

variable {w : Nat} {M : RAMMacros} {p : Prog r}

local notation "BPT" => BlockPostTouched (spec := spec) w M p

theorem BlockPostTouched.toBlockExitsTouched {o len : Nat} {Pre : Cfg r → Prop}
    {Post : Cfg r → Cfg r → Prop} {B : Cfg r → Nat} (h : BPT o len Pre Post B) :
    BlockExitsTouched (spec := spec) w M p o len Pre B :=
  fun T c c' hpc hc hc' => let ⟨h1, _, h3⟩ := h T c c' hpc hc hc'; ⟨h1, h3⟩

theorem BlockPostTouched.toBlockTouched {o len : Nat} {Pre : Cfg r → Prop}
    {Post : Cfg r → Cfg r → Prop} {B : Cfg r → Nat} (h : BPT o len Pre Post B) :
    BlockTouched (spec := spec) w M p o len Pre B :=
  h.toBlockExitsTouched.toBlockTouched

theorem BlockPostTouched.mono {o len : Nat} {Pre Pre' : Cfg r → Prop} {Post Post' : Cfg r → Cfg r → Prop}
    {B B' : Cfg r → Nat} (h : BPT o len Pre Post B) (hPre : ∀ c, c.pc = o → Pre' c → Pre c)
    (hPost : ∀ c c', c.pc = o → Pre' c → c'.pc = o + len → Post c c' → Post' c c')
    (hB : ∀ c, c.pc = o → Pre' c → B c ≤ B' c) : BPT o len Pre' Post' B' :=
  fun T c c' hpc hc hc' => let ⟨h1, h2, h3⟩ := h T c c' hpc (hPre c hpc hc) hc'; ⟨h1, hPost c c' hpc hc h1 h2, h3.mono (hB c hpc hc)⟩

theorem simple_blockPostTouched {o : Nat} (is : List (RAMInstr r)) {Pre : Cfg r → Prop}
    {Post : Cfg r → Cfg r → Prop} {B : Cfg r → Nat} (hb : BlockAt p o is) (hsimp : isSimpleAll is = true)
    (htch : ∀ c, c.pc = o → Pre c → SafeAll w is c → Post c (execs is c) ∧ InstrsTouchedBelow (B c) is c) :
    BPT o is.length Pre Post B := fun T c c' hpc hc hc' => by
  obtain ⟨hsafe, rfl⟩ := runIn_simple_tail w M p o T is o c c' le_rfl hpc hb hsimp hc'
  obtain ⟨hpst, hi⟩ := htch c hpc hc hsafe; exact ⟨by simp [hpc], hpst, execs_touchedBelow hi⟩

theorem BlockPostTouched.seq {o la lb : Nat} {PreA PreB : Cfg r → Prop}
    {PostA PostB Post : Cfg r → Cfg r → Prop} {BA BB B : Cfg r → Nat}
    (hA : BPT o la PreA PostA BA) (hB : BPT (o + la) lb PreB PostB BB)
    (hBA : ∀ c, c.pc = o → PreA c → BA c ≤ B c)
    (hmid : ∀ c c₁, c.pc = o → PreA c → c₁.pc = o + la → PostA c c₁ → PreB c₁ ∧ BB c₁ ≤ B c)
    (hpost : ∀ c c₁ c₂, c.pc = o → PreA c → PostA c c₁ → PostB c₁ c₂ → Post c c₂) :
    BPT o (la + lb) PreA Post B := fun T c c₂ hpc hc hc₂ => by
  rw [runIn_sub (spec := spec) w M p (a := o) (b := o + la) T ⟨le_rfl, by omega⟩ c] at hc₂
  obtain ⟨c₁, hc₁, hc₂'⟩ := mem_support_obind hc₂; obtain ⟨hpc₁, hpA, t1⟩ := hA T c c₁ hpc hc hc₁
  obtain ⟨hpreB, hBB⟩ := hmid c c₁ hpc hc hpc₁ hpA
  rw [runIn_sub (spec := spec) w M p (a := o + la) (b := o + la + lb) T ⟨by omega, by omega⟩ c₁] at hc₂'
  obtain ⟨c₃, hc₃, hc₂''⟩ := mem_support_obind hc₂'; obtain ⟨hpc₃, hpB, t2⟩ := hB T c₁ c₃ hpc₁ hpreB hc₃
  rw [runIn_out w M p o (o + (la + lb)) T c₃ (by simp only [InR]; omega)] at hc₂''
  simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc₂''; rcases hc₂'' with rfl
  exact ⟨by omega, hpost c c₁ c₂ hpc hc hpA hpB, (t1.mono (hBA c hpc hc)).trans (t2.mono hBB)⟩

theorem BlockPostTouched.param {α : Type} {o len : Nat} {Pre : Cfg r → Prop}
    {Post : Cfg r → Cfg r → Prop} {B : Cfg r → Nat} (f : Cfg r → α)
    (h : ∀ a : α, BPT o len (fun c => f c = a ∧ Pre c) Post B) : BPT o len Pre Post B :=
  fun T c c' hpc hc hc' => h (f c) T c c' hpc ⟨rfl, hc⟩ hc'

private theorem runIn_ctrl_inv {lo hi T : Nat} {ins : RAMInstr r} {pc' : Nat} {c c' : Cfg r}
    (hR : InR lo hi c.pc) (hi_eq : p[c.pc]? = some ins)
    (hstep : _root_.MainSecurity.ramStep (spec := spec) w M p c = pure (.next (goto c pc')))
    (hc' : some c' ∈ support (runIn (spec := spec) w M p lo hi T c)) :
    c.time < T ∧ c.time < (goto c pc').time ∧ some c' ∈ support (runIn (spec := spec) w M p lo hi T (goto c pc')) := by
  rw [runIn_eq_ite, ite_eq_left hR] at hc'; split_ifs at hc' with hT
  · unfold ramStepWithin at hc'; rw [hi_eq] at hc'; dsimp only at hc'; split_ifs at hc' with hpre
    · rw [hstep, pure_bind] at hc'; dsimp only at hc'; split_ifs at hc' with hpost
      · rw [pure_bind] at hc'; simp only [runInK, goto, Nat.lt_succ_self, ite_true] at hc'; exact ⟨hT, Nat.lt_succ_self _, hc'⟩
      · simp [runInK] at hc'
    · simp [runInK] at hc'
  · simp at hc'

theorem BlockPostTouched.loop {o lb B0 : Nat} (cnd : RAMCond r) (Inv : Cfg r → Prop)
    (hbr : p[o]? = some (.branch cnd (o + lb + 2))) (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv : ∀ c pc', Inv c → Inv (goto c pc'))
    (hBody : BPT (o + 1) lb (fun c => Inv c ∧ condHolds c cnd = false) (fun _ c' => Inv c') (fun _ => B0)) :
    BPT o (lb + 2) Inv (fun _ c' => Inv c' ∧ condHolds c' cnd = true) (fun _ => B0) := by
  have hcg : ∀ (c : Cfg r) (pc' : Nat), condHolds (goto c pc') cnd = condHolds c cnd := fun _ _ => by cases cnd <;> rfl
  intro T c; induction h : T - c.time using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    intro c' hpc hI hc'
    obtain ⟨_, ht1, hstep⟩ := runIn_ctrl_inv (by simp only [InR]; omega) (hpc ▸ hbr) (ramStep_branch w M p c cnd _ (hpc ▸ hbr)) hc'; rw [hpc] at hstep
    cases hq : condHolds c cnd
    · simp only [hq, Bool.false_eq_true, ite_false] at hstep ht1
      rw [runIn_sub (spec := spec) w M p (a := o + 1) (b := (o + 1) + lb) T ⟨by omega, by omega⟩] at hstep
      obtain ⟨c₁, hc₁, hstep'⟩ := mem_support_obind hstep
      obtain ⟨hpc₁, hI₁, t1⟩ := hBody T (goto c (o + 1)) c₁ rfl ⟨hInv c (o + 1) hI, by rw [hcg, hq]⟩ hc₁
      have htime₁ := (runIn_some w M p (o + 1) ((o + 1) + lb) T (goto c (o + 1)) c₁ hc₁).2
      have hj₁ : p[c₁.pc]? = some (.jump o) := by rw [show c₁.pc = o + 1 + lb by omega]; exact hj
      obtain ⟨_, ht2, hjmp⟩ := runIn_ctrl_inv (by simp only [InR]; omega) hj₁ (ramStep_jump w M p c₁ o hj₁) hstep'
      obtain ⟨hpc', hpst, t2⟩ := ih (T - (goto c₁ o).time) (by subst h; simp only [goto] at ht1 htime₁ ht2 ⊢; omega) (goto c₁ o) rfl c' rfl (hInv c₁ o hI₁) hjmp
      exact ⟨hpc', hpst, (TouchedBelow.goto_left.1 t1).trans (TouchedBelow.goto_left.1 t2)⟩
    · simp only [hq, ite_true] at hstep
      rw [show o + lb + 2 = o + (lb + 2) by omega, runIn_out w M p o (o + (lb + 2)) T _ (by simp only [InR, goto]; omega)] at hstep
      simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hstep; rcases hstep with rfl
      exact ⟨rfl, ⟨hInv c _ hI, by rw [hcg, hq]⟩, TouchedBelow.goto_self B0 c _⟩

end Core

end Computational.Proofs.WordRAM.Compile.Touched.Inline.Combinators
