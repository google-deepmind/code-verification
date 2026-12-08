/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Compose  -- proof-setup: allow-public-import

/-! # Templates.Common: deterministic-block, frame-propagation, and parametric `ExprOKB` plumbing -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.Common

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr)
open RamLib.Spec (BlockSpec BlockAt)
open Interface (numRegs regHp regFp Slots FrameDiscipline exprFitsW)
open Spec (FramePre ExprOK)
open Prims (exec execs SafeAll execs_queries FrameRepr_transfer)
open Compose (Mid FinPost seq_det straight_det pre_of_mid repr_keep disc_repr FramePre.mono_head)

local notation "Cfg" => RAMCfg numRegs
local notation "FP" => FramePre
local notation "RP" => Interface.Repr
local macro "Enc" s:term:max : term => `((b : ($s : Sig).Base) → ($s : Sig).den b → List Bool)
local macro "AllSpec" s:ident "," body:term : term =>
  `(∀ {ι : Type} {$s : OracleSpec ι} [BitCodec ($s).Domain] [BitCodec (Σ q : ($s).Domain, ($s).Range q)], $body)
local macro:max "rfp" c:term:max : term => `(($c).data.regs regFp)
local macro:max "rhp" c:term:max : term => `(($c).data.regs regHp)
local macro:max "mm" c:term:max : term => `(($c).data.mem)

section Det

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {r w : Nat} {M : RAMMacros} {p : RAMProgram r}
local notation "BS" => BlockSpec (spec := spec) w M p

theorem det_eq {o len t} {Pre : RAMCfg r → Prop} {Post : RAMCfg r → RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    (h : BS o len Pre Post t (fun c => pure (some (g c)))) :
    BS o len Pre (fun c c' => c' = g c ∧ Post c c') t (fun c => pure (some (g c))) where
  run := h.run
  post c hc c' hc' := let ⟨⟨h1, h2⟩, h3⟩ := h.post c hc c' hc'; ⟨⟨h1, by simpa using hc', h2⟩, h3⟩

theorem det_seq {o la lb tA tB} {PreA PreB : RAMCfg r → Prop} {PostA PostB : RAMCfg r → RAMCfg r → Prop}
    {gA gB : RAMCfg r → RAMCfg r} (hA : BS o la PreA PostA tA (fun c => pure (some (gA c))))
    (hB : BS (o + la) lb PreB PostB tB (fun c => pure (some (gB c))))
    (hmid : ∀ c, c.pc = o → PreA c → (gA c).pc = o + la → PostA c (gA c) → PreB (gA c)) :
    BS o (la + lb) PreA (fun c c'' => PostA c (gA c) ∧ c'' = gB (gA c) ∧ PostB (gA c) c'') (tA + tB)
      (fun c => pure (some (gB (gA c)))) :=
  ((BlockSpec.seq (det_eq hA) (det_eq hB) (by rintro c _ hc hp hc' ⟨rfl, hpost⟩; exact hmid c hc hp hc' hpost)).congr_f
    fun _ _ => by simp).mono (fun _ h => h) (by rintro _ _ _ ⟨hpc, _, ⟨rfl, h1⟩, rfl, h2⟩; exact ⟨hpc, h1, rfl, h2⟩) le_rfl

theorem block_mono {o len t t'} {Pre Pre' : RAMCfg r → Prop} {Post Post' : RAMCfg r → RAMCfg r → Prop}
    {f : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))} (h : BS o len Pre Post t f)
    (hPre : ∀ c, c.pc = o → Pre' c → Pre c) (hPost : ∀ c c', c.pc = o → Pre' c → c'.pc = o + len → Post c c' → Post' c c')
    (ht : t ≤ t') : BS o len Pre' Post' t' f :=
  h.mono (fun c hc => ⟨hc.1, hPre c hc.1 hc.2⟩) (fun c c' hc hc' => ⟨hc'.1, hPost c c' hc.1 hc.2 hc'.1 hc'.2⟩) ht

end Det

section Frame

variable {S : Sig} (w : Nat) (enc : Enc S)

theorem framePre_child {Γ : List (Ty S)} {ρ : Env Γ} {offs hb dst room head dst' room' head' c}
    (h : FP w enc ρ offs hb dst room head c) (h1 : dst ≤ dst') (h2 : dst' + room' ≤ dst + room) (h3 : head' ≤ head) :
    FP w enc ρ offs hb dst' room' head' c := by
  simp only [FramePre, Fits] at h ⊢; obtain ⟨hf, ho, hb0, hw, hbp, hfit, he⟩ := h
  exact ⟨hf, fun o ho' => by have := ho o ho'; omega, hb0, by omega, hbp, by omega, he⟩

theorem framePre_bounds {Γ : List (Ty S)} {ρ : Env Γ} {offs hb dst room head c}
    (h : FP w enc ρ offs hb dst room head c) :
    0 < hb ∧ rfp c + dst + room ≤ hb ∧ hb ≤ rhp c ∧ rhp c + head < 2 ^ w :=
  ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

theorem framePre_after {S : Sig} {w : Nat} {enc : Enc S} {Γ : List (Ty S)} {ρ : Env Γ} {offs hb dst room head}
    {t₁ : Ty S} {v₁ : t₁.denote} {dst₁ room₁ T₁ dst₂ room₂ head₂ c c₁}
    (h : FP w enc ρ offs hb dst room head c) (hD : FrameDiscipline w enc t₁ hb dst₁ room₁ T₁ c v₁ c₁)
    (h1 : dst ≤ dst₁) (h1' : dst₁ + room₁ ≤ dst + room) (h2 : dst ≤ dst₂) (h3 : dst₂ + room₂ ≤ dst + room) (h4 : T₁ + head₂ ≤ head) :
    FP w enc ρ offs hb dst₂ room₂ head₂ c₁ := by
  simp only [FramePre, FrameDiscipline, Fits] at h hD ⊢; obtain ⟨hf, ho, hb0, hw, hbp, hfit, he⟩ := h; obtain ⟨hfp, hhp1, hhp2, -, hun⟩ := hD; rw [hfp]
  exact ⟨FrameRepr_transfer w enc (hp := rhp c) (fun a _ ha2 => hun a ha2 (Or.inr (by omega))) hhp1 _ ρ offs
      (fun o ho' => by have := ho o ho'; exact hun _ (by omega) (Or.inl (by omega))) hf,
    fun o ho' => by have := ho o ho'; omega, hb0, by omega, by omega, by omega, he⟩

theorem cPre {S : Sig} {w : Nat} {enc : Enc S} {Γ : List (Ty S)} {ρ : Env Γ} {offs hb dst room head s j tj c c₁}
    (hP : FP w enc ρ offs hb dst room head c) (hm : Mid dst room s c c₁) (hj : j ≤ room) (hs : s + tj ≤ head) :
    FP w enc ρ offs hb (dst + j) (room - j) tj c₁ :=
  FramePre.mono_head (pre_of_mid (dst' := dst + j) (room' := room - j) hP hm (by omega) (by omega) (by omega)) (by omega)

end Frame

section TouchedBase

variable {r B B' : Nat} {tr : Bool} {c c' c₁ c₂ : RAMCfg r}

abbrev TchB (B : Nat) (c c' : RAMCfg r) : Prop := ∀ a ∈ c'.touched \ c.touched, a < B
abbrev OptTB (tr : Bool) (B : Nat) (c c' : RAMCfg r) : Prop := if tr then TchB B c c' else True
@[expose] def ITchB (B : Nat) (i : RAMInstr r) (c : RAMCfg r) : Prop := match i with | .load _ a | .store a _ => c.data.regs a < B | _ => True
@[expose] def IsTchB (B : Nat) : List (RAMInstr r) → RAMCfg r → Prop | [], _ => True | i :: is, c => ITchB B i c ∧ IsTchB B is (exec i c)

@[simp] theorem isTchB_append (B : Nat) (is js : List (RAMInstr r)) (c : RAMCfg r) :
    IsTchB B (is ++ js) c ↔ IsTchB B is c ∧ IsTchB B js (execs is c) := by
  induction is generalizing c with | nil => simp [IsTchB] | cons _ _ ih => simp only [List.cons_append, IsTchB, ih, Prims.execs_cons, and_assoc]

theorem OptTB.refl : OptTB tr B c c := by cases tr <;> [trivial; exact fun _ h => by simp at h]
theorem OptTB.of_eq (h : c'.touched = c.touched) : OptTB tr B c c' := by cases tr <;> [trivial; exact fun _ ha => by simp [h] at ha]
theorem OptTB.mono (h : OptTB tr B c c') (hB : B ≤ B') : OptTB tr B' c c' := by cases tr; trivial; exact fun a ha => Nat.lt_of_lt_of_le (h a ha) hB
theorem OptTB.trans (h1 : OptTB tr B c c₁) (h2 : OptTB tr B c₁ c₂) : OptTB tr B c c₂ := by
  cases tr; trivial; intro a ha; obtain ⟨ha2, ha0⟩ := Finset.mem_sdiff.1 ha
  exact if ha1 : a ∈ c₁.touched then h1 a (Finset.mem_sdiff.2 ⟨ha1, ha0⟩) else h2 a (Finset.mem_sdiff.2 ⟨ha2, ha1⟩)
theorem OptTB.of_true (h : tr = true → TchB B c c') : OptTB tr B c c' := by cases tr <;> [trivial; exact h rfl]

theorem exec_tchB {i : RAMInstr r} (h : ITchB B i c) : TchB B c (exec i c) := by
  cases i with
  | load _ _ | store _ _ => intro _ hx; obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hx; rcases Finset.mem_insert.1 h1 with rfl | h1'; exact h; exact absurd h1' h2
  | _ => intro _ ha; simp [exec] at ha
theorem execs_tchB {is : List (RAMInstr r)} (h : IsTchB B is c) : TchB B c (execs is c) := by
  induction is generalizing c with | nil => intro _ ha; simp at ha | cons _ _ ih => exact OptTB.trans (tr := true) (exec_tchB h.1) (ih h.2)
theorem execs_optTB {is : List (RAMInstr r)} (h : tr = true → IsTchB B is c) : OptTB tr B c (execs is c) := .of_true fun ht => execs_tchB (h ht)

end TouchedBase

section ExprOKBSec

variable {S : Sig} {O : Ops S} {w : Nat} {M : RAMMacros} {enc : Enc S} {p : RAMProgram numRegs}

@[expose] def ExprOKB (tr : Bool) {S : Sig} {O : Ops S} (w : Nat) (M : RAMMacros) (enc : Enc S) {Γ : List (Ty S)} {t : Ty S}
    (p : RAMProgram numRegs) (o len : Nat) (e : Expr O Γ t) (offs : Slots) (dst room : Nat) (time : Env Γ → Nat) : Prop :=
  ∀ (ρ : Env Γ) (hb : Nat), AllSpec spec, ∃ g : Cfg → Cfg, BlockSpec (spec := spec) w M p o len
    (fun c => FP w enc ρ offs hb dst room (time ρ) c ∧ exprFitsW w enc e ρ)
    (fun c c' => c' = g c ∧ c'.queries = c.queries ∧ FrameDiscipline w enc t hb dst room (time ρ) c (e.eval ρ) c' ∧
      OptTB tr (rhp c + time ρ) c c') (time ρ) (fun c => pure (some (g c)))

local notation "EOKB" => ExprOKB
local notation "eFW" => exprFitsW w enc
local macro "SR" hb:term:max dst:term:max j:term:max ch:term:max ρ:term:max c:term:max : term =>
  `(RP w enc $hb (rhp $c) (mm $c) _ (($ch).eval $ρ) (mm $c (rfp $c + ($dst + $j))))

theorem ExprOKB.toOK {Γ : List (Ty S)} {t : Ty S} {o len} {e : Expr O Γ t} {offs dst room time}
    (h : EOKB false w M enc p o len e offs dst room time) : ExprOK w M enc p o len e offs dst room time := fun ρ hb _ spec _ _ =>
  let ⟨g, hg⟩ := h ρ hb (spec := spec); ⟨g, hg.mono (fun _ h => h) (fun _ _ _ ⟨hpc, h1, h2, h3, _⟩ => ⟨hpc, h1, h2, h3⟩) le_rfl⟩

theorem ExprOKB.ofOK {Γ : List (Ty S)} {t : Ty S} {o len} {e : Expr O Γ t} {offs dst room time}
    (h : ExprOK w M enc p o len e offs dst room time) : EOKB false w M enc p o len e offs dst room time := fun ρ hb _ spec _ _ =>
  let ⟨g, hg⟩ := h ρ hb (spec := spec); ⟨g, hg.mono (fun _ h => h) (fun _ _ _ ⟨hpc, h1, h2, h3⟩ => ⟨hpc, h1, h2, h3, trivial⟩) le_rfl⟩

theorem ExprOKB.mono_time {tr} {Γ : List (Ty S)} {t : Ty S} {o len} {e : Expr O Γ t} {offs dst room t₁ t₂}
    (h : EOKB tr w M enc p o len e offs dst room t₁) (ht : ∀ ρ, t₁ ρ ≤ t₂ ρ) : EOKB tr w M enc p o len e offs dst room t₂ := fun ρ hb _ spec _ _ =>
  let ⟨g, hg⟩ := h ρ hb (spec := spec)
  ⟨g, hg.mono (fun _ ⟨hpc, hP, hf⟩ => ⟨hpc, FramePre.mono_head hP (ht ρ), hf⟩)
    (fun _ _ _ ⟨hpc, h1, h2, hd, hT⟩ => ⟨hpc, h1, h2, ⟨hd.1, hd.2.1, le_trans hd.2.2.1 (by have := ht ρ; omega), hd.2.2.2⟩, hT.mono (by have := ht ρ; omega)⟩) (ht ρ)⟩

theorem ExprOKB.leaf {tr} {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) offs dst room o fin (hroom : 1 ≤ room) (hfin : BlockAt p o fin)
    (hk : ∀ ρ hb c, FP w enc ρ offs hb dst room fin.length c → eFW e ρ →
      SafeAll w fin c ∧ FinPost w enc t hb dst fin.length (e.eval ρ) c (execs fin c) ∧ (tr = true → IsTchB (rhp c + fin.length) fin c)) :
    EOKB tr w M enc p o fin.length e offs dst room (fun _ => fin.length) := fun ρ hb _ spec _ _ =>
  ⟨execs fin, (straight_det (spec := spec) (w := w) (M := M) fin hfin).mono (fun c ⟨hpc, hP, hE⟩ => ⟨hpc, (hk ρ hb c hP hE).1⟩)
    (fun c _ ⟨_, hP, hE⟩ ⟨hpc', hEq, _⟩ => by
      subst hEq; obtain ⟨_, hF, hT⟩ := hk ρ hb c hP hE
      exact ⟨hpc', rfl, execs_queries _ _, hF.discipline (Mid.refl dst room c) hroom (Nat.zero_add _).le, execs_optTB hT⟩) le_rfl⟩

theorem ExprOKB.unary {tr} {Γ : List (Ty S)} {t ta : Ty S} (e : Expr O Γ t) (a : Expr O Γ ta) offs dst room o la tA fin
    (hroom : 2 ≤ room) (hA : EOKB tr w M enc p o la a offs (dst + 1) (room - 1) tA) (hfin : BlockAt p (o + la) fin)
    (hfits : ∀ ρ, eFW e ρ → eFW a ρ)
    (hk : ∀ ρ hb c, FP w enc ρ offs hb dst room fin.length c → eFW e ρ → SR hb dst 1 a ρ c →
      SafeAll w fin c ∧ FinPost w enc t hb dst fin.length (e.eval ρ) c (execs fin c) ∧ (tr = true → IsTchB (rhp c + fin.length) fin c)) :
    EOKB tr w M enc p o (la + fin.length) e offs dst room (fun ρ => tA ρ + fin.length) := fun ρ hb _ spec _ _ => by
  obtain ⟨gA, hA⟩ := hA ρ hb (spec := spec)
  have hA' := hA.mono (Pre' := fun c => c.pc = o ∧ FP w enc ρ offs hb dst room (tA ρ + fin.length) c ∧ eFW e ρ)
    (fun c h => ⟨h.1, cPre h.2.1 (Mid.refl dst room c) (by omega) (by omega), hfits ρ h.2.2⟩) (fun _ _ _ h => h) le_rfl
  refine ⟨_, (seq_det hA' (straight_det (spec := spec) (w := w) (M := M) fin hfin) fun _ _ hP ⟨_, hdA, _⟩ =>
    (hk ρ hb _ (cPre hP.1 ((Mid.ofDisc hdA).widen (dst := dst) (room := room) (by omega) (by omega)) (j := 0) (by omega) (by omega)) hP.2 (disc_repr hdA)).1).mono
    (fun _ h => h) ?_ le_rfl⟩
  rintro c _ ⟨_, hP, hE⟩ ⟨hpc, rfl, ⟨hqA, hdA, hTA⟩, _⟩
  have hmA := (Mid.ofDisc hdA).widen (dst := dst) (room := room) (by omega) (by omega); have := hmA.2.2.1
  obtain ⟨_, hF, hTF⟩ := hk ρ hb (gA c) (cPre hP hmA (j := 0) (Nat.zero_le _) le_rfl) hE (disc_repr hdA)
  exact ⟨hpc, rfl, (execs_queries _ _).trans hqA, hF.discipline hmA (by omega) le_rfl, (hTA.mono (by beta_reduce; omega)).trans ((execs_optTB hTF).mono (by beta_reduce; omega))⟩

theorem binaryBlockB {tr} {Γ : List (Ty S)} {t ta tb : Ty S} (e : Expr O Γ t) (a : Expr O Γ ta) (b : Expr O Γ tb)
    offs dst room o la lb lf tf tA tB (gF : Cfg → Cfg) (hroom : 3 ≤ room) (hA : EOKB tr w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hB : EOKB tr w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB) (hfits : ∀ ρ, eFW e ρ → eFW a ρ ∧ eFW b ρ)
    (hF : ∀ ρ hb, AllSpec spec, BlockSpec (spec := spec) w M p (o + la + lb) lf
      (fun c => FP w enc ρ offs hb dst room tf c ∧ eFW e ρ ∧ SR hb dst 1 a ρ c ∧ SR hb dst 2 b ρ c)
      (fun c c' => c' = gF c ∧ c'.queries = c.queries ∧ FinPost w enc t hb dst tf (e.eval ρ) c c' ∧ OptTB tr (rhp c + tf) c c')
      tf (fun c => pure (some (gF c)))) :
    EOKB tr w M enc p o (la + lb + lf) e offs dst room (fun ρ => tA ρ + tB ρ + tf) := fun ρ hb _ spec _ _ => by
  obtain ⟨gA, hA⟩ := hA ρ hb (spec := spec); obtain ⟨gB, hB⟩ := hB ρ hb (spec := spec)
  have hA' := hA.mono (Pre' := fun c => c.pc = o ∧ FP w enc ρ offs hb dst room (tA ρ + tB ρ + tf) c ∧ eFW e ρ)
    (fun c h => ⟨h.1, cPre h.2.1 (Mid.refl dst room c) (by omega) (by omega), (hfits ρ h.2.2).1⟩) (fun _ _ _ h => h) le_rfl
  have hAB := seq_det hA' hB fun _ _ hP ⟨_, hdA, _⟩ => ⟨cPre hP.1 ((Mid.ofDisc hdA).widen (by omega) (by omega)) (by omega) (by omega), (hfits ρ hP.2).2⟩
  have hF' := hF ρ hb (spec := spec); rw [Nat.add_assoc] at hF'
  refine ⟨_, (seq_det hAB hF' fun _ _ hP ⟨⟨_, hdA, _⟩, ⟨_, hdB, _⟩⟩ =>
    let hmA := (Mid.ofDisc hdA).widen (dst := dst) (room := room) (by omega) (by omega)
    let hP1 := cPre hP.1 hmA (j := 2) (tj := tB ρ) (by omega) (by omega)
    ⟨cPre hP.1 (hmA.trans ((Mid.ofDisc hdB).widen (dst := dst) (room := room) (by omega) (by omega))) (j := 0) (by omega) (by omega),
      hP.2, repr_keep (by omega) hP1.2.2.2.1 hP1.2.2.2.2.1 (Mid.ofDisc hdB) (disc_repr hdA), disc_repr hdB⟩).mono (fun _ h => h) ?_ le_rfl⟩
  rintro _ _ _ ⟨hpc, rfl, ⟨⟨hqA, hdA, hTA⟩, ⟨hqB, hdB, hTB⟩⟩, hqF, hfin, hTF⟩
  have hmA := (Mid.ofDisc hdA).widen (dst := dst) (room := room) (by omega) (by omega); have hmB := (Mid.ofDisc hdB).widen (dst := dst) (room := room) (by omega) (by omega)
  have := hmA.2.2.1; have := hmB.2.2.1
  exact ⟨hpc, rfl, by rw [hqF, hqB, hqA], hfin.discipline (hmA.trans hmB) (by omega) (by beta_reduce; omega),
    ((hTA.mono (by beta_reduce; omega)).trans (hTB.mono (by beta_reduce; omega))).trans (hTF.mono (by beta_reduce; omega))⟩

theorem ExprOKB.binary {tr} {Γ : List (Ty S)} {t ta tb : Ty S} (e : Expr O Γ t) (a : Expr O Γ ta) (b : Expr O Γ tb)
    offs dst room o la lb tA tB fin (hroom : 3 ≤ room) (hA : EOKB tr w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hB : EOKB tr w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB) (hfin : BlockAt p (o + la + lb) fin)
    (hfits : ∀ ρ, eFW e ρ → eFW a ρ ∧ eFW b ρ)
    (hk : ∀ ρ hb c, FP w enc ρ offs hb dst room fin.length c → eFW e ρ → SR hb dst 1 a ρ c → SR hb dst 2 b ρ c →
      SafeAll w fin c ∧ FinPost w enc t hb dst fin.length (e.eval ρ) c (execs fin c) ∧ (tr = true → IsTchB (rhp c + fin.length) fin c)) :
    EOKB tr w M enc p o (la + lb + fin.length) e offs dst room (fun ρ => tA ρ + tB ρ + fin.length) :=
  binaryBlockB e a b offs dst room o la lb fin.length fin.length tA tB (execs fin) hroom hA hB hfits fun ρ hb _ spec _ _ =>
    (straight_det (spec := spec) (w := w) (M := M) fin hfin).mono (fun c ⟨hpc, hP, hE, ha, hb'⟩ => ⟨hpc, (hk ρ hb c hP hE ha hb').1⟩)
      (fun c _ ⟨_, hP, hE, ha, hb'⟩ ⟨hpc', hEq, _⟩ => by subst hEq; obtain ⟨_, hF, hT⟩ := hk ρ hb c hP hE ha hb'; exact ⟨hpc', rfl, execs_queries _ _, hF, execs_optTB hT⟩) le_rfl

theorem ternaryBlockB {tr} {Γ : List (Ty S)} {t ta tb tc : Ty S} (e : Expr O Γ t) (a : Expr O Γ ta) (b : Expr O Γ tb) (d : Expr O Γ tc)
    offs dst room o la lb lc lf tf tA tB tC (gF : Cfg → Cfg) (hroom : 4 ≤ room) (hA : EOKB tr w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hB : EOKB tr w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB) (hC : EOKB tr w M enc p (o + la + lb) lc d offs (dst + 3) (room - 3) tC)
    (hfits : ∀ ρ, eFW e ρ → eFW a ρ ∧ eFW b ρ ∧ eFW d ρ)
    (hF : ∀ ρ hb, AllSpec spec, BlockSpec (spec := spec) w M p (o + la + lb + lc) lf
      (fun c => FP w enc ρ offs hb dst room tf c ∧ eFW e ρ ∧ SR hb dst 1 a ρ c ∧ SR hb dst 2 b ρ c ∧ SR hb dst 3 d ρ c)
      (fun c c' => c' = gF c ∧ c'.queries = c.queries ∧ FinPost w enc t hb dst tf (e.eval ρ) c c' ∧ OptTB tr (rhp c + tf) c c')
      tf (fun c => pure (some (gF c)))) :
    EOKB tr w M enc p o (la + lb + lc + lf) e offs dst room (fun ρ => tA ρ + tB ρ + tC ρ + tf) := fun ρ hb _ spec _ _ => by
  obtain ⟨gA, hA⟩ := hA ρ hb (spec := spec); obtain ⟨gB, hB⟩ := hB ρ hb (spec := spec); obtain ⟨gC, hC⟩ := hC ρ hb (spec := spec); rw [Nat.add_assoc o la lb] at hC
  have hA' := hA.mono (Pre' := fun c => c.pc = o ∧ FP w enc ρ offs hb dst room (tA ρ + tB ρ + tC ρ + tf) c ∧ eFW e ρ)
    (fun c h => ⟨h.1, cPre h.2.1 (Mid.refl dst room c) (by omega) (by omega), (hfits ρ h.2.2).1⟩) (fun _ _ _ h => h) le_rfl
  have hAB := seq_det hA' hB fun _ _ hP ⟨_, hdA, _⟩ => ⟨cPre hP.1 ((Mid.ofDisc hdA).widen (by omega) (by omega)) (by omega) (by omega), (hfits ρ hP.2).2.1⟩
  have hABC := seq_det hAB hC fun _ _ hP ⟨⟨_, hdA, _⟩, ⟨_, hdB, _⟩⟩ =>
    ⟨cPre hP.1 (((Mid.ofDisc hdA).widen (dst := dst) (room := room) (by omega) (by omega)).trans ((Mid.ofDisc hdB).widen (dst := dst) (room := room) (by omega) (by omega))) (by omega) (by omega), (hfits ρ hP.2).2.2⟩
  have hF' := hF ρ hb (spec := spec); rw [Nat.add_assoc o la lb, Nat.add_assoc o (la + lb) lc] at hF'
  refine ⟨_, (seq_det hABC hF' fun _ _ hP ⟨⟨⟨_, hdA, _⟩, ⟨_, hdB, _⟩⟩, ⟨_, hdC, _⟩⟩ =>
    let hmA := (Mid.ofDisc hdA).widen (dst := dst) (room := room) (by omega) (by omega); let hmB := Mid.ofDisc hdB; let hmC := Mid.ofDisc hdC
    let hmAB := hmA.trans (hmB.widen (dst := dst) (room := room) (by omega) (by omega))
    let hP1 := cPre hP.1 hmA (j := 2) (tj := tB ρ) (by omega) (by omega); let hP2 := cPre hP.1 hmAB (j := 3) (tj := tC ρ) (by omega) (by omega)
    ⟨cPre hP.1 (hmAB.trans (hmC.widen (dst := dst) (room := room) (by omega) (by omega))) (j := 0) (by omega) (by omega), hP.2,
      repr_keep (by omega) hP1.2.2.2.1 hP1.2.2.2.2.1 (hmB.trans (hmC.widen (dst := dst + 2) (room := room - 2) (by omega) (by omega))) (disc_repr hdA),
      repr_keep (by omega) hP2.2.2.2.1 hP2.2.2.2.2.1 hmC (disc_repr hdB), disc_repr hdC⟩).mono (fun _ h => h) ?_ (by beta_reduce; omega)⟩
  rintro _ _ _ ⟨hpc, rfl, ⟨⟨⟨hqA, hdA, hTA⟩, ⟨hqB, hdB, hTB⟩⟩, ⟨hqC, hdC, hTC⟩⟩, hqF, hfin, hTF⟩
  have hmA := (Mid.ofDisc hdA).widen (dst := dst) (room := room) (by omega) (by omega); have hmB := (Mid.ofDisc hdB).widen (dst := dst) (room := room) (by omega) (by omega)
  have hmC := (Mid.ofDisc hdC).widen (dst := dst) (room := room) (by omega) (by omega); have := hmA.2.2.1; have := hmB.2.2.1; have := hmC.2.2.1
  exact ⟨by rw [hpc], rfl, by rw [hqF, hqC, hqB, hqA], hfin.discipline ((hmA.trans hmB).trans hmC) (by omega) (by beta_reduce; omega),
    (((hTA.mono (by beta_reduce; omega)).trans (hTB.mono (by beta_reduce; omega))).trans (hTC.mono (by beta_reduce; omega))).trans (hTF.mono (by beta_reduce; omega))⟩

end ExprOKBSec
end Computational.Proofs.WordRAM.Compile.Templates.Common
