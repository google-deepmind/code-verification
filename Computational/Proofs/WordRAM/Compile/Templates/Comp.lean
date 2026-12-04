/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/


module

public import Computational.Proofs.WordRAM.Compile.SpecG  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.Branch  -- proof-setup: allow-public-import

/-!
# DSL → word-RAM compiler: computation templates (Phase R, Phase 2)

Untrusted. `CompOKG` template lemmas for the `Comp` constructors (see `Compile/SpecG.lean` for the
contract). Each template states the code layout and its time as children + a constant:

* `ret e`: the expression block (`SpecG.CompOKG_ret`), time `tE`.
* `bind c k`: `c` into slot `dst + 1`, `k` in frame `(dst + 1) :: offs` into slot `dst + 2`, then
  `copyFin (dst + 2) dst`; time `tc ρ + tK ρ + 6` with `tK ρ` bounding `tk (x :: ρ)` over the
  guarded support of `c`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.Comp

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMCond Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface)
open Computational.Proofs.WordRAM.RamLib.Run (obind obind_pure_some mem_support_obind)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots Repr
  FrameDiscipline exprFitsW ValFitsW EnvFitsW FrameRepr wireSpec wireEval AnsPred guardRun
  wireEvalA gsupp)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre ExprOK compFitsW)
open Computational.Proofs.WordRAM.Compile.Prims (execs SafeAll)
open Computational.Proofs.WordRAM.Compile.Compose (Mid FramePre.mono_head pre_of_mid disc_repr
  straight_det FinPost FinPost.discipline)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (pre_fits copyFin copyFin_spec
  copyFin_length)
open Computational.Proofs.WordRAM.Compile.SpecG (JSpec CompOKG CompOKGAt map_fst_obind guardRun_obind
  guardRun_pure obind_pure_comp wireEvalA_bind gsupp_bind)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.RamLib.Control (ite_spec)
open Computational.Proofs.WordRAM.Compile.Compose (seq_det)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (r2 r3 fits_one)
open Computational.Proofs.WordRAM.Compile.Templates.Branch (iteHead iteHead_length iteHead_safe
  iteHead_facts framePre_congr mid_congr mid_goto_left mid_goto_right)
open Computational.Proofs.WordRAM.Compile.Prims (execs_queries)
open Computational.Proofs.WordRAM.Compile.SpecG (map_obind obind_map)
open Computational.Proofs.WordRAM.Compile.Interface (regHp)
open Computational.Proofs.WordRAM.Compile.Templates.Branch (sumHead sumHead_length sumHead_facts
  sumHead_safe payloadCopy payloadCopy_length payloadCopy_spec caseOptArm caseSumArm repr_opt_some
  repr_sum_inl repr_sum_inr)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open OracleComp OracleSpec

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  {p : RAMProgram numRegs}

/-! ## 1. `bind` -/

omit [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)] in
theorem fits_bind {Γ : List (Ty S)} {t u : Ty S} {c : Comp O I Γ t} {k : Comp O I (t :: Γ) u}
    {ρ : Env Γ} :
    compFitsW w enc A (Comp.bind c k) ρ ↔ compFitsW w enc A c ρ ∧
      ∀ x ∈ gsupp I A (wireEval c ρ), ValFitsW w enc _ x ∧ compFitsW w enc A k (.cons x ρ) :=
  Iff.rfl

/-- Body precondition after the first child of a binder (window `[dst, dst + room)`, first
child's result in slot `dst + 1`, body into slot `dst + 2`). -/
theorem bind_keyK {Γ : List (Ty S)} {t : Ty S} {ρ : Env Γ} {x : t.denote} {offs : Slots}
    {hb dst room T tA tB : Nat} {c₀ c₁ : RAMCfg numRegs} (hroom : 3 ≤ room) (hT : tA + tB ≤ T)
    (hF : FramePre w enc ρ offs hb dst room T c₀)
    (hd : FrameDiscipline w enc t hb (dst + 1) (room - 1) tA c₀ x c₁)
    (hv : ValFitsW w enc t x) :
    FramePre w enc (.cons x ρ) ((dst + 1) :: offs) hb (dst + 2) (room - 2) tB c₁ := by
  have hm := (Mid.ofDisc hd).widen (dst := dst) (room := room) (by omega) (by omega)
  have hF' := pre_of_mid (dst' := dst + 2) (room' := room - 2) hF hm (by omega) (by omega)
    (by omega)
  obtain ⟨-, ho, -⟩ := hF
  obtain ⟨hF1, -, hb1, hw1, hbh1, hfit1, henv1⟩ := hF'
  refine ⟨⟨disc_repr hd, hF1⟩, ?_, hb1, hw1, hbh1, ?_, ⟨hv, henv1⟩⟩
  · intro o' ho'
    rcases List.mem_cons.mp ho' with h | h
    · omega
    · have := ho o' h; omega
  · unfold Fits at hfit1 ⊢
    exact Nat.lt_of_le_of_lt (by omega) hfit1

/-- The copy finisher after the body of a binder. -/
theorem bind_keyC {Γ : List (Ty S)} {t u : Ty S} {ρ : Env Γ} {x : t.denote} {v : u.denote}
    {offs : Slots} {hb dst room tB : Nat} {c₁ c₂ : RAMCfg numRegs} (hroom : 3 ≤ room)
    (hP : FramePre w enc (.cons x ρ) ((dst + 1) :: offs) hb (dst + 2) (room - 2) tB c₁)
    (hd : FrameDiscipline w enc u hb (dst + 2) (room - 2) tB c₁ v c₂) :
    SafeAll w (copyFin (dst + 2) dst) c₂ ∧
      FinPost w enc u hb dst (copyFin (dst + 2) dst).length v c₂ (execs (copyFin (dst + 2) dst) c₂) := by
  have hF2 := pre_of_mid hP (Mid.ofDisc hd) le_rfl le_rfl le_rfl
  have hpf := pre_fits hF2
  have h0 := hpf.1 0 (by omega)
  obtain ⟨-, -, -, hw, -, -, -⟩ := hF2
  have f1 := h0.1
  have f2 := h0.2
  exact copyFin_spec (dst + 2) hb dst v c₂ (by simpa using f1) (by simpa using f2)
    (by unfold Fits at f1 ⊢; omega) (by unfold Fits at f2 ⊢; omega) (by omega) (disc_repr hd)

/-- The block model of the `bind c k` template, from the sub-witnesses `Fc` (for `c`) and `Fk x`
(for `k` at `x`): run `Fc`, then `Fk` on its value, then the copy finisher. -/
@[expose] def bindModel {t u : Ty S} (dst : Nat)
    (Fc : RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (t.denote × RAMCfg numRegs)))
    (Fk : t.denote → RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (u.denote × RAMCfg numRegs)))
    (c₀ : RAMCfg numRegs) : OracleComp (unifSpec + wireSpec I) (Option (u.denote × RAMCfg numRegs)) :=
  obind (Fc c₀) (fun ac => obind (Fk ac.1 ac.2)
    (fun vc => pure (some (vc.1, execs (copyFin (dst + 2) dst) vc.2))))

/-- **`bind c k` template, exposing form.** As `CompOKG_bind`, at a fixed `ρ`/`hb` with named
sub-witnesses; the witness is `bindModel dst Fc Fk`. -/
theorem CompOKG_bind_of {Γ : List (Ty S)} {t u : Ty S} (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u)
    (offs : Slots) (dst room o lc lk : Nat) (tc : Env Γ → Nat) (tk : Env (t :: Γ) → Nat)
    (tK : Env Γ → Nat) (hroom : 3 ≤ room)
    (htk : ∀ ρ x, x ∈ gsupp I A (wireEval c ρ) → tk (.cons x ρ) ≤ tK ρ)
    (ρ : Env Γ) (hb : Nat)
    {Fc : RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (t.denote × RAMCfg numRegs))}
    {Fk : t.denote → RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (u.denote × RAMCfg numRegs))}
    (hc : CompOKGAt w M enc A p o lc c offs (dst + 1) (room - 1) tc ρ hb Fc)
    (hk : ∀ x, CompOKGAt w M enc A p (o + lc) lk k ((dst + 1) :: offs) (dst + 2) (room - 2) tk
      (.cons x ρ) hb (Fk x))
    (hfin : BlockAt p (o + lc + lk) (copyFin (dst + 2) dst)) :
    CompOKGAt w M enc A p o (lc + lk + 6) (Comp.bind c k) offs dst room
      (fun ρ => tc ρ + tK ρ + 6) ρ hb (bindModel dst Fc Fk) := by
  unfold CompOKGAt bindModel
  beta_reduce
  obtain ⟨hFc, hJc⟩ := hc
  have hFk := fun x => (hk x).1
  have hJk := fun x => (hk x).2
  let fin := copyFin (dst + 2) dst
  let G : t.denote → RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (u.denote × RAMCfg numRegs)) :=
    fun x c₁ => obind (Fk x c₁) (fun vc => pure (some (vc.1, execs fin vc.2)))
  show (∀ c₀, Option.map Prod.fst <$> guardRun I A (obind (Fc c₀) (fun ac => G ac.1 ac.2)) = _) ∧
    JSpec (spec := wireSpec I) w M p o (lc + lk + 6) _ _ _ (fun c₀ => obind (Fc c₀) (fun ac => G ac.1 ac.2))
  refine ⟨fun c₀ => ?_, ?_⟩
  · -- the guard equation
    have hG : ∀ x s, Option.map Prod.fst <$> guardRun I A (G x s) = wireEvalA I A k (.cons x ρ) := by
      intro x s
      simp only [G]
      rw [guardRun_obind]
      simp only [guardRun_pure, obind_pure_comp, Functor.map_map, Option.map_map]
      exact hFk x s
    rw [guardRun_obind]
    exact (map_fst_obind _ (fun a s => guardRun I A (G a s)) _ hG).trans (by rw [hFc, wireEvalA_bind])
  · -- the joint spec
    have hS := straight_det (spec := wireSpec I) (w := w) (M := M) fin hfin
    rw [copyFin_length] at hS
    have hBC : ∀ x, JSpec (spec := wireSpec I) w M p (o + lc) (lk + 6)
        (fun c₁ => x ∈ gsupp I A (wireEval c ρ) ∧
          FramePre w enc (.cons x ρ) ((dst + 1) :: offs) hb (dst + 2) (room - 2) (tk (.cons x ρ)) c₁ ∧
          compFitsW w enc A k (.cons x ρ))
        _ (tK ρ + 6) (G x) := fun x =>
      JSpec.bind ((hJk x).mono' (fun c h => h.2) (fun _ _ _ _ h => h) (fun c h => htk ρ x h.1))
        (fun v => JSpec.ofDet v (execs fin) hS)
        (fun c₁ v c₂ _ h _ hd => (bind_keyC hroom h.2.1 hd.1).1)
    have hA := hJc.mono (Pre' := fun c₀ => FramePre w enc ρ offs hb dst room (tc ρ + tK ρ + 6) c₀ ∧
        compFitsW w enc A (Comp.bind c k) ρ)
      (fun c₀ h => ⟨FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) h.1
        (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by omega), (fits_bind.1 h.2).1⟩)
      (fun _ _ _ _ h => h) le_rfl
    have hAll := JSpec.bind hA hBC (fun c₀ a c₁ _ h _ hd => by
      have hv := (fits_bind.1 h.2).2 a hd.2
      exact ⟨hd.2, bind_keyK hroom (by have := htk ρ a hd.2; omega) h.1 hd.1 hv.1, hv.2⟩)
    rw [show lc + (lk + 6) = lc + lk + 6 by omega] at hAll
    refine hAll.mono (fun _ h => h) ?_ (by omega)
    rintro c₀ v c₃ ⟨hP0, hfit⟩ ⟨a, c₁, -, ⟨hdc, hga⟩, -, v', c₂, -, ⟨hdk, hgv⟩, -, rfl, rfl, -⟩
    have hv := (fits_bind.1 hfit).2 a hga
    have htka := htk ρ a hga
    have hK := bind_keyK (tB := tk (.cons a ρ)) hroom (by omega) hP0 hdc hv.1
    have hfp := (bind_keyC hroom hK hdk).2
    have hm1 := (Mid.ofDisc hdc).widen (dst := dst) (room := room) (by omega) (by omega)
    have hm2 := (Mid.ofDisc hdk).widen (dst := dst) (room := room) (by omega) (by omega)
    refine ⟨FinPost.discipline (hm1.trans hm2) (by omega) hfp (by rw [copyFin_length]; omega),
      gsupp_bind A hga hgv⟩

/-- **`bind c k` template.** Layout: `c` at `o` into slot `dst + 1` (length `lc`); `k` at
`o + lc` in frame `(dst + 1) :: offs` into slot `dst + 2` (length `lk`); `copyFin (dst + 2) dst`
(6 instructions). Time `tc ρ + tK ρ + 6`, where `tK ρ` bounds the body's time over the guarded
support of `c`. -/
theorem CompOKG_bind {Γ : List (Ty S)} {t u : Ty S} (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u)
    (offs : Slots) (dst room o lc lk : Nat) (tc : Env Γ → Nat) (tk : Env (t :: Γ) → Nat)
    (tK : Env Γ → Nat) (hroom : 3 ≤ room)
    (htk : ∀ ρ x, x ∈ gsupp I A (wireEval c ρ) → tk (.cons x ρ) ≤ tK ρ)
    (hc : CompOKG w M enc A p o lc c offs (dst + 1) (room - 1) tc)
    (hk : CompOKG w M enc A p (o + lc) lk k ((dst + 1) :: offs) (dst + 2) (room - 2) tk)
    (hfin : BlockAt p (o + lc + lk) (copyFin (dst + 2) dst)) :
    CompOKG w M enc A p o (lc + lk + 6) (Comp.bind c k) offs dst room
      (fun ρ => tc ρ + tK ρ + 6) := by
  intro ρ hb
  obtain ⟨Fc, hc'⟩ := hc ρ hb
  choose Fk hk' using fun x : t.denote => hk (.cons x ρ) hb
  exact ⟨_, CompOKG_bind_of c k offs dst room o lc lk tc tk tK hroom htk ρ hb hc' hk' hfin⟩

/-! ## 2. Generic joint-spec glue -/

section Glue

variable {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs} {α : Type}

/-- **Branch with a known outcome.** `ite_spec` with joint-spec arms, when the branch outcome is a
fixed Boolean `b` under the precondition (as for a DSL `ite`, where it is `x.eval ρ`). The model
is the taken arm (the else arm followed by its jump). -/
theorem JSpec_iteB {o le lt tT tE : Nat} (cnd : RAMCond numRegs) (b : Bool)
    {Pre PreT PreE : RAMCfg numRegs → Prop} {DT DE : RAMCfg numRegs → α → RAMCfg numRegs → Prop}
    {FT FE : RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (α × RAMCfg numRegs))}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hT : JSpec (spec := wireSpec I) w M p (o + le + 2) lt PreT DT tT FT)
    (hE : JSpec (spec := wireSpec I) w M p (o + 1) le PreE DE tE FE)
    (hb : ∀ c, c.pc = o → Pre c → condHolds c cnd = b)
    (hPT : ∀ c, c.pc = o → Pre c → b = true → PreT (goto c (o + le + 2)))
    (hPE : ∀ c, c.pc = o → Pre c → b = false → PreE (goto c (o + 1))) :
    JSpec (spec := wireSpec I) w M p o (le + 2 + lt) Pre
      (fun c v c' => if b then DT (goto c (o + le + 2)) v c'
        else ∃ c₁, DE (goto c (o + 1)) v c₁ ∧ c' = goto c₁ (o + (le + 2 + lt)))
      (1 + max tT (tE + 1))
      (fun c => if b then FT (goto c (o + le + 2))
        else obind (FE (goto c (o + 1))) (fun vc => pure (some (vc.1, goto vc.2 (o + (le + 2 + lt)))))) where
  run c hpc hc T hT' := by
    have hS := ite_spec (spec := wireSpec I) (w := w) (M := M) (Pre := Pre) cnd hbr hj
      hT.toBlockSpec hE.toBlockSpec
      (fun c hpc hc h => hPT c hpc hc ((hb c hpc hc).symm.trans h))
      (fun c hpc hc h => hPE c hpc hc ((hb c hpc hc).symm.trans h))
    rw [hS.run c ⟨hpc, hc⟩ T hT', hb c hpc hc]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [obind_pure_comp, Functor.map_map, Option.map_map]
      rfl
    · rfl
  post c hpc hc v c' hv := by
    have hmx1 := le_max_left tT (tE + 1)
    have hmx2 := le_max_right tT (tE + 1)
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hv ⊢
      obtain ⟨⟨v₁, c₁⟩, h1, h2⟩ := mem_support_obind hv
      simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨g1, g2, g3⟩ := hE.post _ rfl (hPE c hpc hc rfl) v c₁ h1
      simp only [Computational.Proofs.WordRAM.RamLib.Instr.goto_time] at g2
      exact ⟨rfl, by simp only [Computational.Proofs.WordRAM.RamLib.Instr.goto_time]; omega, c₁, g3, rfl⟩
    · simp only [↓reduceIte] at hv ⊢
      obtain ⟨g1, g2, g3⟩ := hT.post _ rfl (hPT c hpc hc rfl) v c' hv
      simp only [Computational.Proofs.WordRAM.RamLib.Instr.goto_time] at g2
      exact ⟨by rw [g1]; omega, by omega, g3⟩

/-- **Conditional joint spec.** A joint spec needed only when `b = true`; otherwise vacuous with
time `0` (for the arm of a branch that is not taken at a given environment). -/
theorem JSpec_cond {o len t : Nat} {Pre : RAMCfg numRegs → Prop}
    {D : RAMCfg numRegs → α → RAMCfg numRegs → Prop}
    {F : RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (α × RAMCfg numRegs))} (b : Bool)
    (h : b = true → JSpec (spec := wireSpec I) w M p o len Pre D t F) :
    JSpec (spec := wireSpec I) w M p o len (fun c => b = true ∧ Pre c) D (if b then t else 0) F := by
  cases b
  · exact JSpec.vacuous (fun c h => Bool.false_ne_true h.1)
  · exact (h rfl).mono (fun c h => h.2) (fun _ _ _ _ h => h) (by simp)

/-- **Deterministic prefix, then a joint spec.** -/
theorem JSpec_pre {o la lb tA tB : Nat} {PreA PreB : RAMCfg numRegs → Prop}
    {PA : RAMCfg numRegs → RAMCfg numRegs → Prop} {gA : RAMCfg numRegs → RAMCfg numRegs}
    {DB : RAMCfg numRegs → α → RAMCfg numRegs → Prop}
    {FB : RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (α × RAMCfg numRegs))}
    (hA : BlockSpec (spec := wireSpec I) w M p o la PreA (fun c c' => c' = gA c ∧ PA c c') tA
      (fun c => pure (some (gA c))))
    (hB : JSpec (spec := wireSpec I) w M p (o + la) lb PreB DB tB FB)
    (hmid : ∀ c, c.pc = o → PreA c → PA c (gA c) → PreB (gA c)) :
    JSpec (spec := wireSpec I) w M p o (la + lb) PreA (fun c v c' => PA c (gA c) ∧ DB (gA c) v c')
      (tA + tB) (fun c => FB (gA c)) := by
  refine ((JSpec.bind (JSpec.ofDet () gA hA) (fun _ => hB)
    (fun c _ c₁ hpc hc _ hd => by obtain ⟨-, rfl, hp⟩ := hd; exact hmid c hpc hc hp)).congr_F
    (fun c _ _ => by simp only [obind_pure_some])).mono (fun _ h => h) ?_ le_rfl
  rintro c v c' - ⟨_, c₁, h1, ⟨-, rfl, hp⟩, -, hd⟩
  simp only [support_pure, Set.mem_singleton_iff] at h1
  obtain ⟨-, rfl⟩ := h1
  exact ⟨hp, hd⟩

end Glue

/-! ## 3. `ite` -/

omit [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)] in
theorem fits_iteC {Γ : List (Ty S)} {t : Ty S} {x : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ} :
    compFitsW w enc A (Comp.ite x c d) ρ ↔
      exprFitsW w enc x ρ ∧ (if x.eval ρ then compFitsW w enc A c ρ else compFitsW w enc A d ρ) :=
  Iff.rfl

omit [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)] in
theorem wireEval_ite {Γ : List (Ty S)} {t : Ty S} (x : Expr O Γ .bool) (c d : Comp O I Γ t)
    (ρ : Env Γ) : wireEval (Comp.ite x c d) ρ = if x.eval ρ then wireEval c ρ else wireEval d ρ := by
  simp only [wireEval]

omit [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)] in
theorem wireEvalA_ite {Γ : List (Ty S)} {t : Ty S} (x : Expr O Γ .bool) (c d : Comp O I Γ t)
    (ρ : Env Γ) :
    wireEvalA I A (Comp.ite x c d) ρ = if x.eval ρ then wireEvalA I A c ρ else wireEvalA I A d ρ := by
  unfold wireEvalA; rw [wireEval_ite]; split <;> rfl

/-- The block model of the `ite x c d` template, from the condition step `gX` and arm witnesses
`FC`, `FD`: run `gX` and `iteHead dst`, then dispatch to the taken arm (`FC` on `true`, `FD` plus
the trailing jump on `false`). -/
@[expose] def iteModel {t : Ty S} (dst o lx lc ld : Nat) (b : Bool)
    (gX : RAMCfg numRegs → RAMCfg numRegs)
    (FC FD : RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (t.denote × RAMCfg numRegs)))
    (c₀ : RAMCfg numRegs) : OracleComp (unifSpec + wireSpec I) (Option (t.denote × RAMCfg numRegs)) :=
  if b then FC (goto (execs (iteHead dst) (gX c₀)) (o + (lx + 4) + ld + 2))
  else obind (FD (goto (execs (iteHead dst) (gX c₀)) (o + (lx + 4) + 1)))
    (fun vc => pure (some (vc.1, goto vc.2 (o + (lx + 4) + (ld + 2 + lc)))))

/-- **`ite` template, exposing form.** As `CompOKG_ite`, at a fixed `ρ`/`hb` with named
sub-witnesses `gX`, `FC`, `FD`; the witness is `iteModel dst o lx lc ld (x.eval ρ) gX FC FD`. -/
theorem CompOKG_ite_of {Γ : List (Ty S)} {t : Ty S} (x : Expr O Γ .bool) (c d : Comp O I Γ t)
    (offs : Slots) (dst room o lx lc ld : Nat) (tx tc td : Env Γ → Nat) (hroom : 2 ≤ room)
    (ρ : Env Γ) (hb : Nat) {gX : RAMCfg numRegs → RAMCfg numRegs}
    {FC FD : RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (t.denote × RAMCfg numRegs))}
    (hX : BlockSpec (spec := wireSpec I) w M p o lx
      (fun c => FramePre w enc ρ offs hb (dst + 1) (room - 1) (tx ρ) c ∧ exprFitsW w enc x ρ)
      (fun c c' => c' = gX c ∧ c'.queries = c.queries ∧
        FrameDiscipline w enc .bool hb (dst + 1) (room - 1) (tx ρ) c (x.eval ρ) c')
      (tx ρ) (fun c => pure (some (gX c))))
    (hhead : BlockAt p (o + lx) (iteHead dst))
    (hbr : p[o + (lx + 4)]? = some (.branch (.lt r3 r2) (o + (lx + 4) + ld + 2)))
    (hD : CompOKGAt w M enc A p (o + (lx + 4) + 1) ld d offs dst room td ρ hb FD)
    (hj : p[o + (lx + 4) + 1 + ld]? = some (.jump (o + (lx + 4) + (ld + 2 + lc))))
    (hC : CompOKGAt w M enc A p (o + (lx + 4) + ld + 2) lc c offs dst room tc ρ hb FC) :
    CompOKGAt w M enc A p o (lx + 4 + (ld + 2 + lc)) (Comp.ite x c d) offs dst room
      (fun ρ => tx ρ + (if x.eval ρ then tc ρ else td ρ) + 6) ρ hb
      (iteModel dst o lx lc ld (x.eval ρ) gX FC FD) := by
  unfold CompOKGAt iteModel
  beta_reduce
  obtain ⟨hFC, hJC⟩ := hC
  obtain ⟨hFD, hJD⟩ := hD
  generalize htb : (if x.eval ρ then tc ρ else td ρ) = tb
  have hmx : max (if x.eval ρ then tc ρ else 0) ((if (!x.eval ρ) then td ρ else 0) + 1) ≤ tb + 1 := by
    subst htb; cases x.eval ρ <;> simp
  have htc : x.eval ρ = true → tc ρ = tb := fun hv => by rw [← htb, hv]; rfl
  have htd : x.eval ρ = false → td ρ = tb := fun hv => by rw [← htb, hv]; rfl
  -- the condition
  have hX' := hX.mono
    (Pre' := fun c₀ => c₀.pc = o ∧ (FramePre w enc ρ offs hb dst room
      (tx ρ + tb + 6) c₀ ∧ compFitsW w enc A (Comp.ite x c d) ρ))
    (fun c₀ h => ⟨h.1, FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1)
      h.2.1 (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by omega),
      (fits_iteC.1 h.2.2).1⟩) (fun _ _ _ h => h) le_rfl
  have keyX : ∀ c₀, FramePre w enc ρ offs hb dst room (tx ρ + tb + 6) c₀ →
      FrameDiscipline w enc .bool hb (dst + 1) (room - 1) (tx ρ) c₀ (x.eval ρ) (gX c₀) →
      Mid dst room (tx ρ) c₀ (gX c₀) ∧
      FramePre w enc ρ offs hb dst room (tb + 6) (gX c₀) ∧
      (gX c₀).data.mem ((gX c₀).data.regs regFp + (dst + 1)) = if x.eval ρ then 1 else 0 := by
    intro c₀ hP hd
    have hm := (Mid.ofDisc hd).widen (dst := dst) (room := room) (by omega) (by omega)
    exact ⟨hm, FramePre.mono_head (pre_of_mid hP hm (by omega) le_rfl le_rfl) (by omega),
      disc_repr hd⟩
  -- the head
  have hH := straight_det (spec := wireSpec I) (w := w) (M := M) (iteHead dst) hhead
  rw [iteHead_length] at hH
  have hXH := seq_det hX' hH (fun c₀ _ hP hq => by
    obtain ⟨-, k2, -⟩ := keyX c₀ hP.1 hq.2
    have hpf := pre_fits k2
    exact iteHead_safe dst _ (hpf.1 1 (by omega)).1 (hpf.1 1 (by omega)).2
      (by have := fits_one k2; unfold Fits at this ⊢; omega))
  -- the branch (each arm needed only when taken)
  have hBr := JSpec_iteB (I := I) (w := w) (M := M) (p := p) (o := o + (lx + 4))
    (RAMCond.lt r3 r2) (x.eval ρ)
    (Pre := fun c₁ => FramePre w enc ρ offs hb dst room (tb + 2) c₁ ∧
      compFitsW w enc A (Comp.ite x c d) ρ ∧ c₁.data.regs r3 = 0 ∧
      c₁.data.regs r2 = if x.eval ρ then 1 else 0)
    hbr hj (JSpec_cond (x.eval ρ) (fun _ => hJC)) (JSpec_cond (!x.eval ρ) (fun _ => hJD))
    (fun c₁ _ ⟨_, _, h3, h2⟩ => by cases hv : x.eval ρ <;> simp [condHolds, h3, h2, hv])
    (fun c₁ _ ⟨hF, hfit, _, _⟩ hv => ⟨hv, FramePre.mono_head hF (by rw [htc hv]; omega), by
      have := (fits_iteC.1 hfit).2; simpa [hv] using this⟩)
    (fun c₁ _ ⟨hF, hfit, _, _⟩ hv => ⟨by simp [hv],
      FramePre.mono_head hF (by rw [htd hv]; omega), by
      have := (fits_iteC.1 hfit).2; simpa [hv] using this⟩)
  have hAll := JSpec_pre hXH hBr (fun c₀ _ hP hq => by
    obtain ⟨⟨-, hd⟩, -⟩ := hq
    obtain ⟨-, k2, k3⟩ := keyX c₀ hP.1 hd
    obtain ⟨f1, f2, f3, f4, f5⟩ := iteHead_facts dst (gX c₀)
    exact ⟨FramePre.mono_head (framePre_congr f2 f3 f1 k2) (by omega), hP.2, f5,
      by rw [f4, k3]⟩)
  refine ⟨fun c₀ => ?_, hAll.mono (fun c₀ h => ⟨h.1, h.2⟩) ?_ (by omega)⟩
  · rw [wireEvalA_ite]
    cases hv : x.eval ρ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [guardRun_obind]
      simp only [guardRun_pure, obind_pure_comp, Functor.map_map, Option.map_map]
      exact hFD _
    · exact hFC _
  · rintro c₀ v c' ⟨hP, hfit⟩ ⟨⟨⟨hqX, hdX⟩, -⟩, hBrD⟩
    obtain ⟨hmX, -, k3⟩ := keyX c₀ hP hdX
    obtain ⟨f1, f2, f3, f4, f5⟩ := iteHead_facts dst (gX c₀)
    have hm2 := mid_congr hmX f2 f3 f1
    cases hv : x.eval ρ
    · have := htd hv
      simp only [hv, Bool.false_eq_true, ↓reduceIte] at hBrD
      obtain ⟨c₁, ⟨hd, hg⟩, rfl⟩ := hBrD
      have hm := hm2.trans (mid_goto_right (q := o + (lx + 4) + (ld + 2 + lc))
        (mid_goto_left (Mid.ofDisc hd)))
      refine ⟨hm.discipline (by omega) ?_, by rw [wireEval_ite, hv]; exact hg⟩
      rw [← hm.1]; exact disc_repr hd
    · have := htc hv
      simp only [hv, ↓reduceIte] at hBrD
      obtain ⟨hd, hg⟩ := hBrD
      have hm := hm2.trans (mid_goto_left (Mid.ofDisc hd))
      refine ⟨hm.discipline (by omega) ?_, by rw [wireEval_ite, hv]; exact hg⟩
      rw [← hm.1]; exact disc_repr hd

/-- **`ite` template.** Layout as `ExprOK_ite`: condition into slot `dst + 1` (`lx`), `iteHead`
(4), `branch` (1), else arm `d` (`ld`), `jump` (1), then arm `c` (`lc`); both arms into slot `dst`
with the full window. Time `tx ρ + (if x.eval ρ then tc ρ else td ρ) + 6` (only the taken
arm is paid). -/
theorem CompOKG_ite {Γ : List (Ty S)} {t : Ty S} (x : Expr O Γ .bool) (c d : Comp O I Γ t)
    (offs : Slots) (dst room o lx lc ld : Nat) (tx tc td : Env Γ → Nat) (hroom : 2 ≤ room)
    (hX : ExprOK w M enc p o lx x offs (dst + 1) (room - 1) tx)
    (hhead : BlockAt p (o + lx) (iteHead dst))
    (hbr : p[o + (lx + 4)]? = some (.branch (.lt r3 r2) (o + (lx + 4) + ld + 2)))
    (hD : CompOKG w M enc A p (o + (lx + 4) + 1) ld d offs dst room td)
    (hj : p[o + (lx + 4) + 1 + ld]? = some (.jump (o + (lx + 4) + (ld + 2 + lc))))
    (hC : CompOKG w M enc A p (o + (lx + 4) + ld + 2) lc c offs dst room tc) :
    CompOKG w M enc A p o (lx + 4 + (ld + 2 + lc)) (Comp.ite x c d) offs dst room
      (fun ρ => tx ρ + (if x.eval ρ then tc ρ else td ρ) + 6) := by
  intro ρ hb
  obtain ⟨gX, hX'⟩ := hX ρ hb (spec := wireSpec I)
  obtain ⟨FC, hC'⟩ := hC ρ hb
  obtain ⟨FD, hD'⟩ := hD ρ hb
  exact ⟨_, CompOKG_ite_of x c d offs dst room o lx lc ld tx tc td hroom ρ hb hX' hhead hbr hD'
    hj hC'⟩

/-! ## 4. Case analysis: `caseOpt`, `caseSum` -/

/-- The copy finisher after a body run in frame `d :: offs` into slot `dst'` (generalizes
`bind_keyC`). -/
theorem keyC_gen {Γ : List (Ty S)} {u : Ty S} {ρ : Env Γ} {v : u.denote} {offs : Slots}
    {hb dst' room' tB : Nat} {c₁ c₂ : RAMCfg numRegs} {dst : Nat} (hd' : dst < dst')
    (hroom : 1 ≤ room')
    (hP : FramePre w enc ρ offs hb dst' room' tB c₁)
    (hd : FrameDiscipline w enc u hb dst' room' tB c₁ v c₂)
    (hdst : Fits w dst) :
    SafeAll w (copyFin dst' dst) c₂ ∧
      FinPost w enc u hb dst (copyFin dst' dst).length v c₂ (execs (copyFin dst' dst) c₂) := by
  have hF2 := pre_of_mid hP (Mid.ofDisc hd) le_rfl le_rfl le_rfl
  have hpf := pre_fits hF2
  have h0 := hpf.1 0 (by omega)
  obtain ⟨-, -, -, hw, -, -, -⟩ := hF2
  have f1 := h0.1
  have f2 := h0.2
  have hfp := (Mid.ofDisc hd).1
  exact copyFin_spec dst' hb dst v c₂ (by simpa using f1) (by simpa using f2) hdst
    (by unfold Fits at f2 ⊢; omega) (by omega) (disc_repr hd)

omit [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)] in
/-- Body precondition after `payloadCopy dst i 2` in a binder arm (slot `dst + 2` bound to `v`,
body into slot `dst + 3` with window `room - 3`). -/
theorem armBind_keyP {Γ : List (Ty S)} {t u : Ty S} {ρ : Env Γ} {hb : Nat} {v : t.denote}
    {cm : Comp O I Γ u} {offs : Slots} {dst room T : Nat} {tS : Env (t :: Γ) → Nat}
    {Q : RAMCfg numRegs → Prop} (hroom : 4 ≤ room) (hT : 9 + tS (.cons v ρ) + 6 ≤ T)
    (hv : ∀ c, Q c → compFitsW w enc A cm ρ → EnvFitsW w enc ρ → ValFitsW w enc t v)
    {c c' : RAMCfg numRegs} (hF : FramePre w enc ρ offs hb dst room T c)
    (hfit : compFitsW w enc A cm ρ) (hq : Q c) (hm : Mid dst room 0 c c')
    (hr : Repr w enc hb (c'.data.regs regHp) c'.data.mem t v (c'.data.mem (c'.data.regs regFp + (dst + 2)))) :
    FramePre w enc (.cons v ρ) ((dst + 2) :: offs) hb (dst + 3) (room - 3) (tS (.cons v ρ)) c' := by
  have hF' := pre_of_mid (dst' := dst + 3) (room' := room - 3) hF hm (Nat.zero_le _)
    (by omega) (by omega)
  obtain ⟨hF0, ho, hb0, hw, hbh, hfit0, henv⟩ := hF
  obtain ⟨hF1, ho1, hb1, hw1, hbh1, hfit1, henv1⟩ := hF'
  refine ⟨⟨hr, hF1⟩, ?_, hb1, hw1, hbh1, ?_, ⟨hv c hq hfit henv, henv1⟩⟩
  · intro o' ho'
    rcases List.mem_cons.mp ho' with h | h
    · omega
    · have := ho o' h; omega
  · unfold Fits at hfit1 ⊢
    exact Nat.lt_of_le_of_lt (by omega) hfit1

/-- The block model of `armBindC`, from the body witness `Fs`: run `payloadCopy dst i 2`, then
`Fs`, then `copyFin (dst + 3) dst`. -/
@[expose] def armBindModel {u : Ty S} (dst i : Nat)
    (Fs : RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (u.denote × RAMCfg numRegs)))
    (c : RAMCfg numRegs) : OracleComp (unifSpec + wireSpec I) (Option (u.denote × RAMCfg numRegs)) :=
  obind (Fs (execs (payloadCopy dst i 2) c))
    (fun vc => pure (some (vc.1, execs (copyFin (dst + 3) dst) vc.2)))

/-- **Binder arm, exposing form.** As `armBindC`, with named body witness `Fs`; the witness is
`armBindModel dst i Fs`. -/
theorem armBindC_of {Γ : List (Ty S)} {t u : Ty S} (ρ : Env Γ) (hb : Nat) (v : t.denote)
    (cm : Comp O I Γ u) (s : Comp O I (t :: Γ) u) (offs : Slots) (dst room o i ls T : Nat)
    (tS : Env (t :: Γ) → Nat) (Q : RAMCfg numRegs → Prop) (hroom : 4 ≤ room) (hi : i ≤ 1)
    (hT : 9 + tS (.cons v ρ) + 6 ≤ T)
    (hQ : ∀ c, Q c → c.data.mem (c.data.regs regFp + (dst + 1)) + i + 1 ≤ c.data.regs regHp ∧
      Repr w enc hb (c.data.regs regHp) c.data.mem t v
        (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + i)))
    (hv : ∀ c, Q c → compFitsW w enc A cm ρ → EnvFitsW w enc ρ → ValFitsW w enc t v)
    (hs : ∀ c, Q c → compFitsW w enc A cm ρ → compFitsW w enc A s (.cons v ρ))
    (hW : wireEval cm ρ = wireEval s (.cons v ρ))
    (hpc : BlockAt p o (payloadCopy dst i 2))
    {Fs : RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (u.denote × RAMCfg numRegs))}
    (hS : CompOKGAt w M enc A p (o + 9) ls s ((dst + 2) :: offs) (dst + 3) (room - 3) tS
      (.cons v ρ) hb Fs)
    (hfin : BlockAt p (o + 9 + ls) (copyFin (dst + 3) dst)) :
    (∀ c, Option.map Prod.fst <$> guardRun I A (armBindModel dst i Fs c) = wireEvalA I A cm ρ) ∧
      JSpec (spec := wireSpec I) w M p o (9 + ls + 6)
        (fun c => FramePre w enc ρ offs hb dst room T c ∧ compFitsW w enc A cm ρ ∧ Q c)
        (fun c v' c' => FrameDiscipline w enc u hb dst room T c v' c' ∧
          v' ∈ gsupp I A (wireEval cm ρ))
        (9 + tS (.cons v ρ) + 6) (armBindModel dst i Fs) := by
  unfold armBindModel
  obtain ⟨hFs, hJs⟩ := hS
  -- the payload copy
  have keyPC : ∀ c, FramePre w enc ρ offs hb dst room T c → Q c →
      SafeAll w (payloadCopy dst i 2) c ∧ Mid dst room 0 c (execs (payloadCopy dst i 2) c) ∧
      Repr w enc hb ((execs (payloadCopy dst i 2) c).data.regs regHp)
        (execs (payloadCopy dst i 2) c).data.mem t v
        ((execs (payloadCopy dst i 2) c).data.mem
          ((execs (payloadCopy dst i 2) c).data.regs regFp + (dst + 2))) := by
    intro c hF hq
    have hpf := pre_fits hF
    obtain ⟨hxh, hrx⟩ := hQ c hq
    exact payloadCopy_spec dst room i 2 hb v c (by omega) (by omega) hpf.1 hpf.2.2.2.1
      hpf.2.2.2.2 (by have := fits_one hF; unfold Fits at this ⊢; omega)
      (by have := hpf.2.1 0 (Nat.zero_le _); unfold Fits at this ⊢; omega) hrx
  have hP0 := straight_det (spec := wireSpec I) (w := w) (M := M) _ hpc
  rw [payloadCopy_length] at hP0
  have hP : BlockSpec (spec := wireSpec I) w M p o 9
      (fun c => FramePre w enc ρ offs hb dst room T c ∧ compFitsW w enc A cm ρ ∧ Q c)
      (fun c c' => c' = execs (payloadCopy dst i 2) c ∧
        (Mid dst room 0 c c' ∧ Repr w enc hb (c'.data.regs regHp) c'.data.mem t v
          (c'.data.mem (c'.data.regs regFp + (dst + 2)))))
      9 (fun c => pure (some (execs (payloadCopy dst i 2) c))) :=
    hP0.mono (fun c h => ⟨h.1, (keyPC c h.2.1 h.2.2.2).1⟩)
      (fun c c' h ⟨hpc', hc', _⟩ => by
        subst hc'; exact ⟨hpc', rfl, (keyPC c h.2.1 h.2.2.2).2⟩) le_rfl
  -- body, then the copy
  have hC0 := straight_det (spec := wireSpec I) (w := w) (M := M) (copyFin (dst + 3) dst) hfin
  rw [copyFin_length] at hC0
  have hBC := JSpec.bind (hJs.mono (Pre' := fun c₁ => FramePre w enc (.cons v ρ)
        ((dst + 2) :: offs) hb (dst + 3) (room - 3) (tS (.cons v ρ)) c₁ ∧
        compFitsW w enc A s (.cons v ρ)) (fun _ h => h) (fun _ _ _ _ h => h) le_rfl)
    (fun v' => JSpec.ofDet v' (execs (copyFin (dst + 3) dst)) hC0)
    (fun c₁ v' c₂ _ h _ hd => by
      have hpf := pre_fits h.1
      exact (keyC_gen (dst := dst) (by omega) (by omega) h.1 hd.1
        (by have := hpf.1 0 (by omega); unfold Fits at this ⊢; omega)).1)
  have hAll := JSpec_pre hP hBC (fun c _ ⟨hF, hfit, hq⟩ ⟨hm, hr⟩ =>
    ⟨armBind_keyP hroom hT hv hF hfit hq hm hr, hs c hq hfit⟩)
  rw [show 9 + (ls + 6) = 9 + ls + 6 by omega, show 9 + (tS (.cons v ρ) + 6) = 9 + tS (.cons v ρ) + 6 by omega] at hAll
  refine ⟨fun c => ?_, hAll.mono (fun _ h => h) ?_ le_rfl⟩
  · rw [guardRun_obind]
    simp only [guardRun_pure, obind_pure_comp, Functor.map_map, Option.map_map]
    refine Eq.trans ?_ ((hFs (execs (payloadCopy dst i 2) c)).trans
      (by unfold wireEvalA; rw [hW]))
    rfl
  · rintro c v' c' ⟨hF, hfit, hq⟩ ⟨⟨hm, hr⟩, v₁, c₁, -, ⟨hd, hg⟩, h2, -⟩
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    have hK := armBind_keyP hroom hT hv hF hfit hq hm hr
    have hpf := pre_fits hK
    have hfp := (keyC_gen (dst := dst) (by omega) (by omega) hK hd
      (by have := hpf.1 0 (by omega); unfold Fits at this ⊢; omega)).2
    have hm2 := (Mid.ofDisc hd).widen (dst := dst) (room := room) (by omega) (by omega)
    refine ⟨FinPost.discipline (hm.trans hm2) (by omega) hfp
      (by rw [copyFin_length]; omega), by rw [hW]; exact hg⟩

/-- **Binder arm.** `payloadCopy dst i 2` (the payload word `mem[x + i]` of the scrutinee pointer
`x` in slot `dst + 1` into slot `dst + 2`), the body `s` in frame `(dst + 2) :: offs` into slot
`dst + 3`, then `copyFin (dst + 3) dst`. Joint spec with model `F` whose guard is the body's, and
time `9 + tS (v :: ρ) + 6`. -/
theorem armBindC {Γ : List (Ty S)} {t u : Ty S} (ρ : Env Γ) (hb : Nat) (v : t.denote)
    (cm : Comp O I Γ u) (s : Comp O I (t :: Γ) u) (offs : Slots) (dst room o i ls T : Nat)
    (tS : Env (t :: Γ) → Nat) (Q : RAMCfg numRegs → Prop) (hroom : 4 ≤ room) (hi : i ≤ 1)
    (hT : 9 + tS (.cons v ρ) + 6 ≤ T)
    (hQ : ∀ c, Q c → c.data.mem (c.data.regs regFp + (dst + 1)) + i + 1 ≤ c.data.regs regHp ∧
      Repr w enc hb (c.data.regs regHp) c.data.mem t v
        (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + i)))
    (hv : ∀ c, Q c → compFitsW w enc A cm ρ → EnvFitsW w enc ρ → ValFitsW w enc t v)
    (hs : ∀ c, Q c → compFitsW w enc A cm ρ → compFitsW w enc A s (.cons v ρ))
    (hW : wireEval cm ρ = wireEval s (.cons v ρ))
    (hpc : BlockAt p o (payloadCopy dst i 2))
    (hS : CompOKG w M enc A p (o + 9) ls s ((dst + 2) :: offs) (dst + 3) (room - 3) tS)
    (hfin : BlockAt p (o + 9 + ls) (copyFin (dst + 3) dst)) :
    ∃ F : RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (u.denote × RAMCfg numRegs)),
      (∀ c, Option.map Prod.fst <$> guardRun I A (F c) = wireEvalA I A cm ρ) ∧
      JSpec (spec := wireSpec I) w M p o (9 + ls + 6)
        (fun c => FramePre w enc ρ offs hb dst room T c ∧ compFitsW w enc A cm ρ ∧ Q c)
        (fun c v' c' => FrameDiscipline w enc u hb dst room T c v' c' ∧
          v' ∈ gsupp I A (wireEval cm ρ))
        (9 + tS (.cons v ρ) + 6) F := by
  obtain ⟨Fs, hS'⟩ := hS (.cons v ρ) hb
  exact ⟨_, armBindC_of ρ hb v cm s offs dst room o i ls T tS Q hroom hi hT hQ hv hs hW hpc hS'
    hfin⟩

/-- The block model of `caseGenC`, from the scrutinee step `gS`, straight-line `head`, branch bit
`b`, and arm witnesses `FE` (else/false) and `FT` (then/true). -/
@[expose] def caseGenModel {t : Ty S} (head : List (RAMInstr numRegs)) (o ls hl le lt : Nat) (b : Bool)
    (gS : RAMCfg numRegs → RAMCfg numRegs)
    (FE FT : RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (t.denote × RAMCfg numRegs)))
    (c₀ : RAMCfg numRegs) : OracleComp (unifSpec + wireSpec I) (Option (t.denote × RAMCfg numRegs)) :=
  if b then FT (goto (execs head (gS c₀)) (o + (ls + hl) + le + 2))
  else obind (FE (goto (execs head (gS c₀)) (o + (ls + hl) + 1)))
    (fun vc => pure (some (vc.1, goto vc.2 (o + (ls + hl) + (le + 2 + lt)))))

/-- **Generic Comp-level two-way case, exposing form.** As `caseGenC`, at a fixed `ρ`/`hb` with
named scrutinee step `gS` and arm witnesses `FE`, `FT`; the witness is
`caseGenModel head o ls hl le lt (bsel ρ) gS FE FT`. -/
theorem caseGenC_of {Γ : List (Ty S)} {ts t : Ty S} (cm : Comp O I Γ t) (e : Expr O Γ ts)
    (bsel : Env Γ → Bool) (head : List (RAMInstr numRegs)) (dec : (Nat → Nat) → Nat → Nat)
    (offs : Slots) (dst room o ls hl le lt : Nat) (tS tArm : Env Γ → Nat) (hroom : 2 ≤ room)
    (hfits : ∀ ρ, compFitsW w enc A cm ρ → exprFitsW w enc e ρ)
    (ρ : Env Γ) (hb : Nat) {gS : RAMCfg numRegs → RAMCfg numRegs}
    {FE FT : RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (t.denote × RAMCfg numRegs))}
    (hS : BlockSpec (spec := wireSpec I) w M p o ls
      (fun c => FramePre w enc ρ offs hb (dst + 1) (room - 1) (tS ρ) c ∧ exprFitsW w enc e ρ)
      (fun c c' => c' = gS c ∧ c'.queries = c.queries ∧
        FrameDiscipline w enc ts hb (dst + 1) (room - 1) (tS ρ) c (e.eval ρ) c')
      (tS ρ) (fun c => pure (some (gS c))))
    (hhead : BlockAt p (o + ls) head) (hhl : head.length = hl)
    (hmem : ∀ c : RAMCfg numRegs, (execs head c).data.mem = c.data.mem)
    (hfp : ∀ c : RAMCfg numRegs, (execs head c).data.regs regFp = c.data.regs regFp)
    (hhp : ∀ c : RAMCfg numRegs, (execs head c).data.regs regHp = c.data.regs regHp)
    (h3 : ∀ c : RAMCfg numRegs, (execs head c).data.regs r3 = 0)
    (h2 : ∀ c : RAMCfg numRegs, (execs head c).data.regs r2 = dec c.data.mem (c.data.regs regFp))
    (hdec : ∀ c : RAMCfg numRegs,
      Repr w enc hb (c.data.regs regHp) c.data.mem ts (e.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 1))) →
      (0 < dec c.data.mem (c.data.regs regFp) ↔ bsel ρ = true))
    (hsafe : ∀ c : RAMCfg numRegs,
      FramePre w enc ρ offs hb dst room hl c →
      Repr w enc hb (c.data.regs regHp) c.data.mem ts (e.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 1))) → SafeAll w head c)
    (hbr : p[o + (ls + hl)]? = some (.branch (.lt r3 r2) (o + (ls + hl) + le + 2)))
    (hE : (bsel ρ = false → ∀ c, Option.map Prod.fst <$> guardRun I A (FE c) = wireEvalA I A cm ρ) ∧
      JSpec (spec := wireSpec I) w M p (o + (ls + hl) + 1) le
        (fun c => bsel ρ = false ∧ FramePre w enc ρ offs hb dst room (tArm ρ) c ∧
          compFitsW w enc A cm ρ ∧ Repr w enc hb (c.data.regs regHp) c.data.mem ts (e.eval ρ)
            (c.data.mem (c.data.regs regFp + (dst + 1))))
        (fun c v c' => FrameDiscipline w enc t hb dst room (tArm ρ) c v c' ∧
          v ∈ gsupp I A (wireEval cm ρ))
        (tArm ρ) FE)
    (hj : p[o + (ls + hl) + 1 + le]? = some (.jump (o + (ls + hl) + (le + 2 + lt))))
    (hT : (bsel ρ = true → ∀ c, Option.map Prod.fst <$> guardRun I A (FT c) = wireEvalA I A cm ρ) ∧
      JSpec (spec := wireSpec I) w M p (o + (ls + hl) + le + 2) lt
        (fun c => bsel ρ = true ∧ FramePre w enc ρ offs hb dst room (tArm ρ) c ∧
          compFitsW w enc A cm ρ ∧ Repr w enc hb (c.data.regs regHp) c.data.mem ts (e.eval ρ)
            (c.data.mem (c.data.regs regFp + (dst + 1))))
        (fun c v c' => FrameDiscipline w enc t hb dst room (tArm ρ) c v c' ∧
          v ∈ gsupp I A (wireEval cm ρ))
        (tArm ρ) FT) :
    CompOKGAt w M enc A p o (ls + hl + (le + 2 + lt)) cm offs dst room
      (fun ρ => tS ρ + (hl + (tArm ρ + 2))) ρ hb
      (caseGenModel head o ls hl le lt (bsel ρ) gS FE FT) := by
  unfold CompOKGAt caseGenModel
  beta_reduce
  obtain ⟨hFE, hJE⟩ := hE
  obtain ⟨hFT, hJT⟩ := hT
  have hmx : max (tArm ρ) (tArm ρ + 1) = tArm ρ + 1 := max_eq_right (Nat.le_succ _)
  have hS' := hS.mono
    (Pre' := fun c => c.pc = o ∧ (FramePre w enc ρ offs hb dst room
      (tS ρ + (hl + (tArm ρ + 2))) c ∧ compFitsW w enc A cm ρ))
    (fun c h => ⟨h.1, FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1)
      h.2.1 (Mid.refl dst room c) (Nat.zero_le _) (by omega) (by omega)) (by omega),
      hfits ρ h.2.2⟩) (fun _ _ _ h => h) le_rfl
  have keyS : ∀ c, FramePre w enc ρ offs hb dst room (tS ρ + (hl + (tArm ρ + 2))) c →
      FrameDiscipline w enc ts hb (dst + 1) (room - 1) (tS ρ) c (e.eval ρ) (gS c) →
      Mid dst room (tS ρ) c (gS c) ∧
      FramePre w enc ρ offs hb dst room (hl + (tArm ρ + 2)) (gS c) ∧
      Repr w enc hb ((gS c).data.regs regHp) (gS c).data.mem ts (e.eval ρ)
        ((gS c).data.mem ((gS c).data.regs regFp + (dst + 1))) := by
    intro c hP hd
    have hm := (Mid.ofDisc hd).widen (dst := dst) (room := room) (by omega) (by omega)
    exact ⟨hm, FramePre.mono_head (pre_of_mid hP hm (by omega) le_rfl le_rfl) (by omega),
      disc_repr hd⟩
  have hH := straight_det (spec := wireSpec I) (w := w) (M := M) head hhead
  rw [hhl] at hH
  have hSH := seq_det hS' hH (fun c _ hP hq => by
    obtain ⟨-, k2, k3⟩ := keyS c hP.1 hq.2
    exact hsafe _ (FramePre.mono_head k2 (by omega)) k3)
  have hBr := JSpec_iteB (I := I) (w := w) (M := M) (p := p) (o := o + (ls + hl))
    (RAMCond.lt r3 r2) (bsel ρ)
    (Pre := fun c => FramePre w enc ρ offs hb dst room (tArm ρ + 2) c ∧ compFitsW w enc A cm ρ ∧
      Repr w enc hb (c.data.regs regHp) c.data.mem ts (e.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 1))) ∧
      c.data.regs r3 = 0 ∧ c.data.regs r2 = dec c.data.mem (c.data.regs regFp))
    hbr hj hJT hJE
    (fun c _ ⟨_, _, hr, h3c, h2c⟩ => by
      have hd := hdec c hr
      cases hbs : bsel ρ
      · simp only [condHolds, h3c, h2c, decide_eq_false_iff_not]
        intro h; have := hd.1 h; rw [hbs] at this; exact Bool.false_ne_true this
      · simp only [condHolds, h3c, h2c, decide_eq_true_eq]
        exact hd.2 hbs)
    (fun c _ ⟨hF, hfit, hr, _, _⟩ hv => ⟨hv, FramePre.mono_head hF (by omega), hfit, hr⟩)
    (fun c _ ⟨hF, hfit, hr, _, _⟩ hv => ⟨hv, FramePre.mono_head hF (by omega), hfit, hr⟩)
  have hAll := JSpec_pre hSH hBr (fun c _ hP hq => by
    obtain ⟨⟨-, hd⟩, -⟩ := hq
    obtain ⟨-, k2, k3⟩ := keyS c hP.1 hd
    refine ⟨FramePre.mono_head (framePre_congr (hfp _) (hhp _) (hmem _) k2) (by omega), hP.2,
      ?_, h3 _, ?_⟩
    · rw [hhp, hmem, hfp]; exact k3
    · rw [h2, hmem, hfp])
  refine ⟨fun c₀ => ?_, hAll.mono (fun c₀ h => ⟨h.1, h.2⟩) ?_ (by omega)⟩
  · cases hbs : bsel ρ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [guardRun_obind]
      simp only [guardRun_pure, obind_pure_comp, Functor.map_map, Option.map_map]
      exact hFE hbs _
    · exact hFT hbs _
  · rintro c₀ v c' ⟨hP, hfit⟩ ⟨⟨⟨hqS, hdS⟩, -⟩, hBrD⟩
    obtain ⟨hmS, -, -⟩ := keyS c₀ hP hdS
    have hm2 := mid_congr hmS (hfp _) (hhp _) (hmem _)
    cases hbs : bsel ρ
    · simp only [hbs, Bool.false_eq_true, ↓reduceIte] at hBrD
      obtain ⟨c₁, ⟨hd, hg⟩, rfl⟩ := hBrD
      have hm := hm2.trans (mid_goto_right (q := o + (ls + hl) + (le + 2 + lt))
        (mid_goto_left (Mid.ofDisc hd)))
      refine ⟨hm.discipline (by omega) ?_, hg⟩
      rw [← hm2.1]; exact hd.2.2.2.1
    · simp only [hbs, ↓reduceIte] at hBrD
      obtain ⟨hd, hg⟩ := hBrD
      have hm := hm2.trans (mid_goto_left (Mid.ofDisc hd))
      refine ⟨hm.discipline (by omega) ?_, hg⟩
      rw [← hm2.1]; exact hd.2.2.2.1

/-- **Generic Comp-level two-way case.** Scrutinee `e` into slot `dst + 1`; a straight-line `head`
leaves a decision word in `r2` (positive iff `bsel ρ`) and `0` in `r3`; `branch (r3 < r2)`.
Each arm is a joint spec needed only when it is taken (`bsel ρ = false` for the else-arm, `true`
for the then-arm), with a guard equation for `cm`. Time `tS ρ + (hl + (tArm ρ + 2))`. -/
theorem caseGenC {Γ : List (Ty S)} {ts t : Ty S} (cm : Comp O I Γ t) (e : Expr O Γ ts)
    (bsel : Env Γ → Bool) (head : List (RAMInstr numRegs)) (dec : (Nat → Nat) → Nat → Nat)
    (offs : Slots) (dst room o ls hl le lt : Nat) (tS tArm : Env Γ → Nat) (hroom : 2 ≤ room)
    (hfits : ∀ ρ, compFitsW w enc A cm ρ → exprFitsW w enc e ρ)
    (hS : ExprOK w M enc p o ls e offs (dst + 1) (room - 1) tS)
    (hhead : BlockAt p (o + ls) head) (hhl : head.length = hl)
    (hmem : ∀ c : RAMCfg numRegs, (execs head c).data.mem = c.data.mem)
    (hfp : ∀ c : RAMCfg numRegs, (execs head c).data.regs regFp = c.data.regs regFp)
    (hhp : ∀ c : RAMCfg numRegs, (execs head c).data.regs regHp = c.data.regs regHp)
    (h3 : ∀ c : RAMCfg numRegs, (execs head c).data.regs r3 = 0)
    (h2 : ∀ c : RAMCfg numRegs, (execs head c).data.regs r2 = dec c.data.mem (c.data.regs regFp))
    (hdec : ∀ (ρ : Env Γ) (hb : Nat) (c : RAMCfg numRegs),
      Repr w enc hb (c.data.regs regHp) c.data.mem ts (e.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 1))) →
      (0 < dec c.data.mem (c.data.regs regFp) ↔ bsel ρ = true))
    (hsafe : ∀ (ρ : Env Γ) (hb : Nat) (c : RAMCfg numRegs),
      FramePre w enc ρ offs hb dst room hl c →
      Repr w enc hb (c.data.regs regHp) c.data.mem ts (e.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 1))) → SafeAll w head c)
    (hbr : p[o + (ls + hl)]? = some (.branch (.lt r3 r2) (o + (ls + hl) + le + 2)))
    (hE : ∀ (ρ : Env Γ) (hb : Nat),
      ∃ F : RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (t.denote × RAMCfg numRegs)),
      (bsel ρ = false → ∀ c, Option.map Prod.fst <$> guardRun I A (F c) = wireEvalA I A cm ρ) ∧
      JSpec (spec := wireSpec I) w M p (o + (ls + hl) + 1) le
        (fun c => bsel ρ = false ∧ FramePre w enc ρ offs hb dst room (tArm ρ) c ∧
          compFitsW w enc A cm ρ ∧ Repr w enc hb (c.data.regs regHp) c.data.mem ts (e.eval ρ)
            (c.data.mem (c.data.regs regFp + (dst + 1))))
        (fun c v c' => FrameDiscipline w enc t hb dst room (tArm ρ) c v c' ∧
          v ∈ gsupp I A (wireEval cm ρ))
        (tArm ρ) F)
    (hj : p[o + (ls + hl) + 1 + le]? = some (.jump (o + (ls + hl) + (le + 2 + lt))))
    (hT : ∀ (ρ : Env Γ) (hb : Nat),
      ∃ F : RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (t.denote × RAMCfg numRegs)),
      (bsel ρ = true → ∀ c, Option.map Prod.fst <$> guardRun I A (F c) = wireEvalA I A cm ρ) ∧
      JSpec (spec := wireSpec I) w M p (o + (ls + hl) + le + 2) lt
        (fun c => bsel ρ = true ∧ FramePre w enc ρ offs hb dst room (tArm ρ) c ∧
          compFitsW w enc A cm ρ ∧ Repr w enc hb (c.data.regs regHp) c.data.mem ts (e.eval ρ)
            (c.data.mem (c.data.regs regFp + (dst + 1))))
        (fun c v c' => FrameDiscipline w enc t hb dst room (tArm ρ) c v c' ∧
          v ∈ gsupp I A (wireEval cm ρ))
        (tArm ρ) F) :
    CompOKG w M enc A p o (ls + hl + (le + 2 + lt)) cm offs dst room
      (fun ρ => tS ρ + (hl + (tArm ρ + 2))) := by
  intro ρ hb
  obtain ⟨gS, hS'⟩ := hS ρ hb (spec := wireSpec I)
  obtain ⟨FE, hE'⟩ := hE ρ hb
  obtain ⟨FT, hT'⟩ := hT ρ hb
  exact ⟨_, caseGenC_of cm e bsel head dec offs dst room o ls hl le lt tS tArm hroom hfits ρ hb
    hS' hhead hhl hmem hfp hhp h3 h2 (hdec ρ hb) (hsafe ρ hb) hbr hE' hj hT'⟩

/-- The block model of `CompOKG_caseOpt`, from scrutinee step `gS`, none-arm witness `FN`, and
some-arm family `FB v`. -/
@[expose] def caseOptModel {t u : Ty S} (dst o ls ln lsb : Nat) (ev : Option t.denote)
    (gS : RAMCfg numRegs → RAMCfg numRegs)
    (FN : RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (u.denote × RAMCfg numRegs)))
    (FB : t.denote → RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (u.denote × RAMCfg numRegs))) :
    RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (u.denote × RAMCfg numRegs)) :=
  caseGenModel (iteHead dst) o ls 4 ln (9 + lsb + 6) ev.isSome gS FN
    (match ev with | none => fun _ => pure none | some v => armBindModel dst 0 (FB v))

/-- **`caseOpt` template, exposing form.** As `CompOKG_caseOpt`, at a fixed `ρ`/`hb` with named
sub-witnesses `gS`, `FN`, `FB`; the witness is `caseOptModel dst o ls ln lsb (e.eval ρ) gS FN FB`. -/
theorem CompOKG_caseOpt_of {Γ : List (Ty S)} {t u : Ty S} (e : Expr O Γ (.opt t)) (n : Comp O I Γ u)
    (s : Comp O I (t :: Γ) u) (offs : Slots) (dst room o ls ln lsb : Nat) (tE tN : Env Γ → Nat)
    (tSo : Env (t :: Γ) → Nat) (hroom : 4 ≤ room)
    (ρ : Env Γ) (hb : Nat) {gS : RAMCfg numRegs → RAMCfg numRegs}
    {FN : RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (u.denote × RAMCfg numRegs))}
    {FB : t.denote → RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (u.denote × RAMCfg numRegs))}
    (hS : BlockSpec (spec := wireSpec I) w M p o ls
      (fun c => FramePre w enc ρ offs hb (dst + 1) (room - 1) (tE ρ) c ∧ exprFitsW w enc e ρ)
      (fun c c' => c' = gS c ∧ c'.queries = c.queries ∧
        FrameDiscipline w enc (.opt t) hb (dst + 1) (room - 1) (tE ρ) c (e.eval ρ) c')
      (tE ρ) (fun c => pure (some (gS c))))
    (hhead : BlockAt p (o + ls) (iteHead dst))
    (hbr : p[o + (ls + 4)]? = some (.branch (.lt r3 r2) (o + (ls + 4) + ln + 2)))
    (hN : CompOKGAt w M enc A p (o + (ls + 4) + 1) ln n offs dst room tN ρ hb FN)
    (hj : p[o + (ls + 4) + 1 + ln]? = some (.jump (o + (ls + 4) + (ln + 2 + (9 + lsb + 6)))))
    (hpc : BlockAt p (o + (ls + 4) + ln + 2) (payloadCopy dst 0 2))
    (hB : ∀ v, CompOKGAt w M enc A p (o + (ls + 4) + ln + 2 + 9) lsb s ((dst + 2) :: offs)
      (dst + 3) (room - 3) tSo (.cons v ρ) hb (FB v))
    (hfin : BlockAt p (o + (ls + 4) + ln + 2 + 9 + lsb) (copyFin (dst + 3) dst)) :
    CompOKGAt w M enc A p o (ls + 4 + (ln + 2 + (9 + lsb + 6))) (Comp.caseOpt e n s) offs dst room
      (fun ρ => tE ρ + (4 + (caseOptArm e tN tSo ρ + 2))) ρ hb
      (caseOptModel dst o ls ln lsb (e.eval ρ) gS FN FB) := by
  unfold caseOptModel
  refine caseGenC_of (Comp.caseOpt e n s) e (fun ρ => (e.eval ρ).isSome) (iteHead dst)
    (fun mem fp => mem (fp + (dst + 1))) offs dst room o ls 4 ln (9 + lsb + 6) tE
    (caseOptArm e tN tSo) (by omega)
    (fun ρ h => by simp only [compFitsW] at h; exact h.1) ρ hb hS hhead (iteHead_length dst)
    (fun c => (iteHead_facts dst c).1) (fun c => (iteHead_facts dst c).2.1)
    (fun c => (iteHead_facts dst c).2.2.1) (fun c => (iteHead_facts dst c).2.2.2.2)
    (fun c => (iteHead_facts dst c).2.2.2.1)
    (fun c hr => by
      rcases hev : e.eval ρ with _ | v
      · rw [hev] at hr
        have : c.data.mem (c.data.regs regFp + (dst + 1)) = 0 := hr
        simp [this]
      · rw [hev] at hr
        have := (repr_opt_some hr).1
        simp [this])
    (fun c hF _ => by
      have hpf := pre_fits hF
      exact iteHead_safe dst _ (hpf.1 1 (by omega)).1 (hpf.1 1 (by omega)).2
        (by have := fits_one hF; unfold Fits at this ⊢; omega))
    hbr ?_ hj ?_
  · -- none-arm
    rcases hev : e.eval ρ with _ | v
    · obtain ⟨hF, hJ⟩ := hN
      have ht : caseOptArm e tN tSo ρ = tN ρ := by simp [caseOptArm, hev]
      have hW : wireEval (Comp.caseOpt e n s) ρ = wireEval n ρ := by simp only [wireEval, hev]
      refine ⟨fun _ c => by rw [hF c]; unfold wireEvalA; rw [hW], ?_⟩
      rw [ht]
      refine hJ.mono (fun c h => ⟨h.2.1, ?_⟩) (fun c v c' _ h => ⟨h.1, by rw [hW]; exact h.2⟩)
        le_rfl
      have := h.2.2.1; simp only [compFitsW, hev] at this; exact this.2
    · exact ⟨fun h => by simp at h, JSpec.vacuous (fun c h => by simp at h)⟩
  · -- some-arm
    rcases hev : e.eval ρ with _ | v
    · exact ⟨fun h => by simp at h, JSpec.vacuous (fun c h => by simp at h)⟩
    · have ht : caseOptArm e tN tSo ρ = 9 + tSo (.cons v ρ) + 6 := by
        simp [caseOptArm, hev]; omega
      obtain ⟨hF, hJ⟩ := armBindC_of ρ hb v (Comp.caseOpt e n s) s offs dst room
        (o + (ls + 4) + ln + 2) 0 lsb (caseOptArm e tN tSo ρ) tSo
        (fun c => Repr w enc hb (c.data.regs regHp) c.data.mem (.opt t) (some v)
          (c.data.mem (c.data.regs regFp + (dst + 1)))) hroom (Nat.zero_le _) (by omega)
        (fun c hq => by
          obtain ⟨-, -, hxh, hrx⟩ := repr_opt_some hq
          exact ⟨by omega, by simpa using hrx⟩)
        (fun c _ hfit henv => by
          have hfx : exprFitsW w enc e ρ := by simp only [compFitsW] at hfit; exact hfit.1
          have h1 := exprFitsW_val w enc e ρ henv hfx
          rw [hev] at h1; exact h1)
        (fun c _ hfit => by simp only [compFitsW, hev] at hfit; exact hfit.2)
        (by simp only [wireEval, hev]) hpc (hB v) hfin
      refine ⟨fun _ => hF, ?_⟩
      rw [ht] at hJ ⊢
      refine hJ.mono (fun c h => ⟨h.2.1, h.2.2.1, ?_⟩) (fun _ _ _ _ h => h) le_rfl
      exact h.2.2.2

/-- **`caseOpt` template.** Layout as `ExprOK_caseOpt` (`codeCaseOpt`): scrutinee into slot
`dst + 1` (`ls`), `iteHead` (4), `branch`, none-arm `n` into slot `dst` (`ln`), `jump`, then the
some-arm: `payloadCopy dst 0 2` (9), `s` in frame `(dst + 2) :: offs` into slot `dst + 3` (`lsb`),
`copyFin (dst + 3) dst` (6). Time `tE ρ + (4 + (caseOptArm e tN tSo ρ + 2))`. -/
theorem CompOKG_caseOpt {Γ : List (Ty S)} {t u : Ty S} (e : Expr O Γ (.opt t)) (n : Comp O I Γ u)
    (s : Comp O I (t :: Γ) u) (offs : Slots) (dst room o ls ln lsb : Nat) (tE tN : Env Γ → Nat)
    (tSo : Env (t :: Γ) → Nat) (hroom : 4 ≤ room)
    (hS : ExprOK w M enc p o ls e offs (dst + 1) (room - 1) tE)
    (hhead : BlockAt p (o + ls) (iteHead dst))
    (hbr : p[o + (ls + 4)]? = some (.branch (.lt r3 r2) (o + (ls + 4) + ln + 2)))
    (hN : CompOKG w M enc A p (o + (ls + 4) + 1) ln n offs dst room tN)
    (hj : p[o + (ls + 4) + 1 + ln]? = some (.jump (o + (ls + 4) + (ln + 2 + (9 + lsb + 6)))))
    (hpc : BlockAt p (o + (ls + 4) + ln + 2) (payloadCopy dst 0 2))
    (hB : CompOKG w M enc A p (o + (ls + 4) + ln + 2 + 9) lsb s ((dst + 2) :: offs) (dst + 3)
      (room - 3) tSo)
    (hfin : BlockAt p (o + (ls + 4) + ln + 2 + 9 + lsb) (copyFin (dst + 3) dst)) :
    CompOKG w M enc A p o (ls + 4 + (ln + 2 + (9 + lsb + 6))) (Comp.caseOpt e n s) offs dst room
      (fun ρ => tE ρ + (4 + (caseOptArm e tN tSo ρ + 2))) := by
  intro ρ hb
  obtain ⟨gS, hS'⟩ := hS ρ hb (spec := wireSpec I)
  obtain ⟨FN, hN'⟩ := hN ρ hb
  choose FB hB' using fun v : t.denote => hB (.cons v ρ) hb
  exact ⟨_, CompOKG_caseOpt_of e n s offs dst room o ls ln lsb tE tN tSo hroom ρ hb hS' hhead hbr
    hN' hj hpc hB' hfin⟩

/-- The block model of `CompOKG_caseSum`, from scrutinee step `gS` and arm families `FL a`, `FR b`. -/
@[expose] def caseSumModel {t u v : Ty S} (dst o ls ll lr : Nat) (ev : t.denote ⊕ u.denote)
    (gS : RAMCfg numRegs → RAMCfg numRegs)
    (FL : t.denote → RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (v.denote × RAMCfg numRegs)))
    (FR : u.denote → RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (v.denote × RAMCfg numRegs))) :
    RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (v.denote × RAMCfg numRegs)) :=
  caseGenModel (sumHead dst) o ls 7 (9 + ll + 6) (9 + lr + 6) ev.isRight gS
    (match ev with | .inl a => armBindModel dst 1 (FL a) | .inr _ => fun _ => pure none)
    (match ev with | .inl _ => fun _ => pure none | .inr b => armBindModel dst 1 (FR b))

/-- **`caseSum` template, exposing form.** As `CompOKG_caseSum`, at a fixed `ρ`/`hb` with named
sub-witnesses `gS`, `FL`, `FR`; the witness is `caseSumModel dst o ls ll lr (e.eval ρ) gS FL FR`. -/
theorem CompOKG_caseSum_of {Γ : List (Ty S)} {t u v : Ty S} (e : Expr O Γ (.sum t u))
    (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v) (offs : Slots) (dst room o ls ll lr : Nat)
    (tE : Env Γ → Nat) (tL : Env (t :: Γ) → Nat) (tR : Env (u :: Γ) → Nat) (hroom : 4 ≤ room)
    (ρ : Env Γ) (hb : Nat) {gS : RAMCfg numRegs → RAMCfg numRegs}
    {FL : t.denote → RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (v.denote × RAMCfg numRegs))}
    {FR : u.denote → RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (v.denote × RAMCfg numRegs))}
    (hS : BlockSpec (spec := wireSpec I) w M p o ls
      (fun c => FramePre w enc ρ offs hb (dst + 1) (room - 1) (tE ρ) c ∧ exprFitsW w enc e ρ)
      (fun c c' => c' = gS c ∧ c'.queries = c.queries ∧
        FrameDiscipline w enc (.sum t u) hb (dst + 1) (room - 1) (tE ρ) c (e.eval ρ) c')
      (tE ρ) (fun c => pure (some (gS c))))
    (hhead : BlockAt p (o + ls) (sumHead dst))
    (hbr : p[o + (ls + 7)]? = some (.branch (.lt r3 r2) (o + (ls + 7) + (9 + ll + 6) + 2)))
    (hpcL : BlockAt p (o + (ls + 7) + 1) (payloadCopy dst 1 2))
    (hL : ∀ a, CompOKGAt w M enc A p (o + (ls + 7) + 1 + 9) ll l ((dst + 2) :: offs) (dst + 3)
      (room - 3) tL (.cons a ρ) hb (FL a))
    (hfinL : BlockAt p (o + (ls + 7) + 1 + 9 + ll) (copyFin (dst + 3) dst))
    (hj : p[o + (ls + 7) + 1 + (9 + ll + 6)]? =
      some (.jump (o + (ls + 7) + ((9 + ll + 6) + 2 + (9 + lr + 6)))))
    (hpcR : BlockAt p (o + (ls + 7) + (9 + ll + 6) + 2) (payloadCopy dst 1 2))
    (hR : ∀ b, CompOKGAt w M enc A p (o + (ls + 7) + (9 + ll + 6) + 2 + 9) lr r ((dst + 2) :: offs)
      (dst + 3) (room - 3) tR (.cons b ρ) hb (FR b))
    (hfinR : BlockAt p (o + (ls + 7) + (9 + ll + 6) + 2 + 9 + lr) (copyFin (dst + 3) dst)) :
    CompOKGAt w M enc A p o (ls + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6))) (Comp.caseSum e l r) offs
      dst room (fun ρ => tE ρ + (7 + (caseSumArm e tL tR ρ + 2))) ρ hb
      (caseSumModel dst o ls ll lr (e.eval ρ) gS FL FR) := by
  unfold caseSumModel
  refine caseGenC_of (Comp.caseSum e l r) e (fun ρ => (e.eval ρ).isRight) (sumHead dst)
    (fun mem fp => mem (mem (fp + (dst + 1)))) offs dst room o ls 7 (9 + ll + 6) (9 + lr + 6) tE
    (caseSumArm e tL tR) (by omega)
    (fun ρ h => by simp only [compFitsW] at h; exact h.1) ρ hb hS hhead (sumHead_length dst)
    (fun c => (sumHead_facts dst c).1) (fun c => (sumHead_facts dst c).2.1)
    (fun c => (sumHead_facts dst c).2.2.1) (fun c => (sumHead_facts dst c).2.2.2.2)
    (fun c => (sumHead_facts dst c).2.2.2.1)
    (fun c hr => by
      rcases hev : e.eval ρ with a | b
      · rw [hev] at hr
        have := (repr_sum_inl hr).2.2.2.1
        simp [this]
      · rw [hev] at hr
        have := (repr_sum_inr hr).2.2.2.1
        simp [this])
    (fun c hF hr => by
      have hpf := pre_fits hF
      have hxb : c.data.mem (c.data.regs regFp + (dst + 1)) + 2 ≤ c.data.regs regHp := by
        rcases hev : e.eval ρ with a | b
        · rw [hev] at hr; exact (repr_sum_inl hr).2.2.1
        · rw [hev] at hr; exact (repr_sum_inr hr).2.2.1
      exact sumHead_safe dst _ (hpf.1 1 (by omega)).1 (hpf.1 1 (by omega)).2
        (by have := fits_one hF; unfold Fits at this ⊢; omega)
        (by have := hpf.2.1 0 (Nat.zero_le _); unfold Fits at this ⊢; omega))
    hbr ?_ hj ?_
  · -- else-arm (tag 0): inl
    rcases hev : e.eval ρ with a | b
    · have ht : caseSumArm e tL tR ρ = 9 + tL (.cons a ρ) + 6 := by
        simp only [caseSumArm, hev]; omega
      obtain ⟨hF, hJ⟩ := armBindC_of ρ hb a (Comp.caseSum e l r) l offs dst room
        (o + (ls + 7) + 1) 1 ll (caseSumArm e tL tR ρ) tL
        (fun c => Repr w enc hb (c.data.regs regHp) c.data.mem (.sum t u) (.inl a)
          (c.data.mem (c.data.regs regFp + (dst + 1)))) hroom le_rfl (by omega)
        (fun c hq => by
          obtain ⟨-, -, hxh, -, hrx⟩ := repr_sum_inl hq
          exact ⟨by omega, hrx⟩)
        (fun c _ hfit henv => by
          have hfx : exprFitsW w enc e ρ := by simp only [compFitsW] at hfit; exact hfit.1
          have h1 := exprFitsW_val w enc e ρ henv hfx
          rw [hev] at h1; exact h1)
        (fun c _ hfit => by simp only [compFitsW, hev] at hfit; exact hfit.2)
        (by simp only [wireEval, hev]) hpcL (hL a) hfinL
      refine ⟨fun _ => hF, ?_⟩
      rw [ht] at hJ ⊢
      refine hJ.mono (fun c h => ⟨h.2.1, h.2.2.1, ?_⟩) (fun _ _ _ _ h => h) le_rfl
      exact h.2.2.2
    · exact ⟨fun h => by simp at h, JSpec.vacuous (fun c h => by simp at h)⟩
  · -- then-arm (tag 1): inr
    rcases hev : e.eval ρ with a | b
    · exact ⟨fun h => by simp at h, JSpec.vacuous (fun c h => by simp at h)⟩
    · have ht : caseSumArm e tL tR ρ = 9 + tR (.cons b ρ) + 6 := by
        simp only [caseSumArm, hev]; omega
      obtain ⟨hF, hJ⟩ := armBindC_of ρ hb b (Comp.caseSum e l r) r offs dst room
        (o + (ls + 7) + (9 + ll + 6) + 2) 1 lr (caseSumArm e tL tR ρ) tR
        (fun c => Repr w enc hb (c.data.regs regHp) c.data.mem (.sum t u) (.inr b)
          (c.data.mem (c.data.regs regFp + (dst + 1)))) hroom le_rfl (by omega)
        (fun c hq => by
          obtain ⟨-, -, hxh, -, hrx⟩ := repr_sum_inr hq
          exact ⟨by omega, hrx⟩)
        (fun c _ hfit henv => by
          have hfx : exprFitsW w enc e ρ := by simp only [compFitsW] at hfit; exact hfit.1
          have h1 := exprFitsW_val w enc e ρ henv hfx
          rw [hev] at h1; exact h1)
        (fun c _ hfit => by simp only [compFitsW, hev] at hfit; exact hfit.2)
        (by simp only [wireEval, hev]) hpcR (hR b) hfinR
      refine ⟨fun _ => hF, ?_⟩
      rw [ht] at hJ ⊢
      refine hJ.mono (fun c h => ⟨h.2.1, h.2.2.1, ?_⟩) (fun _ _ _ _ h => h) le_rfl
      exact h.2.2.2

/-- **`caseSum` template.** Layout as `ExprOK_caseSum` (`codeCaseSum`): scrutinee into slot
`dst + 1` (`ls`), `sumHead` (7), `branch`; inl-arm (tag 0): `payloadCopy dst 1 2`, `l` in frame
`(dst + 2) :: offs` into slot `dst + 3`, `copyFin (dst + 3) dst`; `jump`; inr-arm likewise with
`r`. Time `tE ρ + (7 + (caseSumArm e tL tR ρ + 2))`. -/
theorem CompOKG_caseSum {Γ : List (Ty S)} {t u v : Ty S} (e : Expr O Γ (.sum t u))
    (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v) (offs : Slots) (dst room o ls ll lr : Nat)
    (tE : Env Γ → Nat) (tL : Env (t :: Γ) → Nat) (tR : Env (u :: Γ) → Nat) (hroom : 4 ≤ room)
    (hS : ExprOK w M enc p o ls e offs (dst + 1) (room - 1) tE)
    (hhead : BlockAt p (o + ls) (sumHead dst))
    (hbr : p[o + (ls + 7)]? = some (.branch (.lt r3 r2) (o + (ls + 7) + (9 + ll + 6) + 2)))
    (hpcL : BlockAt p (o + (ls + 7) + 1) (payloadCopy dst 1 2))
    (hL : CompOKG w M enc A p (o + (ls + 7) + 1 + 9) ll l ((dst + 2) :: offs) (dst + 3)
      (room - 3) tL)
    (hfinL : BlockAt p (o + (ls + 7) + 1 + 9 + ll) (copyFin (dst + 3) dst))
    (hj : p[o + (ls + 7) + 1 + (9 + ll + 6)]? =
      some (.jump (o + (ls + 7) + ((9 + ll + 6) + 2 + (9 + lr + 6)))))
    (hpcR : BlockAt p (o + (ls + 7) + (9 + ll + 6) + 2) (payloadCopy dst 1 2))
    (hR : CompOKG w M enc A p (o + (ls + 7) + (9 + ll + 6) + 2 + 9) lr r ((dst + 2) :: offs)
      (dst + 3) (room - 3) tR)
    (hfinR : BlockAt p (o + (ls + 7) + (9 + ll + 6) + 2 + 9 + lr) (copyFin (dst + 3) dst)) :
    CompOKG w M enc A p o (ls + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6))) (Comp.caseSum e l r) offs
      dst room (fun ρ => tE ρ + (7 + (caseSumArm e tL tR ρ + 2))) := by
  intro ρ hb
  obtain ⟨gS, hS'⟩ := hS ρ hb (spec := wireSpec I)
  choose FL hL' using fun a : t.denote => hL (.cons a ρ) hb
  choose FR hR' using fun b : u.denote => hR (.cons b ρ) hb
  exact ⟨_, CompOKG_caseSum_of e l r offs dst room o ls ll lr tE tL tR hroom ρ hb hS' hhead hbr
    hpcL hL' hfinL hj hpcR hR' hfinR⟩

end Computational.Proofs.WordRAM.Compile.Templates.Comp
