/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.SpecG  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.Branch  -- proof-setup: allow-public-import

/-! # DSL → word-RAM compiler: computation templates (`bind`, `ite`, `caseOpt`, `caseSum`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.Comp

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMCond Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface)
open RamLib.Run (obind obind_pure_some mem_support_obind)
open RamLib.Spec (BlockSpec BlockAt)
open RamLib.Instr (goto goto_time condHolds)
open RamLib.Control (ite_spec)
open Interface (numRegs regHp regFp Slots Repr FrameDiscipline exprFitsW ValFitsW EnvFitsW
  wireSpec wireEval AnsPred guardRun wireEvalA gsupp)
open Spec (FramePre ExprOK compFitsW)
open Prims (execs SafeAll)
open Compose (Mid FramePre.mono_head pre_of_mid disc_repr straight_det seq_det FinPost FinPost.discipline)
open Templates.Common (cPre)
open Templates.Scalar (r2 r3 fits_one pre_fits copyFin copyFin_spec copyFin_length)
open SpecG (JSpec CompOKG CompOKGAt map_fst_obind guardRun_obind guardRun_pure obind_pure_comp
  wireEvalA_bind gsupp_bind)
open Templates.Branch (iteHead iteHead_safe iteHead_facts sumHead sumHead_facts sumHead_safe
  framePre_congr mid_congr payloadCopy payloadCopy_length payloadCopy_spec caseOptArm caseSumArm
  repr_opt_some repr_sum_inl repr_sum_inr)
open Fits (exprFitsW_val)
open OracleComp OracleSpec

local notation "Cfg" => RAMCfg numRegs
local notation "Prog" => RAMProgram numRegs
local notation "Instr" => RAMInstr numRegs
local macro "Enc" s:term:max : term => `((b : ($s : Sig).Base) → ($s : Sig).den b → List Bool)
local macro:max "OC" I:term:max α:term:max : term => `(OracleComp (unifSpec + wireSpec $I) (Option ($α × Cfg)))
local macro:max "rfp" c:term:max : term => `(($c).data.regs regFp)
local macro:max "rhp" c:term:max : term => `(($c).data.regs regHp)
local macro:max "rg" c:term:max r:term:max : term => `(($c).data.regs $r)
local macro:max "mm" c:term:max : term => `(($c).data.mem)

section NoCodec

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {w : Nat}
  {enc : Enc S} {A : AnsPred I} {Γ : List (Ty S)}
local notation "FP" => FramePre w enc
local notation "FDis" => FrameDiscipline w enc
local notation "RP" => Interface.Repr w enc
local notation "cFW" => compFitsW w enc A

theorem fits_bind {t u : Ty S} {c : Comp O I Γ t} {k : Comp O I (t :: Γ) u} {ρ : Env Γ} :
    cFW (.bind c k) ρ ↔ cFW c ρ ∧ ∀ x ∈ gsupp I A (wireEval c ρ), ValFitsW w enc _ x ∧ cFW k (.cons x ρ) :=
  Iff.rfl

theorem fits_iteC {t : Ty S} {x : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ} :
    cFW (.ite x c d) ρ ↔ exprFitsW w enc x ρ ∧ (if x.eval ρ then cFW c ρ else cFW d ρ) := Iff.rfl

theorem wireEval_ite {t : Ty S} (x : Expr O Γ .bool) (c d : Comp O I Γ t) (ρ : Env Γ) :
    wireEval (.ite x c d) ρ = if x.eval ρ then wireEval c ρ else wireEval d ρ := rfl

private theorem fp_cons {t : Ty S} {ρ : Env Γ} {v : t.denote} {offs hb dst room k T s tB} {c c' : Cfg}
    (hk : 1 ≤ k) (hroom : k + 2 ≤ room) (hT : s + tB ≤ T) (hF : FP ρ offs hb dst room T c) (hm : Mid dst room s c c')
    (hr : RP hb (rhp c') (mm c') t v (mm c' (rfp c' + (dst + k)))) (hv : ValFitsW w enc t v) :
    FP (.cons v ρ) ((dst + k) :: offs) hb (dst + k + 1) (room - (k + 1)) tB c' := by
  obtain ⟨hF1, -, hb1, hw1, hbh1, hfit1, henv1⟩ :=
    pre_of_mid (dst' := dst + k + 1) (room' := room - (k + 1)) hF hm (by omega) (by omega) (by omega)
  exact ⟨⟨hr, hF1⟩, fun o' ho' => by rcases List.mem_cons.mp ho' with rfl | h <;> [omega; (have := hF.2.1 o' h; omega)],
    hb1, hw1, hbh1, Nat.lt_of_le_of_lt (by omega) hfit1, ⟨hv, henv1⟩⟩

theorem armBind_keyP {t u : Ty S} {ρ : Env Γ} {hb : Nat} {v : t.denote} {cm : Comp O I Γ u}
    {offs : Slots} {dst room T : Nat} {tS : Env (t :: Γ) → Nat} {Q : Cfg → Prop}
    (hroom : 4 ≤ room) (hT : 9 + tS (.cons v ρ) + 6 ≤ T)
    (hv : ∀ c, Q c → cFW cm ρ → EnvFitsW w enc ρ → ValFitsW w enc t v)
    {c c' : Cfg} (hF : FP ρ offs hb dst room T c) (hfit : cFW cm ρ) (hq : Q c) (hm : Mid dst room 0 c c')
    (hr : RP hb (rhp c') (mm c') t v (mm c' (rfp c' + (dst + 2)))) :
    FP (.cons v ρ) ((dst + 2) :: offs) hb (dst + 3) (room - 3) (tS (.cons v ρ)) c' :=
  fp_cons (k := 2) (by omega) hroom (by omega) hF hm hr (hv c hq hfit hF.2.2.2.2.2.2)

theorem bind_keyK {t : Ty S} {ρ : Env Γ} {x : t.denote} {offs hb dst room T tA tB} {c₀ c₁ : Cfg}
    (hroom : 3 ≤ room) (hT : tA + tB ≤ T) (hF : FP ρ offs hb dst room T c₀)
    (hd : FDis t hb (dst + 1) (room - 1) tA c₀ x c₁) (hv : ValFitsW w enc t x) :
    FP (.cons x ρ) ((dst + 1) :: offs) hb (dst + 2) (room - 2) tB c₁ :=
  fp_cons (k := 1) le_rfl hroom hT hF ((Mid.ofDisc hd).widen (dst := dst) (room := room) (by omega) (by omega))
    (disc_repr hd) hv

theorem keyC_gen {u : Ty S} {ρ : Env Γ} {v : u.denote} {offs hb dst' room' tB} {c₁ c₂ : Cfg} {dst}
    (hd' : dst < dst') (hroom : 1 ≤ room') (hP : FP ρ offs hb dst' room' tB c₁) (hd : FDis u hb dst' room' tB c₁ v c₂)
    (hdst : Fits w dst) :
    SafeAll w (copyFin dst' dst) c₂ ∧ FinPost w enc u hb dst (copyFin dst' dst).length v c₂ (execs (copyFin dst' dst) c₂) := by
  have hF2 := pre_of_mid hP (Mid.ofDisc hd) le_rfl le_rfl le_rfl
  have ⟨f1, f2⟩ := (pre_fits hF2).1 0 (by omega)
  exact copyFin_spec dst' hb dst v c₂ (by simpa using f1) (by simpa using f2) hdst
    (by unfold Fits at f2 ⊢; omega) (by have := hF2.2.2.2.1; omega) (disc_repr hd)

theorem bind_keyC {t u : Ty S} {ρ : Env Γ} {x : t.denote} {v : u.denote} {offs hb dst room tB} {c₁ c₂ : Cfg}
    (hroom : 3 ≤ room) (hP : FP (.cons x ρ) ((dst + 1) :: offs) hb (dst + 2) (room - 2) tB c₁)
    (hd : FDis u hb (dst + 2) (room - 2) tB c₁ v c₂) :
    SafeAll w (copyFin (dst + 2) dst) c₂ ∧ FinPost w enc u hb dst (copyFin (dst + 2) dst).length v c₂ (execs (copyFin (dst + 2) dst) c₂) :=
  keyC_gen (by omega) (by omega) hP hd (by have := ((pre_fits hP).1 0 (by omega)).1; unfold Fits at *; omega)

end NoCodec

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {w : Nat} {M : RAMMacros}
  {enc : Enc S} {A : AnsPred I} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)] {p : Prog} {Γ : List (Ty S)}

local notation "FP" => FramePre w enc
local notation "FDis" => FrameDiscipline w enc
local notation "RP" => Interface.Repr w enc
local notation "cFW" => compFitsW w enc A
local notation "eFW" => exprFitsW w enc
local notation "JS" => JSpec (spec := wireSpec I) w M p
local notation "BS" => BlockSpec (spec := wireSpec I) w M p
local notation "CGAt" => CompOKGAt w M enc A p
local notation "CG" => CompOKG w M enc A p
local notation "EO" => ExprOK w M enc p
local notation "BA" => BlockAt p
local macro "BrLt" a:term:max b:term:max : term => `(p[$a]? = some (.branch (.lt r3 r2) $b))
local macro "Jmp" a:term:max b:term:max : term => `(p[$a]? = some (.jump $b))
local macro "SR" hb:term:max c:term:max t:term:max v:term:max k:term:max : term =>
  `(RP $hb (rhp $c) (mm $c) $t $v (mm $c (rfp $c + $k)))

private abbrev HeadF (head : List Instr) (dec : (Nat → Nat) → Nat → Nat) : Prop :=
  ∀ c : Cfg, mm (execs head c) = mm c ∧ rfp (execs head c) = rfp c ∧ rhp (execs head c) = rhp c ∧
    rg (execs head c) r2 = dec (mm c) (rfp c) ∧ rg (execs head c) r3 = 0

local macro "ExprBS" o:term:max l:term:max ts:term:max e:term:max offs:term:max dst:term:max room:term:max
    tS:term:max ρ:term:max hb:term:max gS:term:max : term =>
  `(BS $o $l (fun c => FP $ρ $offs $hb ($dst + 1) ($room - 1) ($tS $ρ) c ∧ eFW $e $ρ)
    (fun c c' => c' = $gS c ∧ c'.queries = c.queries ∧ FDis $ts $hb ($dst + 1) ($room - 1) ($tS $ρ) c (($e).eval $ρ) c')
    ($tS $ρ) (fun c => pure (some ($gS c))))
local macro "ArmSpec" P:term:max o:term:max l:term:max cm:term:max t:term:max offs:term:max dst:term:max
    room:term:max T:term:max ρ:term:max hb:term:max Q:term:max F:term:max : term =>
  `(($P → ∀ c, Option.map Prod.fst <$> guardRun I A ($F c) = wireEvalA I A $cm $ρ) ∧
    JS $o $l (fun c => $P ∧ FP $ρ $offs $hb $dst $room $T c ∧ cFW $cm $ρ ∧ $Q c)
      (fun c v c' => FDis $t $hb $dst $room $T c v c' ∧ v ∈ gsupp I A (wireEval $cm $ρ)) $T $F)
local macro "gr_pure" : tactic =>
  `(tactic| (rw [guardRun_obind]; simp only [guardRun_pure, obind_pure_comp, Functor.map_map, Option.map_map]))

@[expose] def bindModel {t u : Ty S} (dst : Nat) (Fc : Cfg → OC I t.denote)
    (Fk : t.denote → Cfg → OC I u.denote) (c₀ : Cfg) : OC I u.denote :=
  obind (Fc c₀) (fun ac => obind (Fk ac.1 ac.2) (fun vc => pure (some (vc.1, execs (copyFin (dst + 2) dst) vc.2))))

theorem CompOKG_bind_of {t u : Ty S} (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u)
    (offs : Slots) (dst room o lc lk : Nat) (tc : Env Γ → Nat) (tk : Env (t :: Γ) → Nat) (tK : Env Γ → Nat)
    (hroom : 3 ≤ room) (htk : ∀ ρ x, x ∈ gsupp I A (wireEval c ρ) → tk (.cons x ρ) ≤ tK ρ) (ρ : Env Γ) (hb : Nat) {Fc Fk}
    (hc : CGAt o lc c offs (dst + 1) (room - 1) tc ρ hb Fc)
    (hk : ∀ x, CGAt (o + lc) lk k ((dst + 1) :: offs) (dst + 2) (room - 2) tk (.cons x ρ) hb (Fk x))
    (hfin : BA (o + lc + lk) (copyFin (dst + 2) dst)) :
    CGAt o (lc + lk + 6) (.bind c k) offs dst room (fun ρ => tc ρ + tK ρ + 6) ρ hb (bindModel dst Fc Fk) := by
  unfold CompOKGAt bindModel; beta_reduce; obtain ⟨hFc, hJc⟩ := hc
  let fin := copyFin (dst + 2) dst
  let G : t.denote → Cfg → OC I u.denote := fun x c₁ => obind (Fk x c₁) (fun vc => pure (some (vc.1, execs fin vc.2)))
  refine ⟨fun c₀ => by rw [guardRun_obind]; exact (map_fst_obind _ (fun a s => guardRun I A (G a s)) _
    fun x s => by dsimp only [G]; gr_pure; exact (hk x).1 s).trans (by rw [hFc, wireEvalA_bind]), ?_⟩
  have hS := straight_det (spec := wireSpec I) (w := w) (M := M) fin hfin; rw [copyFin_length] at hS
  have hBC : ∀ x, JS (o + lc) (lk + 6) (fun c₁ => x ∈ gsupp I A (wireEval c ρ) ∧
    FP (.cons x ρ) ((dst + 1) :: offs) hb (dst + 2) (room - 2) (tk (.cons x ρ)) c₁ ∧ cFW k (.cons x ρ)) _ (tK ρ + 6) (G x) := fun x =>
    JSpec.bind ((hk x).2.mono' (fun _ h => h.2) (fun _ _ _ _ h => h) (fun _ h => htk ρ x h.1))
      (fun v => JSpec.ofDet v (execs fin) hS) (fun _ _ _ _ h _ hd => (bind_keyC hroom h.2.1 hd.1).1)
  have hAll := JSpec.bind (hJc.mono (Pre' := fun c₀ => FP ρ offs hb dst room (tc ρ + tK ρ + 6) c₀ ∧ cFW (.bind c k) ρ)
      (fun c₀ h => ⟨cPre h.1 (Mid.refl dst room c₀) (by omega) (by omega), (fits_bind.1 h.2).1⟩) (fun _ _ _ _ h => h) le_rfl) hBC
    fun _ a _ _ h _ hd => let hv := (fits_bind.1 h.2).2 a hd.2; ⟨hd.2, bind_keyK hroom (by have := htk ρ a hd.2; omega) h.1 hd.1 hv.1, hv.2⟩
  rw [show lc + (lk + 6) = lc + lk + 6 by omega] at hAll; refine hAll.mono (fun _ h => h) ?_ (by omega)
  rintro c₀ _ _ ⟨hP0, hfit⟩ ⟨a, _, -, ⟨hdc, hga⟩, -, _, _, -, ⟨hdk, hgv⟩, -, rfl, rfl, -⟩
  have hv := (fits_bind.1 hfit).2 a hga; have htka := htk ρ a hga
  exact ⟨FinPost.discipline (((Mid.ofDisc hdc).widen (dst := dst) (room := room) (by omega) (by omega)).trans
      ((Mid.ofDisc hdk).widen (dst := dst) (room := room) (by omega) (by omega))) (by omega)
      (bind_keyC hroom (bind_keyK (tB := tk (.cons a ρ)) hroom (by omega) hP0 hdc hv.1) hdk).2
      (by rw [copyFin_length]; omega), gsupp_bind A hga hgv⟩

theorem CompOKG_bind {t u : Ty S} (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u)
    (offs : Slots) (dst room o lc lk : Nat) (tc : Env Γ → Nat) (tk : Env (t :: Γ) → Nat) (tK : Env Γ → Nat)
    (hroom : 3 ≤ room) (htk : ∀ ρ x, x ∈ gsupp I A (wireEval c ρ) → tk (.cons x ρ) ≤ tK ρ)
    (hc : CG o lc c offs (dst + 1) (room - 1) tc) (hk : CG (o + lc) lk k ((dst + 1) :: offs) (dst + 2) (room - 2) tk)
    (hfin : BA (o + lc + lk) (copyFin (dst + 2) dst)) :
    CG o (lc + lk + 6) (.bind c k) offs dst room (fun ρ => tc ρ + tK ρ + 6) := fun ρ hb => by
  obtain ⟨Fc, hc'⟩ := hc ρ hb; choose Fk hk' using fun x : t.denote => hk (.cons x ρ) hb
  exact ⟨_, CompOKG_bind_of c k offs dst room o lc lk tc tk tK hroom htk ρ hb hc' hk' hfin⟩

section Glue

variable {α : Type}

private theorem jSpec_iteB {o le lt tT tE : Nat} (cnd : RAMCond numRegs) (b : Bool)
    {Pre PreT PreE : Cfg → Prop} {DT DE : Cfg → α → Cfg → Prop} {FT FE : Cfg → OC I α}
    (hbr : p[o]? = some (.branch cnd (o + le + 2))) (hj : Jmp (o + 1 + le) (o + (le + 2 + lt)))
    (hT : JS (o + le + 2) lt PreT DT tT FT) (hE : JS (o + 1) le PreE DE tE FE)
    (hb : ∀ c, c.pc = o → Pre c → condHolds c cnd = b)
    (hPT : ∀ c, c.pc = o → Pre c → b = true → PreT (goto c (o + le + 2)))
    (hPE : ∀ c, c.pc = o → Pre c → b = false → PreE (goto c (o + 1))) :
    JS o (le + 2 + lt) Pre
      (fun c v c' => if b then DT (goto c (o + le + 2)) v c'
        else ∃ c₁, DE (goto c (o + 1)) v c₁ ∧ c' = goto c₁ (o + (le + 2 + lt)))
      (1 + max tT (tE + 1))
      (fun c => if b then FT (goto c (o + le + 2))
        else obind (FE (goto c (o + 1))) (fun vc => pure (some (vc.1, goto vc.2 (o + (le + 2 + lt)))))) where
  run c hpc hc T hT' := by
    have hS := ite_spec (spec := wireSpec I) (w := w) (M := M) (Pre := Pre) cnd hbr hj hT.toBlockSpec hE.toBlockSpec
      (fun c hpc hc h => hPT c hpc hc ((hb c hpc hc).symm.trans h))
      (fun c hpc hc h => hPE c hpc hc ((hb c hpc hc).symm.trans h))
    rw [hS.run c ⟨hpc, hc⟩ T hT', hb c hpc hc]; cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, obind_pure_comp, Functor.map_map, Option.map_map]; rfl
    · rfl
  post c hpc hc v c' hv := by
    have := le_max_left tT (tE + 1); have := le_max_right tT (tE + 1); cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hv ⊢; obtain ⟨⟨v₁, c₁⟩, h1, h2⟩ := mem_support_obind hv
      simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2; obtain ⟨_, g2, g3⟩ := hE.post _ rfl (hPE c hpc hc rfl) v c₁ h1
      simp only [goto_time] at g2 ⊢; exact ⟨rfl, by omega, c₁, g3, rfl⟩
    · simp only [↓reduceIte] at hv ⊢; obtain ⟨g1, g2, g3⟩ := hT.post _ rfl (hPT c hpc hc rfl) v c' hv
      simp only [goto_time] at g2; exact ⟨by rw [g1]; omega, by omega, g3⟩

theorem JSpec_pre {o la lb tA tB : Nat} {PreA PreB : Cfg → Prop} {PA : Cfg → Cfg → Prop} {gA : Cfg → Cfg}
    {DB : Cfg → α → Cfg → Prop} {FB : Cfg → OC I α}
    (hA : BS o la PreA (fun c c' => c' = gA c ∧ PA c c') tA (fun c => pure (some (gA c))))
    (hB : JS (o + la) lb PreB DB tB FB) (hmid : ∀ c, c.pc = o → PreA c → PA c (gA c) → PreB (gA c)) :
    JS o (la + lb) PreA (fun c v c' => PA c (gA c) ∧ DB (gA c) v c') (tA + tB) (fun c => FB (gA c)) := by
  refine ((JSpec.bind (JSpec.ofDet () gA hA) (fun _ => hB)
    (by rintro c _ _ hpc hc _ ⟨_, rfl, hp⟩; exact hmid c hpc hc hp)).congr_F
      (fun _ _ _ => by simp only [obind_pure_some])).mono (fun _ h => h) ?_ le_rfl
  rintro _ _ _ _ ⟨_, _, h1, ⟨-, rfl, hp⟩, -, hd⟩
  simp only [support_pure, Set.mem_singleton_iff] at h1; obtain ⟨-, rfl⟩ := h1; exact ⟨hp, hd⟩

end Glue

@[expose] def armBindModel {u : Ty S} (dst i : Nat) (Fs : Cfg → OC I u.denote) (c : Cfg) : OC I u.denote :=
  obind (Fs (execs (payloadCopy dst i 2) c)) (fun vc => pure (some (vc.1, execs (copyFin (dst + 3) dst) vc.2)))

private theorem vacArm {P : Prop} {t : Ty S} {cm : Comp O I Γ t} {offs : Slots} {dst room o l T : Nat}
    {ρ : Env Γ} {hb : Nat} {Q : Cfg → Prop} {F : Cfg → OC I t.denote} (h : ¬ P) :
    ArmSpec P o l cm t offs dst room T ρ hb Q F := ⟨fun hp => absurd hp h, JSpec.vacuous fun _ hc => h hc.1⟩

private theorem directArm {P : Prop} {t : Ty S} {cm arm : Comp O I Γ t} {offs : Slots} {dst room o l T : Nat}
    {tA : Env Γ → Nat} {ρ : Env Γ} {hb : Nat} {Q : Cfg → Prop} {F : Cfg → OC I t.denote}
    (hA : CGAt o l arm offs dst room tA ρ hb F) (hT : T = tA ρ)
    (hfit : cFW cm ρ → cFW arm ρ) (hW : wireEval cm ρ = wireEval arm ρ) :
    ArmSpec P o l cm t offs dst room T ρ hb Q F := by
  subst hT
  exact ⟨fun _ c => by rw [hA.1 c]; unfold wireEvalA; rw [hW],
    hA.2.mono (fun _ h => ⟨h.2.1, hfit h.2.2.1⟩) (fun _ _ _ _ ⟨hd, hg⟩ => ⟨hd, by rw [hW]; exact hg⟩) le_rfl⟩

private theorem bindArm {P : Prop} {ts t u : Ty S} {ρ : Env Γ} {hb : Nat} (e : Expr O Γ ts) (v : t.denote)
    (cm : Comp O I Γ u) (s : Comp O I (t :: Γ) u) {offs : Slots} {dst room o i ls T : Nat}
    (tS : Env (t :: Γ) → Nat) {Q : Cfg → Prop} (hroom : 4 ≤ room) (hi : i ≤ 1) (ht : T = 9 + tS (.cons v ρ) + 6)
    (hfe : cFW cm ρ → eFW e ρ)
    (hQ : ∀ c, Q c → mm c (rfp c + (dst + 1)) + i + 1 ≤ rhp c ∧ RP hb (rhp c) (mm c) t v (mm c (mm c (rfp c + (dst + 1)) + i)))
    (hv : ValFitsW w enc ts (e.eval ρ) → ValFitsW w enc t v)
    (hs : cFW cm ρ → cFW s (.cons v ρ)) (hW : wireEval cm ρ = wireEval s (.cons v ρ))
    (hpc : BA o (payloadCopy dst i 2)) {Fs}
    (hS : CGAt (o + 9) ls s ((dst + 2) :: offs) (dst + 3) (room - 3) tS (.cons v ρ) hb Fs)
    (hfin : BA (o + 9 + ls) (copyFin (dst + 3) dst)) :
    ArmSpec P o (9 + ls + 6) cm u offs dst room T ρ hb Q (armBindModel dst i Fs) := by
  subst ht; unfold armBindModel; obtain ⟨hFs, hJs⟩ := hS
  have hv' : ∀ c, Q c → cFW cm ρ → EnvFitsW w enc ρ → ValFitsW w enc t v :=
    fun _ _ hfit henv => hv (exprFitsW_val w enc e ρ henv (hfe hfit))
  have keyPC := fun c (hF : FP ρ offs hb dst room (9 + tS (.cons v ρ) + 6) c) (hq : Q c) =>
    let hpf := pre_fits hF; let ⟨hxh, hrx⟩ := hQ c hq
    payloadCopy_spec dst room i 2 hb v c (by omega) (by omega) hpf.1 hpf.2.2.2.1 hpf.2.2.2.2
      (by have := fits_one hF; unfold Fits at *; omega) (by have := hpf.2.1 0 (Nat.zero_le _); unfold Fits at *; omega) hrx
  have hP0 := straight_det (spec := wireSpec I) (w := w) (M := M) _ hpc; rw [payloadCopy_length] at hP0
  have hP := hP0.mono (Pre' := fun c => c.pc = o ∧ P ∧ FP ρ offs hb dst room (9 + tS (.cons v ρ) + 6) c ∧ cFW cm ρ ∧ Q c)
    (Post' := fun c c' => c'.pc = o + 9 ∧ c' = execs (payloadCopy dst i 2) c ∧ Mid dst room 0 c c' ∧ SR hb c' t v (dst + 2))
    (fun c h => ⟨h.1, (keyPC c h.2.2.1 h.2.2.2.2).1⟩)
    (by rintro c _ h ⟨hpc', rfl, _⟩; exact ⟨hpc', rfl, (keyPC c h.2.2.1 h.2.2.2.2).2⟩) le_rfl
  have hC0 := straight_det (spec := wireSpec I) (w := w) (M := M) (copyFin (dst + 3) dst) hfin; rw [copyFin_length] at hC0
  have hBC := JSpec.bind hJs (fun v' => JSpec.ofDet v' (execs (copyFin (dst + 3) dst)) hC0) fun _ _ _ _ h _ hd =>
    (keyC_gen (dst := dst) (by omega) (by omega) h.1 hd.1 (by have := ((pre_fits h.1).1 0 (by omega)).1; unfold Fits at *; omega)).1
  have hAll := JSpec_pre hP hBC fun c _ ⟨_, hF, hfit, hq⟩ ⟨hm, hr⟩ => ⟨armBind_keyP hroom le_rfl hv' hF hfit hq hm hr, hs hfit⟩
  rw [show 9 + (ls + 6) = 9 + ls + 6 by omega, show 9 + (tS (.cons v ρ) + 6) = 9 + tS (.cons v ρ) + 6 by omega] at hAll
  refine ⟨fun _ c => by gr_pure; exact (hFs _).trans (by unfold wireEvalA; rw [hW]), hAll.mono (fun _ h => h) ?_ le_rfl⟩
  rintro c _ _ ⟨_, hF, hfit, hq⟩ ⟨⟨hm, hr⟩, _, _, -, ⟨hd, hg⟩, h2, -⟩
  simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2
  have hK := armBind_keyP hroom le_rfl hv' hF hfit hq hm hr
  exact ⟨FinPost.discipline (hm.trans ((Mid.ofDisc hd).widen (dst := dst) (room := room) (by omega) (by omega))) (by omega)
    (keyC_gen (dst := dst) (by omega) (by omega) hK hd (by have := ((pre_fits hK).1 0 (by omega)).1; unfold Fits at *; omega)).2
    (by rw [copyFin_length]; omega), by rw [hW]; exact hg⟩

@[expose] def caseGenModel {t : Ty S} (head : List Instr) (o ls hl le lt : Nat) (b : Bool) (gS : Cfg → Cfg)
    (FE FT : Cfg → OC I t.denote) (c₀ : Cfg) : OC I t.denote :=
  if b then FT (goto (execs head (gS c₀)) (o + (ls + hl) + le + 2))
  else obind (FE (goto (execs head (gS c₀)) (o + (ls + hl) + 1)))
    (fun vc => pure (some (vc.1, goto vc.2 (o + (ls + hl) + (le + 2 + lt)))))

private theorem iteHead_safeF {ρ : Env Γ} {offs : Slots} {hb dst room : Nat} {c : Cfg}
    (hroom : 2 ≤ room) (hF : FP ρ offs hb dst room 4 c) : SafeAll w (iteHead dst) c :=
  iteHead_safe dst _ ((pre_fits hF).1 1 (by omega)).1 ((pre_fits hF).1 1 (by omega)).2
    (by have := fits_one hF; unfold Fits at *; omega)

private theorem caseGenC_of {ts t : Ty S} (cm : Comp O I Γ t) (e : Expr O Γ ts) (bsel : Env Γ → Bool)
    (head : List Instr) (dec : (Nat → Nat) → Nat → Nat) (offs : Slots) (dst room o ls hl le lt : Nat)
    (tS tArm : Env Γ → Nat) (hroom : 2 ≤ room) (hfits : ∀ ρ, cFW cm ρ → eFW e ρ) (ρ : Env Γ) (hb : Nat) {gS FE FT}
    (hS : ExprBS o ls ts e offs dst room tS ρ hb gS) (hhead : BA (o + ls) head) (hhl : head.length = hl) (hHF : HeadF head dec)
    (hdec : ∀ c : Cfg, SR hb c ts (e.eval ρ) (dst + 1) → (0 < dec (mm c) (rfp c) ↔ bsel ρ = true))
    (hsafe : ∀ c : Cfg, FP ρ offs hb dst room hl c → SR hb c ts (e.eval ρ) (dst + 1) → SafeAll w head c)
    (hbr : BrLt (o + (ls + hl)) (o + (ls + hl) + le + 2))
    (hE : ArmSpec (bsel ρ = false) (o + (ls + hl) + 1) le cm t offs dst room (tArm ρ) ρ hb
      (fun c => SR hb c ts (e.eval ρ) (dst + 1)) FE)
    (hj : Jmp (o + (ls + hl) + 1 + le) (o + (ls + hl) + (le + 2 + lt)))
    (hT : ArmSpec (bsel ρ = true) (o + (ls + hl) + le + 2) lt cm t offs dst room (tArm ρ) ρ hb
      (fun c => SR hb c ts (e.eval ρ) (dst + 1)) FT) :
    CGAt o (ls + hl + (le + 2 + lt)) cm offs dst room (fun ρ => tS ρ + (hl + (tArm ρ + 2))) ρ hb
      (caseGenModel head o ls hl le lt (bsel ρ) gS FE FT) := by
  unfold CompOKGAt caseGenModel; beta_reduce; obtain ⟨hFE, hJE⟩ := hE; obtain ⟨hFT, hJT⟩ := hT
  have hS' := hS.mono (Pre' := fun c => c.pc = o ∧ FP ρ offs hb dst room (tS ρ + (hl + (tArm ρ + 2))) c ∧ cFW cm ρ)
    (fun c h => ⟨h.1, cPre h.2.1 (Mid.refl dst room c) (by omega) (by omega), hfits ρ h.2.2⟩) (fun _ _ _ h => h) le_rfl
  have keyS : ∀ c, FP ρ offs hb dst room (tS ρ + (hl + (tArm ρ + 2))) c → FDis ts hb (dst + 1) (room - 1) (tS ρ) c (e.eval ρ) (gS c) →
      Mid dst room (tS ρ) c (gS c) ∧ FP ρ offs hb dst room (hl + (tArm ρ + 2)) (gS c) ∧
        SR hb (gS c) ts (e.eval ρ) (dst + 1) := fun c hP hd =>
    let hm := (Mid.ofDisc hd).widen (dst := dst) (room := room) (by omega) (by omega)
    ⟨hm, cPre hP hm (j := 0) (Nat.zero_le _) le_rfl, disc_repr hd⟩
  have hH := straight_det (spec := wireSpec I) (w := w) (M := M) head hhead; rw [hhl] at hH
  have hSH := seq_det hS' hH fun c _ hP hq => let ⟨_, k2, k3⟩ := keyS c hP.1 hq.2; hsafe _ (FramePre.mono_head k2 (by omega)) k3
  let BrP (c : Cfg) := FP ρ offs hb dst room (tArm ρ + 2) c ∧ cFW cm ρ ∧ SR hb c ts (e.eval ρ) (dst + 1) ∧
    rg c r3 = 0 ∧ rg c r2 = dec (mm c) (rfp c)
  have mkP : ∀ {P : Prop} {c}, BrP c → P → P ∧ FP ρ offs hb dst room (tArm ρ) c ∧ cFW cm ρ ∧ SR hb c ts (e.eval ρ) (dst + 1) :=
    fun ⟨hF, hfit, hr, _, _⟩ hv => ⟨hv, FramePre.mono_head hF (by omega), hfit, hr⟩
  have hBr := jSpec_iteB (I := I) (w := w) (M := M) (p := p) (o := o + (ls + hl)) (Pre := BrP) (.lt r3 r2) (bsel ρ)
    hbr hj hJT hJE (fun c _ ⟨_, _, hr, h3c, h2c⟩ => by
      have hd := hdec c hr; cases hbs : bsel ρ
      · simp only [condHolds, h3c, h2c, decide_eq_false_iff_not]; intro h; have := hd.1 h; rw [hbs] at this; exact Bool.false_ne_true this
      · simp only [condHolds, h3c, h2c, decide_eq_true_eq]; exact hd.2 hbs)
    (fun _ _ h hv => mkP h hv) (fun _ _ h hv => mkP h hv)
  have hAll := JSpec_pre hSH hBr fun c _ hP ⟨⟨_, hd⟩, _⟩ => by
    obtain ⟨_, k2, k3⟩ := keyS c hP.1 hd; obtain ⟨hm, hf, hh, h2, h3⟩ := hHF (gS c)
    exact ⟨FramePre.mono_head (framePre_congr hf hh hm k2) (by omega), hP.2, by rw [hh, hm, hf]; exact k3, h3, by rw [h2, hm, hf]⟩
  refine ⟨fun c₀ => by cases hbs : bsel ρ; · simp only [Bool.false_eq_true, ↓reduceIte]; gr_pure; exact hFE hbs _
                       · exact hFT hbs _, hAll.mono (fun _ h => ⟨h.1, h.2⟩) ?_ (by have := max_eq_right (Nat.le_succ (tArm ρ)); omega)⟩
  rintro c₀ v c' ⟨hP, _⟩ ⟨⟨⟨_, hdS⟩, -⟩, hBrD⟩
  obtain ⟨hm, hf, hh, _, _⟩ := hHF (gS c₀); have hm2 := mid_congr (keyS c₀ hP hdS).1 hf hh hm
  have ⟨hd, hg⟩ : FDis t hb dst room (tArm ρ) (execs head (gS c₀)) v c' ∧ v ∈ gsupp I A (wireEval cm ρ) := by
    cases hbs : bsel ρ <;> simp only [hbs, Bool.false_eq_true, ↓reduceIte] at hBrD
    · obtain ⟨_, h, rfl⟩ := hBrD; exact h
    · exact hBrD
  exact ⟨(hm2.trans (Mid.ofDisc hd)).discipline (by omega) (by rw [← hm2.1]; exact hd.2.2.2.1), hg⟩

@[expose] def iteModel {t : Ty S} (dst o lx lc ld : Nat) (b : Bool) (gX : Cfg → Cfg)
    (FC FD : Cfg → OC I t.denote) (c₀ : Cfg) : OC I t.denote :=
  if b then FC (goto (execs (iteHead dst) (gX c₀)) (o + (lx + 4) + ld + 2))
  else obind (FD (goto (execs (iteHead dst) (gX c₀)) (o + (lx + 4) + 1)))
    (fun vc => pure (some (vc.1, goto vc.2 (o + (lx + 4) + (ld + 2 + lc)))))

local macro "IteSig" dst:term:max o:term:max lx:term:max lc:term:max ld:term:max
    EX:term:max CD:term:max CC:term:max Res:term:max : term =>
  `($EX → BA ($o + $lx) (iteHead $dst) → BrLt ($o + ($lx + 4)) ($o + ($lx + 4) + $ld + 2) → $CD →
    Jmp ($o + ($lx + 4) + 1 + $ld) ($o + ($lx + 4) + ($ld + 2 + $lc)) → $CC → $Res)

theorem CompOKG_ite_of {t : Ty S} (x : Expr O Γ .bool) (c d : Comp O I Γ t)
    (offs : Slots) (dst room o lx lc ld : Nat) (tx tc td : Env Γ → Nat) (hroom : 2 ≤ room) (ρ : Env Γ) (hb : Nat) {gX FC FD} :
    IteSig dst o lx lc ld (ExprBS o lx .bool x offs dst room tx ρ hb gX)
      (CGAt (o + (lx + 4) + 1) ld d offs dst room td ρ hb FD)
      (CGAt (o + (lx + 4) + ld + 2) lc c offs dst room tc ρ hb FC)
      (CGAt o (lx + 4 + (ld + 2 + lc)) (.ite x c d) offs dst room
        (fun ρ => tx ρ + (if x.eval ρ then tc ρ else td ρ) + 6) ρ hb (iteModel dst o lx lc ld (x.eval ρ) gX FC FD)) :=
  fun hX hhead hbr hD hj hC => by
    have hG := caseGenC_of (A := A) (FE := FD) (FT := FC) (.ite x c d) x (fun ρ => x.eval ρ) (iteHead dst)
      (fun m fp => m (fp + (dst + 1))) offs dst room o lx 4 ld lc tx (fun ρ => if x.eval ρ then tc ρ else td ρ)
      hroom (fun _ h => h.1) ρ hb hX hhead rfl (iteHead_facts dst)
      (fun _ hr => by cases hv : x.eval ρ <;> (simp only [Interface.Repr, hv] at hr; simp [hr]))
      (fun _ hF _ => iteHead_safeF hroom hF) hbr ?_ hj ?_
    · exact ⟨hG.1, hG.2.mono (fun _ h => ⟨FramePre.mono_head h.1 (by dsimp only; omega), h.2⟩)
        (fun _ _ _ _ ⟨hd, hg⟩ => ⟨⟨hd.1, hd.2.1, by have := hd.2.2.1; dsimp only at this ⊢; omega, hd.2.2.2⟩, hg⟩) (by dsimp only; omega)⟩
    · cases hv : x.eval ρ
      · exact directArm hD (by simp) (fun h => by simpa [hv] using h.2) (by rw [wireEval_ite, hv]; rfl)
      · exact vacArm (by simp)
    · cases hv : x.eval ρ
      · exact vacArm (by simp)
      · exact directArm hC (by simp) (fun h => by simpa [hv] using h.2) (by rw [wireEval_ite, hv]; rfl)

theorem CompOKG_ite {t : Ty S} (x : Expr O Γ .bool) (c d : Comp O I Γ t) offs dst room o lx lc ld tx tc td (hroom : 2 ≤ room) :
    IteSig dst o lx lc ld (EO o lx x offs (dst + 1) (room - 1) tx)
      (CG (o + (lx + 4) + 1) ld d offs dst room td) (CG (o + (lx + 4) + ld + 2) lc c offs dst room tc)
      (CG o (lx + 4 + (ld + 2 + lc)) (.ite x c d) offs dst room (fun ρ => tx ρ + (if x.eval ρ then tc ρ else td ρ) + 6)) :=
  fun hX hhead hbr hD hj hC ρ hb => by
    obtain ⟨_, hX'⟩ := hX ρ hb (spec := wireSpec I); obtain ⟨_, hC'⟩ := hC ρ hb; obtain ⟨_, hD'⟩ := hD ρ hb
    exact ⟨_, CompOKG_ite_of x c d offs dst room o lx lc ld tx tc td hroom ρ hb hX' hhead hbr hD' hj hC'⟩

@[expose] def caseOptModel {t u : Ty S} (dst o ls ln lsb : Nat) (ev : Option t.denote) (gS : Cfg → Cfg)
    (FN : Cfg → OC I u.denote) (FB : t.denote → Cfg → OC I u.denote) : Cfg → OC I u.denote :=
  caseGenModel (iteHead dst) o ls 4 ln (9 + lsb + 6) ev.isSome gS FN
    (match ev with | none => fun _ => pure none | some v => armBindModel dst 0 (FB v))

local macro "CaseOptSig" dst:term:max o:term:max ls:term:max ln:term:max lsb:term:max
    ES:term:max CN:term:max CB:term:max Res:term:max : term =>
  `($ES → BA ($o + $ls) (iteHead $dst) → BrLt ($o + ($ls + 4)) ($o + ($ls + 4) + $ln + 2) → $CN →
    Jmp ($o + ($ls + 4) + 1 + $ln) ($o + ($ls + 4) + ($ln + 2 + (9 + $lsb + 6))) →
    BA ($o + ($ls + 4) + $ln + 2) (payloadCopy $dst 0 2) → $CB →
    BA ($o + ($ls + 4) + $ln + 2 + 9 + $lsb) (copyFin ($dst + 3) $dst) → $Res)

theorem CompOKG_caseOpt_of {t u : Ty S} (e : Expr O Γ (.opt t)) (n : Comp O I Γ u) (s : Comp O I (t :: Γ) u)
    (offs : Slots) (dst room o ls ln lsb : Nat) (tE tN : Env Γ → Nat) (tSo : Env (t :: Γ) → Nat)
    (hroom : 4 ≤ room) (ρ : Env Γ) (hb : Nat) {gS FN FB} :
    CaseOptSig dst o ls ln lsb (ExprBS o ls (.opt t) e offs dst room tE ρ hb gS)
      (CGAt (o + (ls + 4) + 1) ln n offs dst room tN ρ hb FN)
      (∀ v, CGAt (o + (ls + 4) + ln + 2 + 9) lsb s ((dst + 2) :: offs) (dst + 3) (room - 3) tSo (.cons v ρ) hb (FB v))
      (CGAt o (ls + 4 + (ln + 2 + (9 + lsb + 6))) (.caseOpt e n s) offs dst room
        (fun ρ => tE ρ + (4 + (caseOptArm e tN tSo ρ + 2))) ρ hb (caseOptModel dst o ls ln lsb (e.eval ρ) gS FN FB)) :=
  fun hS hhead hbr hN hj hpc hB hfin => by
    unfold caseOptModel
    refine caseGenC_of (.caseOpt e n s) e (fun ρ => (e.eval ρ).isSome) (iteHead dst)
      (fun m fp => m (fp + (dst + 1))) offs dst room o ls 4 ln (9 + lsb + 6) tE (caseOptArm e tN tSo)
      (by omega) (fun _ h => h.1) ρ hb hS hhead rfl (iteHead_facts dst)
      (fun _ hr => by
        rcases hev : e.eval ρ with _ | v <;> rw [hev] at hr
        · have : _ = 0 := hr; simp [this]
        · have := (repr_opt_some hr).1; simp [this])
      (fun _ hF _ => iteHead_safeF (by omega) hF) hbr ?_ hj ?_
    · rcases hev : e.eval ρ with _ | v
      · exact directArm hN (by simp [caseOptArm, hev]) (fun h => by simp only [compFitsW, hev] at h; exact h.2) (by simp only [wireEval, hev])
      · exact vacArm (by simp)
    · rcases hev : e.eval ρ with _ | v
      · exact vacArm (by simp)
      · exact bindArm e v (.caseOpt e n s) s tSo hroom (Nat.zero_le _) (by simp [caseOptArm, hev]; omega) (fun h => h.1)
          (fun _ hq => let ⟨_, _, hxh, hrx⟩ := repr_opt_some hq; ⟨by omega, by simpa using hrx⟩)
          (fun h1 => by rwa [hev] at h1) (fun hfit => by simp only [compFitsW, hev] at hfit; exact hfit.2)
          (by simp only [wireEval, hev]) hpc (hB v) hfin

theorem CompOKG_caseOpt {t u : Ty S} (e : Expr O Γ (.opt t)) (n : Comp O I Γ u) (s : Comp O I (t :: Γ) u)
    offs dst room o ls ln lsb tE tN tSo (hroom : 4 ≤ room) :
    CaseOptSig dst o ls ln lsb (EO o ls e offs (dst + 1) (room - 1) tE)
      (CG (o + (ls + 4) + 1) ln n offs dst room tN)
      (CG (o + (ls + 4) + ln + 2 + 9) lsb s ((dst + 2) :: offs) (dst + 3) (room - 3) tSo)
      (CG o (ls + 4 + (ln + 2 + (9 + lsb + 6))) (.caseOpt e n s) offs dst room
        (fun ρ => tE ρ + (4 + (caseOptArm e tN tSo ρ + 2)))) :=
  fun hS hhead hbr hN hj hpc hB hfin ρ hb => by
    obtain ⟨_, hS'⟩ := hS ρ hb (spec := wireSpec I); obtain ⟨_, hN'⟩ := hN ρ hb
    choose FB hB' using fun v : t.denote => hB (.cons v ρ) hb
    exact ⟨_, CompOKG_caseOpt_of e n s offs dst room o ls ln lsb tE tN tSo hroom ρ hb hS' hhead hbr hN' hj hpc hB' hfin⟩

@[expose] def caseSumModel {t u v : Ty S} (dst o ls ll lr : Nat) (ev : t.denote ⊕ u.denote) (gS : Cfg → Cfg)
    (FL : t.denote → Cfg → OC I v.denote) (FR : u.denote → Cfg → OC I v.denote) : Cfg → OC I v.denote :=
  caseGenModel (sumHead dst) o ls 7 (9 + ll + 6) (9 + lr + 6) ev.isRight gS
    (match ev with | .inl a => armBindModel dst 1 (FL a) | .inr _ => fun _ => pure none)
    (match ev with | .inl _ => fun _ => pure none | .inr b => armBindModel dst 1 (FR b))

local macro "CaseSumSig" dst:term:max o:term:max ls:term:max ll:term:max lr:term:max
    ES:term:max CL:term:max CR:term:max Res:term:max : term =>
  `($ES → BA ($o + $ls) (sumHead $dst) → BrLt ($o + ($ls + 7)) ($o + ($ls + 7) + (9 + $ll + 6) + 2) →
    BA ($o + ($ls + 7) + 1) (payloadCopy $dst 1 2) → $CL →
    BA ($o + ($ls + 7) + 1 + 9 + $ll) (copyFin ($dst + 3) $dst) →
    Jmp ($o + ($ls + 7) + 1 + (9 + $ll + 6)) ($o + ($ls + 7) + ((9 + $ll + 6) + 2 + (9 + $lr + 6))) →
    BA ($o + ($ls + 7) + (9 + $ll + 6) + 2) (payloadCopy $dst 1 2) → $CR →
    BA ($o + ($ls + 7) + (9 + $ll + 6) + 2 + 9 + $lr) (copyFin ($dst + 3) $dst) → $Res)

theorem CompOKG_caseSum_of {t u v : Ty S} (e : Expr O Γ (.sum t u)) (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v)
    (offs : Slots) (dst room o ls ll lr : Nat) (tE : Env Γ → Nat) (tL : Env (t :: Γ) → Nat) (tR : Env (u :: Γ) → Nat)
    (hroom : 4 ≤ room) (ρ : Env Γ) (hb : Nat) {gS FL FR} :
    CaseSumSig dst o ls ll lr (ExprBS o ls (.sum t u) e offs dst room tE ρ hb gS)
      (∀ a, CGAt (o + (ls + 7) + 1 + 9) ll l ((dst + 2) :: offs) (dst + 3) (room - 3) tL (.cons a ρ) hb (FL a))
      (∀ b, CGAt (o + (ls + 7) + (9 + ll + 6) + 2 + 9) lr r ((dst + 2) :: offs) (dst + 3) (room - 3) tR (.cons b ρ) hb (FR b))
      (CGAt o (ls + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6))) (.caseSum e l r) offs dst room
        (fun ρ => tE ρ + (7 + (caseSumArm e tL tR ρ + 2))) ρ hb (caseSumModel dst o ls ll lr (e.eval ρ) gS FL FR)) :=
  fun hS hhead hbr hpcL hL hfinL hj hpcR hR hfinR => by
    unfold caseSumModel
    refine caseGenC_of (.caseSum e l r) e (fun ρ => (e.eval ρ).isRight) (sumHead dst) (fun m fp => m (m (fp + (dst + 1))))
      offs dst room o ls 7 (9 + ll + 6) (9 + lr + 6) tE (caseSumArm e tL tR) (by omega) (fun _ h => h.1) ρ hb hS hhead rfl
      (sumHead_facts dst)
      (fun _ hr => by rcases hev : e.eval ρ with a | b <;> rw [hev] at hr; simp [(repr_sum_inl hr).2.2.2.1]; simp [(repr_sum_inr hr).2.2.2.1])
      (fun c hF hr => by
        have hpf := pre_fits hF
        have hxb : mm c (rfp c + (dst + 1)) + 2 ≤ rhp c := by
          rcases hev : e.eval ρ with a | b <;> rw [hev] at hr; exact (repr_sum_inl hr).2.2.1; exact (repr_sum_inr hr).2.2.1
        exact sumHead_safe dst _ (hpf.1 1 (by omega)).1 (hpf.1 1 (by omega)).2
          (by have := fits_one hF; unfold Fits at *; omega) (by have := hpf.2.1 0 (Nat.zero_le _); unfold Fits at *; omega)) hbr ?_ hj ?_
    · rcases hev : e.eval ρ with a | b
      · exact bindArm e a (.caseSum e l r) l tL hroom le_rfl (by simp [caseSumArm, hev]; omega) (fun h => h.1)
          (fun _ hq => let ⟨_, _, hxh, _, hrx⟩ := repr_sum_inl hq; ⟨by omega, hrx⟩)
          (fun h1 => by rwa [hev] at h1) (fun hfit => by simp only [compFitsW, hev] at hfit; exact hfit.2)
          (by simp only [wireEval, hev]) hpcL (hL a) hfinL
      · exact vacArm (by simp)
    · rcases hev : e.eval ρ with a | b
      · exact vacArm (by simp)
      · exact bindArm e b (.caseSum e l r) r tR hroom le_rfl (by simp [caseSumArm, hev]; omega) (fun h => h.1)
          (fun _ hq => let ⟨_, _, hxh, _, hrx⟩ := repr_sum_inr hq; ⟨by omega, hrx⟩)
          (fun h1 => by rwa [hev] at h1) (fun hfit => by simp only [compFitsW, hev] at hfit; exact hfit.2)
          (by simp only [wireEval, hev]) hpcR (hR b) hfinR

theorem CompOKG_caseSum {t u v : Ty S} (e : Expr O Γ (.sum t u)) (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v)
    offs dst room o ls ll lr tE tL tR (hroom : 4 ≤ room) :
    CaseSumSig dst o ls ll lr (EO o ls e offs (dst + 1) (room - 1) tE)
      (CG (o + (ls + 7) + 1 + 9) ll l ((dst + 2) :: offs) (dst + 3) (room - 3) tL)
      (CG (o + (ls + 7) + (9 + ll + 6) + 2 + 9) lr r ((dst + 2) :: offs) (dst + 3) (room - 3) tR)
      (CG o (ls + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6))) (.caseSum e l r) offs dst room
        (fun ρ => tE ρ + (7 + (caseSumArm e tL tR ρ + 2)))) :=
  fun hS hhead hbr hpcL hL hfinL hj hpcR hR hfinR ρ hb => by
    obtain ⟨_, hS'⟩ := hS ρ hb (spec := wireSpec I)
    choose FL hL' using fun a : t.denote => hL (.cons a ρ) hb
    choose FR hR' using fun b : u.denote => hR (.cons b ρ) hb
    exact ⟨_, CompOKG_caseSum_of e l r offs dst room o ls ll lr tE tL tR hroom ρ hb hS' hhead hbr hpcL hL' hfinL hj hpcR hR' hfinR⟩

end Computational.Proofs.WordRAM.Compile.Templates.Comp
