/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBlobEq  -- proof-setup: allow-public-import

/-!
# Touched-address correctness (`InlineTbl.OKT`) for `InlineBlobEq`

Untrusted, strictly additive sidecar proving `blobEqOp_OKT`, `blobEqTbl_OKT`, and
`atomicBlobEqTbl_OKT` via `Combinators.BlockPostTouched` and `Basic.InlineOp.OKT.of_OK`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.Inline.BlobEq

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp Fits wordsFor)
open _root_.ReductionDsl (Sig Ops Ty Expr atomicSig atomicPureOps)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll)
open Computational.Proofs.WordRAM.Compile.MacroExt (opReq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (BlobEqSpec div_le_wordsFor
  rOne rZero rW rDst rPa rPb rLa rLb rMask rUa rUb rRes
  eqOpen eqElse sameSetup wordBody wordLoop remStore eqThen blobEqFin blobEqExtra
  castDomProd)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (blobEqOp blobEqOp_OK blobEqTbl
  atomicBlobEqTbl)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (isSimpleAll InstrTouchedBelow
  InstrsTouchedBelow BlockExitsTouched framePre_win_lt_hp repr_prod_bounds repr_blob_bounds
  genTouched_un InlineOp.OKT InlineTbl.OKT)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore (BlockPostTouched
  simple_blockPostTouched)

/-! ## 1. `BlockExitsTouched` for `blobEqFin` -/

section Finisher

set_option linter.unusedSimpArgs false

private theorem pos_blobEqExtra (w L₁ L₂ : Nat) : 0 < blobEqExtra w L₁ L₂ := by
  unfold blobEqExtra; split_ifs <;> omega

private theorem eqOpen_isSimpleAll (dst : Nat) : isSimpleAll (eqOpen dst) = true := rfl
private theorem eqElse_isSimpleAll : isSimpleAll eqElse = true := rfl
private theorem sameSetup_isSimpleAll (w : Nat) : isSimpleAll (sameSetup w) = true := rfl
private theorem wordBody_isSimpleAll : isSimpleAll wordBody = true := rfl
private theorem remStore_isSimpleAll : isSimpleAll remStore = true := rfl

private def LoopInv (w fp dst pa pb L₁ : Nat) (c : RAMCfg numRegs) : Prop :=
  c.data.regs rOne = 1 ∧
  c.data.regs rZero = 0 ∧
  c.data.regs rDst = fp + dst ∧
  c.data.regs rLa ≤ L₁ / w ∧
  c.data.regs rPa + c.data.regs rLa = pa + 1 + L₁ / w ∧
  c.data.regs rPb + c.data.regs rLa = pb + 1 + L₁ / w

private theorem wordLoop_postTouched {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    (oL fp dst pa pb L₁ B0 : Nat) (hw : 0 < w)
    (hpaB : pa + 1 + wordsFor w L₁ < B0) (hpbB : pb + 1 + wordsFor w L₁ < B0)
    (hb : BlockAt p oL (wordLoop oL)) :
    BlockPostTouched (spec := spec) w M p oL 13 (LoopInv w fp dst pa pb L₁)
      (fun _ c' => LoopInv w fp dst pa pb L₁ c' ∧ condHolds c' (.eq rLa rZero) = true)
      (fun _ => B0) := by
  have hbr : p[oL]? = some (.branch (.eq rLa rZero) (oL + 11 + 2)) :=
    (hb.left (b₁ := [_]) (b₂ := wordBody ++ [.jump oL])).singleton
  have hj : p[oL + 1 + 11]? = some (.jump oL) := by
    have := hb.get (i := 1 + wordBody.length) (by simp [wordLoop, wordBody])
    rw [← Nat.add_assoc] at this; simpa [wordLoop, wordBody] using this
  have hbody : BlockAt p (oL + 1) wordBody := by
    have h' : BlockAt p oL ([RAMInstr.branch (.eq rLa rZero) (oL + 13)] ++
        (wordBody ++ [.jump oL])) := by simpa [wordLoop] using hb
    exact h'.right.left
  have hql : L₁ / w ≤ wordsFor w L₁ := div_le_wordsFor hw
  refine BlockPostTouched.loop (.eq rLa rZero) (LoopInv w fp dst pa pb L₁) hbr hj
    (fun c pc' hI => by simpa [LoopInv, goto] using hI) ?_
  refine simple_blockPostTouched wordBody hbody wordBody_isSimpleAll ?_
  rintro c _ ⟨⟨h1, h0, hdst, hla, hrpa, hrpb⟩, hne⟩ _
  have hla_pos : 0 < c.data.regs rLa := by
    simp only [condHolds, h0, decide_eq_false_iff_not] at hne
    omega
  have hpa_lt : c.data.regs rPa < B0 := by omega
  have hpb_lt : c.data.regs rPb < B0 := by omega
  refine ⟨?_, ?_⟩
  · unfold LoopInv wordBody
    simp only [execs, exec, _root_.MainSecurity.RAMData.set, _root_.MainSecurity.RAMBinOp.eval,
      Function.update_apply, rOne, rZero, rDst, rPa, rPb, rLa, rLb, rMask, rUa, rUb, rRes,
      Fin.mk.injEq, reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
      at h1 h0 hdst hla hla_pos hrpa hrpb ⊢
    rw [h1, h0, hdst]
    exact ⟨rfl, rfl, rfl, by omega, by omega, by omega⟩
  · unfold wordBody
    simp only [InstrsTouchedBelow, InstrTouchedBelow, exec, _root_.MainSecurity.RAMData.set,
      Function.update_apply, rUa, rUb, rPa, rPb, Fin.mk.injEq, reduceCtorEq, ↓reduceIte,
      true_and, and_true, Nat.reduceEqDiff] at hpa_lt hpb_lt ⊢
    exact ⟨hpa_lt, hpb_lt⟩

theorem blobEqFin_exitsTouched {S : Sig} {enc : (b : S.Base) → S.den b → List Bool}
    {b₁ b₂ : S.Base} (v₁ : S.den b₁) (v₂ : S.den b₂)
    {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    (hb_base dst room oF : Nat) (_hroom : 2 ≤ room)
    (hblk : BlockAt p oF (blobEqFin w dst oF)) :
    let tk := blobEqExtra w (enc b₁ v₁).length (enc b₂ v₂).length
    BlockExitsTouched (spec := spec) w M p oF 48
      (fun c =>
        (c.data.regs regFp + dst < hb_base ∧ c.data.regs regFp + (dst + 1) < hb_base ∧
          hb_base ≤ c.data.regs regHp) ∧
        Repr w enc hb_base (c.data.regs regHp) c.data.mem (.prod (.base b₁) (.base b₂))
          (v₁, v₂) (c.data.mem (c.data.regs regFp + (dst + 1))))
      (fun c => c.data.regs regHp + tk) := by
  intro tk
  set L₁ := (enc b₁ v₁).length
  set L₂ := (enc b₂ v₂).length
  have htk_pos : 0 < tk := pos_blobEqExtra w L₁ L₂
  have hOpen : BlockAt p oF (eqOpen dst) := by
    have h' : BlockAt p oF (eqOpen dst ++ ([RAMInstr.branch (.eq rLa rLb) (oF + 14)] ++
        eqElse ++ [.jump (oF + 48)] ++ eqThen w (oF + 14))) := by
      simpa [blobEqFin, List.append_assoc] using hblk
    exact h'.left
  have hIte : BlockAt p (oF + 11) ([RAMInstr.branch (.eq rLa rLb) (oF + 14)] ++
      (eqElse ++ ([.jump (oF + 48)] ++ eqThen w (oF + 14)))) := by
    have h' : BlockAt p oF (eqOpen dst ++ ([RAMInstr.branch (.eq rLa rLb) (oF + 14)] ++
        (eqElse ++ ([.jump (oF + 48)] ++ eqThen w (oF + 14))))) := by
      simpa [blobEqFin, List.append_assoc] using hblk
    exact h'.right
  have hbr : p[oF + 11]? = some (.branch (.eq rLa rLb) ((oF + 11) + 1 + 2)) :=
    hIte.left.singleton
  have hj : p[(oF + 11) + 1 + 1]? = some (.jump ((oF + 11) + (1 + 2 + 34))) :=
    hIte.right.right.left.singleton
  have hElse : BlockAt p ((oF + 11) + 1) eqElse := hIte.right.left
  have hThen : BlockAt p ((oF + 11) + 1 + 2) (eqThen w (oF + 14)) := hIte.right.right.right
  have hSetup : BlockAt p (oF + 14) (sameSetup w) := by
    have h' : BlockAt p (oF + 14) (sameSetup w ++ (wordLoop (oF + 24) ++ remStore)) := by
      simpa [eqThen, List.append_assoc] using hThen
    exact h'.left
  have hLoop : BlockAt p (oF + 24) (wordLoop (oF + 24)) := by
    have h' : BlockAt p (oF + 14) (sameSetup w ++ (wordLoop (oF + 24) ++ remStore)) := by
      simpa [eqThen, List.append_assoc] using hThen
    exact h'.right.left
  have hRem : BlockAt p (oF + 37) remStore := by
    have h' : BlockAt p (oF + 14) (sameSetup w ++ (wordLoop (oF + 24) ++ remStore)) := by
      simpa [eqThen, List.append_assoc] using hThen
    exact h'.right.right
  refine (BlockPostTouched.param
    (Post := fun _ _ => True)
    (fun c => (c.data.regs regFp, c.data.regs regHp,
      c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1))),
      c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + 1))) ?_).toBlockExitsTouched
  rintro ⟨fp, hp, pa, pb⟩
  set B0 := hp + tk
  let Pre1 (c : RAMCfg numRegs) : Prop :=
    0 < w ∧
    fp + dst < B0 ∧
    pa + 1 + wordsFor w L₁ < B0 ∧
    pb + 1 + wordsFor w L₂ < B0 ∧
    c.data.regs rOne = 1 ∧
    c.data.regs rZero = 0 ∧
    c.data.regs rDst = fp + dst ∧
    c.data.regs rPa = pa ∧
    c.data.regs rPb = pb ∧
    c.data.regs rLa = L₁ ∧
    c.data.regs rLb = L₂
  have hOpenPT : BlockPostTouched (spec := spec) w M p oF 11
      (fun c =>
        (c.data.regs regFp, c.data.regs regHp,
          c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1))),
          c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + 1)) = (fp, hp, pa, pb) ∧
        (c.data.regs regFp + dst < hb_base ∧ c.data.regs regFp + (dst + 1) < hb_base ∧
          hb_base ≤ c.data.regs regHp) ∧
        Repr w enc hb_base (c.data.regs regHp) c.data.mem (.prod (.base b₁) (.base b₂))
          (v₁, v₂) (c.data.mem (c.data.regs regFp + (dst + 1))))
      (fun _ c₁ => Pre1 c₁) (fun _ => B0) := by
    refine simple_blockPostTouched (eqOpen dst) hOpen (eqOpen_isSimpleAll dst) ?_
    rintro c _ ⟨heq, ⟨hd0, hd1, hbh⟩, hrep⟩ hsafe
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hfp, hhp, hpa_eq, hpb_eq⟩ := heq
    obtain ⟨-, -, hp_pair, hr1, hr2⟩ := repr_prod_bounds hrep
    obtain ⟨-, -, hpa_b, hLa⟩ := repr_blob_bounds hr1
    obtain ⟨-, -, hpb_b, hLb⟩ := repr_blob_bounds hr2
    dsimp only at hpa_b hLa hpb_b hLb
    have hpa_b' : pa + 1 + wordsFor w L₁ ≤ hp := by rw [← hpa_eq, ← hhp]; exact hpa_b
    have hpb_b' : pb + 1 + wordsFor w L₂ ≤ hp := by rw [← hpb_eq, ← hhp]; exact hpb_b
    have hw_pos : 0 < w := by
      have hs1 : Fits w 1 := hsafe.1
      rcases w with _ | w'
      · unfold Fits at hs1; omega
      · omega
    have hfpd1 : fp + dst + 1 = fp + (dst + 1) := by omega
    refine ⟨?_, ?_⟩
    · refine ⟨hw_pos, by omega, by omega, by omega, ?_⟩
      rw [hfp] at hLa hLb hpa_eq hpb_eq
      rw [hpa_eq] at hLa
      rw [hpb_eq] at hLb
      unfold eqOpen
      simp only [execs, exec, _root_.MainSecurity.RAMData.set, _root_.MainSecurity.RAMBinOp.eval,
        Function.update_apply, rOne, rZero, rDst, rPa, rPb, rLa, rLb, regFp,
        Fin.mk.injEq, reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff] at hfp ⊢
      rw [hfp, hfpd1, hpa_eq, hpb_eq]
      exact ⟨trivial, trivial, rfl, rfl, rfl, hLa, hLb⟩
    · unfold eqOpen
      have hd1' : fp + (dst + 1) < B0 := by rw [← hfp]; omega
      have hp0' : c.data.mem (fp + (dst + 1)) < B0 := by rw [← hfp]; omega
      have hp1' : c.data.mem (fp + (dst + 1)) + 1 < B0 := by rw [← hfp]; omega
      have hpa' : pa < B0 := by omega
      have hpb' : pb < B0 := by omega
      rw [hfp] at hpa_eq hpb_eq
      simp only [InstrsTouchedBelow, InstrTouchedBelow, exec, _root_.MainSecurity.RAMData.set,
        _root_.MainSecurity.RAMBinOp.eval, Function.update_apply,
        rOne, rZero, rDst, rPa, rPb, rLa, rLb, regFp,
        Fin.mk.injEq, reduceCtorEq, ↓reduceIte, true_and, and_true, Nat.reduceEqDiff]
        at hfp hpa_eq hpb_eq ⊢
      rw [hfp, hfpd1, hpa_eq, hpb_eq]
      exact ⟨hd1', hp0', hp1', hpa', hpb'⟩
  have hElsePT : BlockPostTouched (spec := spec) w M p ((oF + 11) + 1) 1
      (fun c => c.data.regs rDst < B0) (fun _ _ => True) (fun _ => B0) :=
    simple_blockPostTouched eqElse hElse eqElse_isSimpleAll fun c _ hd _ =>
      ⟨trivial, by simpa [eqElse, InstrsTouchedBelow, InstrTouchedBelow] using hd⟩
  have hThenPT : BlockPostTouched (spec := spec) w M p ((oF + 11) + 1 + 2) 34
      (fun c => Pre1 c ∧ L₁ = L₂) (fun _ _ => True) (fun _ => B0) := by
    by_cases hw0 : 0 < w ∧ pa + 1 + wordsFor w L₁ < B0 ∧ pb + 1 + wordsFor w L₁ < B0 ∧ fp + dst < B0
    · obtain ⟨hw, hpaB, hpbB, hdstB⟩ := hw0
      have hSetupPT : BlockPostTouched (spec := spec) w M p (oF + 14) 10
          (fun c => Pre1 c ∧ L₁ = L₂)
          (fun _ c₁ => LoopInv w fp dst pa pb L₁ c₁) (fun _ => B0) := by
        refine simple_blockPostTouched (sameSetup w) hSetup (sameSetup_isSimpleAll w) ?_
        rintro c _ ⟨⟨-, -, -, -, h1, h0, hdst, hrpa, hrpb, hla, -⟩, -⟩ _
        refine ⟨?_, ?_⟩
        · unfold LoopInv sameSetup
          simp only [execs, exec, _root_.MainSecurity.RAMData.set,
            _root_.MainSecurity.RAMBinOp.eval, Function.update_apply,
            rOne, rZero, rW, rDst, rPa, rPb, rLa, rLb, rMask, rUa, rRes,
            Fin.mk.injEq, reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
            at h1 h0 hdst hrpa hrpb hla ⊢
          rw [h1, h0, hdst, hrpa, hrpb, hla]
          exact ⟨rfl, rfl, rfl, le_rfl, rfl, rfl⟩
        · simp [sameSetup, InstrsTouchedBelow, InstrTouchedBelow]
      have hLoopPT := wordLoop_postTouched (spec := spec) (w := w) (M := M) (p := p)
        (oF + 24) fp dst pa pb L₁ B0 hw hpaB hpbB hLoop
      have hRemPT : BlockPostTouched (spec := spec) w M p (oF + 37) 11
          (fun c => LoopInv w fp dst pa pb L₁ c ∧ condHolds c (.eq rLa rZero) = true)
          (fun _ _ => True) (fun _ => B0) := by
        refine simple_blockPostTouched remStore hRem remStore_isSimpleAll ?_
        rintro c _ ⟨⟨h1, h0, hdst, -, hrpa, hrpb⟩, heq0⟩ _
        have hla0 : c.data.regs rLa = 0 := by
          simpa [condHolds, h0] using heq0
        have hql : L₁ / w ≤ wordsFor w L₁ := div_le_wordsFor hw
        have hpa_lt : c.data.regs rPa < B0 := by omega
        have hpb_lt : c.data.regs rPb < B0 := by omega
        refine ⟨trivial, ?_⟩
        unfold remStore
        simp only [InstrsTouchedBelow, InstrTouchedBelow, exec, _root_.MainSecurity.RAMData.set,
          Function.update_apply, rOne, rDst, rPa, rPb, rLb, rMask, rUa, rUb, rRes,
          Fin.mk.injEq, reduceCtorEq, ↓reduceIte, true_and, and_true, Nat.reduceEqDiff]
          at hdst hpa_lt hpb_lt hdstB ⊢
        rw [hdst]
        exact ⟨hpa_lt, hpb_lt, hdstB⟩
      have hSL := BlockPostTouched.seq hSetupPT hLoopPT (fun _ _ _ => le_rfl)
        (fun _ _ _ _ _ hI => ⟨hI, le_rfl⟩) (fun _ _ _ _ _ _ h2 => h2)
      exact BlockPostTouched.seq hSL hRemPT (fun _ _ _ => le_rfl)
        (fun _ _ _ _ _ hI => ⟨hI, le_rfl⟩) (fun _ _ _ _ _ _ _ => trivial)
    · refine BlockPostTouched.vacuous fun c _ ⟨⟨hw, hdstB, hpaB, hpbB, _⟩, hL⟩ => hw0 ?_
      exact ⟨hw, hpaB, hL ▸ hpbB, hdstB⟩
  have hItePT : BlockPostTouched (spec := spec) w M p (oF + 11) 37 Pre1
      (fun _ _ => True) (fun _ => B0) := by
    refine BlockPostTouched.ite (.eq rLa rLb) hbr hj hThenPT hElsePT ?_ ?_
    · intro c _ hP hq
      have hL : L₁ = L₂ := by
        obtain ⟨_, _, _, _, _, _, _, _, _, hla, hlb⟩ := hP
        simpa [condHolds, hla, hlb] using hq
      exact ⟨⟨by simpa [Pre1, goto] using hP, hL⟩, le_rfl, fun _ _ => trivial⟩
    · intro c _ hP _
      obtain ⟨_, hdstB, _, _, _, _, hdst, _⟩ := hP
      exact ⟨by simp [goto, hdst, hdstB], le_rfl, fun _ _ => trivial⟩
  exact (BlockPostTouched.seq hOpenPT hItePT (fun _ _ _ => le_rfl)
    (fun _ _ _ _ _ hP => ⟨hP, le_rfl⟩) (fun _ _ _ _ _ _ _ => trivial)).mono
    (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial)
    (fun c _ hc => by simp only [Prod.mk.injEq] at hc; rw [hc.1.2.1])

end Finisher

/-! ## 2. `blobEqOp_OKT`, `blobEqTbl_OKT`, and `atomicBlobEqTbl_OKT` -/

section Tables

variable {S : Sig} {O : Ops S}

private theorem repr_cast_dom_prod {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp : Nat} {mem : Nat → Nat} {ta : Ty S} {b₁ b₂ : S.Base}
    (h : ta = .prod (.base b₁) (.base b₂)) (v : ta.denote) (x : Nat) :
    Computational.Proofs.WordRAM.Compile.Interface.Repr w enc hb hp mem ta v x →
    Computational.Proofs.WordRAM.Compile.Interface.Repr w enc hb hp mem (.prod (.base b₁) (.base b₂))
      (castDomProd h v) x := by
  cases h; exact id

theorem blobEqOp_OKT (w B : Nat) {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op}
    (sp : BlobEqSpec enc o) : InlineOp.OKT w enc B (blobEqOp w sp) := by
  refine InlineOp.OKT.of_OK (blobEqOp_OK w B sp) ?_
  intro M Γ a ga la ra Xa hA
  refine genTouched_un (Expr.op o a) a (fun _ dst oF => blobEqFin w dst oF) 48
    (fun ρ => sp.extra w (a.eval ρ)) hA le_rfl
    (fun ρ => by simp only [Expr.cost, blobEqOp, Nat.mul_add]; omega)
    (fun _ h => h.1) ?_
  intro p offs dst room oP hroom hblk ρ hb ι spec _ _
  set xy := castDomProd sp.hdom (a.eval ρ)
  refine (blobEqFin_exitsTouched (enc := enc) xy.1 xy.2 hb dst room (oP + la) hroom hblk).mono
    (fun c _ ⟨hP, _, hr⟩ => by
      have hd0 := Computational.Proofs.WordRAM.Compile.Touched.Basic.framePre_win_lt_hb hP
        (j := 0) (by omega)
      have hd1 := Computational.Proofs.WordRAM.Compile.Touched.Basic.framePre_win_lt_hb hP
        (j := 1) (by omega)
      exact ⟨⟨by omega, hd1, hP.2.2.2.2.1⟩, repr_cast_dom_prod sp.hdom (a.eval ρ) _ hr⟩)
    (fun _ _ _ => le_rfl)

theorem blobEqTbl_OKT (w B : Nat) {enc : (b : S.Base) → S.den b → List Bool}
    (spec? : (o : O.Op) → Option (BlobEqSpec enc o)) :
    InlineTbl.OKT w enc B (blobEqTbl w spec?) := by
  intro o io h
  unfold blobEqTbl at h
  cases hs : spec? o with
  | none => rw [hs] at h; cases h
  | some sp =>
    rw [hs] at h
    cases h
    exact blobEqOp_OKT w B sp

theorem atomicBlobEqTbl_OKT (w B ℓ : Nat) (Pt : Type) [BitCodec Pt] :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicBlobEqTbl w ℓ Pt) :=
  blobEqTbl_OKT w B _

end Tables

end Computational.Proofs.WordRAM.Compile.Touched.Inline.BlobEq
