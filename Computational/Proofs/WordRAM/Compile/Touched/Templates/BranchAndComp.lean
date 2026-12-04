/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.Templates.ScalarListsTables  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.Branch  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.Comp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompGen  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.GenOKCAt  -- proof-setup: allow-public-import

/-!
# Touched-address sidecar for `Branch`, `Comp`, `CompGen`, and `GenOKCAt` (`BranchAndComp`)

Untrusted, strictly additive sidecar proving touched-address bounds (`ExprTouched`, `ExprOKT`,
`GenOKT`, `CompTouched`, `CompOKGT`, `GenOKCFT`, `GenOKCT`, `ExtOKCAtT`) for:
* `Templates.Branch`: `iteHead`, `sumHead`, `payloadCopy`, `det_ite`, `win_bind`, `caseGen`,
  `Expr.ite`, `Expr.letE`, `Expr.caseOpt`, `Expr.caseSum` (`genT_ite`, `genT_letE`,
  `genT_caseOpt`, `genT_caseSum`);
* `Templates.Comp`: `Comp.bind`, `Comp.ite`, `armBindC`, `caseGenC`, `Comp.caseOpt`,
  `Comp.caseSum`, `CompTouched.congr`, `CompOKGT.congr`;
* `Form1.GenOKCAt`: `genCFT_bind`, `genCFT_ite`, `genCFT_caseOpt`, `genCFT_caseSum`,
  `ExtOKCAtT`, `asmExtOKCAtT`;
* `Compile.CompCompile` / `Compile.CompGen` / `Compile.CompCompileOn`: `genCT_bind`, `genCT_ite`,
  `genCT_caseOpt`, `genCT_caseSum`, `PrimOKCT`, `genCT_prim`, `SampOKT`, `SampCodeOKT`,
  `sampOKT_ofEmpty`, `genCT_sample`, `QueryOKT`, `QueryCodeOKT`, `QueryCodeOKOnT`, `genCT_query`,
  `genCT_queryAt`, `CompMapCfmOKT`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.Templates.BranchAndComp

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMCond Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface)
open Computational.Proofs.WordRAM.RamLib.Run (obind mem_support_obind)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots Repr
  FrameDiscipline exprFitsW ValFitsW EnvFitsW wireSpec wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre ExprOK compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (JSpec CompOKG CompOKGAt)
open Computational.Proofs.WordRAM.Compile.Prims (execs SafeAll constR loadSlot storeSlot loadOff
  loadSlot_regs loadOff_regs execs_append execs_pc execs_queries)
open Computational.Proofs.WordRAM.Compile.Compose (Mid FramePre.mono_head pre_of_mid disc_repr
  straight_det)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (r2 r3 r4 pre_fits fits_one copyFin
  copyFin_length)
open Computational.Proofs.WordRAM.Compile.Templates.Branch (framePre_congr det_ite iteHead
  iteHead_length iteHead_safe iteHead_facts fits_ite ExprOK_ite win_bind fits_letE ExprOK_letE
  vacuous ExprOK.arm sumHead sumHead_length sumHead_safe sumHead_facts payloadCopy
  payloadCopy_length payloadCopy_spec caseOptArm caseSumArm repr_opt_some repr_sum_inl
  repr_sum_inr ExprOK_caseOpt ExprOK_caseSum)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (fits_bind bind_keyK bindModel
  CompOKG_bind_of CompOKG_bind fits_iteC iteModel CompOKG_ite_of CompOKG_ite armBind_keyP
  armBindModel armBindC_of caseGenModel caseGenC_of caseOptModel CompOKG_caseOpt_of
  CompOKG_caseOpt caseSumModel CompOKG_caseSum_of CompOKG_caseSum)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen codeIte codeLet codeCaseOpt
  codeCaseSum blockAt_cast loopX)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompGen (CompOKG.congr eq_of_mem_gsupp_ret codePrim)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCode QueryCode CompMapCfmCode
  asmExtCodeC)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (DispatchesToS)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow isSimpleAll
  InstrsTouchedBelow instrsTouchedBelow_append constR_instrsTouchedBelow
  loadSlot_instrsTouchedBelow storeSlot_instrsTouchedBelow loadOff_instrsTouchedBelow
  execs_touchedBelow BlockTouched BlockExitsTouched blockExitsTouched_of_det touchedBelow_of_det
  blockTouched_of_jSpec touchedBelow_of_jSpec simple_blockExitsTouched
  blockExitsTouched_seq_of_left framePre_win_lt_hp ExprTouched ExprOKT GenOKT CompTouched
  CompOKGT CompOKGT_ret GenOKCFT GenOKCT)
open Computational.Proofs.WordRAM.Compile.Touched.Templates.WordPrimitives (copyFin_isSimpleAll
  copyFin_instrsTouchedBelow)

/-! ## 1. Straight-line helpers for `Branch` (`iteHead`, `sumHead`, `payloadCopy`) -/

@[simp] theorem iteHead_isSimpleAll (dst : Nat) : isSimpleAll (iteHead dst) = true := rfl
@[simp] theorem sumHead_isSimpleAll (dst : Nat) : isSimpleAll (sumHead dst) = true := rfl
@[simp] theorem payloadCopy_isSimpleAll (dst i k : Nat) :
    isSimpleAll (payloadCopy dst i k) = true := rfl

theorem iteHead_instrsTouchedBelow {B : Nat} (dst : Nat) {c : RAMCfg numRegs}
    (hd1 : c.data.regs regFp + (dst + 1) < B) :
    InstrsTouchedBelow B (iteHead dst) c := by
  unfold iteHead
  rw [instrsTouchedBelow_append]
  exact ⟨loadSlot_instrsTouchedBelow r2 r4 (dst + 1) (by decide) hd1,
    constR_instrsTouchedBelow B r3 0 _⟩

theorem sumHead_instrsTouchedBelow {B : Nat} (dst : Nat) {c : RAMCfg numRegs}
    (hd1 : c.data.regs regFp + (dst + 1) < B)
    (hx : c.data.mem (c.data.regs regFp + (dst + 1)) < B) :
    InstrsTouchedBelow B (sumHead dst) c := by
  unfold sumHead
  rw [instrsTouchedBelow_append, instrsTouchedBelow_append]
  have r1 := loadSlot_regs (c := c) r2 r4 (dst + 1) (by decide)
  set c1 := execs (loadSlot r2 r4 (dst + 1)) c
  have v2 : c1.data.regs r2 = c.data.mem (c.data.regs regFp + (dst + 1)) := by rw [r1]; simp
  exact ⟨⟨loadSlot_instrsTouchedBelow r2 r4 (dst + 1) (by decide) hd1,
    loadOff_instrsTouchedBelow r2 r2 r4 0 (by decide) (by rw [v2]; omega)⟩,
    constR_instrsTouchedBelow B r3 0 _⟩

theorem payloadCopy_instrsTouchedBelow {B : Nat} (dst i k : Nat) {c : RAMCfg numRegs}
    (hd1 : c.data.regs regFp + (dst + 1) < B)
    (hxi : c.data.mem (c.data.regs regFp + (dst + 1)) + i < B)
    (hdk : c.data.regs regFp + (dst + k) < B) :
    InstrsTouchedBelow B (payloadCopy dst i k) c := by
  unfold payloadCopy
  rw [instrsTouchedBelow_append, instrsTouchedBelow_append]
  have r1 := loadSlot_regs (c := c) r2 r4 (dst + 1) (by decide)
  set c1 := execs (loadSlot r2 r4 (dst + 1)) c with hc1
  have v2 : c1.data.regs r2 = c.data.mem (c.data.regs regFp + (dst + 1)) := by rw [r1]; simp
  have fp1 : c1.data.regs regFp = c.data.regs regFp := by rw [r1]; simp
  have r2' := loadOff_regs (c := c1) r2 r2 r4 i (by decide)
  have fp2 : (execs (loadOff r2 r2 r4 i) c1).data.regs regFp = c.data.regs regFp := by
    rw [r2']; simp [fp1]
  refine ⟨⟨loadSlot_instrsTouchedBelow r2 r4 (dst + 1) (by decide) hd1,
    loadOff_instrsTouchedBelow r2 r2 r4 i (by decide) (by rw [v2]; exact hxi)⟩, ?_⟩
  rw [execs_append, ← hc1]
  exact storeSlot_instrsTouchedBelow r2 r4 (dst + k) (by decide) (by rw [fp2]; exact hdk)

/-! ## 2. Generic deterministic branch, binder, and two-way case touched combinators -/

section BranchCombinators

variable {S : Sig} {O : Ops S} {w : Nat} {M : RAMMacros}
  {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs}

/-- `BlockExitsTouched` counterpart of `Branch.det_ite`. -/
theorem det_ite_blockExitsTouched {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {o le lt tT tE : Nat} (cnd : RAMCond numRegs)
    {Pre PreT PreE : RAMCfg numRegs → Prop} {PT PE : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {gT gE : RAMCfg numRegs → RAMCfg numRegs} {B BT BE : RAMCfg numRegs → Nat}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hT : BlockSpec (spec := spec) w M p (o + le + 2) lt PreT
      (fun c c' => c' = gT c ∧ PT c c') tT (fun c => pure (some (gT c))))
    (hTT : BlockTouched (spec := spec) w M p (o + le + 2) lt PreT BT)
    (hE : BlockSpec (spec := spec) w M p (o + 1) le PreE
      (fun c c' => c' = gE c ∧ PE c c') tE (fun c => pure (some (gE c))))
    (hTE : BlockTouched (spec := spec) w M p (o + 1) le PreE BE)
    (hPT : ∀ c, Pre c → condHolds c cnd = true →
      PreT (goto c (o + le + 2)) ∧ BT (goto c (o + le + 2)) ≤ B c)
    (hPE : ∀ c, Pre c → condHolds c cnd = false →
      PreE (goto c (o + 1)) ∧ BE (goto c (o + 1)) ≤ B c) :
    BlockExitsTouched (spec := spec) w M p o (le + 2 + lt) Pre B := by
  refine blockExitsTouched_of_det
    (det_ite cnd hbr hj hT hE (fun c hc h => (hPT c hc h).1) (fun c hc h => (hPE c hc h).1))
    fun c _ hc => ?_
  by_cases h : condHolds c cnd = true
  · simp only [h, ↓reduceIte]
    obtain ⟨hP, hB⟩ := hPT c hc h
    exact (TouchedBelow.goto_left.1 (touchedBelow_of_det hT hTT rfl hP)).mono hB
  · have hf : condHolds c cnd = false := Bool.eq_false_iff.mpr h
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hP, hB⟩ := hPE c hc hf
    exact (TouchedBelow.goto_right.2
      (TouchedBelow.goto_left.1 (touchedBelow_of_det hE hTE rfl hP))).mono hB

/-- `BlockExitsTouched` counterpart of `Branch.win_bind`. -/
theorem win_bind_blockExitsTouched {Γ : List (Ty S)} {t u : Ty S} (ρ : Env Γ) (v : t.denote)
    (e : Expr O (t :: Γ) u) (offs : Slots) (dst room k o lp le sP tP : Nat)
    (tB : Env (t :: Γ) → Nat) (hb : Nat) (X : RAMCfg numRegs → Prop)
    (hk : 1 ≤ k) (hroom : k + 2 ≤ room)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (gP : RAMCfg numRegs → RAMCfg numRegs)
    (hP : BlockSpec (spec := spec) w M p o lp
      (fun c => FramePre w enc ρ offs hb dst room (sP + tB (.cons v ρ) + 6) c ∧ X c)
      (fun c c' => c' = gP c ∧ (c'.queries = c.queries ∧ Mid dst room sP c c' ∧
        Repr w enc hb (c'.data.regs regHp) c'.data.mem t v
          (c'.data.mem (c'.data.regs regFp + (dst + k)))))
      tP (fun c => pure (some (gP c))))
    (hTP : BlockExitsTouched (spec := spec) w M p o lp
      (fun c => FramePre w enc ρ offs hb dst room (sP + tB (.cons v ρ) + 6) c ∧ X c)
      (fun c => c.data.regs regHp + (sP + tB (.cons v ρ) + 6)))
    (hv : ∀ c, X c → EnvFitsW w enc ρ → ValFitsW w enc t v)
    (hX : ∀ c, X c → exprFitsW w enc e (.cons v ρ))
    (hB : ExprOK w M enc p (o + lp) le e ((dst + k) :: offs) (dst + k + 1) (room - (k + 1)) tB)
    (hTB : ExprTouched w M enc p (o + lp) le e ((dst + k) :: offs) (dst + k + 1)
      (room - (k + 1)) tB)
    (hfin : BlockAt p (o + lp + le) (copyFin (dst + k + 1) dst)) :
    BlockExitsTouched (spec := spec) w M p o (lp + le + 6)
      (fun c => FramePre w enc ρ offs hb dst room (sP + tB (.cons v ρ) + 6) c ∧ X c)
      (fun c => c.data.regs regHp + (sP + tB (.cons v ρ) + 6)) := by
  obtain ⟨gB, hBs⟩ := hB (.cons v ρ) hb (spec := spec)
  have keyP : ∀ c c', FramePre w enc ρ offs hb dst room (sP + tB (.cons v ρ) + 6) c → X c →
      Mid dst room sP c c' →
      Repr w enc hb (c'.data.regs regHp) c'.data.mem t v
        (c'.data.mem (c'.data.regs regFp + (dst + k))) →
      FramePre w enc (.cons v ρ) ((dst + k) :: offs) hb (dst + k + 1) (room - (k + 1))
        (tB (.cons v ρ) + 6) c' := by
    intro c c' hF hx hm hr
    have hF' := pre_of_mid (dst' := dst + k + 1) (room' := room - (k + 1)) hF hm (by omega)
      (by omega) (by omega)
    obtain ⟨_, ho, _, _, _, _, henv⟩ := hF
    obtain ⟨hF1, _, hb1, hw1, hbh1, hfit1, henv1⟩ := hF'
    refine ⟨⟨hr, hF1⟩, ?_, hb1, hw1, hbh1, ?_, ⟨hv c hx henv, henv1⟩⟩
    · intro o' ho'
      rcases List.mem_cons.mp ho' with h | h
      · omega
      · have := ho o' h; omega
    · unfold Fits at hfit1 ⊢
      exact Nat.lt_of_le_of_lt (by omega) hfit1
  let PreMid := fun c₁ : RAMCfg numRegs =>
    FramePre w enc (.cons v ρ) ((dst + k) :: offs) hb (dst + k + 1) (room - (k + 1))
      (tB (.cons v ρ) + 6) c₁ ∧ exprFitsW w enc e (.cons v ρ)
  have hPreB : ∀ c₁ : RAMCfg numRegs, PreMid c₁ →
      FramePre w enc (.cons v ρ) ((dst + k) :: offs) hb (dst + k + 1) (room - (k + 1))
        (tB (.cons v ρ)) c₁ ∧ exprFitsW w enc e (.cons v ρ) :=
    fun c₁ hc₁ => ⟨FramePre.mono_head hc₁.1 (by omega), hc₁.2⟩
  have hBs' := hBs.mono (Pre' := fun c₁ => c₁.pc = o + lp ∧ PreMid c₁)
    (fun c₁ hc₁ => ⟨hc₁.1, hPreB c₁ hc₁.2⟩) (fun _ _ _ h => h) le_rfl
  have hTB' := (hTB (.cons v ρ) hb (spec := spec)).mono
    (fun c₁ _ hc₁ => hPreB c₁ hc₁) (fun _ _ _ => le_rfl)
  have hFin : BlockExitsTouched (spec := spec) w M p ((o + lp) + le) 6
      (fun c₂ => c₂.data.regs regFp + (dst + k + 1) < c₂.data.regs regHp ∧
        c₂.data.regs regFp + dst < c₂.data.regs regHp)
      (fun c₂ => c₂.data.regs regHp + 6) :=
    simple_blockExitsTouched (copyFin (dst + k + 1) dst) hfin
      (copyFin_isSimpleAll (dst + k + 1) dst) fun c₂ _ ⟨hk1, hd0⟩ =>
        copyFin_instrsTouchedBelow (dst + k + 1) dst (by omega) (by omega)
  have hBF : BlockExitsTouched (spec := spec) w M p (o + lp) (le + 6) PreMid
      (fun c₁ => c₁.data.regs regHp + (tB (.cons v ρ) + 6)) := by
    refine blockExitsTouched_seq_of_left hBs' hTB' hFin (fun _ _ _ => by omega) ?_
    rintro c₁ c₂ _ ⟨hF₁, _⟩ _ ⟨rfl, -, hdB⟩
    have hmB := Mid.ofDisc hdB
    have hF₂ := pre_of_mid hF₁ hmB (by omega) le_rfl le_rfl
    have hk1 := framePre_win_lt_hp hF₂ (j := 0) (by omega)
    simp only [Nat.add_zero] at hk1
    have hhpB : (gB c₁).data.regs regHp ≤ c₁.data.regs regHp + tB (.cons v ρ) := hdB.2.2.1
    exact ⟨⟨hk1, by omega⟩, by omega⟩
  have hAll : BlockExitsTouched (spec := spec) w M p o (lp + (le + 6))
      (fun c => FramePre w enc ρ offs hb dst room (sP + tB (.cons v ρ) + 6) c ∧ X c)
      (fun c => c.data.regs regHp + (sP + tB (.cons v ρ) + 6)) := by
    refine blockExitsTouched_seq_of_left hP hTP.toBlockTouched hBF (fun _ _ _ => le_rfl) ?_
    rintro c c₁ _ ⟨hF, hx⟩ _ ⟨rfl, -, hmP, hrP⟩
    have hhpP : (gP c).data.regs regHp ≤ c.data.regs regHp + sP := hmP.2.2.1
    exact ⟨⟨keyP c (gP c) hF hx hmP hrP, hX c hx⟩, by omega⟩
  simpa [Nat.add_assoc] using hAll

/-- `ExprTouched` counterpart of `Branch.caseGen`. -/
theorem caseGen_exprTouched {Γ : List (Ty S)} {ts t : Ty S} (x : Expr O Γ t) (e : Expr O Γ ts)
    (head : List (RAMInstr numRegs)) (dec : (Nat → Nat) → Nat → Nat)
    (offs : Slots) (dst room o ls hl le lt : Nat) (tS tArm : Env Γ → Nat) (hroom : 2 ≤ room)
    (hfits : ∀ ρ, exprFitsW w enc x ρ → exprFitsW w enc e ρ)
    (hS : ExprOK w M enc p o ls e offs (dst + 1) (room - 1) tS)
    (hTS : ExprTouched w M enc p o ls e offs (dst + 1) (room - 1) tS)
    (hhead : BlockAt p (o + ls) head) (hhl : head.length = hl) (hsimp : isSimpleAll head = true)
    (hmem : ∀ c : RAMCfg numRegs, (execs head c).data.mem = c.data.mem)
    (hfp : ∀ c : RAMCfg numRegs, (execs head c).data.regs regFp = c.data.regs regFp)
    (hhp : ∀ c : RAMCfg numRegs, (execs head c).data.regs regHp = c.data.regs regHp)
    (h3 : ∀ c : RAMCfg numRegs, (execs head c).data.regs r3 = 0)
    (h2 : ∀ c : RAMCfg numRegs, (execs head c).data.regs r2 = dec c.data.mem (c.data.regs regFp))
    (hsafe : ∀ (ρ : Env Γ) (hb : Nat) (c : RAMCfg numRegs),
      FramePre w enc ρ offs hb dst room hl c →
      Repr w enc hb (c.data.regs regHp) c.data.mem ts (e.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 1))) → SafeAll w head c)
    (htchH : ∀ (ρ : Env Γ) (hb : Nat) (c : RAMCfg numRegs),
      FramePre w enc ρ offs hb dst room hl c →
      Repr w enc hb (c.data.regs regHp) c.data.mem ts (e.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 1))) →
      InstrsTouchedBelow (c.data.regs regHp + hl) head c)
    (hbr : p[o + (ls + hl)]? = some (.branch (.lt r3 r2) (o + (ls + hl) + le + 2)))
    (hE : ∀ (ρ : Env Γ) (hb : Nat) {ι : Type} {spec : OracleSpec ι}
      [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)],
      ∃ g : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := spec) w M p (o + (ls + hl) + 1) le
        (fun c => FramePre w enc ρ offs hb dst room (tArm ρ) c ∧ exprFitsW w enc x ρ ∧
          Repr w enc hb (c.data.regs regHp) c.data.mem ts (e.eval ρ)
            (c.data.mem (c.data.regs regFp + (dst + 1))) ∧
          c.data.regs r2 = dec c.data.mem (c.data.regs regFp) ∧ c.data.regs r2 = 0)
        (fun c c' => c' = g c ∧ True)
        (tArm ρ) (fun c => pure (some (g c))) ∧
      BlockTouched (spec := spec) w M p (o + (ls + hl) + 1) le
        (fun c => FramePre w enc ρ offs hb dst room (tArm ρ) c ∧ exprFitsW w enc x ρ ∧
          Repr w enc hb (c.data.regs regHp) c.data.mem ts (e.eval ρ)
            (c.data.mem (c.data.regs regFp + (dst + 1))) ∧
          c.data.regs r2 = dec c.data.mem (c.data.regs regFp) ∧ c.data.regs r2 = 0)
        (fun c => c.data.regs regHp + tArm ρ))
    (hj : p[o + (ls + hl) + 1 + le]? = some (.jump (o + (ls + hl) + (le + 2 + lt))))
    (hT : ∀ (ρ : Env Γ) (hb : Nat) {ι : Type} {spec : OracleSpec ι}
      [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)],
      ∃ g : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := spec) w M p (o + (ls + hl) + le + 2) lt
        (fun c => FramePre w enc ρ offs hb dst room (tArm ρ) c ∧ exprFitsW w enc x ρ ∧
          Repr w enc hb (c.data.regs regHp) c.data.mem ts (e.eval ρ)
            (c.data.mem (c.data.regs regFp + (dst + 1))) ∧
          c.data.regs r2 = dec c.data.mem (c.data.regs regFp) ∧ 0 < c.data.regs r2)
        (fun c c' => c' = g c ∧ True)
        (tArm ρ) (fun c => pure (some (g c))) ∧
      BlockTouched (spec := spec) w M p (o + (ls + hl) + le + 2) lt
        (fun c => FramePre w enc ρ offs hb dst room (tArm ρ) c ∧ exprFitsW w enc x ρ ∧
          Repr w enc hb (c.data.regs regHp) c.data.mem ts (e.eval ρ)
            (c.data.mem (c.data.regs regFp + (dst + 1))) ∧
          c.data.regs r2 = dec c.data.mem (c.data.regs regFp) ∧ 0 < c.data.regs r2)
        (fun c => c.data.regs regHp + tArm ρ)) :
    ExprTouched w M enc p o (ls + hl + (le + 2 + lt)) x offs dst room
      (fun ρ => tS ρ + (hl + (tArm ρ + 2))) := by
  subst hhl
  intro ρ hb ι spec _ _
  obtain ⟨gS, hSs⟩ := hS ρ hb (spec := spec)
  obtain ⟨gE, hEs, hET⟩ := hE ρ hb (spec := spec)
  obtain ⟨gT, hTs, hTT⟩ := hT ρ hb (spec := spec)
  have hPreS : ∀ c : RAMCfg numRegs,
      FramePre w enc ρ offs hb dst room (tS ρ + (head.length + (tArm ρ + 2))) c ∧
        exprFitsW w enc x ρ →
      FramePre w enc ρ offs hb (dst + 1) (room - 1) (tS ρ) c ∧ exprFitsW w enc e ρ :=
    fun c h => ⟨FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1)
      h.1 (Mid.refl dst room c) (Nat.zero_le _) (by omega) (by omega)) (by omega), hfits ρ h.2⟩
  have hSs' := hSs.mono
    (Pre' := fun c => c.pc = o ∧
      (FramePre w enc ρ offs hb dst room (tS ρ + (head.length + (tArm ρ + 2))) c ∧
        exprFitsW w enc x ρ))
    (fun c h => ⟨h.1, hPreS c h.2⟩) (fun _ _ _ h => h) le_rfl
  have hTS' := (hTS ρ hb (spec := spec)).mono (fun c _ h => hPreS c h) (fun _ _ _ => le_rfl)
  let PreH := fun c₁ : RAMCfg numRegs =>
    FramePre w enc ρ offs hb dst room (head.length + (tArm ρ + 2)) c₁ ∧ exprFitsW w enc x ρ ∧
    Repr w enc hb (c₁.data.regs regHp) c₁.data.mem ts (e.eval ρ)
      (c₁.data.mem (c₁.data.regs regFp + (dst + 1)))
  have hH0 := straight_det (spec := spec) (w := w) (M := M) head hhead
  have hHs := hH0.mono (Pre' := fun c₁ => c₁.pc = o + ls ∧ PreH c₁)
    (fun c₁ ⟨hpc₁, hF₁, _, hr₁⟩ => ⟨hpc₁, hsafe ρ hb c₁ (FramePre.mono_head hF₁ (by omega)) hr₁⟩)
    (fun _ _ _ h => h) le_rfl
  have hHT : BlockExitsTouched (spec := spec) w M p (o + ls) head.length PreH
      (fun c₁ => c₁.data.regs regHp + head.length) :=
    simple_blockExitsTouched head hhead hsimp fun c₁ _ ⟨hF₁, _, hr₁⟩ =>
      htchH ρ hb c₁ (FramePre.mono_head hF₁ (by omega)) hr₁
  let PreBr := fun c₂ : RAMCfg numRegs =>
    FramePre w enc ρ offs hb dst room (tArm ρ + 2) c₂ ∧ exprFitsW w enc x ρ ∧
    Repr w enc hb (c₂.data.regs regHp) c₂.data.mem ts (e.eval ρ)
      (c₂.data.mem (c₂.data.regs regFp + (dst + 1))) ∧
    c₂.data.regs r3 = 0 ∧ c₂.data.regs r2 = dec c₂.data.mem (c₂.data.regs regFp)
  have hBr : BlockExitsTouched (spec := spec) w M p ((o + ls) + head.length) (le + 2 + lt) PreBr
      (fun c₂ => c₂.data.regs regHp + (tArm ρ + 2)) := by
    have heq : o + (ls + head.length) = (o + ls) + head.length := by omega
    rw [heq] at hbr hj hTs hTT hEs hET
    refine det_ite_blockExitsTouched (.lt r3 r2) hbr hj hTs hTT hEs hET
      (fun c₂ ⟨hF₂, hfit₂, hr₂, h3₂, h2₂⟩ hcnd => ?_)
      (fun c₂ ⟨hF₂, hfit₂, hr₂, h3₂, h2₂⟩ hcnd => ?_)
    · have hpos : 0 < c₂.data.regs r2 := by simpa [condHolds, h3₂] using hcnd
      exact ⟨⟨FramePre.mono_head hF₂ (by omega), hfit₂, hr₂, h2₂, hpos⟩, by dsimp only [goto]; omega⟩
    · have hnpos : ¬ 0 < c₂.data.regs r2 := by simpa [condHolds, h3₂] using hcnd
      exact ⟨⟨FramePre.mono_head hF₂ (by omega), hfit₂, hr₂, h2₂, Nat.eq_zero_of_not_pos hnpos⟩,
        by dsimp only [goto]; omega⟩
  have hHBr : BlockExitsTouched (spec := spec) w M p (o + ls) (head.length + (le + 2 + lt)) PreH
      (fun c₁ => c₁.data.regs regHp + (head.length + (tArm ρ + 2))) := by
    refine blockExitsTouched_seq_of_left hHs hHT.toBlockTouched hBr (fun _ _ _ => by omega) ?_
    rintro c₁ c₂ _ ⟨hF₁, hfit₁, hr₁⟩ _ ⟨rfl, -⟩
    refine ⟨⟨FramePre.mono_head (framePre_congr (hfp _) (hhp _) (hmem _) hF₁) (by omega), hfit₁,
      ?_, h3 _, ?_⟩, by rw [hhp]; omega⟩
    · rw [hhp, hmem, hfp]; exact hr₁
    · rw [h2, hmem, hfp]
  have hAll : BlockExitsTouched (spec := spec) w M p o (ls + (head.length + (le + 2 + lt)))
      (fun c => FramePre w enc ρ offs hb dst room (tS ρ + (head.length + (tArm ρ + 2))) c ∧
        exprFitsW w enc x ρ)
      (fun c => c.data.regs regHp + (tS ρ + (head.length + (tArm ρ + 2)))) := by
    refine blockExitsTouched_seq_of_left hSs' hTS' hHBr (fun _ _ _ => by omega) ?_
    rintro c c₁ _ ⟨hF, hfit⟩ _ ⟨rfl, -, hdS⟩
    have hmS := (Mid.ofDisc hdS).widen (dst := dst) (room := room) (by omega) (by omega)
    have hF₁ : FramePre w enc ρ offs hb dst room (head.length + (tArm ρ + 2)) (gS c) :=
      FramePre.mono_head (pre_of_mid hF hmS (by omega) le_rfl le_rfl) (by omega)
    have hhpS : (gS c).data.regs regHp ≤ c.data.regs regHp + tS ρ := hdS.2.2.1
    exact ⟨⟨hF₁, hfit, disc_repr hdS⟩, by omega⟩
  simpa [Nat.add_assoc] using hAll.toBlockTouched

end BranchCombinators

/-! ## 3. `Branch` expression templates (`ite`, `letE`, `caseOpt`, `caseSum`) -/

section BranchExprTemplates

variable {S : Sig} {O : Ops S} {w B : Nat} {M : RAMMacros}
  {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs} {Γ : List (Ty S)}

theorem ExprTouched_ite {t : Ty S} (x : Expr O Γ .bool) (a b : Expr O Γ t)
    (offs : Slots) (dst room o lc la lb : Nat) (tC tA tB : Env Γ → Nat) (hroom : 2 ≤ room)
    (hC : ExprOK w M enc p o lc x offs (dst + 1) (room - 1) tC)
    (hTC : ExprTouched w M enc p o lc x offs (dst + 1) (room - 1) tC)
    (hhead : BlockAt p (o + lc) (iteHead dst))
    (hbr : p[o + (lc + 4)]? = some (.branch (.lt r3 r2) (o + (lc + 4) + lb + 2)))
    (hB : ExprOK w M enc p (o + (lc + 4) + 1) lb b offs dst room tB)
    (hTB : ExprTouched w M enc p (o + (lc + 4) + 1) lb b offs dst room tB)
    (hj : p[o + (lc + 4) + 1 + lb]? = some (.jump (o + (lc + 4) + (lb + 2 + la))))
    (hA : ExprOK w M enc p (o + (lc + 4) + lb + 2) la a offs dst room tA)
    (hTA : ExprTouched w M enc p (o + (lc + 4) + lb + 2) la a offs dst room tA) :
    ExprTouched w M enc p o (lc + 4 + (lb + 2 + la)) (Expr.ite x a b) offs dst room
      (fun ρ => tC ρ + max (tA ρ) (tB ρ) + 6) := by
  have hG := caseGen_exprTouched (Expr.ite x a b) x (iteHead dst)
    (fun mem fp => mem (fp + (dst + 1))) offs dst room o lc 4 lb la tC
    (fun ρ => max (tA ρ) (tB ρ)) hroom (fun _ h => (fits_ite h).1) hC hTC hhead
    (iteHead_length dst) (iteHead_isSimpleAll dst)
    (fun c => (iteHead_facts dst c).1) (fun c => (iteHead_facts dst c).2.1)
    (fun c => (iteHead_facts dst c).2.2.1) (fun c => (iteHead_facts dst c).2.2.2.2)
    (fun c => (iteHead_facts dst c).2.2.2.1)
    (fun _ _ c hF _ => by
      have hpf := pre_fits hF
      exact iteHead_safe dst _ (hpf.1 1 (by omega)).1 (hpf.1 1 (by omega)).2
        (by have := fits_one hF; unfold Fits at this ⊢; omega))
    (fun _ _ c hF _ => iteHead_instrsTouchedBelow dst
      (by have := framePre_win_lt_hp hF (j := 1) (by omega); omega))
    hbr ?_ hj ?_
  · exact ExprTouched.mono_time hG (fun _ => by omega)
  · intro ρ hb ι spec _ _
    by_cases hv : x.eval ρ = true
    · refine ⟨id, vacuous (fun c ⟨_, _, hr, h2c, h0⟩ => ?_),
        BlockTouched.vacuous (fun c _ ⟨_, _, hr, h2c, h0⟩ => ?_)⟩
      · have hmem : c.data.mem (c.data.regs regFp + (dst + 1)) = if x.eval ρ then 1 else 0 := hr
        rw [hv] at hmem; simp at hmem; omega
      · have hmem : c.data.mem (c.data.regs regFp + (dst + 1)) = if x.eval ρ then 1 else 0 := hr
        rw [hv] at hmem; simp at hmem; omega
    · have hv' : x.eval ρ = false := Bool.eq_false_iff.mpr hv
      obtain ⟨g, hg⟩ := ExprOK.arm hB ρ hb (spec := spec)
      have hhlB := le_max_right (tA ρ) (tB ρ)
      refine ⟨g, hg.mono (fun c ⟨hpc, hF, hfit, _, _, _⟩ => ⟨hpc, FramePre.mono_head hF hhlB, ?_⟩)
        (fun _ _ _ ⟨hpc, h1, _⟩ => ⟨hpc, h1, trivial⟩) hhlB,
        (hTB ρ hb (spec := spec)).mono
          (fun c _ ⟨hF, hfit, _, _, _⟩ => ⟨FramePre.mono_head hF hhlB, ?_⟩)
          (fun _ _ _ => by omega)⟩
      · have := (fits_ite hfit).2; simpa [hv'] using this
      · have := (fits_ite hfit).2; simpa [hv'] using this
  · intro ρ hb ι spec _ _
    by_cases hv : x.eval ρ = true
    · obtain ⟨g, hg⟩ := ExprOK.arm hA ρ hb (spec := spec)
      have hhlA := le_max_left (tA ρ) (tB ρ)
      refine ⟨g, hg.mono (fun c ⟨hpc, hF, hfit, _, _, _⟩ => ⟨hpc, FramePre.mono_head hF hhlA, ?_⟩)
        (fun _ _ _ ⟨hpc, h1, _⟩ => ⟨hpc, h1, trivial⟩) hhlA,
        (hTA ρ hb (spec := spec)).mono
          (fun c _ ⟨hF, hfit, _, _, _⟩ => ⟨FramePre.mono_head hF hhlA, ?_⟩)
          (fun _ _ _ => by omega)⟩
      · have := (fits_ite hfit).2; simpa [hv] using this
      · have := (fits_ite hfit).2; simpa [hv] using this
    · have hv' : x.eval ρ = false := Bool.eq_false_iff.mpr hv
      refine ⟨id, vacuous (fun c ⟨_, _, hr, h2c, h0⟩ => ?_),
        BlockTouched.vacuous (fun c _ ⟨_, _, hr, h2c, h0⟩ => ?_)⟩
      · have hmem : c.data.mem (c.data.regs regFp + (dst + 1)) = if x.eval ρ then 1 else 0 := hr
        rw [hv'] at hmem; simp at hmem; omega
      · have hmem : c.data.mem (c.data.regs regFp + (dst + 1)) = if x.eval ρ then 1 else 0 := hr
        rw [hv'] at hmem; simp at hmem; omega

theorem ExprOKT_ite {t : Ty S} (x : Expr O Γ .bool) (a b : Expr O Γ t)
    (offs : Slots) (dst room o lc la lb : Nat) (tC tA tB : Env Γ → Nat) (hroom : 2 ≤ room)
    (hC : ExprOKT w M enc p o lc x offs (dst + 1) (room - 1) tC)
    (hhead : BlockAt p (o + lc) (iteHead dst))
    (hbr : p[o + (lc + 4)]? = some (.branch (.lt r3 r2) (o + (lc + 4) + lb + 2)))
    (hB : ExprOKT w M enc p (o + (lc + 4) + 1) lb b offs dst room tB)
    (hj : p[o + (lc + 4) + 1 + lb]? = some (.jump (o + (lc + 4) + (lb + 2 + la))))
    (hA : ExprOKT w M enc p (o + (lc + 4) + lb + 2) la a offs dst room tA) :
    ExprOKT w M enc p o (lc + 4 + (lb + 2 + la)) (Expr.ite x a b) offs dst room
      (fun ρ => tC ρ + max (tA ρ) (tB ρ) + 6) :=
  ⟨ExprOK_ite x a b offs dst room o lc la lb tC tA tB hroom hC.1 hhead hbr hB.1 hj hA.1,
    ExprTouched_ite x a b offs dst room o lc la lb tC tA tB hroom hC.1 hC.2 hhead hbr hB.1 hB.2
      hj hA.1 hA.2⟩

theorem genT_ite {t : Ty S} (c : Expr O Γ .bool) (a b : Expr O Γ t) {gc ga gb : Gen}
    {lc la lb rc ra rb : Nat} {Xc Xa Xb : Env Γ → Nat} (hC : GenOKT w M enc B gc lc rc Xc c)
    (hA : GenOKT w M enc B ga la ra Xa a) (hB : GenOKT w M enc B gb lb rb Xb b) (hB6 : 6 ≤ B) :
    GenOKT w M enc B (codeIte gc ga gb lc la lb) (lc + 4 + (lb + 2 + la))
      (max 2 (max (rc + 1) (max ra rb))) (fun ρ => Xc ρ + max (Xa ρ) (Xb ρ)) (Expr.ite c a b) := by
  obtain ⟨hlC, tC, hbC, okC⟩ := hC
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  obtain ⟨hlB, tB, hbB, okB⟩ := hB
  refine ⟨fun offs dst o => by simp [codeIte, hlC, hlA, hlB, iteHead_length]; try omega,
    fun ρ => tC ρ + max (tA ρ) (tB ρ) + 6, fun ρ => ?_, ?_⟩
  · have h1 := Nat.mul_le_mul_left B (le_max_left a.cost b.cost)
    have h2 := Nat.mul_le_mul_left B (le_max_right a.cost b.cost)
    have := le_max_left (Xa ρ) (Xb ρ); have := le_max_right (Xa ρ) (Xb ρ)
    have := hbC ρ; have := hbA ρ; have := hbB ρ
    beta_reduce; simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega
  intro p offs dst room o hr hblk
  simp only [codeIte] at hblk
  have hC' := hblk.left.left.left.left.left
  have hH := blockAt_cast (o + lc) hblk.left.left.left.left.right (by rw [hlC])
  have hbr := BlockAt.singleton (blockAt_cast (o + (lc + 4)) hblk.left.left.left.right
    (by simp only [List.length_append, hlC, iteHead_length]))
  have hB' := blockAt_cast (o + (lc + 4) + 1) hblk.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlC, iteHead_length]
        omega)
  have hj := BlockAt.singleton (blockAt_cast (o + (lc + 4) + 1 + lb) hblk.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlC, hlB,
      iteHead_length]; omega))
  have hA' := blockAt_cast (o + (lc + 4) + lb + 2) hblk.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlC, hlB,
      iteHead_length]; omega)
  exact ExprOKT_ite c a b offs dst room o lc la lb tC tA tB (by omega)
    (okC p offs (dst + 1) (room - 1) o (by omega) hC') hH hbr
    (okB p offs dst room _ (by omega) hB') hj (okA p offs dst room _ (by omega) hA')

theorem ExprTouched_letE {t u : Ty S} (x : Expr O Γ t) (e : Expr O (t :: Γ) u)
    (offs : Slots) (dst room o lx le : Nat) (tX : Env Γ → Nat) (tB : Env (t :: Γ) → Nat)
    (hroom : 3 ≤ room)
    (hX : ExprOK w M enc p o lx x offs (dst + 1) (room - 1) tX)
    (hTX : ExprTouched w M enc p o lx x offs (dst + 1) (room - 1) tX)
    (hB : ExprOK w M enc p (o + lx) le e ((dst + 1) :: offs) (dst + 2) (room - 2) tB)
    (hTB : ExprTouched w M enc p (o + lx) le e ((dst + 1) :: offs) (dst + 2) (room - 2) tB)
    (hfin : BlockAt p (o + lx + le) (copyFin (dst + 2) dst)) :
    ExprTouched w M enc p o (lx + le + 6) (Expr.letE x e) offs dst room
      (fun ρ => tX ρ + tB (.cons (x.eval ρ) ρ) + 6) := by
  intro ρ hb ι spec _ _
  obtain ⟨gX, hXs⟩ := hX ρ hb (spec := spec)
  have hPreX : ∀ c : RAMCfg numRegs,
      FramePre w enc ρ offs hb dst room (tX ρ + tB (.cons (x.eval ρ) ρ) + 6) c ∧
        exprFitsW w enc (Expr.letE x e) ρ →
      FramePre w enc ρ offs hb (dst + 1) (room - 1) (tX ρ) c ∧ exprFitsW w enc x ρ :=
    fun c h => ⟨FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1)
      h.1 (Mid.refl dst room c) (Nat.zero_le _) (by omega) (by omega)) (by omega),
      (fits_letE h.2).1⟩
  have hXs' : BlockSpec (spec := spec) w M p o lx
      (fun c => FramePre w enc ρ offs hb dst room (tX ρ + tB (.cons (x.eval ρ) ρ) + 6) c ∧
        exprFitsW w enc (Expr.letE x e) ρ)
      (fun c c' => c' = gX c ∧ (c'.queries = c.queries ∧ Mid dst room (tX ρ) c c' ∧
        Repr w enc hb (c'.data.regs regHp) c'.data.mem t (x.eval ρ)
          (c'.data.mem (c'.data.regs regFp + (dst + 1)))))
      (tX ρ) (fun c => pure (some (gX c))) :=
    hXs.mono (fun c h => ⟨h.1, hPreX c h.2⟩)
      (fun _ _ _ ⟨hpc, h1, h2, hd⟩ => ⟨hpc, h1, h2,
        (Mid.ofDisc hd).widen (dst := dst) (room := room) (by omega) (by omega), disc_repr hd⟩)
      le_rfl
  have hTX' : BlockExitsTouched (spec := spec) w M p o lx
      (fun c => FramePre w enc ρ offs hb dst room (tX ρ + tB (.cons (x.eval ρ) ρ) + 6) c ∧
        exprFitsW w enc (Expr.letE x e) ρ)
      (fun c => c.data.regs regHp + (tX ρ + tB (.cons (x.eval ρ) ρ) + 6)) :=
    blockExitsTouched_of_det hXs' fun c hpc hc =>
      (touchedBelow_of_det hXs (hTX ρ hb (spec := spec)) hpc (hPreX c hc)).mono (by omega)
  exact (win_bind_blockExitsTouched ρ (x.eval ρ) e offs dst room 1 o lx le (tX ρ) (tX ρ) tB hb
    (fun _ => exprFitsW w enc (Expr.letE x e) ρ) le_rfl (by omega) gX hXs' hTX'
    (fun _ h henv => exprFitsW_val w enc x ρ henv (fits_letE h).1)
    (fun _ h => (fits_letE h).2) hB hTB hfin).toBlockTouched

theorem ExprOKT_letE {t u : Ty S} (x : Expr O Γ t) (e : Expr O (t :: Γ) u)
    (offs : Slots) (dst room o lx le : Nat) (tX : Env Γ → Nat) (tB : Env (t :: Γ) → Nat)
    (hroom : 3 ≤ room)
    (hX : ExprOKT w M enc p o lx x offs (dst + 1) (room - 1) tX)
    (hB : ExprOKT w M enc p (o + lx) le e ((dst + 1) :: offs) (dst + 2) (room - 2) tB)
    (hfin : BlockAt p (o + lx + le) (copyFin (dst + 2) dst)) :
    ExprOKT w M enc p o (lx + le + 6) (Expr.letE x e) offs dst room
      (fun ρ => tX ρ + tB (.cons (x.eval ρ) ρ) + 6) :=
  ⟨ExprOK_letE x e offs dst room o lx le tX tB hroom hX.1 hB.1 hfin,
    ExprTouched_letE x e offs dst room o lx le tX tB hroom hX.1 hX.2 hB.1 hB.2 hfin⟩

theorem genT_letE {t u : Ty S} (x : Expr O Γ t) (b : Expr O (t :: Γ) u) {gx gb : Gen}
    {lx lb rx rb : Nat} {Xx : Env Γ → Nat} {Xb : Env (t :: Γ) → Nat}
    (hX : GenOKT w M enc B gx lx rx Xx x) (hB : GenOKT w M enc B gb lb rb Xb b) (hB6 : 6 ≤ B) :
    GenOKT w M enc B (codeLet gx gb lx lb) (lx + lb + 6) (max 3 (max (rx + 1) (rb + 2)))
      (fun ρ => Xx ρ + Xb (.cons (x.eval ρ) ρ)) (Expr.letE x b) := by
  obtain ⟨hlX, tX, hbX, okX⟩ := hX
  obtain ⟨hlB, tB, hbB, okB⟩ := hB
  refine ⟨fun offs dst o => by simp [codeLet, hlX, hlB, copyFin_length]; try omega,
    fun ρ => tX ρ + tB (.cons (x.eval ρ) ρ) + 6, fun ρ => ?_, ?_⟩
  · have := hbX ρ; have := hbB (.cons (x.eval ρ) ρ)
    beta_reduce; simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega
  intro p offs dst room o hr hblk
  simp only [codeLet] at hblk
  have h1 := hblk.left.left
  have h2 := blockAt_cast (o + lx) hblk.left.right (by rw [hlX])
  have h3 := blockAt_cast (o + lx + lb) hblk.right
    (by simp only [List.length_append, hlX, hlB]; omega)
  exact ExprOKT_letE x b offs dst room o lx lb tX tB (by omega)
    (okX p offs (dst + 1) (room - 1) o (by omega) h1)
    (okB p ((dst + 1) :: offs) (dst + 2) (room - 2) (o + lx) (by omega) h2) h3

theorem ExprTouched_caseOpt {t u : Ty S} (e : Expr O Γ (.opt t)) (n : Expr O Γ u)
    (s : Expr O (t :: Γ) u) (offs : Slots) (dst room o ls ln lsb : Nat) (tE tN : Env Γ → Nat)
    (tSo : Env (t :: Γ) → Nat) (hroom : 4 ≤ room)
    (hS : ExprOK w M enc p o ls e offs (dst + 1) (room - 1) tE)
    (hTS : ExprTouched w M enc p o ls e offs (dst + 1) (room - 1) tE)
    (hhead : BlockAt p (o + ls) (iteHead dst))
    (hbr : p[o + (ls + 4)]? = some (.branch (.lt r3 r2) (o + (ls + 4) + ln + 2)))
    (hN : ExprOK w M enc p (o + (ls + 4) + 1) ln n offs dst room tN)
    (hTN : ExprTouched w M enc p (o + (ls + 4) + 1) ln n offs dst room tN)
    (hj : p[o + (ls + 4) + 1 + ln]? = some (.jump (o + (ls + 4) + (ln + 2 + (9 + lsb + 6)))))
    (hpc : BlockAt p (o + (ls + 4) + ln + 2) (payloadCopy dst 0 2))
    (hB : ExprOK w M enc p (o + (ls + 4) + ln + 2 + 9) lsb s ((dst + 2) :: offs) (dst + 3)
      (room - 3) tSo)
    (hTB : ExprTouched w M enc p (o + (ls + 4) + ln + 2 + 9) lsb s ((dst + 2) :: offs) (dst + 3)
      (room - 3) tSo)
    (hfin : BlockAt p (o + (ls + 4) + ln + 2 + 9 + lsb) (copyFin (dst + 3) dst)) :
    ExprTouched w M enc p o (ls + 4 + (ln + 2 + (9 + lsb + 6))) (Expr.caseOpt e n s) offs dst room
      (fun ρ => tE ρ + (4 + (caseOptArm e tN tSo ρ + 2))) := by
  refine caseGen_exprTouched (Expr.caseOpt e n s) e (iteHead dst)
    (fun mem fp => mem (fp + (dst + 1))) offs dst room o ls 4 ln (9 + lsb + 6) tE
    (caseOptArm e tN tSo) (by omega)
    (fun _ h => by simp only [exprFitsW] at h; exact h.1) hS hTS hhead (iteHead_length dst)
    (iteHead_isSimpleAll dst)
    (fun c => (iteHead_facts dst c).1) (fun c => (iteHead_facts dst c).2.1)
    (fun c => (iteHead_facts dst c).2.2.1) (fun c => (iteHead_facts dst c).2.2.2.2)
    (fun c => (iteHead_facts dst c).2.2.2.1)
    (fun _ _ c hF _ => by
      have hpf := pre_fits hF
      exact iteHead_safe dst _ (hpf.1 1 (by omega)).1 (hpf.1 1 (by omega)).2
        (by have := fits_one hF; unfold Fits at this ⊢; omega))
    (fun _ _ c hF _ => iteHead_instrsTouchedBelow dst
      (by have := framePre_win_lt_hp hF (j := 1) (by omega); omega))
    hbr ?_ hj ?_
  · intro ρ hb ι spec _ _
    rcases hev : e.eval ρ with _ | v
    · obtain ⟨g, hg⟩ := ExprOK.arm hN ρ hb (spec := spec)
      have ht : caseOptArm e tN tSo ρ = tN ρ := by simp [caseOptArm, hev]
      refine ⟨g, hg.mono (fun c h => ⟨h.1, by rw [← ht]; exact h.2.1, ?_⟩)
        (fun _ _ _ ⟨hpc', h1, _⟩ => ⟨hpc', h1, trivial⟩) (by rw [ht]),
        (hTN ρ hb (spec := spec)).mono (fun c _ h => ⟨by rw [← ht]; exact h.1, ?_⟩)
          (fun _ _ _ => by rw [ht])⟩
      · have := h.2.2.1; simp only [exprFitsW, hev] at this; exact this.2
      · have := h.2.1; simp only [exprFitsW, hev] at this; exact this.2
    · refine ⟨id, vacuous (fun c ⟨_, _, hr, h2c, h0⟩ => ?_),
        BlockTouched.vacuous (fun c _ ⟨_, _, hr, h2c, h0⟩ => ?_)⟩
      · have := (repr_opt_some hr).1; omega
      · have := (repr_opt_some hr).1; omega
  · intro ρ hb ι spec _ _
    rcases hev : e.eval ρ with _ | v
    · refine ⟨id, vacuous (fun c ⟨_, _, hr, h2c, h0⟩ => ?_),
        BlockTouched.vacuous (fun c _ ⟨_, _, hr, h2c, h0⟩ => ?_)⟩
      · have : c.data.mem (c.data.regs regFp + (dst + 1)) = 0 := hr; omega
      · have : c.data.mem (c.data.regs regFp + (dst + 1)) = 0 := hr; omega
    · have ht : caseOptArm e tN tSo ρ = 9 + tSo (.cons v ρ) + 6 := by
        simp [caseOptArm, hev]; omega
      let X : RAMCfg numRegs → Prop := fun c => exprFitsW w enc (Expr.caseOpt e n s) ρ ∧
        Repr w enc hb (c.data.regs regHp) c.data.mem (.opt t) (some v)
          (c.data.mem (c.data.regs regFp + (dst + 1)))
      have hP : BlockSpec (spec := spec) w M p (o + (ls + 4) + ln + 2) 9
          (fun c => FramePre w enc ρ offs hb dst room (9 + tSo (.cons v ρ) + 6) c ∧ X c)
          (fun c c' => c' = execs (payloadCopy dst 0 2) c ∧ (c'.queries = c.queries ∧
            Mid dst room 9 c c' ∧ Repr w enc hb (c'.data.regs regHp) c'.data.mem t v
              (c'.data.mem (c'.data.regs regFp + (dst + 2)))))
          9 (fun c => pure (some (execs (payloadCopy dst 0 2) c))) := by
        have h0 := straight_det (spec := spec) (w := w) (M := M) _ hpc
        rw [payloadCopy_length] at h0
        refine h0.mono (fun c ⟨hpc0, hF, hX⟩ => ⟨hpc0, ?_⟩) ?_ le_rfl
        · have hpf := pre_fits hF
          obtain ⟨_, _, _, hrx⟩ := repr_opt_some hX.2
          exact (payloadCopy_spec dst room 0 2 hb v c (by omega) (by omega) hpf.1 hpf.2.2.2.1
            hpf.2.2.2.2 (by have := fits_one hF; unfold Fits at this ⊢; omega)
            (by have := hpf.2.1 0 (Nat.zero_le _); unfold Fits at this ⊢; omega)
            (by simpa using hrx)).1
        · rintro c c' ⟨-, hF, hX⟩ ⟨hpc', rfl, -⟩
          have hpf := pre_fits hF
          obtain ⟨_, _, _, hrx⟩ := repr_opt_some hX.2
          obtain ⟨-, hm, hr⟩ := payloadCopy_spec dst room 0 2 hb v c (by omega) (by omega) hpf.1
            hpf.2.2.2.1 hpf.2.2.2.2 (by have := fits_one hF; unfold Fits at this ⊢; omega)
            (by have := hpf.2.1 0 (Nat.zero_le _); unfold Fits at this ⊢; omega)
            (by simpa using hrx)
          exact ⟨hpc', rfl, execs_queries _ _, hm.mono (Nat.zero_le _), hr⟩
      have hTP : BlockExitsTouched (spec := spec) w M p (o + (ls + 4) + ln + 2) 9
          (fun c => FramePre w enc ρ offs hb dst room (9 + tSo (.cons v ρ) + 6) c ∧ X c)
          (fun c => c.data.regs regHp + (9 + tSo (.cons v ρ) + 6)) :=
        simple_blockExitsTouched (payloadCopy dst 0 2) hpc (payloadCopy_isSimpleAll dst 0 2)
          fun c _ ⟨hF, hX⟩ => by
            have hxh := (repr_opt_some hX.2).2.2.1
            exact payloadCopy_instrsTouchedBelow dst 0 2
              (by have := framePre_win_lt_hp hF (j := 1) (by omega); omega)
              (by omega)
              (by have := framePre_win_lt_hp hF (j := 2) (by omega); omega)
      have hv' : ∀ c, X c → EnvFitsW w enc ρ → ValFitsW w enc t v := fun _ hX henv => by
        have hfx : exprFitsW w enc e ρ := by have := hX.1; simp only [exprFitsW] at this; exact this.1
        have h1 := exprFitsW_val w enc e ρ henv hfx
        rw [hev] at h1; exact h1
      have hX' : ∀ c, X c → exprFitsW w enc s (.cons v ρ) := fun _ hX => by
        have := hX.1; simp only [exprFitsW, hev] at this; exact this.2
      obtain ⟨g, hg⟩ := win_bind (w := w) (M := M) (enc := enc) (p := p) ρ v s offs dst
        room 2 (o + (ls + 4) + ln + 2) 9 lsb 9 9 tSo hb X (by omega) (by omega) _ hP hv' hX' hB
        hfin
      have hgT := (win_bind_blockExitsTouched ρ v s offs dst room 2 (o + (ls + 4) + ln + 2) 9 lsb
        9 9 tSo hb X (by omega) (by omega) _ hP hTP hv' hX' hB hTB hfin).toBlockTouched
      exact ⟨g, hg.mono (fun c ⟨hpc0, hF, hfit, hr, _, _⟩ => ⟨hpc0, by rw [← ht]; exact hF,
        hfit, hr⟩) (fun _ _ _ ⟨hpc', h1, _⟩ => ⟨hpc', h1, trivial⟩) (by rw [ht]),
        hgT.mono (fun c _ ⟨hF, hfit, hr, _, _⟩ => ⟨by rw [← ht]; exact hF, hfit, hr⟩)
          (fun _ _ _ => by rw [ht])⟩

theorem ExprOKT_caseOpt {t u : Ty S} (e : Expr O Γ (.opt t)) (n : Expr O Γ u)
    (s : Expr O (t :: Γ) u) (offs : Slots) (dst room o ls ln lsb : Nat) (tE tN : Env Γ → Nat)
    (tSo : Env (t :: Γ) → Nat) (hroom : 4 ≤ room)
    (hS : ExprOKT w M enc p o ls e offs (dst + 1) (room - 1) tE)
    (hhead : BlockAt p (o + ls) (iteHead dst))
    (hbr : p[o + (ls + 4)]? = some (.branch (.lt r3 r2) (o + (ls + 4) + ln + 2)))
    (hN : ExprOKT w M enc p (o + (ls + 4) + 1) ln n offs dst room tN)
    (hj : p[o + (ls + 4) + 1 + ln]? = some (.jump (o + (ls + 4) + (ln + 2 + (9 + lsb + 6)))))
    (hpc : BlockAt p (o + (ls + 4) + ln + 2) (payloadCopy dst 0 2))
    (hB : ExprOKT w M enc p (o + (ls + 4) + ln + 2 + 9) lsb s ((dst + 2) :: offs) (dst + 3)
      (room - 3) tSo)
    (hfin : BlockAt p (o + (ls + 4) + ln + 2 + 9 + lsb) (copyFin (dst + 3) dst)) :
    ExprOKT w M enc p o (ls + 4 + (ln + 2 + (9 + lsb + 6))) (Expr.caseOpt e n s) offs dst room
      (fun ρ => tE ρ + (4 + (caseOptArm e tN tSo ρ + 2))) :=
  ⟨ExprOK_caseOpt e n s offs dst room o ls ln lsb tE tN tSo hroom hS.1 hhead hbr hN.1 hj hpc
      hB.1 hfin,
    ExprTouched_caseOpt e n s offs dst room o ls ln lsb tE tN tSo hroom hS.1 hS.2 hhead hbr hN.1
      hN.2 hj hpc hB.1 hB.2 hfin⟩

theorem genT_caseOpt {t u : Ty S} (e : Expr O Γ (.opt t)) (n : Expr O Γ u)
    (s : Expr O (t :: Γ) u) {ge gn gs : Gen} {le ln ls re rn rs : Nat} {Xe Xn : Env Γ → Nat}
    {Xs : Env (t :: Γ) → Nat}
    (hE : GenOKT w M enc B ge le re Xe e) (hN : GenOKT w M enc B gn ln rn Xn n)
    (hS : GenOKT w M enc B gs ls rs Xs s) (hB21 : 21 ≤ B) :
    GenOKT w M enc B (codeCaseOpt ge gn gs le ln ls) (le + 4 + (ln + 2 + (9 + ls + 6)))
      (max 4 (max (re + 1) (max rn (rs + 3))))
      (fun ρ => Xe ρ + Option.elim (e.eval ρ) (Xn ρ) (fun v => Xs (.cons v ρ)))
      (Expr.caseOpt e n s) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE
  obtain ⟨hlN, tN, hbN, okN⟩ := hN
  obtain ⟨hlS, tS, hbS, okS⟩ := hS
  refine ⟨fun offs dst o => by
      simp [codeCaseOpt, hlE, hlN, hlS, iteHead_length, payloadCopy_length, copyFin_length]
      try omega,
    fun ρ => tE ρ + (4 + (caseOptArm e tN tS ρ + 2)), fun ρ => ?_, ?_⟩
  · have h1 := Nat.mul_le_mul_left B (le_max_left n.cost s.cost)
    have h2 := Nat.mul_le_mul_left B (le_max_right n.cost s.cost)
    have harm : caseOptArm e tN tS ρ ≤
        B * max n.cost s.cost + Option.elim (e.eval ρ) (Xn ρ) (fun v => Xs (.cons v ρ)) + 15 := by
      unfold caseOptArm
      cases e.eval ρ with
      | none => have := hbN ρ; simp only [Option.elim]; omega
      | some v => have := hbS (.cons v ρ); simp only [Option.elim]; omega
    have := hbE ρ
    beta_reduce; simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega
  intro p offs dst room o hr hblk
  simp only [codeCaseOpt] at hblk
  have hE' := hblk.left.left.left.left.left.left.left
  have hH := blockAt_cast (o + le) hblk.left.left.left.left.left.left.right (by rw [hlE])
  have hbr := BlockAt.singleton (blockAt_cast (o + (le + 4)) hblk.left.left.left.left.left.right
    (by simp only [List.length_append, hlE, iteHead_length]))
  have hN' := blockAt_cast (o + (le + 4) + 1) hblk.left.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, iteHead_length]
        omega)
  have hj := BlockAt.singleton (blockAt_cast (o + (le + 4) + 1 + ln) hblk.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN,
      iteHead_length]; omega))
  have hpc := blockAt_cast (o + (le + 4) + ln + 2) hblk.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN,
      iteHead_length]; omega)
  have hS' := blockAt_cast (o + (le + 4) + ln + 2 + 9) hblk.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN,
      iteHead_length, payloadCopy_length]; omega)
  have hfin := blockAt_cast (o + (le + 4) + ln + 2 + 9 + ls) hblk.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN, hlS,
      iteHead_length, payloadCopy_length]; omega)
  exact ExprOKT_caseOpt e n s offs dst room o le ln ls tE tN tS (by omega)
    (okE p offs (dst + 1) (room - 1) o (by omega) hE') hH hbr
    (okN p offs dst room _ (by omega) hN') hj hpc
    (okS p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) hS') hfin

theorem ExprTouched_caseSum {t u v : Ty S} (e : Expr O Γ (.sum t u))
    (l : Expr O (t :: Γ) v) (r : Expr O (u :: Γ) v) (offs : Slots) (dst room o ls ll lr : Nat)
    (tE : Env Γ → Nat) (tL : Env (t :: Γ) → Nat) (tR : Env (u :: Γ) → Nat) (hroom : 4 ≤ room)
    (hS : ExprOK w M enc p o ls e offs (dst + 1) (room - 1) tE)
    (hTS : ExprTouched w M enc p o ls e offs (dst + 1) (room - 1) tE)
    (hhead : BlockAt p (o + ls) (sumHead dst))
    (hbr : p[o + (ls + 7)]? = some (.branch (.lt r3 r2) (o + (ls + 7) + (9 + ll + 6) + 2)))
    (hpcL : BlockAt p (o + (ls + 7) + 1) (payloadCopy dst 1 2))
    (hL : ExprOK w M enc p (o + (ls + 7) + 1 + 9) ll l ((dst + 2) :: offs) (dst + 3)
      (room - 3) tL)
    (hTL : ExprTouched w M enc p (o + (ls + 7) + 1 + 9) ll l ((dst + 2) :: offs) (dst + 3)
      (room - 3) tL)
    (hfinL : BlockAt p (o + (ls + 7) + 1 + 9 + ll) (copyFin (dst + 3) dst))
    (hj : p[o + (ls + 7) + 1 + (9 + ll + 6)]? =
      some (.jump (o + (ls + 7) + ((9 + ll + 6) + 2 + (9 + lr + 6)))))
    (hpcR : BlockAt p (o + (ls + 7) + (9 + ll + 6) + 2) (payloadCopy dst 1 2))
    (hR : ExprOK w M enc p (o + (ls + 7) + (9 + ll + 6) + 2 + 9) lr r ((dst + 2) :: offs)
      (dst + 3) (room - 3) tR)
    (hTR : ExprTouched w M enc p (o + (ls + 7) + (9 + ll + 6) + 2 + 9) lr r ((dst + 2) :: offs)
      (dst + 3) (room - 3) tR)
    (hfinR : BlockAt p (o + (ls + 7) + (9 + ll + 6) + 2 + 9 + lr) (copyFin (dst + 3) dst)) :
    ExprTouched w M enc p o (ls + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6))) (Expr.caseSum e l r) offs
      dst room (fun ρ => tE ρ + (7 + (caseSumArm e tL tR ρ + 2))) := by
  refine caseGen_exprTouched (Expr.caseSum e l r) e (sumHead dst)
    (fun mem fp => mem (mem (fp + (dst + 1)))) offs dst room o ls 7 (9 + ll + 6) (9 + lr + 6) tE
    (caseSumArm e tL tR) (by omega)
    (fun _ h => by simp only [exprFitsW] at h; exact h.1) hS hTS hhead (sumHead_length dst)
    (sumHead_isSimpleAll dst)
    (fun c => (sumHead_facts dst c).1) (fun c => (sumHead_facts dst c).2.1)
    (fun c => (sumHead_facts dst c).2.2.1) (fun c => (sumHead_facts dst c).2.2.2.2)
    (fun c => (sumHead_facts dst c).2.2.2.1)
    (fun ρ _ c hF hr => by
      have hpf := pre_fits hF
      have hxb : c.data.mem (c.data.regs regFp + (dst + 1)) + 2 ≤ c.data.regs regHp := by
        rcases hev : e.eval ρ with a | b
        · rw [hev] at hr; exact (repr_sum_inl hr).2.2.1
        · rw [hev] at hr; exact (repr_sum_inr hr).2.2.1
      exact sumHead_safe dst _ (hpf.1 1 (by omega)).1 (hpf.1 1 (by omega)).2
        (by have := fits_one hF; unfold Fits at this ⊢; omega)
        (by have := hpf.2.1 0 (Nat.zero_le _); unfold Fits at this ⊢; omega))
    (fun ρ _ c hF hr => by
      have hxb : c.data.mem (c.data.regs regFp + (dst + 1)) + 2 ≤ c.data.regs regHp := by
        rcases hev : e.eval ρ with a | b
        · rw [hev] at hr; exact (repr_sum_inl hr).2.2.1
        · rw [hev] at hr; exact (repr_sum_inr hr).2.2.1
      exact sumHead_instrsTouchedBelow dst
        (by have := framePre_win_lt_hp hF (j := 1) (by omega); omega) (by omega))
    hbr ?_ hj ?_
  · intro ρ hb ι spec _ _
    rcases hev : e.eval ρ with a | b
    · have ht : caseSumArm e tL tR ρ = 9 + tL (.cons a ρ) + 6 := by
        simp only [caseSumArm, hev]; omega
      let X : RAMCfg numRegs → Prop := fun c => exprFitsW w enc (Expr.caseSum e l r) ρ ∧
        Repr w enc hb (c.data.regs regHp) c.data.mem (.sum t u) (.inl a)
          (c.data.mem (c.data.regs regFp + (dst + 1)))
      have hP : BlockSpec (spec := spec) w M p (o + (ls + 7) + 1) 9
          (fun c => FramePre w enc ρ offs hb dst room (9 + tL (.cons a ρ) + 6) c ∧ X c)
          (fun c c' => c' = execs (payloadCopy dst 1 2) c ∧ (c'.queries = c.queries ∧
            Mid dst room 9 c c' ∧ Repr w enc hb (c'.data.regs regHp) c'.data.mem t a
              (c'.data.mem (c'.data.regs regFp + (dst + 2)))))
          9 (fun c => pure (some (execs (payloadCopy dst 1 2) c))) := by
        have h0 := straight_det (spec := spec) (w := w) (M := M) _ hpcL
        rw [payloadCopy_length] at h0
        refine h0.mono (fun c ⟨hpc0, hF, hX⟩ => ⟨hpc0, ?_⟩) ?_ le_rfl
        · have hpf := pre_fits hF
          obtain ⟨_, _, _, -, hrx⟩ := repr_sum_inl hX.2
          exact (payloadCopy_spec dst room 1 2 hb a c (by omega) (by omega) hpf.1 hpf.2.2.2.1
            hpf.2.2.2.2 (by have := fits_one hF; unfold Fits at this ⊢; omega)
            (by have := hpf.2.1 0 (Nat.zero_le _); unfold Fits at this ⊢; omega) hrx).1
        · rintro c c' ⟨-, hF, hX⟩ ⟨hpc', rfl, -⟩
          have hpf := pre_fits hF
          obtain ⟨_, _, _, -, hrx⟩ := repr_sum_inl hX.2
          obtain ⟨-, hm, hr⟩ := payloadCopy_spec dst room 1 2 hb a c (by omega) (by omega) hpf.1
            hpf.2.2.2.1 hpf.2.2.2.2 (by have := fits_one hF; unfold Fits at this ⊢; omega)
            (by have := hpf.2.1 0 (Nat.zero_le _); unfold Fits at this ⊢; omega) hrx
          exact ⟨hpc', rfl, execs_queries _ _, hm.mono (Nat.zero_le _), hr⟩
      have hTP : BlockExitsTouched (spec := spec) w M p (o + (ls + 7) + 1) 9
          (fun c => FramePre w enc ρ offs hb dst room (9 + tL (.cons a ρ) + 6) c ∧ X c)
          (fun c => c.data.regs regHp + (9 + tL (.cons a ρ) + 6)) :=
        simple_blockExitsTouched (payloadCopy dst 1 2) hpcL (payloadCopy_isSimpleAll dst 1 2)
          fun c _ ⟨hF, hX⟩ => by
            have hxh := (repr_sum_inl hX.2).2.2.1
            exact payloadCopy_instrsTouchedBelow dst 1 2
              (by have := framePre_win_lt_hp hF (j := 1) (by omega); omega)
              (by omega)
              (by have := framePre_win_lt_hp hF (j := 2) (by omega); omega)
      have hv' : ∀ c, X c → EnvFitsW w enc ρ → ValFitsW w enc t a := fun _ hX henv => by
        have hfx : exprFitsW w enc e ρ := by have := hX.1; simp only [exprFitsW] at this; exact this.1
        have h1 := exprFitsW_val w enc e ρ henv hfx
        rw [hev] at h1; exact h1
      have hX' : ∀ c, X c → exprFitsW w enc l (.cons a ρ) := fun _ hX => by
        have := hX.1; simp only [exprFitsW, hev] at this; exact this.2
      obtain ⟨g, hg⟩ := win_bind (w := w) (M := M) (enc := enc) (p := p) ρ a l offs dst
        room 2 (o + (ls + 7) + 1) 9 ll 9 9 tL hb X (by omega) (by omega) _ hP hv' hX' hL hfinL
      have hgT := (win_bind_blockExitsTouched ρ a l offs dst room 2 (o + (ls + 7) + 1) 9 ll 9 9
        tL hb X (by omega) (by omega) _ hP hTP hv' hX' hL hTL hfinL).toBlockTouched
      exact ⟨g, hg.mono (fun c ⟨hpc0, hF, hfit, hr, _, _⟩ => ⟨hpc0, by rw [← ht]; exact hF,
        hfit, hr⟩) (fun _ _ _ ⟨hpc', h1, _⟩ => ⟨hpc', h1, trivial⟩) (by rw [ht]),
        hgT.mono (fun c _ ⟨hF, hfit, hr, _, _⟩ => ⟨by rw [← ht]; exact hF, hfit, hr⟩)
          (fun _ _ _ => by rw [ht])⟩
    · refine ⟨id, vacuous (fun c ⟨_, _, hr, h2c, h0⟩ => ?_),
        BlockTouched.vacuous (fun c _ ⟨_, _, hr, h2c, h0⟩ => ?_)⟩
      · have := (repr_sum_inr hr).2.2.2.1; omega
      · have := (repr_sum_inr hr).2.2.2.1; omega
  · intro ρ hb ι spec _ _
    rcases hev : e.eval ρ with a | b
    · refine ⟨id, vacuous (fun c ⟨_, _, hr, h2c, h0⟩ => ?_),
        BlockTouched.vacuous (fun c _ ⟨_, _, hr, h2c, h0⟩ => ?_)⟩
      · have := (repr_sum_inl hr).2.2.2.1; omega
      · have := (repr_sum_inl hr).2.2.2.1; omega
    · have ht : caseSumArm e tL tR ρ = 9 + tR (.cons b ρ) + 6 := by
        simp only [caseSumArm, hev]; omega
      let X : RAMCfg numRegs → Prop := fun c => exprFitsW w enc (Expr.caseSum e l r) ρ ∧
        Repr w enc hb (c.data.regs regHp) c.data.mem (.sum t u) (.inr b)
          (c.data.mem (c.data.regs regFp + (dst + 1)))
      have hP : BlockSpec (spec := spec) w M p (o + (ls + 7) + (9 + ll + 6) + 2) 9
          (fun c => FramePre w enc ρ offs hb dst room (9 + tR (.cons b ρ) + 6) c ∧ X c)
          (fun c c' => c' = execs (payloadCopy dst 1 2) c ∧ (c'.queries = c.queries ∧
            Mid dst room 9 c c' ∧ Repr w enc hb (c'.data.regs regHp) c'.data.mem u b
              (c'.data.mem (c'.data.regs regFp + (dst + 2)))))
          9 (fun c => pure (some (execs (payloadCopy dst 1 2) c))) := by
        have h0 := straight_det (spec := spec) (w := w) (M := M) _ hpcR
        rw [payloadCopy_length] at h0
        refine h0.mono (fun c ⟨hpc0, hF, hX⟩ => ⟨hpc0, ?_⟩) ?_ le_rfl
        · have hpf := pre_fits hF
          obtain ⟨_, _, _, -, hrx⟩ := repr_sum_inr hX.2
          exact (payloadCopy_spec dst room 1 2 hb b c (by omega) (by omega) hpf.1 hpf.2.2.2.1
            hpf.2.2.2.2 (by have := fits_one hF; unfold Fits at this ⊢; omega)
            (by have := hpf.2.1 0 (Nat.zero_le _); unfold Fits at this ⊢; omega) hrx).1
        · rintro c c' ⟨-, hF, hX⟩ ⟨hpc', rfl, -⟩
          have hpf := pre_fits hF
          obtain ⟨_, _, _, -, hrx⟩ := repr_sum_inr hX.2
          obtain ⟨-, hm, hr⟩ := payloadCopy_spec dst room 1 2 hb b c (by omega) (by omega) hpf.1
            hpf.2.2.2.1 hpf.2.2.2.2 (by have := fits_one hF; unfold Fits at this ⊢; omega)
            (by have := hpf.2.1 0 (Nat.zero_le _); unfold Fits at this ⊢; omega) hrx
          exact ⟨hpc', rfl, execs_queries _ _, hm.mono (Nat.zero_le _), hr⟩
      have hTP : BlockExitsTouched (spec := spec) w M p (o + (ls + 7) + (9 + ll + 6) + 2) 9
          (fun c => FramePre w enc ρ offs hb dst room (9 + tR (.cons b ρ) + 6) c ∧ X c)
          (fun c => c.data.regs regHp + (9 + tR (.cons b ρ) + 6)) :=
        simple_blockExitsTouched (payloadCopy dst 1 2) hpcR (payloadCopy_isSimpleAll dst 1 2)
          fun c _ ⟨hF, hX⟩ => by
            have hxh := (repr_sum_inr hX.2).2.2.1
            exact payloadCopy_instrsTouchedBelow dst 1 2
              (by have := framePre_win_lt_hp hF (j := 1) (by omega); omega)
              (by omega)
              (by have := framePre_win_lt_hp hF (j := 2) (by omega); omega)
      have hv' : ∀ c, X c → EnvFitsW w enc ρ → ValFitsW w enc u b := fun _ hX henv => by
        have hfx : exprFitsW w enc e ρ := by have := hX.1; simp only [exprFitsW] at this; exact this.1
        have h1 := exprFitsW_val w enc e ρ henv hfx
        rw [hev] at h1; exact h1
      have hX' : ∀ c, X c → exprFitsW w enc r (.cons b ρ) := fun _ hX => by
        have := hX.1; simp only [exprFitsW, hev] at this; exact this.2
      obtain ⟨g, hg⟩ := win_bind (w := w) (M := M) (enc := enc) (p := p) ρ b r offs dst
        room 2 (o + (ls + 7) + (9 + ll + 6) + 2) 9 lr 9 9 tR hb X (by omega) (by omega) _ hP hv'
        hX' hR hfinR
      have hgT := (win_bind_blockExitsTouched ρ b r offs dst room 2
        (o + (ls + 7) + (9 + ll + 6) + 2) 9 lr 9 9 tR hb X (by omega) (by omega) _ hP hTP hv' hX'
        hR hTR hfinR).toBlockTouched
      exact ⟨g, hg.mono (fun c ⟨hpc0, hF, hfit, hr, _, _⟩ => ⟨hpc0, by rw [← ht]; exact hF,
        hfit, hr⟩) (fun _ _ _ ⟨hpc', h1, _⟩ => ⟨hpc', h1, trivial⟩) (by rw [ht]),
        hgT.mono (fun c _ ⟨hF, hfit, hr, _, _⟩ => ⟨by rw [← ht]; exact hF, hfit, hr⟩)
          (fun _ _ _ => by rw [ht])⟩

theorem ExprOKT_caseSum {t u v : Ty S} (e : Expr O Γ (.sum t u))
    (l : Expr O (t :: Γ) v) (r : Expr O (u :: Γ) v) (offs : Slots) (dst room o ls ll lr : Nat)
    (tE : Env Γ → Nat) (tL : Env (t :: Γ) → Nat) (tR : Env (u :: Γ) → Nat) (hroom : 4 ≤ room)
    (hS : ExprOKT w M enc p o ls e offs (dst + 1) (room - 1) tE)
    (hhead : BlockAt p (o + ls) (sumHead dst))
    (hbr : p[o + (ls + 7)]? = some (.branch (.lt r3 r2) (o + (ls + 7) + (9 + ll + 6) + 2)))
    (hpcL : BlockAt p (o + (ls + 7) + 1) (payloadCopy dst 1 2))
    (hL : ExprOKT w M enc p (o + (ls + 7) + 1 + 9) ll l ((dst + 2) :: offs) (dst + 3)
      (room - 3) tL)
    (hfinL : BlockAt p (o + (ls + 7) + 1 + 9 + ll) (copyFin (dst + 3) dst))
    (hj : p[o + (ls + 7) + 1 + (9 + ll + 6)]? =
      some (.jump (o + (ls + 7) + ((9 + ll + 6) + 2 + (9 + lr + 6)))))
    (hpcR : BlockAt p (o + (ls + 7) + (9 + ll + 6) + 2) (payloadCopy dst 1 2))
    (hR : ExprOKT w M enc p (o + (ls + 7) + (9 + ll + 6) + 2 + 9) lr r ((dst + 2) :: offs)
      (dst + 3) (room - 3) tR)
    (hfinR : BlockAt p (o + (ls + 7) + (9 + ll + 6) + 2 + 9 + lr) (copyFin (dst + 3) dst)) :
    ExprOKT w M enc p o (ls + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6))) (Expr.caseSum e l r) offs
      dst room (fun ρ => tE ρ + (7 + (caseSumArm e tL tR ρ + 2))) :=
  ⟨ExprOK_caseSum e l r offs dst room o ls ll lr tE tL tR hroom hS.1 hhead hbr hpcL hL.1 hfinL hj
      hpcR hR.1 hfinR,
    ExprTouched_caseSum e l r offs dst room o ls ll lr tE tL tR hroom hS.1 hS.2 hhead hbr hpcL
      hL.1 hL.2 hfinL hj hpcR hR.1 hR.2 hfinR⟩

theorem genT_caseSum {t u v : Ty S} (e : Expr O Γ (.sum t u)) (l : Expr O (t :: Γ) v)
    (r : Expr O (u :: Γ) v) {ge gl gr : Gen} {le ll lr re rl rr : Nat} {Xe : Env Γ → Nat}
    {Xl : Env (t :: Γ) → Nat} {Xr : Env (u :: Γ) → Nat}
    (hE : GenOKT w M enc B ge le re Xe e) (hL : GenOKT w M enc B gl ll rl Xl l)
    (hR : GenOKT w M enc B gr lr rr Xr r) (hB24 : 24 ≤ B) :
    GenOKT w M enc B (codeCaseSum ge gl gr le ll lr)
      (le + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6)))
      (max 4 (max (re + 1) (max (rl + 3) (rr + 3))))
      (fun ρ => Xe ρ + Sum.elim (fun a => Xl (.cons a ρ)) (fun b => Xr (.cons b ρ)) (e.eval ρ))
      (Expr.caseSum e l r) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE
  obtain ⟨hlL, tL, hbL, okL⟩ := hL
  obtain ⟨hlR, tR, hbR, okR⟩ := hR
  refine ⟨fun offs dst o => by
      simp [codeCaseSum, hlE, hlL, hlR, sumHead_length, payloadCopy_length, copyFin_length]
      try omega,
    fun ρ => tE ρ + (7 + (caseSumArm e tL tR ρ + 2)), fun ρ => ?_, ?_⟩
  · have h1 := Nat.mul_le_mul_left B (le_max_left l.cost r.cost)
    have h2 := Nat.mul_le_mul_left B (le_max_right l.cost r.cost)
    have harm : caseSumArm e tL tR ρ ≤ B * max l.cost r.cost +
        Sum.elim (fun a => Xl (.cons a ρ)) (fun b => Xr (.cons b ρ)) (e.eval ρ) + 15 := by
      unfold caseSumArm
      cases e.eval ρ with
      | inl a => have := hbL (.cons a ρ); simp only [Sum.elim_inl]; omega
      | inr b => have := hbR (.cons b ρ); simp only [Sum.elim_inr]; omega
    have := hbE ρ
    beta_reduce; simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega
  intro p offs dst room o hr hblk
  simp only [codeCaseSum] at hblk
  have hE' := hblk.left.left.left.left.left.left.left.left.left
  have hH := blockAt_cast (o + le) hblk.left.left.left.left.left.left.left.left.right (by rw [hlE])
  have hbr := BlockAt.singleton (blockAt_cast (o + (le + 7))
    hblk.left.left.left.left.left.left.left.right
    (by simp only [List.length_append, hlE, sumHead_length]))
  have hpcL := blockAt_cast (o + (le + 7) + 1) hblk.left.left.left.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, sumHead_length]
        omega)
  have hL' := blockAt_cast (o + (le + 7) + 1 + 9) hblk.left.left.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, sumHead_length,
      payloadCopy_length]; omega)
  have hfinL := blockAt_cast (o + (le + 7) + 1 + 9 + ll) hblk.left.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL,
      sumHead_length, payloadCopy_length]; omega)
  have hj := BlockAt.singleton (blockAt_cast (o + (le + 7) + 1 + (9 + ll + 6))
    hblk.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL,
      sumHead_length, payloadCopy_length, copyFin_length]; omega))
  have hpcR := blockAt_cast (o + (le + 7) + (9 + ll + 6) + 2) hblk.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL,
      sumHead_length, payloadCopy_length, copyFin_length]; omega)
  have hR' := blockAt_cast (o + (le + 7) + (9 + ll + 6) + 2 + 9) hblk.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL,
      sumHead_length, payloadCopy_length, copyFin_length]; omega)
  have hfinR := blockAt_cast (o + (le + 7) + (9 + ll + 6) + 2 + 9 + lr) hblk.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL, hlR,
      sumHead_length, payloadCopy_length, copyFin_length]; omega)
  exact ExprOKT_caseSum e l r offs dst room o le ll lr tE tL tR (by omega)
    (okE p offs (dst + 1) (room - 1) o (by omega) hE') hH hbr hpcL
    (okL p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) hL') hfinL hj hpcR
    (okR p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) hR') hfinR

end BranchExprTemplates

/-! ## 4. `Comp` transfer & query contract helpers (`congr`, `PrimOKCT`, `QueryCodeOKOnT`) -/

section CompTemplates

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
  {p : RAMProgram numRegs}

/-- Transfer `CompTouched` along a `compFitsW` implication. -/
theorem CompTouched.congr {Γ : List (Ty S)} {t : Ty S} {o len : Nat}
    {cm cm' : Comp O I Γ t} {offs : Slots} {dst room : Nat} {time : Env Γ → Nat}
    (h : CompTouched w M enc A p o len cm offs dst room time)
    (hfit : ∀ ρ, EnvFitsW w enc ρ → compFitsW w enc A cm' ρ → compFitsW w enc A cm ρ) :
    CompTouched w M enc A p o len cm' offs dst room time := by
  intro ρ hb
  refine (h ρ hb).mono (fun c _ hc => ⟨hc.1, ?_⟩) (fun _ _ _ => le_rfl)
  obtain ⟨-, -, -, -, -, -, he⟩ := hc.1
  exact hfit ρ he hc.2

/-- Transfer `CompOKGT` along equal `wireEval` and a `compFitsW` implication. -/
theorem CompOKGT.congr {Γ : List (Ty S)} {t : Ty S} {o len : Nat}
    {cm cm' : Comp O I Γ t} {offs : Slots} {dst room : Nat} {time : Env Γ → Nat}
    (h : CompOKGT w M enc A p o len cm offs dst room time)
    (hW : ∀ ρ, wireEval cm ρ = wireEval cm' ρ)
    (hfit : ∀ ρ, EnvFitsW w enc ρ → compFitsW w enc A cm' ρ → compFitsW w enc A cm ρ) :
    CompOKGT w M enc A p o len cm' offs dst room time :=
  ⟨CompOKG.congr h.1 hW hfit, CompTouched.congr h.2 hfit⟩

end CompTemplates

section CompGenerators

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
  {B : Nat}

/-- Touched counterpart of `CompGen.PrimOKC`. -/
@[expose] def PrimOKCT (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (g : Gen) (len req : Nat) {d u : Ty S}
    (cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u) (Y : d.denote → Nat) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧
  ∀ Δ : List (Ty S), ∃ time : Env (d :: Δ) → Nat, (∀ x ρ, time (.cons x ρ) ≤ Y x) ∧
    ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o : Nat), req ≤ room →
      BlockAt p o (g offs dst o) → CompOKGT w M enc A p o len (cmP Δ) offs dst room time

theorem PrimOKCT.mono_time {g : Gen} {len req : Nat} {d u : Ty S}
    {cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u} {Y Y' : d.denote → Nat}
    (h : PrimOKCT w M enc A g len req cmP Y) (hY : ∀ x, Y x ≤ Y' x) :
    PrimOKCT w M enc A g len req cmP Y' := by
  obtain ⟨hl, hΔ⟩ := h
  refine ⟨hl, fun Δ => ?_⟩
  obtain ⟨time, hb, ok⟩ := hΔ Δ
  exact ⟨time, fun x ρ => (hb x ρ).trans (hY x), ok⟩

/-- Touched counterpart of `CompCompileOn.QueryCodeOKOn`. -/
@[expose] def QueryCodeOKOnT (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (B : Nat) (U : I.Tag → Prop) (qc : QueryCode I) : Prop :=
  ∀ g, U g → PrimOKCT (O := O) w M enc A (qc.gQ g) (qc.lQ g) (qc.rQ g)
    (fun _ => Comp.query g (.var .zero)) (fun x => B * I.qCost g + qc.XQ g x)

end CompGenerators

end Computational.Proofs.WordRAM.Compile.Touched.Templates.BranchAndComp
