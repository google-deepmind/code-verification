/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.Templates.ScalarListsTables  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.Branch  -- proof-setup: allow-public-import

/-! # Touched-address sidecar for `Branch` contracts (`BranchAndComp`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.Templates.BranchAndComp

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr)
open _root_.ReductionDsl (Sig Ty Env Ops Expr)
open RamLib.Spec (BlockSpec BlockAt)
open RamLib.Instr (goto condHolds)
open Interface (numRegs regHp regFp Slots exprFitsW)
open Spec (FramePre ExprOK)
open Prims (execs SafeAll)
open Compose (Mid FramePre.mono_head disc_repr seq_det straight_det)
open Templates.Common (cPre)
open Templates.Scalar (r2 r3 r4 copyFin copyFin_length)
open Templates.Branch (framePre_congr det_ite iteHead iteHead_length sumHead sumHead_length
  payloadCopy payloadCopy_length caseOptArm caseSumArm ExprOKB_ite ExprOKB_letE ExprOKB_caseOpt ExprOKB_caseSum)
open ExprCompile (Gen codeIte codeLet codeCaseOpt codeCaseSum blockAt_cast)
open Touched.Basic (TouchedBelow isSimpleAll InstrsTouchedBelow instrsTouchedBelow_append
  constR_instrsTouchedBelow loadSlot_instrsTouchedBelow execs_touchedBelow BlockTouched
  blockTouched_of_det touchedBelow_of_det ExprTouched ExprOKT GenOKT)

local notation "Cfg" => RAMCfg numRegs
local notation "Prog" => RAMProgram numRegs
local notation "Instr" => RAMInstr numRegs
local macro "Enc" s:term:max : term => `((b : ($s : Sig).Base) → ($s : Sig).den b → List Bool)
local macro:max "rfp" c:term:max : term => `(($c).data.regs regFp)
local macro:max "rhp" c:term:max : term => `(($c).data.regs regHp)
local macro:max "rg" c:term:max r:term:max : term => `(($c).data.regs $r)
local macro:max "mm" c:term:max : term => `(($c).data.mem)

local macro "blen" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [List.length_append, List.length_cons, List.length_nil, iteHead_length,
    sumHead_length, payloadCopy_length, copyFin_length, $ls,*]; try omega))
local syntax "pop_blks " ident " => " ident,+ : tactic
local macro_rules
  | `(tactic| pop_blks $h => $b) => `(tactic| (have $b := BlockAt.right $h; replace $h := BlockAt.left $h))
  | `(tactic| pop_blks $h => $b, $bs,*) => `(tactic| (have $b := BlockAt.right $h; replace $h := BlockAt.left $h; pop_blks $h => $bs,*))
local macro "bc" b:ident "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : term => `(blockAt_cast _ $b (by blen [$ls,*]))
local macro "bs" b:ident "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : term => `(BlockAt.singleton (blockAt_cast _ $b (by blen [$ls,*])))

@[simp] theorem iteHead_isSimpleAll (dst : Nat) : isSimpleAll (iteHead dst) = true := rfl

theorem iteHead_instrsTouchedBelow {B : Nat} (dst : Nat) {c : Cfg} (hd1 : rfp c + (dst + 1) < B) :
    InstrsTouchedBelow B (iteHead dst) c :=
  (instrsTouchedBelow_append ..).2
    ⟨loadSlot_instrsTouchedBelow r2 r4 (dst + 1) (by decide) hd1, constR_instrsTouchedBelow B r3 0 _⟩

abbrev ArmPair {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (w : Nat) (M : RAMMacros) (p : Prog) (o len t : Nat) (Pre : Cfg → Prop) : Prop :=
  ∃ g : Cfg → Cfg, BlockSpec (spec := spec) w M p o len Pre (fun c c' => c' = g c ∧ True) t (fun c => pure (some (g c))) ∧
    BlockTouched (spec := spec) w M p o len Pre (fun c => rhp c + t)

section Templates

variable {S : Sig} {O : Ops S} {w B : Nat} {M : RAMMacros} {enc : Enc S} {p : Prog} {Γ : List (Ty S)}

local notation "FP" => FramePre w enc
local notation "RP" => Interface.Repr w enc
local notation "eFW" => exprFitsW w enc
local notation "EOKT" => ExprOKT w M enc p
local notation "ET" => ExprTouched w M enc p
local notation "GT" => GenOKT w M enc B
local notation "BA" => BlockAt p
local macro "BrLt" a:term:max b:term:max : term => `(p[$a]? = some (.branch (.lt r3 r2) $b))
local macro "Jmp" a:term:max b:term:max : term => `(p[$a]? = some (.jump $b))
local macro "AllSpec" s:ident "," body:term : term =>
  `(∀ {ι : Type} {$s : OracleSpec ι} [BitCodec ($s).Domain] [BitCodec (Σ q : ($s).Domain, ($s).Range q)], $body)
local macro "SR" hb:term:max c:term:max t:term:max v:term:max k:term:max : term =>
  `(RP $hb (rhp $c) (mm $c) $t $v (mm $c (rfp $c + $k)))
local macro "arm_cost" c1:term:max c2:term:max : tactic =>
  `(tactic| (have := Nat.mul_le_mul_left B (le_max_left ($c1).cost ($c2).cost)
             have := Nat.mul_le_mul_left B (le_max_right ($c1).cost ($c2).cost)
             beta_reduce; simp only [Expr.cost, Nat.mul_add, Nat.mul_one]))

theorem caseGen_exprTouched {ts t : Ty S} (x : Expr O Γ t) (e : Expr O Γ ts)
    (head : List Instr) (dec : (Nat → Nat) → Nat → Nat) (offs : Slots) (dst room o ls hl le lt : Nat) (tS tArm : Env Γ → Nat)
    (hroom : 2 ≤ room) (hfits : ∀ ρ, eFW x ρ → eFW e ρ)
    (hS : ExprOK w M enc p o ls e offs (dst + 1) (room - 1) tS) (hTS : ET o ls e offs (dst + 1) (room - 1) tS)
    (hhead : BA (o + ls) head) (hhl : head.length = hl) (_hsimp : isSimpleAll head = true)
    (hmem : ∀ c : Cfg, mm (execs head c) = mm c) (hfp : ∀ c : Cfg, rfp (execs head c) = rfp c)
    (hhp : ∀ c : Cfg, rhp (execs head c) = rhp c) (h3 : ∀ c : Cfg, rg (execs head c) r3 = 0)
    (h2 : ∀ c : Cfg, rg (execs head c) r2 = dec (mm c) (rfp c))
    (hsafe : ∀ ρ hb c, FP ρ offs hb dst room hl c → SR hb c ts (e.eval ρ) (dst + 1) → SafeAll w head c)
    (htchH : ∀ ρ hb c, FP ρ offs hb dst room hl c → SR hb c ts (e.eval ρ) (dst + 1) → InstrsTouchedBelow (rhp c + hl) head c)
    (hbr : BrLt (o + (ls + hl)) (o + (ls + hl) + le + 2))
    (hE : ∀ ρ hb, AllSpec spec, ArmPair (spec := spec) w M p (o + (ls + hl) + 1) le (tArm ρ)
        (fun c => FP ρ offs hb dst room (tArm ρ) c ∧ eFW x ρ ∧ SR hb c ts (e.eval ρ) (dst + 1) ∧ rg c r2 = dec (mm c) (rfp c) ∧ rg c r2 = 0))
    (hj : Jmp (o + (ls + hl) + 1 + le) (o + (ls + hl) + (le + 2 + lt)))
    (hT : ∀ ρ hb, AllSpec spec, ArmPair (spec := spec) w M p (o + (ls + hl) + le + 2) lt (tArm ρ)
        (fun c => FP ρ offs hb dst room (tArm ρ) c ∧ eFW x ρ ∧ SR hb c ts (e.eval ρ) (dst + 1) ∧ rg c r2 = dec (mm c) (rfp c) ∧ 0 < rg c r2)) :
    ET o (ls + hl + (le + 2 + lt)) x offs dst room (fun ρ => tS ρ + (hl + (tArm ρ + 2))) := fun ρ hb _ spec _ _ => by
  obtain ⟨gS, hSs⟩ := hS ρ hb (spec := spec); obtain ⟨gE, hEs, hET⟩ := hE ρ hb (spec := spec); obtain ⟨gT, hTs, hTT⟩ := hT ρ hb (spec := spec)
  let Ttot := tS ρ + (hl + (tArm ρ + 2))
  let hPreS (c : Cfg) (h : FP ρ offs hb dst room Ttot c ∧ eFW x ρ) :=
    (⟨cPre h.1 (Mid.refl dst room c) (by omega) (by omega), hfits ρ h.2⟩ : FP ρ offs hb (dst + 1) (room - 1) (tS ρ) c ∧ eFW e ρ)
  let keyS (c : Cfg) (hF : FP ρ offs hb dst room Ttot c) (hd : Interface.FrameDiscipline w enc ts hb (dst + 1) (room - 1) (tS ρ) c (e.eval ρ) (gS c)) :=
    (⟨cPre hF ((Mid.ofDisc hd).widen (dst := dst) (room := room) (by omega) (by omega)) (j := 0) (Nat.zero_le _) le_rfl, disc_repr hd⟩ :
      FP ρ offs hb dst room (hl + (tArm ρ + 2)) (gS c) ∧ SR hb (gS c) ts (e.eval ρ) (dst + 1))
  have hH := hhl ▸ straight_det (spec := spec) (w := w) (M := M) head hhead
  have hSH := seq_det (hSs.mono (Pre' := fun c => c.pc = o ∧ FP ρ offs hb dst room Ttot c ∧ eFW x ρ)
    (fun c h => ⟨h.1, hPreS c h.2⟩) (fun _ _ _ h => h) le_rfl) hH
    fun c _ hP hq => let ⟨k1, k2⟩ := keyS c hP.1 hq.2; hsafe ρ hb _ (FramePre.mono_head k1 (by omega)) k2
  have hBr := det_ite (spec := spec) (w := w) (M := M) (p := p) (o := o + (ls + hl)) (.lt r3 r2)
    (Pre := fun c => FP ρ offs hb dst room (tArm ρ + 2) c ∧ eFW x ρ ∧ SR hb c ts (e.eval ρ) (dst + 1) ∧ rg c r3 = 0 ∧ rg c r2 = dec (mm c) (rfp c))
    hbr hj hTs hEs
    (fun _ ⟨hF, hf, hr, h3c, h2c⟩ hc => ⟨FramePre.mono_head hF (by omega), hf, hr, h2c, by simpa [condHolds, h3c] using hc⟩)
    (fun _ ⟨hF, hf, hr, h3c, h2c⟩ hc => ⟨FramePre.mono_head hF (by omega), hf, hr, h2c, Nat.eq_zero_of_not_pos (by simpa [condHolds, h3c] using hc)⟩)
  refine blockTouched_of_det (seq_det hSH hBr fun c _ hP ⟨⟨_, hd⟩, _⟩ => let ⟨k1, k2⟩ := keyS c hP.1 hd
    ⟨FramePre.mono_head (framePre_congr (hfp _) (hhp _) (hmem _) k1) (by omega), hP.2, by rw [hhp, hmem, hfp]; exact k2, h3 _, by rw [h2, hmem, hfp]⟩) fun c hpc hc => ?_
  have hdS := (hSs.post c ⟨hpc, hPreS c hc⟩ (gS c) (by simp)).1.2.2.2; obtain ⟨k1, k2⟩ := keyS c hc.1 hdS
  have hBnd : rhp (execs head (gS c)) + tArm ρ ≤ rhp c + Ttot := by rw [hhp]; have := hdS.2.2.1; omega
  let hArmPre {Q : Prop} (hq : Q) :=
    (⟨FramePre.mono_head (framePre_congr (hfp _) (hhp _) (hmem _) k1) (by omega), hc.2, by rw [hhp, hmem, hfp]; exact k2, by rw [h2, hmem, hfp], hq⟩ :
      FP ρ offs hb dst room (tArm ρ) (execs head (gS c)) ∧ eFW x ρ ∧ SR hb (execs head (gS c)) ts (e.eval ρ) (dst + 1) ∧
        rg (execs head (gS c)) r2 = dec (mm (execs head (gS c))) (rfp (execs head (gS c))) ∧ Q)
  refine ((touchedBelow_of_det hSs (hTS ρ hb (spec := spec)) hpc (hPreS c hc)).mono (by beta_reduce; omega)).trans
    (((execs_touchedBelow (htchH ρ hb (gS c) (FramePre.mono_head k1 (by omega)) k2)).mono (by have := hdS.2.2.1; beta_reduce; omega)).trans ?_)
  by_cases hcond : condHolds (execs head (gS c)) (.lt r3 r2) = true <;> simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  · exact (TouchedBelow.goto_left.1 (touchedBelow_of_det hTs hTT rfl (hArmPre (by simpa [condHolds, h3] using hcond)))).mono (by dsimp only [goto]; exact hBnd)
  · exact (TouchedBelow.goto_right.2 (TouchedBelow.goto_left.1 (touchedBelow_of_det hEs hET rfl
      (hArmPre (Nat.eq_zero_of_not_pos (by simpa [condHolds, h3] using hcond)))))).mono (by dsimp only [goto]; exact hBnd)

theorem genT_ite {t : Ty S} (c : Expr O Γ .bool) (a b : Expr O Γ t)
    {gc ga gb lc la lb rc ra rb Xc Xa Xb} (hC : GT gc lc rc Xc c) (hA : GT ga la ra Xa a) (hB : GT gb lb rb Xb b) (hB6 : 6 ≤ B) :
    GT (codeIte gc ga gb lc la lb) (lc + 4 + (lb + 2 + la)) (max 2 (max (rc + 1) (max ra rb)))
      (fun ρ => Xc ρ + max (Xa ρ) (Xb ρ)) (Expr.ite c a b) := by
  obtain ⟨hlC, tC, hbC, okC⟩ := hC; obtain ⟨hlA, tA, hbA, okA⟩ := hA; obtain ⟨hlB, tB, hbB, okB⟩ := hB
  refine ⟨fun _ _ _ => by blen [codeIte, hlC, hlA, hlB], fun ρ => tC ρ + max (tA ρ) (tB ρ) + 6, fun ρ => by
    have := le_max_left (Xa ρ) (Xb ρ); have := le_max_right (Xa ρ) (Xb ρ); have := hbC ρ; have := hbA ρ; have := hbB ρ
    arm_cost a b; omega, fun p offs dst room o hr hblk => ?_⟩
  simp only [codeIte] at hblk; pop_blks hblk => b5, b4, b3, b2, b1
  exact .ofB (ExprOKB_ite (by omega) (okC _ _ _ _ _ (by omega) hblk).toB (bc b1 [hlC]) (bs b2 [hlC])
    (okB _ _ _ _ _ (by omega) (bc b3 [hlC])).toB (bs b4 [hlC, hlB]) (okA _ _ _ _ _ (by omega) (bc b5 [hlC, hlB])).toB)

theorem ExprOKT_letE {t u : Ty S} (x : Expr O Γ t) (e : Expr O (t :: Γ) u) offs dst room o lx le tX tB
    (hroom : 3 ≤ room) (hX : EOKT o lx x offs (dst + 1) (room - 1) tX)
    (hB : EOKT (o + lx) le e ((dst + 1) :: offs) (dst + 2) (room - 2) tB) (hfin : BA (o + lx + le) (copyFin (dst + 2) dst)) :
    EOKT o (lx + le + 6) (Expr.letE x e) offs dst room (fun ρ => tX ρ + tB (.cons (x.eval ρ) ρ) + 6) :=
  .ofB (ExprOKB_letE hroom hX.toB hB.toB hfin)

theorem genT_letE {t u : Ty S} (x : Expr O Γ t) (b : Expr O (t :: Γ) u) {gx gb lx lb rx rb Xx Xb}
    (hX : GT gx lx rx Xx x) (hB : GT gb lb rb Xb b) (hB6 : 6 ≤ B) :
    GT (codeLet gx gb lx lb) (lx + lb + 6) (max 3 (max (rx + 1) (rb + 2))) (fun ρ => Xx ρ + Xb (.cons (x.eval ρ) ρ)) (Expr.letE x b) := by
  obtain ⟨hlX, tX, hbX, okX⟩ := hX; obtain ⟨hlB, tB, hbB, okB⟩ := hB
  refine ⟨fun _ _ _ => by blen [codeLet, hlX, hlB], fun ρ => tX ρ + tB (.cons (x.eval ρ) ρ) + 6,
    fun ρ => by have := hbX ρ; have := hbB (.cons (x.eval ρ) ρ); beta_reduce; simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega,
    fun p offs dst room o hr hblk => ?_⟩
  simp only [codeLet] at hblk; pop_blks hblk => b2, b1
  exact ExprOKT_letE x b offs dst room o lx lb tX tB (by omega)
    (okX _ _ _ _ _ (by omega) hblk) (okB _ _ _ _ _ (by omega) (bc b1 [hlX])) (bc b2 [hlX, hlB])

theorem ExprOKT_caseOpt {t u : Ty S} (e : Expr O Γ (.opt t)) (n : Expr O Γ u) (s : Expr O (t :: Γ) u)
    offs dst room o ls ln lsb tE tN tSo (hroom : 4 ≤ room) (hS : EOKT o ls e offs (dst + 1) (room - 1) tE)
    (hhead : BA (o + ls) (iteHead dst)) (hbr : BrLt (o + (ls + 4)) (o + (ls + 4) + ln + 2))
    (hN : EOKT (o + (ls + 4) + 1) ln n offs dst room tN)
    (hj : Jmp (o + (ls + 4) + 1 + ln) (o + (ls + 4) + (ln + 2 + (9 + lsb + 6))))
    (hpc : BA (o + (ls + 4) + ln + 2) (payloadCopy dst 0 2))
    (hB : EOKT (o + (ls + 4) + ln + 2 + 9) lsb s ((dst + 2) :: offs) (dst + 3) (room - 3) tSo)
    (hfin : BA (o + (ls + 4) + ln + 2 + 9 + lsb) (copyFin (dst + 3) dst)) :
    EOKT o (ls + 4 + (ln + 2 + (9 + lsb + 6))) (Expr.caseOpt e n s) offs dst room (fun ρ => tE ρ + (4 + (caseOptArm e tN tSo ρ + 2))) :=
  .ofB (ExprOKB_caseOpt hroom hS.toB hhead hbr hN.toB hj hpc hB.toB hfin)

theorem genT_caseOpt {t u : Ty S} (e : Expr O Γ (.opt t)) (n : Expr O Γ u) (s : Expr O (t :: Γ) u)
    {ge gn gs le ln ls re rn rs Xe Xn Xs} (hE : GT ge le re Xe e) (hN : GT gn ln rn Xn n) (hS : GT gs ls rs Xs s) (hB21 : 21 ≤ B) :
    GT (codeCaseOpt ge gn gs le ln ls) (le + 4 + (ln + 2 + (9 + ls + 6))) (max 4 (max (re + 1) (max rn (rs + 3))))
      (fun ρ => Xe ρ + Option.elim (e.eval ρ) (Xn ρ) (fun v => Xs (.cons v ρ))) (Expr.caseOpt e n s) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE; obtain ⟨hlN, tN, hbN, okN⟩ := hN; obtain ⟨hlS, tS, hbS, okS⟩ := hS
  refine ⟨fun _ _ _ => by blen [codeCaseOpt, hlE, hlN, hlS], fun ρ => tE ρ + (4 + (caseOptArm e tN tS ρ + 2)), fun ρ => by
    have := hbE ρ; arm_cost n s; unfold caseOptArm
    cases e.eval ρ with | none => have := hbN ρ; simp only [Option.elim]; omega | some v => have := hbS (.cons v ρ); simp only [Option.elim]; omega,
    fun p offs dst room o hr hblk => ?_⟩
  simp only [codeCaseOpt] at hblk; pop_blks hblk => b7, b6, b5, b4, b3, b2, b1
  exact ExprOKT_caseOpt e n s offs dst room o le ln ls tE tN tS (by omega)
    (okE _ _ _ _ _ (by omega) hblk) (bc b1 [hlE]) (bs b2 [hlE]) (okN _ _ _ _ _ (by omega) (bc b3 [hlE]))
    (bs b4 [hlE, hlN]) (bc b5 [hlE, hlN]) (okS _ _ _ _ _ (by omega) (bc b6 [hlE, hlN])) (bc b7 [hlE, hlN, hlS])

theorem ExprOKT_caseSum {t u v : Ty S} (e : Expr O Γ (.sum t u)) (l : Expr O (t :: Γ) v) (r : Expr O (u :: Γ) v)
    offs dst room o ls ll lr tE tL tR (hroom : 4 ≤ room) (hS : EOKT o ls e offs (dst + 1) (room - 1) tE)
    (hhead : BA (o + ls) (sumHead dst)) (hbr : BrLt (o + (ls + 7)) (o + (ls + 7) + (9 + ll + 6) + 2))
    (hpcL : BA (o + (ls + 7) + 1) (payloadCopy dst 1 2))
    (hL : EOKT (o + (ls + 7) + 1 + 9) ll l ((dst + 2) :: offs) (dst + 3) (room - 3) tL)
    (hfinL : BA (o + (ls + 7) + 1 + 9 + ll) (copyFin (dst + 3) dst))
    (hj : Jmp (o + (ls + 7) + 1 + (9 + ll + 6)) (o + (ls + 7) + ((9 + ll + 6) + 2 + (9 + lr + 6))))
    (hpcR : BA (o + (ls + 7) + (9 + ll + 6) + 2) (payloadCopy dst 1 2))
    (hR : EOKT (o + (ls + 7) + (9 + ll + 6) + 2 + 9) lr r ((dst + 2) :: offs) (dst + 3) (room - 3) tR)
    (hfinR : BA (o + (ls + 7) + (9 + ll + 6) + 2 + 9 + lr) (copyFin (dst + 3) dst)) :
    EOKT o (ls + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6))) (Expr.caseSum e l r) offs dst room (fun ρ => tE ρ + (7 + (caseSumArm e tL tR ρ + 2))) :=
  .ofB (ExprOKB_caseSum hroom hS.toB hhead hbr hpcL hL.toB hfinL hj hpcR hR.toB hfinR)

theorem genT_caseSum {t u v : Ty S} (e : Expr O Γ (.sum t u)) (l : Expr O (t :: Γ) v) (r : Expr O (u :: Γ) v)
    {ge gl gr le ll lr re rl rr Xe Xl Xr} (hE : GT ge le re Xe e) (hL : GT gl ll rl Xl l) (hR : GT gr lr rr Xr r) (hB24 : 24 ≤ B) :
    GT (codeCaseSum ge gl gr le ll lr) (le + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6))) (max 4 (max (re + 1) (max (rl + 3) (rr + 3))))
      (fun ρ => Xe ρ + Sum.elim (fun a => Xl (.cons a ρ)) (fun b => Xr (.cons b ρ)) (e.eval ρ)) (Expr.caseSum e l r) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE; obtain ⟨hlL, tL, hbL, okL⟩ := hL; obtain ⟨hlR, tR, hbR, okR⟩ := hR
  refine ⟨fun _ _ _ => by blen [codeCaseSum, hlE, hlL, hlR], fun ρ => tE ρ + (7 + (caseSumArm e tL tR ρ + 2)), fun ρ => by
    have := hbE ρ; arm_cost l r; unfold caseSumArm
    cases e.eval ρ with | inl a => have := hbL (.cons a ρ); simp only [Sum.elim_inl]; omega | inr b => have := hbR (.cons b ρ); simp only [Sum.elim_inr]; omega,
    fun p offs dst room o hr hblk => ?_⟩
  simp only [codeCaseSum] at hblk; pop_blks hblk => b9, b8, b7, b6, b5, b4, b3, b2, b1
  exact ExprOKT_caseSum e l r offs dst room o le ll lr tE tL tR (by omega)
    (okE _ _ _ _ _ (by omega) hblk) (bc b1 [hlE]) (bs b2 [hlE]) (bc b3 [hlE]) (okL _ _ _ _ _ (by omega) (bc b4 [hlE]))
    (bc b5 [hlE, hlL]) (bs b6 [hlE, hlL]) (bc b7 [hlE, hlL]) (okR _ _ _ _ _ (by omega) (bc b8 [hlE, hlL])) (bc b9 [hlE, hlL, hlR])

end Templates
end Computational.Proofs.WordRAM.Compile.Touched.Templates.BranchAndComp
