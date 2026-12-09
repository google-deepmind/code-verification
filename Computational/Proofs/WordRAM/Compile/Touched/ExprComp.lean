/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.Templates.BranchAndComp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.CompLoops  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Inline.MFTables  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.ListSearch  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.ListMap  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ExprCompileOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.GenOKCAt  -- proof-setup: allow-public-import

/-! # Touched-address sidecar: full expression & computation compilers (`ExprComp`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.ExprComp

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMBinOp Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface)
open RamLib.Spec (BlockAt)
open RamLib.Instr (condHolds)
open Interface (numRegs regHp regFp Slots FrameDiscipline ValFitsW exprFitsW wireSpec wireEval AnsPred)
open Spec (FramePre compFitsW)
open Fits (exprFitsW_val)
open Prims (exec)
open Compose (Mid FramePre.mono_head pre_of_mid disc_repr)
open MacroWord.Nav (set_regs set_mem)
open Templates.Scalar (unFin binFin boxFin projFin addOp subOp mulKOp divKOp modKOp ltOp eqOp notOp andOp
  ExprOK_unit ExprOK_bool ExprOK_nat ExprOK_none)
open Templates.Lists (consTail)
open Templates.ListAppend (appendLTail appendLTail_length)
open Templates.Tables (tconstTail tgetTail tgetTail_length tsetTail tsetTail_length)
open Templates.ListSearch (gen_findB_OKT gen_anyB_OKT)
open Templates.ListMap (gen_mapB_OKT gen_foldrB_OKT)
open LoopBaseExt (loopBase)
open InlineOps (InlineTbl)
open InlineBlobEq (inlineE)
open CodeSizeDepth (ExprOps CompOps)
open ExprCompile (Gen ExtCode loopX compileExpr exprLen exprReq exprExtra blockAt_cast bits_pos)
open CompCompile (ExtCodeC CompXB compileComp compLen compReq)
open CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompLoops (rA rOne rBf rC rN rT rX rRs rKr rH rS3 rS4 loopPreA loopPreB loopPre loopPre_length
  loopPostA1 loopPostA2 loopPostB loopPost loopPost_length LoopMInv LoopMInv.data loopM_init loopM_bodyIn
  loopM_body CompOKG_findM CompOKG_anyM codeLoopM codeFindM codeAnyM codeLoopM_blocks loopM_time_le)
open ExtAssembleC (SampCode QueryCode CompMapCfmCode asmExtCodeC)
open Form1.GenOKCAt (costAtS costAtS_le_cost eq_of_mem_gsupp_of_pureEval?)
open Touched.Basic (InstrTouchedBelow InstrsTouchedBelow framePre_win_lt_hp ExprOKT GenOKT InlineTbl.OKT
  ExtOKT ExtOKOnT extOKOnT_withInlineE_covers)
open Touched.RunOrHalt (BlockExitsHaltTouchedWhere BlockHaltTouchedWhere blockExitsHaltTouchedWhere_of_det
  simple_blockExitsHaltTouchedWhere blockExitsHaltTouchedWhere_seq blockExitsHaltTouchedWhere_loop
  CompOKGHT CompOKGHT_ret GenOKCFHT GenOKCHT QueryCodeOKOnHT ExtOKCHaltOn ExtOKCAtHT)
open Touched.Templates.ScalarListsTables (mkGenUn mkGenBin mkConstGen genT_var genT_nil ExprOKT_add ExprOKT_sub
  ExprOKT_lt ExprOKT_eqN ExprOKT_and ExprOKT_mulK ExprOKT_divK ExprOKT_modK ExprOKT_not ExprOKT_fst ExprOKT_snd
  ExprOKT_pair ExprOKT_inl ExprOKT_inr ExprOKT_some ExprOKT_len ExprOKT_take ExprOKT_cons ExprOKT_appendL
  ExprOKT_tconst ExprOKT_tget ExprOKT_tset)
open Touched.Templates.BranchAndComp (genT_ite genT_letE genT_caseOpt genT_caseSum)
open Touched.CompLoops (genCHT_bind genCFHT_bind SampCodeOKHT CompMapCfmOKHT asmExtOKCHaltOn_of_findAny)

local notation "Cfg" => RAMCfg numRegs
local notation "Prog" => RAMProgram numRegs
local macro "Enc" s:term:max : term => `((b : ($s : Sig).Base) → ($s : Sig).den b → List Bool)
local macro "WPred" i:term:max : term => `(∀ q : (wireSpec $i).Domain, (wireSpec $i).Range q → Prop)
local macro:max "rfp" c:term:max : term => `(($c).data.regs regFp)
local macro:max "rhp" c:term:max : term => `(($c).data.regs regHp)
local macro:max "mm" c:term:max : term => `(($c).data.mem)

section LoopBaseAssembly

variable {S : Sig} {O : Ops S} {w : Nat} {M : RAMMacros} {enc : Enc S}

theorem loopBase_extOKOnT {B : Nat} (hB : 28 ≤ B) : ExtOKOnT (fun _ => False) w M enc B (loopBase O) where
  findB_ok K l q _ _ _ _ _ _ _ _ hl hq := gen_findB_OKT K l q hl hq (by omega)
  anyB_ok K l q _ _ _ _ _ _ _ _ hl hq := gen_anyB_OKT K l q hl hq (by omega)
  mapB_ok K l f _ _ _ _ _ _ _ _ hl hf := gen_mapB_OKT K l f hl hf hB
  foldrB_ok K l z f _ _ _ _ _ _ _ _ _ _ _ _ hl hz hf := gen_foldrB_OKT K l z f hl hz hf (by omega)
  op_ok _ _ _ _ _ _ h := False.elim h

theorem inlineE_extOKOnT {B : Nat} (t : InlineTbl O) (ht : InlineTbl.OKT w enc B t) (hB : 28 ≤ B) :
    ExtOKOnT t.Covers w M enc B (inlineE t) := extOKOnT_withInlineE_covers (loopBase O) t (loopBase_extOKOnT hB) ht

end LoopBaseAssembly

section CompLoopsFindAny

private theorem mask_addr_lt {n p B : Nat} (h0 : 0 < B) (hp : 0 < n → p < B) : (n / n) * p < B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; simp [h0]; rw [Nat.div_self hn, Nat.one_mul]; exact hp hn

local macro "lt_simp" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic|
    (simp +decide only [List.cons_append, List.nil_append, rA, rOne, rBf, rC, rN, rT, rX, rRs, rKr, rH, rS3, rS4,
      regFp, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply,
      ite_true, ite_false, true_and, and_true, Nat.add_assoc, $ls,*] at *;
     repeat' (apply And.intro);
     all_goals first | assumption | omega))

private theorem loopPre_tch (K dst B : Nat) {c : Cfg} (hd4 : rfp c + (dst + 4) < B) (hhdr : mm c (rfp c + (dst + 1)) + 1 < B)
    (hm : ((K - (K - mm c (mm c (rfp c + (dst + 1))))) / (K - (K - mm c (mm c (rfp c + (dst + 1)))))) * mm c (mm c (rfp c + (dst + 1)) + 1) < B) :
    InstrsTouchedBelow B (loopPre K dst) c := by lt_simp [loopPre, loopPreA, loopPreB]

private theorem loopPost_tch (isFind : Bool) (dst B : Nat) {c : Cfg} (hd5 : rfp c + (dst + 5) < B) (hcur : mm c (rfp c + (dst + 3)) + 1 < B)
    (hm : (((mm c (rfp c + (dst + 2)) - 1) * (1 - mm c (rfp c + (dst + 5)))) /
        ((mm c (rfp c + (dst + 2)) - 1) * (1 - mm c (rfp c + (dst + 5))))) * mm c (mm c (rfp c + (dst + 3)) + 1) < B) :
    InstrsTouchedBelow B (loopPost isFind dst) c := by cases isFind <;> lt_simp [loopPost, loopPostA1, loopPostA2, loopPostB]

section LoopMTemplate

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)] [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  (P : WPred I) {w : Nat} {M : RAMMacros} {enc : Enc S} {A : AnsPred I}

local notation "FP" => FramePre w enc
local notation "BH" => BlockHaltTouchedWhere (spec := wireSpec I) P w M
local notation "BE" => BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M
local notation "OKH" => CompOKGHT P w M enc A
local notation "GCH" => GenOKCHT P w M enc A
local notation "GT" => GenOKT w M enc

private theorem loopM_blockHaltTouchedWhere {p : Prog} {Γ : List (Ty S)} {t : Ty S} (isFind : Bool)
    (K : Nat) (l : Expr O Γ (.list t)) (q : Comp O I (t :: Γ) .bool) offs dst room o ll lp tl tq
    (hroom : 6 ≤ room) (hL : ExprOKT w M enc p o ll l offs (dst + 1) (room - 1) tl) (hpre : BlockAt p (o + ll) (loopPre K dst))
    (hbr : p[o + (ll + 21)]? = some (.branch (.lt rN rOne) (o + (ll + 21) + (lp + 24) + 2)))
    (hQ : OKH p (o + (ll + 21) + 1) lp q ((dst + 4) :: offs) (dst + 5) (room - 5) tq)
    (hpost : BlockAt p (o + (ll + 21) + 1 + lp) (loopPost isFind dst))
    (hjmp : p[o + (ll + 21) + (lp + 24) + 1]? = some (.jump (o + (ll + 21)))) (ρ : Env Γ) (hb : Nat) :
    let Td := tl ρ + 22 + loopX K (l.eval ρ) (fun x => tq (.cons x ρ) + 26)
    BH p o (ll + lp + 47) (fun c => FP ρ offs hb dst room Td c ∧ (Fits w K ∧ exprFitsW w enc l ρ ∧ ∀ x ∈ (l.eval ρ).take K, compFitsW w enc A q (.cons x ρ))) (fun c => rhp c + Td) := by
  dsimp only; let Td := tl ρ + 22 + loopX K (l.eval ρ) (fun x => tq (.cons x ρ) + 26)
  let Lt := (l.eval ρ).take K; let tp0 : t.denote → Nat := fun x => tq (.cons x ρ); let f := fun x => wireEval q (.cons x ρ)
  let oL := o + (ll + 21); let lb := lp + 24
  intro Td_run c₀ res ⟨hpc₀, hP0, hK, hfl, hfq⟩ hres; set B0 := rhp c₀ + Td with hB0
  have hb_pos : 0 < B0 := by have := hP0.2.2.1; have := hP0.2.2.2.2.1; omega
  have hTd_sum : tl ρ + (Lt.map tp0).sum ≤ Td := by have := CompLoops.sum_map_le_add tp0 26 Lt; dsimp only [Td, Lt, loopX, tp0, Ty.denote] at this ⊢; omega
  have hvLt : ∀ x ∈ Lt, ValFitsW w enc t x := fun x hx => (exprFitsW_val w enc l ρ hP0.2.2.2.2.2.2 hfl).2 x (List.mem_of_mem_take hx)
  obtain ⟨gL, hgL⟩ := hL.1 ρ hb (spec := wireSpec I); choose Fq hQ' using fun x : t.denote => hQ.1 (.cons x ρ) hb
  have hPre_l := FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) hP0 (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by omega : tl ρ ≤ Td)
  let PreLoop1 := fun c₁ : Cfg => c₁ = gL c₀ ∧ FrameDiscipline w enc (.list t) hb (dst + 1) (room - 1) (tl ρ) c₀ (l.eval ρ) c₁
  have hPreEx : BE p (o + ll) 21 PreLoop1 (fun _ => B0) := by
    simpa only [loopPre_length] using simple_blockExitsHaltTouchedWhere (P := P) (loopPre K dst) hpre rfl fun c₁ _ ⟨_, hdL⟩ => by
      have hmL := (Mid.ofDisc hdL).widen (dst := dst) (room := room) (by omega) (by omega); have hrL := disc_repr hdL
      have hch0 := CompLoops.Chain.take K (CompLoops.Chain.of_repr_list hrL)
      have hn0' : K - (K - mm c₁ (mm c₁ (rfp c₁ + (dst + 1)))) = Lt.length := by rw [hrL.2.2.2.1]; simp only [Lt, List.length_take]; omega
      refine loopPre_tch K dst B0 (by rw [hmL.1]; have := framePre_win_lt_hp hP0 (j := 4) (by omega); omega)
        (by have := hrL.2.2.1; have := hmL.2.2.1; omega) (mask_addr_lt hb_pos fun hn0_pos => ?_)
      rcases hLk : Lt with _ | ⟨x, xs⟩; · simp [hLk] at hn0'; omega
      · have hch1 : CompLoops.Chain w enc hb (rhp c₁) (mm c₁) (mm c₁ (mm c₁ (rfp c₁ + (dst + 1)) + 1)) (x :: xs) := hLk ▸ hch0
        have := hch1.2.1; have := hmL.2.2.1; omega
  let Inv := LoopMInv w enc A isFind f Lt tp0 hb dst room (tl ρ) c₀
  have hBodyTch : ∀ k s, BH p (oL + 1) lb (fun c => Inv (k + 1) s c ∧ condHolds c (.lt rN rOne) = false) (fun _ => B0) := by
    rintro k ⟨xs, _ | a⟩
    · rcases xs with _ | ⟨x, xs'⟩
      · intro _ _ _ ⟨_, hI, _⟩ _; exfalso; have := hI.1; simp at this
      · let PreB0 := fun c : Cfg => Inv (k + 1) (x :: xs', none) c ∧ condHolds c (.lt rN rOne) = false
        have hx_mem : ∀ c, PreB0 c → x ∈ Lt := fun _ h => by
          obtain ⟨_, _, he, hx, _⟩ := loopM_bodyIn h.1 h.2; simp only [Prod.mk.injEq, List.cons.injEq] at he; exact he.1.1 ▸ hx
        have hPreQ : ∀ c, PreB0 c → FP (.cons x ρ) ((dst + 4) :: offs) hb (dst + 5) (room - 5) (tp0 x) c ∧ compFitsW w enc A q (.cons x ρ) :=
          fun c h => ⟨CompLoops.loopM_bodyPre hroom hTd_sum hP0 h.1 (hvLt x (hx_mem c h)), hfq x (hx_mem c h)⟩
        have hPostEx : BE p (oL + 1 + lp) 24 (fun c' => ∃ c b, PreB0 c ∧ FrameDiscipline w enc .bool hb (dst + 5) (room - 5) (tp0 x) c b c') (fun _ => B0) := by
          simpa only [loopPost_length] using simple_blockExitsHaltTouchedWhere (P := P) (loopPost isFind dst) hpost (by cases isFind <;> rfl) fun c' _ ⟨c, b, ⟨hI, _⟩, hd⟩ => by
            obtain ⟨hlen, ⟨pre, hLt, hm⟩, -, -, -, hcnt, hch, -, -⟩ := hI
            have hxs : xs'.length = k := by simp at hlen; exact hlen
            have hsum : (pre.map tp0).sum + tp0 x ≤ (Lt.map tp0).sum := by rw [hLt]; simp [List.map_append, List.sum_append]
            have hmb := Mid.ofDisc hd; have hm1 := hm.trans (hmb.widen (dst := dst) (room := room) (by omega) (by omega))
            have := hP0.2.2.2.1; have := hP0.2.2.2.2.1; have := hm.1; have := hm.2.1
            have hcnt' : mm c' (rfp c' + (dst + 2)) = k + 1 := by rw [hmb.1, hmb.2.2.2 _ (by omega) (Or.inl (by omega)), hcnt]
            have hcur' : mm c' (rfp c' + (dst + 3)) = mm c (rfp c + (dst + 3)) := by rw [hmb.1, hmb.2.2.2 _ (by omega) (Or.inl (by omega))]
            obtain ⟨_, hc2, _, hch_xs'⟩ := CompLoops.Chain.transfer (fun a _ _ => hmb.2.2.2 a (by omega) (Or.inr (by omega))) hmb.2.1 hch
            have hbf' : mm c' (rfp c' + (dst + 5)) = if b then 1 else 0 := disc_repr hd
            refine loopPost_tch isFind dst B0 (by rw [hm1.1]; have := framePre_win_lt_hp hP0 (j := 5) (by omega); omega)
              (by rw [hcur']; have := hm1.2.2.1; omega) (by
                rw [hcnt', hcur', hbf']; refine mask_addr_lt hb_pos fun hn'_pos => ?_; cases b
                · simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, Nat.mul_one, Nat.add_sub_cancel] at hn'_pos
                  rcases hxs_eq : xs' with _ | ⟨y, ys⟩; · simp [hxs_eq] at hxs; omega
                  · rw [hxs_eq] at hch_xs'; have := hch_xs'.2.1; have := hm1.2.2.1; omega
                · simp at hn'_pos)
        exact (blockExitsHaltTouchedWhere_seq (PreA := PreB0) (hQ' x).2.toBlockSpec
          ((hQ.2 (.cons x ρ) hb).mono (fun c _ h => hPreQ c h) (fun _ _ _ => le_rfl)) hPostEx (fun c _ h => hPreQ c h)
          (fun _ _ ⟨hI, _⟩ => by obtain ⟨-, ⟨pre, hLt, hm⟩, -⟩ := hI; have : (pre.map tp0).sum + tp0 x ≤ (Lt.map tp0).sum := by rw [hLt]; simp [List.map_append, List.sum_append]
                                 have := hm.2.2.1; show _ + tp0 x ≤ B0; omega)
          (fun c _ _ hB0 _ _ ⟨b, _, hd, _⟩ => ⟨⟨c, b, hB0, hd⟩, le_rfl⟩)).toBlockHaltTouchedWhere
    · intro _ _ _ ⟨_, hI, hcnd⟩ _; obtain ⟨-, -, ho1, hrN, -⟩ := hI; simp [condHolds, hrN, ho1] at hcnd
  have hLoopEx := blockExitsHaltTouchedWhere_loop (P := P) (K := Lt.length) (.lt rN rOne) (Inv := Inv) (s0 := fun _ => (Lt, none)) (B := B0)
    hbr hjmp (fun _ _ _ _ hc h => LoopMInv.data hc h) (fun s _ h => by rcases s with ⟨xs, _ | a⟩ <;> (obtain ⟨-, -, ho1, hrN, -⟩ := h; simp [condHolds, hrN, ho1]))
    (loopM_body isFind K q ρ offs Lt tp0 hroom hTd_sum hK (by simp [Lt]) hP0 hvLt hfq (fun x => (hQ' x).2) hpost) hBodyTch
  have hS2 := blockExitsHaltTouchedWhere_seq (PreA := PreLoop1) (Compose.straight_det (spec := wireSpec I) (w := w) (M := M) (loopPre K dst) hpre)
    hPreEx.toBlockHaltTouchedWhere hLoopEx (fun _ _ ⟨_, hdL⟩ => (loopM_init (A := A) isFind f tp0 hroom (by omega) hK hP0 hdL).1)
    (fun _ _ _ => le_rfl) fun _ _ _ ⟨_, hdL⟩ _ _ h => by
      rcases h with ⟨rfl, _⟩; exact ⟨(loopM_init (A := A) isFind f tp0 hroom (by omega) hK hP0 hdL).2, le_rfl⟩
  have hS1 := blockExitsHaltTouchedWhere_seq (PreA := (· = c₀)) (B := fun _ => B0) hgL
    ((blockExitsHaltTouchedWhere_of_det (P := P) hgL (hL.2 ρ hb (spec := wireSpec I)) (fun _ _ h => h)).mono
      (Pre₂ := (· = c₀)) (B₂ := fun _ => B0) (fun _ _ h => by subst h; exact ⟨hPre_l, hfl⟩) (fun _ _ h => by subst h; omega)).toBlockHaltTouchedWhere
    hS2 (fun _ _ h => by subst h; exact ⟨hPre_l, hfl⟩) (fun _ _ _ => le_rfl) fun _ _ _ h0 _ _ h => by
      subst h0; rcases h with ⟨rfl, _, hdL⟩; exact ⟨⟨rfl, hdL⟩, le_rfl⟩
  rw [show ll + lp + 47 = ll + (21 + (lb + 2)) by dsimp only [lb]; omega] at hres; exact (hS1 Td_run c₀ res hpc₀ rfl hres).2

private theorem genCHT_loopM {B : Nat} {Γ : List (Ty S)} {t u : Ty S} (isFind : Bool)
    (K : Nat) (l : Expr O Γ (.list t)) (q : Comp O I (t :: Γ) .bool) (cm : Comp O I Γ u)
    {gl gp ll rl lp rp Xl Xp} (hL : GT B gl ll rl Xl l) (hQ : GCH B gp lp rp Xp q) (hB26 : 26 ≤ B)
    (hcost : cm.cost = l.cost + K * (q.cost + 1) + 1)
    (hok : ∀ (p : Prog) offs dst room o tl tq, 6 ≤ room →
      ExprOKT w M enc p o ll l offs (dst + 1) (room - 1) tl → BlockAt p (o + ll) (loopPre K dst) →
      p[o + (ll + 21)]? = some (.branch (.lt rN rOne) (o + (ll + 21) + (lp + 24) + 2)) →
      OKH p (o + (ll + 21) + 1) lp q ((dst + 4) :: offs) (dst + 5) (room - 5) tq →
      BlockAt p (o + (ll + 21) + 1 + lp) (loopPost isFind dst) →
      p[o + (ll + 21) + (lp + 24) + 1]? = some (.jump (o + (ll + 21))) →
      OKH p o (ll + lp + 47) cm offs dst room (fun ρ => tl ρ + 22 + loopX K (l.eval ρ) (fun x => tq (.cons x ρ) + 26))) :
    GCH B (codeLoopM isFind K gl ll gp lp) (ll + lp + 47) (max 6 (max (rl + 1) (rp + 5)))
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ))) cm := by
  obtain ⟨hlL, tl, hbL, okL⟩ := hL; obtain ⟨hlP, tq, hbQ, okQ⟩ := hQ
  refine ⟨fun _ _ _ => by simp [codeLoopM, hlL, hlP]; try omega,
    fun ρ => tl ρ + 22 + loopX K (l.eval ρ) (fun x => tq (.cons x ρ) + 26),
    fun ρ => by rw [show B * cm.cost = B * (Comp.findM K l q).cost by simp [Comp.cost, hcost]]; exact loopM_time_le (l.eval ρ) ρ (hbL ρ) (fun x => hbQ (.cons x ρ)) hB26,
    fun prog offs dst room o hr hblk => by
      obtain ⟨bL, bPre, bBr, bQ, bPost, bJmp⟩ := codeLoopM_blocks hlL hlP hblk
      exact hok prog offs dst room o tl tq (by omega) (okL _ _ _ _ _ (by omega) bL) bPre bBr (okQ _ _ _ _ _ (by omega) bQ) bPost bJmp⟩

theorem genCHT_findM {B : Nat} {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t)) (q : Comp O I (t :: Γ) .bool)
    {gl gp ll rl lp rp Xl Xp} (hL : GT B gl ll rl Xl l) (hQ : GCH B gp lp rp Xp q) (hB26 : 26 ≤ B) :
    GCH B (codeFindM K gl ll gp lp) (ll + lp + 47) (max 6 (max (rl + 1) (rp + 5))) (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ))) (Comp.findM K l q) :=
  genCHT_loopM P true K l q _ hL hQ hB26 rfl fun _ offs dst room o tl tq hr hLo bPre bBr hQo bPost bJmp =>
    ⟨CompOKG_findM K l q offs dst room o ll lp tl tq hr hLo.1 bPre bBr hQo.1 bPost bJmp, loopM_blockHaltTouchedWhere P true K l q offs dst room o ll lp tl tq hr hLo bPre bBr hQo bPost bJmp⟩

theorem genCHT_anyM {B : Nat} {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t)) (q : Comp O I (t :: Γ) .bool)
    {gl gp ll rl lp rp Xl Xp} (hL : GT B gl ll rl Xl l) (hQ : GCH B gp lp rp Xp q) (hB26 : 26 ≤ B) :
    GCH B (codeAnyM K gl ll gp lp) (ll + lp + 47) (max 6 (max (rl + 1) (rp + 5))) (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ))) (Comp.anyM K l q) :=
  genCHT_loopM P false K l q _ hL hQ hB26 rfl fun _ offs dst room o tl tq hr hLo bPre bBr hQo bPost bJmp =>
    ⟨CompOKG_anyM K l q offs dst room o ll lp tl tq hr hLo.1 bPre bBr hQo.1 bPost bJmp, loopM_blockHaltTouchedWhere P false K l q offs dst room o ll lp tl tq hr hLo bPre bBr hQo bPost bJmp⟩

theorem asmExtOKCHaltOn (U : I.Tag → Prop) {B : Nat} {E : ExtCode O} (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode) (hB : 26 ≤ B)
    (hsc : SampCodeOKHT (O := O) P (w := w) (M := M) (enc := enc) (A := A) B sc)
    (hqc : QueryCodeOKOnHT (O := O) P w M enc A B U qc) (hmc : CompMapCfmOKHT (O := O) P w M enc A B mc) :
    ExtOKCHaltOn P U w M enc A B E (asmExtCodeC sc qc mc) :=
  asmExtOKCHaltOn_of_findAny P U sc qc mc hB hsc hqc hmc
    (fun K l q _ _ _ _ _ _ _ _ hL hQ => genCHT_findM P K l q hL hQ hB)
    (fun K l q _ _ _ _ _ _ _ _ hL hQ => genCHT_anyM P K l q hL hQ hB)

end LoopMTemplate
end CompLoopsFindAny

section Compilers

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

local macro "mkBinC" a:term:max b:term:max f:term:max k:term:max ihA:term:max ihB:term:max ok:term:max : term =>
  `(mkGenBin _ $a $b (fun _ dst _ => $f dst) $k $k $ihA $ihB (fun _ _ _ => rfl)
      (by simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega) fun _ _ _ _ _ _ _ hr => $ok _ _ _ _ _ _ _ _ hr)
local macro "mkUnC" a:term:max f:term:max k:term:max ihA:term:max ok:term:max : term =>
  `(mkGenUn _ $a (fun _ dst _ => $f dst) $k $k $ihA (fun _ _ _ => rfl)
      (by simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega) fun _ _ _ _ _ _ hr => $ok _ _ _ _ _ _ hr)
local macro "mkUnKC" B:term:max k:term:max a:term:max f:term:max ihA:term:max ok:term:max : term =>
  `(mkGenUn _ $a (fun _ dst _ => $f dst) 8 8 $ihA (fun _ _ _ => rfl)
      (by have := Nat.mul_le_mul_left $B (bits_pos $k); simp only [Expr.cost, Nat.mul_add]; omega)
      fun _ _ _ _ _ _ hr => $ok _ _ _ _ _ _ hr)

theorem compileExpr_okOnT {w B : Nat} {M : RAMMacros} {enc : Enc S} {Uo : O.Op → Prop} (E : ExtCode O) (hE : ExtOKOnT Uo w M enc B E)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (he : ExprOps Uo e) :
    GenOKT w M enc B (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e := go e he
where
  go : ∀ {Γ t} (e : Expr O Γ t), ExprOps Uo e → GenOKT w M enc B (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e
    | _, _, .var v, _ => genT_var v (by omega)
    | _, _, .unit, _ => mkConstGen .unit 0 (by simp only [Expr.cost]; omega) fun _ => ExprOK_unit
    | _, _, .bool b, _ => mkConstGen (.bool b) (if b then 1 else 0) (by simp only [Expr.cost]; omega) fun _ => ExprOK_bool b
    | _, _, .nat n, _ => mkConstGen (.nat n) n (by have := Nat.mul_le_mul_left B (bits_pos n); simp only [Expr.cost]; omega) fun _ => ExprOK_nat n
    | _, _, .none, _ => mkConstGen .none 0 (by simp only [Expr.cost]; omega) fun _ => ExprOK_none
    | _, _, .nil, _ => genT_nil (by omega)
    | _, _, .add a b, h => mkBinC a b (binFin (addOp w)) 10 (go a h.1) (go b h.2) (ExprOKT_add a b)
    | _, _, .sub a b, h => mkBinC a b (binFin (subOp w)) 10 (go a h.1) (go b h.2) (ExprOKT_sub a b)
    | _, _, .lt a b, h => mkBinC a b (binFin (ltOp w)) 11 (go a h.1) (go b h.2) (ExprOKT_lt a b)
    | _, _, .eqN a b, h => mkBinC a b (binFin (eqOp w)) 15 (go a h.1) (go b h.2) (ExprOKT_eqN a b)
    | _, _, .and a b, h => mkBinC a b (binFin (andOp w)) 10 (go a h.1) (go b h.2) (ExprOKT_and a b)
    | _, _, .pair a b, h => mkBinC a b (fun d => boxFin (.slot (d + 1)) (.slot (d + 2)) d) 18 (go a h.1) (go b h.2) (ExprOKT_pair a b)
    | _, _, .cons x l, h => mkGenBin _ x l (fun _ dst _ => consTail dst) 28 28 (go x h.1) (go l h.2) (fun _ _ _ => rfl) (by simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega) fun _ _ _ _ _ _ _ hr => ExprOKT_cons hr
    | _, _, .tget m i, h => mkGenBin _ m i (fun _ dst o => tgetTail w dst o) 26 (9 * w + 18) (go m h.1) (go i h.2) (fun _ dst o => tgetTail_length w dst o) (by simp only [Expr.cost, Nat.mul_add]; omega) fun _ _ _ _ _ _ _ hr => ExprOKT_tget hr
    | _, _, .mulK k a, h => mkUnKC B k a (unFin (mulKOp w k)) (go a h) (ExprOKT_mulK k a)
    | _, _, .divK k a, h => mkUnKC B k a (unFin (divKOp w k)) (go a h) (ExprOKT_divK k a)
    | _, _, .modK k a, h => mkUnKC B k a (unFin (modKOp w k)) (go a h) (ExprOKT_modK k a)
    | _, _, .not a, h => mkUnC a (unFin (notOp w)) 8 (go a h) (ExprOKT_not a)
    | _, _, .fst a, h => mkUnC a (projFin 0) 9 (go a h) (ExprOKT_fst a)
    | _, _, .snd a, h => mkUnC a (projFin 1) 9 (go a h) (ExprOKT_snd a)
    | _, _, .inl a, h => mkUnC a (fun d => boxFin (.const 0) (.slot (d + 1)) d) 16 (go a h) (ExprOKT_inl a)
    | _, _, .inr a, h => mkUnC a (fun d => boxFin (.const 1) (.slot (d + 1)) d) 16 (go a h) (ExprOKT_inr a)
    | _, _, .some a, h => mkUnC a (fun d => boxFin (.slot (d + 1)) (.const 0) d) 16 (go a h) (ExprOKT_some a)
    | _, _, .tconst a, h => mkGenUn _ a (fun _ dst _ => tconstTail dst) 13 13 (go a h) (fun _ _ _ => rfl) (by simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega) fun _ _ _ _ _ _ hr => ExprOKT_tconst hr
    | _, _, .ite c a b, h => genT_ite c a b (go c h.1) (go a h.2.1) (go b h.2.2) (by omega)
    | _, _, .letE x b, h => genT_letE x b (go x h.1) (go b h.2) (by omega)
    | _, _, .caseOpt e n s, h => genT_caseOpt e n s (go e h.1) (go n h.2.1) (go s h.2.2) (by omega)
    | _, _, .caseSum e l r, h => genT_caseSum e l r (go e h.1) (go l h.2.1) (go r h.2.2) (by omega)
    | _, _, .len l, h => by
      obtain ⟨hlL, tL, hbL, okL⟩ := go l h
      exact ⟨fun _ _ _ => by simp only [compileExpr, exprLen, List.length_append, hlL]; rfl, fun ρ => tL ρ + 5,
        fun ρ => by have := hbL ρ; simp only [Expr.cost, exprExtra, Nat.mul_add, Nat.mul_one]; omega,
        fun _ _ _ _ _ hr hblk => ExprOKT_len (by simp only [exprReq] at hr; omega)
          (okL _ _ _ _ _ (by simp only [exprReq] at hr; omega) hblk.left) (blockAt_cast _ hblk.right (by rw [hlL]))⟩
    | _, _, .take n l, h => by
      obtain ⟨hlN, tN, hbN, okN⟩ := go n h.1; obtain ⟨hlL, tL, hbL, okL⟩ := go l h.2
      exact ⟨fun _ _ _ => by simp only [compileExpr, exprLen, List.length_append, hlN, hlL]; rfl, fun ρ => tN ρ + tL ρ + 19,
        fun ρ => by have := hbN ρ; have := hbL ρ; simp only [Expr.cost, exprExtra, Nat.mul_add, Nat.mul_one]; omega,
        fun _ _ _ _ _ hr hblk => ExprOKT_take (by simp only [exprReq] at hr; omega)
          (okN _ _ _ _ _ (by simp only [exprReq] at hr; omega) hblk.left.left)
          (okL _ _ _ _ _ (by simp only [exprReq] at hr; omega) (blockAt_cast _ hblk.left.right (by rw [hlN])))
          (blockAt_cast _ hblk.right (by simp only [List.length_append, hlN, hlL]; omega))⟩
    | _, _, .op o a, h => hE.op_ok o a _ _ _ _ h.1 (go a h.2)
    | _, _, .appendL K a b, h => mkGenBin _ a b (fun _ dst o => appendLTail K dst o) 37 (10 * K + 28) (go a h.1) (go b h.2)
        (fun _ dst o => appendLTail_length K dst o) (by have := Nat.mul_le_mul_right K hB; simp only [Expr.cost, Nat.mul_add, Nat.mul_one]; omega) fun _ _ _ _ _ _ _ hr => ExprOKT_appendL hr
    | _, _, .findB K l q, h => hE.findB_ok K l q _ _ _ _ _ _ _ _ (go l h.1) (go q h.2)
    | _, _, .anyB K l q, h => hE.anyB_ok K l q _ _ _ _ _ _ _ _ (go l h.1) (go q h.2)
    | _, _, .mapB K l f, h => hE.mapB_ok K l f _ _ _ _ _ _ _ _ (go l h.1) (go f h.2)
    | _, _, .foldrB K l z f, h => hE.foldrB_ok K l z f _ _ _ _ _ _ _ _ _ _ _ _ (go l h.1) (go z h.2.1) (go f h.2.2)
    | _, _, .tset m i a, h => by
      obtain ⟨hlM, tM, hbM, okM⟩ := go m h.1; obtain ⟨hlI, tI, hbI, okI⟩ := go i h.2.1; obtain ⟨hlA, tA, hbA, okA⟩ := go a h.2.2
      refine ⟨fun _ _ _ => by simp only [compileExpr, ExprCompile.codeTern, exprLen, List.length_append, hlM, hlI, hlA, tsetTail_length],
        fun ρ => tM ρ + tI ρ + tA ρ + (23 * w + 30),
        fun ρ => by have := hbM ρ; have := hbI ρ; have := hbA ρ; simp only [Expr.cost, exprExtra, Nat.mul_add]; omega,
        fun _ _ _ _ _ hr hblk => ?_⟩
      simp only [compileExpr, ExprCompile.codeTern] at hblk; simp only [exprReq] at hr
      exact ExprOKT_tset (by omega) (okM _ _ _ _ _ (by omega) hblk.left.left.left)
        (okI _ _ _ _ _ (by omega) (blockAt_cast _ hblk.left.left.right (by rw [hlM])))
        (okA _ _ _ _ _ (by omega) (blockAt_cast _ hblk.left.right (by simp only [List.length_append, hlM, hlI]; omega)))
        (blockAt_cast _ hblk.right (by simp only [List.length_append, hlM, hlI, hlA]; omega))

theorem exprOps_true {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) : ExprOps (fun _ => True) e := by induction e <;> simp_all [ExprOps]

theorem compileExpr_okT {w B : Nat} {M : RAMMacros} {enc : Enc S} (E : ExtCode O) (hE : ExtOKT w M enc B E) (hB : 28 ≤ B)
    (hw : 23 * w + 30 ≤ 128 * B) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    GenOKT w M enc B (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e := compileExpr_okOnT E (hE.toOn _) hB hw e (exprOps_true e)

variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)] [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

theorem compileComp_okOnHT (P : WPred I) {w B : Nat} {M : RAMMacros} {enc : Enc S} {A : AnsPred I} {Uo : O.Op → Prop} {Uq : I.Tag → Prop}
    (E : ExtCode O) (EC : ExtCodeC O I) (hE : ExtOKOnT Uo w M enc B E) (hEC : ExtOKCHaltOn P Uq w M enc A B E EC)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → Nat}
    (hX : CompXB A E EC cm X) (hO : CompOps Uo cm) (hQ : QueriesIn Uq cm) :
    GenOKCHT P w M enc A B (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) X cm := by
  have hExpr := fun {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t') (he : ExprOps Uo e) => compileExpr_okOnT (M := M) (enc := enc) E hE hB hw e he
  revert hO hQ; induction hX with
  | ret e X h => intro hO _; obtain ⟨hl, time, hb, ok⟩ := hExpr e hO
                 exact ⟨hl, time, fun ρ => by have := hb ρ; have := h ρ; simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega,
                   fun _ _ _ _ _ hr hblk => CompOKGHT_ret P e (ok _ _ _ _ _ hr hblk)⟩
  | bind c k _ _ _ _ _ h ihc ihk => intro hO hQ; exact genCHT_bind P c k (ihc hO.1 hQ.1) (ihk hO.2 hQ.2) h (by omega)
  | ite b c d _ _ _ _ _ h ihc ihd => intro hO hQ; exact (hEC.ite_ok b c d _ _ _ _ _ _ _ _ _ _ _ _ (hExpr b hO.1) (ihc hO.2.1 hQ.1) (ihd hO.2.2 hQ.2)).mono_X h
  | caseOpt e n s _ _ _ _ _ h ihn ihs => intro hO hQ; exact (hEC.caseOpt_ok e n s _ _ _ _ _ _ _ _ _ _ _ _ (hExpr e hO.1) (ihn hO.2.1 hQ.1) (ihs hO.2.2 hQ.2)).mono_X h
  | caseSum e l r _ _ _ _ _ h ihl ihr => intro hO hQ; exact (hEC.caseSum_ok e l r _ _ _ _ _ _ _ _ _ _ _ _ (hExpr e hO.1) (ihl hO.2.1 hQ.1) (ihr hO.2.2 hQ.2)).mono_X h
  | sample s e _ h => intro hO _; exact (hEC.sample_ok s e _ _ _ _ (hExpr e hO)).mono_X h
  | query g e _ h => intro hO hQ; exact (hEC.query_ok g e _ _ _ _ hQ (hExpr e hO)).mono_X h
  | iter n e body _ Y _ _ hY h ihb => intro hO hQ; exact (hEC.iter_ok n e body _ _ _ _ _ _ _ _ Y (hExpr e hO.1) (ihb hO.2 hQ) hY).mono_X h
  | findM K l p _ _ _ h ihp => intro hO hQ; exact (hEC.findM_ok K l p _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihp hO.2 hQ)).mono_X h
  | anyM K l p _ _ _ h ihp => intro hO hQ; exact (hEC.anyM_ok K l p _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihp hO.2 hQ)).mono_X h
  | mapM K l f _ _ _ h ihf => intro hO hQ; exact (hEC.mapM_ok K l f _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihf hO.2 hQ)).mono_X h
  | consumeFirstM K l p mk _ _ _ h ihp => intro hO hQ; exact (hEC.consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihp hO.2.1 hQ) (hExpr mk hO.2.2)).mono_X h
  | foldM K l z f _ Y _ _ hY h ihf => intro hO hQ; exact (hEC.foldM_ok K l z f _ _ _ _ _ _ _ _ _ _ _ _ Y (hExpr l hO.1) (hExpr z hO.2.1) (ihf hO.2.2 hQ) hY).mono_X h

omit [BitCodec (Σ g : I.Tag, (I.dom g).denote)] [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)] in
theorem compOps_true {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) : CompOps (fun _ => True) cm := by induction cm <;> simp_all [CompOps, exprOps_true]

theorem compileComp_okAt_onOHT (P : WPred I) {w B : Nat} {M : RAMMacros} {enc : Enc S} {A : AnsPred I} {Uo : O.Op → Prop} {Uq : I.Tag → Prop}
    (E : ExtCode O) (EC : ExtCodeC O I) (hE : ExtOKOnT Uo w M enc B E) (hEC : ExtOKCHaltOn P Uq w M enc A B E EC)
    (hECAt : ExtOKCAtHT P w M enc A B EC) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → Nat} (hX : CompXB A E EC cm X) (hO : CompOps Uo cm) (hQ : QueriesIn Uq cm) :
    GenOKCFHT P w M enc A (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) (fun ρ => B * costAtS cm ρ + X ρ) cm := go hX hO hQ
where
  go {Γ t} {cm : Comp O I Γ t} {X} : CompXB A E EC cm X → CompOps Uo cm → QueriesIn Uq cm →
      GenOKCFHT P w M enc A (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) (fun ρ => B * costAtS cm ρ + X ρ) cm
    | .bind c k Xc Xk X hc hk h, hO, hQ =>
      (genCFHT_bind P c k (fun ρ => B * (match c.pureEval? ρ with | some x => costAtS k (.cons x ρ) | none => k.cost) + (X ρ - Xc ρ))
        (go hc hO.1 hQ.1) (go hk hO.2 hQ.2) (fun ρ x hx => by
          have := (h ρ).2 x hx; rcases hp : c.pureEval? ρ with _ | x0
          · have := Nat.mul_le_mul_left B (costAtS_le_cost k (.cons x ρ)); dsimp only; omega
          · have := eq_of_mem_gsupp_of_pureEval? A hp hx; subst this; dsimp only; omega)).mono fun ρ => by
        have := (h ρ).1; rcases hp : c.pureEval? ρ with _ | x0 <;> simp only [costAtS, hp, Nat.mul_add, Nat.mul_one] <;> omega
    | .ite b c d _ _ _ hc hd h, hO, hQ =>
      (hECAt.ite_okF b c d _ _ _ _ _ _ _ _ _ _ _ _ (compileExpr_okOnT E hE hB hw b hO.1) (go hc hO.2.1 hQ.1) (go hd hO.2.2 hQ.2)).mono fun ρ => by
        have h1 := h ρ; dsimp only [costAtS]; split_ifs at h1 ⊢ <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega
    | .caseOpt e n s _ _ _ hn hs h, hO, hQ =>
      (hECAt.caseOpt_okF e n s _ _ _ _ _ _ _ _ _ _ _ _ (compileExpr_okOnT E hE hB hw e hO.1) (go hn hO.2.1 hQ.1) (go hs hO.2.2 hQ.2)).mono fun ρ => by
        have h1 := h ρ; dsimp only [costAtS]; rcases he : e.eval ρ with _ | x <;> simp only [he, Option.elim] at h1 ⊢ <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega
    | .caseSum e l r _ _ _ hl hr h, hO, hQ =>
      (hECAt.caseSum_okF e l r _ _ _ _ _ _ _ _ _ _ _ _ (compileExpr_okOnT E hE hB hw e hO.1) (go hl hO.2.1 hQ.1) (go hr hO.2.2 hQ.2)).mono fun ρ => by
        have h1 := h ρ; dsimp only [costAtS]; rcases he : e.eval ρ with x | y <;> simp only [he, Sum.elim_inl, Sum.elim_inr] at h1 ⊢ <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega
    | .ret e X h, hO, hQ => compileComp_okOnHT P E EC hE hEC hB hw (.ret e X h) hO hQ
    | .sample s e X h, hO, hQ => compileComp_okOnHT P E EC hE hEC hB hw (.sample s e X h) hO hQ
    | .query g e X h, hO, hQ => compileComp_okOnHT P E EC hE hEC hB hw (.query g e X h) hO hQ
    | .iter n e body Xb Y X hb hY h, hO, hQ => compileComp_okOnHT P E EC hE hEC hB hw (.iter n e body Xb Y X hb hY h) hO hQ
    | .findM K l p Xp X hp h, hO, hQ => compileComp_okOnHT P E EC hE hEC hB hw (.findM K l p Xp X hp h) hO hQ
    | .anyM K l p Xp X hp h, hO, hQ => compileComp_okOnHT P E EC hE hEC hB hw (.anyM K l p Xp X hp h) hO hQ
    | .mapM K l f Xf X hf h, hO, hQ => compileComp_okOnHT P E EC hE hEC hB hw (.mapM K l f Xf X hf h) hO hQ
    | .consumeFirstM K l p mk Xp X hp h, hO, hQ => compileComp_okOnHT P E EC hE hEC hB hw (.consumeFirstM K l p mk Xp X hp h) hO hQ
    | .foldM K l z f Xf Y X hf hY h, hO, hQ => compileComp_okOnHT P E EC hE hEC hB hw (.foldM K l z f Xf Y X hf hY h) hO hQ

end Compilers

section ClosedMFTables

open _root_.ReductionDsl (atomicSig atomicPureOps pqAtomicSig pqAtomicOps reductionSizeBudget)
open MacroWord.Ser (sEnc)
open CompMFTable (compEMF compMFOpB)
open PqMFTable (pqEMF pqMFOpB)
open PqAuthMFTable (pqAuthEMF pqAuthMFOpB)
open Form1.Composition.PureifyOps (compOpSizeCap compUncoveredOp compFullEMF)
open Touched.Inline.MFTables (compEMF_extOKOnT_opB compFullEMF_extOKOnT_cap compFullEMF_extOKOnT
  pqEMF_extOKOnT_opB pqAuthEMF_extOKOnT_opB)

local macro "aEnc" l:term:max pt:term:max : term => `(@sEnc (atomicSig $l $pt) _)

theorem compEMF_extOKOnT_opB_closed (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros) :
    ExtOKOnT (fun o => compMFOpB o = true) w M (aEnc ℓ Pt) B (compEMF ℓ Pt w) := compEMF_extOKOnT_opB ℓ Pt w B hw M (loopBase_extOKOnT hB)

theorem compFullEMF_extOKOnT_cap_closed (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt)) (hextra : InlineTbl.OKT w (aEnc ℓ Pt) B extraTbl) (hCov : ∀ o, compUncoveredOp o = true → extraTbl.Covers o) :
    ExtOKOnT (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) w M (aEnc ℓ Pt) B (compFullEMF ℓ Pt w extraTbl) :=
  compFullEMF_extOKOnT_cap ℓ Pt w B hw M extraTbl (loopBase_extOKOnT hB) hextra hCov

theorem compFullEMF_extOKOnT_closed (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt)) (hextra : InlineTbl.OKT w (aEnc ℓ Pt) B extraTbl) (hCov : ∀ o, compUncoveredOp o = true → extraTbl.Covers o) :
    ExtOKOnT (fun o => (atomicPureOps ℓ Pt).opSize o ≤ reductionSizeBudget) w M (aEnc ℓ Pt) B (compFullEMF ℓ Pt w extraTbl) :=
  compFullEMF_extOKOnT ℓ Pt w B hw M extraTbl (loopBase_extOKOnT hB) hextra hCov

theorem pqEMF_extOKOnT_opB_closed (w B : Nat) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros) :
    ExtOKOnT (fun o => pqMFOpB o = true) w M (@sEnc pqAtomicSig _) B (pqEMF w) := pqEMF_extOKOnT_opB w B hw M (loopBase_extOKOnT hB)

theorem pqAuthEMF_extOKOnT_opB_closed (w B : Nat) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros) :
    ExtOKOnT (fun o => pqAuthMFOpB o = true) w M (@sEnc pqAtomicSig _) B (pqAuthEMF w) := pqAuthEMF_extOKOnT_opB w B hw M (loopBase_extOKOnT hB)

end ClosedMFTables
end Computational.Proofs.WordRAM.Compile.Touched.ExprComp
