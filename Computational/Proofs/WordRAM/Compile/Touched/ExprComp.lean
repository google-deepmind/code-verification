/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.Templates.LoopAndListLoops  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Templates.BranchAndComp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.CompLoops  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Inline.MFTables  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.ListSearch  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ExprCompileOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.GenOKCAt  -- proof-setup: allow-public-import

/-!
# Touched-address sidecar: full expression & computation compilers (`ExprComp`)

Untrusted, strictly additive sidecar (`Compile/Touched/ExprComp.lean`).

Closes the remaining loop-search holes and proves touched-address bounds for the full expression and
computation compilers:
1. **`Templates.ListSearch` (`findB`, `anyB`) & `LoopBaseExt` / `InlineTbl`**:
   `ExprTouched_findB`, `ExprOKT_findB`, `gen_findB_OKT`, `ExprTouched_anyB`, `ExprOKT_anyB`,
   `gen_anyB_OKT`, `loopBase_extOKOnT`, and `inlineE_extOKOnT`.
2. **`Compile.CompLoops` (`findM`, `anyM`) & `ExtAssembleC`**:
   `CompOKGHT_findM`, `CompOKGHT_anyM`, `genCHT_findM`, `genCHT_anyM`, and `asmExtOKCHaltOn`
   (removing the `of_findAny` hypothesis from `Touched.CompLoops.asmExtOKCHaltOn_of_findAny`).
3. **Expression & Computation Compilers**:
   `compileExpr_okOnT`, `compileExpr_okT`, `compileComp_okOnHT`, `compileComp_okHT`, and
   input-specialized `compileComp_okAt_onOHT` (`Form1.GenOKCAt.costAtS`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.ExprComp

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMCond RAMBinOp Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface findML)
open Computational.Proofs.WordRAM.RamLib.Run (runIn)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots Repr
  FrameDiscipline EnvFitsW ValFitsW exprFitsW wireSpec wireEval AnsPred gsupp cellPtr)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre ExprOK compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (JSpec CompOKG CompOKGAt CompOKG_ret)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs)
open Computational.Proofs.WordRAM.Compile.Compose (Mid FramePre.mono_head pre_of_mid disc_repr)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin constFin addOp subOp mulKOp
  divKOp modKOp ltOp eqOp notOp andOp binFin unFin boxFin projFin varSlot)
open Computational.Proofs.WordRAM.Compile.Templates.Lists (nilCode)
open Computational.Proofs.WordRAM.Compile.Templates.Tables (tconstTail tgetTail)
open Computational.Proofs.WordRAM.Compile.Templates.ListAppend (appendLTail)
open Computational.Proofs.WordRAM.Compile.Templates.ListLoops (dwFn)
open Computational.Proofs.WordRAM.Compile.Templates.ListSearch (r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
  r13 entryB postB anyExit anyExit_length drop_zipIdx firstCell preT SearchSt SCtx search_entry
  preT_le preT_succ search_pre search_step' searchT searchG search_core ExprOK_findB ExprOK_anyB
  codeFindB findBLen findBReq codeAnyB anyBLen anyBReq codeFindB_length codeFindB_pieces gen_findB
  gen_anyB)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps CompOps)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen ExtCode loopX foldrX compileExpr
  exprLen exprReq exprExtra blockAt_cast)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC CompXB compileComp compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn queriesIn_true)
open Computational.Proofs.WordRAM.Compile.CompLoops (rA rOne rBf rC rN rT rX rRs rKr rH rS3 rS4
  Chain loopPreA loopPreB loopPre loopPre_length loopPostA1 loopPostA2 loopPostB loopPost
  loopPost_length bodyT stepFB LoopMInv LoopMInv.data loopM_init loopM_bodyIn loopM_body
  CompOKG_findM CompOKG_anyM codeLoopM codeFindM codeAnyM codeLoopM_blocks loopM_time_le)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCode QueryCode CompMapCfmCode
  asmExtCodeC)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere supportWhere_subset_support)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost
  eq_of_mem_gsupp_of_pureEval?)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow isSimpleAll
  InstrTouchedBelow InstrsTouchedBelow execs_touchedBelow BlockTouched blockTouched_of_det
  framePre_win_lt_hp ExprTouched ExprOKT GenOKT InlineTbl.OKT ExtOKT ExtOKOnT ExtOKT.toOn
  extOKOnT_withInlineE_covers)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (BlockExitsHaltTouchedWhere
  BlockHaltTouchedWhere blockExitsHaltTouchedWhere_of_det simple_blockExitsHaltTouchedWhere
  simple_blockHaltTouchedWhere blockExitsHaltTouchedWhere_seq blockExitsHaltTouchedWhere_loop
  CompHaltTouchedWhere CompOKGHT CompOKGHT_ret GenOKCFHT GenOKCHT QueryCodeOKOnHT ExtOKCHaltOn
  ExtOKCHT ExtOKCAtHT)
open Computational.Proofs.WordRAM.Compile.Touched.Templates.ScalarListsTables (genT_var genT_unit
  genT_bool genT_nat genT_none genT_add genT_sub genT_lt genT_eqN genT_and genT_pair genT_mulK
  genT_divK genT_modK genT_not genT_fst genT_snd genT_inl genT_inr genT_some genT_nil genT_len
  genT_take genT_cons genT_appendL genT_tconst genT_tget genT_tset)
open Computational.Proofs.WordRAM.Compile.Touched.Templates.BranchAndComp (genT_ite genT_letE
  genT_caseOpt genT_caseSum)
open Computational.Proofs.WordRAM.Compile.Touched.Templates.LoopAndListLoops (dwFn_touchedBelow
  loopBase_extOKOnT_of_search)
open Computational.Proofs.WordRAM.Compile.Touched.CompLoops (genCHT_bind genCFHT_bind asmExtOKCAtHT
  SampCodeOKHT CompMapCfmOKHT asmExtOKCHaltOn_of_findAny)

/-! ## 1. `Templates.ListSearch` (`findB`, `anyB`) and `loopBase` / `inlineE` -/

section ListSearchTouched

private theorem mask_addr_lt {n p B : Nat} (h0 : 0 < B) (hp : 0 < n → p < B) :
    (n / n) * p < B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [h0]
  · rw [Nat.div_self hn, Nat.one_mul]; exact hp hn

theorem entryB_instrsTouchedBelow (K dst B : Nat) {c : RAMCfg numRegs}
    (hd3 : c.data.regs regFp + (dst + 3) < B)
    (hhdr : c.data.mem (c.data.regs regFp + (dst + 1)) + 1 < B)
    (hm : ((K - (K - c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1))))) /
        (K - (K - c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)))))) *
        c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + 1) < B) :
    InstrsTouchedBelow B (entryB K dst) c := by
  simp +decide only [entryB, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, regFp,
    InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, set_mem,
    Function.update_apply, ite_true, ite_false, true_and, and_true] at hd3 hhdr hm ⊢
  simp only [Nat.add_assoc] at hd3 hhdr hm ⊢
  refine ⟨by omega, by omega, hhdr, hm, by omega, by omega, by omega, by omega⟩

theorem postB_instrsTouchedBelow (dst B : Nat) {c : RAMCfg numRegs}
    (hd4 : c.data.regs regFp + (dst + 4) < B)
    (hcur : c.data.mem (c.data.regs regFp + (dst + 1)) + 1 < B)
    (hm : ((c.data.mem (c.data.regs regFp + (dst + 2)) - 1) /
        (c.data.mem (c.data.regs regFp + (dst + 2)) - 1)) *
        c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + 1) < B) :
    InstrsTouchedBelow B (postB dst) c := by
  simp +decide only [postB, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, regFp,
    InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, set_mem,
    Function.update_apply, ite_true, ite_false, true_and, and_true] at hd4 hcur hm ⊢
  refine ⟨?_, by omega, by omega, by omega, ?_, ?_, by omega, by omega, by omega, by omega⟩
  · omega
  · simpa [Nat.add_assoc] using hcur
  · simpa [Nat.add_assoc] using hm

theorem anyExit_instrsTouchedBelow (dst B : Nat) {c : RAMCfg numRegs}
    (hr2 : c.data.regs r2 < B) :
    InstrsTouchedBelow B (anyExit dst) c := by
  simp +decide only [anyExit, r2, r7, r12, InstrsTouchedBelow, InstrTouchedBelow, exec,
    RAMBinOp.eval, set_regs, Function.update_apply, ite_true, ite_false, true_and,
    and_true] at hr2 ⊢
  exact ⟨hr2, hr2⟩

variable {S : Sig} {O : Ops S} {w : Nat} {M : RAMMacros}
  {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs}

theorem searchCore_touchedBelow {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {Γ : List (Ty S)} {t : Ty S}
    (K : Nat) (l : Expr O Γ (.list t)) (q : Expr O (t :: Γ) .bool)
    (ρ : Env Γ) (offs : Slots) (hb dst room o ll lq ceil : Nat)
    (tl : Env Γ → Nat) (tq : Env (t :: Γ) → Nat) (hroom : 5 ≤ room)
    (hl : ExprOKT w M enc p o ll l offs (dst + 1) (room - 1) tl)
    (hq : ExprOKT w M enc p (o + ll + 22) lq q ((dst + 3) :: offs) (dst + 4) (room - 4) tq)
    (c₀ : RAMCfg numRegs)
    (hpre₀ : FramePre w enc ρ offs hb dst room
      (tl ρ + searchT (fun x => tq (.cons x ρ)) ((l.eval ρ).take K)) c₀)
    (hfit₀ : exprFitsW w enc (.findB K l q) ρ)
    (hceil : c₀.data.regs regHp +
      (tl ρ + searchT (fun x => tq (.cons x ρ)) ((l.eval ρ).take K)) ≤ ceil)
    (gL : RAMCfg numRegs → RAMCfg numRegs)
    (hgL : BlockSpec (spec := spec) w M p o ll
      (fun c => FramePre w enc ρ offs hb (dst + 1) (room - 1) (tl ρ) c ∧ exprFitsW w enc l ρ)
      (fun c c' => c' = gL c ∧ c'.queries = c.queries ∧
        FrameDiscipline w enc (.list t) hb (dst + 1) (room - 1) (tl ρ) c (l.eval ρ) c')
      (tl ρ) (fun c => pure (some (gL c))))
    (gQ : t.denote → RAMCfg numRegs → RAMCfg numRegs)
    (hgQ : ∀ x, BlockSpec (spec := spec) w M p (o + ll + 22) lq
      (fun c => FramePre w enc (.cons x ρ) ((dst + 3) :: offs) hb (dst + 4) (room - 4)
        (tq (.cons x ρ)) c ∧ exprFitsW w enc q (.cons x ρ))
      (fun c c' => c' = gQ x c ∧ c'.queries = c.queries ∧
        FrameDiscipline w enc .bool hb (dst + 4) (room - 4) (tq (.cons x ρ)) c
          (q.eval (.cons x ρ)) c')
      (tq (.cons x ρ)) (fun c => pure (some (gQ x c))))
    (hpc₀ : c₀.pc = o) :
    TouchedBelow ceil c₀
      (searchG K dst ((o + ll) + 22) ((o + ll) + 22 + (lq + 26 + 1)) ((l.eval ρ).take K)
        (fun y => execs (postB dst) ∘ gQ y.1) (gL c₀)) := by
  set L := l.eval ρ
  set Ls := L.take K
  set tq' : t.denote → Nat := fun x => tq (.cons x ρ)
  set P : t.denote → Bool := fun x => q.eval (.cons x ρ)
  obtain ⟨hK, hfl, hfq⟩ := hfit₀
  have hPreL : FramePre w enc ρ offs hb (dst + 1) (room - 1) (tl ρ) c₀ :=
    FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) hpre₀
      (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by omega)
  have htL : TouchedBelow ceil c₀ (gL c₀) :=
    (Basic.touchedBelow_of_det hgL (hl.2 ρ hb (spec := spec)) hpc₀ ⟨hPreL, hfl⟩).mono (by omega)
  obtain ⟨⟨_, -, hqL, hdL⟩, -⟩ := hgL.post c₀ ⟨hpc₀, hPreL, hfl⟩ (gL c₀) (by simp)
  set c₁ := gL c₀
  have hmL : Mid dst room (tl ρ) c₀ c₁ :=
    (Mid.ofDisc hdL).widen (dst := dst) (room := room) (by omega) (by omega)
  have hmL_fp : c₁.data.regs regFp = c₀.data.regs regFp := hmL.1
  have hmL_hp_lo : c₀.data.regs regHp ≤ c₁.data.regs regHp := hmL.2.1
  have hmL_hp_hi : c₁.data.regs regHp ≤ c₀.data.regs regHp + tl ρ := hmL.2.2.1
  have hF1 : FramePre w enc ρ offs hb dst room (searchT tq' Ls) c₁ :=
    FramePre.mono_head (pre_of_mid hpre₀ hmL (by omega) le_rfl le_rfl) (by omega)
  have hrL := disc_repr hdL
  have hctx : SCtx w enc ρ offs t hb dst room K (searchT tq' Ls) c₁ L Ls tq' :=
    ⟨hroom, hF1, hrL, hK, rfl, by unfold searchT; omega⟩
  have hval : ∀ x ∈ Ls, ValFitsW w enc t x :=
    fun x hx => (exprFitsW_val w enc l ρ hpre₀.2.2.2.2.2.2 hfl).2 x (List.mem_of_mem_take hx)
  have hrL_b := Basic.repr_list_bounds hrL
  have hdr_hi : c₁.data.mem (c₁.data.regs regFp + (dst + 1)) + 2 ≤ c₁.data.regs regHp :=
    hrL_b.2.2.1
  have hb_pos : 0 < ceil := by unfold searchT at hceil; omega
  have hlen_eq : Ls.length = K - (K - c₁.data.mem (c₁.data.mem (c₁.data.regs regFp + (dst + 1)))) := by
    rw [hrL_b.2.2.2.1]; simp only [Ls, List.length_take]; omega
  have htE : TouchedBelow ceil c₁ (execs (entryB K dst) c₁) := by
    refine execs_touchedBelow (entryB_instrsTouchedBelow K dst ceil ?_ ?_ ?_)
    · have := framePre_win_lt_hp hF1 (j := 3) (by omega); unfold searchT at hceil; omega
    · unfold searchT at hceil; omega
    · refine mask_addr_lt hb_pos (fun hn => ?_)
      have h0L : 0 < L.length := by rw [← hlen_eq] at hn; simp only [Ls, List.length_take] at hn; omega
      have hc0 := (hrL_b.2.2.2.2 0 h0L).2.1
      simp only [cellPtr] at hc0
      unfold searchT at hceil; omega
  obtain ⟨_, hst0, _, _⟩ := search_entry P tq' hctx
  simp only [searchG]
  cases hz : Ls.zipIdx with
  | nil =>
    exact htL.trans (TouchedBelow.goto_right.2 htE)
  | cons y ys =>
    obtain ⟨_, hy0, -⟩ := drop_zipIdx (k := 0) (by simpa using hz)
    have hy2 : y.2 = 0 := congrArg Prod.snd hy0
    let oB := (o + ll) + 22
    let E := (o + ll) + 22 + (lq + 26 + 1)
    let Gstep : t.denote × Nat → RAMCfg numRegs → RAMCfg numRegs :=
      fun y' => execs (postB dst) ∘ gQ y'.1
    let Inv : t.denote × Nat → List (t.denote × Nat) → RAMCfg numRegs → Prop := fun y' ys' c =>
      Ls.zipIdx.drop y'.2 = y' :: ys' ∧ SearchSt w enc t hb dst room c₁ Ls P tq' y'.2 c
    have hstep_tch : ∀ (y' : t.denote × Nat) (ys' : List (t.denote × Nat)) (c : RAMCfg numRegs),
        c.pc = oB → Inv y' ys' c →
        TouchedBelow ceil c (Gstep y' c) ∧
          Ls.zipIdx.drop (y'.2 + 1) = ys' ∧ y'.2 < Ls.length ∧
          SearchSt w enc t hb dst room c₁ Ls P tq' (y'.2 + 1) (Gstep y' c) := by
      intro y' ys' c hpc hI
      obtain ⟨hk, hy, hdrop⟩ := drop_zipIdx hI.1
      have hy1 : y'.1 = Ls[y'.2] := congrArg Prod.fst hy
      have hPreQ : FramePre w enc (.cons y'.1 ρ) ((dst + 3) :: offs) hb (dst + 4) (room - 4)
          (tq' y'.1) c ∧ exprFitsW w enc q (.cons y'.1 ρ) := by
        rw [hy1]
        exact ⟨search_pre hctx hval hI.2 hk, hfq _ (List.getElem_mem hk)⟩
      have hpc' : c.pc = o + ll + 22 := by simpa [oB, Nat.add_assoc] using hpc
      have htQ0 := Basic.touchedBelow_of_det (hgQ y'.1)
        (hq.2 (.cons y'.1 ρ) hb (spec := spec)) hpc' hPreQ
      have hsk : preT tq' Ls (y'.2 + 1) ≤ (Ls.map (fun x => tq' x + 27)).sum :=
        preT_le tq' Ls (y'.2 + 1)
      rw [preT_succ tq' Ls y'.2 hk] at hsk
      have hI_fp : c.data.regs regFp = c₁.data.regs regFp := hI.2.2.1.1
      have hI_hp_lo : c₁.data.regs regHp ≤ c.data.regs regHp := hI.2.2.1.2.1
      have hhp_c : c.data.regs regHp ≤ c₁.data.regs regHp + preT tq' Ls y'.2 := hI.2.2.1.2.2.1
      have hF1_win : c₁.data.regs regFp + dst + room ≤ hb := hF1.2.2.2.1
      have htQ : TouchedBelow ceil c (gQ y'.1 c) := by
        refine htQ0.mono ?_
        have h1 : tq (.cons y'.1 ρ) = tq' Ls[y'.2] := by rw [hy1]
        unfold searchT at hceil; omega
      obtain ⟨⟨_, -, hqQ, hdQ⟩, -⟩ := (hgQ y'.1).post c ⟨hpc', hPreQ⟩ (gQ y'.1 c) (by simp)
      obtain ⟨_, hst', _, _⟩ := search_step' hctx hI.2 hk hy1 hqQ hdQ
      set cQ := gQ y'.1 c
      have hmdQ : Mid dst room (tq' y'.1) c cQ :=
        (Mid.ofDisc hdQ).widen (dst := dst) (room := room) (by omega) (by omega)
      have hkeep : ∀ j, j < 4 → cQ.data.mem (cQ.data.regs regFp + (dst + j)) =
          c.data.mem (c.data.regs regFp + (dst + j)) := by
        intro j hj
        rw [hmdQ.1]
        exact hdQ.2.2.2.2 _ (by have := hF1.2.2.2.2.1; omega) (Or.inl (by omega))
      have hag1 : Prims.AgreeOn hb (c₁.data.regs regHp) c₁.data.mem cQ.data.mem := by
        intro a ha1 ha2
        rw [hdQ.2.2.2.2 a (by omega) (Or.inr (by have := hmdQ.1; omega))]
        exact hI.2.2.1.2.2.2 a ha2 (Or.inr (by omega))
      have hkL : y'.2 < L.length := by simp only [Ls, List.length_take] at hk; omega
      have hcur_eq : cQ.data.mem (cQ.data.regs regFp + (dst + 1)) =
          cellPtr c₁.data.mem (c₁.data.mem (c₁.data.mem (c₁.data.regs regFp + (dst + 1)) + 1)) y'.2 := by
        rw [hkeep 1 (by omega), hI.2.2.2.2.1]; rfl
      have hn_eq : cQ.data.mem (cQ.data.regs regFp + (dst + 2)) = Ls.length - y'.2 := by
        rw [hkeep 2 (by omega), hI.2.2.2.2.2.1]
      have hcell_k := hrL_b.2.2.2.2 y'.2 hkL
      have hcell_k_hi :
          cellPtr c₁.data.mem (c₁.data.mem (c₁.data.mem (c₁.data.regs regFp + (dst + 1)) + 1)) y'.2 + 2 ≤
            c₁.data.regs regHp := hcell_k.2.1
      have htP : TouchedBelow ceil cQ (execs (postB dst) cQ) := by
        refine execs_touchedBelow (postB_instrsTouchedBelow dst ceil ?_ ?_ ?_)
        · rw [hmdQ.1, hI_fp]
          have := framePre_win_lt_hp hF1 (j := 4) (by omega); unfold searchT at hceil; omega
        · rw [hcur_eq]; unfold searchT at hceil; omega
        · rw [hn_eq, hcur_eq]
          refine mask_addr_lt hb_pos (fun hn' => ?_)
          have hk1 : y'.2 + 1 < Ls.length := by omega
          have hk1L : y'.2 + 1 < L.length := by simp only [Ls, List.length_take] at hk1; omega
          have hcell_k1 := (hrL_b.2.2.2.2 (y'.2 + 1) hk1L).2.1
          rw [Prims.cellPtr_succ] at hcell_k1
          rw [hag1 _ (by have := hcell_k.1; omega) (by omega)]
          unfold searchT at hceil; omega
      exact ⟨htQ.trans htP, hdrop, hk, hst'⟩
    have hdwT := dwFn_touchedBelow (r := numRegs) (α := t.denote × Nat) oB E Gstep Inv ceil
      (fun y' c hpc hI => (hstep_tch y' [] c hpc hI).1)
      (fun y' z zs c hpc hI => by
        obtain ⟨ht, hdrop, _, hst'⟩ := hstep_tch y' (z :: zs) c hpc hI
        obtain ⟨_, hz', -⟩ := drop_zipIdx hdrop
        have hz2 : z.2 = y'.2 + 1 := congrArg Prod.snd hz'
        refine ⟨?_, ht⟩
        show Ls.zipIdx.drop z.2 = z :: zs ∧ SearchSt w enc t hb dst room c₁ Ls P tq' z.2 _
        rw [hz2]; exact ⟨hdrop, hst'⟩)
      ys y (goto (execs (entryB K dst) c₁) oB) rfl
      (by
        show Ls.zipIdx.drop y.2 = y :: ys ∧ SearchSt w enc t hb dst room c₁ Ls P tq' y.2 _
        rw [hy2]; exact ⟨by simpa using hz, hst0⟩)
    exact htL.trans (htE.trans (TouchedBelow.goto_left.1 hdwT))

theorem ExprTouched_findB {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (q : Expr O (t :: Γ) .bool) (offs : Slots) (dst room o ll lq : Nat)
    (tl : Env Γ → Nat) (tq : Env (t :: Γ) → Nat) (hroom : 5 ≤ room)
    (hl : ExprOKT w M enc p o ll l offs (dst + 1) (room - 1) tl)
    (hq : ExprOKT w M enc p (o + ll + 22) lq q ((dst + 3) :: offs) (dst + 4) (room - 4) tq)
    (hE : BlockAt p (o + ll) (entryB K dst))
    (hbr0 : p[o + ll + 21]? = some (.branch (.lt r10 r11) (o + ll + lq + 49)))
    (hpost : BlockAt p (o + ll + 22 + lq) (postB dst))
    (hbr1 : p[o + ll + lq + 48]? = some (.branch (.lt r11 r10) (o + ll + 22))) :
    ExprTouched w M enc p o (ll + lq + 49) (.findB K l q) offs dst room
      (fun ρ => tl ρ + searchT (fun x => tq (.cons x ρ)) ((l.eval ρ).take K)) := by
  intro ρ hb ι spec _ _
  obtain ⟨g, hg⟩ := search_core (spec := spec) K l q ρ offs hb dst room o ll lq
    (tl ρ + searchT (fun x => tq (.cons x ρ)) ((l.eval ρ).take K)) tl tq hroom hl.1 hq.1
    hE hbr0 hpost hbr1 le_rfl
  refine blockTouched_of_det hg (fun c hpc ⟨hpre, hfit⟩ => ?_)
  obtain ⟨gL, hgL⟩ := hl.1 ρ hb (spec := spec)
  choose gQ hgQ using fun x : t.denote => hq.1 (.cons x ρ) hb (spec := spec)
  -- `g c` equals the explicit `searchG` model by determinism of `search_core` vs `hl.1`/`hq.1`!
  -- Wait: `search_core` constructs `g` from `(hl.1 ρ hb).choose` and `(hq.1 ...).choose`; let's
  -- check equality via `BlockSpec.run`!
  set c_out := searchG K dst ((o + ll) + 22) ((o + ll) + 22 + (lq + 26 + 1)) ((l.eval ρ).take K)
    (fun y => execs (postB dst) ∘ gQ y.1) (gL c)
  -- Both `g c` and `c_out` are the unique `some` output of `runIn` at `T = c.time + ...`:
  have hT_eq : g c = c_out := by
    -- Re-run `search_tail` directly to see `runIn` produces `c_out`:
    have hL' := hgL.mono
      (Pre' := fun c' => c'.pc = o ∧
        (FramePre w enc ρ offs hb dst room
          (tl ρ + searchT (fun x => tq (.cons x ρ)) ((l.eval ρ).take K)) c' ∧
          exprFitsW w enc (.findB K l q) ρ))
      (fun c' h => ⟨h.1, FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1)
        h.2.1 (Mid.refl dst room c') (Nat.zero_le _) (by omega) (by omega)) (by omega), h.2.2.2.1⟩)
      (fun _ _ _ h => h) le_rfl
    have hbr0' : p[(o + ll) + 21]? =
        some (.branch (.lt r10 r11) ((o + ll) + 22 + (lq + 26 + 1))) := by
      convert hbr0 using 3; omega
    have hbr1' : p[(o + ll) + 22 + (lq + 26)]? =
        some (.branch (.lt r11 r10) ((o + ll) + 22)) := by
      convert hbr1 using 2; omega
    have hTail : BlockSpec (spec := spec) w M p (o + ll) (lq + 49)
        (fun c₁ => SCtx w enc ρ offs t hb dst room K
            (searchT (fun x => tq (.cons x ρ)) ((l.eval ρ).take K))
            c₁ (l.eval ρ) ((l.eval ρ).take K) (fun x => tq (.cons x ρ)) ∧
          (∀ x ∈ (l.eval ρ).take K, ValFitsW w enc t x) ∧
          (∀ x ∈ (l.eval ρ).take K, exprFitsW w enc q (.cons x ρ)))
        (fun c₁ c' => c' = searchG K dst ((o + ll) + 22) ((o + ll) + 22 + (lq + 26 + 1))
          ((l.eval ρ).take K) (fun y => execs (postB dst) ∘ gQ y.1) c₁ ∧ True)
        (searchT (fun x => tq (.cons x ρ)) ((l.eval ρ).take K))
        (fun c₁ => pure (some (searchG K dst ((o + ll) + 22) ((o + ll) + 22 + (lq + 26 + 1))
          ((l.eval ρ).take K) (fun y => execs (postB dst) ∘ gQ y.1) c₁))) := by
      refine Templates.ListLoops.blockSpec_pointwise (fun c₁ _ hp1 => ?_)
      exact (Templates.ListSearch.search_tail q ρ offs hb dst room K _ (l.eval ρ) ((l.eval ρ).take K)
        (fun x => tq (.cons x ρ)) (o + ll) lq gQ hgQ hE hbr0' hpost hbr1' c₁
        hp1.1 hp1.2.1 hp1.2.2).mono (fun _ h => h)
        (by rintro _ _ ⟨-, rfl⟩ ⟨hpc', h1, _⟩; exact ⟨hpc', h1, trivial⟩) le_rfl
    have hall := Compose.seq_det hL' hTail (fun c' _ hP hqL => by
      obtain ⟨hF, hK, hfl, hfq⟩ := hP
      have hmL : Mid dst room (tl ρ) c' (gL c') :=
        (Mid.ofDisc hqL.2).widen (dst := dst) (room := room) (by omega) (by omega)
      have hF1 : FramePre w enc ρ offs hb dst room
          (searchT (fun x => tq (.cons x ρ)) ((l.eval ρ).take K)) (gL c') :=
        FramePre.mono_head (pre_of_mid hF hmL (by omega) le_rfl le_rfl) (by omega)
      have hvL := exprFitsW_val w enc l ρ hF.2.2.2.2.2.2 hfl
      exact ⟨⟨hroom, hF1, disc_repr hqL.2, hK, rfl, by unfold searchT; omega⟩,
        fun x hx => hvL.2 x (List.mem_of_mem_take hx), hfq⟩)
    rw [show ll + (lq + 49) = ll + lq + 49 by omega] at hall
    have r1 := hg.run c ⟨hpc, hpre, hfit⟩ _ le_rfl
    have r2 := hall.run c ⟨hpc, hpre, hfit⟩ _ le_rfl
    have heq := r1.symm.trans r2
    simpa [c_out] using heq
  rw [hT_eq]
  exact searchCore_touchedBelow K l q ρ offs hb dst room o ll lq _ tl tq hroom hl hq c hpre hfit
    le_rfl gL hgL gQ hgQ hpc

theorem ExprOKT_findB {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (q : Expr O (t :: Γ) .bool) (offs : Slots) (dst room o ll lq : Nat)
    (tl : Env Γ → Nat) (tq : Env (t :: Γ) → Nat) (hroom : 5 ≤ room)
    (hl : ExprOKT w M enc p o ll l offs (dst + 1) (room - 1) tl)
    (hq : ExprOKT w M enc p (o + ll + 22) lq q ((dst + 3) :: offs) (dst + 4) (room - 4) tq)
    (hE : BlockAt p (o + ll) (entryB K dst))
    (hbr0 : p[o + ll + 21]? = some (.branch (.lt r10 r11) (o + ll + lq + 49)))
    (hpost : BlockAt p (o + ll + 22 + lq) (postB dst))
    (hbr1 : p[o + ll + lq + 48]? = some (.branch (.lt r11 r10) (o + ll + 22))) :
    ExprOKT w M enc p o (ll + lq + 49) (.findB K l q) offs dst room
      (fun ρ => tl ρ + searchT (fun x => tq (.cons x ρ)) ((l.eval ρ).take K)) :=
  ⟨ExprOK_findB K l q offs dst room o ll lq tl tq hroom hl.1 hq.1 hE hbr0 hpost hbr1,
    ExprTouched_findB K l q offs dst room o ll lq tl tq hroom hl hq hE hbr0 hpost hbr1⟩

theorem ExprTouched_anyB {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (q : Expr O (t :: Γ) .bool) (offs : Slots) (dst room o ll lq : Nat)
    (tl : Env Γ → Nat) (tq : Env (t :: Γ) → Nat) (hroom : 5 ≤ room)
    (hl : ExprOKT w M enc p o ll l offs (dst + 1) (room - 1) tl)
    (hq : ExprOKT w M enc p (o + ll + 22) lq q ((dst + 3) :: offs) (dst + 4) (room - 4) tq)
    (hE : BlockAt p (o + ll) (entryB K dst))
    (hbr0 : p[o + ll + 21]? = some (.branch (.lt r10 r11) (o + ll + lq + 49)))
    (hpost : BlockAt p (o + ll + 22 + lq) (postB dst))
    (hbr1 : p[o + ll + lq + 48]? = some (.branch (.lt r11 r10) (o + ll + 22)))
    (hExit : BlockAt p (o + ll + lq + 49) (anyExit dst)) :
    ExprTouched w M enc p o (ll + lq + 52) (.anyB K l q) offs dst room
      (fun ρ => tl ρ + searchT (fun x => tq (.cons x ρ)) ((l.eval ρ).take K) + 3) := by
  intro ρ hb ι spec _ _
  set T := tl ρ + searchT (fun x => tq (.cons x ρ)) ((l.eval ρ).take K) + 3
  obtain ⟨gC, hgC⟩ := search_core (spec := spec) K l q ρ offs hb dst room o ll lq T tl tq hroom
    hl.1 hq.1 hE hbr0 hpost hbr1 (by omega)
  have hFT := ExprTouched_findB K l q offs dst room o ll lq tl tq hroom hl hq hE hbr0 hpost hbr1
    ρ hb (spec := spec)
  have hEx : BlockAt p (o + (ll + lq + 49)) (anyExit dst) := by convert hExit using 1; omega
  have hS := Compose.straight_det (spec := spec) (w := w) (M := M) (anyExit dst) hEx
  simp only [anyExit_length] at hS
  have hall := Compose.seq_det hgC hS
    (fun c _ hP _ => Templates.ListSearch.anyExit_safe dst _ (Templates.Scalar.fits_one hP.1))
  rw [show ll + lq + 49 + 3 = ll + lq + 52 by omega] at hall
  refine blockTouched_of_det hall (fun c hpc ⟨hpre, hfit⟩ => ?_)
  have hFT' : BlockTouched (spec := spec) w M p o (ll + lq + 49)
      (fun c' => FramePre w enc ρ offs hb dst room T c' ∧ exprFitsW w enc (.findB K l q) ρ)
      (fun c' => c'.data.regs regHp + T) :=
    hFT.mono
      (fun c' _ hc => ⟨FramePre.mono_head hc.1 (by dsimp only [T]; omega), hc.2⟩)
      (fun c' _ _ => by dsimp only [T]; omega)
  have ht1 : TouchedBelow (c.data.regs regHp + T) c (gC c) :=
    Basic.touchedBelow_of_det hgC hFT' hpc ⟨hpre, hfit⟩
  obtain ⟨⟨_, -, _, hmC, _, hr2C⟩, -⟩ := hgC.post c ⟨hpc, hpre, hfit⟩ (gC c) (by simp)
  have ht2 : TouchedBelow (c.data.regs regHp + T) (gC c) (execs (anyExit dst) (gC c)) :=
    execs_touchedBelow (anyExit_instrsTouchedBelow dst _
      (by rw [hr2C]; have := framePre_win_lt_hp hpre (j := 0) (by omega); omega))
  exact ht1.trans ht2

theorem ExprOKT_anyB {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (q : Expr O (t :: Γ) .bool) (offs : Slots) (dst room o ll lq : Nat)
    (tl : Env Γ → Nat) (tq : Env (t :: Γ) → Nat) (hroom : 5 ≤ room)
    (hl : ExprOKT w M enc p o ll l offs (dst + 1) (room - 1) tl)
    (hq : ExprOKT w M enc p (o + ll + 22) lq q ((dst + 3) :: offs) (dst + 4) (room - 4) tq)
    (hE : BlockAt p (o + ll) (entryB K dst))
    (hbr0 : p[o + ll + 21]? = some (.branch (.lt r10 r11) (o + ll + lq + 49)))
    (hpost : BlockAt p (o + ll + 22 + lq) (postB dst))
    (hbr1 : p[o + ll + lq + 48]? = some (.branch (.lt r11 r10) (o + ll + 22)))
    (hExit : BlockAt p (o + ll + lq + 49) (anyExit dst)) :
    ExprOKT w M enc p o (ll + lq + 52) (.anyB K l q) offs dst room
      (fun ρ => tl ρ + searchT (fun x => tq (.cons x ρ)) ((l.eval ρ).take K) + 3) :=
  ⟨ExprOK_anyB K l q offs dst room o ll lq tl tq hroom hl.1 hq.1 hE hbr0 hpost hbr1 hExit,
    ExprTouched_anyB K l q offs dst room o ll lq tl tq hroom hl hq hE hbr0 hpost hbr1 hExit⟩

theorem gen_findB_OKT {B : Nat} {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (q : Expr O (t :: Γ) .bool) {gl gq : Gen} {ll rl lq rq : Nat}
    {Xl : Env Γ → Nat} {Xq : Env (t :: Γ) → Nat}
    (hl : GenOKT w M enc B gl ll rl Xl l) (hq : GenOKT w M enc B gq lq rq Xq q) (hB27 : 27 ≤ B) :
    GenOKT w M enc B (codeFindB K gl ll gq lq) (findBLen K ll lq) (findBReq K rl rq)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.findB K l q) := by
  obtain ⟨hlL, tL, hbL, okL⟩ := hl
  obtain ⟨hlQ, tQ, hbQ, okQ⟩ := hq
  refine ⟨codeFindB_length K hlL hlQ,
    fun ρ => tL ρ + searchT (fun x => tQ (.cons x ρ)) ((l.eval ρ).take K),
    fun ρ => ?_, ?_⟩
  · simp only [searchT, Expr.cost]
    have h1 := Templates.ListSearch.searchT_cost_le K 22 l q hbL hbQ hB27 (by omega) ρ
    omega
  intro prog offs dst room o hr hblk
  simp only [findBReq] at hr
  obtain ⟨bL, bE, bbr0, bQ, bP, bbr1⟩ := codeFindB_pieces hlL hlQ hblk
  exact ExprOKT_findB K l q offs dst room o ll lq tL tQ (by omega)
    (okL prog offs (dst + 1) (room - 1) o (by omega) bL)
    (okQ prog ((dst + 3) :: offs) (dst + 4) (room - 4) (o + ll + 22) (by omega) bQ)
    bE bbr0 bP bbr1

theorem gen_anyB_OKT {B : Nat} {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (q : Expr O (t :: Γ) .bool) {gl gq : Gen} {ll rl lq rq : Nat}
    {Xl : Env Γ → Nat} {Xq : Env (t :: Γ) → Nat}
    (hl : GenOKT w M enc B gl ll rl Xl l) (hq : GenOKT w M enc B gq lq rq Xq q) (hB27 : 27 ≤ B) :
    GenOKT w M enc B (codeAnyB K gl ll gq lq) (anyBLen K ll lq) (anyBReq K rl rq)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ))) (Expr.anyB K l q) := by
  obtain ⟨hlL, tL, hbL, okL⟩ := hl
  obtain ⟨hlQ, tQ, hbQ, okQ⟩ := hq
  refine ⟨fun offs dst o => by
      simp only [codeAnyB, anyBLen, List.length_append, codeFindB_length K hlL hlQ, anyExit_length],
    fun ρ => tL ρ + searchT (fun x => tQ (.cons x ρ)) ((l.eval ρ).take K) + 3,
    fun ρ => ?_, ?_⟩
  · simp only [searchT, Expr.cost]
    have h1 := Templates.ListSearch.searchT_cost_le K 25 l q hbL hbQ hB27 (by omega) ρ
    omega
  intro prog offs dst room o hr hblk
  simp only [anyBReq] at hr
  simp only [codeAnyB] at hblk
  obtain ⟨bL, bE, bbr0, bQ, bP, bbr1⟩ := codeFindB_pieces hlL hlQ hblk.left
  have bExit := blockAt_cast (o + ll + lq + 49) hblk.right
    (by rw [codeFindB_length K hlL hlQ]; omega)
  exact ExprOKT_anyB K l q offs dst room o ll lq tL tQ (by omega)
    (okL prog offs (dst + 1) (room - 1) o (by omega) bL)
    (okQ prog ((dst + 3) :: offs) (dst + 4) (room - 4) (o + ll + 22) (by omega) bQ)
    bE bbr0 bP bbr1 bExit

/-- **`ExtOKOnT (fun _ => False)` for `loopBase O`** at `28 ≤ B`. -/
theorem loopBase_extOKOnT {B : Nat} (hB : 28 ≤ B) :
    ExtOKOnT (fun _ => False) w M enc B (loopBase O) :=
  loopBase_extOKOnT_of_search hB
    (fun K l q _ _ _ _ _ _ _ _ hl hq => gen_findB_OKT K l q hl hq (by omega))
    (fun K l q _ _ _ _ _ _ _ _ hl hq => gen_anyB_OKT K l q hl hq (by omega))

/-- **`ExtOKOnT t.Covers` for `inlineE t`** (`withInlineE (loopBase O) t`) at `28 ≤ B`, from any
`InlineTbl.OKT w enc B t`. -/
theorem inlineE_extOKOnT {B : Nat} (t : InlineTbl O) (ht : InlineTbl.OKT w enc B t)
    (hB : 28 ≤ B) :
    ExtOKOnT t.Covers w M enc B (inlineE t) :=
  extOKOnT_withInlineE_covers (loopBase O) t (loopBase_extOKOnT hB) ht

end ListSearchTouched

/-! ## 2. `Compile.CompLoops` (`findM`, `anyM`) and `asmExtOKCHaltOn` -/

section CompLoopsFindAny

@[simp] theorem loopPre_isSimpleAll (K dst : Nat) : isSimpleAll (loopPre K dst) = true := rfl

@[simp] theorem loopPost_isSimpleAll (isFind : Bool) (dst : Nat) :
    isSimpleAll (loopPost isFind dst) = true := by
  cases isFind <;> rfl

theorem loopPre_instrsTouchedBelow (K dst B : Nat) {c : RAMCfg numRegs}
    (hd4 : c.data.regs regFp + (dst + 4) < B)
    (hhdr : c.data.mem (c.data.regs regFp + (dst + 1)) + 1 < B)
    (hm : ((K - (K - c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1))))) /
        (K - (K - c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)))))) *
        c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + 1) < B) :
    InstrsTouchedBelow B (loopPre K dst) c := by
  simp +decide only [loopPre, loopPreA, loopPreB, List.cons_append, List.nil_append,
    rA, rOne, rC, rN, rT, rX, rRs, rKr, rH, rS3, regFp, InstrsTouchedBelow, InstrTouchedBelow,
    exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true, ite_false, true_and,
    and_true] at hd4 hhdr hm ⊢
  simp only [Nat.add_assoc] at hd4 hhdr hm ⊢
  refine ⟨by omega, by omega, hhdr, hm, by omega, by omega, by omega, by omega⟩

theorem loopPost_instrsTouchedBelow (isFind : Bool) (dst B : Nat) {c : RAMCfg numRegs}
    (hd5 : c.data.regs regFp + (dst + 5) < B)
    (hcur : c.data.mem (c.data.regs regFp + (dst + 3)) + 1 < B)
    (hm : (((c.data.mem (c.data.regs regFp + (dst + 2)) - 1) *
          (1 - c.data.mem (c.data.regs regFp + (dst + 5)))) /
        ((c.data.mem (c.data.regs regFp + (dst + 2)) - 1) *
          (1 - c.data.mem (c.data.regs regFp + (dst + 5))))) *
        c.data.mem (c.data.mem (c.data.regs regFp + (dst + 3)) + 1) < B) :
    InstrsTouchedBelow B (loopPost isFind dst) c := by
  cases isFind <;>
    · simp +decide only [loopPost, loopPostA1, loopPostA2, loopPostB, List.cons_append,
        List.nil_append, rA, rOne, rBf, rC, rN, rT, rX, rRs, rH, rS3, rS4, regFp,
        InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, set_mem,
        Function.update_apply, ite_true, ite_false, true_and, and_true] at hd5 hcur hm ⊢
      refine ⟨by omega, by omega, ?_, ?_, ?_, by omega, by omega, by omega, by omega⟩
      · omega
      · simpa [Nat.add_assoc] using hcur
      · simpa [Nat.add_assoc] using hm

section LoopMTemplate

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
  {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
  {p : RAMProgram numRegs}

theorem loopM_blockHaltTouchedWhere {Γ : List (Ty S)} {t : Ty S} (isFind : Bool)
    (K : Nat) (l : Expr O Γ (.list t)) (q : Comp O I (t :: Γ) .bool)
    (offs : Slots) (dst room o ll lp : Nat)
    (tl : Env Γ → Nat) (tq : Env (t :: Γ) → Nat) (hroom : 6 ≤ room)
    (hL : ExprOKT w M enc p o ll l offs (dst + 1) (room - 1) tl)
    (hpre : BlockAt p (o + ll) (loopPre K dst))
    (hbr : p[o + (ll + 21)]? = some (.branch (.lt rN rOne) (o + (ll + 21) + (lp + 24) + 2)))
    (hQ : CompOKGHT P w M enc A p (o + (ll + 21) + 1) lp q ((dst + 4) :: offs) (dst + 5)
      (room - 5) tq)
    (hpost : BlockAt p (o + (ll + 21) + 1 + lp) (loopPost isFind dst))
    (hjmp : p[o + (ll + 21) + (lp + 24) + 1]? = some (.jump (o + (ll + 21))))
    (ρ : Env Γ) (hb : Nat) :
    let Td := tl ρ + 22 + loopX K (l.eval ρ) (fun x => tq (.cons x ρ) + 26)
    BlockHaltTouchedWhere (spec := wireSpec I) P w M p o (ll + lp + 47)
      (fun c => FramePre w enc ρ offs hb dst room Td c ∧
        (Fits w K ∧ exprFitsW w enc l ρ ∧
          ∀ x ∈ (l.eval ρ).take K, compFitsW w enc A q (.cons x ρ)))
      (fun c => c.data.regs regHp + Td) := by
  dsimp only
  let Td := tl ρ + 22 + loopX K (l.eval ρ) (fun x => tq (.cons x ρ) + 26)
  let Lt := (l.eval ρ).take K
  let tp0 : t.denote → Nat := fun x => tq (.cons x ρ)
  let f : t.denote → OracleComp (unifSpec + wireSpec I) Bool := fun x => wireEval q (.cons x ρ)
  let oL := o + (ll + 21)
  let lb := lp + 24
  intro Td_run c₀ res ⟨hpc₀, hP0, hK, hfl, hfq⟩ hres
  set B0 := c₀.data.regs regHp + Td
  have hb_pos : 0 < B0 := by have := hP0.2.2.1; have := hP0.2.2.2.2.1; omega
  have hTd_sum : tl ρ + (Lt.map tp0).sum ≤ Td := by
    have := CompLoops.sum_map_le_add tp0 26 Lt
    dsimp only [Td, Lt, loopX, tp0, Ty.denote] at this ⊢; omega
  have hKLt : Lt.length ≤ K := by simp [Lt]
  have hvLt : ∀ x ∈ Lt, ValFitsW w enc t x :=
    fun x hx => (exprFitsW_val w enc l ρ hP0.2.2.2.2.2.2 hfl).2 x (List.mem_of_mem_take hx)
  obtain ⟨gL, hgL⟩ := hL.1 ρ hb (spec := wireSpec I)
  choose Fq hQ' using fun x : t.denote => hQ.1 (.cons x ρ) hb
  have hJq := fun x => (hQ' x).2
  -- 1. Prefix `l` + `loopPre`
  have hPre_l : FramePre w enc ρ offs hb (dst + 1) (room - 1) (tl ρ) c₀ :=
    FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) hP0
      (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by omega)
  have hLEx : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p o ll
      (fun c => c = c₀) (fun _ => B0) :=
    (blockExitsHaltTouchedWhere_of_det hgL (hL.2 ρ hb (spec := wireSpec I))
      (fun _ _ h => h)).mono (fun _ _ h => by subst h; exact ⟨hPre_l, hfl⟩)
      (fun _ _ h => by subst h; simp only [B0]; omega)
  let PreLoop1 : RAMCfg numRegs → Prop := fun c₁ =>
    c₁ = gL c₀ ∧ FrameDiscipline w enc (.list t) hb (dst + 1) (room - 1) (tl ρ) c₀ (l.eval ρ) c₁
  have hPreEx : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (o + ll) 21 PreLoop1
      (fun _ => B0) := by
    simpa only [loopPre_length] using
      simple_blockExitsHaltTouchedWhere (P := P) (w := w) (M := M) (p := p) (loopPre K dst) hpre
        (loopPre_isSimpleAll K dst) (fun c₁ _ ⟨_, hdL⟩ => by
          have hmL := (Mid.ofDisc hdL).widen (dst := dst) (room := room) (by omega) (by omega)
          have hrL := disc_repr hdL
          have hch0 : Chain w enc hb (c₁.data.regs regHp) c₁.data.mem
              (c₁.data.mem (c₁.data.mem (c₁.data.regs regFp + (dst + 1)) + 1)) Lt :=
            CompLoops.Chain.take K (CompLoops.Chain.of_repr_list hrL)
          have hn0' : K - (K - c₁.data.mem (c₁.data.mem (c₁.data.regs regFp + (dst + 1)))) =
              Lt.length := by
            rw [hrL.2.2.2.1]; simp only [Lt, List.length_take]; omega
          refine loopPre_instrsTouchedBelow K dst B0 ?_ ?_ ?_
          · rw [hmL.1]; have := framePre_win_lt_hp hP0 (j := 4) (by omega); simp only [B0]; omega
          · have := hrL.2.2.1; have := hmL.2.2.1; simp only [B0]; omega
          · refine mask_addr_lt hb_pos (fun hn0_pos => ?_)
            have hLk_pos : 0 < Lt.length := by rw [← hn0']; exact hn0_pos
            rcases hLk : Lt with _ | ⟨x, xs⟩
            · simp [hLk] at hLk_pos
            · rw [hLk] at hch0
              have := hch0.2.1; have := hmL.2.2.1; simp only [B0]; omega)
  -- 2. Loop `[oL, oL + (lb + 2))` via `blockExitsHaltTouchedWhere_loop`
  let Inv := LoopMInv w enc A isFind f Lt tp0 hb dst room (tl ρ) c₀
  have hBodySpec := loopM_body isFind K q ρ offs Lt tp0 hroom hTd_sum hK hKLt hP0 hvLt hfq hJq hpost
  have hBodyTch : ∀ k s, BlockHaltTouchedWhere (spec := wireSpec I) P w M p (oL + 1) lb
      (fun c => Inv (k + 1) s c ∧ condHolds c (.lt rN rOne) = false) (fun _ => B0) := by
    intro k s
    rcases s with ⟨xs, r⟩
    rcases r with _ | a
    · rcases xs with _ | ⟨x, xs'⟩
      · intro _ c _ ⟨_, hI, _⟩ _; exfalso; have := hI.1; simp at this
      · let PreB0 : RAMCfg numRegs → Prop := fun c =>
          Inv (k + 1) (x :: xs', none) c ∧ condHolds c (.lt rN rOne) = false
        have hx_mem : ∀ c, PreB0 c → x ∈ Lt := fun c h => by
          obtain ⟨x', xs'', he, hx, _⟩ := loopM_bodyIn h.1 h.2
          simp only [Prod.mk.injEq, List.cons.injEq] at he
          obtain ⟨⟨rfl, _⟩, -⟩ := he; exact hx
        have hPreQ : ∀ c, PreB0 c →
            FramePre w enc (.cons x ρ) ((dst + 4) :: offs) hb (dst + 5) (room - 5) (tp0 x) c ∧
              compFitsW w enc A q (.cons x ρ) :=
          fun c h => ⟨CompLoops.loopM_bodyPre hroom hTd_sum hP0 h.1 (hvLt x (hx_mem c h)),
            hfq x (hx_mem c h)⟩
        let PrePost : RAMCfg numRegs → Prop := fun c' =>
          ∃ c, PreB0 c ∧ FrameDiscipline w enc .bool hb (dst + 5) (room - 5) (tp0 x) c true c' ∨
            PreB0 c ∧ FrameDiscipline w enc .bool hb (dst + 5) (room - 5) (tp0 x) c false c'
        have hPostEx : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (oL + 1 + lp) 24
            (fun c' => ∃ c b, PreB0 c ∧
              FrameDiscipline w enc .bool hb (dst + 5) (room - 5) (tp0 x) c b c')
            (fun _ => B0) := by
          simpa only [loopPost_length] using
            simple_blockExitsHaltTouchedWhere (P := P) (w := w) (M := M) (p := p)
              (loopPost isFind dst) hpost (loopPost_isSimpleAll isFind dst)
              (fun c' _ ⟨c, b, ⟨hI, _⟩, hd⟩ => by
                obtain ⟨hlen, ⟨pre, hLt, hm⟩, -, -, -, hcnt, hch, -, -⟩ := hI
                have hxs : xs'.length = k := by simp at hlen; exact hlen
                have hsum : (pre.map tp0).sum + tp0 x ≤ (Lt.map tp0).sum := by
                  rw [hLt]; simp [List.map_append, List.sum_append]
                have hmb := Mid.ofDisc hd
                have hm1 := hm.trans (hmb.widen (dst := dst) (room := room) (by omega) (by omega))
                have hm_fp : c.data.regs regFp = c₀.data.regs regFp := hm.1
                have hm_hp_lo : c₀.data.regs regHp ≤ c.data.regs regHp := hm.2.1
                have hP0_win : c₀.data.regs regFp + dst + room ≤ hb := hP0.2.2.2.1
                have hP0_hb : hb ≤ c₀.data.regs regHp := hP0.2.2.2.2.1
                have hcnt' : c'.data.mem (c'.data.regs regFp + (dst + 2)) = k + 1 := by
                  rw [hmb.1, hmb.2.2.2 _ (by omega) (Or.inl (by omega)), hcnt]
                let cur := c.data.mem (c.data.regs regFp + (dst + 3))
                have hcur' : c'.data.mem (c'.data.regs regFp + (dst + 3)) = cur := by
                  rw [hmb.1, hmb.2.2.2 _ (by omega) (Or.inl (by omega))]
                have hAg1 : Prims.AgreeOn hb (c.data.regs regHp) c.data.mem c'.data.mem :=
                  fun a ha1 ha2 => hmb.2.2.2 a ha2 (Or.inr (by omega))
                have hch' : Chain w enc hb (c'.data.regs regHp) c'.data.mem cur (x :: xs') :=
                  CompLoops.Chain.transfer hAg1 hmb.2.1 hch
                obtain ⟨_, hc2, _, hch_xs'⟩ := hch'
                have hbf' : c'.data.mem (c'.data.regs regFp + (dst + 5)) = if b then 1 else 0 :=
                  disc_repr hd
                refine loopPost_instrsTouchedBelow isFind dst B0 ?_ ?_ ?_
                · rw [hm1.1]; have := framePre_win_lt_hp hP0 (j := 5) (by omega)
                  simp only [B0]; omega
                · rw [hcur']; have := hm1.2.2.1; simp only [B0]; omega
                · rw [hcnt', hcur', hbf']
                  refine mask_addr_lt hb_pos (fun hn'_pos => ?_)
                  cases b
                  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, Nat.mul_one,
                      Nat.add_sub_cancel] at hn'_pos
                    rcases hxs_eq : xs' with _ | ⟨y, ys⟩
                    · simp [hxs_eq] at hxs; omega
                    · rw [hxs_eq] at hch_xs'
                      have := hch_xs'.2.1; have := hm1.2.2.1; simp only [B0]; omega
                  · simp at hn'_pos)
        have hSeq := blockExitsHaltTouchedWhere_seq (PreA := PreB0)
          (hJq x).toBlockSpec
          ((hQ.2 (.cons x ρ) hb).mono (fun c _ h => hPreQ c h) (fun _ _ _ => le_rfl))
          hPostEx
          (fun c _ h => hPreQ c h)
          (fun c _ ⟨hI, _⟩ => by
            obtain ⟨-, ⟨pre, hLt, hm⟩, -⟩ := hI
            have hsum : (pre.map tp0).sum + tp0 x ≤ (Lt.map tp0).sum := by
              rw [hLt]; simp [List.map_append, List.sum_append]
            have := hm.2.2.1
            show c.data.regs regHp + tp0 x ≤ B0
            simp only [B0]; omega)
          (fun c c₁ _ hB0 _ _ ⟨b, _, hd, _⟩ => ⟨⟨c, b, hB0, hd⟩, le_rfl⟩)
        exact hSeq.toBlockHaltTouchedWhere
    · intro _ c _ ⟨_, hI, hcnd⟩ _
      obtain ⟨-, -, ho1, hrN, -⟩ := hI
      simp [condHolds, hrN, ho1] at hcnd
  have hLoopEx : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p oL (lb + 2)
      (fun c => Inv Lt.length (Lt, none) c) (fun _ => B0) :=
    blockExitsHaltTouchedWhere_loop (cnd := .lt rN rOne) (s0 := fun _ => (Lt, none))
      hbr hjmp
      (fun k s c c' hc h => LoopMInv.data hc h)
      (fun s c h => by
        rcases s with ⟨xs, _ | a⟩ <;> (obtain ⟨-, -, ho1, hrN, -⟩ := h; simp [condHolds, hrN, ho1]))
      hBodySpec hBodyTch
  -- 3. Sequence `l`, `loopPre`, and `loop`!
  have hS2 : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (o + ll) (21 + (lb + 2))
      PreLoop1 (fun _ => B0) :=
    blockExitsHaltTouchedWhere_seq (PreA := PreLoop1)
      (Compose.straight_det (spec := wireSpec I) (w := w) (M := M) (loopPre K dst) hpre)
      hPreEx.toBlockHaltTouchedWhere
      hLoopEx
      (fun _ _ ⟨_, hdL⟩ =>
        (loopM_init (A := A) isFind f tp0 hroom (by omega) hK hP0 hdL).1)
      (fun _ _ _ => le_rfl)
      (by
        rintro _ _ _ ⟨_, hdL⟩ _ _ ⟨rfl, _⟩
        exact ⟨(loopM_init (A := A) isFind f tp0 hroom (by omega) hK hP0 hdL).2, le_rfl⟩)
  have hS1 : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p o (ll + (21 + (lb + 2)))
      (fun c => c = c₀) (fun _ => B0) :=
    blockExitsHaltTouchedWhere_seq (PreA := fun c => c = c₀)
      hgL
      hLEx.toBlockHaltTouchedWhere
      hS2
      (fun _ _ h => by subst h; exact ⟨hPre_l, hfl⟩)
      (fun _ _ _ => le_rfl)
      (by
        rintro _ _ _ rfl _ _ ⟨rfl, _, hdL⟩
        exact ⟨⟨rfl, hdL⟩, le_rfl⟩)
  rw [show ll + lp + 47 = ll + (21 + (lb + 2)) by dsimp only [lb]; omega] at hres
  exact (hS1 Td_run c₀ res hpc₀ rfl hres).2

theorem CompOKGHT_findM {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (q : Comp O I (t :: Γ) .bool) (offs : Slots) (dst room o ll lp : Nat)
    (tl : Env Γ → Nat) (tq : Env (t :: Γ) → Nat) (hroom : 6 ≤ room)
    (hL : ExprOKT w M enc p o ll l offs (dst + 1) (room - 1) tl)
    (hpre : BlockAt p (o + ll) (loopPre K dst))
    (hbr : p[o + (ll + 21)]? = some (.branch (.lt rN rOne) (o + (ll + 21) + (lp + 24) + 2)))
    (hQ : CompOKGHT P w M enc A p (o + (ll + 21) + 1) lp q ((dst + 4) :: offs) (dst + 5)
      (room - 5) tq)
    (hpost : BlockAt p (o + (ll + 21) + 1 + lp) (loopPost true dst))
    (hjmp : p[o + (ll + 21) + (lp + 24) + 1]? = some (.jump (o + (ll + 21)))) :
    CompOKGHT P w M enc A p o (ll + lp + 47) (Comp.findM K l q) offs dst room
      (fun ρ => tl ρ + 22 + loopX K (l.eval ρ) (fun x => tq (.cons x ρ) + 26)) :=
  ⟨CompOKG_findM K l q offs dst room o ll lp tl tq hroom hL.1 hpre hbr hQ.1 hpost hjmp,
    fun ρ hb => loopM_blockHaltTouchedWhere P true K l q offs dst room o ll lp tl tq hroom
      hL hpre hbr hQ hpost hjmp ρ hb⟩

theorem CompOKGHT_anyM {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (q : Comp O I (t :: Γ) .bool) (offs : Slots) (dst room o ll lp : Nat)
    (tl : Env Γ → Nat) (tq : Env (t :: Γ) → Nat) (hroom : 6 ≤ room)
    (hL : ExprOKT w M enc p o ll l offs (dst + 1) (room - 1) tl)
    (hpre : BlockAt p (o + ll) (loopPre K dst))
    (hbr : p[o + (ll + 21)]? = some (.branch (.lt rN rOne) (o + (ll + 21) + (lp + 24) + 2)))
    (hQ : CompOKGHT P w M enc A p (o + (ll + 21) + 1) lp q ((dst + 4) :: offs) (dst + 5)
      (room - 5) tq)
    (hpost : BlockAt p (o + (ll + 21) + 1 + lp) (loopPost false dst))
    (hjmp : p[o + (ll + 21) + (lp + 24) + 1]? = some (.jump (o + (ll + 21)))) :
    CompOKGHT P w M enc A p o (ll + lp + 47) (Comp.anyM K l q) offs dst room
      (fun ρ => tl ρ + 22 + loopX K (l.eval ρ) (fun x => tq (.cons x ρ) + 26)) :=
  ⟨CompOKG_anyM K l q offs dst room o ll lp tl tq hroom hL.1 hpre hbr hQ.1 hpost hjmp,
    fun ρ hb => loopM_blockHaltTouchedWhere P false K l q offs dst room o ll lp tl tq hroom
      hL hpre hbr hQ hpost hjmp ρ hb⟩

theorem genCHT_findM {B : Nat} {Γ : List (Ty S)} {t : Ty S} (K : Nat)
    (l : Expr O Γ (.list t)) (q : Comp O I (t :: Γ) .bool) {gl gp : Gen}
    {ll rl lp rp : Nat} {Xl : Env Γ → Nat} {Xp : Env (t :: Γ) → Nat}
    (hL : GenOKT w M enc B gl ll rl Xl l)
    (hQ : GenOKCHT P w M enc A B gp lp rp Xp q)
    (hB26 : 26 ≤ B) :
    GenOKCHT P w M enc A B (codeFindM K gl ll gp lp) (ll + lp + 47)
      (max 6 (max (rl + 1) (rp + 5)))
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ)))
      (Comp.findM K l q) := by
  obtain ⟨hlL, tl, hbL, okL⟩ := hL
  obtain ⟨hlP, tq, hbQ, okQ⟩ := hQ
  refine ⟨fun offs dst o => by simp [codeFindM, codeLoopM, hlL, hlP]; try omega,
    fun ρ => tl ρ + 22 + loopX K (l.eval ρ) (fun x => tq (.cons x ρ) + 26),
    fun ρ => loopM_time_le (l.eval ρ) ρ (hbL ρ) (fun x => hbQ (.cons x ρ)) hB26, ?_⟩
  intro prog offs dst room o hr hblk
  obtain ⟨bL, bPre, bBr, bQ, bPost, bJmp⟩ := codeLoopM_blocks hlL hlP hblk
  exact CompOKGHT_findM P K l q offs dst room o ll lp tl tq (by omega)
    (okL prog offs (dst + 1) (room - 1) o (by omega) bL) bPre bBr
    (okQ prog ((dst + 4) :: offs) (dst + 5) (room - 5) (o + (ll + 21) + 1) (by omega) bQ)
    bPost bJmp

theorem genCHT_anyM {B : Nat} {Γ : List (Ty S)} {t : Ty S} (K : Nat)
    (l : Expr O Γ (.list t)) (q : Comp O I (t :: Γ) .bool) {gl gp : Gen}
    {ll rl lp rp : Nat} {Xl : Env Γ → Nat} {Xp : Env (t :: Γ) → Nat}
    (hL : GenOKT w M enc B gl ll rl Xl l)
    (hQ : GenOKCHT P w M enc A B gp lp rp Xp q)
    (hB26 : 26 ≤ B) :
    GenOKCHT P w M enc A B (codeAnyM K gl ll gp lp) (ll + lp + 47)
      (max 6 (max (rl + 1) (rp + 5)))
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ)))
      (Comp.anyM K l q) := by
  obtain ⟨hlL, tl, hbL, okL⟩ := hL
  obtain ⟨hlP, tq, hbQ, okQ⟩ := hQ
  refine ⟨fun offs dst o => by simp [codeAnyM, codeLoopM, hlL, hlP]; try omega,
    fun ρ => tl ρ + 22 + loopX K (l.eval ρ) (fun x => tq (.cons x ρ) + 26),
    fun ρ => loopM_time_le (l.eval ρ) ρ (hbL ρ) (fun x => hbQ (.cons x ρ)) hB26, ?_⟩
  intro prog offs dst room o hr hblk
  obtain ⟨bL, bPre, bBr, bQ, bPost, bJmp⟩ := codeLoopM_blocks hlL hlP hblk
  exact CompOKGHT_anyM P K l q offs dst room o ll lp tl tq (by omega)
    (okL prog offs (dst + 1) (room - 1) o (by omega) bL) bPre bBr
    (okQ prog ((dst + 4) :: offs) (dst + 5) (room - 5) (o + (ll + 21) + 1) (by omega) bQ)
    bPost bJmp

/-- **Unconditional `ExtOKCHaltOn P U` assembly for `asmExtCodeC sc qc mc`** at `26 ≤ B`. -/
theorem asmExtOKCHaltOn (U : I.Tag → Prop) {B : Nat} {E : ExtCode O}
    (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode) (hB : 26 ≤ B)
    (hsc : SampCodeOKHT (O := O) P (w := w) (M := M) (enc := enc) (A := A) B sc)
    (hqc : QueryCodeOKOnHT (O := O) P w M enc A B U qc)
    (hmc : CompMapCfmOKHT (O := O) P w M enc A B mc) :
    ExtOKCHaltOn P U w M enc A B E (asmExtCodeC sc qc mc) :=
  asmExtOKCHaltOn_of_findAny P U sc qc mc hB hsc hqc hmc
    (fun K l q _ _ _ _ _ _ _ _ hL hQ => genCHT_findM P K l q hL hQ hB)
    (fun K l q _ _ _ _ _ _ _ _ hL hQ => genCHT_anyM P K l q hL hQ hB)

end LoopMTemplate

end CompLoopsFindAny

/-! ## 3. Full expression & computation compilers (`compileExpr_okOnT`, `compileComp_okOnHT`) -/

section Compilers

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- **Op-relativized expression compiler touched correctness (`GenOKT`).** -/
theorem compileExpr_okOnT {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {Uo : O.Op → Prop} (E : ExtCode O) (hE : ExtOKOnT Uo w M enc B E) (hB : 28 ≤ B)
    (hw : 23 * w + 30 ≤ 128 * B) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), ExprOps Uo e →
      GenOKT w M enc B (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e
  | _, _, .var v, _ => genT_var v (by omega)
  | _, _, .unit, _ => genT_unit (by omega)
  | _, _, .bool b, _ => genT_bool b (by omega)
  | _, _, .nat n, _ => genT_nat n (by omega)
  | _, _, .none, _ => genT_none (by omega)
  | _, _, .nil, _ => genT_nil (by omega)
  | _, _, .add a b, h => genT_add a b (compileExpr_okOnT E hE hB hw a h.1)
      (compileExpr_okOnT E hE hB hw b h.2) (by omega)
  | _, _, .sub a b, h => genT_sub a b (compileExpr_okOnT E hE hB hw a h.1)
      (compileExpr_okOnT E hE hB hw b h.2) (by omega)
  | _, _, .lt a b, h => genT_lt a b (compileExpr_okOnT E hE hB hw a h.1)
      (compileExpr_okOnT E hE hB hw b h.2) (by omega)
  | _, _, .eqN a b, h => genT_eqN a b (compileExpr_okOnT E hE hB hw a h.1)
      (compileExpr_okOnT E hE hB hw b h.2) (by omega)
  | _, _, .and a b, h => genT_and a b (compileExpr_okOnT E hE hB hw a h.1)
      (compileExpr_okOnT E hE hB hw b h.2) (by omega)
  | _, _, .pair a b, h => genT_pair a b (compileExpr_okOnT E hE hB hw a h.1)
      (compileExpr_okOnT E hE hB hw b h.2) (by omega)
  | _, _, .cons x l, h => genT_cons x l (compileExpr_okOnT E hE hB hw x h.1)
      (compileExpr_okOnT E hE hB hw l h.2) (by omega)
  | _, _, .tget m i, h => genT_tget m i (compileExpr_okOnT E hE hB hw m h.1)
      (compileExpr_okOnT E hE hB hw i h.2) (by omega)
  | _, _, .mulK k a, h => genT_mulK k a (compileExpr_okOnT E hE hB hw a h) (by omega)
  | _, _, .divK k a, h => genT_divK k a (compileExpr_okOnT E hE hB hw a h) (by omega)
  | _, _, .modK k a, h => genT_modK k a (compileExpr_okOnT E hE hB hw a h) (by omega)
  | _, _, .not a, h => genT_not a (compileExpr_okOnT E hE hB hw a h) (by omega)
  | _, _, .fst a, h => genT_fst a (compileExpr_okOnT E hE hB hw a h) (by omega)
  | _, _, .snd a, h => genT_snd a (compileExpr_okOnT E hE hB hw a h) (by omega)
  | _, _, .inl a, h => genT_inl a (compileExpr_okOnT E hE hB hw a h) (by omega)
  | _, _, .inr a, h => genT_inr a (compileExpr_okOnT E hE hB hw a h) (by omega)
  | _, _, .some a, h => genT_some a (compileExpr_okOnT E hE hB hw a h) (by omega)
  | _, _, .tconst a, h => genT_tconst a (compileExpr_okOnT E hE hB hw a h) (by omega)
  | _, _, .ite c a b, h => genT_ite c a b (compileExpr_okOnT E hE hB hw c h.1)
      (compileExpr_okOnT E hE hB hw a h.2.1) (compileExpr_okOnT E hE hB hw b h.2.2) (by omega)
  | _, _, .letE x b, h => genT_letE x b (compileExpr_okOnT E hE hB hw x h.1)
      (compileExpr_okOnT E hE hB hw b h.2) (by omega)
  | _, _, .caseOpt e n s, h => genT_caseOpt e n s (compileExpr_okOnT E hE hB hw e h.1)
      (compileExpr_okOnT E hE hB hw n h.2.1) (compileExpr_okOnT E hE hB hw s h.2.2) (by omega)
  | _, _, .caseSum e l r, h => genT_caseSum e l r (compileExpr_okOnT E hE hB hw e h.1)
      (compileExpr_okOnT E hE hB hw l h.2.1) (compileExpr_okOnT E hE hB hw r h.2.2) (by omega)
  | _, _, .len l, h => genT_len l (compileExpr_okOnT E hE hB hw l h) (by omega)
  | _, _, .take n l, h => genT_take n l (compileExpr_okOnT E hE hB hw n h.1)
      (compileExpr_okOnT E hE hB hw l h.2) (by omega)
  | _, _, .op o a, h => hE.op_ok o a _ _ _ _ h.1 (compileExpr_okOnT E hE hB hw a h.2)
  | _, _, .appendL K a b, h => genT_appendL K a b (compileExpr_okOnT E hE hB hw a h.1)
      (compileExpr_okOnT E hE hB hw b h.2) hB
  | _, _, .findB K l q, h => hE.findB_ok K l q _ _ _ _ _ _ _ _
      (compileExpr_okOnT E hE hB hw l h.1) (compileExpr_okOnT E hE hB hw q h.2)
  | _, _, .anyB K l q, h => hE.anyB_ok K l q _ _ _ _ _ _ _ _
      (compileExpr_okOnT E hE hB hw l h.1) (compileExpr_okOnT E hE hB hw q h.2)
  | _, _, .mapB K l f, h => hE.mapB_ok K l f _ _ _ _ _ _ _ _
      (compileExpr_okOnT E hE hB hw l h.1) (compileExpr_okOnT E hE hB hw f h.2)
  | _, _, .foldrB K l z f, h => hE.foldrB_ok K l z f _ _ _ _ _ _ _ _ _ _ _ _
      (compileExpr_okOnT E hE hB hw l h.1) (compileExpr_okOnT E hE hB hw z h.2.1)
      (compileExpr_okOnT E hE hB hw f h.2.2)
  | _, _, .tset m i a, h => genT_tset m i a (compileExpr_okOnT E hE hB hw m h.1)
      (compileExpr_okOnT E hE hB hw i h.2.1) (compileExpr_okOnT E hE hB hw a h.2.2)
      (by simp only [Expr.cost, Nat.mul_add]; omega)

theorem exprOps_true {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    ExprOps (fun _ => True) e := by
  induction e <;> simp_all [ExprOps]

/-- **Unrelativized expression compiler touched correctness (`GenOKT`).** -/
theorem compileExpr_okT {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    (E : ExtCode O) (hE : ExtOKT w M enc B E) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    GenOKT w M enc B (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e :=
  compileExpr_okOnT E (hE.toOn _) hB hw e (exprOps_true e)

variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Op- and tag-relativized computation compiler halt-aware touched correctness (`GenOKCHT P`).** -/
theorem compileComp_okOnHT
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Uo : O.Op → Prop} {Uq : I.Tag → Prop}
    (E : ExtCode O) (EC : ExtCodeC O I)
    (hE : ExtOKOnT Uo w M enc B E)
    (hEC : ExtOKCHaltOn P Uq w M enc A B E EC)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → Nat}
    (hX : CompXB A E EC cm X) (hO : CompOps Uo cm) (hQ : QueriesIn Uq cm) :
    GenOKCHT P w M enc A B (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) X cm := by
  have hExpr := fun {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t') (he : ExprOps Uo e) =>
    compileExpr_okOnT (M := M) (enc := enc) E hE hB hw e he
  revert hO hQ
  induction hX with
  | ret e X h =>
    intro hO _
    obtain ⟨hl, time, hb, ok⟩ := hExpr e hO
    refine ⟨hl, time, fun ρ => ?_, fun p offs dst room o hr hblk =>
      CompOKGHT_ret P e (ok p offs dst room o hr hblk)⟩
    have := hb ρ; have := h ρ
    simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega
  | bind c k Xc Xk X _ _ h ihc ihk =>
    intro hO hQ
    exact genCHT_bind P c k (ihc hO.1 hQ.1) (ihk hO.2 hQ.2) h (by omega)
  | ite b c d Xc Xd X _ _ h ihc ihd =>
    intro hO hQ
    exact (hEC.ite_ok b c d _ _ _ _ _ _ _ _ _ _ _ _ (hExpr b hO.1) (ihc hO.2.1 hQ.1)
      (ihd hO.2.2 hQ.2)).mono_X h
  | caseOpt e n s Xn Xs X _ _ h ihn ihs =>
    intro hO hQ
    exact (hEC.caseOpt_ok e n s _ _ _ _ _ _ _ _ _ _ _ _ (hExpr e hO.1) (ihn hO.2.1 hQ.1)
      (ihs hO.2.2 hQ.2)).mono_X h
  | caseSum e l r Xl Xr X _ _ h ihl ihr =>
    intro hO hQ
    exact (hEC.caseSum_ok e l r _ _ _ _ _ _ _ _ _ _ _ _ (hExpr e hO.1) (ihl hO.2.1 hQ.1)
      (ihr hO.2.2 hQ.2)).mono_X h
  | sample s e X h =>
    intro hO _
    exact (hEC.sample_ok s e _ _ _ _ (hExpr e hO)).mono_X h
  | query g e X h =>
    intro hO hQ
    exact (hEC.query_ok g e _ _ _ _ hQ (hExpr e hO)).mono_X h
  | iter n e body Xb Y X _ hY h ihb =>
    intro hO hQ
    exact (hEC.iter_ok n e body _ _ _ _ _ _ _ _ Y (hExpr e hO.1) (ihb hO.2 hQ) hY).mono_X h
  | findM K l p Xp X _ h ihp =>
    intro hO hQ
    exact (hEC.findM_ok K l p _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihp hO.2 hQ)).mono_X h
  | anyM K l p Xp X _ h ihp =>
    intro hO hQ
    exact (hEC.anyM_ok K l p _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihp hO.2 hQ)).mono_X h
  | mapM K l f Xf X _ h ihf =>
    intro hO hQ
    exact (hEC.mapM_ok K l f _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihf hO.2 hQ)).mono_X h
  | consumeFirstM K l p mk Xp X _ h ihp =>
    intro hO hQ
    exact (hEC.consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ (hExpr l hO.1)
      (ihp hO.2.1 hQ) (hExpr mk hO.2.2)).mono_X h
  | foldM K l z f Xf Y X _ hY h ihf =>
    intro hO hQ
    exact (hEC.foldM_ok K l z f _ _ _ _ _ _ _ _ _ _ _ _ Y (hExpr l hO.1) (hExpr z hO.2.1)
      (ihf hO.2.2 hQ) hY).mono_X h

omit [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)] in
theorem compOps_true {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) :
    CompOps (fun _ => True) cm := by
  induction cm <;> simp_all [CompOps, exprOps_true]

/-- **Unrelativized computation compiler halt-aware touched correctness (`GenOKCHT P`).** -/
theorem compileComp_okHT
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    (E : ExtCode O) (EC : ExtCodeC O I)
    (hE : ExtOKT w M enc B E) (hEC : ExtOKCHT P w M enc A B E EC)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → Nat}
    (hX : CompXB A E EC cm X) :
    GenOKCHT P w M enc A B (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) X cm :=
  compileComp_okOnHT P E EC (hE.toOn _) hEC hB hw hX (compOps_true cm) (queriesIn_true cm)

/-- **Input-specialized (`costAtS`) op- and tag-relativized computation compiler halt-aware
touched correctness (`GenOKCFHT P`).** -/
theorem compileComp_okAt_onOHT
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Uo : O.Op → Prop} {Uq : I.Tag → Prop}
    (E : ExtCode O) (EC : ExtCodeC O I)
    (hE : ExtOKOnT Uo w M enc B E)
    (hEC : ExtOKCHaltOn P Uq w M enc A B E EC)
    (hECAt : ExtOKCAtHT P w M enc A B EC)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → Nat}
    (hX : CompXB A E EC cm X) (hO : CompOps Uo cm) (hQ : QueriesIn Uq cm) :
    GenOKCFHT P w M enc A (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm)
      (fun ρ => B * costAtS cm ρ + X ρ) cm := by
  have hExpr := fun {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t') (he : ExprOps Uo e) =>
    compileExpr_okOnT (M := M) (enc := enc) E hE hB hw e he
  have hStatic := fun {Γ' : List (Ty S)} {t' : Ty S} {cm' : Comp O I Γ' t'} {X' : Env Γ' → Nat}
      (hx : CompXB A E EC cm' X') (ho : CompOps Uo cm') (hq : QueriesIn Uq cm') =>
    compileComp_okOnHT P E EC hE hEC hB hw hx ho hq
  revert hO hQ
  induction hX with
  | ret e X h => intro hO hQ; exact hStatic (CompXB.ret e X h) hO hQ
  | bind c k Xc Xk X _ _ h ihc ihk =>
    intro hO hQ
    refine (genCFHT_bind P c k (fun ρ => B * (match c.pureEval? ρ with
        | Option.some x => costAtS k (.cons x ρ)
        | Option.none => k.cost) + (X ρ - Xc ρ)) (ihc hO.1 hQ.1) (ihk hO.2 hQ.2) ?_).mono ?_
    · intro ρ x hx
      have h2 := (h ρ).2 x hx
      rcases hp : c.pureEval? ρ with _ | x0
      · have := Nat.mul_le_mul_left B (costAtS_le_cost k (.cons x ρ)); dsimp only; omega
      · have hxx := eq_of_mem_gsupp_of_pureEval? A hp hx
        subst hxx; dsimp only; omega
    · intro ρ
      have h1 := (h ρ).1
      rcases hp : c.pureEval? ρ with _ | x0 <;>
        simp only [costAtS, hp, Nat.mul_add, Nat.mul_one] <;> omega
  | ite b c d Xc Xd X _ _ h ihc ihd =>
    intro hO hQ
    refine (hECAt.ite_okF b c d _ _ _ _ _ _ _ _ _ _ _ _ (hExpr b hO.1)
      (ihc hO.2.1 hQ.1) (ihd hO.2.2 hQ.2)).mono fun ρ => ?_
    have h1 := h ρ
    dsimp only [costAtS]
    split_ifs at h1 ⊢ <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega
  | caseOpt e n s Xn Xs X _ _ h ihn ihs =>
    intro hO hQ
    refine (hECAt.caseOpt_okF e n s _ _ _ _ _ _ _ _ _ _ _ _ (hExpr e hO.1)
      (ihn hO.2.1 hQ.1) (ihs hO.2.2 hQ.2)).mono fun ρ => ?_
    have h1 := h ρ
    dsimp only [costAtS]
    rcases he : e.eval ρ with _ | x <;> simp only [he, Option.elim] at h1 ⊢ <;>
      simp only [Nat.mul_add, Nat.mul_one] <;> omega
  | caseSum e l r Xl Xr X _ _ h ihl ihr =>
    intro hO hQ
    refine (hECAt.caseSum_okF e l r _ _ _ _ _ _ _ _ _ _ _ _ (hExpr e hO.1)
      (ihl hO.2.1 hQ.1) (ihr hO.2.2 hQ.2)).mono fun ρ => ?_
    have h1 := h ρ
    dsimp only [costAtS]
    rcases he : e.eval ρ with x | y <;> simp only [he, Sum.elim_inl, Sum.elim_inr] at h1 ⊢ <;>
      simp only [Nat.mul_add, Nat.mul_one] <;> omega
  | sample s e X h => intro hO hQ; exact hStatic (CompXB.sample s e X h) hO hQ
  | query g e X h => intro hO hQ; exact hStatic (CompXB.query g e X h) hO hQ
  | iter n e body Xb Y X hb hY h _ =>
    intro hO hQ; exact hStatic (CompXB.iter n e body Xb Y X hb hY h) hO hQ
  | findM K l p Xp X hp h _ =>
    intro hO hQ; exact hStatic (CompXB.findM K l p Xp X hp h) hO hQ
  | anyM K l p Xp X hp h _ =>
    intro hO hQ; exact hStatic (CompXB.anyM K l p Xp X hp h) hO hQ
  | mapM K l f Xf X hf h _ =>
    intro hO hQ; exact hStatic (CompXB.mapM K l f Xf X hf h) hO hQ
  | consumeFirstM K l p mk Xp X hp h _ =>
    intro hO hQ; exact hStatic (CompXB.consumeFirstM K l p mk Xp X hp h) hO hQ
  | foldM K l z f Xf Y X hf hY h _ =>
    intro hO hQ; exact hStatic (CompXB.foldM K l z f Xf Y X hf hY h) hO hQ

end Compilers

/-! ## 4. Closed `ExtOKOnT` corollaries for all 4 macro-free operator tables -/

section ClosedMFTables

open _root_.ReductionDsl (atomicSig atomicPureOps pqAtomicSig pqAtomicOps reductionSizeBudget)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl compEMF compMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqMFTbl pqEMF pqMFOpB)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthMFTbl pqAuthEMF pqAuthMFOpB)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compOpSizeCap compUncoveredOp
  compFullEMF)
open Computational.Proofs.WordRAM.Compile.Touched.Inline.MFTables (compEMF_extOKOnT
  compEMF_extOKOnT_opB compFullEMF_extOKOnT_cap compFullEMF_extOKOnT pqEMF_extOKOnT
  pqEMF_extOKOnT_opB pqAuthEMF_extOKOnT pqAuthEMF_extOKOnT_opB)

theorem compEMF_extOKOnT_closed (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w)
    (hB : 28 ≤ B) (M : RAMMacros) :
    ExtOKOnT (compMFTbl ℓ Pt w).Covers w M (@sEnc (atomicSig ℓ Pt) _) B (compEMF ℓ Pt w) :=
  compEMF_extOKOnT ℓ Pt w B hw M (loopBase_extOKOnT hB)

theorem compEMF_extOKOnT_opB_closed (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w)
    (hB : 28 ≤ B) (M : RAMMacros) :
    ExtOKOnT (fun o => compMFOpB o = true) w M (@sEnc (atomicSig ℓ Pt) _) B (compEMF ℓ Pt w) :=
  compEMF_extOKOnT_opB ℓ Pt w B hw M (loopBase_extOKOnT hB)

theorem compFullEMF_extOKOnT_cap_closed (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat)
    (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros) (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hextra : InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B extraTbl)
    (hCov : ∀ o, compUncoveredOp o = true → extraTbl.Covers o) :
    ExtOKOnT (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      w M (@sEnc (atomicSig ℓ Pt) _) B (compFullEMF ℓ Pt w extraTbl) :=
  compFullEMF_extOKOnT_cap ℓ Pt w B hw M extraTbl (loopBase_extOKOnT hB) hextra hCov

theorem compFullEMF_extOKOnT_closed (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w)
    (hB : 28 ≤ B) (M : RAMMacros) (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hextra : InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B extraTbl)
    (hCov : ∀ o, compUncoveredOp o = true → extraTbl.Covers o) :
    ExtOKOnT (fun o => (atomicPureOps ℓ Pt).opSize o ≤ reductionSizeBudget)
      w M (@sEnc (atomicSig ℓ Pt) _) B (compFullEMF ℓ Pt w extraTbl) :=
  compFullEMF_extOKOnT ℓ Pt w B hw M extraTbl (loopBase_extOKOnT hB) hextra hCov

theorem pqEMF_extOKOnT_closed (w B : Nat) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros) :
    ExtOKOnT (pqMFTbl w).Covers w M (@sEnc pqAtomicSig _) B (pqEMF w) :=
  pqEMF_extOKOnT w B hw M (loopBase_extOKOnT hB)

theorem pqEMF_extOKOnT_opB_closed (w B : Nat) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros) :
    ExtOKOnT (fun o => pqMFOpB o = true) w M (@sEnc pqAtomicSig _) B (pqEMF w) :=
  pqEMF_extOKOnT_opB w B hw M (loopBase_extOKOnT hB)

theorem pqAuthEMF_extOKOnT_closed (w B : Nat) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros) :
    ExtOKOnT (pqAuthMFTbl w).Covers w M (@sEnc pqAtomicSig _) B (pqAuthEMF w) :=
  pqAuthEMF_extOKOnT w B hw M (loopBase_extOKOnT hB)

theorem pqAuthEMF_extOKOnT_opB_closed (w B : Nat) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros) :
    ExtOKOnT (fun o => pqAuthMFOpB o = true) w M (@sEnc pqAtomicSig _) B (pqAuthEMF w) :=
  pqAuthEMF_extOKOnT_opB w B hw M (loopBase_extOKOnT hB)

end ClosedMFTables

end Computational.Proofs.WordRAM.Compile.Touched.ExprComp
