/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.FsAtomicOps  -- proof-setup: allow-public-import opPure and AtomicBaseUnif appear in public blocksC signatures
public import Computational.Proofs.WordRAM.Compile.CompIter  -- proof-setup: allow-public-import codeIter and GenOKC appear in public genC_iter_sum signature
public import Computational.Proofs.WordRAM.Session.FsSliceInst  -- proof-setup: allow-public-import fsCompileCodeInst, RAMWordWindow, and RedGenOK* types appear in public signatures
public import Computational.Proofs.WordRAM.Session.SpkExtCode  -- proof-setup: allow-public-import CodecCode, nativeRC, and SerNatOKP appear in NatCodecHolesRBSum

import Computational.Proofs.WordRAM.Compile.CompFoldM
import Computational.Proofs.WordRAM.Compile.CompGen
import Computational.Proofs.WordRAM.Compile.CompLoops

/-!
# Step-Varying `iter` Sum Bounds (`CompXBSum`) and `sampleIdealComp` Block Loop (`Session/FsIterSum`, SC2)

**Not trusted.** Provides sum-bounded `Comp.iter` extra-time certificates (`CompXBSum`,
`genC_iter_sum`, `NatCodecHolesRBSum.toRBG`, `NatCodecHoles2RBTSum.toRYBT`) and discharges the
`nBlocks ℓ` byte-append loop (`blocksC`) inside `sampleIdealComp` with triangular sum
`≤ 1,200,000 * ℓ + 2 ^ 25` across all `ℓ < 10 ^ 6` (zero changes to frozen `fsOtherXMax`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (nBlocks)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (idsOf)
open CryptoVerification.E2E.RAM (SaltPrfG SlotG fsQ sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMCfg RAMMacros RAMProgram RAMWidthOK
  RAMWordWindow TransducerWireSpec TwoStageWireSpec)
open ReductionDsl (AtomicPureOp B Comp CostedReduction Env Expr GameCodec Iface Ops Sig
  TwoStageCostedReduction Ty Var anyML atomicFsOps atomicPureOps atomicSig consumeFirstML findML
  foldML get_liftRen iterM liftRen mapML toLEBytes)
open Computational.Proofs.ReductionDsl.FsAtomicOps (opPure)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC GenOKC compLen compReq
  compileComp genC_bind)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn genC_queryAt)
open Computational.Proofs.WordRAM.Compile.CompFoldM (genC_foldM)
open Computational.Proofs.WordRAM.Compile.CompGen (genC_caseOpt genC_caseSum genC_ite genC_sample)
open Computational.Proofs.WordRAM.Compile.CompIter (JSpec_loopN JSpec_ofPointwise codeIter
  finPost_mid_in fits_iter guard_loopN gsupp_iterM_succ iterDec iterDec_facts iterDec_length
  iterDec_safe iterInit iterInit_facts iterInit_length iterInit_safe iterM_succ' iterModel
  iterRound mid_upd wireEval_iter)
open Computational.Proofs.WordRAM.Compile.CompLoop (LoopExit loopT)
open Computational.Proofs.WordRAM.Compile.CompLoops (genC_anyM genC_findM)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compEMF compMFOpB_covers compMFTbl compSz)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost FramePre.mono_head Mid disc_repr
  pre_of_mid seq_det straight_det)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen GenOK blockAt_cast exprExtra
  loopX)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (CompMapCfmCode CompMapCfmOK QueryCode
  SampCode SampCodeOK asmExtCodeC concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred FrameDiscipline Repr Slots ValFitsW
  exprFitsW gsupp numRegs regFp regHp wireEval wireEvalA wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK Hmax InOK InvN LayoutOK stStoreCode)
open Computational.Proofs.WordRAM.Compile.Prims (Repr_transfer SafeAll execs execs_append
  safeAll_append)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR reSampR2)
open Computational.Proofs.WordRAM.Compile.Spec (ExprOK FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (CompOKG CompOKGAt CompOKG_ret JSpec guardRun_obind
  guardRun_pure obind_pure_comp)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (JSpec_pre)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin copyFin_length copyFin_spec
  pre_fits r2 r3)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf_spec)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.RamLib.Instr (condHolds goto_data)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockAt.singleton)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsLiftRest1 fsLiftRest2 fsPadIface)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (cdPCN fin2PCN fsCompileCodeInst nativeRC2
  prePCN resPCN)
open Computational.Proofs.WordRAM.Session.FsExtCode (ExtCode.sumInl compileExpr_sumInl_okOn
  fsAdvSampCode_ok35 fsCoinSampCode_ok35 fsEMF fsEMF0 fsEMF0_opTableOKSize lSaltRedR_ops
  multiRedAuthR_ops multiRedR_ops prgRedAuthR_ops prgRedZeroR_ops slotSaltRedR_ops
  slotWireRedR_ops)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsCoinPadIfaceR fsLiftCoin2R fsSampFn
  saltPrfTargetIfaceR saltPrfWireSurjR slotOtccaTargetIfaceR slotOtccaWireSurjR)
open Computational.Proofs.WordRAM.Session.FsSimBase (coinDomCodecR coinPairCodecR desSerOKG_cdN
  desSerOKG_fin2N desSerOKG_preN desSerOKG_resN fsCoinPadA fsCoinQC_ok fsPure_extOK35 fsSaltPadA
  fsSlotPadA padDomCodec padPairCodec redQueriesIn2_liftRestRed2_isLeft
  redQueriesIn_liftRestRed_isLeft saltPrfQC_ok slotOtccaQC_ok)
open Computational.Proofs.WordRAM.Session.FsSimW (ReachOK2QYT RedHoles2NYBT RedHolesRBG)
open Computational.Proofs.WordRAM.Session.FsSliceInst (fits_fsPrimAnsCap fits_fsSlotAnsCap)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.SpkExtCode (SerNatOKP desSerOKG_finishN desSerOKG_handleN
  desSerOK_initN finishPCN handlePCN initPCN nativeRC)

namespace Computational.Proofs.WordRAM.Session.FsIterSum

/-! ## 1. Prefix sum `iterSum` and step-varying `CompOKG_iter_sum` / `genC_iter_sum` -/

/-- Prefix sum `∑_{j < m} f j` written structurally without `Finset`. -/
@[expose] def iterSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => iterSum f j + f j

theorem iterSum_le_of_le (f : Nat → Nat) {a b : Nat} (hab : a ≤ b) :
    iterSum f a ≤ iterSum f b := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega)).trans (Nat.le_add_right _ _)

theorem iterSum_const (c : Nat) : ∀ m, iterSum (fun _ => c) m = m * c
  | 0 => by simp [iterSum]
  | m + 1 => by
    dsimp only [iterSum]
    rw [iterSum_const c m, Nat.add_one_mul]

theorem iterSum_sub_succ (f : Nat → Nat) {n k : Nat} (hk : k + 1 ≤ n) :
    iterSum f (n - (k + 1)) + f (n - (k + 1)) = iterSum f (n - k) := by
  have heq : n - k = (n - (k + 1)) + 1 := by omega
  rw [heq]
  rfl

private theorem iterSum_add_loopT_aux (g : Nat → Nat) (n : Nat) :
    ∀ k ≤ n,
      iterSum (fun j => g j + 17) (n - k) + loopT (fun i => g (n - (i + 1)) + 15) k =
        iterSum (fun j => g j + 17) n + 1
  | 0, _ => by simp [loopT]
  | k + 1, hk => by
    have ih := iterSum_add_loopT_aux g n k (by omega)
    have hstep := iterSum_sub_succ (fun j => g j + 17) hk
    dsimp only [loopT]
    omega

theorem loopT_eq_iterSum (g : Nat → Nat) (n : Nat) :
    loopT (fun i => g (n - (i + 1)) + 15) n = iterSum (fun j => g j + 17) n + 1 := by
  have h := iterSum_add_loopT_aux g n n le_rfl
  simp only [Nat.sub_self, iterSum, Nat.zero_add] at h
  exact h

private theorem iterSum_body_overhead (c B : Nat) (y : Nat → Nat) (hB : 17 ≤ B) :
    ∀ n, iterSum (fun j => (B * c + y j) + 17) n ≤ n * (B * c + B) + iterSum y n
  | 0 => by simp [iterSum]
  | n + 1 => by
    have ih := iterSum_body_overhead c B y hB n
    dsimp only [iterSum]
    rw [Nat.add_one_mul]
    omega

section IterSumTemplate

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
  {p : RAMProgram numRegs}

/-- Loop invariant of `iter` with step-varying allocation `m + iterSum X (n - k)`. -/
@[expose] def IterInvSum {t : Ty S} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (f : t.denote → OracleComp (unifSpec + wireSpec I) t.denote) (x0 : t.denote)
    (n hb dst room m : Nat) (X : Nat → Nat) (c₀ : RAMCfg numRegs) (k : Nat) (s : t.denote)
    (c : RAMCfg numRegs) : Prop :=
  k ≤ n ∧ s ∈ gsupp I A (iterM f (n - k) x0) ∧ c.data.regs r2 = k ∧ c.data.regs r3 = 0 ∧
    c.data.mem (c.data.regs regFp + (dst + 2)) = k ∧
    Repr w enc hb (c.data.regs regHp) c.data.mem t s (c.data.mem (c.data.regs regFp + (dst + 1))) ∧
    Mid dst room (m + iterSum X (n - k)) c₀ c

theorem IterInvSum.data {t : Ty S} {f : t.denote → OracleComp (unifSpec + wireSpec I) t.denote}
    {x0 : t.denote} {n hb dst room m : Nat} {X : Nat → Nat} {c₀ : RAMCfg numRegs} {k : Nat}
    {s : t.denote} {c c' : RAMCfg numRegs} (hc : c.data = c'.data)
    (h : IterInvSum w enc A f x0 n hb dst room m X c₀ k s c) :
    IterInvSum w enc A f x0 n hb dst room m X c₀ k s c' := by
  unfold IterInvSum Mid at h ⊢; rw [← hc]; exact h

theorem iter_init_sum {Γ : List (Ty S)} {t : Ty S}
    (f : t.denote → OracleComp (unifSpec + wireSpec I) t.denote)
    {ρ : Env Γ} {offs : Slots} {x0 : t.denote} {n hb dst room tE T : Nat} {X : Nat → Nat}
    {c₀ c₁ : RAMCfg numRegs} (hroom : 3 ≤ room) (hT : tE + iterSum X n ≤ T) (hn : Fits w n)
    (hP : FramePre w enc ρ offs hb dst room T c₀)
    (hd : FrameDiscipline w enc t hb (dst + 1) (room - 1) tE c₀ x0 c₁) :
    SafeAll w (iterInit n dst) c₁ ∧
      IterInvSum w enc A f x0 n hb dst room tE X c₀ n x0 (execs (iterInit n dst) c₁) := by
  have hm := (Mid.ofDisc hd).widen (dst := dst) (room := room) (by omega) (by omega)
  have hP1 := pre_of_mid hP hm (by omega) le_rfl le_rfl
  obtain ⟨hf, -, -, -, -⟩ := pre_fits hP1
  have hbw := (pre_fits hP1).2.2.2.1
  have h0 : Fits w 0 := by have := (hf 0 (by omega)).1; unfold Fits at this ⊢; omega
  obtain ⟨i1, i2, i3, i4, i5⟩ := iterInit_facts n dst c₁
  refine ⟨iterInit_safe n dst c₁ hn (hf 2 (by omega)).1 (hf 2 (by omega)).2 h0, ?_⟩
  refine ⟨le_rfl, by simp [gsupp, iterM], i4, i5, by rw [i1, i2]; simp, ?_, ?_⟩
  · rw [i1, i2, i3, Function.update_of_ne (by omega)]
    refine Repr_transfer w enc (hp := c₁.data.regs regHp) ?_ le_rfl _ _ _ (disc_repr hd)
    intro a ha1 ha2
    exact Function.update_of_ne (by have := hm.1; have := i2; omega) _ _
  · simp only [Nat.sub_self, iterSum, Nat.add_zero]
    exact mid_upd (j := dst + 2) hm (by omega) (by omega) i2 i3 (by rw [i1, hm.1])

theorem iter_bodyPre_sum {Γ : List (Ty S)} {t : Ty S}
    {f : t.denote → OracleComp (unifSpec + wireSpec I) t.denote} {ρ : Env Γ} {offs : Slots}
    {x0 s : t.denote} {n hb dst room m T tb k : Nat} {X : Nat → Nat} {c₀ c : RAMCfg numRegs}
    (hroom : 3 ≤ room) (hT : m + iterSum X n ≤ T) (htb : tb ≤ X (n - (k + 1)))
    (hP : FramePre w enc ρ offs hb dst room T c₀)
    (hI : IterInvSum w enc A f x0 n hb dst room m X c₀ (k + 1) s c) (hv : ValFitsW w enc t s) :
    FramePre w enc (.cons s ρ) ((dst + 1) :: offs) hb (dst + 3) (room - 3) tb c := by
  obtain ⟨hk, -, -, -, -, hr, hm⟩ := hI
  have h1 := iterSum_sub_succ X hk
  have h2 := iterSum_le_of_le X (a := n - k) (b := n) (by omega)
  have hP' := pre_of_mid (dst' := dst + 3) (room' := room - 3) hP hm (by omega) (by omega)
    (by omega)
  obtain ⟨-, ho, -⟩ := hP
  obtain ⟨hF1, -, hb1, hw1, hbh1, hfit1, henv1⟩ := hP'
  refine ⟨⟨hr, hF1⟩, ?_, hb1, hw1, hbh1, ?_, ⟨hv, henv1⟩⟩
  · intro o' ho'
    rcases List.mem_cons.mp ho' with h | h
    · omega
    · have := ho o' h; omega
  · unfold Fits at hfit1 ⊢
    exact Nat.lt_of_le_of_lt (by omega) hfit1

theorem iter_step_sum {Γ : List (Ty S)} {t : Ty S}
    (f : t.denote → OracleComp (unifSpec + wireSpec I) t.denote) {ρ : Env Γ} {offs : Slots}
    {x0 s s' : t.denote} {n hb dst room m T tb k : Nat} {X : Nat → Nat} {c₀ c c' : RAMCfg numRegs}
    (hroom : 3 ≤ room) (_hT : m + iterSum X n ≤ T) (htb : tb + 6 ≤ X (n - (k + 1))) (hn : Fits w n)
    (_hP : FramePre w enc ρ offs hb dst room T c₀)
    (hI : IterInvSum w enc A f x0 n hb dst room m X c₀ (k + 1) s c)
    (hPb : FramePre w enc (.cons s ρ) ((dst + 1) :: offs) hb (dst + 3) (room - 3) tb c)
    (hd : FrameDiscipline w enc t hb (dst + 3) (room - 3) tb c s' c')
    (hs' : s' ∈ gsupp I A (f s)) :
    SafeAll w (copyFin (dst + 3) (dst + 1) ++ iterDec dst) c' ∧
      IterInvSum w enc A f x0 n hb dst room m X c₀ k s'
        (execs (copyFin (dst + 3) (dst + 1) ++ iterDec dst) c') := by
  obtain ⟨hk, hsupp, -, -, hcnt, -, hm⟩ := hI
  have e1 := iterSum_sub_succ X hk
  have e2 := iterSum_le_of_le X (a := n - k) (b := n) (by omega)
  have hmb := Mid.ofDisc hd
  obtain ⟨-, -, -, _, _, hfitb, -⟩ := hPb
  have hfp' : c'.data.regs regFp = c.data.regs regFp := hmb.1
  have hfx : ∀ j, j ≤ dst + 3 → Fits w j ∧ Fits w (c'.data.regs regFp + j) := by
    intro j hj
    rw [hfp']
    unfold Fits at hfitb ⊢; constructor <;> omega
  have hC := copyFin_spec (enc := enc) (dst + 3) hb (dst + 1) s' c' (hfx _ le_rfl).1
    (hfx _ le_rfl).2 (hfx _ (by omega)).1 (hfx _ (by omega)).2 (by rw [hfp']; omega)
    (disc_repr hd)
  obtain ⟨hsC, hfC⟩ := hC
  set c₂ := execs (copyFin (dst + 3) (dst + 1)) c'
  obtain ⟨f1, f2, f3, f4, f5⟩ := hfC
  have hcnt2 : c₂.data.mem (c₂.data.regs regFp + (dst + 2)) = k + 1 := by
    rw [f1, f4 _ (by have := hmb.2.1; omega) (by omega), hfp',
      hmb.2.2.2 _ (by omega) (Or.inl (by omega)), hcnt]
  obtain ⟨d1, d2, d3, d4, d5⟩ := iterDec_facts dst c₂
  have hsD : SafeAll w (iterDec dst) c₂ := by
    refine iterDec_safe dst c₂ (hfx (dst + 2) (by omega)).1
      (by rw [f1]; exact (hfx (dst + 2) (by omega)).2)
      (by have := (hfx 0 (by omega)).1; unfold Fits at this ⊢; omega)
      (by have := (hfx 1 (by omega)).1; unfold Fits at this ⊢; omega) ?_
    rw [hcnt2]; unfold Fits at hn ⊢; omega
  refine ⟨(safeAll_append w _ _ c').2 ⟨hsC, hsD⟩, ?_⟩
  rw [execs_append]
  refine ⟨by omega, ?_, by rw [d4, hcnt2]; simp, d5, by rw [d1, d2, hcnt2]; simp, ?_, ?_⟩
  · rw [show n - k = n - (k + 1) + 1 by omega]
    exact gsupp_iterM_succ A f hsupp hs'
  · rw [d1, d2, d3, Function.update_of_ne (by omega), f1]
    refine Repr_transfer w enc (hp := c₂.data.regs regHp) ?_ le_rfl _ _ _ f5
    intro a _ _
    exact Function.update_of_ne (by have := f1; omega) _ _
  · have hm1 := hmb.widen (dst := dst) (room := room) (by omega) (by omega)
    have hm2 := finPost_mid_in (hm.trans hm1) (dst' := dst + 1) (by omega) (by omega)
      ⟨f1, f2, f3, f4, f5⟩
    have hm3 := mid_upd (j := dst + 2) hm2 (by omega) (by omega) d2 d3 (by rw [d1, hcnt2])
    refine hm3.mono ?_
    rw [copyFin_length]; omega

theorem iter_exit_sum {Γ : List (Ty S)} {t : Ty S}
    {f : t.denote → OracleComp (unifSpec + wireSpec I) t.denote} {ρ : Env Γ} {offs : Slots}
    {x0 s : t.denote} {n hb dst room m T k : Nat} {X : Nat → Nat} {c₀ c : RAMCfg numRegs}
    (hroom : 3 ≤ room) (hT : m + iterSum X n + 6 ≤ T)
    (hP : FramePre w enc ρ offs hb dst room T c₀)
    (hI : IterInvSum w enc A f x0 n hb dst room m X c₀ k s c) (hk0 : k = 0) :
    s ∈ gsupp I A (iterM f n x0) ∧ SafeAll w (copyFin (dst + 1) dst) c ∧
      FrameDiscipline w enc t hb dst room T c₀ s (execs (copyFin (dst + 1) dst) c) := by
  subst hk0
  obtain ⟨-, hsupp, -, -, -, hr, hm⟩ := hI
  simp only [Nat.sub_zero] at hsupp hm
  have hP1 := pre_of_mid hP hm (by omega) le_rfl le_rfl
  obtain ⟨hf, -, -, _, -⟩ := pre_fits hP1
  have hC := copyFin_spec (enc := enc) (dst + 1) hb dst s c (hf 1 (by omega)).1
    (hf 1 (by omega)).2 (by simpa using (hf 0 (by omega)).1)
    (by simpa using (hf 0 (by omega)).2) (by omega) hr
  refine ⟨hsupp, hC.1, FinPost.discipline hm (by omega) hC.2 ?_⟩
  rw [copyFin_length]; omega

theorem iterInvSum_k0 {t : Ty S} {f : t.denote → OracleComp (unifSpec + wireSpec I) t.denote}
    {x0 s : t.denote} {n hb dst room m k : Nat} {X : Nat → Nat} {c₀ c : RAMCfg numRegs}
    (hI : IterInvSum w enc A f x0 n hb dst room m X c₀ k s c)
    (h : k = 0 ∨ condHolds c (.eq r2 r3) = true) : k = 0 := by
  obtain ⟨-, -, h2, h3, -⟩ := hI
  rcases h with h | h
  · exact h
  · simp only [condHolds, decide_eq_true_eq, h2, h3] at h; exact h

variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

theorem iterRound_JSpec_sum {Γ : List (Ty S)} {t : Ty S} (n : Nat) (e : Expr O Γ t)
    (body : Comp O I (t :: Γ) t) (offs : Slots) (dst room o le lb : Nat) (tE : Env Γ → Nat)
    (tb : Env (t :: Γ) → Nat) (tK : Nat → Env Γ → Nat) (hroom : 3 ≤ room)
    (htk : ∀ ρ, ∀ j < n, ∀ a ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
      tb (.cons a ρ) ≤ tK j ρ)
    (hstp : BlockAt p (o + (le + 5) + 1 + lb) (copyFin (dst + 3) (dst + 1) ++ iterDec dst))
    (ρ : Env Γ) (hb : Nat) (c₀ : RAMCfg numRegs)
    (hP : FramePre w enc ρ offs hb dst room (tE ρ + iterSum (fun j => tK j ρ + 17) n + 12) c₀)
    (hfit : compFitsW w enc A (Comp.iter n e body) ρ)
    {Fb : t.denote → RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (t.denote × RAMCfg numRegs))}
    (hB : ∀ s, CompOKGAt w M enc A p (o + (le + 5) + 1) lb body ((dst + 1) :: offs) (dst + 3)
      (room - 3) tb (.cons s ρ) hb (Fb s))
    (k : Nat) (s : t.denote) :
    JSpec (spec := wireSpec I) w M p (o + (le + 5) + 1) (lb + 15)
      (fun c => IterInvSum w enc A (fun a => wireEval body (.cons a ρ)) (e.eval ρ) n hb dst room
        (tE ρ) (fun j => tK j ρ + 17) c₀ (k + 1) s c ∧ condHolds c (.eq r2 r3) = false)
      (fun _ s' c' => IterInvSum w enc A (fun a => wireEval body (.cons a ρ)) (e.eval ρ) n hb dst
        room (tE ρ) (fun j => tK j ρ + 17) c₀ k s' c')
      (tK (n - (k + 1)) ρ + 15) (iterRound dst Fb s) := by
  obtain ⟨hn, _, hfb⟩ := fits_iter.1 hfit
  have hJb := fun s => (hB s).2
  let stp := copyFin (dst + 3) (dst + 1) ++ iterDec dst
  have hS := straight_det (spec := wireSpec I) (w := w) (M := M) stp hstp
  have hlen : stp.length = 15 := by simp [stp]
  rw [hlen] at hS
  have hsI : ∀ c, IterInvSum w enc A (fun a => wireEval body (.cons a ρ)) (e.eval ρ) n hb dst
      room (tE ρ) (fun j => tK j ρ + 17) c₀ (k + 1) s c →
      ValFitsW w enc t s ∧ compFitsW w enc A body (.cons s ρ) ∧
        tb (.cons s ρ) ≤ tK (n - (k + 1)) ρ := by
    intro c hI
    obtain ⟨hk, hs, -⟩ := hI
    have := hfb (n - (k + 1)) (by omega) s hs
    exact ⟨this.1, this.2, htk ρ _ (by omega) s hs⟩
  have hpre : ∀ c, IterInvSum w enc A (fun a => wireEval body (.cons a ρ)) (e.eval ρ) n hb dst
      room (tE ρ) (fun j => tK j ρ + 17) c₀ (k + 1) s c ∧ condHolds c (.eq r2 r3) = false →
      FramePre w enc (.cons s ρ) ((dst + 1) :: offs) hb (dst + 3) (room - 3)
        (tb (.cons s ρ)) c ∧ compFitsW w enc A body (.cons s ρ) := by
    intro c h
    obtain ⟨hv, hc, ht⟩ := hsI c h.1
    exact ⟨iter_bodyPre_sum (X := fun j => tK j ρ + 17) hroom (by omega) (by omega) hP h.1 hv, hc⟩
  have hAll := JSpec.bind ((hJb s).mono' hpre (fun _ _ _ _ h => h)
      (fun c h => (hsI c h.1).2.2))
    (fun v => JSpec.ofDet v (execs stp) hS)
    (fun c₁ _ _ _ h _ hd => by
      obtain ⟨-, -, ht⟩ := hsI c₁ h.1
      exact (iter_step_sum (A := A) (fun a => wireEval body (.cons a ρ))
        (X := fun j => tK j ρ + 17) hroom (by omega) (by omega) hn hP h.1 (hpre c₁ h).1 hd.1 hd.2).1)
  refine hAll.mono (fun _ h => h) ?_ le_rfl
  rintro c v c' h ⟨a, c₁, -, ⟨hd, hg⟩, -, rfl, rfl, -⟩
  obtain ⟨-, -, ht⟩ := hsI c h.1
  exact (iter_step_sum (A := A) (fun a => wireEval body (.cons a ρ))
    (X := fun j => tK j ρ + 17) hroom (by omega) (by omega) hn hP h.1 (hpre c h).1 hd hg).2

theorem CompOKG_iter_sum {Γ : List (Ty S)} {t : Ty S} (n : Nat) (e : Expr O Γ t)
    (body : Comp O I (t :: Γ) t) (offs : Slots) (dst room o le lb : Nat) (tE : Env Γ → Nat)
    (tb : Env (t :: Γ) → Nat) (tK : Nat → Env Γ → Nat) (hroom : 3 ≤ room)
    (htk : ∀ ρ, ∀ j < n, ∀ a ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
      tb (.cons a ρ) ≤ tK j ρ)
    (hE : ExprOK w M enc p o le e offs (dst + 1) (room - 1) tE)
    (hinit : BlockAt p (o + le) (iterInit n dst))
    (hbr : p[o + (le + 5)]? = some (.branch (.eq r2 r3) (o + (le + 5) + (lb + 15) + 2)))
    (hB : CompOKG w M enc A p (o + (le + 5) + 1) lb body ((dst + 1) :: offs) (dst + 3) (room - 3)
      tb)
    (hstp : BlockAt p (o + (le + 5) + 1 + lb) (copyFin (dst + 3) (dst + 1) ++ iterDec dst))
    (hjmp : p[o + (le + 5) + (lb + 15) + 1]? = some (.jump (o + (le + 5))))
    (hfin : BlockAt p (o + (le + 5) + (lb + 15 + 2)) (copyFin (dst + 1) dst)) :
    CompOKG w M enc A p o (le + lb + 28) (Comp.iter n e body) offs dst room
      (fun ρ => tE ρ + iterSum (fun j => tK j ρ + 17) n + 12) := by
  intro ρ hb
  obtain ⟨gE, hgE⟩ := hE ρ hb (spec := wireSpec I)
  choose Fb hB' using fun s : t.denote => hB (.cons s ρ) hb
  refine ⟨iterModel n (e.eval ρ) dst o le lb gE Fb, fun c => ?_, ?_⟩
  · dsimp only [iterModel]
    rw [guardRun_obind]
    simp only [guardRun_pure, obind_pure_comp, Functor.map_map, Option.map_map]
    unfold wireEvalA
    rw [wireEval_iter]
    exact guard_loopN (o + (le + 5)) (lb + 15) (fun a => wireEval body (.cons a ρ)) Fb
      (execs (copyFin (dst + 3) (dst + 1) ++ iterDec dst)) (fun s c => (hB' s).1 c) n (e.eval ρ) _
  · refine JSpec_ofPointwise fun c₀ => ?_
    beta_reduce
    by_cases hP0 : FramePre w enc ρ offs hb dst room (tE ρ + iterSum (fun j => tK j ρ + 17) n + 12) c₀ ∧
        compFitsW w enc A (Comp.iter n e body) ρ
    swap
    · exact JSpec.vacuous fun c h => hP0 (h.1 ▸ h.2)
    obtain ⟨hP, hfit⟩ := hP0
    obtain ⟨hn, hfe, _⟩ := fits_iter.1 hfit
    have hX' := hgE.mono
      (Pre' := fun c => c.pc = o ∧ (c = c₀ ∧
        FramePre w enc ρ offs hb dst room (tE ρ + iterSum (fun j => tK j ρ + 17) n + 12) c ∧
        compFitsW w enc A (Comp.iter n e body) ρ))
      (fun c h => ⟨h.1, FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1)
        h.2.2.1 (Mid.refl dst room c) (Nat.zero_le _) (by omega) (by omega)) (by omega), hfe⟩)
      (fun _ _ _ h => h) le_rfl
    have hIn := straight_det (spec := wireSpec I) (w := w) (M := M) (iterInit n dst) hinit
    rw [iterInit_length] at hIn
    have hXI := seq_det hX' hIn fun c _ h hq => by
      obtain ⟨rfl, hP', -⟩ := h
      exact (iter_init_sum (A := A) (fun a => wireEval body (.cons a ρ))
        (X := fun j => tK j ρ + 17) hroom (by omega) hn hP' hq.2).1
    have hBody := iterRound_JSpec_sum n e body offs dst room o le lb tE tb tK hroom htk hstp ρ hb
      c₀ hP hfit hB'
    have hLoop := JSpec_loopN (spec := wireSpec I) (w := w) (M := M) (p := p) (o := o + (le + 5))
      (lb := lb + 15) (K := n) (cnd := .eq r2 r3)
      (Inv := IterInvSum w enc A (fun a => wireEval body (.cons a ρ)) (e.eval ρ) n hb dst room
        (tE ρ) (fun j => tK j ρ + 17) c₀)
      (s0 := fun _ => e.eval ρ) (tB := fun k => tK (n - (k + 1)) ρ + 15) (FB := iterRound dst Fb)
      hbr hjmp (fun _ _ _ _ hc h => IterInvSum.data hc h)
      (fun _ c h => by obtain ⟨-, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3])
      (fun _ _ c h => by obtain ⟨-, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3])
      hBody
    have hF := straight_det (spec := wireSpec I) (w := w) (M := M) (copyFin (dst + 1) dst) hfin
    rw [copyFin_length] at hF
    have hmid : ∀ (c : RAMCfg numRegs) (a : t.denote) (c₁ : RAMCfg numRegs),
        LoopExit (o + (le + 5)) (lb + 15) (.eq r2 r3)
          (IterInvSum w enc A (fun a => wireEval body (.cons a ρ)) (e.eval ρ) n hb dst room (tE ρ)
            (fun j => tK j ρ + 17) c₀) a c₁ →
        SafeAll w (copyFin (dst + 1) dst) c₁ := by
      intro _ a c₁ hx
      obtain ⟨k, c', hI, hk, rfl⟩ := hx
      exact (iter_exit_sum (X := fun j => tK j ρ + 17) hroom (by omega) hP
        (IterInvSum.data (goto_data c' (o + (le + 5) + (lb + 15) + 2)).symm hI)
        (iterInvSum_k0 hI hk)).2.1
    have hLF := JSpec.bind hLoop (fun v => JSpec.ofDet v (execs (copyFin (dst + 1) dst)) hF)
      fun c a c₁ _ _ _ hx => hmid c a c₁ hx
    have hAll := JSpec_pre hXI hLF fun c _ h hq => by
      obtain ⟨rfl, hP', -⟩ := h
      exact (iter_init_sum (A := A) (fun a => wireEval body (.cons a ρ))
        (X := fun j => tK j ρ + 17) hroom (by omega) hn hP' hq.1.2).2
    rw [show le + 5 + (lb + 15 + 2 + 6) = le + lb + 28 by omega,
      loopT_eq_iterSum (fun j => tK j ρ) n] at hAll
    refine hAll.mono (fun c h => h) ?_ (by omega)
    rintro c v c' ⟨rfl, hP', -⟩ ⟨-, a, c₁, -, ⟨k, c₂, hI, hk, rfl⟩, -, rfl, rfl, -⟩
    obtain ⟨hs, -, hd⟩ := iter_exit_sum (X := fun j => tK j ρ + 17) hroom (by omega) hP'
      (IterInvSum.data (goto_data c₂ (o + (le + 5) + (lb + 15) + 2)).symm hI)
      (iterInvSum_k0 hI hk)
    exact ⟨hd, by rw [wireEval_iter]; exact hs⟩

/-- **`iter` generator with step-varying extra time** (`iterSum (fun k => Y k ρ) n`). -/
theorem genC_iter_sum {B : Nat} {Γ : List (Ty S)} {t : Ty S} (n : Nat) (e : Expr O Γ t)
    (body : Comp O I (t :: Γ) t) {ge gb : Gen} {le re lb rb : Nat} {Xe : Env Γ → Nat}
    {Xb : Env (t :: Γ) → Nat} (Y : Nat → Env Γ → Nat)
    (hE : GenOK w M enc B ge le re Xe e) (hB : GenOKC w M enc A B gb lb rb Xb body)
    (hY : ∀ ρ, ∀ k < n, ∀ a ∈ gsupp I A
      (iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)), Xb (.cons a ρ) ≤ Y k ρ)
    (hB17 : 17 ≤ B) :
    GenOKC w M enc A B (codeIter n ge le gb lb) (le + lb + 28) (max 3 (max (re + 1) (rb + 3)))
      (fun ρ => Xe ρ + iterSum (fun k => Y k ρ) n) (Comp.iter n e body) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE
  obtain ⟨hlB, tb, hbB, okB⟩ := hB
  refine ⟨fun offs dst o => by simp [codeIter, hlE, hlB, copyFin_length]; try omega,
    fun ρ => tE ρ + iterSum (fun k => (B * body.cost + Y k ρ) + 17) n + 12, fun ρ => ?_, ?_⟩
  · have := hbE ρ
    have hn := iterSum_body_overhead body.cost B (fun k => Y k ρ) hB17 n
    have key : B * (Comp.iter n e body).cost = B * e.cost + n * (B * body.cost + B) + B := by
      simp only [Comp.cost]; ring
    beta_reduce
    omega
  intro p offs dst room o hr hblk
  simp only [codeIter] at hblk
  have hlI := iterInit_length n dst
  have hA := hblk.left.left.left.left.left.left
  have hI := blockAt_cast (o + le) hblk.left.left.left.left.left.right (by rw [hlE])
  have hbr := BlockAt.singleton (blockAt_cast (o + (le + 5)) hblk.left.left.left.left.right
    (by simp only [List.length_append, hlE, hlI]))
  have hBd := blockAt_cast (o + (le + 5) + 1) hblk.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlI]; try omega)
  have hS := blockAt_cast (o + (le + 5) + 1 + lb) hblk.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlI, hlB]
        try omega)
  have hj := BlockAt.singleton (blockAt_cast (o + (le + 5) + (lb + 15) + 1) hblk.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlI, hlB,
          copyFin_length, iterDec_length]
        try omega))
  have hF := blockAt_cast (o + (le + 5) + (lb + 15 + 2)) hblk.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlI, hlB,
          copyFin_length, iterDec_length]
        try omega)
  exact CompOKG_iter_sum n e body offs dst room o le lb tE tb
    (fun k ρ => B * body.cost + Y k ρ) (by omega)
    (fun ρ j hj a ha => by have := hbB (.cons a ρ); have := hY ρ j hj a ha; omega)
    (okE p offs (dst + 1) (room - 1) o (by omega) hA) hI hbr
    (okB p ((dst + 1) :: offs) (dst + 3) (room - 3) (o + (le + 5) + 1) (by omega) hBd) hS hj hF

end IterSumTemplate

/-! ## 2. `CompXBSum`, `RedGenOK1Sum`, `RedGenOKSum`, and session-width instances -/

section CompXBSumSection

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Extra-time derivation extending `CompXB` with step-varying `iterSum` on `Comp.iter`. -/
inductive CompXBSum (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → (Env Γ → Nat) → Prop
  | ret {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (X : Env Γ → Nat)
      (h : ∀ ρ, exprExtra E e ρ ≤ X ρ) : CompXBSum A E EC (.ret e) X
  | bind {Γ : List (Ty S)} {t u : Ty S} (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u)
      (Xc : Env Γ → Nat) (Xk : Env (t :: Γ) → Nat) (X : Env Γ → Nat)
      (hc : CompXBSum A E EC c Xc) (hk : CompXBSum A E EC k Xk)
      (h : ∀ ρ, Xc ρ ≤ X ρ ∧ ∀ x ∈ gsupp I A (wireEval c ρ), Xc ρ + Xk (.cons x ρ) ≤ X ρ) :
      CompXBSum A E EC (.bind c k) X
  | ite {Γ : List (Ty S)} {t : Ty S} (b : Expr O Γ .bool) (c d : Comp O I Γ t)
      (Xc Xd X : Env Γ → Nat) (hc : CompXBSum A E EC c Xc) (hd : CompXBSum A E EC d Xd)
      (h : ∀ ρ, exprExtra E b ρ + (if b.eval ρ then Xc ρ else Xd ρ) ≤ X ρ) :
      CompXBSum A E EC (.ite b c d) X
  | caseOpt {Γ : List (Ty S)} {t u : Ty S} (e : Expr O Γ (.opt t)) (n : Comp O I Γ u)
      (s : Comp O I (t :: Γ) u) (Xn : Env Γ → Nat) (Xs : Env (t :: Γ) → Nat) (X : Env Γ → Nat)
      (hn : CompXBSum A E EC n Xn) (hs : CompXBSum A E EC s Xs)
      (h : ∀ ρ, exprExtra E e ρ + Option.elim (e.eval ρ) (Xn ρ) (fun v => Xs (.cons v ρ)) ≤ X ρ) :
      CompXBSum A E EC (.caseOpt e n s) X
  | caseSum {Γ : List (Ty S)} {t u v : Ty S} (e : Expr O Γ (.sum t u)) (l : Comp O I (t :: Γ) v)
      (r : Comp O I (u :: Γ) v) (Xl : Env (t :: Γ) → Nat) (Xr : Env (u :: Γ) → Nat)
      (X : Env Γ → Nat) (hl : CompXBSum A E EC l Xl) (hr : CompXBSum A E EC r Xr)
      (h : ∀ ρ, exprExtra E e ρ +
        Sum.elim (fun a => Xl (.cons a ρ)) (fun b => Xr (.cons b ρ)) (e.eval ρ) ≤ X ρ) :
      CompXBSum A E EC (.caseSum e l r) X
  | sample {Γ : List (Ty S)} (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s)) (X : Env Γ → Nat)
      (h : ∀ ρ, exprExtra E e ρ + EC.sampX s (e.eval ρ) ≤ X ρ) : CompXBSum A E EC (.sample s e) X
  | query {Γ : List (Ty S)} (g : I.Tag) (e : Expr O Γ (I.dom g)) (X : Env Γ → Nat)
      (h : ∀ ρ, exprExtra E e ρ + EC.queryX g (e.eval ρ) ≤ X ρ) : CompXBSum A E EC (.query g e) X
  | iterSum {Γ : List (Ty S)} {t : Ty S} (n : Nat) (e : Expr O Γ t) (body : Comp O I (t :: Γ) t)
      (Xb : Env (t :: Γ) → Nat) (Y : Nat → Env Γ → Nat) (X : Env Γ → Nat)
      (hb : CompXBSum A E EC body Xb)
      (hY : ∀ ρ, ∀ k < n, ∀ a ∈ gsupp I A
        (iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)), Xb (.cons a ρ) ≤ Y k ρ)
      (h : ∀ ρ, exprExtra E e ρ + iterSum (fun k => Y k ρ) n ≤ X ρ) :
      CompXBSum A E EC (.iter n e body) X
  | findM {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
      (p : Comp O I (t :: Γ) .bool) (Xp : Env (t :: Γ) → Nat) (X : Env Γ → Nat)
      (hp : CompXBSum A E EC p Xp)
      (h : ∀ ρ, exprExtra E l ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ)) ≤ X ρ) :
      CompXBSum A E EC (.findM K l p) X
  | anyM {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
      (p : Comp O I (t :: Γ) .bool) (Xp : Env (t :: Γ) → Nat) (X : Env Γ → Nat)
      (hp : CompXBSum A E EC p Xp)
      (h : ∀ ρ, exprExtra E l ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ)) ≤ X ρ) :
      CompXBSum A E EC (.anyM K l p) X
  | mapM {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
      (f : Comp O I (t :: Γ) u) (Xf : Env (t :: Γ) → Nat) (X : Env Γ → Nat)
      (hf : CompXBSum A E EC f Xf)
      (h : ∀ ρ, exprExtra E l ρ + loopX K (l.eval ρ) (fun x => Xf (.cons x ρ)) ≤ X ρ) :
      CompXBSum A E EC (.mapM K l f) X
  | consumeFirstM {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
      (p : Comp O I (t :: Γ) .bool) (mk : Expr O (t :: Γ) t) (Xp : Env (t :: Γ) → Nat)
      (X : Env Γ → Nat) (hp : CompXBSum A E EC p Xp)
      (h : ∀ ρ, exprExtra E l ρ +
        loopX K (l.eval ρ) (fun x => Xp (.cons x ρ) + exprExtra E mk (.cons x ρ)) ≤ X ρ) :
      CompXBSum A E EC (.consumeFirstM K l p mk) X
  | foldM {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t)) (z : Expr O Γ u)
      (f : Comp O I (t :: u :: Γ) u) (Xf : Env (t :: u :: Γ) → Nat) (Y X : Env Γ → Nat)
      (hf : CompXBSum A E EC f Xf)
      (hY : ∀ ρ, ∀ k < K, ∀ x ∈ (l.eval ρ).take K, ∀ acc ∈ gsupp I A
        (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ)
          ((l.eval ρ).take k)), Xf (.cons x (.cons acc ρ)) ≤ Y ρ)
      (h : ∀ ρ, exprExtra E l ρ + exprExtra E z ρ + K * Y ρ ≤ X ρ) :
      CompXBSum A E EC (.foldM K l z f) X

/-- Every standard `CompXB` certificate lifts directly to `CompXBSum` with the same bound. -/
theorem CompXBSum.of_compXB {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → Nat}
    (hX : CompXB A E EC cm X) : CompXBSum A E EC cm X := by
  induction hX with
  | ret e X h => exact .ret e X h
  | bind c k Xc Xk X _ _ h ihc ihk => exact .bind c k Xc Xk X ihc ihk h
  | ite b c d Xc Xd X _ _ h ihc ihd => exact .ite b c d Xc Xd X ihc ihd h
  | caseOpt e n s Xn Xs X _ _ h ihn ihs => exact .caseOpt e n s Xn Xs X ihn ihs h
  | caseSum e l r Xl Xr X _ _ h ihl ihr => exact .caseSum e l r Xl Xr X ihl ihr h
  | sample s e X h => exact .sample s e X h
  | query g e X h => exact .query g e X h
  | iter n e body Xb Y X _ hY h ihb =>
    exact .iterSum n e body Xb (fun _ => Y) X ihb hY fun ρ => by
      rw [iterSum_const]
      exact h ρ
  | findM K l p Xp X _ h ihp => exact .findM K l p Xp X ihp h
  | anyM K l p Xp X _ h ihp => exact .anyM K l p Xp X ihp h
  | mapM K l f Xf X _ h ihf => exact .mapM K l f Xf X ihf h
  | consumeFirstM K l p mk Xp X _ h ihp => exact .consumeFirstM K l p mk Xp X ihp h
  | foldM K l z f Xf Y X _ hY h ihf => exact .foldM K l z f Xf Y X ihf hY h

/-- Monotonicity of `CompXBSum` in the extra-time upper bound `X`. -/
theorem CompXBSum.mono {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X X' : Env Γ → Nat}
    (hX : CompXBSum A E EC cm X) (hle : ∀ ρ, X ρ ≤ X' ρ) : CompXBSum A E EC cm X' := by
  cases hX with
  | ret e X h => exact .ret e X' fun ρ => (h ρ).trans (hle ρ)
  | bind c k Xc Xk X hc hk h =>
    exact .bind c k Xc Xk X' hc hk fun ρ =>
      ⟨(h ρ).1.trans (hle ρ), fun x hx => ((h ρ).2 x hx).trans (hle ρ)⟩
  | ite b c d Xc Xd X hc hd h => exact .ite b c d Xc Xd X' hc hd fun ρ => (h ρ).trans (hle ρ)
  | caseOpt e n s Xn Xs X hn hs h =>
    exact .caseOpt e n s Xn Xs X' hn hs fun ρ => (h ρ).trans (hle ρ)
  | caseSum e l r Xl Xr X hl hr h =>
    exact .caseSum e l r Xl Xr X' hl hr fun ρ => (h ρ).trans (hle ρ)
  | sample s e X h => exact .sample s e X' fun ρ => (h ρ).trans (hle ρ)
  | query g e X h => exact .query g e X' fun ρ => (h ρ).trans (hle ρ)
  | iterSum n e body Xb Y X hb hY h =>
    exact .iterSum n e body Xb Y X' hb hY fun ρ => (h ρ).trans (hle ρ)
  | findM K l p Xp X hp h => exact .findM K l p Xp X' hp fun ρ => (h ρ).trans (hle ρ)
  | anyM K l p Xp X hp h => exact .anyM K l p Xp X' hp fun ρ => (h ρ).trans (hle ρ)
  | mapM K l f Xf X hf h => exact .mapM K l f Xf X' hf fun ρ => (h ρ).trans (hle ρ)
  | consumeFirstM K l p mk Xp X hp h =>
    exact .consumeFirstM K l p mk Xp X' hp fun ρ => (h ρ).trans (hle ρ)
  | foldM K l z f Xf Y X hf hY h =>
    exact .foldM K l z f Xf Y X' hf hY fun ρ => (h ρ).trans (hle ρ)

theorem exprExtra_renameM_eq (E : ExtCode O) :
    ∀ {Γ Δ : List (Ty S)} {ξ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u}
      {t : Ty S} (e : Expr O Γ t) {ρ₁ : Env Γ} {ρ₂ : Env Δ},
      (∀ ⦃u⦄ (v : ReductionDsl.Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) →
      exprExtra E (e.renameM ξ) ρ₂ = exprExtra E e ρ₁ := by
  intro Γ Δ ξ t e
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => intros; rfl
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
    intro _ _ hξ; exact iha hξ
  | op o a iha =>
    intro ρ₁ ρ₂ hξ; dsimp only [Expr.renameM, exprExtra]
    rw [iha hξ, Expr.renameM_eval a hξ]
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | tget a b iha ihb =>
    intro ρ₁ ρ₂ hξ; dsimp only [Expr.renameM, exprExtra]
    rw [iha hξ, ihb hξ]
  | appendL _ a b iha ihb =>
    intro ρ₁ ρ₂ hξ; dsimp only [Expr.renameM, exprExtra]
    rw [iha hξ, ihb hξ]
  | letE a b iha ihb =>
    intro ρ₁ ρ₂ hξ; dsimp only [Expr.renameM, exprExtra]
    rw [iha hξ, Expr.renameM_eval a hξ, ihb (get_liftRen hξ _)]
  | ite c a b ihc iha ihb =>
    intro ρ₁ ρ₂ hξ; dsimp only [Expr.renameM, exprExtra]
    rw [ihc hξ, iha hξ, ihb hξ]
  | caseOpt e n s ihe ihn ihs =>
    intro ρ₁ ρ₂ hξ; dsimp only [Expr.renameM, exprExtra]
    rw [ihe hξ, Expr.renameM_eval e hξ]
    cases e.eval ρ₁ <;>
      [exact congrArg (_ + ·) (ihn hξ);
       exact congrArg (_ + ·) (ihs (get_liftRen hξ _))]
  | caseSum e l r ihe ihl ihr =>
    intro ρ₁ ρ₂ hξ; dsimp only [Expr.renameM, exprExtra]
    rw [ihe hξ, Expr.renameM_eval e hξ]
    cases e.eval ρ₁ <;>
      [exact congrArg (_ + ·) (ihl (get_liftRen hξ _));
       exact congrArg (_ + ·) (ihr (get_liftRen hξ _))]
  | findB _ l q ihl ihq | anyB _ l q ihl ihq | mapB _ l q ihl ihq =>
    intro ρ₁ ρ₂ hξ; dsimp only [Expr.renameM, exprExtra]
    rw [ihl hξ, Expr.renameM_eval l hξ]
    congr 1; congr 1; funext x; exact ihq (get_liftRen hξ x)
  | foldrB _ l z f ihl ihz ihf =>
    intro ρ₁ ρ₂ hξ; dsimp only [Expr.renameM, exprExtra]
    rw [ihl hξ, ihz hξ, Expr.renameM_eval l hξ, Expr.renameM_eval z hξ]
    have hfev : (fun x acc =>
        (f.renameM (liftRen (liftRen ξ))).eval
          (.cons x (.cons acc ρ₂))) =
        (fun x acc => f.eval (.cons x (.cons acc ρ₁))) :=
      funext fun x => funext fun acc =>
        Expr.renameM_eval f (get_liftRen (get_liftRen hξ acc) x)
    have hfx : (fun x acc => exprExtra E
        (f.renameM (liftRen (liftRen ξ)))
        (.cons x (.cons acc ρ₂))) =
        (fun x acc => exprExtra E f (.cons x (.cons acc ρ₁))) :=
      funext fun x => funext fun acc =>
        ihf (get_liftRen (get_liftRen hξ acc) x)
    rw [hfev, hfx]
  | tset m k v ihm ihk ihv =>
    intro ρ₁ ρ₂ hξ; dsimp only [Expr.renameM, exprExtra]
    rw [ihm hξ, ihk hξ, ihv hξ]

private theorem wireEval_renameM_local {Γ Δ : List (Ty S)}
    {ξ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u}
    {t : Ty S} (c : Comp O I Γ t) {ρ₁ : Env Γ} {ρ₂ : Env Δ}
    (hξ : ∀ ⦃u⦄ (v : ReductionDsl.Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) :
    wireEval (c.renameM ξ) ρ₂ = wireEval c ρ₁ := by
  induction c generalizing Δ with
  | ret e => simp [Comp.renameM, wireEval, Expr.renameM_eval e hξ]
  | bind c k ihc ihk =>
    simp only [Comp.renameM, wireEval, ihc hξ]
    exact bind_congr fun x => ihk (ReductionDsl.get_liftRen hξ x)
  | ite b c d ihc ihd =>
    simp only [Comp.renameM, wireEval, Expr.renameM_eval b hξ]
    split_ifs <;> [exact ihc hξ; exact ihd hξ]
  | caseOpt e n s ihn ihs =>
    simp only [Comp.renameM, wireEval, Expr.renameM_eval e hξ]
    cases e.eval ρ₁ with
    | none => exact ihn hξ
    | some x => exact ihs (ReductionDsl.get_liftRen hξ x)
  | caseSum e l r ihl ihr =>
    simp only [Comp.renameM, wireEval, Expr.renameM_eval e hξ]
    cases e.eval ρ₁ with
    | inl x => exact ihl (ReductionDsl.get_liftRen hξ x)
    | inr y => exact ihr (ReductionDsl.get_liftRen hξ y)
  | sample s e => simp only [Comp.renameM, wireEval]; rw [Expr.renameM_eval e hξ]
  | query g e => simp only [Comp.renameM, wireEval]; rw [Expr.renameM_eval e hξ]
  | iter n e body ihb =>
    simp only [Comp.renameM, wireEval, Expr.renameM_eval e hξ]
    have hcongr : ∀ m a,
        iterM (fun a' => wireEval (body.renameM (ReductionDsl.liftRen ξ)) (.cons a' ρ₂)) m a =
          iterM (fun a' => wireEval body (.cons a' ρ₁)) m a := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro a; simp only [iterM, ihb (ReductionDsl.get_liftRen hξ a)]
        exact bind_congr fun b => ihm b
    exact hcongr n (e.eval ρ₁)
  | findM K l p ihp =>
    simp only [Comp.renameM, wireEval, Expr.renameM_eval l hξ]
    have hcongr : ∀ xs,
        ReductionDsl.findML (fun x => wireEval (p.renameM (ReductionDsl.liftRen ξ)) (.cons x ρ₂)) xs =
          ReductionDsl.findML (fun x => wireEval p (.cons x ρ₁)) xs := by
      intro xs; induction xs with
      | nil => rfl
      | cons x xs ih => simp only [ReductionDsl.findML, ihp (ReductionDsl.get_liftRen hξ x), ih]
    exact hcongr _
  | anyM K l p ihp =>
    simp only [Comp.renameM, wireEval, Expr.renameM_eval l hξ]
    have hcongr : ∀ xs,
        ReductionDsl.anyML (fun x => wireEval (p.renameM (ReductionDsl.liftRen ξ)) (.cons x ρ₂)) xs =
          ReductionDsl.anyML (fun x => wireEval p (.cons x ρ₁)) xs := by
      intro xs; induction xs with
      | nil => rfl
      | cons x xs ih => simp only [ReductionDsl.anyML, ihp (ReductionDsl.get_liftRen hξ x), ih]
    exact hcongr _
  | mapM K l f ihf =>
    simp only [Comp.renameM, wireEval, Expr.renameM_eval l hξ]
    have hcongr : ∀ xs,
        ReductionDsl.mapML (fun x => wireEval (f.renameM (ReductionDsl.liftRen ξ)) (.cons x ρ₂)) xs =
          ReductionDsl.mapML (fun x => wireEval f (.cons x ρ₁)) xs := by
      intro xs; induction xs with
      | nil => rfl
      | cons x xs ih => simp only [ReductionDsl.mapML, ihf (ReductionDsl.get_liftRen hξ x), ih]
    exact hcongr _
  | consumeFirstM K l p mk ihp =>
    simp only [Comp.renameM, wireEval, Expr.renameM_eval l hξ]
    have hcongr : ∀ xs,
        ReductionDsl.consumeFirstML
            (fun x => wireEval (p.renameM (ReductionDsl.liftRen ξ)) (.cons x ρ₂))
            (fun x => (mk.renameM (ReductionDsl.liftRen ξ)).eval (.cons x ρ₂)) xs =
          ReductionDsl.consumeFirstML (fun x => wireEval p (.cons x ρ₁))
            (fun x => mk.eval (.cons x ρ₁)) xs := by
      intro xs; induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [ReductionDsl.consumeFirstML, ihp (ReductionDsl.get_liftRen hξ x),
          Expr.renameM_eval mk (ReductionDsl.get_liftRen hξ x), ih]
    exact hcongr _
  | foldM K l z f ihf =>
    simp only [Comp.renameM, wireEval, Expr.renameM_eval l hξ, Expr.renameM_eval z hξ]
    have hcongr : ∀ b xs,
        foldML (fun x acc =>
            wireEval (f.renameM (ReductionDsl.liftRen (ReductionDsl.liftRen ξ)))
              (.cons x (.cons acc ρ₂))) b xs =
          foldML (fun x acc => wireEval f (.cons x (.cons acc ρ₁))) b xs := by
      intro b xs; induction xs generalizing b with
      | nil => rfl
      | cons x xs ih =>
        simp only [foldML,
          ihf (ReductionDsl.get_liftRen (ReductionDsl.get_liftRen hξ b) x)]
        exact bind_congr fun b' => ih b'
    exact hcongr _ _

/-- Pull back an environment `ρ : Env Δ` along a variable renaming `ξ : Var Γ → Var Δ`. -/
@[expose] def envRen : {Γ Δ : List (Ty S)} →
    (∀ ⦃u⦄, Var Γ u → Var Δ u) → Env Δ → Env Γ
  | [], _, _, _ => .nil
  | _ :: _, _, ξ, ρ => .cons (ρ.get (ξ .zero)) (envRen (fun _ v => ξ (.succ v)) ρ)

private theorem envRen_get {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ : Env Δ) :
    ∀ ⦃u⦄ (v : Var Γ u), ρ.get (ξ v) = (envRen ξ ρ).get v := by
  induction Γ with
  | nil => intro _ v; exact nomatch v
  | cons _ _ ih =>
    intro _ v
    cases v with
    | zero => rfl
    | succ v' => exact ih (fun _ w => ξ (.succ w)) v'

private theorem envRen_cons {Γ Δ : List (Ty S)} {a : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (x : a.denote) (ρ : Env Δ) :
    envRen (fun _ v => .succ (ξ v)) (.cons x ρ) = envRen ξ ρ := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih =>
    dsimp only [envRen]
    exact congrArg (Env.cons _) (ih (fun _ v => ξ (.succ v)))

@[simp] private theorem envRen_liftRen {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (x : t.denote) (ρ : Env Δ) :
    envRen (liftRen ξ) (.cons x ρ) = .cons x (envRen ξ ρ) :=
  congrArg (Env.cons x) (envRen_cons ξ x ρ)

/-- Transfer `CompXBSum` along any variable renaming `ξ` (in particular `compWkTop1`). -/
theorem CompXBSum.renameM {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ Δ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → Nat}
    (hX : CompXBSum A E EC cm X) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    CompXBSum A E EC (cm.renameM ξ) (fun ρ => X (envRen ξ ρ)) := by
  induction hX generalizing Δ with
  | ret e X h =>
    refine .ret _ _ fun ρ => ?_
    rw [exprExtra_renameM_eq E e (envRen_get ξ ρ)]
    exact h _
  | bind c k Xc Xk X _ _ h ihc ihk =>
    refine .bind _ _ _ _ _ (ihc ξ) (ihk (liftRen ξ)) fun ρ => ⟨(h _).1, fun x hx => ?_⟩
    rw [wireEval_renameM_local c (envRen_get ξ ρ)] at hx
    simp only [envRen_liftRen]
    exact (h _).2 x hx
  | ite b c d Xc Xd X _ _ h ihc ihd =>
    refine .ite _ _ _ _ _ _ (ihc ξ) (ihd ξ) fun ρ => ?_
    rw [exprExtra_renameM_eq E b (envRen_get ξ ρ), Expr.renameM_eval b (envRen_get ξ ρ)]
    exact h _
  | caseOpt e n s Xn Xs X _ _ h ihn ihs =>
    refine .caseOpt _ _ _ _ _ _ (ihn ξ) (ihs (liftRen ξ)) fun ρ => ?_
    rw [exprExtra_renameM_eq E e (envRen_get ξ ρ), Expr.renameM_eval e (envRen_get ξ ρ)]
    simp only [envRen_liftRen]
    exact h _
  | caseSum e l r Xl Xr X _ _ h ihl ihr =>
    refine .caseSum _ _ _ _ _ _ (ihl (liftRen ξ)) (ihr (liftRen ξ))
      fun ρ => ?_
    rw [exprExtra_renameM_eq E e (envRen_get ξ ρ), Expr.renameM_eval e (envRen_get ξ ρ)]
    simp only [envRen_liftRen]
    exact h _
  | sample s e X h =>
    refine .sample _ _ _ fun ρ => ?_
    rw [exprExtra_renameM_eq E e (envRen_get ξ ρ), Expr.renameM_eval e (envRen_get ξ ρ)]
    exact h _
  | query g e X h =>
    refine .query _ _ _ fun ρ => ?_
    rw [exprExtra_renameM_eq E e (envRen_get ξ ρ), Expr.renameM_eval e (envRen_get ξ ρ)]
    exact h _
  | iterSum n e body Xb Y X _ hY h ihb =>
    refine .iterSum n _ _ _ (fun k ρ => Y k (envRen ξ ρ)) _
      (ihb (liftRen ξ)) (fun ρ k hk a ha => ?_) fun ρ => ?_
    · have hwev : (fun a' => wireEval (body.renameM (liftRen ξ)) (.cons a' ρ)) =
          (fun a' => wireEval body (.cons a' (envRen ξ ρ))) :=
        funext fun a' => wireEval_renameM_local body (get_liftRen (envRen_get ξ ρ) a')
      rw [hwev, Expr.renameM_eval e (envRen_get ξ ρ)] at ha
      simp only [envRen_liftRen]
      exact hY _ k hk a ha
    · rw [exprExtra_renameM_eq E e (envRen_get ξ ρ)]
      exact h _
  | findM K l p Xp X _ h ihp =>
    refine .findM K _ _ _ _ (ihp (liftRen ξ)) fun ρ => ?_
    rw [exprExtra_renameM_eq E l (envRen_get ξ ρ), Expr.renameM_eval l (envRen_get ξ ρ)]
    simp only [envRen_liftRen]
    exact h _
  | anyM K l p Xp X _ h ihp =>
    refine .anyM K _ _ _ _ (ihp (liftRen ξ)) fun ρ => ?_
    rw [exprExtra_renameM_eq E l (envRen_get ξ ρ), Expr.renameM_eval l (envRen_get ξ ρ)]
    simp only [envRen_liftRen]
    exact h _
  | mapM K l f Xf X _ h ihf =>
    refine .mapM K _ _ _ _ (ihf (liftRen ξ)) fun ρ => ?_
    rw [exprExtra_renameM_eq E l (envRen_get ξ ρ), Expr.renameM_eval l (envRen_get ξ ρ)]
    simp only [envRen_liftRen]
    exact h _
  | consumeFirstM K l p mk Xp X _ h ihp =>
    refine .consumeFirstM K _ _ _ _ _ (ihp (liftRen ξ)) fun ρ => ?_
    rw [exprExtra_renameM_eq E l (envRen_get ξ ρ), Expr.renameM_eval l (envRen_get ξ ρ)]
    simp only [envRen_liftRen]
    have hmk : (fun x =>
        Xp (.cons x (envRen ξ ρ)) +
          exprExtra E (mk.renameM (liftRen ξ)) (.cons x ρ)) =
        (fun x =>
          Xp (.cons x (envRen ξ ρ)) +
            exprExtra E mk (.cons x (envRen ξ ρ))) :=
      funext fun x => congrArg (_ + ·)
        (exprExtra_renameM_eq E mk (get_liftRen (envRen_get ξ ρ) x))
    rw [hmk]
    exact h _
  | foldM K l z f Xf Y X _ hY h ihf =>
    refine .foldM K _ _ _ _ (fun ρ => Y (envRen ξ ρ)) _
      (ihf (liftRen (liftRen ξ)))
      (fun ρ k hk x hx acc hacc => ?_) fun ρ => ?_
    · rw [Expr.renameM_eval l (envRen_get ξ ρ)] at hx hacc
      rw [Expr.renameM_eval z (envRen_get ξ ρ)] at hacc
      have hwev : (fun x' acc' =>
          wireEval (f.renameM (liftRen (liftRen ξ)))
            (.cons x' (.cons acc' ρ))) =
          (fun x' acc' =>
            wireEval f (.cons x' (.cons acc' (envRen ξ ρ)))) :=
        funext fun x' => funext fun acc' =>
          wireEval_renameM_local f
            (get_liftRen (get_liftRen (envRen_get ξ ρ) acc') x')
      rw [hwev] at hacc
      simp only [envRen_liftRen]
      exact hY _ k hk x hx acc hacc
    · rw [exprExtra_renameM_eq E l (envRen_get ξ ρ), exprExtra_renameM_eq E z (envRen_get ξ ρ)]
      exact h _

end CompXBSumSection

section RedGenSum

variable {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- 1-stage `RedGenOK1` accepting `CompXBSum`. -/
structure RedGenOK1Sum {O : Ops S} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} (B w : Nat) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) : Prop where
  init : ∀ {X}, CompXBSum A E EC R.init X →
    GenOKC w M enc A B (compileComp w E EC R.init) (compLen E EC R.init) (compReq E EC R.init) X
      R.init
  handle : ∀ {X}, CompXBSum A E EC R.handle X →
    GenOKC w M enc A B (compileComp w E EC R.handle) (compLen E EC R.handle)
      (compReq E EC R.handle) X R.handle
  finish : ∀ {X}, CompXBSum A E EC R.finish X →
    GenOKC w M enc A B (compileComp w E EC R.finish) (compLen E EC R.finish)
      (compReq E EC R.finish) X R.finish

/-- 2-stage `RedGenOK` accepting `CompXBSum`. -/
structure RedGenOKSum {O : Ops S} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} (B w : Nat) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) : Prop where
  init : ∀ {X}, CompXBSum A E EC R.init X →
    GenOKC w M enc A B (compileComp w E EC R.init) (compLen E EC R.init) (compReq E EC R.init) X
      R.init
  handlePre : ∀ {X}, CompXBSum A E EC R.handlePre X →
    GenOKC w M enc A B (compileComp w E EC R.handlePre) (compLen E EC R.handlePre)
      (compReq E EC R.handlePre) X R.handlePre
  chDone : ∀ {X}, CompXBSum A E EC R.chDone X →
    GenOKC w M enc A B (compileComp w E EC R.chDone) (compLen E EC R.chDone)
      (compReq E EC R.chDone) X R.chDone
  resume : ∀ {X}, CompXBSum A E EC R.resume X →
    GenOKC w M enc A B (compileComp w E EC R.resume) (compLen E EC R.resume)
      (compReq E EC R.resume) X R.resume
  handlePost : ∀ {X}, CompXBSum A E EC R.handlePost X →
    GenOKC w M enc A B (compileComp w E EC R.handlePost) (compLen E EC R.handlePost)
      (compReq E EC R.handlePost) X R.handlePost
  finish : ∀ {X}, CompXBSum A E EC R.finish X →
    GenOKC w M enc A B (compileComp w E EC R.finish) (compLen E EC R.finish)
      (compReq E EC R.finish) X R.finish

private theorem sumInl_comp_okOn_sum {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {P₁ : O₁.Op → Prop}
    (E₁ : ExtCode O₁) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (U : I.Tag → Prop) (hE₁ : ExtOKOn P₁ w M enc B E₁)
    (hsc : SampCodeOK (O := O₁.sum O₂) w M enc A B sc)
    (hqc : QueryCodeOKOn (O := O₁.sum O₂) w M enc A B U qc)
    (hmc : CompMapCfmOK (O := O₁.sum O₂) w M enc A B mc)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp (Ops.sum O₁ O₂) I Γ t} {X : Env Γ → Nat}
    (hX : CompXBSum A (ExtCode.sumInl O₂ E₁) (asmExtCodeC sc qc mc) cm X)
    (hOc : CompOps (Sum.elim P₁ (fun _ => False)) cm) (hUc : QueriesIn U cm) :
    GenOKC w M enc A B (compileComp w (ExtCode.sumInl O₂ E₁) (asmExtCodeC sc qc mc) cm)
      (compLen (ExtCode.sumInl O₂ E₁) (asmExtCodeC sc qc mc) cm)
      (compReq (ExtCode.sumInl O₂ E₁) (asmExtCodeC sc qc mc) cm) X cm := by
  have hExpr := fun {Γ' : List (Ty S)} {t' : Ty S} (e : Expr (Ops.sum O₁ O₂) Γ' t')
      (he : ExprOps (Sum.elim P₁ (fun _ => False)) e) =>
    compileExpr_sumInl_okOn (O₂ := O₂) (M := M) (enc := enc) E₁ hE₁ hB hw e he
  revert hOc hUc
  induction hX with
  | ret e X h =>
    intro hO' _
    obtain ⟨hl, time, hb, ok⟩ := hExpr e hO'
    refine ⟨hl, time, fun ρ => ?_, fun p offs dst room o hr hblk =>
      CompOKG_ret e (ok p offs dst room o hr hblk)⟩
    have := hb ρ; have := h ρ; simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega
  | bind c k _ _ _ _ _ h ihc ihk =>
    intro hO' hU'; exact genC_bind c k (ihc hO'.1 hU'.1) (ihk hO'.2 hU'.2) h (by omega)
  | ite b c d _ _ _ _ _ h ihc ihd =>
    intro hO' hU'
    exact (genC_ite b c d (hExpr b hO'.1) (ihc hO'.2.1 hU'.1) (ihd hO'.2.2 hU'.2)
      (by omega)).mono_X h
  | caseOpt e n s _ _ _ _ _ h ihn ihs =>
    intro hO' hU'
    exact (genC_caseOpt e n s (hExpr e hO'.1) (ihn hO'.2.1 hU'.1) (ihs hO'.2.2 hU'.2)
      (by omega)).mono_X h
  | caseSum e l r _ _ _ _ _ h ihl ihr =>
    intro hO' hU'
    exact (genC_caseSum e l r (hExpr e hO'.1) (ihl hO'.2.1 hU'.1) (ihr hO'.2.2 hU'.2)
      (by omega)).mono_X h
  | sample s e _ h =>
    intro hO' _; exact (genC_sample s e hsc (hExpr e hO')).mono_X h
  | query g e _ h =>
    intro hO' hU'; exact (genC_queryAt g e (hqc g hU') (hExpr e hO')).mono_X h
  | iterSum n e body _ Y _ _ hY h ihb =>
    intro hO' hU'
    exact (genC_iter_sum n e body Y (hExpr e hO'.1) (ihb hO'.2 hU') hY (by omega)).mono_X h
  | findM K l p _ _ _ h ihp =>
    intro hO' hU'
    exact (genC_findM K l p (hExpr l hO'.1) (ihp hO'.2 hU') (by omega)).mono_X h
  | anyM K l p _ _ _ h ihp =>
    intro hO' hU'
    exact (genC_anyM K l p (hExpr l hO'.1) (ihp hO'.2 hU') (by omega)).mono_X h
  | mapM K l f _ _ _ h ihf =>
    intro hO' hU'
    exact (hmc.mapM_ok K l f _ _ _ _ _ _ _ _ (hExpr l hO'.1) (ihf hO'.2 hU')).mono_X h
  | consumeFirstM K l p mk _ _ _ h ihp =>
    intro hO' hU'
    exact (hmc.consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ (hExpr l hO'.1)
      (ihp hO'.2.1 hU') (hExpr mk hO'.2.2)).mono_X h
  | foldM K l z f _ Y _ _ hY h ihf =>
    intro hO' hU'
    exact (genC_foldM K l z f Y (hExpr l hO'.1) (hExpr z hO'.2.1) (ihf hO'.2.2 hU') hY
      (by omega)).mono_X h

theorem sumInl_gen_of_asmOn_ops_sum {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {P₁ : O₁.Op → Prop}
    (E₁ : ExtCode O₁) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (U : I.Tag → Prop) {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S}
    (R : CostedReduction (Ops.sum O₁ O₂) I G Cd rIn aIn aOut out)
    (hE₁ : ExtOKOn P₁ w M enc B E₁) (hsc : SampCodeOK (O := O₁.sum O₂) w M enc A B sc)
    (hqc : QueryCodeOKOn (O := O₁.sum O₂) w M enc A B U qc)
    (hmc : CompMapCfmOK (O := O₁.sum O₂) w M enc A B mc)
    (hO : RedOps (Sum.elim P₁ (fun _ => False)) R) (hU : RedQueriesIn U R)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) :
    RedGenOK1Sum B w M enc A (ExtCode.sumInl O₂ E₁) (asmExtCodeC sc qc mc) R where
  init hX := sumInl_comp_okOn_sum E₁ sc qc mc U hE₁ hsc hqc hmc hB hw hX hO.1 hU.init
  handle hX := sumInl_comp_okOn_sum E₁ sc qc mc U hE₁ hsc hqc hmc hB hw hX hO.2.1 hU.handle
  finish hX := sumInl_comp_okOn_sum E₁ sc qc mc U hE₁ hsc hqc hmc hB hw hX hO.2.2 hU.finish

theorem sumInl_gen2_of_asmOn_ops_sum {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {P₁ : O₁.Op → Prop}
    (E₁ : ExtCode O₁) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (U : I.Tag → Prop) {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction (Ops.sum O₁ O₂) I G Cd rIn aIn aOut ch rIn2 out)
    (hE₁ : ExtOKOn P₁ w M enc B E₁) (hsc : SampCodeOK (O := O₁.sum O₂) w M enc A B sc)
    (hqc : QueryCodeOKOn (O := O₁.sum O₂) w M enc A B U qc)
    (hmc : CompMapCfmOK (O := O₁.sum O₂) w M enc A B mc)
    (hO : Red2Ops (Sum.elim P₁ (fun _ => False)) R) (hU : RedQueriesIn2 U R)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) :
    RedGenOKSum B w M enc A (ExtCode.sumInl O₂ E₁) (asmExtCodeC sc qc mc) R where
  init hX := sumInl_comp_okOn_sum E₁ sc qc mc U hE₁ hsc hqc hmc hB hw hX hO.1 hU.init
  handlePre hX := sumInl_comp_okOn_sum E₁ sc qc mc U hE₁ hsc hqc hmc hB hw hX hO.2.1 hU.handlePre
  chDone hX := sumInl_comp_okOn_sum E₁ sc qc mc U hE₁ hsc hqc hmc hB hw hX hO.2.2.1 hU.chDone
  resume hX := sumInl_comp_okOn_sum E₁ sc qc mc U hE₁ hsc hqc hmc hB hw hX hO.2.2.2.1 hU.resume
  handlePost hX :=
    sumInl_comp_okOn_sum E₁ sc qc mc U hE₁ hsc hqc hmc hB hw hX hO.2.2.2.2.1 hU.handlePost
  finish hX := sumInl_comp_okOn_sum E₁ sc qc mc U hE₁ hsc hqc hmc hB hw hX hO.2.2.2.2.2 hU.finish

end RedGenSum

theorem slotWireRed_gen_sum_session {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (m : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    RedGenOK1Sum 35 w RAMMacros.none (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      ((fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).slotWireRed m).E
      ((fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).slotWireRed m).EC
      (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
        (reSampR (fsSampFn ℓ Pt w hw0)
          ((fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB)
            (fsQ q)).slotWireRed m))) := by
  have hw := hWin.1
  have hw192 := hWin.2
  intro hw0 instDom instPair
  exact sumInl_gen_of_asmOn_ops_sum _ _ _ _
    (fun (g : (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)).Tag) =>
      g.isLeft = true) _
    (fsPure_extOK35 ℓ Pt w hw)
    (by rw [← sEnc_eq_aEnc]; exact fsAdvSampCode_ok35 ℓ Pt C encT (SlotG Pt ℓ) hw _ rfl)
    (slotOtccaQC_ok C encT hw0 hw hw192 hPtL (ptBitsOf_spec hPtF).2
      (fits_fsPrimAnsCap hWin hℓ hW) (fits_fsSlotAnsCap hWin hℓ hW))
    (concreteCompMapCfmCode_ok (by omega))
    (slotWireRedR_ops C encT (idsOf idA idB) hw0 (fsQ q) m)
    (redQueriesIn_liftRestRed_isLeft _ _ _ _ _)
    (by omega) (by omega)

theorem lSaltRed_gen_sum_session {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := padDomCodec ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
      (saltPrfWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
      (saltPrfWireSurjR ℓ Pt w hw0)
    RedGenOK1Sum 35 w RAMMacros.none (aEnc ℓ Pt) (fsSaltPadA ℓ Pt C encT w hw0 n)
      (fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).lSaltRed.E
      (fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).lSaltRed.EC
      (fsLiftRest1 ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
        (reSampR (fsSampFn ℓ Pt w hw0)
          (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB)
            (fsQ q)).lSaltRed)) := by
  have hw := hWin.1
  have hw192 := hWin.2
  intro hw0 instDom instPair
  exact sumInl_gen_of_asmOn_ops_sum _ _ _ _
    (fun (g : (fsPadIface ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)).Tag) =>
      g.isLeft = true) _
    (fsPure_extOK35 ℓ Pt w hw)
    (by rw [← sEnc_eq_aEnc]; exact fsAdvSampCode_ok35 ℓ Pt C encT SaltPrfG hw _ rfl)
    (saltPrfQC_ok C encT hw0 hw hw192 hPtL (ptBitsOf_spec hPtF).2 (fits_fsPrimAnsCap hWin hℓ hW))
    (concreteCompMapCfmCode_ok (by omega))
    (lSaltRedR_ops C encT (idsOf idA idB) hw0 (fsQ q))
    (redQueriesIn_liftRestRed_isLeft _ _ _ _ _)
    (by omega) (by omega)

theorem prgRedZero_gen_sum_session {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (m : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := coinDomCodecR ℓ Pt C encT w hw0
    let _ := coinPairCodecR ℓ Pt C encT w hw0
    RedGenOKSum 35 w RAMMacros.none (aEnc ℓ Pt) (fsCoinPadA ℓ Pt C encT w hw0 n)
      ((fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).prgRedZero m).E
      ((fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).prgRedZero m).EC
      (fsLiftCoin2R ℓ Pt C encT w hw0
        (reSampR2 (fsSampFn ℓ Pt w hw0)
          ((fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB)
            (fsQ q)).prgRedZero m))) := by
  have hw := hWin.1
  have hw192 := hWin.2
  intro hw0 instDom instPair
  exact sumInl_gen2_of_asmOn_ops_sum _ _ _ _
    (fun (g : (fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag) => g.isLeft = true) _
    (fsPure_extOK35 ℓ Pt w hw)
    (by rw [← sEnc_eq_aEnc]; exact fsCoinSampCode_ok35 ℓ Pt C encT hw _)
    (fsCoinQC_ok C encT hw0 hw hw192 hPtL (ptBitsOf_spec hPtF).2 (fits_fsPrimAnsCap hWin hℓ hW))
    (concreteCompMapCfmCode_ok (by omega))
    (prgRedZeroR_ops C encT (idsOf idA idB) hw0 (fsQ q) m)
    (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _)
    (by omega) (by omega)

theorem prgRedAuth_gen_sum_session {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (m : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := coinDomCodecR ℓ Pt C encT w hw0
    let _ := coinPairCodecR ℓ Pt C encT w hw0
    RedGenOKSum 35 w RAMMacros.none (aEnc ℓ Pt) (fsCoinPadA ℓ Pt C encT w hw0 n)
      ((fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).prgRedAuth m).E
      ((fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).prgRedAuth m).EC
      (fsLiftCoin2R ℓ Pt C encT w hw0
        (reSampR2 (fsSampFn ℓ Pt w hw0)
          ((fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB)
            (fsQ q)).prgRedAuth m))) := by
  have hw := hWin.1
  have hw192 := hWin.2
  intro hw0 instDom instPair
  exact sumInl_gen2_of_asmOn_ops_sum _ _ _ _
    (fun (g : (fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag) => g.isLeft = true) _
    (fsPure_extOK35 ℓ Pt w hw)
    (by rw [← sEnc_eq_aEnc]; exact fsCoinSampCode_ok35 ℓ Pt C encT hw _)
    (fsCoinQC_ok C encT hw0 hw hw192 hPtL (ptBitsOf_spec hPtF).2 (fits_fsPrimAnsCap hWin hℓ hW))
    (concreteCompMapCfmCode_ok (by omega))
    (prgRedAuthR_ops C encT (idsOf idA idB) hw0 (fsQ q) m)
    (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _)
    (by omega) (by omega)

theorem multiRed_gen_sum_session {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (la : Bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    RedGenOKSum 35 w RAMMacros.none (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      ((fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).multiRed la).E
      ((fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).multiRed la).EC
      (fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
        (reSampR2 (fsSampFn ℓ Pt w hw0)
          ((fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB)
            (fsQ q)).multiRed la))) := by
  have hw := hWin.1
  have hw192 := hWin.2
  intro hw0 instDom instPair
  exact sumInl_gen2_of_asmOn_ops_sum _ _ _ _
    (fun (g : (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)).Tag) =>
      g.isLeft = true) _
    (fsPure_extOK35 ℓ Pt w hw)
    (by rw [← sEnc_eq_aEnc]; exact fsAdvSampCode_ok35 ℓ Pt C encT (SlotG Pt ℓ) hw _ rfl)
    (slotOtccaQC_ok C encT hw0 hw hw192 hPtL (ptBitsOf_spec hPtF).2
      (fits_fsPrimAnsCap hWin hℓ hW) (fits_fsSlotAnsCap hWin hℓ hW))
    (concreteCompMapCfmCode_ok (by omega))
    (multiRedR_ops C encT (idsOf idA idB) hw0 (fsQ q) la)
    (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _)
    (by omega) (by omega)

theorem multiRedAuth_gen_sum_session {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (la : Bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    RedGenOKSum 35 w RAMMacros.none (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      ((fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).multiRedAuth la).E
      ((fsCompileCodeInst ℓ Pt C idA idB encT w hw0 n q).multiRedAuth la).EC
      (fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
        (reSampR2 (fsSampFn ℓ Pt w hw0)
          ((fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB)
            (fsQ q)).multiRedAuth la))) := by
  have hw := hWin.1
  have hw192 := hWin.2
  intro hw0 instDom instPair
  exact sumInl_gen2_of_asmOn_ops_sum _ _ _ _
    (fun (g : (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)).Tag) =>
      g.isLeft = true) _
    (fsPure_extOK35 ℓ Pt w hw)
    (by rw [← sEnc_eq_aEnc]; exact fsAdvSampCode_ok35 ℓ Pt C encT (SlotG Pt ℓ) hw _ rfl)
    (slotOtccaQC_ok C encT hw0 hw hw192 hPtL (ptBitsOf_spec hPtF).2
      (fits_fsPrimAnsCap hWin hℓ hW) (fits_fsSlotAnsCap hWin hℓ hW))
    (concreteCompMapCfmCode_ok (by omega))
    (multiRedAuthR_ops C encT (idsOf idA idB) hw0 (fsQ q) la)
    (redQueriesIn2_liftRestRed2_isLeft _ _ _ _ _)
    (by omega) (by omega)

/-! ## 3. `NatCodecHolesRBSum.toRBG` (1-stage) and `NatCodecHoles2RBTSum.toRYBT` (2-stage) -/

section NativePhaseCodecSum

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- `CompXBSum`-parameterized 1-stage native codec holes bundle (`SpkExtCode.NatCodecHolesRB`
with `RedGenOK1Sum` + `CompXBSum`), discharging `FsSimW.RedHolesRBG` directly. -/
structure NatCodecHolesRBSum {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S}
    (B w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (Q_in : G.Domain → Prop) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF Δ : Nat)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (Reach : Nat → R.σ.denote → Prop) (x : rIn.denote) (qFuel : Nat) : Prop where
  hw0 : 0 < w
  extOK : ExtOKOn (fun _ => False) w M enc B E
  gen : 28 ≤ B → 23 * w + 30 ≤ 128 * B → RedGenOK1Sum B w M enc A E EC R
  xInit : ∃ X, CompXBSum A E EC R.init X ∧ X (.cons x .nil) ≤ xI
  xStep : ∃ X, CompXBSum A E EC R.handle X ∧ ∀ n q snap s, n < qFuel → Q_in q →
    InvN w enc HB Δ qFuel R.σ (n + 1) snap s → Reach (n + 1) s →
    X (.cons s (.cons (Cd.qenc q) .nil)) ≤ xS
  xFin : ∃ X, CompXBSum A E EC R.finish X ∧ ∀ n snap s b, n ≤ qFuel →
    InvN w enc HB Δ qFuel R.σ n snap s → Reach n s → X (.cons s (.cons b .nil)) ≤ xF
  layInit : LayoutOK FB HB dst (compReq E EC R.init)
  layStep : LayoutOK FB HB dst (compReq E EC R.handle)
  layFin : LayoutOK FB HB dst (compReq E EC R.finish)
  width : Fits w (Hmax HB Δ qFuel + cc.tS)
  ΔInit : cc.tD + (B * R.init.cost + xI) ≤ Δ
  ΔStep : cc.tD + (B * R.handle.cost + xS) ≤ Δ
  ΔFin : cc.tD + (B * R.finish.cost + xF) ≤ Δ
  desInit : ∃ InD : List Bool → rIn.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).init R.init) 1
      (cc.desLen rIn) HB cc.tD rIn InD ∧
    InD (ws.cIn.encode x) x ∧ InOK w HB (ws.cIn.encode x)
  desStep : ∃ InD : List Bool → Cd.Q.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).step R.handle) 0
      (cc.desLen Cd.Q) HB cc.tD Cd.Q InD ∧
    ∀ q, Q_in q → InD (ws.game.encQ q) (Cd.qenc q) ∧ InOK w HB (ws.game.encQ q)
  desFin : ∃ InD : List Bool → aOut.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).fin R.finish) 0
      (cc.desLen aOut) HB cc.tD aOut InD ∧
    ∀ b, InD (ws.cAOut.encode b) b ∧ InOK w HB (ws.cAOut.encode b)
  serInit : ∃ Out : List Bool → aIn.denote → Prop,
    SerNatOKP (spec := wireSpec I) w M enc
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).init R.init)
      (1 + cc.desLen rIn + 5 + compLen E EC R.init + 7 + 2) (cc.serLen aIn) HB
      (Hmax HB Δ qFuel) cc.tS aIn (fun _ => True) (fun _ => True) Out ∧
    ∀ bs r, Out bs r → ws.cAIn.decodeOut bs = r
  serStep : ∀ n q s, n < qFuel → Q_in q → Reach (n + 1) s →
    ∃ (P_out : Cd.R.denote → Prop) (Out : List Bool → Cd.R.denote → Prop),
      (∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc q) .nil))), P_out v.1) ∧
      SerNatOKP (spec := wireSpec I) w M enc
        (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).step R.handle)
        (cc.desLen Cd.Q + 5 + compLen E EC R.handle + 7 + 2) (cc.serLen Cd.R) HB
        (Hmax HB Δ qFuel) cc.tS Cd.R P_out
        (fun c => Repr w enc HB (c.data.regs regHp) c.data.mem Cd.Q (Cd.qenc q)
          (c.data.mem (FB + 1))) Out ∧
      ∀ bs v, v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc q) .nil))) →
        Out bs v.1 → ws.game.decR q bs = Cd.rdec q v.1
  serFin : ∀ n s b, n ≤ qFuel → Reach n s →
    ∃ (P_out : out.denote → Prop) (Out : List Bool → out.denote → Prop),
      (∀ v ∈ gsupp I A (wireEval R.finish (.cons s (.cons b .nil))), P_out v) ∧
      SerNatOKP (spec := wireSpec I) w M enc
        (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).fin R.finish)
        (cc.desLen aOut + 5 + compLen E EC R.finish + 3 + 2) (cc.serLen out) HB
        (Hmax HB Δ qFuel) cc.tS out P_out (fun _ => True) Out ∧
      ∀ bs v, v ∈ gsupp I A (wireEval R.finish (.cons s (.cons b .nil))) →
        Out bs v → ws.cOut.decodeOut bs = v
  fitsInit : compFitsW w enc A R.init (.cons x .nil)
  fitsStep : ∀ n q snap s, n < qFuel → Q_in q → InvN w enc HB Δ qFuel R.σ (n + 1) snap s →
    Reach (n + 1) s → compFitsW w enc A R.handle (.cons s (.cons (Cd.qenc q) .nil))
  fitsFin : ∀ n snap s b, n ≤ qFuel → InvN w enc HB Δ qFuel R.σ n snap s → Reach n s →
    compFitsW w enc A R.finish (.cons s (.cons b .nil))
  reachInit : ∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), Reach qFuel v.2
  reachStep : ∀ n s, n < qFuel → Reach (n + 1) s → ∀ t, Q_in t →
    ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach n v.2

theorem NatCodecHolesRBSum.toRBG {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S}
    {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Q_in : G.Domain → Prop} {E : ExtCode O} {EC : ExtCodeC O I}
    {R : CostedReduction O I G Cd rIn aIn aOut out} {cc : CodecCode S} {FB HB dst xI xS xF Δ : Nat}
    {ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote}
    {Reach : Nat → R.σ.denote → Prop} {x : rIn.denote} {qFuel : Nat}
    (h : NatCodecHolesRBSum B w M enc A Q_in E EC R cc FB HB dst xI xS xF Δ ws Reach x qFuel)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) :
    RedHolesRBG B w M enc A Q_in E EC R (nativeRC E EC R cc FB HB dst xI xS xF) ws
      (fun n snap s => InvN w enc HB Δ qFuel R.σ n snap s) Reach x qFuel := by
  obtain ⟨XI, hXI, hXIb⟩ := h.xInit
  obtain ⟨XS, hXS, hXSb⟩ := h.xStep
  obtain ⟨XF, hXF, hXFb⟩ := h.xFin
  have lI := ((h.gen hB hw).init hXI).1
  have lS := ((h.gen hB hw).handle hXS).1
  have lF := ((h.gen hB hw).finish hXF).1
  obtain ⟨DI, hDI, hDIx, hIIx⟩ := h.desInit
  obtain ⟨DS, hDS, hDSq⟩ := h.desStep
  obtain ⟨DF, hDF, hDFb⟩ := h.desFin
  obtain ⟨OI, hOI, hOIo⟩ := h.serInit
  have hPinit : compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).init R.init =
      phaseProg (initPCN cc FB HB dst (compReq E EC R.init) xI (compLen E EC R.init) rIn aIn)
        (compileComp w E EC R.init [1] dst (1 + cc.desLen rIn + 5)) := by
    dsimp only [compilePhase, nativeRC, initPCN]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC R.init [1] dst) ?_)
    simp [cc.des_length, stStoreCode]; omega
  have hPstep : compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).step R.handle =
      phaseProg (handlePCN cc FB dst (compReq E EC R.handle) xS (compLen E EC R.handle) Cd.Q Cd.R)
        (compileComp w E EC R.handle [0, 1] dst (cc.desLen Cd.Q + 5)) := by
    dsimp only [compilePhase, nativeRC, handlePCN]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC R.handle [0, 1] dst) ?_)
    simp [cc.des_length, stStoreCode]
  have hPfin : compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).fin R.finish =
      phaseProg (finishPCN cc FB dst (compReq E EC R.finish) xF (compLen E EC R.finish) aOut out)
        (compileComp w E EC R.finish [0, 1] dst (cc.desLen aOut + 5)) := by
    dsimp only [compilePhase, nativeRC, finishPCN]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC R.finish [0, 1] dst) ?_)
    simp [cc.des_length, stStoreCode]
  refine
    { extOK := h.extOK
      gInit := fun hB' hw' => ⟨XI, (h.gen hB' hw').init hXI, hXIb⟩
      gStep := fun hB' hw' => ⟨XS, (h.gen hB' hw').handle hXS, hXSb⟩
      gFin := fun hB' hw' => ⟨XF, (h.gen hB' hw').finish hXF, hXFb⟩
      reqInit := le_rfl, reqStep := le_rfl, reqFin := le_rfl
      dsInit := ?_, dsStep := ?_, dsFin := ?_
      fitsInit := h.fitsInit, fitsStep := h.fitsStep, fitsFin := h.fitsFin
      reachInit := h.reachInit, reachStep := h.reachStep }
  · rw [hPinit] at hDI hOI ⊢
    exact desSerOK_initN w h.hw0 M enc cc FB HB dst _ Δ qFuel xI _ _ (σ := R.σ) _
      (lI [1] dst (1 + cc.desLen rIn + 5)) DI ws.cAIn.decodeOut OI h.width h.layInit
      h.ΔInit hDI hOI hOIo (ws.cIn.encode x) x hIIx hDIx
  · intro n q snap s hn hq hs hR
    obtain ⟨P_out, OS, hPout, hOS, hOSo⟩ := h.serStep n q s hn hq hR
    rw [hPstep] at hDS hOS ⊢
    exact desSerOKG_handleN w M enc A cc FB HB dst _ Δ qFuel xS _ _ R.handle _
      (lS [0, 1] dst (cc.desLen Cd.Q + 5)) DS (Cd.rdec q) (ws.game.decR q) P_out OS h.width
      h.layStep h.ΔStep hDS n hn snap s hs _ _ (hDSq q hq).2 (hDSq q hq).1 hPout hOS hOSo
  · intro n snap s b hn hs hR
    obtain ⟨P_out, OF, hPout, hOF, hOFo⟩ := h.serFin n s b hn hR
    rw [hPfin] at hDF hOF ⊢
    exact desSerOKG_finishN w M enc A cc FB HB dst _ Δ qFuel xF _ _ R.finish _
      (lF [0, 1] dst (cc.desLen aOut + 5)) DF ws.cOut.decodeOut P_out OF h.width h.layFin h.ΔFin
      hDF n hn snap s hs _ b (hDFb b).2 (hDFb b).1 hPout hOF hOFo

/-- `CompXBSum`-parameterized 2-stage native codec holes bundle (`FsSimBase.NatCodecHoles2RBT`
with `RedGenOKSum` + `CompXBSum`), discharging `FsSimW.RedHoles2NYBT`. -/
structure NatCodecHoles2RBTSum {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    (B w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (Q_in : G.Domain → Prop) (YOK : rIn2.denote → Prop)
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ccI ccP ccC ccR ccO ccF : CodecCode S)
    (FB HB dst xI xP xC xR xO xF Δ : Nat)
    (ws : TwoStageWireSpec G (wireSpec I) (wireSpec I) T rIn.denote ch.denote rIn2.denote
      aIn.denote aOut.denote out.denote)
    (Reach1 Reach2 : Nat → R.σ.denote → Prop)
    (ReachP : G.Domain → R.π.denote → R.σ.denote → Prop)
    (q₁ q₂ : Nat) (x : rIn.denote) : Prop where
  hw0 : 0 < w
  hdst2 : 2 < dst
  extOK : ExtOKOn (fun _ => False) w M enc B E
  gen : 28 ≤ B → 23 * w + 30 ≤ 128 * B → RedGenOKSum B w M enc A E EC R
  xInit : ∃ X, CompXBSum A E EC R.init X ∧ X (.cons x .nil) ≤ xI
  xPre : ∃ X, CompXBSum A E EC R.handlePre X ∧ ∀ n t snap s, Q_in t → n < q₁ →
    InvN w enc HB Δ (q₁ + q₂ + 2) R.σ ((n + 1) + q₂ + 2) snap s →
    Reach1 (n + 1) s → X (.cons s (.cons (Cd.qenc t) .nil)) ≤ xP
  xCD : ∃ X, CompXBSum A E EC R.chDone X ∧ ∀ n snap s b, n ≤ q₁ →
    InvN w enc HB Δ (q₁ + q₂ + 2) R.σ (n + q₂ + 2) snap s → Reach1 n s →
    X (.cons s (.cons b .nil)) ≤ xC
  xRes : ∃ X, CompXBSum A E EC R.resume X ∧ ∀ t snap pv s y, Q_in t → YOK y →
    InvN w enc HB Δ (q₁ + q₂ + 2) (.prod R.π R.σ) (q₂ + 1) snap (pv, s) →
    ReachP t pv s → X (.cons s (.cons pv (.cons y .nil))) ≤ xR
  xPost : ∃ X, CompXBSum A E EC R.handlePost X ∧ ∀ n t snap s, Q_in t → n < q₂ →
    InvN w enc HB Δ (q₁ + q₂ + 2) R.σ (n + 1) snap s → Reach2 (n + 1) s →
    X (.cons s (.cons (Cd.qenc t) .nil)) ≤ xO
  xFin : ∃ X, CompXBSum A E EC R.finish X ∧ ∀ n snap s b y, YOK y → n ≤ q₂ →
    InvN w enc HB Δ (q₁ + q₂ + 2) R.σ n snap s → Reach2 n s →
    X (.cons s (.cons b (.cons y .nil))) ≤ xF
  layInit : LayoutOK FB HB dst (compReq E EC R.init)
  layPre : LayoutOK FB HB dst (compReq E EC R.handlePre)
  layCD : LayoutOK FB HB dst (compReq E EC R.chDone)
  layRes : LayoutOK FB HB dst (compReq E EC R.resume)
  layPost : LayoutOK FB HB dst (compReq E EC R.handlePost)
  layFin : LayoutOK FB HB dst (compReq E EC R.finish)
  widthI : Fits w (Hmax HB Δ (q₁ + q₂ + 2) + ccI.tS)
  widthP : Fits w (Hmax HB Δ (q₁ + q₂ + 2) + ccP.tS)
  widthC : Fits w (Hmax HB Δ (q₁ + q₂ + 2) + ccC.tS)
  widthR : Fits w (Hmax HB Δ (q₁ + q₂ + 2) + ccR.tS)
  widthO : Fits w (Hmax HB Δ (q₁ + q₂ + 2) + ccO.tS)
  widthF : Fits w (Hmax HB Δ (q₁ + q₂ + 2) + ccF.tS)
  ΔInit : ccI.tD + (B * R.init.cost + xI) ≤ Δ
  ΔPre : ccP.tD + (B * R.handlePre.cost + xP) + 2 ≤ Δ
  ΔCD : ccC.tD + (B * R.chDone.cost + xC) ≤ Δ
  ΔRes : ccR.tD + (B * R.resume.cost + xR) ≤ Δ
  ΔPost : ccO.tD + (B * R.handlePost.cost + xO) ≤ Δ
  ΔFin : ccF.tD + (B * R.finish.cost + xF) ≤ Δ
  desInit : ∃ InD : List Bool → rIn.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).init R.init) 1
      (ccI.desLen rIn) HB ccI.tD rIn InD ∧
    InD (ws.cIn₁.encode x) x ∧ InOK w HB (ws.cIn₁.encode x)
  desPre : ∃ InD : List Bool → Cd.Q.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).pre R.handlePre) 0
      (ccP.desLen Cd.Q) HB ccP.tD Cd.Q InD ∧
    ∀ t, Q_in t → InD (ws.game.encQ t) (Cd.qenc t) ∧ InOK w HB (ws.game.encQ t)
  desCD : ∃ InD : List Bool → aOut.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).cd R.chDone) 0
      (ccC.desLen aOut) HB ccC.tD aOut InD ∧
    ∀ b, InD (ws.cAOut.encode b) b ∧ InOK w HB (ws.cAOut.encode b)
  desRes : ∃ InD : List Bool → rIn2.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).res R.resume) 0
      (ccR.desLen rIn2) HB ccR.tD rIn2 InD ∧
    ∀ y, YOK y → InD (ws.cIn₂.encode y) y ∧ InOK w HB (ws.cIn₂.encode y)
  desPost : ∃ InD : List Bool → Cd.Q.denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).post R.handlePost) 0
      (ccO.desLen Cd.Q) HB ccO.tD Cd.Q InD ∧
    ∀ t, Q_in t → InD (ws.game.encQ t) (Cd.qenc t) ∧ InOK w HB (ws.game.encQ t)
  desFin : ∃ InD : List Bool → (Ty.prod aOut rIn2).denote → Prop,
    DesOK (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).fin R.finish) 0
      (ccF.desLen (.prod aOut rIn2)) HB ccF.tD (.prod aOut rIn2) InD ∧
    ∀ b y, YOK y → InD (ws.cAOut.encode b ++ ws.cIn₂.encode y) (b, y) ∧
      InOK w HB (ws.cAOut.encode b ++ ws.cIn₂.encode y)
  serInit : ∃ Out : List Bool → aIn.denote → Prop,
    SerNatOKP (spec := wireSpec I) w M enc
      (compilePhase w E EC
        (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).init R.init)
      (1 + ccI.desLen rIn + 5 + compLen E EC R.init + 7 + 2) (ccI.serLen aIn) HB
      (Hmax HB Δ (q₁ + q₂ + 2)) ccI.tS aIn (fun _ => True) (fun _ => True) Out ∧
    ∀ bs r, Out bs r → ws.cAIn.decodeOut bs = r
  serPre : ∀ n t s, Q_in t → n < q₁ → Reach1 (n + 1) s →
    ∃ (P_out : (Ty.sum Cd.R ch).denote → Prop)
      (Out : List Bool → (Ty.sum Cd.R ch).denote → Prop),
      (∀ r s', .inl (r, s') ∈ gsupp I A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) →
        P_out (.inl r)) ∧
      (∀ c pv s',
        .inr (c, pv, s') ∈ gsupp I A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) →
        P_out (.inr c)) ∧
      SerNatOKP (spec := wireSpec I) w M enc
        (compilePhase w E EC
          (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).pre R.handlePre)
        (ccP.desLen Cd.Q + 5 + compLen E EC R.handlePre + 15 + 2)
        (ccP.serLen (.sum Cd.R ch)) HB (Hmax HB Δ (q₁ + q₂ + 2)) ccP.tS (.sum Cd.R ch)
        P_out (fun _ => True) Out ∧
      (∀ bs r s',
        .inl (r, s') ∈ gsupp I A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) →
        Out bs (.inl r) → ∃ resp, bs = false :: resp ∧ ws.game.decR t resp = Cd.rdec t r) ∧
      (∀ bs c pv s',
        .inr (c, pv, s') ∈ gsupp I A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) →
        Out bs (.inr c) → ∃ chBits, bs = true :: chBits ∧ ws.cCh.decodeOut chBits = c)
  serCD : ∀ n s b, n ≤ q₁ → Reach1 n s →
    ∃ (P_out : ch.denote → Prop) (Out : List Bool → ch.denote → Prop),
      (∀ v ∈ gsupp I A (wireEval R.chDone (.cons s (.cons b .nil))), P_out v) ∧
      SerNatOKP (spec := wireSpec I) w M enc
        (compilePhase w E EC
          (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).cd R.chDone)
        (ccC.desLen aOut + 5 + compLen E EC R.chDone + 4 + 2) (ccC.serLen ch) HB
        (Hmax HB Δ (q₁ + q₂ + 2)) ccC.tS ch P_out (fun _ => True) Out ∧
      ∀ bs v, v ∈ gsupp I A (wireEval R.chDone (.cons s (.cons b .nil))) →
        Out bs v → ws.cCh.decodeOut bs = v
  serRes : ∀ t pv s y, Q_in t → YOK y → ReachP t pv s →
    ∃ (P_out : Cd.R.denote → Prop) (Out : List Bool → Cd.R.denote → Prop),
      (∀ v ∈ gsupp I A (wireEval R.resume (.cons s (.cons pv (.cons y .nil)))), P_out v.1) ∧
      SerNatOKP (spec := wireSpec I) w M enc
        (compilePhase w E EC
          (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).res R.resume)
        (ccR.desLen rIn2 + 11 + compLen E EC R.resume + 7 + 2) (ccR.serLen Cd.R) HB
        (Hmax HB Δ (q₁ + q₂ + 2)) ccR.tS Cd.R P_out (fun _ => True) Out ∧
      ∀ bs v, v ∈ gsupp I A (wireEval R.resume (.cons s (.cons pv (.cons y .nil)))) →
        Out bs v.1 → ws.game.decR t bs = Cd.rdec t v.1
  serPost : ∀ n t s, Q_in t → n < q₂ → Reach2 (n + 1) s →
    ∃ (P_out : Cd.R.denote → Prop) (Out : List Bool → Cd.R.denote → Prop),
      (∀ v ∈ gsupp I A (wireEval R.handlePost (.cons s (.cons (Cd.qenc t) .nil))), P_out v.1) ∧
      SerNatOKP (spec := wireSpec I) w M enc
        (compilePhase w E EC
          (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).post R.handlePost)
        (ccO.desLen Cd.Q + 5 + compLen E EC R.handlePost + 7 + 2) (ccO.serLen Cd.R) HB
        (Hmax HB Δ (q₁ + q₂ + 2)) ccO.tS Cd.R P_out
        (fun c => Repr w enc HB (c.data.regs regHp) c.data.mem Cd.Q (Cd.qenc t)
          (c.data.mem (FB + 1))) Out ∧
      ∀ bs v, v ∈ gsupp I A (wireEval R.handlePost (.cons s (.cons (Cd.qenc t) .nil))) →
        Out bs v.1 → ws.game.decR t bs = Cd.rdec t v.1
  serFin : ∀ n s b y, YOK y → n ≤ q₂ → Reach2 n s →
    ∃ (P_out : out.denote → Prop) (Out : List Bool → out.denote → Prop),
      (∀ v ∈ gsupp I A (wireEval R.finish (.cons s (.cons b (.cons y .nil)))), P_out v) ∧
      SerNatOKP (spec := wireSpec I) w M enc
        (compilePhase w E EC
          (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF).fin R.finish)
        (ccF.desLen (.prod aOut rIn2) + 11 + compLen E EC R.finish + 3 + 2) (ccF.serLen out) HB
        (Hmax HB Δ (q₁ + q₂ + 2)) ccF.tS out P_out (fun _ => True) Out ∧
      ∀ bs v, v ∈ gsupp I A (wireEval R.finish (.cons s (.cons b (.cons y .nil)))) →
        Out bs v → ws.cOut.decodeOut bs = v
  fitsInit : compFitsW w enc A R.init (.cons x .nil)
  fitsPre : ∀ n t snap s, Q_in t → n < q₁ →
    InvN w enc HB Δ (q₁ + q₂ + 2) R.σ ((n + 1) + q₂ + 2) snap s →
    Reach1 (n + 1) s → compFitsW w enc A R.handlePre (.cons s (.cons (Cd.qenc t) .nil))
  fitsCD : ∀ n snap s b, n ≤ q₁ →
    InvN w enc HB Δ (q₁ + q₂ + 2) R.σ (n + q₂ + 2) snap s → Reach1 n s →
    compFitsW w enc A R.chDone (.cons s (.cons b .nil))
  fitsRes : ∀ t snap pv s y, Q_in t → YOK y →
    InvN w enc HB Δ (q₁ + q₂ + 2) (.prod R.π R.σ) (q₂ + 1) snap (pv, s) →
    ReachP t pv s → compFitsW w enc A R.resume (.cons s (.cons pv (.cons y .nil)))
  fitsPost : ∀ n t snap s, Q_in t → n < q₂ →
    InvN w enc HB Δ (q₁ + q₂ + 2) R.σ (n + 1) snap s → Reach2 (n + 1) s →
    compFitsW w enc A R.handlePost (.cons s (.cons (Cd.qenc t) .nil))
  fitsFin : ∀ n snap s b y, YOK y → n ≤ q₂ →
    InvN w enc HB Δ (q₁ + q₂ + 2) R.σ n snap s → Reach2 n s →
    compFitsW w enc A R.finish (.cons s (.cons b (.cons y .nil)))
  reach : ReachOK2QYT R A Q_in YOK Reach1 Reach2 ReachP q₁ q₂ x

theorem NatCodecHoles2RBTSum.toRYBT {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Q_in : G.Domain → Prop} {YOK : rIn2.denote → Prop}
    {E : ExtCode O} {EC : ExtCodeC O I}
    {R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out}
    {ccI ccP ccC ccR ccO ccF : CodecCode S}
    {FB HB dst xI xP xC xR xO xF Δ : Nat}
    {ws : TwoStageWireSpec G (wireSpec I) (wireSpec I) T rIn.denote ch.denote rIn2.denote
      aIn.denote aOut.denote out.denote}
    {Reach1 Reach2 : Nat → R.σ.denote → Prop}
    {ReachP : G.Domain → R.π.denote → R.σ.denote → Prop}
    {q₁ q₂ : Nat} {x : rIn.denote}
    (h : NatCodecHoles2RBTSum B w M enc A Q_in YOK E EC R ccI ccP ccC ccR ccO ccF
      FB HB dst xI xP xC xR xO xF Δ ws Reach1 Reach2 ReachP q₁ q₂ x)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) :
    RedHoles2NYBT B w M enc A Q_in YOK E EC R
      (nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF) ws
      (fun n snap s => InvN w enc HB Δ (q₁ + q₂ + 2) R.σ (n + q₂ + 2) snap s)
      (fun n snap s => InvN w enc HB Δ (q₁ + q₂ + 2) R.σ n snap s)
      (fun _ snap pv s => InvN w enc HB Δ (q₁ + q₂ + 2) (.prod R.π R.σ) (q₂ + 1) snap (pv, s))
      Reach1 Reach2 ReachP q₁ q₂ x := by
  set Q := q₁ + q₂ + 2
  set rc := nativeRC2 E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF
  obtain ⟨XI, hXI, hXIb⟩ := h.xInit
  obtain ⟨XP, hXP, hXPb⟩ := h.xPre
  obtain ⟨XC, hXC, hXCb⟩ := h.xCD
  obtain ⟨XR, hXR, hXRb⟩ := h.xRes
  obtain ⟨XO, hXO, hXOb⟩ := h.xPost
  obtain ⟨XF, hXF, hXFb⟩ := h.xFin
  have lI := ((h.gen hB hw).init hXI).1
  have lP := ((h.gen hB hw).handlePre hXP).1
  have lC := ((h.gen hB hw).chDone hXC).1
  have lR := ((h.gen hB hw).resume hXR).1
  have lO := ((h.gen hB hw).handlePost hXO).1
  have lF := ((h.gen hB hw).finish hXF).1
  obtain ⟨DI, hDI, hDIx, hIIx⟩ := h.desInit
  obtain ⟨DP, hDP, hDPt⟩ := h.desPre
  obtain ⟨DC, hDC, hDCb⟩ := h.desCD
  obtain ⟨DR, hDR, hDRy⟩ := h.desRes
  obtain ⟨DO, hDO, hDOt⟩ := h.desPost
  obtain ⟨DF, hDF, hDFby⟩ := h.desFin
  obtain ⟨OI, hOI, hOIo⟩ := h.serInit
  have hPinit : compilePhase w E EC rc.init R.init =
      phaseProg (initPCN ccI FB HB dst (compReq E EC R.init) xI (compLen E EC R.init) rIn aIn)
        (compileComp w E EC R.init [1] dst (1 + ccI.desLen rIn + 5)) := by
    dsimp only [compilePhase, rc, nativeRC2, initPCN]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC R.init [1] dst) ?_)
    simp [ccI.des_length, stStoreCode]; omega
  have hPpre : compilePhase w E EC rc.pre R.handlePre =
      phaseProg (prePCN ccP FB dst (compReq E EC R.handlePre) xP (compLen E EC R.handlePre)
          Cd.Q Cd.R ch)
        (compileComp w E EC R.handlePre [0, 1] dst (ccP.desLen Cd.Q + 5)) := by
    dsimp only [compilePhase, rc, nativeRC2, prePCN]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC R.handlePre [0, 1] dst) ?_)
    simp [ccP.des_length, stStoreCode]
  have hPcd : compilePhase w E EC rc.cd R.chDone =
      phaseProg (cdPCN ccC FB dst (compReq E EC R.chDone) xC (compLen E EC R.chDone) aOut ch)
        (compileComp w E EC R.chDone [0, 1] dst (ccC.desLen aOut + 5)) := by
    dsimp only [compilePhase, rc, nativeRC2, cdPCN]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC R.chDone [0, 1] dst) ?_)
    simp [ccC.des_length, stStoreCode]
  have hPres : compilePhase w E EC rc.res R.resume =
      phaseProg (resPCN ccR FB dst (compReq E EC R.resume) xR (compLen E EC R.resume) rIn2 Cd.R)
        (compileComp w E EC R.resume [0, 1, 2] dst (ccR.desLen rIn2 + 11)) := by
    dsimp only [compilePhase, rc, nativeRC2, resPCN]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC R.resume [0, 1, 2] dst) ?_)
    simp [ccR.des_length]; rfl
  have hPpost : compilePhase w E EC rc.post R.handlePost =
      phaseProg (handlePCN ccO FB dst (compReq E EC R.handlePost) xO (compLen E EC R.handlePost)
          Cd.Q Cd.R)
        (compileComp w E EC R.handlePost [0, 1] dst (ccO.desLen Cd.Q + 5)) := by
    dsimp only [compilePhase, rc, nativeRC2, handlePCN]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC R.handlePost [0, 1] dst) ?_)
    simp [ccO.des_length, stStoreCode]
  have hPfin : compilePhase w E EC rc.fin R.finish =
      phaseProg (fin2PCN ccF FB dst (compReq E EC R.finish) xF (compLen E EC R.finish)
          aOut rIn2 out)
        (compileComp w E EC R.finish [0, 1, 2] dst (ccF.desLen (.prod aOut rIn2) + 11)) := by
    dsimp only [compilePhase, rc, nativeRC2, fin2PCN]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC R.finish [0, 1, 2] dst) ?_)
    simp [ccF.des_length]; rfl
  refine
    { extOK := h.extOK
      gInit := fun hB' hw' => ⟨XI, (h.gen hB' hw').init hXI, hXIb⟩
      gPre := fun hB' hw' => ⟨XP, (h.gen hB' hw').handlePre hXP, hXPb⟩
      gCD := fun hB' hw' => ⟨XC, (h.gen hB' hw').chDone hXC, hXCb⟩
      gRes := fun hB' hw' => ⟨XR, (h.gen hB' hw').resume hXR, hXRb⟩
      gPost := fun hB' hw' => ⟨XO, (h.gen hB' hw').handlePost hXO, hXOb⟩
      gFin := fun hB' hw' => ⟨XF, (h.gen hB' hw').finish hXF, hXFb⟩
      reqInit := le_rfl, reqPre := le_rfl, reqCD := le_rfl
      reqRes := le_rfl, reqPost := le_rfl, reqFin := le_rfl
      dsInit := ?_, dsPre := ?_, dsCD := ?_, dsRes := ?_, dsPost := ?_, dsFin := ?_
      fitsInit := h.fitsInit, fitsPre := h.fitsPre, fitsCD := h.fitsCD
      fitsRes := h.fitsRes, fitsPost := h.fitsPost, fitsFin := h.fitsFin
      reach := h.reach }
  · rw [hPinit] at hDI hOI ⊢
    dsimp only [rc, nativeRC2]
    exact desSerOK_initN w h.hw0 M enc ccI FB HB dst _ Δ Q xI _ _ (σ := R.σ) _
      (lI [1] dst (1 + ccI.desLen rIn + 5)) DI ws.cAIn.decodeOut OI h.widthI h.layInit
      h.ΔInit hDI hOI hOIo (ws.cIn₁.encode x) x hIIx hDIx
  · intro n t snap s ht hn hs hR
    obtain ⟨P_out, OP, hPL, hPR, hOP, hOPL, hOPR⟩ := h.serPre n t s ht hn hR
    rw [hPpre] at hDP hOP ⊢
    dsimp only [rc, nativeRC2]
    have h0 := desSerOKG_preN w M enc A ccP FB HB dst _ Δ Q xP _ _ R.handlePre _
      (lP [0, 1] dst (ccP.desLen Cd.Q + 5)) DP (Cd.rdec t) (ws.game.decR t) ws.cCh.decodeOut
      P_out OP h.widthP h.layPre h.ΔPre hDP ((n + 1) + q₂ + 2) (n + q₂ + 2) (q₂ + 1)
      (by omega) (by omega) (by omega) snap s hs _ _ (hDPt t ht).2 (hDPt t ht).1
      hPL hPR hOP hOPL hOPR
    obtain ⟨c0, tP, tS, hw', gP, gS, hb, PreS, h1, h2, h3, h4, h5, h6, h7⟩ := h0
    refine ⟨c0, tP, tS, hw', gP, gS, hb, PreS, h1, h2, h3, h4, h5, h6,
      fun tm htm v c' hpc hvD hvG => ?_⟩
    obtain ⟨hPre, o2, o3, hRel⟩ := h7 tm htm v c' hpc hvD hvG
    refine ⟨hPre, o2, o3, ?_⟩
    rcases v with ⟨_, _⟩ | ⟨_, _, _⟩ <;> exact hRel
  · intro n snap s b hn hs hR
    obtain ⟨P_out, OC, hPC, hOC, hOCo⟩ := h.serCD n s b hn hR
    rw [hPcd] at hDC hOC ⊢
    dsimp only [rc, nativeRC2]
    exact desSerOKG_cdN w M enc A ccC FB HB dst _ Δ Q xC _ _ R.chDone _
      (lC [0, 1] dst (ccC.desLen aOut + 5)) DC ws.cCh.decodeOut P_out OC h.widthC h.layCD
      h.ΔCD hDC (n + q₂ + 2) q₂ (by omega) (by omega) snap s hs _ b (hDCb b).2 (hDCb b).1
      hPC hOC hOCo
  · intro snap pv s t y ht hy hs hR
    obtain ⟨P_out, OR, hPR, hOR, hORo⟩ := h.serRes t pv s y ht hy hR
    rw [hPres] at hDR hOR ⊢
    dsimp only [rc, nativeRC2]
    exact desSerOKG_resN w M enc A ccR FB HB dst _ Δ Q xR _ _ R.resume _
      (lR [0, 1, 2] dst (ccR.desLen rIn2 + 11)) DR (Cd.rdec t) (ws.game.decR t) P_out OR
      h.widthR h.layRes h.hdst2 h.ΔRes hDR (q₂ + 1) q₂ (by omega) (by omega) snap pv s hs
      _ y (hDRy y hy).2 (hDRy y hy).1 hPR hOR hORo
  · intro n t snap s ht hn hs hR
    obtain ⟨P_out, OO, hPO, hOO, hOOo⟩ := h.serPost n t s ht hn hR
    rw [hPpost] at hDO hOO ⊢
    dsimp only [rc, nativeRC2]
    have h0 := desSerOKG_handleN w M enc A ccO FB HB dst _ Δ Q xO _ _ R.handlePost _
      (lO [0, 1] dst (ccO.desLen Cd.Q + 5)) DO (Cd.rdec t) (ws.game.decR t) P_out OO
      h.widthO h.layPost h.ΔPost hDO n (by omega) snap s hs _ _ (hDOt t ht).2 (hDOt t ht).1
      hPO hOO hOOo
    obtain ⟨c0, tP, tS, hw', gP, gS, hb, PreS, h1, h2, h3, h4, h5, h6, h7⟩ := h0
    exact ⟨c0, tP, tS, hw', gP, gS, hb, PreS, h1, h2, h3, h4, h5, h6, h7⟩
  · intro n snap s b y hy hn hs hR
    obtain ⟨P_out, OF, hPF, hOF, hOFo⟩ := h.serFin n s b y hy hn hR
    rw [hPfin] at hDF hOF ⊢
    dsimp only [rc, nativeRC2]
    exact desSerOKG_fin2N w M enc A ccF FB HB dst _ Δ Q xF _ _ R.finish _
      (lF [0, 1, 2] dst (ccF.desLen (.prod aOut rIn2) + 11)) DF ws.cOut.decodeOut P_out OF
      h.widthF h.layFin h.hdst2 h.ΔFin hDF n (by omega) snap s hs _ b y
      (hDFby b y hy).2 (hDFby b y hy).1 hPF hOF hOFo

end NativePhaseCodecSum

/-! ## 4. Closed `CompXBSum` + `gsupp` length bound for `sampleIdealComp`'s `blocksC` loop -/

section SampleIdealBlocks

private theorem iterSum_blocks_quad :
    ∀ m, iterSum (fun k => 608 * k + 30000) m ≤ 304 * m * m + 30000 * m
  | 0 => le_rfl
  | m + 1 => by
    have ih := iterSum_blocks_quad m
    have h1 : 304 * (m + 1) * (m + 1) = 304 * m * m + 608 * m + 304 := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
      omega
    have h2 : 30000 * (m + 1) = 30000 * m + 30000 := Nat.mul_succ 30000 m
    dsimp only [iterSum]
    omega

private theorem iterSum_blocks_le {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) :
    iterSum (fun k => 608 * k + 30000) (nBlocks ℓ) + 50000 ≤ 1200000 * ℓ + 2 ^ 25 := by
  have hnb : nBlocks ℓ = ℓ / 16 + 1 := rfl
  rw [hnb]
  set k := ℓ / 16
  have hk_le : k ≤ 62500 := by omega
  have hk_16 : 16 * k ≤ ℓ := Nat.mul_div_le ℓ 16
  have hq := iterSum_blocks_quad (k + 1)
  have hexp : 304 * (k + 1) * (k + 1) = 304 * k * k + 608 * k + 304 := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
    omega
  have hkk : 304 * k * k ≤ 304 * 62500 * k := by
    rw [Nat.mul_assoc 304 k k, Nat.mul_assoc 304 62500 k]
    exact Nat.mul_le_mul_left 304 (Nat.mul_le_mul_right k hk_le)
  have hmul : 1200000 * (16 * k) ≤ 1200000 * ℓ := Nat.mul_le_mul_left 1200000 hk_16
  omega

private theorem toLEBytes_16_len (u : BitVec 128) : (toLEBytes 16 u).length = 16 := by
  simp [toLEBytes]

theorem fsEMF_eq_fsEMF0 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (C : Crypto)
    (encT : Pt → PublicKey) :
    fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w) = fsEMF0 ℓ Pt C encT w := by
  have htbl : (compMFTbl ℓ Pt w).orElse (atomicSignalMsgParseTbl ℓ Pt w) = compMFTbl ℓ Pt w := by
    funext o
    cases o with
    | signalMsgParse | isValidSignalWire => rfl
    | _ =>
      dsimp only [InlineTbl.orElse, atomicSignalMsgParseTbl]
      cases compMFTbl ℓ Pt w _ <;> rfl
  dsimp only [fsEMF, fsEMF0, compEMF]
  rw [htbl]

/-- Generic `blocksC` loop (`nBlocks ℓ` iterations of `samp128` + `bytesAppend16` on
`bv128ToBytes16`) over any target interface `J` and context `Γ`. Matches `(fsLiftRest1 ...).handle`,
`(fsLiftRest2 ...).handlePre`, and `(fsLiftCoin2R ...).handlePre` definitionally (`rfl`) on the
`blocksC` subterm of `sampleIdealComp`! -/
@[expose] def sampleIdealBlocksC (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] (C : Crypto)
    (encT : Pt → PublicKey) {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (samp128 : Comp (atomicFsOps ℓ Pt C encT) J (B 32 :: Γ) (.base .bv128)) :
    Comp (atomicFsOps ℓ Pt C encT) J Γ (B 32) :=
  .iter (nBlocks ℓ) (opPure ℓ Pt C encT (.bytesLit 32 []) .unit)
    (.bind samp128
      (.ret (opPure ℓ Pt C encT .bytesAppend16
        (.pair (.var (.succ .zero)) (opPure ℓ Pt C encT .bv128ToBytes16 (.var .zero))))))

/-- Every reachable accumulator at round `k` of `sampleIdealBlocksC` has byte length `16 * k`. -/
theorem sampleIdealBlocksC_iterM_len {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] (C : Crypto)
    (encT : Pt → PublicKey) {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (A : AnsPred J) {Γ : List (Ty (atomicSig ℓ Pt))}
    (samp128 : Comp (atomicFsOps ℓ Pt C encT) J (B 32 :: Γ) (.base .bv128))
    (ρ : Env Γ) :
    ∀ k a, a ∈ gsupp J A
        (iterM
          (fun acc => wireEval
            (Comp.bind samp128
              (.ret (opPure ℓ Pt C encT .bytesAppend16
                (.pair (.var (.succ .zero)) (opPure ℓ Pt C encT .bv128ToBytes16 (.var .zero))))))
            (.cons acc ρ))
          k ([] : List (BitVec 8))) →
      a.length = 16 * k := by
  intro k
  induction k with
  | zero =>
    intro a ha
    simp only [iterM, gsupp, Set.mem_ofPred_eq, simulateQ_pure, OptionT.run_pure, support_pure,
      Set.mem_singleton_iff, Option.some.injEq] at ha
    subst ha; simp
  | succ k ih =>
    intro b hb
    rw [iterM_succ'] at hb
    simp only [gsupp, Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, Option.elimM,
      mem_support_bind_iff] at hb
    obtain ⟨o, ho, hb⟩ := hb
    rcases o with _ | a
    · simp at hb
    have ha : a.length = 16 * k := ih a ho
    dsimp only [Option.elim, wireEval] at hb
    simp only [simulateQ_bind, OptionT.run_bind, Option.elimM, mem_support_bind_iff] at hb
    obtain ⟨ou, _, hb⟩ := hb
    rcases ou with _ | u
    · simp at hb
    dsimp only [Option.elim] at hb
    simp only [simulateQ_pure, OptionT.run_pure, support_pure, Set.mem_singleton_iff,
      Option.some.injEq] at hb
    subst hb
    change (a ++ (toLEBytes 16 u).take 16).length = 16 * (k + 1)
    rw [List.length_append, ha, List.length_take, toLEBytes_16_len]
    omega

/-- Every output of `sampleIdealBlocksC` in `gsupp` has byte length `16 * nBlocks ℓ`. -/
theorem sampleIdealBlocksC_gsupp_len {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] (C : Crypto)
    (encT : Pt → PublicKey) {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (A : AnsPred J) {Γ : List (Ty (atomicSig ℓ Pt))}
    (samp128 : Comp (atomicFsOps ℓ Pt C encT) J (B 32 :: Γ) (.base .bv128))
    (ρ : Env Γ) {b : List (BitVec 8)}
    (hb : b ∈ gsupp J A (wireEval (sampleIdealBlocksC ℓ Pt C encT samp128) ρ)) :
    b.length = 16 * nBlocks ℓ := by
  dsimp only [sampleIdealBlocksC, wireEval] at hb
  exact sampleIdealBlocksC_iterM_len C encT A samp128 ρ (nBlocks ℓ) b hb

/-- **Ready-to-use `CompXBSum` certificate for `sampleIdealBlocksC`**, bounded by
`1,200,000 * ℓ + 2 ^ 25` for all `ℓ < 10 ^ 6` and `64 ≤ w`. -/
theorem compXBSum_sampleIdealBlocksC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (A : AnsPred J) (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) J)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (samp128 : Comp (atomicFsOps ℓ Pt C encT) J (B 32 :: Γ) (.base .bv128))
    (hsamp : CompXBSum A (fsEMF0 ℓ Pt C encT w) EC samp128 (fun _ => 64)) :
    ∃ X, CompXBSum A (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC
        (sampleIdealBlocksC ℓ Pt C encT samp128) X ∧
      ∀ ρ, X ρ ≤ 1200000 * ℓ + 2 ^ 25 := by
  rw [fsEMF_eq_fsEMF0 C encT]
  have htbl := fsEMF0_opTableOKSize ℓ Pt C encT w hw
  have hcov_lit : (compMFTbl ℓ Pt w).Covers (.bytesLit 32 []) :=
    compMFOpB_covers ℓ Pt w hw (.bytesLit 32 []) rfl
  have hcov_conv : (compMFTbl ℓ Pt w).Covers .bv128ToBytes16 :=
    compMFOpB_covers ℓ Pt w hw .bv128ToBytes16 rfl
  have hlit_le : (fsEMF0 ℓ Pt C encT w).opX (.inl (.bytesLit 32 [])) () ≤ 50000 := by
    have h := htbl (.inl (.bytesLit 32 [])) hcov_lit ()
    change (fsEMF0 ℓ Pt C encT w).opX (.inl (.bytesLit 32 [])) () ≤
      1377 * 32 + 1377 * (1 + ((0 + 31) / 32 + 1)) at h
    omega
  have hconv_le : ∀ u : BitVec 128,
      (fsEMF0 ℓ Pt C encT w).opX (.inl .bv128ToBytes16) u ≤ 28000 := fun u => by
    have h := htbl (.inl .bv128ToBytes16) hcov_conv u
    change (fsEMF0 ℓ Pt C encT w).opX (.inl .bv128ToBytes16) u ≤
      1377 * 16 + 1377 * (1 + (((toLEBytes 16 u).length + 31) / 32 + 1)) at h
    rw [toLEBytes_16_len] at h
    omega
  let eInit : Expr (atomicFsOps ℓ Pt C encT) Γ (B 32) :=
    opPure ℓ Pt C encT (.bytesLit 32 []) .unit
  let eApp : Expr (atomicFsOps ℓ Pt C encT) (.base .bv128 :: B 32 :: Γ) (B 32) :=
    opPure ℓ Pt C encT .bytesAppend16
      (.pair (.var (.succ .zero)) (opPure ℓ Pt C encT .bv128ToBytes16 (.var .zero)))
  let bodyC : Comp (atomicFsOps ℓ Pt C encT) J (B 32 :: Γ) (B 32) :=
    .bind samp128 (.ret eApp)
  let Xb : Env (B 32 :: Γ) → Nat := fun ρ' => 38 * (ρ'.get .zero).length + 30000
  have hBody : CompXBSum A (fsEMF0 ℓ Pt C encT w) EC bodyC Xb := by
    refine .bind samp128 (.ret eApp)
      (fun _ => 64) (fun ρ'' => exprExtra (fsEMF0 ℓ Pt C encT w) eApp ρ'') Xb
      hsamp
      (.ret eApp _ fun _ => le_rfl)
      fun ρ' => ⟨by dsimp only [Xb]; omega, fun u _ => ?_⟩
    have hc := hconv_le u
    have happ : (fsEMF0 ℓ Pt C encT w).opX (.inl .bytesAppend16) (ρ'.get .zero, toLEBytes 16 u) =
        38 * ((ρ'.get .zero).length + (toLEBytes 16 u).length) + 77 := rfl
    rw [toLEBytes_16_len] at happ
    change 64 + ((0 + (0 + (fsEMF0 ℓ Pt C encT w).opX (.inl .bv128ToBytes16) u)) +
      (fsEMF0 ℓ Pt C encT w).opX (.inl .bytesAppend16) (ρ'.get .zero, toLEBytes 16 u)) ≤
      38 * (ρ'.get .zero).length + 30000
    omega
  refine ⟨fun _ => 1200000 * ℓ + 2 ^ 25,
    .iterSum (nBlocks ℓ) eInit bodyC Xb (fun k _ => 608 * k + 30000) _ hBody
      (fun ρ k _ a ha => ?_) (fun ρ => ?_),
    fun _ => le_rfl⟩
  · have hlen := sampleIdealBlocksC_iterM_len C encT A samp128 ρ k a ha
    change 38 * a.length + 30000 ≤ 608 * k + 30000
    omega
  · have hsum := iterSum_blocks_le hℓ
    change (0 + (fsEMF0 ℓ Pt C encT w).opX (.inl (.bytesLit 32 [])) ()) +
      iterSum (fun k => 608 * k + 30000) (nBlocks ℓ) ≤ 1200000 * ℓ + 2 ^ 25
    omega

end SampleIdealBlocks

end Computational.Proofs.WordRAM.Session.FsIterSum
