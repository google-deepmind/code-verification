/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSim2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqSampR  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqQuerySer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.KindFuel  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.PqQueryCodes
import Computational.Proofs.WordRAM.Compile.QueryGN

/-!
# Shared Parametric `Comp` Length, Shifted `GenW`, and `descBits` Lemmas (`AutoCompileMiscPqTight`)

Untrusted proof helpers deduplicating the common `ExtCodeC` / `asmExtCodeC` static length,
two-threshold shifted `GenW N₀`, native query `GenW`, and phase/transducer `descBits` bounds across
`PqMFTightKeyInd`, `PqMFTightAuth`, `PqMFTightAuthCodec`, and `PqMFTightRawKeyInd`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.AutoCompileMiscPqTight

open OracleSpec
open _root_.MainSecurity (BitCodec RAMInstr natFieldBits ramProgramBits)
open _root_.ReductionDsl (Sig Ty Ops Expr Comp Iface pqAtomicSig pqAtomicOps)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT)
open Computational.Proofs.WordRAM.Compile.Prims (loadSlot storeSlot)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin_length)
open Computational.Proofs.WordRAM.Compile.QueryG (qSeg1 regD regQ)
open Computational.Proofs.WordRAM.Compile.QueryGN (qSeg3N codeQueryN)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk sp_pqLenGuardBlk)
open Computational.Proofs.WordRAM.Compile.DescBits (natFieldBits_mono)
open Computational.Proofs.WordRAM.Compile.CodeSize (fmax wideBits wideBits_le wideSum
  wideSum_append wideSum_cons exprLitW compLitW compLitW_le)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP GenW genW_let
  wideSum_of_smallP sp_copyFin)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtWC)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (sp_storeSlot_regX)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExtWOp exprOpW compOpW
  compSize_le_two_dslCompSize genW_mono_L compileExpr_genW_op)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen ExtCode exprLen)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compileComp compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompGen (codePrim)
open Computational.Proofs.WordRAM.Compile.CompConsumeFirst (consumeFirstMLen_le)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCode QueryCode asmExtCodeC
  concreteCompMapCfmCode concreteExtCodeC concreteExtCodeC_extWC findMLen anyMLen)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode phaseProg compilePhase
  compilePhase_length)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR atomicSampCodeR_W)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR atomicSampCodeR_L64)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge)
open Computational.Proofs.WordRAM.Native.PqQuerySer (PqIfaceQuerySer sp_qSeg3N)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (dslCompSize_le_size
  natFieldBits_le_of_lt_two_pow ramProgramBits_le_44_wide wideSum_le_of_smallP
  genW_codePrim_shift compSamps compQueries)

/-! ## §1. Dummy `ExtCodeC`, `wideBits` Helpers, and `compLitW_le_4_size` -/

/-- Control-flow-only dummy `ExtCodeC` sharing `asmExtCodeC`'s loop/branch combinators. -/
@[expose] def dummyEC {S : Sig} (O : Ops S) {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    ExtCodeC O I :=
  concreteExtCodeC
    ⟨fun _ _ _ _ => [], fun _ => 0, fun _ => 0, fun _ _ => 0⟩
    ⟨fun _ _ _ _ => [], fun _ => 0, fun _ => 0, fun _ _ => 0⟩

theorem dummyEC_extWC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {N₀ : Nat} (hN₀ : 15 ≤ N₀) : ExtWC N₀ (dummyEC O I) :=
  concreteExtCodeC_extWC _ _ hN₀
    ⟨fun _ _ _ _ _ _ _ => ⟨rfl, trivial⟩⟩
    ⟨fun _ _ _ _ _ _ _ => ⟨rfl, trivial⟩⟩

theorem wideBits_halt_zero {N₀ : Nat} (hN15 : 15 ≤ N₀) (a b : Fin numRegs) :
    wideBits N₀ (RAMInstr.halt a b) = 0 := by
  have ha : a.val < 16 := a.isLt
  have hb : b.val < 16 := b.isLt
  unfold wideBits
  have hfm : fmax (RAMInstr.halt a b) ≤ N₀ := by simp only [fmax]; omega
  simp only [hfm, ite_true]

theorem wideBits_const_le_388 (N₀ : Nat) (r : Fin numRegs) {v : Nat} (hv : v ≤ 2 ^ 192) :
    wideBits N₀ (.const r v) ≤ 388 := by
  have hr : r.val < 16 := r.isLt
  have hlt : fmax (RAMInstr.const r v) < 2 ^ 193 := by simp only [fmax]; omega
  exact le_trans (wideBits_le N₀ (.const r v)) (natFieldBits_le_of_lt_two_pow hlt)

theorem compLitW_le_4_size {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) : compLitW cm ≤ 4 * cm.size := by
  have h1 := compLitW_le cm
  have h2 := compSize_le_two_dslCompSize cm
  have h3 := dslCompSize_le_size cm
  omega

/-! ## §2. Shared Two-Threshold Native Query `GenW` Lemma -/

theorem genW_pqNatQuery_shift_core {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {N₀ N w cap : Nat} (hw : 0 < w)
    (hN₀ : 15 ≤ N₀) (hwN₀ : w ≤ N₀) (hNN : N₀ ≤ N) (hcap : cap ≤ N)
    (Sr : PqIfaceQuerySer B w) (g : I.Tag) {gE : Gen} {lE rE La : Nat}
    (hE : GenW N₀ gE lE rE La) :
    GenW N₀ (codePrim gE lE ((Sr.nativeQueryCode hw cap).gQ g))
      (lE + (Sr.nativeQueryCode hw cap).lQ g + 6)
      (max 3 (max (rE + 1) ((Sr.nativeQueryCode hw cap).rQ g + 2)))
      (La + 5 * natFieldBits N) := by
  have hN : 15 ≤ N := by omega
  intro offs dst o ho hd hl
  dsimp only [PqIfaceQuerySer.nativeQueryCode] at hl ⊢
  obtain ⟨h1, h2⟩ := hE offs (dst + 1) o ho (by omega) (by omega)
  set offs' := (dst + 1) :: offs
  set dst' := dst + 2
  set o' := o + lE
  obtain ⟨hlS, hsS⟩ := Sr.sp_serCode (N := N₀) (by omega) hwN₀ g (o' + 4) (by omega)
  obtain ⟨hlG, hsG⟩ := sp_pqLenGuardBlk (N := N) (B := cap)
    (o := o' + 4 + Sr.serLen g + 1) hcap (by omega)
  obtain ⟨hlD, hsD⟩ := Sr.sp_desCode (N := N₀) hw (by omega) hwN₀ g
    (o' + 4 + Sr.serLen g + 1 + 5 + 4) (by omega)
  have hwGrd : wideSum N₀ (pqLenGuardBlk cap (o' + 4 + Sr.serLen g + 1)) ≤ 5 * natFieldBits N := by
    have hw0 := wideSum_le_of_smallP (N₀ := N₀) hN hsG
    rw [hlG] at hw0; exact hw0
  have hSeg1 : SmallP N₀ (qSeg1 (offs'.headD 0)) := by
    have hk : dst + 1 ≤ N₀ := by omega
    simp [offs', qSeg1, loadSlot, SmallP, SmallF, hk]
  have hQ : SmallP N₀ [.query regHp regQ regC regT] := by simp [SmallP, SmallF]
  have hSt : SmallP N₀ (storeSlot regX regD dst') := sp_storeSlot_regX (by omega)
  have hcqLen :
      (codeQueryN (Sr.serCode g) (pqLenGuardBlk cap) (B.desCode w hw g) (Sr.serLen g) 5
        offs' dst' o').length = Sr.serLen g + 5 + B.desLen w hw g + 12 := by
    simp only [codeQueryN, qSeg1, qSeg3N, loadSlot, storeSlot, List.length_append,
      List.length_cons, List.length_nil, hlS, hlG, hlD]
    omega
  have hcqW :
      wideSum N₀ (codeQueryN (Sr.serCode g) (pqLenGuardBlk cap) (B.desCode w hw g) (Sr.serLen g) 5
        offs' dst' o') ≤ 5 * natFieldBits N := by
    unfold codeQueryN
    simp only [wideSum_append, wideSum_of_smallP hN₀ hSeg1, wideSum_of_smallP hN₀ hsS,
      wideSum_of_smallP hN₀ hQ, wideSum_of_smallP hN₀ sp_qSeg3N, wideSum_of_smallP hN₀ hsD,
      wideSum_of_smallP hN₀ hSt]
    omega
  have eF := wideSum_of_smallP hN₀
    (sp_copyFin (N := N₀) (k := dst + 2) (dst := dst) (by omega) (by omega))
  dsimp only [offs', dst', o'] at hcqLen hcqW
  simp only [codePrim, List.length_append, wideSum_append, eF, copyFin_length]
  exact ⟨by omega, by omega⟩

/-! ## §3. Generic `compLen` Bound for `asmExtCodeC` -/

/-- Parameterized tight instruction-length counter over an expression bound `eLen` and
    sample/query per-site costs `sCost`, `qCost`. -/
@[expose] def tightCompLenOf {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (eLen : ∀ {Γ : List (Ty S)} {t : Ty S}, Expr O Γ t → Nat) (sCost qCost : Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S}, Comp O I Γ t → Nat
  | _, _, .ret e => eLen e
  | _, _, .bind c k => tightCompLenOf eLen sCost qCost c + tightCompLenOf eLen sCost qCost k + 6
  | _, _, .ite b c d =>
      eLen b + tightCompLenOf eLen sCost qCost c + tightCompLenOf eLen sCost qCost d + 6
  | _, _, .caseOpt e n s =>
      eLen e + tightCompLenOf eLen sCost qCost n + tightCompLenOf eLen sCost qCost s + 21
  | _, _, .caseSum e l r =>
      eLen e + tightCompLenOf eLen sCost qCost l + tightCompLenOf eLen sCost qCost r + 39
  | _, _, .sample _ e => eLen e + sCost
  | _, _, .query _ e => eLen e + qCost
  | _, _, .iter _ e b => eLen e + tightCompLenOf eLen sCost qCost b + 28
  | _, _, .findM _ e b => eLen e + tightCompLenOf eLen sCost qCost b + 52
  | _, _, .anyM _ e b => eLen e + tightCompLenOf eLen sCost qCost b + 52
  | _, _, .mapM _ e b => eLen e + tightCompLenOf eLen sCost qCost b + 52
  | _, _, .consumeFirstM _ l p mk =>
      eLen l + tightCompLenOf eLen sCost qCost p + eLen mk + 104
  | _, _, .foldM _ l z fn =>
      eLen l + eLen z + tightCompLenOf eLen sCost qCost fn + 47

theorem compLen_asmExtCodeC_gen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (eLen : ∀ {Γ : List (Ty S)} {t : Ty S}, Expr O Γ t → Nat) (sCost qCost qExtra : Nat)
    (hE : ∀ {Γ t} (e : Expr O Γ t), exprLen E e ≤ eLen e)
    (hS : ∀ s, sc.lS s + 6 ≤ sCost) (hQ : ∀ g, qc.lQ g + 6 ≤ qCost + qExtra) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      compLen E (asmExtCodeC sc qc concreteCompMapCfmCode) cm ≤
        tightCompLenOf eLen sCost qCost cm + qExtra * compQueries cm := by
  set EC := asmExtCodeC sc qc concreteCompMapCfmCode
  intro Γ t cm
  induction cm with
  | ret e =>
    have he := hE e
    change exprLen E e ≤ eLen e + qExtra * 0; omega
  | bind c k ihc ihk =>
    change compLen E EC c + compLen E EC k + 6 ≤ _
    dsimp only [tightCompLenOf, compQueries]; rw [Nat.mul_add]; omega
  | ite b c d ihc ihd =>
    have hb := hE b
    change (exprLen E b + 4 + (compLen E EC d + 2 + compLen E EC c)) ≤ _
    dsimp only [tightCompLenOf, compQueries]; rw [Nat.mul_add]; omega
  | caseOpt e n s ihn ihs =>
    have he := hE e
    change (exprLen E e + 4 + (compLen E EC n + 2 + (9 + compLen E EC s + 6))) ≤ _
    dsimp only [tightCompLenOf, compQueries]; rw [Nat.mul_add]; omega
  | caseSum e l r ihl ihr =>
    have he := hE e
    change (exprLen E e + 7 + (9 + compLen E EC l + 6 + 2 + (9 + compLen E EC r + 6))) ≤ _
    dsimp only [tightCompLenOf, compQueries]; rw [Nat.mul_add]; omega
  | sample s e =>
    have he := hE e; have hs := hS s
    change exprLen E e + sc.lS s + 6 ≤ eLen e + sCost + qExtra * 0; omega
  | query g e =>
    have he := hE e; have hq := hQ g
    change exprLen E e + qc.lQ g + 6 ≤ eLen e + qCost + qExtra * 1; omega
  | iter n e b ih =>
    have he := hE e
    change exprLen E e + compLen E EC b + 28 ≤ _
    dsimp only [tightCompLenOf, compQueries]; omega
  | findM K e b ih =>
    have he := hE e
    change findMLen K (exprLen E e) (compLen E EC b) ≤ _
    dsimp only [tightCompLenOf, findMLen, compQueries]; omega
  | anyM K e b ih =>
    have he := hE e
    change anyMLen K (exprLen E e) (compLen E EC b) ≤ _
    dsimp only [tightCompLenOf, anyMLen, compQueries]; omega
  | mapM K e b ih =>
    have he := hE e
    change exprLen E e + compLen E EC b + 52 ≤ _
    dsimp only [tightCompLenOf, compQueries]; omega
  | consumeFirstM K l p mk ih =>
    have hl := hE l; have hm := hE mk
    have hc := consumeFirstMLen_le (C := 104) (by decide) K (exprLen E l) (compLen E EC p)
      (exprLen E mk)
    change Computational.Proofs.WordRAM.Compile.CompConsumeFirst.consumeFirstMLen K
      (exprLen E l) (compLen E EC p) (exprLen E mk) ≤ _
    dsimp only [tightCompLenOf, compQueries]; omega
  | foldM K l z fn ih =>
    have hl := hE l; have hz := hE z
    change exprLen E l + exprLen E z + compLen E EC fn + 47 ≤ _
    dsimp only [tightCompLenOf, compQueries]; omega

/-! ## §4. Generic Two-Threshold Shifted `GenW N₀` for `asmExtCodeC` -/

theorem compileComp_asmExtCodeC_genW_gen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {N₀ w wS wQ : Nat} (E : ExtCode O) (wOp : O.Op → Nat)
    (sc : SampCode I) (qc : QueryCode I)
    (hN15 : 15 ≤ N₀) (hwN₀ : w ≤ N₀) (hEW : ExtWOp N₀ wOp E)
    (hSmp : ∀ (s : I.smp.Samp) ga la ra La, GenW N₀ ga la ra La →
      GenW N₀ (codePrim ga la (sc.gS s)) (la + sc.lS s + 6) (max 3 (max (ra + 1) (sc.rS s + 2)))
        (La + wS))
    (hQry : ∀ (g : I.Tag) ga la ra La, GenW N₀ ga la ra La →
      GenW N₀ (codePrim ga la (qc.gQ g)) (la + qc.lQ g + 6) (max 3 (max (ra + 1) (qc.rQ g + 2)))
        (La + wQ)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      GenW N₀ (compileComp w E (asmExtCodeC sc qc concreteCompMapCfmCode) cm)
        (compLen E (asmExtCodeC sc qc concreteCompMapCfmCode) cm)
        (compReq E (asmExtCodeC sc qc concreteCompMapCfmCode) cm)
        (compLitW cm + compOpW wOp cm + compSamps cm * wS + compQueries cm * wQ) := by
  have hDum := dummyEC_extWC (O := O) (I := I) hN15
  intro Γ t cm
  induction cm with
  | ret e =>
    exact genW_mono_L (compileExpr_genW_op E hN15 hwN₀ hEW e)
      (by simp only [compLitW, compOpW, compSamps, compQueries]; omega)
  | bind c k ihc ihk =>
    exact genW_mono_L (genW_let hN15 ihc ihk)
      (by simp only [compLitW, compOpW, compSamps, compQueries]; ring_nf; omega)
  | ite b c d ihc ihd =>
    exact genW_mono_L (hDum.ite _ _ _ _ _ _ _ _ _ _ _ _
      (compileExpr_genW_op E hN15 hwN₀ hEW b) ihc ihd)
      (by simp only [compLitW, compOpW, compSamps, compQueries]; ring_nf; omega)
  | caseOpt e n s ihn ihs =>
    exact genW_mono_L (hDum.caseOpt _ _ _ _ _ _ _ _ _ _ _ _
      (compileExpr_genW_op E hN15 hwN₀ hEW e) ihn ihs)
      (by simp only [compLitW, compOpW, compSamps, compQueries]; ring_nf; omega)
  | caseSum e l r ihl ihr =>
    exact genW_mono_L (hDum.caseSum _ _ _ _ _ _ _ _ _ _ _ _
      (compileExpr_genW_op E hN15 hwN₀ hEW e) ihl ihr)
      (by simp only [compLitW, compOpW, compSamps, compQueries]; ring_nf; omega)
  | sample s e =>
    exact genW_mono_L (hSmp s _ _ _ _ (compileExpr_genW_op E hN15 hwN₀ hEW e))
      (by simp only [compLitW, compOpW, compSamps, compQueries]; omega)
  | query g e =>
    exact genW_mono_L (hQry g _ _ _ _ (compileExpr_genW_op E hN15 hwN₀ hEW e))
      (by simp only [compLitW, compOpW, compSamps, compQueries]; omega)
  | iter n e b ih =>
    exact genW_mono_L (hDum.iter n _ _ _ _ _ _ _ _
      (compileExpr_genW_op E hN15 hwN₀ hEW e) ih)
      (by simp only [compLitW, compOpW, compSamps, compQueries]; omega)
  | findM K l p ih =>
    exact genW_mono_L (hDum.findM K _ _ _ _ _ _ _ _
      (compileExpr_genW_op E hN15 hwN₀ hEW l) ih)
      (by simp only [compLitW, compOpW, compSamps, compQueries]; omega)
  | anyM K l p ih =>
    exact genW_mono_L (hDum.anyM K _ _ _ _ _ _ _ _
      (compileExpr_genW_op E hN15 hwN₀ hEW l) ih)
      (by simp only [compLitW, compOpW, compSamps, compQueries]; omega)
  | mapM K l fn ih =>
    exact genW_mono_L (hDum.mapM K _ _ _ _ _ _ _ _
      (compileExpr_genW_op E hN15 hwN₀ hEW l) ih)
      (by simp only [compLitW, compOpW, compSamps, compQueries]; omega)
  | consumeFirstM K l p mk ih =>
    exact genW_mono_L (hDum.consumeFirstM K _ _ _ _ _ _ _ _ _ _ _ _
      (compileExpr_genW_op E hN15 hwN₀ hEW l) ih
      (compileExpr_genW_op E hN15 hwN₀ hEW mk))
      (by simp only [compLitW, compOpW, compSamps, compQueries]; ring_nf; omega)
  | foldM K l z fn ih =>
    exact genW_mono_L (hDum.foldM K _ _ _ _ _ _ _ _ _ _ _ _
      (compileExpr_genW_op E hN15 hwN₀ hEW l)
      (compileExpr_genW_op E hN15 hwN₀ hEW z) ih)
      (by simp only [compLitW, compOpW, compSamps, compQueries]; ring_nf; omega)

/-- Specialization of `compileComp_asmExtCodeC_genW_gen` with `atomicSampCodeR` pre-discharged at
    `wS = 47 * natFieldBits N`. -/
theorem compileComp_asmExtCodeC_atomicSmp_genW {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {N₀ N w wQ : Nat} (E : ExtCode pqAtomicOps)
    (wOp : pqAtomicOps.Op → Nat) (hw : 64 ≤ w) (hw0 : 0 < w)
    (hN₀ : 512 ≤ N₀) (hwN₀ : w ≤ N₀) (hNN : N₀ ≤ N) (hwc : wordCap w ≤ N)
    (hEW : ExtWOp N₀ wOp E) (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w hw0)
    (qc : QueryCode (reSampI I f))
    (hQry : ∀ (g : (reSampI I f).Tag) ga la ra La, GenW N₀ ga la ra La →
      GenW N₀ (codePrim ga la (qc.gQ g)) (la + qc.lQ g + 6) (max 3 (max (ra + 1) (qc.rQ g + 2)))
        (La + wQ)) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps (reSampI I f) Γ t),
      GenW N₀ (compileComp w E (asmExtCodeC (atomicSampCodeR w hw0 hI) qc concreteCompMapCfmCode) cm)
        (compLen E (asmExtCodeC (atomicSampCodeR w hw0 hI) qc concreteCompMapCfmCode) cm)
        (compReq E (asmExtCodeC (atomicSampCodeR w hw0 hI) qc concreteCompMapCfmCode) cm)
        (compLitW cm + compOpW wOp cm + compSamps cm * (47 * natFieldBits N) +
          compQueries cm * wQ) := by
  have hN15 : 15 ≤ N₀ := by omega
  have hSmpW := atomicSampCodeR_W (I := reSampI I f) (N := N) (w := w) hw0 (by omega) hwc
    (by omega) hI
  have hSmpL := atomicSampCodeR_L64 (I := reSampI I f) (C := 47) hw le_rfl hI
  intro Γ t cm
  refine compileComp_asmExtCodeC_genW_gen E wOp (atomicSampCodeR w hw0 hI) qc hN15 hwN₀ hEW
    (wS := 47 * natFieldBits N) (fun s ga la ra La hE => ?_) hQry cm
  have hs := genW_codePrim_shift hN15 hNN hE (hSmpW.1 s)
  have hsl : (atomicSampCodeR w hw0 hI).lS s ≤ 47 := by have := hSmpL.1 s; omega
  have hmul : (atomicSampCodeR w hw0 hI).lS s * natFieldBits N ≤ 47 * natFieldBits N :=
    Nat.mul_le_mul_right _ hsl
  exact genW_mono_L hs (by omega)

/-! ## §5. Generic Phase Raw & `ramProgramBits` + 1-Stage/2-Stage `descBits` Closers -/

theorem compilePhase_raw_of_genW {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {N₀ w cP Wpc wBody : Nat}
    (E : ExtCode O) (EC : ExtCodeC O I) (pc : PhaseCode)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t)
    (hN15 : 15 ≤ N₀)
    (hlenPC : pc.pre.length + pc.suf.length ≤ cP)
    (hwidePC : wideSum N₀ pc.pre + wideSum N₀ pc.suf ≤ Wpc)
    (hoffs : ∀ k ∈ pc.offs, k ≤ N₀)
    (hreq : pc.dst + compReq E EC cm ≤ N₀)
    (hpre : pc.pre.length + compLen E EC cm ≤ N₀)
    (hgen : GenW N₀ (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) wBody) :
    (compilePhase w E EC pc cm).length ≤ cP + compLen E EC cm + 1 ∧
      wideSum N₀ (compilePhase w E EC pc cm) ≤ Wpc + wBody := by
  obtain ⟨gLen, gW⟩ := hgen pc.offs pc.dst pc.pre.length hoffs hreq hpre
  have hh := wideBits_halt_zero hN15 pc.ptr pc.len
  have h0 : wideSum N₀ ([] : List (RAMInstr numRegs)) = 0 := rfl
  refine ⟨by rw [compilePhase_length, gLen]; omega, ?_⟩
  simp only [compilePhase, phaseProg, wideSum_append, wideSum_cons, hh, h0]; omega

theorem compilePhase_bits_of_genW {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {N₀ w cP Wpc wBody : Nat}
    (E : ExtCode O) (EC : ExtCodeC O I) (pc : PhaseCode)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t)
    (hN15 : 15 ≤ N₀)
    (hlenPC : pc.pre.length + pc.suf.length ≤ cP)
    (hwidePC : wideSum N₀ pc.pre + wideSum N₀ pc.suf ≤ Wpc)
    (hoffs : ∀ k ∈ pc.offs, k ≤ N₀)
    (hreq : pc.dst + compReq E EC cm ≤ N₀)
    (hpre : pc.pre.length + compLen E EC cm ≤ N₀)
    (hgen : GenW N₀ (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) wBody) :
    ramProgramBits (compilePhase w E EC pc cm) ≤
      12 + natFieldBits (N₀ + cP + 1) +
        (cP + compLen E EC cm + 1) * (44 + natFieldBits N₀) + Wpc + wBody := by
  obtain ⟨hplen, hwTot⟩ := compilePhase_raw_of_genW E EC pc cm hN15 hlenPC hwidePC hoffs hreq hpre hgen
  have hplenN : (compilePhase w E EC pc cm).length ≤ N₀ + cP + 1 := by
    obtain ⟨gLen, _⟩ := hgen pc.offs pc.dst pc.pre.length hoffs hreq hpre
    rw [compilePhase_length, gLen]; omega
  have hlenBits := natFieldBits_mono hplenN
  have hmul := Nat.mul_le_mul_right (44 + natFieldBits N₀) hplen
  have hprog := ramProgramBits_le_44_wide hN15 (compilePhase w E EC pc cm)
  omega

theorem red1_descBits_of_phases {N₀ cP Wpc cOp L1 L2 L3 T1 T2 T3 Sz1 Sz2 Sz3
    S1 S2 S3 Q1 Q2 Q3 wS wS' wQ wQ' B1 B2 B3 : Nat}
    (hp1 : B1 ≤ 12 + natFieldBits (N₀ + cP + 1) + (cP + L1 + 1) * (44 + natFieldBits N₀) + Wpc +
      4 * Sz1 + cOp * T1 + S1 * wS + Q1 * wQ)
    (hp2 : B2 ≤ 12 + natFieldBits (N₀ + cP + 1) + (cP + L2 + 1) * (44 + natFieldBits N₀) + Wpc +
      4 * Sz2 + cOp * T2 + S2 * wS + Q2 * wQ)
    (hp3 : B3 ≤ 12 + natFieldBits (N₀ + cP + 1) + (cP + L3 + 1) * (44 + natFieldBits N₀) + Wpc +
      4 * Sz3 + cOp * T3 + S3 * wS + Q3 * wQ)
    (hl1 : L1 ≤ T1) (hl2 : L2 ≤ T2) (hl3 : L3 ≤ T3)
    (hwS : wS ≤ wS') (hwQ : wQ ≤ wQ') :
    B1 + B2 + B3 ≤
      3 * (12 + natFieldBits (N₀ + cP + 1) + (cP + 1) * (44 + natFieldBits N₀) + Wpc) +
        (T1 + T2 + T3) * (44 + cOp + natFieldBits N₀) +
        4 * (Sz1 + Sz2 + Sz3) + (S1 + S2 + S3) * wS' + (Q1 + Q2 + Q3) * wQ' := by
  have hM := Nat.mul_le_mul_right (44 + natFieldBits N₀) (show L1 + L2 + L3 ≤ T1 + T2 + T3 by omega)
  have hS := Nat.mul_le_mul_left (S1 + S2 + S3) hwS
  have hQ := Nat.mul_le_mul_left (Q1 + Q2 + Q3) hwQ
  have h1 : (cP + L1 + 1) * (44 + natFieldBits N₀) + (cP + L2 + 1) * (44 + natFieldBits N₀) +
      (cP + L3 + 1) * (44 + natFieldBits N₀) =
      3 * ((cP + 1) * (44 + natFieldBits N₀)) + (L1 + L2 + L3) * (44 + natFieldBits N₀) := by ring
  have h2 : S1 * wS + S2 * wS + S3 * wS = (S1 + S2 + S3) * wS := by ring
  have h3 : Q1 * wQ + Q2 * wQ + Q3 * wQ = (Q1 + Q2 + Q3) * wQ := by ring
  have h4 : (T1 + T2 + T3) * (44 + natFieldBits N₀) + (cOp * T1 + cOp * T2 + cOp * T3) =
      (T1 + T2 + T3) * (44 + cOp + natFieldBits N₀) := by ring
  omega

theorem red2_descBits_of_phases {N₀ cP Wpc cOp L1 L2 L3 L4 L5 L6 T1 T2 T3 T4 T5 T6
    Sz1 Sz2 Sz3 Sz4 Sz5 Sz6 S1 S2 S3 S4 S5 S6 Q1 Q2 Q3 Q4 Q5 Q6
    wS wS' wQ wQ' B1 B2 B3 B4 B5 B6 : Nat}
    (hp1 : B1 ≤ 12 + natFieldBits (N₀ + cP + 1) + (cP + L1 + 1) * (44 + natFieldBits N₀) + Wpc +
      4 * Sz1 + cOp * T1 + S1 * wS + Q1 * wQ)
    (hp2 : B2 ≤ 12 + natFieldBits (N₀ + cP + 1) + (cP + L2 + 1) * (44 + natFieldBits N₀) + Wpc +
      4 * Sz2 + cOp * T2 + S2 * wS + Q2 * wQ)
    (hp3 : B3 ≤ 12 + natFieldBits (N₀ + cP + 1) + (cP + L3 + 1) * (44 + natFieldBits N₀) + Wpc +
      4 * Sz3 + cOp * T3 + S3 * wS + Q3 * wQ)
    (hp4 : B4 ≤ 12 + natFieldBits (N₀ + cP + 1) + (cP + L4 + 1) * (44 + natFieldBits N₀) + Wpc +
      4 * Sz4 + cOp * T4 + S4 * wS + Q4 * wQ)
    (hp5 : B5 ≤ 12 + natFieldBits (N₀ + cP + 1) + (cP + L5 + 1) * (44 + natFieldBits N₀) + Wpc +
      4 * Sz5 + cOp * T5 + S5 * wS + Q5 * wQ)
    (hp6 : B6 ≤ 12 + natFieldBits (N₀ + cP + 1) + (cP + L6 + 1) * (44 + natFieldBits N₀) + Wpc +
      4 * Sz6 + cOp * T6 + S6 * wS + Q6 * wQ)
    (hl1 : L1 ≤ T1) (hl2 : L2 ≤ T2) (hl3 : L3 ≤ T3)
    (hl4 : L4 ≤ T4) (hl5 : L5 ≤ T5) (hl6 : L6 ≤ T6)
    (hwS : wS ≤ wS') (hwQ : wQ ≤ wQ') :
    B1 + B2 + B3 + B4 + B5 + B6 ≤
      6 * (12 + natFieldBits (N₀ + cP + 1) + (cP + 1) * (44 + natFieldBits N₀) + Wpc) +
        (T1 + T2 + T3 + T4 + T5 + T6) * (44 + cOp + natFieldBits N₀) +
        4 * (Sz1 + Sz2 + Sz3 + Sz4 + Sz5 + Sz6) +
        (S1 + S2 + S3 + S4 + S5 + S6) * wS' + (Q1 + Q2 + Q3 + Q4 + Q5 + Q6) * wQ' := by
  have hM := Nat.mul_le_mul_right (44 + natFieldBits N₀)
    (show L1 + L2 + L3 + L4 + L5 + L6 ≤ T1 + T2 + T3 + T4 + T5 + T6 by omega)
  have hS := Nat.mul_le_mul_left (S1 + S2 + S3 + S4 + S5 + S6) hwS
  have hQ := Nat.mul_le_mul_left (Q1 + Q2 + Q3 + Q4 + Q5 + Q6) hwQ
  have h1 : (cP + L1 + 1) * (44 + natFieldBits N₀) + (cP + L2 + 1) * (44 + natFieldBits N₀) +
      (cP + L3 + 1) * (44 + natFieldBits N₀) + (cP + L4 + 1) * (44 + natFieldBits N₀) +
      (cP + L5 + 1) * (44 + natFieldBits N₀) + (cP + L6 + 1) * (44 + natFieldBits N₀) =
      6 * ((cP + 1) * (44 + natFieldBits N₀)) +
        (L1 + L2 + L3 + L4 + L5 + L6) * (44 + natFieldBits N₀) := by ring
  have h2 : S1 * wS + S2 * wS + S3 * wS + S4 * wS + S5 * wS + S6 * wS =
      (S1 + S2 + S3 + S4 + S5 + S6) * wS := by ring
  have h3 : Q1 * wQ + Q2 * wQ + Q3 * wQ + Q4 * wQ + Q5 * wQ + Q6 * wQ =
      (Q1 + Q2 + Q3 + Q4 + Q5 + Q6) * wQ := by ring
  have h4 : (T1 + T2 + T3 + T4 + T5 + T6) * (44 + natFieldBits N₀) +
      (cOp * T1 + cOp * T2 + cOp * T3 + cOp * T4 + cOp * T5 + cOp * T6) =
      (T1 + T2 + T3 + T4 + T5 + T6) * (44 + cOp + natFieldBits N₀) := by ring
  omega

end Computational.Proofs.WordRAM.Compile.AutoCompileMiscPqTight
