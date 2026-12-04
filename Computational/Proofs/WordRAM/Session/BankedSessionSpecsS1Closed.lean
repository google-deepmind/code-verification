/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1 -- proof-setup: allow-public-import SessionS1StaticBounds, SessionS1ExtraWordBounds, and SessionS1PhaseSpecs appear in public S1 closed theorems
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.AtomicT1
import Computational.Proofs.WordRAM.Session.AutoSessBankedCore
import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ
import Computational.Proofs.WordRAM.Session.DynSessionRAMRedsTightStaticAll
import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr
import Computational.Proofs.WordRAM.Session.SessionAllPrimCap
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices
import Computational.Proofs.WordRAM.Session.SpkCompile
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Mathlib.Tactic.Linarith

/-!
# Closed Slice `s1` Static & Outer-Coin Extra-Word Dischargers (`BankedSessionSpecsS1Closed`)

**Not trusted.** Discharges the Slice `s1` (`#25`–`#29` + `spkLeakRedU`) residual bundles of
`BankedSessionSpecsS1`:

1. **`§1` Unconditional `SessionS1StaticBounds` (`dynSessionRAMRedsTight_s1StaticBounds`)**:
   * Discharges all 6 `SessStaticOK` fields (`spkLeakRed`, `spkLeakRedU`, `hop2PrgRedK`,
     `hop2PrfRedK`, `epoch0Red`, `uniformStartRed`) directly from
     `DynSessionRAMRedsTightStaticAll.dynSessionRAMRedsTight_static`.
2. **`§2` Generic `WCost` from `CompXB / D` & All-32-`SessOp` `1024`-Divisor `QueryCode.XQ` Bounds**:
   * Proves `wCost_of_compXB_div` and `1024 * (primCallWords w bPrim pq - 512) ≤ qc.XQ` across
     both `sessCoinBaseQueryCodeTight` (`mul_1024_primExtra_le_coinTight_XQ`) and
     `sessBasePtPrfQueryCodeTight` (`mul_1024_wtStageExtra_le_baseTight_XQ`) for all `bPrim ≤ spkOpCapTight`.
3. **`§3` Unconditional `#25` (`epoch0Red`) & `#26` (`uniformStartRed`) Extra-Word Dischargers**:
   * Closes `dynEpoch0Red_s1ExtraWords` and `dynUniformStartRed_s1ExtraWords` directly from
     `dynEpoch0Red_tightRuntime` and `dynUniformStartRed_tightRuntime`, reducing the remaining
     extra-word obligations on `s1` to the 3-field `SessionS1SpkExtraWordBounds` (`#27`–`#29`).
-/

public section

set_option autoImplicit false

open Computational.Proofs.WordRAM.Session.AutoSessBankedCore (boolLeafSlack
  flatSer_bits_32_le sessCod_cap_16_le_ndesTD_2048 sessDomSer_bits_32_le_pre
  wCost_mono_rem wCost_of_compXB_div)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1Closed

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey maxForwardJumps)
open CryptoVerification.E2E (Bytes ratchetCostBudgetN spkHopBudgetN spkSwapHybridCount)
open CryptoVerification.E2E.Abstract (sessionGameAnsBound sessionWireMin)
open CryptoVerification.E2E.RAM (PtPrfG SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open SessionPrim (SessOp SessPrimQuery sessPrimSpec)
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open _root_.ReductionDsl (B BV256 Comp CostedReduction Env Iface Ops PK PtT Sig SigCodec Ty U32 U64
  atomicSessionOps atomicSig coinOnlyIface e2eSessionCodec extractPtPrfBaseIface spqrDirT
  spqrEpochLinkT spqrParamsT spqrPrevEntryT)
open Computational.Proofs.ReductionDsl.OpQuerySess (grpIn spqrIn symIn)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (run_simulateQ_ansGuard_inl
  run_simulateQ_ansGuard_inr)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra loopX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (asmExtCodeC concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ansGuard gsupp numRegs wireCoins
  wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost)
open Computational.Proofs.WordRAM.Link.BankedChainStages (primCallWords)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (nserBase nserBool nserNat nserOpt nserPrefixed
  nserProd nserSum nserUnit)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl grpCod_adm spqrCod_adm symCod_adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf_spec sLayPt)
open Computational.Proofs.WordRAM.Native.SessQuerySer (curveOpDomSer_bits flatSer grpOpDomSer_bits
  prefixedFlatSer ptDecDomSer_bits ptEncDomSer_bits regQ_ge13 samplePtDomSer_bits sessDomSer
  sessDomTy sessDom_tyFlat sessOpFlat spqrFlatOpDomSer_bits spqrOpFlat symOpDomSer_bits tyFlat)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (primCallWords_le_div
  sessAllPrimCap_le_spkOpCapTight wtStageExtra)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1 (SessionS1StaticBounds)
open Computational.Proofs.WordRAM.Session.DynSessionRAMRedsTightStaticAll
  (SessRAMRedsStatic dynSessionRAMRedsTight_static)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynEpoch0Red_tightRuntime
  dynSessionRAMRedsTight dynUniformStartRed_tightRuntime)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (reSampQC)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (liftSessCoinBaseRed reSampEC
  sessBaseIface sessBaseReSampFn sessBaseReSampWireBij sessBaseWireBij sessCoinBaseIface
  sessCoinBaseReSampFn sessCoinBaseReSampWireBij)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (KSerI kFlatSer kListBits kListLoopT
  kserBase kserBool kserListGen kserListInner kserListOuter kserNat kserOpt kserPrefixed kserProd
  kserSum kserUnit spqrChainAddEpochDomSer spqrChainAddEpochDomSer_bits spqrChainKSer spqrDirKSer
  spqrEpochLinkKSer)
open Computational.Proofs.WordRAM.Session.SessionAllPrimCap (sessAllPrimCap)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices (queriesIn_true_s1)
open Computational.Proofs.WordRAM.Session.SpkCompile (extractPtPrfBaseWireBij)
open Computational.Proofs.WordRAM.Session.SpkExtCode (preReSampAtomicSampCode
  reSampEC_sessCoinBase_eq)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SessCoinTightRuntimeBounds
  sessBasePtPrfQueryCodeTight sessCoinBaseAnsPredTight sessCoinBaseQueryCodeTight
  sessCoinBaseTightDynKit spkOpCapTight)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (mkCapTagEntry spkSessXF spkSessXI spkSessXS)

/-! ## §1. Unconditional `SessionS1StaticBounds` on `dynSessionRAMRedsTight` -/

/-- **Unconditional `SessionS1StaticBounds`** across all 6 Slice `s1` transducers of
`dynSessionRAMRedsTight` (`spkLeakRed`, `spkLeakRedU`, `hop2PrgRedK`, `hop2PrfRedK`, `epoch0Red`,
`uniformStartRed`), discharged from `DynSessionRAMRedsTightStaticAll.dynSessionRAMRedsTight_static`. -/
theorem dynSessionRAMRedsTight_s1StaticBounds {ℓ w n_red qep q : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    SessionS1StaticBounds
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q) := by
  have hPt := (ptBitsOf_spec hPtFixed).1
  have hS : SessRAMRedsStatic qep q
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q) :=
    dynSessionRAMRedsTight_static hWin hℓ hWRAM hPt C K Dh encPt encT decT lam
      (pos_of_ramWordWindow hWin) _
  exact
    { spkLeakRed := ⟨hS.spk.spkLeakRed.1, hS.spk.spkLeakRed.2⟩
      spkLeakRedU := ⟨hS.spkLeakRedU.1, hS.spkLeakRedU.2⟩
      hop2PrgRedK := fun j hj => ⟨(hS.spk.hop2PrgRedK j hj).1, (hS.spk.hop2PrgRedK j hj).2⟩
      hop2PrfRedK := fun j hj => ⟨(hS.spk.hop2PrfRedK j hj).1, (hS.spk.hop2PrfRedK j hj).2⟩
      epoch0Red := ⟨hS.epoch0Red.1, hS.epoch0Red.2⟩
      uniformStartRed := ⟨hS.uniformStartRed.1, hS.uniformStartRed.2⟩ }

/-! ## §2. Generic `WCost` from `CompXB / D` & All-32-`SessOp` `1024`-Divisor `QueryCode.XQ` Bounds -/

section DivWCost


private theorem kFlatSer_bits_32_le {S : Sig} {enc : (b : S.Base) → S.den b → List Bool}
    {w : ℕ} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : tyFlat t = true) (π : List Bool) (v : t.denote),
      32 * ((kFlatSer (w := w) (enc := enc) h13 t h π).bits v).length ≤
        2 * (kFlatSer (w := w) (enc := enc) h13 t h π).time v
  | .base _, _, _, _ => by simp only [kFlatSer, kserBase]; omega
  | .unit, _, _, _ => by simp only [kFlatSer, kserUnit, List.length_nil]; omega
  | .bool, _, _, _ => by simp only [kFlatSer, kserBool, List.length_singleton]; omega
  | .nat, _, _, _ => by simp only [kFlatSer, kserNat]; omega
  | .opt _, _, _, none => by simp only [kFlatSer, kserOpt, List.length_singleton]; omega
  | .opt t, h, π, some a => by
      have ih := kFlatSer_bits_32_le (enc := enc) (w := w) h13 t h (π ++ [false]) a
      simp only [kFlatSer, kserOpt, List.length_cons]
      omega
  | .prod t u, h, π, v => by
      have ih1 := kFlatSer_bits_32_le (enc := enc) (w := w) h13 t (Bool.and_eq_true_iff.1 h).1
        (π ++ [false]) v.1
      have ih2 := kFlatSer_bits_32_le (enc := enc) (w := w) h13 u (Bool.and_eq_true_iff.1 h).2
        (π ++ [true]) v.2
      simp only [kFlatSer, kserProd, List.length_append]
      omega
  | .sum t _, h, π, .inl a => by
      have ih := kFlatSer_bits_32_le (enc := enc) (w := w) h13 t (Bool.and_eq_true_iff.1 h).1
        (π ++ [true]) a
      simp only [kFlatSer, kserSum, List.length_cons]
      omega
  | .sum _ u, h, π, .inr b => by
      have ih := kFlatSer_bits_32_le (enc := enc) (w := w) h13 u (Bool.and_eq_true_iff.1 h).2
        (π ++ [true]) b
      simp only [kFlatSer, kserSum, List.length_cons]
      omega
  | .list _, h, _, _ | .tbl _, h, _, _ => Bool.noConfusion h

private theorem kListBits_32_le_loopT {α : Type} (eb : α → List Bool) (et : α → ℕ)
    (hle : ∀ a, 32 * (eb a).length ≤ 2 * et a) :
    ∀ l : List α, 32 * (kListBits eb l).length ≤ 2 * kListLoopT et l + 30
  | [] => by simp [kListBits, kListLoopT]
  | a :: l => by
      have h1 := hle a
      have ih := kListBits_32_le_loopT eb et hle l
      simp only [kListBits, kListLoopT, List.length_cons, List.length_append]
      omega

private theorem spqrDirKSer_bits_32_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (π : List Bool)
    (d : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote) :
    32 * ((spqrDirKSer (ℓ := ℓ) (Pt := Pt) w h13 π).bits d).length ≤
      2 * (spqrDirKSer (ℓ := ℓ) (Pt := Pt) w h13 π).time d := by
  rcases d with ⟨u, b1, prevs, b2⟩
  have hu := kFlatSer_bits_32_le (enc := aEnc ℓ Pt) (w := w) h13 U32 rfl (π ++ [false]) u
  have hb1 := kFlatSer_bits_32_le (enc := aEnc ℓ Pt) (w := w) h13 (B 32) rfl
    ((π ++ [true]) ++ [false]) b1
  have hb2 := kFlatSer_bits_32_le (enc := aEnc ℓ Pt) (w := w) h13 (B 35) rfl
    (((π ++ [true]) ++ [true]) ++ [true]) b2
  have hp := kListBits_32_le_loopT _ _
    (fun e => kFlatSer_bits_32_le (enc := aEnc ℓ Pt) (w := w) h13 spqrPrevEntryT rfl [false] e)
    prevs
  simp only [spqrDirKSer, kserProd, KSerI.liftLvl, kserListInner, kserListGen, List.length_append]
  omega

private theorem spqrEpochLinkKSer_bits_32_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (π : List Bool)
    (lk : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote) :
    32 * ((spqrEpochLinkKSer (ℓ := ℓ) (Pt := Pt) w h13 π).bits lk).length ≤
      2 * (spqrEpochLinkKSer (ℓ := ℓ) (Pt := Pt) w h13 π).time lk := by
  rcases lk with ⟨d1, d2⟩
  cases d1 with
  | none =>
      cases d2 with
      | none =>
          simp only [spqrEpochLinkKSer, kserProd, kserOpt, List.length_append,
            List.length_singleton]
          omega
      | some a2 =>
          have h2 := spqrDirKSer_bits_32_le (ℓ := ℓ) (Pt := Pt) (w := w) h13
            ((π ++ [true]) ++ [false]) a2
          simp only [spqrEpochLinkKSer, kserProd, kserOpt, List.length_append, List.length_cons,
            List.length_nil]
          omega
  | some a1 =>
      have h1 := spqrDirKSer_bits_32_le (ℓ := ℓ) (Pt := Pt) (w := w) h13
        ((π ++ [false]) ++ [false]) a1
      cases d2 with
      | none =>
          simp only [spqrEpochLinkKSer, kserProd, kserOpt, List.length_append, List.length_cons,
            List.length_nil]
          omega
      | some a2 =>
          have h2 := spqrDirKSer_bits_32_le (ℓ := ℓ) (Pt := Pt) (w := w) h13
            ((π ++ [true]) ++ [false]) a2
          simp only [spqrEpochLinkKSer, kserProd, kserOpt, List.length_append, List.length_cons]
          omega

private theorem spqrChainAddEpochDomSer_bits_32_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (x : (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)).denote) :
    32 * ((spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre).bits x).length ≤
      2 * (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre).time x := by
  rcases x with ⟨⟨v0, e0, links, next, e1, params⟩, ep, sec⟩
  have hv0 := kFlatSer_bits_32_le (enc := aEnc ℓ Pt) (w := w) h13 U32 rfl ([false] ++ [false]) v0
  have he0 := kFlatSer_bits_32_le (enc := aEnc ℓ Pt) (w := w) h13 U64 rfl
    (([false] ++ [true]) ++ [false]) e0
  have htail := kFlatSer_bits_32_le (enc := aEnc ℓ Pt) (w := w) h13
    (.prod (B 32) (.prod U64 (.opt spqrParamsT)))
    rfl ((([false] ++ [true]) ++ [true]) ++ [true]) (next, (e1, params))
  have hep := kFlatSer_bits_32_le (enc := aEnc ℓ Pt) (w := w) h13 (.prod U64 BV256)
    rfl [true] (ep, sec)
  have hlk := kListBits_32_le_loopT _ _
    (fun lk => spqrEpochLinkKSer_bits_32_le (ℓ := ℓ) (Pt := Pt) (w := w) h13 [false] lk) links
  simp only [spqrChainAddEpochDomSer, KSerI.toNSerI, kserPrefixed, kserProd, spqrChainKSer,
    KSerI.liftLvl, kserListOuter, kserListGen, List.length_append]
  omega

private theorem primExtra_1024_le_coin_ser_des {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hw64 : 64 ≤ w) (o : SessOp) (ho : sessOpFlat o = true)
    (x : (sessDomTy ℓ Pt o).denote) (pq : (sessPrimSpec ℓ Pt).Domain)
    (hbPrim : bPrim pq ≤ spkOpCapTight ℓ o)
    (hbits : (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o ho).bits x = BitCodec.encode pq)
    (codT : Ty (atomicSig ℓ Pt)) (hnt : codT.NoTbl)
    (hUnit : codT = .unit → spkOpCapTight ℓ o ≤ 2048) :
    1024 * (primCallWords w bPrim pq - 512) ≤
      2 * (5 + (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o ho).time x + 5) +
        ((BitCodec.encode pq).length + spkOpCapTight ℓ o) +
        4 + ndesTD (sLayPt ℓ Pt codT hnt) w (spkOpCapTight ℓ o) + 12 := by
  by_cases hle : primCallWords w bPrim pq ≤ 512
  · have hz : primCallWords w bPrim pq - 512 = 0 := by omega
    rw [hz]; omega
  · have hdiv := primCallWords_le_div hw64 bPrim pq
    have hser := sessDomSer_bits_32_le_pre (ℓ := ℓ) (Pt := Pt) (w := w) [] o ho x
    rw [hbits] at hser
    have hdes := sessCod_cap_16_le_ndesTD_2048 (ℓ := ℓ) (Pt := Pt) (w := w) codT hnt
      (spkOpCapTight ℓ o) hUnit
    have hq32 : 32 * ((BitCodec.encode pq).length / 32) ≤ (BitCodec.encode pq).length :=
      Nat.mul_div_le _ 32
    have hb64 : 64 * (bPrim pq / 64) ≤ bPrim pq := Nat.mul_div_le _ 64
    omega

/-- **All-tag `1024`-divisor bound on `primCallWords w bPrim (BR.toQ g x) - 512` against
`sessCoinBaseQueryCodeTight.XQ`** across all 32 `SessOp`s (including `.spqr .spqrChainAddEpoch`). -/
theorem mul_1024_primExtra_le_coinTight_XQ {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbPrim : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) :
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let J_rs := reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f
    let BR := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
    let qc := reSampQC f (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
    ∀ (g : J_rs.Tag) (x : (J_rs.dom g).denote),
      1024 * (primCallWords w bPrim (BR.toQ g x) - 512) ≤ qc.XQ g x := by
  intro f J_rs BR qc g x
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)
  · exact nomatch h
  · exact primExtra_1024_le_coin_ser_des hw64 .ptEnc rfl x ⟨.ptEnc, x⟩ (hbPrim _)
      (ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] x) PK trivial (fun h' => nomatch h')
  · exact primExtra_1024_le_coin_ser_des hw64 (.sym o) rfl x
      ⟨.sym o, symIn ℓ Pt o x⟩ (hbPrim _)
      (symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o x) _
      (adm_noTbl _ (symCod_adm o)) (fun h' => by cases o <;> cases h')
  · exact primExtra_1024_le_coin_ser_des hw64 (.grp o) rfl x
      ⟨.grp o, grpIn ℓ Pt o x⟩ (hbPrim _)
      (grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o x) _
      (adm_noTbl _ (grpCod_adm o)) (fun h' => by cases o <;> cases h')
  · exact primExtra_1024_le_coin_ser_des hw64 .ptDec rfl x ⟨.ptDec, x⟩ (hbPrim _)
      (ptDecDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] x) (.opt PtT) trivial
      (fun h' => nomatch h')
  · cases o with
    | decEncCheck =>
        exact primExtra_1024_le_coin_ser_des hw64 (.curve .decEncCheck) rfl x
          ⟨.curve .decEncCheck, x⟩ (hbPrim _)
          (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] .decEncCheck x) .bool trivial
          (fun h' => nomatch h')
    | checkRatchetKeyOnCurve =>
        exact primExtra_1024_le_coin_ser_des hw64 (.curve .checkRatchetKeyOnCurve) rfl x
          ⟨.curve .checkRatchetKeyOnCurve, x⟩ (hbPrim _)
          (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] .checkRatchetKeyOnCurve x) .bool
          trivial (fun h' => nomatch h')
  · by_cases ho : spqrOpFlat o = true
    · dsimp only [qc, reSampQC, sessCoinBaseQueryCodeTight]
      simp only [ho, ↓reduceDIte]
      exact primExtra_1024_le_coin_ser_des hw64 (.spqr o) ho x
        ⟨.spqr o, spqrIn ℓ Pt o x⟩ (hbPrim _)
        (spqrFlatOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o ho x) _
        (adm_noTbl _ (spqrCod_adm o)) (fun h' => by cases o <;> cases h')
    · have ho' : o = .spqrChainAddEpoch := by cases o <;> first | rfl | exact absurd rfl ho
      subst ho'
      have hf : spqrOpFlat .spqrChainAddEpoch = false := rfl
      let pq : (sessPrimSpec ℓ Pt).Domain :=
        ⟨.spqr .spqrChainAddEpoch, spqrIn ℓ Pt .spqrChainAddEpoch x⟩
      have hXEq : qc.XQ (.inl ⟨.inr .spqrChainAddEpoch, h⟩) x =
          2 * (5 + (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 []).time x + 5) +
            ((BitCodec.encode pq).length + spkOpCapTight ℓ (.spqr .spqrChainAddEpoch)) +
            4 + ndesTD (sLayPt ℓ Pt _ (adm_noTbl _ (spqrCod_adm .spqrChainAddEpoch))) w
              (spkOpCapTight ℓ (.spqr .spqrChainAddEpoch)) + 12 := by
        dsimp only [qc, reSampQC, sessCoinBaseQueryCodeTight, mkCapTagEntry]
        simp only [hf, Bool.false_eq_true, ↓reduceDIte]
        rfl
      rw [hXEq]
      have hBR : BR.toQ (.inl ⟨.inr .spqrChainAddEpoch, h⟩) x = pq := rfl
      rw [hBR]
      by_cases hle : primCallWords w bPrim pq ≤ 512
      · have hz : primCallWords w bPrim pq - 512 = 0 := by omega
        rw [hz]; omega
      · have hdiv := primCallWords_le_div hw64 bPrim pq
        have hser := spqrChainAddEpochDomSer_bits_32_le (ℓ := ℓ) (Pt := Pt) (w := w) regQ_ge13 [] x
        have hbits : (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 []).bits x =
            BitCodec.encode pq :=
          spqrChainAddEpochDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] x
        rw [hbits] at hser
        have hdes := sessCod_cap_16_le_ndesTD_2048 (ℓ := ℓ) (Pt := Pt) (w := w) _
          (adm_noTbl _ (spqrCod_adm .spqrChainAddEpoch))
          (spkOpCapTight ℓ (.spqr .spqrChainAddEpoch)) (fun h' => nomatch h')
        have hb : bPrim pq ≤ spkOpCapTight ℓ (.spqr .spqrChainAddEpoch) := hbPrim pq
        have hq32 : 32 * ((BitCodec.encode pq).length / 32) ≤ (BitCodec.encode pq).length :=
          Nat.mul_div_le _ 32
        have hb64 : 64 * (bPrim pq / 64) ≤ bPrim pq := Nat.mul_div_le _ 64
        omega
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · cases x
      exact primExtra_1024_le_coin_ser_des hw64 .samplePt rfl () ⟨.samplePt, ()⟩ (hbPrim _)
        (samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] ()) PtT trivial
        (fun h' => nomatch h')
  · exact nomatch g₀

private theorem wtStageExtra_1024_le_base_ser_des {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hw64 : 64 ≤ w) (o : SessOp) (ho : sessOpFlat o = true)
    (x : (sessDomTy ℓ Pt o).denote) (pq : (sessPrimSpec ℓ Pt).Domain)
    (hbPrim : bPrim pq ≤ spkOpCapTight ℓ o)
    (hbits : (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho).bits x =
      BitCodec.encode (.inl pq : (sessPrimSpec ℓ Pt + PtPrfG Pt).Domain))
    (codT : Ty (atomicSig ℓ Pt)) (hnt : codT.NoTbl)
    (hUnit : codT = .unit → spkOpCapTight ℓ o ≤ 2048) :
    1024 * wtStageExtra (G := PtPrfG Pt) w bPrim 512 (.inl pq) ≤
      2 * (5 + (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho).time x + 5) +
        ((BitCodec.encode (.inl pq : (sessPrimSpec ℓ Pt + PtPrfG Pt).Domain)).length +
          spkOpCapTight ℓ o) +
        4 + ndesTD (sLayPt ℓ Pt codT hnt) w (spkOpCapTight ℓ o) + 12 := by
  dsimp only [wtStageExtra]
  by_cases hle : primCallWords w bPrim pq ≤ 512
  · have hz : primCallWords w bPrim pq - 512 = 0 := by omega
    rw [hz]; omega
  · have hdiv := primCallWords_le_div hw64 bPrim pq
    have hser := sessDomSer_bits_32_le_pre (ℓ := ℓ) (Pt := Pt) (w := w) [false] o ho x
    rw [hbits] at hser
    have hlenInl : (BitCodec.encode (.inl pq : (sessPrimSpec ℓ Pt + PtPrfG Pt).Domain)).length =
        (BitCodec.encode pq).length + 1 := rfl
    have hdes := sessCod_cap_16_le_ndesTD_2048 (ℓ := ℓ) (Pt := Pt) (w := w) codT hnt
      (spkOpCapTight ℓ o) hUnit
    have hq32 : 32 * ((BitCodec.encode pq).length / 32) ≤ (BitCodec.encode pq).length :=
      Nat.mul_div_le _ 32
    have hb64 : 64 * (bPrim pq / 64) ≤ bPrim pq := Nat.mul_div_le _ 64
    omega

/-- **All-tag `1024`-divisor bound on `wtStageExtra` against `sessBasePtPrfQueryCodeTight.XQ`**
across all 32 `SessOp`s plus challenger `.inr (.inr ())`. -/
theorem mul_1024_wtStageExtra_le_baseTight_XQ {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbPrim : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) :
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let J_rs := reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)) f
    let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    let qc := reSampQC f (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
    ∀ (g : J_rs.Tag) (x : (J_rs.dom g).denote),
      1024 * wtStageExtra (G := PtPrfG Pt) w bPrim 512 (BR.toQ g x) ≤ qc.XQ g x := by
  intro f J_rs BR qc g x
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | ⟨⟩)
  · exact nomatch h
  · exact wtStageExtra_1024_le_base_ser_des hw64 .ptEnc rfl x ⟨.ptEnc, x⟩ (hbPrim _)
      (ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] x) PK trivial
      (fun h' => nomatch h')
  · exact wtStageExtra_1024_le_base_ser_des hw64 (.sym o) rfl x
      ⟨.sym o, symIn ℓ Pt o x⟩ (hbPrim _)
      (symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o x) _
      (adm_noTbl _ (symCod_adm o)) (fun h' => by cases o <;> cases h')
  · exact wtStageExtra_1024_le_base_ser_des hw64 (.grp o) rfl x
      ⟨.grp o, grpIn ℓ Pt o x⟩ (hbPrim _)
      (grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o x) _
      (adm_noTbl _ (grpCod_adm o)) (fun h' => by cases o <;> cases h')
  · exact wtStageExtra_1024_le_base_ser_des hw64 .ptDec rfl x ⟨.ptDec, x⟩ (hbPrim _)
      (ptDecDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] x) (.opt PtT) trivial
      (fun h' => nomatch h')
  · cases o with
    | decEncCheck =>
        exact wtStageExtra_1024_le_base_ser_des hw64 (.curve .decEncCheck) rfl x
          ⟨.curve .decEncCheck, x⟩ (hbPrim _)
          (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck x) .bool trivial
          (fun h' => nomatch h')
    | checkRatchetKeyOnCurve =>
        exact wtStageExtra_1024_le_base_ser_des hw64 (.curve .checkRatchetKeyOnCurve) rfl x
          ⟨.curve .checkRatchetKeyOnCurve, x⟩ (hbPrim _)
          (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve x)
          .bool trivial (fun h' => nomatch h')
  · by_cases ho : spqrOpFlat o = true
    · dsimp only [qc, reSampQC, sessBasePtPrfQueryCodeTight]
      simp only [ho, ↓reduceDIte]
      exact wtStageExtra_1024_le_base_ser_des hw64 (.spqr o) ho x
        ⟨.spqr o, spqrIn ℓ Pt o x⟩ (hbPrim _)
        (spqrFlatOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho x) _
        (adm_noTbl _ (spqrCod_adm o)) (fun h' => by cases o <;> cases h')
    · have ho' : o = .spqrChainAddEpoch := by cases o <;> first | rfl | exact absurd rfl ho
      subst ho'
      have hf : spqrOpFlat .spqrChainAddEpoch = false := rfl
      let pq : (sessPrimSpec ℓ Pt).Domain :=
        ⟨.spqr .spqrChainAddEpoch, spqrIn ℓ Pt .spqrChainAddEpoch x⟩
      have hXEq : qc.XQ (.inl ⟨.inr .spqrChainAddEpoch, h⟩) x =
          2 * (5 + (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]).time x + 5) +
            ((BitCodec.encode (.inl pq : (sessPrimSpec ℓ Pt + PtPrfG Pt).Domain)).length +
              spkOpCapTight ℓ (.spqr .spqrChainAddEpoch)) +
            4 + ndesTD (sLayPt ℓ Pt _ (adm_noTbl _ (spqrCod_adm .spqrChainAddEpoch))) w
              (spkOpCapTight ℓ (.spqr .spqrChainAddEpoch)) + 12 := by
        dsimp only [qc, reSampQC, sessBasePtPrfQueryCodeTight, mkCapTagEntry]
        simp only [hf, Bool.false_eq_true, ↓reduceDIte]
        rfl
      rw [hXEq]
      have hBR : BR.toQ (.inl ⟨.inr .spqrChainAddEpoch, h⟩) x = .inl pq := rfl
      rw [hBR]
      dsimp only [wtStageExtra]
      by_cases hle : primCallWords w bPrim pq ≤ 512
      · have hz : primCallWords w bPrim pq - 512 = 0 := by omega
        rw [hz]; omega
      · have hdiv := primCallWords_le_div hw64 bPrim pq
        have hser := spqrChainAddEpochDomSer_bits_32_le (ℓ := ℓ) (Pt := Pt) (w := w)
          regQ_ge13 [false] x
        have hbits : (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]).bits x =
            BitCodec.encode (.inl pq : (sessPrimSpec ℓ Pt + PtPrfG Pt).Domain) :=
          spqrChainAddEpochDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] x
        rw [hbits] at hser
        have hlenInl : (BitCodec.encode (.inl pq : (sessPrimSpec ℓ Pt + PtPrfG Pt).Domain)).length =
            (BitCodec.encode pq).length + 1 := rfl
        have hdes := sessCod_cap_16_le_ndesTD_2048 (ℓ := ℓ) (Pt := Pt) (w := w) _
          (adm_noTbl _ (spqrCod_adm .spqrChainAddEpoch))
          (spkOpCapTight ℓ (.spqr .spqrChainAddEpoch)) (fun h' => nomatch h')
        have hb : bPrim pq ≤ spkOpCapTight ℓ (.spqr .spqrChainAddEpoch) := hbPrim pq
        have hq32 : 32 * ((BitCodec.encode pq).length / 32) ≤ (BitCodec.encode pq).length :=
          Nat.mul_div_le _ 32
        have hb64 : 64 * (bPrim pq / 64) ≤ bPrim pq := Nat.mul_div_le _ 64
        omega
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · cases x
      exact wtStageExtra_1024_le_base_ser_des hw64 .samplePt rfl () ⟨.samplePt, ()⟩ (hbPrim _)
        (samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] ()) PtT trivial
        (fun h' => nomatch h')
  · dsimp only [BR, sessBaseReSampWireBij, sessBaseWireBij, wtStageExtra]
    exact Nat.zero_le _

end DivWCost

/-! ## §3. Unconditional `#25` (`epoch0Red`) & `#26` (`uniformStartRed`) Extra-Word Dischargers -/

/-- `1024`-divided `spkSessX*` sum inequality for outer-coin reductions (`#25` `epoch0Red` and
`#26` `uniformStartRed`):
`spkSessXI ℓ q n_red / 1024 + q * (spkSessXS ℓ q n_red / 1024) + spkSessXF ℓ q n_red / 1024 ≤
64 * ratchetCostBudgetN q (qep + 1) + 4 * (q + 1) * (n_red + 1)` across `ℓ < 10 ^ 6`. -/
theorem spkSess_wPrimExtra_sum_le_ratchet {ℓ n_red qep q : ℕ} (hℓ : ℓ < 10 ^ 6) :
    spkSessXI ℓ q n_red / 1024 + q * (spkSessXS ℓ q n_red / 1024) + spkSessXF ℓ q n_red / 1024 ≤
      64 * ratchetCostBudgetN q (qep + 1) + 4 * (q + 1) * (n_red + 1) := by
  have hℓ' : ℓ ≤ 1000000 := by norm_num at hℓ; omega
  have hJumps : maxForwardJumps = 25000 := rfl
  have hRatch : 102400000 * (q + 1) ^ 2 ≤ ratchetCostBudgetN q (qep + 1) := by
    unfold ratchetCostBudgetN
    rw [hJumps]
    norm_num
    nlinarith [Nat.zero_le (Nat.log 2 (qep + 1))]
  have hXI : spkSessXI ℓ q n_red / 1024 ≤ n_red + 128000000 + 268435456 * (q + 1) := by
    unfold spkSessXI; norm_num; omega
  have hXS : spkSessXS ℓ q n_red / 1024 ≤ n_red + 128000000 + 536870912 * (q + 1) := by
    unfold spkSessXS; norm_num; omega
  have hXF : spkSessXF ℓ q n_red / 1024 ≤ n_red + 128000000 + 4194304 * (q + 1) := by
    unfold spkSessXF; norm_num; omega
  have hqXS : q * (spkSessXS ℓ q n_red / 1024) ≤
      q * (n_red + 128000000 + 536870912 * (q + 1)) :=
    Nat.mul_le_mul_left q hXS
  nlinarith

/-- Generic `WCost` extra-word closer for any `SessG ℓ` coin reduction with
`SessCoinTightRuntimeBounds`. -/
theorem sessCoinTight_extraWords_of_runtime {ℓ w n_red qep q : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hRun : SessCoinTightRuntimeBounds n_red q hLaw hWin R)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbPrimHi : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let BR := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
    let A := sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam
    let R_rs := reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)
    ∃ wExI wExS wExF : ℕ,
      wExI + q * wExS + wExF ≤ 64 * ratchetCostBudgetN q (qep + 1) + 4 * (q + 1) * (n_red + 1) ∧
      (∀ x, WCost (fun q' y => A q'.1 q'.2 y)
        (fun q' => primCallWords w bPrim (BR.toQ q'.1 q'.2) - 512)
        (wireEval R_rs.init (.cons x .nil)) wExI) ∧
      (∀ x k gq s, k < q → (BitCodec.encode gq).length ≤ n_red → hRun.Reach x (k + 1) s →
        WCost (fun q' y => A q'.1 q'.2 y)
          (fun q' => primCallWords w bPrim (BR.toQ q'.1 q'.2) - 512)
          (wireEval R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))) wExS) ∧
      (∀ x k s b, k ≤ q → hRun.Reach x k s →
        WCost (fun q' y => A q'.1 q'.2 y)
          (fun q' => primCallWords w bPrim (BR.toQ q'.1 q'.2) - 512)
          (wireEval R_rs.finish (.cons s (.cons b .nil))) wExF) := by
  intro hw0 f BR A R_rs
  let K_dyn := sessCoinBaseTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1
  have hXQ := mul_1024_primExtra_le_coinTight_XQ (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hWin.1 hw0 hbPrimHi
  have hEC := reSampEC_sessCoinBase_eq (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    w hw0 (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
  have hQX : ∀ g z,
      (reSampEC f (asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (preReSampAtomicSampCode rfl w hw0)
        (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
        concreteCompMapCfmCode)).queryX g z =
      (reSampQC f (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)).XQ g z + 6 := by
    intro g z; rw [hEC]; rfl
  have hXQ' : ∀ g (_ : True) z,
      1024 * (primCallWords w bPrim (BR.toQ g z) - 512) ≤
        (reSampEC f (asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (preReSampAtomicSampCode rfl w hw0)
          (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
          concreteCompMapCfmCode)).queryX g z :=
    fun g _ z => (hXQ g z).trans ((Nat.le_add_right _ 6).trans_eq (hQX g z).symm)
  obtain ⟨XI, hXI, hbI⟩ := K_dyn.xVD R_rs.init
  obtain ⟨XS, hXS, hbS⟩ := K_dyn.xVD R_rs.handle
  obtain ⟨XF, hXF, hbF⟩ := K_dyn.xVD R_rs.finish
  let wt := fun q' : (wireSpec (reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f)).Domain =>
    primCallWords w bPrim (BR.toQ q'.1 q'.2) - 512
  refine ⟨spkSessXI ℓ q n_red / 1024, spkSessXS ℓ q n_red / 1024, spkSessXF ℓ q n_red / 1024,
    spkSess_wPrimExtra_sum_le_ratchet hℓ, ?_, ?_, ?_⟩
  · intro x
    have hle : XI (.cons x .nil) ≤ spkSessXI ℓ q n_red :=
      (hbI _ (hRun.hio x).sitesInit).trans (hRun.hio x).dynInit
    exact wCost_mono_rem
      (wCost_of_compXB_div (Uq := fun _ => True) (wt := wt) (by decide : 0 < 1024)
        hXQ' hXI (queriesIn_true_s1 R_rs.init) (.cons x .nil))
      (Nat.div_le_div_right hle)
  · intro x k gq s hk hgq hR
    have hle : XS (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil)) ≤ spkSessXS ℓ q n_red :=
      (hbS _ ((hRun.hio x).sitesStep k gq s hk hgq hR)).trans
        ((hRun.hio x).dynStep k gq s hk hgq hR)
    exact wCost_mono_rem
      (wCost_of_compXB_div (Uq := fun _ => True) (wt := wt) (by decide : 0 < 1024)
        hXQ' hXS (queriesIn_true_s1 R_rs.handle)
        (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil)))
      (Nat.div_le_div_right hle)
  · intro x k s b hk hR
    have hle : XF (.cons s (.cons b .nil)) ≤ spkSessXF ℓ q n_red :=
      (hbF _ ((hRun.hio x).sitesFin k s b hk hR)).trans ((hRun.hio x).dynFin k s b hk hR)
    exact wCost_mono_rem
      (wCost_of_compXB_div (Uq := fun _ => True) (wt := wt) (by decide : 0 < 1024)
        hXQ' hXF (queriesIn_true_s1 R_rs.finish) (.cons s (.cons b .nil)))
      (Nat.div_le_div_right hle)

/-- **Unconditional `#25` (`epoch0Red`) extra-word bound** (`SessionS1ExtraWordBounds.epoch0Red`)
for any `bPrim ≤ spkOpCapTight`. -/
theorem dynEpoch0Red_s1ExtraWords {ℓ w n_red qep q : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1)
    (hbPrimHi : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let BR := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
    let A := sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam
    let R := Computational.Proofs.WordRAM.Session.DynIdsCompile.dynEpoch0Red (Pt := Pt)
      ℓ C K Dh encPt encT decT lam qep q
    let R_rs := reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)
    let hRun := dynEpoch0Red_tightRuntime hWin hLaw hPtFixed C K Dh encPt encT decT lam qep q
      hℓ hq32 hWRAM
    ∃ wExI wExS wExF : ℕ,
      wExI + q * wExS + wExF ≤ 64 * ratchetCostBudgetN q (qep + 1) + 4 * (q + 1) * (n_red + 1) ∧
      (∀ x, WCost (fun q' y => A q'.1 q'.2 y)
        (fun q' => primCallWords w bPrim (BR.toQ q'.1 q'.2) - 512)
        (wireEval R_rs.init (.cons x .nil)) wExI) ∧
      (∀ x k gq s, k < q → (BitCodec.encode gq).length ≤ n_red → hRun.Reach x (k + 1) s →
        WCost (fun q' y => A q'.1 q'.2 y)
          (fun q' => primCallWords w bPrim (BR.toQ q'.1 q'.2) - 512)
          (wireEval R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))) wExS) ∧
      (∀ x k s b, k ≤ q → hRun.Reach x k s →
        WCost (fun q' y => A q'.1 q'.2 y)
          (fun q' => primCallWords w bPrim (BR.toQ q'.1 q'.2) - 512)
          (wireEval R_rs.finish (.cons s (.cons b .nil))) wExF) :=
  sessCoinTight_extraWords_of_runtime hLaw hWin hℓ _
    (dynEpoch0Red_tightRuntime hWin hLaw hPtFixed C K Dh encPt encT decT lam qep q hℓ hq32 hWRAM)
    bPrim hbPrimHi

/-- **Unconditional `#26` (`uniformStartRed`) extra-word bound**
(`SessionS1ExtraWordBounds.uniformStartRed`) for any `bPrim ≤ spkOpCapTight`. -/
theorem dynUniformStartRed_s1ExtraWords {ℓ w n_red qep q : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1)
    (hbPrimHi : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let BR := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
    let A := sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam
    let R := Computational.Proofs.WordRAM.Session.DynIdsCompile.dynUniformStartRed (Pt := Pt)
      ℓ C K Dh encPt encT decT lam qep q
    let R_rs := reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)
    let hRun := dynUniformStartRed_tightRuntime hWin hLaw hPtFixed C K Dh encPt encT decT lam qep q
      hℓ hq32 hWRAM
    ∃ wExI wExS wExF : ℕ,
      wExI + q * wExS + wExF ≤ 64 * ratchetCostBudgetN q (qep + 1) + 4 * (q + 1) * (n_red + 1) ∧
      (∀ x, WCost (fun q' y => A q'.1 q'.2 y)
        (fun q' => primCallWords w bPrim (BR.toQ q'.1 q'.2) - 512)
        (wireEval R_rs.init (.cons x .nil)) wExI) ∧
      (∀ x k gq s, k < q → (BitCodec.encode gq).length ≤ n_red → hRun.Reach x (k + 1) s →
        WCost (fun q' y => A q'.1 q'.2 y)
          (fun q' => primCallWords w bPrim (BR.toQ q'.1 q'.2) - 512)
          (wireEval R_rs.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))) wExS) ∧
      (∀ x k s b, k ≤ q → hRun.Reach x k s →
        WCost (fun q' y => A q'.1 q'.2 y)
          (fun q' => primCallWords w bPrim (BR.toQ q'.1 q'.2) - 512)
          (wireEval R_rs.finish (.cons s (.cons b .nil))) wExF) :=
  sessCoinTight_extraWords_of_runtime hLaw hWin hℓ _
    (dynUniformStartRed_tightRuntime hWin hLaw hPtFixed C K Dh encPt encT decT lam qep q hℓ hq32
      hWRAM)
    bPrim hbPrimHi


end Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1Closed
