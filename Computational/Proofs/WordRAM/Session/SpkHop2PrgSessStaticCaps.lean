/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SpkHop2PrfDynInst  -- proof-setup: allow-public-import dynHop2PrgRedKTier1 and spkSwapHybridCount appear in exported size theorems
public import Computational.Proofs.WordRAM.Session.SessSpqrSplitExtCapsK  -- proof-setup: allow-public-import sessSpqrOpWK appears in exported ExtWOp theorems
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step
import Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
import Computational.Proofs.WordRAM.Compile.InlineTblBnd
import Computational.Proofs.WordRAM.Compile.LoopBaseW
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps
import Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
import Computational.Proofs.WordRAM.Form1.BlobLenLe

/-!
# Static code caps for the Hop-2 PRG coin reduction (`Session/SpkHop2PrgSessStaticCaps`)

**Not trusted.** Building blocks for `SessStaticOK` of
`compileSessCoinBase w (mkHop2CoinParamsTight … (dynHop2PrgRedKTier1 … j))` (`#22`):

* `hop2ExtCode_extWOp_K`: cost-light (`sessSpqrOpWK`, `6922 + 2·cost`) `ExtWOp` for `hop2ExtCode`;
* `compLitW_unqueryPtEqC_eq`: `unqueryPtEqC` preserves `compLitW`;
* `dynHop2PrgRedKTier1_size_le_tight`: `size ≤ 7758016` (tighter than the `2 ^ 25` of
  `SpkHop2PrfDynInst.dynHop2PrgRedKTier1_size_and_costs`, as the `2 ^ 55` bits cap requires).
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes spkSwapHybridCount)
open CryptoVerification.E2E.RAM (sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open OracleComp OracleSpec
open ReductionDsl (bits Comp Expr Iface Ty atomicPureOps atomicSessionOps atomicSig)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg (hop2GameTrackRed
  size_hop2StepTrackC spkHop2PrgProgHaltedReal spkHop2PrgProgHaltedTier1)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step (hop2InitBodyTrackC
  hop2StepTrackC hstBase size_hop2InitBodyTrackC_le)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (auxBad prgCoinMode stAux)
open Computational.Proofs.SessionCostedHalt (qepClamp)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW exprLitW)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExtWOp)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (genW_blobEq)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey pureOpLiftSession)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynHop2PrgRedKTier1)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessSpqrExtCode)
open Computational.Proofs.WordRAM.Session.SessSpqrSplitExtCapsK (sessSpqrOpWK sessSpqrSplit_extWOp_K)
open Computational.Proofs.WordRAM.Session.SpkHop2PrfDynInst (dynPatchInitOnlyRed_size_le)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (PtEqTagWit hop2ExtCode mkPtEqRet
  unqueryPtEqC)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (bits_mono)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps (session_q_and_bits_bounds)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (isPtEqOp)

namespace Computational.Proofs.WordRAM.Session.SpkHop2PrgSessStaticCaps

/-! ## §1. Cost-light `ExtWOp` for `hop2ExtCode` -/

/-- `hop2ExtCode` at the cost-light `.op` charge `sessSpqrOpWK` (`0` on `.ptEq`). -/
theorem hop2ExtCode_extWOp_K {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw64 : 64 ≤ w) (hwN : w ≤ N)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ExtWOp N (sessSpqrOpWK ℓ Pt)
      (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) := by
  have hN15 : 15 ≤ N := by omega
  have h0 : ExtWOp N (sessSpqrOpWK ℓ Pt)
      (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)) :=
    sessSpqrSplit_extWOp_K C K Dh encPt encT decT lam hw64 hN15 hwN
  refine
    { findB := h0.findB
      anyB := h0.anyB
      mapB := h0.mapB
      foldrB := h0.foldrB
      op := fun o ga la ra La hA => ?_ }
  dsimp only [hop2ExtCode]
  by_cases hpt : isPtEqOp o = true
  · simp only [hpt, ↓reduceIte]
    have hW0 : sessSpqrOpWK ℓ Pt o = 0 := by
      rcases o with ((((p | _) | o') | _) | _)
      · exact Bool.noConfusion hpt
      · exact Bool.noConfusion hpt
      · rfl
      · exact Bool.noConfusion hpt
      · exact Bool.noConfusion hpt
    rw [hW0, Nat.zero_add]
    exact genW_blobEq hN15 hwN ga la ra La hA
  · simp only [hpt, Bool.false_eq_true, ↓reduceIte]
    exact h0.op o ga la ra La hA

/-! ## §2. `unqueryPtEqC` preserves literal width -/

theorem compLitW_mkPtEqRet {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {td tc : Ty (atomicSig ℓ Pt)}
    (hp : PtEqTagWit td tc)
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ td) :
    compLitW (mkPtEqRet (J := J) hp e) = exprLitW e := by
  rcases hp with ⟨rfl, rfl⟩
  rfl

theorem compLitW_unqueryPtEqC_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t) :
    compLitW (unqueryPtEqC ptEqTag? cm) = compLitW cm := by
  induction cm with
  | ret _ | sample _ _ => rfl
  | query g e =>
    dsimp only [unqueryPtEqC]
    cases ptEqTag? g with
    | none => rfl
    | some hp => exact compLitW_mkPtEqRet hp e
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    dsimp only [unqueryPtEqC, compLitW]
    rw [ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    dsimp only [unqueryPtEqC, compLitW]
    rw [ih]

/-! ## §3. Tight static size of `dynHop2PrgRedKTier1` -/

/-- `size ≤ 7758016 = 7650000 + 18·6000 + 16` (in-range hybrid index, `ℓ < 10 ^ 6`). -/
theorem dynHop2PrgRedKTier1_size_le_tight {ℓ w n qep q : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {k : ℕ} (hk : k < spkSwapHybridCount) :
    (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q k).size ≤ 7758016 := by
  have hk16 : k < 16 := by unfold spkSwapHybridCount at hk; omega
  have hbk : bits k ≤ 4 := (bits_mono (by omega : k ≤ 15)).trans (by decide : bits 15 ≤ 4)
  obtain ⟨_, hbq, hbq1, hbc, hbc1⟩ := session_q_and_bits_bounds hWin hW
  let R₀ := spkHop2PrgProgHaltedTier1 (Pt := Pt) C K Dh encPt encT decT defaultIdKey defaultIdKey
    lam ℓ q (qepClamp qep q) k
  have hEqT : R₀ = spkHop2PrgProgHaltedReal (Pt := Pt) C K Dh encPt encT decT defaultIdKey
      defaultIdKey lam ℓ q (qepClamp qep q) k := by
    dsimp only [R₀]; unfold spkHop2PrgProgHaltedTier1; simp only [hℓ, hk16, and_self, ↓reduceIte]
  obtain ⟨hSz, -, -⟩ := dynPatchInitOnlyRed_size_le
    (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀
  have hInitSz : R₀.init.size ≤ 6000 := by
    rw [hEqT]
    exact size_hop2InitBodyTrackC_le C K Dh encPt encT decT defaultIdKey defaultIdKey lam k
  have hR₀_sz : R₀.size ≤ 7650000 := by
    rw [hEqT]
    dsimp only [spkHop2PrgProgHaltedReal, hop2GameTrackRed]
    have hinit_sz : (prgCoinMode.embedCoin
        (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT
          defaultIdKey defaultIdKey lam k)).size ≤ 6000 :=
      size_hop2InitBodyTrackC_le (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT
        defaultIdKey defaultIdKey lam k
    have hstep_sz := size_hop2StepTrackC (ℓ := ℓ) (Pt := Pt)
      C K Dh encPt encT decT lam prgCoinMode q (qepClamp qep q) k
    dsimp only [ReductionDsl.CostedReduction.size, auxBad, stAux, hstBase, Comp.size, Expr.size,
      Expr.v0]
    generalize (prgCoinMode.embedCoin (hop2InitBodyTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT
      decT defaultIdKey defaultIdKey lam k)).size = si at hinit_sz ⊢
    generalize (hop2StepTrackC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam prgCoinMode
      q (qepClamp qep q) k).size = sh at hstep_sz ⊢
    omega
  dsimp only [R₀] at hSz hInitSz hR₀_sz
  dsimp only [dynHop2PrgRedKTier1]
  omega

end Computational.Proofs.WordRAM.Session.SpkHop2PrgSessStaticCaps
