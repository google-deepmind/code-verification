/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf  -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHRefine
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles

/-!
# Polymorphic Per-Arm `KernelSim{1,2Q}` → Advantage-Equality Lemmas for Audit-M5 (`AuthM5WBase`)

Untrusted, proofs only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Provides the 5 polymorphic per-arm advantage-link theorems covering all 8 Audit-M5-modified arms
(`gdhSend`, `gdhRecv`, `ckSend`, `ckRecv`, `mkSend`, `mkRecv`, `cpa`, `int`), reusing
`KernelSimCompile` and `CanonAuFuelsT` with zero duplication across Shards 1, 2, and 3:
1. `authM5_gdh_adv_eq` (for `a1g2SendKindProg` and `a1g2RecvKindProg`);
2. `authM5_ck_adv_eq` (for `prfCkSend1KeyKindProg` and `prfCkRecv1KeyKindProg`);
3. `authM5_mk_adv_eq` (for `prfMkSend1KeyKindProg` and `prfMkRecv1KeyKindProg`);
4. `authM5_cpa_adv_eq` (for `aeadCpaM5_1KeyKindProg`);
5. `authM5_int_adv_eq` (for `prfHmacM5_1KeyKindProg`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WBase

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec OracleRAMTransducer RAMMacros RAMWordWindow
  TwoStageRAMTransducer capQ capQ₀)
open _root_.ReductionDsl (CostedReduction Mid PB TwoStageCostedReduction Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AeadIndCpa AuthAdversary BoundedAdv Bytes CryptoWellFormedPrimitivesδ
  GapDhWithSign MessageKeys PrfChainKey PrfHmac PrfMsgKeys PrimBaseSpec Primitives QueryBudget
  Setup authMaxAdLen authMaxMsgLen authMaxWireLen authSpec gdhPrimQueryBudget isDdhChalQuery
  isPrimQuery isPrimQuery₀ isSigChalQuery prfHmacSpec prfMsgKeysSpec primBaseImpl primQueryBudget
  sigAndDdhSpec)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface pqAuthSigAndDdhIface pqPrfHmacIface
  pqPrfMkIface)
open _root_.SignalPqxdh.Security (authGdhQueryBudget authPrimIfacePrimQueryWeight
  samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.RAM (authGame ckAdvOf ckWire cpaAdvOf cpaWire gdhAdvOf gdhWire
  intAdvOf intWire mkAdvOf mkWire)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHRefine
  (AuthCoinDropRel isQueryBoundP_of_authCoinDropRel)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim
  (absorb_primBaseImpl_liftTarget_add primElim0 primElimL)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElimQueryBound
  (isQueryBoundP_simulateQ_primElimL)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR2)
open Computational.Proofs.WordRAM.Compile.ReSampDist (liftImpl)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (ImplClass RunEqD RunEqD2
  aeadIndCpa_eq_of_runEqD2 cpaSplit gapDhWithSign_eq_of_runEqD_base gdhReal intReal mkReal
  prfChainKey_eq_of_runEqD prfHmac_eq_of_runEqD prfMsgKeys_eq_of_runEqD)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort aeadEnc_length_le authChalBg
  authSigDdhBg capDefault intCacheShort_nil mkCacheShort_nil)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (auDeclGood_capChalS_gdhReal
  canonAuTruncR runEqD_wire_trunc1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange AuthSigDdhTagInRange
  PrfHmacTagInRange PrfMkTagInRange canonAuthPrimR canonAuthPrimR2 canonAuthPrimR2_totalQueries
  canonPrfHmacR canonPrfMkR pqAuthPrimW_bridgeCompat pqAuthPrimWireSecW pqAuthSigDdhW_bridgeCompat
  pqAuthSigDdhWireSecW pqPrfHmacW_bridgeCompat pqPrfHmacWireSecW pqPrfMkW_bridgeCompat
  pqPrfMkWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (reSampR2_canonAuthPrimR2_runEqD2
  reSampR_canonAuthPrimR_eval reSampR_canonPrfHmacR_eval reSampR_canonPrfMkR_eval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthHmDomShort AuthMkDomShort
  AuthSigDdhDomShort CanonDom1 KernelSim2Q absorb_liftImpl_gdhReal' absorb_liftImpl_primBaseImpl'
  auBg1 authAns_gdhReal authAns_intReal authAns_mkReal authAns_primDef authAns_primImp
  authPrim_capChalS_of gdhCap_coin_false' gdhCap_split' implS_prim_liftImpl_gdhReal'
  prim0Cap_coin_false' prfCap_coin_false' prfCap_split' runEqD2_wire_of_kernelSim2Q
  runEqD_wire_canon1 simulateQ_query_eq')
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 capQ₀_eq_capQ coinUnif_gdhReal
  coinUnif_intReal coinUnif_mkReal coinUnif_primBaseImpl pqBaseSampFn pqBaseSampFn_deq
  primBaseImpl_inl reSampR2_authPrim_primBounded runEqD_of_authCoinDropRel_primElimL
  runEqD_of_primElim0 runEqD_of_primElimL)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedBounded_ck
  clampFixedBounded_gdh clampIn1 clampIn1_eval redQueriesIn_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (auBg1_le_auPTagCapG authAnsCap
  spqrOutBounded2_2pow17_of_linear)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auAuthSigDdhCapG
  auPrfHmacCapG auPrfMkCapG nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (CkInHonest GdhInHonest
  SpqrOutBoundedLinear authNIO)
open Computational.Proofs.WordRAM.Form1.QueryCapTransferPrimS (coinUnif_capChalS_prim0
  coinUnif_capChalS_primL cpaSplit_cpaAdvOf_choose implS_prim_liftTarget_add runEqD2_reSampR2
  runEqD_capQ_primElim)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge pqAuthSigDdhAnsBridge
  pqPrfHmacAnsBridge pqPrfMkAnsBridge)

/-! ## §1. Standard `authAnsCap = 2 ^ 23` Native Answer-Bound Bridges -/

theorem authM5_primAns_ok :
    ∀ g x y,
      (@BitCodec.encode _ ((pqAuthPrimIface.cod g).wordCodec 1) y).length ≤ auBg1 authAnsCap g →
      nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap) g x y :=
  fun g _ y hy => le_trans
    (pqAuthPrimAnsBridge.layEnc_length_le_of_wordCodec_le Nat.one_pos g y hy)
    (auBg1_le_auPTagCapG authAnsCap g)

theorem authM5_sigDdhAns_ok :
    ∀ g x y,
      (@BitCodec.encode _ ((pqAuthSigAndDdhIface.cod g).wordCodec 1) y).length ≤
        (match g with | .inl t => auBg1 authAnsCap t | .inr c => authSigDdhBg 1 (2 ^ 17) (.inr c)) →
      nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap) g x y :=
  fun g _ y hy => le_trans
    (pqAuthSigDdhAnsBridge.layEnc_length_le_of_wordCodec_le Nat.one_pos g y hy)
    (by rcases g with t | (_ | ⟨⟩)
        · exact auBg1_le_auPTagCapG authAnsCap t
        · exact le_rfl
        · dsimp only [auAuthSigDdhCapG, authSigDdhBg]; decide)

theorem authM5_mkAns_ok :
    ∀ g x y,
      (@BitCodec.encode _ ((pqPrfMkIface.cod g).wordCodec 1) y).length ≤
        (match g with | .inl t => auBg1 authAnsCap t | .inr s => authChalBg 1 (2 ^ 17) (.inr s)) →
      nativeAnsAG pqPrfMkAnsBridge (auPrfMkCapG authAnsCap) g x y :=
  fun g _ y hy => le_trans
    (pqPrfMkAnsBridge.layEnc_length_le_of_wordCodec_le Nat.one_pos g y hy)
    (by rcases g with t | _
        · exact auBg1_le_auPTagCapG authAnsCap t
        · exact le_rfl)

theorem authM5_hmAns_ok :
    ∀ g x y,
      (@BitCodec.encode _ ((pqPrfHmacIface.cod g).wordCodec 1) y).length ≤
        (match g with | .inl t => auBg1 authAnsCap t | .inr m => authChalBg 1 (2 ^ 17) (.inr m)) →
      nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap) g x y :=
  fun g _ y hy => le_trans
    (pqPrfHmacAnsBridge.layEnc_length_le_of_wordCodec_le Nat.one_pos g y hy)
    (by rcases g with t | _
        · exact auBg1_le_auPTagCapG authAnsCap t
        · exact le_rfl)

/-! ## §2. Polymorphic Per-Arm Advantage-Equality Theorems (All 8 Modified Audit-M5 Arms) -/

/-- **Polymorphic `Auth.gdh{Send,Recv}` advantage equality** (`canonAuTruncR` + `clampIn1` +
`AuthCoinDropRel`). -/
theorem authM5_gdh_adv_eq {S : Setup} {b : QueryBudget} {w : ℕ} (hW : RAMWordWindow w)
    (P0 PH : CostedReduction pqAtomicOps pqAuthSigAndDdhIface (authSpec S) (authCodec S)
      (.prod (PB 32) (PB 32)) .unit .bool (PB 32))
    (hInR : RedQueriesIn (AuthSigDdhTagInRange tightWidths) PH)
    {Rgdh : OracleRAMTransducer} {A : BoundedAdv (AuthAdversary S) b}
    {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBoundedLinear P)
    (hK : ∀ U V : Bytes, GdhInHonest (U, V) →
      KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w (by have := hW.1; omega))
        (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
        (canonAuTruncR tightWidths (clampIn1 PH))
        (gdhWire (authGame S)) Rgdh w b.q_total A.1.run (U, V))
    (hD : ∀ U V : Bytes, GdhInHonest (U, V) →
      CanonDom1 (pqBaseSampFn w (by have := hW.1; omega))
        (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
        (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
        (canonAuTruncR tightWidths (clampIn1 PH)) A.1.run (U, V))
    (hElim : ∀ U V : Bytes, (∃ u, U = P.x25519Base u) ∧ (∃ v, V = P.x25519Base v) →
      AuthCoinDropRel
        (simulateQ (primElimL sigAndDdhSpec P) (PH.eval (fun _ => A.1.run) (U, V)))
        (simulateQ (primElimL sigAndDdhSpec P) (P0.eval (fun _ => A.1.run) (U, V))))
    (hPrimCap : ∀ U V : Bytes,
      IsQueryBoundP (PH.eval (fun _ => A.1.run) (U, V))
        (fun q => isPrimQuery q = true) (gdhPrimQueryBudget S b))
    (hDdhCap : ∀ U V : Bytes,
      @IsQueryBoundP ((ℕ ⊕ _root_.SignalPqxdh.PrimQuery) ⊕
          (_root_.SignalPqxdh.SigQuery ⊕ _root_.SignalPqxdh.DdhQuery))
        (PrimBaseSpec + sigAndDdhSpec) Bytes
        (P0.eval (fun _ => A.1.run) (U, V))
        (fun q => isDdhChalQuery q = true) (fun _ => inferInstance) (authGdhQueryBudget S b))
    (hSigCap : ∀ U V : Bytes,
      @IsQueryBoundP ((ℕ ⊕ _root_.SignalPqxdh.PrimQuery) ⊕
          (_root_.SignalPqxdh.SigQuery ⊕ _root_.SignalPqxdh.DdhQuery))
        (PrimBaseSpec + sigAndDdhSpec) Bytes
        (P0.eval (fun _ => A.1.run) (U, V))
        (fun q => isSigChalQuery q = true) (fun _ => inferInstance) (2 * min S.N_spk_tot S.N_recv)) :
    GapDhWithSign P P.isValidDhTriple P.pow8
        (gdhAdvOf w Rgdh (authGame S) A.1.run b.q_total
          (authGdhQueryBudget S b) (2 * min S.N_spk_tot S.N_recv) (gdhPrimQueryBudget S b)) =
      GapDhWithSign P P.isValidDhTriple P.pow8
        { run := fun U V => P0.eval (fun _ => A.1.run) (U, V)
          q_ddh := authGdhQueryBudget S b
          q_sig := 2 * min S.N_spk_tot S.N_recv
          q_prim := gdhPrimQueryBudget S b } := by
  have hw0 : 0 < w := by have := hW.1; omega
  let Gg : ImplClass (PrimBaseSpec + sigAndDdhSpec) := fun σ impl s =>
    ∃ sc, HEq σ Unit ∧ HEq impl (liftImpl (gdhReal P P.isValidDhTriple sc)) ∧ HEq s ()
  refine gapDhWithSign_eq_of_runEqD_base (Good := Gg) P _ _ _ _ (fun U V hUV => ?_)
    (fun u => ⟨u, .rfl, .rfl, .rfl⟩)
  have hUVLen : U.length ≤ 32 ∧ V.length ≤ 32 := by
    obtain ⟨⟨u0, hu0⟩, ⟨v0, hv0⟩⟩ := hUV
    exact ⟨hu0 ▸ (hP.x25519Base_len u0).le, hv0 ▸ (hP.x25519Base_len v0).le⟩
  have hGdhWG := clampIn1_eval _ _ (clampFixedBounded_gdh (uv := (U, V)) hUVLen) ▸
    runEqD_wire_trunc1 (pqAuthSigDdhWireSecW tightWidths)
      (pqAuthSigDdhW_bridgeCompat tightWidths) (pqBaseSampFn w hw0) (pqBaseSampFn_deq w hw0)
      (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
      (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
      (clampIn1 PH) (redQueriesIn_clampIn1 _ _ hInR)
      (gdhWire (authGame S)) rfl Rgdh w b.q_total A.1.run (U, V)
      (hK U V hUVLen) (hD U V hUVLen)
  have hDdhH : IsQueryBoundP (simulateQ (primElimL sigAndDdhSpec P) (PH.eval (fun _ => A.1.run) (U, V)))
      (fun q => isDdhChalQuery q = true) (authGdhQueryBudget S b) :=
    isQueryBoundP_of_authCoinDropRel _ (fun _ => by simp [isDdhChalQuery]) (hElim U V hUV)
      (isQueryBoundP_simulateQ_primElimL P _ (fun _ => by simp [isDdhChalQuery]) _ _ (hDdhCap U V))
  have hSigH : IsQueryBoundP (simulateQ (primElimL sigAndDdhSpec P) (PH.eval (fun _ => A.1.run) (U, V)))
      (fun q => isSigChalQuery q = true) (2 * min S.N_spk_tot S.N_recv) :=
    isQueryBoundP_of_authCoinDropRel _ (fun _ => by simp [isSigChalQuery]) (hElim U V hUV)
      (isQueryBoundP_simulateQ_primElimL P _ (fun _ => by simp [isSigChalQuery]) _ _ (hSigCap U V))
  change RunEqD Gg
    (capQ₀ ![isDdhChalQuery, isSigChalQuery, isPrimQuery]
      ![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
      (Rgdh.eval w RAMMacros.none (gdhWire (authGame S)) (fun _ => A.1.run) (U, V) b.q_total))
    (P0.eval (fun _ => A.1.run) (U, V))
  rw [capQ₀_eq_capQ]
  refine runEqD_capQ_primElim P ![isDdhChalQuery, isSigChalQuery, isPrimQuery]
    ![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
    (capDefault (PrimBaseSpec + sigAndDdhSpec)) hGdhWG ?_ ?_ gdhCap_split' ?_ ?_ ?_
  · rintro σ impl s ⟨sc, hσ, himpl, hs⟩; cases hσ; cases himpl; cases hs
    exact ⟨⟨coinUnif_capChalS_primL _ _ gdhCap_coin_false' _
        (coinUnif_gdhReal P P.isValidDhTriple sc),
      fun _ => True,
      authAns_gdhReal hP (spqrOutBounded2_2pow17_of_linear hSpqr.1 hSpqr.2)
        P.isValidDhTriple sc (by decide) (by decide) (by decide) (by decide) authM5_sigDdhAns_ok _,
      trivial⟩,
      auDeclGood_capChalS_gdhReal hP sc _ (fun j _ => by fin_cases j <;> rfl)
        (fun j _ _ _ => by fin_cases j <;> rfl) _⟩
  · rintro σ impl s ⟨sc, hσ, himpl, hs⟩ q; cases hσ; cases himpl; cases hs
    exact implS_prim_liftImpl_gdhReal' P P.isValidDhTriple sc q
  · intro j hj; fin_cases j
    · rcases hj (.inr (.inr ([], [], []))) rfl with ⟨_, h⟩; cases h
    · rcases hj (.inr (.inl (.sign []))) rfl with ⟨_, h⟩; cases h
    · exact hPrimCap U V
  · intro j hj; fin_cases j
    · exact hDdhH
    · exact hSigH
    · exfalso; exact Bool.noConfusion (hj (.x25519Base []))
  · refine runEqD_of_authCoinDropRel_primElimL P
      (fun σ impl s ⟨sc, hσ, himpl, hs⟩ t => by
        cases hσ; cases himpl; cases hs; exact absorb_liftImpl_gdhReal' P P.isValidDhTriple sc t)
      (fun σ impl s ⟨sc, hσ, himpl, hs⟩ => by
        cases hσ; cases himpl; cases hs; exact coinUnif_gdhReal P P.isValidDhTriple sc)
      (hElim U V hUV)

/-- **Polymorphic `Auth.ck{Send,Recv}` advantage equality** (`canonAuthPrimR` + `clampIn1` +
`primElim0`). -/
theorem authM5_ck_adv_eq {S : Setup} {b : QueryBudget} {w : ℕ} (hW : RAMWordWindow w)
    (P0 PH : CostedReduction pqAtomicOps pqAuthPrimIface (authSpec S) (authCodec S)
      (.prod (PB 32) (PB 32)) .unit .bool .bool)
    (hInR : RedQueriesIn (AuthPTagInRange tightWidths) PH)
    {Rck : OracleRAMTransducer} {A : BoundedAdv (AuthAdversary S) b}
    {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBoundedLinear P)
    (hK : ∀ a c : Bytes, CkInHonest (a, c) →
      KernelSim1 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w (by have := hW.1; omega))
        (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
        (canonAuthPrimR tightWidths (clampIn1 PH))
        (ckWire (authGame S)) Rck w b.q_total A.1.run (a, c))
    (hD : ∀ a c : Bytes, CkInHonest (a, c) →
      CanonDom1 (pqBaseSampFn w (by have := hW.1; omega))
        (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
        (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
        (canonAuthPrimR tightWidths (clampIn1 PH)) A.1.run (a, c))
    (hElim : ∀ a c : Bytes,
      simulateQ (primElim0 P) (PH.eval (fun _ => A.1.run) (a, c)) =
        simulateQ (primElim0 P) (P0.eval (fun _ => A.1.run) (a, c)))
    (hPrimCap : ∀ a c : Bytes,
      IsQueryBoundP (PH.eval (fun _ => A.1.run) (a, c))
        (fun q => isPrimQuery₀ q = true) (primQueryBudget S b)) :
    PrfChainKey P (ckAdvOf w Rck (authGame S) A.1.run b.q_total (primQueryBudget S b)) =
      PrfChainKey P
        { dist := fun mkSeed ck => P0.eval (fun _ => A.1.run) (mkSeed, ck)
          q_prf := 1
          q_prim := primQueryBudget S b } := by
  have hw0 : 0 < w := by have := hW.1; omega
  let Gp : ImplClass PrimBaseSpec := fun σ impl s =>
    HEq σ Unit ∧ HEq impl (liftImpl (primBaseImpl P)) ∧ HEq s ()
  refine prfChainKey_eq_of_runEqD (Good := Gp) P hP _ _ (fun a c hac => ?_) ⟨.rfl, .rfl, .rfl⟩
  have hWCk := runEqD_wire_canon1 (pqAuthPrimWireSecW tightWidths)
    (pqAuthPrimW_bridgeCompat tightWidths) (pqBaseSampFn w hw0) (pqBaseSampFn_deq w hw0)
    (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
    (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
    (canonAuthPrimR tightWidths (clampIn1 PH)) (clampIn1 PH)
    (ckWire (authGame S)) rfl Rck w b.q_total A.1.run (a, c)
    (hK a c hac) (hD a c hac)
    (reSampR_canonAuthPrimR_eval tightWidths (pqBaseSampFn w hw0)
      (clampIn1 PH) (redQueriesIn_clampIn1 _ _ hInR) (fun _ => A.1.run) (a, c))
  rw [clampIn1_eval _ _ (clampFixedBounded_ck (mc := (a, c)) hac)] at hWCk
  change RunEqD Gp
    (capQ₀ ![isPrimQuery₀] ![primQueryBudget S b]
      (Rck.eval w RAMMacros.none (ckWire (authGame S)) (fun _ => A.1.run) (a, c) b.q_total))
    (P0.eval (fun _ => A.1.run) (a, c))
  rw [capQ₀_eq_capQ]
  refine RunEqD.capQ ![isPrimQuery₀] ![primQueryBudget S b] (capDefault PrimBaseSpec)
    hWCk ?_ (fun j => by fin_cases j; exact hPrimCap a c) ?_
  · rintro σ impl s ⟨hσ, himpl, hs⟩; cases hσ; cases himpl; cases hs
    exact ⟨coinUnif_capChalS_prim0 _ _ prim0Cap_coin_false' _ (coinUnif_primBaseImpl P),
      fun _ => True,
      authPrim_capChalS_of (authAns_primDef (by decide) authM5_primAns_ok)
        (authAns_primImp hP (spqrOutBounded2_2pow17_of_linear hSpqr.1 hSpqr.2)
          (by decide) (by decide) (by decide) (by decide) authM5_primAns_ok) _,
      trivial⟩
  · refine runEqD_of_primElim0 P (fun σ impl s ⟨hσ, himpl, hs⟩ t => ?_) (hElim a c)
    cases hσ; cases himpl; cases hs; exact absorb_liftImpl_primBaseImpl' P t

/-- **Polymorphic `Auth.mk{Send,Recv}` advantage equality** (`canonPrfMkR` + `primElimL`). -/
theorem authM5_mk_adv_eq {S : Setup} {b : QueryBudget} {w : ℕ} (hW : RAMWordWindow w)
    (P0 PH : CostedReduction pqAtomicOps pqPrfMkIface (authSpec S) (authCodec S)
      .unit .unit .bool .bool)
    (hInR : RedQueriesIn (PrfMkTagInRange tightWidths) PH)
    {Rmk : OracleRAMTransducer} {A : BoundedAdv (AuthAdversary S) b}
    {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBoundedLinear P)
    (hK : KernelSim1 (pqPrfMkWireSecW tightWidths) (pqBaseSampFn w (by have := hW.1; omega))
      (nativeAnsAG pqPrfMkAnsBridge (auPrfMkCapG authAnsCap))
      (canonPrfMkR tightWidths PH) (mkWire (authGame S)) Rmk w b.q_total A.1.run ())
    (hD : CanonDom1 (pqBaseSampFn w (by have := hW.1; omega))
      (nativeAnsAG pqPrfMkAnsBridge (auPrfMkCapG authAnsCap))
      (AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (canonPrfMkR tightWidths PH) A.1.run ())
    (hElim : simulateQ (primElimL prfMsgKeysSpec P) (PH.eval (fun _ => A.1.run) ()) =
      simulateQ (primElimL prfMsgKeysSpec P) (P0.eval (fun _ => A.1.run) ()))
    (hPrimCap : IsQueryBoundP (PH.eval (fun _ => A.1.run) ())
      (fun q => isPrimQuery q = true) (primQueryBudget S b))
    (hPrfCap : IsQueryBoundP (P0.eval (fun _ => A.1.run) ())
      (fun q => q.isRight = true) (S.N_recv_tot + 1)) :
    PrfMsgKeys P (mkAdvOf w Rmk (authGame S) A.1.run b.q_total
        (S.N_recv_tot + 1) (primQueryBudget S b)) =
      PrfMsgKeys P
        { run := P0.eval (fun _ => A.1.run) ()
          q_prf := S.N_recv_tot + 1
          q_prim := primQueryBudget S b } := by
  have hw0 : 0 < w := by have := hW.1; omega
  let Gmk : ImplClass (PrimBaseSpec + prfMsgKeysSpec) := fun σ impl s =>
    ∃ c mkSeed, HEq σ (List (List.Vector UInt8 32 × MessageKeys)) ∧
      HEq impl (mkReal P c mkSeed) ∧ HEq s ([] : List (List.Vector UInt8 32 × MessageKeys))
  refine prfMsgKeys_eq_of_runEqD (Good := Gmk) P _ _ ?_
    (fun c mkSeed => ⟨c, mkSeed, .rfl, .rfl, .rfl⟩)
  have hWMk := runEqD_wire_canon1 (pqPrfMkWireSecW tightWidths)
    (pqPrfMkW_bridgeCompat tightWidths) (pqBaseSampFn w hw0) (pqBaseSampFn_deq w hw0)
    (nativeAnsAG pqPrfMkAnsBridge (auPrfMkCapG authAnsCap))
    (AuthMkDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
    (canonPrfMkR tightWidths PH) PH (mkWire (authGame S)) rfl Rmk w b.q_total A.1.run ()
    hK hD (reSampR_canonPrfMkR_eval tightWidths (by decide) (pqBaseSampFn w hw0) PH hInR (fun _ => A.1.run) ())
  have hMkPrf : IsQueryBoundP (simulateQ (primElimL prfMsgKeysSpec P) (PH.eval (fun _ => A.1.run) ()))
      (fun q => q.isRight = true) (S.N_recv_tot + 1) := by
    rw [hElim]
    exact isQueryBoundP_simulateQ_primElimL P _ (fun _ h => Bool.noConfusion h) _ _ hPrfCap
  change RunEqD Gmk
    (capQ₀ ![fun q => q.isRight, isPrimQuery] ![S.N_recv_tot + 1, primQueryBudget S b]
      (Rmk.eval w RAMMacros.none (mkWire (authGame S)) (fun _ => A.1.run) () b.q_total))
    (P0.eval (fun _ => A.1.run) ())
  rw [capQ₀_eq_capQ]
  refine runEqD_capQ_primElim P ![fun q => q.isRight, isPrimQuery]
    ![S.N_recv_tot + 1, primQueryBudget S b] (capDefault (PrimBaseSpec + prfMsgKeysSpec))
    hWMk ?_ ?_ prfCap_split' ?_ ?_ ?_
  · rintro σ impl s ⟨c, mkSeed, hσ, himpl, hs⟩; cases hσ; cases himpl; cases hs
    exact ⟨coinUnif_capChalS_primL _ _ prfCap_coin_false' _ (coinUnif_mkReal P c mkSeed),
      _, authAns_mkReal hP (spqrOutBounded2_2pow17_of_linear hSpqr.1 hSpqr.2) c mkSeed
        (by decide) (by decide) (by decide) (by decide) authM5_mkAns_ok _,
      mkCacheShort_nil⟩
  · rintro σ impl s ⟨c, mkSeed, hσ, himpl, hs⟩; cases hσ; cases himpl; cases hs
    exact implS_prim_liftTarget_add P _
  · intro j hj; fin_cases j
    · rcases hj (.inr (.derive (List.Vector.replicate 32 0))) rfl with ⟨_, h⟩; cases h
    · exact hPrimCap
  · intro j hj; fin_cases j
    · exact hMkPrf
    · exfalso; exact Bool.noConfusion (hj (.x25519Base []))
  · refine runEqD_of_primElimL P (fun σ impl s ⟨c, mkSeed, hσ, himpl, hs⟩ => ?_) hElim
    cases hσ; cases himpl; cases hs; exact absorb_primBaseImpl_liftTarget_add P _

/-- **Polymorphic `Auth.cpa` advantage equality** (`canonAuthPrimR2` + `KernelSim2Q` + `primElim0`). -/
theorem authM5_cpa_adv_eq {S : Setup} {b : QueryBudget} {w n : ℕ} (hW : RAMWordWindow w)
    (P0 PH : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface (authSpec S) (authCodec S)
      .unit .unit .bool (.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen)))
      (.opt (PB authMaxWireLen)) .bool)
    (hInR : RedQueriesIn2 (AuthPTagInRange tightWidths) PH)
    (hQPrim : PH.totalQueries authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b)
    {Rcpa : TwoStageRAMTransducer} {A : BoundedAdv (AuthAdversary S) b}
    {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBoundedLinear P)
    (hChooseLen : ∀ cm ∈ support (simulateQ (primBaseImpl P) (P0.eval1 (fun _ => A.1.run) () b.q_total false)),
      9 * cm.1.2.1.length + 256 ≤ authNIO n ∧ 9 * cm.1.2.2.length + 256 ≤ authNIO n)
    (hK : KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w (by have := hW.1; omega))
      (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (canonAuthPrimR2 tightWidths PH)
      (fun c? => ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ authNIO n)
      (cpaWire (authGame S)) Rcpa w b.q_total A.1.run ())
    (hElim : RunEqD2 (fun impl => impl = primBaseImpl P)
      (fun σ impl s => HEq σ Unit ∧ HEq impl (liftImpl (primBaseImpl P)) ∧ HEq s ()) (fun _ => True)
      (PH.eval1 (fun _ => A.1.run) () b.q_total false)
      (fun m y => PH.eval2 m y b.q_total false)
      (P0.eval1 (fun _ => A.1.run) () b.q_total false)
      (fun m y => P0.eval2 m y b.q_total false)) :
    AeadIndCpa P (cpaAdvOf w Rcpa (authGame S) A.1.run b.q_total (primQueryBudget S b)) =
      AeadIndCpa P
        { State := Mid (authSpec S) Bool P0.π.denote P0.σ.denote
            (Ty.prod (PB authMaxAdLen) (Ty.prod (PB authMaxMsgLen) (PB authMaxMsgLen))).denote
          choose := do
            let r ← P0.eval1 (fun _ => A.1.run) () b.q_total false
            pure (r.1.1, r.1.2.1, r.1.2.2, r.2)
          dist := fun st c? => P0.eval2 st c? b.q_total false
          q_prim := primQueryBudget S b } := by
  have hw0 : 0 < w := by have := hW.1; omega
  let fp := pqBaseSampFn w hw0
  let Gp : ImplClass PrimBaseSpec := fun σ impl s =>
    HEq σ Unit ∧ HEq impl (liftImpl (primBaseImpl P)) ∧ HEq s ()
  let YOK : Option Bytes → Prop :=
    fun c? => ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ authNIO n
  let RdC := canonAuthPrimR2 tightWidths PH
  have hDef := authAns_primDef (B_msg := 2 ^ 17) (B_pt := 2 ^ 17) (B_ct := 2 ^ 17)
    (by decide) authM5_primAns_ok
  have hImp := authAns_primImp (B_msg := 2 ^ 17) (B_pt := 2 ^ 17) (B_ct := 2 ^ 17)
    hP (spqrOutBounded2_2pow17_of_linear hSpqr.1 hSpqr.2)
    (by decide) (by decide) (by decide) (by decide) authM5_primAns_ok
  obtain ⟨hY₁, hY₂⟩ := reSampR2_authPrim_primBounded (q := b.q_total)
    (q_prim := primQueryBudget S b) fp RdC
    ((canonAuthPrimR2_totalQueries tightWidths (fun _ => rfl) PH b.q_total).le.trans hQPrim)
  have hStageC : RunEqD2 (fun impl => impl = primBaseImpl P) Gp YOK
      (capQ ![isPrimQuery₀] ![primQueryBudget S b] (capDefault PrimBaseSpec)
        (Rcpa.eval1 w RAMMacros.none (cpaWire (authGame S)) (fun _ => A.1.run) () b.q_total))
      (fun st y => capQ ![isPrimQuery₀] ![primQueryBudget S b] (capDefault PrimBaseSpec)
        (Rcpa.eval2 w RAMMacros.none (cpaWire (authGame S)) st y b.q_total))
      ((reSampR2 fp RdC).eval1 (fun _ => A.1.run) () b.q_total false)
      (fun m y => (reSampR2 fp RdC).eval2 m y b.q_total false) :=
    runEqD2_wire_of_kernelSim2Q (pqAuthPrimWireSecW tightWidths)
      (pqAuthPrimW_bridgeCompat tightWidths) fp
      (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) RdC YOK (cpaWire (authGame S)) rfl rfl Rcpa w
      b.q_total A.1.run () hK
      ![isPrimQuery₀] ![primQueryBudget S b] ![primQueryBudget S b] (capDefault PrimBaseSpec)
      hDef (fun impl himpl g x' u hx hu => by subst himpl; exact hImp g x' u hx hu)
      (fun σ impl₂ s ⟨hσ, himpl, hs⟩ => by
        cases hσ; cases himpl; cases hs
        exact ⟨fun _ => True, authPrim_capChalS_of hDef hImp _, trivial⟩)
      (fun j => by fin_cases j; exact hY₁ _ _)
      (fun m y _ j => by fin_cases j; exact hY₂ m y)
  have hCanon2 : RunEqD2 (fun impl => impl = primBaseImpl P) Gp YOK
      ((reSampR2 fp RdC).eval1 (fun _ => A.1.run) () b.q_total false)
      (fun m y => (reSampR2 fp RdC).eval2 m y b.q_total false)
      ((reSampR2 fp PH).eval1 (fun _ => A.1.run) () b.q_total false)
      (fun m y => (reSampR2 fp PH).eval2 m y b.q_total false) :=
    reSampR2_canonAuthPrimR2_runEqD2 tightWidths fp PH hInR (fun _ => A.1.run) () b.q_total b.q_total false
  have hSamp2 : RunEqD2 (fun impl => impl = primBaseImpl P) Gp YOK
      ((reSampR2 fp PH).eval1 (fun _ => A.1.run) () b.q_total false)
      (fun m y => (reSampR2 fp PH).eval2 m y b.q_total false)
      (PH.eval1 (fun _ => A.1.run) () b.q_total false)
      (fun m y => PH.eval2 m y b.q_total false) :=
    runEqD2_reSampR2 fp (pqBaseSampFn_deq w hw0)
      (fun impl himpl m => by subst himpl; dsimp only; rw [simulateQ_query_eq', primBaseImpl_inl])
      (fun σ impl s ⟨hσ, himpl, hs⟩ => by
        cases hσ; cases himpl; cases hs; exact coinUnif_primBaseImpl P)
      PH (fun _ => A.1.run) () b.q_total b.q_total false
  have hElimY : RunEqD2 (fun impl => impl = primBaseImpl P) Gp YOK
      (PH.eval1 (fun _ => A.1.run) () b.q_total false)
      (fun m y => PH.eval2 m y b.q_total false)
      (P0.eval1 (fun _ => A.1.run) () b.q_total false)
      (fun m y => P0.eval2 m y b.q_total false) :=
    hElim.mono (fun _ h => h) (fun _ _ _ h => h) (fun _ _ => trivial)
  have hChooseLen' : ∀ r ∈ support (simulateQ (primBaseImpl P) (do
        let r ← P0.eval1 (fun _ => A.1.run) () b.q_total false
        pure (r.1.1, r.1.2.1, r.1.2.2, r.2))),
      9 * r.2.1.length + 256 ≤ authNIO n ∧ 9 * r.2.2.1.length + 256 ≤ authNIO n := by
    intro r hr
    rw [simulateQ_bind, mem_support_bind_iff] at hr
    obtain ⟨r0, hr0, hr1⟩ := hr
    simp only [simulateQ_pure, mem_support_pure_iff] at hr1
    subst hr1
    exact hChooseLen r0 hr0
  refine aeadIndCpa_eq_of_runEqD2 (Good₂ := Gp) (maxIn2 := authNIO n) P _ _
    (aeadEnc_length_le hP) hChooseLen' ?_ ⟨.rfl, .rfl, .rfl⟩
  dsimp only
  rw [cpaSplit_cpaAdvOf_choose, capQ₀_eq_capQ]
  have hc : (cpaSplit <$> do
        let r ← P0.eval1 (fun _ => A.1.run) () b.q_total false
        pure (r.1.1, r.1.2.1, r.1.2.2, r.2)) =
      P0.eval1 (fun _ => A.1.run) () b.q_total false := by
    simp only [cpaSplit, map_bind, map_pure, Prod.mk.eta, bind_pure]
  rw [hc]
  exact (((hStageC.trans hCanon2).trans hSamp2).trans hElimY)

/-- **Polymorphic `Auth.int` advantage equality** (`canonPrfHmacR` + `primElimL`). -/
theorem authM5_int_adv_eq {S : Setup} {b : QueryBudget} {w : ℕ} (hW : RAMWordWindow w)
    (P0 PH : CostedReduction pqAtomicOps pqPrfHmacIface (authSpec S) (authCodec S)
      .unit .unit .bool .bool)
    (hInR : RedQueriesIn (PrfHmacTagInRange tightWidths) PH)
    {Rint : OracleRAMTransducer} {A : BoundedAdv (AuthAdversary S) b}
    {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBoundedLinear P)
    (hK : KernelSim1 (pqPrfHmacWireSecW tightWidths) (pqBaseSampFn w (by have := hW.1; omega))
      (nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap))
      (canonPrfHmacR tightWidths PH) (intWire (authGame S)) Rint w b.q_total A.1.run ())
    (hD : CanonDom1 (pqBaseSampFn w (by have := hW.1; omega))
      (nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap))
      (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) (canonPrfHmacR tightWidths PH) A.1.run ())
    (hElim : simulateQ (primElimL prfHmacSpec P) (PH.eval (fun _ => A.1.run) ()) =
      simulateQ (primElimL prfHmacSpec P) (P0.eval (fun _ => A.1.run) ()))
    (hPrimCap : IsQueryBoundP (PH.eval (fun _ => A.1.run) ())
      (fun q => isPrimQuery q = true) (primQueryBudget S b))
    (hPrfCap : IsQueryBoundP (P0.eval (fun _ => A.1.run) ())
      (fun q => q.isRight = true) (S.N_recv_tot + 1)) :
    PrfHmac P (intAdvOf w Rint (authGame S) A.1.run b.q_total
        (S.N_recv_tot + 1) (primQueryBudget S b)) =
      PrfHmac P
        { run := P0.eval (fun _ => A.1.run) ()
          q_prf := S.N_recv_tot + 1
          q_prim := primQueryBudget S b } := by
  have hw0 : 0 < w := by have := hW.1; omega
  let Gint : ImplClass (PrimBaseSpec + prfHmacSpec) := fun σ impl s =>
    ∃ c k, HEq σ (List (Bytes × Bytes)) ∧
      HEq impl (intReal P c k) ∧ HEq s ([] : List (Bytes × Bytes))
  refine prfHmac_eq_of_runEqD (Good := Gint) P _ _ ?_ (fun c k => ⟨c, k, .rfl, .rfl, .rfl⟩)
  have hWInt := runEqD_wire_canon1 (pqPrfHmacWireSecW tightWidths)
    (pqPrfHmacW_bridgeCompat tightWidths) (pqBaseSampFn w hw0) (pqBaseSampFn_deq w hw0)
    (nativeAnsAG pqPrfHmacAnsBridge (auPrfHmacCapG authAnsCap))
    (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
    (canonPrfHmacR tightWidths PH) PH (intWire (authGame S)) rfl Rint w b.q_total A.1.run ()
    hK hD (reSampR_canonPrfHmacR_eval tightWidths (pqBaseSampFn w hw0) PH hInR (fun _ => A.1.run) ())
  have hIntPrf : IsQueryBoundP (simulateQ (primElimL prfHmacSpec P) (PH.eval (fun _ => A.1.run) ()))
      (fun q => q.isRight = true) (S.N_recv_tot + 1) := by
    rw [hElim]
    exact isQueryBoundP_simulateQ_primElimL P _ (fun _ h => Bool.noConfusion h) _ _ hPrfCap
  change RunEqD Gint
    (capQ₀ ![fun q => q.isRight, isPrimQuery] ![S.N_recv_tot + 1, primQueryBudget S b]
      (Rint.eval w RAMMacros.none (intWire (authGame S)) (fun _ => A.1.run) () b.q_total))
    (P0.eval (fun _ => A.1.run) ())
  rw [capQ₀_eq_capQ]
  refine runEqD_capQ_primElim P ![fun q => q.isRight, isPrimQuery]
    ![S.N_recv_tot + 1, primQueryBudget S b] (capDefault (PrimBaseSpec + prfHmacSpec))
    hWInt ?_ ?_ prfCap_split' ?_ ?_ ?_
  · rintro σ impl s ⟨c, k, hσ, himpl, hs⟩; cases hσ; cases himpl; cases hs
    exact ⟨coinUnif_capChalS_primL _ _ prfCap_coin_false' _ (coinUnif_intReal P c k),
      _, authAns_intReal hP (spqrOutBounded2_2pow17_of_linear hSpqr.1 hSpqr.2) c k
        (by decide) (by decide) (by decide) (by decide) authM5_hmAns_ok _,
      intCacheShort_nil⟩
  · rintro σ impl s ⟨c, k, hσ, himpl, hs⟩; cases hσ; cases himpl; cases hs
    exact implS_prim_liftTarget_add P _
  · intro j hj; fin_cases j
    · rcases hj (.inr (.eval [])) rfl with ⟨_, h⟩; cases h
    · exact hPrimCap
  · intro j hj; fin_cases j
    · exact hIntPrf
    · exfalso; exact Bool.noConfusion (hj (.x25519Base []))
  · refine runEqD_of_primElimL P (fun σ impl s ⟨c, k, hσ, himpl, hs⟩ => ?_) hElim
    cases hσ; cases himpl; cases hs; exact absorb_primBaseImpl_liftTarget_add P _

/-! ## §3. Generic 2-Kind Reachability `KernelSim1` Bridge (`kernel_eq_phasesR_reach2`) -/

section Reach2Helper

open _root_.MainSecurity (GameWireCodec RAMProgram RAMSnapshot TransducerWireSpec evalRAMPhase
  stepFuel)
open _root_.ReductionDsl (GameCodec Iface Ops Sig)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries PhaseOKG phaseOKG_coup)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup optionT_lift_inj simulateQ_liftImpl
  wireHandlerImpl wireRed wireRedR)
open Computational.Proofs.WordRAM.Compile.Transducer (mkTransducer)
open Computational.Proofs.WordRAM.Compile.Compiled (coup_restrict_map)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf (isGameKind0B isGameKindNonzeroB
  runRAMHandleLoop_coup2Kind)

/-- **Guarded wire-kernel equality at 2-kind `(c0, c1)` reachability (`Reach2 c0 c1 s`)**:
upgrades `PqCanonAuthChalLeaf.kernel_eq_phasesR_2kind` so `hRstep`, `hstep`, and `hfin` receive
exact 2-kind `(c0, c1)` bounds (`c0 ≤ m0`, `c1 ≤ m1`, `kind = 0 → c0 < m0`, `kind ≠ 0 → c1 < m1`).
Exported here so all M5 shards and reused arms avoid importing legacy pre-M5 `PqCanonAuthIntSim`. -/
theorem kernel_eq_phasesR_reach2 {S_sig : Sig} {O : Ops S_sig} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S_sig T} {G : OracleSpec κ} {Cd : GameCodec S_sig G}
    {rIn aIn aOut out : Ty S_sig}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    (w : ℕ) (M : RAMMacros) (enc : (b : S_sig.Base) → S_sig.den b → List Bool)
    (A : AnsPred I) (Q_in : G.Domain → Prop)
    (initP handleP finishP : RAMProgram numRegs) (tInit tStep tFin : ℕ) (ks : List ℕ)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (Inv : ℕ → ℕ → RAMSnapshot numRegs → R.σ.denote → Prop)
    (Reach2 : ℕ → ℕ → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel m0 m1 : ℕ)
    (hRinit : ∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), Reach2 0 0 v.2)
    (hRstep : ∀ c0 c1 s t,
      c0 + c1 < qFuel → c0 ≤ m0 → c1 ≤ m1 →
      (ws.game.kind t = 0 → c0 < m0) → (ws.game.kind t ≠ 0 → c1 < m1) →
      Q_in t → Reach2 c0 c1 s →
      ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))),
        Reach2 (c0 + if ws.game.kind t = 0 then 1 else 0)
          (c1 + if ws.game.kind t = 0 then 0 else 1) v.2)
    (hinit : PhaseOKG w M enc A initP tInit (RAMSnapshot.empty numRegs) (ws.cIn.encode x)
      R.init (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ Inv 0 0 p.2 q.2))
    (hstep : ∀ c0 c1 t snap s,
      c0 + c1 < qFuel → c0 ≤ m0 → c1 ≤ m1 →
      (ws.game.kind t = 0 → c0 < m0) → (ws.game.kind t ≠ 0 → c1 < m1) →
      Q_in t → Inv c0 c1 snap s → Reach2 c0 c1 s →
      PhaseOKG w M enc A handleP (stepFuel w tStep ks ws.game t) snap (ws.game.encQ t)
        R.handle (.cons s (.cons (Cd.qenc t) .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (v : Cd.R.denote × R.σ.denote) =>
          ws.game.decR t p.1 = Cd.rdec t v.1 ∧
          Inv (c0 + if ws.game.kind t = 0 then 1 else 0)
            (c1 + if ws.game.kind t = 0 then 0 else 1) p.2 v.2))
    (hfin : ∀ c0 c1 snap s b,
      c0 ≤ m0 → c1 ≤ m1 → c0 + c1 ≤ qFuel → Inv c0 c1 snap s → Reach2 c0 c1 s →
      PhaseOKG w M enc A finishP tFin snap (ws.cAOut.encode b)
        R.finish (.cons s (.cons b .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o))
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    (hQ0 : ∀ a, IsQueryBoundP (Adv a) (fun q => isGameKind0B ws.game q = true) m0)
    (hQ1 : ∀ a, IsQueryBoundP (Adv a) (fun q => isGameKindNonzeroB ws.game q = true) m1)
    (hG : ∀ a, AllGameQueries Q_in (Adv a))
    {ι' : Type} {spec' : OracleSpec ι'}
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    (hA : AnswersIn impl A) :
    simulateQ impl
        ((withKindFuels (mkTransducer initP handleP finishP tInit tStep tFin) ks).evalKernel
          w M ws Adv x qFuel) = simulateQ impl (wireRedR R Adv x) := by
  let Rram := withKindFuels (mkTransducer initP handleP finishP tInit tStep tFin) ks
  have hK : simulateQ (Computational.Proofs.WordRAM.Compile.Simulation.liftImpl impl)
        (Rram.evalKernel w M ws Adv x qFuel) =
      simulateQ (Computational.Proofs.WordRAM.Compile.Simulation.liftImpl impl)
        (wireRed (wireEval R.init (.cons x .nil))
          (wireHandlerImpl R.handle) (fun s b => wireEval R.finish (.cons s (.cons b .nil))) Adv) := by
    apply Coup.eq
    simp only [OracleRAMTransducer.evalKernel, wireRed, simulateQ_bind, simulateQ_pure]
    have hCi : Coup (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ (Inv 0 0 p.2 q.2 ∧ Reach2 0 0 q.2))
        (simulateQ (Computational.Proofs.WordRAM.Compile.Simulation.liftImpl impl)
          (evalRAMPhase (spec := wireSpec I) w M Rram.initP Rram.tInit
            (RAMSnapshot.empty numRegs) (ws.cIn.encode x)))
        (simulateQ (Computational.Proofs.WordRAM.Compile.Simulation.liftImpl impl)
          (wireEval R.init (.cons x .nil))) := by
      have hC0 := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ hinit impl hA
      have hC1 := coup_restrict_map impl A hA _ _ id
        (fun q : aIn.denote × R.σ.denote => Reach2 0 0 q.2) (fun v hv => hRinit v hv) hC0
      rw [id_map] at hC1
      exact hC1.mono fun _ _ h => ⟨h.1.1, h.1.2, h.2⟩
    refine hCi.bind fun p q hpq => ?_
    rw [hpq.1]
    dsimp only [Rram, withKindFuels, mkTransducer]
    refine (runRAMHandleLoop_coup2Kind w M handleP
      (stepFuel w tStep ks ws.game) ws.game ws.cAOut
      (Computational.Proofs.WordRAM.Compile.Simulation.liftImpl impl)
      (wireHandlerImpl R.handle) Q_in
      (fun c0 c1 snap s => Inv c0 c1 snap s ∧ Reach2 c0 c1 s) qFuel m0 m1 (fun _ => rfl)
      (fun c0 c1 n' t snap s hsum hc0 hc1 hk0 hk1 ht ⟨hinv, hR⟩ => by
        have hklt : c0 + c1 < qFuel := by omega
        have hP := hstep c0 c1 t snap s hklt hc0 hc1 hk0 hk1 ht hinv hR
        have hC0 := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ hP impl hA
        have hC1 := coup_restrict_map impl A hA _
          (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))) id
          (fun v : Cd.R.denote × R.σ.denote =>
            Reach2 (c0 + if ws.game.kind t = 0 then 1 else 0)
              (c1 + if ws.game.kind t = 0 then 0 else 1) v.2)
          (fun v hv => hRstep c0 c1 s t hklt hc0 hc1 hk0 hk1 ht hR v hv) hC0
        rw [id_map] at hC1
        have hC2 := hC1.map (f := id)
          (g := fun v : Cd.R.denote × R.σ.denote => (Cd.rdec t v.1, v.2))
          (R' := fun (p' : List Bool × RAMSnapshot numRegs) (q' : G.Range t × R.σ.denote) =>
            ws.game.decR t p'.1 = q'.1 ∧
              (Inv (c0 + if ws.game.kind t = 0 then 1 else 0)
                (c1 + if ws.game.kind t = 0 then 0 else 1) p'.2 q'.2 ∧
               Reach2 (c0 + if ws.game.kind t = 0 then 1 else 0)
                (c1 + if ws.game.kind t = 0 then 0 else 1) q'.2))
          (fun _ _ h => ⟨h.1.1, h.1.2, h.2⟩)
        rw [id_map, ← simulateQ_map] at hC2
        simpa only [wireHandlerImpl, StateT.run_mk] using hC2)
      (Adv q.1) qFuel 0 0 m0 m1 p.2 q.2 (by omega) (by omega) (by omega)
      (hQ q.1) (hQ0 q.1) (hQ1 q.1) (hG q.1) hpq.2).bind fun p' q' hpq' => ?_
    rw [hpq'.1]
    rw [← bind_pure (simulateQ (Computational.Proofs.WordRAM.Compile.Simulation.liftImpl impl)
      (wireEval R.finish (.cons q'.2 (.cons q'.1 .nil))))]
    obtain ⟨c0', c1', hc0', hc1', hsum', hInv', hR'⟩ := hpq'.2
    have hPf := hfin c0' c1' p'.2 q'.2 q'.1 hc0' hc1' hsum' hInv' hR'
    have hCf := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ hPf impl hA
    rw [id_map] at hCf
    exact hCf.bind fun _ _ h'' => Coup.pure h''
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hK
  exact optionT_lift_inj ws.cOut.defaultVal hK

end Reach2Helper

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WBase
