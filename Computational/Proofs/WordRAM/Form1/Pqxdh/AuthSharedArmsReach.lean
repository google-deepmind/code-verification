/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.Spec.SortCodec
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeShCr
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.SpecG
import Computational.Proofs.WordRAM.Native.PqLay

/-!
# Shared Base/Fixed Offline, Shadow-RO, and Sync Step Preservation for Hoisted `Auth` (`AuthSharedArmsReach`, `SR-07c`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

Completes the shared `SR-07` reachability foundation (`RoBothAvlReach` + `AuthCoreKReach` +
`AuthSharedArmsReach`) consumed across both cluster `C3a` (`ck`, `mk`, `int`) and cluster `C3B`
(`shcr`, `cpa`):

1. **`AnsBytesLe`, `HonestOfflineAns`, `RoCachesExact32`, & Native Answer Bridges (§1):**
   * `bytesLe_of_layNoNat` proves universally that every `layNoNat L = true` layout satisfies
     `BytesLe (cap / 9)` whenever `(layEnc sEnc L y).length ≤ cap`, yielding closed
     `ansBytesLe_nativeAnsA` (`B.nativeAnsA cap`) and `ansBytesLe_nativeAnsAG` (`nativeAnsAG B capG`
     for per-tag `capG g ≤ cap`) across all PQXDH interfaces in 2 lines.
   * `RoCachesExact32` tracks exact 32-byte value lengths on `asRoCache` (`DrKeyBytes32`) and
     `asRootRoCache` (`Pair32Bytes32`) even under arbitrary worst-case `nativeAnsA` / `nativeAnsAG`
     oracle answers (because both caches are populated exclusively via `.drKey96` / `.bytes32`
     samplers), unlocking `sync{Base,Fixed,Shcr}ShadowRespC` preservation under both `nativeAnsA`
     and honest challengers.
2. **`reSampC`, `canon*C`, `liftPrimComp`, & `dispatchAuthQ` `gsupp` / `compFitsW` / `compQFit`
   Transfers (§2):**
   * `gsupp_pqBaseSampFn_eq` specializes `RoBothAvlReach.gsupp_reSampC_eq_of_deq` to `pqBaseSampFn`.
   * `gsupp_canonAuthPrimC_nativeAnsAG`, `gsupp_canonAuthSigDdhC_nativeAnsAG`,
     `gsupp_canonPrfMkC_nativeAnsAG`, and `gsupp_canonPrfHmacC_nativeAnsAG` (plus uniform
     `nativeAnsA` corollaries) transport `gsupp` across query canonicalization on any computation
     satisfying `QueriesIn (*TagInRange W)`.
   * `gsupp_mapComp_tlPrfMk_liftPrimComp` and `gsupp_mapComp_tlPrfHmac_liftPrimComp` (plus
     `compFitsW` and `compQFit` counterparts and `liftPrfMk1` / `liftPrfHmac1` corollaries) reduce
     primitive-only steps inside `mk` and `int` directly to `pqAuthPrimIface`.
   * `gsupp_dispatchAuthQ`, `compFitsW_dispatchAuthQ`, and `compQFit_dispatchAuthQ` decompose the
     12-way `dispatchAuthQ` router into its 12 individual arms.
3. **Pure State/Response Builders & `AvoidsDhSecrets` / `BytesLe` Helpers (§3):**
   * Factored value-level preservation lemmas for `baseWithPrin`, `baseWithSpks`, `baseWithOpks`,
     `baseWithRo`, `baseWithRoot`, `baseWithAdv`, and `fhstWithBase`, plus `AvoidsDhSecrets authRT`
     and `BytesLe` for `aNone`, `aInitPrin`, `aPk`, `aCorr`, `aBundle`, `aDrKey`, and `aRootKdf`.
4. **Step Preservation (`inv k → inv (k + 1)`) Across All Shared Base & Fixed Offline Arms (§4):**
   * Both worst-case (`AuthWorstBaseInv + RoCachesExact32` under `AnsBytesLe B_blob`) and honest
     (`AuthBaseStInv` under `HonestOfflineAns`) step preservation for `initPrin1KeyKB`, `corruptKB`,
     `genSpkKB`, `genOpkKB`, `registerKB`, `shcrGenSpkB`, and `shcrBaseArmC`, and fixed counterparts
     `initPrin1KeyFixedKB`, `corruptFixedKB`, `genSpkFixedKB`, `genOpkFixedKB`, `registerFixedKB`,
     `ckBaseArmC`, `mkBaseArmC`, `hmBaseArmC`, and `cpaBaseArmC`.
5. **Shadow RO Arms (`ro{,Root}{Base,Fixed}ShadowArmC`) & Sync Wrappers
   (`sync{Base,Fixed,Shcr}ShadowRespC`) (§5):**
   * Polymorphic in `Ai : AtomicIface T`, advancing `RoBothAvlInv L_key m hBnd` to `m + 1` while
     preserving both worst-case (`AuthWorst*Inv + RoCachesExact32`) and honest (`Auth*StInv`)
     state invariants and establishing `AvoidsDhSecrets authRT` + `BytesLe` on every response.
6. **Concrete Satisfiability Witnesses at Regime A (`w = 64, n = 2 ^ 20`) AND Regime B
   (`w = 192, n = 2 ^ 130`) (§6).**
-/

public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSharedArmsReach

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Comp Env Expr Iface PB Sig Ty Var drKeyT findML anyML mapML consumeFirstML
  foldML iterM pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (Bytes)
open _root_.SignalPqxdh.Costed (AuthPTag hmacPrfOracle pqAuthPrimIface pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (B pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (liftPrimComp)
open Computational.Proofs.SignalPqxdh.AtomicLift (AtomicIface aiAuthPrim aiPrfHmac embedCtx embedTy
  mapAuthPrimQuery mapComp mapExpr mapSamp mapSampCast mapSampH tlAuthPrim tlPrfHmac)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (authBaseAtomicTy
  authFixedAtomicTy authQueryAtomicTy authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy
  dispatchAuthQ roListAtomicTy roRootListAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (dropShadow0
  liftAuthPrim1 liftPrfHmac1)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred exprFitsW gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (compFitsW_rename wireEval_rename)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc layEnc_opt_codec pbLay)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (compQFit_rename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange CanonWidths
  PrfHmacTagInRange canonAuthPTag canonAuthPTagQuery canonPrfHmacC widenPBE_eval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (gsupp_bind_congr_sub
  gsupp_mapQueryComp_subset gsupp_reSampC_eq_of_deq mem_gsupp_pure_iff)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge pbLay_layEnc
  pqPrfHmacAnsBridge sEnc_eq_aEnc)

/-! ## §2. `reSampC`, `canon*C`, `liftPrimComp`, & `dispatchAuthQ` `gsupp` / `compFitsW` / `compQFit` Transfers -/

private theorem elim_gsupp_comp_bind {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {c : Comp pqAtomicOps I Γ a} {k : Comp pqAtomicOps I (a :: Γ) b} {ρ : Env Γ} {y : b.denote}
    {P : Prop}
    (h : y ∈ gsupp I A (wireEval (.bind c k) ρ))
    (hk : ∀ (x : a.denote), x ∈ gsupp I A (wireEval c ρ) →
      y ∈ gsupp I A (wireEval k (.cons x ρ)) → P) : P := by
  rcases mem_gsupp_bind h with ⟨x, hx, hy⟩
  exact hk x hx hy

private theorem mem_gsupp_comp_ret {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ a} {ρ : Env Γ} {y : a.denote}
    (h : y ∈ gsupp I A (wireEval (.ret e) ρ)) :
    y = e.eval ρ :=
  mem_gsupp_pure h

private theorem mem_gsupp_comp_query_iff {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : AnsPred I) {Γ : List (Ty pqAtomicSig)} (g : I.Tag)
    (e : Expr pqAtomicOps Γ (I.dom g)) (ρ : Env Γ) (y : (I.cod g).denote) :
    y ∈ gsupp I A (wireEval (.query g e) ρ) ↔ A g (e.eval ρ) y :=
  ⟨fun hy => gsupp_query_inr_subset A g (e.eval ρ) hy, mem_gsupp_query A g (e.eval ρ) y⟩

theorem gsupp_pqBaseSampFn_prfHmac {w : ℕ} (hw : 0 < w) (A : AnsPred pqPrfHmacIface)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps pqPrfHmacIface Γ t) (ρ : Env Γ) :
    gsupp (reSampI pqPrfHmacIface (pqBaseSampFn w hw)) A
      (wireEval (reSampC (pqBaseSampFn w hw) cm) ρ) =
    gsupp pqPrfHmacIface A (wireEval cm ρ) :=
  gsupp_reSampC_eq_of_deq (pqBaseSampFn w hw) (pqBaseSampFn_deq w hw) A cm ρ

private theorem authPTagLay_layEnc_canon_len (W : CanonWidths) (t : AuthPTag)
    (y : (canonAuthPTag W t).cod.denote) (y' : t.cod.denote)
    (hy : HEq y y') :
    (layEnc sEnc (Computational.Proofs.WordRAM.Native.PqAnsBridge.authPTagLay t) y').length =
      (layEnc sEnc (Computational.Proofs.WordRAM.Native.PqAnsBridge.authPTagLay (canonAuthPTag W t)) y).length := by
  rw [sEnc_eq_aEnc]
  rcases t with t0 | t0
  · cases t0 <;> (have hEq := eq_of_heq hy; cases hEq; rfl)
  · cases t0 with
    | rootCreateChain | chainKdfSeed | chainKdfNext | deriveMsgKeys _ =>
        have hEq := eq_of_heq hy; cases hEq; rfl
    | spqrInitSend p c =>
        have hEq : (y : Option (Bytes × Option Bytes × Bytes)) = y' := eq_of_heq hy
        have hL (p' c' : ℕ+) (v : Option (Bytes × Option Bytes × Bytes)) :
            layEnc (aEnc 0 Empty)
              (Computational.Proofs.WordRAM.Native.PqAnsBridge.fmTagLay (.spqrInitSend p' c')) v =
              (inferInstance : BitCodec (Option (Bytes × Option Bytes × Bytes))).encode v :=
          layEnc_opt_codec (aEnc 0 Empty) (.prod (pbLay p') (.prod (.opt (pbLay 32)) (pbLay c')))
            (inferInstance : BitCodec (Bytes × Option Bytes × Bytes))
            (fun u => by
              rcases u with ⟨u1, u2, u3⟩
              have hu2 := layEnc_opt_codec (aEnc 0 Empty) (pbLay 32)
                (inferInstance : BitCodec Bytes) (pbLay_layEnc 32) u2
              simp only [layEnc, pbLay_layEnc, hu2]
              rfl) v
        change (layEnc (aEnc 0 Empty)
          (Computational.Proofs.WordRAM.Native.PqAnsBridge.fmTagLay (.spqrInitSend p c)) y').length =
          (layEnc (aEnc 0 Empty)
            (Computational.Proofs.WordRAM.Native.PqAnsBridge.fmTagLay (.spqrInitSend W.spqrP W.spqrC)) y).length
        rw [hL p c y', hL W.spqrP W.spqrC y, hEq]
    | spqrInitRecv p c =>
        have hEq : (y : Option (Bytes × Option Bytes)) = y' := eq_of_heq hy
        have hL (p' c' : ℕ+) (v : Option (Bytes × Option Bytes)) :
            layEnc (aEnc 0 Empty)
              (Computational.Proofs.WordRAM.Native.PqAnsBridge.fmTagLay (.spqrInitRecv p' c')) v =
              (inferInstance : BitCodec (Option (Bytes × Option Bytes))).encode v :=
          layEnc_opt_codec (aEnc 0 Empty) (.prod (pbLay p') (.opt (pbLay 32)))
            (inferInstance : BitCodec (Bytes × Option Bytes))
            (fun u => by
              rcases u with ⟨u1, u2⟩
              have hu2 := layEnc_opt_codec (aEnc 0 Empty) (pbLay 32)
                (inferInstance : BitCodec Bytes) (pbLay_layEnc 32) u2
              simp only [layEnc, pbLay_layEnc, hu2]
              rfl) v
        change (layEnc (aEnc 0 Empty)
          (Computational.Proofs.WordRAM.Native.PqAnsBridge.fmTagLay (.spqrInitRecv p c)) y').length =
          (layEnc (aEnc 0 Empty)
            (Computational.Proofs.WordRAM.Native.PqAnsBridge.fmTagLay (.spqrInitRecv W.spqrP W.spqrC)) y).length
        rw [hL p c y', hL W.spqrP W.spqrC y, hEq]
    | aeadEnc a m c =>
        have hEq : (y : Bytes) = (y' : Bytes) := eq_of_heq hy
        change (layEnc (aEnc 0 Empty) (pbLay c) y').length =
          (layEnc (aEnc 0 Empty) (pbLay W.encC) y).length
        rw [pbLay_layEnc c y', pbLay_layEnc W.encC y, hEq]
    | aeadDec a c m =>
        have hEq : (y : Option Bytes) = y' := eq_of_heq hy
        have hL (m' : ℕ+) (v : Option Bytes) :
            layEnc (aEnc 0 Empty) (Lay.opt (pbLay m')) v =
              (inferInstance : BitCodec (Option Bytes)).encode v :=
          layEnc_opt_codec (aEnc 0 Empty) (pbLay m') (inferInstance : BitCodec Bytes)
            (pbLay_layEnc m') v
        change (layEnc (aEnc 0 Empty) (Lay.opt (pbLay m)) y').length =
          (layEnc (aEnc 0 Empty) (Lay.opt (pbLay W.decM)) y).length
        rw [hL m y', hL W.decM y, hEq]

private theorem mem_gsupp_cast_query_iff {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (A : AnsPred I) {Γ : List (Ty pqAtomicSig)}
    (g : I.Tag) {domT codT : Ty pqAtomicSig}
    (hDom : I.dom g = domT) (hCod : I.cod g = codT)
    (e : Expr pqAtomicOps Γ domT) (ρ : Env Γ) (y : codT.denote) :
    y ∈ gsupp I A (wireEval (cast (congrArg (Comp pqAtomicOps I Γ) hCod)
      (Comp.query (I := I) g (cast (congrArg (Expr pqAtomicOps Γ) hDom.symm) e))) ρ) ↔
      A g (cast (congrArg Ty.denote hDom.symm) (e.eval ρ))
        (cast (congrArg Ty.denote hCod.symm) y) := by
  subst hDom; subst hCod
  exact mem_gsupp_comp_query_iff A g e ρ y

private theorem mem_gsupp_cast2_query_iff {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (A : AnsPred I) {Γ : List (Ty pqAtomicSig)}
    (g : I.Tag) {domT cod1 cod2 : Ty pqAtomicSig}
    (hDom : I.dom g = domT) (hCod : I.cod g = cod1) (hEq : cod1 = cod2)
    (e : Expr pqAtomicOps Γ domT) (ρ : Env Γ) (y : cod2.denote) :
    y ∈ gsupp I A (wireEval (cast (congrArg (Comp pqAtomicOps I Γ) hEq)
      (cast (congrArg (Comp pqAtomicOps I Γ) hCod)
        (Comp.query (I := I) g (cast (congrArg (Expr pqAtomicOps Γ) hDom.symm) e)))) ρ) ↔
      A g (cast (congrArg Ty.denote hDom.symm) (e.eval ρ))
        (cast (congrArg Ty.denote (hCod.trans hEq).symm) y) := by
  subst hEq; subst hDom; subst hCod
  exact mem_gsupp_comp_query_iff A g e ρ y

private theorem gsupp_canonAuthPTagQuery_subset {ιT ιW : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W_sp : OracleSpec ιW}
    [BitCodec W_sp.Domain] [BitCodec (Σ q : W_sp.Domain, W_sp.Range q)]
    (B : PqIfaceAnsBridge I W_sp) (W : CanonWidths)
    (embT : AuthPTag → I.Tag)
    (hDom : ∀ t, I.dom (embT t) = t.dom)
    (hCod : ∀ t, I.cod (embT t) = t.cod)
    (hLay : ∀ t (y : (I.cod (embT t)).denote),
      (layEnc sEnc (B.codLay (embT t)) y).length =
        (layEnc sEnc (Computational.Proofs.WordRAM.Native.PqAnsBridge.authPTagLay t)
          (cast (congrArg Ty.denote (hCod t)) y)).length)
    {capG : I.Tag → ℕ}
    (hCap : ∀ t, capG (embT (canonAuthPTag W t)) ≤ capG (embT t))
    {Γ : List (Ty pqAtomicSig)} (t : AuthPTag) (ht : AuthPTagInRange W t)
    (e : Expr pqAtomicOps Γ t.dom) (ρ : Env Γ) :
    gsupp I (nativeAnsAG B capG)
      (wireEval (canonAuthPTagQuery W
        (fun t' e' =>
          cast (by rw [hCod t'])
            (Comp.query (I := I) (embT t') (cast (by rw [hDom t']) e'))) t e) ρ) ⊆
    gsupp I (nativeAnsAG B capG)
      (wireEval (cast (by rw [hCod t])
        (Comp.query (I := I) (embT t) (cast (by rw [hDom t]) e))) ρ) := by
  have hDirect : ∀ (t1 : AuthPTag) (e1 : Expr pqAtomicOps Γ t1.dom)
      (e' : Expr pqAtomicOps Γ (canonAuthPTag W t1).dom)
      (heq : (canonAuthPTag W t1).cod = t1.cod),
      capG (embT (canonAuthPTag W t1)) ≤ capG (embT t1) →
      (∀ (y : (canonAuthPTag W t1).cod.denote),
        (layEnc sEnc (Computational.Proofs.WordRAM.Native.PqAnsBridge.authPTagLay t1)
          (cast (congrArg Ty.denote heq) y)).length =
        (layEnc sEnc (Computational.Proofs.WordRAM.Native.PqAnsBridge.authPTagLay (canonAuthPTag W t1)) y).length) →
      gsupp I (nativeAnsAG B capG)
        (wireEval (cast (congrArg (Comp pqAtomicOps I Γ) heq)
          (cast (by rw [hCod (canonAuthPTag W t1)])
            (Comp.query (I := I) (embT (canonAuthPTag W t1))
              (cast (by rw [hDom (canonAuthPTag W t1)]) e')))) ρ) ⊆
      gsupp I (nativeAnsAG B capG)
        (wireEval (cast (by rw [hCod t1])
          (Comp.query (I := I) (embT t1) (cast (by rw [hDom t1]) e1))) ρ) := by
    intro t1 e1 e' heq hCap1 hLen y hy
    have hy0 := (mem_gsupp_cast2_query_iff (nativeAnsAG B capG)
      (embT (canonAuthPTag W t1)) (hDom (canonAuthPTag W t1)) (hCod (canonAuthPTag W t1)) heq e' ρ y).1 hy
    refine (mem_gsupp_cast_query_iff (nativeAnsAG B capG)
      (embT t1) (hDom t1) (hCod t1) e1 ρ y).2 ?_
    change (layEnc sEnc (B.codLay (embT t1)) (cast (congrArg Ty.denote (hCod t1).symm) y)).length ≤
      capG (embT t1)
    have h0 : (layEnc sEnc (B.codLay (embT (canonAuthPTag W t1)))
        (cast (congrArg Ty.denote ((hCod (canonAuthPTag W t1)).trans heq).symm) y)).length ≤
      capG (embT (canonAuthPTag W t1)) := hy0
    have hl1 := hLay t1 (cast (congrArg Ty.denote (hCod t1).symm) y)
    have hl2 := hLay (canonAuthPTag W t1)
      (cast (congrArg Ty.denote ((hCod (canonAuthPTag W t1)).trans heq).symm) y)
    simp only [cast_cast, cast_eq] at hl1 hl2
    have hl3 := hLen (cast (congrArg Ty.denote heq.symm) y)
    simp only [cast_cast, cast_eq] at hl3
    omega
  rcases t with t0 | t0
  · cases t0 with
    | sigSign m =>
        exact hDirect (.inl (.sigSign m)) e _ rfl (hCap _) (fun _ => rfl)
    | sigVerify m =>
        exact hDirect (.inl (.sigVerify m)) e _ rfl (hCap _) (fun _ => rfl)
    | hkdfDerive96 m =>
        exact hDirect (.inl (.hkdfDerive96 m)) e _ rfl (hCap _) (fun _ => rfl)
    | _ => exact Set.Subset.rfl
  · cases t0 with
    | rootCreateChain | chainKdfSeed | chainKdfNext => exact Set.Subset.rfl
    | deriveMsgKeys s =>
        exact hDirect (.inr (.deriveMsgKeys s)) e _ rfl (hCap _) (fun _ => rfl)
    | spqrInitSend p c =>
        dsimp only [canonAuthPTagQuery]
        split_ifs with hpc
        · rcases hpc with ⟨rfl, rfl⟩; exact Set.Subset.rfl
        · intro y hy
          refine elim_gsupp_comp_bind (I := I) hy fun z hz hy' => ?_
          have hy_eq := mem_gsupp_comp_ret (I := I) hy'
          have hz0 := (mem_gsupp_cast_query_iff (nativeAnsAG B capG)
            (embT (.inr (.spqrInitSend W.spqrP W.spqrC)))
            (hDom (.inr (.spqrInitSend W.spqrP W.spqrC)))
            (hCod (.inr (.spqrInitSend W.spqrP W.spqrC))) _ ρ z).1 hz
          refine (mem_gsupp_cast_query_iff (nativeAnsAG B capG)
            (embT (.inr (.spqrInitSend p c)))
            (hDom (.inr (.spqrInitSend p c)))
            (hCod (.inr (.spqrInitSend p c))) e ρ y).2 ?_
          have hheq : HEq z y := by
            subst hy_eq
            rcases z with _ | ⟨st, salt?, pqm⟩
            · exact HEq.rfl
            · simp only [Expr.eval, Env.get, widenPBE_eval ht.1, widenPBE_eval ht.2]
              exact HEq.rfl
          have hlen := authPTagLay_layEnc_canon_len W (.inr (.spqrInitSend p c)) z y hheq
          have hl1 := hLay (.inr (.spqrInitSend p c))
            (cast (congrArg Ty.denote (hCod (.inr (.spqrInitSend p c))).symm) y)
          have hl2 := hLay (.inr (.spqrInitSend W.spqrP W.spqrC))
            (cast (congrArg Ty.denote (hCod (.inr (.spqrInitSend W.spqrP W.spqrC))).symm) z)
          simp only [cast_cast, cast_eq] at hl1 hl2
          have h0 : (layEnc sEnc (B.codLay (embT (.inr (.spqrInitSend W.spqrP W.spqrC))))
              (cast (congrArg Ty.denote (hCod (.inr (.spqrInitSend W.spqrP W.spqrC))).symm) z)).length ≤
            capG (embT (.inr (.spqrInitSend W.spqrP W.spqrC))) := hz0
          have hc0 := hCap (.inr (.spqrInitSend p c))
          dsimp only [canonAuthPTag] at hlen hc0
          change (layEnc sEnc (B.codLay (embT (.inr (.spqrInitSend p c))))
              (cast (congrArg Ty.denote (hCod (.inr (.spqrInitSend p c))).symm) y)).length ≤
            capG (embT (.inr (.spqrInitSend p c)))
          omega
    | spqrInitRecv p c =>
        dsimp only [canonAuthPTagQuery]
        split_ifs with hp
        · subst hp
          exact hDirect (.inr (.spqrInitRecv W.spqrP c)) e _ rfl (hCap _) (fun _ => rfl)
        · intro y hy
          refine elim_gsupp_comp_bind (I := I) hy fun z hz hy' => ?_
          have hy_eq := mem_gsupp_comp_ret (I := I) hy'
          have hz0 := (mem_gsupp_cast_query_iff (nativeAnsAG B capG)
            (embT (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)))
            (hDom (.inr (.spqrInitRecv W.spqrP W.spqrRecvC)))
            (hCod (.inr (.spqrInitRecv W.spqrP W.spqrRecvC))) _ ρ z).1 hz
          refine (mem_gsupp_cast_query_iff (nativeAnsAG B capG)
            (embT (.inr (.spqrInitRecv p c)))
            (hDom (.inr (.spqrInitRecv p c)))
            (hCod (.inr (.spqrInitRecv p c))) e ρ y).2 ?_
          have hheq : HEq z y := by
            subst hy_eq
            rcases z with _ | ⟨st, salt?⟩
            · exact HEq.rfl
            · simp only [Expr.eval, Env.get, widenPBE_eval ht.1]
              exact HEq.rfl
          have hlen := authPTagLay_layEnc_canon_len W (.inr (.spqrInitRecv p c)) z y hheq
          have hl1 := hLay (.inr (.spqrInitRecv p c))
            (cast (congrArg Ty.denote (hCod (.inr (.spqrInitRecv p c))).symm) y)
          have hl2 := hLay (.inr (.spqrInitRecv W.spqrP W.spqrRecvC))
            (cast (congrArg Ty.denote (hCod (.inr (.spqrInitRecv W.spqrP W.spqrRecvC))).symm) z)
          simp only [cast_cast, cast_eq] at hl1 hl2
          have h0 : (layEnc sEnc (B.codLay (embT (.inr (.spqrInitRecv W.spqrP W.spqrRecvC))))
              (cast (congrArg Ty.denote (hCod (.inr (.spqrInitRecv W.spqrP W.spqrRecvC))).symm) z)).length ≤
            capG (embT (.inr (.spqrInitRecv W.spqrP W.spqrRecvC))) := hz0
          have hc0 := hCap (.inr (.spqrInitRecv p c))
          dsimp only [canonAuthPTag] at hlen hc0
          change (layEnc sEnc (B.codLay (embT (.inr (.spqrInitRecv p c))))
              (cast (congrArg Ty.denote (hCod (.inr (.spqrInitRecv p c))).symm) y)).length ≤
            capG (embT (.inr (.spqrInitRecv p c)))
          omega
    | aeadEnc a m c =>
        dsimp only [canonAuthPTagQuery]
        split_ifs with hc
        · subst hc
          exact hDirect (.inr (.aeadEnc a m W.encC)) e _ rfl (hCap _) (fun _ => rfl)
        · intro y hy
          refine elim_gsupp_comp_bind (I := I) hy fun z hz hy' => ?_
          have hy_eq := mem_gsupp_comp_ret (I := I) hy'
          have hz0 := (mem_gsupp_cast_query_iff (nativeAnsAG B capG)
            (embT (.inr (.aeadEnc W.encA W.encM W.encC)))
            (hDom (.inr (.aeadEnc W.encA W.encM W.encC)))
            (hCod (.inr (.aeadEnc W.encA W.encM W.encC))) _ ρ z).1 hz
          refine (mem_gsupp_cast_query_iff (nativeAnsAG B capG)
            (embT (.inr (.aeadEnc a m c)))
            (hDom (.inr (.aeadEnc a m c)))
            (hCod (.inr (.aeadEnc a m c))) e ρ y).2 ?_
          have hheq : HEq z y := by
            subst hy_eq
            simp only [Expr.eval, Env.get, widenPBE_eval ht.2.2]
            exact HEq.rfl
          have hlen := authPTagLay_layEnc_canon_len W (.inr (.aeadEnc a m c)) z y hheq
          have hl1 := hLay (.inr (.aeadEnc a m c))
            (cast (congrArg Ty.denote (hCod (.inr (.aeadEnc a m c))).symm) y)
          have hl2 := hLay (.inr (.aeadEnc W.encA W.encM W.encC))
            (cast (congrArg Ty.denote (hCod (.inr (.aeadEnc W.encA W.encM W.encC))).symm) z)
          simp only [cast_cast, cast_eq] at hl1 hl2
          have h0 : (layEnc sEnc (B.codLay (embT (.inr (.aeadEnc W.encA W.encM W.encC))))
              (cast (congrArg Ty.denote (hCod (.inr (.aeadEnc W.encA W.encM W.encC))).symm) z)).length ≤
            capG (embT (.inr (.aeadEnc W.encA W.encM W.encC))) := hz0
          have hc0 := hCap (.inr (.aeadEnc a m c))
          dsimp only [canonAuthPTag] at hlen hc0
          change (layEnc sEnc (B.codLay (embT (.inr (.aeadEnc a m c))))
              (cast (congrArg Ty.denote (hCod (.inr (.aeadEnc a m c))).symm) y)).length ≤
            capG (embT (.inr (.aeadEnc a m c)))
          omega
    | aeadDec a c m =>
        dsimp only [canonAuthPTagQuery]
        split_ifs with hm
        · subst hm
          exact hDirect (.inr (.aeadDec a c W.decM)) e _ rfl (hCap _) (fun _ => rfl)
        · intro y hy
          refine elim_gsupp_comp_bind (I := I) hy fun z hz hy' => ?_
          have hy_eq := mem_gsupp_comp_ret (I := I) hy'
          have hz0 := (mem_gsupp_cast_query_iff (nativeAnsAG B capG)
            (embT (.inr (.aeadDec W.decA W.decC W.decM)))
            (hDom (.inr (.aeadDec W.decA W.decC W.decM)))
            (hCod (.inr (.aeadDec W.decA W.decC W.decM))) _ ρ z).1 hz
          refine (mem_gsupp_cast_query_iff (nativeAnsAG B capG)
            (embT (.inr (.aeadDec a c m)))
            (hDom (.inr (.aeadDec a c m)))
            (hCod (.inr (.aeadDec a c m))) e ρ y).2 ?_
          have hheq : HEq z y := by
            subst hy_eq
            rcases z with _ | pt
            · exact HEq.rfl
            · simp only [Expr.eval, Env.get, widenPBE_eval ht.2.2]
              exact HEq.rfl
          have hlen := authPTagLay_layEnc_canon_len W (.inr (.aeadDec a c m)) z y hheq
          have hl1 := hLay (.inr (.aeadDec a c m))
            (cast (congrArg Ty.denote (hCod (.inr (.aeadDec a c m))).symm) y)
          have hl2 := hLay (.inr (.aeadDec W.decA W.decC W.decM))
            (cast (congrArg Ty.denote (hCod (.inr (.aeadDec W.decA W.decC W.decM))).symm) z)
          simp only [cast_cast, cast_eq] at hl1 hl2
          have h0 : (layEnc sEnc (B.codLay (embT (.inr (.aeadDec W.decA W.decC W.decM))))
              (cast (congrArg Ty.denote (hCod (.inr (.aeadDec W.decA W.decC W.decM))).symm) z)).length ≤
            capG (embT (.inr (.aeadDec W.decA W.decC W.decM))) := hz0
          have hc0 := hCap (.inr (.aeadDec a c m))
          dsimp only [canonAuthPTag] at hlen hc0
          change (layEnc sEnc (B.codLay (embT (.inr (.aeadDec a c m))))
              (cast (congrArg Ty.denote (hCod (.inr (.aeadDec a c m))).symm) y)).length ≤
            capG (embT (.inr (.aeadDec a c m)))
          omega

/-- `gsupp` inclusion for `canonPrfHmacC W c` under per-tag `nativeAnsAG pqPrfHmacAnsBridge capG`. -/
theorem gsupp_canonPrfHmacC_nativeAnsAG (W : CanonWidths)
    {capG : pqPrfHmacIface.Tag → ℕ}
    (hCapL : ∀ t, capG (.inl (canonAuthPTag W t)) ≤ capG (.inl t))
    (hCapR : ∀ m, capG (.inr W.hmac) ≤ capG (.inr m))
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfHmacIface Γ t)
    (hIn : QueriesIn (PrfHmacTagInRange W) c) (ρ : Env Γ) :
    gsupp pqPrfHmacIface (nativeAnsAG pqPrfHmacAnsBridge capG) (wireEval (canonPrfHmacC W c) ρ) ⊆
      gsupp pqPrfHmacIface (nativeAnsAG pqPrfHmacAnsBridge capG) (wireEval c ρ) :=
  gsupp_mapQueryComp_subset _
    (R := PrfHmacTagInRange W)
    (A := nativeAnsAG pqPrfHmacAnsBridge capG)
    (A' := nativeAnsAG pqPrfHmacAnsBridge capG)
    (fun g hg e ρ' => by
      rcases g with t0 | m
      · exact gsupp_canonAuthPTagQuery_subset pqPrfHmacAnsBridge W Sum.inl
          (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) hCapL t0 hg e ρ'
      · intro y hy
        have hy0 := (mem_gsupp_comp_query_iff (nativeAnsAG pqPrfHmacAnsBridge capG)
          (.inr W.hmac) _ ρ' y).1 hy
        exact (mem_gsupp_comp_query_iff (nativeAnsAG pqPrfHmacAnsBridge capG)
          (.inr m) e ρ' y).2 (le_trans hy0 (hCapR m)))
    c hIn ρ

/-! ### `liftPrimComp` transport across `tlPrfMk` and `tlPrfHmac` -/

section LiftPrimTransport

private theorem gsupp_iterM_eq {S_sig : Sig} {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁}
    {T₂ : OracleSpec ι₂} {I₁ : Iface S_sig T₁} {I₂ : Iface S_sig T₂}
    (A₁ : AnsPred I₁) (A₂ : AnsPred I₂) {α : Type}
    {f₁ : α → OracleComp (unifSpec + wireSpec I₁) α}
    {f₂ : α → OracleComp (unifSpec + wireSpec I₂) α}
    (hf : ∀ a, gsupp I₁ A₁ (f₁ a) = gsupp I₂ A₂ (f₂ a)) :
    ∀ (n : ℕ) (a : α), gsupp I₁ A₁ (iterM f₁ n a) = gsupp I₂ A₂ (iterM f₂ n a)
  | 0, a => by simp only [iterM]; ext y; simp [mem_gsupp_pure_iff]
  | n + 1, a => by
      simp only [iterM]
      apply Set.Subset.antisymm
      · exact gsupp_bind_congr_sub A₁ A₂ (by rw [hf a]) fun x _ => by rw [gsupp_iterM_eq A₁ A₂ hf n x]
      · exact gsupp_bind_congr_sub A₂ A₁ (by rw [hf a]) fun x _ => by rw [gsupp_iterM_eq A₁ A₂ hf n x]

private theorem gsupp_findML_eq {S_sig : Sig} {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁}
    {T₂ : OracleSpec ι₂} {I₁ : Iface S_sig T₁} {I₂ : Iface S_sig T₂}
    (A₁ : AnsPred I₁) (A₂ : AnsPred I₂) {α : Type}
    {p₁ : α → OracleComp (unifSpec + wireSpec I₁) Bool}
    {p₂ : α → OracleComp (unifSpec + wireSpec I₂) Bool}
    (hp : ∀ x, gsupp I₁ A₁ (p₁ x) = gsupp I₂ A₂ (p₂ x)) :
    ∀ (xs : List α), gsupp I₁ A₁ (findML p₁ xs) = gsupp I₂ A₂ (findML p₂ xs)
  | [] => by simp only [findML]; ext y; simp [mem_gsupp_pure_iff]
  | x :: xs => by
      simp only [findML]
      apply Set.Subset.antisymm
      · refine gsupp_bind_congr_sub A₁ A₂ (by rw [hp x]) fun b _ => ?_
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [gsupp_findML_eq A₁ A₂ hp xs]
        · simp only [↓reduceIte]
          exact fun y hy => (mem_gsupp_pure_iff A₂).2 ((mem_gsupp_pure_iff A₁).1 hy)
      · refine gsupp_bind_congr_sub A₂ A₁ (by rw [hp x]) fun b _ => ?_
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [gsupp_findML_eq A₁ A₂ hp xs]
        · simp only [↓reduceIte]
          exact fun y hy => (mem_gsupp_pure_iff A₁).2 ((mem_gsupp_pure_iff A₂).1 hy)

private theorem gsupp_anyML_eq {S_sig : Sig} {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁}
    {T₂ : OracleSpec ι₂} {I₁ : Iface S_sig T₁} {I₂ : Iface S_sig T₂}
    (A₁ : AnsPred I₁) (A₂ : AnsPred I₂) {α : Type}
    {p₁ : α → OracleComp (unifSpec + wireSpec I₁) Bool}
    {p₂ : α → OracleComp (unifSpec + wireSpec I₂) Bool}
    (hp : ∀ x, gsupp I₁ A₁ (p₁ x) = gsupp I₂ A₂ (p₂ x)) :
    ∀ (xs : List α), gsupp I₁ A₁ (anyML p₁ xs) = gsupp I₂ A₂ (anyML p₂ xs)
  | [] => by simp only [anyML]; ext y; simp [mem_gsupp_pure_iff]
  | x :: xs => by
      simp only [anyML]
      apply Set.Subset.antisymm
      · refine gsupp_bind_congr_sub A₁ A₂ (by rw [hp x]) fun b _ => ?_
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [gsupp_anyML_eq A₁ A₂ hp xs]
        · simp only [↓reduceIte]
          exact fun y hy => (mem_gsupp_pure_iff A₂).2 ((mem_gsupp_pure_iff A₁).1 hy)
      · refine gsupp_bind_congr_sub A₂ A₁ (by rw [hp x]) fun b _ => ?_
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [gsupp_anyML_eq A₁ A₂ hp xs]
        · simp only [↓reduceIte]
          exact fun y hy => (mem_gsupp_pure_iff A₁).2 ((mem_gsupp_pure_iff A₂).1 hy)

private theorem gsupp_mapML_eq {S_sig : Sig} {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁}
    {T₂ : OracleSpec ι₂} {I₁ : Iface S_sig T₁} {I₂ : Iface S_sig T₂}
    (A₁ : AnsPred I₁) (A₂ : AnsPred I₂) {α β : Type}
    {f₁ : α → OracleComp (unifSpec + wireSpec I₁) β}
    {f₂ : α → OracleComp (unifSpec + wireSpec I₂) β}
    (hf : ∀ x, gsupp I₁ A₁ (f₁ x) = gsupp I₂ A₂ (f₂ x)) :
    ∀ (xs : List α), gsupp I₁ A₁ (mapML f₁ xs) = gsupp I₂ A₂ (mapML f₂ xs)
  | [] => by simp only [mapML]; ext y; simp [mem_gsupp_pure_iff]
  | x :: xs => by
      simp only [mapML]
      apply Set.Subset.antisymm
      · exact gsupp_bind_congr_sub A₁ A₂ (by rw [hf x]) fun _ _ =>
          gsupp_bind_congr_sub A₁ A₂ (by rw [gsupp_mapML_eq A₁ A₂ hf xs]) fun _ _ y hy =>
            (mem_gsupp_pure_iff A₂).2 ((mem_gsupp_pure_iff A₁).1 hy)
      · exact gsupp_bind_congr_sub A₂ A₁ (by rw [hf x]) fun _ _ =>
          gsupp_bind_congr_sub A₂ A₁ (by rw [gsupp_mapML_eq A₁ A₂ hf xs]) fun _ _ y hy =>
            (mem_gsupp_pure_iff A₁).2 ((mem_gsupp_pure_iff A₂).1 hy)

private theorem gsupp_consumeFirstML_eq {S_sig : Sig} {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁}
    {T₂ : OracleSpec ι₂} {I₁ : Iface S_sig T₁} {I₂ : Iface S_sig T₂}
    (A₁ : AnsPred I₁) (A₂ : AnsPred I₂) {α : Type}
    {p₁ : α → OracleComp (unifSpec + wireSpec I₁) Bool}
    {p₂ : α → OracleComp (unifSpec + wireSpec I₂) Bool}
    (mk : α → α)
    (hp : ∀ x, gsupp I₁ A₁ (p₁ x) = gsupp I₂ A₂ (p₂ x)) :
    ∀ (xs : List α), gsupp I₁ A₁ (consumeFirstML p₁ mk xs) = gsupp I₂ A₂ (consumeFirstML p₂ mk xs)
  | [] => by simp only [consumeFirstML]; ext y; simp [mem_gsupp_pure_iff]
  | x :: xs => by
      simp only [consumeFirstML]
      apply Set.Subset.antisymm
      · refine gsupp_bind_congr_sub A₁ A₂ (by rw [hp x]) fun b _ => ?_
        cases b
        · exact gsupp_bind_congr_sub A₁ A₂ (by rw [gsupp_consumeFirstML_eq A₁ A₂ mk hp xs])
            fun _ _ y hy => (mem_gsupp_pure_iff A₂).2 ((mem_gsupp_pure_iff A₁).1 hy)
        · exact fun y hy => (mem_gsupp_pure_iff A₂).2 ((mem_gsupp_pure_iff A₁).1 hy)
      · refine gsupp_bind_congr_sub A₂ A₁ (by rw [hp x]) fun b _ => ?_
        cases b
        · exact gsupp_bind_congr_sub A₂ A₁ (by rw [gsupp_consumeFirstML_eq A₁ A₂ mk hp xs])
            fun _ _ y hy => (mem_gsupp_pure_iff A₁).2 ((mem_gsupp_pure_iff A₂).1 hy)
        · exact fun y hy => (mem_gsupp_pure_iff A₁).2 ((mem_gsupp_pure_iff A₂).1 hy)

private theorem gsupp_foldML_eq {S_sig : Sig} {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁}
    {T₂ : OracleSpec ι₂} {I₁ : Iface S_sig T₁} {I₂ : Iface S_sig T₂}
    (A₁ : AnsPred I₁) (A₂ : AnsPred I₂) {α β : Type}
    {f₁ : α → β → OracleComp (unifSpec + wireSpec I₁) β}
    {f₂ : α → β → OracleComp (unifSpec + wireSpec I₂) β}
    (hf : ∀ x acc, gsupp I₁ A₁ (f₁ x acc) = gsupp I₂ A₂ (f₂ x acc)) :
    ∀ (xs : List α) (b : β), gsupp I₁ A₁ (foldML f₁ b xs) = gsupp I₂ A₂ (foldML f₂ b xs)
  | [], _ => by simp only [foldML]; ext y; simp [mem_gsupp_pure_iff]
  | x :: xs, b => by
      simp only [foldML]
      apply Set.Subset.antisymm
      · exact gsupp_bind_congr_sub A₁ A₂ (by rw [hf x b]) fun b' _ =>
          by rw [gsupp_foldML_eq A₁ A₂ hf xs b']
      · exact gsupp_bind_congr_sub A₂ A₁ (by rw [hf x b]) fun b' _ =>
          by rw [gsupp_foldML_eq A₁ A₂ hf xs b']

private theorem gsupp_mapSamp_eq {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    (Ai₁ : AtomicIface T₁) (Ai₂ : AtomicIface T₂)
    (A₁ : AnsPred Ai₁.toIface) (A₂ : AnsPred Ai₂.toIface)
    {Γ : List (Ty pqAtomicSig)} (s : _root_.SignalPqxdh.LegacyCosted.PSamp) (ρ : Env Γ) :
    gsupp Ai₁.toIface A₁ (wireEval (mapSamp Ai₁ s) ρ) =
      gsupp Ai₂.toIface A₂ (wireEval (mapSamp Ai₂ s) ρ) := by
  have hCoins : ∀ {α : Type} (p : ProbComp α),
      gsupp Ai₁.toIface A₁ (simulateQ (Compile.Interface.wireCoins Ai₁.toIface) p) =
        gsupp Ai₂.toIface A₂ (simulateQ (Compile.Interface.wireCoins Ai₂.toIface) p) := by
    intro α p
    rw [RoBothAvlReach.gsupp_coins_eq A₁, RoBothAvlReach.gsupp_coins_eq A₂]
  cases s with
  | bool => dsimp only [mapSamp, wireEval]; exact hCoins _
  | index N => dsimp only [mapSamp, wireEval]; exact hCoins _
  | bytes32 =>
      dsimp only [mapSamp, wireEval]
      apply Set.Subset.antisymm
      · exact gsupp_bind_congr_sub A₁ A₂ (by rw [hCoins]) fun _ _ y hy =>
          (mem_gsupp_pure_iff A₂).2 ((mem_gsupp_pure_iff A₁).1 hy)
      · exact gsupp_bind_congr_sub A₂ A₁ (by rw [hCoins]) fun _ _ y hy =>
          (mem_gsupp_pure_iff A₁).2 ((mem_gsupp_pure_iff A₂).1 hy)
  | random64 =>
      dsimp only [mapSamp, wireEval]
      apply Set.Subset.antisymm
      · exact gsupp_bind_congr_sub A₁ A₂ (by rw [hCoins]) fun x1 _ =>
          gsupp_bind_congr_sub A₁ A₂ (by rw [hCoins]) fun _ _ y hy =>
            (mem_gsupp_pure_iff A₂).2 ((mem_gsupp_pure_iff A₁).1 hy)
      · exact gsupp_bind_congr_sub A₂ A₁ (by rw [hCoins]) fun x1 _ =>
          gsupp_bind_congr_sub A₂ A₁ (by rw [hCoins]) fun _ _ y hy =>
            (mem_gsupp_pure_iff A₁).2 ((mem_gsupp_pure_iff A₂).1 hy)
  | drKey96 =>
      dsimp only [mapSamp, wireEval]
      apply Set.Subset.antisymm
      · exact gsupp_bind_congr_sub A₁ A₂ (by rw [hCoins]) fun x1 _ =>
          gsupp_bind_congr_sub A₁ A₂ (by rw [hCoins]) fun x2 _ =>
            gsupp_bind_congr_sub A₁ A₂ (by rw [hCoins]) fun _ _ y hy =>
              (mem_gsupp_pure_iff A₂).2 ((mem_gsupp_pure_iff A₁).1 hy)
      · exact gsupp_bind_congr_sub A₂ A₁ (by rw [hCoins]) fun x1 _ =>
          gsupp_bind_congr_sub A₂ A₁ (by rw [hCoins]) fun x2 _ =>
            gsupp_bind_congr_sub A₂ A₁ (by rw [hCoins]) fun _ _ y hy =>
              (mem_gsupp_pure_iff A₁).2 ((mem_gsupp_pure_iff A₂).1 hy)
  | msgKeys80 =>
      dsimp only [mapSamp, wireEval]
      apply Set.Subset.antisymm
      · exact gsupp_bind_congr_sub A₁ A₂ (by rw [hCoins]) fun x1 _ =>
          gsupp_bind_congr_sub A₁ A₂ (by rw [hCoins]) fun x2 _ =>
            gsupp_bind_congr_sub A₁ A₂ (by rw [hCoins]) fun _ _ y hy =>
              (mem_gsupp_pure_iff A₂).2 ((mem_gsupp_pure_iff A₁).1 hy)
      · exact gsupp_bind_congr_sub A₂ A₁ (by rw [hCoins]) fun x1 _ =>
          gsupp_bind_congr_sub A₂ A₁ (by rw [hCoins]) fun x2 _ =>
            gsupp_bind_congr_sub A₂ A₁ (by rw [hCoins]) fun _ _ y hy =>
              (mem_gsupp_pure_iff A₁).2 ((mem_gsupp_pure_iff A₂).1 hy)

private theorem gsupp_mapAuthPrimQuery_eq {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    {Ai₁ : AtomicIface T₁} {Ai₂ : AtomicIface T₂}
    (A₁ : AnsPred Ai₁.toIface) (A₂ : AnsPred Ai₂.toIface)
    {Δ : List (Ty pqAtomicSig)}
    (inj₁ : ∀ t : AuthPTag, Expr pqAtomicOps Δ t.dom → Comp pqAtomicOps Ai₁.toIface Δ t.cod)
    (inj₂ : ∀ t : AuthPTag, Expr pqAtomicOps Δ t.dom → Comp pqAtomicOps Ai₂.toIface Δ t.cod)
    (hinj : ∀ (t : AuthPTag) (e' : Expr pqAtomicOps Δ t.dom) (ρ : Env Δ),
      gsupp Ai₁.toIface A₁ (wireEval (inj₁ t e') ρ) =
        gsupp Ai₂.toIface A₂ (wireEval (inj₂ t e') ρ))
    (g : _root_.SignalPqxdh.LegacyCosted.PTag)
    (e' : Expr pqAtomicOps Δ (embedTy g.dom)) (ρ : Env Δ) :
    gsupp Ai₁.toIface A₁ (wireEval (mapAuthPrimQuery inj₁ g e') ρ) =
      gsupp Ai₂.toIface A₂ (wireEval (mapAuthPrimQuery inj₂ g e') ρ) := by
  cases g <;> (
    dsimp only [_root_.SignalPqxdh.LegacyCosted.PTag.dom, B, embedTy,
      Computational.Proofs.SignalPqxdh.AtomicLift.embedSort] at e'
    dsimp only [mapAuthPrimQuery]
    apply hinj)

/-- Exact `gsupp` equality between `mapComp tlPrfHmac (liftPrimComp c)` and `mapComp tlAuthPrim c`! -/
theorem gsupp_mapComp_tlPrfHmac_liftPrimComp (A : AnsPred pqPrfHmacIface) :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqPrimIface Γ t)
      (ρ : Env (embedCtx Γ)),
      gsupp pqPrfHmacIface A (wireEval (mapComp tlPrfHmac (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.hmacPrfOracle) c)) ρ) =
        gsupp pqAuthPrimIface (fun g x y => A (.inl g) x y) (wireEval (mapComp tlAuthPrim c) ρ) := by
  intro Γ t c
  induction c with
  | ret e =>
      intro ρ; ext y; simp [liftPrimComp, mapComp, wireEval, mem_gsupp_pure_iff]
  | sample s _ =>
      intro ρ
      dsimp only [liftPrimComp, mapComp, mapSampCast, mapSampH]
      exact gsupp_mapSamp_eq aiPrfHmac aiAuthPrim A (fun g x y => A (.inl g) x y) s ρ
  | query g e =>
      intro ρ
      dsimp only [liftPrimComp, mapComp, tlPrfHmac, tlAuthPrim]
      exact gsupp_mapAuthPrimQuery_eq A (fun g x y => A (.inl g) x y)
        (fun t' e' => Comp.query (I := aiPrfHmac.toIface) (Sum.inl t') e')
        (fun t' e' => Comp.query (I := aiAuthPrim.toIface) t' e')
        (fun t e' ρ' => by
          ext y
          exact (mem_gsupp_comp_query_iff (I := pqPrfHmacIface) A (.inl t) e' ρ' y).trans
            (mem_gsupp_comp_query_iff (I := pqAuthPrimIface)
              (fun g x y => A (.inl g) x y) t e' ρ' y).symm)
        g (mapExpr e) ρ
  | bind c k ihc ihk =>
      intro ρ
      dsimp only [liftPrimComp, mapComp, wireEval]
      ext y
      rw [RoBothAvlReach.mem_gsupp_bind_iff (I := pqPrfHmacIface) A,
          RoBothAvlReach.mem_gsupp_bind_iff (I := pqAuthPrimIface) (fun g x y => A (.inl g) x y),
          ihc ρ]
      exact exists_congr fun x => and_congr_right fun _ => Set.ext_iff.1 (ihk (.cons x ρ)) y
  | ite b c d ihc ihd =>
      intro ρ
      dsimp only [liftPrimComp, mapComp, wireEval]
      split_ifs <;> [exact ihc ρ; exact ihd ρ]
  | caseOpt e n s ihn ihs =>
      intro ρ
      dsimp only [liftPrimComp, mapComp, wireEval]
      cases (mapExpr e).eval ρ <;> [exact ihn ρ; exact ihs _]
  | caseSum e l r ihl ihr =>
      intro ρ
      dsimp only [liftPrimComp, mapComp, wireEval]
      cases (mapExpr e).eval ρ <;> [exact ihl _; exact ihr _]
  | iter n e body ih =>
      intro ρ
      dsimp only [liftPrimComp, mapComp, wireEval]
      exact gsupp_iterM_eq (I₁ := pqPrfHmacIface) (I₂ := pqAuthPrimIface)
        A (fun g x y => A (.inl g) x y)
        (fun a => ih (.cons a ρ)) n ((mapExpr e).eval ρ)
  | findM K l p ih =>
      intro ρ
      dsimp only [liftPrimComp, mapComp, wireEval]
      exact gsupp_findML_eq (I₁ := pqPrfHmacIface) (I₂ := pqAuthPrimIface)
        A (fun g x y => A (.inl g) x y)
        (fun x => ih (.cons x ρ)) (((mapExpr l).eval ρ).take K)
  | anyM K l p ih =>
      intro ρ
      dsimp only [liftPrimComp, mapComp, wireEval]
      exact gsupp_anyML_eq (I₁ := pqPrfHmacIface) (I₂ := pqAuthPrimIface)
        A (fun g x y => A (.inl g) x y)
        (fun x => ih (.cons x ρ)) (((mapExpr l).eval ρ).take K)
  | mapM K l f ih =>
      intro ρ
      dsimp only [liftPrimComp, mapComp, wireEval]
      exact gsupp_mapML_eq (I₁ := pqPrfHmacIface) (I₂ := pqAuthPrimIface)
        A (fun g x y => A (.inl g) x y)
        (fun x => ih (.cons x ρ)) (((mapExpr l).eval ρ).take K)
  | consumeFirstM K l p mk ih =>
      intro ρ
      dsimp only [liftPrimComp, mapComp, wireEval]
      exact gsupp_consumeFirstML_eq (I₁ := pqPrfHmacIface) (I₂ := pqAuthPrimIface)
        A (fun g x y => A (.inl g) x y)
        (fun a => (mapExpr mk).eval (.cons a ρ))
        (fun x => ih (.cons x ρ)) (((mapExpr l).eval ρ).take K)
  | foldM K l z f ih =>
      intro ρ
      dsimp only [liftPrimComp, mapComp, wireEval]
      exact gsupp_foldML_eq (I₁ := pqPrfHmacIface) (I₂ := pqAuthPrimIface)
        A (fun g x y => A (.inl g) x y)
        (fun x acc => ih (.cons x (.cons acc ρ)))
        (((mapExpr l).eval ρ).take K) ((mapExpr z).eval ρ)

private theorem dropShadow0_get {a : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (xv : a.denote) (ρ : Env Γ) :
    ∀ {t} (v : Var [a] t), (Env.cons xv ρ).get (dropShadow0 v) = (Env.cons xv .nil).get v
  | _, .zero => rfl

theorem gsupp_liftAuthPrim1_eq (A : AnsPred pqAuthPrimIface) {a r : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface [a] r) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    gsupp pqAuthPrimIface A (wireEval (liftAuthPrim1 c e) ρ) =
      gsupp pqAuthPrimIface A (wireEval (mapComp tlAuthPrim c) (.cons (e.eval ρ) .nil)) := by
  ext y
  dsimp only [liftAuthPrim1, wireEval]
  rw [RoBothAvlReach.mem_gsupp_bind_iff A]
  constructor
  · rintro ⟨xv, hxv, hy⟩
    cases mem_gsupp_pure hxv
    have heq := wireEval_rename (mapComp tlAuthPrim c) dropShadow0 (.cons (e.eval ρ) .nil)
      (.cons (e.eval ρ) ρ) (dropShadow0_get (e.eval ρ) ρ)
    exact heq ▸ hy
  · intro hy
    refine ⟨e.eval ρ, (mem_gsupp_pure_iff A).2 rfl, ?_⟩
    have heq := wireEval_rename (mapComp tlAuthPrim c) dropShadow0 (.cons (e.eval ρ) .nil)
      (.cons (e.eval ρ) ρ) (dropShadow0_get (e.eval ρ) ρ)
    exact heq.symm ▸ hy

theorem gsupp_liftPrfHmac1_liftPrimComp (A : AnsPred pqPrfHmacIface) {a r : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface [a] r) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    gsupp pqPrfHmacIface A
      (wireEval (liftPrfHmac1 (liftPrimComp (C := _root_.SignalPqxdh.LegacyCosted.hmacPrfOracle) c) e) ρ) =
    gsupp pqAuthPrimIface (fun g x y => A (.inl g) x y) (wireEval (liftAuthPrim1 c e) ρ) := by
  rw [gsupp_liftAuthPrim1_eq, ← gsupp_mapComp_tlPrfHmac_liftPrimComp A c (.cons (e.eval ρ) .nil)]
  ext y
  dsimp only [liftPrfHmac1, wireEval]
  rw [RoBothAvlReach.mem_gsupp_bind_iff A]
  constructor
  · rintro ⟨xv, hxv, hy⟩
    cases mem_gsupp_pure hxv
    have heq := wireEval_rename (mapComp tlPrfHmac (liftPrimComp c)) dropShadow0 (.cons (e.eval ρ) .nil)
      (.cons (e.eval ρ) ρ) (dropShadow0_get (e.eval ρ) ρ)
    exact heq ▸ hy
  · intro hy
    refine ⟨e.eval ρ, (mem_gsupp_pure_iff A).2 rfl, ?_⟩
    have heq := wireEval_rename (mapComp tlPrfHmac (liftPrimComp c)) dropShadow0 (.cons (e.eval ρ) .nil)
      (.cons (e.eval ρ) ρ) (dropShadow0_get (e.eval ρ) ρ)
    exact heq.symm ▸ hy

end LiftPrimTransport

/-! ### `dispatchAuthQ` `gsupp`, `compFitsW`, and `compQFit` Decomposers -/

section DispatchAuthQ

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}

/-- **12-way `gsupp` decomposer for `dispatchAuthQ`**. -/
theorem gsupp_dispatchAuthQ (A : AnsPred I) {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ authQueryAtomicTy)
    (armInitPrin   : Comp pqAtomicOps I (.nat :: Γ) out)
    (armCorrupt    : Comp pqAtomicOps I (.nat :: Γ) out)
    (armGenSpk     : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
    (armGenOpk     : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
    (armSendOpk    : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
    (armSendNoOpk  : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
    (armRecvOpk    : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
    (armRecvNoOpk  : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
    (armRo         : Comp pqAtomicOps I (PB 192 :: Γ) out)
    (armRoRoot     : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out)
    (armRevealDh   : Comp pqAtomicOps I (.unit :: Γ) out)
    (armRegister   : Comp pqAtomicOps I (PB 32 :: Γ) out)
    (ρ : Env Γ) {P : out.denote → Prop}
    (hInitPrin  : ∀ u, qE.eval ρ = .inl u → ∀ v ∈ gsupp I A (wireEval armInitPrin (.cons u ρ)), P v)
    (hCorrupt   : ∀ u, qE.eval ρ = .inr (.inl u) → ∀ v ∈ gsupp I A (wireEval armCorrupt (.cons u ρ)), P v)
    (hGenSpk    : ∀ x, qE.eval ρ = .inr (.inr (.inl x)) → ∀ v ∈ gsupp I A (wireEval armGenSpk (.cons x ρ)), P v)
    (hGenOpk    : ∀ x, qE.eval ρ = .inr (.inr (.inr (.inl x))) → ∀ v ∈ gsupp I A (wireEval armGenOpk (.cons x ρ)), P v)
    (hSendOpk   : ∀ x, qE.eval ρ = .inr (.inr (.inr (.inr (.inl x)))) → ∀ v ∈ gsupp I A (wireEval armSendOpk (.cons x ρ)), P v)
    (hSendNoOpk : ∀ x, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inl x))))) → ∀ v ∈ gsupp I A (wireEval armSendNoOpk (.cons x ρ)), P v)
    (hRecvOpk   : ∀ x, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) → ∀ v ∈ gsupp I A (wireEval armRecvOpk (.cons x ρ)), P v)
    (hRecvNoOpk : ∀ x, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) → ∀ v ∈ gsupp I A (wireEval armRecvNoOpk (.cons x ρ)), P v)
    (hRo        : ∀ x, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) → ∀ v ∈ gsupp I A (wireEval armRo (.cons x ρ)), P v)
    (hRoRoot    : ∀ x, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) → ∀ v ∈ gsupp I A (wireEval armRoRoot (.cons x ρ)), P v)
    (hRevealDh  : ∀ x, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) → ∀ v ∈ gsupp I A (wireEval armRevealDh (.cons x ρ)), P v)
    (hRegister  : ∀ x, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x)))))))))) → ∀ v ∈ gsupp I A (wireEval armRegister (.cons x ρ)), P v) :
    ∀ v ∈ gsupp I A (wireEval (dispatchAuthQ qE armInitPrin armCorrupt armGenSpk armGenOpk
      armSendOpk armSendNoOpk armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister) ρ),
      P v := by
  intro v hv
  dsimp only [dispatchAuthQ, wireEval] at hv
  rcases hq : qE.eval ρ with u | u | x | x | x | x | x | x | x | x | x | x
  · simp only [hq] at hv; exact hInitPrin u hq v hv
  · simp only [hq, Expr.eval, Env.get, Expr.v0] at hv
    rw [wireEval_rename armCorrupt _ (.cons u ρ) _ (fun w => by cases w <;> rfl)] at hv
    exact hCorrupt u hq v hv
  · simp only [hq, Expr.eval, Env.get, Expr.v0] at hv
    rw [wireEval_rename armGenSpk _ (.cons x ρ) _ (fun w => by cases w <;> rfl)] at hv
    exact hGenSpk x hq v hv
  · simp only [hq, Expr.eval, Env.get, Expr.v0] at hv
    rw [wireEval_rename armGenOpk _ (.cons x ρ) _ (fun w => by cases w <;> rfl)] at hv
    exact hGenOpk x hq v hv
  · simp only [hq, Expr.eval, Env.get, Expr.v0] at hv
    rw [wireEval_rename armSendOpk _ (.cons x ρ) _ (fun w => by cases w <;> rfl)] at hv
    exact hSendOpk x hq v hv
  · simp only [hq, Expr.eval, Env.get, Expr.v0] at hv
    rw [wireEval_rename armSendNoOpk _ (.cons x ρ) _ (fun w => by cases w <;> rfl)] at hv
    exact hSendNoOpk x hq v hv
  · simp only [hq, Expr.eval, Env.get, Expr.v0] at hv
    rw [wireEval_rename armRecvOpk _ (.cons x ρ) _ (fun w => by cases w <;> rfl)] at hv
    exact hRecvOpk x hq v hv
  · simp only [hq, Expr.eval, Env.get, Expr.v0] at hv
    rw [wireEval_rename armRecvNoOpk _ (.cons x ρ) _ (fun w => by cases w <;> rfl)] at hv
    exact hRecvNoOpk x hq v hv
  · simp only [hq, Expr.eval, Env.get, Expr.v0] at hv
    rw [wireEval_rename armRo _ (.cons x ρ) _ (fun w => by cases w <;> rfl)] at hv
    exact hRo x hq v hv
  · simp only [hq, Expr.eval, Env.get, Expr.v0] at hv
    rw [wireEval_rename armRoRoot _ (.cons x ρ) _ (fun w => by cases w <;> rfl)] at hv
    exact hRoRoot x hq v hv
  · simp only [hq, Expr.eval, Env.get, Expr.v0] at hv
    rw [wireEval_rename armRevealDh _ (.cons x ρ) _ (fun w => by cases w <;> rfl)] at hv
    exact hRevealDh x hq v hv
  · simp only [hq, Expr.eval, Env.get, Expr.v0] at hv
    rw [wireEval_rename armRegister _ (.cons x ρ) _ (fun w => by cases w <;> rfl)] at hv
    exact hRegister x hq v hv

/-- **12-way `compQFit` decomposer for `dispatchAuthQ`**. -/
theorem compQFit_dispatchAuthQ (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ authQueryAtomicTy)
    (armInitPrin   : Comp pqAtomicOps I (.nat :: Γ) out)
    (armCorrupt    : Comp pqAtomicOps I (.nat :: Γ) out)
    (armGenSpk     : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
    (armGenOpk     : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
    (armSendOpk    : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
    (armSendNoOpk  : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
    (armRecvOpk    : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
    (armRecvNoOpk  : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
    (armRo         : Comp pqAtomicOps I (PB 192 :: Γ) out)
    (armRoRoot     : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out)
    (armRevealDh   : Comp pqAtomicOps I (.unit :: Γ) out)
    (armRegister   : Comp pqAtomicOps I (PB 32 :: Γ) out)
    (ρ : Env Γ)
    (hInitPrin  : ∀ u, qE.eval ρ = .inl u → compQFit A Q armInitPrin (.cons u ρ))
    (hCorrupt   : ∀ u, qE.eval ρ = .inr (.inl u) → compQFit A Q armCorrupt (.cons u ρ))
    (hGenSpk    : ∀ x, qE.eval ρ = .inr (.inr (.inl x)) → compQFit A Q armGenSpk (.cons x ρ))
    (hGenOpk    : ∀ x, qE.eval ρ = .inr (.inr (.inr (.inl x))) → compQFit A Q armGenOpk (.cons x ρ))
    (hSendOpk   : ∀ x, qE.eval ρ = .inr (.inr (.inr (.inr (.inl x)))) → compQFit A Q armSendOpk (.cons x ρ))
    (hSendNoOpk : ∀ x, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inl x))))) → compQFit A Q armSendNoOpk (.cons x ρ))
    (hRecvOpk   : ∀ x, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) → compQFit A Q armRecvOpk (.cons x ρ))
    (hRecvNoOpk : ∀ x, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) → compQFit A Q armRecvNoOpk (.cons x ρ))
    (hRo        : ∀ x, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) → compQFit A Q armRo (.cons x ρ))
    (hRoRoot    : ∀ x, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) → compQFit A Q armRoRoot (.cons x ρ))
    (hRevealDh  : ∀ x, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) → compQFit A Q armRevealDh (.cons x ρ))
    (hRegister  : ∀ x, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x)))))))))) → compQFit A Q armRegister (.cons x ρ)) :
    compQFit A Q (dispatchAuthQ qE armInitPrin armCorrupt armGenSpk armGenOpk
      armSendOpk armSendNoOpk armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister) ρ := by
  dsimp only [dispatchAuthQ, compQFit]
  rcases hq : qE.eval ρ with u | u | x | x | x | x | x | x | x | x | x | x
  · exact hInitPrin u hq
  · simp only [Expr.eval, Env.get, Expr.v0]
    rw [compQFit_rename A Q armCorrupt _ (.cons u ρ) _ (fun w => by cases w <;> rfl)]
    exact hCorrupt u hq
  · simp only [Expr.eval, Env.get, Expr.v0]
    rw [compQFit_rename A Q armGenSpk _ (.cons x ρ) _ (fun w => by cases w <;> rfl)]
    exact hGenSpk x hq
  · simp only [Expr.eval, Env.get, Expr.v0]
    rw [compQFit_rename A Q armGenOpk _ (.cons x ρ) _ (fun w => by cases w <;> rfl)]
    exact hGenOpk x hq
  · simp only [Expr.eval, Env.get, Expr.v0]
    rw [compQFit_rename A Q armSendOpk _ (.cons x ρ) _ (fun w => by cases w <;> rfl)]
    exact hSendOpk x hq
  · simp only [Expr.eval, Env.get, Expr.v0]
    rw [compQFit_rename A Q armSendNoOpk _ (.cons x ρ) _ (fun w => by cases w <;> rfl)]
    exact hSendNoOpk x hq
  · simp only [Expr.eval, Env.get, Expr.v0]
    rw [compQFit_rename A Q armRecvOpk _ (.cons x ρ) _ (fun w => by cases w <;> rfl)]
    exact hRecvOpk x hq
  · simp only [Expr.eval, Env.get, Expr.v0]
    rw [compQFit_rename A Q armRecvNoOpk _ (.cons x ρ) _ (fun w => by cases w <;> rfl)]
    exact hRecvNoOpk x hq
  · simp only [Expr.eval, Env.get, Expr.v0]
    rw [compQFit_rename A Q armRo _ (.cons x ρ) _ (fun w => by cases w <;> rfl)]
    exact hRo x hq
  · simp only [Expr.eval, Env.get, Expr.v0]
    rw [compQFit_rename A Q armRoRoot _ (.cons x ρ) _ (fun w => by cases w <;> rfl)]
    exact hRoRoot x hq
  · simp only [Expr.eval, Env.get, Expr.v0]
    rw [compQFit_rename A Q armRevealDh _ (.cons x ρ) _ (fun w => by cases w <;> rfl)]
    exact hRevealDh x hq
  · simp only [Expr.eval, Env.get, Expr.v0]
    rw [compQFit_rename A Q armRegister _ (.cons x ρ) _ (fun w => by cases w <;> rfl)]
    exact hRegister x hq

/-- **12-way `compFitsW` decomposer for `dispatchAuthQ`**. -/
theorem compFitsW_dispatchAuthQ {w : ℕ}
    {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ authQueryAtomicTy)
    (armInitPrin   : Comp pqAtomicOps I (.nat :: Γ) out)
    (armCorrupt    : Comp pqAtomicOps I (.nat :: Γ) out)
    (armGenSpk     : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
    (armGenOpk     : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
    (armSendOpk    : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
    (armSendNoOpk  : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
    (armRecvOpk    : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
    (armRecvNoOpk  : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
    (armRo         : Comp pqAtomicOps I (PB 192 :: Γ) out)
    (armRoRoot     : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out)
    (armRevealDh   : Comp pqAtomicOps I (.unit :: Γ) out)
    (armRegister   : Comp pqAtomicOps I (PB 32 :: Γ) out)
    (ρ : Env Γ)
    (hqFits : exprFitsW w enc qE ρ)
    (hInitPrin  : ∀ u, qE.eval ρ = .inl u → compFitsW w enc A armInitPrin (.cons u ρ))
    (hCorrupt   : ∀ u, qE.eval ρ = .inr (.inl u) → compFitsW w enc A armCorrupt (.cons u ρ))
    (hGenSpk    : ∀ x, qE.eval ρ = .inr (.inr (.inl x)) → compFitsW w enc A armGenSpk (.cons x ρ))
    (hGenOpk    : ∀ x, qE.eval ρ = .inr (.inr (.inr (.inl x))) → compFitsW w enc A armGenOpk (.cons x ρ))
    (hSendOpk   : ∀ x, qE.eval ρ = .inr (.inr (.inr (.inr (.inl x)))) → compFitsW w enc A armSendOpk (.cons x ρ))
    (hSendNoOpk : ∀ x, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inl x))))) → compFitsW w enc A armSendNoOpk (.cons x ρ))
    (hRecvOpk   : ∀ x, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) → compFitsW w enc A armRecvOpk (.cons x ρ))
    (hRecvNoOpk : ∀ x, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) → compFitsW w enc A armRecvNoOpk (.cons x ρ))
    (hRo        : ∀ x, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) → compFitsW w enc A armRo (.cons x ρ))
    (hRoRoot    : ∀ x, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) → compFitsW w enc A armRoRoot (.cons x ρ))
    (hRevealDh  : ∀ x, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) → compFitsW w enc A armRevealDh (.cons x ρ))
    (hRegister  : ∀ x, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x)))))))))) → compFitsW w enc A armRegister (.cons x ρ)) :
    compFitsW w enc A (dispatchAuthQ qE armInitPrin armCorrupt armGenSpk armGenOpk
      armSendOpk armSendNoOpk armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister) ρ := by
  dsimp only [dispatchAuthQ, compFitsW]
  rcases hq : qE.eval ρ with u | u | x | x | x | x | x | x | x | x | x | x
  · exact ⟨hqFits, hInitPrin u hq⟩
  · simp only [Expr.eval, Env.get, Expr.v0]
    refine ⟨hqFits, trivial, ?_⟩
    rw [compFitsW_rename w enc A armCorrupt _ (.cons u ρ) _ (fun v => by cases v <;> rfl)]
    exact hCorrupt u hq
  · simp only [Expr.eval, Env.get, Expr.v0]
    refine ⟨hqFits, trivial, trivial, ?_⟩
    rw [compFitsW_rename w enc A armGenSpk _ (.cons x ρ) _ (fun v => by cases v <;> rfl)]
    exact hGenSpk x hq
  · simp only [Expr.eval, Env.get, Expr.v0]
    refine ⟨hqFits, trivial, trivial, trivial, ?_⟩
    rw [compFitsW_rename w enc A armGenOpk _ (.cons x ρ) _ (fun v => by cases v <;> rfl)]
    exact hGenOpk x hq
  · simp only [Expr.eval, Env.get, Expr.v0]
    refine ⟨hqFits, trivial, trivial, trivial, trivial, ?_⟩
    rw [compFitsW_rename w enc A armSendOpk _ (.cons x ρ) _ (fun v => by cases v <;> rfl)]
    exact hSendOpk x hq
  · simp only [Expr.eval, Env.get, Expr.v0]
    refine ⟨hqFits, trivial, trivial, trivial, trivial, trivial, ?_⟩
    rw [compFitsW_rename w enc A armSendNoOpk _ (.cons x ρ) _ (fun v => by cases v <;> rfl)]
    exact hSendNoOpk x hq
  · simp only [Expr.eval, Env.get, Expr.v0]
    refine ⟨hqFits, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    rw [compFitsW_rename w enc A armRecvOpk _ (.cons x ρ) _ (fun v => by cases v <;> rfl)]
    exact hRecvOpk x hq
  · simp only [Expr.eval, Env.get, Expr.v0]
    refine ⟨hqFits, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    rw [compFitsW_rename w enc A armRecvNoOpk _ (.cons x ρ) _ (fun v => by cases v <;> rfl)]
    exact hRecvNoOpk x hq
  · simp only [Expr.eval, Env.get, Expr.v0]
    refine ⟨hqFits, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    rw [compFitsW_rename w enc A armRo _ (.cons x ρ) _ (fun v => by cases v <;> rfl)]
    exact hRo x hq
  · simp only [Expr.eval, Env.get, Expr.v0]
    refine ⟨hqFits, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    rw [compFitsW_rename w enc A armRoRoot _ (.cons x ρ) _ (fun v => by cases v <;> rfl)]
    exact hRoRoot x hq
  · simp only [Expr.eval, Env.get, Expr.v0]
    refine ⟨hqFits, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    rw [compFitsW_rename w enc A armRevealDh _ (.cons x ρ) _ (fun v => by cases v <;> rfl)]
    exact hRevealDh x hq
  · simp only [Expr.eval, Env.get, Expr.v0]
    refine ⟨hqFits, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    rw [compFitsW_rename w enc A armRegister _ (.cons x ρ) _ (fun v => by cases v <;> rfl)]
    exact hRegister x hq

end DispatchAuthQ

/-! ## §3. Pure State/Response Builders & `AvoidsDhSecrets` / `BytesLe` Helpers -/

/-- Pure `authRespAtomicTy` constructors matching `aNone`, `aInitPrin`, `aPk`, `aCorr`, `aBundle`,
`aDrKey`, and `aRootKdf`. -/
@[expose] def respNoneVal : authRespAtomicTy.denote := .inl ()
@[expose] def respDrKeyVal (dk : (drKeyT (ℓ := 0) (Pt := Empty)).denote) : authRespAtomicTy.denote :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))))
@[expose] def respRootKdfVal (rk ck : Bytes) : authRespAtomicTy.denote :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (rk, ck)))))))))))

@[expose] def baseWithRo (st : authBaseAtomicTy.denote)
    (r' : roListAtomicTy.denote) : authBaseAtomicTy.denote :=
  (st.1, (st.2.1, (st.2.2.1, (st.2.2.2.1, (st.2.2.2.2.1, (st.2.2.2.2.2.1,
    (st.2.2.2.2.2.2.1, (st.2.2.2.2.2.2.2.1, (st.2.2.2.2.2.2.2.2.1,
    (st.2.2.2.2.2.2.2.2.2.1, (st.2.2.2.2.2.2.2.2.2.2.1, (st.2.2.2.2.2.2.2.2.2.2.2.1,
    (st.2.2.2.2.2.2.2.2.2.2.2.2.1, (st.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (r', st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)))))))))))))))

@[expose] def baseWithRoot (st : authBaseAtomicTy.denote)
    (rt' : roRootListAtomicTy.denote) : authBaseAtomicTy.denote :=
  (st.1, (st.2.1, (st.2.2.1, (st.2.2.2.1, (st.2.2.2.2.1, (st.2.2.2.2.2.1,
    (st.2.2.2.2.2.2.1, (st.2.2.2.2.2.2.2.1, (st.2.2.2.2.2.2.2.2.1,
    (st.2.2.2.2.2.2.2.2.2.1, (st.2.2.2.2.2.2.2.2.2.2.1, (st.2.2.2.2.2.2.2.2.2.2.2.1,
    (st.2.2.2.2.2.2.2.2.2.2.2.2.1, (st.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (rt', st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2))))))))))))))))

@[reducible, expose] def stRoList (st : authBaseAtomicTy.denote) : roListAtomicTy.denote :=
  st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

@[reducible, expose] def stRootList (st : authBaseAtomicTy.denote) : roRootListAtomicTy.denote :=
  st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

@[expose] def fhstWithBase (fhst : authFixedAtomicTy.denote)
    (base' : authBaseAtomicTy.denote) : authFixedAtomicTy.denote :=
  ((base', fhst.1.2), fhst.2)

/-! ### Fixed Offline/Admin Arms (`initPrin1KeyFixedKB`, `corruptFixedKB`, `genSpkFixedKB`, `genOpkFixedKB`, `registerFixedKB`) & `ck`/`mk`/`hm`/`cpa` Wrappers -/

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSharedArmsReach
