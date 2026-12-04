/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrXB  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscDynX
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineBytesLt
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.InlineWordOps
import Computational.Proofs.WordRAM.Compile.PqMFSampR
import Computational.Proofs.WordRAM.Compile.Templates.BytesLt
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqQuerySer
import Computational.Proofs.ReductionDsl.AtomicSizeHonest

/-!
# Sharp Bit-Linear `dynX` Foundation & AVL / `AuthHs` Helpers for `Auth.shcr` (`PqCanonAuthShcrDynX`)

Untrusted, proof-side only (`Computational/Proofs/`). Establishes the sharp bit-linear run-local
site weight table `pqAuthBitsSiteD w hw0 capG` on `(pqAuthEMF w, EC)` — using exact inline `opX`
weights (`6` on `copyOp`, `13` on `headOp lenOp`, `63 * min |a| |b| + 86` on `bytesLtOp`) and
`49 * |BitCodec.encode (pqAuthPrimAnsBridge.toQ g x)| + 68 * capG g + w + 14306` on queries —
together with:

1. **§1 (`CoreAlgebra`):** `dynX` algebra, `envReindex`/`compRename` invariance, `nativeAnsAG`
   byte-length extractors, `pqAuthEMF_opX_le_sharpOpX`, `exactX_le_bitsDynX_ec`, and `mapSamp`
   costs.
2. **§2 (`AvlShadow`):** `O(avlHeightCap cap)` `dynX` bounds for `avlSearchB192C`,
   `avlSearchPair32C`, `avlInsertAtPathC`, `roBaseShadowArmC`, `roRootBaseShadowArmC`, and
   `syncShcrShadowRespC` (completely independent of table key lengths via `min |a| |b|`).
3. **§3 (`LegacyLiftAndQueries` & `AuthHsHelpers`):** `ewL_*`, `dynX_trL_*`, all 14 `dynX_q_*` /
   `gsupp_q_*_len` lemmas, and modular `dynX` bounds for all `AuthHs` expressions and helpers.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynX

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits packBits wordsFor)
open _root_.ReductionDsl (AtomicPureOp Comp Env Expr Iface Ops PB PTag Sig TwoStageCostedReduction
  Ty Var bits pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes PrimQuery QueryBudget Setup authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag authCodec pqAuthPrimIface)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim compRename embedCtx embedTy embedVar
  exprRename liftRen mapComp mapExpr mapSamp tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
  (avlHeightCap avlInsertAtPathC avlSearchB192C avlSearchPair32C avlTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels roAvlTy roBothAvlTy roRootAvlTy roBaseShadowArmC roRootBaseShadowArmC
   syncRoBothC syncRoHeadB192C syncRoHeadPair32C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (dropShadow0 liftAuthPrim1 shcrBaseArmC shcrKindHandlePostC shcrKindHandlePreC shcrKindResumeC
   syncShcrShadowRespC)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (exprOpsB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX exactX_le_dynX)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthEMF_opTableOKSize_opB
  pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqDynSites (pqSz)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (exprCalls_of_exprOps redOps2B
  redOps2_of_redOps2B sitesOK_of_compOps)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (authPTagLay fmTagLay msgKeysLay pbLay_layEnc
  pqAuthPrimAnsBridge pqAuthPrimCodLay)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc bytes_encode_length pbLay ptagLay)
open Computational.Proofs.WordRAM.Native.PqQuerySer (fmTagIdx_encode_len_le ptagIdx_encode_len_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (ansBridgeReSamp canonAuthPrimC tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuShcrR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrNonStep (shcr_hw0)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrXB (canonAuShcrR2_pqAuthMFOpB pqAuthPrim_gsuppFiniteAllG pqECNatAuthPrimG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (AuthNatFuels authAnsCap
  canonAuShcrNatRC2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim)

local notation "exprWork" => Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork
local notation "loopX" => Computational.Proofs.WordRAM.Compile.ExprCompile.loopX
local notation "foldrX" => Computational.Proofs.WordRAM.Compile.ExprCompile.foldrX
local notation "workFoldrX" => Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX
local notation "B8" => _root_.ReductionDsl.B

abbrev ansG {w : Nat} (hw0 : 0 < w) (capG : AuthPTag → Nat) :
    AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) :=
  nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0)) capG

abbrev trShcr {w : Nat} (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    Comp pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) Γ t :=
  reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths c)

/-- Sharp per-operator `opX` upper bound for `pqAuthEMF w`:
- `bytesLtOp`: `63 * min |a| |b| + 86` (exact `InlineBytesLt.ltX` = `ltExtra`),
- `pbytesWiden`, `bytesWiden`, `pbytesToBytes`, `bytesToPbytes`: `6` (`InlineWordOps.copyOp`),
- `pbytesLen`, `bytesLen`: `13` (`InlineWordOps.headOp lenOp`),
- all other ops: `1377 * cost + 1377 * pqSz w`. -/
@[expose] def pqAuthSharpOpX (w : Nat) :
    (o : AtomicPureOp) → (pqAtomicOps.dom o).denote → Nat
  | .bytesLtOp _ _, (a, b) => 63 * min a.length b.length + 86
  | .pbytesWiden _ _, _ => 6
  | .bytesWiden _ _, _ => 6
  | .pbytesToBytes _, _ => 6
  | .bytesToPbytes _, _ => 6
  | .pbytesLen _, _ => 13
  | .bytesLen _, _ => 13
  | o, x => 1377 * pqAtomicOps.cost o + 1377 * pqSz w o x

/-- Bit-linear query extra-time weight matching `PqQuerySerG.pqECNatReSampG_queryX_bits_le`:
`49 * |BitCodec.encode (pqAuthPrimAnsBridge.toQ g x)| + 68 * capG g + w + 14306`. -/
@[expose] def pqAuthBitsQ (w : Nat) (capG : AuthPTag → Nat) (g : AuthPTag)
    (x : (pqAuthPrimIface.dom g).denote) : Nat :=
  49 * (BitCodec.encode (pqAuthPrimAnsBridge.toQ g x)).length + 68 * capG g + w + 14306

/-- Sharp bit-linear `SiteD` table on `reSampI pqAuthPrimIface (pqBaseSampFn w hw0)`. -/
@[expose] def pqAuthBitsSiteD (w : Nat) (hw0 : 0 < w) (capG : AuthPTag → Nat) :
    SiteD pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) where
  f := pqAuthSharpOpX w
  s _ _ := 6
  q := pqAuthBitsQ w capG

/-- Every operator in `pqAuthMFOpB` satisfies `(pqAuthEMF w).opX o x ≤ pqAuthSharpOpX w o x`. -/
theorem pqAuthEMF_opX_le_sharpOpX {w : Nat} (hw : 64 ≤ w) (o : AtomicPureOp)
    (ho : pqAuthMFOpB o = true) (x : (pqAtomicOps.dom o).denote) :
    (pqAuthEMF w).opX o x ≤ pqAuthSharpOpX w o x := by
  cases o with
  | bytesLtOp m n =>
      obtain ⟨a, b⟩ := x
      have h1 := (Computational.Proofs.WordRAM.Compile.Templates.BytesLt.ltIters_spec a b).2.1
      have h2 := (Computational.Proofs.WordRAM.Compile.Templates.BytesLt.ltIters_spec a b).2.2.1
      have heq : (pqAuthEMF w).opX (.bytesLtOp m n) (a, b) =
          63 * Computational.Proofs.WordRAM.Compile.Templates.BytesLt.ltIters a b + 23 := rfl
      rw [heq]; dsimp only [pqAuthSharpOpX]
      generalize Computational.Proofs.WordRAM.Compile.Templates.BytesLt.ltIters a b = K at h1 h2 ⊢
      omega
  | pbytesWiden m d => exact le_rfl
  | bytesWiden m d => exact le_rfl
  | pbytesToBytes m => exact le_rfl
  | bytesToPbytes m => exact le_rfl
  | pbytesLen m => exact le_rfl
  | bytesLen m => exact le_rfl
  | _ => exact pqAuthEMF_opTableOKSize_opB w hw _ ho x

/-- Generic `exactX ≤ dynX (pqAuthBitsSiteD w hw0 capG)` bridge for any `EC` whose sampler and
query extra-times satisfy `sampX ≤ 6` and `queryX ≤ pqAuthBitsQ w capG`. -/
theorem exactX_le_bitsDynX_ec {w : Nat} (hw : 64 ≤ w) (capG : AuthPTag → Nat)
    (EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w (shcr_hw0 hw))))
    (hs : ∀ s x, EC.sampX s x ≤ 6)
    (hq : ∀ g x, EC.queryX g x ≤ pqAuthBitsQ w capG g x)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w (shcr_hw0 hw))) Γ t)
    (hOps : CompOps (fun o => pqAuthMFOpB o = true) cm) (ρ : Env Γ) :
    exactX (ansG (shcr_hw0 hw) capG) (pqAuthEMF w) EC cm ρ ≤
      dynX (ansG (shcr_hw0 hw) capG) (pqAuthBitsSiteD w (shcr_hw0 hw) capG) cm ρ :=
  exactX_le_dynX (ansG (shcr_hw0 hw) capG) (pqAuthEMF w) EC
    (pqAuthBitsSiteD w (shcr_hw0 hw) capG)
    (pqAuthPrim_gsuppFiniteAllG (pqBaseSampFn w (shcr_hw0 hw)) capG)
    (fun e _ => ExprOps (fun o => pqAuthMFOpB o = true) e)
    (fun e ρ he => ExprCalls.imp
      (fun o v hP => pqAuthEMF_opX_le_sharpOpX hw o hP v) e ρ (exprCalls_of_exprOps e he ρ))
    (fun s _ e ρ _ => hs s (e.eval ρ))
    (fun g _ e ρ _ => hq g (e.eval ρ))
    cm ρ (sitesOK_of_compOps (ansG (shcr_hw0 hw) capG) cm hOps ρ)

/-! ## 1. Core `dynX` algebra, renaming, byte-length extraction, and atomic op/query bounds -/

section CoreAlgebra

theorem exprWork_eq_zero_of_opsB {S : Sig} {O : Ops S} (opX : (o : O.Op) → (O.dom o).denote → Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      exprOpsB (fun _ => false) e = true → ∀ ρ : Env Γ, exprWork opX e ρ = 0 :=
  AutoPqCanonMiscDynX.exprWork_eq_zero_of_opsB opX

section DynXReexports
variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {A : AnsPred I} {W : SiteD O I}

theorem dynX_bind_le {Γ : List (Ty S)} {a b : Ty S} {c : Comp O I Γ a} {k : Comp O I (a :: Γ) b} {ρ : Env Γ} {m n : Nat}
    (hc : dynX A W c ρ ≤ m) (hk : ∀ x ∈ gsupp I A (wireEval c ρ), dynX A W k (.cons x ρ) ≤ n) :
    dynX A W (.bind c k) ρ ≤ m + n := AutoPqCanonMiscDynX.dynX_bind_le hc hk

theorem dynX_bind_zero_tail {Γ : List (Ty S)} {a b : Ty S} {c : Comp O I Γ a} {k : Comp O I (a :: Γ) b} {ρ : Env Γ} {m : Nat}
    (hc : dynX A W c ρ ≤ m) (hk : ∀ x ∈ gsupp I A (wireEval c ρ), dynX A W k (.cons x ρ) ≤ 0) :
    dynX A W (.bind c k) ρ ≤ m := AutoPqCanonMiscDynX.dynX_bind_zero_tail hc hk

theorem dynX_bind_ret_le {Γ : List (Ty S)} {a b : Ty S} {e : Expr O Γ a} {k : Comp O I (a :: Γ) b} {ρ : Env Γ} {m n : Nat}
    (he : exprWork W.f e ρ ≤ m) (hk : dynX A W k (.cons (e.eval ρ) ρ) ≤ n) :
    dynX A W (.bind (.ret e) k) ρ ≤ m + n := AutoPqCanonMiscDynX.dynX_bind_ret_le he hk

theorem dynX_bind_ret_zero {Γ : List (Ty S)} {a b : Ty S} {e : Expr O Γ a} {k : Comp O I (a :: Γ) b} {ρ : Env Γ} {n : Nat}
    (he : exprWork W.f e ρ ≤ 0) (hk : dynX A W k (.cons (e.eval ρ) ρ) ≤ n) :
    dynX A W (.bind (.ret e) k) ρ ≤ n := AutoPqCanonMiscDynX.dynX_bind_ret_zero he hk

theorem dynX_ite_le {Γ : List (Ty S)} {t : Ty S} {b : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ} {m n : Nat}
    (hb : exprWork W.f b ρ ≤ m) (hc : b.eval ρ = true → dynX A W c ρ ≤ n) (hd : b.eval ρ = false → dynX A W d ρ ≤ n) :
    dynX A W (.ite b c d) ρ ≤ m + n := AutoPqCanonMiscDynX.dynX_ite_le hb hc hd

theorem dynX_caseOpt_le {Γ : List (Ty S)} {a t : Ty S} {e : Expr O Γ (.opt a)} {c : Comp O I Γ t}
    {k : Comp O I (a :: Γ) t} {ρ : Env Γ} {m n : Nat} (he : exprWork W.f e ρ ≤ m)
    (hn : e.eval ρ = none → dynX A W c ρ ≤ n) (hs : ∀ v, e.eval ρ = some v → dynX A W k (.cons v ρ) ≤ n) :
    dynX A W (.caseOpt e c k) ρ ≤ m + n := AutoPqCanonMiscDynX.dynX_caseOpt_le he hn hs

theorem dynX_caseSum_le {Γ : List (Ty S)} {a b t : Ty S} {e : Expr O Γ (.sum a b)}
    {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t} {ρ : Env Γ} {m n : Nat} (he : exprWork W.f e ρ ≤ m)
    (hl : ∀ v, e.eval ρ = .inl v → dynX A W l (.cons v ρ) ≤ n) (hr : ∀ v, e.eval ρ = .inr v → dynX A W r (.cons v ρ) ≤ n) :
    dynX A W (.caseSum e l r) ρ ≤ m + n := AutoPqCanonMiscDynX.dynX_caseSum_le he hl hr

theorem dynX_caseSum_zero {Γ : List (Ty S)} {a b t : Ty S} {e : Expr O Γ (.sum a b)}
    {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t} {ρ : Env Γ} {n : Nat} (he : exprWork W.f e ρ ≤ 0)
    (hl : ∀ v, e.eval ρ = .inl v → dynX A W l (.cons v ρ) ≤ n) (hr : ∀ v, e.eval ρ = .inr v → dynX A W r (.cons v ρ) ≤ n) :
    dynX A W (.caseSum e l r) ρ ≤ n := AutoPqCanonMiscDynX.dynX_caseSum_zero he hl hr

theorem dynX_findM_le {Γ : List (Ty S)} {a : Ty S} {K : Nat} {l : Expr O Γ (.list a)}
    {p : Comp O I (a :: Γ) .bool} {ρ : Env Γ} {m c : Nat} (hl : exprWork W.f l ρ ≤ m)
    (hp : ∀ x ∈ l.eval ρ, dynX A W p (.cons x ρ) ≤ c) :
    dynX A W (.findM K l p) ρ ≤ m + min K (l.eval ρ).length * c := AutoPqCanonMiscDynX.dynX_findM_le_min hl hp

end DynXReexports

/-! ### Bit-linear per-tag `pqAuthBitsSiteD.q` formulas -/

/-- Single-`PB` bit-linear query extra bound (`441 * L + 68 * cap + w + 14943`). -/
@[expose] def qBits1 (w L cap : Nat) : Nat := 441 * L + 68 * cap + w + 14943
/-- Pair-`PB` bit-linear query extra bound (`441 * (L₁ + L₂) + 68 * cap + w + 14992`). -/
@[expose] def qBits2 (w L₁ L₂ cap : Nat) : Nat := 441 * (L₁ + L₂) + 68 * cap + w + 14992
/-- Triple-`PB` bit-linear query extra bound (`441 * (L₁ + L₂ + L₃) + 68 * cap + w + 15041`). -/
@[expose] def qBits3 (w L₁ L₂ L₃ cap : Nat) : Nat := 441 * (L₁ + L₂ + L₃) + 68 * cap + w + 15041
/-- `deriveMsgKeys` bit-linear query extra bound (`441 * (L₁ + L₂) + 68 * cap + w + 15041`). -/
@[expose] def qBitsOpt2 (w L₁ L₂ cap : Nat) : Nat := 441 * (L₁ + L₂) + 68 * cap + w + 15041
/-- AEAD bit-linear query extra bound (`441 * (LmkSum + L₁ + L₂) + 68 * cap + w + 15139`). -/
@[expose] def qBitsAead (w LmkSum L₁ L₂ cap : Nat) : Nat := 441 * (LmkSum + L₁ + L₂) + 68 * cap + w + 15139

/-- Fixed `dynX` cost of `mapSamp aiAuthPrim .bytes32` (`6 + 1377 * 35 = 48201`). -/
@[expose] def sampBytes32Cost : Nat := 6 + 1377 * 35
/-- Fixed `dynX` cost of `mapSamp aiAuthPrim .random64` (`2 * 48201 + 1377 * (64 + 9) = 196923`). -/
@[expose] def sampRandom64Cost : Nat := 12 + 1377 * 143
/-- Fixed `dynX` cost of `mapSamp aiAuthPrim .drKey96` (`3 * (6 + 1377 * 35) = 144603`). -/
@[expose] def sampDrKey96Cost : Nat := 18 + 1377 * 105

private theorem encode_primTag_len_le : ∀ n : Nat, n ≤ 18 → (BitCodec.encode n).length ≤ 12 := by
  intro n hn; interval_cases n <;> simp [BitCodec.encode, _root_.MainSecurity.natToBits]

private theorem ioW_div32_mono {a b : Nat} (h : a ≤ b) : (a + 31) / 32 + 1 ≤ (b + 31) / 32 + 1 :=
  Nat.add_le_add_right (Nat.div_le_div_right (Nat.add_le_add_right h 31)) 1

private theorem bv256ToPbytes32_len (v : BitVec 256) : (pqAtomicOps.eval .bv256ToPbytes32 v).length = 32 := by
  change (_root_.SignalPqxdh.word256ToBytes v).length = 32; simp [_root_.SignalPqxdh.word256ToBytes]

section SiteBounds
variable {w : Nat} (hw0 : 0 < w) (capG : AuthPTag → Nat)
local notation "DS" => pqAuthBitsSiteD w hw0 capG

private theorem q1_le (g : AuthPTag) (x : (pqAuthPrimIface.dom g).denote) (idx : Nat) (hidx : idx ≤ 18)
    (bs : Bytes) {L : Nat} (hbs : bs.length ≤ L)
    (henc : BitCodec.encode (pqAuthPrimAnsBridge.toQ g x) = BitCodec.encode idx ++ BitCodec.encode bs) :
    (DS).q g x ≤ qBits1 w L (capG g) := by
  let _ := hw0; dsimp only [pqAuthBitsSiteD, pqAuthBitsQ, qBits1]
  rw [henc, List.length_append, bytes_encode_length]; have := encode_primTag_len_le idx hidx; omega

private theorem q2_le (g : AuthPTag) (x : (pqAuthPrimIface.dom g).denote) (idx : Nat) (hidx : idx ≤ 18)
    (b₁ b₂ : Bytes) {L₁ L₂ : Nat} (h₁ : b₁.length ≤ L₁) (h₂ : b₂.length ≤ L₂)
    (henc : BitCodec.encode (pqAuthPrimAnsBridge.toQ g x) = BitCodec.encode idx ++ BitCodec.encode b₁ ++ BitCodec.encode b₂) :
    (DS).q g x ≤ qBits2 w L₁ L₂ (capG g) := by
  let _ := hw0; dsimp only [pqAuthBitsSiteD, pqAuthBitsQ, qBits2]
  simp only [henc, List.length_append, bytes_encode_length]; have := encode_primTag_len_le idx hidx; omega

private theorem q3_le (g : AuthPTag) (x : (pqAuthPrimIface.dom g).denote) (idx : Nat) (hidx : idx ≤ 18)
    (b₁ b₂ b₃ : Bytes) {L₁ L₂ L₃ : Nat} (h₁ : b₁.length ≤ L₁) (h₂ : b₂.length ≤ L₂) (h₃ : b₃.length ≤ L₃)
    (henc : BitCodec.encode (pqAuthPrimAnsBridge.toQ g x) =
      BitCodec.encode idx ++ BitCodec.encode b₁ ++ BitCodec.encode b₂ ++ BitCodec.encode b₃) :
    (DS).q g x ≤ qBits3 w L₁ L₂ L₃ (capG g) := by
  let _ := hw0; dsimp only [pqAuthBitsSiteD, pqAuthBitsQ, qBits3]
  simp only [henc, List.length_append, bytes_encode_length]; have := encode_primTag_len_le idx hidx; omega

private theorem qDmk_le (s : ℕ+) (x : Bytes × Option Bytes) {L₁ L₂ : Nat}
    (h₁ : x.1.length ≤ L₁) (h₂ : ∀ b, x.2 = some b → b.length ≤ L₂) :
    (DS).q (.inr (.deriveMsgKeys s)) x ≤ qBitsOpt2 w L₁ L₂ (capG (.inr (.deriveMsgKeys s))) := by
  let _ := hw0; dsimp only [pqAuthBitsSiteD, pqAuthBitsQ, qBitsOpt2]
  have henc : BitCodec.encode (pqAuthPrimAnsBridge.toQ (.inr (.deriveMsgKeys s)) x) =
      BitCodec.encode (16 : Nat) ++ BitCodec.encode x.1 ++ BitCodec.encode x.2 := rfl
  simp only [henc, List.length_append, bytes_encode_length]
  have := encode_primTag_len_le 16 (by decide)
  cases hopt : x.2 with
  | none => have hn : (BitCodec.encode (none : Option Bytes)).length = 1 := rfl; rw [hn]; omega
  | some b =>
      have hs : (BitCodec.encode (some b : Option Bytes)).length = 9 * b.length + 2 := by
        change (true :: BitCodec.encode b).length = _; rw [List.length_cons, bytes_encode_length]
      have := h₂ b hopt; rw [hs]; omega

private theorem qAead_le (g : AuthPTag) (x : (pqAuthPrimIface.dom g).denote) (idx : Nat) (hidx : idx ≤ 18)
    (mk : Bytes × Bytes × Bytes) (b₁ b₂ : Bytes) {Lmk L₁ L₂ : Nat}
    (hmk : mk.1.length + mk.2.1.length + mk.2.2.length ≤ Lmk) (h₁ : b₁.length ≤ L₁) (h₂ : b₂.length ≤ L₂)
    (henc : BitCodec.encode (pqAuthPrimAnsBridge.toQ g x) =
      BitCodec.encode idx ++ (BitCodec.encode mk.1 ++ BitCodec.encode mk.2.1 ++ BitCodec.encode mk.2.2) ++
        BitCodec.encode b₁ ++ BitCodec.encode b₂) :
    (DS).q g x ≤ qBitsAead w Lmk L₁ L₂ (capG g) := by
  let _ := hw0; dsimp only [pqAuthBitsSiteD, pqAuthBitsQ, qBitsAead]
  simp only [henc, List.length_append, bytes_encode_length]; have := encode_primTag_len_le idx hidx; omega

theorem op_pbytesEq_le_left (m n : ℕ+) (a b : Bytes) (L : Nat) (ha : a.length ≤ L) :
    (DS).f (.pbytesEq m n) (a, b) ≤ 1377 * (m.val + n.val) + 1377 * (L / w + 1) :=
  Nat.add_le_add_left (Nat.mul_le_mul_left 1377 (Nat.add_le_add_right (Nat.div_le_div_right ((Nat.min_le_left _ _).trans ha)) 1)) _

theorem op_pbytesEq_le_right (m n : ℕ+) (a b : Bytes) (L : Nat) (hb : b.length ≤ L) :
    (DS).f (.pbytesEq m n) (a, b) ≤ 1377 * (m.val + n.val) + 1377 * (L / w + 1) :=
  Nat.add_le_add_left (Nat.mul_le_mul_left 1377 (Nat.add_le_add_right (Nat.div_le_div_right ((Nat.min_le_right _ _).trans hb)) 1)) _

private theorem op_bytesEq_le_left (m n : ℕ+) (a b : List (BitVec 8)) (L : Nat) (ha : a.length ≤ L) :
    (DS).f (.bytesEq m n) (a, b) ≤ 1377 * (m.val + n.val) + 1377 * (L / w + 1) :=
  Nat.add_le_add_left (Nat.mul_le_mul_left 1377 (Nat.add_le_add_right (Nat.div_le_div_right ((Nat.min_le_left _ _).trans ha)) 1)) _

private theorem op_bytesLtOp_le_left (m n : ℕ+) (a b : List (BitVec 8)) {L : Nat} (ha : a.length ≤ L) :
    (DS).f (.bytesLtOp m n) (a, b) ≤ 63 * L + 86 := by
  let _ := hw0; dsimp only [pqAuthBitsSiteD, pqAuthSharpOpX]; have := (Nat.min_le_left a.length b.length).trans ha; omega

private theorem op_pbytesCons_le (hd : UInt8) (m : ℕ+) (a : Bytes) {L : Nat} (ha : a.length ≤ L) :
    (DS).f (.pbytesCons hd m) a ≤ 1377 * (m.val + 1) + 1377 * ((L + 31) / 32 + (L + 32) / 32 + 2) := by
  let _ := hw0; have := ioW_div32_mono ha; have : (a.length + 1 + 31) / 32 ≤ (L + 32) / 32 := Nat.div_le_div_right (by omega)
  change 1377 * (m.val + 1) + 1377 * (((a.length + 31) / 32 + 1) + (((hd :: a).length + 31) / 32 + 1)) ≤ _
  simp only [List.length_cons]; omega

private theorem op_pbytesCat_le (m n : ℕ+) (a b : Bytes) {La Lb : Nat} (ha : a.length ≤ La) (hb : b.length ≤ Lb) :
    (DS).f (.pbytesCat m n) (a, b) ≤
      1377 * (m.val + n.val) + 1377 * ((La + 31) / 32 + (Lb + 31) / 32 + (La + Lb + 31) / 32 + 4) := by
  let _ := hw0; have := ioW_div32_mono ha; have := ioW_div32_mono hb
  have : (a.length + b.length + 31) / 32 ≤ (La + Lb + 31) / 32 := Nat.div_le_div_right (by omega)
  change 1377 * (m.val + n.val) + 1377 * ((1 + ((a.length + 31) / 32 + 1) + ((b.length + 31) / 32 + 1)) +
    (((a ++ b).length + 31) / 32 + 1)) ≤ _; simp only [List.length_append]; omega

private theorem op_pbytesLit_le (m : ℕ+) (v : Bytes) :
    (DS).f (.pbytesLit m v) () ≤ 1377 * (m.val + v.length) + 1377 * ((v.length + 31) / 32 + 2) := by
  let _ := hw0; change 1377 * (m.val + v.length) + 1377 * (1 + ((v.length + 31) / 32 + 1)) ≤ _; omega

theorem op_pbytesTakeK_le (n k : ℕ+) (a : Bytes) {L : Nat} (ha : a.length ≤ L) :
    (DS).f (.pbytesTakeK n k) a ≤ 1377 * (n.val + k.val) + 1377 * ((L + 31) / 32 + (k.val + 31) / 32 + 2) := by
  let _ := hw0; have := ioW_div32_mono ha; have := ioW_div32_mono (List.length_take_le k.val a)
  change 1377 * (n.val + k.val) + 1377 * (((a.length + 31) / 32 + 1) + (((a.take k.val).length + 31) / 32 + 1)) ≤ _; omega

private theorem op_pbVarint_le (k : Nat) {L : Nat} (hk : k ≤ L) :
    (DS).f .pbVarint k ≤ 1377 * 10 + 1377 * (bits L / 256 + (bits L + 32) / 32 + 2) := by
  let _ := hw0
  have hbits : bits k ≤ bits L := by unfold bits; have := Nat.log_mono_right (b := 2) hk; omega
  have hvlen : (_root_.SignalPqxdh.pbVarint k).length ≤ bits L + 1 :=
    (Computational.Proofs.ReductionDsl.AtomicSizeHonest.pbVarint_length_le_bits k).trans (by omega)
  have := Nat.div_le_div_right (c := 256) hbits
  have : ((_root_.SignalPqxdh.pbVarint k).length + 31) / 32 ≤ (bits L + 32) / 32 := Nat.div_le_div_right (by omega)
  change 1377 * 10 + 1377 * ((bits k / 256 + 1) + (((_root_.SignalPqxdh.pbVarint k).length + 31) / 32 + 1)) ≤ _; omega

theorem op_pu32OfNat_le (k : Nat) {Nb : Nat} (hk : bits k ≤ Nb) :
    (DS).f .pu32OfNat k ≤ 1377 + 1377 * (Nb / 256 + 2) := by
  let _ := hw0; have := Nat.div_le_div_right (c := 256) hk
  change 1377 * 1 + 1377 * ((bits k / 256 + 1) + 1) ≤ _; omega

private theorem op_pu32Eq_le (a b : UInt32) : (DS).f .pu32Eq (a, b) ≤ 1377 * 5 := by
  let _ := hw0; change 1377 * 1 + 1377 * ((1 + 1 + 1) + 1) ≤ _; omega

private theorem op_bv256ToPbytes32_le (v : BitVec 256) : (DS).f .bv256ToPbytes32 v ≤ 1377 * 35 := by
  let _ := hw0
  change 1377 * 32 + 1377 * (1 + ((pqAtomicOps.eval .bv256ToPbytes32 v).length + 31) / 32 + 1) ≤ _
  rw [bv256ToPbytes32_len v]

theorem dynX_sampleBytes32_le {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) :
    dynX (ansG hw0 capG) DS (trShcr hw0 (mapSamp aiAuthPrim .bytes32)) ρ ≤ sampBytes32Cost := by
  refine dynX_bind_le (m := 6) (n := 1377 * 35) (by change 0 + 6 ≤ 6; omega) fun v _ => ?_
  change 0 + (DS).f .bv256ToPbytes32 v ≤ 1377 * 35; rw [Nat.zero_add]; exact op_bv256ToPbytes32_le hw0 capG v

theorem gsupp_sampleBytes32_len {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) {b : Bytes}
    (hb : b ∈ gsupp _ (ansG hw0 capG) (wireEval (trShcr hw0 (mapSamp aiAuthPrim .bytes32)) ρ)) : b.length = 32 := by
  obtain ⟨v, _, hv⟩ := mem_gsupp_bind hb; cases mem_gsupp_pure hv; exact bv256ToPbytes32_len v

theorem dynX_sampleRandom64_le {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) :
    dynX (ansG hw0 capG) DS (trShcr hw0 (mapSamp aiAuthPrim .random64)) ρ ≤ sampRandom64Cost := by
  refine (dynX_bind_le (m := 6) (n := 6 + 1377 * 143) (by change 0 + 6 ≤ 6; omega) fun v1 _ =>
    dynX_bind_le (m := 6) (n := 1377 * 143) (by change 0 + 6 ≤ 6; omega) fun v2 _ => ?_).trans (by unfold sampRandom64Cost; omega)
  have h1 := op_bv256ToPbytes32_le hw0 capG v1; have h2 := op_bv256ToPbytes32_le hw0 capG v2
  have hcat := (op_pbytesCat_le hw0 capG 32 32 (pqAtomicOps.eval .bv256ToPbytes32 v1) (pqAtomicOps.eval .bv256ToPbytes32 v2)
    (La := 32) (Lb := 32) (bv256ToPbytes32_len v1).le (bv256ToPbytes32_len v2).le).trans (by norm_num : _ ≤ 1377 * 72)
  change (0 + (DS).f .bv256ToPbytes32 v1 + (0 + (DS).f .bv256ToPbytes32 v2)) +
    (DS).f (.pbytesCat 32 32) (pqAtomicOps.eval .bv256ToPbytes32 v1, pqAtomicOps.eval .bv256ToPbytes32 v2) ≤ 1377 * 143; omega

theorem gsupp_sampleRandom64_len {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) {b : Bytes}
    (hb : b ∈ gsupp _ (ansG hw0 capG) (wireEval (trShcr hw0 (mapSamp aiAuthPrim .random64)) ρ)) : b.length = 64 := by
  obtain ⟨v1, _, hb1⟩ := mem_gsupp_bind hb; obtain ⟨v2, _, hb2⟩ := mem_gsupp_bind hb1; cases mem_gsupp_pure hb2
  have hv1 := bv256ToPbytes32_len (v1 : BitVec 256); have hv2 := bv256ToPbytes32_len (v2 : BitVec 256)
  change (pqAtomicOps.eval .bv256ToPbytes32 (v1 : BitVec 256) ++ pqAtomicOps.eval .bv256ToPbytes32 (v2 : BitVec 256)).length = 64
  rw [List.length_append, hv1, hv2]

theorem dynX_sampleDrKey96_le {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) :
    dynX (ansG hw0 capG) DS (trShcr hw0 (mapSamp aiAuthPrim .drKey96)) ρ ≤ sampDrKey96Cost := by
  refine (dynX_bind_le (m := 6) (n := 12 + 1377 * 105) (by change 0 + 6 ≤ 6; omega) fun v1 _ =>
    (dynX_bind_le (m := 6) (n := 6 + 1377 * 105) (by change 0 + 6 ≤ 6; omega) fun v2 _ =>
      dynX_bind_le (m := 6) (n := 1377 * 105) (by change 0 + 6 ≤ 6; omega) fun v3 _ => ?_).trans (by omega)).trans
    (by unfold sampDrKey96Cost; omega)
  have := op_bv256ToPbytes32_le hw0 capG v1; have := op_bv256ToPbytes32_le hw0 capG v2; have := op_bv256ToPbytes32_le hw0 capG v3
  change (0 + (DS).f .bv256ToPbytes32 v1) + ((0 + (DS).f .bv256ToPbytes32 v2) + (0 + (DS).f .bv256ToPbytes32 v3)) ≤ 1377 * 105; omega

theorem gsupp_sampleDrKey96_len {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) {dk : Bytes × Bytes × Bytes}
    (hb : dk ∈ gsupp _ (ansG hw0 capG) (wireEval (trShcr hw0 (mapSamp aiAuthPrim .drKey96)) ρ)) :
    dk.1.length = 32 ∧ dk.2.1.length = 32 ∧ dk.2.2.length = 32 := by
  obtain ⟨v1, _, hb1⟩ := mem_gsupp_bind hb; obtain ⟨v2, _, hb2⟩ := mem_gsupp_bind hb1; obtain ⟨v3, _, hb3⟩ := mem_gsupp_bind hb2
  cases mem_gsupp_pure hb3; exact ⟨bv256ToPbytes32_len v1, bv256ToPbytes32_len v2, bv256ToPbytes32_len v3⟩

end SiteBounds

end CoreAlgebra

/-! ## 2. AVL shadow operations (`O(log K_cap)`) — `ro`, `roRoot`, and `syncShcrShadowRespC` -/

section AvlShadow

/-- Sharp upper bound for `avlSearchB192C cap tbl key` (depends ONLY on `lKey`). -/
@[expose] def avlSearch192Cost (w cap lKey : Nat) : Nat :=
  avlHeightCap cap * (63 * lKey + 86) + (1377 * 384 + 1377 * (lKey / w + 1))

/-- Sharp upper bound for `avlSearchPair32C cap tbl (k1, k2)` (depends ONLY on `lKey`). -/
@[expose] def avlSearchPair32Cost (w cap lKey : Nat) : Nat :=
  avlHeightCap cap * (2 * (63 * lKey + 86) + (1377 * 64 + 1377 * (lKey / w + 1))) +
    2 * (1377 * 64 + 1377 * (lKey / w + 1))

/-- Offline `.roQuery` arm (`roBaseShadowArmC`) `dynX` upper bound (`O(avlHeightCap cap)`). -/
@[expose] def roArmCost (w cap lKey : Nat) : Nat := 6 + avlSearch192Cost w cap lKey + sampDrKey96Cost
/-- Offline `.roRootQuery` arm (`roRootBaseShadowArmC`) `dynX` upper bound (`O(avlHeightCap cap)`). -/
@[expose] def roRootArmCost (w cap lKey : Nat) : Nat := 12 + avlSearchPair32Cost w cap lKey + 2 * sampBytes32Cost
/-- Post-step AVL shadow sync cost (`syncShcrShadowRespC` / `syncRoBothC`). -/
@[expose] def syncRoBothCost (w cap lRoKey lRootKey : Nat) : Nat :=
  (6 + avlSearch192Cost w cap lRoKey) + (12 + avlSearchPair32Cost w cap lRootKey)

section AvlBounds
variable {w : Nat} (hw0 : 0 < w) (capG : AuthPTag → Nat)
local notation "DS" => pqAuthBitsSiteD w hw0 capG
local notation "AG" => ansG hw0 capG

private theorem trShcr_avlInsert_eq (cap : Nat) {Γ : List (Ty pqAtomicSig)} {K V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy K V))
    (pathE : Expr pqAtomicOps Γ (.list _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlPathItemTy))
    (keyE : Expr pqAtomicOps Γ K) (valE : Expr pqAtomicOps Γ V) (ρ : Env Γ)
    (htbl : exprWork (DS).f tblE ρ = 0) (hpath : exprWork (DS).f pathE ρ = 0)
    (hkey : exprWork (DS).f keyE ρ = 0) (hval : exprWork (DS).f valE ρ = 0) :
    dynX AG DS (trShcr hw0 (avlInsertAtPathC cap tblE pathE keyE valE)) ρ = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold trShcr avlInsertAtPathC
  dsimp only [canonAuthPrimC, Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp, reSampC]
  refine dynX_bind_ret_zero (by change (exprWork _ tblE ρ + exprWork _ pathE ρ) + (exprWork _ keyE ρ + exprWork _ valE ρ) ≤ 0; rw [htbl, hpath, hkey, hval]) <|
    dynX_bind_ret_zero (exprWork_eq_zero_of_opsB _ _ rfl _).le <|
    dynX_bind_zero_tail ?_ (fun _ _ => by change exprWork _ _ _ ≤ 0; exact (exprWork_eq_zero_of_opsB _ _ rfl _).le)
  exact (AutoPqCanonMiscDynX.dynX_foldM_zero (exprWork_eq_zero_of_opsB _ _ rfl _)
    (exprWork_eq_zero_of_opsB _ _ rfl _) fun _ _ => by change exprWork _ _ _ = 0; exact exprWork_eq_zero_of_opsB _ _ rfl _).le

private theorem dynX_avlSearchB192C_le (cap : Nat) {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy (B8 192) V)) (keyE : Expr pqAtomicOps Γ (B8 192))
    (ρ : Env Γ) {lKey : Nat} (ht0 : exprWork (DS).f tblE ρ = 0) (hk0 : exprWork (DS).f keyE ρ = 0)
    (hkey : (keyE.eval ρ).length ≤ lKey) :
    dynX AG DS (trShcr hw0 (avlSearchB192C cap tblE keyE)) ρ ≤ avlSearch192Cost w cap lKey := by
  unfold trShcr avlSearchB192C avlSearch192Cost
  dsimp only [canonAuthPrimC, Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp, reSampC]
  refine dynX_bind_ret_zero (by change exprWork _ tblE ρ + exprWork _ keyE ρ ≤ 0; rw [ht0, hk0]) <| dynX_bind_le ?_ fun r _ => ?_
  · refine (AutoPqCanonMiscDynX.dynX_iter_le (m := 0) (c := 63 * lKey + 86) le_rfl fun _ _ st _ =>
      (dynX_ite_le (m := 0) (n := 63 * lKey + 86) le_rfl (fun _ => Nat.zero_le _) fun _ => ?_).trans (by omega)).trans (by omega)
    have hlt := op_bytesLtOp_le_left hw0 capG 192 192 (keyE.eval ρ) (((tblE.eval ρ).2.2.1 st.1).1) hkey
    change 0 + (0 + (DS).f (.bytesLtOp 192 192) (keyE.eval ρ, ((tblE.eval ρ).2.2.1 st.1).1) + max 0 0) ≤ _
    simpa [Nat.zero_add, Nat.add_zero] using hlt
  · have heq := op_bytesEq_le_left hw0 capG 192 192 (keyE.eval ρ) (((tblE.eval ρ).2.2.1 r.2.1).1) lKey hkey
    change 0 + max 0 (0 + ((0 + (DS).f (.bytesEq 192 192) (keyE.eval ρ, ((tblE.eval ρ).2.2.1 r.2.1).1)) + max 0 0)) ≤ _
    simpa [Nat.zero_add, Nat.add_zero] using heq

private theorem dynX_avlSearchPair32C_le (cap : Nat) {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy (.prod (B8 32) (B8 32)) V))
    (keyE : Expr pqAtomicOps Γ (.prod (B8 32) (B8 32))) (ρ : Env Γ) {lKey : Nat}
    (ht0 : exprWork (DS).f tblE ρ = 0) (hk0 : exprWork (DS).f keyE ρ = 0)
    (hkey1 : (keyE.eval ρ).1.length ≤ lKey) (hkey2 : (keyE.eval ρ).2.length ≤ lKey) :
    dynX AG DS (trShcr hw0 (avlSearchPair32C cap tblE keyE)) ρ ≤ avlSearchPair32Cost w cap lKey := by
  unfold trShcr avlSearchPair32C avlSearchPair32Cost
  dsimp only [canonAuthPrimC, Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp, reSampC]
  refine dynX_bind_ret_zero (by change exprWork _ tblE ρ + exprWork _ keyE ρ ≤ 0; rw [ht0, hk0]) <| dynX_bind_le ?_ fun r _ => ?_
  · refine (AutoPqCanonMiscDynX.dynX_iter_le (m := 0) (c := 2 * (63 * lKey + 86) + (1377 * 64 + 1377 * (lKey / w + 1)))
      le_rfl fun _ _ st _ => (dynX_ite_le (m := 0) (n := 2 * (63 * lKey + 86) + (1377 * 64 + 1377 * (lKey / w + 1)))
        le_rfl (fun _ => Nat.zero_le _) fun _ => ?_).trans (by omega)).trans (by omega)
    have hlt1 := op_bytesLtOp_le_left hw0 capG 32 32 (keyE.eval ρ).1 (((tblE.eval ρ).2.2.1 st.1).1.1) hkey1
    have heq1 := op_bytesEq_le_left hw0 capG 32 32 (keyE.eval ρ).1 (((tblE.eval ρ).2.2.1 st.1).1.1) lKey hkey1
    have hlt2 := op_bytesLtOp_le_left hw0 capG 32 32 (keyE.eval ρ).2 (((tblE.eval ρ).2.2.1 st.1).1.2) hkey2
    simp only [show ((32 : ℕ+) : Nat) = 32 from rfl] at heq1
    change 0 + (((0 + (DS).f (.bytesLtOp 32 32) ((keyE.eval ρ).1, ((tblE.eval ρ).2.2.1 st.1).1.1)) +
      max 0 ((0 + (DS).f (.bytesEq 32 32) ((keyE.eval ρ).1, ((tblE.eval ρ).2.2.1 st.1).1.1)) +
        (0 + (DS).f (.bytesLtOp 32 32) ((keyE.eval ρ).2, ((tblE.eval ρ).2.2.1 st.1).1.2)))) + max 0 0) ≤ _; omega
  · have heq1 := op_bytesEq_le_left hw0 capG 32 32 (keyE.eval ρ).1 (((tblE.eval ρ).2.2.1 r.2.1).1.1) lKey hkey1
    have heq2 := op_bytesEq_le_left hw0 capG 32 32 (keyE.eval ρ).2 (((tblE.eval ρ).2.2.1 r.2.1).1.2) lKey hkey2
    simp only [show ((32 : ℕ+) : Nat) = 32 from rfl] at heq1 heq2
    change 0 + max 0 (0 + (((0 + (DS).f (.bytesEq 32 32) ((keyE.eval ρ).1, ((tblE.eval ρ).2.2.1 r.2.1).1.1)) +
      (0 + (DS).f (.bytesEq 32 32) ((keyE.eval ρ).2, ((tblE.eval ρ).2.2.1 r.2.1).1.2))) + max 0 0)) ≤ _; omega

/-- **`roBaseShadowArmC` (`kind 1` offline `.roQuery`) `dynX` upper bound (`O(avlHeightCap cap)`).** -/
theorem dynX_roBaseShadowArmC_le (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authBaseShadowStTy)
    (secE : Expr pqAtomicOps Γ (PB 192)) (ρ : Env Γ) {lKey : Nat}
    (hs0 : exprWork (DS).f sE ρ = 0) (hsec0 : exprWork (DS).f secE ρ = 0) (hsec : (secE.eval ρ).length ≤ lKey) :
    dynX AG DS (trShcr hw0 (roBaseShadowArmC aiAuthPrim cap sE secE)) ρ ≤ roArmCost w cap lKey := by
  unfold roBaseShadowArmC roArmCost
  dsimp only [trShcr, canonAuthPrimC, Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp, reSampC]
  refine dynX_bind_ret_zero (by change exprWork _ sE ρ + exprWork _ secE ρ ≤ 0; rw [hs0, hsec0]) <|
    dynX_bind_zero_tail ?_ (fun _ _ => (exprWork_eq_zero_of_opsB _ _ rfl _).le)
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roShadowStepC
  dsimp only [Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp, reSampC]
  refine (dynX_bind_ret_le (m := 6) (n := avlSearch192Cost w cap lKey + sampDrKey96Cost)
    (by have hro0 : exprWork (DS).f (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.baseRoCacheE (.fst (.fst .v0)))
          (.cons ((sE.pair secE).eval ρ) ρ) = 0 := exprWork_eq_zero_of_opsB _ _ rfl _
        change exprWork _ _ _ + (0 + (0 + (0 + 6))) ≤ 6; rw [hro0]) ?_).trans (by omega)
  refine dynX_bind_le (dynX_avlSearchB192C_le hw0 capG cap (.fst (.snd .v0)) (.snd (.snd (.snd .v0))) _ rfl rfl
      (by change (CryptoVerification.E2E.ofU8 (secE.eval ρ)).length ≤ lKey; simpa [CryptoVerification.E2E.ofU8] using hsec)) fun _ _ =>
    (dynX_caseOpt_le (m := 0) (n := sampDrKey96Cost) le_rfl (fun _ =>
      dynX_bind_zero_tail (dynX_sampleDrKey96_le hw0 capG _) fun _ _ =>
        dynX_bind_zero_tail (trShcr_avlInsert_eq hw0 capG cap _ _ _ _ _ rfl rfl rfl rfl).le fun _ _ => by
          change exprWork _ _ _ ≤ 0; exact (exprWork_eq_zero_of_opsB _ _ rfl _).le) (fun _ _ => Nat.zero_le _)).trans (by omega)

/-- **`roRootBaseShadowArmC` (`kind 1` offline `.roRootQuery`) `dynX` upper bound (`O(avlHeightCap cap)`).** -/
theorem dynX_roRootBaseShadowArmC_le (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authBaseShadowStTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) (ρ : Env Γ) {lKey : Nat}
    (hs0 : exprWork (DS).f sE ρ = 0) (hinp0 : exprWork (DS).f inpE ρ = 0)
    (hk1 : (inpE.eval ρ).1.length ≤ lKey) (hk2 : (inpE.eval ρ).2.length ≤ lKey) :
    dynX AG DS (trShcr hw0 (roRootBaseShadowArmC aiAuthPrim cap sE inpE)) ρ ≤ roRootArmCost w cap lKey := by
  unfold roRootBaseShadowArmC roRootArmCost
  dsimp only [trShcr, canonAuthPrimC, Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp, reSampC]
  refine dynX_bind_ret_zero (by change exprWork _ sE ρ + exprWork _ inpE ρ ≤ 0; rw [hs0, hinp0]) <|
    dynX_bind_zero_tail ?_ (fun _ _ => (exprWork_eq_zero_of_opsB _ _ rfl _).le)
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roRootShadowStepC
  dsimp only [Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp, reSampC]
  refine (dynX_bind_ret_le (m := 12) (n := avlSearchPair32Cost w cap lKey + 2 * sampBytes32Cost)
    (by have hrt0 : exprWork (DS).f (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.baseRootRoCacheE (.fst (.fst .v0)))
          (.cons ((sE.pair inpE).eval ρ) ρ) = 0 := exprWork_eq_zero_of_opsB _ _ rfl _
        change exprWork _ _ _ + (0 + (0 + (0 + ((0 + 6) + (0 + 6))))) ≤ 12; rw [hrt0]) ?_).trans (by omega)
  refine dynX_bind_le (dynX_avlSearchPair32C_le hw0 capG cap (.fst (.snd .v0)) (.snd (.snd (.snd .v0))) _ rfl rfl
      (by change (CryptoVerification.E2E.ofU8 (inpE.eval ρ).1).length ≤ lKey; simpa [CryptoVerification.E2E.ofU8] using hk1)
      (by change (CryptoVerification.E2E.ofU8 (inpE.eval ρ).2).length ≤ lKey; simpa [CryptoVerification.E2E.ofU8] using hk2)) fun _ _ =>
    (dynX_caseOpt_le (m := 0) (n := 2 * sampBytes32Cost) le_rfl (fun _ =>
      dynX_bind_zero_tail
        ((dynX_bind_le (dynX_sampleBytes32_le hw0 capG _) fun _ _ =>
          dynX_bind_zero_tail (dynX_sampleBytes32_le hw0 capG _) fun _ _ => by
            change exprWork _ _ _ ≤ 0; exact (exprWork_eq_zero_of_opsB _ _ rfl _).le).trans (by omega))
        fun _ _ => dynX_bind_zero_tail (trShcr_avlInsert_eq hw0 capG cap _ _ _ _ _ rfl rfl rfl rfl).le fun _ _ => by
          change exprWork _ _ _ ≤ 0; exact (exprWork_eq_zero_of_opsB _ _ rfl _).le) (fun _ _ => Nat.zero_le _)).trans (by omega)

private theorem dynX_syncRoHeadB192C_le (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roListAtomicTy)
    (tblE : Expr pqAtomicOps Γ roAvlTy) (ρ : Env Γ) {lKey : Nat}
    (hr0 : exprWork (DS).f roListE ρ = 0) (ht0 : exprWork (DS).f tblE ρ = 0)
    (hhead : ∀ hd, (roListE.eval ρ).head? = some hd → hd.1.length ≤ lKey) :
    dynX AG DS (trShcr hw0 (syncRoHeadB192C cap roListE tblE)) ρ ≤ 6 + avlSearch192Cost w cap lKey := by
  unfold syncRoHeadB192C
  dsimp only [trShcr, canonAuthPrimC, Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp, reSampC]
  refine dynX_bind_ret_zero (by change exprWork _ roListE ρ + exprWork _ tblE ρ ≤ 0; rw [hr0, ht0]) <|
    (dynX_caseOpt_le (m := 0) (n := 6 + avlSearch192Cost w cap lKey) (exprWork_eq_zero_of_opsB _ _ rfl _).le (fun _ => Nat.zero_le _) fun hd hhd => ?_).trans (by omega)
  rw [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.listHeadOptE_eval] at hhd
  refine dynX_bind_ret_le (m := 6) (n := avlSearch192Cost w cap lKey) (by change 0 + (0 + 6 + 0) ≤ 6; omega) <|
    dynX_bind_zero_tail (dynX_avlSearchB192C_le hw0 capG cap (.fst .v0) (.fst (.snd .v0)) _ rfl rfl
      (by change (CryptoVerification.E2E.ofU8 hd.1).length ≤ lKey; simpa [CryptoVerification.E2E.ofU8] using hhead hd hhd))
      fun _ _ => (dynX_caseOpt_le (m := 0) (n := 0) le_rfl (fun _ => (trShcr_avlInsert_eq hw0 capG cap _ _ _ _ _ rfl rfl rfl rfl).le)
        (fun _ _ => Nat.zero_le _)).trans (by omega)

private theorem dynX_syncRoHeadPair32C_le (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    (rootListE : Expr pqAtomicOps Γ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roRootListAtomicTy)
    (tblE : Expr pqAtomicOps Γ roRootAvlTy) (ρ : Env Γ) {lKey : Nat}
    (hr0 : exprWork (DS).f rootListE ρ = 0) (ht0 : exprWork (DS).f tblE ρ = 0)
    (hhead : ∀ hd, (rootListE.eval ρ).head? = some hd → hd.1.1.length ≤ lKey ∧ hd.1.2.length ≤ lKey) :
    dynX AG DS (trShcr hw0 (syncRoHeadPair32C cap rootListE tblE)) ρ ≤ 12 + avlSearchPair32Cost w cap lKey := by
  unfold syncRoHeadPair32C
  dsimp only [trShcr, canonAuthPrimC, Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp, reSampC]
  refine dynX_bind_ret_zero (by change exprWork _ rootListE ρ + exprWork _ tblE ρ ≤ 0; rw [hr0, ht0]) <|
    (dynX_caseOpt_le (m := 0) (n := 12 + avlSearchPair32Cost w cap lKey) (exprWork_eq_zero_of_opsB _ _ rfl _).le (fun _ => Nat.zero_le _) fun hd hhd => ?_).trans (by omega)
  rw [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.listHeadOptE_eval] at hhd
  obtain ⟨hl1, hl2⟩ := hhead hd hhd
  refine dynX_bind_ret_le (m := 12) (n := avlSearchPair32Cost w cap lKey) (by change 0 + (((0 + 6) + (0 + 6)) + 0) ≤ 12; omega) <|
    dynX_bind_zero_tail (dynX_avlSearchPair32C_le hw0 capG cap (.fst .v0) (.fst (.snd .v0)) _ rfl rfl
      (by change (CryptoVerification.E2E.ofU8 hd.1.1).length ≤ lKey; simpa [CryptoVerification.E2E.ofU8] using hl1)
      (by change (CryptoVerification.E2E.ofU8 hd.1.2).length ≤ lKey; simpa [CryptoVerification.E2E.ofU8] using hl2))
      fun _ _ => (dynX_caseOpt_le (m := 0) (n := 0) le_rfl (fun _ => (trShcr_avlInsert_eq hw0 capG cap _ _ _ _ _ rfl rfl rfl rfl).le)
        (fun _ _ => Nat.zero_le _)).trans (by omega)

/-- **`syncShcrShadowRespC` post-step AVL sync `dynX` upper bound (`O(avlHeightCap cap)`).** -/
theorem dynX_syncShcrShadowRespC_le (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    (scsE : Expr pqAtomicOps Γ (.prod Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRespAtomicTy
      (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrStTy)))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ) {lRoKey lRootKey : Nat}
    (hs0 : exprWork (DS).f scsE ρ = 0) (hr0 : exprWork (DS).f roBothE ρ = 0)
    (hRoHd : ∀ hd, (scsE.eval ρ).2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.head? = some hd → hd.1.length ≤ lRoKey)
    (hRootHd : ∀ hd, (scsE.eval ρ).2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.head? = some hd →
      hd.1.1.length ≤ lRootKey ∧ hd.1.2.length ≤ lRootKey) :
    dynX AG DS (trShcr hw0 (syncShcrShadowRespC cap scsE roBothE)) ρ ≤ syncRoBothCost w cap lRoKey lRootKey := by
  unfold syncShcrShadowRespC syncRoBothC syncRoBothCost
  dsimp only [trShcr, canonAuthPrimC, Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp, reSampC]
  refine dynX_bind_ret_zero (by change exprWork _ scsE ρ + exprWork _ roBothE ρ ≤ 0; rw [hs0, hr0]) <|
    dynX_bind_zero_tail (dynX_bind_ret_zero (exprWork_eq_zero_of_opsB _ _ rfl _).le <|
      dynX_bind_le (dynX_syncRoHeadB192C_le hw0 capG cap (.fst .v0) (.fst (.snd (.snd .v0))) _ rfl rfl hRoHd) fun _ _ =>
        dynX_bind_zero_tail (dynX_syncRoHeadPair32C_le hw0 capG cap (.fst (.snd .v1)) (.snd (.snd (.snd .v1))) _ rfl rfl hRootHd)
          fun _ _ => (exprWork_eq_zero_of_opsB _ _ rfl _).le)
      fun _ _ => (exprWork_eq_zero_of_opsB _ _ rfl _).le

end AvlBounds

end AvlShadow

/-! ## 3. Generic `mapExpr` / `mapComp tlAuthPrim` work & query bounds -/

section LegacyLiftAndQueries

abbrev lSig : Sig := _root_.SignalPqxdh.LegacyCosted.pqSig
abbrev lOps : Ops lSig := _root_.SignalPqxdh.LegacyCosted.pqxdhOps
abbrev lIface := _root_.SignalPqxdh.LegacyCosted.pqPrimIface

/-- Shorthand for compiling a legacy `pqxdhOps`/`pqPrimIface` computation into the canonicalized
resampled `Auth` interface `reSampI pqAuthPrimIface (pqBaseSampFn w hw0)`. -/
abbrev trL {w : Nat} (hw0 : 0 < w) {Γ : List (Ty lSig)} {t : Ty lSig}
    (c : Comp lOps lIface Γ t) :
    Comp pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) (embedCtx Γ) (embedTy t) :=
  trShcr hw0 (mapComp tlAuthPrim c)

/-- Shorthand for dynamic expression work of a lifted `pqxdhOps` expression. -/
abbrev ewL {w : Nat} (hw0 : 0 < w) (capG : AuthPTag → Nat)
    {Γ : List (Ty lSig)} {t : Ty lSig} (e : Expr lOps Γ t) (ρ : Env (embedCtx Γ)) : Nat :=
  exprWork (pqAuthBitsSiteD w hw0 capG).f (mapExpr e) ρ

@[expose] def pbytesWidenCost : Nat := 6
@[expose] def pbytesConsCost (m L : Nat) : Nat := 1377 * (m + 1) + 1377 * ((L + 31) / 32 + (L + 32) / 32 + 2)
@[expose] def pbytesCatCost (m n La Lb : Nat) : Nat :=
  1377 * (m + n) + 1377 * ((La + 31) / 32 + (Lb + 31) / 32 + (La + Lb + 31) / 32 + 4)
@[expose] def pbytesEqCost (w m n L : Nat) : Nat := 1377 * (m + n) + 1377 * (L / w + 1)
@[expose] def pbytesLenCost : Nat := 13
@[expose] def pbVarintCost (L : Nat) : Nat := 1377 * 10 + 1377 * (bits L / 256 + (bits L + 32) / 32 + 2)
@[expose] def pbytesLitCost (m vlen : Nat) : Nat := 1377 * (m + vlen) + 1377 * ((vlen + 31) / 32 + 2)
@[expose] def pu32OfNatCost (Nb : Nat) : Nat := 1377 + 1377 * (Nb / 256 + 2)
@[expose] def pu32EqCost : Nat := 1377 * 5

/-- Environment extension preserving the syntactic `Env (embedCtx (a :: Γ))` head. -/
@[expose, reducible] def envConsL {a : Ty lSig} {Γ : List (Ty lSig)}
    (x : (embedTy a).denote) (ρ : Env (embedCtx Γ)) : Env (embedCtx (a :: Γ)) := .cons x ρ

/-- Opaque structure wrapper around `y ∈ gsupp _ (ansG hw0 capG) (wireEval (trL hw0 c) ρ)`. -/
structure InGsuppL {w : Nat} (hw0 : 0 < w) (capG : AuthPTag → Nat)
    {Γ : List (Ty lSig)} {t : Ty lSig}
    (c : Comp lOps lIface Γ t) (ρ : Env (embedCtx Γ)) (y : (embedTy t).denote) : Prop where
  mem : y ∈ gsupp _ (ansG hw0 capG) (wireEval (trL hw0 c) ρ)

theorem not_some_eq_none {α : Type} {d : α} (h : some d = none) : False := nomatch h
theorem transport_prop {α : Type} (P : α → Prop) {a b : α} (h : a = b) (hb : P b) : P a := Eq.mp (congrArg P h.symm) hb

theorem mapExpr_findB_mem {Γ : List (Ty lSig)} {a : Ty lSig} (K : Nat)
    (l : Expr lOps Γ (.list a)) (p : Expr lOps (a :: Γ) .bool) (ρ : Env (embedCtx Γ)) {v}
    (h : (mapExpr (.findB K l p)).eval ρ = some v) : v ∈ (mapExpr l).eval ρ :=
  List.mem_of_mem_take (List.mem_of_find?_eq_some (h : (((mapExpr l).eval ρ).take K).find? (fun x => (mapExpr p).eval (.cons x ρ)) = some v))

section LegacyOps
variable {w : Nat} (hw0 : 0 < w) (capG : AuthPTag → Nat)
local notation "DS" => pqAuthBitsSiteD w hw0 capG
local notation "AG" => ansG hw0 capG
local notation "EW" => ewL hw0 capG

theorem ewL_bool {Γ : List (Ty lSig)} (b : Bool) (ρ : Env (embedCtx Γ)) : EW (.bool b) ρ = 0 := rfl
theorem ewL_nat {Γ : List (Ty lSig)} (k : Nat) (ρ : Env (embedCtx Γ)) : EW (.nat k) ρ = 0 := rfl
theorem ewL_none {Γ : List (Ty lSig)} {t : Ty lSig} (ρ : Env (embedCtx Γ)) : EW (.none : Expr lOps Γ (.opt t)) ρ = 0 := rfl
theorem ewL_pair {Γ : List (Ty lSig)} {a b : Ty lSig} (x : Expr lOps Γ a) (y : Expr lOps Γ b) (ρ : Env (embedCtx Γ)) :
    EW (.pair x y) ρ = EW x ρ + EW y ρ := rfl
theorem ewL_fst {Γ : List (Ty lSig)} {a b : Ty lSig} (e : Expr lOps Γ (.prod a b)) (ρ : Env (embedCtx Γ)) : EW (.fst e) ρ = EW e ρ := rfl
theorem ewL_snd {Γ : List (Ty lSig)} {a b : Ty lSig} (e : Expr lOps Γ (.prod a b)) (ρ : Env (embedCtx Γ)) : EW (.snd e) ρ = EW e ρ := rfl
theorem ewL_inl {Γ : List (Ty lSig)} {a b : Ty lSig} (e : Expr lOps Γ a) (ρ : Env (embedCtx Γ)) :
    EW (.inl e : Expr lOps Γ (.sum a b)) ρ = EW e ρ := rfl
theorem ewL_inr {Γ : List (Ty lSig)} {a b : Ty lSig} (e : Expr lOps Γ b) (ρ : Env (embedCtx Γ)) :
    EW (.inr e : Expr lOps Γ (.sum a b)) ρ = EW e ρ := rfl
theorem ewL_not {Γ : List (Ty lSig)} (e : Expr lOps Γ .bool) (ρ : Env (embedCtx Γ)) : EW (.not e) ρ = EW e ρ := rfl
theorem ewL_and {Γ : List (Ty lSig)} (a b : Expr lOps Γ .bool) (ρ : Env (embedCtx Γ)) : EW (.and a b) ρ = EW a ρ + EW b ρ := rfl
theorem ewL_eqN {Γ : List (Ty lSig)} (a b : Expr lOps Γ .nat) (ρ : Env (embedCtx Γ)) : EW (.eqN a b) ρ = EW a ρ + EW b ρ := rfl

theorem ewL_letE_le {Γ : List (Ty lSig)} {a b : Ty lSig} (x : Expr lOps Γ a) (body : Expr lOps (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) {m n : Nat} (hx : EW x ρ ≤ m) (hb : EW body (envConsL ((mapExpr x).eval ρ) ρ) ≤ n) :
    EW (.letE x body) ρ ≤ m + n := Nat.add_le_add hx hb

theorem ewL_letE_zero {Γ : List (Ty lSig)} {a b : Ty lSig} (x : Expr lOps Γ a) (body : Expr lOps (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) {n : Nat} (hx : EW x ρ ≤ 0) (hb : EW body (envConsL ((mapExpr x).eval ρ) ρ) ≤ n) :
    EW (.letE x body) ρ ≤ n := by simpa only [Nat.zero_add] using ewL_letE_le hw0 capG x body ρ hx hb

theorem ewL_letE_zero' {Γ : List (Ty lSig)} {a b : Ty lSig} (x : Expr lOps Γ a) (body : Expr lOps (a :: Γ) b)
    (ρ : Env (embedCtx Γ)) {n : Nat} (hx : EW x ρ ≤ 0)
    (hb : ∀ val : (embedTy a).denote, val = (mapExpr x).eval ρ → EW body (envConsL val ρ) ≤ n) :
    EW (.letE x body) ρ ≤ n := ewL_letE_zero hw0 capG x body ρ hx (hb _ rfl)

theorem ewL_ite_le {Γ : List (Ty lSig)} {a : Ty lSig} (c : Expr lOps Γ .bool) (t f : Expr lOps Γ a)
    (ρ : Env (embedCtx Γ)) {mc mt mf : Nat} (hc : EW c ρ ≤ mc) (ht : EW t ρ ≤ mt) (hf : EW f ρ ≤ mf) :
    EW (.ite c t f) ρ ≤ mc + max mt mf :=
  Nat.add_le_add hc (Nat.max_le.mpr ⟨ht.trans (Nat.le_max_left _ _), hf.trans (Nat.le_max_right _ _)⟩)

theorem ewL_ite_branches_zero {Γ : List (Ty lSig)} {a : Ty lSig} (c : Expr lOps Γ .bool) (t f : Expr lOps Γ a)
    (ρ : Env (embedCtx Γ)) {mc : Nat} (hc : EW c ρ ≤ mc) (ht : EW t ρ ≤ 0) (hf : EW f ρ ≤ 0) :
    EW (.ite c t f) ρ ≤ mc := by simpa only [Nat.max_self, Nat.add_zero] using ewL_ite_le hw0 capG c t f ρ hc ht hf

theorem ewL_caseOpt_le {Γ : List (Ty lSig)} {a b : Ty lSig} (e : Expr lOps Γ (.opt a))
    (n : Expr lOps Γ b) (s : Expr lOps (a :: Γ) b) (ρ : Env (embedCtx Γ)) {me mr : Nat} (he : EW e ρ ≤ me)
    (hn : (mapExpr e).eval ρ = none → EW n ρ ≤ mr) (hs : ∀ x, (mapExpr e).eval ρ = some x → EW s (envConsL x ρ) ≤ mr) :
    EW (.caseOpt e n s) ρ ≤ me + mr := by
  change EW e ρ + Option.elim ((mapExpr e).eval ρ) (EW n ρ) (fun x => EW s (envConsL x ρ)) ≤ me + mr
  cases h : (mapExpr e).eval ρ with | none => exact Nat.add_le_add he (hn h) | some x => exact Nat.add_le_add he (hs x h)

theorem ewL_caseOpt_zero {Γ : List (Ty lSig)} {a b : Ty lSig} (e : Expr lOps Γ (.opt a))
    (n : Expr lOps Γ b) (s : Expr lOps (a :: Γ) b) (ρ : Env (embedCtx Γ)) {mr : Nat} (he : EW e ρ ≤ 0)
    (hn : (mapExpr e).eval ρ = none → EW n ρ ≤ mr) (hs : ∀ x, (mapExpr e).eval ρ = some x → EW s (envConsL x ρ) ≤ mr) :
    EW (.caseOpt e n s) ρ ≤ mr := by simpa only [Nat.zero_add] using ewL_caseOpt_le hw0 capG e n s ρ he hn hs

theorem ewL_anyB_le {Γ : List (Ty lSig)} {a : Ty lSig} (K : Nat) (l : Expr lOps Γ (.list a)) (p : Expr lOps (a :: Γ) .bool)
    (ρ : Env (embedCtx Γ)) {ml C : Nat} (hl : EW l ρ ≤ ml) (hp : ∀ x ∈ (mapExpr l).eval ρ, EW p (envConsL x ρ) ≤ C) :
    EW (.anyB K l p) ρ ≤ ml + min K ((mapExpr l).eval ρ).length * C :=
  Nat.add_le_add hl (AutoPqCanonMiscDynX.loopX_le_mul_const K ((mapExpr l).eval ρ) _ C hp)

theorem ewL_findB_le {Γ : List (Ty lSig)} {a : Ty lSig} (K : Nat) (l : Expr lOps Γ (.list a)) (p : Expr lOps (a :: Γ) .bool)
    (ρ : Env (embedCtx Γ)) {ml C : Nat} (hl : EW l ρ ≤ ml) (hp : ∀ x ∈ (mapExpr l).eval ρ, EW p (envConsL x ρ) ≤ C) :
    EW (.findB K l p) ρ ≤ ml + min K ((mapExpr l).eval ρ).length * C :=
  Nat.add_le_add hl (AutoPqCanonMiscDynX.loopX_le_mul_const K ((mapExpr l).eval ρ) _ C hp)

theorem ewL_bytesBeq_left_le {Γ : List (Ty lSig)} {m n : ℕ+}
    (a : Expr lOps Γ (_root_.SignalPqxdh.LegacyCosted.B m)) (b : Expr lOps Γ (_root_.SignalPqxdh.LegacyCosted.B n))
    (ρ : Env (embedCtx Γ)) {ma mb L : Nat} (ha : EW a ρ ≤ ma) (hb : EW b ρ ≤ mb) (hL : ((mapExpr a).eval ρ).length ≤ L) :
    EW (.bytesBeq a b) ρ ≤ ma + mb + pbytesEqCost w m.val n.val L :=
  Nat.add_le_add (Nat.add_le_add ha hb) (op_pbytesEq_le_left hw0 capG m n _ _ L hL)

theorem ewL_bytesBeq_right_le {Γ : List (Ty lSig)} {m n : ℕ+}
    (a : Expr lOps Γ (_root_.SignalPqxdh.LegacyCosted.B m)) (b : Expr lOps Γ (_root_.SignalPqxdh.LegacyCosted.B n))
    (ρ : Env (embedCtx Γ)) {ma mb L : Nat} (ha : EW a ρ ≤ ma) (hb : EW b ρ ≤ mb) (hL : ((mapExpr b).eval ρ).length ≤ L) :
    EW (.bytesBeq a b) ρ ≤ ma + mb + pbytesEqCost w m.val n.val L :=
  Nat.add_le_add (Nat.add_le_add ha hb) (op_pbytesEq_le_right hw0 capG m n _ _ L hL)

theorem ewL_bytesCons_le {Γ : List (Ty lSig)} {m : ℕ+} (hd : UInt8)
    (a : Expr lOps Γ (_root_.SignalPqxdh.LegacyCosted.B m)) (ρ : Env (embedCtx Γ)) {ma L : Nat}
    (ha : EW a ρ ≤ ma) (hL : ((mapExpr a).eval ρ).length ≤ L) :
    EW (.bytesCons hd a) ρ ≤ ma + pbytesConsCost m.val L :=
  Nat.add_le_add ha (op_pbytesCons_le hw0 capG hd m _ hL)

theorem ewL_bytesAppend_le {Γ : List (Ty lSig)} {m n : ℕ+}
    (a : Expr lOps Γ (_root_.SignalPqxdh.LegacyCosted.B m)) (b : Expr lOps Γ (_root_.SignalPqxdh.LegacyCosted.B n))
    (ρ : Env (embedCtx Γ)) {ma mb La Lb : Nat} (ha : EW a ρ ≤ ma) (hb : EW b ρ ≤ mb)
    (hLa : ((mapExpr a).eval ρ).length ≤ La) (hLb : ((mapExpr b).eval ρ).length ≤ Lb) :
    EW (.bytesAppend a b) ρ ≤ ma + mb + pbytesCatCost m.val n.val La Lb :=
  Nat.add_le_add (Nat.add_le_add ha hb) (op_pbytesCat_le hw0 capG m n _ _ hLa hLb)

theorem ewL_bytesWiden_le {Γ : List (Ty lSig)} (m d : ℕ+) (a : Expr lOps Γ (_root_.SignalPqxdh.LegacyCosted.B m))
    (ρ : Env (embedCtx Γ)) {ma : Nat} (ha : EW a ρ ≤ ma) : EW (.bytesWiden m d a) ρ ≤ ma + pbytesWidenCost :=
  Nat.add_le_add_right ha 6

theorem ewL_litBytes_le {Γ : List (Ty lSig)} (m : ℕ+) (bs : Bytes) (ρ : Env (embedCtx Γ)) :
    EW (.litBytes (Γ := Γ) m bs) ρ ≤ pbytesLitCost m.val bs.length := by
  change 0 + (DS).f (.pbytesLit m bs) () ≤ _; rw [Nat.zero_add]; exact op_pbytesLit_le hw0 capG m bs

theorem ewL_bytesLen_le {Γ : List (Ty lSig)} {m : ℕ+} (a : Expr lOps Γ (_root_.SignalPqxdh.LegacyCosted.B m))
    (ρ : Env (embedCtx Γ)) {ma : Nat} (ha : EW a ρ ≤ ma) : EW (.bytesLen a) ρ ≤ ma + pbytesLenCost :=
  Nat.add_le_add_right ha 13

theorem ewL_bytesVarint_le {Γ : List (Ty lSig)} (k : Expr lOps Γ .nat) (ρ : Env (embedCtx Γ)) {mk L : Nat}
    (hk : EW k ρ ≤ mk) (hL : (mapExpr k).eval ρ ≤ L) : EW (.bytesVarint k) ρ ≤ mk + pbVarintCost L :=
  Nat.add_le_add hk (op_pbVarint_le hw0 capG _ hL)

theorem ewL_u32OfNat_le {Γ : List (Ty lSig)} (k : Expr lOps Γ .nat) (ρ : Env (embedCtx Γ)) {mk Nb : Nat}
    (hk : EW k ρ ≤ mk) (hNb : bits ((mapExpr k).eval ρ) ≤ Nb) : EW (.u32OfNat k) ρ ≤ mk + pu32OfNatCost Nb :=
  Nat.add_le_add hk (op_pu32OfNat_le hw0 capG _ hNb)

theorem ewL_u32Beq_le {Γ : List (Ty lSig)} (a b : Expr lOps Γ .u32) (ρ : Env (embedCtx Γ)) {ma mb : Nat}
    (ha : EW a ρ ≤ ma) (hb : EW b ρ ≤ mb) : EW (.u32Beq a b) ρ ≤ ma + mb + pu32EqCost :=
  Nat.add_le_add (Nat.add_le_add ha hb) (op_pu32Eq_le hw0 capG _ _)

theorem dynX_trL_ret_le {Γ : List (Ty lSig)} {t : Ty lSig} (e : Expr lOps Γ t) (ρ : Env (embedCtx Γ)) {m : Nat}
    (he : EW e ρ ≤ m) : dynX AG DS (trL hw0 (.ret e)) ρ ≤ m := he

theorem dynX_trL_bind_le {Γ : List (Ty lSig)} {a b : Ty lSig}
    (c : Comp lOps lIface Γ a) (k : Comp lOps lIface (a :: Γ) b) (ρ : Env (embedCtx Γ)) {m n : Nat}
    (hc : dynX AG DS (trL hw0 c) ρ ≤ m)
    (hk : ∀ x ∈ gsupp _ AG (wireEval (trL hw0 c) ρ), dynX AG DS (trL hw0 k) (envConsL x ρ) ≤ n) :
    dynX AG DS (trL hw0 (.bind c k)) ρ ≤ m + n := dynX_bind_le hc hk

theorem dynX_trL_bind_le_add {Γ : List (Ty lSig)} {a b : Ty lSig}
    (c : Comp lOps lIface Γ a) (k : Comp lOps lIface (a :: Γ) b) (ρ : Env (embedCtx Γ)) {m m' n : Nat}
    (hc : dynX AG DS (trL hw0 c) ρ ≤ m') (hm : m' ≤ m)
    (hk : ∀ x ∈ gsupp _ AG (wireEval (trL hw0 c) ρ), dynX AG DS (trL hw0 k) (envConsL x ρ) ≤ n) :
    dynX AG DS (trL hw0 (.bind c k)) ρ ≤ m + n := dynX_trL_bind_le hw0 capG c k ρ (hc.trans hm) hk

theorem dynX_trL_bind_zero_tail {Γ : List (Ty lSig)} {a b : Ty lSig}
    (c : Comp lOps lIface Γ a) (k : Comp lOps lIface (a :: Γ) b) (ρ : Env (embedCtx Γ)) {m : Nat}
    (hc : dynX AG DS (trL hw0 c) ρ ≤ m)
    (hk : ∀ x ∈ gsupp _ AG (wireEval (trL hw0 c) ρ), dynX AG DS (trL hw0 k) (envConsL x ρ) ≤ 0) :
    dynX AG DS (trL hw0 (.bind c k)) ρ ≤ m := dynX_bind_zero_tail hc hk

theorem dynX_trL_letV_le {Γ : List (Ty lSig)} {a b : Ty lSig}
    (e : Expr lOps Γ a) (k : Comp lOps lIface (a :: Γ) b) (ρ : Env (embedCtx Γ)) {m n : Nat}
    (he : EW e ρ ≤ m) (hk : dynX AG DS (trL hw0 k) (envConsL ((mapExpr e).eval ρ) ρ) ≤ n) :
    dynX AG DS (trL hw0 (.bind (.ret e) k)) ρ ≤ m + n := dynX_bind_ret_le he hk

theorem dynX_trL_letV_le' {Γ : List (Ty lSig)} {a b : Ty lSig}
    (e : Expr lOps Γ a) (k : Comp lOps lIface (a :: Γ) b) (ρ : Env (embedCtx Γ)) {m n : Nat}
    (he : EW e ρ ≤ m)
    (hk : ∀ val : (embedTy a).denote, val = (mapExpr e).eval ρ → dynX AG DS (trL hw0 k) (envConsL val ρ) ≤ n) :
    dynX AG DS (trL hw0 (.bind (.ret e) k)) ρ ≤ m + n := dynX_trL_letV_le hw0 capG e k ρ he (hk _ rfl)

theorem dynX_trL_letV_zero {Γ : List (Ty lSig)} {a b : Ty lSig}
    (e : Expr lOps Γ a) (k : Comp lOps lIface (a :: Γ) b) (ρ : Env (embedCtx Γ)) {n : Nat}
    (he : EW e ρ ≤ 0) (hk : dynX AG DS (trL hw0 k) (envConsL ((mapExpr e).eval ρ) ρ) ≤ n) :
    dynX AG DS (trL hw0 (.bind (.ret e) k)) ρ ≤ n := dynX_bind_ret_zero he hk

theorem dynX_trL_letV_zero' {Γ : List (Ty lSig)} {a b : Ty lSig}
    (e : Expr lOps Γ a) (k : Comp lOps lIface (a :: Γ) b) (ρ : Env (embedCtx Γ)) {n : Nat}
    (he : EW e ρ ≤ 0)
    (hk : ∀ val : (embedTy a).denote, val = (mapExpr e).eval ρ → dynX AG DS (trL hw0 k) (envConsL val ρ) ≤ n) :
    dynX AG DS (trL hw0 (.bind (.ret e) k)) ρ ≤ n := dynX_trL_letV_zero hw0 capG e k ρ he (hk _ rfl)

theorem dynX_trL_ite_le {Γ : List (Ty lSig)} {t : Ty lSig}
    (b : Expr lOps Γ .bool) (c d : Comp lOps lIface Γ t) (ρ : Env (embedCtx Γ)) {m n : Nat}
    (hb : EW b ρ ≤ m)
    (hc : (mapExpr b).eval ρ = true → dynX AG DS (trL hw0 c) ρ ≤ n)
    (hd : (mapExpr b).eval ρ = false → dynX AG DS (trL hw0 d) ρ ≤ n) :
    dynX AG DS (trL hw0 (.ite b c d)) ρ ≤ m + n := dynX_ite_le hb hc hd

theorem dynX_trL_ite_zero {Γ : List (Ty lSig)} {t : Ty lSig}
    (b : Expr lOps Γ .bool) (c d : Comp lOps lIface Γ t) (ρ : Env (embedCtx Γ)) {n : Nat}
    (hb : EW b ρ ≤ 0)
    (hc : (mapExpr b).eval ρ = true → dynX AG DS (trL hw0 c) ρ ≤ n)
    (hd : (mapExpr b).eval ρ = false → dynX AG DS (trL hw0 d) ρ ≤ n) :
    dynX AG DS (trL hw0 (.ite b c d)) ρ ≤ n := by simpa only [Nat.zero_add] using dynX_trL_ite_le hw0 capG b c d ρ hb hc hd

theorem dynX_trL_caseOpt_le {Γ : List (Ty lSig)} {a t : Ty lSig}
    (e : Expr lOps Γ (.opt a)) (c : Comp lOps lIface Γ t) (k : Comp lOps lIface (a :: Γ) t)
    (ρ : Env (embedCtx Γ)) {m n : Nat} (he : EW e ρ ≤ m)
    (hn : (mapExpr e).eval ρ = none → dynX AG DS (trL hw0 c) ρ ≤ n)
    (hs : ∀ v, (mapExpr e).eval ρ = some v → dynX AG DS (trL hw0 k) (envConsL v ρ) ≤ n) :
    dynX AG DS (trL hw0 (.caseOpt e c k)) ρ ≤ m + n := dynX_caseOpt_le he hn hs

theorem dynX_trL_caseOpt_zero {Γ : List (Ty lSig)} {a t : Ty lSig}
    (e : Expr lOps Γ (.opt a)) (c : Comp lOps lIface Γ t) (k : Comp lOps lIface (a :: Γ) t)
    (ρ : Env (embedCtx Γ)) {n : Nat} (he : EW e ρ ≤ 0)
    (hn : (mapExpr e).eval ρ = none → dynX AG DS (trL hw0 c) ρ ≤ n)
    (hs : ∀ v, (mapExpr e).eval ρ = some v → dynX AG DS (trL hw0 k) (envConsL v ρ) ≤ n) :
    dynX AG DS (trL hw0 (.caseOpt e c k)) ρ ≤ n := by simpa only [Nat.zero_add] using dynX_trL_caseOpt_le hw0 capG e c k ρ he hn hs

theorem mem_gsupp_trL_ret {Γ : List (Ty lSig)} {t : Ty lSig} (e : Expr lOps Γ t) (ρ : Env (embedCtx Γ))
    {y : (embedTy t).denote} (hy : y ∈ gsupp _ AG (wireEval (trL hw0 (.ret e)) ρ)) :
    y = (mapExpr e).eval ρ := mem_gsupp_pure hy

theorem mem_gsupp_trL_bind {Γ : List (Ty lSig)} {a b : Ty lSig}
    (c : Comp lOps lIface Γ a) (k : Comp lOps lIface (a :: Γ) b) (ρ : Env (embedCtx Γ)) {y : (embedTy b).denote}
    (hy : y ∈ gsupp _ AG (wireEval (trL hw0 (.bind c k)) ρ)) :
    ∃ x ∈ gsupp _ AG (wireEval (trL hw0 c) ρ), y ∈ gsupp _ AG (wireEval (trL hw0 k) (envConsL x ρ)) :=
  mem_gsupp_bind hy

theorem mem_gsupp_trL_letV {Γ : List (Ty lSig)} {a b : Ty lSig}
    (e : Expr lOps Γ a) (k : Comp lOps lIface (a :: Γ) b) (ρ : Env (embedCtx Γ)) {y : (embedTy b).denote}
    (hy : y ∈ gsupp _ AG (wireEval (trL hw0 (.bind (.ret e) k)) ρ)) :
    y ∈ gsupp _ AG (wireEval (trL hw0 k) (envConsL ((mapExpr e).eval ρ) ρ)) := by
  obtain ⟨x, hx, hk⟩ := mem_gsupp_bind hy; cases mem_gsupp_pure hx; exact hk

theorem mem_gsupp_trL_ite {Γ : List (Ty lSig)} {t : Ty lSig}
    (b : Expr lOps Γ .bool) (c d : Comp lOps lIface Γ t) (ρ : Env (embedCtx Γ)) {y : (embedTy t).denote}
    (hy : y ∈ gsupp _ AG (wireEval (trL hw0 (.ite b c d)) ρ)) :
    ((mapExpr b).eval ρ = true ∧ y ∈ gsupp _ AG (wireEval (trL hw0 c) ρ)) ∨
    ((mapExpr b).eval ρ = false ∧ y ∈ gsupp _ AG (wireEval (trL hw0 d) ρ)) := by
  change y ∈ gsupp _ AG (if (mapExpr b).eval ρ then wireEval (trL hw0 c) ρ else wireEval (trL hw0 d) ρ) at hy
  cases h : (mapExpr b).eval ρ <;> simp only [h] at hy
  · exact Or.inr ⟨rfl, hy⟩
  · exact Or.inl ⟨rfl, hy⟩

theorem mem_gsupp_trL_caseOpt {Γ : List (Ty lSig)} {a t : Ty lSig}
    (e : Expr lOps Γ (.opt a)) (n : Comp lOps lIface Γ t) (s : Comp lOps lIface (a :: Γ) t)
    (ρ : Env (embedCtx Γ)) {y : (embedTy t).denote}
    (hy : y ∈ gsupp _ AG (wireEval (trL hw0 (.caseOpt e n s)) ρ)) :
    ((mapExpr e).eval ρ = none ∧ y ∈ gsupp _ AG (wireEval (trL hw0 n) ρ)) ∨
    (∃ v, (mapExpr e).eval ρ = some v ∧ y ∈ gsupp _ AG (wireEval (trL hw0 s) (envConsL v ρ))) := by
  change y ∈ gsupp _ AG (wireEval (Comp.caseOpt (mapExpr e) (trL hw0 n) (trL hw0 s)) ρ) at hy
  dsimp only [wireEval] at hy
  cases h : (mapExpr e).eval ρ with
  | none => rw [h] at hy; exact Or.inl ⟨rfl, hy⟩
  | some v => rw [h] at hy; exact Or.inr ⟨v, rfl, hy⟩

private theorem gsupp_findML_some {α : Type} (p : α → OracleComp _ Bool) :
    ∀ (xs : List α) {v : α},
      some v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) AG (_root_.ReductionDsl.findML p xs) → v ∈ xs
  | [], _, hv => by cases mem_gsupp_pure hv
  | a :: xs, _, hv => by
      obtain ⟨b, _, hb⟩ := mem_gsupp_bind hv
      cases b with
      | true => cases mem_gsupp_pure hb; exact List.mem_cons_self
      | false => exact List.mem_cons_of_mem a (gsupp_findML_some p xs hb)

theorem gsupp_trL_findM_some {Γ : List (Ty lSig)} {a : Ty lSig} (K : Nat)
    (l : Expr lOps Γ (.list a)) (p : Comp lOps lIface (a :: Γ) .bool) (ρ : Env (embedCtx Γ)) {v : (embedTy a).denote}
    (hv : some v ∈ gsupp _ AG (wireEval (trL hw0 (.findM K l p)) ρ)) : v ∈ (mapExpr l).eval ρ :=
  List.mem_of_mem_take (gsupp_findML_some hw0 capG _ (((mapExpr l).eval ρ).take K) hv)

theorem inGsuppL_ret {Γ : List (Ty lSig)} {t : Ty lSig} (e : Expr lOps Γ t) (ρ : Env (embedCtx Γ))
    {y : (embedTy t).denote} (hy : InGsuppL hw0 capG (.ret e) ρ y) : y = (mapExpr e).eval ρ :=
  mem_gsupp_trL_ret hw0 capG e ρ hy.mem

theorem inGsuppL_ret_none {Γ : List (Ty lSig)} {a : Ty lSig} (ρ : Env (embedCtx Γ)) {d : (embedTy a).denote}
    (hy : InGsuppL hw0 capG (.ret .none) ρ (some d)) : False :=
  not_some_eq_none (inGsuppL_ret hw0 capG .none ρ hy)

theorem inGsuppL_ret_some {Γ : List (Ty lSig)} {a : Ty lSig} (e : Expr lOps Γ a) (ρ : Env (embedCtx Γ))
    {d : (embedTy a).denote} (hy : InGsuppL hw0 capG (.ret (.some e)) ρ (some d)) : d = (mapExpr e).eval ρ :=
  Option.some.inj (inGsuppL_ret hw0 capG (.some e) ρ hy)

theorem inGsuppL_bind {Γ : List (Ty lSig)} {a b : Ty lSig}
    (c : Comp lOps lIface Γ a) (k : Comp lOps lIface (a :: Γ) b) (ρ : Env (embedCtx Γ)) {y : (embedTy b).denote}
    (hy : InGsuppL hw0 capG (.bind c k) ρ y) :
    ∃ x, InGsuppL hw0 capG c ρ x ∧ InGsuppL hw0 capG k (envConsL x ρ) y := by
  obtain ⟨x, hx, hk⟩ := mem_gsupp_trL_bind hw0 capG c k ρ hy.mem; exact ⟨x, ⟨hx⟩, ⟨hk⟩⟩

theorem inGsuppL_letV {Γ : List (Ty lSig)} {a b : Ty lSig}
    (e : Expr lOps Γ a) (k : Comp lOps lIface (a :: Γ) b) (ρ : Env (embedCtx Γ)) {y : (embedTy b).denote}
    (hy : InGsuppL hw0 capG (.bind (.ret e) k) ρ y) :
    InGsuppL hw0 capG k (envConsL ((mapExpr e).eval ρ) ρ) y := ⟨mem_gsupp_trL_letV hw0 capG e k ρ hy.mem⟩

theorem inGsuppL_letV' {Γ : List (Ty lSig)} {a b : Ty lSig}
    (e : Expr lOps Γ a) (k : Comp lOps lIface (a :: Γ) b) (ρ : Env (embedCtx Γ)) {y : (embedTy b).denote}
    (hy : InGsuppL hw0 capG (.bind (.ret e) k) ρ y) :
    ∃ val : (embedTy a).denote, val = (mapExpr e).eval ρ ∧ InGsuppL hw0 capG k (envConsL val ρ) y :=
  ⟨(mapExpr e).eval ρ, rfl, inGsuppL_letV hw0 capG e k ρ hy⟩

theorem inGsuppL_ite {Γ : List (Ty lSig)} {t : Ty lSig}
    (b : Expr lOps Γ .bool) (c d : Comp lOps lIface Γ t) (ρ : Env (embedCtx Γ)) {y : (embedTy t).denote}
    (hy : InGsuppL hw0 capG (.ite b c d) ρ y) :
    ((mapExpr b).eval ρ = true ∧ InGsuppL hw0 capG c ρ y) ∨ ((mapExpr b).eval ρ = false ∧ InGsuppL hw0 capG d ρ y) :=
  (mem_gsupp_trL_ite hw0 capG b c d ρ hy.mem).imp (fun h => ⟨h.1, ⟨h.2⟩⟩) (fun h => ⟨h.1, ⟨h.2⟩⟩)

theorem inGsuppL_caseOpt {Γ : List (Ty lSig)} {a t : Ty lSig}
    (e : Expr lOps Γ (.opt a)) (n : Comp lOps lIface Γ t) (s : Comp lOps lIface (a :: Γ) t)
    (ρ : Env (embedCtx Γ)) {y : (embedTy t).denote} (hy : InGsuppL hw0 capG (.caseOpt e n s) ρ y) :
    ((mapExpr e).eval ρ = none ∧ InGsuppL hw0 capG n ρ y) ∨
    (∃ val, (mapExpr e).eval ρ = some val ∧ InGsuppL hw0 capG s (envConsL val ρ) y) :=
  (mem_gsupp_trL_caseOpt hw0 capG e n s ρ hy.mem).imp (fun h => ⟨h.1, ⟨h.2⟩⟩) (fun ⟨v, h1, h2⟩ => ⟨v, h1, ⟨h2⟩⟩)

end LegacyOps

private theorem castPB_exprWork {Γ : List (Ty pqAtomicSig)} {a b : ℕ+}
    (f : (o : AtomicPureOp) → (pqAtomicOps.dom o).denote → Nat) (h : a = b)
    (e : Expr pqAtomicOps Γ (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.PBT a)) (ρ : Env Γ) :
    exprWork f (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.castPB h e) ρ = exprWork f e ρ := by
  cases h; rfl

private theorem widenSigDom_eval {m M : ℕ+} (hm : m.val ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.PBT 32)
      (.prod (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.PBT m)
        (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.PBT 64)))) (ρ : Env Γ) :
    (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.widenSigDom m M e).eval ρ = e.eval ρ := by
  unfold Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.widenSigDom; split_ifs with h
  · cases h; rfl
  · simp only [Expr.eval, Env.get, Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.widenPBE_eval hm]

section LegacyQueries
variable {w : Nat} (hw0 : 0 < w) (capG : AuthPTag → Nat)
local notation "DS" => pqAuthBitsSiteD w hw0 capG
local notation "AG" => ansG hw0 capG
local notation "EW" => ewL hw0 capG
local notation "LB" => _root_.SignalPqxdh.LegacyCosted.B

private theorem widenPBE_exprWork_le {k M : ℕ+} (hk : k.val ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.PBT k)) (ρ : Env Γ) :
    exprWork (DS).f (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.widenPBE k M e) ρ ≤ exprWork (DS).f e ρ + 6 := by
  unfold Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.widenPBE; split_ifs with h hlt
  · rw [castPB_exprWork]; omega
  · rw [castPB_exprWork]; exact le_rfl
  · exfalso; exact absurd (Subtype.ext (Nat.le_antisymm hk (Nat.not_lt.mp hlt))) h

private theorem widenSigDom_exprWork_le {m M : ℕ+} (hm : m.val ≤ M.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.PBT 32)
      (.prod (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.PBT m)
        (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.PBT 64)))) (ρ : Env Γ) :
    exprWork (DS).f (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.widenSigDom m M e) ρ ≤ exprWork (DS).f e ρ + 6 := by
  unfold Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.widenSigDom; split_ifs with h
  · subst h; dsimp only; omega
  · have hw := widenPBE_exprWork_le hw0 capG hm (.fst (.snd (.var .zero))) (.cons (e.eval ρ) ρ)
    change exprWork (DS).f e ρ + (0 + (exprWork (DS).f _ _ + 0)) ≤ _; change exprWork (DS).f _ _ ≤ 0 + 6 at hw; omega

private theorem mem_gsupp_reSampQuery {Γ : List (Ty pqAtomicSig)} (g : AuthPTag)
    (e : Expr pqAtomicOps Γ (pqAuthPrimIface.dom g)) (ρ : Env Γ) {y : (pqAuthPrimIface.cod g).denote}
    (hy : y ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) AG
      (wireEval (Comp.query (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) g e) ρ)) : AG g (e.eval ρ) y :=
  gsupp_query_inr_subset AG g (e.eval ρ) hy

theorem dynX_q_x25519Base_le {Γ : List (Ty lSig)} (e : Expr lOps Γ (LB 32)) (ρ : Env (embedCtx Γ)) {me L : Nat}
    (he : EW e ρ ≤ me) (hL : ((mapExpr e).eval ρ).length ≤ L) :
    dynX AG DS (trL hw0 (.queryPrim .x25519Base e)) ρ ≤ me + qBits1 w L (capG (.inl .x25519Base)) :=
  Nat.add_le_add he (q1_le hw0 capG (.inl .x25519Base) _ 1 (by decide) _ hL rfl)

theorem gsupp_q_x25519Base_len {Γ : List (Ty lSig)} (e : Expr lOps Γ (LB 32)) (ρ : Env (embedCtx Γ)) {y : Bytes}
    (hy : y ∈ gsupp _ AG (wireEval (trL hw0 (.queryPrim .x25519Base e)) ρ)) : y.length ≤ capG (.inl .x25519Base) / 9 :=
  AutoPqCanonMiscDynX.bytes_len_of_pbLay (m := 32) (mem_gsupp_reSampQuery hw0 capG (.inl .x25519Base) _ ρ hy)

theorem dynX_q_x25519_le {Γ : List (Ty lSig)} (e : Expr lOps Γ (.prod (LB 32) (LB 32))) (ρ : Env (embedCtx Γ))
    {me L₁ L₂ : Nat} (he : EW e ρ ≤ me) (hL₁ : ((mapExpr e).eval ρ).1.length ≤ L₁) (hL₂ : ((mapExpr e).eval ρ).2.length ≤ L₂) :
    dynX AG DS (trL hw0 (.queryPrim .x25519 e)) ρ ≤ me + qBits2 w L₁ L₂ (capG (.inl .x25519)) :=
  Nat.add_le_add he (q2_le hw0 capG (.inl .x25519) _ 0 (by decide) _ _ hL₁ hL₂ rfl)

theorem gsupp_q_x25519_len {Γ : List (Ty lSig)} (e : Expr lOps Γ (.prod (LB 32) (LB 32))) (ρ : Env (embedCtx Γ)) {y : Bytes}
    (hy : y ∈ gsupp _ AG (wireEval (trL hw0 (.queryPrim .x25519 e)) ρ)) : y.length ≤ capG (.inl .x25519) / 9 :=
  AutoPqCanonMiscDynX.bytes_len_of_pbLay (m := 32) (mem_gsupp_reSampQuery hw0 capG (.inl .x25519) _ ρ hy)

theorem dynX_q_isCanonical_le {Γ : List (Ty lSig)} (e : Expr lOps Γ (LB 32)) (ρ : Env (embedCtx Γ)) {me L : Nat}
    (he : EW e ρ ≤ me) (hL : ((mapExpr e).eval ρ).length ≤ L) :
    dynX AG DS (trL hw0 (.queryPrim .isCanonical e)) ρ ≤ me + qBits1 w L (capG (.inl .isCanonical)) :=
  Nat.add_le_add he (q1_le hw0 capG (.inl .isCanonical) _ 2 (by decide) _ hL rfl)

theorem dynX_q_pow8_le {Γ : List (Ty lSig)} (e : Expr lOps Γ (LB 32)) (ρ : Env (embedCtx Γ)) {me L : Nat}
    (he : EW e ρ ≤ me) (hL : ((mapExpr e).eval ρ).length ≤ L) :
    dynX AG DS (trL hw0 (.queryPrim .pow8 e)) ρ ≤ me + qBits1 w L (capG (.inl .pow8)) :=
  Nat.add_le_add he (q1_le hw0 capG (.inl .pow8) _ 3 (by decide) _ hL rfl)

theorem gsupp_q_pow8_len {Γ : List (Ty lSig)} (e : Expr lOps Γ (LB 32)) (ρ : Env (embedCtx Γ)) {y : Bytes}
    (hy : y ∈ gsupp _ AG (wireEval (trL hw0 (.queryPrim .pow8 e)) ρ)) : y.length ≤ capG (.inl .pow8) / 9 :=
  AutoPqCanonMiscDynX.bytes_len_of_pbLay (m := 32) (mem_gsupp_reSampQuery hw0 capG (.inl .pow8) _ ρ hy)

theorem dynX_q_sigSign33_le {Γ : List (Ty lSig)} (e : Expr lOps Γ (.prod (LB 32) (.prod (LB 33) (LB 64))))
    (ρ : Env (embedCtx Γ)) {me Lsk Lmsg Lr : Nat} (he : EW e ρ ≤ me)
    (hsk : ((mapExpr e).eval ρ).1.length ≤ Lsk) (hm : ((mapExpr e).eval ρ).2.1.length ≤ Lmsg)
    (hr : ((mapExpr e).eval ρ).2.2.length ≤ Lr) :
    dynX AG DS (trL hw0 (.queryPrim (.sigSign 33) e)) ρ ≤ me + 6 + qBits3 w Lsk Lmsg Lr (capG (.inl (.sigSign 1569))) := by
  have h33 : (33 : ℕ+).val ≤ tightWidths.sig.val := by decide
  have hw := widenSigDom_exprWork_le hw0 capG h33 (mapExpr e) ρ
  have hq := q3_le hw0 capG (.inl (.sigSign 1569)) ((mapExpr e).eval ρ) 5 (by decide) _ _ _ hsk hm hr rfl
  change exprWork (DS).f (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.widenSigDom 33 tightWidths.sig (mapExpr e)) ρ +
    (DS).q (.inl (.sigSign 1569)) ((Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.widenSigDom 33 tightWidths.sig (mapExpr e)).eval ρ) ≤ _
  rw [widenSigDom_eval h33]; change EW e ρ ≤ me at he; change exprWork (DS).f _ ρ ≤ EW e ρ + 6 at hw; omega

theorem gsupp_q_sigSign33_len {Γ : List (Ty lSig)} (e : Expr lOps Γ (.prod (LB 32) (.prod (LB 33) (LB 64))))
    (ρ : Env (embedCtx Γ)) {y : Bytes} (hy : y ∈ gsupp _ AG (wireEval (trL hw0 (.queryPrim (.sigSign 33) e)) ρ)) :
    y.length ≤ capG (.inl (.sigSign 1569)) / 9 :=
  AutoPqCanonMiscDynX.bytes_len_of_pbLay (m := 64)
    (mem_gsupp_reSampQuery hw0 capG (.inl (.sigSign 1569)) (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.widenSigDom 33 tightWidths.sig (mapExpr e)) ρ hy)

theorem dynX_q_sigSign1569_le {Γ : List (Ty lSig)} (e : Expr lOps Γ (.prod (LB 32) (.prod (LB 1569) (LB 64))))
    (ρ : Env (embedCtx Γ)) {me Lsk Lmsg Lr : Nat} (he : EW e ρ ≤ me)
    (hsk : ((mapExpr e).eval ρ).1.length ≤ Lsk) (hm : ((mapExpr e).eval ρ).2.1.length ≤ Lmsg)
    (hr : ((mapExpr e).eval ρ).2.2.length ≤ Lr) :
    dynX AG DS (trL hw0 (.queryPrim (.sigSign 1569) e)) ρ ≤ me + qBits3 w Lsk Lmsg Lr (capG (.inl (.sigSign 1569))) :=
  Nat.add_le_add he (q3_le hw0 capG (.inl (.sigSign 1569)) _ 5 (by decide) _ _ _ hsk hm hr rfl)

theorem gsupp_q_sigSign1569_len {Γ : List (Ty lSig)} (e : Expr lOps Γ (.prod (LB 32) (.prod (LB 1569) (LB 64))))
    (ρ : Env (embedCtx Γ)) {y : Bytes} (hy : y ∈ gsupp _ AG (wireEval (trL hw0 (.queryPrim (.sigSign 1569) e)) ρ)) :
    y.length ≤ capG (.inl (.sigSign 1569)) / 9 :=
  AutoPqCanonMiscDynX.bytes_len_of_pbLay (m := 64) (mem_gsupp_reSampQuery hw0 capG (.inl (.sigSign 1569)) _ ρ hy)

theorem dynX_q_sigVerify33_le {Γ : List (Ty lSig)} (e : Expr lOps Γ (.prod (LB 32) (.prod (LB 33) (LB 64))))
    (ρ : Env (embedCtx Γ)) {me Lpk Lmsg Lsig : Nat} (he : EW e ρ ≤ me)
    (hpk : ((mapExpr e).eval ρ).1.length ≤ Lpk) (hm : ((mapExpr e).eval ρ).2.1.length ≤ Lmsg)
    (hsig : ((mapExpr e).eval ρ).2.2.length ≤ Lsig) :
    dynX AG DS (trL hw0 (.queryPrim (.sigVerify 33) e)) ρ ≤ me + 6 + qBits3 w Lpk Lmsg Lsig (capG (.inl (.sigVerify 1569))) := by
  have h33 : (33 : ℕ+).val ≤ tightWidths.sig.val := by decide
  have hw := widenSigDom_exprWork_le hw0 capG h33 (mapExpr e) ρ
  have hq := q3_le hw0 capG (.inl (.sigVerify 1569)) ((mapExpr e).eval ρ) 6 (by decide) _ _ _ hpk hm hsig rfl
  change exprWork (DS).f (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.widenSigDom 33 tightWidths.sig (mapExpr e)) ρ +
    (DS).q (.inl (.sigVerify 1569)) ((Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.widenSigDom 33 tightWidths.sig (mapExpr e)).eval ρ) ≤ _
  rw [widenSigDom_eval h33]; change EW e ρ ≤ me at he; change exprWork (DS).f _ ρ ≤ EW e ρ + 6 at hw; omega

theorem dynX_q_sigVerify1569_le {Γ : List (Ty lSig)} (e : Expr lOps Γ (.prod (LB 32) (.prod (LB 1569) (LB 64))))
    (ρ : Env (embedCtx Γ)) {me Lpk Lmsg Lsig : Nat} (he : EW e ρ ≤ me)
    (hpk : ((mapExpr e).eval ρ).1.length ≤ Lpk) (hm : ((mapExpr e).eval ρ).2.1.length ≤ Lmsg)
    (hsig : ((mapExpr e).eval ρ).2.2.length ≤ Lsig) :
    dynX AG DS (trL hw0 (.queryPrim (.sigVerify 1569) e)) ρ ≤ me + qBits3 w Lpk Lmsg Lsig (capG (.inl (.sigVerify 1569))) :=
  Nat.add_le_add he (q3_le hw0 capG (.inl (.sigVerify 1569)) _ 6 (by decide) _ _ _ hpk hm hsig rfl)

theorem dynX_q_kemKeyGen_le {Γ : List (Ty lSig)} (e : Expr lOps Γ (LB 64)) (ρ : Env (embedCtx Γ)) {me L : Nat}
    (he : EW e ρ ≤ me) (hL : ((mapExpr e).eval ρ).length ≤ L) :
    dynX AG DS (trL hw0 (.queryPrim .kemKeyGen e)) ρ ≤ me + qBits1 w L (capG (.inl .kemKeyGen)) :=
  Nat.add_le_add he (q1_le hw0 capG (.inl .kemKeyGen) _ 7 (by decide) _ hL rfl)

theorem gsupp_q_kemKeyGen_len {Γ : List (Ty lSig)} (e : Expr lOps Γ (LB 64)) (ρ : Env (embedCtx Γ)) {kp : Bytes × Bytes}
    (hy : kp ∈ gsupp _ AG (wireEval (trL hw0 (.queryPrim .kemKeyGen e)) ρ)) :
    kp.1.length ≤ capG (.inl .kemKeyGen) / 9 ∧ kp.2.length ≤ capG (.inl .kemKeyGen) / 9 :=
  AutoPqCanonMiscDynX.layEnc_pair_pb_len (m₁ := 1568) (m₂ := 3168) (mem_gsupp_reSampQuery hw0 capG (.inl .kemKeyGen) _ ρ hy)

theorem dynX_q_kemEncaps_le {Γ : List (Ty lSig)} (e : Expr lOps Γ (.prod (LB 1568) (LB 32))) (ρ : Env (embedCtx Γ))
    {me L₁ L₂ : Nat} (he : EW e ρ ≤ me) (hL₁ : ((mapExpr e).eval ρ).1.length ≤ L₁) (hL₂ : ((mapExpr e).eval ρ).2.length ≤ L₂) :
    dynX AG DS (trL hw0 (.queryPrim .kemEncaps e)) ρ ≤ me + qBits2 w L₁ L₂ (capG (.inl .kemEncaps)) :=
  Nat.add_le_add he (q2_le hw0 capG (.inl .kemEncaps) _ 8 (by decide) _ _ hL₁ hL₂ rfl)

theorem gsupp_q_kemEncaps_len {Γ : List (Ty lSig)} (e : Expr lOps Γ (.prod (LB 1568) (LB 32))) (ρ : Env (embedCtx Γ))
    {sc : Bytes × Bytes} (hy : some sc ∈ gsupp _ AG (wireEval (trL hw0 (.queryPrim .kemEncaps e)) ρ)) :
    sc.1.length ≤ capG (.inl .kemEncaps) / 9 ∧ sc.2.length ≤ capG (.inl .kemEncaps) / 9 :=
  AutoPqCanonMiscDynX.layEnc_opt_pair_pb_len (m₁ := 32) (m₂ := 1568) (mem_gsupp_reSampQuery hw0 capG (.inl .kemEncaps) _ ρ hy)

theorem dynX_q_kemDecaps_le {Γ : List (Ty lSig)} (e : Expr lOps Γ (.prod (LB 3168) (LB 1568))) (ρ : Env (embedCtx Γ))
    {me L₁ L₂ : Nat} (he : EW e ρ ≤ me) (hL₁ : ((mapExpr e).eval ρ).1.length ≤ L₁) (hL₂ : ((mapExpr e).eval ρ).2.length ≤ L₂) :
    dynX AG DS (trL hw0 (.queryPrim .kemDecaps e)) ρ ≤ me + qBits2 w L₁ L₂ (capG (.inl .kemDecaps)) :=
  Nat.add_le_add he (q2_le hw0 capG (.inl .kemDecaps) _ 9 (by decide) _ _ hL₁ hL₂ rfl)

theorem gsupp_q_kemDecaps_len {Γ : List (Ty lSig)} (e : Expr lOps Γ (.prod (LB 3168) (LB 1568))) (ρ : Env (embedCtx Γ))
    {ss : Bytes} (hy : some ss ∈ gsupp _ AG (wireEval (trL hw0 (.queryPrim .kemDecaps e)) ρ)) :
    ss.length ≤ capG (.inl .kemDecaps) / 9 :=
  AutoPqCanonMiscDynX.layEnc_opt_pb_len (m := 32) (mem_gsupp_reSampQuery hw0 capG (.inl .kemDecaps) _ ρ hy)

theorem dynX_q_chainKdfSeed_le {Γ : List (Ty lSig)} (e : Expr lOps Γ (LB 32)) (ρ : Env (embedCtx Γ)) {me L : Nat}
    (he : EW e ρ ≤ me) (hL : ((mapExpr e).eval ρ).length ≤ L) :
    dynX AG DS (trL hw0 (.queryPrim .chainKdfSeed e)) ρ ≤ me + qBits1 w L (capG (.inr .chainKdfSeed)) :=
  Nat.add_le_add he (q1_le hw0 capG (.inr .chainKdfSeed) _ 12 (by decide) _ hL rfl)

theorem gsupp_q_chainKdfSeed_len {Γ : List (Ty lSig)} (e : Expr lOps Γ (LB 32)) (ρ : Env (embedCtx Γ)) {y : Bytes}
    (hy : y ∈ gsupp _ AG (wireEval (trL hw0 (.queryPrim .chainKdfSeed e)) ρ)) : y.length ≤ capG (.inr .chainKdfSeed) / 9 :=
  AutoPqCanonMiscDynX.bytes_len_of_pbLay (m := 32) (mem_gsupp_reSampQuery hw0 capG (.inr .chainKdfSeed) _ ρ hy)

theorem dynX_q_chainKdfNext_le {Γ : List (Ty lSig)} (e : Expr lOps Γ (LB 32)) (ρ : Env (embedCtx Γ)) {me L : Nat}
    (he : EW e ρ ≤ me) (hL : ((mapExpr e).eval ρ).length ≤ L) :
    dynX AG DS (trL hw0 (.queryPrim .chainKdfNext e)) ρ ≤ me + qBits1 w L (capG (.inr .chainKdfNext)) :=
  Nat.add_le_add he (q1_le hw0 capG (.inr .chainKdfNext) _ 13 (by decide) _ hL rfl)

theorem gsupp_q_chainKdfNext_len {Γ : List (Ty lSig)} (e : Expr lOps Γ (LB 32)) (ρ : Env (embedCtx Γ)) {y : Bytes}
    (hy : y ∈ gsupp _ AG (wireEval (trL hw0 (.queryPrim .chainKdfNext e)) ρ)) : y.length ≤ capG (.inr .chainKdfNext) / 9 :=
  AutoPqCanonMiscDynX.bytes_len_of_pbLay (m := 32) (mem_gsupp_reSampQuery hw0 capG (.inr .chainKdfNext) _ ρ hy)

theorem dynX_q_spqrInitSend_le {Γ : List (Ty lSig)} (e : Expr lOps Γ (.prod (LB 32) (LB 32))) (ρ : Env (embedCtx Γ))
    {me L₁ L₂ : Nat} (he : EW e ρ ≤ me) (hL₁ : ((mapExpr e).eval ρ).1.length ≤ L₁) (hL₂ : ((mapExpr e).eval ρ).2.length ≤ L₂) :
    dynX AG DS (trL hw0 (.queryPrim (.spqrInitSend 32 authMaxWireLen) e)) ρ ≤
      me + qBits2 w L₁ L₂ (capG (.inr (.spqrInitSend 32 8192))) :=
  Nat.add_le_add he (q2_le hw0 capG (.inr (.spqrInitSend 32 8192)) _ 14 (by decide) _ _ hL₁ hL₂ rfl)

theorem gsupp_q_spqrInitSend_len {Γ : List (Ty lSig)} (e : Expr lOps Γ (.prod (LB 32) (LB 32))) (ρ : Env (embedCtx Γ))
    {y : Bytes × Option Bytes × Bytes}
    (hy : some y ∈ gsupp _ AG (wireEval (trL hw0 (.queryPrim (.spqrInitSend 32 authMaxWireLen) e)) ρ)) :
    (∀ b, y.2.1 = some b → b.length ≤ capG (.inr (.spqrInitSend 32 8192)) / 9) ∧
    y.2.2.length ≤ capG (.inr (.spqrInitSend 32 8192)) / 9 := by
  have h := AutoPqCanonMiscDynX.layEnc_spqrInitSend_len (p := 32) (c := 8192)
    (mem_gsupp_reSampQuery hw0 capG (.inr (.spqrInitSend 32 8192)) _ ρ hy)
  exact ⟨fun b hb => by simpa [hb] using h.1, h.2⟩

theorem dynX_q_spqrInitRecv_le {Γ : List (Ty lSig)} (e : Expr lOps Γ (.prod (LB 32) (LB authMaxWireLen))) (ρ : Env (embedCtx Γ))
    {me L₁ L₂ : Nat} (he : EW e ρ ≤ me) (hL₁ : ((mapExpr e).eval ρ).1.length ≤ L₁) (hL₂ : ((mapExpr e).eval ρ).2.length ≤ L₂) :
    dynX AG DS (trL hw0 (.queryPrim (.spqrInitRecv 32 authMaxWireLen) e)) ρ ≤
      me + qBits2 w L₁ L₂ (capG (.inr (.spqrInitRecv 32 8192))) :=
  Nat.add_le_add he (q2_le hw0 capG (.inr (.spqrInitRecv 32 8192)) _ 15 (by decide) _ _ hL₁ hL₂ rfl)

theorem gsupp_q_spqrInitRecv_len {Γ : List (Ty lSig)} (e : Expr lOps Γ (.prod (LB 32) (LB authMaxWireLen)))
    (ρ : Env (embedCtx Γ)) {y : Bytes × Option Bytes}
    (hy : some y ∈ gsupp _ AG (wireEval (trL hw0 (.queryPrim (.spqrInitRecv 32 authMaxWireLen) e)) ρ)) :
    ∀ b, y.2 = some b → b.length ≤ capG (.inr (.spqrInitRecv 32 8192)) / 9 := fun b hb => by
  have h := AutoPqCanonMiscDynX.layEnc_spqrInitRecv_len (p := 32)
    (mem_gsupp_reSampQuery hw0 capG (.inr (.spqrInitRecv 32 8192)) _ ρ hy)
  simpa [hb] using h

theorem dynX_q_deriveMsgKeys_le {Γ : List (Ty lSig)} (e : Expr lOps Γ (.prod (LB 32) (.opt (LB 32))))
    (ρ : Env (embedCtx Γ)) {me L₁ L₂ : Nat} (he : EW e ρ ≤ me)
    (hL₁ : ((mapExpr e).eval ρ).1.length ≤ L₁) (hL₂ : ∀ b, ((mapExpr e).eval ρ).2 = some b → b.length ≤ L₂) :
    dynX AG DS (trL hw0 (.queryPrim (.deriveMsgKeys 32) e)) ρ ≤
      me + qBitsOpt2 w L₁ L₂ (capG (.inr (.deriveMsgKeys 32))) :=
  Nat.add_le_add he (qDmk_le hw0 capG 32 _ hL₁ hL₂)

theorem gsupp_q_deriveMsgKeys_len {Γ : List (Ty lSig)} (e : Expr lOps Γ (.prod (LB 32) (.opt (LB 32))))
    (ρ : Env (embedCtx Γ)) {mk : Bytes × Bytes × Bytes}
    (hy : mk ∈ gsupp _ AG (wireEval (trL hw0 (.queryPrim (.deriveMsgKeys 32) e)) ρ)) :
    mk.1.length + mk.2.1.length + mk.2.2.length ≤ capG (.inr (.deriveMsgKeys 32)) / 9 :=
  AutoPqCanonMiscDynX.layEnc_triple_pb_sum_len (m₁ := 32) (m₂ := 32) (m₃ := 16)
    (mem_gsupp_reSampQuery hw0 capG (.inr (.deriveMsgKeys 32)) _ ρ hy)

theorem dynX_q_aeadEnc_le {Γ : List (Ty lSig)}
    (e : Expr lOps Γ (.prod _root_.SignalPqxdh.LegacyCosted.msgKeysT (.prod (LB 8318) (LB authMaxMsgLen))))
    (ρ : Env (embedCtx Γ)) {me Lmk Lad Lpt : Nat} (he : EW e ρ ≤ me)
    (hmk : ((mapExpr e).eval ρ).1.1.length + ((mapExpr e).eval ρ).1.2.1.length + ((mapExpr e).eval ρ).1.2.2.length ≤ Lmk)
    (had : ((mapExpr e).eval ρ).2.1.length ≤ Lad) (hpt : ((mapExpr e).eval ρ).2.2.length ≤ Lpt) :
    dynX AG DS (trL hw0 (.queryPrim (.aeadEnc 8318 authMaxMsgLen authMaxWireLen) e)) ρ ≤
      me + qBitsAead w Lmk Lad Lpt (capG (.inr (.aeadEnc 8318 4096 8184))) + 6 :=
  dynX_bind_le (Nat.add_le_add he (qAead_le hw0 capG (.inr (.aeadEnc 8318 4096 8184)) _ 17 (by decide) _ _ _ hmk had hpt rfl))
    fun ct _ => widenPBE_exprWork_le hw0 capG (by decide) (.var .zero) (.cons ct ρ)

theorem gsupp_q_aeadEnc_len {Γ : List (Ty lSig)}
    (e : Expr lOps Γ (.prod _root_.SignalPqxdh.LegacyCosted.msgKeysT (.prod (LB 8318) (LB authMaxMsgLen))))
    (ρ : Env (embedCtx Γ)) {ct : Bytes}
    (hy : ct ∈ gsupp _ AG (wireEval (trL hw0 (.queryPrim (.aeadEnc 8318 authMaxMsgLen authMaxWireLen) e)) ρ)) :
    ct.length ≤ capG (.inr (.aeadEnc 8318 4096 8184)) / 9 := by
  obtain ⟨ct0, hct0, hret⟩ := mem_gsupp_bind hy; have hret' := mem_gsupp_pure hret
  change ct = (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.widenPBE tightWidths.encC authMaxWireLen (.var .zero)).eval (.cons ct0 ρ) at hret'
  rw [Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.widenPBE_eval (by decide)] at hret'; cases hret'
  exact AutoPqCanonMiscDynX.bytes_len_of_pbLay (m := 8184) (mem_gsupp_reSampQuery hw0 capG (.inr (.aeadEnc 8318 4096 8184)) (mapExpr e) ρ hct0)

theorem dynX_q_aeadDec_le {Γ : List (Ty lSig)}
    (e : Expr lOps Γ (.prod _root_.SignalPqxdh.LegacyCosted.msgKeysT (.prod (LB 8318) (LB authMaxWireLen))))
    (ρ : Env (embedCtx Γ)) {me Lmk Lad Lct : Nat} (he : EW e ρ ≤ me)
    (hmk : ((mapExpr e).eval ρ).1.1.length + ((mapExpr e).eval ρ).1.2.1.length + ((mapExpr e).eval ρ).1.2.2.length ≤ Lmk)
    (had : ((mapExpr e).eval ρ).2.1.length ≤ Lad) (hct : ((mapExpr e).eval ρ).2.2.length ≤ Lct) :
    dynX AG DS (trL hw0 (.queryPrim (.aeadDec 8318 authMaxWireLen authMaxWireLen) e)) ρ ≤
      me + qBitsAead w Lmk Lad Lct (capG (.inr (.aeadDec 8318 8192 32))) + 6 :=
  dynX_bind_le (Nat.add_le_add he (qAead_le hw0 capG (.inr (.aeadDec 8318 8192 32)) _ 18 (by decide) _ _ _ hmk had hct rfl))
    fun opt _ => match opt with
      | none => Nat.zero_le 6
      | some val => by
          let optVal : (Ty.opt (PB tightWidths.decM)).denote := some val
          change 0 + exprWork (DS).f (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.widenPBE tightWidths.decM authMaxWireLen (.var .zero)) (.cons val (.cons optVal ρ)) ≤ 6
          rw [Nat.zero_add]; exact widenPBE_exprWork_le hw0 capG (by decide) (.var .zero) (.cons val (.cons optVal ρ))

theorem gsupp_q_aeadDec_len {Γ : List (Ty lSig)}
    (e : Expr lOps Γ (.prod _root_.SignalPqxdh.LegacyCosted.msgKeysT (.prod (LB 8318) (LB authMaxWireLen))))
    (ρ : Env (embedCtx Γ)) {pt : Bytes}
    (hy : some pt ∈ gsupp _ AG (wireEval (trL hw0 (.queryPrim (.aeadDec 8318 authMaxWireLen authMaxWireLen) e)) ρ)) :
    pt.length ≤ capG (.inr (.aeadDec 8318 8192 32)) / 9 := by
  obtain ⟨opt0, hopt0, hret⟩ := mem_gsupp_bind hy; have hret' := mem_gsupp_pure hret
  cases opt0 with
  | none => cases hret'
  | some pt0 =>
      let optPt0 : (Ty.opt (PB tightWidths.decM)).denote := some pt0
      change some pt = some ((Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.widenPBE tightWidths.decM authMaxWireLen (.var .zero)).eval (.cons pt0 (.cons optPt0 ρ))) at hret'
      rw [Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.widenPBE_eval (by decide)] at hret'; cases Option.some.inj hret'
      exact AutoPqCanonMiscDynX.layEnc_opt_pb_len (m := 32) (mem_gsupp_reSampQuery hw0 capG (.inr (.aeadDec 8318 8192 32)) (mapExpr e) ρ hopt0)

end LegacyQueries

end LegacyLiftAndQueries

/-! ## 3b. `AuthHs` expressions, state key-length invariants, and monadic helpers -/

section AuthHsHelpers

open _root_.SignalPqxdh.LegacyCosted (B)
open _root_.SignalPqxdh.Security.ReductionDsl (authRespTy authStateTy handshakeHdrTy opkEntryTy
  preKeyBundleTy preKeyMsgTy principalEntryTy sessionIdTy spkBundleEntryTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (Ext FinTy RS SCS aBundle aCorr aDrKey
  aInitPrin aNone aPk aRecvHonest aRecvUnfresh aRootKdf aSendFresh aSendUnfresh anyMV bindV buIkB
  buMk buOpkB buPqspkB buPqspkId buPqspkSig buSpkB buSpkId buSpkSig buildSecretsE bytes2Eq
  caseOptV caseSumV checkSigsC checkSigsHC eAny eCaseOpt eCaseSum eFind eLet eLet2 eMap
  emptyAuthStE encEC encKEM findHonestC findHonestHC findMV firstMsgADE genOpkB genSpkB getDBytes
  hdEkAPk hdIkAPk hdKemCt hdMk hdOpkId hdPqspkId hdSpkId hkdfOrRoC initPrinB isAdvRegC isGameOpkC
  isGameOpkHC isGameSpkC isGameSpkHC isSomeE koskBundleOkC koskBundleOkHC koskSenderOkC
  kyberCheckE kyberEq letV nat2Eq nat3Eq natEq oeConsumed oeMk oeOpkPk oeOpkSk oeUpd onBase
  optBytesEq optFst optSnd optU32Eq pauseTy pdBu pdM0 pdM1 pdSid pdUI peCorrupted peIkAPk
  peIkSignPk peMk peSecIKA0 peSecIKAsign peUpd pmAeadCt pmEphAPk pmHdr pmPqMsg preCheckC
  preCheckHC recvB recvQTy recvTailC registerB resolveSigPkC resolveSigPkHC rootRoC rrCt rs
  sbMk sbPqspkPk sbPqspkSig sbPqspkSk sbRevealed sbSpkPk sbSpkSig sbSpkSk scBase scChosen scCnt
  scIR scMk scRR scSIdx scTB scTPk scTSk scUpd seMk sendGuardE sendQTy shcrExtractC shcrFinC
  shcrGenSpkB shcrStTy sidEq stAdv stHasWon stKyb stMk stOpks stPrin stRNE stROE stRo stRoot
  stSNE stSOE stSecb stSess stSpks stUpd stUsedN stUsedO stUsedS tryPauseC v)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHs
  (recvKB recvTailKC shcrAcceptKB shcrFinishSendKC shcrResumeKC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHsH
  (shcrSendKC)

/-- Syntactic check on legacy `pqxdhOps` expressions containing zero `Expr.op` nodes. -/
@[expose] def legacyNoOpB : {Γ : List (Ty lSig)} → {t : Ty lSig} → Expr lOps Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op _ _ => false
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => legacyNoOpB a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b | _, _, .findB _ a b | _, _, .anyB _ a b
  | _, _, .mapB _ a b => legacyNoOpB a && legacyNoOpB b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .foldrB _ c a b
  | _, _, .tset c a b => legacyNoOpB c && legacyNoOpB a && legacyNoOpB b

private theorem legacyNoOpB_mapExpr :
    ∀ {Γ : List (Ty lSig)} {t : Ty lSig} (e : Expr lOps Γ t),
      legacyNoOpB e = true → exprOpsB (fun _ => false) (mapExpr e) = true
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _ | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op _ _, h => nomatch h
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h | _, _, .fst a, h
  | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h | _, _, .some a, h | _, _, .len a, h
  | _, _, .tconst a, h => legacyNoOpB_mapExpr a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h | _, _, .and a b, h
  | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h | _, _, .appendL _ a b, h
  | _, _, .tget a b, h | _, _, .letE a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h => by
      simp only [legacyNoOpB, Bool.and_eq_true] at h
      simp only [mapExpr, exprOpsB, legacyNoOpB_mapExpr a h.1, legacyNoOpB_mapExpr b h.2, Bool.and_self]
  | _, _, .ite c a b, h | _, _, .caseOpt c a b, h | _, _, .caseSum c a b, h
  | _, _, .foldrB _ c a b, h | _, _, .tset c a b, h => by
      simp only [legacyNoOpB, Bool.and_eq_true] at h
      simp only [mapExpr, exprOpsB, legacyNoOpB_mapExpr c h.1.1, legacyNoOpB_mapExpr a h.1.2, legacyNoOpB_mapExpr b h.2, Bool.and_self]

private theorem pbytesCatCost_mono {m₁ m₂ n₁ n₂ a₁ a₂ b₁ b₂ : Nat}
    (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    pbytesCatCost m₁ n₁ a₁ b₁ ≤ pbytesCatCost m₂ n₂ a₂ b₂ := by
  unfold pbytesCatCost
  have := Nat.div_le_div_right (c := 32) (show a₁ + 31 ≤ a₂ + 31 by omega)
  have := Nat.div_le_div_right (c := 32) (show b₁ + 31 ≤ b₂ + 31 by omega)
  have := Nat.div_le_div_right (c := 32) (show a₁ + b₁ + 31 ≤ a₂ + b₂ + 31 by omega); omega

@[simp] theorem pnat_val_authMaxMsgLen : (authMaxMsgLen : ℕ) = 4096 := rfl
@[simp] theorem pnat_val_authMaxWireLen : (authMaxWireLen : ℕ) = 8192 := rfl

macro "pnat_omega" : tactic => `(tactic| (
  try simp only [PNat.add_coe, PNat.val_ofNat, pnat_val_authMaxMsgLen, pnat_val_authMaxWireLen,
    List.length_cons, List.length_nil, Nat.reduceAdd]
  omega))

@[simp] theorem eval_mapExpr_unit {Γ : List (Ty lSig)} (ρ : Env (embedCtx Γ)) : (mapExpr (.unit : Expr lOps Γ .unit)).eval ρ = () := rfl
@[simp] theorem eval_mapExpr_bool {Γ : List (Ty lSig)} (b : Bool) (ρ : Env (embedCtx Γ)) : (mapExpr (.bool b : Expr lOps Γ .bool)).eval ρ = b := rfl
@[simp] theorem eval_mapExpr_nat {Γ : List (Ty lSig)} (n : Nat) (ρ : Env (embedCtx Γ)) : (mapExpr (.nat n : Expr lOps Γ .nat)).eval ρ = n := rfl
@[simp] theorem eval_mapExpr_fst {Γ : List (Ty lSig)} {a b : Ty lSig} (e : Expr lOps Γ (.prod a b)) (ρ : Env (embedCtx Γ)) :
    (mapExpr (.fst e)).eval ρ = ((mapExpr e).eval ρ).1 := rfl
@[simp] theorem eval_mapExpr_snd {Γ : List (Ty lSig)} {a b : Ty lSig} (e : Expr lOps Γ (.prod a b)) (ρ : Env (embedCtx Γ)) :
    (mapExpr (.snd e)).eval ρ = ((mapExpr e).eval ρ).2 := rfl
@[simp] theorem eval_mapExpr_pair {Γ : List (Ty lSig)} {a b : Ty lSig} (e₁ : Expr lOps Γ a) (e₂ : Expr lOps Γ b) (ρ : Env (embedCtx Γ)) :
    (mapExpr (.pair e₁ e₂)).eval ρ = ((mapExpr e₁).eval ρ, (mapExpr e₂).eval ρ) := rfl
@[simp] theorem eval_mapExpr_some {Γ : List (Ty lSig)} {a : Ty lSig} (e : Expr lOps Γ a) (ρ : Env (embedCtx Γ)) :
    (mapExpr (.some e)).eval ρ = some ((mapExpr e).eval ρ) := rfl
@[simp] theorem eval_mapExpr_none {Γ : List (Ty lSig)} {a : Ty lSig} (ρ : Env (embedCtx Γ)) :
    (mapExpr (.none : Expr lOps Γ (.opt a))).eval ρ = none := rfl
@[simp] theorem eval_mapExpr_inl {Γ : List (Ty lSig)} {a b : Ty lSig} (e : Expr lOps Γ a) (ρ : Env (embedCtx Γ)) :
    (mapExpr (.inl e : Expr lOps Γ (.sum a b))).eval ρ = .inl ((mapExpr e).eval ρ) := rfl
@[simp] theorem eval_mapExpr_inr {Γ : List (Ty lSig)} {a b : Ty lSig} (e : Expr lOps Γ b) (ρ : Env (embedCtx Γ)) :
    (mapExpr (.inr e : Expr lOps Γ (.sum a b))).eval ρ = .inr ((mapExpr e).eval ρ) := rfl
@[simp] theorem eval_mapExpr_ite {Γ : List (Ty lSig)} {a : Ty lSig} (c : Expr lOps Γ .bool) (t f : Expr lOps Γ a) (ρ : Env (embedCtx Γ)) :
    (mapExpr (.ite c t f)).eval ρ = if (mapExpr c).eval ρ then (mapExpr t).eval ρ else (mapExpr f).eval ρ := rfl
@[simp] theorem eval_mapExpr_cons {Γ : List (Ty lSig)} {a : Ty lSig} (h : Expr lOps Γ a) (t : Expr lOps Γ (.list a)) (ρ : Env (embedCtx Γ)) :
    (mapExpr (.cons h t)).eval ρ = (mapExpr h).eval ρ :: (mapExpr t).eval ρ := rfl
@[simp] theorem eval_mapExpr_nil {Γ : List (Ty lSig)} {a : Ty lSig} (ρ : Env (embedCtx Γ)) :
    (mapExpr (.nil : Expr lOps Γ (.list a))).eval ρ = [] := rfl
@[simp] theorem eval_mapExpr_not {Γ : List (Ty lSig)} (e : Expr lOps Γ .bool) (ρ : Env (embedCtx Γ)) :
    (mapExpr (.not e)).eval ρ = !(mapExpr e).eval ρ := rfl
@[simp] theorem eval_mapExpr_and {Γ : List (Ty lSig)} (a b : Expr lOps Γ .bool) (ρ : Env (embedCtx Γ)) :
    (mapExpr (.and a b)).eval ρ = ((mapExpr a).eval ρ && (mapExpr b).eval ρ) := rfl
@[simp] theorem eval_mapExpr_eqN {Γ : List (Ty lSig)} (a b : Expr lOps Γ .nat) (ρ : Env (embedCtx Γ)) :
    (mapExpr (.eqN a b)).eval ρ = decide ((mapExpr a).eval ρ = (mapExpr b).eval ρ) := rfl
@[simp] theorem eval_mapExpr_bytesLen {Γ : List (Ty lSig)} {m : ℕ+} (a : Expr lOps Γ (B m)) (ρ : Env (embedCtx Γ)) :
    (mapExpr (.bytesLen a)).eval ρ = ((mapExpr a).eval ρ).length := rfl
@[simp] theorem eval_mapExpr_bytesCons {Γ : List (Ty lSig)} {m : ℕ+} (hd : UInt8) (a : Expr lOps Γ (B m)) (ρ : Env (embedCtx Γ)) :
    (mapExpr (.bytesCons hd a)).eval ρ = hd :: (mapExpr a).eval ρ := rfl
@[simp] theorem eval_mapExpr_bytesAppend {Γ : List (Ty lSig)} {m n : ℕ+} (a : Expr lOps Γ (B m)) (b : Expr lOps Γ (B n)) (ρ : Env (embedCtx Γ)) :
    (mapExpr (.bytesAppend a b)).eval ρ = (mapExpr a).eval ρ ++ (mapExpr b).eval ρ := rfl
@[simp] theorem eval_mapExpr_bytesVarint {Γ : List (Ty lSig)} (k : Expr lOps Γ .nat) (ρ : Env (embedCtx Γ)) :
    (mapExpr (.bytesVarint k)).eval ρ = _root_.SignalPqxdh.pbVarint ((mapExpr k).eval ρ) := rfl
@[simp] theorem eval_mapExpr_litBytes {Γ : List (Ty lSig)} (m : ℕ+) (bs : Bytes) (ρ : Env (embedCtx Γ)) :
    (mapExpr (.litBytes m bs)).eval ρ = bs := rfl
@[simp] theorem eval_mapExpr_letE {Γ : List (Ty lSig)} {a b : Ty lSig} (x : Expr lOps Γ a) (body : Expr lOps (a :: Γ) b) (ρ : Env (embedCtx Γ)) :
    (mapExpr (.letE x body)).eval ρ = (mapExpr body).eval (envConsL ((mapExpr x).eval ρ) ρ) := rfl
@[simp] theorem eval_mapExpr_eCaseOpt {Γ : List (Ty lSig)} {a b : Ty lSig}
    (o : Expr lOps Γ (.opt a)) (kn : Expr lOps Γ b) (ks : Var (a :: Γ) a → Expr lOps (a :: Γ) b) (ρ : Env (embedCtx Γ)) :
    (mapExpr (eCaseOpt o kn ks)).eval ρ = match (mapExpr o).eval ρ with
      | none => (mapExpr kn).eval ρ | some val => (mapExpr (ks .vz)).eval (envConsL val ρ) := by
  unfold eCaseOpt; dsimp only [mapExpr, Expr.eval]; cases (mapExpr o).eval ρ <;> rfl
@[simp] theorem eval_mapExpr_var_vz {Δ : List (Ty lSig)} {τ : Ty lSig} (a : (embedTy τ).denote) (ρ : Env (embedCtx Δ)) :
    (mapExpr (.var (.vz : Var (τ :: Δ) τ))).eval (envConsL a ρ) = a := rfl
@[simp] theorem eval_mapExpr_var_vs {Δ : List (Ty lSig)} {σ τ : Ty lSig} (w : Var Δ τ) (a : (embedTy σ).denote) (ρ : Env (embedCtx Δ)) :
    (mapExpr (.var (.vs w : Var (σ :: Δ) τ))).eval (envConsL a ρ) = (mapExpr (.var w)).eval ρ := rfl
@[simp] theorem eval_mapExpr_v_vz {Δ : List (Ty lSig)} {τ : Ty lSig} (a : (embedTy τ).denote) (ρ : Env (embedCtx Δ)) :
    (mapExpr (@v (τ :: Δ) (τ :: Δ) τ Ext.refl .vz)).eval (envConsL a ρ) = a := rfl
@[simp] theorem eval_mapExpr_v_step {Γ Δ : List (Ty lSig)} {σ τ : Ty lSig} [inst : Ext Γ Δ]
    (x : Var Γ τ) (a : (embedTy σ).denote) (ρ : Env (embedCtx Δ)) :
    (mapExpr (@v Γ (σ :: Δ) τ (@Ext.step Γ Δ σ inst) x)).eval (envConsL a ρ) = (mapExpr (@v Γ Δ τ inst x)).eval ρ := rfl

theorem mapExpr_eFind_mem {Γ : List (Ty lSig)} {a : Ty lSig} (K : Nat)
    (l : Expr lOps Γ (.list a)) (p : Var (a :: Γ) a → Expr lOps (a :: Γ) .bool) (ρ : Env (embedCtx Γ))
    {val : (embedTy a).denote} (h : (mapExpr (eFind K l p)).eval ρ = some val) : val ∈ (mapExpr l).eval ρ :=
  mapExpr_findB_mem K l (p .vz) ρ h

theorem eval_getDBytes_len_le {m : ℕ+} {Γ : List (Ty lSig)} (o : Expr lOps Γ (.opt (B m)))
    (ρ : Env (embedCtx Γ)) {L : Nat} (hL : ∀ b, (mapExpr o).eval ρ = some b → b.length ≤ L) :
    ((mapExpr (getDBytes o)).eval ρ).length ≤ L := by
  unfold getDBytes eCaseOpt; dsimp only [mapExpr, Expr.eval]
  cases h : (mapExpr o).eval ρ with | none => exact Nat.zero_le L | some b => exact hL b h

theorem eval_encEC_len_le {Γ : List (Ty lSig)} (pk : Expr lOps Γ (B 32)) (ρ : Env (embedCtx Γ)) {L : Nat}
    (hL : ((mapExpr pk).eval ρ).length ≤ L) : ((mapExpr (encEC pk)).eval ρ).length ≤ L + 1 := by
  change (_root_.SignalPqxdh.TAG_EC_DJB :: (mapExpr pk).eval ρ).length ≤ L + 1; rw [List.length_cons]; omega

theorem eval_encKEM_len_le {Γ : List (Ty lSig)} (pk : Expr lOps Γ (B 1568)) (ρ : Env (embedCtx Γ)) {L : Nat}
    (hL : ((mapExpr pk).eval ρ).length ≤ L) : ((mapExpr (encKEM pk)).eval ρ).length ≤ L + 1 := by
  change (_root_.SignalPqxdh.TAG_KYBER_1024 :: (mapExpr pk).eval ρ).length ≤ L + 1; rw [List.length_cons]; omega

@[expose] def kyberCheckCost (w K Lek : Nat) : Nat := K * (2 * pu32EqCost + pbytesEqCost w 32 32 Lek)

@[expose] def buildSecretsCost (L1 L2 L3 L4 Lss : Nat) : Nat :=
  pbytesLitCost 32 32 + pbytesCatCost 32 32 32 L1 + pbytesCatCost 64 32 (32 + L1) L2 +
  pbytesCatCost 96 32 (32 + L1 + L2) L3 + pbytesCatCost 128 32 (32 + L1 + L2 + L3) L4 +
  pbytesCatCost 160 32 (32 + L1 + L2 + L3 + L4) Lss + 6

theorem eval_buildSecretsE_len_le {Γ : List (Ty lSig)} (dh1 dh2 dh3 : Expr lOps Γ (B 32))
    (dh4? : Expr lOps Γ (.opt (B 32))) (ss : Expr lOps Γ (B 32)) (ρ : Env (embedCtx Γ)) {L1 L2 L3 L4 Lss : Nat}
    (h1 : ((mapExpr dh1).eval ρ).length ≤ L1) (h2 : ((mapExpr dh2).eval ρ).length ≤ L2)
    (h3 : ((mapExpr dh3).eval ρ).length ≤ L3) (h4 : ∀ b, (mapExpr dh4?).eval ρ = some b → b.length ≤ L4)
    (hss : ((mapExpr ss).eval ρ).length ≤ Lss) :
    ((mapExpr (buildSecretsE dh1 dh2 dh3 dh4? ss)).eval ρ).length ≤ 32 + L1 + L2 + L3 + L4 + Lss := by
  let bf : List UInt8 := _root_.SignalPqxdh.F_X25519
  let b1 : List UInt8 := (mapExpr dh1).eval ρ; let b2 : List UInt8 := (mapExpr dh2).eval ρ
  let b3 : List UInt8 := (mapExpr dh3).eval ρ; let bss : List UInt8 := (mapExpr ss).eval ρ
  have hF : bf.length = 32 := by decide
  have hb1 : b1.length ≤ L1 := h1; have hb2 : b2.length ≤ L2 := h2
  have hb3 : b3.length ≤ L3 := h3; have hbss : bss.length ≤ Lss := hss
  unfold buildSecretsE eLet2 eLet eCaseOpt v; dsimp only [mapExpr, Expr.eval, Env.get, Ext.step, Ext.refl]
  cases hd : (mapExpr dh4?).eval ρ with
  | none =>
      change (bf ++ b1 ++ b2 ++ b3 ++ bss).length ≤ _
      simp only [List.length_append, hF]; omega
  | some b =>
      let b4 : List UInt8 := b; have hb4 : b4.length ≤ L4 := h4 b hd
      change (bf ++ b1 ++ b2 ++ b3 ++ b4 ++ bss).length ≤ _
      simp only [List.length_append, hF]; omega

@[expose] def firstMsgADLen (LikA LikB Leph Lpq : Nat) : Nat :=
  LikA + LikB + bits (Leph + 1) + Leph + 10 + (bits Lpq + Lpq + 2)

@[expose] def firstMsgADCost (LikA LikB Leph Lpq : Nat) : Nat :=
  let Lhdr := LikA + LikB + bits (Leph + 1) + Leph + 10
  let Ltail := bits Lpq + Lpq + 2
  (pbytesConsCost 32 LikA + pbytesConsCost 32 LikB + pbytesCatCost 33 33 (LikA + 1) (LikB + 1) +
    pbytesLitCost 1 1 + pbytesCatCost 66 1 (LikA + LikB + 2) 1 +
    (pbytesConsCost 32 Leph + pbytesLenCost + pbVarintCost (Leph + 1) +
      pbytesCatCost 10 33 (bits (Leph + 1) + 1) (Leph + 1) + pbytesConsCost 43 (bits (Leph + 1) + Leph + 2)) +
    pbytesCatCost 67 44 (LikA + LikB + 3) (bits (Leph + 1) + Leph + 3) +
    pbytesLitCost 4 4 + pbytesCatCost 111 4 (LikA + LikB + bits (Leph + 1) + Leph + 6) 4) +
  (pbytesLenCost + pbytesLitCost 8203 0 +
    (pbytesLenCost + pbVarintCost Lpq + pbytesCatCost 10 8192 (bits Lpq + 1) Lpq + pbytesConsCost 8202 (bits Lpq + Lpq + 1))) +
  pbytesCatCost 115 8203 Lhdr Ltail

private theorem pbVarint_len_le_of_le {k L : Nat} (hk : k ≤ L) :
    (_root_.SignalPqxdh.pbVarint k).length ≤ bits L + 1 := by
  have := Computational.Proofs.ReductionDsl.AtomicSizeHonest.pbVarint_length_le_bits k
  have : bits k ≤ bits L := by unfold bits; have := Nat.log_mono_right (b := 2) hk; omega
  omega

theorem eval_firstMsgADE_len_le {Γ : List (Ty lSig)}
    (ikA ikB eph : Expr lOps Γ (B 32)) (pq : Expr lOps Γ (B authMaxWireLen))
    (ρ : Env (embedCtx Γ)) {LikA LikB Leph Lpq : Nat}
    (ha : ((mapExpr ikA).eval ρ).length ≤ LikA) (hb : ((mapExpr ikB).eval ρ).length ≤ LikB)
    (he : ((mapExpr eph).eval ρ).length ≤ Leph) (hpq : ((mapExpr pq).eval ρ).length ≤ Lpq) :
    ((mapExpr (firstMsgADE ikA ikB eph pq)).eval ρ).length ≤ firstMsgADLen LikA LikB Leph Lpq := by
  let ba : List UInt8 := (mapExpr ikA).eval ρ; let bb : List UInt8 := (mapExpr ikB).eval ρ
  let be : List UInt8 := (mapExpr eph).eval ρ; let bpq : List UInt8 := (mapExpr pq).eval ρ
  let v1 : List UInt8 := _root_.SignalPqxdh.pbVarint (be.length + 1)
  let v2 : List UInt8 := _root_.SignalPqxdh.pbVarint bpq.length
  have hba : ba.length ≤ LikA := ha; have hbb : bb.length ≤ LikB := hb
  have hbe : be.length ≤ Leph := he; have hbpq : bpq.length ≤ Lpq := hpq
  have hv1 : v1.length ≤ bits (Leph + 1) + 1 := pbVarint_len_le_of_le (by omega)
  have hv2 : v2.length ≤ bits Lpq + 1 := pbVarint_len_le_of_le hbpq
  unfold firstMsgADE firstMsgADLen encEC; dsimp only [mapExpr, Expr.eval, Env.get, ReductionDsl.Var.vz]
  change (((_root_.SignalPqxdh.TAG_EC_DJB :: ba) ++ (_root_.SignalPqxdh.TAG_EC_DJB :: bb) ++
    ([0x44] : List UInt8) ++ ((8 * 1 + 2 : Nat).toUInt8 :: (v1 ++ (_root_.SignalPqxdh.TAG_EC_DJB :: be))) ++
    ([0x10, 0x00, 0x18, 0x00] : List UInt8)) ++
    (if decide (bpq.length = 0) then ([] : List UInt8)
     else (8 * 5 + 2 : Nat).toUInt8 :: (v2 ++ bpq))).length ≤ _
  split_ifs <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

/-! ### State & Pause Key-Length Invariants -/

abbrev stValTy : Type := (embedTy authStateTy).denote
abbrev shcrValTy : Type := (embedTy shcrStTy).denote
abbrev pauseValTy : Type := (embedTy pauseTy).denote

/-- Stored-key & RO-cache byte-length invariant on `authStateTy` values. -/
structure ShcrBaseKeyBounds (L_ecPk L_kemPk L_kemSk L_roKey L_rtKey : Nat) (st : stValTy) : Prop where
  prin_ok : ∀ p ∈ st.2.2.1, p.2.1.length ≤ 32 ∧ p.2.2.1.length ≤ L_ecPk ∧ p.2.2.2.1.length ≤ 32 ∧ p.2.2.2.2.1.length ≤ L_ecPk
  spks_ok : ∀ b ∈ st.2.2.2.1, b.2.1.length ≤ 32 ∧ b.2.2.1.length ≤ L_ecPk ∧ b.2.2.2.2.1.length ≤ L_kemSk ∧ b.2.2.2.2.2.1.length ≤ L_kemPk
  opks_ok : ∀ o ∈ st.2.2.2.2.1, o.2.1.length ≤ 32 ∧ o.2.2.1.length ≤ L_ecPk
  ro_ok : ∀ e ∈ st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, e.1.length ≤ L_roKey ∧ e.2.1.length ≤ 32 ∧ e.2.2.1.length ≤ 32 ∧ e.2.2.2.length ≤ 32
  root_ok : ∀ e ∈ st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, e.1.1.length ≤ L_rtKey ∧ e.1.2.length ≤ L_rtKey ∧ e.2.1.length ≤ 32 ∧ e.2.2.length ≤ 32

/-- Full state key-length invariant on `shcrStTy` values (`s.1` in `canonAuShcrR2`). -/
structure ShcrStKeyBounds (L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt : Nat) (s : shcrValTy) : Prop where
  base_ok : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey s.1
  tpk_ok : s.2.2.1.length ≤ L_kemPk
  tsk_ok : s.2.2.2.1.length ≤ L_kemSk
  rr_ok : ∀ r ∈ s.2.2.2.2.2.2.1, r.2.2.2.2.1.length ≤ L_rrCt

/-- Pause-payload byte-length invariant on `pauseTy` values. -/
structure ShcrPauseKeyBounds (L_ecPk L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt : Nat) (d : pauseValTy) : Prop where
  bu_ik : d.2.1.1.length ≤ L_qIk
  bu_spk : d.2.1.2.2.1.length ≤ L_qSpk
  bu_spkSig : d.2.1.2.2.2.1.length ≤ L_qSig
  bu_opk : ∀ o, d.2.1.2.2.2.2.1 = some o → o.2.length ≤ L_qOpk
  bu_pqspk : d.2.1.2.2.2.2.2.2.1.length ≤ L_qPqspk
  bu_pqspkSig : d.2.1.2.2.2.2.2.2.2.length ≤ L_qSig
  m0_ok : d.2.2.1.1.length ≤ L_pt
  m1_ok : d.2.2.1.2.length ≤ L_pt
  ue_sk : d.2.2.2.1.1.length ≤ 32
  ue_pk : d.2.2.2.1.2.1.length ≤ L_ecPk
  pt_ok : d.2.2.2.2.2.length ≤ L_pt

@[expose] def hkdfOrRoCost (w K Lsec : Nat) : Nat := K * pbytesEqCost w 192 192 Lsec + sampDrKey96Cost
@[expose] def rootRoCost (w K Lrk Ldh : Nat) : Nat :=
  K * (pbytesEqCost w 32 32 Lrk + pbytesEqCost w 32 32 Ldh) + (sampBytes32Cost + sampBytes32Cost)

section AuthHsBounds
variable {w : Nat} (hw0 : 0 < w) (capG : AuthPTag → Nat)
local notation "DS" => pqAuthBitsSiteD w hw0 capG
local notation "AG" => ansG hw0 capG
local notation "EW" => ewL hw0 capG

theorem ewL_eq_zero_of_noOp {Γ : List (Ty lSig)} {t : Ty lSig} (e : Expr lOps Γ t)
    (h : legacyNoOpB e = true) (ρ : Env (embedCtx Γ)) : EW e ρ = 0 :=
  exprWork_eq_zero_of_opsB (DS).f (mapExpr e) (legacyNoOpB_mapExpr e h) ρ

theorem ewL_anyB_fuel_le {Γ : List (Ty lSig)} {a : Ty lSig} (K : Nat) (l : Expr lOps Γ (.list a))
    (p : Expr lOps (a :: Γ) .bool) (ρ : Env (embedCtx Γ)) {ml C : Nat} (hl : EW l ρ ≤ ml)
    (hp : ∀ x ∈ (mapExpr l).eval ρ, EW p (envConsL x ρ) ≤ C) : EW (.anyB K l p) ρ ≤ ml + K * C :=
  (ewL_anyB_le hw0 capG K l p ρ hl hp).trans (Nat.add_le_add_left (Nat.mul_le_mul_right C (Nat.min_le_left K _)) ml)

theorem ewL_findB_fuel_le {Γ : List (Ty lSig)} {a : Ty lSig} (K : Nat) (l : Expr lOps Γ (.list a))
    (p : Expr lOps (a :: Γ) .bool) (ρ : Env (embedCtx Γ)) {ml C : Nat} (hl : EW l ρ ≤ ml)
    (hp : ∀ x ∈ (mapExpr l).eval ρ, EW p (envConsL x ρ) ≤ C) : EW (.findB K l p) ρ ≤ ml + K * C :=
  (ewL_findB_le hw0 capG K l p ρ hl hp).trans (Nat.add_le_add_left (Nat.mul_le_mul_right C (Nat.min_le_left K _)) ml)

theorem dynX_trL_findM_fuel_le {Γ : List (Ty lSig)} {a : Ty lSig} (K : Nat) (l : Expr lOps Γ (.list a))
    (p : Comp lOps lIface (a :: Γ) .bool) (ρ : Env (embedCtx Γ)) {m c : Nat} (hl : EW l ρ ≤ m)
    (hp : ∀ x ∈ (mapExpr l).eval ρ, dynX AG DS (trL hw0 p) (envConsL x ρ) ≤ c) :
    dynX AG DS (trL hw0 (.findM K l p)) ρ ≤ m + K * c :=
  (AutoPqCanonMiscDynX.dynX_findM_le_min hl hp).trans (Nat.add_le_add_left (Nat.mul_le_mul_right c (Nat.min_le_left K _)) m)

theorem dynX_trL_anyM_fuel_le {Γ : List (Ty lSig)} {a : Ty lSig} (K : Nat) (l : Expr lOps Γ (.list a))
    (p : Comp lOps lIface (a :: Γ) .bool) (ρ : Env (embedCtx Γ)) {m c : Nat} (hl : EW l ρ ≤ m)
    (hp : ∀ x ∈ (mapExpr l).eval ρ, dynX AG DS (trL hw0 p) (envConsL x ρ) ≤ c) :
    dynX AG DS (trL hw0 (.anyM K l p)) ρ ≤ m + K * c :=
  (AutoPqCanonMiscDynX.dynX_anyM_le_min hl hp).trans (Nat.add_le_add_left (Nat.mul_le_mul_right c (Nat.min_le_left K _)) m)

theorem ewL_getDBytes_le {m : ℕ+} {Γ : List (Ty lSig)} (o : Expr lOps Γ (.opt (B m)))
    (ρ : Env (embedCtx Γ)) {mo : Nat} (ho : EW o ρ ≤ mo) : EW (getDBytes o) ρ ≤ mo + pbytesLitCost m.val 0 :=
  ewL_caseOpt_le hw0 capG o _ _ ρ ho (fun _ => ewL_litBytes_le hw0 capG m [] ρ) (fun _ _ => Nat.zero_le _)

@[simp] theorem ewL_v {Γ Δ : List (Ty lSig)} {τ : Ty lSig} [Ext Γ Δ] (x : Var Γ τ) (ρ : Env (embedCtx Δ)) :
    EW (v x) ρ = 0 := rfl

@[simp] theorem ewL_optSnd_eq {Γ : List (Ty lSig)} {a b : Ty lSig} (o : Expr lOps Γ (.opt (.prod a b)))
    (ρ : Env (embedCtx Γ)) : EW (optSnd o) ρ = EW o ρ := by
  unfold optSnd eCaseOpt; change EW o ρ + Option.elim ((mapExpr o).eval ρ) 0 (fun _ => 0) = EW o ρ
  cases (mapExpr o).eval ρ <;> simp

theorem ewL_optU32Eq_le {Γ : List (Ty lSig)} (a b : Expr lOps Γ (.opt .u32)) (ρ : Env (embedCtx Γ))
    {ma mb : Nat} (ha : EW a ρ ≤ ma) (hb : EW b ρ ≤ mb) : EW (optU32Eq a b) ρ ≤ ma + mb + pu32EqCost :=
  ewL_letE_le hw0 capG (.pair a b) _ ρ (Nat.add_le_add ha hb) <|
    ewL_letE_zero hw0 capG _ _ _ le_rfl <| ewL_letE_zero hw0 capG _ _ _ le_rfl <|
    ewL_caseOpt_zero hw0 capG _ _ _ _ le_rfl
      (fun _ => ewL_caseOpt_zero hw0 capG _ _ _ _ le_rfl (fun _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _))
      (fun _ _ => ewL_caseOpt_zero hw0 capG _ _ _ _ le_rfl (fun _ => Nat.zero_le _)
        (fun _ _ => (ewL_u32Beq_le hw0 capG _ _ _ (ma := 0) (mb := 0) le_rfl le_rfl).trans (by omega)))

private theorem ewL_bytes2Eq_right_zero_le {m₁ m₂ : ℕ+} {Γ : List (Ty lSig)}
    (a b : Expr lOps Γ (.prod (B m₁) (B m₂))) (ρ : Env (embedCtx Γ)) {L₁ L₂ : Nat}
    (ha : EW a ρ = 0) (hb : EW b ρ = 0)
    (hL₁ : ((mapExpr b).eval ρ).1.length ≤ L₁) (hL₂ : ((mapExpr b).eval ρ).2.length ≤ L₂) :
    EW (bytes2Eq a b) ρ ≤ pbytesEqCost w m₁.val m₁.val L₁ + pbytesEqCost w m₂.val m₂.val L₂ := by
  have := ewL_bytesBeq_right_le hw0 capG (.fst a) (.fst b) ρ ha.le hb.le hL₁
  have := ewL_bytesBeq_right_le hw0 capG (.snd a) (.snd b) ρ ha.le hb.le hL₂
  change EW (.bytesBeq (.fst a) (.fst b)) ρ + EW (.bytesBeq (.snd a) (.snd b)) ρ ≤ _; omega

theorem ewL_kyberCheckE_le {Γ : List (Ty lSig)} (K : Nat)
    (used : Expr lOps Γ (.list (.prod .nat (.prod .u32 (.prod .u32 (B 32))))))
    (entry : Expr lOps Γ (.prod .nat (.prod .u32 (.prod .u32 (B 32)))))
    (ρ : Env (embedCtx Γ)) {Lek : Nat} (hu : EW used ρ = 0) (he : EW entry ρ = 0)
    (hLek : ((mapExpr entry).eval ρ).2.2.2.length ≤ Lek) :
    EW (kyberCheckE K used entry) ρ ≤ kyberCheckCost w K Lek := by
  unfold kyberCheckE kyberCheckCost eLet2 eLet eAny
  refine ewL_letE_zero' hw0 capG (.pair used entry) _ ρ (by change EW used ρ + EW entry ρ ≤ 0; rw [hu, he]) fun ue hue =>
    ewL_letE_zero' hw0 capG _ _ _ le_rfl fun _ _ => ewL_letE_zero' hw0 capG _ _ _ le_rfl fun e0 he0 => ?_
  have he0L : e0.2.2.2.length ≤ Lek := by
    have h1 : e0 = (mapExpr entry).eval ρ := by rw [he0]; dsimp only [mapExpr, Expr.eval, Env.get, v, Ext.step, Ext.refl]; rw [hue]; rfl
    simpa only [h1] using hLek
  refine ewL_ite_branches_zero hw0 capG _ _ _ _ ((ewL_anyB_fuel_le hw0 capG K _ _ _ (ml := 0) le_rfl
    (C := 2 * pu32EqCost + pbytesEqCost w 32 32 Lek) fun _ _ => ?_).trans (by omega)) (Nat.zero_le 0) (Nat.zero_le 0)
  unfold kyberEq natEq Expr.boolAnd; simp only [ewL_and]
  exact (Nat.add_le_add (le_rfl : 0 ≤ 0) (Nat.add_le_add (ewL_u32Beq_le hw0 capG _ _ _ (ma := 0) (mb := 0) le_rfl le_rfl)
    (Nat.add_le_add (ewL_u32Beq_le hw0 capG _ _ _ (ma := 0) (mb := 0) le_rfl le_rfl)
      (ewL_bytesBeq_left_le hw0 capG _ _ _ (ma := 0) (mb := 0) le_rfl le_rfl he0L)))).trans (by pnat_omega)

theorem ewL_encEC_le {Γ : List (Ty lSig)} (pk : Expr lOps Γ (B 32)) (ρ : Env (embedCtx Γ)) {mpk L : Nat}
    (hpk : EW pk ρ ≤ mpk) (hL : ((mapExpr pk).eval ρ).length ≤ L) : EW (encEC pk) ρ ≤ mpk + pbytesConsCost 32 L :=
  ewL_bytesCons_le hw0 capG _ pk ρ hpk hL

theorem ewL_encKEM_le {Γ : List (Ty lSig)} (pk : Expr lOps Γ (B 1568)) (ρ : Env (embedCtx Γ)) {mpk L : Nat}
    (hpk : EW pk ρ ≤ mpk) (hL : ((mapExpr pk).eval ρ).length ≤ L) : EW (encKEM pk) ρ ≤ mpk + pbytesConsCost 1568 L :=
  ewL_bytesCons_le hw0 capG _ pk ρ hpk hL

theorem ewL_buildSecretsE_le {Γ : List (Ty lSig)} (dh1 dh2 dh3 : Expr lOps Γ (B 32))
    (dh4? : Expr lOps Γ (.opt (B 32))) (ss : Expr lOps Γ (B 32)) (ρ : Env (embedCtx Γ)) {mdh4 L1 L2 L3 L4 Lss : Nat}
    (z1 : EW dh1 ρ = 0) (z2 : EW dh2 ρ = 0) (z3 : EW dh3 ρ = 0) (z4 : EW dh4? ρ ≤ mdh4) (zss : EW ss ρ = 0)
    (h1 : ((mapExpr dh1).eval ρ).length ≤ L1) (h2 : ((mapExpr dh2).eval ρ).length ≤ L2)
    (h3 : ((mapExpr dh3).eval ρ).length ≤ L3) (h4 : ∀ b, (mapExpr dh4?).eval ρ = some b → b.length ≤ L4)
    (hss : ((mapExpr ss).eval ρ).length ≤ Lss) :
    EW (buildSecretsE dh1 dh2 dh3 dh4? ss) ρ ≤ mdh4 + buildSecretsCost L1 L2 L3 L4 Lss := by
  let bf : List UInt8 := _root_.SignalPqxdh.F_X25519
  let b1 : List UInt8 := (mapExpr dh1).eval ρ; let b2 : List UInt8 := (mapExpr dh2).eval ρ
  let b3 : List UInt8 := (mapExpr dh3).eval ρ; let bss : List UInt8 := (mapExpr ss).eval ρ
  have hF : bf.length = 32 := by decide
  have hb1 : b1.length ≤ L1 := h1; have hb2 : b2.length ≤ L2 := h2
  have hb3 : b3.length ≤ L3 := h3; have hbss : bss.length ≤ Lss := hss
  have hL1 : (bf ++ b1).length ≤ 32 + L1 := by rw [List.length_append, hF]; omega
  have hL2 : (bf ++ b1 ++ b2).length ≤ 32 + L1 + L2 := by simp only [List.length_append, hF]; omega
  have hL3 : (bf ++ b1 ++ b2 ++ b3).length ≤ 32 + L1 + L2 + L3 := by simp only [List.length_append, hF]; omega
  unfold buildSecretsE buildSecretsCost eLet2 eLet eCaseOpt
  refine ewL_letE_le hw0 capG _ _ ρ (show (EW dh1 ρ + (EW dh2 ρ + (EW dh3 ρ + EW ss ρ))) + EW dh4? ρ ≤ mdh4 by rw [z1, z2, z3, zss]; omega) <|
    ewL_letE_zero hw0 capG _ _ _ le_rfl <| ewL_letE_zero hw0 capG _ _ _ le_rfl <|
    ewL_caseOpt_zero hw0 capG (v .vz) _ _ _ le_rfl (fun _ => ?_) (fun b hb => ?_)
  · apply le_trans
    · exact ewL_bytesWiden_le hw0 capG 160 32 _ _ <|
        ewL_bytesAppend_le hw0 capG (m := 128) (n := 32) _ _ _ (mb := 0)
          (ewL_bytesAppend_le hw0 capG (m := 96) (n := 32) _ _ _ (mb := 0)
            (ewL_bytesAppend_le hw0 capG (m := 64) (n := 32) _ _ _ (mb := 0)
              (ewL_bytesAppend_le hw0 capG (m := 32) (n := 32) _ _ _ (mb := 0)
                ((ewL_litBytes_le hw0 capG 32 _ _).trans (by change pbytesLitCost 32 bf.length ≤ pbytesLitCost 32 32; rw [hF]))
                le_rfl hF.le hb1)
              le_rfl hL1 hb2)
            le_rfl hL2 hb3)
          le_rfl hL3 hbss
    · have hmono := pbytesCatCost_mono (m₁ := 128) (m₂ := 160) (n₁ := 32) (n₂ := 32)
        (a₁ := 32 + L1 + L2 + L3) (a₂ := 32 + L1 + L2 + L3 + L4) (b₁ := Lss) (b₂ := Lss) (by omega) le_rfl (by omega) le_rfl
      unfold pbytesWidenCost; pnat_omega
  · let b4 : List UInt8 := b; have hbb : b4.length ≤ L4 := h4 b hb
    have hL4 : (bf ++ b1 ++ b2 ++ b3 ++ b4).length ≤ 32 + L1 + L2 + L3 + L4 := by simp only [List.length_append, hF]; omega
    apply le_trans
    · exact ewL_bytesAppend_le hw0 capG (m := 160) (n := 32) _ _ _ (mb := 0)
        (ewL_bytesAppend_le hw0 capG (m := 128) (n := 32) _ _ _ (mb := 0)
          (ewL_bytesAppend_le hw0 capG (m := 96) (n := 32) _ _ _ (mb := 0)
            (ewL_bytesAppend_le hw0 capG (m := 64) (n := 32) _ _ _ (mb := 0)
              (ewL_bytesAppend_le hw0 capG (m := 32) (n := 32) _ _ _ (mb := 0)
                ((ewL_litBytes_le hw0 capG 32 _ _).trans (by change pbytesLitCost 32 bf.length ≤ pbytesLitCost 32 32; rw [hF]))
                le_rfl hF.le hb1)
              le_rfl hL1 hb2)
            le_rfl hL2 hb3)
          le_rfl hL3 hbb)
        le_rfl hL4 hbss
    · pnat_omega

private theorem ewL_firstMsgEph_le {Γ : List (Ty lSig)} (eph : Expr lOps Γ (B 32)) (ρ : Env (embedCtx Γ))
    {Leph : Nat} (ze : EW eph ρ = 0) (he : ((mapExpr eph).eval ρ).length ≤ Leph) :
    EW (Expr.bytesCons ((8 * 1 + 2 : Nat).toUInt8)
      (.letE (encEC eph) (.bytesAppend (.bytesVarint (.bytesLen (.var .vz))) (.var .vz)))) ρ ≤
      pbytesConsCost 32 Leph + pbytesLenCost + pbVarintCost (Leph + 1) +
        pbytesCatCost 10 33 (bits (Leph + 1) + 1) (Leph + 1) + pbytesConsCost 43 (bits (Leph + 1) + Leph + 2) := by
  have hecE := ewL_encEC_le hw0 capG eph ρ ze.le he
  have hLE := eval_encEC_len_le eph ρ he
  have hve : (_root_.SignalPqxdh.pbVarint ((mapExpr (encEC eph)).eval ρ).length).length ≤ bits (Leph + 1) + 1 :=
    pbVarint_len_le_of_le hLE
  have hephBody : EW (.bytesAppend (.bytesVarint (.bytesLen (.var .vz))) (.var .vz))
      (envConsL ((mapExpr (encEC eph)).eval ρ) ρ) ≤
      (0 + pbytesLenCost + pbVarintCost (Leph + 1)) + 0 + pbytesCatCost 10 33 (bits (Leph + 1) + 1) (Leph + 1) := by
    refine ewL_bytesAppend_le hw0 capG (m := 10) (n := 33) _ _ _ (mb := 0) ?_ le_rfl hve hLE
    exact ewL_bytesVarint_le hw0 capG _ _ (ewL_bytesLen_le hw0 capG _ _ le_rfl) hLE
  have hephLet := ewL_letE_le hw0 capG (encEC eph) _ ρ hecE hephBody
  have hLephLet : ((mapExpr (.letE (encEC eph) (.bytesAppend (.bytesVarint (.bytesLen (.var .vz))) (.var .vz)))).eval ρ).length ≤
      bits (Leph + 1) + Leph + 2 := by
    let be : List UInt8 := (mapExpr (encEC eph)).eval ρ; let v1 : List UInt8 := _root_.SignalPqxdh.pbVarint be.length
    have : be.length ≤ Leph + 1 := hLE; have : v1.length ≤ bits (Leph + 1) + 1 := hve
    change (v1 ++ be).length ≤ _; rw [List.length_append]; omega
  exact (ewL_bytesCons_le hw0 capG ((8 * 1 + 2 : Nat).toUInt8) _ ρ hephLet hLephLet).trans (by pnat_omega)

private theorem ewL_firstMsgHdr_le {Γ : List (Ty lSig)} (ikA ikB eph : Expr lOps Γ (B 32)) (ρ : Env (embedCtx Γ))
    {LikA LikB Leph : Nat} (za : EW ikA ρ = 0) (zb : EW ikB ρ = 0) (ze : EW eph ρ = 0)
    (ha : ((mapExpr ikA).eval ρ).length ≤ LikA) (hb : ((mapExpr ikB).eval ρ).length ≤ LikB)
    (he : ((mapExpr eph).eval ρ).length ≤ Leph) :
    EW (Expr.bytesAppend (Expr.bytesAppend (Expr.bytesAppend (Expr.bytesAppend (encEC ikA) (encEC ikB)) (.litBytes 1 [0x44]))
        (Expr.bytesCons ((8 * 1 + 2 : Nat).toUInt8) (.letE (encEC eph) (.bytesAppend (.bytesVarint (.bytesLen (.var .vz))) (.var .vz)))))
      (.litBytes 4 [0x10, 0x00, 0x18, 0x00])) ρ ≤
      pbytesConsCost 32 LikA + pbytesConsCost 32 LikB + pbytesCatCost 33 33 (LikA + 1) (LikB + 1) +
        pbytesLitCost 1 1 + pbytesCatCost 66 1 (LikA + LikB + 2) 1 +
        (pbytesConsCost 32 Leph + pbytesLenCost + pbVarintCost (Leph + 1) +
          pbytesCatCost 10 33 (bits (Leph + 1) + 1) (Leph + 1) + pbytesConsCost 43 (bits (Leph + 1) + Leph + 2)) +
        pbytesCatCost 67 44 (LikA + LikB + 3) (bits (Leph + 1) + Leph + 3) +
        pbytesLitCost 4 4 + pbytesCatCost 111 4 (LikA + LikB + bits (Leph + 1) + Leph + 6) 4 := by
  have hLA := eval_encEC_len_le ikA ρ ha; have hLB := eval_encEC_len_le ikB ρ hb; have hLE := eval_encEC_len_le eph ρ he
  have hve : (_root_.SignalPqxdh.pbVarint ((mapExpr (encEC eph)).eval ρ).length).length ≤ bits (Leph + 1) + 1 := pbVarint_len_le_of_le hLE
  have ha1 := ewL_bytesAppend_le hw0 capG (encEC ikA) (encEC ikB) ρ (ewL_encEC_le hw0 capG ikA ρ za.le ha) (ewL_encEC_le hw0 capG ikB ρ zb.le hb) hLA hLB
  have hLa1 : ((mapExpr (Expr.bytesAppend (encEC ikA) (encEC ikB))).eval ρ).length ≤ LikA + LikB + 2 := by
    let ba : List UInt8 := (mapExpr (encEC ikA)).eval ρ; let bb : List UInt8 := (mapExpr (encEC ikB)).eval ρ
    have : ba.length ≤ LikA + 1 := hLA; have : bb.length ≤ LikB + 1 := hLB; change (ba ++ bb).length ≤ _; rw [List.length_append]; omega
  have ha2 := ewL_bytesAppend_le hw0 capG _ (.litBytes 1 [0x44]) ρ ha1 (ewL_litBytes_le hw0 capG 1 [0x44] ρ) hLa1 (by change ([0x44] : List UInt8).length ≤ 1; decide)
  have hLa2 : ((mapExpr (Expr.bytesAppend (Expr.bytesAppend (encEC ikA) (encEC ikB)) (.litBytes 1 [0x44]))).eval ρ).length ≤ LikA + LikB + 3 := by
    let bab : List UInt8 := (mapExpr (Expr.bytesAppend (encEC ikA) (encEC ikB))).eval ρ
    have : bab.length ≤ LikA + LikB + 2 := hLa1; change (bab ++ ([0x44] : List UInt8)).length ≤ _; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hLephC : ((mapExpr (Expr.bytesCons ((8 * 1 + 2 : Nat).toUInt8) (.letE (encEC eph) (.bytesAppend (.bytesVarint (.bytesLen (.var .vz))) (.var .vz))))).eval ρ).length ≤
      bits (Leph + 1) + Leph + 3 := by
    let be : List UInt8 := (mapExpr (encEC eph)).eval ρ; let v1 : List UInt8 := _root_.SignalPqxdh.pbVarint be.length
    have : be.length ≤ Leph + 1 := hLE; have : v1.length ≤ bits (Leph + 1) + 1 := hve
    change ((8 * 1 + 2 : Nat).toUInt8 :: (v1 ++ be)).length ≤ _; simp only [List.length_cons, List.length_append]; omega
  have ha3 := ewL_bytesAppend_le hw0 capG _ _ ρ ha2 (ewL_firstMsgEph_le hw0 capG eph ρ ze he) hLa2 hLephC
  have hLa3 : ((mapExpr (Expr.bytesAppend (Expr.bytesAppend (Expr.bytesAppend (encEC ikA) (encEC ikB)) (.litBytes 1 [0x44]))
      (Expr.bytesCons ((8 * 1 + 2 : Nat).toUInt8) (.letE (encEC eph) (.bytesAppend (.bytesVarint (.bytesLen (.var .vz))) (.var .vz)))))).eval ρ).length ≤
      LikA + LikB + bits (Leph + 1) + Leph + 6 := by
    let b1 : List UInt8 := (mapExpr (Expr.bytesAppend (Expr.bytesAppend (encEC ikA) (encEC ikB)) (.litBytes 1 [0x44]))).eval ρ
    let b2 : List UInt8 := (mapExpr (Expr.bytesCons ((8 * 1 + 2 : Nat).toUInt8) (.letE (encEC eph) (.bytesAppend (.bytesVarint (.bytesLen (.var .vz))) (.var .vz))))).eval ρ
    have : b1.length ≤ LikA + LikB + 3 := hLa2; have : b2.length ≤ bits (Leph + 1) + Leph + 3 := hLephC
    change (b1 ++ b2).length ≤ _; rw [List.length_append]; omega
  exact (ewL_bytesAppend_le hw0 capG _ (.litBytes 4 [0x10, 0x00, 0x18, 0x00]) ρ ha3
    (ewL_litBytes_le hw0 capG 4 [0x10, 0x00, 0x18, 0x00] ρ) hLa3 (by change ([0x10, 0x00, 0x18, 0x00] : List UInt8).length ≤ 4; decide)).trans (by pnat_omega)

private theorem add_max_le (a b c : Nat) : a + max b c ≤ a + b + c := by
  rw [Nat.add_assoc]; exact Nat.add_le_add_left (max_le (Nat.le_add_right b c) (Nat.le_add_left c b)) a

private theorem ewL_firstMsgTail_le {Γ : List (Ty lSig)} (pq : Expr lOps Γ (B authMaxWireLen)) (ρ : Env (embedCtx Γ))
    {Lpq : Nat} (zpq : EW pq ρ = 0) (hpq : ((mapExpr pq).eval ρ).length ≤ Lpq) :
    EW (Expr.ite (.eqN (.bytesLen pq) (.litNat 0)) (.litBytes 8203 [])
      (Expr.bytesCons ((8 * 5 + 2 : Nat).toUInt8) (.bytesAppend (.bytesVarint (.bytesLen pq)) pq))) ρ ≤
      pbytesLenCost + pbytesLitCost 8203 0 +
        (pbytesLenCost + pbVarintCost Lpq + pbytesCatCost 10 8192 (bits Lpq + 1) Lpq + pbytesConsCost 8202 (bits Lpq + Lpq + 1)) := by
  have hv2 : (_root_.SignalPqxdh.pbVarint ((mapExpr pq).eval ρ).length).length ≤ bits Lpq + 1 := pbVarint_len_le_of_le hpq
  have hcat : EW (.bytesAppend (.bytesVarint (.bytesLen pq)) pq) ρ ≤
      pbytesLenCost + pbVarintCost Lpq + pbytesCatCost 10 8192 (bits Lpq + 1) Lpq := by
    refine (ewL_bytesAppend_le hw0 capG _ pq ρ (ewL_bytesVarint_le hw0 capG (.bytesLen pq) ρ (ewL_bytesLen_le hw0 capG pq ρ zpq.le) hpq) zpq.le hv2 hpq).trans ?_
    pnat_omega
  have htailFalse : EW (Expr.bytesCons ((8 * 5 + 2 : Nat).toUInt8) (.bytesAppend (.bytesVarint (.bytesLen pq)) pq)) ρ ≤
      pbytesLenCost + pbVarintCost Lpq + pbytesCatCost 10 8192 (bits Lpq + 1) Lpq + pbytesConsCost 8202 (bits Lpq + Lpq + 1) := by
    refine (ewL_bytesCons_le hw0 capG ((8 * 5 + 2 : Nat).toUInt8) _ ρ (L := bits Lpq + Lpq + 1) hcat ?_).trans ?_
    · let v2 : List UInt8 := _root_.SignalPqxdh.pbVarint ((mapExpr pq).eval ρ).length; let bpq : List UInt8 := (mapExpr pq).eval ρ
      have : bpq.length ≤ Lpq := hpq; have : v2.length ≤ bits Lpq + 1 := hv2; change (v2 ++ bpq).length ≤ _; rw [List.length_append]; omega
    · pnat_omega
  have hlit : EW (.litBytes 8203 [] : Expr lOps Γ (B 8203)) ρ ≤ pbytesLitCost 8203 0 := by
    have h8203 : ((8203 : ℕ+) : ℕ) = 8203 := rfl
    simpa only [h8203, List.length_nil] using ewL_litBytes_le hw0 capG 8203 [] ρ
  exact (ewL_ite_le hw0 capG (.eqN (.bytesLen pq) (.litNat 0)) (.litBytes 8203 []) _ ρ (mc := pbytesLenCost)
    (by change EW (.bytesLen pq) ρ + 0 ≤ pbytesLenCost; have := ewL_bytesLen_le hw0 capG pq ρ zpq.le; omega)
    hlit htailFalse).trans (add_max_le _ _ _)

theorem ewL_firstMsgADE_le {Γ : List (Ty lSig)} (ikA ikB eph : Expr lOps Γ (B 32))
    (pq : Expr lOps Γ (B authMaxWireLen)) (ρ : Env (embedCtx Γ)) {LikA LikB Leph Lpq : Nat}
    (za : EW ikA ρ = 0) (zb : EW ikB ρ = 0) (ze : EW eph ρ = 0) (zpq : EW pq ρ = 0)
    (ha : ((mapExpr ikA).eval ρ).length ≤ LikA) (hb : ((mapExpr ikB).eval ρ).length ≤ LikB)
    (he : ((mapExpr eph).eval ρ).length ≤ Leph) (hpq : ((mapExpr pq).eval ρ).length ≤ Lpq) :
    EW (firstMsgADE ikA ikB eph pq) ρ ≤ firstMsgADCost LikA LikB Leph Lpq := by
  unfold firstMsgADE firstMsgADCost
  have hLhdr : ((mapExpr (Expr.bytesAppend (Expr.bytesAppend (Expr.bytesAppend (Expr.bytesAppend (encEC ikA) (encEC ikB)) (.litBytes 1 [0x44]))
      (Expr.bytesCons ((8 * 1 + 2 : Nat).toUInt8) (.letE (encEC eph) (.bytesAppend (.bytesVarint (.bytesLen (.var .vz))) (.var .vz)))))
      (.litBytes 4 [0x10, 0x00, 0x18, 0x00]))).eval ρ).length ≤ LikA + LikB + bits (Leph + 1) + Leph + 10 := by
    let ba : List UInt8 := (mapExpr ikA).eval ρ; let bb : List UInt8 := (mapExpr ikB).eval ρ
    let be : List UInt8 := (mapExpr eph).eval ρ; let v1 : List UInt8 := _root_.SignalPqxdh.pbVarint (be.length + 1)
    have : ba.length ≤ LikA := ha; have : bb.length ≤ LikB := hb; have : be.length ≤ Leph := he
    have : v1.length ≤ bits (Leph + 1) + 1 := pbVarint_len_le_of_le (by omega)
    change ((_root_.SignalPqxdh.TAG_EC_DJB :: ba) ++ (_root_.SignalPqxdh.TAG_EC_DJB :: bb) ++ ([0x44] : List UInt8) ++
        ((8 * 1 + 2 : Nat).toUInt8 :: (v1 ++ (_root_.SignalPqxdh.TAG_EC_DJB :: be))) ++ ([0x10, 0x00, 0x18, 0x00] : List UInt8)).length ≤ _
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hLtail : ((mapExpr (Expr.ite (.eqN (.bytesLen pq) (.litNat 0)) (.litBytes 8203 [])
      (Expr.bytesCons ((8 * 5 + 2 : Nat).toUInt8) (.bytesAppend (.bytesVarint (.bytesLen pq)) pq)))).eval ρ).length ≤ bits Lpq + Lpq + 2 := by
    let bpq : List UInt8 := (mapExpr pq).eval ρ; let v2 : List UInt8 := _root_.SignalPqxdh.pbVarint bpq.length
    have : bpq.length ≤ Lpq := hpq; have : v2.length ≤ bits Lpq + 1 := pbVarint_len_le_of_le hpq
    change (if decide (bpq.length = 0) then ([] : List UInt8) else (8 * 5 + 2 : Nat).toUInt8 :: (v2 ++ bpq)).length ≤ _
    split_ifs <;> simp only [List.length_cons, List.length_append, List.length_nil] <;> omega
  exact (ewL_bytesAppend_le hw0 capG _ _ ρ (ewL_firstMsgHdr_le hw0 capG ikA ikB eph ρ za zb ze ha hb he)
    (ewL_firstMsgTail_le hw0 capG pq ρ zpq hpq) hLhdr hLtail).trans (by pnat_omega)

theorem ewL_sendGuardE_eq_zero {Γ : List (Ty lSig)} (opk : Bool) (x : Expr lOps Γ sendQTy)
    (hx : legacyNoOpB x = true) (ρ : Env (embedCtx Γ)) : EW (sendGuardE opk x) ρ = 0 := by
  cases opk <;> exact ewL_eq_zero_of_noOp hw0 capG _ (by simp [sendGuardE, isSomeE, buOpkB, legacyNoOpB, hx]) ρ

theorem dynX_hkdfOrRoC_true_le (K : Nat) {Γ Δ : List (Ty lSig)} (st : Var Γ authStateTy) [Ext Γ Δ]
    (sec : Expr lOps Δ (B 192)) (ρ : Env (embedCtx Δ)) {msec Lsec : Nat}
    (hsec : EW sec ρ ≤ msec) (hLsec : ((mapExpr sec).eval ρ).length ≤ Lsec) :
    dynX AG DS (trL hw0 (hkdfOrRoC K true st sec)) ρ ≤ msec + hkdfOrRoCost w K Lsec := by
  unfold hkdfOrRoC hkdfOrRoCost letV caseOptV bindV eFind; dsimp only [↓reduceIte, Comp.letC]
  refine dynX_trL_letV_le' hw0 capG sec _ ρ hsec fun secV hsecV =>
    dynX_trL_caseOpt_le hw0 capG _ _ _ _
      ((ewL_findB_fuel_le hw0 capG K _ _ _ (ml := 0) le_rfl (C := pbytesEqCost w 192 192 Lsec) fun _ _ =>
        (ewL_bytesBeq_right_le hw0 capG _ _ _ (ma := 0) (mb := 0) le_rfl le_rfl (hsecV ▸ hLsec)).trans (by pnat_omega)).trans (by omega))
      (fun _ => dynX_trL_bind_zero_tail hw0 capG _ _ _ (dynX_sampleDrKey96_le hw0 capG _) fun _ _ => (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le)
      (fun _ _ => (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le.trans (Nat.zero_le _))

theorem gsupp_hkdfOrRoC_true (K : Nat) {Γ Δ : List (Ty lSig)} (st : Var Γ authStateTy) [Ext Γ Δ]
    (sec : Expr lOps Δ (B 192)) (ρ : Env (embedCtx Δ)) {L_roKey : Nat}
    (hsec : ((mapExpr sec).eval ρ).length ≤ L_roKey)
    (hro : ∀ e ∈ ((mapExpr (v st)).eval ρ).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      e.1.length ≤ L_roKey ∧ e.2.1.length ≤ 32 ∧ e.2.2.1.length ≤ 32 ∧ e.2.2.2.length ≤ 32)
    {dr : (Bytes × Bytes × Bytes) × List (Bytes × (Bytes × Bytes × Bytes))}
    (hdr : dr ∈ gsupp _ AG (wireEval (trL hw0 (hkdfOrRoC K true st sec)) ρ)) :
    (dr.1.1.length ≤ 32 ∧ dr.1.2.1.length ≤ 32 ∧ dr.1.2.2.length ≤ 32) ∧
    (∀ e ∈ dr.2, e.1.length ≤ L_roKey ∧ e.2.1.length ≤ 32 ∧ e.2.2.1.length ≤ 32 ∧ e.2.2.2.length ≤ 32) := by
  unfold hkdfOrRoC letV caseOptV bindV eFind at hdr; dsimp only [↓reduceIte, Comp.letC] at hdr
  rcases mem_gsupp_trL_caseOpt hw0 capG _ _ _ _ (mem_gsupp_trL_letV hw0 capG sec _ ρ hdr) with ⟨_, hnone⟩ | ⟨entry, hent, hsome⟩
  · obtain ⟨dk, hdk, hret⟩ := mem_gsupp_trL_bind hw0 capG _ _ _ hnone
    have hdkL := gsupp_sampleDrKey96_len hw0 capG (envConsL ((mapExpr sec).eval ρ) ρ) hdk
    rw [mem_gsupp_trL_ret hw0 capG _ _ hret]
    refine ⟨⟨hdkL.1.le, hdkL.2.1.le, hdkL.2.2.le⟩, ?_⟩
    rintro e (_ | ⟨_, he⟩)
    · exact ⟨hsec, hdkL.1.le, hdkL.2.1.le, hdkL.2.2.le⟩
    · exact hro e he
  · have he := hro entry (mapExpr_findB_mem K (stRo (v st)) _ (envConsL ((mapExpr sec).eval ρ) ρ) hent)
    rw [mem_gsupp_trL_ret hw0 capG _ _ hsome]; exact ⟨⟨he.2.1, he.2.2.1, he.2.2.2⟩, hro⟩

theorem dynX_rootRoC_le (K : Nat) {Γ Δ : List (Ty lSig)} (st : Var Γ authStateTy) [Ext Γ Δ]
    (rk dh : Expr lOps Δ (B 32)) (ρ : Env (embedCtx Δ)) {Lrk Ldh : Nat}
    (zrk : EW rk ρ = 0) (zdh : EW dh ρ = 0)
    (hLrk : ((mapExpr rk).eval ρ).length ≤ Lrk) (hLdh : ((mapExpr dh).eval ρ).length ≤ Ldh) :
    dynX AG DS (trL hw0 (rootRoC K st rk dh)) ρ ≤ rootRoCost w K Lrk Ldh := by
  unfold rootRoC rootRoCost letV caseOptV bindV eFind; dsimp only [Comp.letC]
  refine dynX_trL_letV_zero' hw0 capG (.pair rk dh) _ ρ (by change EW rk ρ + EW dh ρ ≤ 0; rw [zrk, zdh]) fun keyV hkeyV => ?_
  have hkey1 : keyV.1.length ≤ Lrk := (show keyV.1 = (mapExpr rk).eval ρ from congrArg Prod.fst hkeyV) ▸ hLrk
  have hkey2 : keyV.2.length ≤ Ldh := (show keyV.2 = (mapExpr dh).eval ρ from congrArg Prod.snd hkeyV) ▸ hLdh
  refine dynX_trL_caseOpt_le hw0 capG _ _ _ _ ?_
    (fun _ => dynX_trL_bind_le hw0 capG _ _ _ (dynX_sampleBytes32_le hw0 capG _) fun _ _ =>
      dynX_trL_bind_zero_tail hw0 capG _ _ _ (dynX_sampleBytes32_le hw0 capG _) fun _ _ => (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le)
    (fun _ _ => (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le.trans (Nat.zero_le _))
  refine (ewL_findB_fuel_le hw0 capG K _ _ _ (ml := 0) le_rfl (C := pbytesEqCost w 32 32 Lrk + pbytesEqCost w 32 32 Ldh) fun _ _ => ?_).trans (by omega)
  exact ewL_bytes2Eq_right_zero_le hw0 capG _ _ _ rfl rfl hkey1 hkey2

end AuthHsBounds

end AuthHsHelpers

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynX
