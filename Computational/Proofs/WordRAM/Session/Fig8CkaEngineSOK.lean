/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.Bundles  -- proof-setup: allow-public-import fSortCKA, ckaOpMacro, fig8CkaOpsShallow appear in exported signatures
public import Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynSessOK  -- proof-setup: allow-public-import exprHasNoOps, fits_small_of_hw64, and zero-cost liftReE helpers appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8CkaFsRecvLift  -- proof-setup: allow-public-import SessOK, aeadDecExpr/fsRecvExpr, eqE/eqM asym, optPtBitsLe appear in exported signatures
public import Computational.Proofs.ReductionDsl.SM.Engine  -- proof-setup: allow-public-import SM/Engine defs appear in exported signatures
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK

/-!
# Shared Parametric `SessOK` Lifting for `SM/Engine` (`Fig8CkaEngineSOK`)

**Not trusted.** Provides the shared `PureAuxBundle` / `compilePureAuxExpr` / `compilePureAuxComp`
`SessOK` certificate suite for **`CryptoGames.SM.Engine`** parameterized over arbitrary target
interface `I`, answer predicate `A`, dynamic site cost map `Wd : SiteD`, and `HooksC` `SessOK`
hypotheses (no opaque assumption structures!).

Drives **all 7** remaining Figure 8 reductions simultaneously:
- CKA (`#42 redCKAAuth`, `#44 redCKAPriv`, `#45 redCKAPrivU`)
- PRNG (`#43 redPRNGAuth`, `#46 redPRNGPriv`)
- FS-AEAD (`#48 redFSPriv`, `#49 redFSPrivCoin`)

Sections:
- **§0:** Generic `exprHasNoOps`, zero dynamic work `exprWork_zero_of_hasNoOps`, automatic
  `LiftQFree` (`liftQFree_of_hasNoOps`), and `compilePureAuxExpr`/`compilePureAuxComp` helpers.
- **§1:** Exact `SM.CostedTables` expression `SessOK` combinators (zero-cost arithmetic/tuple ops).
- **§2:** Semantic `CgsInv` & `RecInv` invariants + `SM/Engine` pure bookkeeping expression certs
  (`cSafeChE`, `cSafeInjE`, `cLeakE`, `cEpMgmtE`, `cCompSetE`, `cCompContainsE`, `cRecordE`,
  `cDeleteE`, `cAcceptE`, `cChallContainsE`, `cMustBeCorrectE`, `cTrivialE`, `cCorrAllowedE`,
  `cAfterCorrE`, `cCanonE`, `cAuthOKE`, `leakDoomE`, `corrDoomE`, `authOutE`, `privValidE`,
  `privOutC`).
- **§3:** `optTEqE`, `hdrCtEqE`, and `cInTransitE` (`n`-independent `min`-length bound!).

LEAVES: none (no `sorry`, no axioms beyond the standard three).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp DHFun ckaSig)
open CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32)
open CryptoGames.SM (posTy orE boolEq leN maxN minN isSomeE otherE sendsInE senderOfE pGet pSet
  maxAccGet maxAccSet posSender posEpoch posIdx posEq healedByE maxOptE receiverOfE ltOptE
  validGuessE optNatEqE)
open CryptoGames.SM.Engine (cRecTy cRecPos cRecMsg cRecCt cGsTy cGsSt cGsB cGsWin cGsEpoch cGsIdx
  cGsTL cGsTrans cGsChall cGsComp cGsMaxAcc cGsLeaks cGsCorrs cGsMk cGsSetWin cGsSetStP cGsInitE
  esTy esG esAbort optNatLit optTEqE hdrCtEqE
  cSafeChE cSafeInjE cLeakE cEpMgmtE cCompSetE cCompInsertE cCompDeleteE cCompContainsE
  cRecordE cInTransitE cDeleteE cAcceptE cChallContainsE cMustBeCorrectE cTrivialE cCorrAllowedE
  cAfterCorrE cCanonE cAuthOKE leakDoomE corrDoomE authOutE privValidE privOutC)
open CryptoGames.SM.Engine (Policy)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var atomicFig8Ops atomicSessionOps atomicSig
  IdKey PlainT PtT fig8HdrT fsRecvStT fsSendStT lctT lpubT)

namespace Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK

open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX loopX)
open Computational.Proofs.ReductionDsl.MacroLift (mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaOpMacro fSortCKA fig8CkaOpsShallow)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8CkaLiftE (liftReC_caseOpt liftReC_caseSum
  liftReC_ite liftReE_add liftReE_and liftReE_anyB liftReE_bool liftReE_caseOpt liftReE_caseSum
  liftReE_compilePureAuxExpr_op liftReE_cons liftReE_eqN liftReE_findB liftReE_foldrB liftReE_fst
  liftReE_inl liftReE_inr liftReE_ite liftReE_ite_u liftReE_letE liftReE_lt liftReE_modK
  liftReE_nat liftReE_nil liftReE_none liftReE_not liftReE_of_qFree liftReE_pair liftReE_snd
  liftReE_some liftReE_sub liftReE_tconst liftReE_tget liftReE_tset liftReE_unit liftReE_var)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (grpTag optPtBitsLe pureOpSite)
open Computational.Proofs.WordRAM.Session.Fig8CkaFsRecvLift (eqEExpr_sessOK_asym)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)

/-! ## §0. Structural `exprHasNoOps` (`LiftQFree = true` & `exprWork = 0`) -/

/-- Decidable predicate: `e` contains **no** `.op` nodes. -/
abbrev exprHasNoOps := @AutoSessFig8FsDynSessOK.exprHasNoOps

theorem loopX_zero {α : Type} (K : ℕ) (xs : List α) {f : α → ℕ}
    (hf : ∀ x ∈ xs.take K, f x = 0) : loopX K xs f = 0 :=
  AutoSessFig8FsDynSessOK.loopX_zero K xs hf

theorem foldrX_zero {α β : Type} (f : α → β → β) (g : α → β → ℕ)
    (hg : ∀ x acc, g x acc = 0) : ∀ (xs : List α) (z : β), foldrX f g xs z = 0 :=
  AutoSessFig8FsDynSessOK.foldrX_zero f g hg

/-- Every op-free expression has **zero** dynamic operator work under any weight table `opX`. -/
theorem exprWork_zero_of_hasNoOps {S : Sig} {O : Ops S}
    (opX : (o : O.Op) → (O.dom o).denote → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ),
      exprHasNoOps e = true → exprWork opX e ρ = 0 :=
  AutoSessFig8FsDynSessOK.exprWork_zero_of_hasNoOps opX


/-- `compilePureAuxExpr M` preserves `exprHasNoOps`. -/
theorem compilePureAuxExpr_hasNoOps {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {W : OracleSpec ι} {I₁ : Iface S₁ W} {I₂ : Iface S₂ W} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      exprHasNoOps e = true → exprHasNoOps (compilePureAuxExpr M e) = true :=
  AutoSessFig8FsDynSessOK.compilePureAuxExpr_hasNoOps M

/-- Every op-free expression is automatically `LiftQFree`. -/
theorem liftQFree_of_hasNoOps {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      exprHasNoOps e = true → LiftQFree (W := W) C K Dh encPt encT decT lam e :=
  AutoSessFig8FsDynSessOK.liftQFree_of_hasNoOps C K Dh encPt encT decT lam

/-- Direct zero-cost `SessOK` wrapper for any op-free `Expr` under `liftReE`. -/
theorem liftReE_of_hasNoOps
    {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    (hno : exprHasNoOps e = true)
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) e ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ)) :
    SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e) Q 0 :=
  AutoSessFig8FsDynSessOK.liftReE_of_hasNoOps e hno hfits hpost

/-- Shorthand: `compilePureAuxExpr M e` for any op-free `e : Expr O₁ Γ t` compiles with **zero**
dynamic operator work (`B = 0`). -/
theorem liftReE_cpa_noOp
    {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} {t : Ty S₁}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    (e : Expr O₁ Γ t) (hno : exprHasNoOps e = true)
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M e) ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ ((compilePureAuxExpr M e).eval ρ)) :
    SessOK w (aEnc ℓ Pt) A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M e)) Q 0 :=
  AutoSessFig8FsDynSessOK.liftReE_cpa_noOp M e hno hfits hpost

/-! ## §1. Core `SM.CostedTables` `SessOK` combinators (arbitrary `PureAuxBundle`) -/

section Helpers

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
  {M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
    (withAtomicSmp I) auxT}

/-- `cpa` shorthand: compiles `Expr O₁ Γ t` to `liftReE` `Comp`. -/
abbrev cpaE (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
    (withAtomicSmp I) auxT) {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) :=
  liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M e)

/-- `cpa` `Comp` shorthand. -/
abbrev cpaC (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
    (withAtomicSmp I) auxT) {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :=
  liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M c)

theorem cpaE_boolEq {Γ : List (Ty S₁)} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qa Qb : Env (mapCtx M.fSort auxT Γ) → Bool → Prop} {Ba Bb : ℕ}
    {a b : Expr O₁ Γ .bool}
    (ha : SessOK w (aEnc ℓ Pt) A Wd P (cpaE M a) Qa Ba)
    (hb : SessOK w (aEnc ℓ Pt) A Wd P (cpaE M b) Qb Bb) :
    SessOK w (aEnc ℓ Pt) A Wd P (cpaE M (boolEq a b))
      (fun _ _ => True) (Ba + Bb) := by
  dsimp only [cpaE, boolEq, compilePureAuxExpr]
  exact liftReE_ite_u
    (ha.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    (hb.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    ((liftReE_not hb).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)

theorem cpaE_orE {Γ : List (Ty S₁)} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Ba Bb : ℕ} {a b : Expr O₁ Γ .bool}
    (ha : SessOK w (aEnc ℓ Pt) A Wd P (cpaE M a) (fun _ _ => True) Ba)
    (hb : SessOK w (aEnc ℓ Pt) A Wd P (cpaE M b) (fun _ _ => True) Bb) :
    SessOK w (aEnc ℓ Pt) A Wd P (cpaE M (orE a b)) (fun _ _ => True) (Ba + Bb) := by
  dsimp only [cpaE, orE, compilePureAuxExpr]
  exact liftReE_ite_u ha
    ((liftReE_bool P true).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le Bb))
    hb

theorem cpaE_orE_eq {Γ : List (Ty S₁)} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {a b : Expr O₁ Γ .bool} {fa fb : Env (mapCtx M.fSort auxT Γ) → Bool} {Ba Bb : ℕ}
    (ha : SessOK w (aEnc ℓ Pt) A Wd P (cpaE M a) (fun ρ x => x = fa ρ) Ba)
    (hb : SessOK w (aEnc ℓ Pt) A Wd P (cpaE M b) (fun ρ y => y = fb ρ) Bb) :
    SessOK w (aEnc ℓ Pt) A Wd P (cpaE M (orE a b))
      (fun ρ r => (r = true ↔ fa ρ = true ∨ fb ρ = true)) (Ba + Bb) := by
  dsimp only [cpaE, orE, compilePureAuxExpr]
  refine liftReE_ite ha
    ((liftReE_bool _ true).conseq (fun _ h => h)
      (fun ρ r h hr => by
        rcases h with ⟨_, hfa⟩
        have h1 : fa ρ = true := hfa.symm
        simp [hr, h1]) (Nat.zero_le Bb))
    (hb.conseq (fun _ h => h.1) (fun ρ r h hr => by
      have h1 : fa ρ = false := by
        cases hfa : fa ρ
        · rfl
        · exfalso; have h2 : true = false := hfa.symm.trans h.2.symm; cases h2
      simp [hr, h1]) le_rfl)
    (fun _ _ _ _ => Nat.zero_le _)
    (fun hq ρ hp hρ => by
      simp only [LiftQFree, Computational.Proofs.WordRAM.Session.Fig8LiftReSOK.liftReX,
        Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsE,
        Computational.Proofs.ReductionDsl.OpQuery.qFree, Bool.and_eq_true] at hq
      exact (Computational.Proofs.WordRAM.Session.Fig8CkaLiftE.expr_of_liftReE_qFree
        (compilePureAuxExpr M b) hq.2 hb hp hρ).2.2)

/-- For any op-free filter fold `(xs.foldr (fun x acc => if p x then x :: acc else acc) [])`,
the output length is `≤ xs.length` and every element belongs to `xs`. -/
theorem foldr_filter_len_mem {α : Type} (p : α → Bool) :
    ∀ xs : List α,
      (xs.foldr (fun x acc => if p x then x :: acc else acc) []).length ≤ xs.length ∧
        ∀ y ∈ xs.foldr (fun x acc => if p x then x :: acc else acc) [], y ∈ xs
  | [] => ⟨le_rfl, fun _ h => by cases h⟩
  | x :: xs => by
      have ih := foldr_filter_len_mem p xs
      dsimp only [List.foldr_cons]
      cases hp : p x with
      | false =>
          refine ⟨le_trans ih.1 (Nat.le_succ _), fun y hy => List.mem_cons_of_mem x (ih.2 y hy)⟩
      | true =>
          refine ⟨Nat.add_le_add_right ih.1 1, fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem x (ih.2 y hy')

/-- Exact `Fits w 2` helper from `64 ≤ w`. -/
theorem fits_small_of_hw64 {k : ℕ} (hw : 64 ≤ w) (hk : k < 2 ^ 64) : Fits w k :=
  AutoSessFig8FsDynSessOK.fits_small_of_hw64 hw hk

end Helpers

section ExprFitsHelpers

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}

local notation "AEx" => Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
local notation "EF" => exprFitsW w (aEnc ℓ Pt)

theorem exprFitsW_pGet_eval {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (m : AEx Γ (.prod t t)) (p : AEx Γ .bool) (ρ : Env Γ) (hm : EF m ρ) (hp : EF p ρ) :
    EF (pGet m p) ρ := by
  dsimp only [pGet, exprFitsW, Expr.eval, Expr.v0, Env.get]; refine ⟨⟨hm, hp⟩, trivial, ?_⟩; cases p.eval ρ <;> exact trivial

theorem exprFitsW_pSet {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (m : AEx Γ (.prod t t)) (p : AEx Γ .bool) (v : AEx Γ t) (ρ : Env Γ) (hm : EF m ρ) (hp : EF p ρ) (hv : EF v ρ) :
    EF (pSet m p v) ρ := by
  dsimp only [pSet, exprFitsW, Expr.eval, Expr.v0, Env.get]; refine ⟨⟨hm, hp, hv⟩, trivial, ?_⟩; cases p.eval ρ <;> exact ⟨trivial, trivial⟩

theorem exprFitsW_leN {Γ : List (Ty (atomicSig ℓ Pt))} (a b : AEx Γ .nat) (ρ : Env Γ) (ha : EF a ρ) (hb : EF b ρ) :
    EF (leN a b) ρ := ⟨hb, ha⟩

theorem exprFitsW_maxN {Γ : List (Ty (atomicSig ℓ Pt))} (a b : AEx Γ .nat) (ρ : Env Γ) (ha : EF a ρ) (hb : EF b ρ) :
    EF (maxN a b) ρ := by
  dsimp only [maxN, exprFitsW]; refine ⟨⟨ha, hb⟩, ⟨trivial, trivial⟩, ?_⟩; split_ifs <;> exact trivial

theorem exprFitsW_minN {Γ : List (Ty (atomicSig ℓ Pt))} (a b : AEx Γ .nat) (ρ : Env Γ) (ha : EF a ρ) (hb : EF b ρ) :
    EF (minN a b) ρ := by
  dsimp only [minN, exprFitsW]; refine ⟨⟨ha, hb⟩, ⟨trivial, trivial⟩, ?_⟩; split_ifs <;> exact trivial

theorem exprFitsW_boolEq {Γ : List (Ty (atomicSig ℓ Pt))} (a b : AEx Γ .bool) (ρ : Env Γ) (ha : EF a ρ) (hb : EF b ρ) :
    EF (boolEq a b) ρ := by
  dsimp only [boolEq, exprFitsW]; refine ⟨ha, ?_⟩; split_ifs <;> exact hb

theorem exprFitsW_posEq {Γ : List (Ty (atomicSig ℓ Pt))} (a b : AEx Γ posTy) (ρ : Env Γ) (ha : EF a ρ) (hb : EF b ρ) :
    EF (posEq a b) ρ :=
  ⟨⟨ha, hb⟩, exprFitsW_boolEq _ _ _ trivial trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩

theorem exprFitsW_sendsInE (hw : 64 ≤ w) {Γ : List (Ty (atomicSig ℓ Pt))}
    (p : AEx Γ .bool) (t : AEx Γ .nat) (ρ : Env Γ) (hp : EF p ρ) (ht : EF t ρ) :
    EF (sendsInE p t) ρ := by
  dsimp only [sendsInE, exprFitsW, Expr.eval, Expr.v0, Env.get]
  refine ⟨⟨hp, ht⟩, trivial, ?_⟩
  cases p.eval ρ <;> exact ⟨⟨fits_small_of_hw64 hw (by norm_num), trivial⟩, fits_small_of_hw64 hw (by norm_num)⟩

theorem exprFitsW_receiverOfE (hw : 64 ≤ w) {Γ : List (Ty (atomicSig ℓ Pt))} (t : AEx Γ .nat) (ρ : Env Γ) (ht : EF t ρ) :
    EF (receiverOfE t) ρ :=
  ⟨⟨fits_small_of_hw64 hw (by norm_num), ht⟩, fits_small_of_hw64 hw (by norm_num)⟩

theorem exprFitsW_healedByE {Γ : List (Ty (atomicSig ℓ Pt))}
    (tL : AEx Γ (.opt .nat)) (Δ : ℕ) (t : AEx Γ .nat) (ρ : Env Γ) (htL : EF tL ρ) (ht : EF t ρ)
    (hΔ : Fits w Δ) (hAdd : ∀ l, tL.eval ρ = some l → Fits w (l + Δ)) :
    EF (healedByE tL Δ t) ρ := by
  dsimp only [healedByE, exprFitsW, Expr.eval, Expr.v0, Env.get]
  refine ⟨⟨htL, ht⟩, trivial, ?_⟩
  cases h : tL.eval ρ with | none => exact trivial | some l => exact ⟨trivial, trivial, hΔ, hAdd l h⟩

theorem exprFitsW_maxOptE {Γ : List (Ty (atomicSig ℓ Pt))}
    (tL : AEx Γ (.opt .nat)) (t : AEx Γ .nat) (ρ : Env Γ) (htL : EF tL ρ) (ht : EF t ρ) :
    EF (maxOptE tL t) ρ := by
  dsimp only [maxOptE, exprFitsW, Expr.eval, Expr.v0, Env.get]
  refine ⟨⟨htL, ht⟩, trivial, ?_⟩
  cases tL.eval ρ with | none => exact trivial | some _ => exact exprFitsW_maxN _ _ _ trivial trivial

theorem exprFitsW_ltOptE {Γ : List (Ty (atomicSig ℓ Pt))}
    (tL : AEx Γ (.opt .nat)) (t : AEx Γ .nat) (ρ : Env Γ) (htL : EF tL ρ) (ht : EF t ρ) :
    EF (ltOptE tL t) ρ := by
  dsimp only [ltOptE, exprFitsW, Expr.eval, Expr.v0, Env.get]
  refine ⟨⟨htL, ht⟩, trivial, ?_⟩
  cases tL.eval ρ with | none => exact trivial | some _ => exact ⟨trivial, trivial⟩

theorem exprFitsW_optNatEqE {Γ : List (Ty (atomicSig ℓ Pt))}
    (a b : AEx Γ (.opt .nat)) (ρ : Env Γ) (ha : EF a ρ) (hb : EF b ρ) :
    EF (optNatEqE a b) ρ := by
  dsimp only [optNatEqE, exprFitsW, Expr.eval, Expr.v0, Expr.v1, Env.get]
  refine ⟨⟨ha, hb⟩, trivial, ?_⟩
  cases a.eval ρ with
  | none => refine ⟨trivial, ?_⟩; cases b.eval ρ <;> exact trivial
  | some _ => refine ⟨trivial, ?_⟩; cases b.eval ρ with | none => exact trivial | some _ => exact ⟨trivial, trivial⟩

theorem exprFitsW_maxAccSet {Γ : List (Ty (atomicSig ℓ Pt))}
    (ma : AEx Γ (.prod (.tbl .nat) (.tbl .nat))) (p : AEx Γ .bool) (ep val : AEx Γ .nat) (ρ : Env Γ)
    (hma : EF ma ρ) (hp : EF p ρ) (hep : EF ep ρ) (hval : EF val ρ) :
    EF (maxAccSet ma p ep val) ρ :=
  ⟨⟨hma, hp, hep, hval⟩, exprFitsW_pSet _ _ _ _ trivial trivial ⟨exprFitsW_pGet_eval _ _ _ trivial trivial, trivial, trivial⟩⟩

theorem exprFitsW_optNatLit {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : Option ℕ) (ρ : Env Γ) (ho : ∀ l, o = some l → Fits w l) :
    EF (optNatLit (O' := atomicFig8Ops ℓ Pt C Dh encPt encT lam) o) ρ := by
  cases o with | none => exact trivial | some l => exact ho l rfl

theorem exprFitsW_validGuessE {Γ : List (Ty (atomicSig ℓ Pt))} (Δ : ℕ)
    (tL : AEx Γ (.opt .nat)) (t : AEx Γ .nat) (ρ : Env Γ) (htL : EF tL ρ) (ht : EF t ρ)
    (hΔ : Fits w Δ) (hAdd : ∀ l, tL.eval ρ = some l → Fits w (l + Δ)) :
    EF (validGuessE Δ tL t) ρ :=
  exprFitsW_healedByE tL Δ t ρ htL ht hΔ hAdd

end ExprFitsHelpers

/-! ## §2. Record & `cGsTy` State Invariants (`RecInv`, `CgsInv`) and `Engine` Bookkeeping Certs -/

section CkaEngine

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {B0 : ℕ}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

/-- Abbrev for the shallow `ckaSig` signature used by `redCKA*`, `redPRNG*`, and `redFS*`. -/
abbrev Fig8CkaSig (ℓ : ℕ) (Pt : Type) :=
  ckaSig (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

/-- Compiled message type `mapTy (fSortCKA ℓ Pt) (.base .msg)` = `lpubT × PlainT`. -/
abbrev CM (ℓ : ℕ) (Pt : Type) := (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT).denote

/-- Compiled header+ciphertext type `mapTy (fSortCKA ℓ Pt) hdrCtTy` = `fig8HdrT × lctT`. -/
abbrev CHdrCt (ℓ : ℕ) (Pt : Type) := (Ty.prod (fig8HdrT (ℓ := ℓ) (Pt := Pt)) lctT).denote

/-- Compiled record type `mapTy (fSortCKA ℓ Pt) cRecTy` = `(Bool × ℕ × ℕ) × (CM × CHdrCt)`. -/
abbrev CRec (ℓ : ℕ) (Pt : Type) := (Bool × ℕ × ℕ) × (CM ℓ Pt × CHdrCt ℓ Pt)

/-- Per-record invariant stored in `cGsTrans` (every record produced by `transmit` / `chall`).
`ser.length ≤ rawCap` is **`n`-independent** (`rawCap ≤ 18*ℓ + 2^14` from `signalMsgEncode`),
allowing `cInTransitE` to bound every `eqE` byte comparison via `min ser₁.len ser₂.len ≤ rawCap`. -/
@[expose] def RecInv (qep k rawCap mCap ptCap : ℕ) (r : CRec ℓ Pt) : Prop :=
  r.1.2.1 ≤ qep + 1 ∧
  r.1.2.2 ≤ k ∧
  r.2.1.1.2.1.length ≤ mCap ∧
  optBytesLen r.2.1.1.2.2.2 ≤ mCap ∧
  optPtBitsLe ptCap r.2.2.1.2 ∧
  r.2.2.2.2.1.1.length ≤ rawCap

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem RecInv.mono {qep k k' rawCap mCap ptCap : ℕ} (hk : k ≤ k') {r : CRec ℓ Pt}
    (h : RecInv qep k rawCap mCap ptCap r) : RecInv qep k' rawCap mCap ptCap r :=
  ⟨h.1, le_trans h.2.1 hk, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Compiled `cGsTy` denote shape for an arbitrary mapped virtual-party type `vpT'`. -/
abbrev CGs (ℓ : ℕ) (Pt : Type) (vpT' : Type) :=
  (vpT' × vpT') × Bool × Bool × (ℕ × ℕ) × (ℕ × ℕ) × Option ℕ ×
    List (CRec ℓ Pt) × List (Bool × ℕ × ℕ) ×
    ((ℕ → ℕ → Bool) × (ℕ → ℕ → Bool)) × ((ℕ → ℕ) × (ℕ → ℕ)) ×
    List ℕ × List (Bool × ℕ)

/-- Step-indexed invariant for `cGsTy vpT` across `k ≤ q` handle calls. -/
@[expose] def CgsInv {vpT' : Type} (vpOK : vpT' → Prop)
    (qep k rawCap mCap ptCap Bmax : ℕ) (s : CGs ℓ Pt vpT') : Prop :=
  let (st, (_, (_, (ep, (idx, (tL, (trList, (chall, (_, (maxAcc, (leaks, corrs))))))))))) := s
  vpOK st.1 ∧ vpOK st.2 ∧
  ep.1 ≤ qep + 1 ∧ ep.2 ≤ qep + 1 ∧
  idx.1 ≤ k ∧ idx.2 ≤ k ∧
  (∀ l, tL = some l → l ≤ qep + 1) ∧
  trList.length ≤ k ∧ (∀ r ∈ trList, RecInv qep k rawCap mCap ptCap r) ∧
  chall.length ≤ k ∧
  (∀ e, maxAcc.1 e ≤ Bmax ∧ maxAcc.2 e ≤ Bmax) ∧
  leaks.length ≤ k ∧ (∀ l ∈ leaks, l ≤ qep + 1) ∧
  corrs.length ≤ k ∧ (∀ c ∈ corrs, c.2 ≤ qep + 1)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem CgsInv.mono {vpT' : Type} {vpOK : vpT' → Prop}
    {qep k k' rawCap mCap ptCap Bmax : ℕ} (hk : k ≤ k') {s : CGs ℓ Pt vpT'}
    (h : CgsInv vpOK qep k rawCap mCap ptCap Bmax s) :
    CgsInv vpOK qep k' rawCap mCap ptCap Bmax s := by
  rcases s with ⟨st, b, win, ep, idx, tL, trList, chall, comp, maxAcc, leaks, corrs⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, h2, h3, h4, le_trans h5 hk, le_trans h6 hk, h7, le_trans h8 hk,
    fun r hr => (h9 r hr).mono hk, le_trans h10 hk, h11, le_trans h12 hk, h13,
    le_trans h14 hk, h15⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem CgsInv.mono_vp {vpT' : Type} {vpOK vpOK' : vpT' → Prop}
    (hvp : ∀ v, vpOK v → vpOK' v)
    {qep k k' rawCap mCap ptCap Bmax : ℕ} (hk : k ≤ k') {s : CGs ℓ Pt vpT'}
    (h : CgsInv vpOK qep k rawCap mCap ptCap Bmax s) :
    CgsInv vpOK' qep k' rawCap mCap ptCap Bmax s := by
  rcases s with ⟨st, b, win, ep, idx, tL, trList, chall, comp, maxAcc, leaks, corrs⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨hvp _ h1, hvp _ h2, h3, h4, le_trans h5 hk, le_trans h6 hk, h7, le_trans h8 hk,
    fun r hr => (h9 r hr).mono hk, le_trans h10 hk, h11, le_trans h12 hk, h13,
    le_trans h14 hk, h15⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
/-- Initial `cGsInitE` satisfies `CgsInv` at `k = 0`. -/
theorem CgsInv.init {vpT' : Type} {vpOK : vpT' → Prop} {vA vB : vpT'} (b : Bool)
    (hA : vpOK vA) (hB : vpOK vB) (qep rawCap mCap ptCap Bmax : ℕ) :
    CgsInv (ℓ := ℓ) (Pt := Pt) vpOK qep 0 rawCap mCap ptCap Bmax
      ((vA, vB), b, false, (0, 0), (0, 0), none, [], [],
        ((fun _ _ => false), (fun _ _ => false)), ((fun _ => 0), (fun _ => 0)), [], []) :=
  ⟨hA, hB, Nat.zero_le _, Nat.zero_le _, le_rfl, le_rfl, (fun _ h => by cases h),
    le_rfl, (fun _ h => by cases h), le_rfl, (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩),
    le_rfl, (fun _ h => by cases h), le_rfl, (fun _ h => by cases h)⟩

/-- Concrete `PureAuxBundle` for any `ckaSig` reduction (`fSort = fSortCKA`, `opMacro = ckaOpMacro`).
By structure eta, `ckaPureAuxBundle`, `prngPureAuxBundle`, and `fsPureAuxBundle` are
**definitionally equal** (`rfl`) to `mkCkaBundle _ _`. -/
@[expose, reducible] def mkCkaBundle
    {I₁ : Iface (Fig8CkaSig ℓ Pt) (unifSpec + W)}
    (sMac : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s)))
    (qMac : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g))) :
    PureAuxBundle (Fig8CkaSig ℓ Pt) (atomicSig ℓ Pt)
      (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      I₁ (withAtomicSmp I) (.prod IdKey IdKey) where
  fSort := fSortCKA ℓ Pt
  opMacro := ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0
  sampMacro := sMac
  queryMacro := qMac


/-- Pure word-size arithmetic hypotheses for `SM/Engine` bookkeeping at `(w, L, Δ, qep, maxSkip, Bmax)`. -/
structure EngineFits (w L Δ qep k maxSkip Bmax : ℕ) (π : Policy) : Prop where
  hw64 : 64 ≤ w
  hL : Fits w (L + 1)
  hk : Fits w (k + 1)
  hEpΔ : Fits w (qep + Δ + 2)
  hMaxAcc : Fits w (Bmax + maxSkip + 1)
  htStar : Fits w π.tStar
  htL : ∀ l, π.tL = some l → Fits w (l + Δ)

theorem EngineFits.fits_L {w L Δ qep k maxSkip Bmax : ℕ} {π : Policy}
    (hf : EngineFits w L Δ qep k maxSkip Bmax π) : Fits w L :=
  lt_of_le_of_lt (Nat.le_succ L) hf.hL

theorem EngineFits.fits_Δ {w L Δ qep k maxSkip Bmax : ℕ} {π : Policy}
    (hf : EngineFits w L Δ qep k maxSkip Bmax π) : Fits w Δ :=
  lt_of_le_of_lt (by omega) hf.hEpΔ


theorem EngineFits.fits_qep1 {w L Δ qep k maxSkip Bmax : ℕ} {π : Policy}
    (hf : EngineFits w L Δ qep k maxSkip Bmax π) : Fits w (qep + 1) :=
  lt_of_le_of_lt (by omega) hf.hEpΔ


theorem EngineFits.fits_tL {w L Δ qep k maxSkip Bmax : ℕ} {π : Policy}
    (hf : EngineFits w L Δ qep k maxSkip Bmax π) : ∀ l, π.tL = some l → Fits w l :=
  fun l hl => lt_of_le_of_lt (Nat.le_add_right l Δ) (hf.htL l hl)

/-! ### Generic `B = 0` `SM/Engine` bookkeeping certs (`mkCkaBundle sMac qMac`) -/

section OpFreeBookkeeping

variable {I₁ : Iface (Fig8CkaSig ℓ Pt) (unifSpec + W)}
  {sMac : (s : I₁.smp.Samp) →
    Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
      (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s))}
  {qMac : (g : I₁.Tag) →
    Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
      (mapTy (fSortCKA ℓ Pt) (I₁.cod g))}

local notation "OO" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation "MB" =>
  mkCkaBundle (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (idOf := idOf) (lam := lam) (B0 := B0) (I := I) (I₁ := I₁) sMac qMac

/-- Shorthand for `letE arg body` where `body` is op-free (`exprHasNoOps body = true`).
Propagates `body` top-down so Lean unifies `exprFitsW` without metavariables. -/
theorem cpaE_let_noOp
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {a b : Ty (Fig8CkaSig ℓ Pt)}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {Qa : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) →
      (mapTy (fSortCKA ℓ Pt) a).denote → Prop}
    {Q : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) →
      (mapTy (fSortCKA ℓ Pt) b).denote → Prop}
    {Ba : ℕ} {arg : Expr OO Γ a} {body : Expr OO (a :: Γ) b}
    (ha : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB arg) Qa Ba)
    (hno : exprHasNoOps body = true)
    (hfits : ∀ ρ, P (envTl ρ) ∧ Qa (envTl ρ) (envHd ρ) → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MB body) ρ)
    (hpost : ∀ ρ, P (envTl ρ) ∧ Qa (envTl ρ) (envHd ρ) → EnvFitsW w (aEnc ℓ Pt) ρ →
      Q (envTl ρ) ((compilePureAuxExpr MB body).eval ρ)) :
    SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB (.letE arg body)) Q Ba :=
  (liftReE_letE ha (liftReE_cpa_noOp MB body hno hfits hpost)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

omit [BitCodec Pt] in
theorem optNatLit_compile_eval {I₁ : Iface (Fig8CkaSig ℓ Pt) (unifSpec + W)}
    {sMac qMac} {Γ : List (Ty (Fig8CkaSig ℓ Pt))} (o : Option ℕ)
    (ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ)) :
    (compilePureAuxExpr
      (mkCkaBundle (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (idOf := idOf) (lam := lam) (B0 := B0) (I := I) (I₁ := I₁) sMac qMac)
      (optNatLit (Γ' := Γ) o)).eval ρ = o := by
  cases o <;> rfl

theorem exprFitsW_optNatLit_cpa {I₁ : Iface (Fig8CkaSig ℓ Pt) (unifSpec + W)}
    {sMac qMac} {Γ : List (Ty (Fig8CkaSig ℓ Pt))} (o : Option ℕ)
    (ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ))
    (ho : ∀ l, o = some l → Fits w l) :
    exprFitsW w (aEnc ℓ Pt)
      (compilePureAuxExpr
        (mkCkaBundle (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
          (idOf := idOf) (lam := lam) (B0 := B0) (I := I) (I₁ := I₁) sMac qMac)
        (optNatLit (Γ' := Γ) o)) ρ := by
  cases o with
  | none => exact trivial
  | some l => exact ho l rfl


theorem optNatLit_hasNoOps {S : Sig} {O : Ops S} {Γ : List (Ty S)} (o : Option ℕ) :
    exprHasNoOps (optNatLit (O' := O) (Γ' := Γ) o) = true := by
  cases o <;> rfl

/-- Pure `cGsInitE`: builds an initial `cGsTy` value satisfying `CgsInv` at `k = 0` (`B = BvA + BvB + Bb`). -/
theorem cGsInitE_sessOK {vpT : Ty (Fig8CkaSig ℓ Pt)}
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {vpOK : (mapTy (fSortCKA ℓ Pt) vpT).denote → Prop}
    {qep rawCap mCap ptCap Bmax : ℕ}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {vA vB : Expr OO Γ vpT} {b : Expr OO Γ .bool} {BA BB Bb : ℕ}
    (hw64 : 64 ≤ w)
    (hA : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB vA) (fun _ v => vpOK v) BA)
    (hB : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB vB) (fun _ v => vpOK v) BB)
    (hb : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB b) (fun _ _ => True) Bb) :
    SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB (cGsInitE vA vB b))
      (fun _ g => CgsInv vpOK qep 0 rawCap mCap ptCap Bmax g) (BA + BB + Bb) := by
  have h0 : Fits w 0 := fits_small_of_hw64 hw64 (by norm_num)
  dsimp only [cpaE, cGsInitE, cGsMk, compilePureAuxExpr]
  refine (liftReE_pair (liftReE_pair hA hB)
    (liftReE_pair hb
      (liftReE_pair (liftReE_bool P false)
        (liftReE_pair (liftReE_pair (liftReE_nat P 0 h0) (liftReE_nat P 0 h0))
          (liftReE_pair (liftReE_pair (liftReE_nat P 0 h0) (liftReE_nat P 0 h0))
            (liftReE_pair (liftReE_none P)
              (liftReE_pair (liftReE_nil P)
                (liftReE_pair (liftReE_nil P)
                  (liftReE_pair
                    (liftReE_pair (liftReE_tconst (liftReE_tconst (liftReE_bool P false)))
                      (liftReE_tconst (liftReE_tconst (liftReE_bool P false))))
                    (liftReE_pair
                      (liftReE_pair (liftReE_tconst (liftReE_nat P 0 h0))
                        (liftReE_tconst (liftReE_nat P 0 h0)))
                      (liftReE_pair (liftReE_nil P) (liftReE_nil P)))))))))))).conseq
    (fun _ h => h) ?_ (by omega)
  intro ρ g _ hg
  rcases g with ⟨⟨a, b'⟩, bit, win, ⟨epA, epB⟩, ⟨idxA, idxB⟩, tL, trList, chall, ⟨cA, cB⟩, ⟨mA, mB⟩, leaks, corrs⟩
  obtain ⟨⟨ha, hb'⟩, _, hwin, ⟨hepA, hepB⟩, ⟨hidxA, hidxB⟩, htL, htr, hch, _,
    ⟨⟨⟨_, rfl, hmA⟩, ⟨_, rfl, hmB⟩⟩, hlk, hcr⟩⟩ := hg
  have : win = false := hwin
  have : epA = 0 := hepA; have : epB = 0 := hepB
  have : idxA = 0 := hidxA; have : idxB = 0 := hidxB
  have : tL = none := htL; have : trList = [] := htr; have : chall = [] := hch
  have : leaks = [] := hlk; have : corrs = [] := hcr
  subst_vars
  exact show CgsInv (ℓ := ℓ) (Pt := Pt) vpOK qep 0 rawCap mCap ptCap Bmax _ from
    ⟨ha, hb', Nat.zero_le _, Nat.zero_le _, le_rfl, le_rfl, (fun _ h => by cases h),
      le_rfl, (fun _ h => by cases h), le_rfl, (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩),
      le_rfl, (fun _ h => by cases h), le_rfl, (fun _ h => by cases h)⟩

/-- `cGsSetWin` (`B = Bs + Bw`, preserves `CgsInv`). -/
theorem cGsSetWin_sessOK {vpT : Ty (Fig8CkaSig ℓ Pt)}
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {vpOK : (mapTy (fSortCKA ℓ Pt) vpT).denote → Prop}
    {qep k rawCap mCap ptCap Bmax : ℕ}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {s : Expr OO Γ (cGsTy vpT)} {wb : Expr OO Γ .bool} {Bs Bw : ℕ}
    (hs : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB s)
      (fun _ g => CgsInv vpOK qep k rawCap mCap ptCap Bmax g) Bs)
    (hwb : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB wb) (fun _ _ => True) Bw) :
    SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB (cGsSetWin s wb))
      (fun _ g' => CgsInv vpOK qep k rawCap mCap ptCap Bmax g') (Bs + Bw) := by
  dsimp only [cGsSetWin]
  refine cpaE_let_noOp (liftReE_pair hs hwb) rfl ?_ ?_
  · intro _ _ _
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial⟩
  · intro ρ hp _
    rcases ρ with _ | ⟨⟨⟨st, b, win, ep, idx, tL, trList, chall, comp, maxAcc, leaks, corrs⟩, nw⟩, _⟩
    exact hp.2.1

/-- `cGsSetStP` (`B = Bs + Bp + Bst`, preserves `CgsInv`). -/
theorem cGsSetStP_sessOK {vpT : Ty (Fig8CkaSig ℓ Pt)}
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {vpOK : (mapTy (fSortCKA ℓ Pt) vpT).denote → Prop}
    {qep k rawCap mCap ptCap Bmax : ℕ}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {s : Expr OO Γ (cGsTy vpT)} {p : Expr OO Γ .bool} {st' : Expr OO Γ vpT}
    {Bs Bp Bst : ℕ}
    (hs : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB s)
      (fun _ g => CgsInv vpOK qep k rawCap mCap ptCap Bmax g) Bs)
    (hp : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB p) (fun _ _ => True) Bp)
    (hst : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB st') (fun _ v => vpOK v) Bst) :
    SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB (cGsSetStP s p st'))
      (fun _ g' => CgsInv vpOK qep k rawCap mCap ptCap Bmax g') (Bs + Bp + Bst) := by
  dsimp only [cGsSetStP]
  refine (cpaE_let_noOp (liftReE_pair hs (liftReE_pair hp hst)) rfl ?_ ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  · intro ρ _ _
    exact ⟨exprFitsW_pSet _ _ _ ρ trivial trivial trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · intro ρ hP _
    rcases ρ with _ | ⟨⟨⟨⟨vA, vB⟩, b, win, ep, idx, tL, trList, chall, comp, maxAcc, leaks, corrs⟩, pb, nv⟩, _⟩
    obtain ⟨hA, hB, hr⟩ := hP.2.1
    have hnv : vpOK nv := hP.2.2.2
    cases pb <;> exact ⟨by first | exact hnv | exact hA, by first | exact hnv | exact hB, hr⟩

/-- `cSafeChE` (`B = Bs + Bp`). -/
theorem cSafeChE_sessOK {vpT : Ty (Fig8CkaSig ℓ Pt)}
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {vpOK : (mapTy (fSortCKA ℓ Pt) vpT).denote → Prop}
    {Δ qep k rawCap mCap ptCap Bmax : ℕ}
    (hEpΔ : Fits w (qep + Δ + 2))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {s : Expr OO Γ (cGsTy vpT)} {p : Expr OO Γ .bool} {Bs Bp : ℕ}
    (hs : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB s)
      (fun _ g => CgsInv vpOK qep k rawCap mCap ptCap Bmax g) Bs)
    (hp : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB p) (fun _ _ => True) Bp) :
    SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB (cSafeChE Δ s p)) (fun _ _ => True) (Bs + Bp) := by
  dsimp only [cSafeChE]
  refine cpaE_let_noOp (liftReE_pair hs hp) rfl ?_ (fun _ _ _ => trivial)
  intro ρ hP _
  refine exprFitsW_healedByE _ Δ _ ρ trivial (exprFitsW_pGet_eval _ _ ρ trivial trivial)
    (lt_of_le_of_lt (by omega) hEpΔ) ?_
  intro l hl
  rcases ρ with _ | ⟨⟨⟨st, b, win, ep, idx, tL, trList, chall, comp, maxAcc, leaks, corrs⟩, pb⟩, _⟩
  obtain ⟨_, _, _, _, _, _, htL, _⟩ := hP.2.1
  have htl : l ≤ qep + 1 := htL l hl
  exact lt_of_le_of_lt (Nat.add_le_add_right htl Δ |>.trans (by omega)) hEpΔ

/-- `cSafeInjE` (`B = Bs`). -/
theorem cSafeInjE_sessOK {vpT : Ty (Fig8CkaSig ℓ Pt)}
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {vpOK : (mapTy (fSortCKA ℓ Pt) vpT).denote → Prop}
    {Δ qep k rawCap mCap ptCap Bmax : ℕ}
    (hEpΔ : Fits w (qep + Δ + 2))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {s : Expr OO Γ (cGsTy vpT)} {Bs : ℕ}
    (hs : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB s)
      (fun _ g => CgsInv vpOK qep k rawCap mCap ptCap Bmax g) Bs) :
    SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB (cSafeInjE Δ s)) (fun _ _ => True) Bs := by
  dsimp only [cSafeInjE]
  refine cpaE_let_noOp hs rfl ?_ (fun _ _ _ => trivial)
  intro ρ hP _
  refine exprFitsW_healedByE _ Δ _ ρ trivial (exprFitsW_minN _ _ ρ trivial trivial)
    (lt_of_le_of_lt (by omega) hEpΔ) ?_
  intro l hl
  rcases ρ with _ | ⟨⟨st, b, win, ep, idx, tL, trList, chall, comp, maxAcc, leaks, corrs⟩, _⟩
  obtain ⟨_, _, _, _, _, _, htL, _⟩ := hP.2
  have htl : l ≤ qep + 1 := htL l hl
  exact lt_of_le_of_lt (Nat.add_le_add_right htl Δ |>.trans (by omega)) hEpΔ

private theorem cEpMgmtE_fits_helper {vpT : Ty (Fig8CkaSig ℓ Pt)} {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {vpOK : (mapTy (fSortCKA ℓ Pt) vpT).denote → Prop} {Δ qep k rawCap mCap ptCap Bmax : ℕ}
    (hw64 : 64 ≤ w) (hk1 : Fits w (k + 1)) (hEpΔ : Fits w (qep + Δ + 2))
    (ρ : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (.prod (cGsTy vpT) (.prod .bool .bool) :: Γ)))
    (hs : CgsInv vpOK qep k rawCap mCap ptCap Bmax (envHd ρ).1) :
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MB (let s0 : Expr OO (.prod (cGsTy vpT) (.prod .bool .bool) :: Γ) (cGsTy vpT) := .fst .v0
      let p0 : Expr OO _ .bool := .fst (.snd .v0)
      let bad0 : Expr OO _ .bool := .snd (.snd .v0)
      let epP := pGet (cGsEpoch s0) p0
      let epNext := .add epP (.nat 1)
      .ite (sendsInE p0 epNext)
        (.ite (.lt (.nat qep) epNext) .none
          (.letE (.ite (.and bad0 (.not (cSafeChE Δ s0 p0))) (cLeakE s0 epNext) s0)
            (.some (cGsMk (cGsSt .v0) (cGsB .v0) (cGsWin .v0)
              (pSet (cGsEpoch .v0) (.fst (.snd .v1)) (.add (pGet (cGsEpoch .v0) (.fst (.snd .v1))) (.nat 1)))
              (pSet (cGsIdx .v0) (.fst (.snd .v1)) (.nat 0))
              (cGsTL .v0) (cGsTrans .v0) (cGsChall .v0) (cGsComp .v0)
              (cGsMaxAcc .v0) (cGsLeaks .v0) (cGsCorrs .v0)))))
        (.ite (.lt (.nat qep) epP) .none (.some s0)))) ρ := by
  have h0 : Fits w 0 := fits_small_of_hw64 hw64 (by norm_num)
  have h1 : Fits w 1 := fits_small_of_hw64 hw64 (by norm_num)
  have hqep : Fits w qep := lt_of_le_of_lt (by omega) hEpΔ
  have hΔ : Fits w Δ := lt_of_le_of_lt (by omega) hEpΔ
  rcases ρ with _ | ⟨⟨⟨st, b, win, ⟨epA, epB⟩, idx, tL, trList, chall, comp, maxAcc, leaks, corrs⟩, pb, badv⟩, ρ_rest⟩
  obtain ⟨_, _, hepA, hepB, _, _, htL, _, _, _, _, hlen, _⟩ := hs
  have hEpAdd : exprFitsW w (aEnc ℓ Pt)
      (compilePureAuxExpr MB (.add (pGet (cGsEpoch (Γ' := .prod (cGsTy vpT) (.prod .bool .bool) :: Γ) (.fst .v0)) (.fst (.snd .v0))) (.nat 1)))
      (Env.cons (((st, b, win, (epA, epB), idx, tL, trList, chall, comp, maxAcc, leaks, corrs), pb, badv)) ρ_rest) := by
    refine ⟨exprFitsW_pGet_eval _ _ _ trivial trivial, h1, ?_⟩
    cases pb with
    | false => change Fits w (epA + 1); exact lt_of_le_of_lt (by omega) hEpΔ
    | true => change Fits w (epB + 1); exact lt_of_le_of_lt (by omega) hEpΔ
  refine ⟨exprFitsW_sendsInE hw64 _ _ _ trivial hEpAdd, ?_⟩
  split_ifs
  · refine ⟨⟨hqep, hEpAdd⟩, ?_⟩
    split_ifs
    · exact trivial
    · refine ⟨⟨⟨trivial, ⟨⟨trivial, trivial⟩,
          exprFitsW_healedByE _ Δ _ _ trivial (exprFitsW_pGet_eval _ _ _ trivial trivial) hΔ
            (fun l hl => lt_of_le_of_lt (by have := htL l hl; omega) hEpΔ)⟩⟩, ?_⟩, ?_⟩
      · split_ifs
        · refine ⟨⟨trivial, hEpAdd⟩, trivial, trivial, trivial, trivial, trivial,
            exprFitsW_maxOptE _ _ _ trivial trivial, trivial, trivial, trivial, trivial,
            ⟨exprFitsW_maxOptE _ _ _ trivial trivial, trivial, lt_of_le_of_lt (Nat.add_le_add_right hlen 1) hk1⟩, trivial⟩
        · exact trivial
      · have hEp1 : ∀ (g1 : CGs ℓ Pt (mapTy (fSortCKA ℓ Pt) vpT).denote),
            g1.2.2.2.1 = (epA, epB) →
            exprFitsW w (aEnc ℓ Pt)
              (compilePureAuxExpr MB (.some (cGsMk (cGsSt (Γ' := cGsTy vpT :: .prod (cGsTy vpT) (.prod .bool .bool) :: Γ) .v0)
                (cGsB .v0) (cGsWin .v0)
                (pSet (cGsEpoch .v0) (.fst (.snd .v1)) (.add (pGet (cGsEpoch .v0) (.fst (.snd .v1))) (.nat 1)))
                (pSet (cGsIdx .v0) (.fst (.snd .v1)) (.nat 0))
                (cGsTL .v0) (cGsTrans .v0) (cGsChall .v0) (cGsComp .v0)
                (cGsMaxAcc .v0) (cGsLeaks .v0) (cGsCorrs .v0))))
              (Env.cons g1 (Env.cons (((st, b, win, (epA, epB), idx, tL, trList, chall, comp, maxAcc, leaks, corrs), pb, badv)) ρ_rest)) := by
          intro ⟨_, _, _, ⟨eA', eB'⟩, _⟩ heq
          injection heq with hA' hB'; subst eA' eB'
          refine ⟨trivial, trivial, trivial,
            exprFitsW_pSet _ _ _ _ trivial trivial ⟨exprFitsW_pGet_eval _ _ _ trivial trivial, h1, ?_⟩,
            exprFitsW_pSet _ _ _ _ trivial trivial h0,
            trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
          cases pb with
          | false => change Fits w (epA + 1); exact lt_of_le_of_lt (by omega) hEpΔ
          | true => change Fits w (epB + 1); exact lt_of_le_of_lt (by omega) hEpΔ
        have hite : ∀ (c : Bool) (x y : CGs ℓ Pt (mapTy (fSortCKA ℓ Pt) vpT).denote),
            x.2.2.2.1 = (epA, epB) → y.2.2.2.1 = (epA, epB) → (if c = true then x else y).2.2.2.1 = (epA, epB) := by
          intro c x y hx hy; cases c with | false => exact hy | true => exact hx
        exact hEp1 _ (hite _ _ _ rfl rfl)
  · refine ⟨⟨hqep, exprFitsW_pGet_eval _ _ _ trivial trivial⟩, ?_⟩
    split_ifs <;> exact trivial

/-- `cEpMgmtE`: preserves `trList.length ≤ k`, `chall.length ≤ k`, `corrs.length ≤ k`, `idx ≤ k`,
`epoch ≤ qep + 1`, and bumps `leaks.length ≤ k + 1` (`B = Bs + Bp + Bbad`). -/
theorem cEpMgmtE_sessOK {vpT : Ty (Fig8CkaSig ℓ Pt)}
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {vpOK : (mapTy (fSortCKA ℓ Pt) vpT).denote → Prop}
    {Δ qep k rawCap mCap ptCap Bmax : ℕ}
    (hw64 : 64 ≤ w) (hk1 : Fits w (k + 1)) (hEpΔ : Fits w (qep + Δ + 2))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {s : Expr OO Γ (cGsTy vpT)} {p bad : Expr OO Γ .bool} {Bs Bp Bb : ℕ}
    (hs : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB s)
      (fun _ g => CgsInv vpOK qep k rawCap mCap ptCap Bmax g) Bs)
    (hp : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB p) (fun _ _ => True) Bp)
    (hbad : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB bad) (fun _ _ => True) Bb) :
    SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB (cEpMgmtE Δ qep s p bad))
      (fun _ o => ∀ g', o = some g' →
        CgsInv vpOK qep (k + 1) rawCap mCap ptCap Bmax g' ∧
        g'.2.2.2.2.1.1 ≤ k ∧ g'.2.2.2.2.1.2 ≤ k ∧
        g'.2.2.2.2.2.2.1.length ≤ k ∧
        (∀ r ∈ g'.2.2.2.2.2.2.1, RecInv qep k rawCap mCap ptCap r) ∧
        g'.2.2.2.2.2.2.2.1.length ≤ k ∧
        g'.2.2.2.2.2.2.2.2.2.2.2.length ≤ k) (Bs + Bp + Bb) := by
  dsimp only [cEpMgmtE]
  refine (cpaE_let_noOp (liftReE_pair hs (liftReE_pair hp hbad)) rfl
    (fun ρ hP _ => cEpMgmtE_fits_helper hw64 hk1 hEpΔ ρ hP.2.1) ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  intro ρ hP _ g' hg'
  rcases ρ with _ | ⟨⟨⟨st, b, win, ⟨epA, epB⟩, ⟨idxA, idxB⟩, tL, trList, chall, comp, maxAcc, leaks, corrs⟩, pb, badv⟩, ρ_rest⟩
  change ℕ at epA epB idxA idxB; change Option ℕ at tL; change Bool at pb badv
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hP.2.1
  cases pb <;> simp only [compilePureAuxExpr, Expr.eval, Env.get, mapVarAux, cGsMk, cGsSt, cGsB, cGsWin, cGsEpoch,
    cGsIdx, cGsTL, cGsTrans, cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, cLeakE, cSafeChE, healedByE,
    pGet, pSet, maxOptE, maxN, leN, sendsInE, Expr.v0, Expr.v1, Bool.false_eq_true, ite_true, ite_false] at hg' <;>
    split_ifs at hg' with hsnd hlt hlk <;> cases hg'
  · have hq : epA + 1 ≤ qep := by
      have : ¬(qep < epA + 1) := by simpa using hlt
      omega
    exact ⟨⟨h1, h2, by dsimp only; omega, h4, Nat.zero_le _, le_trans h6 (Nat.le_succ k),
      (fun z hz => by
        injection hz with hz; subst hz
        cases tL with | none => dsimp only; omega | some x => have := h7 x rfl; dsimp only; split_ifs <;> omega),
      le_trans h8 (Nat.le_succ k), fun r hr => (h9 r hr).mono (Nat.le_succ k),
      le_trans h10 (Nat.le_succ k), h11, Nat.add_le_add_right h12 1,
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · cases tL with | none => dsimp only; omega | some y => have := h7 y rfl; dsimp only; split_ifs <;> omega
        · exact h13 x hx'),
      le_trans h14 (Nat.le_succ k), h15⟩, Nat.zero_le k, h6, h8, h9, h10, h14⟩
  · have hq : epA + 1 ≤ qep := by
      have : ¬(qep < epA + 1) := by simpa using hlt
      omega
    exact ⟨⟨h1, h2, by dsimp only; omega, h4, Nat.zero_le _, le_trans h6 (Nat.le_succ k), h7,
      le_trans h8 (Nat.le_succ k), fun r hr => (h9 r hr).mono (Nat.le_succ k),
      le_trans h10 (Nat.le_succ k), h11, le_trans h12 (Nat.le_succ k), h13,
      le_trans h14 (Nat.le_succ k), h15⟩, Nat.zero_le k, h6, h8, h9, h10, h14⟩
  · exact ⟨⟨h1, h2, h3, h4, le_trans h5 (Nat.le_succ k), le_trans h6 (Nat.le_succ k), h7,
      le_trans h8 (Nat.le_succ k), fun r hr => (h9 r hr).mono (Nat.le_succ k),
      le_trans h10 (Nat.le_succ k), h11, le_trans h12 (Nat.le_succ k), h13,
      le_trans h14 (Nat.le_succ k), h15⟩, h5, h6, h8, h9, h10, h14⟩
  · have hq : epB + 1 ≤ qep := by
      have : ¬(qep < epB + 1) := by simpa using hlt
      omega
    exact ⟨⟨h1, h2, h3, by dsimp only; omega, le_trans h5 (Nat.le_succ k), Nat.zero_le _,
      (fun z hz => by
        injection hz with hz; subst hz
        cases tL with | none => dsimp only; omega | some x => have := h7 x rfl; dsimp only; split_ifs <;> omega),
      le_trans h8 (Nat.le_succ k), fun r hr => (h9 r hr).mono (Nat.le_succ k),
      le_trans h10 (Nat.le_succ k), h11, Nat.add_le_add_right h12 1,
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · cases tL with | none => dsimp only; omega | some y => have := h7 y rfl; dsimp only; split_ifs <;> omega
        · exact h13 x hx'),
      le_trans h14 (Nat.le_succ k), h15⟩, h5, Nat.zero_le k, h8, h9, h10, h14⟩
  · have hq : epB + 1 ≤ qep := by
      have : ¬(qep < epB + 1) := by simpa using hlt
      omega
    exact ⟨⟨h1, h2, h3, by dsimp only; omega, le_trans h5 (Nat.le_succ k), Nat.zero_le _, h7,
      le_trans h8 (Nat.le_succ k), fun r hr => (h9 r hr).mono (Nat.le_succ k),
      le_trans h10 (Nat.le_succ k), h11, le_trans h12 (Nat.le_succ k), h13,
      le_trans h14 (Nat.le_succ k), h15⟩, h5, Nat.zero_le k, h8, h9, h10, h14⟩
  · exact ⟨⟨h1, h2, h3, h4, le_trans h5 (Nat.le_succ k), le_trans h6 (Nat.le_succ k), h7,
      le_trans h8 (Nat.le_succ k), fun r hr => (h9 r hr).mono (Nat.le_succ k),
      le_trans h10 (Nat.le_succ k), h11, le_trans h12 (Nat.le_succ k), h13,
      le_trans h14 (Nat.le_succ k), h15⟩, h5, h6, h8, h9, h10, h14⟩


/-- `cRecordE` (`B = Bs + Bp + Bst + Br + Bch`). Prepends 1 record (`trList.length ≤ k → k + 1`). -/
theorem cRecordE_sessOK {vpT : Ty (Fig8CkaSig ℓ Pt)}
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {vpOK : (mapTy (fSortCKA ℓ Pt) vpT).denote → Prop}
    {L Δ qep k rawCap mCap ptCap Bmax : ℕ}
    (hk1 : Fits w (k + 1)) (hEpΔ : Fits w (qep + Δ + 2))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {s : Expr OO Γ (cGsTy vpT)} {p : Expr OO Γ .bool} {st' : Expr OO Γ vpT}
    {r : Expr OO Γ cRecTy} {isChall : Expr OO Γ .bool} {Bs Bp Bst Br Bch : ℕ}
    (hs : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB s)
      (fun _ g =>
        CgsInv vpOK qep (k + 1) rawCap mCap ptCap Bmax g ∧
        g.2.2.2.2.2.2.1.length ≤ k ∧
        (∀ x ∈ g.2.2.2.2.2.2.1, RecInv qep k rawCap mCap ptCap x) ∧
        g.2.2.2.2.2.2.2.1.length ≤ k) Bs)
    (hp : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB p) (fun _ _ => True) Bp)
    (hst : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB st') (fun _ v => vpOK v) Bst)
    (hr : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB r)
      (fun _ rec_ => RecInv qep (k + 1) rawCap mCap ptCap rec_) Br)
    (hch : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB isChall) (fun _ _ => True) Bch) :
    SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB (cRecordE L Δ s p st' r isChall))
      (fun _ g' => CgsInv vpOK qep (k + 1) rawCap mCap ptCap Bmax g')
      (Bs + Bp + Bst + Br + Bch) := by
  have hΔ : Fits w Δ := lt_of_le_of_lt (by omega) hEpΔ
  dsimp only [cRecordE]
  refine (cpaE_let_noOp (liftReE_pair hs (liftReE_pair hp (liftReE_pair hst (liftReE_pair hr hch)))) rfl ?_ ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  · intro ρ hP _
    rcases ρ with _ | ⟨⟨⟨st, b, win, ep, idx, tL, trList, chall, comp, maxAcc, leaks, corrs⟩, pb, nv, rv, chv⟩, _⟩
    have htr := hP.2.1.2.1
    have hchL := hP.2.1.2.2.2
    obtain ⟨_, _, _, _, _, _, htL, _⟩ := hP.2.1.1
    refine ⟨exprFitsW_pSet _ _ _ _ trivial trivial trivial,
      trivial, trivial, trivial,
      exprFitsW_pSet _ _ _ _ trivial trivial trivial,
      trivial,
      ⟨trivial, trivial, lt_of_le_of_lt (Nat.add_le_add_right htr 1) hk1⟩,
      ⟨trivial, ?_⟩,
      ⟨⟨⟨trivial, trivial⟩, exprFitsW_healedByE _ Δ _ _ trivial
          (exprFitsW_pGet_eval _ _ _ trivial trivial) hΔ
          (fun l hl => lt_of_le_of_lt (by have := htL l hl; omega) hEpΔ)⟩, ?_⟩,
      trivial, trivial, trivial⟩
    · cases chv
      · exact trivial
      · exact ⟨trivial, trivial, lt_of_le_of_lt (Nat.add_le_add_right hchL 1) hk1⟩
    · split_ifs
      · exact trivial
      · exact ⟨⟨trivial, trivial, trivial⟩,
          exprFitsW_pSet _ _ _ _ trivial trivial
            ⟨exprFitsW_pGet_eval _ _ _ trivial trivial, trivial,
              ⟨⟨exprFitsW_pGet_eval _ _ _ trivial trivial, trivial⟩, trivial, trivial⟩⟩⟩
  · intro ρ hP _
    rcases ρ with _ | ⟨⟨⟨⟨vA, vB⟩, b, win, ep, idx, tL, trList, chall, comp, maxAcc, leaks, corrs⟩, pb, nv, rv, chv⟩, _⟩
    obtain ⟨⟨hA, hB, hepA, hepB, hidxA, hidxB, htL, _, _, _, hmax, hlkLen, hlkMem, hcrLen, hcrMem⟩,
      htrLen, htrMem, hchLen⟩ := hP.2.1
    have hnv : vpOK nv := hP.2.2.2.1
    have hrv : RecInv qep (k + 1) rawCap mCap ptCap rv := hP.2.2.2.2.1
    have hmem : ∀ x ∈ rv :: trList, RecInv qep (k + 1) rawCap mCap ptCap x := by
      intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · exact hrv
      · exact (htrMem x hx').mono (Nat.le_succ k)
    have hch' : (if chv = true then rv.1 :: chall else chall).length ≤ k + 1 := by
      cases chv
      · exact le_trans hchLen (Nat.le_succ k)
      · exact Nat.add_le_add_right hchLen 1
    have hidxR : rv.1.2.2 ≤ k + 1 := hrv.2.1
    cases pb with
    | false =>
        exact ⟨hnv, hB, hepA, hepB, hidxR, hidxB, htL,
          Nat.add_le_add_right htrLen 1, hmem, hch', hmax, hlkLen, hlkMem, hcrLen, hcrMem⟩
    | true =>
        exact ⟨hA, hnv, hepA, hepB, hidxA, hidxR, htL,
          Nat.add_le_add_right htrLen 1, hmem, hch', hmax, hlkLen, hlkMem, hcrLen, hcrMem⟩

/-- `cDeleteE` (`B = Bs + Bpos`, filters `trList` & `chall`, preserving `length ≤ k` and `RecInv`). -/
theorem cDeleteE_sessOK {vpT : Ty (Fig8CkaSig ℓ Pt)}
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {vpOK : (mapTy (fSortCKA ℓ Pt) vpT).denote → Prop}
    {L qep k rawCap mCap ptCap Bmax : ℕ}
    (hL : Fits w (L + 1))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {s : Expr OO Γ (cGsTy vpT)} {pos : Expr OO Γ posTy} {Bs Bpos : ℕ}
    (hs : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB s)
      (fun _ g => CgsInv vpOK qep k rawCap mCap ptCap Bmax g) Bs)
    (hpos : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB pos) (fun _ _ => True) Bpos) :
    SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB (cDeleteE L s pos))
      (fun _ g' => CgsInv vpOK qep k rawCap mCap ptCap Bmax g') (Bs + Bpos) := by
  have hLF : Fits w L := lt_of_le_of_lt (Nat.le_succ L) hL
  dsimp only [cDeleteE]
  refine cpaE_let_noOp (liftReE_pair hs hpos) rfl ?_ ?_
  · intro ρ _ _
    rcases ρ with _ | ⟨⟨⟨st, b, win, ep, idx, tL, trList, chall, comp, maxAcc, leaks, corrs⟩, posv⟩, _⟩
    dsimp only [compilePureAuxExpr, exprFitsW, cGsMk, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx,
      cGsTL, cGsTrans, cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, cCompDeleteE, cCompSetE]
    have hfitFilter : ∀ {α : Type} (p : α → Bool) (xs : List α) (j : ℕ),
        Fits w ((List.foldr (fun x acc => if p x = true then x :: acc else acc) []
          ((xs.take L).drop (j + 1))).length + 1) := fun p xs j => by
      have h1 := (foldr_filter_len_mem p ((xs.take L).drop (j + 1))).1
      have h2 := List.length_drop (l := xs.take L) (i := j + 1)
      have h3 := List.length_take_le L xs
      exact lt_of_le_of_lt (by omega) hL
    refine ⟨trivial, trivial, trivial, trivial, trivial, trivial,
      ⟨hLF, trivial, trivial, ?_⟩, ⟨hLF, trivial, trivial, ?_⟩,
      ⟨⟨trivial, trivial, trivial⟩,
        exprFitsW_pSet _ _ _ _ trivial trivial
          ⟨exprFitsW_pGet_eval _ _ _ trivial trivial, trivial,
            ⟨⟨exprFitsW_pGet_eval _ _ _ trivial trivial, trivial⟩, trivial, trivial⟩⟩⟩,
      trivial, trivial, trivial⟩
    · intro j _ _; refine ⟨exprFitsW_posEq _ _ _ trivial trivial, ?_⟩
      split_ifs
      · exact ⟨trivial, trivial, hfitFilter (fun (r0 : CRec ℓ Pt) => !((if r0.1.1 = true then posv.1 else !posv.1) &&
          (decide (r0.1.2.1 = posv.2.1) && decide (r0.1.2.2 = posv.2.2)))) trList j⟩
      · exact trivial
    · intro j _ _; refine ⟨exprFitsW_posEq _ _ _ trivial trivial, ?_⟩
      split_ifs
      · exact ⟨trivial, trivial, hfitFilter (fun (x0 : Bool × ℕ × ℕ) => !((if x0.1 = true then posv.1 else !posv.1) &&
          (decide (x0.2.1 = posv.2.1) && decide (x0.2.2 = posv.2.2)))) chall j⟩
      · exact trivial
  · intro ρ hP _
    rcases ρ with _ | ⟨⟨⟨st, b, win, ep, idx, tL, trList, chall, comp, maxAcc, leaks, corrs⟩, posv⟩, _⟩
    obtain ⟨hA, hB, hepA, hepB, hidxA, hidxB, htL, htrLen, htrMem, hchLen, hmax, hlkLen, hlkMem, hcrLen, hcrMem⟩ := hP.2.1
    have htr := foldr_filter_len_mem
      (fun (r0 : CRec ℓ Pt) =>
        !(let cond := if r0.1.1 then posv.1 else !posv.1
          cond && (decide (r0.1.2.1 = posv.2.1) && decide (r0.1.2.2 = posv.2.2))))
      (trList.take L)
    have hch := foldr_filter_len_mem
      (fun (x0 : Bool × ℕ × ℕ) =>
        !(let cond := if x0.1 then posv.1 else !posv.1
          cond && (decide (x0.2.1 = posv.2.1) && decide (x0.2.2 = posv.2.2))))
      (chall.take L)
    refine ⟨hA, hB, hepA, hepB, hidxA, hidxB, htL, ?_, ?_, ?_, hmax, hlkLen, hlkMem, hcrLen, hcrMem⟩
    · exact le_trans htr.1 (le_trans (List.length_take_le' L trList) htrLen)
    · intro r hr; exact htrMem r (List.mem_of_mem_take (htr.2 r hr))
    · exact le_trans hch.1 (le_trans (List.length_take_le' L chall) hchLen)

omit [BitCodec Pt] in
private theorem cpa_pGet_eval {t : Ty (Fig8CkaSig ℓ Pt)} {Γ}
    (m : Expr OO Γ (.prod t t)) (p : Expr OO Γ .bool) (ρ) :
    (compilePureAuxExpr MB (pGet m p)).eval ρ =
      if (compilePureAuxExpr MB p).eval ρ then ((compilePureAuxExpr MB m).eval ρ).2
      else ((compilePureAuxExpr MB m).eval ρ).1 :=
  OuterDFEnginePureSOK.eval_pGet (compilePureAuxExpr MB m) (compilePureAuxExpr MB p) ρ

omit [BitCodec Pt] in
private theorem cpa_pSet_eval {t : Ty (Fig8CkaSig ℓ Pt)} {Γ}
    (m : Expr OO Γ (.prod t t)) (p : Expr OO Γ .bool) (v : Expr OO Γ t) (ρ) :
    (compilePureAuxExpr MB (pSet m p v)).eval ρ =
      if (compilePureAuxExpr MB p).eval ρ then (((compilePureAuxExpr MB m).eval ρ).1, (compilePureAuxExpr MB v).eval ρ)
      else ((compilePureAuxExpr MB v).eval ρ, ((compilePureAuxExpr MB m).eval ρ).2) :=
  OuterDFEnginePureSOK.eval_pSet (compilePureAuxExpr MB m) (compilePureAuxExpr MB p) (compilePureAuxExpr MB v) ρ

omit [BitCodec Pt] in
private theorem cpa_maxN_eval {Γ} (a b : Expr OO Γ .nat) (ρ) :
    (compilePureAuxExpr MB (maxN a b)).eval ρ =
      max ((compilePureAuxExpr MB a).eval ρ) ((compilePureAuxExpr MB b).eval ρ) :=
  OuterDFEnginePureSOK.eval_maxN (compilePureAuxExpr MB a) (compilePureAuxExpr MB b) ρ

omit [BitCodec Pt] in
private theorem cpa_maxOptE_eval {Γ} (tL : Expr OO Γ (.opt .nat)) (t : Expr OO Γ .nat) (ρ) :
    (compilePureAuxExpr MB (maxOptE tL t)).eval ρ =
      match (compilePureAuxExpr MB tL).eval ρ with
      | none => (compilePureAuxExpr MB t).eval ρ
      | some x => max x ((compilePureAuxExpr MB t).eval ρ) := by
  dsimp only [maxOptE, compilePureAuxExpr, Expr.eval, Expr.v0, mapVarAux, Env.get_cons_zero]
  cases (compilePureAuxExpr MB tL).eval ρ with
  | none => rfl
  | some x => exact OuterDFEnginePureSOK.eval_maxN .v0 (.snd .v1) _

omit [BitCodec Pt] in
private theorem cpa_maxAccGet_eval {Γ} (ma : Expr OO Γ (.prod (.tbl .nat) (.tbl .nat)))
    (p : Expr OO Γ .bool) (ep : Expr OO Γ .nat) (ρ) :
    (compilePureAuxExpr MB (maxAccGet ma p ep)).eval ρ =
      (if (compilePureAuxExpr MB p).eval ρ then ((compilePureAuxExpr MB ma).eval ρ).2
       else ((compilePureAuxExpr MB ma).eval ρ).1) ((compilePureAuxExpr MB ep).eval ρ) :=
  OuterDFEnginePureSOK.eval_maxAccGet (compilePureAuxExpr MB ma) (compilePureAuxExpr MB p) (compilePureAuxExpr MB ep) ρ

omit [BitCodec Pt] in
private theorem cpa_maxAccSet_fst {Γ} (ma : Expr OO Γ (.prod (.tbl .nat) (.tbl .nat)))
    (p : Expr OO Γ .bool) (ep val : Expr OO Γ .nat) (ρ) (t : ℕ) :
    ((compilePureAuxExpr MB (maxAccSet ma p ep val)).eval ρ).1 t =
      if !(compilePureAuxExpr MB p).eval ρ ∧ t = (compilePureAuxExpr MB ep).eval ρ
      then (compilePureAuxExpr MB val).eval ρ else ((compilePureAuxExpr MB ma).eval ρ).1 t :=
  OuterDFEnginePureSOK.eval_maxAccSet_fst (compilePureAuxExpr MB ma) (compilePureAuxExpr MB p)
    (compilePureAuxExpr MB ep) (compilePureAuxExpr MB val) ρ t

omit [BitCodec Pt] in
private theorem cpa_maxAccSet_snd {Γ} (ma : Expr OO Γ (.prod (.tbl .nat) (.tbl .nat)))
    (p : Expr OO Γ .bool) (ep val : Expr OO Γ .nat) (ρ) (t : ℕ) :
    ((compilePureAuxExpr MB (maxAccSet ma p ep val)).eval ρ).2 t =
      if (compilePureAuxExpr MB p).eval ρ ∧ t = (compilePureAuxExpr MB ep).eval ρ
      then (compilePureAuxExpr MB val).eval ρ else ((compilePureAuxExpr MB ma).eval ρ).2 t :=
  OuterDFEnginePureSOK.eval_maxAccSet_snd (compilePureAuxExpr MB ma) (compilePureAuxExpr MB p)
    (compilePureAuxExpr MB ep) (compilePureAuxExpr MB val) ρ t

/-- `cAcceptE` (`B = Bs + Bp + Bst + Bpos`, updates `st`, `epoch`, `maxAcc`, deletes `pos`). -/
theorem cAcceptE_sessOK {vpT : Ty (Fig8CkaSig ℓ Pt)}
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {vpOK : (mapTy (fSortCKA ℓ Pt) vpT).denote → Prop}
    {L qep k rawCap mCap ptCap Bmax : ℕ}
    (hL : Fits w (L + 1))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {s : Expr OO Γ (cGsTy vpT)} {p : Expr OO Γ .bool} {st' : Expr OO Γ vpT}
    {pos : Expr OO Γ posTy} {Bs Bp Bst Bpos : ℕ}
    (hs : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB s)
      (fun _ g => CgsInv vpOK qep k rawCap mCap ptCap Bmax g) Bs)
    (hp : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB p) (fun _ _ => True) Bp)
    (hst : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB st') (fun _ v => vpOK v) Bst)
    (hpos : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB pos)
      (fun _ (ps : Bool × ℕ × ℕ) => ps.2.1 ≤ qep + 1 ∧ ps.2.2 ≤ Bmax) Bpos) :
    SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB (cAcceptE L s p st' pos))
      (fun _ g' => CgsInv vpOK qep k rawCap mCap ptCap Bmax g')
      (Bs + Bpos + (Bp + Bst + Bpos)) := by
  have hdel := cDeleteE_sessOK (vpOK := vpOK) (qep := qep) (k := k) (rawCap := rawCap)
    (mCap := mCap) (ptCap := ptCap) (Bmax := Bmax) hL hs
    (hpos.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
  dsimp only [cAcceptE]
  refine (cpaE_let_noOp (liftReE_pair hdel (liftReE_pair hp (liftReE_pair hst hpos))) rfl ?_ ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  · intro ρ _ _
    dsimp only [compilePureAuxExpr, exprFitsW, cGsMk, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx,
      cGsTL, cGsTrans, cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs]
    refine ⟨exprFitsW_pSet _ _ _ _ trivial trivial trivial,
      trivial, trivial,
      exprFitsW_pSet _ _ _ _ trivial trivial
        (exprFitsW_maxN _ _ _ (exprFitsW_pGet_eval _ _ _ trivial trivial) trivial),
      trivial, trivial, trivial, trivial, trivial,
      exprFitsW_maxAccSet _ _ _ _ _ trivial trivial trivial
        (exprFitsW_maxN _ _ _ ⟨exprFitsW_pGet_eval _ _ _ trivial trivial, trivial⟩ trivial),
      trivial, trivial⟩
  · intro ρ hP _
    rcases ρ with _ | ⟨⟨⟨⟨vA, vB⟩, b, win, ⟨epA, epB⟩, idx, tL, trList, chall, comp,
      ⟨maA, maB⟩, leaks, corrs⟩, pb, nv, ps⟩, ρ_rest⟩
    obtain ⟨hA, hB, hepA, hepB, hidxA, hidxB, htL, htrLen, htrMem, hchLen, hmax,
      hlkLen, hlkMem, hcrLen, hcrMem⟩ := hP.2.1
    have hnv : vpOK nv := hP.2.2.2.1
    have hpEp : ps.2.1 ≤ qep + 1 := hP.2.2.2.2.1
    have hpIdx : ps.2.2 ≤ Bmax := hP.2.2.2.2.2
    refine ⟨?_, ?_, ?_, ?_, hidxA, hidxB, htL, htrLen, htrMem, hchLen, ?_,
      hlkLen, hlkMem, hcrLen, hcrMem⟩
    · dsimp only [compilePureAuxExpr, Expr.eval, cGsMk, cGsSt]
      rw [cpa_pSet_eval]
      cases pb <;> simp only [compilePureAuxExpr, Expr.eval, Env.get, mapVarAux, Expr.v0,
        Bool.false_eq_true, ite_true, ite_false] <;> assumption
    · dsimp only [compilePureAuxExpr, Expr.eval, cGsMk, cGsSt]
      rw [cpa_pSet_eval]
      cases pb <;> simp only [compilePureAuxExpr, Expr.eval, Env.get, mapVarAux, Expr.v0,
        Bool.false_eq_true, ite_true, ite_false] <;> assumption
    · dsimp only [compilePureAuxExpr, Expr.eval, cGsMk, cGsEpoch]
      rw [cpa_pSet_eval, cpa_maxN_eval, cpa_pGet_eval]
      cases pb <;> simp only [compilePureAuxExpr, Expr.eval, Env.get, mapVarAux, posEpoch,
        Expr.v0, Bool.false_eq_true, ite_true, ite_false]
      · exact max_le hepA hpEp
      · exact hepA
    · dsimp only [compilePureAuxExpr, Expr.eval, cGsMk, cGsEpoch]
      rw [cpa_pSet_eval, cpa_maxN_eval, cpa_pGet_eval]
      cases pb <;> simp only [compilePureAuxExpr, Expr.eval, Env.get, mapVarAux, posEpoch,
        Expr.v0, Bool.false_eq_true, ite_true, ite_false]
      · exact hepB
      · exact max_le hepB hpEp
    · intro e'
      refine ⟨?_, ?_⟩
      · dsimp only [compilePureAuxExpr, Expr.eval, cGsMk, cGsMaxAcc]
        rw [cpa_maxAccSet_fst, cpa_maxN_eval, cpa_maxAccGet_eval]
        cases pb <;> simp only [compilePureAuxExpr, Expr.eval, Env.get, mapVarAux,
          posEpoch, posIdx, Expr.v0, Bool.not_false, Bool.not_true, Bool.false_eq_true,
          ite_true, ite_false, true_and, false_and]
        · split_ifs
          · exact max_le (hmax ps.2.1).1 hpIdx
          · exact (hmax e').1
        · exact (hmax e').1
      · dsimp only [compilePureAuxExpr, Expr.eval, cGsMk, cGsMaxAcc]
        rw [cpa_maxAccSet_snd, cpa_maxN_eval, cpa_maxAccGet_eval]
        cases pb <;> simp only [compilePureAuxExpr, Expr.eval, Env.get, mapVarAux,
          posEpoch, posIdx, Expr.v0, Bool.false_eq_true,
          ite_true, ite_false, true_and, false_and]
        · exact (hmax e').2
        · split_ifs
          · exact max_le (hmax ps.2.1).2 hpIdx
          · exact (hmax e').2

/-- `cChallContainsE` (`B = Bs + Bpos`). -/
theorem cChallContainsE_sessOK {vpT : Ty (Fig8CkaSig ℓ Pt)}
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))} (L : ℕ) (hL : Fits w L)
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {s : Expr OO Γ (cGsTy vpT)} {pos : Expr OO Γ posTy} {Bs Bpos : ℕ}
    (hs : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB s) (fun _ _ => True) Bs)
    (hpos : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB pos) (fun _ _ => True) Bpos) :
    SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB (cChallContainsE L s pos)) (fun _ _ => True) (Bs + Bpos) := by
  dsimp only [cChallContainsE]
  refine cpaE_let_noOp (liftReE_pair hs hpos) rfl
    (fun _ _ _ => ⟨hL, trivial, fun _ _ => exprFitsW_posEq _ _ _ trivial trivial⟩)
    (fun _ _ _ => trivial)

/-- `cMustBeCorrectE` (`B = Bs + Bp + Br`). -/
theorem cMustBeCorrectE_sessOK {vpT : Ty (Fig8CkaSig ℓ Pt)}
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {vpOK : (mapTy (fSortCKA ℓ Pt) vpT).denote → Prop}
    {L maxSkip qep k rawCap mCap ptCap Bmax : ℕ}
    (hw64 : 64 ≤ w) (hMax : Fits w (Bmax + maxSkip + 1))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {s : Expr OO Γ (cGsTy vpT)} {p : Expr OO Γ .bool} {r : Expr OO Γ cRecTy}
    {Bs Bp Br : ℕ}
    (hs : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB s)
      (fun _ g => CgsInv vpOK qep k rawCap mCap ptCap Bmax g) Bs)
    (hp : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB p) (fun _ _ => True) Bp)
    (hr : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB r) (fun _ _ => True) Br) :
    SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB (cMustBeCorrectE L maxSkip s p r))
      (fun _ _ => True) (Bs + Bp + Br) := by
  have h1 : Fits w 1 := fits_small_of_hw64 hw64 (by norm_num)
  have hms : Fits w maxSkip := lt_of_le_of_lt (by omega) hMax
  dsimp only [cMustBeCorrectE]
  refine (cpaE_let_noOp (Q := fun _ _ => True) (liftReE_pair hs (liftReE_pair hp hr)) rfl
    (fun ρ hP _ => ?_) (fun _ _ _ => trivial)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  rcases ρ with _ | ⟨⟨⟨st, b, win, ep, idx, tL, trList, chall, comp, ⟨maA, maB⟩, leaks, corrs⟩, pb, rv⟩, _⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hmax, _⟩ := hP.2.1
  have hma := hmax rv.1.2.1
  cases pb with
  | false =>
      exact ⟨⟨⟨trivial, trivial⟩, ⟨⟨exprFitsW_pGet_eval _ _ _ trivial trivial, trivial⟩, trivial⟩⟩,
        exprFitsW_leN _ _ _ trivial
          ⟨⟨⟨exprFitsW_pGet_eval _ _ _ trivial trivial, trivial⟩, hms,
            lt_of_le_of_lt (Nat.le_succ_of_le (Nat.add_le_add_right hma.1 maxSkip)) hMax⟩,
            h1, lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hma.1 maxSkip) 1) hMax⟩⟩
  | true =>
      exact ⟨⟨⟨trivial, trivial⟩, ⟨⟨exprFitsW_pGet_eval _ _ _ trivial trivial, trivial⟩, trivial⟩⟩,
        exprFitsW_leN _ _ _ trivial
          ⟨⟨⟨exprFitsW_pGet_eval _ _ _ trivial trivial, trivial⟩, hms,
            lt_of_le_of_lt (Nat.le_succ_of_le (Nat.add_le_add_right hma.2 maxSkip)) hMax⟩,
            h1, lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hma.2 maxSkip) 1) hMax⟩⟩

/-- `cTrivialE` (`B = Bs + Bpos`). -/
theorem cTrivialE_sessOK {vpT : Ty (Fig8CkaSig ℓ Pt)}
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {vpOK : (mapTy (fSortCKA ℓ Pt) vpT).denote → Prop}
    {L Δ qep k rawCap mCap ptCap Bmax : ℕ}
    (hL : Fits w L) (hEpΔ : Fits w (qep + Δ + 2))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {s : Expr OO Γ (cGsTy vpT)} {pos : Expr OO Γ posTy} {Bs Bpos : ℕ}
    (hs : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB s)
      (fun _ g => CgsInv vpOK qep k rawCap mCap ptCap Bmax g) Bs)
    (hpos : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB pos) (fun _ _ => True) Bpos) :
    SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB (cTrivialE L Δ s pos)) (fun _ _ => True) (Bs + Bpos) := by
  have hΔ : Fits w Δ := lt_of_le_of_lt (by omega) hEpΔ
  dsimp only [cTrivialE]
  refine cpaE_let_noOp (liftReE_pair hs hpos) rfl (fun ρ hP _ => ?_) (fun _ _ _ => trivial)
  rcases ρ with _ | ⟨⟨⟨st, b, win, ep, idx, tL, trList, chall, comp, maxAcc, leaks, corrs⟩, posv⟩, _⟩
  obtain ⟨_, _, _, _, _, _, htL, _⟩ := hP.2.1
  refine ⟨⟨⟨trivial, trivial⟩, ⟨⟨exprFitsW_pGet_eval _ _ _ trivial trivial, trivial⟩, trivial⟩⟩, ?_⟩
  split_ifs
  · exact trivial
  · exact ⟨⟨hL, trivial, fun _ _ => exprFitsW_posEq _ _ _ trivial trivial⟩,
      exprFitsW_healedByE _ Δ _ _ trivial trivial hΔ
        (fun l hl => lt_of_le_of_lt (by have := htL l hl; omega) hEpΔ)⟩

/-- `cCorrAllowedE` (`B = Bs + Bp`). -/
theorem cCorrAllowedE_sessOK {vpT : Ty (Fig8CkaSig ℓ Pt)}
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))} (L : ℕ) (hL : Fits w L)
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {s : Expr OO Γ (cGsTy vpT)} {p : Expr OO Γ .bool} {Bs Bp : ℕ}
    (hs : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB s) (fun _ _ => True) Bs)
    (hp : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB p) (fun _ _ => True) Bp) :
    SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB (cCorrAllowedE L s p)) (fun _ _ => True) (Bs + Bp) := by
  dsimp only [cCorrAllowedE]
  refine cpaE_let_noOp (liftReE_pair hs hp) rfl
    (fun _ _ _ =>
      ⟨⟨hL, trivial, fun _ _ => exprFitsW_boolEq _ _ _ trivial trivial⟩,
       ⟨hL, trivial, fun _ _ =>
         ⟨exprFitsW_boolEq _ _ _ trivial trivial,
          ⟨⟨trivial, trivial⟩, ⟨⟨exprFitsW_pGet_eval _ _ _ trivial trivial, trivial⟩, trivial⟩⟩⟩⟩⟩)
    (fun _ _ _ => trivial)

/-- `cAfterCorrE` (`B = Bs + Bp`, bumps `leaks.length` and `corrs.length` from `≤ k` to `≤ k + 1`). -/
theorem cAfterCorrE_sessOK {vpT : Ty (Fig8CkaSig ℓ Pt)}
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {vpOK : (mapTy (fSortCKA ℓ Pt) vpT).denote → Prop}
    {L qep k rawCap mCap ptCap Bmax : ℕ}
    (hL : Fits w L) (hk1 : Fits w (k + 1))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {s : Expr OO Γ (cGsTy vpT)} {p : Expr OO Γ .bool} {Bs Bp : ℕ}
    (hs : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB s)
      (fun _ g => CgsInv vpOK qep k rawCap mCap ptCap Bmax g) Bs)
    (hp : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB p) (fun _ _ => True) Bp) :
    SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB (cAfterCorrE L s p))
      (fun _ g' => CgsInv vpOK qep (k + 1) rawCap mCap ptCap Bmax g') (Bs + Bp) := by
  dsimp only [cAfterCorrE]
  refine cpaE_let_noOp (liftReE_pair hs hp) rfl ?_ ?_
  · intro ρ hP _
    rcases ρ with _ | ⟨⟨⟨st, b, win, ep, idx, tL, trList, chall, comp, maxAcc, leaks, corrs⟩, pb⟩, ρ_rest⟩
    let ρ' : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (.prod (cGsTy vpT) .bool :: Γ)) :=
      Env.cons ((st, b, win, ep, idx, tL, trList, chall, comp, maxAcc, leaks, corrs), pb) ρ_rest
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hlkLen, _, hcrLen, _⟩ := hP.2.1
    have hcompF : exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr MB (Expr.foldrB (Γ := .prod (cGsTy vpT) .bool :: Γ) L
          (cGsTrans (.fst .v0)) (cGsComp (.fst .v0))
          (.ite (boolEq (posSender (cRecPos .v0)) (otherE (.snd .v2)))
            (cCompInsertE .v1 (cRecPos .v0)) .v1))) ρ' := by
      refine ⟨hL, trivial, trivial, fun _ _ _ => ⟨exprFitsW_boolEq _ _ _ trivial trivial, ?_⟩⟩
      split_ifs
      · exact ⟨⟨trivial, trivial, trivial⟩,
          exprFitsW_pSet _ _ _ _ trivial trivial
            ⟨exprFitsW_pGet_eval _ _ _ trivial trivial, trivial,
              ⟨⟨exprFitsW_pGet_eval _ _ _ trivial trivial, trivial⟩, trivial, trivial⟩⟩⟩
      · exact trivial
    have hs1F : exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr MB (cGsMk (Γ' := .prod (cGsTy vpT) .bool :: Γ)
          (cGsSt (.fst .v0)) (cGsB (.fst .v0)) (cGsWin (.fst .v0))
          (cGsEpoch (.fst .v0)) (cGsIdx (.fst .v0)) (cGsTL (.fst .v0))
          (cGsTrans (.fst .v0)) (cGsChall (.fst .v0))
          (Expr.foldrB L (cGsTrans (.fst .v0)) (cGsComp (.fst .v0))
            (.ite (boolEq (posSender (cRecPos .v0)) (otherE (.snd .v2)))
              (cCompInsertE .v1 (cRecPos .v0)) .v1))
          (cGsMaxAcc (.fst .v0)) (cGsLeaks (.fst .v0)) (cGsCorrs (.fst .v0)))) ρ' :=
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, hcompF,
        trivial, trivial, trivial⟩
    have hs2F : exprFitsW w (aEnc ℓ Pt)
        (compilePureAuxExpr MB (cLeakE
          (cGsMk (Γ' := .prod (cGsTy vpT) .bool :: Γ)
            (cGsSt (.fst .v0)) (cGsB (.fst .v0)) (cGsWin (.fst .v0))
            (cGsEpoch (.fst .v0)) (cGsIdx (.fst .v0)) (cGsTL (.fst .v0))
            (cGsTrans (.fst .v0)) (cGsChall (.fst .v0))
            (Expr.foldrB L (cGsTrans (.fst .v0)) (cGsComp (.fst .v0))
              (.ite (boolEq (posSender (cRecPos .v0)) (otherE (.snd .v2)))
                (cCompInsertE .v1 (cRecPos .v0)) .v1))
            (cGsMaxAcc (.fst .v0)) (cGsLeaks (.fst .v0)) (cGsCorrs (.fst .v0)))
          (maxN (.fst (cGsEpoch (.fst .v0))) (.snd (cGsEpoch (.fst .v0)))))) ρ' :=
      ⟨⟨hs1F, exprFitsW_maxN _ _ _ trivial trivial⟩, trivial, trivial, trivial, trivial, trivial,
        exprFitsW_maxOptE _ _ _ trivial trivial, trivial, trivial, trivial, trivial,
        ⟨exprFitsW_maxOptE _ _ _ trivial trivial, trivial,
          lt_of_le_of_lt (Nat.add_le_add_right hlkLen 1) hk1⟩, trivial⟩
    exact ⟨hs2F, hs2F, hs2F, hs2F, hs2F, hs2F, hs2F, hs2F, hs2F, hs2F, hs2F,
      ⟨⟨trivial, exprFitsW_pGet_eval _ _ _ trivial trivial⟩, hs2F,
        lt_of_le_of_lt (Nat.add_le_add_right hcrLen 1) hk1⟩⟩
  · intro ρ hP _
    rcases ρ with _ | ⟨⟨⟨st, b, win, ⟨epA, epB⟩, idx, tL, trList, chall, comp, maxAcc, leaks, corrs⟩, pb⟩, ρ_rest⟩
    obtain ⟨hA, hB, hepA, hepB, hi1, hi2, htL, htrL, htrM, hchL, hma, hlkL, hlkM, hcrL, hcrM⟩ := hP.2.1
    let ρ1 : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) (.prod (cGsTy vpT) .bool :: Γ)) :=
      Env.cons ((st, b, win, (epA, epB), idx, tL, trList, chall, comp, maxAcc, leaks, corrs), pb) ρ_rest
    have hmx : (compilePureAuxExpr MB (maxN (.fst (cGsEpoch (.fst .v0))) (.snd (cGsEpoch (.fst .v0))))).eval ρ1 ≤ qep + 1 := by
      rw [cpa_maxN_eval]
      exact max_le hepA hepB
    have hmv : ∀ (comp' : (ℕ → ℕ → Bool) × (ℕ → ℕ → Bool)) (m1 : ℕ), m1 ≤ qep + 1 →
        (compilePureAuxExpr MB (maxOptE (Γ := .prod (cGsTy vpT) .nat :: .prod (cGsTy vpT) .bool :: Γ)
          (cGsTL (.fst .v0)) (.snd .v0))).eval
          (Env.cons ((st, b, win, (epA, epB), idx, tL, trList, chall, comp', maxAcc, leaks, corrs), m1) ρ1) ≤ qep + 1 := by
      intro comp' m1 hm1
      rw [cpa_maxOptE_eval]
      simp only [compilePureAuxExpr, Expr.eval, mapVarAux, cGsTL, Expr.v0, Env.get_cons_zero]
      cases tL with
      | none => exact hm1
      | some x => exact max_le (htL x rfl) hm1
    dsimp only [CgsInv, compilePureAuxExpr, Expr.eval, mapVarAux, cGsMk, cGsSt, cGsB, cGsWin,
      cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs,
      cLeakE, Expr.v0, Env.get_cons_zero]
    refine ⟨hA, hB, hepA, hepB, le_trans hi1 (Nat.le_succ k), le_trans hi2 (Nat.le_succ k),
      (fun l hl => by injection hl with hl; subst hl; exact hmv _ _ hmx),
      le_trans htrL (Nat.le_succ k), fun r hr => (htrM r hr).mono (Nat.le_succ k),
      le_trans hchL (Nat.le_succ k), hma, Nat.add_le_add_right hlkL 1,
      (fun l hl => by rcases List.mem_cons.mp hl with rfl | hl'; exact hmv _ _ hmx; exact hlkM l hl'),
      Nat.add_le_add_right hcrL 1,
      fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hc'
        · rw [cpa_pGet_eval]
          cases pb <;> simpa [compilePureAuxExpr, Expr.eval, mapVarAux, cGsEpoch, Expr.v0, Env.get_cons_zero]
            using (by first | exact hepB | exact hepA)
        · exact hcrM c hc'⟩


/-- `cAuthOKE` (`B = BtL + Bt + Bs`). -/
theorem cAuthOKE_sessOK {vpT : Ty (Fig8CkaSig ℓ Pt)}
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))} (L Δ : ℕ) (hw64 : 64 ≤ w)
    (hL : Fits w L) (hΔ : Fits w Δ)
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {tLStar : Expr OO Γ (.opt .nat)} {tStar : Expr OO Γ .nat}
    {s : Expr OO Γ (cGsTy vpT)} {BtL Bt Bs : ℕ}
    (htL : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB tLStar)
      (fun _ o => ∀ l, o = some l → Fits w (l + Δ)) BtL)
    (ht : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB tStar) (fun _ _ => True) Bt)
    (hs : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB s) (fun _ _ => True) Bs) :
    SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB (cAuthOKE L Δ tLStar tStar s))
      (fun _ _ => True) (BtL + Bt + Bs) := by
  dsimp only [cAuthOKE]
  refine (cpaE_let_noOp (Q := fun _ _ => True) (liftReE_pair htL (liftReE_pair ht hs)) rfl
    (fun ρ hP _ => ?_) (fun _ _ _ => trivial)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  rcases ρ with _ | ⟨⟨tLo, tv, sv⟩, _⟩
  exact ⟨⟨⟨exprFitsW_validGuessE Δ _ _ _ trivial trivial hΔ (fun l hl => hP.2.1 l hl),
       exprFitsW_optNatEqE _ _ _
         ⟨⟨trivial, trivial⟩, hL, trivial, trivial, fun _ _ _ => by
           refine ⟨⟨trivial, trivial⟩, ?_⟩
           split_ifs
           · refine ⟨trivial, ?_⟩
             split <;> [exact trivial; exact exprFitsW_maxN _ _ _ trivial trivial]
           · exact trivial⟩ trivial⟩,
      ⟨hL, trivial, fun _ _ => ⟨exprFitsW_ltOptE _ _ _ trivial trivial, ⟨trivial, trivial⟩⟩⟩⟩,
    ⟨hL, trivial, fun _ _ => ⟨exprFitsW_boolEq _ _ _ trivial (exprFitsW_receiverOfE hw64 _ _ trivial),
      exprFitsW_ltOptE _ _ _ trivial trivial⟩⟩⟩

/-- `leakDoomE` (`B = Bg + Bg'`). -/
theorem leakDoomE_sessOK {vpT : Ty (Fig8CkaSig ℓ Pt)}
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))} (L : ℕ) (π : Policy)
    (hL : Fits w L) (htStar : Fits w π.tStar) (htL : ∀ l, π.tL = some l → Fits w l)
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {g g' : Expr OO Γ (cGsTy vpT)} {Bg Bg' : ℕ}
    (hg : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB g) (fun _ _ => True) Bg)
    (hg' : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB g') (fun _ _ => True) Bg') :
    SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB (leakDoomE L π g g'))
      (fun _ _ => True) (Bg + Bg') := by
  dsimp only [leakDoomE]
  refine cpaE_let_noOp (liftReE_pair hg hg')
    (by rcases h : π.tL with _ | l <;> rfl)
    (fun _ _ _ => ?_) (fun _ _ _ => trivial)
  refine ⟨⟨hL, trivial, fun _ _ =>
      ⟨exprFitsW_ltOptE _ _ _ (exprFitsW_optNatLit_cpa π.tL _ htL) trivial, ⟨trivial, htStar⟩⟩⟩, ?_⟩
  split_ifs
  · exact trivial
  · exact ⟨⟨hL, trivial, fun _ _ => exprFitsW_leN _ _ _ htStar trivial⟩,
      ⟨exprFitsW_pGet_eval _ _ _ trivial trivial, htStar⟩⟩

/-- `corrDoomE` (`B = Bg + Bp`). -/
theorem corrDoomE_sessOK {vpT : Ty (Fig8CkaSig ℓ Pt)}
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))} (π : Policy)
    (htStar : Fits w π.tStar) (htL : ∀ l, π.tL = some l → Fits w l)
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {g : Expr OO Γ (cGsTy vpT)} {p : Expr OO Γ .bool} {Bg Bp : ℕ}
    (hg : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB g) (fun _ _ => True) Bg)
    (hp : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB p) (fun _ _ => True) Bp) :
    SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB (corrDoomE π g p)) (fun _ _ => True) (Bg + Bp) := by
  dsimp only [corrDoomE]
  refine cpaE_let_noOp (liftReE_pair hg hp)
    (by cases π.auth <;> rcases π.tL with _ | l <;> rfl)
    (fun _ _ _ => ?_) (fun _ _ _ => trivial)
  cases hauth : π.auth
  · exact ⟨exprFitsW_boolEq _ _ _ trivial trivial,
      ⟨⟨exprFitsW_pGet_eval _ _ _ trivial trivial, htStar⟩,
        exprFitsW_leN _ _ _ htStar (exprFitsW_maxN _ _ _ trivial trivial)⟩⟩
  · exact ⟨exprFitsW_boolEq _ _ _ trivial trivial,
      exprFitsW_ltOptE _ _ _ (exprFitsW_optNatLit_cpa π.tL _ htL)
        (exprFitsW_pGet_eval _ _ _ trivial trivial)⟩

/-- `authOutE` (`B = Bes`). -/
theorem authOutE_sessOK {vpT hsT : Ty (Fig8CkaSig ℓ Pt)}
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))} (L Δ : ℕ) (π : Policy)
    (hw64 : 64 ≤ w) (hL : Fits w L) (hΔ : Fits w Δ)
    (htStar : Fits w π.tStar) (htLΔ : ∀ l, π.tL = some l → Fits w (l + Δ))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {es : Expr OO Γ (esTy vpT hsT)} {Bes : ℕ}
    (hes : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB es) (fun _ _ => True) Bes) :
    SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB (authOutE L Δ π es)) (fun _ _ => True) Bes := by
  have htL : ∀ l, π.tL = some l → Fits w l :=
    fun l hl => lt_of_le_of_lt (Nat.le_add_right l Δ) (htLΔ l hl)
  dsimp only [authOutE]
  refine cpaE_let_noOp hes (by cases π.tL <;> rfl) (fun _ _ _ => ?_) (fun _ _ _ => trivial)
  refine ⟨⟨trivial, trivial⟩, ⟨exprFitsW_optNatLit_cpa π.tL _ htL, htStar, trivial⟩,
    ⟨⟨exprFitsW_validGuessE Δ _ _ _ trivial trivial hΔ (fun l hl => htLΔ l (by
        dsimp only [compilePureAuxExpr, Expr.eval, Env.get, mapVarAux, Expr.v0] at hl
        rwa [optNatLit_compile_eval] at hl)),
      exprFitsW_optNatEqE _ _ _ ⟨⟨trivial, trivial⟩, hL, trivial, trivial, fun _ _ _ => by
        refine ⟨⟨trivial, trivial⟩, ?_⟩
        split_ifs
        · refine ⟨trivial, ?_⟩; split <;> [exact trivial; exact exprFitsW_maxN _ _ _ trivial trivial]
        · exact trivial⟩ trivial⟩,
      ⟨hL, trivial, fun _ _ => ⟨exprFitsW_ltOptE _ _ _ trivial trivial, ⟨trivial, trivial⟩⟩⟩⟩,
    ⟨hL, trivial, fun _ _ => ⟨exprFitsW_boolEq _ _ _ trivial (exprFitsW_receiverOfE hw64 _ _ trivial),
      exprFitsW_ltOptE _ _ _ trivial trivial⟩⟩⟩

/-- `privValidE` (`B = Bes`). -/
theorem privValidE_sessOK {vpT hsT : Ty (Fig8CkaSig ℓ Pt)}
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))} (L Δ : ℕ) (π : Policy)
    (hL : Fits w L) (hΔ : Fits w Δ)
    (htStar : Fits w π.tStar) (htLΔ : ∀ l, π.tL = some l → Fits w (l + Δ))
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {es : Expr OO Γ (esTy vpT hsT)} {Bes : ℕ}
    (hes : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB es) (fun _ _ => True) Bes) :
    SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB (privValidE L Δ π es)) (fun _ _ => True) Bes := by
  have htL : ∀ l, π.tL = some l → Fits w l :=
    fun l hl => lt_of_le_of_lt (Nat.le_add_right l Δ) (htLΔ l hl)
  dsimp only [privValidE]
  refine cpaE_let_noOp hes
    (by rcases π.tL with _ | l <;> rfl)
    (fun _ _ _ => ?_) (fun _ _ _ => trivial)
  refine ⟨⟨trivial,
    exprFitsW_validGuessE Δ _ _ _ (exprFitsW_optNatLit_cpa π.tL _ htL) htStar hΔ
      (fun l hl => htLΔ l (by rwa [optNatLit_compile_eval] at hl))⟩,
    exprFitsW_optNatEqE _ _ _
      ⟨⟨htStar, trivial⟩, hL, trivial, trivial, fun _ _ _ => by
        refine ⟨⟨trivial, trivial⟩, ?_⟩
        split_ifs
        · refine ⟨trivial, ?_⟩
          split <;> [exact trivial; exact exprFitsW_maxN _ _ _ trivial trivial]
        · exact trivial⟩
      (exprFitsW_optNatLit_cpa π.tL _ htL)⟩

/-- `privOutC` (`B = Bes + max (Bb + Bb') Bdraw`). -/
theorem privOutC_sessOK {vpT hsT : Ty (Fig8CkaSig ℓ Pt)}
    (L Δ : ℕ) (π : Policy) (drawBit : ∀ {Γ''}, Comp OO I₁ Γ'' .bool)
    (hL : Fits w L) (hΔ : Fits w Δ)
    (htStar : Fits w π.tStar) (htLΔ : ∀ l, π.tL = some l → Fits w (l + Δ))
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {b b' : Expr OO Γ .bool} {es : Expr OO Γ (esTy vpT hsT)} {Bb Bb' Bes Bdraw : ℕ}
    (hb : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB b) (fun _ _ => True) Bb)
    (hb' : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB b') (fun _ _ => True) Bb')
    (hes : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB es) (fun _ _ => True) Bes)
    (hdraw : SessOK w (aEnc ℓ Pt) A Wd P (cpaC MB (drawBit (Γ'' := Γ))) (fun _ _ => True) Bdraw) :
    SessOK w (aEnc ℓ Pt) A Wd P (cpaC MB (privOutC L Δ π drawBit b b' es))
      (fun _ _ => True) (Bes + max (Bb + Bb') Bdraw) := by
  dsimp only [cpaC, privOutC, compilePureAuxComp]
  refine liftReC_ite (privValidE_sessOK L Δ π hL hΔ htStar htLΔ hes) ?_ ?_
  · exact ((cpaE_boolEq (M := MB) hb hb').conseq (fun _ (h : P _ ∧ True) => h.1)
      (fun _ _ _ _ => trivial) (le_max_left _ _))
  · exact (hdraw.conseq (fun _ (h : P _ ∧ True) => h.1)
      (fun _ _ _ _ => trivial) (le_max_right _ _))

/-! ## §3. Table-Backed `optTEqE`, `hdrCtEqE`, & `cInTransitE` (`n`-independent `min`-length!) -/

/-- `optTEqE` (`B = Ba + Bb + bPtEq`): asymmetric `ptCap₁` (honest) vs `ptCap₂` (query). -/
theorem optTEqE_sessOK {ptCap₁ ptCap₂ bPtEq : ℕ}
    (hPtEq : ∀ p q : Pt, (BitCodec.encode p).length ≤ ptCap₁ → (BitCodec.encode q).length ≤ ptCap₂ →
      Wd.q (grpTag C K Dh encPt encT decT lam I .ptEq) (p, q) ≤ bPtEq)
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {a b : Expr OO Γ (.opt (.base .t))} {Ba Bb : ℕ}
    (ha : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB a) (fun _ x => optPtBitsLe ptCap₁ x) Ba)
    (hb : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB b) (fun _ y => optPtBitsLe ptCap₂ y) Bb) :
    SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB (optTEqE a b))
      (fun _ _ => True) (Ba + Bb + bPtEq) := by
  have heqPt : SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ : Env [.prod PtT PtT, .prod IdKey IdKey] =>
        (BitCodec.encode (envHd ρ).1).length ≤ ptCap₁ ∧
        (BitCodec.encode (envHd ρ).2).length ≤ ptCap₂)
      (liftReE C K Dh encPt encT decT lam I hw0
        (Computational.Proofs.ReductionDsl.Fig8Atomic.eqPtExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True) bPtEq := by
    dsimp only [Computational.Proofs.ReductionDsl.Fig8Atomic.eqPtExpr,
      Computational.Proofs.ReductionDsl.Fig8Atomic.opGrp]
    exact (Fig8CkaLiftE.liftReE_op_grp .ptEq (liftReE_var _ .zero) (Bq := bPtEq)
      (fun ρ x hP hx _ => by
        rcases ρ with _ | ⟨⟨p, q⟩, _⟩; have : x = (p, q) := hx; subst this
        exact hPtEq p q hP.1 hP.2)
      (fun _ _ _ _ _ _ _ => ⟨trivial, trivial⟩)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  dsimp only [cpaE, optTEqE, compilePureAuxExpr]
  refine (liftReE_letE (Qb := fun _ _ => True) (Bb := bPtEq) (liftReE_pair ha hb) ?_).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  refine (liftReE_caseOpt (Bbody := bPtEq) (liftReE_fst (liftReE_var _ .zero))
    (Qa := fun _ x => (BitCodec.encode x).length ≤ ptCap₁)
    (fun ρ x hP hx => by
      rcases ρ with _ | ⟨⟨x0, y0⟩, _⟩
      rcases hx with ⟨y', hy', hfx⟩
      have hx0 : x0 = some x := (congrArg Prod.fst hy').symm.trans hfx.symm
      rw [hx0] at hP; exact hP.2.1)
    ((liftReE_caseOpt (Bbody := 0) (liftReE_snd (liftReE_var _ .zero))
      (Qa := fun _ _ => True)
      (fun _ _ _ _ => trivial)
      ((liftReE_bool _ true).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      ((liftReE_bool _ false).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le _))
    ((liftReE_caseOpt (Bbody := bPtEq) (liftReE_snd (liftReE_var _ (.succ .zero)))
      (Qa := fun _ y => (BitCodec.encode y).length ≤ ptCap₂)
      (fun ρ y hP hy => by
        rcases ρ with _ | ⟨xv, _ | ⟨⟨x0, y0⟩, _⟩⟩
        rcases hy with ⟨x', hx', hsy⟩
        have hy0 : y0 = some y := (congrArg Prod.snd hx').symm.trans hsy.symm
        rw [hy0] at hP; exact hP.1.2.2)
      ((liftReE_bool _ false).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le _))
      ((liftReE_compilePureAuxExpr_op MB
          (Γ := (.base .t) :: (.base .t) :: .prod (.opt (.base .t)) (.opt (.base .t)) :: Γ)
          (OpPre := fun p _ => (BitCodec.encode p.1).length ≤ ptCap₁ ∧
            (BitCodec.encode p.2).length ≤ ptCap₂)
          (OpPost := fun _ _ _ => True)
          .eqT (.pair (.var (.succ .zero)) (.var .zero))
        (liftReE_pair (liftReE_var _ (.succ .zero)) (liftReE_var _ .zero))
        heqPt
        (fun ρ x hP hx => by
          rcases hx with ⟨hx1, hx2⟩
          rcases ρ with _ | ⟨yv, _ | ⟨xv, _⟩⟩
          exact ⟨hx1 ▸ hP.1.2, hx2 ▸ hP.2⟩)
        (fun _ _ _ _ _ _ => trivial)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega))).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

/-- `hdrCtEqE` (`B = Ba + Bb + (bPtEq + bSer + bU64 + bBv)`): asymmetric `(rawCap, wLen)` length
bounds via **`eqEExpr_sessOK_asym`**. `rawCap` is **independent of `n`**! -/
theorem hdrCtEqE_sessOK (hw64 : 64 ≤ w)
    {ptCap₁ ptCap₂ rawCap wLen bPtEq bSer bU64 bBv : ℕ}
    (hs : Fits w (opFitsK * w * (1 + ((rawCap + 31) / 32 + 1) + ((wLen + 31) / 32 + 1) + 2)))
    (hPtEq : ∀ p q : Pt, (BitCodec.encode p).length ≤ ptCap₁ → (BitCodec.encode q).length ≤ ptCap₂ →
      Wd.q (grpTag C K Dh encPt encT decT lam I .ptEq) (p, q) ≤ bPtEq)
    (hSer : ∀ (x y : List (BitVec 8)), x.length ≤ rawCap → y.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ bSer)
    (hU64 : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u64Eq) p ≤ bU64)
    (hBv : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ bBv)
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {c₁ c₂ : Expr OO Γ (CryptoGames.CKA.ckaHdrCtTy _ _ _ _ _ _ _ _ _ _ _ _)} {B₁ B₂ : ℕ}
    (h₁ : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB c₁)
      (fun _ (c : CHdrCt ℓ Pt) => optPtBitsLe ptCap₁ c.1.2 ∧ c.2.2.1.1.length ≤ rawCap) B₁)
    (h₂ : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB c₂)
      (fun _ (c : CHdrCt ℓ Pt) => optPtBitsLe ptCap₂ c.1.2 ∧ c.2.2.1.1.length ≤ wLen) B₂) :
    SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB (hdrCtEqE c₁ c₂))
      (fun _ _ => True) (B₁ + B₂ + (bPtEq + bSer + bU64 + bBv)) := by
  dsimp only [cpaE, hdrCtEqE, compilePureAuxExpr]
  refine (liftReE_letE (Qb := fun _ _ => True) (Bb := bPtEq + bSer + bU64 + bBv)
      (liftReE_pair h₁ h₂) ?_).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  refine (liftReE_and
    (liftReE_and
      (liftReE_eqN (liftReE_fst (liftReE_fst (liftReE_fst (liftReE_var _ .zero))))
        (liftReE_fst (liftReE_fst (liftReE_snd (liftReE_var _ .zero)))))
      (optTEqE_sessOK (ptCap₁ := ptCap₁) (ptCap₂ := ptCap₂) hPtEq
        (Γ := .prod (CryptoGames.CKA.ckaHdrCtTy _ _ _ _ _ _ _ _ _ _ _ _)
          (CryptoGames.CKA.ckaHdrCtTy _ _ _ _ _ _ _ _ _ _ _ _) :: Γ)
        (a := .snd (.fst (.fst (.var .zero))))
        (b := .snd (.fst (.snd (.var .zero))))
        (liftReE_cpa_noOp MB (.snd (.fst (.fst (.var .zero)))) rfl (fun _ _ _ => trivial)
          (fun ρ hP _ => by
            rcases ρ with _ | ⟨⟨a, b⟩, _⟩; exact hP.2.1.1))
        (liftReE_cpa_noOp MB (.snd (.fst (.snd (.var .zero)))) rfl (fun _ _ _ => trivial)
          (fun ρ hP _ => by
            rcases ρ with _ | ⟨⟨a, b⟩, _⟩; exact hP.2.2.1))))
    (liftReE_compilePureAuxExpr_op MB
      (Γ := .prod (CryptoGames.CKA.ckaHdrCtTy _ _ _ _ _ _ _ _ _ _ _ _)
        (CryptoGames.CKA.ckaHdrCtTy _ _ _ _ _ _ _ _ _ _ _ _) :: Γ)
      (OpPre := fun (p : lctT.denote × lctT.denote) _ =>
        p.1.2.1.1.length ≤ rawCap ∧ p.2.2.1.1.length ≤ wLen)
      (OpPost := fun _ _ _ => True)
      .eqE (.pair (.snd (.fst (.var .zero))) (.snd (.snd (.var .zero))))
      (liftReE_cpa_noOp MB (.pair (.snd (.fst (.var .zero))) (.snd (.snd (.var .zero))))
        (Q := fun _ (z : lctT.denote × lctT.denote) =>
          z.1.2.1.1.length ≤ rawCap ∧ z.2.2.1.1.length ≤ wLen)
        rfl (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ hP _ => by
          rcases ρ with _ | ⟨⟨a, b⟩, _⟩
          exact ⟨hP.2.1.2, hP.2.2.2⟩))
      (eqEExpr_sessOK_asym hw64 (sLen₁ := rawCap) (sLen₂ := wLen) hs hSer hU64 hBv)
      (fun _ _ _ h => h)
      (fun _ _ _ _ _ _ => trivial))).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by simp [Nat.add_assoc])

/-- **`cInTransitE`** (`B = Bs + Bq + Bc + k * (bPtEq + bSer + bU64 + bBv)`):
returns `some r1` only for honest records **`r1 ∈ trList`**, preserving **`RecInv qep k rawCap mCap ptCap r1`**!
Total work scales by `min L k ≤ k` (NOT `L`) and uses `eqEExpr_sessOK_asym` (`rawCap`, **independent of `n`!**). -/
theorem cInTransitE_sessOK (hw64 : 64 ≤ w)
    {vpT : Ty (Fig8CkaSig ℓ Pt)}
    {vpOK : (mapTy (fSortCKA ℓ Pt) vpT).denote → Prop}
    {L qep k rawCap mCap ptCap₁ ptCap₂ wLen Bmax bPtEq bSer bU64 bBv : ℕ}
    (hL : Fits w L)
    (hsFit : Fits w (opFitsK * w * (1 + ((rawCap + 31) / 32 + 1) + ((wLen + 31) / 32 + 1) + 2)))
    (hPtEq : ∀ p q : Pt, (BitCodec.encode p).length ≤ ptCap₁ → (BitCodec.encode q).length ≤ ptCap₂ →
      Wd.q (grpTag C K Dh encPt encT decT lam I .ptEq) (p, q) ≤ bPtEq)
    (hSer : ∀ (x y : List (BitVec 8)), x.length ≤ rawCap → y.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ bSer)
    (hU64 : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u64Eq) p ≤ bU64)
    (hBv : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ bBv)
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {s : Expr OO Γ (cGsTy vpT)} {qParty : Expr OO Γ .bool}
    {c : Expr OO Γ (CryptoGames.CKA.ckaHdrCtTy _ _ _ _ _ _ _ _ _ _ _ _)} {Bs Bq Bc : ℕ}
    (hs : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB s)
      (fun _ g => CgsInv vpOK qep k rawCap mCap ptCap₁ Bmax g) Bs)
    (hq : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB qParty) (fun _ _ => True) Bq)
    (hc : SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB c)
      (fun _ (cv : CHdrCt ℓ Pt) => optPtBitsLe ptCap₂ cv.1.2 ∧ cv.2.2.1.1.length ≤ wLen) Bc) :
    SessOK w (aEnc ℓ Pt) A Wd P (cpaE MB (cInTransitE L s qParty c))
      (fun _ (y : Option (CRec ℓ Pt)) => ∀ r1, y = some r1 → RecInv qep k rawCap mCap ptCap₁ r1)
      (Bs + Bq + Bc + k * (bPtEq + bSer + bU64 + bBv)) := by
  dsimp only [cpaE, cInTransitE, compilePureAuxExpr]
  refine (liftReE_letE (Bb := k * (bPtEq + bSer + bU64 + bBv))
      (liftReE_pair hs (liftReE_pair hq hc)) ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  refine (liftReE_findB L k hL (Bl := 0) (Bp := bPtEq + bSer + bU64 + bBv)
    (ElemOK := fun _ (r : CRec ℓ Pt) => RecInv qep k rawCap mCap ptCap₁ r) ?_ ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by simp)
  · refine liftReE_cpa_noOp MB (cGsTrans (Γ' := .prod (cGsTy vpT) (.prod .bool (CryptoGames.CKA.ckaHdrCtTy _ _ _ _ _ _ _ _ _ _ _ _)) :: Γ) (.fst .v0))
      rfl (fun _ _ _ => trivial) ?_
    intro ρ hP _
    rcases ρ with _ | ⟨⟨⟨st, b, win, ep, idx, tL, trList, chall, comp, maxAcc, leaks, corrs⟩, qb, cv⟩, _⟩
    exact ⟨le_trans (List.length_take_le' L trList) hP.2.1.2.2.2.2.2.2.2.1,
      fun r hr => hP.2.1.2.2.2.2.2.2.2.2.1 r (List.mem_of_mem_take hr)⟩
  · refine (liftReE_and
      (cpaE_boolEq (M := MB)
        (liftReE_fst (liftReE_fst (liftReE_var _ .zero)))
        (liftReE_fst (liftReE_snd (liftReE_var _ (.succ .zero)))))
      (hdrCtEqE_sessOK hw64 hsFit hPtEq hSer hU64 hBv
        (c₁ := cRecCt (.var .zero))
        (c₂ := .snd (.snd (.var (.succ .zero))))
        (liftReE_of_hasNoOps _ rfl (fun _ _ _ => by dsimp only [cRecCt, compilePureAuxExpr]; exact trivial)
          (fun ρ hP _ => by
            rcases ρ with _ | ⟨r0, _⟩
            exact (⟨hP.2.2.2.2.2.1, hP.2.2.2.2.2.2⟩ :
              optPtBitsLe ptCap₁ r0.2.2.1.2 ∧ r0.2.2.2.2.1.1.length ≤ rawCap)))
        (liftReE_of_hasNoOps _ rfl (fun _ _ _ => by dsimp only [compilePureAuxExpr]; exact trivial)
          (fun ρ hP _ => by
            rcases ρ with _ | ⟨r0, _ | ⟨⟨_, _, c0⟩, _⟩⟩
            exact (hP.1.2.2.2 : optPtBitsLe ptCap₂ c0.1.2 ∧ c0.2.2.1.1.length ≤ wLen))))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

end OpFreeBookkeeping

end CkaEngine

end Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK
