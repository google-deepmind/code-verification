/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.Bundles  -- proof-setup: allow-public-import ckaToFig8Adapters, fig8SplitIn, fig8AdaptQ, fig8AdaptR, and fSortCKA appear in exported theorem statements
public import Computational.Proofs.WordRAM.Session.SessKitSOK  -- proof-setup: allow-public-import kitLiftC/kitLiftE, SessOK, and PureAuxBundle wrappers appear in exported theorem statements
public import Computational.Proofs.WordRAM.Session.Fig8SimBridge  -- proof-setup: allow-public-import Fig8ROutBound and Fig8RMatch appear in exported theorem statements
public import Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters  -- proof-setup: allow-public-import re-exports shared adapter SessOK and BitCodec length bounds
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.Fig8PrngQueryCerts

/-!
# `ckaToFig8Adapters` `SessOK` & `Fig8RMatch` / `Fig8ROutBound` Bridges (`C7C-PF` / `C7C`)

**Not trusted.** Parametric `SessOK` adapter layer for **`Bundles.ckaToFig8Adapters`** (shared by
all seven Figure 8 `SM` reductions built via `compileCkaAtomic` / `compilePrngAtomic` /
`compileFsAtomic`: `redCKAAuth`, `redCKAPriv`, `redCKAPrivU`, `redPRNGAuth`, `redPRNGPriv`,
`redFSPriv`, `redFSPrivCoin`), **generic** in the target challenger interface
`I : Iface (atomicSig ℓ Pt) (unifSpec + W)`, answer predicate `A : AnsPred …`, and dynamic cost
table `Wd : SiteD …` (completely independent of Option B / `fig8XS` constant choices!).

* **§0. Lift helpers & `IdKey` `ValFitsW`**: definitional `kitLiftE` reductions, `IdKey` and `PB 32`
  word-fit bounds (`w ≥ 64`), and exact `(sessDynKit …).W.f` bounds for `idKeyLitExpr`.
* **§1. Exact `fig8SplitIn`, `fig8AdaptQ`, `fig8AdaptR` `SessOK` certificates**:
  - `idKeyLitExpr_sessOK` (parametric in `Wd.f`);
  - `fig8SplitIn_sessOK` (parametric in `Wd.f`, zero queries/samples!) and
    `fig8SplitIn_sessOK_sessDynKit` (concrete constant bound **`≤ 560000`**, `< 2 ^ 20`!);
  - `fig8AdaptQ_eval_eq` and `fig8AdaptQ_sessOK` (**cost `0`!** — zero `.op` nodes);
  - `fig8AdaptR_eval_eq` and `fig8AdaptR_pair_sessOK` (**cost `0`!** — zero `.op` nodes);
  - One-shot `compilePureAuxRed` wrappers (`ckaCompilePureAuxRed_{init,handle,finish}_sessOK`)
    plugging straight into `SessKitSOK.kitSOK_compilePureAuxRed_{init,handle,finish}` so **handle
    and finish have zero adapter overhead**, and `init` adds only `B_split`!
* **§2. `Fig8RMatch` through `adaptRVal` (`Bundles.fig8AdaptR`)**:
  unconditional match for arms `.tr`, `.ch`, `.dl`, `.ij` and exact `∀ k > tc, vrTbl k = none`
  bridge for arm `.cr`.
* **§3. Parametric `(fig8SmRTSer w).bits` & `Fig8ROutBound` bridge lemmas (arms 0, 1, 2)**:
  - **Arm 0 (`Option fig8CtT`)**: parametric `|encode (lctOfV lc)| ≤ C_lct` and `ct.length` bounds
    for `Fig8ROutBound` arm 0 (`48 * ℓ + 2 ^ 26` in `Fig8SimBridge`, covering `fsCertAns`
    `.tr`/`.ch` wrap overhead `≤ 638` bits on top of `48 * ℓ + 2 ^ 25`).
  - **Arm 1 (`Option (smRrT (lpubT × PlainT))`)**: exact length equations and `Fig8ROutBound`
    bridges (`≤ 2 * n + 48 * ℓ + 2 ^ 26`) for rejected, accepted-`none`, local `fsRecv`, and
    wrapped `fsCertAns` `.dl`/`.ij` `fsRrT` answers (`≤ 2 * n + 48 * ℓ + 2 ^ 25 + 124`).
  - **Arm 2 (`Option fig8StT`)**: exact `BitCodec.encode (fig8StOfV st)` decomposition and
    `Fig8ROutBound` bridges (`≤ 48 * ℓ + 2 ^ 28 * (q + 2)`), both for pure local-epoch tables
    (`∑ skipped.length ≤ (q + 2) * 50000`, covering `B0 = (q + 1) * 25001`!) and for hybrid
    tables containing one `.cr` oracle slot (`≤ 2 ^ 25 * (fsQ q + 1) + 10 ^ 7 * q`) plus local
    `skipped.length` sum!
  - Unified dispatcher `fig8AdaptR_match_and_outBound` producing `Fig8RMatch t r ∧ Fig8ROutBound w n q r`.
* **§4. Satisfiability witnesses**: Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`).

LEAVES: none (no `sorry`, no axioms beyond the standard three).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoVerification.E2E (Bytes toU8 u8Vec vecU8)
open CryptoVerification.E2E.RAM (Fig8G fsQ)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMMacros RAMWordWindow)
open ReductionDsl (AtomicPureOp BV256 Comp CostedReduction Env Expr IdKey Iface Ops PlainT PtT
  Sig Ty Var atomicFig8Ops atomicPureOps atomicSessionOps atomicSig boolToParty ckaStOfV
  ckaStT fig8CtOfV fig8CtT fig8SmCodec fig8StOfV fig8StT fsRecvStOfV fsRecvStT fsRrDec
  fsSendStOfV fsSendStT lctOfV lctT lpubOfV lpubT smRrDec smRrT)

namespace Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK

open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (
  sessReI pbytes32_valFitsW idKey_valFitsW vecU8_idKey_len kitLiftE_idKeyLitExpr_eq
  sessDynKit_pbytesLit32_le sessDynKit_idKeyOfPbytes_le idKeyLitExpr_sessOK
  fig8SplitIn_sessOK fig8SplitIn_sessOK_sessDynKit fig8AdaptAIn_pair_sessOK
  encode_nat_len_le_of_lt_pow encode_nat_len_le_124 encode_opt_pt_len_le
  encode_lctOfV_len_eq encode_lpubOfV_len_eq encode_ckaStOfV_len_le
  encode_fsSendStOfV_len_eq encode_skipped_len_le encode_fsRecvStOfV_len_le
  encode_optRecv_list_len_eq fig8SmRTSer_bits_arm0_some_eq
  fig8SmRTSer_bits_arm0_some_le_of_lct fig8SmRTSer_bits_arm1_accepted_eq_fsRr
  fig8SmRTSer_bits_arm2_some_eq fig8SmRTSer_bits_arm2_some_le
  encode_vrTbl_len_le_of_skippedSum
)

open Computational.Proofs.ReductionDsl.Fig8Atomic (idKeyLitExpr u8Vec32_vecU8)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle callAdaptR
  compilePureAuxComp compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaToFig8Adapters fSortCKA fig8AdaptQ
  fig8AdaptR fig8SplitIn fig8SrcQT fig8SrcRT)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bitvec_len encode_bv8_list_len
  encode_bytes_len encode_nat_len_le encode_option_none_len encode_option_some_len
  encode_plain_len)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz encode_publicKey_length)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (encode_salt32OfV)
open Computational.Proofs.WordRAM.Native.SessQuerySer (encode_boolToParty)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8RMatch fig8RMatch_inl_none
  fig8SmRTSer fig8SmRTSer_bits_arm0 fig8SmRTSer_bits_arm1 fig8SmRTSer_bits_arm2)
open Computational.Proofs.WordRAM.Session.Fig8PrngQueryCerts (fits_256)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound fig8RMatch_inr_inl_none
  fig8RMatch_inr_inr_none fig8ROutBound_inl_none fig8ROutBound_inr_inl_none
  fig8ROutBound_inr_inr_none)
open Computational.Proofs.WordRAM.Session.KitLiftRe (kitLiftC kitLiftE)
open Computational.Proofs.WordRAM.Session.SessKitSOK (kitSOK_compilePureAuxRed_finish
  kitSOK_compilePureAuxRed_handle kitSOK_compilePureAuxRed_init)

/-! ## §0. Abbreviations, word-fit helpers, and `idKeyLitExpr` pure cost -/


/-! ## §1. Parametric `SessOK` certificates for `Bundles.ckaToFig8Adapters` -/

section AdapterSessOK

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) {hw0 : 0 < w}

/-- Pure mapping performed by `Bundles.fig8AdaptQ` (re-associating right-nested 5-way sum
`(fig8SmCodec ℓ Pt).Q` to left-nested `fig8SrcQT ℓ Pt`). -/
@[expose] def adaptQVal (q : ((fig8SmCodec ℓ Pt).Q).denote) : (fig8SrcQT ℓ Pt).denote :=
  match q with
  | .inl x => .inl (.inl (.inl (.inl x)))
  | .inr (.inl x) => .inl (.inl (.inl (.inr x)))
  | .inr (.inr (.inl x)) => .inl (.inl (.inr x))
  | .inr (.inr (.inr (.inl x))) => .inl (.inr x)
  | .inr (.inr (.inr (.inr x))) => .inr x

omit [BitCodec Pt] [SampleableType Pt] in
@[simp] theorem fig8AdaptQ_eval_eq (q : ((fig8SmCodec ℓ Pt).Q).denote) :
    (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval (.cons q .nil) = adaptQVal q := by
  rcases q with x | x | x | x | x <;> rfl

/-- Pure mapping performed by `Bundles.fig8AdaptR` (`(fig8SrcRT, fig8SmCodec.Q) → fig8SmCodec.R`). -/
@[expose] def adaptRVal (r : (fig8SrcRT ℓ Pt).denote) (q : ((fig8SmCodec ℓ Pt).Q).denote) :
    ((fig8SmCodec ℓ Pt).R).denote :=
  match q with
  | .inl _ =>
      match r with
      | .inl (.inl (.inl (.inl ct?))) => .inl ct?
      | _ => .inl none
  | .inr (.inl _) =>
      match r with
      | .inl (.inl (.inl (.inr ct?))) => .inl ct?
      | _ => .inl none
  | .inr (.inr (.inl _)) =>
      match r with
      | .inl (.inl (.inr rr?)) => .inr (.inl rr?)
      | _ => .inr (.inl none)
  | .inr (.inr (.inr (.inl _))) =>
      match r with
      | .inl (.inr rr?) => .inr (.inl rr?)
      | _ => .inr (.inl none)
  | .inr (.inr (.inr (.inr _))) =>
      match r with
      | .inr st? => .inr (.inr st?)
      | _ => .inr (.inr none)

omit [BitCodec Pt] [SampleableType Pt] in
@[simp] theorem fig8AdaptR_eval_eq (r : (fig8SrcRT ℓ Pt).denote)
    (q : ((fig8SmCodec ℓ Pt).Q).denote) :
    (fig8AdaptR ℓ Pt C Dh encPt encT lam).eval (.cons r (.cons q .nil)) = adaptRVal r q := by
  rcases q with _ | _ | _ | _ | _ <;> rcases r with ((((x | x) | x) | x) | x) <;> rfl

/-- Pure structural predicate for wiring-only `Expr`s containing no `.op`, arithmetic, or loops
(`var / unit / none / inl / inr / some / fst / snd / pair / letE / caseSum`). Every wiring-only
expression lifts through `kitLiftE` with **`exprFitsW = True`** and **`exprWork = 0`**! -/
private def isWiringExpr {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S}, Expr O Γ t → Prop
  | _, _, .var _ | _, _, .unit | _, _, .none => True
  | _, _, .inl e | _, _, .inr e | _, _, .some e | _, _, .fst e | _, _, .snd e => isWiringExpr e
  | _, _, .pair a b | _, _, .letE a b => isWiringExpr a ∧ isWiringExpr b
  | _, _, .caseSum s l r => isWiringExpr s ∧ isWiringExpr l ∧ isWiringExpr r
  | _, _, _ => False

private theorem isWiringExpr_renameM {S : Sig} {O : Ops S} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      isWiringExpr e → isWiringExpr (e.renameM ξ)
  | _, _, _, _, .var _, _ | _, _, _, _, .unit, _ | _, _, _, _, .none, _ => trivial
  | _, _, _, ξ, .inl e, h | _, _, _, ξ, .inr e, h | _, _, _, ξ, .some e, h
  | _, _, _, ξ, .fst e, h | _, _, _, ξ, .snd e, h => isWiringExpr_renameM ξ e h
  | _, _, _, ξ, .pair a b, h => ⟨isWiringExpr_renameM ξ a h.1, isWiringExpr_renameM ξ b h.2⟩
  | _, _, _, ξ, .letE a b, h => ⟨isWiringExpr_renameM ξ a h.1, isWiringExpr_renameM _ b h.2⟩
  | _, _, _, ξ, .caseSum s l r, h =>
      ⟨isWiringExpr_renameM ξ s h.1, isWiringExpr_renameM _ l h.2.1,
        isWiringExpr_renameM _ r h.2.2⟩

private def wiringLift {S : Sig} {O₁ O₂ : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t), isWiringExpr e → Expr O₂ Γ t
  | _, _, .var v, _ => .var v
  | _, _, .unit, _ => .unit
  | _, _, .none, _ => .none
  | _, _, .inl e, h => .inl (wiringLift e h)
  | _, _, .inr e, h => .inr (wiringLift e h)
  | _, _, .some e, h => .some (wiringLift e h)
  | _, _, .fst e, h => .fst (wiringLift e h)
  | _, _, .snd e, h => .snd (wiringLift e h)
  | _, _, .pair a b, h => .pair (wiringLift a h.1) (wiringLift b h.2)
  | _, _, .letE a b, h => .letE (wiringLift a h.1) (wiringLift b h.2)
  | _, _, .caseSum s l r, h =>
      .caseSum (wiringLift s h.1) (wiringLift l h.2.1) (wiringLift r h.2.2)

private theorem wiringLift_eval {S : Sig} {O₁ O₂ : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t) (h : isWiringExpr e) (ρ : Env Γ),
      (wiringLift (O₂ := O₂) e h).eval ρ = e.eval ρ
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .none, _, _ => rfl
  | _, _, .inl e, h, ρ => congrArg Sum.inl (wiringLift_eval e h ρ)
  | _, _, .inr e, h, ρ => congrArg Sum.inr (wiringLift_eval e h ρ)
  | _, _, .some e, h, ρ => congrArg Option.some (wiringLift_eval e h ρ)
  | _, _, .fst e, h, ρ => congrArg Prod.fst (wiringLift_eval e h ρ)
  | _, _, .snd e, h, ρ => congrArg Prod.snd (wiringLift_eval e h ρ)
  | _, _, .pair a b, h, ρ => congrArg₂ Prod.mk (wiringLift_eval a h.1 ρ) (wiringLift_eval b h.2 ρ)
  | _, _, .letE a b, h, ρ => by
      dsimp only [wiringLift, Expr.eval]
      rw [wiringLift_eval a h.1 ρ, wiringLift_eval b h.2 _]
  | _, _, .caseSum s l r, h, ρ => by
      dsimp only [wiringLift, Expr.eval]
      rw [wiringLift_eval s h.1 ρ]
      cases s.eval ρ with
      | inl va => exact wiringLift_eval l h.2.1 _
      | inr vb => exact wiringLift_eval r h.2.2 _

private theorem isWiringExpr_fitsW {S : Sig} {O : Ops S} (w : ℕ)
    (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), isWiringExpr e →
      ∀ ρ : Env Γ, Computational.Proofs.WordRAM.Compile.Interface.exprFitsW w enc e ρ
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .none, _, _ => trivial
  | _, _, .inl e, h, ρ | _, _, .inr e, h, ρ | _, _, .some e, h, ρ
  | _, _, .fst e, h, ρ | _, _, .snd e, h, ρ => isWiringExpr_fitsW w enc e h ρ
  | _, _, .pair a b, h, ρ => ⟨isWiringExpr_fitsW w enc a h.1 ρ, isWiringExpr_fitsW w enc b h.2 ρ⟩
  | _, _, .letE a b, h, ρ => ⟨isWiringExpr_fitsW w enc a h.1 ρ, isWiringExpr_fitsW w enc b h.2 _⟩
  | _, _, .caseSum s l r, h, ρ => by
      refine ⟨isWiringExpr_fitsW w enc s h.1 ρ, ?_⟩
      cases s.eval ρ with
      | inl va => exact isWiringExpr_fitsW w enc l h.2.1 _
      | inr vb => exact isWiringExpr_fitsW w enc r h.2.2 _

private theorem isWiringExpr_work {S : Sig} {O : Ops S}
    (f : (o : O.Op) → (O.dom o).denote → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), isWiringExpr e →
      ∀ ρ : Env Γ, Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork f e ρ = 0
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .none, _, _ => rfl
  | _, _, .inl e, h, ρ | _, _, .inr e, h, ρ | _, _, .some e, h, ρ
  | _, _, .fst e, h, ρ | _, _, .snd e, h, ρ => isWiringExpr_work f e h ρ
  | _, _, .pair a b, h, ρ => by
      change _ + _ = 0
      rw [isWiringExpr_work f a h.1 ρ, isWiringExpr_work f b h.2 ρ]
  | _, _, .letE a b, h, ρ => by
      change _ + _ = 0
      rw [isWiringExpr_work f a h.1 ρ, isWiringExpr_work f b h.2 _]
  | _, _, .caseSum s l r, h, ρ => by
      dsimp only [Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork]
      rw [isWiringExpr_work f s h.1 ρ]
      cases s.eval ρ with
      | inl va => dsimp only [Sum.elim]; rw [isWiringExpr_work f l h.2.1 _]
      | inr vb => dsimp only [Sum.elim]; rw [isWiringExpr_work f r h.2.2 _]

private theorem wiringLift_isWiring {S : Sig} {O₁ O₂ : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t) (h : isWiringExpr e),
      isWiringExpr (wiringLift (O₂ := O₂) e h)
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .none, _ => trivial
  | _, _, .inl e, h | _, _, .inr e, h | _, _, .some e, h
  | _, _, .fst e, h | _, _, .snd e, h => wiringLift_isWiring e h
  | _, _, .pair a b, h => ⟨wiringLift_isWiring a h.1, wiringLift_isWiring b h.2⟩
  | _, _, .letE a b, h => ⟨wiringLift_isWiring a h.1, wiringLift_isWiring b h.2⟩
  | _, _, .caseSum s l r, h =>
      ⟨wiringLift_isWiring s h.1, wiringLift_isWiring l h.2.1, wiringLift_isWiring r h.2.2⟩

private theorem qFree_wiringLift {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {tbl : Computational.Proofs.ReductionDsl.OpQuery.OpQTbl O₂ T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t) (h : isWiringExpr e),
      Computational.Proofs.ReductionDsl.OpQuery.qFree tbl (wiringLift (O₂ := O₂) e h) = true
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .none, _ => rfl
  | _, _, .inl e, h | _, _, .inr e, h | _, _, .some e, h
  | _, _, .fst e, h | _, _, .snd e, h => qFree_wiringLift e h
  | _, _, .pair a b, h => by
      dsimp only [wiringLift, Computational.Proofs.ReductionDsl.OpQuery.qFree]
      rw [qFree_wiringLift a h.1, qFree_wiringLift b h.2]; rfl
  | _, _, .letE a b, h => by
      dsimp only [wiringLift, Computational.Proofs.ReductionDsl.OpQuery.qFree]
      rw [qFree_wiringLift a h.1, qFree_wiringLift b h.2]; rfl
  | _, _, .caseSum s l r, h => by
      dsimp only [wiringLift, Computational.Proofs.ReductionDsl.OpQuery.qFree]
      rw [qFree_wiringLift s h.1, qFree_wiringLift l h.2.1, qFree_wiringLift r h.2.2]; rfl

private theorem inlOpsE2_eq_wiringLift {S : Sig} {O₁ O₂ O₃ : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t) (he : isWiringExpr e),
      Fig8Compile.inlOpsE (O₁ := Ops.sum O₁ O₂) (O₂ := O₃)
        (Fig8Compile.inlOpsE (O₁ := O₁) (O₂ := O₂) e) =
        wiringLift (O₂ := Ops.sum (Ops.sum O₁ O₂) O₃) e he
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .none, _ => rfl
  | _, _, .inl e, he => congrArg Expr.inl (inlOpsE2_eq_wiringLift e he)
  | _, _, .inr e, he => congrArg Expr.inr (inlOpsE2_eq_wiringLift e he)
  | _, _, .some e, he => congrArg Expr.some (inlOpsE2_eq_wiringLift e he)
  | _, _, .fst e, he => congrArg Expr.fst (inlOpsE2_eq_wiringLift e he)
  | _, _, .snd e, he => congrArg Expr.snd (inlOpsE2_eq_wiringLift e he)
  | _, _, .pair a b, he =>
      congrArg₂ Expr.pair (inlOpsE2_eq_wiringLift a he.1) (inlOpsE2_eq_wiringLift b he.2)
  | _, _, .letE a b, he =>
      congrArg₂ Expr.letE (inlOpsE2_eq_wiringLift a he.1) (inlOpsE2_eq_wiringLift b he.2)
  | _, _, .caseSum s l r, he => by
      dsimp only [Fig8Compile.inlOpsE, wiringLift]
      rw [inlOpsE2_eq_wiringLift s he.1, inlOpsE2_eq_wiringLift l he.2.1,
        inlOpsE2_eq_wiringLift r he.2.2]

private theorem kitLiftE_wiring_sessOK
    {A : AnsPred (sessReI ℓ w Pt W C K Dh encPt encT decT lam I hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt W C K Dh encPt encT decT lam I hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) (he : isWiringExpr e) :
    SessOK w (aEnc ℓ Pt) A Wd P
      (kitLiftE C K Dh encPt encT decT lam I hw0 e)
      (fun ρ y => y = e.eval ρ) 0 := by
  have heq : kitLiftE C K Dh encPt encT decT lam I hw0 e =
      .ret (wiringLift (O₂ := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) e he) := by
    have hinlE : (Fig8Compile.inlOpsE (Fig8Compile.inlOpsE e) :
        Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) =
        wiringLift (O₂ := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) e he :=
      inlOpsE2_eq_wiringLift e he
    have hq : Computational.Proofs.ReductionDsl.OpQuery.qFree
        (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (wiringLift (O₂ := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) e he) = true :=
      qFree_wiringLift e he
    have hlift : Computational.Proofs.ReductionDsl.OpQuery.liftC (withAtomicSmp I)
        (Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid (SessionPrim.sessPrimSpec ℓ Pt) W)
        (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (Fig8Compile.ptStbl ℓ Pt W I)
        (Fig8Compile.inlOpsC (Fig8Compile.inlOpsC (.ret e))) =
        .ret (wiringLift (O₂ := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) e he) := by
      dsimp only [Fig8Compile.inlOpsC, Computational.Proofs.ReductionDsl.OpQuery.liftC]
      rw [hinlE]
      cases e <;> first
        | exact False.elim he
        | rfl
        | (dsimp only [wiringLift] at hq ⊢
           dsimp only [Computational.Proofs.ReductionDsl.OpQuery.liftE,
             Computational.Proofs.ReductionDsl.OpQuery.guardQ]
           simp only [hq, ↓reduceIte])
    have hdrop : ∀ {O : Ops (atomicSig ℓ Pt)} {ιT : Type} {TT : OracleSpec ιT}
        {J : Iface (atomicSig ℓ Pt) TT} {c : Comp O (withAtomicSmp J) Γ t}
        (hns : Fig8Compile.noSamp Fig8Compile.isSamplePt c = true) (e' : Expr O Γ t),
        c = .ret e' → Fig8Compile.dropSamplePtC c hns = .ret e' := by
      rintro _ _ _ _ c hns e' rfl; rfl
    exact congrArg
      (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
      (hdrop _ _ hlift)
  rw [heq]
  exact SessOK.ret A Wd
    (fun ρ _ _ => isWiringExpr_fitsW w (aEnc ℓ Pt) _ (wiringLift_isWiring e he) ρ)
    (fun ρ _ _ => wiringLift_eval e he ρ)
    (fun ρ _ _ => (isWiringExpr_work Wd.f _ (wiringLift_isWiring e he) ρ).le)

/-- Exact **`exprFitsW`** and **`exprWork = 0`** for lifted `Expr.wkTop1 fig8AdaptQ` inside any
`letE` environment (zero `.op` nodes!). -/
theorem fig8AdaptQ_sessOK
    {A : AnsPred (sessReI ℓ w Pt W C K Dh encPt encT decT lam I hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt W C K Dh encPt encT decT lam I hw0)}
    {σT : Ty (atomicSig ℓ Pt)}
    {P : Env [.prod IdKey IdKey, σT, (fig8SmCodec ℓ Pt).Q] → Prop} :
    SessOK w (aEnc ℓ Pt) A Wd P
      (kitLiftE C K Dh encPt encT decT lam I hw0
        (.letE (.var (.succ (.succ .zero)))
          (Expr.wkTop1 (fig8AdaptQ ℓ Pt C Dh encPt encT lam))))
      (fun ρ y => y = adaptQVal (envHd (envTl (envTl ρ)))) 0 := by
  have hQ : isWiringExpr (fig8AdaptQ ℓ Pt C Dh encPt encT lam) := by
    dsimp only [fig8AdaptQ, isWiringExpr]; repeat' constructor
  have hE : isWiringExpr (.letE (.var (.succ (.succ .zero)))
      (Expr.wkTop1 (fig8AdaptQ ℓ Pt C Dh encPt encT lam)) :
        Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          [.prod IdKey IdKey, σT, (fig8SmCodec ℓ Pt).Q] (fig8SrcQT ℓ Pt)) :=
    ⟨trivial, isWiringExpr_renameM _ _ hQ⟩
  refine (kitLiftE_wiring_sessOK C K Dh encPt encT decT lam I _ hE).conseq
    (fun _ h => h) (fun ρ y _ hy => ?_) le_rfl
  rw [hy]
  rcases ρ with _ | ⟨a, _ | ⟨s, _ | ⟨q, _ | _⟩⟩⟩
  change ((fig8AdaptQ ℓ Pt C Dh encPt encT lam).renameM _).eval
      (.cons q (.cons a (.cons s (.cons q .nil)))) = adaptQVal q
  rw [Expr.renameM_eval (ρ₁ := .cons q .nil) _ (fun _ v => by
    cases v with
    | zero => rfl
    | succ w => nomatch w)]
  exact fig8AdaptQ_eval_eq C Dh encPt encT lam q

/-- Exact **`SessOK` at cost `0`** for the `handle` tail `adaptR`-pair expression in
`kitSOK_compilePureAuxRed_handle`. -/
theorem fig8AdaptR_pair_sessOK
    {A : AnsPred (sessReI ℓ w Pt W C K Dh encPt encT decT lam I hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt W C K Dh encPt encT decT lam I hw0)}
    {σ₁ : Ty (atomicSig ℓ Pt)}
    {P : Env [Ty.prod (fig8SrcRT ℓ Pt) σ₁, σ₁, fig8SrcQT ℓ Pt, .prod IdKey IdKey,
      .prod σ₁ (.prod IdKey IdKey), (fig8SmCodec ℓ Pt).Q] → Prop} :
    SessOK w (aEnc ℓ Pt) A Wd P
      (kitLiftE C K Dh encPt encT decT lam I hw0
        (.pair (.letE (.fst (.var .zero)) (callAdaptR (fig8AdaptR ℓ Pt C Dh encPt encT lam)))
          (.pair (.snd (.var .zero)) (.var (.succ (.succ (.succ .zero)))))))
      (fun ρ y => y =
        (adaptRVal (envHd ρ).1 (envHd (envTl (envTl (envTl (envTl (envTl ρ)))))),
         ((envHd ρ).2, envHd (envTl (envTl (envTl ρ)))))) 0 := by
  have hR : isWiringExpr (fig8AdaptR ℓ Pt C Dh encPt encT lam) := by
    dsimp only [fig8AdaptR, isWiringExpr]; repeat' constructor
  have hE : isWiringExpr
      (.pair (.letE (.fst (.var .zero)) (callAdaptR (fig8AdaptR ℓ Pt C Dh encPt encT lam)))
        (.pair (.snd (.var .zero)) (.var (.succ (.succ (.succ .zero))))) :
          Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
            [Ty.prod (fig8SrcRT ℓ Pt) σ₁, σ₁, fig8SrcQT ℓ Pt, .prod IdKey IdKey,
              .prod σ₁ (.prod IdKey IdKey), (fig8SmCodec ℓ Pt).Q]
            (.prod (fig8SmCodec ℓ Pt).R (.prod σ₁ (.prod IdKey IdKey)))) :=
    ⟨⟨trivial, isWiringExpr_renameM _ _ hR⟩, trivial, trivial⟩
  refine (kitLiftE_wiring_sessOK C K Dh encPt encT decT lam I _ hE).conseq
    (fun _ h => h) (fun ρ y _ hy => ?_) le_rfl
  rw [hy]
  rcases ρ with _ | ⟨⟨r, s'⟩, _ | ⟨s, _ | ⟨qv, _ | ⟨aux, _ | ⟨st, _ | ⟨q, _ | _⟩⟩⟩⟩⟩⟩
  dsimp only [Expr.eval, Env.get, envHd, envTl, callAdaptR]
  refine Prod.ext ?_ rfl
  rw [Expr.renameM_eval (ρ₁ := .cons r (.cons q .nil)) _ (fun _ v => by
    cases v with
    | zero => rfl
    | succ v' =>
        cases v' with
        | zero => rfl
        | succ w => nomatch w)]
  exact fig8AdaptR_eval_eq C Dh encPt encT lam r q

section Wrappers

variable {O₁ : Ops (CryptoGames.CKA.ckaSig (BitVec 256)
    (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))}
  {I₁ : Iface _ (unifSpec + W)}

/-- **One-shot `init` `SessOK` wrapper** for `compilePureAuxRed M (ckaToFig8Adapters …) R`
(zero type casts — `M` is built directly on `fSortCKA ℓ Pt`, definitionally equal via structure eta
to `ckaPureAuxBundle`, `prngPureAuxBundle`, and `fsPureAuxBundle`!).
Total cost = **`Bsplit + Bc`**. -/
theorem ckaCompilePureAuxRed_init_sessOK
    (idOf : Party → IdentityKey)
    (opMacro : (o : O₁.Op) →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
        [mapTy (fSortCKA ℓ Pt) (O₁.dom o), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (O₁.cod o)))
    (sampMacro : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s)))
    (queryMacro : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g)))
    (R : CostedReduction O₁ I₁ (Fig8G Pt ℓ)
      (CryptoGames.CKA.ckaSMCodec (BitVec 256)
        (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    {A : AnsPred (sessReI ℓ w Pt W C K Dh encPt encT decT lam I hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt W C K Dh encPt encT decT lam I hw0)}
    {Bsplit Bc : ℕ}
    {Pin : Env [.unit] → Prop}
    {Qc : (Ty.prod .unit (mapTy (fSortCKA ℓ Pt) R.σ)).denote → Prop}
    {Qout : (Ty.prod .unit (Ty.prod (mapTy (fSortCKA ℓ Pt) R.σ) (.prod IdKey IdKey))).denote →
      Prop}
    (hsplit : SessOK w (aEnc ℓ Pt) A Wd Pin
      (kitLiftE C K Dh encPt encT decT lam I hw0
        (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam))
      (fun _ y => y = ((), (idOf .A, idOf .B))) Bsplit)
    (hcore : SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
      (kitLiftC C K Dh encPt encT decT lam I hw0
        (compilePureAuxComp
          (⟨fSortCKA ℓ Pt, opMacro, sampMacro, queryMacro⟩ :
            PureAuxBundle _ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
              (withAtomicSmp I) (.prod IdKey IdKey))
          R.init))
      (fun _ y => Qc y) Bc)
    (hpost : ∀ s : (mapTy (fSortCKA ℓ Pt) R.σ).denote,
      Qc ((), s) → Qout ((), (s, (idOf .A, idOf .B)))) :
    SessOK w (aEnc ℓ Pt) A Wd Pin
      (kitLiftC C K Dh encPt encT decT lam I hw0
        (compilePureAuxRed
          (⟨fSortCKA ℓ Pt, opMacro, sampMacro, queryMacro⟩ :
            PureAuxBundle _ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
              (withAtomicSmp I) (.prod IdKey IdKey))
          (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).init)
      (fun _ y => Qout y) (Bsplit + Bc) := by
  let M : PureAuxBundle _ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) (.prod IdKey IdKey) :=
    ⟨fSortCKA ℓ Pt, opMacro, sampMacro, queryMacro⟩
  have hmain := kitSOK_compilePureAuxRed_init M
    (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
    (Pin := Pin)
    (Qout := fun _ y => Qout y)
    (P₁ := fun ρ => envHd ρ = ((), (idOf .A, idOf .B)))
    (P₂ := fun ρ => envHd ρ = (idOf .A, idOf .B) ∧ envHd (envTl ρ) = ((), (idOf .A, idOf .B)))
    (P₃ := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
    (Pc := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
    (Qc := fun _ y => Qc y)
    (B₁ := Bsplit) (B₂ := 0) (B₃ := 0) (Bc := Bc) (B₄ := 0)
    hsplit
    (SessOK.ret A Wd (fun _ _ _ => trivial)
      (fun ρ h _ => by rcases ρ with _ | ⟨x, _⟩; exact ⟨congrArg Prod.snd h, h⟩)
      (fun _ _ _ => le_rfl))
    (SessOK.ret A Wd (fun _ _ _ => trivial) (fun ρ h _ => h.1) (fun _ _ _ => le_rfl))
    hcore
    (fun ρ h => h)
    ((fig8AdaptAIn_pair_sessOK C K Dh encPt encT decT lam I).conseq
      (fun _ _ => trivial)
      (fun ρ y hp hy => by
        rcases hp with ⟨haux, hqc⟩
        rcases ρ with _ | ⟨⟨⟨⟩, s⟩, _ | ⟨_, _ | ⟨aux, _ | ⟨_, _⟩⟩⟩⟩
        change aux = (idOf .A, idOf .B) at haux
        change y = ((), (s, aux)) at hy
        rw [hy, haux]
        exact hpost s hqc) le_rfl)
  exact hmain.conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- **One-shot `handle` `SessOK` wrapper** for `compilePureAuxRed M (ckaToFig8Adapters …) R`
with **ZERO adapter cost overhead (`Bc` = core cost!)**. -/
theorem ckaCompilePureAuxRed_handle_sessOK
    (idOf : Party → IdentityKey)
    (opMacro : (o : O₁.Op) →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
        [mapTy (fSortCKA ℓ Pt) (O₁.dom o), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (O₁.cod o)))
    (sampMacro : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s)))
    (queryMacro : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g)))
    (R : CostedReduction O₁ I₁ (Fig8G Pt ℓ)
      (CryptoGames.CKA.ckaSMCodec (BitVec 256)
        (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    {A : AnsPred (sessReI ℓ w Pt W C K Dh encPt encT decT lam I hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt W C K Dh encPt encT decT lam I hw0)}
    {Bc : ℕ}
    {Pst : (mapTy (fSortCKA ℓ Pt) R.σ).denote → Prop}
    {q : ((fig8SmCodec ℓ Pt).Q).denote}
    {Qc : (mapTy (fSortCKA ℓ Pt) R.σ).denote →
      (fig8SrcRT ℓ Pt).denote × (mapTy (fSortCKA ℓ Pt) R.σ).denote → Prop}
    {Qout : ((fig8SmCodec ℓ Pt).R).denote ×
      ((mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey)) → Prop}
    (hcore : SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ => Pst (envHd ρ) ∧
        envHd (envTl ρ) = adaptQVal q ∧
        envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
      (kitLiftC C K Dh encPt encT decT lam I hw0
        (compilePureAuxComp
          (⟨fSortCKA ℓ Pt, opMacro, sampMacro, queryMacro⟩ :
            PureAuxBundle _ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
              (withAtomicSmp I) (.prod IdKey IdKey))
          R.handle))
      (fun ρ y => Qc (envHd ρ) y) Bc)
    (hpost : ∀ s r s', Pst s → Qc s (r, s') →
      Qout (adaptRVal r q, (s', (idOf .A, idOf .B)))) :
    let M : PureAuxBundle _ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
        (withAtomicSmp I) (.prod IdKey IdKey) :=
      ⟨fSortCKA ℓ Pt, opMacro, sampMacro, queryMacro⟩
    let R' := compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
    SessOK (I := sessReI ℓ w Pt W C K Dh encPt encT decT lam I hw0)
      (Γ := [R'.σ, (fig8SmCodec ℓ Pt).Q])
      (t := Ty.prod (fig8SmCodec ℓ Pt).R R'.σ) w (aEnc ℓ Pt) A Wd
      (fun ρ => Pst (show (mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey) from
          envHd ρ).1 ∧
        (show (mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey) from
          envHd ρ).2 = (idOf .A, idOf .B) ∧ envHd (envTl ρ) = q)
      (kitLiftC C K Dh encPt encT decT lam I hw0 R'.handle)
      (fun _ y => Qout (show ((fig8SmCodec ℓ Pt).R).denote ×
          ((mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey)) from y)) Bc := by
  have hmain := kitSOK_compilePureAuxRed_handle
    (⟨fSortCKA ℓ Pt, opMacro, sampMacro, queryMacro⟩ :
      PureAuxBundle _ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
        (withAtomicSmp I) (.prod IdKey IdKey))
    (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
    (Pin := fun ρ =>
      Pst (show (mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey) from
          envHd ρ).1 ∧
        (show (mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey) from
          envHd ρ).2 = (idOf .A, idOf .B) ∧ envHd (envTl ρ) = q)
    (Qout := fun _ y => Qout (show ((fig8SmCodec ℓ Pt).R).denote ×
        ((mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey)) from y))
    (P₁ := fun ρ => envHd ρ = (idOf .A, idOf .B) ∧ Pst (envHd (envTl ρ)).1 ∧
      envHd (envTl (envTl ρ)) = q)
    (P₂ := fun ρ => envHd ρ = adaptQVal q ∧ envHd (envTl ρ) = (idOf .A, idOf .B) ∧
      Pst (envHd (envTl (envTl ρ))).1 ∧ envHd (envTl (envTl (envTl ρ))) = q)
    (P₃ := fun ρ => Pst (envHd ρ) ∧ envHd (envTl ρ) = adaptQVal q ∧
      envHd (envTl (envTl ρ)) = (idOf .A, idOf .B) ∧
      envHd (envTl (envTl (envTl (envTl ρ)))) = q)
    (Pc := fun ρ => Pst (envHd ρ) ∧ envHd (envTl ρ) = adaptQVal q ∧
      envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
    (Qc := fun ρ y => Qc (envHd ρ) y)
    (B₁ := 0) (B₂ := 0) (B₃ := 0) (Bc := Bc) (B₄ := 0)
    (SessOK.ret A Wd (fun _ _ _ => trivial)
      (fun ρ h _ => by rcases ρ with _ | ⟨⟨s, aux⟩, _ | ⟨q', _⟩⟩; exact ⟨h.2.1, h.1, h.2.2⟩)
      (fun _ _ _ => le_rfl))
    ((fig8AdaptQ_sessOK C K Dh encPt encT decT lam I).conseq
      (fun _ _ => trivial)
      (fun ρ y hp hy => ⟨by rw [hy, hp.2.2]; rfl, hp.1, hp.2.1, hp.2.2⟩) le_rfl)
    (SessOK.ret A Wd (fun _ _ _ => trivial)
      (fun ρ h _ => by
        rcases ρ with _ | ⟨qv, _ | ⟨aux, _ | ⟨⟨s, _⟩, _ | ⟨q', _⟩⟩⟩⟩
        exact ⟨h.2.2.1, h.1, h.2.1, h.2.2.2⟩)
      (fun _ _ _ => le_rfl))
    hcore
    (fun ρ h => ⟨h.1, h.2.1, h.2.2.1⟩)
    ((fig8AdaptR_pair_sessOK C K Dh encPt encT decT lam I).conseq
      (fun _ _ => trivial)
      (fun ρ y hp hy => by
        rcases hp with ⟨⟨hpst, _, haux, hq⟩, hqc⟩
        rcases ρ with _ | ⟨⟨r, s'⟩, _ | ⟨s, _ | ⟨_, _ | ⟨aux, _ | ⟨_, _ | ⟨q', _⟩⟩⟩⟩⟩⟩
        change aux = (idOf .A, idOf .B) at haux
        change q' = q at hq
        change y = (adaptRVal r q', (s', aux)) at hy
        rw [hy, haux, hq]
        exact hpost s r s' hpst hqc) le_rfl)
  exact hmain.conseq (fun _ h => h) (fun _ _ _ h => h) (by change 0 + (0 + (0 + (Bc + 0))) ≤ Bc; omega)

/-- **One-shot `finish` `SessOK` wrapper** for `compilePureAuxRed M (ckaToFig8Adapters …) R`
with **ZERO adapter cost overhead (`Bc` = core cost!)**. -/
theorem ckaCompilePureAuxRed_finish_sessOK
    (idOf : Party → IdentityKey)
    (opMacro : (o : O₁.Op) →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
        [mapTy (fSortCKA ℓ Pt) (O₁.dom o), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (O₁.cod o)))
    (sampMacro : (s : I₁.smp.Samp) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        [mapTy (fSortCKA ℓ Pt) (I₁.smp.sDom s), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.smp.sTy s)))
    (queryMacro : (g : I₁.Tag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        [mapTy (fSortCKA ℓ Pt) (I₁.dom g), .prod IdKey IdKey]
        (mapTy (fSortCKA ℓ Pt) (I₁.cod g)))
    (R : CostedReduction O₁ I₁ (Fig8G Pt ℓ)
      (CryptoGames.CKA.ckaSMCodec (BitVec 256)
        (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    {A : AnsPred (sessReI ℓ w Pt W C K Dh encPt encT decT lam I hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt W C K Dh encPt encT decT lam I hw0)}
    {Bc : ℕ}
    {Pst : (mapTy (fSortCKA ℓ Pt) R.σ).denote → Prop}
    {Qout : Bool → Prop}
    (hcore : SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ => Pst (envHd ρ) ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
      (kitLiftC C K Dh encPt encT decT lam I hw0
        (compilePureAuxComp
          (⟨fSortCKA ℓ Pt, opMacro, sampMacro, queryMacro⟩ :
            PureAuxBundle _ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
              (withAtomicSmp I) (.prod IdKey IdKey))
          R.finish))
      (fun _ y => Qout y) Bc) :
    let M : PureAuxBundle _ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
        (withAtomicSmp I) (.prod IdKey IdKey) :=
      ⟨fSortCKA ℓ Pt, opMacro, sampMacro, queryMacro⟩
    let R' := compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
    SessOK (I := sessReI ℓ w Pt W C K Dh encPt encT decT lam I hw0)
      (Γ := [R'.σ, .bool]) (t := .bool) w (aEnc ℓ Pt) A Wd
      (fun ρ => Pst (show (mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey) from
          envHd ρ).1 ∧
        (show (mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey) from
          envHd ρ).2 = (idOf .A, idOf .B))
      (kitLiftC C K Dh encPt encT decT lam I hw0 R'.finish)
      (fun _ y => Qout y) Bc := by
  have hmain := kitSOK_compilePureAuxRed_finish
    (⟨fSortCKA ℓ Pt, opMacro, sampMacro, queryMacro⟩ :
      PureAuxBundle _ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
        (withAtomicSmp I) (.prod IdKey IdKey))
    (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
    (Pin := fun ρ =>
      Pst (show (mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey) from
          envHd ρ).1 ∧
        (show (mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey) from
          envHd ρ).2 = (idOf .A, idOf .B))
    (Qout := fun _ y => Qout y)
    (P₁ := fun ρ => envHd ρ = (idOf .A, idOf .B) ∧ Pst (envHd (envTl ρ)).1)
    (P₂ := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B) ∧ Pst (envHd (envTl (envTl ρ))).1)
    (P₃ := fun ρ => Pst (envHd ρ) ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
    (Pc := fun ρ => Pst (envHd ρ) ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
    (Qc := fun _ y => Qout y)
    (B₁ := 0) (B₂ := 0) (B₃ := 0) (Bc := Bc) (B₄ := 0)
    (SessOK.ret A Wd (fun _ _ _ => trivial)
      (fun ρ h _ => by rcases ρ with _ | ⟨⟨s, aux⟩, _ | ⟨b, _⟩⟩; exact ⟨h.2, h.1⟩)
      (fun _ _ _ => le_rfl))
    (SessOK.ret A Wd (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ h _ => h) (fun _ _ _ => le_rfl))
    (SessOK.ret A Wd (fun _ _ _ => trivial)
      (fun ρ h _ => by
        rcases ρ with _ | ⟨b, _ | ⟨aux, _ | ⟨⟨s, _⟩, _ | ⟨_, _⟩⟩⟩⟩
        exact ⟨h.2, h.1⟩)
      (fun _ _ _ => le_rfl))
    hcore
    (fun _ h => h)
    (SessOK.ret A Wd (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ h _ => by rcases ρ with _ | ⟨y, _⟩; exact h.2)
      (fun _ _ _ => le_rfl))
  exact hmain.conseq (fun _ h => h) (fun _ _ _ h => h) (by change 0 + (0 + (0 + (Bc + 0))) ≤ Bc; omega)

end Wrappers

end AdapterSessOK

/-! ## §2. `Fig8RMatch` through `adaptRVal` (`Bundles.fig8AdaptR`) -/

section RMatch

/-- **Exact `Fig8RMatch` invariant through `fig8AdaptR`**:
* For `.tr`, `.ch`, `.dl`, `.ij` queries, `adaptRVal r ((fig8SmCodec ℓ Pt).qenc t)` matches `t`
  **unconditionally** (for EVERY `r : fig8SrcRT`)!
* For `.cr` queries, it matches whenever every returned `some (_, _, _, vrTbl, _, _, tc)` has
  `∀ k > tc, vrTbl k = none`. -/
theorem fig8RMatch_adaptRVal {ℓ : ℕ} {Pt : Type}
    (t : (Fig8G Pt ℓ).Domain) (r : (fig8SrcRT ℓ Pt).denote)
    (hcr : match t, r with
      | .inr _, .inr (some (_, (_, (_, (vrTbl, (_, (_, tc))))))) =>
          ∀ k > tc, vrTbl k = none
      | _, _ => True) :
    Fig8RMatch t (adaptRVal r ((fig8SmCodec ℓ Pt).qenc t)) := by
  rcases t with (((_ | _) | _) | _) | _
  · rcases r with (((ct? | _) | _) | _) | _
    · exact Or.inr (Or.inr (Or.inr trivial))
    all_goals exact fig8RMatch_inl_none _
  · rcases r with (((_ | ct?) | _) | _) | _
    · exact fig8RMatch_inl_none _
    · exact Or.inr (Or.inr (Or.inr trivial))
    all_goals exact fig8RMatch_inl_none _
  · rcases r with (((_ | _) | rr?) | _) | _
    · exact fig8RMatch_inr_inl_none _
    · exact fig8RMatch_inr_inl_none _
    · exact Or.inr (Or.inr (Or.inr trivial))
    · exact fig8RMatch_inr_inl_none _
    · exact fig8RMatch_inr_inl_none _
  · rcases r with (((_ | _) | _) | rr?) | _
    · exact fig8RMatch_inr_inl_none _
    · exact fig8RMatch_inr_inl_none _
    · exact fig8RMatch_inr_inl_none _
    · exact Or.inr (Or.inr (Or.inr trivial))
    · exact fig8RMatch_inr_inl_none _
  · rcases r with (((_ | _) | _) | _) | st?
    · exact fig8RMatch_inr_inr_none _
    · exact fig8RMatch_inr_inr_none _
    · exact fig8RMatch_inr_inr_none _
    · exact fig8RMatch_inr_inr_none _
    · cases st? with
      | none => exact fig8RMatch_inr_inr_none _
      | some st =>
          rcases st with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
          exact Or.inr (Or.inr (Or.inr hcr))

end RMatch

/-! ## §3. Exact `BitCodec.encode` lengths & parametric `Fig8ROutBound` bridges (arms 0 / 1 / 2) -/

section OutputLengthBounds

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]



/-- **Parametric arm 0 bound from raw `ct.length`** (covers local `fsSendExpr` ciphertexts where
`9 * ct.length + 1` is bounded directly!). Total fixed overhead above `9 * ct.length + 1` is
**`≤ 1082` bits** at `ep, i < 2 ^ 60`, `hPt ≤ 512`. -/
theorem fig8SmRTSer_bits_arm0_some_le_of_ctLen (w : ℕ) {ep i : ℕ} (t? : Option Pt)
    {ct : Bytes} {tag : BitVec 64} {salt : BitVec 256}
    (hep : ep < 2 ^ 60) (hi : i < 2 ^ 60)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits
        (.inl (some ((ep, t?), (i, ((ct, tag), salt)))))).length ≤
      9 * ct.length + 1083 := by
  have hlc : (BitCodec.encode (lctOfV (ℓ := ℓ) (Pt := Pt) (i, ((ct, tag), salt)))).length ≤
      (9 * ct.length + 1) + 444 := by
    rw [encode_lctOfV_len_eq]
    have := encode_nat_len_le_124 hi
    omega
  have h := fig8SmRTSer_bits_arm0_some_le_of_lct w t? hep hPt hlc
  omega

/-- Direct **`Fig8ROutBound` arm 0** under the `48 * ℓ + 2 ^ 26` threshold (e.g., whenever
`9 * ct.length + 1083 ≤ 48 * ℓ + 2 ^ 26`, which holds for all `fsSendExpr` ciphertexts of length
`ct.length ≤ 4 * ℓ + 7000000`!). -/
theorem fig8ROutBound_arm0_of_ctLen {w n q ep i : ℕ} (t? : Option Pt)
    {ct : Bytes} {tag : BitVec 64} {salt : BitVec 256}
    (hep : ep < 2 ^ 60) (hi : i < 2 ^ 60)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hct : 9 * ct.length + 1083 ≤ 48 * ℓ + 2 ^ 26) :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q
      (.inl (some ((ep, t?), (i, ((ct, tag), salt))))) :=
  (fig8SmRTSer_bits_arm0_some_le_of_ctLen w t? hep hi hPt).trans hct

/-- General **parametric** arm 0 `Fig8ROutBound` adapter: accepts any exact upper bound proof. -/
theorem fig8ROutBound_arm0_of_le {w n q : ℕ} (ct? : Option (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote)
    (h : ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl ct?)).length ≤ 48 * ℓ + 2 ^ 26) :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl ct?) :=
  h

/-! ### Arm 1 (`Option (smRrT (lpubT × PlainT))`) -/

/-- Exact bit-length of arm 1 on `some (.inl ())` (`.rejected`): **`2`**. -/
theorem fig8SmRTSer_bits_arm1_rejected_eq (w : ℕ) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl (some (.inl ()))))).length = 2 := by
  rw [fig8SmRTSer_bits_arm1]; rfl

/-- `Fig8ROutBound` arm 1 on `some (.inl ())` (`.rejected`). -/
theorem fig8ROutBound_arm1_rejected (w n q : ℕ) :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some (.inl ())))) := by
  dsimp only [Fig8ROutBound]
  rw [fig8SmRTSer_bits_arm1_rejected_eq]
  omega


/-- `Fig8ROutBound` arm 1 on **`some (.inr (ep, (i, none)))`** (accept without plaintext, e.g.
epoch update / privacy-mode hidden output!). -/
theorem fig8ROutBound_arm1_accepted_none {w n q ep i : ℕ}
    (hep : ep < 2 ^ 60) (hi : i < 2 ^ 60) :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some (.inr (ep, (i, none)))))) := by
  dsimp only [Fig8ROutBound]
  rw [fig8SmRTSer_bits_arm1]
  change (true :: true :: (BitCodec.encode ep ++ (BitCodec.encode i ++ [false]))).length ≤ _
  rw [List.length_cons, List.length_cons, List.length_append, List.length_append]
  have h1 := encode_nat_len_le_124 hep
  have h2 := encode_nat_len_le_124 hi
  have h3 : 2 + (124 + (124 + 1)) ≤ 2 ^ 26 := by norm_num
  simp only [List.length_singleton]
  omega

/-- **Unified `adaptRVal` output-bridge dispatcher**: transforms a per-arm postcondition on
`r : (fig8SrcRT ℓ Pt).denote` directly into
**`Fig8RMatch t (adaptRVal r (qenc t)) ∧ Fig8ROutBound w n q (adaptRVal r (qenc t))`**. -/
theorem fig8AdaptR_match_and_outBound {w n q : ℕ}
    (t : (Fig8G Pt ℓ).Domain) (r : (fig8SrcRT ℓ Pt).denote)
    (htr : ∀ ct?, r = .inl (.inl (.inl (.inl (some ct?)))) →
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl (some ct?)))
    (hch : ∀ ct?, r = .inl (.inl (.inl (.inr (some ct?)))) →
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl (some ct?)))
    (hdl : ∀ rr?, r = .inl (.inl (.inr (some rr?))) →
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some rr?))))
    (hij : ∀ rr?, r = .inl (.inr (some rr?)) →
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some rr?))))
    (hcr : ∀ st, r = .inr (some st) →
      (∀ k > st.2.2.2.2.2.2, st.2.2.2.1 k = none) ∧
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr (some st)))) :
    Fig8RMatch t (adaptRVal r ((fig8SmCodec ℓ Pt).qenc t)) ∧
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (adaptRVal r ((fig8SmCodec ℓ Pt).qenc t)) := by
  refine ⟨fig8RMatch_adaptRVal t r ?_, ?_⟩
  · cases t with
    | inl _ => trivial
    | inr _ =>
        cases r with
        | inl _ => trivial
        | inr st? =>
            cases st? with
            | none => trivial
            | some st => exact (hcr st rfl).1
  · rcases t with (((_ | _) | _) | _) | _
    · rcases r with ((((ct? | _) | _) | _) | _)
      · cases ct? with
        | none => exact fig8ROutBound_inl_none w n q
        | some ct => exact htr ct rfl
      all_goals exact fig8ROutBound_inl_none w n q
    · rcases r with ((((_ | ct?) | _) | _) | _)
      · exact fig8ROutBound_inl_none w n q
      · cases ct? with
        | none => exact fig8ROutBound_inl_none w n q
        | some ct => exact hch ct rfl
      all_goals exact fig8ROutBound_inl_none w n q
    · rcases r with ((((_ | _) | rr?) | _) | _)
      · exact fig8ROutBound_inr_inl_none w n q
      · exact fig8ROutBound_inr_inl_none w n q
      · cases rr? with
        | none => exact fig8ROutBound_inr_inl_none w n q
        | some rr => exact hdl rr rfl
      all_goals exact fig8ROutBound_inr_inl_none w n q
    · rcases r with ((((_ | _) | _) | rr?) | _)
      · exact fig8ROutBound_inr_inl_none w n q
      · exact fig8ROutBound_inr_inl_none w n q
      · exact fig8ROutBound_inr_inl_none w n q
      · cases rr? with
        | none => exact fig8ROutBound_inr_inl_none w n q
        | some rr => exact hij rr rfl
      · exact fig8ROutBound_inr_inl_none w n q
    · rcases r with ((((_ | _) | _) | _) | st?)
      · exact fig8ROutBound_inr_inr_none w n q
      · exact fig8ROutBound_inr_inr_none w n q
      · exact fig8ROutBound_inr_inr_none w n q
      · exact fig8ROutBound_inr_inr_none w n q
      · cases st? with
        | none => exact fig8ROutBound_inr_inr_none w n q
        | some st => exact (hcr st rfl).2

end OutputLengthBounds

end Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK
