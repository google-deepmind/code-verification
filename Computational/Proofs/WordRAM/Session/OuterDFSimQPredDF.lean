/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase -- proof-setup: allow-public-import dfHaltedT, dfStepHaltedC, classifySmQEH appear in exported signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionCanonQ -- proof-setup: allow-public-import sessChalQDom appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices -- proof-setup: allow-public-import fig8DFAnsCap and sessQueryMaxF8 appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge -- proof-setup: allow-public-import Q_sess and RAMWordWindow appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit -- proof-setup: allow-public-import DFReach appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift -- proof-setup: allow-public-import liftSessReC appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe -- proof-setup: allow-public-import HonestSerLeDF appears in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap -- proof-setup: allow-public-import dfChalAnsA_opCap and sessOpAnsCap appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.CompCompileOn -- proof-setup: allow-public-import QueriesIn appears in exported signatures
public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM -- proof-setup: allow-public-import sessionWireMin and sessionRAMTimeMax appear in exported signatures
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.LeafAllWalk
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.OuterDFSimQFitAssemble

/-!
# #52 DF `hStepQPred` glue (`OuterDFSimQPredDF`)

**Not trusted** (`Computational/Proofs/` only).

Generic, target-agnostic glue for the #52 DF consumer split of `hStepQFit` into a length-only
`sessChalQDom` premise plus a separate `hStepQPred` (mirroring H-A's #51 F8 split):

* §1 `dfStepHaltedC_compQFit_minQep`: the length-only `hStepQFit` at the clamped
  `min qep (q + 4)` from ADV's `dfStepHaltedC_compQFit` (via `qep`-monotonicity of
  `RAMWidthOK`/`Fits`).
* §2 `compQFit_and`: conjunction of two `compQFit` query predicates (pointwise implication).
* §3 `queriesIn_liftSessReC`, `compQFit_liftSessReC_of_queriesIn_gen`: a static challenger tag set
  `V` of `c` lifts across `liftSessReC`; any pointwise query predicate that is `True` off the
  challenger tags and holds on `V` follows, with no reachability.
* §4 `dfStepHaltedC_compQFit_of_arms`: tag-wise combinator: a `compQFit` for an arbitrary query
  predicate `Qd` on each of the three arms (send / recv / corr) of `dfStepHaltedC` gives it for
  the whole lifted step.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG SessG sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (Comp Env Expr Iface Ops Sig Ty atomicSig atomicSessionOps e2eSessionCodec
  fig8SmIfaceDF smQT)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (classifySmQEH
  dfHaltedT dfStepHaltedC)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed liftC qFree WireBij)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI queriesIn_reSampC)
open Computational.Proofs.WordRAM.Session.BankedSessionCanonQ (sessChalQDom)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC isSamplePt noSamp
  withAtomicSmp withBaseSmp sessBaseIface sessReSampFn sessPtIface ptStbl noSamplePt_liftC)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmDFWireBij)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFAnsCap sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (Q_sess)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (DFReach)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC
  liftSessReC_caseSum_qFree)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe (HonestSerLeDF)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfChalAnsA_opCap sessOpAnsCap)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimQPredDF

/-! ## §1. Length-only `hStepQFit` at the clamped `min qep (q + 4)` -/

/-- `sessionRAMTimeMax` is monotone in `qep`. -/
theorem sessionRAMTimeMax_mono_qep' {ℓ q n qep₁ qep₂ : ℕ} (hle : qep₁ ≤ qep₂) :
    sessionRAMTimeMax ℓ qep₁ q n ≤ sessionRAMTimeMax ℓ qep₂ q n := by
  have hlog0 : Nat.log 2 qep₁ ≤ Nat.log 2 qep₂ := Nat.log_mono_right hle
  have hlog1 : Nat.log 2 (qep₁ + 1) ≤ Nat.log 2 (qep₂ + 1) := Nat.log_mono_right (Nat.add_le_add_right hle 1)
  have hRatch : CryptoVerification.E2E.ratchetCostBudgetN (q + 2) (qep₁ + 1) ≤
      CryptoVerification.E2E.ratchetCostBudgetN (q + 2) (qep₂ + 1) := by
    unfold CryptoVerification.E2E.ratchetCostBudgetN
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.add_le_add_right hlog1 1) _)
  have hAdap : CryptoVerification.E2E.ratchetFsAdapterBudgetN (q + 2) (qep₁ + 1) ≤
      CryptoVerification.E2E.ratchetFsAdapterBudgetN (q + 2) (qep₂ + 1) := by
    unfold CryptoVerification.E2E.ratchetFsAdapterBudgetN
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hlog1 1)) _
  have hFs : CryptoVerification.E2E.fsRatchetCostBudgetN (q + 2) (qep₁ + 1) ≤
      CryptoVerification.E2E.fsRatchetCostBudgetN (q + 2) (qep₂ + 1) := by
    unfold CryptoVerification.E2E.fsRatchetCostBudgetN
    exact min_le_min hRatch
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.add_le_add_right hlog1 1) _)) _)
  have hSpk : CryptoVerification.E2E.spkHopBudgetN q qep₁ ℓ ≤ CryptoVerification.E2E.spkHopBudgetN q qep₂ ℓ := by
    unfold CryptoVerification.E2E.spkHopBudgetN
    exact min_le_min (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hlog0 1)) _)
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right
          (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hlog0 1)) _) _))
  unfold sessionRAMTimeMax MainSecurity.ramTime
  exact Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right
          (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hRatch hAdap) hFs) hSpk) _)) _) _

/-- `RAMWidthOK w (2 * sessionRAMTimeMax ℓ · q n) n` is antitone in `qep`. -/
theorem ramWidthOK_mono_qep' {ℓ w n q qep₁ qep₂ : ℕ} (hle : qep₁ ≤ qep₂)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep₂ q n) n) :
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep₁ q n) n := by
  unfold RAMWidthOK at hW ⊢
  have hm := sessionRAMTimeMax_mono_qep' (ℓ := ℓ) (q := q) (n := n) hle
  have hprod : (2 * sessionRAMTimeMax ℓ qep₁ q n + n + 1) * (w + 1) ≤
      (2 * sessionRAMTimeMax ℓ qep₂ q n + n + 1) * (w + 1) :=
    Nat.mul_le_mul_right (w + 1) (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hm) n) 1)
  have hlog := Nat.log_mono_right (b := 2) hprod
  omega

/-- **#52 `hStepQFit` (length-only) at the clamped `min qep (q + 4)`.** Same hypotheses as ADV's
`OuterDFSimQFitAssemble.dfStepHaltedC_compQFit` at the outer `qep`. -/
theorem dfStepHaltedC_compQFit_minQep {ℓ w n qep q k : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPtF : ∃ kPt ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kPt)
    (hnMin : sessionWireMin ≤ n) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hk : k < q) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hqep : Fits w (qep + 1))
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (inp : (SessG ℓ).Domain) (hQ : Q_sess ℓ n inp)
    (s : (dfHaltedT ℓ Pt).denote) (hReach : DFReach ℓ q (k + 1) s) (hHon : HonestSerLeDF s) :
    let hw0 := pos_of_ramWordWindow hWin
    let J := reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
    compQFit (I := J) (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
      (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (sessQueryMaxF8 ℓ n))
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q))
      (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc inp) .nil)) :=
  Computational.Proofs.WordRAM.Session.OuterDFSimQFitAssemble.dfStepHaltedC_compQFit
    hWin hLawfulPt hPtF hnMin hℓ hq32 hk (ramWidthOK_mono_qep' (Nat.min_le_left _ _) hW)
    (Computational.Proofs.WordRAM.Compile.Phase.fits_mono (Nat.add_le_add_right (Nat.min_le_left _ _) 1) hqep)
    C K idA idB Dh encPt encT decT lam inp hQ s hReach hHon

/-! ## §2. Conjunction of `compQFit` query predicates -/

section CompQFitAnd

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- `compQFit` for two query predicates gives `compQFit` for any predicate implied by both. -/
theorem compQFit_and (A : AnsPred I) {Q₁ Q₂ Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hQ : ∀ g x, Q₁ g x → Q₂ g x → Q g x) : ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      compQFit A Q₁ c ρ → compQFit A Q₂ c ρ → compQFit A Q c ρ := by
  intro Γ t c
  induction c with
  | ret _ | sample _ _ => intro _ _ _; trivial
  | query g e => intro ρ h₁ h₂; exact hQ _ _ h₁ h₂
  | bind c k ihc ihk =>
    intro ρ h₁ h₂; exact ⟨ihc ρ h₁.1 h₂.1, fun x hx => ihk _ (h₁.2 x hx) (h₂.2 x hx)⟩
  | ite b c d ihc ihd =>
    intro ρ h₁ h₂
    simp only [compQFit] at h₁ h₂ ⊢
    split
    · next hb => rw [hb] at h₁ h₂; exact ihc ρ h₁ h₂
    · next hb => simp only [hb] at h₁ h₂; exact ihd ρ h₁ h₂
  | caseOpt e n s ihn ihs =>
    intro ρ h₁ h₂
    simp only [compQFit] at h₁ h₂ ⊢
    rcases hx : e.eval ρ with _ | x
    · rw [hx] at h₁ h₂; exact ihn ρ h₁ h₂
    · rw [hx] at h₁ h₂; exact ihs _ h₁ h₂
  | caseSum e l r ihl ihr =>
    intro ρ h₁ h₂
    simp only [compQFit] at h₁ h₂ ⊢
    rcases hx : e.eval ρ with x | x
    · rw [hx] at h₁ h₂; exact ihl _ h₁ h₂
    · rw [hx] at h₁ h₂; exact ihr _ h₁ h₂
  | iter n e body ihb =>
    intro ρ h₁ h₂ j hj a ha; exact ihb _ (h₁ j hj a ha) (h₂ j hj a ha)
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp =>
    intro ρ h₁ h₂ x hx; exact ihp _ (h₁ x hx) (h₂ x hx)
  | consumeFirstM K l p mk ihp => intro ρ h₁ h₂ x hx; exact ihp _ (h₁ x hx) (h₂ x hx)
  | foldM K l z f ihf =>
    intro ρ h₁ h₂ j hj x hx acc hacc
    exact ihf _ (h₁ j hj x hx acc hacc) (h₂ j hj x hx acc hacc)

end CompQFitAnd

/-! ## §3. Static challenger tag sets across `liftSessReC` -/

private theorem queriesIn_dropSamplePtC {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} (U : J.Tag → Prop) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true),
      QueriesIn (I := withAtomicSmp J) U c → QueriesIn (I := withBaseSmp J) U (dropSamplePtC c h)
  | _, _, .ret _, _, _ => trivial
  | _, _, .query _ _, _, hc => hc
  | _, _, .sample s _, h, _ => by
      rcases s with _ | _ | (_ | _ | _ | _)
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
      · exact nomatch h
  | _, _, .bind c k, h, hc => by
      simp only [noSamp, Bool.and_eq_true] at h
      exact ⟨queriesIn_dropSamplePtC U c h.1 hc.1, queriesIn_dropSamplePtC U k h.2 hc.2⟩
  | _, _, .ite _ c d, h, hc | _, _, .caseOpt _ c d, h, hc | _, _, .caseSum _ c d, h, hc => by
      simp only [noSamp, Bool.and_eq_true] at h
      exact ⟨queriesIn_dropSamplePtC U c h.1 hc.1, queriesIn_dropSamplePtC U d h.2 hc.2⟩
  | _, _, .iter _ _ body, h, hc | _, _, .findM _ _ body, h, hc | _, _, .anyM _ _ body, h, hc
  | _, _, .mapM _ _ body, h, hc | _, _, .consumeFirstM _ _ body _, h, hc
  | _, _, .foldM _ _ _ body, h, hc => queriesIn_dropSamplePtC U body h hc

private theorem exprOps_true {S : Sig} {O : Ops S} : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      Computational.Proofs.WordRAM.Compile.CodeSizeDepth.ExprOps (fun _ => True) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => trivial
  | _, _, .op _ a => ⟨trivial, exprOps_true a⟩
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprOps_true a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => ⟨exprOps_true a, exprOps_true b⟩
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => ⟨exprOps_true a, exprOps_true b, exprOps_true c⟩

private theorem compOps_true {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), CompOps (fun _ => True) c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprOps_true e
  | _, _, .bind c k => ⟨compOps_true c, compOps_true k⟩
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      ⟨exprOps_true b, compOps_true c, compOps_true d⟩
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body =>
      ⟨exprOps_true e, compOps_true body⟩
  | _, _, .consumeFirstM _ l p mk => ⟨exprOps_true l, compOps_true p, exprOps_true mk⟩
  | _, _, .foldM _ l z f => ⟨exprOps_true l, exprOps_true z, compOps_true f⟩

/-- Lift of a challenger tag set `V` to the base interface: `True` off challenger tags. -/
@[expose] def liftTagSet {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (V : I.Tag → Prop) :
    (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → Prop
  | .inr (.inr g₀) => V g₀
  | _ => True


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}

local notation "sSig" => atomicSig ℓ Pt

/-- **Static challenger tag set across `liftSessReC`.** -/
theorem queriesIn_liftSessReC
 (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 {I : Iface (sSig) (unifSpec + W)} (hw0 : 0 < w) (V : I.Tag → Prop)
 {Γ : List (Ty (sSig))} {t : Ty (sSig)}
 (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t)
 (hc : QueriesIn (I := withAtomicSmp I) V c) :
    QueriesIn (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
      (liftTagSet (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) V)
      (liftSessReC C K Dh encPt encT decT lam I hw0 c) := by
  let U := liftTagSet (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) V
  have hlift : QueriesIn (I := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) U
      (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) c) :=
    Computational.Proofs.WordRAM.Compile.LiftOpsOn.queriesIn_liftC (U := U) (fun _ _ => trivial) c
      (Computational.Proofs.WordRAM.Compile.LiftOpsOn.CompOps.mono
        (Q := fun o => ∀ (h : (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true), U (Sum.inl ⟨o, h⟩))
        (fun _ _ _ => trivial) c (compOps_true c)) hc
  have hdrop := queriesIn_dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    U _ (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) c) hlift
  exact (queriesIn_reSampC _ U _).mpr hdrop

/-- **`compQFit` across `liftSessReC` for any pointwise query predicate** that is `True` on
primitive/sampler tags and holds (for every argument) on a static challenger tag set `V` of `c`. -/
theorem compQFit_liftSessReC_of_queriesIn_gen
 (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 {I : Iface (sSig) (unifSpec + W)} (hw0 : 0 < w)
 (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
 (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
 (Qd : ∀ g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag,
 ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote → Prop)
 (V : I.Tag → Prop)
 (hOff : ∀ g x, liftTagSet (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
 (decT := decT) (lam := lam) V g → Qd g x)
 {Γ : List (Ty (sSig))} {t : Ty (sSig)}
 (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t)
 (hc : QueriesIn (I := withAtomicSmp I) V c) (ρ : Env Γ) :
    compQFit A Qd (liftSessReC C K Dh encPt encT decT lam I hw0 c) ρ :=
  Computational.Proofs.WordRAM.Form1.LeafAllWalk.compQFit_mono A (fun g x h => hOff g x h) _ ρ
    (Computational.Proofs.WordRAM.Compile.CanonQueries.compQFit_of_queriesIn _ (A := A) _ ρ
      (queriesIn_liftSessReC C K Dh encPt encT decT lam hw0 V c hc))

/-! ## §4. Tag-wise arm combinator for `dfStepHaltedC` -/

/-- **Tag-wise arm combinator** for a lifted two-level dispatcher
`.caseSum e l (.caseSum (.var .zero) r cr)` (the shape of `dfStepHaltedC`: send `l` on `.inl`,
recv `r` on `.inr (.inl _)`, corr `cr` on `.inr (.inr _)` of `classifySmQEH`), for an arbitrary
query predicate `Qd`. Apply with `refine compQFit_liftSessReC_caseSum2 … ?_ ?_ ?_`
against a goal `compQFit A Qd (liftSessReC … (dfStepHaltedC …)) ρ`; `l`/`r`/`cr` unify with the arms
of the (`@[expose]`) definition, and `he` is `rfl`. -/
theorem compQFit_liftSessReC_caseSum2
 (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 {I : Iface (sSig) (unifSpec + W)} (hw0 : 0 < w)
 (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
 (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
 (Qd : ∀ g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag,
 ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote → Prop)
 {Γ : List (Ty (sSig))} {a b d t : Ty (sSig)}
 (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.sum a (.sum b d)))
 (l : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) (a :: Γ) t)
 (r : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) (b :: .sum b d :: Γ) t)
 (cr : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) (d :: .sum b d :: Γ) t)
 (he : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) e = true) (ρ : Env Γ)
 (hl : ∀ x, e.eval ρ = .inl x → compQFit A Qd (liftSessReC C K Dh encPt encT decT lam I hw0 l) (.cons x ρ))
 (hr : ∀ y, e.eval ρ = .inr (.inl y) → compQFit A Qd (liftSessReC C K Dh encPt encT decT lam I hw0 r)
 (.cons y (.cons (Sum.inl y) ρ)))
 (hcr : ∀ z, e.eval ρ = .inr (.inr z) → compQFit A Qd (liftSessReC C K Dh encPt encT decT lam I hw0 cr)
 (.cons z (.cons (Sum.inr z) ρ))) :
    compQFit A Qd (liftSessReC C K Dh encPt encT decT lam I hw0
      (.caseSum e l (.caseSum (.var .zero) r cr))) ρ := by
  rw [liftSessReC_caseSum_qFree C K Dh encPt encT decT lam I hw0 e _ _ he]
  dsimp only [compQFit]
  rcases hx : e.eval ρ with x | v
  · exact hl x hx
  · rw [liftSessReC_caseSum_qFree C K Dh encPt encT decT lam I hw0 (.var .zero) _ _ rfl]
    dsimp only [compQFit]
    rcases v with y | z
    · exact hr y hx
    · exact hcr z hx

end AutoVars

end Computational.Proofs.WordRAM.Session.OuterDFSimQPredDF
