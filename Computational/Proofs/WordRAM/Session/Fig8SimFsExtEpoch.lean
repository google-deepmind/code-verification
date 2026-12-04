/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.RedFS  -- proof-setup: allow-public-import implUniEC appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8FsHooksSOK  -- proof-setup: allow-public-import FsVp, FsHs, FsEs, FsSig, FsEsSrcTy, and FsHsInv appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimFsMacroA  -- proof-setup: allow-public-import PostOK appears in exported signatures
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynSessOK
import Computational.Proofs.WordRAM.Session.Fig8LiftReSOK

/-!
# FS Privacy `ExtEpochVp` / `ExtEpochEs` Preservation via `GPost`
(`Session/Fig8SimFsExtEpoch`, HLAY / SC3)

**Not trusted.** Exports `ExtEpochVp`, `ExtEpochEs`, `FsCacheExtInv`, `fsCacheExtInv_of_fsHsInv`,
and `implUniEC_handle_extEpoch_post` (`PostOK` preservation across all `SM/Engine` `implUniEC`
arms via lightweight `GPost` combinators without `Fits` obligations).

LEAVES: none (supporting module for `#48 SESS-FIG8-9` & `#49 SESS-FIG8-10`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASort DHFun ckaSMQ)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.PRFPRNG (fsaeadHeaderAdIface)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (isSomeE maxAccGet maxAccSet pGet pSet posEpoch posIdx posTy)
open CryptoGames.SM.Construction (Mode fsCommitC fsFsRecvC fsHsCache fsStartRecvC hooksFSC implUniEC)
open CryptoGames.SM.Engine (ConfigEC Policy cAcceptE cAfterCorrE cCompDeleteE cCompInsertE cCompSetE
  cDeleteE cEpMgmtE cGsB cGsChall cGsComp cGsCorrs cGsEpoch cGsIdx cGsLeaks cGsMaxAcc cGsMk
  cGsSetStP cGsSetWin cGsSt cGsTL cGsTrans cGsTy cGsWin cLeakE cRecPos cRecTy cRecordE cSafeChE
  challEC commitEC corrEC deliverEC esAbort esG esH esMk esSetG esSetH implEC injectEC transmitEC
  vRecvC vRecvStep1C vSendC vSendStep1C vpVR vpVS vpSetVR vpSetVS)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec)
open ReductionDsl (Comp Env Expr IdKey Iface Ops Sig Ty Var atomicFig8Ops atomicSessionOps
  atomicSig fsaeadHeaderIface liftRen)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.Fig8SimFsExtEpoch

open Computational.Proofs.ReductionDsl.MacroLift (mapCtx mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed guardQ liftC liftE qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.Bundles (fSortCKA fig8CkaOpsShallow fsPureAuxBundle)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynSessOK (compilePureAuxExpr_hasNoOps
  exprHasNoOps liftQFree_of_hasNoOps)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC inlOpsC inlOpsE isSamplePt
  noSamp noSamplePt_liftC ptStbl sessBaseIface sessPtIface sessReSampFn withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8FsHooksSOK (FsCGs FsEs FsEsSrcTy FsΓ FsHdrCt
  FsHdrCtSrcTy FsHdrSrcTy FsHs FsHsInv FsHsSrcTy FsMsg FsRS FsSS FsSig FsVp FsVpSrcTy)
open Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts (fsReI)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree liftReC_caseOpt_of_qFree
  liftReC_caseSum_of_qFree liftReC_ite_of_qFree liftReC_ret_of_qFree liftReX liftReX_eval)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl wireEval_renameM)
open Computational.Proofs.WordRAM.Session.Fig8SimFsMacroA (PostOK)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReC_bind liftReE)

/-! ## §1. Exported `ExtEpochVp`, `ExtEpochEs`, & `FsCacheExtInv` Predicates -/

/-- Virtual-party external-receiver-slot invariant: `vR ep = some none` occurs only at `ep = i`. -/
@[expose] def ExtEpochVp {Pt : Type} (i : ℕ) (v : FsVp 0 Pt) : Prop :=
  ∀ ep, v.2.2.2.1 ep = some none → ep = i

/-- Engine-state external-receiver-slot invariant across both virtual parties `A` and `B`. -/
@[expose] def ExtEpochEs {ℓ : ℕ} {Pt : Type} (i : ℕ) (es : FsEs ℓ Pt) : Prop :=
  ExtEpochVp i es.1.1.1 ∧ ExtEpochVp i es.1.1.2

/-- Minimal hook-cache projection of `FsHsInv`: cached `isExt = true` entries occur only at `i`. -/
@[expose] def FsCacheExtInv {Pt : Type} (i : ℕ) (h : FsHs 0 Pt) : Prop :=
  ∀ ep tMsg σ kv isExt, h.1 ep = some (tMsg, (σ, (kv, isExt))) → isExt = true → ep = i

theorem fsCacheExtInv_of_fsHsInv {qep k i trRawCap ptCap natCap B0 crBits : ℕ}
    {Pt : Type} [BitCodec Pt] {h : FsHs 0 Pt}
    (hh : FsHsInv qep k i trRawCap ptCap natCap B0 crBits h) :
    FsCacheExtInv i h :=
  fun ep tMsg σ kv isExt hc => (hh.1 ep tMsg σ kv isExt hc).2

/-! ## §2. Private Lightweight `GPost` Combinators -/

private def GPost {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (J : Iface S T) (A : AnsPred J) {Γ : List (Ty S)} {t : Ty S}
    (P : Env Γ → Prop) (cm : Comp O J Γ t) (Post : Env Γ → t.denote → Prop) : Prop :=
  ∀ ρ, P ρ → ∀ y ∈ gsupp J A (wireEval cm ρ), Post ρ y

section GPostLocal

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {J : Iface S T} {A : AnsPred J}

private theorem gp_triv {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {cm : Comp O J Γ t} :
    GPost J A P cm (fun _ _ => True) := fun _ _ _ _ => trivial

private theorem gp_conseq {Γ : List (Ty S)} {t : Ty S} {P₁ P₂ : Env Γ → Prop} {cm : Comp O J Γ t}
    {Q₁ Q₂ : Env Γ → t.denote → Prop} (h : GPost J A P₁ cm Q₁)
    (hP : ∀ ρ, P₂ ρ → P₁ ρ) (hQ : ∀ ρ y, P₂ ρ → Q₁ ρ y → Q₂ ρ y) : GPost J A P₂ cm Q₂ :=
  fun ρ hp y hy => hQ ρ y hp (h ρ (hP ρ hp) y hy)

private theorem gp_ret {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {e : Expr O Γ t}
    {Q : Env Γ → t.denote → Prop} (h : ∀ ρ, P ρ → Q ρ (e.eval ρ)) : GPost J A P (.ret e) Q :=
  fun ρ hp _ hy => by cases mem_gsupp_pure hy; exact h ρ hp

private theorem gp_bind {Γ : List (Ty S)} {a b : Ty S} {P : Env Γ → Prop}
    {c : Comp O J Γ a} {k : Comp O J (a :: Γ) b}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    (hc : GPost J A P c Qa)
    (hk : GPost J A (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) k
      (fun ρ' y => Qb (envTl ρ') y)) : GPost J A P (.bind c k) Qb := fun ρ hp y hy => by
  obtain ⟨x, hx, hyk⟩ := mem_gsupp_bind hy; exact hk (.cons x ρ) ⟨hp, hc ρ hp x hx⟩ y hyk

private theorem gp_ite {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop}
    {b : Expr O Γ .bool} {c d : Comp O J Γ t} {Q : Env Γ → t.denote → Prop}
    (hc : GPost J A (fun ρ => P ρ ∧ b.eval ρ = true) c Q)
    (hd : GPost J A (fun ρ => P ρ ∧ b.eval ρ = false) d Q) : GPost J A P (.ite b c d) Q :=
  fun ρ hp y hy => by
    dsimp only [wireEval] at hy; cases hb : b.eval ρ
    · rw [hb] at hy; exact hd ρ ⟨hp, hb⟩ y hy
    · rw [hb] at hy; exact hc ρ ⟨hp, hb⟩ y hy

private theorem gp_caseOpt {Γ : List (Ty S)} {a t : Ty S} {P : Env Γ → Prop}
    {e : Expr O Γ (.opt a)} {n : Comp O J Γ t} {s : Comp O J (a :: Γ) t}
    {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → t.denote → Prop}
    (he : ∀ ρ x, P ρ → e.eval ρ = some x → Qa ρ x)
    (hn : GPost J A (fun ρ => P ρ ∧ e.eval ρ = none) n Q)
    (hs : GPost J A (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) s
      (fun ρ' y => Q (envTl ρ') y)) : GPost J A P (.caseOpt e n s) Q := fun ρ hp y hy => by
  dsimp only [wireEval] at hy; cases hx : e.eval ρ with
  | none => rw [hx] at hy; exact hn ρ ⟨hp, hx⟩ y hy
  | some x => rw [hx] at hy; exact hs (.cons x ρ) ⟨hp, he ρ x hp hx⟩ y hy

private theorem gp_caseSum {Γ : List (Ty S)} {a b t : Ty S} {P : Env Γ → Prop}
    {e : Expr O Γ (.sum a b)} {l : Comp O J (a :: Γ) t} {r : Comp O J (b :: Γ) t}
    {Q : Env Γ → t.denote → Prop}
    (hl : GPost J A (fun ρ' => P (envTl ρ')) l (fun ρ' z => Q (envTl ρ') z))
    (hr : GPost J A (fun ρ' => P (envTl ρ')) r (fun ρ' z => Q (envTl ρ') z)) :
    GPost J A P (.caseSum e l r) Q := fun ρ hp z hz => by
  dsimp only [wireEval] at hz; cases hx : e.eval ρ with
  | inl x => rw [hx] at hz; exact hl (.cons x ρ) hp z hz
  | inr y => rw [hx] at hz; exact hr (.cons y ρ) hp z hz

private theorem gp_wk1 {Γ : List (Ty S)} {a t : Ty S} {P : Env Γ → Prop} {c : Comp O J Γ t}
    {Q : Env Γ → t.denote → Prop} (hc : GPost J A P c Q) :
    GPost J A (fun ρ' : Env (a :: Γ) => P (envTl ρ'))
      (c.renameM (fun ⦃_⦄ v => .succ v)) (fun ρ' y => Q (envTl ρ') y) := fun ρ' hp' y hy => by
  rw [wireEval_renameM c _ (envTl ρ') ρ' (fun _ _ => by cases ρ'; rfl)] at hy; exact hc _ hp' y hy

private theorem gp_liftWk1 {Γ : List (Ty S)} {a b t : Ty S} {P : Env (a :: Γ) → Prop}
    {c : Comp O J (a :: Γ) t} {Q : Env (a :: Γ) → t.denote → Prop} (hc : GPost J A P c Q) :
    GPost J A (fun ρ' : Env (a :: b :: Γ) => P (.cons (envHd ρ') (envTl (envTl ρ'))))
      (c.renameM (liftRen (fun ⦃_⦄ v => .succ v)))
      (fun ρ' y => Q (.cons (envHd ρ') (envTl (envTl ρ'))) y) := fun ρ' hp' y hy => by
  rw [wireEval_renameM c _ (.cons (envHd ρ') (envTl (envTl ρ'))) ρ'
    (fun _ v => by rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; cases v <;> rfl)] at hy
  exact hc _ hp' y hy

end GPostLocal

private theorem dropSamplePtC_ren {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O (withAtomicSmp J) Γ t)
      (h : noSamp isSamplePt c = true) (h' : noSamp isSamplePt (c.renameM ξ) = true),
      dropSamplePtC (c.renameM ξ) h' = (dropSamplePtC c h).renameM ξ
  | _, _, _, _, .ret _, _, _ | _, _, _, _, .query _ _, _, _ => rfl
  | _, _, _, _, .sample s _, h, _ => by rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | exact nomatch h
  | _, _, _, ξ, .bind c k, _, _ => congrArg₂ Comp.bind (dropSamplePtC_ren ξ c _ _) (dropSamplePtC_ren (liftRen ξ) k _ _)
  | _, _, _, ξ, .ite b c d, _, _ => congrArg₂ (Comp.ite (b.renameM ξ)) (dropSamplePtC_ren ξ c _ _) (dropSamplePtC_ren ξ d _ _)
  | _, _, _, ξ, .caseOpt e n s, _, _ => congrArg₂ (Comp.caseOpt (e.renameM ξ)) (dropSamplePtC_ren ξ n _ _) (dropSamplePtC_ren (liftRen ξ) s _ _)
  | _, _, _, ξ, .caseSum e l r, _, _ => congrArg₂ (Comp.caseSum (e.renameM ξ)) (dropSamplePtC_ren (liftRen ξ) l _ _) (dropSamplePtC_ren (liftRen ξ) r _ _)
  | _, _, _, ξ, .iter n e b, _, _ => congrArg (Comp.iter n (e.renameM ξ)) (dropSamplePtC_ren (liftRen ξ) b _ _)
  | _, _, _, ξ, .findM K l p, _, _ => congrArg (Comp.findM K (l.renameM ξ)) (dropSamplePtC_ren (liftRen ξ) p _ _)
  | _, _, _, ξ, .anyM K l p, _, _ => congrArg (Comp.anyM K (l.renameM ξ)) (dropSamplePtC_ren (liftRen ξ) p _ _)
  | _, _, _, ξ, .mapM K l f, _, _ => congrArg (Comp.mapM K (l.renameM ξ)) (dropSamplePtC_ren (liftRen ξ) f _ _)
  | _, _, _, ξ, .consumeFirstM K l p mk, _, _ => congrArg (fun p' => Comp.consumeFirstM K (l.renameM ξ) p' (mk.renameM (liftRen ξ))) (dropSamplePtC_ren (liftRen ξ) p _ _)
  | _, _, _, ξ, .foldM K l z f, _, _ => congrArg (Comp.foldM K (l.renameM ξ) (z.renameM ξ)) (dropSamplePtC_ren (liftRen (liftRen ξ)) f _ _)

private theorem reSampC_ren {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      reSampC f (c.renameM ξ) = (reSampC f c).renameM ξ
  | _, _, _, _, .ret _ | _, _, _, _, .query _ _ | _, _, _, _, .sample _ _ => rfl
  | _, _, _, ξ, .bind c k => congrArg₂ Comp.bind (reSampC_ren f ξ c) (reSampC_ren f (liftRen ξ) k)
  | _, _, _, ξ, .ite b c d => congrArg₂ (Comp.ite (b.renameM ξ)) (reSampC_ren f ξ c) (reSampC_ren f ξ d)
  | _, _, _, ξ, .caseOpt e n s => congrArg₂ (Comp.caseOpt (e.renameM ξ)) (reSampC_ren f ξ n) (reSampC_ren f (liftRen ξ) s)
  | _, _, _, ξ, .caseSum e l r => congrArg₂ (Comp.caseSum (e.renameM ξ)) (reSampC_ren f (liftRen ξ) l) (reSampC_ren f (liftRen ξ) r)
  | _, _, _, ξ, .iter n e b => congrArg (Comp.iter n (e.renameM ξ)) (reSampC_ren f (liftRen ξ) b)
  | _, _, _, ξ, .findM K l p => congrArg (Comp.findM K (l.renameM ξ)) (reSampC_ren f (liftRen ξ) p)
  | _, _, _, ξ, .anyM K l p => congrArg (Comp.anyM K (l.renameM ξ)) (reSampC_ren f (liftRen ξ) p)
  | _, _, _, ξ, .mapM K l g => congrArg (Comp.mapM K (l.renameM ξ)) (reSampC_ren f (liftRen ξ) g)
  | _, _, _, ξ, .consumeFirstM K l p mk => congrArg (fun p' => Comp.consumeFirstM K (l.renameM ξ) p' (mk.renameM (liftRen ξ))) (reSampC_ren f (liftRen ξ) p)
  | _, _, _, ξ, .foldM K l z g => congrArg (Comp.foldM K (l.renameM ξ) (z.renameM ξ)) (reSampC_ren f (liftRen (liftRen ξ)) g)

private theorem reDrop_congr {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (f : SampFn (withBaseSmp J)) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp O (withAtomicSmp J) Γ t} (hc : c₁ = c₂)
    (h₁ : noSamp isSamplePt c₁ = true) (h₂ : noSamp isSamplePt c₂ = true) :
    reSampC f (dropSamplePtC c₁ h₁) = reSampC f (dropSamplePtC c₂ h₂) := by subst hc; rfl

private theorem reDrop_ren {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (f : SampFn (withBaseSmp J)) {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O (withAtomicSmp J) Γ t)
    (h : noSamp isSamplePt c = true) (h' : noSamp isSamplePt (c.renameM ξ) = true) :
    reSampC f (dropSamplePtC (c.renameM ξ) h') = (reSampC f (dropSamplePtC c h)).renameM ξ := by
  rw [dropSamplePtC_ren ξ c h h', reSampC_ren f ξ (dropSamplePtC c h)]

section GPostLiftRe

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

local notation "ReI" =>
  reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)

private theorem liftReC_eq_reDrop {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    {rhs : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)) Γ t}
    (heq : liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (inlOpsC (inlOpsC c)) = rhs) :
    liftReC C K Dh encPt encT decT lam I hw0 c =
      reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (dropSamplePtC rhs
          (heq ▸ noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
            (inlOpsC (inlOpsC c)))) := reDrop_congr _ heq _ _

private theorem gp_liftReE_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} (h : ∀ ρ, P ρ → Q ρ (e.eval ρ)) :
    GPost ReI A P (liftReE C K Dh encPt encT decT lam I hw0 e) Q := fun ρ hp y hy => by
  change y ∈ gsupp _ A (wireEval (liftReC C K Dh encPt encT decT lam I hw0 (.ret e)) ρ) at hy
  rw [liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 e hq] at hy
  dsimp only [wireEval] at hy; rw [liftReX_eval] at hy; cases mem_gsupp_pure hy; exact h ρ hp

private theorem gp_eval_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    (he : GPost ReI A P (liftReE C K Dh encPt encT decT lam I hw0 e) Q)
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e) {ρ : Env Γ} (hp : P ρ) : Q ρ (e.eval ρ) := by
  refine he ρ hp (e.eval ρ) ?_
  change (e.eval ρ) ∈ gsupp _ A (wireEval (liftReC C K Dh encPt encT decT lam I hw0 (.ret e)) ρ)
  rw [liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 e hq]
  dsimp only [wireEval]; rw [liftReX_eval]; simp [gsupp]

private theorem gp_liftReE_letE {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ a}
    {body : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a :: Γ) b}
    (he : GPost ReI A P (liftReE C K Dh encPt encT decT lam I hw0 e) Qa)
    (hb : GPost ReI A (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (liftReE C K Dh encPt encT decT lam I hw0 body) (fun ρ' y => Qb (envTl ρ') y)) :
    GPost ReI A P (liftReE C K Dh encPt encT decT lam I hw0 (.letE e body)) Qb := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam (.letE e body)
  · have hqeb := hq; simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hqeb
    exact gp_liftReE_qFree (.letE e body) hq fun ρ hp =>
      gp_eval_qFree hb hqeb.2 (ρ := .cons (e.eval ρ) ρ) ⟨hp, gp_eval_qFree he hqeb.1 hp⟩
  · have hqf := Bool.eq_false_iff.mpr hq
    change GPost ReI A P (liftReC C K Dh encPt encT decT lam I hw0 (.ret (.letE e body))) Qb
    rw [liftReC_eq_reDrop (c := .ret (.letE e body)) (by
      dsimp only [LiftQFree, liftReX, inlOpsE] at hqf
      simp only [inlOpsC, inlOpsE, liftC, liftE, guardQ, hqf, Bool.false_eq_true, ↓reduceIte]; rfl)]
    exact gp_bind he hb

private theorem gp_liftReE_ite {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qc : Env Γ → Bool → Prop} {Q : Env Γ → t.denote → Prop}
    {c : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .bool}
    {a b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    (hc : GPost ReI A P (liftReE C K Dh encPt encT decT lam I hw0 c) Qc)
    (ha : GPost ReI A (fun ρ => P ρ ∧ Qc ρ true) (liftReE C K Dh encPt encT decT lam I hw0 a) Q)
    (hb : GPost ReI A (fun ρ => P ρ ∧ Qc ρ false) (liftReE C K Dh encPt encT decT lam I hw0 b) Q) :
    GPost ReI A P (liftReE C K Dh encPt encT decT lam I hw0 (.ite c a b)) Q := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam (.ite c a b)
  · have hqabc := hq; simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hqabc
    refine gp_liftReE_qFree (.ite c a b) hq fun ρ hp => ?_
    have hcv := gp_eval_qFree hc hqabc.1.1 hp; dsimp only [Expr.eval]; cases hbv : c.eval ρ
    · rw [hbv] at hcv; exact gp_eval_qFree hb hqabc.2 ⟨hp, hcv⟩
    · rw [hbv] at hcv; exact gp_eval_qFree ha hqabc.1.2 ⟨hp, hcv⟩
  · have hqf := Bool.eq_false_iff.mpr hq
    have hsplit : liftReE C K Dh encPt encT decT lam I hw0 (.ite c a b) =
        .bind (liftReE C K Dh encPt encT decT lam I hw0 c)
          (.ite (.var .zero) ((liftReE C K Dh encPt encT decT lam I hw0 a).renameM (fun ⦃_⦄ v => .succ v))
            ((liftReE C K Dh encPt encT decT lam I hw0 b).renameM (fun ⦃_⦄ v => .succ v))) := by
      change liftReC C K Dh encPt encT decT lam I hw0 (.ret (.ite c a b)) = _
      rw [liftReC_eq_reDrop (c := .ret (.ite c a b)) (by
        dsimp only [LiftQFree, liftReX, inlOpsE] at hqf
        simp only [inlOpsC, inlOpsE, liftC, liftE, guardQ, hqf, Bool.false_eq_true, ↓reduceIte]; rfl)]
      exact congrArg₂ Comp.bind rfl (congrArg₂ (Comp.ite (.var .zero))
        (reDrop_ren _ (fun ⦃_⦄ v => .succ v) _ (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (.ret (inlOpsE (inlOpsE a)))) _)
        (reDrop_ren _ (fun ⦃_⦄ v => .succ v) _ (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (.ret (inlOpsE (inlOpsE b)))) _))
    rw [hsplit]
    exact gp_bind hc (gp_ite
      (gp_conseq (gp_wk1 ha) (fun ρ' h => by rcases ρ' with _ | ⟨_, _⟩; exact ⟨h.1.1, h.2 ▸ h.1.2⟩) (fun _ _ _ h => h))
      (gp_conseq (gp_wk1 hb) (fun ρ' h => by rcases ρ' with _ | ⟨_, _⟩; exact ⟨h.1.1, h.2 ▸ h.1.2⟩) (fun _ _ _ h => h)))

private theorem gp_liftReE_caseOpt {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qe : Env Γ → Option a.denote → Prop} {Qa : Env Γ → a.denote → Prop}
    {Q : Env Γ → t.denote → Prop}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt a)}
    {n : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    {s : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a :: Γ) t}
    (he : GPost ReI A P (liftReE C K Dh encPt encT decT lam I hw0 e) Qe)
    (hSome : ∀ ρ x, P ρ → Qe ρ (some x) → Qa ρ x)
    (hn : GPost ReI A (fun ρ => P ρ ∧ Qe ρ none) (liftReE C K Dh encPt encT decT lam I hw0 n) Q)
    (hs : GPost ReI A (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (liftReE C K Dh encPt encT decT lam I hw0 s) (fun ρ' y => Q (envTl ρ') y)) :
    GPost ReI A P (liftReE C K Dh encPt encT decT lam I hw0 (.caseOpt e n s)) Q := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam (.caseOpt e n s)
  · have hqens := hq; simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hqens
    refine gp_liftReE_qFree (.caseOpt e n s) hq fun ρ hp => ?_
    have hev := gp_eval_qFree he hqens.1.1 hp; dsimp only [Expr.eval]; cases hx : e.eval ρ with
    | none => rw [hx] at hev; exact gp_eval_qFree hn hqens.1.2 ⟨hp, hev⟩
    | some x => rw [hx] at hev; exact gp_eval_qFree hs hqens.2 (ρ := .cons x ρ) ⟨hp, hSome ρ x hp hev⟩
  · have hqf := Bool.eq_false_iff.mpr hq
    have hsplit : liftReE C K Dh encPt encT decT lam I hw0 (.caseOpt e n s) =
        .bind (liftReE C K Dh encPt encT decT lam I hw0 e)
          (.caseOpt (.var .zero) ((liftReE C K Dh encPt encT decT lam I hw0 n).renameM (fun ⦃_⦄ v => .succ v))
            ((liftReE C K Dh encPt encT decT lam I hw0 s).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
      change liftReC C K Dh encPt encT decT lam I hw0 (.ret (.caseOpt e n s)) = _
      rw [liftReC_eq_reDrop (c := .ret (.caseOpt e n s)) (by
        dsimp only [LiftQFree, liftReX, inlOpsE] at hqf
        simp only [inlOpsC, inlOpsE, liftC, liftE, guardQ, hqf, Bool.false_eq_true, ↓reduceIte]; rfl)]
      exact congrArg₂ Comp.bind rfl (congrArg₂ (Comp.caseOpt (.var .zero))
        (reDrop_ren _ (fun ⦃_⦄ v => .succ v) _ (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (.ret (inlOpsE (inlOpsE n)))) _)
        (reDrop_ren _ (liftRen (fun ⦃_⦄ v => .succ v)) _ (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (.ret (inlOpsE (inlOpsE s)))) _))
    rw [hsplit]
    exact gp_bind he (gp_caseOpt (Qa := fun ρ' x => Qa (envTl ρ') x)
      (fun ρ' x hp' hx => by rcases ρ' with _ | ⟨_, ρ⟩; exact hSome ρ x hp'.1 (hx ▸ hp'.2))
      (gp_conseq (gp_wk1 hn) (fun ρ' h => by rcases ρ' with _ | ⟨_, _⟩; exact ⟨h.1.1, h.2 ▸ h.1.2⟩) (fun _ _ _ h => h))
      (gp_conseq (gp_liftWk1 hs) (fun _ h => ⟨h.1.1, h.2⟩) (fun _ _ _ h => h)))

private theorem gp_liftReE_pair {Γ : List (Ty (atomicSig ℓ Pt))} {ta tb : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → ta.denote → Prop} {Qb : Env Γ → tb.denote → Prop}
    {a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ta}
    {b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ tb}
    (ha : GPost ReI A P (liftReE C K Dh encPt encT decT lam I hw0 a) Qa)
    (hb : GPost ReI A P (liftReE C K Dh encPt encT decT lam I hw0 b) Qb) :
    GPost ReI A P (liftReE C K Dh encPt encT decT lam I hw0 (.pair a b)) (fun ρ z => Qa ρ z.1 ∧ Qb ρ z.2) := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam (.pair a b)
  · have hqab := hq; simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hqab
    exact gp_liftReE_qFree (.pair a b) hq fun ρ hp => ⟨gp_eval_qFree ha hqab.1 hp, gp_eval_qFree hb hqab.2 hp⟩
  · have hqf := Bool.eq_false_iff.mpr hq
    have hsplit : liftReE C K Dh encPt encT decT lam I hw0 (.pair a b) =
        .bind (liftReE C K Dh encPt encT decT lam I hw0 a)
          (.bind ((liftReE C K Dh encPt encT decT lam I hw0 b).renameM (fun ⦃_⦄ v => .succ v))
            (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
      change liftReC C K Dh encPt encT decT lam I hw0 (.ret (.pair a b)) = _
      rw [liftReC_eq_reDrop (c := .ret (.pair a b)) (by
        dsimp only [LiftQFree, liftReX, inlOpsE] at hqf
        simp only [inlOpsC, inlOpsE, liftC, liftE, guardQ, hqf, Bool.false_eq_true, ↓reduceIte]; rfl)]
      exact congrArg₂ Comp.bind rfl (congrArg₂ Comp.bind
        (reDrop_ren _ (fun ⦃_⦄ v => .succ v) _ (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (.ret (inlOpsE (inlOpsE b)))) _) rfl)
    rw [hsplit]
    exact gp_bind ha (gp_bind (gp_conseq (gp_wk1 hb) (fun _ h => h.1) (fun _ _ _ h => h))
      (gp_ret fun ρ'' h => by rcases ρ'' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨h.1.2, h.2⟩))

private theorem gp_liftReE_some {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → t.denote → Prop}
    {a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    (ha : GPost ReI A P (liftReE C K Dh encPt encT decT lam I hw0 a) Qa) :
    GPost ReI A P (liftReE C K Dh encPt encT decT lam I hw0 (.some a)) (fun ρ y => ∃ x, y = some x ∧ Qa ρ x) := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam a
  · exact gp_liftReE_qFree (.some a) hq fun ρ hp => ⟨a.eval ρ, rfl, gp_eval_qFree ha hq hp⟩
  · have hqf := Bool.eq_false_iff.mpr hq
    change GPost ReI A P (liftReC C K Dh encPt encT decT lam I hw0 (.ret (.some a))) _
    rw [liftReC_eq_reDrop (c := .ret (.some a)) (by
      dsimp only [LiftQFree, liftReX, inlOpsE] at hqf
      simp only [inlOpsC, inlOpsE, liftC, liftE, guardQ, qFree, hqf, Bool.false_eq_true, ↓reduceIte]; rfl)]
    exact gp_bind ha (gp_ret fun ρ' h => by rcases ρ' with _ | ⟨x, _⟩; exact ⟨x, rfl, h.2⟩)

private theorem gp_liftReC_bind {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ a}
    {k : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) b}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    (hc : GPost ReI A P (liftReC C K Dh encPt encT decT lam I hw0 c) Qa)
    (hk : GPost ReI A (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 k) (fun ρ' y => Qb (envTl ρ') y)) :
    GPost ReI A P (liftReC C K Dh encPt encT decT lam I hw0 (.bind c k)) Qb := by
  rw [liftReC_bind]; exact gp_bind hc hk

private theorem gp_liftReC_ite {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qb : Env Γ → Bool → Prop} {Q : Env Γ → t.denote → Prop}
    {b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .bool}
    {c d : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    (hb : GPost ReI A P (liftReE C K Dh encPt encT decT lam I hw0 b) Qb)
    (hc : GPost ReI A (fun ρ => P ρ ∧ Qb ρ true) (liftReC C K Dh encPt encT decT lam I hw0 c) Q)
    (hd : GPost ReI A (fun ρ => P ρ ∧ Qb ρ false) (liftReC C K Dh encPt encT decT lam I hw0 d) Q) :
    GPost ReI A P (liftReC C K Dh encPt encT decT lam I hw0 (.ite b c d)) Q := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam b
  · rw [liftReC_ite_of_qFree C K Dh encPt encT decT lam I hw0 b c d hq]
    exact gp_ite
      (gp_conseq hc (fun ρ ⟨hp, hbv⟩ => ⟨hp, (liftReX_eval C K Dh encPt encT decT lam b ρ ▸ hbv) ▸ gp_eval_qFree hb hq hp⟩) (fun _ _ _ h => h))
      (gp_conseq hd (fun ρ ⟨hp, hbv⟩ => ⟨hp, (liftReX_eval C K Dh encPt encT decT lam b ρ ▸ hbv) ▸ gp_eval_qFree hb hq hp⟩) (fun _ _ _ h => h))
  · have hqf := Bool.eq_false_iff.mpr hq
    have hsplit : liftReC C K Dh encPt encT decT lam I hw0 (.ite b c d) =
        .bind (liftReE C K Dh encPt encT decT lam I hw0 b)
          (.ite (.var .zero) ((liftReC C K Dh encPt encT decT lam I hw0 c).renameM (fun ⦃_⦄ v => .succ v))
            ((liftReC C K Dh encPt encT decT lam I hw0 d).renameM (fun ⦃_⦄ v => .succ v))) := by
      rw [liftReC_eq_reDrop (c := .ite b c d) (by
        simp only [inlOpsC, liftC]; change (if qFree _ (liftReX _ _ _ _ _ _ _ b) then _ else _) = _
        simp only [hqf, Bool.false_eq_true, ↓reduceIte]; rfl)]
      exact congrArg₂ Comp.bind rfl (congrArg₂ (Comp.ite (.var .zero))
        (reDrop_ren _ (fun ⦃_⦄ v => .succ v) _ (noSamplePt_liftC W I _ (inlOpsC (inlOpsC c))) _)
        (reDrop_ren _ (fun ⦃_⦄ v => .succ v) _ (noSamplePt_liftC W I _ (inlOpsC (inlOpsC d))) _))
    rw [hsplit]
    exact gp_bind hb (gp_ite
      (gp_conseq (gp_wk1 hc) (fun ρ' h => by rcases ρ' with _ | ⟨_, _⟩; exact ⟨h.1.1, h.2 ▸ h.1.2⟩) (fun _ _ _ h => h))
      (gp_conseq (gp_wk1 hd) (fun ρ' h => by rcases ρ' with _ | ⟨_, _⟩; exact ⟨h.1.1, h.2 ▸ h.1.2⟩) (fun _ _ _ h => h)))

private theorem gp_liftReC_ite_triv {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop}
    {b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .bool}
    {c d : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    (hc : GPost ReI A P (liftReC C K Dh encPt encT decT lam I hw0 c) Q)
    (hd : GPost ReI A P (liftReC C K Dh encPt encT decT lam I hw0 d) Q) :
    GPost ReI A P (liftReC C K Dh encPt encT decT lam I hw0 (.ite b c d)) Q :=
  gp_liftReC_ite gp_triv (gp_conseq hc (fun _ h => h.1) (fun _ _ _ h => h))
    (gp_conseq hd (fun _ h => h.1) (fun _ _ _ h => h))

private theorem gp_liftReC_caseOpt {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qe : Env Γ → Option a.denote → Prop} {Qa : Env Γ → a.denote → Prop}
    {Q : Env Γ → t.denote → Prop}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt a)}
    {n : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    {s : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) t}
    (he : GPost ReI A P (liftReE C K Dh encPt encT decT lam I hw0 e) Qe)
    (hSome : ∀ ρ x, P ρ → Qe ρ (some x) → Qa ρ x)
    (hn : GPost ReI A (fun ρ => P ρ ∧ Qe ρ none) (liftReC C K Dh encPt encT decT lam I hw0 n) Q)
    (hs : GPost ReI A (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 s) (fun ρ' y => Q (envTl ρ') y)) :
    GPost ReI A P (liftReC C K Dh encPt encT decT lam I hw0 (.caseOpt e n s)) Q := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam e
  · rw [liftReC_caseOpt_of_qFree C K Dh encPt encT decT lam I hw0 e n s hq]
    exact gp_caseOpt (Qa := Qa)
      (fun ρ x hp hx => hSome ρ x hp ((liftReX_eval C K Dh encPt encT decT lam e ρ ▸ hx) ▸ gp_eval_qFree he hq hp))
      (gp_conseq hn (fun ρ ⟨hp, hx⟩ => ⟨hp, (liftReX_eval C K Dh encPt encT decT lam e ρ ▸ hx) ▸ gp_eval_qFree he hq hp⟩) (fun _ _ _ h => h))
      hs
  · have hqf := Bool.eq_false_iff.mpr hq
    have hsplit : liftReC C K Dh encPt encT decT lam I hw0 (.caseOpt e n s) =
        .bind (liftReE C K Dh encPt encT decT lam I hw0 e)
          (.caseOpt (.var .zero) ((liftReC C K Dh encPt encT decT lam I hw0 n).renameM (fun ⦃_⦄ v => .succ v))
            ((liftReC C K Dh encPt encT decT lam I hw0 s).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
      rw [liftReC_eq_reDrop (c := .caseOpt e n s) (by
        simp only [inlOpsC, liftC]; change (if qFree _ (liftReX _ _ _ _ _ _ _ e) then _ else _) = _
        simp only [hqf, Bool.false_eq_true, ↓reduceIte]; rfl)]
      exact congrArg₂ Comp.bind rfl (congrArg₂ (Comp.caseOpt (.var .zero))
        (reDrop_ren _ (fun ⦃_⦄ v => .succ v) _ (noSamplePt_liftC W I _ (inlOpsC (inlOpsC n))) _)
        (reDrop_ren _ (liftRen (fun ⦃_⦄ v => .succ v)) _ (noSamplePt_liftC W I _ (inlOpsC (inlOpsC s))) _))
    rw [hsplit]
    exact gp_bind he (gp_caseOpt (Qa := fun ρ' x => Qa (envTl ρ') x)
      (fun ρ' x hp' hx => by rcases ρ' with _ | ⟨_, ρ⟩; exact hSome ρ x hp'.1 (hx ▸ hp'.2))
      (gp_conseq (gp_wk1 hn) (fun ρ' h => by rcases ρ' with _ | ⟨_, _⟩; exact ⟨h.1.1, h.2 ▸ h.1.2⟩) (fun _ _ _ h => h))
      (gp_conseq (gp_liftWk1 hs) (fun _ h => ⟨h.1.1, h.2⟩) (fun _ _ _ h => h)))

private theorem gp_liftReC_caseOpt_triv {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt a)}
    {n : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    {s : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) t}
    (hn : GPost ReI A P (liftReC C K Dh encPt encT decT lam I hw0 n) Q)
    (hs : GPost ReI A (fun ρ' => P (envTl ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 s) (fun ρ' y => Q (envTl ρ') y)) :
    GPost ReI A P (liftReC C K Dh encPt encT decT lam I hw0 (.caseOpt e n s)) Q :=
  gp_liftReC_caseOpt (Qe := fun _ _ => True) (Qa := fun _ _ => True) gp_triv (fun _ _ _ _ => trivial)
    (gp_conseq hn (fun _ h => h.1) (fun _ _ _ h => h)) (gp_conseq hs (fun _ h => h.1) (fun _ _ _ h => h))

private theorem gp_liftReC_caseOpt_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → t.denote → Prop}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt a)}
    {n : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    {s : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) t}
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    (hSome : ∀ ρ x, P ρ → e.eval ρ = some x → Qa ρ x)
    (hn : GPost ReI A (fun ρ => P ρ ∧ e.eval ρ = none) (liftReC C K Dh encPt encT decT lam I hw0 n) Q)
    (hs : GPost ReI A (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 s) (fun ρ' y => Q (envTl ρ') y)) :
    GPost ReI A P (liftReC C K Dh encPt encT decT lam I hw0 (.caseOpt e n s)) Q :=
  gp_liftReC_caseOpt (gp_liftReE_qFree e hq fun _ _ => rfl) (fun ρ x hp hx => hSome ρ x hp hx) hn hs

private theorem gp_liftReC_caseOpt2_v0 {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → t.denote → Prop}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt (.opt a))}
    {n1 : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    {n2 : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (.opt a :: Γ) t}
    {s2 : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: .opt a :: Γ) t}
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    (hSome2 : ∀ ρ x, P ρ → e.eval ρ = some (some x) → Qa ρ x)
    (hn1 : GPost ReI A P (liftReC C K Dh encPt encT decT lam I hw0 n1) Q)
    (hn2 : GPost ReI A (fun ρ' => P (envTl ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 n2) (fun ρ' y => Q (envTl ρ') y))
    (hs2 : GPost ReI A (fun ρ'' => P (envTl (envTl ρ'')) ∧ Qa (envTl (envTl ρ'')) (envHd ρ''))
      (liftReC C K Dh encPt encT decT lam I hw0 s2) (fun ρ'' y => Q (envTl (envTl ρ'')) y)) :
    GPost ReI A P (liftReC C K Dh encPt encT decT lam I hw0
      (.caseOpt e n1 (.caseOpt (.var .zero) n2 s2))) Q :=
  gp_liftReC_caseOpt_qFree (Qa := fun ρ o => ∀ x, o = some x → Qa ρ x) hq
    (fun ρ o hp ho x hx => hSome2 ρ x hp (ho.trans (congrArg some hx)))
    (gp_conseq hn1 (fun _ h => h.1) (fun _ _ _ h => h))
    (gp_liftReC_caseOpt_qFree (Qa := fun ρ' x => Qa (envTl ρ') x) rfl
      (fun ρ' x hp' hx => by rcases ρ' with _ | ⟨_, _⟩; exact hp'.2 x hx)
      (gp_conseq hn2 (fun _ h => h.1.1) (fun _ _ _ h => h))
      (gp_conseq hs2 (fun _ h => ⟨h.1.1, h.2⟩) (fun _ _ _ h => h)))

private theorem gp_liftReC_caseSum_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.sum a b)}
    {l : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) t}
    {r : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (b :: Γ) t}
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    (hl : GPost ReI A (fun ρ' => P (envTl ρ')) (liftReC C K Dh encPt encT decT lam I hw0 l) (fun ρ' z => Q (envTl ρ') z))
    (hr : GPost ReI A (fun ρ' => P (envTl ρ')) (liftReC C K Dh encPt encT decT lam I hw0 r) (fun ρ' z => Q (envTl ρ') z)) :
    GPost ReI A P (liftReC C K Dh encPt encT decT lam I hw0 (.caseSum e l r)) Q := by
  rw [liftReC_caseSum_of_qFree C K Dh encPt encT decT lam I hw0 e l r hq]
  exact gp_caseSum hl hr

end GPostLiftRe

/-! ## §3. Pure `ExtEpochVp` / `ExtEpochEs` & `compilePureAuxExpr` `.1` Lemmas -/

private theorem extEpochVp_vpMk_tset {i t0 : ℕ} {Pt : Type} {idB : Bool} {σ' : BitVec 256}
    {vS : Option (Option FsSS)} {vR : ℕ → Option (Option FsRS)}
    {γ' : FsΓ Pt} {tc : Option Pt} {rsv : Option FsRS}
    (hv : ∀ ep, vR ep = some none → ep = i) (hr : rsv = none → t0 = i) :
    ExtEpochVp i
      (idB, σ', vS, (fun ep => if ep = t0 then some rsv else vR ep), γ', tc, t0) := by
  intro ep hep; dsimp only at hep
  by_cases h : ep = t0
  · subst h; simp only [↓reduceIte, Option.some.injEq] at hep; exact hr hep
  · simp only [h, ↓reduceIte] at hep; exact hv ep hep

private theorem pSet_extEpoch {i : ℕ} {Pt : Type} {p : Bool} {vA vB st' : FsVp 0 Pt}
    (hAB : ExtEpochVp i vA ∧ ExtEpochVp i vB) (hst : ExtEpochVp i st') :
    let pair' := if p = true then (vA, st') else (st', vB)
    ExtEpochVp i pair'.1 ∧ ExtEpochVp i pair'.2 := by
  cases p; exact ⟨hst, hAB.2⟩; exact ⟨hAB.1, hst⟩

private theorem pGet_extEpoch {i : ℕ} {Pt : Type} {p : Bool} {vA vB : FsVp 0 Pt}
    (hAB : ExtEpochVp i vA ∧ ExtEpochVp i vB) :
    ExtEpochVp i (if p = true then vB else vA) := by
  cases p; exact hAB.1; exact hAB.2

section AbstractCgsFst

variable {KC Γc CCoins T I_s KR RSt K_s SS RS M_m E : Type}
  {S₂ : Sig} {O₁ : Ops (CryptoGames.CKA.ckaSig KC Γc CCoins T I_s KR RSt K_s SS RS M_m E)}
  {O₂ : Ops S₂} {ι : Type} {W : OracleSpec ι}
  {I₁ : Iface (CryptoGames.CKA.ckaSig KC Γc CCoins T I_s KR RSt K_s SS RS M_m E) W}
  {I₂ : Iface S₂ W} {auxT : Ty S₂}
  {M : PureAuxBundle (CryptoGames.CKA.ckaSig KC Γc CCoins T I_s KR RSt K_s SS RS M_m E)
    S₂ O₁ O₂ I₁ I₂ auxT}
  {vpT : Ty (CryptoGames.CKA.ckaSig KC Γc CCoins T I_s KR RSt K_s SS RS M_m E)}

private theorem cEpMgmtE_eval_fst {Δ qep : ℕ}
    {Γ : List (Ty (CryptoGames.CKA.ckaSig KC Γc CCoins T I_s KR RSt K_s SS RS M_m E))}
    (s : Expr O₁ Γ (cGsTy vpT)) (p bad : Expr O₁ Γ .bool)
    (ρ : Env (mapCtx M.fSort auxT Γ)) {g' : (mapTy M.fSort (cGsTy vpT)).denote}
    (hg : (compilePureAuxExpr M (cEpMgmtE Δ qep s p bad)).eval ρ = some g') :
    g'.1 = ((compilePureAuxExpr M s).eval ρ).1 := by
  have hlet : ∀ {Γ' a b} (e : Expr O₁ Γ' a) (body : Expr O₁ (a :: Γ') b) (ρ' : Env (mapCtx M.fSort auxT Γ')),
      (compilePureAuxExpr M (.letE e body)).eval ρ' =
        (compilePureAuxExpr M body).eval (.cons ((compilePureAuxExpr M e).eval ρ') ρ') := fun _ _ _ => rfl
  have hite : ∀ {Γ' a} (c : Expr O₁ Γ' .bool) (t e : Expr O₁ Γ' a) (ρ' : Env (mapCtx M.fSort auxT Γ')),
      (compilePureAuxExpr M (.ite c t e)).eval ρ' =
        if (compilePureAuxExpr M c).eval ρ' then (compilePureAuxExpr M t).eval ρ'
        else (compilePureAuxExpr M e).eval ρ' := fun _ _ _ _ => rfl
  have hsome : ∀ {Γ' a} (e : Expr O₁ Γ' a) (ρ' : Env (mapCtx M.fSort auxT Γ')),
      (compilePureAuxExpr M (.some e)).eval ρ' = some ((compilePureAuxExpr M e).eval ρ') := fun _ _ => rfl
  have hnone : ∀ {Γ' a} (ρ' : Env (mapCtx M.fSort auxT Γ')),
      (compilePureAuxExpr M (.none : Expr O₁ Γ' (.opt a))).eval ρ' = none := fun _ => rfl
  unfold cEpMgmtE at hg
  rw [hlet, hite] at hg; split at hg
  · rw [hite] at hg; split at hg
    · rw [hnone] at hg; cases hg
    · rw [hlet, hsome] at hg; injection hg with hg; subst hg
      change ((compilePureAuxExpr M (.ite _ (cLeakE _ _) _)).eval _).1 = _
      rw [hite]; split <;> rfl
  · rw [hite] at hg; split at hg
    · rw [hnone] at hg; cases hg
    · rw [hsome] at hg; injection hg with hg; subst hg; rfl

private theorem cGsMk_eval_fst
    {Γ : List (Ty (CryptoGames.CKA.ckaSig KC Γc CCoins T I_s KR RSt K_s SS RS M_m E))}
    (st : Expr O₁ Γ (.prod vpT vpT)) (b win : Expr O₁ Γ .bool)
    (ep idx : Expr O₁ Γ (.prod .nat .nat)) (tL : Expr O₁ Γ (.opt .nat))
    (tr : Expr O₁ Γ (.list cRecTy)) (ch : Expr O₁ Γ (.list posTy))
    (co : Expr O₁ Γ (.prod (.tbl (.tbl .bool)) (.tbl (.tbl .bool))))
    (ma : Expr O₁ Γ (.prod (.tbl .nat) (.tbl .nat)))
    (lk : Expr O₁ Γ (.list .nat)) (cr : Expr O₁ Γ (.list (.prod .bool .nat)))
    (ρ : Env (mapCtx M.fSort auxT Γ)) :
    ((compilePureAuxExpr M (cGsMk st b win ep idx tL tr ch co ma lk cr)).eval ρ).1 =
      (compilePureAuxExpr M st).eval ρ := rfl

private theorem cLeakE_eval_fst
    {Γ : List (Ty (CryptoGames.CKA.ckaSig KC Γc CCoins T I_s KR RSt K_s SS RS M_m E))}
    (s : Expr O₁ Γ (cGsTy vpT)) (ep : Expr O₁ Γ .nat) (ρ : Env (mapCtx M.fSort auxT Γ)) :
    ((compilePureAuxExpr M (cLeakE s ep)).eval ρ).1 = ((compilePureAuxExpr M s).eval ρ).1 := by
  have hlet : ∀ {Γ' a b} (e : Expr O₁ Γ' a) (body : Expr O₁ (a :: Γ') b)
      (ρ' : Env (mapCtx M.fSort auxT Γ')),
      (compilePureAuxExpr M (.letE e body)).eval ρ' =
        (compilePureAuxExpr M body).eval (.cons ((compilePureAuxExpr M e).eval ρ') ρ') := fun _ _ _ => rfl
  unfold cLeakE
  rw [hlet, cGsMk_eval_fst]; rfl

private theorem cAcceptE_eval_fst {L : ℕ}
    {Γ : List (Ty (CryptoGames.CKA.ckaSig KC Γc CCoins T I_s KR RSt K_s SS RS M_m E))}
    (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (st' : Expr O₁ Γ vpT) (pos : Expr O₁ Γ posTy)
    (ρ : Env (mapCtx M.fSort auxT Γ)) :
    ((compilePureAuxExpr M (cAcceptE L s p st' pos)).eval ρ).1 =
      if (compilePureAuxExpr M p).eval ρ = true then
        (((compilePureAuxExpr M s).eval ρ).1.1, (compilePureAuxExpr M st').eval ρ)
      else ((compilePureAuxExpr M st').eval ρ, ((compilePureAuxExpr M s).eval ρ).1.2) := by
  unfold cAcceptE cDeleteE; rfl

private theorem cAfterCorrE_eval_fst {L : ℕ}
    {Γ : List (Ty (CryptoGames.CKA.ckaSig KC Γc CCoins T I_s KR RSt K_s SS RS M_m E))}
    (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (ρ : Env (mapCtx M.fSort auxT Γ)) :
    ((compilePureAuxExpr M (cAfterCorrE L s p)).eval ρ).1 = ((compilePureAuxExpr M s).eval ρ).1 := by
  have hlet : ∀ {Γ' a b} (e : Expr O₁ Γ' a) (body : Expr O₁ (a :: Γ') b)
      (ρ' : Env (mapCtx M.fSort auxT Γ')),
      (compilePureAuxExpr M (.letE e body)).eval ρ' =
        (compilePureAuxExpr M body).eval (.cons ((compilePureAuxExpr M e).eval ρ') ρ') := fun _ _ _ => rfl
  unfold cAfterCorrE
  rw [hlet, cGsMk_eval_fst]
  change ((compilePureAuxExpr M (cLeakE _ _)).eval _).1 = _
  exact (cLeakE_eval_fst _ _ _).trans ((cGsMk_eval_fst _ _ _ _ _ _ _ _ _ _ _ _ _).trans rfl)

private theorem cRecordE_eval_fst {L Δ : ℕ}
    {Γ : List (Ty (CryptoGames.CKA.ckaSig KC Γc CCoins T I_s KR RSt K_s SS RS M_m E))}
    (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (st' : Expr O₁ Γ vpT)
    (r : Expr O₁ Γ cRecTy) (isChall : Expr O₁ Γ .bool) (ρ : Env (mapCtx M.fSort auxT Γ)) :
    ((compilePureAuxExpr M (cRecordE L Δ s p st' r isChall)).eval ρ).1 =
      if (compilePureAuxExpr M p).eval ρ = true then
        (((compilePureAuxExpr M s).eval ρ).1.1, (compilePureAuxExpr M st').eval ρ)
      else ((compilePureAuxExpr M st').eval ρ, ((compilePureAuxExpr M s).eval ρ).1.2) := by
  unfold cRecordE; rfl

private theorem cGsSetStP_eval_fst
    {Γ : List (Ty (CryptoGames.CKA.ckaSig KC Γc CCoins T I_s KR RSt K_s SS RS M_m E))}
    (s : Expr O₁ Γ (cGsTy vpT)) (p : Expr O₁ Γ .bool) (st' : Expr O₁ Γ vpT)
    (ρ : Env (mapCtx M.fSort auxT Γ)) :
    ((compilePureAuxExpr M (cGsSetStP s p st')).eval ρ).1 =
      if (compilePureAuxExpr M p).eval ρ = true then
        (((compilePureAuxExpr M s).eval ρ).1.1, (compilePureAuxExpr M st').eval ρ)
      else ((compilePureAuxExpr M st').eval ρ, ((compilePureAuxExpr M s).eval ρ).1.2) := by
  unfold cGsSetStP; rfl

private theorem cGsSetWin_eval_fst
    {Γ : List (Ty (CryptoGames.CKA.ckaSig KC Γc CCoins T I_s KR RSt K_s SS RS M_m E))}
    (s : Expr O₁ Γ (cGsTy vpT)) (wE : Expr O₁ Γ .bool) (ρ : Env (mapCtx M.fSort auxT Γ)) :
    ((compilePureAuxExpr M (cGsSetWin s wE)).eval ρ).1 = ((compilePureAuxExpr M s).eval ρ).1 := rfl

end AbstractCgsFst

/-! ## §4. `GPost` Preservation for FS Hooks, Subroutines, & `SM/Engine` Handlers -/

section FsExtEpochProofs

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
  {idOf : Party → IdentityKey} {lam : Pt} {B0 : ℕ} {hw0 : 0 < w}
  {A : AnsPred (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)}

local notation "OO" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation "II" =>
  fsaeadHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))
local notation "MB" => fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
local notation:max "FsEnv" G:arg =>
  Env (mapCtx (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) G)
local notation:max "gpE" P:arg e:arg Q:arg =>
  GPost (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0) A P
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr MB e)) Q
local notation:max "gpC" P:arg c:arg Q:arg =>
  GPost (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0) A P
    (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxComp MB c)) Q

set_option linter.unusedSectionVars false in
private theorem lqf {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ' t') (hno : exprHasNoOps e = true) :
    LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam e :=
  liftQFree_of_hasNoOps (W := FsG Pt ℓ) C K Dh encPt encT decT lam e hno

private theorem gNoOp {Γ : List (Ty (FsSig ℓ Pt))} {t : Ty (FsSig ℓ Pt)}
    {P : FsEnv Γ → Prop} {Q : FsEnv Γ → (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) t).denote → Prop}
    (e : Expr OO Γ t) (hno : exprHasNoOps e = true)
    (hpost : ∀ ρ, P ρ → Q ρ ((compilePureAuxExpr MB e).eval ρ)) : gpE P e Q :=
  gp_liftReE_qFree (compilePureAuxExpr MB e) (lqf _ (compilePureAuxExpr_hasNoOps MB e hno)) hpost

private theorem gRet {Γ : List (Ty (FsSig ℓ Pt))} {t : Ty (FsSig ℓ Pt)}
    {P : FsEnv Γ → Prop} {Q : FsEnv Γ → (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) t).denote → Prop}
    (e : Expr OO Γ t) (hno : exprHasNoOps e = true)
    (hpost : ∀ ρ, P ρ → Q ρ ((compilePureAuxExpr MB e).eval ρ)) : gpC P (.ret e) Q :=
  gNoOp e hno hpost

private theorem gLet {Γ : List (Ty (FsSig ℓ Pt))} {a b : Ty (FsSig ℓ Pt)}
    {P : FsEnv Γ → Prop} (e : Expr OO Γ a)
    (Qa : FsEnv Γ → (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) a).denote → Prop)
    {Qb : FsEnv Γ → (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) b).denote → Prop}
    {k : Comp OO II (a :: Γ) b} (hno : exprHasNoOps e = true)
    (he : ∀ ρ, P ρ → Qa ρ ((compilePureAuxExpr MB e).eval ρ))
    (hk : gpC (fun ρ' : FsEnv (a :: Γ) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) k
      (fun ρ' y => Qb (envTl ρ') y)) : gpC P (.bind (.ret e) k) Qb :=
  gp_liftReC_bind (gNoOp e hno he) hk

private theorem gBind {Γ : List (Ty (FsSig ℓ Pt))} {a b : Ty (FsSig ℓ Pt)}
    {P : FsEnv Γ → Prop}
    {Qa : FsEnv Γ → (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) a).denote → Prop}
    {Qb : FsEnv Γ → (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) b).denote → Prop}
    {c : Comp OO II Γ a} {k : Comp OO II (a :: Γ) b}
    (hc : gpC P c Qa)
    (hk : gpC (fun ρ' : FsEnv (a :: Γ) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) k
      (fun ρ' y => Qb (envTl ρ') y)) : gpC P (.bind c k) Qb :=
  gp_liftReC_bind hc hk

private theorem gLetE {Γ : List (Ty (FsSig ℓ Pt))} {a b : Ty (FsSig ℓ Pt)}
    {P : FsEnv Γ → Prop}
    {Qa : FsEnv Γ → (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) a).denote → Prop}
    {Qb : FsEnv Γ → (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) b).denote → Prop}
    {e : Expr OO Γ a} {body : Expr OO (a :: Γ) b}
    (he : gpE P e Qa)
    (hb : gpE (fun ρ' : FsEnv (a :: Γ) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) body
      (fun ρ' y => Qb (envTl ρ') y)) : gpE P (.letE e body) Qb :=
  gp_liftReE_letE he hb

private theorem gIteTriv {Γ : List (Ty (FsSig ℓ Pt))} {t : Ty (FsSig ℓ Pt)}
    {P : FsEnv Γ → Prop} {Q : FsEnv Γ → (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) t).denote → Prop}
    {b : Expr OO Γ .bool} {c d : Comp OO II Γ t}
    (hc : gpC P c Q) (hd : gpC P d Q) : gpC P (.ite b c d) Q :=
  gp_liftReC_ite_triv hc hd

private theorem gIteC {Γ : List (Ty (FsSig ℓ Pt))} {t : Ty (FsSig ℓ Pt)}
    {P : FsEnv Γ → Prop} {Qb : FsEnv Γ → Bool → Prop}
    {Q : FsEnv Γ → (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) t).denote → Prop}
    {b : Expr OO Γ .bool} {c d : Comp OO II Γ t}
    (hb : gpE P b Qb)
    (hc : gpC (fun ρ => P ρ ∧ Qb ρ true) c Q)
    (hd : gpC (fun ρ => P ρ ∧ Qb ρ false) d Q) : gpC P (.ite b c d) Q :=
  gp_liftReC_ite hb hc hd

private theorem gOptTriv {Γ : List (Ty (FsSig ℓ Pt))} {a t : Ty (FsSig ℓ Pt)}
    {P : FsEnv Γ → Prop} {Q : FsEnv Γ → (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) t).denote → Prop}
    {e : Expr OO Γ (.opt a)} {cn : Comp OO II Γ t} {cs : Comp OO II (a :: Γ) t}
    (hn : gpC P cn Q)
    (hs : gpC (fun ρ' : FsEnv (a :: Γ) => P (envTl ρ')) cs (fun ρ' y => Q (envTl ρ') y)) :
    gpC P (.caseOpt e cn cs) Q :=
  gp_liftReC_caseOpt_triv hn hs

private theorem gOptC {Γ : List (Ty (FsSig ℓ Pt))} {a t : Ty (FsSig ℓ Pt)}
    {P : FsEnv Γ → Prop}
    {Qe : FsEnv Γ → Option (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) a).denote → Prop}
    {Qa : FsEnv Γ → (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) a).denote → Prop}
    {Q : FsEnv Γ → (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) t).denote → Prop}
    {e : Expr OO Γ (.opt a)} {cn : Comp OO II Γ t} {cs : Comp OO II (a :: Γ) t}
    (he : gpE P e Qe) (hSome : ∀ ρ x, P ρ → Qe ρ (some x) → Qa ρ x)
    (hn : gpC (fun ρ => P ρ ∧ Qe ρ none) cn Q)
    (hs : gpC (fun ρ' : FsEnv (a :: Γ) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) cs
      (fun ρ' y => Q (envTl ρ') y)) : gpC P (.caseOpt e cn cs) Q :=
  gp_liftReC_caseOpt he hSome hn hs

private theorem gPairE {Γ : List (Ty (FsSig ℓ Pt))} {ta tb : Ty (FsSig ℓ Pt)}
    {P : FsEnv Γ → Prop}
    {Qa : FsEnv Γ → (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) ta).denote → Prop}
    {Qb : FsEnv Γ → (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) tb).denote → Prop}
    {a : Expr OO Γ ta} {b : Expr OO Γ tb}
    (ha : gpE P a Qa) (hb : gpE P b Qb) : gpE P (.pair a b) (fun ρ z => Qa ρ z.1 ∧ Qb ρ z.2) :=
  gp_liftReE_pair ha hb

private theorem gSomeE {Γ : List (Ty (FsSig ℓ Pt))} {t : Ty (FsSig ℓ Pt)}
    {P : FsEnv Γ → Prop} {Qa : FsEnv Γ → (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) t).denote → Prop}
    {a : Expr OO Γ t} (ha : gpE P a Qa) : gpE P (.some a) (fun ρ y => ∃ x, y = some x ∧ Qa ρ x) :=
  gp_liftReE_some ha

private theorem gIteE {Γ : List (Ty (FsSig ℓ Pt))} {t : Ty (FsSig ℓ Pt)}
    {P : FsEnv Γ → Prop} {Qc : FsEnv Γ → Bool → Prop}
    {Q : FsEnv Γ → (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) t).denote → Prop}
    {c : Expr OO Γ .bool} {a b : Expr OO Γ t}
    (hc : gpE P c Qc)
    (ha : gpE (fun ρ => P ρ ∧ Qc ρ true) a Q)
    (hb : gpE (fun ρ => P ρ ∧ Qc ρ false) b Q) : gpE P (.ite c a b) Q :=
  gp_liftReE_ite hc ha hb

private theorem gOptE {Γ : List (Ty (FsSig ℓ Pt))} {a t : Ty (FsSig ℓ Pt)}
    {P : FsEnv Γ → Prop}
    {Qe : FsEnv Γ → Option (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) a).denote → Prop}
    {Qa : FsEnv Γ → (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) a).denote → Prop}
    {Q : FsEnv Γ → (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) t).denote → Prop}
    {e : Expr OO Γ (.opt a)} {n : Expr OO Γ t} {s : Expr OO (a :: Γ) t}
    (he : gpE P e Qe) (hSome : ∀ ρ x, P ρ → Qe ρ (some x) → Qa ρ x)
    (hn : gpE (fun ρ => P ρ ∧ Qe ρ none) n Q)
    (hs : gpE (fun ρ' : FsEnv (a :: Γ) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) s
      (fun ρ' y => Q (envTl ρ') y)) : gpE P (.caseOpt e n s) Q :=
  gp_liftReE_caseOpt he hSome hn hs

private theorem gOpt {Γ : List (Ty (FsSig ℓ Pt))} {a t : Ty (FsSig ℓ Pt)}
    {P : FsEnv Γ → Prop} {Qa : FsEnv Γ → (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) a).denote → Prop}
    {Q : FsEnv Γ → (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) t).denote → Prop}
    {e : Expr OO Γ (.opt a)} {cn : Comp OO II Γ t} {cs : Comp OO II (a :: Γ) t}
    (hno : exprHasNoOps e = true)
    (hSome : ∀ ρ x, P ρ → (compilePureAuxExpr MB e).eval ρ = some x → Qa ρ x)
    (hn : gpC (fun ρ => P ρ ∧ (compilePureAuxExpr MB e).eval ρ = none) cn Q)
    (hs : gpC (fun ρ' : FsEnv (a :: Γ) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) cs
      (fun ρ' y => Q (envTl ρ') y)) : gpC P (.caseOpt e cn cs) Q :=
  gp_liftReC_caseOpt_qFree (lqf _ (compilePureAuxExpr_hasNoOps MB e hno)) hSome hn hs

private theorem gOpt2 {Γ : List (Ty (FsSig ℓ Pt))} {a t : Ty (FsSig ℓ Pt)}
    {P : FsEnv Γ → Prop} {Qa : FsEnv Γ → (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) a).denote → Prop}
    {Q : FsEnv Γ → (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) t).denote → Prop}
    {e : Expr OO Γ (.opt (.opt a))}
    {n1 : Comp OO II Γ t} {n2 : Comp OO II (.opt a :: Γ) t} {s2 : Comp OO II (a :: .opt a :: Γ) t}
    (hno : exprHasNoOps e = true)
    (hSome2 : ∀ ρ x, P ρ → (compilePureAuxExpr MB e).eval ρ = some (some x) → Qa ρ x)
    (hn1 : gpC P n1 Q)
    (hn2 : gpC (fun ρ' : FsEnv (.opt a :: Γ) => P (envTl ρ')) n2 (fun ρ' y => Q (envTl ρ') y))
    (hs2 : gpC (fun ρ'' : FsEnv (a :: .opt a :: Γ) =>
      P (envTl (envTl ρ'')) ∧ Qa (envTl (envTl ρ'')) (envHd ρ'')) s2
      (fun ρ'' y => Q (envTl (envTl ρ'')) y)) :
    gpC P (.caseOpt e n1 (.caseOpt (.var .zero) n2 s2)) Q :=
  gp_liftReC_caseOpt2_v0 (lqf _ (compilePureAuxExpr_hasNoOps MB e hno)) hSome2 hn1 hn2 hs2

private theorem gSum {Γ : List (Ty (FsSig ℓ Pt))} {a b t : Ty (FsSig ℓ Pt)}
    {P : FsEnv Γ → Prop} {Q : FsEnv Γ → (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) t).denote → Prop}
    (e : Expr OO Γ (.sum a b)) {cl : Comp OO II (a :: Γ) t} {cr : Comp OO II (b :: Γ) t}
    (hno : exprHasNoOps e = true)
    (hl : gpC (fun ρ' : FsEnv (a :: Γ) => P (envTl ρ')) cl (fun ρ' z => Q (envTl ρ') z))
    (hr : gpC (fun ρ' : FsEnv (b :: Γ) => P (envTl ρ')) cr (fun ρ' z => Q (envTl ρ') z)) :
    gpC P (.caseSum e cl cr) Q :=
  gp_liftReC_caseSum_qFree (lqf _ (compilePureAuxExpr_hasNoOps MB e hno)) hl hr

set_option linter.unusedSectionVars false in
private theorem extEpochVp_vpSetVR_tset {Γ : List (Ty (FsSig ℓ Pt))}
    (s : Expr OO Γ (FsVpSrcTy ℓ Pt)) (epE : Expr OO Γ .nat)
    (valE : Expr OO Γ (.opt (.base CKASort.rs))) (ρ : FsEnv Γ) {i : ℕ}
    (hs : ExtEpochVp i ((compilePureAuxExpr MB s).eval ρ))
    (hval : (compilePureAuxExpr MB valE).eval ρ = none → (compilePureAuxExpr MB epE).eval ρ = i) :
    ExtEpochVp i ((compilePureAuxExpr MB (vpSetVR s (.tset (vpVR s) epE (.some valE)))).eval ρ) := by
  intro ep hep
  change (if ep = (compilePureAuxExpr MB epE).eval ρ then
      some ((compilePureAuxExpr MB valE).eval ρ)
    else ((compilePureAuxExpr MB s).eval ρ).2.2.2.1 ep) = some none at hep
  by_cases h : ep = (compilePureAuxExpr MB epE).eval ρ
  · subst h; simp only [↓reduceIte, Option.some.injEq] at hep; exact hval hep
  · simp only [h, ↓reduceIte] at hep; exact hs ep hep

set_option linter.unusedSectionVars false in
private theorem pair_esMk_extEpoch {Γ : List (Ty (FsSig ℓ Pt))} {ta : Ty (FsSig ℓ Pt)}
    (ans : Expr OO Γ ta) (g : Expr OO Γ (cGsTy (FsVpSrcTy ℓ Pt)))
    (h : Expr OO Γ (FsHsSrcTy ℓ Pt)) (ab : Expr OO Γ .bool) (ρ : FsEnv Γ) (i : ℕ)
    (hg : ExtEpochVp i ((compilePureAuxExpr MB g).eval ρ).1.1 ∧
          ExtEpochVp i ((compilePureAuxExpr MB g).eval ρ).1.2) :
    ExtEpochEs i ((compilePureAuxExpr MB (.pair ans (esMk g h ab))).eval ρ).2 := hg

set_option linter.unusedSectionVars false in
private theorem pair_some_fst_eval {Γ : List (Ty (FsSig ℓ Pt))} {a b : Ty (FsSig ℓ Pt)}
    (x : Expr OO Γ a) (y : Expr OO Γ b) (ρ : FsEnv Γ) :
    ((compilePureAuxExpr MB (.pair (.some x) y)).eval ρ).1 =
      some ((compilePureAuxExpr MB x).eval ρ) := rfl

set_option linter.unusedSectionVars false in
private theorem ite_cGsSetWin_eval_fst {Γ : List (Ty (FsSig ℓ Pt))}
    (c : Expr OO Γ .bool) (s : Expr OO Γ (cGsTy (FsVpSrcTy ℓ Pt))) (wE : Expr OO Γ .bool)
    (ρ : FsEnv Γ) :
    ((compilePureAuxExpr MB (.ite c (cGsSetWin s wE) s)).eval ρ).1 =
      ((compilePureAuxExpr MB s).eval ρ).1 := by
  change (if _ then (compilePureAuxExpr MB (cGsSetWin s wE)).eval ρ
          else (compilePureAuxExpr MB s).eval ρ).1 = _
  split
  · exact cGsSetWin_eval_fst (M := MB) s wE ρ
  · rfl

private theorem pair_esSetG_ite_setWin_gp {Γ : List (Ty (FsSig ℓ Pt))}
    {ta : Ty (FsSig ℓ Pt)} {P : FsEnv Γ → Prop}
    (ans : Expr OO Γ ta) (es : Expr OO Γ (FsEsSrcTy ℓ Pt))
    (cond : Expr OO Γ .bool) (g : Expr OO Γ (cGsTy (FsVpSrcTy ℓ Pt))) (i : ℕ)
    (hg : exprHasNoOps g = true)
    (hP : ∀ ρ, P ρ → ExtEpochVp i ((compilePureAuxExpr MB g).eval ρ).1.1 ∧
                     ExtEpochVp i ((compilePureAuxExpr MB g).eval ρ).1.2) :
    gpC P (.ret (.pair ans (esSetG es (.ite cond (cGsSetWin g (.bool true)) g))))
      (fun _ y => ExtEpochEs i y.2) :=
  gp_conseq
    (gPairE gp_triv
      (gLetE
        (gPairE gp_triv
          (gIteE (Q := fun _ (x : FsCGs ℓ Pt) => ExtEpochVp i x.1.1 ∧ ExtEpochVp i x.1.2) gp_triv
            (gNoOp (cGsSetWin g (.bool true))
              (by simp only [cGsSetWin, cGsMk, cGsSt, cGsB, cGsEpoch, cGsIdx, cGsTL, cGsTrans,
                    cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, Expr.v0, exprHasNoOps,
                    hg, Bool.and_self])
              fun ρ hp => hP ρ hp.1)
            (gNoOp g hg fun ρ hp => hP ρ hp.1)))
        (gNoOp _ rfl fun ρ' hp' => by rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; exact hp'.2.2)))
    (fun _ h => h) (fun _ _ _ h => h.2)

/-! ### Hook `GPost` Certificates (`fsStartRecvC`, `fsFsRecvC`, `fsCommitC`) -/

private theorem fsStartRecvC_priv_extEpoch_gp (L : ℕ) (tL : Option ℕ) (i j : ℕ)
    {Γ : List (Ty (FsSig ℓ Pt))} {P : FsEnv Γ → Prop} {Qt : FsEnv Γ → ℕ → Prop}
    {hE : Expr OO Γ (FsHsSrcTy ℓ Pt)} {ctxE : Expr OO Γ (cGsTy (FsVpSrcTy ℓ Pt))}
    {pE : Expr OO Γ .bool} {tE : Expr OO Γ .nat}
    {γE : Expr OO Γ (.base CKASort.γ)} {σE : Expr OO Γ (.base CKASort.sig)}
    {tnE : Expr OO Γ (.base CKASort.t)}
    (hh : ∀ ρ, P ρ → FsCacheExtInv i ((compilePureAuxExpr MB hE).eval ρ))
    (ht : ∀ ρ, P ρ → Qt ρ ((compilePureAuxExpr MB tE).eval ρ))
    (hnoArg : exprHasNoOps (Expr.pair hE (.pair tE (.pair γE (.pair σE tnE)))) = true) :
    gpC P (fsStartRecvC L ⟨false, tL, i⟩ j hE ctxE pE tE γE σE tnE)
      (fun ρ (y : Option (Option (FsΓ Pt × BitVec 256 × Option FsRS)) × FsHs ℓ Pt) =>
        ∃ t0, Qt ρ t0 ∧ ∀ γ' σ' rsv, y.1 = some (some (γ', (σ', rsv))) → rsv = none → t0 = i) := by
  dsimp only [fsStartRecvC]
  let argT : Ty (FsSig ℓ Pt) :=
    .prod (FsHsSrcTy ℓ Pt) (.prod .nat (.prod (.base CKASort.γ)
      (.prod (.base CKASort.sig) (.base CKASort.t))))
  refine gLet (.pair hE (.pair tE (.pair γE (.pair σE tnE))))
    (fun ρ x => FsCacheExtInv i x.1 ∧ Qt ρ x.2.1) hnoArg
    (fun ρ hp => ⟨hh ρ hp, ht ρ hp⟩) ?_
  have hHon : gpE (fun ρ1 : FsEnv (argT :: Γ) => P (envTl ρ1) ∧ FsCacheExtInv i (envHd ρ1).1 ∧ Qt (envTl ρ1) (envHd ρ1).2.1)
      (.caseOpt (.tget (fsHsCache (.fst (.var .zero))) (.fst (.snd (.var .zero))))
        (.none : Expr OO _ (.opt (.prod (.base CKASort.sig) (.prod (.base CKASort.k) .bool))))
        (.ite (.op (O := OO) CKAOp.eqT
            (.pair (.fst (.var .zero)) (.snd (.snd (.snd (.snd (.var (.succ .zero))))))))
          (.some (.snd (.var .zero)))
          (.none : Expr OO _ (.opt (.prod (.base CKASort.sig) (.prod (.base CKASort.k) .bool))))))
      (fun ρ1 o => ∀ σc kv ext, o = some (σc, (kv, ext)) → ext = true → (envHd ρ1).2.1 = i) := by
    refine gOptE
      (Qa := fun (ρ1 : FsEnv (argT :: Γ)) (ce : Pt × BitVec 256 × BitVec 256 × Bool) =>
        ce.2.2.2 = true → (envHd ρ1).2.1 = i)
      (gNoOp _ rfl fun _ _ => rfl)
      (fun ρ1 ce hp1 heq hex => by
        rcases ρ1 with _ | ⟨x1, _⟩; exact hp1.2.1 x1.2.1 ce.1 ce.2.1 ce.2.2.1 ce.2.2.2 heq hex)
      (gNoOp _ rfl fun _ _ _ _ _ hs => by cases hs)
      (gIteE gp_triv
        (gNoOp _ rfl fun ρ2 hp2 _ _ _ hs => by
          rcases ρ2 with _ | ⟨⟨_, _, _, _⟩, _ | ⟨_, _⟩⟩; cases hs; exact hp2.1.2)
        (gNoOp _ rfl fun _ _ _ _ _ hs => by cases hs))
  refine gOptC hHon
    (Qa := fun (ρ1 : FsEnv (argT :: Γ)) (er : BitVec 256 × BitVec 256 × Bool) =>
      er.2.2 = true → (envHd ρ1).2.1 = i)
    (fun _ ⟨_, _, _⟩ _ h => h _ _ _ rfl) ?_ ?_
  · exact gIteC (gNoOp _ rfl fun _ _ => rfl)
      (gp_conseq gp_triv (fun _ h => h) (fun _ _ hp _ => Bool.noConfusion hp.2))
      (gRet _ rfl fun ρ1 hp1 => ⟨(envHd ρ1).2.1, hp1.1.1.2.2, fun _ _ _ hs => by cases hs⟩)
  · have hRsv : gpE
        (fun ρ2 : FsEnv ((.prod (.base CKASort.sig) (.prod (.base CKASort.k) .bool)) :: argT :: Γ) =>
          (P (envTl (envTl ρ2)) ∧ FsCacheExtInv i (envHd (envTl ρ2)).1 ∧
            Qt (envTl (envTl ρ2)) (envHd (envTl ρ2)).2.1) ∧
          ((envHd ρ2).2.2 = true → (envHd (envTl ρ2)).2.1 = i))
        (.ite (.snd (.snd (.var .zero)))
          (.none : Expr OO _ (.opt (.base CKASort.rs)))
          (.some (.op (O := OO) CKAOp.fsInitReceiver (.fst (.snd (.var .zero))))))
        (fun ρ2 (rsv : Option FsRS) => rsv = none → (envHd (envTl ρ2)).2.1 = i) :=
      gIteE (gNoOp _ rfl fun _ _ => rfl)
        (gNoOp _ rfl fun ρ2 hp2 _ => by rcases ρ2 with _ | ⟨⟨_, _, _⟩, _⟩; exact hp2.1.2 hp2.2)
        (gp_conseq (gSomeE gp_triv) (fun _ h => h) fun _ _ _ ⟨_, hr, _⟩ hn => by rw [hr] at hn; cases hn)
    refine gp_conseq (gPairE (gSomeE (gSomeE
      (gPairE gp_triv (gPairE gp_triv hRsv)))) gp_triv) (fun _ h => h) ?_
    intro ρ2 y hp2 ⟨⟨_, hy1, ⟨_, ho1, _, _, hrsv⟩⟩, _⟩
    refine ⟨(envHd (envTl ρ2)).2.1, hp2.1.2.2, fun _ _ rsv hs hr => ?_⟩
    rw [hy1, ho1] at hs; cases hs; exact hrsv hr

private theorem fsFsRecvC_extEpoch_gp (L B : ℕ)
    {Γ : List (Ty (FsSig ℓ Pt))} {P : FsEnv Γ → Prop} {Qrsv : FsEnv Γ → Option FsRS → Prop}
    {hE : Expr OO Γ (FsHsSrcTy ℓ Pt)} {ctxE : Expr OO Γ (cGsTy (FsVpSrcTy ℓ Pt))}
    {pE : Expr OO Γ .bool} {tE : Expr OO Γ .nat}
    {rsvE : Expr OO Γ (.opt (.base CKASort.rs))}
    {hdrE : Expr OO Γ (FsHdrSrcTy ℓ Pt)} {eE : Expr OO Γ (.base CKASort.ct)}
    {recE : Expr OO Γ (.opt cRecTy)}
    (hrsv : ∀ ρ, P ρ → Qrsv ρ ((compilePureAuxExpr MB rsvE).eval ρ))
    (hnoArg : exprHasNoOps (Expr.pair hE (.pair rsvE (.pair hdrE (.pair eE recE)))) = true) :
    gpC P (fsFsRecvC L B hE ctxE pE tE rsvE hdrE eE recE)
      (fun ρ (y : Option (Option (Option FsRS × ℕ × FsMsg ℓ)) × FsHs ℓ Pt) =>
        ∃ rsv0, Qrsv ρ rsv0 ∧
          ∀ rsv' idx m, y.1 = some (some (rsv', (idx, m))) → rsv' = none → rsv0 = none) := by
  dsimp only [fsFsRecvC]
  let argT : Ty (FsSig ℓ Pt) :=
    .prod (FsHsSrcTy ℓ Pt) (.prod (.opt (.base CKASort.rs))
      (.prod (FsHdrSrcTy ℓ Pt) (.prod (.base CKASort.ct) (.opt cRecTy))))
  refine gLet (.pair hE (.pair rsvE (.pair hdrE (.pair eE recE))))
    (fun ρ x => Qrsv ρ x.2.1) hnoArg (fun ρ hp => hrsv ρ hp) ?_
  refine gOpt (Qa := fun (ρ1 : FsEnv (argT :: Γ)) rs => Qrsv (envTl ρ1) (some rs)) rfl
    (fun ρ1 rs hp1 heq => by
      rcases ρ1 with _ | ⟨⟨_, _, _⟩, _⟩
      dsimp only [compilePureAuxExpr, ReductionDsl.MacroLift.mapVarAux, Expr.eval, Env.get] at heq
      exact heq ▸ hp1.2)
    (gp_conseq gp_triv (fun _ h => h) fun ρ1 _ ⟨⟨_, hqr⟩, hnone⟩ _ => by
      rcases ρ1 with _ | ⟨⟨_, _, _⟩, _⟩
      dsimp only [compilePureAuxExpr, ReductionDsl.MacroLift.mapVarAux, Expr.eval, Env.get] at hnone
      exact ⟨none, hnone ▸ hqr, fun _ _ _ _ _ => rfl⟩)
    (gOptTriv
      (gRet _ rfl fun ρ2 hp2 => ⟨some (envHd ρ2), hp2.2, fun _ _ _ hs => by cases hs⟩)
      (gRet _ rfl fun ρ3 hp3 => by
        rcases ρ3 with _ | ⟨⟨_, _, _⟩, _ | ⟨rs0, _⟩⟩
        exact ⟨some rs0, hp3.2, fun _ _ _ hs hn => by cases hs; cases hn⟩))

/-! ### `SM/Engine` Subroutine `GPost` Certificates -/

private theorem vSendStep1C_extEpoch_gp (L B Δcka : ℕ) (mo : Mode) (i j : ℕ)
    {Γ : List (Ty (FsSig ℓ Pt))} {P : FsEnv Γ → Prop}
    {hE : Expr OO Γ (FsHsSrcTy ℓ Pt)} {ctxE : Expr OO Γ (cGsTy (FsVpSrcTy ℓ Pt))}
    {pE : Expr OO Γ .bool} {sE : Expr OO Γ (FsVpSrcTy ℓ Pt)}
    {rE : Expr OO Γ (.opt (.base CKASort.ccoins))}
    (hs : ∀ ρ, P ρ → ExtEpochVp i ((compilePureAuxExpr MB sE).eval ρ))
    (hnoArg : exprHasNoOps (Expr.pair hE (.pair ctxE (.pair pE (.pair sE rE)))) = true) :
    gpC P (vSendStep1C (hooksFSC L B Δcka mo j) hE ctxE pE sE rE)
      (fun _ (y : Option (FsVp ℓ Pt) × FsHs ℓ Pt) => ∀ s1, y.1 = some s1 → ExtEpochVp i s1) := by
  dsimp only [vSendStep1C, hooksFSC]
  refine gLet (.pair hE (.pair ctxE (.pair pE (.pair sE rE))))
    (fun _ x => ExtEpochVp i x.2.2.2.1) hnoArg (fun ρ hp => hs ρ hp) ?_
  exact gIteTriv
    (gBind gp_triv
      (gOptTriv
        (gRet _ rfl fun _ _ _ hs1 => by cases hs1)
        (gRet _ rfl fun ρ3 hp3 s1 hs1 => by
          rcases ρ3 with _ | ⟨⟨_, _, _, _⟩, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; cases hs1; exact hp3.1.2)))
    (gRet _ rfl fun ρ1 hp1 s1 hs1 => by rcases ρ1 with _ | ⟨_, _⟩; cases hs1; exact hp1.2)

private theorem vSendC_extEpoch_gp (L B Δcka : ℕ) (mo : Mode) (i j : ℕ)
    {Γ : List (Ty (FsSig ℓ Pt))} {P : FsEnv Γ → Prop}
    {hE : Expr OO Γ (FsHsSrcTy ℓ Pt)} {ctxE : Expr OO Γ (cGsTy (FsVpSrcTy ℓ Pt))}
    {pE : Expr OO Γ .bool} {sE : Expr OO Γ (FsVpSrcTy ℓ Pt)}
    {mE : Expr OO Γ (.base CKASort.msg)}
    {pairE : Expr OO Γ (.opt (.prod (.base CKASort.msg) (.base CKASort.msg)))}
    {rE : Expr OO Γ (.opt (.base CKASort.ccoins))}
    (hs : ∀ ρ, P ρ → ExtEpochVp i ((compilePureAuxExpr MB sE).eval ρ))
    (hnoArg : exprHasNoOps
      (Expr.pair hE (.pair ctxE (.pair pE (.pair sE (.pair mE (.pair pairE rE)))))) = true) :
    gpC P (vSendC (hooksFSC L B Δcka mo j) hE ctxE pE sE mE pairE rE)
      (fun _ (y : Option (FsVp ℓ Pt × FsHdrCt Pt) × FsHs ℓ Pt) =>
        ∀ st' ct, y.1 = some (st', ct) → ExtEpochVp i st') := by
  dsimp only [vSendC]
  refine gLet (.pair hE (.pair ctxE (.pair pE (.pair sE (.pair mE (.pair pairE rE))))))
    (fun _ x => ExtEpochVp i x.2.2.2.1) hnoArg (fun ρ hp => hs ρ hp) ?_
  refine gBind
    (vSendStep1C_extEpoch_gp L B Δcka mo i j (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨_, _⟩; exact hp1.2) rfl) ?_
  refine gOpt (Qa := fun _ (s1 : FsVp ℓ Pt) => ExtEpochVp i s1) rfl
    (fun ρ2 s1 hp2 heq => by rcases ρ2 with _ | ⟨_, _⟩; exact hp2.2 s1 heq)
    (gRet _ rfl fun _ _ _ _ hs1 => by cases hs1)
    (gOptTriv
      (gp_conseq
        (gPairE (gSomeE (gPairE (gNoOp (.var .zero) rfl fun _ _ => rfl) gp_triv)) gp_triv)
        (fun _ h => h)
        fun ρ3 _ hp3 ⟨⟨_, hsome, hst0, _⟩, _⟩ _ _ hst => by
          rcases ρ3 with _ | ⟨_, _⟩; rw [hsome] at hst; cases hst
          dsimp only [compilePureAuxExpr, ReductionDsl.MacroLift.mapVarAux, Expr.eval, Env.get] at hst0
          exact hst0 ▸ hp3.2)
      (gBind gp_triv
        (gOptTriv
          (gRet _ rfl fun _ _ _ _ hst => by cases hst)
          (gRet _ rfl fun ρ6 hp6 _ _ hst => by
            rcases ρ6 with _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; cases hst; exact hp6.1.2))))

private theorem vRecvStep1C_extEpoch_gp (L B Δcka : ℕ) (tL : Option ℕ) (i j : ℕ)
    {Γ : List (Ty (FsSig ℓ Pt))} {P : FsEnv Γ → Prop}
    {hE : Expr OO Γ (FsHsSrcTy ℓ Pt)} {ctxE : Expr OO Γ (cGsTy (FsVpSrcTy ℓ Pt))}
    {pE : Expr OO Γ .bool} {sE : Expr OO Γ (FsVpSrcTy ℓ Pt)}
    {cE : Expr OO Γ (FsHdrCtSrcTy ℓ Pt)}
    (hh : ∀ ρ, P ρ → FsCacheExtInv i ((compilePureAuxExpr MB hE).eval ρ))
    (hs : ∀ ρ, P ρ → ExtEpochVp i ((compilePureAuxExpr MB sE).eval ρ))
    (hnoArg : exprHasNoOps (Expr.pair hE (.pair ctxE (.pair pE (.pair sE cE)))) = true) :
    gpC P (vRecvStep1C (hooksFSC L B Δcka ⟨false, tL, i⟩ j) hE ctxE pE sE cE)
      (fun _ (y : Option (Option (FsVp ℓ Pt)) × FsHs ℓ Pt) =>
        ∀ s1, y.1 = some (some s1) → ExtEpochVp i s1) := by
  dsimp only [vRecvStep1C, hooksFSC]
  let argT : Ty (FsSig ℓ Pt) :=
    .prod (FsHsSrcTy ℓ Pt) (.prod (cGsTy (FsVpSrcTy ℓ Pt)) (.prod .bool (.prod (FsVpSrcTy ℓ Pt) (FsHdrCtSrcTy ℓ Pt))))
  refine gLet (.pair hE (.pair ctxE (.pair pE (.pair sE cE))))
    (fun _ x => FsCacheExtInv i x.1 ∧ ExtEpochVp i x.2.2.2.1) hnoArg
    (fun ρ hp => ⟨hh ρ hp, hs ρ hp⟩) ?_
  refine gIteTriv ?_
    (gRet _ rfl fun ρ1 hp1 _ hs1 => by rcases ρ1 with _ | ⟨_, _⟩; cases hs1; exact hp1.2.2)
  refine gOptTriv (gRet _ rfl fun _ _ _ hs1 => by cases hs1) ?_
  apply gBind
  · exact fsStartRecvC_priv_extEpoch_gp L tL i j
      (Qt := fun (ρ2 : FsEnv (.base CKASort.t :: argT :: Γ)) t0 => t0 = (envHd (envTl ρ2)).2.2.2.2.1.1)
      (fun ρ2 hp2 => by rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp2.2.1)
      (fun ρ2 _ => by rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl) rfl
  · exact gOpt2
      (Qa := fun (ρ3 : FsEnv (_ :: .base CKASort.t :: argT :: Γ))
        (x : FsΓ Pt × BitVec 256 × Option FsRS) =>
        x.2.2 = none → (envHd (envTl (envTl ρ3))).2.2.2.2.1.1 = i) rfl
      (fun ρ3 x hp3 heq => by
        rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
        obtain ⟨_, ht0, hr⟩ := hp3.2; exact ht0 ▸ hr x.1 x.2.1 x.2.2 heq)
      (gRet _ rfl fun _ _ _ hs1 => by cases hs1)
      (gRet _ rfl fun _ _ _ hs1 => by cases hs1)
      (gRet _ rfl fun ρ5 hp5 _ hs1 => by
        rcases ρ5 with _ | ⟨⟨_, _, _⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
        cases hs1; exact extEpochVp_vpMk_tset hp5.1.1.2.2 hp5.2)

private theorem vRecvC_extEpoch_gp (L B Δcka : ℕ) (tL : Option ℕ) (i j : ℕ)
    {Γ : List (Ty (FsSig ℓ Pt))} {P : FsEnv Γ → Prop}
    {hE : Expr OO Γ (FsHsSrcTy ℓ Pt)} {ctxE : Expr OO Γ (cGsTy (FsVpSrcTy ℓ Pt))}
    {pE : Expr OO Γ .bool} {sE : Expr OO Γ (FsVpSrcTy ℓ Pt)}
    {cE : Expr OO Γ (FsHdrCtSrcTy ℓ Pt)} {recE : Expr OO Γ (.opt cRecTy)}
    (hh : ∀ ρ, P ρ → FsCacheExtInv i ((compilePureAuxExpr MB hE).eval ρ))
    (hs : ∀ ρ, P ρ → ExtEpochVp i ((compilePureAuxExpr MB sE).eval ρ))
    (hnoArg : exprHasNoOps
      (Expr.pair hE (.pair ctxE (.pair pE (.pair sE (.pair cE recE))))) = true) :
    gpC P (vRecvC (hooksFSC L B Δcka ⟨false, tL, i⟩ j) hE ctxE pE sE cE recE)
      (fun _ (y : Option (Option (FsVp ℓ Pt × ℕ × ℕ × FsMsg ℓ)) × FsHs ℓ Pt) =>
        ∀ s2 t0 idx mOut, y.1 = some (some (s2, (t0, (idx, mOut)))) → ExtEpochVp i s2) := by
  dsimp only [vRecvC, hooksFSC]
  let argT : Ty (FsSig ℓ Pt) :=
    .prod (FsHsSrcTy ℓ Pt) (.prod (cGsTy (FsVpSrcTy ℓ Pt)) (.prod .bool (.prod (FsVpSrcTy ℓ Pt)
      (.prod (FsHdrCtSrcTy ℓ Pt) (.opt cRecTy)))))
  refine gLet (.pair hE (.pair ctxE (.pair pE (.pair sE (.pair cE recE)))))
    (fun _ x => FsCacheExtInv i x.1 ∧ ExtEpochVp i x.2.2.2.1) hnoArg
    (fun ρ hp => ⟨hh ρ hp, hs ρ hp⟩) ?_
  refine gIteTriv (gRet _ rfl fun _ _ _ _ _ _ hs2 => by cases hs2) ?_
  refine gBind
    (vRecvStep1C_extEpoch_gp L B Δcka tL i j
      (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨_, _⟩; exact hp1.2.1)
      (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨_, _⟩; exact hp1.2.2) rfl) ?_
  refine gOpt2 (Qa := fun _ (s1 : FsVp ℓ Pt) => ExtEpochVp i s1) rfl
    (fun ρ2 s1 hp2 heq => by rcases ρ2 with _ | ⟨_, _⟩; exact hp2.2 s1 heq)
    (gRet _ rfl fun _ _ _ _ _ _ hs2 => by cases hs2)
    (gRet _ rfl fun _ _ _ _ _ _ hs2 => by cases hs2) ?_
  refine gOpt
    (Qa := fun (ρ4 : FsEnv (_ :: _ :: _ :: argT :: Γ)) (rsv0 : Option FsRS) =>
      rsv0 = none → (envHd (envTl (envTl (envTl ρ4)))).2.2.2.2.1.1.1 = i) rfl ?_ ?_ ?_
  · exact fun ρ4 rsv0 hp4 heq hr0 => by
      rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨x, _⟩⟩⟩⟩; exact hp4.2 x.2.2.2.2.1.1.1 (hr0 ▸ heq)
  · exact gRet _ rfl fun _ _ _ _ _ _ hs2 => by cases hs2
  · exact gBind
      (fsFsRecvC_extEpoch_gp L B
        (Qrsv := fun (ρ5 : FsEnv (.opt (.base CKASort.rs) :: _ :: _ :: _ :: argT :: Γ)) r => r = envHd ρ5)
        (fun ρ5 _ => by rcases ρ5 with _ | ⟨_, _⟩; rfl) rfl)
      (gOpt2
        (Qa := fun (ρ6 : FsEnv (_ :: _ :: _ :: _ :: _ :: argT :: Γ))
          (x : Option FsRS × ℕ × FsMsg ℓ) =>
          x.1 = none → (envHd (envTl (envTl (envTl (envTl (envTl ρ6)))))).2.2.2.2.1.1.1 = i) rfl
        (fun ρ6 x hp6 heq hv' => by
          rcases ρ6 with _ | ⟨_, _ | ⟨_, _⟩⟩
          obtain ⟨_, hr0, hr⟩ := hp6.2; exact hp6.1.2 (hr0 ▸ hr x.1 x.2.1 x.2.2 heq hv'))
        (gRet _ rfl fun _ _ _ _ _ _ hs2 => by cases hs2)
        (gRet _ rfl fun _ _ _ _ _ _ hs2 => by cases hs2)
        (gRet _ rfl fun ρ8 hp8 _ _ _ _ hs2 => by
          rcases ρ8 with _ | ⟨⟨_, _, _⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩
          cases hs2; exact extEpochVp_vpSetVR_tset _ _ _ _ hp8.1.1.1.2 hp8.2))

private theorem commitEC_extEpoch_gp (L B Δcka : ℕ) (mo : Mode) (i j : ℕ)
    {Γ : List (Ty (FsSig ℓ Pt))} {P : FsEnv Γ → Prop}
    {esE : Expr OO Γ (FsEsSrcTy ℓ Pt)} {sE : Expr OO Γ (cGsTy (FsVpSrcTy ℓ Pt))}
    {pE : Expr OO Γ .bool} {oldE newE : Expr OO Γ (FsVpSrcTy ℓ Pt)} {posE : Expr OO Γ posTy}
    (hes : ∀ ρ, P ρ → ExtEpochEs i ((compilePureAuxExpr MB esE).eval ρ))
    (hs : ∀ ρ, P ρ → ExtEpochVp i ((compilePureAuxExpr MB sE).eval ρ).1.1 ∧
                     ExtEpochVp i ((compilePureAuxExpr MB sE).eval ρ).1.2)
    (hnew : ∀ ρ, P ρ → ExtEpochVp i ((compilePureAuxExpr MB newE).eval ρ))
    (hno : exprHasNoOps
      (Expr.pair esE (.pair sE (.pair pE (.pair oldE (.pair newE posE))))) = true) :
    gpC P (commitEC (hooksFSC L B Δcka mo j) L esE sE pE oldE newE posE)
      (fun _ (y : Option (FsCGs ℓ Pt) × FsEs ℓ Pt) =>
        ExtEpochEs i y.2 ∧
          ∀ s_acc, y.1 = some s_acc → ExtEpochVp i s_acc.1.1 ∧ ExtEpochVp i s_acc.1.2) := by
  have hnoP : exprHasNoOps esE = true ∧ exprHasNoOps sE = true ∧ exprHasNoOps pE = true ∧
      exprHasNoOps oldE = true ∧ exprHasNoOps newE = true ∧ exprHasNoOps posE = true := by
    simp only [exprHasNoOps, Bool.and_eq_true] at hno
    exact ⟨hno.1, hno.2.1, hno.2.2.1, hno.2.2.2.1, hno.2.2.2.2.1, hno.2.2.2.2.2⟩
  have hnoArg : exprHasNoOps
      (Expr.pair esE (.pair (cAcceptE L sE pE newE posE) (.pair pE (.pair oldE newE)))) = true := by
    simp only [cAcceptE, cDeleteE, cGsMk, cGsSt, cGsB, cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans,
      cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, cCompDeleteE, cCompSetE, maxAccSet,
      maxAccGet, CryptoGames.SM.maxN, pSet, pGet, posEpoch, posIdx, CryptoGames.SM.posSender,
      CryptoGames.SM.posEq, CryptoGames.SM.boolEq, Expr.v0, exprHasNoOps, hnoP.1, hnoP.2.1,
      hnoP.2.2.1, hnoP.2.2.2.1, hnoP.2.2.2.2.1, hnoP.2.2.2.2.2, Bool.and_self]; rfl
  dsimp only [commitEC, hooksFSC, fsCommitC]
  refine gLet (.pair esE (.pair (cAcceptE L sE pE newE posE) (.pair pE (.pair oldE newE))))
    (fun _ x => ExtEpochEs i x.1 ∧ (ExtEpochVp i x.2.1.1.1 ∧ ExtEpochVp i x.2.1.1.2) ∧
      ExtEpochVp i x.2.2.2.2) hnoArg
    (fun ρ hp => ⟨hes ρ hp, by
      change ExtEpochVp i ((compilePureAuxExpr MB (cAcceptE L sE pE newE posE)).eval ρ).1.1 ∧
        ExtEpochVp i ((compilePureAuxExpr MB (cAcceptE L sE pE newE posE)).eval ρ).1.2
      rw [cAcceptE_eval_fst]; exact pSet_extEpoch (hs ρ hp) (hnew ρ hp), hnew ρ hp⟩) ?_
  refine gLet (.pair (.some (.snd (.snd (.snd (.snd (.var .zero)))))) (esH (.fst (.var .zero))))
    (fun _ (y : Option (FsVp ℓ Pt) × FsHs ℓ Pt) => ∀ new', y.1 = some new' → ExtEpochVp i new') rfl
    (fun ρ1 hp1 _ hs => by cases hs; rcases ρ1 with _ | ⟨_, _⟩; exact hp1.2.2.2) ?_
  exact gOpt (Qa := fun _ (new' : FsVp ℓ Pt) => ExtEpochVp i new') rfl
    (fun ρ2 new' hp2 heq => by rcases ρ2 with _ | ⟨_, _⟩; exact hp2.2 new' heq)
    (gRet _ rfl fun ρ2 hp2 => by
      rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨hp2.1.1.2.1, fun _ h => by cases h⟩)
    (gRet _ rfl fun ρ3 hp3 => by
      refine ⟨by rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp3.1.1.2.1, fun s_acc hs_acc => ?_⟩
      rw [pair_some_fst_eval] at hs_acc
      injection hs_acc with hs_acc; rw [← hs_acc, cGsSetStP_eval_fst]
      rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact pSet_extEpoch hp3.1.1.2.2.1 hp3.2)

/-! ### Top-Level `SM/Engine` Handler `GPost` Certificates -/

private theorem transmitEC_extEpoch_gp (L B Δcka Δ qep : ℕ) (mo : Mode) (π : Policy) (i j : ℕ)
    {Γ : List (Ty (FsSig ℓ Pt))} {P : FsEnv Γ → Prop}
    {esE : Expr OO Γ (FsEsSrcTy ℓ Pt)}
    {argE : Expr OO Γ (.prod .bool (.prod (.base CKASort.msg) (.opt (.base CKASort.ccoins))))}
    (hes : ∀ ρ, P ρ → ExtEpochEs i ((compilePureAuxExpr MB esE).eval ρ))
    (hnoArg : exprHasNoOps (Expr.pair esE argE) = true) :
    gpC P (transmitEC (hooksFSC L B Δcka mo j) L Δ qep π esE argE)
      (fun _ (y : Option (FsHdrCt Pt) × FsEs ℓ Pt) => ExtEpochEs i y.2) := by
  dsimp only [transmitEC]
  refine gLet (.pair esE argE) (fun _ x => ExtEpochEs i x.1) hnoArg (fun ρ hp => hes ρ hp) ?_
  refine gIteTriv (gRet _ rfl fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp1.2) ?_
  refine gOpt rfl
    (Qa := fun _ (s1 : FsCGs ℓ Pt) => ExtEpochVp i s1.1.1 ∧ ExtEpochVp i s1.1.2)
    (fun ρ1 s1 hp1 heq => by
      rcases ρ1 with _ | ⟨⟨es0, _⟩, _⟩
      have hfst := cEpMgmtE_eval_fst (esG (.fst (.var .zero))) (.fst (.snd (.var .zero)))
        (isSomeE (.snd (.snd (.snd (.var .zero))))) _ heq
      change s1.1 = es0.1.1 at hfst; rw [hfst]; exact hp1.2)
    (gRet _ rfl fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp1.1.2) ?_
  refine gIteTriv
    (gRet _ rfl fun ρ2 hp2 => by rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hp2.1.2) ?_
  refine gBind
    (vSendC_extEpoch_gp L B Δcka mo i j
      (fun ρ2 hp2 => by rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _, _⟩, _⟩⟩; exact pGet_extEpoch hp2.2) rfl) ?_
  exact gOpt (Qa := fun _ (x : FsVp ℓ Pt × FsHdrCt Pt) => ExtEpochVp i x.1) rfl
    (fun ρ3 x hp3 heq => by rcases ρ3 with _ | ⟨_, _⟩; exact hp3.2 x.1 x.2 heq)
    (gRet _ rfl fun ρ3 hp3 => by rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact hp3.1.1.1.2)
    (gRet _ rfl fun ρ4 hp4 => by
      refine pair_esMk_extEpoch _ _ _ _ ρ4 i ?_
      rw [cRecordE_eval_fst]
      rcases ρ4 with _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, _⟩, _⟩⟩⟩⟩
      exact pSet_extEpoch hp4.1.1.2 hp4.2)

private theorem challEC_extEpoch_gp (L B Δcka Δ qep : ℕ) (mo : Mode) (cfg : ConfigEC OO) (π : Policy)
    (i j : ℕ) {Γ : List (Ty (FsSig ℓ Pt))} {P : FsEnv Γ → Prop}
    {esE : Expr OO Γ (FsEsSrcTy ℓ Pt)}
    {argE : Expr OO Γ (.prod .bool (.prod (.base CKASort.msg)
      (.prod (.base CKASort.msg) (.opt (.base CKASort.ccoins)))))}
    (hcfg : ∀ {Γ'} (ep : Expr OO Γ' .nat) (b : Expr OO Γ' .bool)
      (m0 m1 : Expr OO Γ' (.base CKASort.msg)),
      exprHasNoOps ep = true → exprHasNoOps b = true →
      exprHasNoOps m0 = true → exprHasNoOps m1 = true →
      exprHasNoOps (cfg.challMsgE ep b m0 m1) = true)
    (hes : ∀ ρ, P ρ → ExtEpochEs i ((compilePureAuxExpr MB esE).eval ρ))
    (hnoArg : exprHasNoOps (Expr.pair esE argE) = true) :
    gpC P (challEC (hooksFSC L B Δcka mo j) L Δ qep cfg π esE argE)
      (fun _ (y : Option (FsHdrCt Pt) × FsEs ℓ Pt) => ExtEpochEs i y.2) := by
  dsimp only [challEC]
  refine gLet (.pair esE argE) (fun _ x => ExtEpochEs i x.1) hnoArg (fun ρ hp => hes ρ hp) ?_
  refine gIteTriv (gRet _ rfl fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp1.2) ?_
  refine gOpt rfl
    (Qa := fun _ (s1 : FsCGs ℓ Pt) => ExtEpochVp i s1.1.1 ∧ ExtEpochVp i s1.1.2)
    (fun ρ1 s1 hp1 heq => by
      rcases ρ1 with _ | ⟨⟨es0, _⟩, _⟩
      have hfst := cEpMgmtE_eval_fst (esG (.fst (.var .zero))) (.fst (.snd (.var .zero)))
        (isSomeE (.snd (.snd (.snd (.snd (.var .zero)))))) _ heq
      change s1.1 = es0.1.1 at hfst; rw [hfst]; exact hp1.2)
    (gRet _ rfl fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp1.1.2) ?_
  refine gIteTriv
    (gRet _ rfl fun ρ2 hp2 => by rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hp2.1.2) ?_
  refine gIteTriv
    (gRet _ rfl fun ρ2 hp2 => by rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hp2.1.2) ?_
  refine gBind
    (vSendC_extEpoch_gp L B Δcka mo i j
      (fun ρ2 hp2 => by rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _, _⟩, _⟩⟩; exact pGet_extEpoch hp2.2)
      (by simp only [exprHasNoOps, esH, esG, pGet, cGsSt, cGsEpoch, cGsB, Expr.v0, Expr.v1,
            Bool.and_self]; rw [hcfg _ _ _ _ rfl rfl rfl rfl]; rfl)) ?_
  exact gOpt (Qa := fun _ (x : FsVp ℓ Pt × FsHdrCt Pt) => ExtEpochVp i x.1) rfl
    (fun ρ3 x hp3 heq => by rcases ρ3 with _ | ⟨_, _⟩; exact hp3.2 x.1 x.2 heq)
    (gRet _ rfl fun ρ3 hp3 => by rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact hp3.1.1.1.2)
    (gRet _
      (by simp only [exprHasNoOps, esMk, esAbort, cRecordE, cGsMk, cGsSt, cGsB, cGsWin, cGsEpoch,
            cGsIdx, cGsTL, cGsTrans, cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs, cSafeChE,
            cCompInsertE, cCompSetE, cRecPos, posIdx, posEpoch, CryptoGames.SM.posSender,
            CryptoGames.SM.healedByE, CryptoGames.SM.leN, pSet, pGet, esG, Expr.v0, Expr.v1,
            Expr.v2, Expr.v3, Bool.and_self]; rw [hcfg _ _ _ _ rfl rfl rfl rfl]; rfl)
      fun ρ4 hp4 => by
        refine pair_esMk_extEpoch _ _ _ _ ρ4 i ?_
        rw [cRecordE_eval_fst]
        rcases ρ4 with _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, _, _⟩, _⟩⟩⟩⟩
        exact pSet_extEpoch hp4.1.1.2 hp4.2)

private theorem deliverEC_extEpoch_gp (L B Δcka maxSkip : ℕ) (tL : Option ℕ) (cfg : ConfigEC OO)
    (i j : ℕ) {Γ : List (Ty (FsSig ℓ Pt))} {P : FsEnv Γ → Prop}
    {esE : Expr OO Γ (FsEsSrcTy ℓ Pt)} {argE : Expr OO Γ (.prod .bool (FsHdrCtSrcTy ℓ Pt))}
    (hes : ∀ ρ, P ρ → ExtEpochEs i ((compilePureAuxExpr MB esE).eval ρ) ∧
                      FsCacheExtInv i ((compilePureAuxExpr MB esE).eval ρ).2.1)
    (hnoArg : exprHasNoOps (Expr.pair esE argE) = true) :
    gpC P (deliverEC (hooksFSC L B Δcka ⟨false, tL, i⟩ j) L maxSkip cfg esE argE)
      (fun _ (y : Option (Unit ⊕ (ℕ × ℕ × Option (FsMsg ℓ))) × FsEs ℓ Pt) => ExtEpochEs i y.2) := by
  dsimp only [deliverEC]
  refine gLet (.pair esE argE) (fun _ x => ExtEpochEs i x.1 ∧ FsCacheExtInv i x.1.2.1) hnoArg
    (fun ρ hp => hes ρ hp) ?_
  refine gIteTriv
    (gRet _ rfl fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp1.2.1) ?_
  refine gOptTriv
    (gRet _ rfl fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp1.2.1) ?_
  refine gBind
    (vRecvC_extEpoch_gp L B Δcka tL i j
      (fun ρ2 hp2 => by rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hp2.2.2)
      (fun ρ2 hp2 => by rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _, _⟩, _⟩⟩; exact pGet_extEpoch hp2.2.1)
      rfl) ?_
  refine gOpt2 (Qa := fun _ (x : FsVp ℓ Pt × ℕ × ℕ × FsMsg ℓ) => ExtEpochVp i x.1) rfl
    (fun ρ3 x hp3 heq => by rcases ρ3 with _ | ⟨_, _⟩; exact hp3.2 x.1 x.2.1 x.2.2.1 x.2.2.2 heq)
    (gRet _ rfl fun ρ3 hp3 => by rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact hp3.1.2.1)
    (gRet _ rfl fun ρ4 hp4 => by
      refine pair_esMk_extEpoch _ _ _ _ ρ4 i ?_
      rw [ite_cGsSetWin_eval_fst]
      rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; exact hp4.1.2.1) ?_
  refine gBind
    (commitEC_extEpoch_gp L B Δcka ⟨false, tL, i⟩ i j
      (fun ρ5 hp5 => by rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩⟩; exact hp5.1.1.2.1)
      (fun ρ5 hp5 => by rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩⟩; exact hp5.1.1.2.1)
      (fun ρ5 hp5 => by rcases ρ5 with _ | ⟨⟨_, _⟩, _⟩; exact hp5.2) rfl) ?_
  exact gOpt (Qa := fun _ (s_acc : FsCGs ℓ Pt) => ExtEpochVp i s_acc.1.1 ∧ ExtEpochVp i s_acc.1.2) rfl
    (fun ρ6 s_acc hp6 heq => by rcases ρ6 with _ | ⟨_, _⟩; exact hp6.2.2 s_acc heq)
    (gRet _ rfl fun ρ6 hp6 => by rcases ρ6 with _ | ⟨⟨_, _⟩, _⟩; exact hp6.1.2.1)
    (pair_esSetG_ite_setWin_gp _ _ _ _ i rfl fun ρ6 hp6 => by rcases ρ6 with _ | ⟨_, _⟩; exact hp6.2)

private theorem injectEC_extEpoch_gp (L B Δcka Δ qep : ℕ) (tL : Option ℕ) (cfg : ConfigEC OO)
    (i j : ℕ) {Γ : List (Ty (FsSig ℓ Pt))} {P : FsEnv Γ → Prop}
    {esE : Expr OO Γ (FsEsSrcTy ℓ Pt)} {argE : Expr OO Γ (.prod .bool (FsHdrCtSrcTy ℓ Pt))}
    (hes : ∀ ρ, P ρ → ExtEpochEs i ((compilePureAuxExpr MB esE).eval ρ) ∧
                      FsCacheExtInv i ((compilePureAuxExpr MB esE).eval ρ).2.1)
    (hnoArg : exprHasNoOps (Expr.pair esE argE) = true) :
    gpC P (injectEC (hooksFSC L B Δcka ⟨false, tL, i⟩ j) L Δ qep cfg esE argE)
      (fun _ (y : Option (Unit ⊕ (ℕ × ℕ × Option (FsMsg ℓ))) × FsEs ℓ Pt) => ExtEpochEs i y.2) := by
  dsimp only [injectEC]
  refine gLet (.pair esE argE) (fun _ x => ExtEpochEs i x.1 ∧ FsCacheExtInv i x.1.2.1) hnoArg
    (fun ρ hp => hes ρ hp) ?_
  refine gIteTriv
    (gRet _ rfl fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp1.2.1) ?_
  refine gBind
    (vRecvC_extEpoch_gp L B Δcka tL i j
      (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp1.2.2)
      (fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _, _⟩, _⟩; exact pGet_extEpoch hp1.2.1) rfl) ?_
  refine gOpt2 (Qa := fun _ (x : FsVp ℓ Pt × ℕ × ℕ × FsMsg ℓ) => ExtEpochVp i x.1) rfl
    (fun ρ2 x hp2 heq => by rcases ρ2 with _ | ⟨_, _⟩; exact hp2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 heq)
    (gRet _ rfl fun ρ2 hp2 => by rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hp2.1.2.1)
    (gRet _ rfl fun ρ3 hp3 => by rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact hp3.1.2.1) ?_
  refine gIteTriv
    (gRet _ rfl fun ρ4 hp4 => by rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; exact hp4.1.1.2.1) ?_
  refine gIteTriv ?_
    (pair_esSetG_ite_setWin_gp _ _ _ _ i rfl fun ρ4 hp4 => by
      rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; exact hp4.1.1.2.1)
  refine gBind
    (commitEC_extEpoch_gp L B Δcka ⟨false, tL, i⟩ i j
      (fun ρ4 hp4 => by rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; exact hp4.1.1.2.1)
      (fun ρ4 hp4 => by rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; exact hp4.1.1.2.1)
      (fun ρ4 hp4 => by rcases ρ4 with _ | ⟨⟨_, _⟩, _⟩; exact hp4.2) rfl) ?_
  exact gOpt (Qa := fun _ (s_acc : FsCGs ℓ Pt) => ExtEpochVp i s_acc.1.1 ∧ ExtEpochVp i s_acc.1.2) rfl
    (fun ρ5 s_acc hp5 heq => by rcases ρ5 with _ | ⟨_, _⟩; exact hp5.2.2 s_acc heq)
    (gRet _ rfl fun ρ5 hp5 => by rcases ρ5 with _ | ⟨⟨_, _⟩, _⟩; exact hp5.1.2.1)
    (gRet _ rfl fun ρ6 hp6 => by rcases ρ6 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hp6.2)

private theorem corrEC_extEpoch_gp (L B Δcka : ℕ) (mo : Mode) (π : Policy) (i j : ℕ)
    {Γ : List (Ty (FsSig ℓ Pt))} {P : FsEnv Γ → Prop}
    {esE : Expr OO Γ (FsEsSrcTy ℓ Pt)} {pE : Expr OO Γ .bool}
    (hes : ∀ ρ, P ρ → ExtEpochEs i ((compilePureAuxExpr MB esE).eval ρ))
    (hnoArg : exprHasNoOps (Expr.pair esE pE) = true) :
    gpC P (corrEC (hooksFSC L B Δcka mo j) L π esE pE) (fun _ y => ExtEpochEs i y.2) := by
  dsimp only [corrEC, hooksFSC]
  refine gLet (.pair esE pE) (fun _ x => ExtEpochEs i x.1) hnoArg (fun ρ hp => hes ρ hp) ?_
  refine gIteTriv (gRet _ rfl fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp1.2) ?_
  refine gIteTriv (gRet _ rfl fun ρ1 hp1 => by rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; exact hp1.2) ?_
  exact gBind gp_triv
    (gOptTriv
      (gRet _ rfl fun ρ2 hp2 => by rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hp2.1.2)
      (gRet _ rfl fun ρ3 hp3 => by
        refine pair_esMk_extEpoch _ _ _ _ ρ3 i ?_
        rw [cAfterCorrE_eval_fst]
        rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact hp3.1.2))

private theorem implEC_extEpoch_gp (L B Δcka Δ qep maxSkip : ℕ) (tL : Option ℕ) (π : Policy)
    (i j : ℕ) {Γ : List (Ty (FsSig ℓ Pt))} {P : FsEnv Γ → Prop}
    {esE : Expr OO Γ (FsEsSrcTy ℓ Pt)}
    {qE : Expr OO Γ (ckaSMQ (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))}
    (hes : ∀ ρ, P ρ → ExtEpochEs i ((compilePureAuxExpr MB esE).eval ρ) ∧
                      FsCacheExtInv i ((compilePureAuxExpr MB esE).eval ρ).2.1)
    (hnoArg : exprHasNoOps (Expr.pair esE qE) = true) :
    gpC P (implEC (hooksFSC L B Δcka ⟨false, tL, i⟩ j) L Δ qep maxSkip
        (CryptoGames.SM.Engine.modeCfgEC OO ⟨false, tL, i⟩) π esE qE)
      (fun _ y => ExtEpochEs i y.2) := by
  dsimp only [implEC]
  refine gLet (.pair esE qE) (fun _ x => ExtEpochEs i x.1 ∧ FsCacheExtInv i x.1.2.1) hnoArg
    (fun ρ hp => hes ρ hp) ?_
  refine gSum (.snd (.var .zero)) rfl ?_ ?_
  · refine gSum (.var .zero) rfl ?_ ?_
    · refine gSum (.var .zero) rfl ?_ ?_
      · refine gSum (.var .zero) rfl ?_ ?_
        · exact gBind
            (transmitEC_extEpoch_gp L B Δcka Δ qep ⟨false, tL, i⟩ π i j
              (fun ρ5 hp5 => by rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩⟩; exact hp5.2.1) rfl)
            (gRet _ rfl fun ρ6 hp6 => by rcases ρ6 with _ | ⟨⟨_, _⟩, _⟩; exact hp6.2)
        · exact gBind
            (challEC_extEpoch_gp L B Δcka Δ qep ⟨false, tL, i⟩
              (CryptoGames.SM.Engine.modeCfgEC OO ⟨false, tL, i⟩) π i j
              (fun _ _ _ _ _ hb hm0 hm1 => by
                simp only [CryptoGames.SM.Engine.modeCfgEC, exprHasNoOps, hb, hm0, hm1, Bool.and_self])
              (fun ρ5 hp5 => by rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩⟩; exact hp5.2.1) rfl)
            (gRet _ rfl fun ρ6 hp6 => by rcases ρ6 with _ | ⟨⟨_, _⟩, _⟩; exact hp6.2)
      · exact gBind
          (deliverEC_extEpoch_gp L B Δcka maxSkip tL
            (CryptoGames.SM.Engine.modeCfgEC OO ⟨false, tL, i⟩) i j
            (fun ρ4 hp4 => by rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; exact hp4.2) rfl)
          (gRet _ rfl fun ρ5 hp5 => by rcases ρ5 with _ | ⟨⟨_, _⟩, _⟩; exact hp5.2)
    · exact gBind
        (injectEC_extEpoch_gp L B Δcka Δ qep tL
          (CryptoGames.SM.Engine.modeCfgEC OO ⟨false, tL, i⟩) i j
          (fun ρ3 hp3 => by rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact hp3.2) rfl)
        (gRet _ rfl fun ρ4 hp4 => by rcases ρ4 with _ | ⟨⟨_, _⟩, _⟩; exact hp4.2)
  · exact gBind
      (corrEC_extEpoch_gp L B Δcka ⟨false, tL, i⟩ π i j
        (fun ρ2 hp2 => by rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hp2.2.1) rfl)
      (gRet _ rfl fun ρ3 hp3 => by rcases ρ3 with _ | ⟨⟨_, _⟩, _⟩; exact hp3.2)

private theorem gp_to_postOK {Γ : List (Ty (FsSig ℓ Pt))} {t : Ty (FsSig ℓ Pt)}
    {P : FsEnv Γ → Prop} {c : Comp OO II Γ t}
    {Q : FsEnv Γ → (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) t).denote → Prop}
    (h : gpC P c Q) :
    PostOK w (aEnc ℓ Pt) A P
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxComp MB c)) Q :=
  fun ρ hp _ _ y hy => h ρ hp y hy

/-- Ready-to-plug `handle` `PostOK` for `redFSPrivUniProg` / `redFSPrivUniCoinProg`
(`implUniEC L B Δcka qep maxSkip i .v0 .v1`). -/
theorem implUniEC_handle_extEpoch_post (L B Δcka qep maxSkip i : ℕ)
    {Γ0 : List (Ty (FsSig ℓ Pt))}
    {P : Env (mapCtx (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
      (FsEsSrcTy ℓ Pt :: ckaSMQ (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32) :: Γ0)) → Prop}
    (hP : ∀ ρ, P ρ → ExtEpochEs i (envHd ρ) ∧ FsCacheExtInv i (envHd ρ).2.1) :
    PostOK w (aEnc ℓ Pt) A P
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (compilePureAuxComp MB (implUniEC L B Δcka qep maxSkip i .v0 .v1)))
      (fun _ y => ExtEpochEs i y.2) :=
  gp_to_postOK (implEC_extEpoch_gp L B Δcka (2 + Δcka) qep maxSkip none
    (CryptoGames.SM.Construction.redFsPolUni Δcka i) i 0
    (fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hP _ hp) rfl)

end FsExtEpochProofs

end Computational.Proofs.WordRAM.Session.Fig8SimFsExtEpoch
