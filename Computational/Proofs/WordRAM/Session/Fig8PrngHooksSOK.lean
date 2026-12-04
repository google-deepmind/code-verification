/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs  -- proof-setup: allow-public-import bucket-auth PRNG hooks and init appear in exported theorem statements
public import Computational.Proofs.ReductionDsl.SM.RedPRNG  -- proof-setup: allow-public-import RedPRNG hooks and init appear in exported theorem statements
public import Computational.Proofs.WordRAM.Session.Fig8CkaLiftE  -- proof-setup: allow-public-import liftReC, liftReE, and SessOK appear in exported theorem statements
public import Computational.Proofs.WordRAM.Session.Fig8PrngQueryCerts  -- proof-setup: allow-public-import prngPureAuxBundle, prngCertAns, and prngQC wrappers appear in exported signatures
import Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynSessOK

/-!
# Parametric `SessOK` Hook Certificates for `RedPRNG` & `BucketPRNGAuthDefs` (`Fig8PrngHooksSOK`)

**Not trusted.** Compact parametric `SessOK` certificates for the lifted source hooks and
initialization computations supporting:
* **#46 `redPRNGPriv`** (`RedPRNG` hooks + `initPRNGEStateC`)
* **#43 `redPRNGAuth`** (`BucketPRNGAuthDefs` hooks + `initPRNGBucketAuthEStateC`)

Uses `AutoSessFig8FsDynSessOK` (`cpaExpr_ok_triv`, `cpaComp_ok_triv`, `cpaC_*`, `liftReE_cpa_noOp`)
to discharge trivial-postcondition branches structurally while tracking tight `max` budgets and
exact state/table/ratchet invariants needed by `Fig8SimPrngHooks`.

LEAVES: none (no `sorry`, no axioms beyond the standard three).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (CKAOp CKASamp DHFun ckaHdrTy ckaPsTy ckaSig)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoGames.PRFPRNG (PRNGTag prngIface prngOps prngSig)
open CryptoGames.SM (healedByE isSomeE ltOptE maxN orE partyEnc validGuessE)
open CryptoGames.SM.Engine (cGsInitE cGsTL cGsTy cRecTy mkPartiesE optNatLit realPartyE vpMk vpTy)
open CryptoGames.SM.Construction (Header abortedPartiesE healEpoch initPRNGEStateC
  prngCommitC prngEsTy prngFsRecvC prngFsSendC prngHsTy prngProcessCorrC
  prngRevealC prngStartRecvC prngStartSendC prngVpTy rootPRNGC)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var atomicFig8Ops atomicSessionOps atomicSig)

namespace Computational.Proofs.WordRAM.Session.Fig8PrngHooksSOK

open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
  (initPRNGBucketAuthEStateC isHonestHdrPRNGBucketE lookupPRNGBucketAuthFC pbaTableEntryTy
   pbaTableLookupE postLeakBucketE prngBucketAuthCommitC prngBucketAuthEsTy
   prngBucketAuthForgedHdrRevealC prngBucketAuthFsRecvC prngBucketAuthFsSendC
   prngBucketAuthHsTy prngBucketAuthMainStartRecvC prngBucketAuthRevealC
   prngBucketAuthStartRecvC prngBucketAuthStartSendC resolveCorrRootE
   rootPRNGBucketAuthHybridC)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred exprFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8CkaLiftE (liftReC_compilePureAuxComp_query
  liftReC_compilePureAuxComp_sample liftReE_add liftReE_and liftReE_bool liftReE_caseOpt
  liftReE_compilePureAuxExpr_op liftReE_cons liftReE_eqN liftReE_fst liftReE_ite_u liftReE_letE
  liftReE_lt liftReE_nat liftReE_none liftReE_not liftReE_pair liftReE_snd liftReE_some
  liftReE_tconst liftReE_tget liftReE_tset liftReE_unit)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynSessOK (cpaC_bind cpaC_caseOpt_u
  cpaC_ite_u cpaC_ret cpaCompBud cpaCompSafe cpaComp_ok_triv cpaExprBud cpaExprSafe
  cpaExpr_ok_triv fits_one get_auxVar_cons liftReE_cpa_noOp liftReE_fst_eq liftReE_pair_eq
  liftReE_snd_eq liftReE_some_eq liftReE_tconst_eq liftReE_tget_eq liftReE_tset_eq liftReE_v0
  liftReE_v1 liftReE_v2 liftReE_v3 liftReE_v4)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)

/-- `0 < 2 ^ w` for every `w : ℕ`. -/
theorem fits_zero {w : ℕ} : Fits w 0 := AutoSessFig8FsDynSessOK.fits_zero

/-- Closed tight `max` budget for `rootPRNGBucketAuthHybridC`. -/
@[expose] def pbaRootBudget (L Bup Bproc Bprng Bprf Bcorr BeqI BsK : ℕ) : ℕ :=
  max (Bcorr + 2 * Bup) (max (Bprng + Bcorr)
    (max Bprf (max (Bproc + L * BeqI + BsK) (Bproc + Bcorr))))

/-- Closed tight `max` budget for the inner arms of `prngBucketAuthStartRecvC`. -/
@[expose] def pbaStartRecvBranchBudget (L Brecv Bup Bprf BeqI BsK BfsInitR : ℕ) : ℕ :=
  max (3 * Brecv + 2 * Bup + BfsInitR)
    (max (2 * Brecv + Bprf + BfsInitR) (2 * Brecv + L * BeqI + BsK + BfsInitR))

section PrngHooks

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {KC Γt CCoins T I_t KR RSt K_t SS RS M_t E_t : Type}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + CryptoGames.PRFPRNG.spec RSt I_t K_t)} {hw0 : 0 < w}
  {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt (CryptoGames.PRFPRNG.spec RSt I_t K_t)
      C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt (CryptoGames.PRFPRNG.spec RSt I_t K_t)
      C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt (CryptoGames.PRFPRNG.spec RSt I_t K_t)
        C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt (CryptoGames.PRFPRNG.spec RSt I_t K_t)
        C K Dh encPt encT decT lam I w hw0))}
  {ckaInitA ckaInitB : KC → Γt}
  {ckaSend : Γt → CCoins → Γt × T × I_t} {ckaReceive : Γt → T → Γt × I_t}
  {prngInit : KR → RSt} {prngUp : RSt → I_t → RSt × K_t}
  {fsInitSender : K_t → SS} {fsInitReceiver : K_t → RS}
  {fsSend : SS → Header T → M_t → SS × E_t}
  {fsReceive : RS → Header T → E_t → Option (RS × ℕ × M_t)}
  {eqT : T → T → Bool} {eqI : I_t → I_t → Bool}
  {eqM : M_t → M_t → Bool} {eqE : E_t → E_t → Bool}
  {lamSrc : I_t} {defaultE : E_t}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I_t} {sampK : ProbComp K_t}
  {auxT : Ty (atomicSig ℓ Pt)}

attribute [local simp]
  Expr.v0 Expr.v1 Expr.v2 Expr.v3 Expr.v4
  CryptoGames.SM.leN ReductionDsl.MacroLift.mapVarAux
  CryptoGames.SM.Engine.esMk
  Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsSetCache
  Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsSetFTblAt
  Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsSetCorrRoot
  CryptoGames.SM.Engine.cGsMk CryptoGames.SM.Engine.cGsTL CryptoGames.SM.Engine.cGsEpoch
  CryptoGames.SM.Engine.cGsIdx CryptoGames.SM.Engine.vpMk CryptoGames.SM.Engine.vpId
  CryptoGames.SM.Engine.vpRoot CryptoGames.SM.Engine.vpVS CryptoGames.SM.Engine.vpVR
  CryptoGames.SM.Engine.vpΓ CryptoGames.SM.Engine.vpTcur CryptoGames.SM.Engine.vpTcurNat
  Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsFTbl
  Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsCache
  Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsCorrRoot
  Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsEmptyE

local notation "SP" => prngSig KC Γt CCoins T I_t KR RSt K_t SS RS M_t E_t
local notation "OP" =>
  prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lamSrc defaultE
local notation "IP" =>
  prngIface KC Γt CCoins T I_t KR RSt K_t SS RS M_t E_t sampKR sampKC sampCCoins sampI sampK
local notation "SOK" => SessOK w enc A Wd
local notation "lE" => liftReE C K Dh encPt encT decT lam I hw0
local notation "lC" => liftReC C K Dh encPt encT decT lam I hw0
local notation "PB" =>
  PureAuxBundle SP (atomicSig ℓ Pt) OP (atomicFig8Ops ℓ Pt C Dh encPt encT lam) IP (withAtomicSmp I) auxT
local notation "pbaHs" => @prngBucketAuthHsTy KC Γt CCoins T I_t KR RSt K_t SS RS M_t E_t
local notation "pbaEs" => @prngBucketAuthEsTy KC Γt CCoins T I_t KR RSt K_t SS RS M_t E_t
local macro "OpOK" MB:term:max o:term:max Pre:term:max Post:term:max B:term:max : term =>
  `(SOK (fun ρ => $Pre (envHd ρ) (envHd (envTl ρ))) (lE (PureAuxBundle.opMacro $MB $o))
    (fun ρ y => $Post (envHd ρ) (envHd (envTl ρ)) y) $B)
local macro "OpOKT" MB:term:max o:term:max B:term:max : term =>
  `(SOK (fun _ => True) (lE (PureAuxBundle.opMacro $MB $o)) (fun _ _ => True) $B)
local macro "QOKT" MB:term:max g:term:max B:term:max : term =>
  `(SOK (fun _ => True) (lC (PureAuxBundle.queryMacro $MB $g)) (fun _ _ => True) $B)
local macro "SmpOKT" MB:term:max s:term:max B:term:max : term =>
  `(SOK (fun _ => True) (lC (PureAuxBundle.sampMacro $MB $s)) (fun _ _ => True) $B)

/-! ### §0. Shared internal combinators (`optNatLit`, `validGuessE`, `realPartyE`, `initParties`) -/

private theorem sok_le {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {c} {Q : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : SOK P c Q B) (hB : B ≤ B') :
    SOK P c Q B' := h.conseq (fun _ h => h) (fun _ _ _ h => h) hB

private theorem sok_post {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {c} {Q Q' : Env Γ → t.denote → Prop} {B : ℕ}
    (h : SOK P c Q B) (hQ : ∀ ρ y, P ρ → Q ρ y → Q' ρ y) :
    SOK P c Q' B :=
  h.conseq (fun _ h => h) hQ le_rfl

private theorem sok_post_le {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {c} {Q Q' : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : SOK P c Q B) (hQ : ∀ ρ y, P ρ → Q ρ y → Q' ρ y) (hB : B ≤ B') :
    SOK P c Q' B' :=
  h.conseq (fun _ h => h) hQ hB

private theorem cpaE_op_triv_pre (MB : PB) {Γ : List (Ty SP)} (o : (OP).Op)
    (a : Expr OP Γ ((OP).dom o))
    {P : Env (mapCtx MB.fSort auxT Γ) → Prop}
    {Qa : Env (mapCtx MB.fSort auxT Γ) → (mapTy MB.fSort ((OP).dom o)).denote → Prop}
    {OpPost : (mapTy MB.fSort ((OP).dom o)).denote → auxT.denote →
      (mapTy MB.fSort ((OP).cod o)).denote → Prop}
    {Q : Env (mapCtx MB.fSort auxT Γ) → (mapTy MB.fSort ((OP).cod o)).denote → Prop}
    {Ba Bop : ℕ}
    (hop : OpOK MB o (fun _ _ => True) OpPost Bop)
    (ha : SOK P (lE (compilePureAuxExpr MB a)) Qa Ba)
    (hpost : ∀ ρ x y, P ρ → Qa ρ x → OpPost x (ρ.get (auxVar MB.fSort auxT Γ)) y → Q ρ y) :
    SOK P (lE (compilePureAuxExpr MB (.op (O := OP) o a))) Q (Ba + Bop) :=
  liftReE_compilePureAuxExpr_op (OpPre := fun _ _ => True) (OpPost := OpPost)
    MB o a ha hop (fun _ _ _ _ => trivial) hpost

private theorem cpaE_op_ex (MB : PB) {Γ : List (Ty SP)} (o : (OP).Op)
    (a : Expr OP Γ ((OP).dom o))
    {P : Env (mapCtx MB.fSort auxT Γ) → Prop}
    {Qa : Env (mapCtx MB.fSort auxT Γ) → (mapTy MB.fSort ((OP).dom o)).denote → Prop}
    {OpPost : (mapTy MB.fSort ((OP).dom o)).denote → auxT.denote →
      (mapTy MB.fSort ((OP).cod o)).denote → Prop}
    {Ba Bop : ℕ}
    (hop : OpOK MB o (fun _ _ => True) OpPost Bop)
    (ha : SOK P (lE (compilePureAuxExpr MB a)) Qa Ba) :
    SOK P (lE (compilePureAuxExpr MB (.op (O := OP) o a)))
      (fun ρ y => ∃ x, OpPost x (ρ.get (auxVar MB.fSort auxT Γ)) y) (Ba + Bop) :=
  liftReE_compilePureAuxExpr_op (OpPre := fun _ _ => True) (OpPost := OpPost)
    MB o a ha hop (fun _ _ _ _ => trivial) (fun _ x _ _ _ hy => ⟨x, hy⟩)

private theorem cpaE_optNatLit_safe {Γ : List (Ty SP)} (o : Option ℕ)
    (ho : ∀ m, o = some m → Fits w m) (opP : (OP).Op → Prop) :
    cpaExprSafe w opP (optNatLit (O' := OP) (Γ' := Γ) o) := by
  cases o with
  | none => trivial
  | some m => exact ho m rfl

private theorem cpaE_optNatLit_bud {Γ : List (Ty SP)} (o : Option ℕ) (opB : (OP).Op → ℕ) :
    cpaExprBud opB (optNatLit (O' := OP) (Γ' := Γ) o) = 0 := by
  cases o <;> rfl

private theorem cpaE_validGuessE_triv (MB : PB) {Γ : List (Ty SP)}
    {P : Env (mapCtx MB.fSort auxT Γ) → Prop} (Δ : ℕ) (tL : Option ℕ)
    (hΔ : Fits w Δ) (htL : ∀ m, tL = some m → Fits w m ∧ Fits w (m + Δ))
    {tE : Expr OP Γ .nat} {Bt : ℕ}
    (ht : SOK P (lE (compilePureAuxExpr MB tE)) (fun _ _ => True) Bt) :
    SOK P (lE (compilePureAuxExpr MB (validGuessE Δ (optNatLit tL) tE)))
      (fun _ _ => True) Bt := by
  dsimp only [validGuessE, healedByE, CryptoGames.SM.leN]
  have hOpt : SOK P (lE (compilePureAuxExpr MB (optNatLit (O' := OP) (Γ' := Γ) tL)))
      (fun _ (o : Option ℕ) => o = tL) 0 := by
    cases tL with
    | none => exact liftReE_none P
    | some m => exact liftReE_some_eq (liftReE_nat P m (htL m rfl).1)
  apply sok_le
  · cpa_letE
    · exact liftReE_pair hOpt ht
    · refine liftReE_caseOpt (Qa := fun (ρ' : Env (mapCtx MB.fSort auxT (.prod (.opt .nat) .nat :: Γ))) x => (envHd ρ').1 = some x)
        (liftReE_fst_eq (liftReE_v0 _)) (fun _ _ _ h => h.symm)
        ((liftReE_bool _ true).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl) ?_
      refine (liftReE_not (liftReE_lt (liftReE_snd_eq (liftReE_v1 _))
        (liftReE_add (liftReE_v0 _) (liftReE_nat _ Δ hΔ) ?_))).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
      intro ρ'' x y ⟨⟨_, ho, _⟩, hsome⟩ hx hy
      subst hx hy
      exact (htL (envHd ρ'') (ho.symm.trans hsome)).2
  · omega

private theorem cpaE_realPartyE_det (MB : PB) {Γ : List (Ty SP)}
    {P : Env (mapCtx MB.fSort auxT Γ) → Prop}
    {vpE : Expr OP Γ prngVpTy} {σE : Expr OP Γ (.base .sig)}
    {fvp : Env (mapCtx MB.fSort auxT Γ) → (mapTy MB.fSort prngVpTy).denote}
    (hvp : SOK P (lE (compilePureAuxExpr MB vpE)) (fun ρ vp => vp = fvp ρ) 0)
    (hσ : SOK P (lE (compilePureAuxExpr MB σE)) (fun _ _ => True) 0) :
    SOK P (lE (compilePureAuxExpr MB
        (realPartyE vpE (.fst (.snd (.snd (.snd (.snd vpE))))) σE
          (.fst (.snd (.snd vpE))) (.fst (.snd (.snd (.snd vpE)))))))
      (fun ρ st => ∃ σ, st = ((fvp ρ).1, σ, (fvp ρ).2.2.1, (fvp ρ).2.2.2.1,
        (fvp ρ).2.2.2.2.1, (fvp ρ).2.2.2.2.2.1, (fvp ρ).2.2.2.2.2.2)) 0 := by
  dsimp only [realPartyE]
  have hγ := liftReE_fst_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq hvp))))
  have hvS := liftReE_fst_eq (liftReE_snd_eq (liftReE_snd_eq hvp))
  have hvR := liftReE_fst_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq hvp)))
  apply sok_le
  · cpa_letE
    · exact liftReE_pair hvp (liftReE_pair hγ (liftReE_pair hσ (liftReE_pair hvS hvR)))
    · cpa_noOp
      · intro _ _ _; simp [compilePureAuxExpr, exprFitsW]
      · intro ρ' hP _
        cases ρ' with | cons x ρ0 =>
        obtain ⟨_, h1, h2, _, h4, h5⟩ := hP
        refine ⟨x.2.2.1, ?_⟩
        dsimp [compilePureAuxExpr, Expr.eval, Env.get, envHd, envTl] at h1 h2 h4 h5 ⊢
        rw [h1, h2, h4, h5]
  · omega

private theorem cpaE_cGsInitE (MB : PB) {Γ : List (Ty SP)}
    {P : Env (mapCtx MB.fSort auxT Γ) → Prop}
    {vAE vBE : Expr OP Γ prngVpTy} {bE : Expr OP Γ .bool}
    {QvA QvB : Env (mapCtx MB.fSort auxT Γ) → (mapTy MB.fSort prngVpTy).denote → Prop}
    {BvA BvB Bb : ℕ}
    (hvA : SOK P (lE (compilePureAuxExpr MB vAE)) QvA BvA)
    (hvB : SOK P (lE (compilePureAuxExpr MB vBE)) QvB BvB)
    (hb : SOK P (lE (compilePureAuxExpr MB bE)) (fun _ _ => True) Bb) :
    SOK P (lE (compilePureAuxExpr MB (cGsInitE vAE vBE bE)))
      (fun ρ g => ∃ vA vB b, QvA ρ vA ∧ QvB ρ vB ∧
        g = ((vA, vB), b, false, (0, 0), (0, 0), none, [], [],
          ((fun _ _ => false), (fun _ _ => false)), ((fun _ => 0), (fun _ => 0)), [], []))
      (BvA + BvB + Bb) := by
  dsimp only [cGsInitE, CryptoGames.SM.Engine.cGsMk]
  apply sok_post_le
  · cpa_pair
    · cpa_pair; exact hvA; exact hvB
    · cpa_pair
      · exact hb
      · refine (liftReE_cpa_noOp MB _ rfl (Q := fun _ r =>
          r = (false, (0, 0), (0, 0), none, [], [],
            ((fun _ _ => false), (fun _ _ => false)), ((fun _ => 0), (fun _ => 0)), [], []))
          (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, fits_zero])
          (fun _ _ _ => rfl))
  · rintro ρ ⟨⟨vA, vB⟩, b, rest⟩ _ ⟨⟨hvA', hvB'⟩, _, hr⟩
    exact ⟨vA, vB, b, hvA', hvB', by dsimp only at hr; rw [hr]⟩
  · omega

private theorem cpaE_abortedPartiesE (MB : PB) {Γ : List (Ty SP)}
    {P : Env (mapCtx MB.fSort auxT Γ) → Prop}
    {γAE γBE : Expr OP Γ (.base .γ)} {BγA BγB : ℕ}
    (hγA : SOK P (lE (compilePureAuxExpr MB γAE)) (fun _ _ => True) BγA)
    (hγB : SOK P (lE (compilePureAuxExpr MB γBE)) (fun _ _ => True) BγB) :
    SOK P (lE (compilePureAuxExpr MB (abortedPartiesE γAE γBE)))
      (fun _ y => ∃ γA γB,
        y = ((partyEnc .A, none, none, (fun _ => none), γA, none, 0),
             (partyEnc .B, none, none, (fun _ => none), γB, none, 0)))
      (BγA + BγB) := by
  dsimp only [abortedPartiesE, vpMk]
  have htail : SOK P (lE (compilePureAuxExpr MB
      (.pair (.none : Expr OP Γ (.opt (.base .t))) (.nat 0))))
      (fun _ x => x = (none, 0)) 0 :=
    liftReE_cpa_noOp MB _ rfl (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW, fits_zero])
      (fun _ _ _ => rfl)
  have h1 : SOK P (lE (compilePureAuxExpr MB
      (.pair (.bool (partyEnc .A)) (.pair (.none : Expr OP Γ (.opt (.base .sig)))
        (.pair (.none : Expr OP Γ (.opt (.base .ss)))
          (.pair (.tconst (.none : Expr OP Γ (.opt (.base .rs))))
            (.pair γAE (.pair (.none : Expr OP Γ (.opt (.base .t))) (.nat 0)))))))))
      (fun _ v => ∃ γA, v = (partyEnc .A, none, none, (fun _ => none), γA, none, 0)) BγA := by
    refine (liftReE_pair (liftReE_bool P (partyEnc .A))
      (liftReE_pair (liftReE_none (t := MB.fSort .sig) P)
        (liftReE_pair (liftReE_none (t := MB.fSort .ss) P)
          (liftReE_pair (liftReE_tconst_eq (liftReE_none (t := MB.fSort .rs) P))
            (liftReE_pair hγA htail))))).conseq (fun _ h => h) ?_ (by omega)
    rintro _ ⟨a1, a2, a3, a4, γA, a6, a7⟩ _ ⟨h1, h2, h3, h4, _, h67⟩
    dsimp only at h1 h2 h3 h4 h67
    rcases Prod.mk.inj h67 with ⟨h6, h7⟩
    subst h1 h2 h3 h4 h6 h7; exact ⟨γA, rfl⟩
  have h2 : SOK P (lE (compilePureAuxExpr MB
      (.pair (.bool (partyEnc .B)) (.pair (.none : Expr OP Γ (.opt (.base .sig)))
        (.pair (.none : Expr OP Γ (.opt (.base .ss)))
          (.pair (.tconst (.none : Expr OP Γ (.opt (.base .rs))))
            (.pair γBE (.pair (.none : Expr OP Γ (.opt (.base .t))) (.nat 0)))))))))
      (fun _ v => ∃ γB, v = (partyEnc .B, none, none, (fun _ => none), γB, none, 0)) BγB := by
    refine (liftReE_pair (liftReE_bool P (partyEnc .B))
      (liftReE_pair (liftReE_none (t := MB.fSort .sig) P)
        (liftReE_pair (liftReE_none (t := MB.fSort .ss) P)
          (liftReE_pair (liftReE_tconst_eq (liftReE_none (t := MB.fSort .rs) P))
            (liftReE_pair hγB htail))))).conseq (fun _ h => h) ?_ (by omega)
    rintro _ ⟨a1, a2, a3, a4, γB, a6, a7⟩ _ ⟨h1, h2, h3, h4, _, h67⟩
    dsimp only at h1 h2 h3 h4 h67
    rcases Prod.mk.inj h67 with ⟨h6, h7⟩
    subst h1 h2 h3 h4 h6 h7; exact ⟨γB, rfl⟩
  exact (liftReE_pair h1 h2).conseq (fun _ h => h)
    (fun _ _ _ ⟨⟨γA, hA⟩, ⟨γB, hB⟩⟩ => ⟨γA, γB, Prod.ext hA hB⟩) le_rfl

private theorem cpaE_mkPartiesE (MB : PB) {Γ : List (Ty SP)}
    {P : Env (mapCtx MB.fSort auxT Γ) → Prop}
    {γAE γBE : Expr OP Γ (.base .γ)} {σE : Expr OP Γ (.opt (.base .sig))}
    {ssBE : Expr OP Γ (.base .ss)} {rsAE : Expr OP Γ (.base .rs)}
    {Qσ : Env (mapCtx MB.fSort auxT Γ) → Option (MB.fSort .sig).denote → Prop}
    {Qss : Env (mapCtx MB.fSort auxT Γ) → (MB.fSort .ss).denote → Prop}
    {Qrs : Env (mapCtx MB.fSort auxT Γ) → (MB.fSort .rs).denote → Prop}
    {BγA BγB Bσ Bss Brs : ℕ}
    (hγA : SOK P (lE (compilePureAuxExpr MB γAE)) (fun _ _ => True) BγA)
    (hγB : SOK P (lE (compilePureAuxExpr MB γBE)) (fun _ _ => True) BγB)
    (hσ : SOK P (lE (compilePureAuxExpr MB σE)) Qσ Bσ)
    (hss : SOK P (lE (compilePureAuxExpr MB ssBE)) Qss Bss)
    (hrs : SOK P (lE (compilePureAuxExpr MB rsAE)) Qrs Brs) :
    SOK P (lE (compilePureAuxExpr MB (mkPartiesE γAE γBE σE ssBE rsAE)))
      (fun ρ y => ∃ γA γB σ ssB rsA, Qσ ρ σ ∧ Qss ρ ssB ∧ Qrs ρ rsA ∧
        y = ((partyEnc .A, σ, none, (fun j => if j = 0 then some rsA else none), γA, none, 0),
             (partyEnc .B, σ, some ssB, (fun _ => none), γB, none, 0)))
      (BγA + BγB + Bσ + Bss + Brs) := by
  dsimp only [mkPartiesE]
  apply sok_le
  · cpa_letE
    · exact liftReE_pair hγA (liftReE_pair hγB (liftReE_pair hσ (liftReE_pair hss hrs)))
    · cpa_noOp
      · intro _ _ _; simp [compilePureAuxExpr, exprFitsW, fits_zero]
      · intro ρ' hP _
        cases ρ' with | cons x ρ0 =>
        obtain ⟨_, _, _, hσ', hss', hrs'⟩ := hP
        refine ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, hσ', hss', hrs', ?_⟩
        dsimp [compilePureAuxExpr, Expr.eval, Env.get, envHd, envTl]
        refine Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)))) rfl
        funext j; rfl
  · omega

/-- Shared `caseOpt stepOpt` body for BOTH `initPRNGEStateC` and `initPRNGBucketAuthEStateC`. -/
private theorem initPartiesBody_sessOK (MB : PB) {hsT : Ty SP} {Γ : List (Ty SP)}
    {P : Env (mapCtx MB.fSort auxT Γ) → Prop}
    {bE : Expr OP Γ .bool} {kcE : Expr OP Γ (.base .kc)}
    {stepE : Expr OP Γ (.opt (.prod (.opt (.base .sig)) (.base .k)))}
    {hE : Expr OP Γ hsT}
    {Qh : Env (mapCtx MB.fSort auxT Γ) → (mapTy MB.fSort hsT).denote → Prop}
    {FsInitSPost : (MB.fSort .k).denote → auxT.denote → (MB.fSort .ss).denote → Prop}
    {FsInitRPost : (MB.fSort .k).denote → auxT.denote → (MB.fSort .rs).denote → Prop}
    {BinitA BinitB BfsInitS BfsInitR : ℕ}
    {bE' : Expr OP (.prod (.opt (.base .sig)) (.base .k) :: Γ) .bool}
    {kcE' : Expr OP (.prod (.opt (.base .sig)) (.base .k) :: Γ) (.base .kc)}
    {hE' : Expr OP (.prod (.opt (.base .sig)) (.base .k) :: Γ) hsT}
    (hinitA : OpOKT MB CKAOp.ckaInitA BinitA)
    (hinitB : OpOKT MB CKAOp.ckaInitB BinitB)
    (hfsInitS : OpOK MB CKAOp.fsInitSender (fun _ _ => True) FsInitSPost BfsInitS)
    (hfsInitR : OpOK MB CKAOp.fsInitReceiver (fun _ _ => True) FsInitRPost BfsInitR)
    (hb : SOK P (lE (compilePureAuxExpr MB bE)) (fun _ _ => True) 0)
    (hkc : SOK P (lE (compilePureAuxExpr MB kcE)) (fun _ _ => True) 0)
    (hstep : SOK P (lE (compilePureAuxExpr MB stepE)) (fun _ _ => True) 0)
    (hh : SOK P (lE (compilePureAuxExpr MB hE)) Qh 0)
    (hb' : SOK (fun ρ' => P (envTl ρ')) (lE (compilePureAuxExpr MB bE')) (fun _ _ => True) 0)
    (hkc' : SOK (fun ρ' => P (envTl ρ')) (lE (compilePureAuxExpr MB kcE')) (fun _ _ => True) 0)
    (hh' : SOK (fun ρ' => P (envTl ρ')) (lE (compilePureAuxExpr MB hE')) (fun ρ' h => Qh (envTl ρ') h) 0) :
    SOK P (lC (compilePureAuxComp MB (.caseOpt stepE
      (.ret (.pair (cGsInitE
          (.fst (abortedPartiesE (.op (O := OP) CKAOp.ckaInitA kcE) (.op (O := OP) CKAOp.ckaInitB kcE)))
          (.snd (abortedPartiesE (.op (O := OP) CKAOp.ckaInitA kcE) (.op (O := OP) CKAOp.ckaInitB kcE))) bE)
        (.pair hE (.bool true))))
      (.ret (.pair (cGsInitE
          (.fst (mkPartiesE (.op (O := OP) CKAOp.ckaInitA kcE') (.op (O := OP) CKAOp.ckaInitB kcE')
            (.fst (.var .zero)) (.op (O := OP) CKAOp.fsInitSender (.snd (.var .zero)))
            (.op (O := OP) CKAOp.fsInitReceiver (.snd (.var .zero)))))
          (.snd (mkPartiesE (.op (O := OP) CKAOp.ckaInitA kcE') (.op (O := OP) CKAOp.ckaInitB kcE')
            (.fst (.var .zero)) (.op (O := OP) CKAOp.fsInitSender (.snd (.var .zero)))
            (.op (O := OP) CKAOp.fsInitReceiver (.snd (.var .zero))))) bE')
        (.pair hE' (.bool false)))))))
      (fun ρ es => Qh ρ es.2.1 ∧
        ((∃ b γA γB,
          es.1 = (((partyEnc .A, none, none, (fun _ => none), γA, none, 0),
                   (partyEnc .B, none, none, (fun _ => none), γB, none, 0)),
                  b, false, (0, 0), (0, 0), none, [], [],
                  ((fun _ _ => false), (fun _ _ => false)), ((fun _ => 0), (fun _ => 0)), [], [])) ∨
        (∃ b γA γB σv kVal ssB rsA,
          FsInitSPost kVal (ρ.get (auxVar MB.fSort auxT Γ)) ssB ∧
          FsInitRPost kVal (ρ.get (auxVar MB.fSort auxT Γ)) rsA ∧
          es.1 = (((partyEnc .A, σv, none, (fun j => if j = 0 then some rsA else none), γA, none, 0),
                   (partyEnc .B, σv, some ssB, (fun _ => none), γB, none, 0)),
                  b, false, (0, 0), (0, 0), none, [], [],
                  ((fun _ _ => false), (fun _ _ => false)), ((fun _ => 0), (fun _ => 0)), [], []))))
      (2 * (BinitA + BinitB + BfsInitS + BfsInitR)) := by
  apply sok_le
  · cpa_caseOpt_u
    · exact hstep
    · cpa_ret; apply sok_post
      · cpa_pair
        · have hA := liftReE_compilePureAuxExpr_op (OpPre := fun _ _ => True) (OpPost := fun _ _ _ => True)
            MB CKAOp.ckaInitA kcE hkc hinitA (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
          have hB := liftReE_compilePureAuxExpr_op (OpPre := fun _ _ => True) (OpPost := fun _ _ _ => True)
            MB CKAOp.ckaInitB kcE hkc hinitB (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
          have hAb := cpaE_abortedPartiesE MB hA hB
          exact cpaE_cGsInitE MB (liftReE_fst hAb) (liftReE_snd hAb) hb
        · exact liftReE_pair hh (liftReE_bool P true)
      · rintro ρ ⟨g, h, ab⟩ _ ⟨⟨vA, vB, b, ⟨_, ⟨γA, _, h1⟩, hvA⟩, ⟨_, ⟨_, γB, h2⟩, hvB⟩, hg⟩, hh0, _⟩
        subst h1 h2; dsimp only at hvA hvB; subst hvA hvB
        exact ⟨hh0, Or.inl ⟨b, γA, γB, hg⟩⟩
    · cpa_ret; apply sok_post
      · cpa_pair
        · let P' : Env (mapCtx MB.fSort auxT (.prod (.opt (.base .sig)) (.base .k) :: Γ)) → Prop :=
            fun ρ' => P (envTl ρ')
          have hA := liftReE_compilePureAuxExpr_op (OpPre := fun _ _ => True) (OpPost := fun _ _ _ => True)
            MB CKAOp.ckaInitA kcE' hkc' hinitA (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
          have hB := liftReE_compilePureAuxExpr_op (OpPre := fun _ _ => True) (OpPost := fun _ _ _ => True)
            MB CKAOp.ckaInitB kcE' hkc' hinitB (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
          have hS := liftReE_compilePureAuxExpr_op (Γ := .prod (.opt (.base .sig)) (.base .k) :: Γ)
            (OpPre := fun _ _ => True) (OpPost := FsInitSPost)
            (Q := fun ρ' ss => FsInitSPost (envHd ρ').2 ((envTl ρ').get (auxVar MB.fSort auxT Γ)) ss)
            MB CKAOp.fsInitSender (.snd (.var .zero)) (liftReE_snd_eq (liftReE_v0 P')) hfsInitS
            (fun _ _ _ _ => trivial)
            (fun ρ' _ _ _ hx hy => by subst hx; rw [get_auxVar_cons] at hy; exact hy)
          have hR := liftReE_compilePureAuxExpr_op (Γ := .prod (.opt (.base .sig)) (.base .k) :: Γ)
            (OpPre := fun _ _ => True) (OpPost := FsInitRPost)
            (Q := fun ρ' rs => FsInitRPost (envHd ρ').2 ((envTl ρ').get (auxVar MB.fSort auxT Γ)) rs)
            MB CKAOp.fsInitReceiver (.snd (.var .zero)) (liftReE_snd_eq (liftReE_v0 P')) hfsInitR
            (fun _ _ _ _ => trivial)
            (fun ρ' _ _ _ hx hy => by subst hx; rw [get_auxVar_cons] at hy; exact hy)
          have hMk := cpaE_mkPartiesE MB (σE := .fst (.var .zero)) hA hB (liftReE_fst_eq (liftReE_v0 P')) hS hR
          apply cpaE_cGsInitE MB (Γ := .prod (.opt (.base .sig)) (.base .k) :: Γ)
          · exact liftReE_fst hMk
          · exact liftReE_snd hMk
          · exact hb'
        · exact liftReE_pair hh' (liftReE_bool _ false)
      · rintro ρ' ⟨g, h, ab⟩ _ ⟨⟨vA, vB, b, ⟨_, ⟨γA, _, σ1, _, rsA, hσ1, _, hR1, h1⟩, hvA⟩,
          ⟨_, ⟨_, γB, σ2, ssB, _, hσ2, hS2, _, h2⟩, hvB⟩, hg⟩, hh0, _⟩
        subst h1 h2 hσ1 hσ2 hvA hvB
        exact ⟨hh0, Or.inr ⟨b, γA, γB, (envHd ρ').1, (envHd ρ').2, ssB, rsA, hS2, hR1, hg⟩⟩
  · omega

private theorem fsSendHook_sessOK (MB : PB) {hsT : Ty SP} {Γ : List (Ty SP)}
    {P : Env (mapCtx MB.fSort auxT Γ) → Prop}
    {hE : Expr OP Γ hsT} {ssE : Expr OP Γ (.base .ss)}
    {hdrE : Expr OP Γ (ckaHdrTy KC Γt CCoins T I_t KR RSt K_t SS RS M_t E_t)}
    {mE : Expr OP Γ (.base .msg)}
    {Qh : Env (mapCtx MB.fSort auxT Γ) → (mapTy MB.fSort hsT).denote → Prop}
    {Qss : Env (mapCtx MB.fSort auxT Γ) → (MB.fSort .ss).denote → Prop}
    {Qhdr : Env (mapCtx MB.fSort auxT Γ) → (ℕ × Option (MB.fSort .t).denote) → Prop}
    {Qm : Env (mapCtx MB.fSort auxT Γ) → (MB.fSort .msg).denote → Prop}
    {OpPre : (MB.fSort .ss).denote × (ℕ × Option (MB.fSort .t).denote) × (MB.fSort .msg).denote →
      auxT.denote → Prop}
    {OpPost : (MB.fSort .ss).denote × (ℕ × Option (MB.fSort .t).denote) × (MB.fSort .msg).denote →
      auxT.denote → (MB.fSort .ss).denote × (MB.fSort .ct).denote → Prop}
    {Bh Bss Bhdr Bm Bop : ℕ}
    (hh : SOK P (lE (compilePureAuxExpr MB hE)) Qh Bh)
    (hss : SOK P (lE (compilePureAuxExpr MB ssE)) Qss Bss)
    (hhdr : SOK P (lE (compilePureAuxExpr MB hdrE)) Qhdr Bhdr)
    (hm : SOK P (lE (compilePureAuxExpr MB mE)) Qm Bm)
    (hfsS : OpOK MB CKAOp.fsSend OpPre OpPost Bop)
    (hpre : ∀ ρ ss hdr m, P ρ → Qss ρ ss → Qhdr ρ hdr → Qm ρ m →
      OpPre (ss, hdr, m) (ρ.get (auxVar MB.fSort auxT Γ))) :
    SOK P (lC (compilePureAuxComp MB
        (.ret (.pair (.some (.op (O := OP) CKAOp.fsSend (.pair ssE (.pair hdrE mE)))) hE))))
      (fun ρ y => ∃ ss hdr m sc h, Qss ρ ss ∧ Qhdr ρ hdr ∧ Qm ρ m ∧ Qh ρ h ∧
        OpPost (ss, hdr, m) (ρ.get (auxVar MB.fSort auxT Γ)) sc ∧ y = (some sc, h))
      (Bh + Bss + Bhdr + Bm + Bop) := by
  have hop := liftReE_compilePureAuxExpr_op (OpPre := OpPre) (OpPost := OpPost)
    (Q := fun ρ sc => ∃ ss hdr m, Qss ρ ss ∧ Qhdr ρ hdr ∧ Qm ρ m ∧
      OpPost (ss, hdr, m) (ρ.get (auxVar MB.fSort auxT Γ)) sc)
    MB CKAOp.fsSend (.pair ssE (.pair hdrE mE)) (liftReE_pair hss (liftReE_pair hhdr hm)) hfsS
    (fun ρ ⟨ss, hdr, m⟩ hP ⟨h1, h2, h3⟩ => hpre ρ ss hdr m hP h1 h2 h3)
    (fun _ ⟨ss, hdr, m⟩ _ _ ⟨h1, h2, h3⟩ hy => ⟨ss, hdr, m, h1, h2, h3, hy⟩)
  refine (cpaC_ret MB (liftReE_pair (liftReE_some hop) hh)).conseq (fun _ h => h) ?_ (by omega)
  rintro ρ ⟨sc?, h⟩ _ ⟨⟨sc, ⟨ss, hdr, m, h1, h2, h3, hpost⟩, hsome⟩, hh'⟩
  exact ⟨ss, hdr, m, sc, h, h1, h2, h3, hh', hpost, Prod.ext hsome rfl⟩

private theorem fsRecvHook_sessOK (MB : PB) (B : ℕ) {hsT : Ty SP} {Γ : List (Ty SP)}
    {P : Env (mapCtx MB.fSort auxT Γ) → Prop}
    {hE : Expr OP Γ hsT} {rsE : Expr OP Γ (.base .rs)}
    {hdrE : Expr OP Γ (ckaHdrTy KC Γt CCoins T I_t KR RSt K_t SS RS M_t E_t)}
    {eE : Expr OP Γ (.base .ct)}
    {Qh : Env (mapCtx MB.fSort auxT Γ) → (mapTy MB.fSort hsT).denote → Prop}
    {Qrs : Env (mapCtx MB.fSort auxT Γ) → (MB.fSort .rs).denote → Prop}
    {Qhdr : Env (mapCtx MB.fSort auxT Γ) → (ℕ × Option (MB.fSort .t).denote) → Prop}
    {Qe : Env (mapCtx MB.fSort auxT Γ) → (MB.fSort .ct).denote → Prop}
    {OpPre : (MB.fSort .rs).denote × (ℕ × Option (MB.fSort .t).denote) × (MB.fSort .ct).denote →
      auxT.denote → Prop}
    {OpPost : (MB.fSort .rs).denote × (ℕ × Option (MB.fSort .t).denote) × (MB.fSort .ct).denote →
      auxT.denote → Option ((MB.fSort .rs).denote × ℕ × (MB.fSort .msg).denote) → Prop}
    {Bh Brs Bhdr Be Bop : ℕ}
    (hh : SOK P (lE (compilePureAuxExpr MB hE)) Qh Bh)
    (hrs : SOK P (lE (compilePureAuxExpr MB rsE)) Qrs Brs)
    (hhdr : SOK P (lE (compilePureAuxExpr MB hdrE)) Qhdr Bhdr)
    (he : SOK P (lE (compilePureAuxExpr MB eE)) Qe Be)
    (hfsR : OpOK MB (CKAOp.fsReceive B) OpPre OpPost Bop)
    (hpre : ∀ ρ rs hdr e, P ρ → Qrs ρ rs → Qhdr ρ hdr → Qe ρ e →
      OpPre (rs, hdr, e) (ρ.get (auxVar MB.fSort auxT Γ))) :
    SOK P (lC (compilePureAuxComp MB
        (.ret (.pair (.some (.op (O := OP) (CKAOp.fsReceive B) (.pair rsE (.pair hdrE eE)))) hE))))
      (fun ρ y => ∃ rs hdr e r h, Qrs ρ rs ∧ Qhdr ρ hdr ∧ Qe ρ e ∧ Qh ρ h ∧
        OpPost (rs, hdr, e) (ρ.get (auxVar MB.fSort auxT Γ)) r ∧ y = (some r, h))
      (Bh + Brs + Bhdr + Be + Bop) := by
  have hop := liftReE_compilePureAuxExpr_op (OpPre := OpPre) (OpPost := OpPost)
    (Q := fun ρ r => ∃ rs hdr e, Qrs ρ rs ∧ Qhdr ρ hdr ∧ Qe ρ e ∧
      OpPost (rs, hdr, e) (ρ.get (auxVar MB.fSort auxT Γ)) r)
    MB (CKAOp.fsReceive B) (.pair rsE (.pair hdrE eE)) (liftReE_pair hrs (liftReE_pair hhdr he)) hfsR
    (fun ρ ⟨rs, hdr, e⟩ hP ⟨h1, h2, h3⟩ => hpre ρ rs hdr e hP h1 h2 h3)
    (fun _ ⟨rs, hdr, e⟩ _ _ ⟨h1, h2, h3⟩ hy => ⟨rs, hdr, e, h1, h2, h3, hy⟩)
  refine (cpaC_ret MB (liftReE_pair (liftReE_some hop) hh)).conseq (fun _ h => h) ?_ (by omega)
  rintro ρ ⟨r?, h⟩ _ ⟨⟨r, ⟨rs, hdr, e, h1, h2, h3, hpost⟩, hsome⟩, hh'⟩
  exact ⟨rs, hdr, e, r, h, h1, h2, h3, hh', hpost, Prod.ext hsome rfl⟩

/-! ### §1. `#46` (`RedPRNG`) Hook & Init Certificates -/

/-- Parametric `SessOK` for lifted **`prngFsSendC`**. -/
theorem prngFsSendC_sessOK (MB : PB) {Γ : List (Ty SP)}
    {P : Env (mapCtx MB.fSort auxT Γ) → Prop}
    {hE : Expr OP Γ prngHsTy} {ctxE : Expr OP Γ (cGsTy prngVpTy)}
    {pE : Expr OP Γ .bool} {tE : Expr OP Γ .nat}
    {ssE : Expr OP Γ (.base .ss)}
    {hdrE : Expr OP Γ (ckaHdrTy KC Γt CCoins T I_t KR RSt K_t SS RS M_t E_t)}
    {mE : Expr OP Γ (.base .msg)}
    {pairE : Expr OP Γ (.opt (.prod (.base .msg) (.base .msg)))}
    {Qh Qss Qhdr Qm}
    {OpPre : (MB.fSort .ss).denote × (ℕ × Option (MB.fSort .t).denote) × (MB.fSort .msg).denote →
      auxT.denote → Prop}
    {OpPost : (MB.fSort .ss).denote × (ℕ × Option (MB.fSort .t).denote) × (MB.fSort .msg).denote →
      auxT.denote → (MB.fSort .ss).denote × (MB.fSort .ct).denote → Prop}
    {Bh Bss Bhdr Bm Bop : ℕ}
    (hh : SOK P (lE (compilePureAuxExpr MB hE)) Qh Bh)
    (hss : SOK P (lE (compilePureAuxExpr MB ssE)) Qss Bss)
    (hhdr : SOK P (lE (compilePureAuxExpr MB hdrE)) Qhdr Bhdr)
    (hm : SOK P (lE (compilePureAuxExpr MB mE)) Qm Bm)
    (hfsS : OpOK MB CKAOp.fsSend OpPre OpPost Bop)
    (hpre : ∀ ρ ss hdr m, P ρ → Qss ρ ss → Qhdr ρ hdr → Qm ρ m →
      OpPre (ss, hdr, m) (ρ.get (auxVar MB.fSort auxT Γ))) :
    SOK P (lC (compilePureAuxComp MB (prngFsSendC hE ctxE pE tE ssE hdrE mE pairE)))
      (fun ρ y => ∃ ss hdr m sc h, Qss ρ ss ∧ Qhdr ρ hdr ∧ Qm ρ m ∧ Qh ρ h ∧
        OpPost (ss, hdr, m) (ρ.get (auxVar MB.fSort auxT Γ)) sc ∧ y = (some sc, h))
      (Bh + Bss + Bhdr + Bm + Bop) :=
  fsSendHook_sessOK MB hh hss hhdr hm hfsS hpre

/-- Parametric `SessOK` for lifted **`prngFsRecvC`**. -/
theorem prngFsRecvC_sessOK (MB : PB) (B : ℕ) {Γ : List (Ty SP)}
    {P : Env (mapCtx MB.fSort auxT Γ) → Prop}
    {hE : Expr OP Γ prngHsTy} {ctxE : Expr OP Γ (cGsTy prngVpTy)}
    {pE : Expr OP Γ .bool} {tE : Expr OP Γ .nat}
    {rsE : Expr OP Γ (.base .rs)}
    {hdrE : Expr OP Γ (ckaHdrTy KC Γt CCoins T I_t KR RSt K_t SS RS M_t E_t)}
    {eE : Expr OP Γ (.base .ct)} {recE : Expr OP Γ (.opt cRecTy)}
    {Qh Qrs Qhdr Qe}
    {OpPre : (MB.fSort .rs).denote × (ℕ × Option (MB.fSort .t).denote) × (MB.fSort .ct).denote →
      auxT.denote → Prop}
    {OpPost : (MB.fSort .rs).denote × (ℕ × Option (MB.fSort .t).denote) × (MB.fSort .ct).denote →
      auxT.denote → Option ((MB.fSort .rs).denote × ℕ × (MB.fSort .msg).denote) → Prop}
    {Bh Brs Bhdr Be Bop : ℕ}
    (hh : SOK P (lE (compilePureAuxExpr MB hE)) Qh Bh)
    (hrs : SOK P (lE (compilePureAuxExpr MB rsE)) Qrs Brs)
    (hhdr : SOK P (lE (compilePureAuxExpr MB hdrE)) Qhdr Bhdr)
    (he : SOK P (lE (compilePureAuxExpr MB eE)) Qe Be)
    (hfsR : OpOK MB (CKAOp.fsReceive B) OpPre OpPost Bop)
    (hpre : ∀ ρ rs hdr e, P ρ → Qrs ρ rs → Qhdr ρ hdr → Qe ρ e →
      OpPre (rs, hdr, e) (ρ.get (auxVar MB.fSort auxT Γ))) :
    SOK P (lC (compilePureAuxComp MB (prngFsRecvC B hE ctxE pE tE rsE hdrE eE recE)))
      (fun ρ y => ∃ rs hdr e r h, Qrs ρ rs ∧ Qhdr ρ hdr ∧ Qe ρ e ∧ Qh ρ h ∧
        OpPost (rs, hdr, e) (ρ.get (auxVar MB.fSort auxT Γ)) r ∧ y = (some r, h))
      (Bh + Brs + Bhdr + Be + Bop) :=
  fsRecvHook_sessOK MB B hh hrs hhdr he hfsR hpre

/-- Parametric `SessOK` for lifted **`prngCommitC`**. -/
theorem prngCommitC_sessOK (MB : PB) {Γ : List (Ty SP)}
    {P : Env (mapCtx MB.fSort auxT Γ) → Prop}
    {hE : Expr OP Γ prngHsTy} {ctxE : Expr OP Γ (cGsTy prngVpTy)}
    {pE : Expr OP Γ .bool} {oldE newE : Expr OP Γ prngVpTy}
    {Qh Qnew} {Bh Bnew : ℕ}
    (hh : SOK P (lE (compilePureAuxExpr MB hE)) Qh Bh)
    (hnew : SOK P (lE (compilePureAuxExpr MB newE)) Qnew Bnew) :
    SOK P (lC (compilePureAuxComp MB (prngCommitC hE ctxE pE oldE newE)))
      (fun ρ y => ∃ vp h, Qnew ρ vp ∧ Qh ρ h ∧ y = (some vp, h)) (Bh + Bnew) :=
  (cpaC_ret MB (liftReE_pair (liftReE_some hnew) hh)).conseq (fun _ h => h)
    (fun _ _ _ ⟨⟨vp, hvp, hEq⟩, hh'⟩ => ⟨vp, _, hvp, hh', Prod.ext hEq rfl⟩) (by omega)

/-- Parametric `SessOK` for lifted **`prngRevealC`**. -/
theorem prngRevealC_sessOK (MB : PB) {Γ : List (Ty SP)}
    {P : Env (mapCtx MB.fSort auxT Γ) → Prop}
    {hE : Expr OP Γ prngHsTy} {ctxE : Expr OP Γ (cGsTy prngVpTy)}
    {pE : Expr OP Γ .bool} {vpE : Expr OP Γ prngVpTy}
    {Qh Qvp} {Bh Bvp : ℕ}
    (hh : SOK P (lE (compilePureAuxExpr MB hE)) Qh Bh)
    (hvp : SOK P (lE (compilePureAuxExpr MB vpE)) Qvp Bvp) :
    SOK P (lC (compilePureAuxComp MB (prngRevealC hE ctxE pE vpE)))
      (fun ρ y => ∃ h vp, Qh ρ h ∧ Qvp ρ vp ∧ y.2 = h ∧
        ∀ st, y.1 = some st → ∃ σ, st = (vp.1, σ, vp.2.2.1, vp.2.2.2.1,
          vp.2.2.2.2.1, vp.2.2.2.2.2.1, vp.2.2.2.2.2.2)) (Bh + Bvp) := by
  dsimp only [prngRevealC]
  apply sok_le
  · cpa_bind_u
    · cpa_ret; exact liftReE_pair hh hvp
    · cpa_caseOpt_u
      · exact (liftReE_fst_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_v0 _)))).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
      · cpa_ret
        exact (liftReE_pair (liftReE_none _) (liftReE_fst_eq (liftReE_v0 _))).conseq
          (fun _ h => h) (fun ρ1 _ ⟨_, hh', hvp'⟩ ⟨h1, h2⟩ =>
            ⟨(envHd ρ1).1, (envHd ρ1).2, hh', hvp', h2, fun _ hst => by rw [h1] at hst; cases hst⟩) le_rfl
      · cpa_ret; apply sok_post
        · cpa_pair
          · cpa_some; dsimp only [CryptoGames.SM.Engine.vpΓ, CryptoGames.SM.Engine.vpVS, CryptoGames.SM.Engine.vpVR]
            apply cpaE_realPartyE_det MB (vpE := .snd .v1) (σE := .v0)
            · exact liftReE_snd_eq (liftReE_v1 _)
            · exact (liftReE_v0 _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
          · exact liftReE_fst_eq (liftReE_v1 _)
        · rintro ρ2 ⟨st?, h⟩ ⟨_, hh', hvp'⟩ ⟨⟨st0, ⟨σ, hst0⟩, h1⟩, h2⟩
          refine ⟨(envHd (envTl ρ2)).1, (envHd (envTl ρ2)).2, hh', hvp', h2, fun st hst => ?_⟩
          rw [h1] at hst; injection hst with hst; subst hst; exact ⟨σ, hst0⟩
  · omega

/-- Parametric `SessOK` for lifted **`prngStartSendC`** (tracks `FsInitSPost`). -/
theorem prngStartSendC_sessOK (MB : PB)
    (mo : CryptoGames.SM.Construction.Mode) (htStar : Fits w mo.tStar) (htH : Fits w mo.tH)
    {Γ : List (Ty SP)} {P : Env (mapCtx MB.fSort auxT Γ) → Prop}
    {hE : Expr OP Γ prngHsTy} {ctxE : Expr OP Γ (cGsTy prngVpTy)}
    {pE : Expr OP Γ .bool} {tE : Expr OP Γ .nat}
    {γE : Expr OP Γ (.base .γ)} {σvE : Expr OP Γ (.opt (.base .sig))}
    {rE : Expr OP Γ (.opt (.base .ccoins))}
    {FsInitSPost : (MB.fSort .k).denote → auxT.denote → (MB.fSort .ss).denote → Prop}
    {Bh Bt Bγ Bσv Br BsCC Bsend BfsInitS Bup Bproc Bprng Bprf Bcorr : ℕ}
    (hh : SOK P (lE (compilePureAuxExpr MB hE)) (fun _ _ => True) Bh)
    (ht : SOK P (lE (compilePureAuxExpr MB tE)) (fun _ _ => True) Bt)
    (hγ : SOK P (lE (compilePureAuxExpr MB γE)) (fun _ _ => True) Bγ)
    (hσv : SOK P (lE (compilePureAuxExpr MB σvE)) (fun _ _ => True) Bσv)
    (hr : SOK P (lE (compilePureAuxExpr MB rE)) (fun _ _ => True) Br)
    (hcc : SmpOKT MB CKASamp.ccoins BsCC)
    (hsend : OpOKT MB CKAOp.ckaSend Bsend)
    (hfsInitS : OpOK MB CKAOp.fsInitSender (fun _ _ => True) FsInitSPost BfsInitS)
    (hup : OpOKT MB CKAOp.prngUp Bup)
    (hproc : QOKT MB PRNGTag.process Bproc)
    (hprng : QOKT MB PRNGTag.challPrng Bprng)
    (hprf : QOKT MB PRNGTag.challPrf Bprf)
    (hcorr : QOKT MB PRNGTag.corr Bcorr) :
    SOK P (lC (compilePureAuxComp MB (prngStartSendC mo hE ctxE pE tE γE σvE rE)))
      (fun ρ y => ∀ γ' tMsg σ' ss, y.1 = some (γ', tMsg, σ', ss) →
        ∃ kVal, FsInitSPost kVal (ρ.get (auxVar MB.fSort auxT Γ)) ss)
      (Bh + Bt + Bγ + Bσv + Br + BsCC + 4 * Bsend + BfsInitS +
        max (2 * Bup) (max (Bprng + Bcorr) (max Bprf (Bproc + Bcorr)))) := by
  dsimp only [prngStartSendC]
  let opB : (OP).Op → ℕ := fun | .ckaSend => Bsend | .prngUp => Bup | _ => 0
  let qryB : (IP).Tag → ℕ := fun | .process => Bproc | .challPrng => Bprng | .challPrf => Bprf | .corr => Bcorr
  let smpB : (IP).smp.Samp → ℕ := fun | .ccoins => BsCC | _ => 0
  have hop : ∀ o, (o = .ckaSend ∨ o = .prngUp) → OpOKT MB o (opB o) := by
    rintro o (rfl | rfl); exact hsend; exact hup
  have hqry : ∀ g, True → QOKT MB g (qryB g) := by
    rintro g _; cases g; exact hproc; exact hprng; exact hprf; exact hcorr
  have hsmp : ∀ s, s = .ccoins → SmpOKT MB s (smpB s) := by rintro s rfl; exact hcc
  apply sok_le
  · cpa_bind_u
    · cpa_ret; exact liftReE_pair hh (liftReE_pair ht (liftReE_pair hγ (liftReE_pair hσv hr)))
    · cpa_bind_u
      · cpa_triv_comp opB qryB smpB _ _ _ hop hqry hsmp; simp [cpaCompSafe, cpaExprSafe]
      · cpa_bind_u
        · cpa_triv_comp opB qryB smpB _ _ _ hop hqry hsmp
          simp [rootPRNGC, prngProcessCorrC, cpaCompSafe, cpaExprSafe, htStar, htH]
        · cpa_caseOpt_u
          · exact (liftReE_v0 _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
          · cpa_ret
            exact (liftReE_pair (liftReE_none _) (liftReE_fst_eq (liftReE_v2 _))).conseq
              (fun _ h => h) (fun _ _ _ ⟨h1, _⟩ _ _ _ _ hEq => by rw [h1] at hEq; cases hEq) le_rfl
          · cpa_ret
            apply sok_post
            · cpa_pair
              · cpa_some; cpa_pair
                · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                · cpa_pair
                  · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                  · cpa_pair
                    · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                    · apply cpaE_op_ex MB CKAOp.fsInitSender (.snd .v0) hfsInitS
                      exact liftReE_snd_eq (liftReE_v0 _)
              · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
            · rintro _ ⟨r?, _⟩ _ ⟨⟨⟨_, _, _, ss⟩, ⟨_, _, _, hss⟩, h1⟩, _⟩ _ _ _ _ hEq
              rw [h1] at hEq; injection hEq with hEq; rcases Prod.mk.inj hEq with ⟨_, hEq⟩
              rcases Prod.mk.inj hEq with ⟨_, hEq⟩; rcases Prod.mk.inj hEq with ⟨_, rfl⟩
              rw [get_auxVar_cons, get_auxVar_cons, get_auxVar_cons, get_auxVar_cons] at hss; exact hss
  · dsimp [cpaCompBud, cpaExprBud, rootPRNGC, prngProcessCorrC, opB, qryB, smpB]; omega

/-- Parametric `SessOK` for lifted **`prngStartRecvC`** (tracks `FsInitRPost`). -/
theorem prngStartRecvC_sessOK (MB : PB)
    (mo : CryptoGames.SM.Construction.Mode) (htStar : Fits w mo.tStar)
    {Γ : List (Ty SP)} {P : Env (mapCtx MB.fSort auxT Γ) → Prop}
    {hE : Expr OP Γ prngHsTy} {ctxE : Expr OP Γ (cGsTy prngVpTy)}
    {pE : Expr OP Γ .bool} {tE : Expr OP Γ .nat}
    {γE : Expr OP Γ (.base .γ)} {σvE : Expr OP Γ (.opt (.base .sig))}
    {tnE : Expr OP Γ (.base .t)}
    {FsInitRPost : (MB.fSort .k).denote → auxT.denote → (MB.fSort .rs).denote → Prop}
    {Bh Bt Bγ Btn BeqT Brecv BfsInitR Bprf : ℕ}
    (hh : SOK P (lE (compilePureAuxExpr MB hE)) (fun _ _ => True) Bh)
    (ht : SOK P (lE (compilePureAuxExpr MB tE)) (fun _ _ => True) Bt)
    (hγ : SOK P (lE (compilePureAuxExpr MB γE)) (fun _ _ => True) Bγ)
    (htn : SOK P (lE (compilePureAuxExpr MB tnE)) (fun _ _ => True) Btn)
    (heqT : OpOKT MB CKAOp.eqT BeqT)
    (hrecv : OpOKT MB CKAOp.ckaReceive Brecv)
    (hfsInitR : OpOK MB CKAOp.fsInitReceiver (fun _ _ => True) FsInitRPost BfsInitR)
    (hprf : QOKT MB PRNGTag.challPrf Bprf) :
    SOK P (lC (compilePureAuxComp MB (prngStartRecvC mo hE ctxE pE tE γE σvE tnE)))
      (fun ρ y => ∀ γ' σ' rs, y.1 = some (some (γ', σ', rs)) →
        ∃ kVal, FsInitRPost kVal (ρ.get (auxVar MB.fSort auxT Γ)) rs)
      (Bh + Bt + Bγ + Btn + BeqT + 2 * Brecv + Bprf + BfsInitR) := by
  dsimp only [prngStartRecvC]
  let opB : (OP).Op → ℕ := fun | .eqT => BeqT | .ckaReceive => Brecv | _ => 0
  have hop : ∀ o, (o = .eqT ∨ o = .ckaReceive) → OpOKT MB o (opB o) := by
    rintro o (rfl | rfl); exact heqT; exact hrecv
  apply sok_le
  · cpa_bind_u
    · cpa_ret; exact liftReE_pair hh (liftReE_pair ht (liftReE_pair hγ htn))
    · cpa_caseOpt_u
      · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
      · cpa_ite_u
        · cpa_triv_expr opB _ hop; simp [cpaExprSafe, htStar]
        · cpa_bind_u
          · cpa_query_triv hprf
            cpa_triv_expr opB _ hop; simp [cpaExprSafe]
          · cpa_caseOpt_u
            · exact (liftReE_v0 _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
            · cpa_ret
              exact (liftReE_pair (liftReE_none _) (liftReE_fst_eq (liftReE_v1 _))).conseq (fun _ h => h)
                (fun _ _ _ ⟨h1, _⟩ _ _ _ hEq => by rw [h1] at hEq; cases hEq) le_rfl
            · cpa_ret
              apply sok_post
              · cpa_pair
                · cpa_some; cpa_some; cpa_pair
                  · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                  · cpa_pair
                    · exact liftReE_some (liftReE_fst_eq (liftReE_v0 _))
                    · apply cpaE_op_ex MB CKAOp.fsInitReceiver (.snd .v0) hfsInitR
                      exact liftReE_snd_eq (liftReE_v0 _)
                · exact liftReE_fst_eq (liftReE_v2 _)
              · rintro _ ⟨r?, _⟩ _ ⟨⟨_, ⟨_, ⟨_, _, hrs⟩, h2⟩, h1⟩, _⟩ _ _ _ hEq
                rw [h1, h2] at hEq; injection hEq with hEq; injection hEq with hEq
                rcases Prod.mk.inj hEq with ⟨_, hEq⟩; rcases Prod.mk.inj hEq with ⟨_, rfl⟩
                rw [get_auxVar_cons, get_auxVar_cons, get_auxVar_cons] at hrs; exact hrs
        · cpa_ret
          exact (liftReE_pair (liftReE_some (liftReE_none _)) (liftReE_fst_eq (liftReE_v0 _))).conseq
            (fun _ h => h) (fun _ _ _ ⟨⟨_, h2, h1⟩, _⟩ _ _ _ hEq => by rw [h1, h2] at hEq; cases hEq) le_rfl
      · cpa_ret
        apply sok_post
        · cpa_pair
          · cpa_some; cpa_some; cpa_pair
            · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
            · cpa_pair
              · exact (liftReE_fst_eq (liftReE_v0 _)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
              · apply cpaE_op_ex MB CKAOp.fsInitReceiver (.snd .v0) hfsInitR
                exact liftReE_snd_eq (liftReE_v0 _)
          · exact liftReE_fst_eq (liftReE_v1 _)
        · rintro _ ⟨r?, _⟩ _ ⟨⟨_, ⟨_, ⟨_, _, hrs⟩, h2⟩, h1⟩, _⟩ _ _ _ hEq
          rw [h1, h2] at hEq; injection hEq with hEq; injection hEq with hEq
          rcases Prod.mk.inj hEq with ⟨_, hEq⟩; rcases Prod.mk.inj hEq with ⟨_, rfl⟩
          rw [get_auxVar_cons, get_auxVar_cons] at hrs; exact hrs
  · dsimp [cpaExprBud, opB]; omega

/-- Parametric `SessOK` for lifted **`initPRNGEStateC`**. -/
theorem initPRNGEStateC_sessOK (MB : PB)
    (mo : CryptoGames.SM.Construction.Mode) (htStar : Fits w mo.tStar) (htH : Fits w mo.tH)
    {Γ : List (Ty SP)} {P : Env (mapCtx MB.fSort auxT Γ) → Prop}
    {bE : Expr OP Γ .bool}
    {FsInitSPost : (MB.fSort .k).denote → auxT.denote → (MB.fSort .ss).denote → Prop}
    {FsInitRPost : (MB.fSort .k).denote → auxT.denote → (MB.fSort .rs).denote → Prop}
    {Bb BsKC Blam BinitA BinitB BfsInitS BfsInitR Bup Bproc Bprng Bprf Bcorr : ℕ}
    (hb : SOK P (lE (compilePureAuxExpr MB bE)) (fun _ _ => True) Bb)
    (hkc : SmpOKT MB CKASamp.kc BsKC)
    (hlam : OpOKT MB CKAOp.lamI Blam)
    (hinitA : OpOKT MB CKAOp.ckaInitA BinitA)
    (hinitB : OpOKT MB CKAOp.ckaInitB BinitB)
    (hfsInitS : OpOK MB CKAOp.fsInitSender (fun _ _ => True) FsInitSPost BfsInitS)
    (hfsInitR : OpOK MB CKAOp.fsInitReceiver (fun _ _ => True) FsInitRPost BfsInitR)
    (hup : OpOKT MB CKAOp.prngUp Bup)
    (hproc : QOKT MB PRNGTag.process Bproc)
    (hprng : QOKT MB PRNGTag.challPrng Bprng)
    (hprf : QOKT MB PRNGTag.challPrf Bprf)
    (hcorr : QOKT MB PRNGTag.corr Bcorr) :
    SOK P (lC (compilePureAuxComp MB (initPRNGEStateC mo bE)))
      (fun ρ es =>
        (∃ b γA γB,
          es.1 = (((partyEnc .A, none, none, (fun _ => none), γA, none, 0),
                   (partyEnc .B, none, none, (fun _ => none), γB, none, 0)),
                  b, false, (0, 0), (0, 0), none, [], [],
                  ((fun _ _ => false), (fun _ _ => false)), ((fun _ => 0), (fun _ => 0)), [], [])) ∨
        (∃ b γA γB σv kVal ssB rsA,
          FsInitSPost kVal (ρ.get (auxVar MB.fSort auxT Γ)) ssB ∧
          FsInitRPost kVal (ρ.get (auxVar MB.fSort auxT Γ)) rsA ∧
          es.1 = (((partyEnc .A, σv, none, (fun j => if j = 0 then some rsA else none), γA, none, 0),
                   (partyEnc .B, σv, some ssB, (fun _ => none), γB, none, 0)),
                  b, false, (0, 0), (0, 0), none, [], [],
                  ((fun _ _ => false), (fun _ _ => false)), ((fun _ => 0), (fun _ => 0)), [], [])))
      (Bb + BsKC + Blam +
        max (2 * Bup) (max (Bprng + Bcorr) (max Bprf (Bproc + Bcorr))) +
        2 * (BinitA + BinitB + BfsInitS + BfsInitR)) := by
  dsimp only [initPRNGEStateC]
  let opB : (OP).Op → ℕ := fun | .lamI => Blam | .prngUp => Bup | _ => 0
  let qryB : (IP).Tag → ℕ := fun | .process => Bproc | .challPrng => Bprng | .challPrf => Bprf | .corr => Bcorr
  let smpB : (IP).smp.Samp → ℕ := fun | .kc => BsKC | _ => 0
  have hop : ∀ o, (o = .lamI ∨ o = .prngUp) → OpOKT MB o (opB o) := by
    rintro o (rfl | rfl); exact hlam; exact hup
  have hqry : ∀ g, True → QOKT MB g (qryB g) := by
    rintro g _; cases g; exact hproc; exact hprng; exact hprf; exact hcorr
  have hsmp : ∀ s, s = .kc → SmpOKT MB s (smpB s) := by rintro s rfl; exact hkc
  apply sok_le
  · cpa_bind_u
    · cpa_ret; exact hb
    · cpa_bind_u
      · cpa_triv_comp opB qryB smpB _ _ _ hop hqry hsmp; simp [cpaCompSafe, cpaExprSafe]
      · cpa_bind_u
        · cpa_triv_comp opB qryB smpB _ _ _ hop hqry hsmp
          simp [rootPRNGC, prngProcessCorrC, cpaCompSafe, cpaExprSafe, htStar, htH, fits_zero]
        · apply sok_post
          · dsimp only [CryptoGames.SM.Engine.esMk]
            apply initPartiesBody_sessOK MB (hsT := prngHsTy)
              (Γ := .opt (.prod (.opt (.base .sig)) (.base .k)) :: .base .kc :: .bool :: Γ)
              (bE := .v2) (kcE := .v1) (stepE := .v0)
              (hE := .tconst .none) (bE' := .v3) (kcE' := .v2) (hE' := .tconst .none)
              (Qh := fun _ _ => True) hinitA hinitB hfsInitS hfsInitR
            · exact (liftReE_v2 _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
            · exact (liftReE_v1 _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
            · exact (liftReE_v0 _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
            · exact (liftReE_tconst_eq (liftReE_none _)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
            · exact (liftReE_v3 _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
            · exact (liftReE_v2 _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
            · exact (liftReE_tconst_eq (liftReE_none _)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
          · rintro ρ es _ ⟨_, h⟩
            rw [get_auxVar_cons, get_auxVar_cons, get_auxVar_cons] at h
            exact h
  · dsimp [cpaCompBud, cpaExprBud, rootPRNGC, prngProcessCorrC, opB, qryB, smpB]; omega

/-! ### §2. `#45` (`BucketPRNGAuthDefs`) Hook & Init Certificates -/

/-- Parametric `SessOK` for lifted **`prngBucketAuthFsSendC`**. -/
theorem prngBucketAuthFsSendC_sessOK (MB : PB) {Γ : List (Ty SP)}
    {P : Env (mapCtx MB.fSort auxT Γ) → Prop}
    {hE : Expr OP Γ pbaHs} {ctxE : Expr OP Γ (cGsTy prngVpTy)}
    {pE : Expr OP Γ .bool} {tE : Expr OP Γ .nat}
    {ssE : Expr OP Γ (.base .ss)}
    {hdrE : Expr OP Γ (ckaHdrTy KC Γt CCoins T I_t KR RSt K_t SS RS M_t E_t)}
    {mE : Expr OP Γ (.base .msg)}
    {pairE : Expr OP Γ (.opt (.prod (.base .msg) (.base .msg)))}
    {Qh Qss Qhdr Qm}
    {OpPre : (MB.fSort .ss).denote × (ℕ × Option (MB.fSort .t).denote) × (MB.fSort .msg).denote →
      auxT.denote → Prop}
    {OpPost : (MB.fSort .ss).denote × (ℕ × Option (MB.fSort .t).denote) × (MB.fSort .msg).denote →
      auxT.denote → (MB.fSort .ss).denote × (MB.fSort .ct).denote → Prop}
    {Bh Bss Bhdr Bm Bop : ℕ}
    (hh : SOK P (lE (compilePureAuxExpr MB hE)) Qh Bh)
    (hss : SOK P (lE (compilePureAuxExpr MB ssE)) Qss Bss)
    (hhdr : SOK P (lE (compilePureAuxExpr MB hdrE)) Qhdr Bhdr)
    (hm : SOK P (lE (compilePureAuxExpr MB mE)) Qm Bm)
    (hfsS : OpOK MB CKAOp.fsSend OpPre OpPost Bop)
    (hpre : ∀ ρ ss hdr m, P ρ → Qss ρ ss → Qhdr ρ hdr → Qm ρ m →
      OpPre (ss, hdr, m) (ρ.get (auxVar MB.fSort auxT Γ))) :
    SOK P (lC (compilePureAuxComp MB (prngBucketAuthFsSendC hE ctxE pE tE ssE hdrE mE pairE)))
      (fun ρ y => ∃ ss hdr m sc h, Qss ρ ss ∧ Qhdr ρ hdr ∧ Qm ρ m ∧ Qh ρ h ∧
        OpPost (ss, hdr, m) (ρ.get (auxVar MB.fSort auxT Γ)) sc ∧ y = (some sc, h))
      (Bh + Bss + Bhdr + Bm + Bop) :=
  fsSendHook_sessOK MB hh hss hhdr hm hfsS hpre

/-- Parametric `SessOK` for lifted **`prngBucketAuthFsRecvC`**. -/
theorem prngBucketAuthFsRecvC_sessOK (MB : PB) (B : ℕ) {Γ : List (Ty SP)}
    {P : Env (mapCtx MB.fSort auxT Γ) → Prop}
    {hE : Expr OP Γ pbaHs} {ctxE : Expr OP Γ (cGsTy prngVpTy)}
    {pE : Expr OP Γ .bool} {tE : Expr OP Γ .nat}
    {rsE : Expr OP Γ (.base .rs)}
    {hdrE : Expr OP Γ (ckaHdrTy KC Γt CCoins T I_t KR RSt K_t SS RS M_t E_t)}
    {eE : Expr OP Γ (.base .ct)} {recE : Expr OP Γ (.opt cRecTy)}
    {Qh Qrs Qhdr Qe}
    {OpPre : (MB.fSort .rs).denote × (ℕ × Option (MB.fSort .t).denote) × (MB.fSort .ct).denote →
      auxT.denote → Prop}
    {OpPost : (MB.fSort .rs).denote × (ℕ × Option (MB.fSort .t).denote) × (MB.fSort .ct).denote →
      auxT.denote → Option ((MB.fSort .rs).denote × ℕ × (MB.fSort .msg).denote) → Prop}
    {Bh Brs Bhdr Be Bop : ℕ}
    (hh : SOK P (lE (compilePureAuxExpr MB hE)) Qh Bh)
    (hrs : SOK P (lE (compilePureAuxExpr MB rsE)) Qrs Brs)
    (hhdr : SOK P (lE (compilePureAuxExpr MB hdrE)) Qhdr Bhdr)
    (he : SOK P (lE (compilePureAuxExpr MB eE)) Qe Be)
    (hfsR : OpOK MB (CKAOp.fsReceive B) OpPre OpPost Bop)
    (hpre : ∀ ρ rs hdr e, P ρ → Qrs ρ rs → Qhdr ρ hdr → Qe ρ e →
      OpPre (rs, hdr, e) (ρ.get (auxVar MB.fSort auxT Γ))) :
    SOK P (lC (compilePureAuxComp MB (prngBucketAuthFsRecvC B hE ctxE pE tE rsE hdrE eE recE)))
      (fun ρ y => ∃ rs hdr e r h, Qrs ρ rs ∧ Qhdr ρ hdr ∧ Qe ρ e ∧ Qh ρ h ∧
        OpPost (rs, hdr, e) (ρ.get (auxVar MB.fSort auxT Γ)) r ∧ y = (some r, h))
      (Bh + Brs + Bhdr + Be + Bop) :=
  fsRecvHook_sessOK MB B hh hrs hhdr he hfsR hpre

/-- Parametric `SessOK` for lifted **`prngBucketAuthCommitC`**. -/
theorem prngBucketAuthCommitC_sessOK (MB : PB) {Γ : List (Ty SP)}
    {P : Env (mapCtx MB.fSort auxT Γ) → Prop}
    {hE : Expr OP Γ pbaHs} {ctxE : Expr OP Γ (cGsTy prngVpTy)}
    {pE : Expr OP Γ .bool} {oldE newE : Expr OP Γ prngVpTy}
    {Qh Qnew} {Bh Bnew : ℕ}
    (hh : SOK P (lE (compilePureAuxExpr MB hE)) Qh Bh)
    (hnew : SOK P (lE (compilePureAuxExpr MB newE)) Qnew Bnew) :
    SOK P (lC (compilePureAuxComp MB (prngBucketAuthCommitC hE ctxE pE oldE newE)))
      (fun ρ y => ∃ vp h, Qnew ρ vp ∧ Qh ρ h ∧ y = (some vp, h)) (Bh + Bnew) :=
  (cpaC_ret MB (liftReE_pair (liftReE_some hnew) hh)).conseq (fun _ h => h)
    (fun _ _ _ ⟨⟨vp, hvp, hEq⟩, hh'⟩ => ⟨vp, _, hvp, hh', Prod.ext hEq rfl⟩) (by omega)

/-- Parametric `SessOK` for lifted **`isHonestHdrPRNGBucketE`**. -/
theorem isHonestHdrPRNGBucketE_sessOK (MB : PB) {Γ : List (Ty SP)}
    {P : Env (mapCtx MB.fSort auxT Γ) → Prop}
    {hE : Expr OP Γ pbaHs}
    {hdrE : Expr OP Γ (ckaHdrTy KC Γt CCoins T I_t KR RSt K_t SS RS M_t E_t)}
    {Bh Bhdr BeqT : ℕ}
    (hh : SOK P (lE (compilePureAuxExpr MB hE)) (fun _ _ => True) Bh)
    (hhdr : SOK P (lE (compilePureAuxExpr MB hdrE)) (fun _ _ => True) Bhdr)
    (heqT : OpOKT MB CKAOp.eqT BeqT) :
    SOK P (lE (compilePureAuxExpr MB (isHonestHdrPRNGBucketE hE hdrE)))
      (fun _ _ => True) (Bh + Bhdr + BeqT) := by
  dsimp only [isHonestHdrPRNGBucketE]
  let opB : (OP).Op → ℕ := fun | .eqT => BeqT | _ => 0
  have hop : ∀ o, o = .eqT → OpOKT MB o (opB o) := by rintro o rfl; exact heqT
  apply sok_le
  · cpa_letE
    · exact liftReE_pair hh hhdr
    · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
  · dsimp [cpaExprBud, opB]; omega

/-- Parametric `SessOK` for lifted **`prngBucketAuthForgedHdrRevealC`**. -/
theorem prngBucketAuthForgedHdrRevealC_sessOK (MB : PB) (tL : Option ℕ)
    (htH : Fits w (healEpoch tL)) {Γ : List (Ty SP)}
    {P : Env (mapCtx MB.fSort auxT Γ) → Prop}
    {hE : Expr OP Γ pbaHs} {ctxE : Expr OP Γ (cGsTy prngVpTy)}
    {pE : Expr OP Γ .bool} {vpE : Expr OP Γ prngVpTy}
    {Qh Qvp} {Bh Bctx Bvp : ℕ}
    (hh : SOK P (lE (compilePureAuxExpr MB hE)) Qh Bh)
    (hctx : SOK P (lE (compilePureAuxExpr MB ctxE)) (fun _ _ => True) Bctx)
    (hvp : SOK P (lE (compilePureAuxExpr MB vpE)) Qvp Bvp) :
    SOK P (lC (compilePureAuxComp MB (prngBucketAuthForgedHdrRevealC tL hE ctxE pE vpE)))
      (fun ρ y => ∃ h vp, Qh ρ h ∧ Qvp ρ vp ∧ y.2 = h ∧
        ∀ st, y.1 = some st → ∃ σ, st = (vp.1, σ, vp.2.2.1, vp.2.2.2.1,
          vp.2.2.2.2.1, vp.2.2.2.2.2.1, vp.2.2.2.2.2.2)) (Bh + Bctx + Bvp) := by
  dsimp only [prngBucketAuthForgedHdrRevealC]
  have hop0 : ∀ o : (OP).Op, False → OpOKT MB o 0 := fun _ h => h.elim
  apply sok_le
  · cpa_bind_u
    · cpa_ret; exact liftReE_pair hh (liftReE_pair hctx hvp)
    · cpa_ite_u
      · cpa_triv_expr (fun _ => 0) (fun _ => False) hop0
        simp [orE, maxN, cpaExprSafe, htH]
      · cpa_ret
        exact (liftReE_pair (liftReE_none _) (liftReE_fst_eq (liftReE_v0 _))).conseq (fun _ h => h)
          (fun ρ1 _ ⟨_, hh', _, hvp'⟩ ⟨h1, h2⟩ =>
            ⟨(envHd ρ1).1, (envHd ρ1).2.2, hh', hvp', h2, fun _ hst => by rw [h1] at hst; cases hst⟩) le_rfl
      · cpa_caseOpt_u
        · exact (liftReE_fst_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_v0 _))))).conseq
            (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
        · cpa_ret
          exact (liftReE_pair (liftReE_none _) (liftReE_fst_eq (liftReE_v0 _))).conseq (fun _ h => h)
            (fun ρ1 _ ⟨_, hh', _, hvp'⟩ ⟨h1, h2⟩ =>
              ⟨(envHd ρ1).1, (envHd ρ1).2.2, hh', hvp', h2, fun _ hst => by rw [h1] at hst; cases hst⟩) le_rfl
        · cpa_ret; apply sok_post
          · cpa_pair
            · cpa_some; dsimp only [CryptoGames.SM.Engine.vpΓ, CryptoGames.SM.Engine.vpVS, CryptoGames.SM.Engine.vpVR]
              apply cpaE_realPartyE_det MB (vpE := .snd (.snd .v1)) (σE := .v0)
              · exact liftReE_snd_eq (liftReE_snd_eq (liftReE_v1 _))
              · exact (liftReE_v0 _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
            · exact liftReE_fst_eq (liftReE_v1 _)
          · rintro ρ2 ⟨st?, h⟩ ⟨_, hh', _, hvp'⟩ ⟨⟨st0, ⟨σ, hst0⟩, h1⟩, h2⟩
            refine ⟨(envHd (envTl ρ2)).1, (envHd (envTl ρ2)).2.2, hh', hvp', h2, fun st hst => ?_⟩
            rw [h1] at hst; injection hst with hst; subst hst; exact ⟨σ, hst0⟩
  · dsimp [orE, maxN, cpaExprBud]; omega

/-- Parametric `SessOK` for lifted **`prngBucketAuthRevealC`**. -/
theorem prngBucketAuthRevealC_sessOK (MB : PB) (tL : Option ℕ)
    (htL : ∀ m, tL = some m → Fits w m) (htH : Fits w (healEpoch tL))
    {Γ : List (Ty SP)} {P : Env (mapCtx MB.fSort auxT Γ) → Prop}
    {hE : Expr OP Γ pbaHs} {ctxE : Expr OP Γ (cGsTy prngVpTy)}
    {pE : Expr OP Γ .bool} {vpE : Expr OP Γ prngVpTy}
    {Qh Qvp} {Bh Bctx Bvp Bcorr : ℕ}
    (hh : SOK P (lE (compilePureAuxExpr MB hE)) Qh Bh)
    (hctx : SOK P (lE (compilePureAuxExpr MB ctxE)) (fun _ _ => True) Bctx)
    (hvp : SOK P (lE (compilePureAuxExpr MB vpE)) Qvp Bvp)
    (hcorr : QOKT MB PRNGTag.corr Bcorr) :
    SOK P (lC (compilePureAuxComp MB (prngBucketAuthRevealC tL hE ctxE pE vpE)))
      (fun ρ y => ∃ h vp, Qh ρ h ∧ Qvp ρ vp ∧ y.2.2.1 = h.2.1 ∧
        ∀ st, y.1 = some st → ∃ σ, st = (vp.1, σ, vp.2.2.1, vp.2.2.2.1,
          vp.2.2.2.2.1, vp.2.2.2.2.2.1, vp.2.2.2.2.2.2)) (Bh + Bctx + Bvp + Bcorr) := by
  dsimp only [prngBucketAuthRevealC]
  have hop0 : ∀ o : (OP).Op, False → OpOKT MB o 0 := fun _ h => h.elim
  apply sok_le
  · cpa_bind_u
    · cpa_ret; exact liftReE_pair hh (liftReE_pair hctx hvp)
    · cpa_caseOpt_u
      · cpa_triv_expr (fun _ => 0) (fun _ => False) hop0
        simp [resolveCorrRootE, cpaExprSafe]
      · cpa_ite_u
        · cpa_triv_expr (fun _ => 0) (fun _ => False) hop0
          simp [postLeakBucketE, ltOptE, isSomeE, maxN, cpaExprSafe, htH, cpaE_optNatLit_safe tL htL]
        · cpa_bind_u
          · cpa_query_triv hcorr; exact liftReE_unit _
          · cpa_caseOpt_u
            · exact (liftReE_v0 _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
            · cpa_ret
              exact (liftReE_pair (liftReE_none _) (liftReE_fst_eq (liftReE_v1 _))).conseq (fun _ h => h)
                (fun ρ2 _ ⟨⟨_, hh', _, hvp'⟩, _⟩ ⟨h1, h2⟩ =>
                  ⟨(envHd (envTl ρ2)).1, (envHd (envTl ρ2)).2.2, hh', hvp', by rw [h2],
                    fun _ hst => by rw [h1] at hst; cases hst⟩) le_rfl
            · cpa_ret
              apply sok_post
              · cpa_pair
                · cpa_some; dsimp only [CryptoGames.SM.Engine.vpΓ, CryptoGames.SM.Engine.vpVS, CryptoGames.SM.Engine.vpVR]
                  apply cpaE_realPartyE_det MB (vpE := .snd (.snd .v2)) (σE := .v0)
                  · exact liftReE_snd_eq (liftReE_snd_eq (liftReE_v2 _))
                  · exact (liftReE_v0 _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
                · dsimp only [Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsSetCache,
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsSetFTblAt,
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsSetCorrRoot,
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsCache,
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsFTbl,
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsCorrRoot]
                  cpa_pair
                  · exact liftReE_fst_eq (liftReE_fst_eq (liftReE_v2 _))
                  · cpa_pair
                    · exact liftReE_fst_eq (liftReE_snd_eq (liftReE_fst_eq (liftReE_v2 _)))
                    · cpa_triv_expr (fun _ => 0) (fun _ => False) hop0; simp [cpaExprSafe]
              · rintro ρ3 ⟨st?, _, fTbl, _⟩ ⟨⟨_, hh', _, hvp'⟩, _⟩ ⟨⟨st0, ⟨σ, hst0⟩, h1⟩, _, hf, _⟩
                refine ⟨(envHd (envTl (envTl ρ3))).1, (envHd (envTl (envTl ρ3))).2.2, hh', hvp', hf, fun st hst => ?_⟩
                rw [h1] at hst; injection hst with hst; subst hst; exact ⟨σ, hst0⟩
        · cpa_ret
          exact (liftReE_pair (liftReE_none _) (liftReE_fst_eq (liftReE_v0 _))).conseq (fun _ h => h)
            (fun ρ1 _ ⟨_, hh', _, hvp'⟩ ⟨h1, h2⟩ =>
              ⟨(envHd ρ1).1, (envHd ρ1).2.2, hh', hvp', by rw [h2],
                fun _ hst => by rw [h1] at hst; cases hst⟩) le_rfl
      · cpa_ret
        apply sok_post
        · cpa_pair
          · cpa_some; dsimp only [CryptoGames.SM.Engine.vpΓ, CryptoGames.SM.Engine.vpVS, CryptoGames.SM.Engine.vpVR]
            apply cpaE_realPartyE_det MB (vpE := .snd (.snd .v1)) (σE := .v0)
            · exact liftReE_snd_eq (liftReE_snd_eq (liftReE_v1 _))
            · exact (liftReE_v0 _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
          · apply (sok_post (Q := fun (ρ2 : Env (mapCtx MB.fSort auxT
                (.base .sig :: .prod pbaHs (.prod (cGsTy prngVpTy) prngVpTy) :: Γ)))
              (h : (mapTy MB.fSort pbaHs).denote) => h.2.1 = (envHd (envTl ρ2)).1.2.1)
              (Q' := fun ρ2 h => h.2.1 = (envHd (envTl ρ2)).1.2.1) · (fun _ _ _ h => h))
            cpa_iteE_u
            · cpa_triv_expr (fun _ => 0) (fun _ => False) hop0; simp [isSomeE, cpaExprSafe, htH]
            · apply sok_post
              · dsimp only [Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsSetCorrRoot,
                  Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsCache,
                  Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsFTbl]
                cpa_pair
                · exact liftReE_fst_eq (liftReE_fst_eq (liftReE_v1 _))
                · cpa_pair
                  · exact liftReE_fst_eq (liftReE_snd_eq (liftReE_fst_eq (liftReE_v1 _)))
                  · cpa_triv_expr (fun _ => 0) (fun _ => False) hop0; simp [cpaExprSafe]
              · exact fun _ _ _ ⟨_, hf, _⟩ => hf
            · exact (liftReE_fst_eq (liftReE_v1 _)).conseq (fun _ h => h) (fun _ _ _ h => by rw [h]) le_rfl
        · rintro ρ2 ⟨st?, h⟩ ⟨_, hh', _, hvp'⟩ ⟨⟨st0, ⟨σ, hst0⟩, h1⟩, hf⟩
          refine ⟨(envHd (envTl ρ2)).1, (envHd (envTl ρ2)).2.2, hh', hvp', hf, fun st hst => ?_⟩
          rw [h1] at hst; injection hst with hst; subst hst; exact ⟨σ, hst0⟩
  · dsimp [resolveCorrRootE, postLeakBucketE, ltOptE, isSomeE, maxN, cpaExprBud]
    rw [cpaE_optNatLit_bud]; omega

/-- Parametric `SessOK` for lifted **`prngBucketAuthMainStartRecvC`**. -/
theorem prngBucketAuthMainStartRecvC_sessOK (MB : PB)
    (Δcka qep : ℕ) (tL : Option ℕ)
    (hqep1 : Fits w (qep + 1)) (hΔ : Fits w (2 + Δcka))
    (htL : ∀ m, tL = some m → Fits w m ∧ Fits w (m + (2 + Δcka)))
    (htH : Fits w (healEpoch tL))
    {Γ : List (Ty SP)} {P : Env (mapCtx MB.fSort auxT Γ) → Prop}
    {hE : Expr OP Γ pbaHs} {ctxE : Expr OP Γ (cGsTy prngVpTy)}
    {pE : Expr OP Γ .bool} {tE : Expr OP Γ .nat}
    {γE : Expr OP Γ (.base .γ)} {σvE : Expr OP Γ (.opt (.base .sig))}
    {tnE : Expr OP Γ (.base .t)}
    {Qh} {FsInitRPost : (MB.fSort .k).denote → auxT.denote → (MB.fSort .rs).denote → Prop}
    {Bh Bt Bγ Btn BeqT Brecv BfsInitR : ℕ}
    (hh : SOK P (lE (compilePureAuxExpr MB hE)) Qh Bh)
    (ht : SOK P (lE (compilePureAuxExpr MB tE)) (fun _ _ => True) Bt)
    (hγ : SOK P (lE (compilePureAuxExpr MB γE)) (fun _ _ => True) Bγ)
    (htn : SOK P (lE (compilePureAuxExpr MB tnE)) (fun _ _ => True) Btn)
    (heqT : OpOKT MB CKAOp.eqT BeqT)
    (hrecv : OpOKT MB CKAOp.ckaReceive Brecv)
    (hfsInitR : OpOK MB CKAOp.fsInitReceiver (fun _ _ => True) FsInitRPost BfsInitR) :
    SOK P (lC (compilePureAuxComp MB (prngBucketAuthMainStartRecvC Δcka qep tL hE ctxE pE tE γE σvE tnE)))
      (fun ρ y => ∃ h, Qh ρ h ∧ y.2 = h ∧
        ∀ γ' σ' rs, y.1 = some (some (γ', σ', rs)) →
          ∃ kVal, FsInitRPost kVal (ρ.get (auxVar MB.fSort auxT Γ)) rs)
      (Bh + Bt + Bγ + Btn + BeqT + Brecv + BfsInitR) := by
  dsimp only [prngBucketAuthMainStartRecvC]
  let opB : (OP).Op → ℕ := fun | .eqT => BeqT | .ckaReceive => Brecv | _ => 0
  have hop : ∀ o, (o = .eqT ∨ o = .ckaReceive) → OpOKT MB o (opB o) := by
    rintro o (rfl | rfl); exact heqT; exact hrecv
  apply sok_le
  · cpa_bind_u
    · cpa_ret; exact liftReE_pair hh (liftReE_pair ht (liftReE_pair hγ htn))
    · cpa_caseOpt_u
      · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
      · cpa_ite_u
        · apply sok_post
          · apply liftReE_and
            · apply liftReE_and
              · cpa_triv_expr opB _ hop; simp [cpaExprSafe, hqep1]
              · apply cpaE_validGuessE_triv MB (2 + Δcka) tL hΔ htL (tE := .fst (.snd .v0))
                exact (liftReE_fst_eq (liftReE_snd_eq (liftReE_v0 _))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
            · cpa_triv_expr opB _ hop; simp [cpaExprSafe, htH]
          · exact fun _ _ _ _ => trivial
        · cpa_ret
          exact (liftReE_pair (liftReE_none _) (liftReE_fst_eq (liftReE_v0 _))).conseq (fun _ h => h)
            (fun ρ1 _ ⟨_, hh', _⟩ ⟨h1, h2⟩ =>
              ⟨(envHd ρ1).1, hh', h2, fun _ _ _ hEq => by rw [h1] at hEq; cases hEq⟩) le_rfl
        · cpa_ret
          exact (liftReE_pair (liftReE_some (liftReE_none _)) (liftReE_fst_eq (liftReE_v0 _))).conseq (fun _ h => h)
            (fun ρ1 _ ⟨_, hh', _⟩ ⟨⟨_, h2, h1⟩, h3⟩ =>
              ⟨(envHd ρ1).1, hh', h3, fun _ _ _ hEq => by rw [h1, h2] at hEq; cases hEq⟩) le_rfl
      · cpa_ret
        apply sok_post
        · cpa_pair
          · cpa_some; cpa_some; cpa_pair
            · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
            · cpa_pair
              · cpa_triv_expr opB _ hop; simp [resolveCorrRootE, cpaExprSafe]
              · apply cpaE_op_ex MB CKAOp.fsInitReceiver (.snd .v0) hfsInitR
                exact liftReE_snd_eq (liftReE_v0 _)
          · exact liftReE_fst_eq (liftReE_v1 _)
        · rintro ρ2 ⟨r?, h⟩ ⟨_, hh', _⟩ ⟨⟨_, ⟨_, ⟨_, _, hrs⟩, h2⟩, h1⟩, h3⟩
          refine ⟨(envHd (envTl ρ2)).1, hh', h3, fun _ _ _ hEq => ?_⟩
          rw [h1, h2] at hEq; injection hEq with hEq; injection hEq with hEq
          rcases Prod.mk.inj hEq with ⟨_, hEq⟩; rcases Prod.mk.inj hEq with ⟨_, rfl⟩
          rw [get_auxVar_cons, get_auxVar_cons] at hrs; exact hrs
  · dsimp [resolveCorrRootE, cpaExprBud, opB]; omega

private theorem lookupPRNGBucketAuthFC_sessOK (MB : PB) (L : ℕ)
    (hL : Fits w L) (hL1 : Fits w (L + 1))
    {Γ : List (Ty SP)} {P : Env (mapCtx MB.fSort auxT Γ) → Prop}
    {hE : Expr OP Γ pbaHs} {tE : Expr OP Γ .nat} {ikE : Expr OP Γ (.base .i)}
    {Qh : Env (mapCtx MB.fSort auxT Γ) → (mapTy MB.fSort pbaHs).denote → Prop}
    {Qt : Env (mapCtx MB.fSort auxT Γ) → ℕ → Prop}
    {Bh Bt Bik BeqI BsK : ℕ}
    (heqI : OpOKT MB CKAOp.eqI BeqI)
    (hsk : SmpOKT MB CKASamp.k BsK)
    (hh : SOK P (lE (compilePureAuxExpr MB hE)) Qh Bh)
    (ht : SOK P (lE (compilePureAuxExpr MB tE)) Qt Bt)
    (hik : SOK P (lE (compilePureAuxExpr MB ikE)) (fun _ _ => True) Bik)
    (hTblFit : ∀ ρ h t0, P ρ → Qh ρ h → Qt ρ t0 → Fits w ((h.2.1 t0).length + 1)) :
    SOK P (lC (compilePureAuxComp MB (lookupPRNGBucketAuthFC L hE tE ikE)))
      (fun ρ y => ∃ h, Qh ρ h ∧ ∀ j, (y.2.2.1 j).length ≤ (h.2.1 j).length + 1)
      (Bh + Bt + Bik + L * BeqI + BsK) := by
  dsimp only [lookupPRNGBucketAuthFC]
  let opB : (OP).Op → ℕ := fun | .eqI => BeqI | _ => 0
  have hop : ∀ o, o = .eqI → OpOKT MB o (opB o) := by rintro o rfl; exact heqI
  apply sok_le
  · cpa_bind_u
    · cpa_ret; exact liftReE_pair hh (liftReE_pair ht hik)
    · cpa_caseOpt_u
      · cpa_triv_expr opB _ hop; simp [pbaTableLookupE, cpaExprSafe, hL, hL1]
      · cpa_bind_u
        · cpa_sample_triv hsk; exact liftReE_unit _
        · cpa_ret; apply sok_post
          · cpa_pair
            · exact (liftReE_v0 _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
            · dsimp only [Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsSetCache,
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsSetFTblAt,
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsSetCorrRoot,
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsCache,
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsFTbl,
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsCorrRoot]
              cpa_pair
              · exact liftReE_fst_eq (liftReE_fst_eq (liftReE_v1 _))
              · cpa_pair
                · refine liftReE_tset (liftReE_fst_eq (liftReE_snd_eq (liftReE_fst_eq (liftReE_v1 _))))
                    (liftReE_fst_eq (liftReE_snd_eq (liftReE_v1 _)))
                    (liftReE_cons (liftReE_pair (liftReE_snd_eq (liftReE_snd_eq (liftReE_v1 _))) (liftReE_v0 _))
                      (liftReE_tget_eq (liftReE_fst_eq (liftReE_snd_eq (liftReE_fst_eq (liftReE_v1 _))))
                        (liftReE_fst_eq (liftReE_snd_eq (liftReE_v1 _)))) ?_)
                  intro ρ2 ys ⟨⟨hP, hh', ht', _⟩, _⟩ hys
                  rw [hys]; exact hTblFit _ _ _ hP hh' ht'
                · exact liftReE_snd_eq (liftReE_snd_eq (liftReE_fst_eq (liftReE_v1 _)))
          · rintro ρ2 ⟨_, _, fTbl, _⟩ ⟨⟨_, hh', _⟩, _⟩ ⟨_, _, ⟨f0, t0, xs, hf0, ht0, ⟨_, ys, _, hys, hxs⟩, hfTbl⟩, _⟩
            refine ⟨(envHd (envTl ρ2)).1, hh', fun j => ?_⟩
            subst hf0 ht0 hys hxs hfTbl
            dsimp only; split_ifs with hjt
            · subst hjt; simp
            · exact Nat.le_succ _
      · cpa_ret
        exact (liftReE_pair ((liftReE_v0 _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
          (liftReE_fst_eq (liftReE_v1 _))).conseq (fun _ h => h)
          (fun ρ2 _ ⟨_, hh', _⟩ ⟨_, h2⟩ => ⟨(envHd (envTl ρ2)).1, hh', fun j => by rw [h2]; exact Nat.le_succ _⟩) le_rfl
  · dsimp only [pbaTableLookupE, cpaExprBud, opB, Expr.v0, Expr.v1, Expr.v2,
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsFTbl]
    simp only [Nat.zero_add, Nat.add_zero, max_self]; omega

private theorem rootPRNGBucketAuthHybridC_sessOK (MB : PB) (L : ℕ) (tL : Option ℕ) (t : ℕ)
    (ht0 : Fits w t) (htH : Fits w (healEpoch tL)) (hL : Fits w L) (hL1 : Fits w (L + 1))
    {Γ : List (Ty SP)} {P : Env (mapCtx MB.fSort auxT Γ) → Prop}
    {hE : Expr OP Γ pbaHs} {tE : Expr OP Γ .nat} {plE : Expr OP Γ .bool}
    {ikE : Expr OP Γ (.base .i)} {σvE : Expr OP Γ (.opt (.base .sig))}
    {Qh Qt} {Bh Bt Bpl Bik Bσv Bup Bproc Bprng Bprf Bcorr BeqI BsK : ℕ}
    (hup : OpOKT MB CKAOp.prngUp Bup)
    (hproc : QOKT MB PRNGTag.process Bproc)
    (hprng : QOKT MB PRNGTag.challPrng Bprng)
    (hprf : QOKT MB PRNGTag.challPrf Bprf)
    (hcorr : QOKT MB PRNGTag.corr Bcorr)
    (heqI : OpOKT MB CKAOp.eqI BeqI)
    (hsk : SmpOKT MB CKASamp.k BsK)
    (hh : SOK P (lE (compilePureAuxExpr MB hE)) Qh Bh)
    (ht : SOK P (lE (compilePureAuxExpr MB tE)) Qt Bt)
    (hpl : SOK P (lE (compilePureAuxExpr MB plE)) (fun _ _ => True) Bpl)
    (hik : SOK P (lE (compilePureAuxExpr MB ikE)) (fun _ _ => True) Bik)
    (hσv : SOK P (lE (compilePureAuxExpr MB σvE)) (fun _ _ => True) Bσv)
    (hTblFit : ∀ ρ h t0, P ρ → Qh ρ h → Qt ρ t0 → Fits w ((h.2.1 t0).length + 1)) :
    SOK P (lC (compilePureAuxComp MB (rootPRNGBucketAuthHybridC L tL t hE tE plE ikE σvE)))
      (fun ρ y => ∃ h, Qh ρ h ∧ ∀ j, (y.2.2.1 j).length ≤ (h.2.1 j).length + 1)
      (Bh + Bt + Bpl + Bik + Bσv + pbaRootBudget L Bup Bproc Bprng Bprf Bcorr BeqI BsK) := by
  dsimp only [rootPRNGBucketAuthHybridC]
  let opB : (OP).Op → ℕ := fun | .prngUp => Bup | _ => 0
  have hop : ∀ o, o = .prngUp → OpOKT MB o (opB o) := by rintro o rfl; exact hup
  apply sok_le
  · cpa_bind_u
    · cpa_ret; exact liftReE_pair hh (liftReE_pair ht (liftReE_pair hpl (liftReE_pair hik hσv)))
    · cpa_ite_u
      · cpa_triv_expr opB _ hop; simp [cpaExprSafe, ht0]
      · cpa_caseOpt_u
        · cpa_triv_expr opB _ hop; simp [resolveCorrRootE, cpaExprSafe, fits_one hw0]
        · cpa_ret
          exact (liftReE_pair (liftReE_none _) (liftReE_fst_eq (liftReE_v0 _))).conseq (fun _ h => h)
            (fun ρ1 _ ⟨_, hh', _⟩ ⟨_, h2⟩ => ⟨(envHd ρ1).1, hh', fun j => by rw [h2]; exact Nat.le_succ _⟩) le_rfl
        · cpa_ret; apply sok_post
          · cpa_pair
            · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
            · exact liftReE_fst_eq (liftReE_v1 _)
          · exact fun ρ2 _ ⟨_, hh', _⟩ ⟨_, h2⟩ =>
              ⟨(envHd (envTl ρ2)).1, hh', fun j => by rw [h2]; exact Nat.le_succ _⟩
      · cpa_ite_u
        · cpa_triv_expr opB _ hop; simp [orE, isSomeE, cpaExprSafe]
        · cpa_caseOpt_u
          · cpa_triv_expr opB _ hop; simp [resolveCorrRootE, cpaExprSafe, fits_one hw0]
          · cpa_bind_u
            · cpa_query_triv hcorr; exact liftReE_unit _
            · cpa_caseOpt_u
              · exact (liftReE_v0 _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
              · cpa_ret
                exact (liftReE_pair (liftReE_none _) (liftReE_fst_eq (liftReE_v1 _))).conseq (fun _ h => h)
                  (fun ρ2 _ ⟨⟨_, hh', _⟩, _⟩ ⟨_, h2⟩ =>
                    ⟨(envHd (envTl ρ2)).1, hh', fun j => by rw [h2]; exact Nat.le_succ _⟩) le_rfl
              · cpa_ret; apply sok_post
                · cpa_pair
                  · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                  · dsimp only [Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsSetCache,
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsSetFTblAt,
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsSetCorrRoot,
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsCache,
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsFTbl,
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsCorrRoot]
                    cpa_pair
                    · exact liftReE_fst_eq (liftReE_fst_eq (liftReE_v2 _))
                    · cpa_pair
                      · exact liftReE_fst_eq (liftReE_snd_eq (liftReE_fst_eq (liftReE_v2 _)))
                      · cpa_triv_expr opB _ hop; simp [cpaExprSafe, fits_one hw0]
                · exact fun ρ3 _ ⟨⟨_, hh', _⟩, _⟩ ⟨_, _, hf, _⟩ =>
                    ⟨(envHd (envTl (envTl ρ3))).1, hh', fun j => by rw [hf]; exact Nat.le_succ _⟩
          · cpa_ret; apply sok_post
            · cpa_pair
              · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
              · exact liftReE_fst_eq (liftReE_v1 _)
            · exact fun ρ2 _ ⟨_, hh', _⟩ ⟨_, h2⟩ =>
                ⟨(envHd (envTl ρ2)).1, hh', fun j => by rw [h2]; exact Nat.le_succ _⟩
        · cpa_ite_u
          · cpa_triv_expr opB _ hop; simp [cpaExprSafe, ht0]
          · cpa_ite_u
            · cpa_triv_expr opB _ hop; simp [cpaExprSafe, htH]
            · cpa_bind_u
              · cpa_query_triv hprng; exact liftReE_none _
              · cpa_caseOpt_u
                · exact (liftReE_v0 _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
                · cpa_ret
                  exact (liftReE_pair (liftReE_none _) (liftReE_fst_eq (liftReE_v1 _))).conseq (fun _ h => h)
                    (fun ρ2 _ ⟨⟨_, hh', _⟩, _⟩ ⟨_, h2⟩ =>
                      ⟨(envHd (envTl ρ2)).1, hh', fun j => by rw [h2]; exact Nat.le_succ _⟩) le_rfl
                · cpa_bind_u
                  · cpa_query_triv hcorr; exact liftReE_unit _
                  · cpa_caseOpt_u
                    · exact (liftReE_v0 _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
                    · cpa_ret
                      exact (liftReE_pair (liftReE_none _) (liftReE_fst_eq (liftReE_v3 _))).conseq (fun _ h => h)
                        (fun ρ4 _ ⟨⟨⟨_, hh', _⟩, _⟩, _⟩ ⟨_, h2⟩ =>
                          ⟨(envHd (envTl (envTl (envTl ρ4)))).1, hh', fun j => by rw [h2]; exact Nat.le_succ _⟩) le_rfl
                    · cpa_ret; apply sok_post
                      · cpa_pair
                        · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                        · exact liftReE_fst_eq (liftReE_v4 _)
                      · exact fun ρ5 _ ⟨⟨⟨_, hh', _⟩, _⟩, _⟩ ⟨_, h2⟩ =>
                          ⟨(envHd (envTl (envTl (envTl (envTl ρ5))))).1, hh', fun j => by rw [h2]; exact Nat.le_succ _⟩
            · cpa_bind_u
              · cpa_query_triv hprf; cpa_triv_expr opB _ hop; simp [cpaExprSafe]
              · cpa_caseOpt_u
                · exact (liftReE_v0 _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
                · cpa_ret
                  exact (liftReE_pair (liftReE_none _) (liftReE_fst_eq (liftReE_v1 _))).conseq (fun _ h => h)
                    (fun ρ2 _ ⟨⟨_, hh', _⟩, _⟩ ⟨_, h2⟩ =>
                      ⟨(envHd (envTl ρ2)).1, hh', fun j => by rw [h2]; exact Nat.le_succ _⟩) le_rfl
                · cpa_ret; apply sok_post
                  · cpa_pair
                    · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                    · exact liftReE_fst_eq (liftReE_v2 _)
                  · exact fun ρ3 _ ⟨⟨_, hh', _⟩, _⟩ ⟨_, h2⟩ =>
                      ⟨(envHd (envTl (envTl ρ3))).1, hh', fun j => by rw [h2]; exact Nat.le_succ _⟩
          · cpa_ite_u
            · cpa_triv_expr opB _ hop; simp [cpaExprSafe, htH]
            · cpa_ite_u
              · cpa_triv_expr opB _ hop; simp [cpaExprSafe, htH]
              · cpa_bind_u
                · cpa_query_triv hproc; exact liftReE_none _
                · cpa_caseOpt_u
                  · exact (liftReE_v0 _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
                  · cpa_ret
                    exact (liftReE_pair (liftReE_none _) (liftReE_fst_eq (liftReE_v1 _))).conseq (fun _ h => h)
                      (fun ρ2 _ ⟨⟨_, hh', _⟩, _⟩ ⟨_, h2⟩ =>
                        ⟨(envHd (envTl ρ2)).1, hh', fun j => by rw [h2]; exact Nat.le_succ _⟩) le_rfl
                  · cpa_bind_u
                    · cpa_sample_triv hsk; exact liftReE_unit _
                    · cpa_ret; apply sok_post
                      · cpa_pair
                        · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                        · exact liftReE_fst_eq (liftReE_v3 _)
                      · exact fun ρ4 _ ⟨⟨⟨_, hh', _⟩, _⟩, _⟩ ⟨_, h2⟩ =>
                          ⟨(envHd (envTl (envTl (envTl ρ4)))).1, hh', fun j => by rw [h2]; exact Nat.le_succ _⟩
              · cpa_bind_u
                · cpa_query_triv hproc; cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                · cpa_caseOpt_u
                  · exact (liftReE_v0 _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
                  · cpa_ret
                    exact (liftReE_pair (liftReE_none _) (liftReE_fst_eq (liftReE_v1 _))).conseq (fun _ h => h)
                      (fun ρ2 _ ⟨⟨_, hh', _⟩, _⟩ ⟨_, h2⟩ =>
                        ⟨(envHd (envTl ρ2)).1, hh', fun j => by rw [h2]; exact Nat.le_succ _⟩) le_rfl
                  · cpa_bind_u
                    · apply lookupPRNGBucketAuthFC_sessOK MB L hL hL1 (hE := .fst .v2) (tE := .fst (.snd .v2))
                        (ikE := .fst (.snd (.snd (.snd .v2)))) heqI hsk
                      · exact liftReE_fst_eq (liftReE_v2 _)
                      · exact liftReE_fst_eq (liftReE_snd_eq (liftReE_v2 _))
                      · exact (liftReE_fst_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_v2 _))))).conseq
                          (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
                      · intro ρ3 _ _ ⟨⟨hP, hh', ht', _⟩, _⟩ hhEq htEq
                        subst hhEq htEq; exact hTblFit _ _ _ hP hh' ht'
                    · cpa_ret; apply sok_post
                      · cpa_pair
                        · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                        · exact liftReE_snd_eq (liftReE_v0 _)
                      · exact fun _ _ ⟨⟨⟨_, hh', _⟩, _⟩, ⟨_, h0Eq, hlen⟩⟩ ⟨_, h2⟩ => by
                          subst h0Eq; exact ⟨_, hh', fun j => by rw [h2]; exact hlen j⟩
            · cpa_bind_u
              · cpa_query_triv hproc; cpa_triv_expr opB _ hop; simp [cpaExprSafe]
              · cpa_caseOpt_u
                · exact (liftReE_v0 _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
                · cpa_ret
                  exact (liftReE_pair (liftReE_none _) (liftReE_fst_eq (liftReE_v1 _))).conseq (fun _ h => h)
                    (fun ρ2 _ ⟨⟨_, hh', _⟩, _⟩ ⟨_, h2⟩ =>
                      ⟨(envHd (envTl ρ2)).1, hh', fun j => by rw [h2]; exact Nat.le_succ _⟩) le_rfl
                · cpa_bind_u
                  · cpa_query_triv hcorr; exact liftReE_unit _
                  · cpa_caseOpt_u
                    · exact (liftReE_v0 _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
                    · cpa_ret
                      exact (liftReE_pair (liftReE_none _) (liftReE_fst_eq (liftReE_v3 _))).conseq (fun _ h => h)
                        (fun ρ4 _ ⟨⟨⟨_, hh', _⟩, _⟩, _⟩ ⟨_, h2⟩ =>
                          ⟨(envHd (envTl (envTl (envTl ρ4)))).1, hh', fun j => by rw [h2]; exact Nat.le_succ _⟩) le_rfl
                    · cpa_ret; apply sok_post
                      · cpa_pair
                        · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                        · exact liftReE_fst_eq (liftReE_v4 _)
                      · exact fun ρ5 _ ⟨⟨⟨_, hh', _⟩, _⟩, _⟩ ⟨_, h2⟩ =>
                          ⟨(envHd (envTl (envTl (envTl (envTl ρ5))))).1, hh', fun j => by rw [h2]; exact Nat.le_succ _⟩
  · dsimp only [pbaRootBudget, resolveCorrRootE, orE, isSomeE, cpaExprBud, opB,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, CryptoGames.SM.leN,
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsCache,
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsFTbl,
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsCorrRoot,
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsSetCache,
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsSetFTblAt,
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsSetCorrRoot]
    have hml : ∀ a b c : ℕ, a + max b c = max (a + b) (a + c) := fun _ _ _ => by omega
    have hmr : ∀ a b c : ℕ, max a b + c = max (a + c) (b + c) := fun _ _ _ => by omega
    conv_lhs => simp only [Nat.zero_add, Nat.add_zero, max_self, hml, hmr]
    repeat (first | apply max_le | omega)

/-- Parametric `SessOK` for lifted **`prngBucketAuthStartSendC`**. -/
theorem prngBucketAuthStartSendC_sessOK (MB : PB) (L : ℕ) (tL : Option ℕ) (t : ℕ)
    (htL : ∀ m, tL = some m → Fits w m) (ht0 : Fits w t) (htH : Fits w (healEpoch tL))
    (hL : Fits w L) (hL1 : Fits w (L + 1))
    {Γ : List (Ty SP)} {P : Env (mapCtx MB.fSort auxT Γ) → Prop}
    {hE : Expr OP Γ pbaHs} {ctxE : Expr OP Γ (cGsTy prngVpTy)}
    {pE : Expr OP Γ .bool} {tE : Expr OP Γ .nat}
    {γE : Expr OP Γ (.base .γ)} {σvE : Expr OP Γ (.opt (.base .sig))}
    {rE : Expr OP Γ (.opt (.base .ccoins))}
    {Qh Qt} {FsInitSPost : (MB.fSort .k).denote → auxT.denote → (MB.fSort .ss).denote → Prop}
    {Bh Bctx Bt Bγ Bσv Br BsCC Bsend BfsInitS Bup Bproc Bprng Bprf Bcorr BeqI BsK : ℕ}
    (hh : SOK P (lE (compilePureAuxExpr MB hE)) Qh Bh)
    (hctx : SOK P (lE (compilePureAuxExpr MB ctxE)) (fun _ _ => True) Bctx)
    (ht : SOK P (lE (compilePureAuxExpr MB tE)) Qt Bt)
    (hγ : SOK P (lE (compilePureAuxExpr MB γE)) (fun _ _ => True) Bγ)
    (hσv : SOK P (lE (compilePureAuxExpr MB σvE)) (fun _ _ => True) Bσv)
    (hr : SOK P (lE (compilePureAuxExpr MB rE)) (fun _ _ => True) Br)
    (hcc : SmpOKT MB CKASamp.ccoins BsCC)
    (hsend : OpOKT MB CKAOp.ckaSend Bsend)
    (hfsInitS : OpOK MB CKAOp.fsInitSender (fun _ _ => True) FsInitSPost BfsInitS)
    (hup : OpOKT MB CKAOp.prngUp Bup)
    (hproc : QOKT MB PRNGTag.process Bproc)
    (hprng : QOKT MB PRNGTag.challPrng Bprng)
    (hprf : QOKT MB PRNGTag.challPrf Bprf)
    (hcorr : QOKT MB PRNGTag.corr Bcorr)
    (heqI : OpOKT MB CKAOp.eqI BeqI)
    (hsk : SmpOKT MB CKASamp.k BsK)
    (hTblFit : ∀ ρ h t0, P ρ → Qh ρ h → Qt ρ t0 → Fits w ((h.2.1 t0).length + 1)) :
    SOK P (lC (compilePureAuxComp MB (prngBucketAuthStartSendC L tL t hE ctxE pE tE γE σvE rE)))
      (fun ρ y => ∃ h, Qh ρ h ∧ (∀ j, (y.2.2.1 j).length ≤ (h.2.1 j).length + 1) ∧
        ∀ γ' tMsg σ' ss, y.1 = some (γ', tMsg, σ', ss) →
          ∃ kVal, FsInitSPost kVal (ρ.get (auxVar MB.fSort auxT Γ)) ss)
      (Bh + Bctx + Bt + Bγ + Bσv + Br + BsCC + 4 * Bsend + BfsInitS +
        pbaRootBudget L Bup Bproc Bprng Bprf Bcorr BeqI BsK) := by
  dsimp only [prngBucketAuthStartSendC]
  let opB : (OP).Op → ℕ := fun | .ckaSend => Bsend | _ => 0
  let smpB : (IP).smp.Samp → ℕ := fun | .ccoins => BsCC | _ => 0
  have hop : ∀ o, o = .ckaSend → OpOKT MB o (opB o) := by rintro o rfl; exact hsend
  have hsmp : ∀ s, s = .ccoins → SmpOKT MB s (smpB s) := by rintro s rfl; exact hcc
  apply sok_le
  · cpa_bind_u
    · cpa_ret; exact liftReE_pair hh (liftReE_pair hctx (liftReE_pair ht (liftReE_pair hγ (liftReE_pair hσv hr))))
    · cpa_bind_u
      · cpa_triv_comp opB (fun _ => 0) smpB _ (fun _ => False) _ hop (fun _ h => h.elim) hsmp
        simp [cpaCompSafe, cpaExprSafe]
      · cpa_bind_u
        · apply rootPRNGBucketAuthHybridC_sessOK MB L tL t ht0 htH hL hL1
            (hE := .fst .v1) (tE := .fst (.snd (.snd .v1)))
            (plE := postLeakBucketE tL (.fst (.snd .v1)))
            (ikE := .snd (.snd (.op (O := OP) CKAOp.ckaSend (.pair (.fst (.snd (.snd (.snd .v1)))) .v0))))
            (σvE := .fst (.snd (.snd (.snd (.snd .v1)))))
            hup hproc hprng hprf hcorr heqI hsk
          · exact liftReE_fst_eq (liftReE_v1 _)
          · exact liftReE_fst_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_v1 _)))
          · cpa_triv_expr opB _ hop
            simp [postLeakBucketE, ltOptE, cpaExprSafe, cpaE_optNatLit_safe tL htL]
          · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
          · exact (liftReE_fst_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_v1 _)))))).conseq
              (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
          · intro ρ2 _ _ ⟨⟨hP, hh', _, ht', _⟩, _⟩ hhEq htEq
            subst hhEq htEq; exact hTblFit _ _ _ hP hh' ht'
        · cpa_caseOpt_u
          · exact (liftReE_fst_eq (liftReE_v0 _)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
          · cpa_ret
            exact (liftReE_pair (liftReE_none _) (liftReE_snd_eq (liftReE_v0 _))).conseq (fun _ h => h)
              (fun _ _ ⟨⟨⟨_, hh', _⟩, _⟩, ⟨_, h0Eq, hlen⟩⟩ ⟨h1, h2⟩ => by
                subst h0Eq; exact ⟨_, hh', fun j => by rw [h2]; exact hlen j, fun _ _ _ _ hEq => by rw [h1] at hEq; cases hEq⟩) le_rfl
          · cpa_ret
            apply sok_post
            · cpa_pair
              · cpa_some; cpa_pair
                · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                · cpa_pair
                  · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                  · cpa_pair
                    · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                    · apply cpaE_op_ex MB CKAOp.fsInitSender (.snd .v0) hfsInitS
                      exact liftReE_snd_eq (liftReE_v0 _)
              · dsimp only [Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsSetCache,
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsSetFTblAt,
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsSetCorrRoot,
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsCache,
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsFTbl,
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsCorrRoot]
                cpa_pair
                · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                · exact liftReE_snd_eq (liftReE_snd_eq (liftReE_v1 _))
            · rintro _ ⟨r?, _, h2⟩ ⟨⟨⟨_, hh', _⟩, _⟩, ⟨_, h0Eq, hlen⟩⟩ ⟨⟨⟨_, _, _, ss⟩, ⟨_, _, _, hss⟩, h1⟩, _, hh2⟩
              subst h0Eq
              refine ⟨_, hh', fun j => by rw [hh2]; exact hlen j, fun _ _ _ _ hEq => ?_⟩
              rw [h1] at hEq; injection hEq with hEq; rcases Prod.mk.inj hEq with ⟨_, hEq⟩
              rcases Prod.mk.inj hEq with ⟨_, hEq⟩; rcases Prod.mk.inj hEq with ⟨_, rfl⟩
              rw [get_auxVar_cons, get_auxVar_cons, get_auxVar_cons, get_auxVar_cons] at hss; exact hss
  · dsimp [postLeakBucketE, ltOptE, cpaCompBud, cpaExprBud, opB, smpB]; rw [cpaE_optNatLit_bud]; omega

/-- Parametric `SessOK` for lifted **`prngBucketAuthStartRecvC`**. -/
theorem prngBucketAuthStartRecvC_sessOK (MB : PB) (L Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (hqep1 : Fits w (qep + 1)) (hΔ : Fits w (2 + Δcka))
    (htL : ∀ m, tL = some m → Fits w m ∧ Fits w (m + (2 + Δcka)))
    (ht0 : Fits w t) (htH : Fits w (healEpoch tL)) (hL : Fits w L) (hL1 : Fits w (L + 1))
    {Γ : List (Ty SP)} {P : Env (mapCtx MB.fSort auxT Γ) → Prop}
    {hE : Expr OP Γ pbaHs} {ctxE : Expr OP Γ (cGsTy prngVpTy)}
    {pE : Expr OP Γ .bool} {tE : Expr OP Γ .nat}
    {γE : Expr OP Γ (.base .γ)} {σvE : Expr OP Γ (.opt (.base .sig))}
    {tnE : Expr OP Γ (.base .t)}
    {Qh Qt} {FsInitRPost : (MB.fSort .k).denote → auxT.denote → (MB.fSort .rs).denote → Prop}
    {Bh Bctx Bt Bγ Bσv Btn BeqT Brecv Bup Bprf BeqI BsK BfsInitR : ℕ}
    (hh : SOK P (lE (compilePureAuxExpr MB hE)) Qh Bh)
    (hctx : SOK P (lE (compilePureAuxExpr MB ctxE)) (fun _ _ => True) Bctx)
    (ht : SOK P (lE (compilePureAuxExpr MB tE)) Qt Bt)
    (hγ : SOK P (lE (compilePureAuxExpr MB γE)) (fun _ _ => True) Bγ)
    (hσv : SOK P (lE (compilePureAuxExpr MB σvE)) (fun _ _ => True) Bσv)
    (htn : SOK P (lE (compilePureAuxExpr MB tnE)) (fun _ _ => True) Btn)
    (heqT : OpOKT MB CKAOp.eqT BeqT)
    (hrecv : OpOKT MB CKAOp.ckaReceive Brecv)
    (hup : OpOKT MB CKAOp.prngUp Bup)
    (hprf : QOKT MB PRNGTag.challPrf Bprf)
    (heqI : OpOKT MB CKAOp.eqI BeqI)
    (hsk : SmpOKT MB CKASamp.k BsK)
    (hfsInitR : OpOK MB CKAOp.fsInitReceiver (fun _ _ => True) FsInitRPost BfsInitR)
    (hTblFit : ∀ ρ h t0, P ρ → Qh ρ h → Qt ρ t0 → Fits w ((h.2.1 t0).length + 1)) :
    SOK P (lC (compilePureAuxComp MB (prngBucketAuthStartRecvC L Δcka qep tL t hE ctxE pE tE γE σvE tnE)))
      (fun ρ y => ∃ h, Qh ρ h ∧ (∀ j, (y.2.2.1 j).length ≤ (h.2.1 j).length + 1) ∧
        ∀ γ' σ' rs, y.1 = some (some (γ', σ', rs)) →
          ∃ kVal, FsInitRPost kVal (ρ.get (auxVar MB.fSort auxT Γ)) rs)
      (Bh + Bctx + Bt + Bγ + Bσv + Btn + BeqT +
        pbaStartRecvBranchBudget L Brecv Bup Bprf BeqI BsK BfsInitR) := by
  dsimp only [prngBucketAuthStartRecvC]
  let opB : (OP).Op → ℕ := fun | .eqT => BeqT | .ckaReceive => Brecv | .prngUp => Bup | _ => 0
  have hop : ∀ o, (o = .eqT ∨ o = .ckaReceive ∨ o = .prngUp) → OpOKT MB o (opB o) := by
    rintro o (rfl | rfl | rfl); exact heqT; exact hrecv; exact hup
  have htL1 : ∀ m, tL = some m → Fits w m := fun m hm => (htL m hm).1
  apply sok_le
  · cpa_bind_u
    · cpa_ret; exact liftReE_pair hh (liftReE_pair hctx (liftReE_pair ht (liftReE_pair hγ (liftReE_pair hσv htn))))
    · cpa_caseOpt_u
      · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
      · cpa_ite_u
        · apply sok_post
          · apply liftReE_and
            · cpa_triv_expr opB _ hop; simp [cpaExprSafe, hqep1]
            · apply cpaE_validGuessE_triv MB (2 + Δcka) tL hΔ htL (tE := .fst (.snd (.snd .v0)))
              exact (liftReE_fst_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_v0 _)))).conseq
                (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
          · exact fun _ _ _ _ => trivial
        · cpa_ite_u
          · cpa_triv_expr opB _ hop; simp [cpaExprSafe, htH]
          · cpa_ret
            exact (liftReE_pair (liftReE_none _) (liftReE_fst_eq (liftReE_v0 _))).conseq (fun _ h => h)
              (fun ρ1 _ ⟨_, hh', _⟩ ⟨h1, h2⟩ =>
                ⟨(envHd ρ1).1, hh', fun j => by rw [h2]; exact Nat.le_succ _,
                  fun _ _ _ hEq => by rw [h1] at hEq; cases hEq⟩) le_rfl
          · cpa_ite_u
            · cpa_triv_expr opB _ hop
              simp [orE, postLeakBucketE, ltOptE, isSomeE, cpaExprSafe, ht0, cpaE_optNatLit_safe tL htL1]
            · cpa_caseOpt_u
              · cpa_triv_expr opB _ hop; simp [resolveCorrRootE, cpaExprSafe, fits_one hw0]
              · cpa_ret
                exact (liftReE_pair (liftReE_none _) (liftReE_fst_eq (liftReE_v0 _))).conseq (fun _ h => h)
                  (fun ρ1 _ ⟨_, hh', _⟩ ⟨h1, h2⟩ =>
                    ⟨(envHd ρ1).1, hh', fun j => by rw [h2]; exact Nat.le_succ _,
                      fun _ _ _ hEq => by rw [h1] at hEq; cases hEq⟩) le_rfl
              · cpa_ret
                apply sok_post
                · cpa_pair
                  · cpa_some; cpa_some; cpa_pair
                    · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                    · cpa_pair
                      · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                      · apply cpaE_op_ex MB CKAOp.fsInitReceiver
                          (.snd (.op (O := OP) CKAOp.prngUp (.pair .v0 (.snd (.op (O := OP) CKAOp.ckaReceive (.pair (.fst (.snd (.snd (.snd .v1)))) (.snd (.snd (.snd (.snd (.snd .v1)))))))))))
                          hfsInitR
                        cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                  · exact liftReE_fst_eq (liftReE_v1 _)
                · rintro ρ2 ⟨r?, h⟩ ⟨_, hh', _⟩ ⟨⟨_, ⟨_, ⟨_, _, hrs⟩, h2⟩, h1⟩, h3⟩
                  refine ⟨(envHd (envTl ρ2)).1, hh', fun j => by rw [h3]; exact Nat.le_succ _, fun _ _ _ hEq => ?_⟩
                  rw [h1, h2] at hEq; injection hEq with hEq; injection hEq with hEq
                  rcases Prod.mk.inj hEq with ⟨_, hEq⟩; rcases Prod.mk.inj hEq with ⟨_, rfl⟩
                  rw [get_auxVar_cons, get_auxVar_cons] at hrs; exact hrs
            · cpa_ite_u
              · cpa_triv_expr opB _ hop; simp [cpaExprSafe, ht0]
              · cpa_bind_u
                · cpa_query_triv hprf; cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                · cpa_caseOpt_u
                  · exact (liftReE_v0 _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
                  · cpa_ret
                    exact (liftReE_pair (liftReE_none _) (liftReE_fst_eq (liftReE_v1 _))).conseq (fun _ h => h)
                      (fun ρ2 _ ⟨⟨_, hh', _⟩, _⟩ ⟨h1, h2⟩ =>
                        ⟨(envHd (envTl ρ2)).1, hh', fun j => by rw [h2]; exact Nat.le_succ _,
                          fun _ _ _ hEq => by rw [h1] at hEq; cases hEq⟩) le_rfl
                  · cpa_ret
                    apply sok_post
                    · cpa_pair
                      · cpa_some; cpa_some; cpa_pair
                        · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                        · cpa_pair
                          · exact liftReE_some (liftReE_fst_eq (liftReE_v0 _))
                          · apply cpaE_op_ex MB CKAOp.fsInitReceiver (.snd .v0) hfsInitR
                            exact liftReE_snd_eq (liftReE_v0 _)
                      · exact liftReE_fst_eq (liftReE_v2 _)
                    · rintro ρ3 ⟨r?, h⟩ ⟨⟨_, hh', _⟩, _⟩ ⟨⟨_, ⟨_, ⟨_, _, hrs⟩, h2⟩, h1⟩, h3⟩
                      refine ⟨(envHd (envTl (envTl ρ3))).1, hh', fun j => by rw [h3]; exact Nat.le_succ _, fun _ _ _ hEq => ?_⟩
                      rw [h1, h2] at hEq; injection hEq with hEq; injection hEq with hEq
                      rcases Prod.mk.inj hEq with ⟨_, hEq⟩; rcases Prod.mk.inj hEq with ⟨_, rfl⟩
                      rw [get_auxVar_cons, get_auxVar_cons, get_auxVar_cons] at hrs; exact hrs
              · cpa_ite_u
                · cpa_triv_expr opB _ hop; simp [cpaExprSafe, htH]
                · cpa_bind_u
                  · apply lookupPRNGBucketAuthFC_sessOK MB L hL hL1 (hE := .fst .v0) (tE := .fst (.snd (.snd .v0)))
                      (ikE := .snd (.op (O := OP) CKAOp.ckaReceive (.pair (.fst (.snd (.snd (.snd .v0)))) (.snd (.snd (.snd (.snd (.snd .v0))))))))
                      heqI hsk
                    · exact liftReE_fst_eq (liftReE_v0 _)
                    · exact liftReE_fst_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_v0 _)))
                    · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                    · intro ρ1 _ _ ⟨hP, hh', _, ht', _⟩ hhEq htEq
                      subst hhEq htEq; exact hTblFit _ _ _ hP hh' ht'
                  · cpa_ret
                    apply sok_post
                    · cpa_pair
                      · cpa_some; cpa_some; cpa_pair
                        · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
                        · cpa_pair
                          · exact liftReE_none _
                          · apply cpaE_op_ex MB CKAOp.fsInitReceiver (.fst .v0) hfsInitR
                            exact liftReE_fst_eq (liftReE_v0 _)
                      · exact liftReE_snd_eq (liftReE_v0 _)
                    · rintro _ ⟨r?, h⟩ ⟨⟨_, hh', _⟩, ⟨_, h0Eq, hlen⟩⟩ ⟨⟨_, ⟨_, ⟨_, _, hrs⟩, h2⟩, h1⟩, h3⟩
                      subst h0Eq
                      refine ⟨_, hh', fun j => by rw [h3]; exact hlen j, fun _ _ _ hEq => ?_⟩
                      rw [h1, h2] at hEq; injection hEq with hEq; injection hEq with hEq
                      rcases Prod.mk.inj hEq with ⟨_, hEq⟩; rcases Prod.mk.inj hEq with ⟨_, rfl⟩
                      rw [get_auxVar_cons, get_auxVar_cons] at hrs; exact hrs
                · cpa_ret
                  exact (liftReE_pair (liftReE_some (liftReE_none _)) (liftReE_fst_eq (liftReE_v0 _))).conseq (fun _ h => h)
                    (fun ρ1 _ ⟨_, hh', _⟩ ⟨⟨_, h2, h1⟩, h3⟩ =>
                      ⟨(envHd ρ1).1, hh', fun j => by rw [h3]; exact Nat.le_succ _,
                        fun _ _ _ hEq => by rw [h1, h2] at hEq; cases hEq⟩) le_rfl
        · cpa_ret
          exact (liftReE_pair (liftReE_some (liftReE_none _)) (liftReE_fst_eq (liftReE_v0 _))).conseq (fun _ h => h)
            (fun ρ1 _ ⟨_, hh', _⟩ ⟨⟨_, h2, h1⟩, h3⟩ =>
              ⟨(envHd ρ1).1, hh', fun j => by rw [h3]; exact Nat.le_succ _,
                fun _ _ _ hEq => by rw [h1, h2] at hEq; cases hEq⟩) le_rfl
      · cpa_ret
        apply sok_post
        · cpa_pair
          · cpa_some; cpa_some; cpa_pair
            · cpa_triv_expr opB _ hop; simp [cpaExprSafe]
            · cpa_pair
              · cpa_triv_expr opB _ hop; simp [resolveCorrRootE, cpaExprSafe]
              · apply cpaE_op_ex MB CKAOp.fsInitReceiver (.snd .v0) hfsInitR
                exact liftReE_snd_eq (liftReE_v0 _)
          · exact liftReE_fst_eq (liftReE_v1 _)
        · rintro ρ2 ⟨r?, h⟩ ⟨_, hh', _⟩ ⟨⟨_, ⟨_, ⟨_, _, hrs⟩, h2⟩, h1⟩, h3⟩
          refine ⟨(envHd (envTl ρ2)).1, hh', fun j => by rw [h3]; exact Nat.le_succ _, fun _ _ _ hEq => ?_⟩
          rw [h1, h2] at hEq; injection hEq with hEq; injection hEq with hEq
          rcases Prod.mk.inj hEq with ⟨_, hEq⟩; rcases Prod.mk.inj hEq with ⟨_, rfl⟩
          rw [get_auxVar_cons, get_auxVar_cons] at hrs; exact hrs
  · dsimp only [pbaStartRecvBranchBudget, orE, postLeakBucketE, ltOptE, isSomeE, resolveCorrRootE, cpaExprBud, opB,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, CryptoGames.SM.leN,
      CryptoGames.SM.Engine.cGsTL, CryptoGames.SM.Engine.cGsEpoch, CryptoGames.SM.Engine.cGsIdx,
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsCache,
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsFTbl,
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsCorrRoot]
    rw [cpaE_optNatLit_bud]
    have hml : ∀ a b c : ℕ, a + max b c = max (a + b) (a + c) := fun _ _ _ => by omega
    have hmr : ∀ a b c : ℕ, max a b + c = max (a + c) (b + c) := fun _ _ _ => by omega
    conv_lhs => simp only [Nat.zero_add, Nat.add_zero, max_self, hml, hmr]
    repeat (first | apply max_le | omega)

/-- Parametric `SessOK` for lifted **`initPRNGBucketAuthEStateC`**. -/
theorem initPRNGBucketAuthEStateC_sessOK (MB : PB) (L : ℕ) (tL : Option ℕ) (t : ℕ)
    (ht0 : Fits w t) (htH : Fits w (healEpoch tL)) (hL : Fits w L) (hL1 : Fits w (L + 1))
    {Γ : List (Ty SP)} {P : Env (mapCtx MB.fSort auxT Γ) → Prop}
    {bE : Expr OP Γ .bool}
    {FsInitSPost : (MB.fSort .k).denote → auxT.denote → (MB.fSort .ss).denote → Prop}
    {FsInitRPost : (MB.fSort .k).denote → auxT.denote → (MB.fSort .rs).denote → Prop}
    {Bb BsKC Blam BinitA BinitB BfsInitS BfsInitR Bup Bproc Bprng Bprf Bcorr BeqI BsK : ℕ}
    (hb : SOK P (lE (compilePureAuxExpr MB bE)) (fun _ _ => True) Bb)
    (hkc : SmpOKT MB CKASamp.kc BsKC)
    (hlam : OpOKT MB CKAOp.lamI Blam)
    (hinitA : OpOKT MB CKAOp.ckaInitA BinitA)
    (hinitB : OpOKT MB CKAOp.ckaInitB BinitB)
    (hfsInitS : OpOK MB CKAOp.fsInitSender (fun _ _ => True) FsInitSPost BfsInitS)
    (hfsInitR : OpOK MB CKAOp.fsInitReceiver (fun _ _ => True) FsInitRPost BfsInitR)
    (hup : OpOKT MB CKAOp.prngUp Bup)
    (hproc : QOKT MB PRNGTag.process Bproc)
    (hprng : QOKT MB PRNGTag.challPrng Bprng)
    (hprf : QOKT MB PRNGTag.challPrf Bprf)
    (hcorr : QOKT MB PRNGTag.corr Bcorr)
    (heqI : OpOKT MB CKAOp.eqI BeqI)
    (hsk : SmpOKT MB CKASamp.k BsK) :
    SOK P (lC (compilePureAuxComp MB (initPRNGBucketAuthEStateC L tL t bE)))
      (fun ρ es => (∀ j, (es.2.1.2.1 j).length ≤ 1) ∧
        ((∃ b γA γB,
          es.1 = (((partyEnc .A, none, none, (fun _ => none), γA, none, 0),
                   (partyEnc .B, none, none, (fun _ => none), γB, none, 0)),
                  b, false, (0, 0), (0, 0), none, [], [],
                  ((fun _ _ => false), (fun _ _ => false)), ((fun _ => 0), (fun _ => 0)), [], [])) ∨
        (∃ b γA γB σv kVal ssB rsA,
          FsInitSPost kVal (ρ.get (auxVar MB.fSort auxT Γ)) ssB ∧
          FsInitRPost kVal (ρ.get (auxVar MB.fSort auxT Γ)) rsA ∧
          es.1 = (((partyEnc .A, σv, none, (fun j => if j = 0 then some rsA else none), γA, none, 0),
                   (partyEnc .B, σv, some ssB, (fun _ => none), γB, none, 0)),
                  b, false, (0, 0), (0, 0), none, [], [],
                  ((fun _ _ => false), (fun _ _ => false)), ((fun _ => 0), (fun _ => 0)), [], []))))
      (Bb + BsKC + Blam + pbaRootBudget L Bup Bproc Bprng Bprf Bcorr BeqI BsK +
        2 * (BinitA + BinitB + BfsInitS + BfsInitR)) := by
  dsimp only [initPRNGBucketAuthEStateC]
  have hEmpty : ∀ {Γ' : List (Ty SP)} (P' : Env (mapCtx MB.fSort auxT Γ') → Prop),
      SOK P' (lE (compilePureAuxExpr MB (.pair (.tconst .none) (.pair (.tconst .nil) .none) : Expr OP Γ' pbaHs)))
        (fun _ h => ∀ j, h.2.1 j = []) 0 := fun P' =>
    liftReE_cpa_noOp MB _ rfl (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW])
      (fun _ _ _ _ => rfl)
  apply sok_le
  · cpa_bind_u
    · cpa_ret; exact hb
    · cpa_bind_u
      · cpa_sample_triv hkc; exact liftReE_unit _
      · cpa_bind_u
        · apply rootPRNGBucketAuthHybridC_sessOK MB L tL t ht0 htH hL hL1
            (Γ := .base .kc :: .bool :: Γ)
            (hE := Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsEmptyE)
            (tE := .nat 0) (plE := .bool false) (ikE := .op (O := OP) CKAOp.lamI .unit) (σvE := .none)
            hup hproc hprng hprf hcorr heqI hsk
          · dsimp only [Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.pbaHsEmptyE]
            exact hEmpty (Γ' := .base .kc :: .bool :: Γ) _
          · exact (liftReE_nat _ 0 fits_zero).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
          · exact (liftReE_bool _ false).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
          · exact liftReE_compilePureAuxExpr_op (Γ := .base .kc :: .bool :: Γ)
              (OpPre := fun _ _ => True) (OpPost := fun _ _ _ => True)
              MB CKAOp.lamI .unit (liftReE_unit _) hlam
              (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
          · exact (liftReE_none _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
          · intro _ h t0 _ hh0 _; rw [hh0 t0]; exact fits_one hw0
        · apply sok_post
          · dsimp only [CryptoGames.SM.Engine.esMk]
            apply initPartiesBody_sessOK MB (hsT := pbaHs)
              (Γ := .prod (.opt (.prod (.opt (.base .sig)) (.base .k))) pbaHs :: .base .kc :: .bool :: Γ)
              (bE := .v2) (kcE := .v1) (stepE := .fst .v0)
              (hE := .snd .v0) (bE' := .v3) (kcE' := .v2) (hE' := .snd .v1)
              (Qh := fun _ h => ∀ j, (h.2.1 j).length ≤ 1) hinitA hinitB hfsInitS hfsInitR
            · exact (liftReE_v2 _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
            · exact (liftReE_v1 _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
            · exact (liftReE_fst_eq (liftReE_v0 _)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
            · exact (liftReE_snd_eq (liftReE_v0 _)).conseq (fun _ h => h)
                (fun _ _ ⟨_, ⟨_, hh0, hlen⟩⟩ hEq => fun j => by
                  rw [hEq]; have := hlen j; rw [hh0 j] at this; exact this) le_rfl
            · exact (liftReE_v3 _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
            · exact (liftReE_v2 _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
            · exact (liftReE_snd_eq (liftReE_v1 _)).conseq (fun _ h => h)
                (fun _ _ ⟨_, ⟨_, hh0, hlen⟩⟩ hEq => fun j => by
                  rw [hEq]; have := hlen j; rw [hh0 j] at this; exact this) le_rfl
          · rintro ρ es _ ⟨hlen, h⟩
            rw [get_auxVar_cons, get_auxVar_cons, get_auxVar_cons] at h
            exact ⟨hlen, h⟩
  · omega

end PrngHooks

/-! ### §3. Definitional `liftRe*` ↔ `kitLift*` Bridges -/

section ConcreteWitnesses

/-- Definitional bridge between `LiftReC.liftReC` and `KitLiftRe.kitLiftC` on an abstract `c`. -/
theorem liftReC_eq_kitLiftC
    {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t) :
    liftReC C K Dh encPt encT decT lam I hw0 c =
      Computational.Proofs.WordRAM.Session.KitLiftRe.kitLiftC C K Dh encPt encT decT lam I hw0 c :=
  rfl

/-- Definitional bridge between `LiftReC.liftReE` and `KitLiftRe.kitLiftE` on an abstract `e`. -/
theorem liftReE_eq_kitLiftE
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) :
    liftReE C K Dh encPt encT decT lam I hw0 e =
      Computational.Proofs.WordRAM.Session.KitLiftRe.kitLiftE C K Dh encPt encT decT lam I hw0 e :=
  rfl

end ConcreteWitnesses

end Computational.Proofs.WordRAM.Session.Fig8PrngHooksSOK
