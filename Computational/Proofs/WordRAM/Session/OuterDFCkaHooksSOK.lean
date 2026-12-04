/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFCkaUBucket  -- proof-setup: allow-public-import ckaSrcIface, StartRecvOpCerts, and redCKAAuthDFPaperBucketProgGen appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts  -- proof-setup: allow-public-import ckaQueryCert_gen / ckaSrcSig appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE  -- proof-setup: allow-public-import liftReE / liftReC appear in exported signatures
public import Computational.Proofs.ReductionDsl.SM.RedCKA  -- proof-setup: allow-public-import initCKAEStateC, ckaStartSendC, ckaFsSendC, ckaFsRecvC, ckaCommitC, ckaRevealC appear in exported signatures

/-!
# Shared unshifted `RedCKA` hook `SessOK` certificates (`OuterDFCkaHooksSOK`, `#57` / `SESS-ODF-7`)

**Not trusted.** Zero-duplication `SessOK` wrapper layer for the 5 unshifted `RedCKA` hooks
(`ckaStartSendC`, `ckaFsSendC`, `ckaFsRecvC`, `ckaCommitC`, `ckaRevealC`) plus `initCKAEStateC`,
used by **`#57` (`SESS-ODF-7`, `B_cka_u`, `hooksCKABucketParPaperC`)**, parametric over:

* a **`CkaOpCerts`** record bundling `SessOK` certificates for the `ckaOpMacro` bodies (populated
  directly from `OuterDFPrngOps` once landed), preserving arbitrary **`SsInitPost`**,
  **`RsInitPost`**, **`FsSendPre`/`FsSendPost`**, and **`FsRecvPre`/`FsRecvPost`** predicates;
* arbitrary per-tag `CKATag` query budgets `Bq : CKATag → ℕ` (instantiated via
  `OuterDFCkaQueryCerts.ckaQueryCert_gen` or tight `ckaQueryCert_tight`);
* arbitrary `bv256` uniform sampler budget `BsBv256 : ℕ`.

Combined with `OuterDFCkaUBucket.hooksCKABucketParPaperC_startRecv_sessOK` (`fd10bf245a`), this
covers **all 6 hooks** of `hooksCKABucketParPaperC` and `initCKAEStateC` with exact postconditions
ready for `OuterDFCkaDFAdapters.fig8DFROutBound_arm0/arm1/arm2`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM.Engine (cGsTy cRecTy)
open CryptoGames.SM.Construction (Mode ckaEsTy ckaHsTy ckaVpTy ckaCommitC ckaFsRecvC ckaFsSendC
  ckaRevealC ckaStartSendC initCKAEStateC)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (CkaG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicBaseUnif AtomicUnifBase CKATag Comp Env Expr IdKey PtT Ty
  UniformSamplerTag Var atomicFig8Ops atomicSessionOps atomicSig ckaStT ckaTargetIface
  fsRecvStT fsSendStT lctT lpubT PlainT)

namespace Computational.Proofs.WordRAM.Session.OuterDFCkaHooksSOK

open Computational.Proofs.ReductionDsl.MacroLift (auxVar callMacroAux mapCtx mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compilePureAuxComp compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaOpMacro ckaPureAuxBundle ckaSampMacro
  fig8CkaOpsShallow fSortCKA)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8Compile (withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts (aEnc_bv256_len ckaQueryCert_gen
  ckaSrcSig)
open Computational.Proofs.WordRAM.Session.OuterDFCkaUBucket (StartRecvOpCerts ckaSrcIface
  fits_small isNoOpE liftReE_compilePureAuxExpr_noOp)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReC_bind_ok liftReC_caseOpt
  liftReC_ite liftReC_ret_eq liftReC_sample_bv256_unit liftReE_and liftReE_bool
  liftReE_callPureMacroAux liftReE_eqN liftReE_fst liftReE_lt liftReE_nat liftReE_nil
  liftReE_none liftReE_not liftReE_pair liftReE_snd liftReE_some liftReE_tconst liftReE_tset
  liftReE_unit liftReE_var)

local notation:25 h:25 " <~ " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)


section SharedHooks

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {hw0 : 0 < w}
  {A : AnsPred (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}

local notation "lRE" => liftReE C K Dh encPt encT decT lam
local notation "lRC" => liftReC C K Dh encPt encT decT lam

/-! ## §0. Parametric `CkaOpCerts` + query/sampler bundles -/

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
/-- Exact `BitVec 256` `ValFitsW` convenience lemma (always holds once `64 ≤ w`, independent of
data values). -/
theorem bv256_valFitsW (hw64 : 64 ≤ w) (x : BitVec 256) : ValFitsW w (aEnc ℓ Pt) (.base .bv256) x := by
  change (aEnc ℓ Pt .bv256 x).length < 2 ^ w
  rw [aEnc_bv256_len]
  exact lt_of_lt_of_le (by norm_num : 256 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)

/-- Reusable `ckaOpMacro` `SessOK` certificate bundle (populated directly from `OuterDFPrngOps`).
Every macro gets its own budget and exact postcondition needed by `OuterDFCkaDFAdapters` arm
bounds (`SsInitPost`, `RsInitPost`, `FsSendPre`/`FsSendPost`, `FsRecvPre`/`FsRecvPost`). -/
structure CkaOpCerts (idOf : Party → IdentityKey) (B0 B : ℕ)
    (SsInitPost : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote → Prop)
    (RsInitPost : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote → Prop)
    (FsSendPre : ((fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ×
      (ℕ × Option Pt) × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)) → Prop)
    (FsSendPost : ((fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ×
      (ℕ × Option Pt) × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)) →
      ((fsSendStT (ℓ := ℓ) (Pt := Pt)).denote × (lctT (ℓ := ℓ) (Pt := Pt)).denote) → Prop)
    (FsRecvPre : ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ×
      (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) → Prop)
    (FsRecvPost : ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) →
      Option ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote × ℕ × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)) → Prop)
    (BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BlamI : ℕ) : Prop where
  ckaInitA : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B)) (lRE (ckaTargetIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .ckaInitA))
    (fun _ _ => True) BinitA
  ckaInitB : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B)) (lRE (ckaTargetIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .ckaInitB))
    (fun _ _ => True) BinitB
  ckaSend : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B)) (lRE (ckaTargetIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .ckaSend))
    (fun _ _ => True) BckaSend
  ckaReceive : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B)) (lRE (ckaTargetIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .ckaReceive))
    (fun _ _ => True) BckaRecv
  prngInit : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B)) (lRE (ckaTargetIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .prngInit))
    (fun _ _ => True) BprngInit
  prngUp : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B)) (lRE (ckaTargetIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .prngUp))
    (fun _ _ => True) BprngUp
  fsInitSender : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B)) (lRE (ckaTargetIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .fsInitSender))
    (fun _ ss => SsInitPost ss) BfsInitS
  fsInitReceiver : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B)) (lRE (ckaTargetIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .fsInitReceiver))
    (fun _ rs => RsInitPost rs) BfsInitR
  fsSend : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ => FsSendPre (envHd ρ) ∧ envHd (envTl ρ) = (idOf .A, idOf .B)) (lRE (ckaTargetIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .fsSend))
    (fun ρ y => FsSendPost (envHd ρ) y) BfsSend
  fsReceive : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ => FsRecvPre (envHd ρ) ∧ envHd (envTl ρ) = (idOf .A, idOf .B)) (lRE (ckaTargetIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 (.fsReceive B)))
    (fun ρ y => FsRecvPost (envHd ρ) y) BfsRecv
  eqT : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B)) (lRE (ckaTargetIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .eqT))
    (fun _ _ => True) BeqT
  lamI : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B)) (lRE (ckaTargetIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .lamI))
    (fun _ _ => True) BlamI

/-- Project a `CkaOpCerts` directly to `OuterDFCkaUBucket.StartRecvOpCerts`. -/
theorem CkaOpCerts.toStartRecv {idOf : Party → IdentityKey} {B0 B : ℕ}
    {SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost}
    {BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR BfsSend BfsRecv BeqT BlamI : ℕ}
    (h : CkaOpCerts (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 B
      SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost
      BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BlamI) :
    StartRecvOpCerts (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0)
      idOf B0 RsInitPost BeqT BckaRecv BprngUp BfsInitR :=
  ⟨h.eqT, h.ckaReceive, h.prngUp, h.fsInitReceiver⟩

/-! ## §1. Local `callPureMacroAux` / `CKASamp.bv256` / `CKATag` call helpers -/

/-- Lift a `CKAOp` macro certificate through `compilePureAuxExpr` (carrying an arbitrary argument
precondition `Qarg` and argument-dependent postcondition `Qpost`). -/
theorem liftReE_ckaOp_rel {idOf : Party → IdentityKey} {B0 : ℕ} (o : CKAOp) {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    {P : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {a : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
      ((fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0).dom o)}
    {Qarg : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
      ((fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0).dom o)).denote → Prop}
    {Qpost : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
      ((fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0).dom o)).denote →
      (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
        ((fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0).cod o)).denote → Prop}
    {Ba Bop : ℕ} (hop : SessOK w (aEnc ℓ Pt) A Wd (fun ρ => Qarg (envHd ρ) ∧ envHd (envTl ρ) = (idOf .A, idOf .B))
      (lRE (ckaTargetIface ℓ Pt) hw0 (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o))
      (fun ρ y => Qpost (envHd ρ) y) Bop)
    {Qpa : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) →
      (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
        ((fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0).dom o)).denote → Prop}
    (ha : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) a))
      Qpa Ba)
    (hq : ∀ ρ x, P ρ → Qpa ρ x → Qarg x) (haux : ∀ ρ, P ρ →
      ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B)) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr M (.op o a)))
      (fun ρ y => ∃ x, Qpa ρ x ∧ Qpost x y) (Ba + Bop) := by
  intro M
  have hmac := liftReE_callPureMacroAux (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd)
    (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ hop
  exact OuterDFPrngLiftE.liftReE_letE ha (hmac.conseq
    (fun ρ h => ⟨hq (envTl ρ) (envHd ρ) h.1 h.2, by
      rcases ρ with _ | ⟨_, r⟩; exact haux r h.1⟩)
    (fun ρ y h hy => ⟨envHd ρ, h.2, hy⟩) le_rfl)

/-- Simple `Qarg := True` specialization of `liftReE_ckaOp_rel`. -/
theorem liftReE_ckaOp {idOf : Party → IdentityKey} {B0 : ℕ} (o : CKAOp) {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    {P : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {a : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ
      ((fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0).dom o)}
    {Qpost : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
      ((fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0).cod o)).denote → Prop}
    {Ba Bop : ℕ} (hop : SessOK w (aEnc ℓ Pt) A Wd (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
      (lRE (ckaTargetIface ℓ Pt) hw0 (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o))
      (fun _ y => Qpost y) Bop)
    (ha : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) a))
      (fun _ _ => True) Ba)
    (haux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B)) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr M (.op o a)))
      (fun _ y => Qpost y) (Ba + Bop) := by
  intro M
  exact (liftReE_ckaOp_rel o (hop.conseq (fun _ h => h.2) (fun _ _ _ hy => hy) le_rfl)
    ha (fun _ _ _ _ => trivial) haux).conseq
    (fun _ h => h) (fun _ _ _ ⟨_, _, hy⟩ => hy) le_rfl

/-- Map a source `CryptoGames.CKA.CKATag` to the target `ReductionDsl.CKATag`. -/
@[expose] def toRedCKATag : CryptoGames.CKA.CKATag → CKATag
  | .send => .send
  | .sendBad => .sendBad
  | .chall => .chall
  | .receive => .receive
  | .corr => .corr

/-- `SessOK` for `CKASamp.kr`, `.kc`, or `.ccoins` (`BitVec 256` uniform sampler). -/
theorem liftReC_ckaSamp_kr {idOf : Party → IdentityKey} {B0 : ℕ} (hw64 : 64 ≤ w) {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    {P : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {Bs : ℕ} (hBs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ Bs) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    SessOK w (aEnc ℓ Pt) A Wd P
      (lRC (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M
          (Comp.sample (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
            (I := ckaSrcIface ℓ Pt) (Γ := Γ) .kr .unit)))
      (fun _ _ => True) Bs := by
  intro M
  dsimp only [compilePureAuxComp, callMacroAux, M, ckaPureAuxBundle, ckaSampMacro, Comp.renameM, Expr.renameM]
  exact (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Qa := fun _ _ => True)
    (Qb := fun _ _ => True) (Bc := 0) (Bk := Bs)
    (by rw [liftReC_ret_eq]; exact (liftReE_unit P) <~T le_rfl)
    (liftReC_sample_bv256_unit (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd)
      (fun _ _ => hBs) (fun x => bv256_valFitsW hw64 x))) <~T (Nat.zero_add Bs).le

theorem liftReC_ckaSamp_kc {idOf : Party → IdentityKey} {B0 : ℕ} (hw64 : 64 ≤ w) {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    {P : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {Bs : ℕ} (hBs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ Bs) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    SessOK w (aEnc ℓ Pt) A Wd P
      (lRC (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M
          (Comp.sample (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
            (I := ckaSrcIface ℓ Pt) (Γ := Γ) .kc .unit)))
      (fun _ _ => True) Bs := by
  intro M
  dsimp only [compilePureAuxComp, callMacroAux, M, ckaPureAuxBundle, ckaSampMacro, Comp.renameM, Expr.renameM]
  exact (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Qa := fun _ _ => True)
    (Qb := fun _ _ => True) (Bc := 0) (Bk := Bs)
    (by rw [liftReC_ret_eq]; exact (liftReE_unit P) <~T le_rfl)
    (liftReC_sample_bv256_unit (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd)
      (fun _ _ => hBs) (fun x => bv256_valFitsW hw64 x))) <~T (Nat.zero_add Bs).le

theorem liftReC_ckaSamp_ccoins {idOf : Party → IdentityKey} {B0 : ℕ} (hw64 : 64 ≤ w)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    {P : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {Bs : ℕ} (hBs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ Bs) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    SessOK w (aEnc ℓ Pt) A Wd P
      (lRC (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M
          (Comp.sample (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
            (I := ckaSrcIface ℓ Pt) (Γ := Γ) .ccoins .unit)))
      (fun _ _ => True) Bs := by
  intro M
  dsimp only [compilePureAuxComp, callMacroAux, M, ckaPureAuxBundle, ckaSampMacro, Comp.renameM, Expr.renameM]
  exact (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Qa := fun _ _ => True)
    (Qb := fun _ _ => True) (Bc := 0) (Bk := Bs)
    (by rw [liftReC_ret_eq]; exact (liftReE_unit P) <~T le_rfl)
    (liftReC_sample_bv256_unit (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd)
      (fun _ _ => hBs) (fun x => bv256_valFitsW hw64 x))) <~T (Nat.zero_add Bs).le

/-- `SessOK` for any `CryptoGames.CKA.CKATag` query inside `ckaPureAuxBundle`
(wraps `OuterDFCkaQueryCerts.ckaQueryCert_gen`). -/
theorem liftReC_ckaQuery (idOf : Party → IdentityKey) (B0 : ℕ)
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (g : CryptoGames.CKA.CKATag) {Bq Ba : ℕ}
    (hWq : ∀ x, Wd.q (.inr (.inr (toRedCKATag g))) x ≤ Bq) {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    {P : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (a : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ((ckaSrcIface ℓ Pt).dom g))
    (ha : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) a))
      (fun _ _ => True) Ba) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    SessOK w (aEnc ℓ Pt) A Wd P
      (lRC (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M
          (Comp.query (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (I := ckaSrcIface ℓ Pt) g a)))
      (fun _ _ => True) (Ba + Bq) := by
  intro M
  cases g <;>
    (dsimp only [compilePureAuxComp, M, ckaPureAuxBundle]
     exact liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (by rw [liftReC_ret_eq]; exact ha)
       ((ckaQueryCert_gen (hw0 := hw0) hw64 hPt (A := A) (Wd := Wd) Γ _ 512 0 le_rfl hWq).conseq
         (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl))

/-! ## §2. `initCKAEStateC` -/

/-- Exact postcondition established by `initCKAEStateC mo bE`: initial non-aborted engine state,
empty `inTransit`/`chall`/`leaks`/`corrs`, `tcur = 0` for both parties, `A` holding receiver epoch
`0` (`RsInitPost`), `B` holding initial sender state (`SsInitPost`), all other receiver epochs
`none`. -/
@[expose] def initCkaEsPost
    (SsInitPost : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote → Prop)
    (RsInitPost : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote → Prop)
    (es : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaEsTy).denote) : Prop :=
  let vA := es.1.1.1
  let vB := es.1.1.2
  let ep := es.1.2.2.2.1
  let idx := es.1.2.2.2.2.1
  let trans := es.1.2.2.2.2.2.2.1
  let chall := es.1.2.2.2.2.2.2.2.1
  let leaks := es.1.2.2.2.2.2.2.2.2.2.2.1
  let corrs := es.1.2.2.2.2.2.2.2.2.2.2.2
  es.2.2 = false ∧ es.1.2.2.1 = false ∧
    ep = (0, 0) ∧ idx = (0, 0) ∧
    trans = [] ∧ chall = [] ∧ leaks = [] ∧ corrs = [] ∧
    vA.2.2.1 = none ∧ vA.2.2.2.2.2.2 = 0 ∧
    (∃ rs, (∀ k, vA.2.2.2.1 k = if k == 0 then some rs else none) ∧ RsInitPost rs) ∧
    (∃ ss, vB.2.2.1 = some ss ∧ SsInitPost ss) ∧ vB.2.2.2.2.2.2 = 0 ∧ (∀ k, vB.2.2.2.1 k = none)

/-- **`SessOK` for `initCKAEStateC mo bE`** (exact constant work independent of `n`, `q`, `ℓ`!). -/
theorem initCKAEStateC_sessOK (idOf : Party → IdentityKey) (B0 B : ℕ) (hw64 : 64 ≤ w) (mo : Mode)
    {SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost}
    {BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR BfsSend BfsRecv BeqT BlamI BsBv256 : ℕ}
    (hOps : CkaOpCerts (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 B
      SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost
      BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BlamI)
    (hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ BsBv256) {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    (bE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    {P : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (haux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B)) {Bb : ℕ}
    (hb : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) bE))
      (fun _ _ => True) Bb) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (ckaSrcIface ℓ Pt)
        Γ ckaEsTy := initCKAEStateC mo bE
    SessOK w (aEnc ℓ Pt) A Wd P (lRC (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M c))
      (fun _ es => initCkaEsPost SsInitPost RsInitPost es)
      (Bb + (2 * BsBv256 + (BinitA + BinitB) +
        (6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR))) := by
  intro M c
  have h0 : Fits w 0 := fits_small hw64 (by norm_num)
  dsimp only [c, initCKAEStateC, compilePureAuxComp]
  refine liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Qa := fun _ _ => True)
    (Qb := fun _ es => initCkaEsPost SsInitPost RsInitPost es)
    (Bc := Bb)
    (Bk := 2 * BsBv256 + (BinitA + BinitB) + (6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR))
    (by rw [liftReC_ret_eq]; exact hb) ?_
  refine (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Qa := fun _ _ => True)
    (Qb := fun _ es => initCkaEsPost SsInitPost RsInitPost es)
    (Bc := BsBv256)
    (Bk := (BsBv256 + (BinitA + BinitB)) + (6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR))
    (liftReC_ckaSamp_kr (idOf := idOf) (B0 := B0) (Γ := .bool :: Γ)
      (P := fun ρ' => P (envTl ρ') ∧ True) (Bs := BsBv256) (A := A) (Wd := Wd) hw64 hBv)
    ?_) <~
    (show BsBv256 + ((BsBv256 + (BinitA + BinitB)) +
      (6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR)) ≤
      2 * BsBv256 + (BinitA + BinitB) +
        (6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR) by omega)
  refine (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Bc := BsBv256 + (BinitA + BinitB))
    (Bk := 6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR)
    ((liftReC_ite (I := ckaTargetIface ℓ Pt) (Bb := 0) (Bbody := BsBv256 + (BinitA + BinitB))
      (liftReE_bool _ mo.tL.isNone)
      (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Qa := fun _ _ => True)
        (Qb := fun _ _ => True) (Bc := BsBv256) (Bk := BinitA + BinitB)
        (liftReC_ckaSamp_kc (idOf := idOf) (B0 := B0) (Γ := (.base .kr) :: .bool :: Γ)
          (Bs := BsBv256) (A := A) (Wd := Wd) hw64 hBv)
        (by
          rw [liftReC_ret_eq]
          let Γkc : List (Ty (ckaSrcSig ℓ Pt)) := (.base .kc) :: (.base .kr) :: .bool :: Γ
          have hAuxKC : ∀ ρ : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γkc),
              (((P (envTl (envTl (envTl ρ))) ∧ True) ∧ True) ∧ true = mo.tL.isNone) ∧ True →
              ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γkc) = (idOf .A, idOf .B) := by
            intro ρ h; rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, r⟩⟩⟩; exact haux r h.1.1.1.1
          have hA := liftReE_ckaOp .ckaInitA hOps.ckaInitA (Γ := Γkc) (a := .var .zero)
            ((liftReE_var _ _) <~T le_rfl) hAuxKC
          have hB := liftReE_ckaOp .ckaInitB hOps.ckaInitB (Γ := Γkc) (a := .var .zero)
            ((liftReE_var _ _) <~T le_rfl) hAuxKC
          exact (liftReE_pair (liftReE_some hA) (liftReE_some hB)) <~T (by omega)))
      (by
        rw [liftReC_ret_eq]
        exact (liftReE_pair (liftReE_none _) (liftReE_none _)) <~T (by omega))) <~ (by omega))
    ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)
  rw [liftReC_ret_eq]
  let Γp : List (Ty (ckaSrcSig ℓ Pt)) := (.prod (.opt (.base .γ)) (.opt (.base .γ))) :: (.base .kr) :: .bool :: Γ
  have hAuxP : ∀ ρ : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γp),
      ((P (envTl (envTl (envTl ρ))) ∧ True) ∧ True) ∧ True →
      ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γp) = (idOf .A, idOf .B) := by
    intro ρ h; rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, r⟩⟩⟩; exact haux r h.1.1.1
  let ePrngInit :=
    Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (Γ := Γp) CKAOp.prngInit (.var (.succ .zero))
  let eLam := Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (Γ := Γp) CKAOp.lamI .unit
  let eOut :=
    Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (Γ := Γp) CKAOp.prngUp (.pair ePrngInit eLam)
  have hPrngInit := (liftReE_ckaOp .prngInit hOps.prngInit (Γ := Γp) (a := .var (.succ .zero))
    ((liftReE_var _ _) <~T le_rfl) hAuxP) <~T (Nat.zero_add BprngInit).le
  have hLam := (liftReE_ckaOp .lamI hOps.lamI (Γ := Γp) (a := .unit)
    ((liftReE_unit _) <~T le_rfl) hAuxP) <~T (Nat.zero_add BlamI).le
  have hOut := (liftReE_ckaOp .prngUp hOps.prngUp (Γ := Γp) (a := .pair ePrngInit eLam)
    ((liftReE_pair hPrngInit hLam) <~T le_rfl) hAuxP) <~T le_rfl
  have hSS := liftReE_ckaOp .fsInitSender hOps.fsInitSender (Γ := Γp) (a := .snd eOut)
    ((liftReE_snd hOut) <~T le_rfl) hAuxP
  have hRS := liftReE_ckaOp .fsInitReceiver hOps.fsInitReceiver (Γ := Γp) (a := .snd eOut)
    ((liftReE_snd hOut) <~T le_rfl) hAuxP
  have hMk : SessOK w (aEnc ℓ Pt) A Wd (fun ρ => ((P (envTl (envTl (envTl ρ))) ∧ True) ∧ True) ∧ True)
      (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr M (CryptoGames.SM.Engine.mkPartiesE
            (.fst (.var .zero)) (.snd (.var .zero)) (.fst eOut)
            (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.fsInitSender (.snd eOut))
            (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.fsInitReceiver (.snd eOut)))))
      (fun _ p =>
        p.1.2.2.1 = none ∧ p.1.2.2.2.2.2.2 = 0 ∧
        (∃ rs, (∀ k, p.1.2.2.2.1 k = if k == 0 then some rs else none) ∧ RsInitPost rs) ∧
        (∃ ss, p.2.2.2.1 = some ss ∧ SsInitPost ss) ∧ p.2.2.2.2.2.2.2 = 0 ∧
        (∀ k, p.2.2.2.2.1 k = none))
      (3 * (BprngInit + BlamI + BprngUp) + BfsInitS + BfsInitR) := by
    dsimp only [CryptoGames.SM.Engine.mkPartiesE, compilePureAuxExpr]
    let argMkT : Ty (ckaSrcSig ℓ Pt) :=
      .prod (.opt (.base .γ)) (.prod (.opt (.base .γ)) (.prod (.base .sig) (.prod (.base .ss) (.base .rs))))
    refine (OuterDFPrngLiftE.liftReE_letE (Be := 3 * (BprngInit + BlamI + BprngUp) + BfsInitS + BfsInitR) (Bb := 0)
      (Qa := fun _ (y : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) argMkT).denote) =>
        SsInitPost y.2.2.2.1 ∧ RsInitPost y.2.2.2.2)
      ((liftReE_pair (liftReE_fst (liftReE_var _ _)) (liftReE_pair (liftReE_snd (liftReE_var _ _))
          (liftReE_pair (liftReE_fst hOut) (liftReE_pair hSS hRS)))).conseq
        (fun _ h => h)
        (fun _ _ _ hy => And.intro hy.2.2.2.1 hy.2.2.2.2) (by omega))
      ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)
    let eMkBody : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (argMkT :: Γp)
        (.prod ckaVpTy ckaVpTy) :=
      .pair
        (CryptoGames.SM.Engine.vpMk (.bool false) (.fst (.snd (.snd (.var .zero)))) .none
          (.tset (.tconst .none) (.nat 0) (.some (.snd (.snd (.snd (.snd (.var .zero)))))))
          (.fst (.var .zero)) .none (.nat 0))
        (CryptoGames.SM.Engine.vpMk (.bool true) (.fst (.snd (.snd (.var .zero))))
          (.some (.fst (.snd (.snd (.snd (.var .zero)))))) (.tconst .none)
          (.fst (.snd (.var .zero))) .none (.nat 0))
    refine SessOK.conseq
      (liftReE_compilePureAuxExpr_noOp (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) M eMkBody
        (by simp [eMkBody, CryptoGames.SM.Engine.vpMk, isNoOpE])
        (fun _ _ _ => by simp [eMkBody, CryptoGames.SM.Engine.vpMk, compilePureAuxExpr, exprFitsW, h0]))
      (fun _ h => h)
      (fun ρ y hp hy => by
        rcases ρ with _ | ⟨⟨γA, γB, σ, ssB, rsA⟩, r⟩
        rw [hy]
        refine ⟨rfl, rfl, ⟨rsA, fun k => ?_, hp.2.2⟩, ⟨ssB, rfl, hp.2.1⟩, rfl, fun _ => rfl⟩
        dsimp only [eMkBody, CryptoGames.SM.Engine.vpMk, compilePureAuxExpr, Expr.eval]
        by_cases hk : k = 0 <;> simp [hk, Computational.Proofs.ReductionDsl.MacroLift.mapVarAux])
      le_rfl
  refine (liftReE_pair (liftReE_pair (liftReE_pair (liftReE_fst hMk) (liftReE_snd hMk))
      (liftReE_pair (liftReE_var _ _) (liftReE_pair (liftReE_bool _ false)
          (liftReE_pair (liftReE_pair (liftReE_nat _ 0 h0) (liftReE_nat _ 0 h0))
            (liftReE_pair (liftReE_pair (liftReE_nat _ 0 h0) (liftReE_nat _ 0 h0)) (liftReE_pair (liftReE_none _)
                (liftReE_pair (liftReE_nil _) (liftReE_pair (liftReE_nil _) (liftReE_pair
                      (liftReE_pair (liftReE_tconst (liftReE_tconst (liftReE_bool _ false)))
                        (liftReE_tconst (liftReE_tconst (liftReE_bool _ false))))
                      (liftReE_pair (liftReE_pair (liftReE_tconst (liftReE_nat _ 0 h0))
                          (liftReE_tconst (liftReE_nat _ 0 h0)))
                        (liftReE_pair (liftReE_nil _) (liftReE_nil _))))))))))))
    (liftReE_pair (liftReE_tconst (liftReE_none _)) (liftReE_bool _ false))).conseq (fun _ h => h) ?_ (by omega)
  intro ρ y _ hy
  rcases hy with ⟨⟨⟨⟨p1, hp1, hp1Eq⟩, ⟨p2, hp2, hp2Eq⟩⟩,
    ⟨hb, hwin, ⟨hep1, hep2⟩, ⟨hix1, hix2⟩, _, htr, hch, _, _, hlk, hcr⟩⟩, ⟨_, hab⟩⟩
  refine ⟨hab, hwin, ?_, ?_, htr, hch, hlk, hcr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Prod.ext hep1 hep2
  · exact Prod.ext hix1 hix2
  · rw [hp1Eq]; exact hp1.1
  · rw [hp1Eq]; exact hp1.2.1
  · rw [hp1Eq]; exact hp1.2.2.1
  · rw [hp2Eq]; exact hp2.2.2.2.1
  · rw [hp2Eq]; exact hp2.2.2.2.2.1
  · rw [hp2Eq]; exact hp2.2.2.2.2.2

/-! ## §3. `ckaStartSendC` -/

/-- Postcondition for `ckaStartSendC`: every newly returned sender state `some (_, _, _, ss)`
satisfies `SsInitPost ss`. -/
@[expose] def startSendAnsPost (SsInitPost : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote → Prop) :
    Option (Option (ckaStT (ℓ := ℓ) (Pt := Pt)).denote ×
      (Pt × (BitVec 256 × (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote))) → Prop
  | some (_, (_, (_, ss))) => SsInitPost ss
  | none => True

/-- **`SessOK` for `ckaStartSendC Δcka mo`** (exact `CkaOpCerts` + query + sampler bound;
tracks `SsInitPost` on every created sender state). -/
theorem ckaStartSendC_sessOK (idOf : Party → IdentityKey) (B0 B Δcka : ℕ) (mo : Mode)
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hTH : Fits w (mo.tH + Δcka)) (hTH0 : Fits w mo.tH)
    {SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost}
    {BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BlamI BsBv256 BqCh BqS BqSB BqCr : ℕ}
    (hOps : CkaOpCerts (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 B
      SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost
      BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BlamI)
    (hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ BsBv256)
    (hWCh : ∀ x, Wd.q (.inr (.inr .chall)) x ≤ BqCh) (hWS : ∀ x, Wd.q (.inr (.inr .send)) x ≤ BqS)
    (hWSB : ∀ x, Wd.q (.inr (.inr .sendBad)) x ≤ BqSB) (hWCr : ∀ x, Wd.q (.inr (.inr .corr)) x ≤ BqCr)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaHsTy)
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy ckaVpTy))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (γvE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt (.base .γ)))
    (σE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .sig))
    (rE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt (.base .ccoins)))
    {P : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (haux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    {Bh Bp Bt Bγ Bσ Br : ℕ} (hh : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) hE))
      (fun _ _ => True) Bh)
    (hp : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) pE))
      (fun _ _ => True) Bp)
    (ht : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) tE))
      (fun _ _ => True) Bt)
    (hγ : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) γvE))
      (fun _ _ => True) Bγ)
    (hσ : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) σE))
      (fun _ _ => True) Bσ)
    (hr : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) rE))
      (fun _ _ => True) Br) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (ckaSrcIface ℓ Pt) Γ
        (.prod (.opt (.prod (.opt (.base .γ)) (.prod (.base .t) (.prod (.base .sig) (.base .ss))))) ckaHsTy) :=
      ckaStartSendC Δcka mo hE ctxE pE tE γvE σE rE
    SessOK w (aEnc ℓ Pt) A Wd P (lRC (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M c))
      (fun _ y => startSendAnsPost SsInitPost y.1)
      ((Bh + Bp + Bt + Bγ + Bσ + Br) + max (max (max BqCh BqS) BqSB + (BqCr + 2 * BprngUp + BfsInitS))
          (BsBv256 + (6 * BckaSend + 2 * BprngUp + BfsInitS))) := by
  intro M c
  dsimp only [c, ckaStartSendC, compilePureAuxComp]
  let argsT : Ty (ckaSrcSig ℓ Pt) :=
    .prod ckaHsTy (.prod .bool (.prod .nat (.prod (.opt (.base .γ)) (.prod (.base .sig) (.opt (.base .ccoins))))))
  refine liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Bc := Bh + Bp + Bt + Bγ + Bσ + Br)
    (Bk := max (max (max BqCh BqS) BqSB + (BqCr + 2 * BprngUp + BfsInitS))
      (BsBv256 + (6 * BckaSend + 2 * BprngUp + BfsInitS)))
    (by
      rw [liftReC_ret_eq]
      exact (liftReE_pair hh (liftReE_pair hp (liftReE_pair ht
        (liftReE_pair hγ (liftReE_pair hσ hr))))) <~T (by omega))
    ?_
  refine (liftReC_caseOpt (I := ckaTargetIface ℓ Pt) (Qe := fun _ _ => True) (Qa := fun _ _ => True)
    (Be := 0) (Bbody := max (max (max BqCh BqS) BqSB + (BqCr + 2 * BprngUp + BfsInitS))
      (BsBv256 + (6 * BckaSend + 2 * BprngUp + BfsInitS)))
    ((liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_var _ _))))) <~T le_rfl)
    (fun _ _ _ _ => trivial) ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)
  · -- `γv0 = none`
    refine (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Qa := fun _ _ => True)
      (Bc := max (max BqCh BqS) BqSB) (Bk := BqCr + 2 * BprngUp + BfsInitS) ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)
    · refine (liftReC_caseOpt (I := ckaTargetIface ℓ Pt) (Qe := fun _ _ => True) (Qa := fun _ _ => True)
        (Be := 0) (Bbody := max (max BqCh BqS) BqSB)
        ((liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_var _ _)))))) <~T le_rfl)
        (fun _ _ _ _ => trivial)
        ((liftReC_ite (I := ckaTargetIface ℓ Pt) (Bb := 0) (Bbody := max (max BqCh BqS) BqSB)
          ((liftReE_eqN (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_var _ _))))
            (liftReE_nat _ mo.tH hTH0)) <~T le_rfl)
          ((liftReC_ckaQuery idOf B0 hw64 hPt .chall (Ba := 0) hWCh (.fst (.snd (.var .zero)))
            (by
              exact (liftReE_fst (liftReE_snd (liftReE_var _ _))) <~T le_rfl)) <~T (by omega))
          ((liftReC_ckaQuery idOf B0 hw64 hPt .send (Ba := 0) hWS (.fst (.snd (.var .zero)))
            (by
              exact (liftReE_fst (liftReE_snd (liftReE_var _ _))) <~T le_rfl)) <~T (by omega))) <~T (by omega))
        ((liftReC_ckaQuery idOf B0 hw64 hPt .sendBad (Ba := 0) hWSB
          (.pair (.fst (.snd (.var (.succ .zero)))) (.var .zero))
          (by
            exact (liftReE_pair (liftReE_fst (liftReE_snd (liftReE_var _ _))) (liftReE_var _ _)) <~T le_rfl)) <~T (by omega))) <~T (by omega)
    refine (liftReC_caseOpt (I := ckaTargetIface ℓ Pt) (Qe := fun _ _ => True) (Qa := fun _ _ => True)
      (Be := 0) (Bbody := BqCr + 2 * BprngUp + BfsInitS)
      ((liftReE_var _ _) <~T le_rfl)
      (fun _ _ _ _ => trivial)
      (by
        rw [liftReC_ret_eq]
        exact (liftReE_pair (liftReE_none _) (liftReE_fst (liftReE_var _ _))).conseq
          (fun _ h => h) (fun _ y _ ⟨hn, _⟩ => by rw [hn]; trivial) (by omega))
      ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)
    let Γti : List (Ty (ckaSrcSig ℓ Pt)) :=
      (.prod (.base .t) (.base .i)) :: (.opt (.prod (.base .t) (.base .i))) :: argsT :: Γ
    have hAuxTi : ∀ ρ : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γti),
        (((P (envTl (envTl (envTl ρ))) ∧ True) ∧ True) ∧ True) ∧ True →
        ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γti) = (idOf .A, idOf .B) := by
      intro ρ h; rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, r⟩⟩⟩; exact haux r h.1.1.1.1
    refine (liftReC_ite (I := ckaTargetIface ℓ Pt) (Bb := 0) (Bbody := BqCr + 2 * BprngUp + BfsInitS)
      ((liftReE_not (liftReE_lt (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_var _ _))))
        (liftReE_nat _ (mo.tH + Δcka) hTH))) <~T (by omega))
      ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)
    · -- `leN (mo.tH + Δcka) t0 = true`: query `corr` then build output
      refine (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Bc := BqCr) (Bk := 2 * BprngUp + BfsInitS)
        ((liftReC_ckaQuery idOf B0 hw64 hPt .corr (Ba := 0) hWCr (.fst (.snd (.var (.succ (.succ .zero)))))
          (by
            exact (liftReE_fst (liftReE_snd (liftReE_var _ _))) <~T le_rfl)) <~T (by omega))
        ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)
      refine (liftReC_caseOpt (I := ckaTargetIface ℓ Pt) (Qe := fun _ _ => True) (Qa := fun _ _ => True)
        (Be := 0) (Bbody := 2 * BprngUp + BfsInitS)
        ((liftReE_var _ _) <~T le_rfl)
        (fun _ _ _ _ => trivial)
        (by
          rw [liftReC_ret_eq]
          exact (liftReE_pair (liftReE_none _) (liftReE_tset (liftReE_fst (liftReE_var _ _))
              (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_var _ _))))
              (liftReE_some (liftReE_pair (liftReE_fst (liftReE_var _ _))
                (liftReE_snd (liftReE_var _ _)))))).conseq
            (fun _ h => h) (fun _ y _ ⟨hn, _⟩ => by rw [hn]; trivial) (by omega))
        ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)
      rw [liftReC_ret_eq]
      let Γc : List (Ty (ckaSrcSig ℓ Pt)) := (.base .γ) :: (.opt (.base .γ)) :: Γti
      let Pc : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γc) → Prop :=
        fun ρ =>
          ((((((P (envTl (envTl (envTl (envTl (envTl ρ))))) ∧ True) ∧ True) ∧ True) ∧ True) ∧ True) ∧ True) ∧ True
      have hAuxC : ∀ ρ, Pc ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γc) = (idOf .A, idOf .B) := by
        intro ρ h
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, r⟩⟩⟩⟩⟩
        exact haux r h.1.1.1.1.1.1.1
      let eP := Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (Γ := Γc) CKAOp.prngUp
        (.pair (.fst (.snd (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero))))))))))
          (.snd (.var (.succ (.succ .zero)))))
      have hP := (liftReE_ckaOp .prngUp hOps.prngUp (Γ := Γc) (P := Pc)
        (a := .pair (.fst (.snd (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero))))))))))
          (.snd (.var (.succ (.succ .zero)))))
        ((liftReE_pair (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_var _ _))))))
          (liftReE_snd (liftReE_var _ _))) <~T le_rfl)
        hAuxC) <~T (Nat.zero_add BprngUp).le
      have hSS := liftReE_ckaOp .fsInitSender hOps.fsInitSender (Γ := Γc) (P := Pc) (a := .snd eP)
        ((liftReE_snd hP) <~T le_rfl) hAuxC
      exact (liftReE_pair (liftReE_some (liftReE_pair (liftReE_some (liftReE_var _ _))
          (liftReE_pair (liftReE_fst (liftReE_var _ _)) (liftReE_pair (liftReE_fst hP) hSS))))
        (liftReE_tset (liftReE_fst (liftReE_var _ _)) (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_var _ _))))
          (liftReE_some (liftReE_pair (liftReE_fst (liftReE_var _ _)) (liftReE_snd (liftReE_var _ _)))))).conseq
        (fun _ h => h)
        (fun _ y _ hy => by
          rcases hy.1 with ⟨⟨_, _, _, ss⟩, h1, hEq⟩
          rw [hEq]; exact h1.2.2.2) (by omega)
    · -- `leN (mo.tH + Δcka) t0 = false`
      rw [liftReC_ret_eq]
      let Pti : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γti) → Prop :=
        fun ρ => ((((P (envTl (envTl (envTl ρ))) ∧ True) ∧ True) ∧ True) ∧ True) ∧ True
      let eP := Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (Γ := Γti) CKAOp.prngUp
        (.pair (.fst (.snd (.snd (.snd (.snd (.var (.succ (.succ .zero)))))))) (.snd (.var .zero)))
      have hP := (liftReE_ckaOp .prngUp hOps.prngUp (Γ := Γti) (P := Pti)
        (a := .pair (.fst (.snd (.snd (.snd (.snd (.var (.succ (.succ .zero)))))))) (.snd (.var .zero)))
        ((liftReE_pair (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_var _ _))))))
          (liftReE_snd (liftReE_var _ _))) <~T le_rfl)
        (fun ρ h => hAuxTi ρ h.1)) <~T (Nat.zero_add BprngUp).le
      have hSS := liftReE_ckaOp .fsInitSender hOps.fsInitSender (Γ := Γti) (P := Pti) (a := .snd eP)
        ((liftReE_snd hP) <~T le_rfl)
        (fun ρ h => hAuxTi ρ h.1)
      exact (liftReE_pair (liftReE_some (liftReE_pair (liftReE_none _)
          (liftReE_pair (liftReE_fst (liftReE_var _ _)) (liftReE_pair (liftReE_fst hP) hSS))))
        (liftReE_tset (liftReE_fst (liftReE_var _ _)) (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_var _ _))))
          (liftReE_some (liftReE_pair (liftReE_fst (liftReE_var _ _)) (liftReE_snd (liftReE_var _ _)))))).conseq
        (fun _ h => h)
        (fun _ y _ hy => by
          rcases hy.1 with ⟨⟨_, _, _, ss⟩, h1, hEq⟩
          rw [hEq]; exact h1.2.2.2) (by omega)
  · -- `γv0 = some γ`
    refine (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Qa := fun _ _ => True)
      (Bc := BsBv256) (Bk := 6 * BckaSend + 2 * BprngUp + BfsInitS)
      (by
        refine (liftReC_caseOpt (I := ckaTargetIface ℓ Pt)
          (Qe := fun _ _ => True) (Qa := fun _ _ => True) (Q := fun _ _ => True)
          (Be := 0) (Bbody := BsBv256)
          ((liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_var _ _)))))) <~T le_rfl)
          (fun _ _ _ _ => trivial)
          (liftReC_ckaSamp_ccoins (idOf := idOf) (B0 := B0) (Γ := (.base .γ) :: argsT :: Γ)
            (Bs := BsBv256) (A := A) (Wd := Wd) hw64 hBv)
          (by
            rw [liftReC_ret_eq]
            exact (liftReE_var (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) _ .zero) <~T (Nat.zero_le BsBv256))) <~T (Nat.zero_add BsBv256).le)
      ?_) <~
      (show BsBv256 + (6 * BckaSend + 2 * BprngUp + BfsInitS) ≤
        max (max (max BqCh BqS) BqSB + (BqCr + 2 * BprngUp + BfsInitS))
          (BsBv256 + (6 * BckaSend + 2 * BprngUp + BfsInitS)) by omega)
    rw [liftReC_ret_eq]
    let Γs : List (Ty (ckaSrcSig ℓ Pt)) := (.base .ccoins) :: (.base .γ) :: argsT :: Γ
    have hAuxS : ∀ ρ : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γs),
        ((P (envTl (envTl (envTl ρ))) ∧ True) ∧ True) ∧ True →
        ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γs) = (idOf .A, idOf .B) := by
      intro ρ h; rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, r⟩⟩⟩; exact haux r h.1.1.1
    let eC := Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (Γ := Γs)
      CKAOp.ckaSend (.pair (.var (.succ .zero)) (.var .zero))
    have hC := (liftReE_ckaOp .ckaSend hOps.ckaSend (Γ := Γs) (a := .pair (.var (.succ .zero)) (.var .zero))
      ((liftReE_pair (liftReE_var _ _) (liftReE_var _ _)) <~T le_rfl) hAuxS) <~T (Nat.zero_add BckaSend).le
    let eP := Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (Γ := Γs) CKAOp.prngUp
      (.pair (.fst (.snd (.snd (.snd (.snd (.var (.succ (.succ .zero)))))))) (.snd (.snd eC)))
    have hP := (liftReE_ckaOp .prngUp hOps.prngUp (Γ := Γs)
      (a := .pair (.fst (.snd (.snd (.snd (.snd (.var (.succ (.succ .zero)))))))) (.snd (.snd eC)))
      ((liftReE_pair (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_var _ _))))))
        (liftReE_snd (liftReE_snd hC))) <~T (Nat.zero_add BckaSend).le)
      hAuxS) <~T le_rfl
    have hSS := liftReE_ckaOp .fsInitSender hOps.fsInitSender (Γ := Γs) (a := .snd eP)
      ((liftReE_snd hP) <~T le_rfl) hAuxS
    exact (liftReE_pair (liftReE_some (liftReE_pair (liftReE_some (liftReE_fst hC))
        (liftReE_pair (liftReE_fst (liftReE_snd hC)) (liftReE_pair (liftReE_fst hP) hSS))))
      (liftReE_tset (liftReE_fst (liftReE_var _ _)) (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_var _ _))))
        (liftReE_some (liftReE_pair (liftReE_fst (liftReE_snd hC)) (liftReE_snd (liftReE_snd hC)))))).conseq
      (fun _ h => h)
      (fun _ y _ hy => by
        rcases hy.1 with ⟨⟨_, _, _, ss⟩, h1, hEq⟩
        rw [hEq]; exact h1.2.2.2) (by omega)

/-! ## §4. `ckaFsSendC` -/

/-- **`SessOK` for `ckaFsSendC`** (`1× fsSend` macro call, exact `FsSendPre` → `FsSendPost`). -/
theorem ckaFsSendC_sessOK (idOf : Party → IdentityKey) (B0 B : ℕ)
    {SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost}
    {BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR BfsSend BfsRecv BeqT BlamI : ℕ}
    (hOps : CkaOpCerts (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 B
      SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost
      BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BlamI)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaHsTy)
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy ckaVpTy))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (ssE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .ss))
    (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.prod .nat (.opt (.base .t))))
    (mE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .msg))
    (pairE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt (.prod (.base .msg) (.base .msg))))
    {P : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (haux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B)) {Qss Qhdr Qm Qh}
    {Bh Bss Bhdr Bm : ℕ} (hh : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) hE)) Qh Bh)
    (hss : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) ssE)) Qss Bss)
    (hhdr : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) hdrE)) Qhdr Bhdr)
    (hm : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) mE)) Qm Bm)
    (hPre : ∀ ρ ss hdr m, P ρ → Qss ρ ss → Qhdr ρ hdr → Qm ρ m → FsSendPre (ss, hdr, m)) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (ckaSrcIface ℓ Pt) Γ
        (.prod (.opt (.prod (.base .ss) (.base .ct))) ckaHsTy) :=
      ckaFsSendC hE ctxE pE tE ssE hdrE mE pairE
    SessOK w (aEnc ℓ Pt) A Wd P (lRC (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M c))
      (fun ρ y =>
        (∃ ss hdr m out, Qss ρ ss ∧ Qhdr ρ hdr ∧ Qm ρ m ∧ FsSendPost (ss, hdr, m) out ∧ y.1 = some out) ∧ Qh ρ y.2)
      ((Bss + (Bhdr + Bm)) + BfsSend + Bh) := by
  intro M c
  dsimp only [c, ckaFsSendC, compilePureAuxComp]
  rw [liftReC_ret_eq]
  have hOp := liftReE_ckaOp_rel .fsSend hOps.fsSend (a := .pair ssE (.pair hdrE mE))
    (liftReE_pair hss (liftReE_pair hhdr hm)) (fun ρ x hp ⟨h1, h2, h3⟩ => hPre ρ x.1 x.2.1 x.2.2 hp h1 h2 h3) haux
  exact (liftReE_pair (liftReE_some hOp) hh).conseq (fun _ h => h)
    (fun ρ y _ ⟨⟨out, ⟨⟨ss, hdr, m⟩, ⟨h1, h2, h3⟩, hPost⟩, hEq⟩, hQh⟩ =>
      ⟨⟨ss, hdr, m, out, h1, h2, h3, hPost, hEq⟩, hQh⟩) le_rfl

/-! ## §5. `ckaFsRecvC` -/

/-- **`SessOK` for `ckaFsRecvC B`** (`1× fsReceive B` macro call, exact `FsRecvPre` → `FsRecvPost`). -/
theorem ckaFsRecvC_sessOK (idOf : Party → IdentityKey) (B0 B : ℕ)
    {SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost}
    {BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR BfsSend BfsRecv BeqT BlamI : ℕ}
    (hOps : CkaOpCerts (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 B
      SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost
      BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BlamI)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaHsTy)
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy ckaVpTy))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat)
    (rsE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .rs))
    (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.prod .nat (.opt (.base .t))))
    (eE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .ct))
    (recE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.opt cRecTy))
    {P : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (haux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B)) {Qrs Qhdr Qe Qh}
    {Bh Brs Bhdr Be : ℕ} (hh : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) hE)) Qh Bh)
    (hrs : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) rsE)) Qrs Brs)
    (hhdr : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) hdrE)) Qhdr Bhdr)
    (he : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) eE)) Qe Be)
    (hPre : ∀ ρ rs hdr e, P ρ → Qrs ρ rs → Qhdr ρ hdr → Qe ρ e → FsRecvPre (rs, hdr, e)) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (ckaSrcIface ℓ Pt) Γ
        (.prod (.opt (.opt (.prod (.base .rs) (.prod .nat (.base .msg))))) ckaHsTy) :=
      ckaFsRecvC B hE ctxE pE tE rsE hdrE eE recE
    SessOK w (aEnc ℓ Pt) A Wd P (lRC (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M c))
      (fun ρ y =>
        (∃ rs hdr e out, Qrs ρ rs ∧ Qhdr ρ hdr ∧ Qe ρ e ∧ FsRecvPost (rs, hdr, e) out ∧ y.1 = some out) ∧ Qh ρ y.2)
      ((Brs + (Bhdr + Be)) + BfsRecv + Bh) := by
  intro M c
  dsimp only [c, ckaFsRecvC, compilePureAuxComp]
  rw [liftReC_ret_eq]
  have hOp := liftReE_ckaOp_rel (.fsReceive B) hOps.fsReceive (a := .pair rsE (.pair hdrE eE))
    (liftReE_pair hrs (liftReE_pair hhdr he)) (fun ρ x hp ⟨h1, h2, h3⟩ => hPre ρ x.1 x.2.1 x.2.2 hp h1 h2 h3) haux
  exact (liftReE_pair (liftReE_some hOp) hh).conseq (fun _ h => h)
    (fun ρ y _ ⟨⟨out, ⟨⟨rs, hdr, e⟩, ⟨h1, h2, h3⟩, hPost⟩, hEq⟩, hQh⟩ =>
      ⟨⟨rs, hdr, e, out, h1, h2, h3, hPost, hEq⟩, hQh⟩) le_rfl

/-! ## §6. `ckaCommitC` -/

/-- Structural equivalence between two `VP` states: identical `id`, `root`, `vS`, `vR`, `curCkaMsg`,
and `tcur` (differing at most in the CKA state slot `γ`). -/
@[expose] def vpSameShape
    (v₁ v₂ : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaVpTy).denote) : Prop :=
  v₁.1 = v₂.1 ∧ v₁.2.1 = v₂.2.1 ∧ v₁.2.2.1 = v₂.2.2.1 ∧ v₁.2.2.2.1 = v₂.2.2.2.1 ∧
    v₁.2.2.2.2.2.1 = v₂.2.2.2.2.2.1 ∧ v₁.2.2.2.2.2.2 = v₂.2.2.2.2.2.2

/-- **`SessOK` for `ckaCommitC Δcka mo`** (`0` `CKAOp` calls; optional `receive` + `corr` queries;
preserves `vS`, `vR`, `cur`, `tcur` identically from `newE`!). -/
theorem ckaCommitC_sessOK (idOf : Party → IdentityKey) (B0 Δcka : ℕ) (mo : Mode)
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hTH : Fits w (mo.tH + Δcka)) {BqR BqCr : ℕ}
    (hWR : ∀ x, Wd.q (.inr (.inr .receive)) x ≤ BqR) (hWCr : ∀ x, Wd.q (.inr (.inr .corr)) x ≤ BqCr)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaHsTy)
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy ckaVpTy))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (oldE newE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaVpTy)
    {P : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {Qh Qnew} {Bh Bp Bold Bnew : ℕ} (hh : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0
        (compilePureAuxExpr (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) hE)) Qh Bh)
    (hp : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) pE))
      (fun _ _ => True) Bp)
    (hold : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) oldE))
      (fun _ _ => True) Bold)
    (hnew : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) newE)) Qnew Bnew) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (ckaSrcIface ℓ Pt) Γ
        (.prod (.opt ckaVpTy) ckaHsTy) :=
      ckaCommitC Δcka mo hE ctxE pE oldE newE
    SessOK w (aEnc ℓ Pt) A Wd P (lRC (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M c))
      (fun ρ y =>
        (∀ v, y.1 = some v → ∃ v0, Qnew ρ v0 ∧ vpSameShape v v0) ∧ Qh ρ y.2)
      ((Bh + Bp + Bold + Bnew) + (BqR + BqCr)) := by
  intro M c
  dsimp only [c, ckaCommitC, compilePureAuxComp]
  refine liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Bc := Bh + Bp + Bold + Bnew) (Bk := BqR + BqCr)
    (by
      rw [liftReC_ret_eq]
      exact (liftReE_pair hh (liftReE_pair hp (liftReE_pair hold hnew))) <~ (by omega))
    ?_
  refine (liftReC_ite (I := ckaTargetIface ℓ Pt) (Bb := 0) (Bbody := BqR + BqCr) (liftReE_and (liftReE_lt
        (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd
          (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_var _ _))))))))))
        (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd
          (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_var _ _)))))))))))
      (liftReE_not (OuterDFPrngLiftE.liftReE_caseOpt (I := ckaTargetIface ℓ Pt)
          (Qe := fun _ _ => True) (Qa := fun _ _ => True) (Be := 0) (Bbody := 0)
          ((liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd
            (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_var _ _))))))))) <~T le_rfl)
          (fun _ _ _ _ => trivial)
          ((liftReE_bool _ false) <~T le_rfl)
          ((liftReE_bool _ true) <~T le_rfl))))
    ?_
    (by
      rw [liftReC_ret_eq]
      refine SessOK.conseq
        (liftReE_compilePureAuxExpr_noOp (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) M
          (Expr.pair (.some (.snd (.snd (.snd (.var .zero))))) (.fst (.var .zero)))
          (by simp [isNoOpE]) (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW]))
        (fun _ h => h)
        (fun ρ y hp hy => by
          rcases ρ with _ | ⟨⟨h0, p0, old0, new0⟩, r⟩
          have hEq : y = (some new0, h0) := hy
          rw [hEq]
          exact ⟨fun v hv => ⟨new0, hp.1.2.2.2.2, by
            cases Option.some.inj hv; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, hp.1.2.1⟩)
        (Nat.zero_le _))).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add _).le
  refine (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Bc := BqR) (Bk := BqCr)
    ((liftReC_ckaQuery idOf B0 hw64 hPt .receive (Ba := 0) hWR (.fst (.snd (.var .zero)))
      (by
        exact (liftReE_fst (liftReE_snd (liftReE_var _ _))) <~T le_rfl)) <~T (Nat.zero_add _).le)
    ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) le_rfl
  refine (liftReC_caseOpt (I := ckaTargetIface ℓ Pt)
    (Qe := fun _ _ => True) (Qa := fun _ _ => True) (Be := 0) (Bbody := BqCr)
    ((liftReE_var _ _) <~T le_rfl) (fun _ _ _ _ => trivial) (by
      rw [liftReC_ret_eq]
      refine SessOK.conseq
        (liftReE_compilePureAuxExpr_noOp (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) M
          (Expr.pair .none (.fst (.var (.succ .zero))))
          (by simp [isNoOpE]) (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW]))
        (fun _ h => h)
        (fun ρ y hp hy => by
          rcases ρ with _ | ⟨_, _ | ⟨⟨h0, p0, old0, new0⟩, r⟩⟩
          have hEq : y = (none, h0) := hy
          rw [hEq]
          exact ⟨(fun _ hv => by cases hv), hp.1.1.1.2.1⟩)
        (Nat.zero_le _))
    ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add _).le
  refine (liftReC_ite (I := ckaTargetIface ℓ Pt) (Bb := 0) (Bbody := BqCr) ((liftReE_not (liftReE_lt
      (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd
        (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_var _ _))))))))))
      (liftReE_nat _ (mo.tH + Δcka) hTH))) <~T (by omega))
    ?_
    (by
      rw [liftReC_ret_eq]
      refine SessOK.conseq
        (liftReE_compilePureAuxExpr_noOp (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) M
          (Expr.pair (.some (.snd (.snd (.snd (.var (.succ (.succ .zero))))))) (.fst (.var (.succ (.succ .zero)))))
          (by simp [isNoOpE]) (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW]))
        (fun _ h => h)
        (fun ρ y hp hy => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨h0, p0, old0, new0⟩, r⟩⟩⟩
          have hEq : y = (some new0, h0) := hy
          rw [hEq]
          exact ⟨fun v hv => ⟨new0, hp.1.1.1.1.2.2.2.2, by
            cases Option.some.inj hv; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, hp.1.1.1.1.2.1⟩)
        (Nat.zero_le _))).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add _).le
  refine (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Bc := BqCr) (Bk := 0)
    ((liftReC_ckaQuery idOf B0 hw64 hPt .corr (Ba := 0) hWCr (.fst (.snd (.var (.succ (.succ .zero)))))
      (by
        exact (liftReE_fst (liftReE_snd (liftReE_var _ _))) <~T le_rfl)) <~T (Nat.zero_add _).le)
    ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.add_zero _).le
  refine (liftReC_caseOpt (I := ckaTargetIface ℓ Pt)
    (Qe := fun _ _ => True) (Qa := fun _ _ => True) (Be := 0) (Bbody := 0)
    ((liftReE_var _ _) <~T le_rfl) (fun _ _ _ _ => trivial) (by
      rw [liftReC_ret_eq]
      refine SessOK.conseq
        (liftReE_compilePureAuxExpr_noOp (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) M
          (Expr.pair .none (.fst (.var (.succ (.succ (.succ .zero))))))
          (by simp [isNoOpE]) (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW]))
        (fun _ h => h)
        (fun ρ y hp hy => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨h0, p0, old0, new0⟩, r⟩⟩⟩⟩
          have hEq : y = (none, h0) := hy
          rw [hEq]
          exact ⟨(fun _ hv => by cases hv), hp.1.1.1.1.1.1.2.1⟩)
        le_rfl)
    ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) le_rfl
  rw [liftReC_ret_eq]
  refine SessOK.conseq
    (liftReE_compilePureAuxExpr_noOp (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) M (Expr.pair
        (.some (CryptoGames.SM.Engine.vpSetΓ (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero))))))))
          (.some (.var .zero))))
        (.fst (.var (.succ (.succ (.succ (.succ .zero)))))))
      (by
        simp [CryptoGames.SM.Engine.vpSetΓ, CryptoGames.SM.Engine.vpMk,
        CryptoGames.SM.Engine.vpId, CryptoGames.SM.Engine.vpRoot,
        CryptoGames.SM.Engine.vpVS, CryptoGames.SM.Engine.vpVR,
        CryptoGames.SM.Engine.vpTcur, CryptoGames.SM.Engine.vpTcurNat,
        Expr.v0, isNoOpE])
      (fun _ _ _ => by simp [CryptoGames.SM.Engine.vpSetΓ, CryptoGames.SM.Engine.vpMk,
        CryptoGames.SM.Engine.vpId, CryptoGames.SM.Engine.vpRoot,
        CryptoGames.SM.Engine.vpVS, CryptoGames.SM.Engine.vpVR,
        CryptoGames.SM.Engine.vpTcur, CryptoGames.SM.Engine.vpTcurNat,
        Expr.v0, compilePureAuxExpr, exprFitsW]))
    (fun _ h => h) (fun ρ y hp hy => by
      rcases ρ with _ | ⟨γ', _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨h0, p0, old0, new0⟩, r⟩⟩⟩⟩⟩
      have hEq : y = (some (new0.1, new0.2.1, new0.2.2.1, new0.2.2.2.1, some γ',
          new0.2.2.2.2.2.1, new0.2.2.2.2.2.2), h0) := hy
      rw [hEq]
      exact ⟨fun v hv => ⟨new0, hp.1.1.1.1.1.1.2.2.2.2, by
        cases Option.some.inj hv; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
        hp.1.1.1.1.1.1.2.1⟩)
    le_rfl

/-! ## §7. `ckaRevealC` -/

/-- Exact structural relation between a revealed party state `ps : psTy` and its virtual party
`vp : ckaVpTy`: identical `(id, root, vS, vR, curCkaMsg, tcur)` (so arm-2 `Fig8DFROutBound` passes
straight through `ckaRevealC`!). -/
@[expose] def psSameShapeAsVp
    (ps : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
      (CryptoGames.SM.Engine.vpTy (γvT := .base .γ) (svT := .base .sig) (ssvT := .base .ss)
        (vrT := .tbl (.opt (.base .rs))))).denote)
    (vp : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaVpTy).denote) : Prop :=
  ps.1 = vp.1 ∧ ps.2.1 = vp.2.1 ∧ ps.2.2.1 = vp.2.2.1 ∧ ps.2.2.2.1 = vp.2.2.2.1 ∧
    ps.2.2.2.2.2.1 = vp.2.2.2.2.2.1 ∧ ps.2.2.2.2.2.2 = vp.2.2.2.2.2.2

/-- **`SessOK` for `ckaRevealC`** (`0` `CKAOp` calls; at most `1` `CKATag.corr` query;
preserves exact `(id, root, vS, vR, curCkaMsg, tcur)` for `fig8DFROutBound_arm2_of_skippedSum`!). -/
theorem ckaRevealC_sessOK (idOf : Party → IdentityKey) (B0 : ℕ)
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {BqCr : ℕ} (hWCr : ∀ x, Wd.q (.inr (.inr .corr)) x ≤ BqCr) {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaHsTy)
    (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy ckaVpTy))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (vpE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ ckaVpTy)
    {P : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {Qh Qvp} {Bh Bp Bvp : ℕ} (hh : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) hE)) Qh Bh)
    (hp : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) pE))
      (fun _ _ => True) Bp)
    (hvp : SessOK w (aEnc ℓ Pt) A Wd P (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr
          (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) vpE)) Qvp Bvp) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (ckaSrcIface ℓ Pt) Γ
        (.prod (.opt (CryptoGames.SM.Engine.vpTy (γvT := .base .γ) (svT := .base .sig)
          (ssvT := .base .ss) (vrT := .tbl (.opt (.base .rs))))) ckaHsTy) :=
      ckaRevealC hE ctxE pE vpE
    SessOK w (aEnc ℓ Pt) A Wd P (lRC (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M c))
      (fun ρ y =>
        (∀ ps, y.1 = some ps → ∃ vp, Qvp ρ vp ∧ psSameShapeAsVp ps vp) ∧ Qh ρ y.2)
      ((Bh + Bp + Bvp) + BqCr) := by
  intro M c
  dsimp only [c, ckaRevealC, compilePureAuxComp]
  refine liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Bc := Bh + Bp + Bvp) (Bk := BqCr)
    (by
      rw [liftReC_ret_eq]
      exact (liftReE_pair hh (liftReE_pair hp hvp)) <~ (by omega))
    ?_
  refine (liftReC_caseOpt (I := ckaTargetIface ℓ Pt)
    (Qe := fun _ _ => True) (Qa := fun _ _ => True) (Be := 0) (Bbody := BqCr)
    ((liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd
      (liftReE_snd (liftReE_snd (liftReE_var _ _)))))))) <~T le_rfl)
    (fun _ _ _ _ => trivial) ?_ ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)
  · -- `vpΓ vp0 = none`: query `corr`
    refine (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Bc := BqCr) (Bk := 0)
      ((liftReC_ckaQuery idOf B0 hw64 hPt .corr (Ba := 0) hWCr (.fst (.snd (.var .zero)))
        (by
          exact (liftReE_fst (liftReE_snd (liftReE_var _ _))) <~T le_rfl)) <~T (by omega))
      ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)
    refine (liftReC_caseOpt (I := ckaTargetIface ℓ Pt)
      (Qe := fun _ _ => True) (Qa := fun _ _ => True) (Be := 0) (Bbody := 0)
      ((liftReE_var _ _) <~T le_rfl)
      (fun _ _ _ _ => trivial)
      (by
        rw [liftReC_ret_eq]
        refine SessOK.conseq
          (liftReE_compilePureAuxExpr_noOp (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) M
            (Expr.pair .none (.fst (.var (.succ .zero))))
            (by simp [isNoOpE]) (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW]))
          (fun _ h => h)
          (fun ρ y hp hy => by
            rcases ρ with _ | ⟨_, _ | ⟨⟨h0, p0, vp0⟩, r⟩⟩
            have hEq : y = (none, h0) := hy
            rw [hEq]
            exact ⟨(fun _ hps => by cases hps), hp.1.1.1.2.1⟩)
          le_rfl)
      ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) le_rfl
    rw [liftReC_ret_eq]
    refine SessOK.conseq
      (liftReE_compilePureAuxExpr_noOp (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) M (Expr.pair
          (.some (CryptoGames.SM.Engine.realPartyE (.snd (.snd (.var (.succ (.succ .zero))))) (.var .zero)
            (CryptoGames.SM.Engine.vpRoot (.snd (.snd (.var (.succ (.succ .zero))))))
            (CryptoGames.SM.Engine.vpVS (.snd (.snd (.var (.succ (.succ .zero))))))
            (CryptoGames.SM.Engine.vpVR (.snd (.snd (.var (.succ (.succ .zero))))))))
          (.fst (.var (.succ (.succ .zero)))))
        (by
          simp [CryptoGames.SM.Engine.realPartyE, CryptoGames.SM.Engine.vpMk,
          CryptoGames.SM.Engine.vpId, CryptoGames.SM.Engine.vpRoot,
          CryptoGames.SM.Engine.vpVS, CryptoGames.SM.Engine.vpVR,
          CryptoGames.SM.Engine.vpTcur, CryptoGames.SM.Engine.vpTcurNat,
          Expr.v0, isNoOpE])
        (fun _ _ _ => by simp [CryptoGames.SM.Engine.realPartyE, CryptoGames.SM.Engine.vpMk,
          CryptoGames.SM.Engine.vpId, CryptoGames.SM.Engine.vpRoot,
          CryptoGames.SM.Engine.vpVS, CryptoGames.SM.Engine.vpVR,
          CryptoGames.SM.Engine.vpTcur, CryptoGames.SM.Engine.vpTcurNat,
          Expr.v0, compilePureAuxExpr, exprFitsW]))
      (fun _ h => h)
      (fun ρ y hp hy => by
        rcases ρ with _ | ⟨γ, _ | ⟨_, _ | ⟨⟨h0, p0, vp0⟩, r⟩⟩⟩
        have hEq : y = (some (vp0.1, vp0.2.1, vp0.2.2.1, vp0.2.2.2.1, γ,
            vp0.2.2.2.2.2.1, vp0.2.2.2.2.2.2), h0) := hy
        rw [hEq]
        exact ⟨fun ps hps => ⟨vp0, hp.1.1.1.2.2.2, by
          cases Option.some.inj hps; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, hp.1.1.1.2.1⟩)
      le_rfl
  · -- `vpΓ vp0 = some γ`
    rw [liftReC_ret_eq]
    refine SessOK.conseq
      (liftReE_compilePureAuxExpr_noOp (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) M (Expr.pair
          (.some (CryptoGames.SM.Engine.realPartyE (.snd (.snd (.var (.succ .zero)))) (.var .zero)
            (CryptoGames.SM.Engine.vpRoot (.snd (.snd (.var (.succ .zero)))))
            (CryptoGames.SM.Engine.vpVS (.snd (.snd (.var (.succ .zero)))))
            (CryptoGames.SM.Engine.vpVR (.snd (.snd (.var (.succ .zero)))))))
          (.fst (.var (.succ .zero))))
        (by
          simp [CryptoGames.SM.Engine.realPartyE, CryptoGames.SM.Engine.vpMk,
          CryptoGames.SM.Engine.vpId, CryptoGames.SM.Engine.vpRoot,
          CryptoGames.SM.Engine.vpVS, CryptoGames.SM.Engine.vpVR,
          CryptoGames.SM.Engine.vpTcur, CryptoGames.SM.Engine.vpTcurNat,
          Expr.v0, isNoOpE])
        (fun _ _ _ => by simp [CryptoGames.SM.Engine.realPartyE, CryptoGames.SM.Engine.vpMk,
          CryptoGames.SM.Engine.vpId, CryptoGames.SM.Engine.vpRoot,
          CryptoGames.SM.Engine.vpVS, CryptoGames.SM.Engine.vpVR,
          CryptoGames.SM.Engine.vpTcur, CryptoGames.SM.Engine.vpTcurNat,
          Expr.v0, compilePureAuxExpr, exprFitsW]))
      (fun _ h => h)
      (fun ρ y hp hy => by
        rcases ρ with _ | ⟨γ, _ | ⟨⟨h0, p0, vp0⟩, r⟩⟩
        have hEq : y = (some (vp0.1, vp0.2.1, vp0.2.2.1, vp0.2.2.2.1, γ,
            vp0.2.2.2.2.2.1, vp0.2.2.2.2.2.2), h0) := hy
        rw [hEq]
        exact ⟨fun ps hps => ⟨vp0, hp.1.2.2.2, by
          cases Option.some.inj hps; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, hp.1.2.1⟩)
      (Nat.zero_le _)

end SharedHooks

end Computational.Proofs.WordRAM.Session.OuterDFCkaHooksSOK
