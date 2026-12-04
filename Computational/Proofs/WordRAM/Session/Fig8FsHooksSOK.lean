/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.RedFS  -- proof-setup: allow-public-import RedFS hooks, init, and finish definitions appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8CkaFsRecvLift  -- proof-setup: allow-public-import SessOK, optPtBitsLe, and fsRecvExpr/eqEExpr helpers appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts  -- proof-setup: allow-public-import fsPureAuxBundle and fsReI appear in exported signatures
import Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynSessOK

/-!
# Parametric `SessOK` Hook, Init, & Finish Certificates for `RedFS` (`Session/Fig8FsHooksSOK`, SC3)

**Not trusted.** Provides parametric `SessOK` certificates for the `RedFS` single-session
reductions (`#48 SESS-FIG8-9 redFSPriv` / `redFSPrivUniProg` and `#49 SESS-FIG8-10 redFSPrivCoin` /
`redFSPrivUniCoinProg`) over arbitrary answer predicate `A : AnsPred …`, dynamic site table
`Wd : SiteD …`, and macro `SessOK` certificates:

- **§0:** Self-contained `exprHasNoOps` zero-cost lifting & deterministic `liftReE_*_eq` helpers.
- **§1:** `FsHsInv` & `FsVpInv` state invariants + pure/list/table helpers (`tableLookupE`,
  `lookupFC`, `sessionsMemE`, `sessionsIdxOfE`, `isExtE`, `extOfE`, `fsTransFindE`,
  `fsTransFilterE`, `rangeListC`, `unliftVRE`).
- **§2:** `hooksFSC` certificates (`rootFSC_sessOK`, `fsStartSendC_sessOK`, `fsStartRecvC_sessOK`,
  `fsFsSendC_sessOK`, `fsFsRecvC_sessOK`, `fsCommitC_sessOK`, `fsRevealC_sessOK`).
- **§3:** Phase endpoints (`initFSEStateC_sessOK`, `privValidUniE_sessOK`,
  `redFSPrivUni_finish_sessOK`, `redFSPrivUniCoin_finish_sessOK`).

LEAVES: none (no `sorry`, no axioms beyond the standard three).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp CKASort DHFun ckaHdrCtTy ckaHdrTy ckaPsTy)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag fsaeadHeaderAdIface prngSig)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (healedByE maxN orE partyEnc pGet validGuessE)
open CryptoGames.SM.Engine (cCanonE cGsEpoch cGsInitE cGsTL cGsTy cRecMsg cRecTy cSafeChE
  esAbort esG esMk esTy hdrCtEqE mkPartiesE optTEqE realPartyE vpΓ vpId vpMk vpRoot vpTcur
  vpTcurNat vpVR vpVS)
open CryptoGames.SM.Construction (Mode extOfE fsCommitC fsEsTy fsFsRecvC fsFsSendC fsHsCache fsHsCount
  fsHsEmptyE fsHsExt fsHsSCorr fsHsSessions fsHsSetCache fsHsSetCountTrans fsHsSetExt fsHsSetSCorr
  fsHsSetSessions fsHsSetTable fsHsSetTrans fsHsTable fsHsTrans fsHsTy fsRevealC fsStartRecvC
  fsStartSendC fsTableEntryTy fsTransEntryTy fsTransFilterE fsTransFindE fsVpTy initFSEStateC
  isExtE lookupFC privValidUniE rangeListC redFSPrivUniCoinProg redFSPrivUniProg rootFSC
  sessionsAppendOneE sessionsIdxOfE sessionsLenE sessionsMemE tableLookupE unliftEntryE unliftVRE)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (BV256 Comp Env Expr IdKey Iface Ops PlainT PtT Sig Ty Var atomicFig8Ops
  atomicSessionOps atomicSig ckaStT fig8HdrT fsRecvStOfV fsRecvStT fsSendStT fsaeadHeaderIface lctT
  lpubT)

namespace Computational.Proofs.WordRAM.Session.Fig8FsHooksSOK

open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.Bundles (fSortCKA fig8CkaOpsShallow fsPureAuxBundle)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8CkaFsRecvLift (eqEExpr_sessOK_asym)
open Computational.Proofs.WordRAM.Session.Fig8CkaLiftE (liftReC_caseOpt liftReC_caseSum
  liftReC_compilePureAuxComp_query liftReC_compilePureAuxComp_sample liftReC_ite liftReC_iter
  liftReE_add liftReE_and liftReE_bool liftReE_caseOpt liftReE_compilePureAuxExpr_op liftReE_cons
  liftReE_eqN liftReE_findB liftReE_foldrB liftReE_fst liftReE_ite liftReE_ite_u liftReE_letE
  liftReE_lt liftReE_nat liftReE_nil liftReE_none liftReE_not liftReE_of_qFree liftReE_op_grp
  liftReE_pair liftReE_snd liftReE_some liftReE_tget liftReE_tset liftReE_unit liftReE_var)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (grpTag optPtBitsLe pureOpSite)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts (fsReI)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree liftReX)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen)
open Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynSessOK (compilePureAuxExpr_hasNoOps
  cpaC_bind cpaC_caseOpt cpaC_caseOpt_u cpaC_caseSum cpaC_ite cpaC_ite_u cpaC_query_triv cpaC_ret
  cpaC_sample_triv cpaE_ite_u cpaE_letE cpaE_pair cpaE_some extractCpaGoal env_get_succ env_get_zero exprHasNoOps
  fits_one fits_zero liftReE_add_eq liftReE_and_eq liftReE_cons_eq liftReE_cpa_noOp liftReE_eqN_eq
  liftReE_fst_eq liftReE_of_hasNoOps liftReE_pair_eq liftReE_snd_eq liftReE_some_eq liftReE_v0
  liftReE_v1 liftReE_v2 liftReE_v3 liftReE_v4 liftReE_v5)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReC_bind liftReE)


/-! ## §0. Local `SessOK` & `exprFitsW` helpers -/

/-- Strengthened consequence rule exposing both `EnvFitsW` and automatic `ValFitsW` on output `y`. -/
theorem SessOK.conseq_valFitsW {w : ℕ} {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {P P' : Env Γ → Prop} {cm : Comp O I Γ t} {Q Q' : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : SessOK w enc A W P cm Q B) (hP : ∀ ρ, P' ρ → P ρ)
    (hQ : ∀ ρ y, P' ρ → EnvFitsW w enc ρ → ValFitsW w enc t y → Q ρ y → Q' ρ y) (hB : B ≤ B') :
    SessOK w enc A W P' cm Q' B' where
  fits ρ hp hρ := h.fits ρ (hP ρ hp) hρ
  post ρ hp hρ y hy := hQ ρ y hp hρ (h.valFitsW (hP ρ hp) hρ hy) (h.post ρ (hP ρ hp) hρ y hy)
  dyn ρ hp hρ := (h.dyn ρ (hP ρ hp) hρ).trans hB

private theorem exprFitsW_pGet {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (pair : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.prod t t))
    (p : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .bool) (ρ : Env Γ)
    (hp : exprFitsW w (aEnc ℓ Pt) pair ρ) (hb : exprFitsW w (aEnc ℓ Pt) p ρ) :
    exprFitsW w (aEnc ℓ Pt) (pGet pair p) ρ := by
  dsimp only [pGet, exprFitsW, Expr.eval, Expr.v0, Env.get]
  refine ⟨⟨hp, hb⟩, trivial, ?_⟩
  cases p.eval ρ <;> exact trivial

private theorem exprFitsW_healedByE {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} (tL : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt .nat))
    (Δ : ℕ) (t : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .nat) (ρ : Env Γ)
    (htL : exprFitsW w (aEnc ℓ Pt) tL ρ) (ht : exprFitsW w (aEnc ℓ Pt) t ρ)
    (hΔ : Fits w Δ) (hAdd : ∀ l, tL.eval ρ = some l → Fits w (l + Δ)) :
    exprFitsW w (aEnc ℓ Pt) (healedByE tL Δ t) ρ := by
  dsimp only [healedByE, exprFitsW, Expr.eval, Env.get]
  refine ⟨⟨htL, ht⟩, trivial, ?_⟩
  cases h : tL.eval ρ with
  | none => exact trivial
  | some l => exact ⟨trivial, trivial, hΔ, hAdd l h⟩

/-! ## §1. Concrete `RedFS` State Invariants (`FsHsInv`, `FsVpInv`) & List/Table Helpers -/

/-- Shallow `prngSig` (= `ckaSig`) signature used by `RedFS` at concrete Libsignal types. -/
abbrev FsSig (ℓ : ℕ) (Pt : Type) :=
  prngSig (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

/-- Source `fsHsTy` specialized to `FsSig ℓ Pt`. -/
abbrev FsHsSrcTy (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  fsHsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

/-- Source `fsVpTy` specialized to `FsSig ℓ Pt`. -/
abbrev FsVpSrcTy (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  fsVpTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

/-- Source `fsEsTy` specialized to `FsSig ℓ Pt`. -/
abbrev FsEsSrcTy (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  fsEsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

/-- Source `fsTableEntryTy` specialized to `FsSig ℓ Pt`. -/
abbrev FsTableEntrySrcTy (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  fsTableEntryTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

/-- Source `fsTransEntryTy` specialized to `FsSig ℓ Pt`. -/
abbrev FsTransEntrySrcTy (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  fsTransEntryTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

/-- Source `ckaHdrTy` specialized to `FsSig ℓ Pt`. -/
abbrev FsHdrSrcTy (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  ckaHdrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

/-- Source `ckaHdrCtTy` specialized to `FsSig ℓ Pt`. -/
abbrev FsHdrCtSrcTy (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

/-- Source `ckaPsTy` specialized to `FsSig ℓ Pt`. -/
abbrev FsPsSrcTy (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  ckaPsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)


/-- Concrete compiled `fsSendStT` value type (`BitVec 256 × ℕ`). -/
abbrev FsSS := BitVec 256 × ℕ

/-- Concrete compiled `fsRecvStT` value type (`BitVec 256 × ℕ × List (ℕ × BitVec 256)`). -/
abbrev FsRS := BitVec 256 × ℕ × List (ℕ × BitVec 256)

/-- Concrete compiled `ckaStT` value type (`Pt ⊕ BitVec 256`). -/
abbrev FsΓ (Pt : Type) := Pt ⊕ BitVec 256

/-- Concrete compiled `fig8HdrT` value type (`ℕ × Option Pt`). -/
abbrev FsHdr (Pt : Type) := ℕ × Option Pt

/-- Concrete compiled `lctT` value type (`ℕ × ((List (BitVec 8) × BitVec 64) × BitVec 256)`). -/
abbrev FsLct := ℕ × ((List (BitVec 8) × BitVec 64) × BitVec 256)

/-- Concrete compiled `ckaHdrCtTy` value type (`FsHdr Pt × FsLct`). -/
abbrev FsHdrCt (Pt : Type) := FsHdr Pt × FsLct

/-- Concrete compiled `fsTransEntryTy` value type (`ℕ × FsHdrCt Pt`). -/
abbrev FsTransEntry (Pt : Type) := ℕ × FsHdrCt Pt

/-- Concrete compiled `lpubT` value type. -/
abbrev FsLpub := BitVec 32 × List (BitVec 8) × BitVec 256 × Option (List (BitVec 8))

/-- Concrete compiled `.base .msg` value type (`FsLpub × Plain ℓ`). -/
abbrev FsMsg (ℓ : ℕ) := FsLpub × Plain ℓ

/-- Concrete compiled `cRecTy` value type. -/
abbrev FsRec (ℓ : ℕ) (Pt : Type) := (Bool × ℕ × ℕ) × FsMsg ℓ × FsHdrCt Pt

/-- Compiled `FSState` value domain `mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (FsHsSrcTy ℓ Pt)`. -/
abbrev FsHs (_ℓ : ℕ) (Pt : Type) :=
  (ℕ → Option (Pt × BitVec 256 × BitVec 256 × Bool)) ×
    List (Pt × BitVec 256) ×
    List Pt ×
    List (FsTransEntry Pt) ×
    ℕ ×
    Bool ×
    Option (FsSS × FsRS)

/-- Compiled `VP` value domain `mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (FsVpSrcTy ℓ Pt)`. -/
abbrev FsVp (_ℓ : ℕ) (Pt : Type) :=
  Bool × BitVec 256 × Option (Option FsSS) × (ℕ → Option (Option FsRS)) ×
    FsΓ Pt × Option Pt × ℕ

/-- Compiled `ckaPsTy` value domain. -/
abbrev FsPs (Pt : Type) :=
  Bool × BitVec 256 × Option FsSS × (ℕ → Option FsRS) × FsΓ Pt × Option Pt × ℕ

/-- Compiled `cGsTy (FsVpSrcTy ℓ Pt)` value domain. -/
abbrev FsCGs (ℓ : ℕ) (Pt : Type) :=
  (FsVp ℓ Pt × FsVp ℓ Pt) × Bool × Bool × (ℕ × ℕ) × (ℕ × ℕ) × Option ℕ ×
    List (FsRec ℓ Pt) × List (Bool × ℕ × ℕ) ×
    ((ℕ → ℕ → Bool) × (ℕ → ℕ → Bool)) × ((ℕ → ℕ) × (ℕ → ℕ)) ×
    List ℕ × List (Bool × ℕ)

/-- Compiled `FsEsSrcTy ℓ Pt` value domain. -/
abbrev FsEs (ℓ : ℕ) (Pt : Type) := FsCGs ℓ Pt × FsHs ℓ Pt × Bool

/-- Total skipped-key count across all local receiver epochs `0 .. vp.2.2.2.2.2.2` of `vp`. -/
@[expose] def vrSkSum {Pt : Type} (vp : FsVp 0 Pt) : ℕ :=
  ((List.range (vp.2.2.2.2.2.2 + 1)).map fun ep =>
    match vp.2.2.2.1 ep with
    | some (some (_, (_, sk))) => sk.length
    | _ => 0).sum

/-- Hook-state invariant for `FSState` (`FsHs ℓ Pt`) after `k` `handle` queries:
- `cache`: cached `tMsg` satisfies `|encode tMsg| ≤ ptCap`, and `ext = true → ep = tStar`;
- `table`: `length ≤ k + 1` with `|encode ik| ≤ ptCap`;
- `sessions`: `length ≤ k + 1` with `|encode ik| ≤ ptCap`;
- `fsTrans`: `length ≤ k`, `cnt ≤ k`, `ep ≤ qep + 1`, `optPtBitsLe ptCap t?`, `ct.1 ≤ natCap`,
  and **`ct.2.1.1.length ≤ trRawCap`** (`n`-independent!);
- `fsCount ≤ k`;
- `ext`: when `some (ss, rs)`, `ss.2 ≤ natCap + k`, `rs.2.1 ≤ natCap + k * (maxForwardJumps + 1)`,
  and either `|encode (fsRecvStOfV rs)| ≤ crBits` (untouched `.cr` state) or
  `rs.2.2.length ≤ B0 + maxForwardJumps` (post-`.cr` local `fsReceive B0` truncated state). -/
@[expose] def FsHsInv {Pt : Type} [BitCodec Pt]
    (qep k tStar trRawCap ptCap natCap B0 crBits : ℕ) (h : FsHs 0 Pt) : Prop :=
  let (cache, table, sessions, fsTrans, fsCount, _fsSCorr, ext) := h
  (∀ ep tMsg σ kv isExt, cache ep = some (tMsg, (σ, (kv, isExt))) →
    (BitCodec.encode tMsg).length ≤ ptCap ∧ (isExt = true → ep = tStar)) ∧
  table.length ≤ k + 1 ∧
  (∀ e ∈ table, (BitCodec.encode e.1).length ≤ ptCap) ∧
  sessions.length ≤ k + 1 ∧
  (∀ x ∈ sessions, (BitCodec.encode x).length ≤ ptCap) ∧
  fsTrans.length ≤ k ∧
  (∀ x ∈ fsTrans, x.1 ≤ k ∧ x.2.1.1 ≤ qep + 1 ∧ optPtBitsLe ptCap x.2.1.2 ∧
    x.2.2.1 ≤ natCap ∧ x.2.2.2.1.1.length ≤ trRawCap) ∧
  fsCount ≤ k ∧
  (∀ ss rs, ext = some (ss, rs) →
    ss.2 ≤ natCap + k ∧
    rs.2.1 ≤ natCap + k * (maxForwardJumps + 1) ∧
    ((BitCodec.encode (fsRecvStOfV (ℓ := 0) (Pt := Pt) rs)).length ≤ crBits ∨
      rs.2.2.length ≤ B0 + maxForwardJumps))

theorem FsHsInv.mono {Pt : Type} [BitCodec Pt]
    {qep k k' tStar trRawCap ptCap natCap B0 crBits : ℕ} (hk : k ≤ k') {h : FsHs 0 Pt}
    (hInv : FsHsInv qep k tStar trRawCap ptCap natCap B0 crBits h) :
    FsHsInv qep k' tStar trRawCap ptCap natCap B0 crBits h := by
  rcases h with ⟨cache, table, sessions, fsTrans, fsCount, fsSCorr, ext⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hInv
  refine ⟨h1, by omega, h3, by omega, h5, le_trans h6 hk,
    fun x hx => ?_, le_trans h8 hk, fun ss rs he => ?_⟩
  · obtain ⟨ha, hb, hc, hd, he⟩ := h7 x hx
    exact ⟨le_trans ha hk, hb, hc, hd, he⟩
  · obtain ⟨ha, hb, hc⟩ := h9 ss rs he
    exact ⟨le_trans ha (Nat.add_le_add_left hk natCap),
      le_trans hb (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _), hc⟩

/-- Virtual-party invariant for `FsVp ℓ Pt` after `k` `handle` queries:
- `vpVS`: local sender index `ss.2 ≤ k`;
- `vpVR`: `none` above `vpTcurNat`; `some none` (`ext`) ONLY at `ep = tStar`; local `rs.2.1 ≤ k * (maxForwardJumps + 1)`;
- `vrSkSum vp ≤ k * maxForwardJumps`;
- `vpΓ` point leaf `≤ ptCap`, `optPtBitsLe ptCap vpTcur`, and `vpTcurNat ≤ k`. -/
@[expose] def FsVpInv {Pt : Type} [BitCodec Pt]
    (k tStar ptCap : ℕ) (vp : FsVp 0 Pt) : Prop :=
  let (_id, _root, vS, vR, γ, tcur, tcurNat) := vp
  (∀ o ss, vS = some o → o = some ss → ss.2 ≤ k) ∧
  (∀ ep, tcurNat < ep → vR ep = none) ∧
  (∀ ep, vR ep = some none → ep = tStar) ∧
  (∀ ep rs, vR ep = some (some rs) → rs.2.1 ≤ k * (maxForwardJumps + 1)) ∧
  vrSkSum vp ≤ k * maxForwardJumps ∧
  (match γ with | .inl p => (BitCodec.encode p).length ≤ ptCap | .inr _ => True) ∧
  optPtBitsLe ptCap tcur ∧
  tcurNat ≤ k

theorem FsVpInv.mono {Pt : Type} [BitCodec Pt]
    {k k' tStar ptCap : ℕ} (hk : k ≤ k') {vp : FsVp 0 Pt}
    (h : FsVpInv k tStar ptCap vp) : FsVpInv k' tStar ptCap vp := by
  rcases vp with ⟨id, root, vS, vR, γ, tcur, tcurNat⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨fun o ss ho hs => le_trans (h1 o ss ho hs) hk, h2, h3,
    fun ep rs hr => le_trans (h4 ep rs hr) (Nat.mul_le_mul_right _ hk),
    le_trans h5 (Nat.mul_le_mul_right _ hk), h6, h7, le_trans h8 hk⟩

private theorem foldr_cons_len_mem {α : Type} (ik : α) :
    ∀ xs : List α,
      (xs.foldr List.cons [ik]).length = xs.length + 1 ∧
      ∀ y ∈ xs.foldr List.cons [ik], y = ik ∨ y ∈ xs
  | [] => ⟨rfl, fun y hy => Or.inl (List.mem_singleton.mp hy)⟩
  | x :: xs => by
      have ih := foldr_cons_len_mem ik xs
      refine ⟨by simp only [List.foldr_cons, List.length_cons, ih.1], fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inr List.mem_cons_self
      · rcases ih.2 y hy' with rfl | hm
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem x hm)

private theorem foldr_filter_len_mem {α : Type} (p : α → Bool) :
    ∀ xs : List α,
      (xs.foldr (fun x acc => if p x then x :: acc else acc) []).length ≤ xs.length ∧
      ∀ y ∈ xs.foldr (fun x acc => if p x then x :: acc else acc) [], y ∈ xs
  | [] => ⟨le_rfl, fun _ h => by cases h⟩
  | x :: xs => by
      have ih := foldr_filter_len_mem p xs
      dsimp only [List.foldr_cons]
      cases p x with
      | false =>
          exact ⟨le_trans ih.1 (Nat.le_succ _), fun y hy => List.mem_cons_of_mem x (ih.2 y hy)⟩
      | true =>
          refine ⟨Nat.add_le_add_right ih.1 1, fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem x (ih.2 y hy')

private theorem foldr_tset_eval {α : Type} (z : α) (f : ℕ → α) :
    ∀ (xs : List ℕ) (k : ℕ),
      (xs.foldr (fun idx (acc : ℕ → α) j => if j = idx then f idx else acc j)
        (fun _ => z)) k =
      if k ∈ xs then f k else z
  | [], _ => rfl
  | x :: xs, k => by
      dsimp only [List.foldr_cons]
      by_cases hkx : k = x
      · subst hkx
        simp only [↓reduceIte, List.mem_cons, true_or]
      · simp only [hkx, ↓reduceIte, List.mem_cons, false_or]
        exact foldr_tset_eval z f xs k


section FsBundleHooks

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
  {idOf : Party → IdentityKey} {lam : Pt} {B0 : ℕ}
  {hw0 : 0 < w}
  {A : AnsPred (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)}

local notation "OO" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation "II" =>
  fsaeadHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))
local notation "MB" => fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))

local notation:max "cpaFsE" e:arg =>
  liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxExpr MB e)

local notation:max "cpaFsC" c:arg =>
  liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxComp MB c)

local notation "SOK" => SessOK w (aEnc ℓ Pt) A Wd
local notation "FsT" => Ty (FsSig ℓ Pt)
local notation "FCtx" => fun Γ => Env (mapCtx (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ)
local notation "FMD" => fun t => Ty.denote (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) t)
local notation "liftFsE" => liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
local notation "liftFsC" => liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0

local macro "PtEqH" c1:term:max c2:term:max b:term:max : term =>
  `(∀ p q : Pt, (BitCodec.encode p).length ≤ $c1 → (BitCodec.encode q).length ≤ $c2 →
    Wd.q (grpTag C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) ReductionDsl.AtomicGroupOp.ptEq) (p, q) ≤ $b)

private theorem sok_le {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {cm : Comp _ _ Γ t} {Q : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : SOK P cm Q B) (hB : B ≤ B') : SOK P cm Q B' :=
  h.conseq (fun _ hp => hp) (fun _ _ _ hq => hq) hB

private theorem sok_post {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {cm : Comp _ _ Γ t} {Q Q' : Env Γ → t.denote → Prop} {B : ℕ}
    (h : SOK P cm Q B) (hQ : ∀ ρ y, P ρ → Q ρ y → Q' ρ y) : SOK P cm Q' B :=
  h.conseq (fun _ hp => hp) hQ le_rfl

private theorem sok_post_le {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {cm : Comp _ _ Γ t} {Q Q' : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : SOK P cm Q B) (hQ : ∀ ρ y, P ρ → Q ρ y → Q' ρ y) (hB : B ≤ B') : SOK P cm Q' B' :=
  h.conseq (fun _ hp => hp) hQ hB

private theorem sok_pre {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P P' : Env Γ → Prop} {cm : Comp _ _ Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : SOK P cm Q B) (hP : ∀ ρ, P' ρ → P ρ) : SOK P' cm Q B :=
  h.conseq hP (fun _ _ _ hq => hq) le_rfl

private theorem cpaFsE_unit {Γ : List FsT} (P : FCtx Γ → Prop) :
    SOK P (cpaFsE (.unit : Expr OO Γ .unit)) (fun _ y => y = ()) 0 := liftReE_unit P

private theorem cpaFsE_v0 {Γ : List FsT} {a : FsT} (P : FCtx (a :: Γ) → Prop) :
    SOK P (cpaFsE (.var .zero : Expr OO (a :: Γ) a)) (fun ρ y => y = envHd ρ) 0 := liftReE_v0 P

private theorem cpaFsE_v1 {Γ : List FsT} {a b : FsT} (P : FCtx (a :: b :: Γ) → Prop) :
    SOK P (cpaFsE (.var (.succ .zero) : Expr OO (a :: b :: Γ) b)) (fun ρ y => y = envHd (envTl ρ)) 0 := liftReE_v1 P

private theorem cpaFsE_v2 {Γ : List FsT} {a b c : FsT} (P : FCtx (a :: b :: c :: Γ) → Prop) :
    SOK P (cpaFsE (.var (.succ (.succ .zero)) : Expr OO (a :: b :: c :: Γ) c)) (fun ρ y => y = envHd (envTl (envTl ρ))) 0 := liftReE_v2 P

private theorem cpaFsE_fst_eq {Γ : List FsT} {a b : FsT} {P : FCtx Γ → Prop}
    {e : Expr OO Γ (.prod a b)} {f : FCtx Γ → FMD a × FMD b} {B : ℕ}
    (he : SOK P (cpaFsE e) (fun ρ y => y = f ρ) B) :
    SOK P (cpaFsE (.fst e)) (fun ρ y => y = (f ρ).1) B := liftReE_fst_eq he

private theorem cpaFsE_snd {Γ : List FsT} {a b : FsT} {P : FCtx Γ → Prop} {Q : FCtx Γ → FMD a × FMD b → Prop} {B : ℕ}
    {e : Expr OO Γ (.prod a b)} (he : SOK P (cpaFsE e) Q B) :
    SOK P (cpaFsE (.snd e)) (fun ρ y => ∃ p, Q ρ p ∧ y = p.2) B := liftReE_snd he

private theorem cpaFsE_snd_eq {Γ : List FsT} {a b : FsT} {P : FCtx Γ → Prop}
    {e : Expr OO Γ (.prod a b)} {f : FCtx Γ → FMD a × FMD b} {B : ℕ}
    (he : SOK P (cpaFsE e) (fun ρ y => y = f ρ) B) :
    SOK P (cpaFsE (.snd e)) (fun ρ y => y = (f ρ).2) B := liftReE_snd_eq he

private theorem cpaFsE_pair_eq {Γ : List FsT} {a b : FsT} {P : FCtx Γ → Prop}
    {e₁ : Expr OO Γ a} {e₂ : Expr OO Γ b} {f₁ : FCtx Γ → FMD a} {f₂ : FCtx Γ → FMD b} {B₁ B₂ : ℕ}
    (h₁ : SOK P (cpaFsE e₁) (fun ρ y => y = f₁ ρ) B₁)
    (h₂ : SOK P (cpaFsE e₂) (fun ρ y => y = f₂ ρ) B₂) :
    SOK P (cpaFsE (.pair e₁ e₂)) (fun ρ y => y = (f₁ ρ, f₂ ρ)) (B₁ + B₂) := liftReE_pair_eq h₁ h₂

private theorem cpaFsE_op {Γ : List FsT} (o : CKAOp) (a : Expr OO Γ ((OO).dom o))
    {P : FCtx Γ → Prop} {Qa : FCtx Γ → (FMD ((OO).dom o)) → Prop}
    {Pop : Env [mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) ((OO).dom o), (Ty.prod IdKey IdKey : Ty (atomicSig ℓ Pt))] → Prop}
    {Qop : Env [mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) ((OO).dom o), (Ty.prod IdKey IdKey : Ty (atomicSig ℓ Pt))] → (FMD ((OO).cod o)) → Prop}
    {Q : FCtx Γ → (FMD ((OO).cod o)) → Prop} {Ba Bo : ℕ}
    (ha : SOK P (cpaFsE a) Qa Ba) (hop : SOK Pop (liftFsE ((MB).opMacro o)) Qop Bo)
    (hpre : ∀ ρ x, P ρ → Qa ρ x → Pop (.cons x (.cons (ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ)) .nil)))
    (hpost : ∀ ρ x y, P ρ → Qa ρ x → Qop (.cons x (.cons (ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ)) .nil)) y → Q ρ y) :
    SOK P (cpaFsE (.op o a)) Q (Ba + Bo) :=
  liftReE_compilePureAuxExpr_op (I := fsaeadHeaderIface ℓ Pt)
    (OpPre := fun x aux => Pop (.cons x (.cons aux .nil)))
    (OpPost := fun x aux y => Qop (.cons x (.cons aux .nil)) y) MB o a ha
    (hop.conseq (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟩⟩⟩; exact h)
      (fun ρ y _ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟩⟩⟩; exact h) le_rfl) hpre hpost

private theorem cpaFsC_sample {Γ : List FsT} (s : CKASamp) (e : Expr OO Γ ((II).smp.sDom s))
    {P : FCtx Γ → Prop} {Qe : FCtx Γ → (FMD ((II).smp.sDom s)) → Prop}
    {Ps : Env [mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) ((II).smp.sDom s), (Ty.prod IdKey IdKey : Ty (atomicSig ℓ Pt))] → Prop}
    {Qs : Env [mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) ((II).smp.sDom s), (Ty.prod IdKey IdKey : Ty (atomicSig ℓ Pt))] → (FMD ((II).smp.sTy s)) → Prop}
    {Q : FCtx Γ → (FMD ((II).smp.sTy s)) → Prop} {Be Bs : ℕ}
    (he : SOK P (cpaFsE e) Qe Be) (hsamp : SOK Ps (liftFsC ((MB).sampMacro s)) Qs Bs)
    (hpre : ∀ ρ x, P ρ → Qe ρ x → Ps (.cons x (.cons (ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ)) .nil)))
    (hpost : ∀ ρ x y, P ρ → Qe ρ x → Qs (.cons x (.cons (ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ)) .nil)) y → Q ρ y) :
    SOK P (cpaFsC (.sample s e)) Q (Be + Bs) :=
  liftReC_compilePureAuxComp_sample (I := fsaeadHeaderIface ℓ Pt)
    (SPre := fun x aux => Ps (.cons x (.cons aux .nil)))
    (SPost := fun x aux y => Qs (.cons x (.cons aux .nil)) y) MB s e he
    (hsamp.conseq (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟩⟩⟩; exact h)
      (fun ρ y _ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟩⟩⟩; exact h) le_rfl) hpre hpost

private theorem cpaFsC_query {Γ : List FsT} (g : FSHdrTag) (e : Expr OO Γ ((II).dom g))
    {P : FCtx Γ → Prop} {Qe : FCtx Γ → (FMD ((II).dom g)) → Prop}
    {Pq : Env [mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) ((II).dom g), (Ty.prod IdKey IdKey : Ty (atomicSig ℓ Pt))] → Prop}
    {Qq : Env [mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) ((II).dom g), (Ty.prod IdKey IdKey : Ty (atomicSig ℓ Pt))] → (FMD ((II).cod g)) → Prop}
    {Q : FCtx Γ → (FMD ((II).cod g)) → Prop} {Be Bq : ℕ}
    (he : SOK P (cpaFsE e) Qe Be) (hqry : SOK Pq (liftFsC ((MB).queryMacro g)) Qq Bq)
    (hpre : ∀ ρ x, P ρ → Qe ρ x → Pq (.cons x (.cons (ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ)) .nil)))
    (hpost : ∀ ρ x y, P ρ → Qe ρ x → Qq (.cons x (.cons (ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ)) .nil)) y → Q ρ y) :
    SOK P (cpaFsC (.query g e)) Q (Be + Bq) :=
  liftReC_compilePureAuxComp_query (I := fsaeadHeaderIface ℓ Pt)
    (QPre := fun x aux => Pq (.cons x (.cons aux .nil)))
    (QPost := fun x aux y => Qq (.cons x (.cons aux .nil)) y) MB g e he
    (hqry.conseq (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟩⟩⟩; exact h)
      (fun ρ y _ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟩⟩⟩; exact h) le_rfl) hpre hpost

private theorem cpaFsE_noOp {Γ : List FsT} {t : FsT} {P : FCtx Γ → Prop} {Q : FCtx Γ → FMD t → Prop}
    (e : Expr OO Γ t) (hno : exprHasNoOps e = true)
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MB e) ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ ((compilePureAuxExpr MB e).eval ρ)) :
    SOK P (cpaFsE e) Q 0 :=
  liftReE_of_hasNoOps (compilePureAuxExpr MB e) (compilePureAuxExpr_hasNoOps MB e hno) hfits hpost

private theorem cpaFsC_ret {Γ : List FsT} {t : FsT} {P : FCtx Γ → Prop} {Q : FCtx Γ → FMD t → Prop} {B : ℕ}
    {e : Expr OO Γ t} (he : SOK P (cpaFsE e) Q B) : SOK P (cpaFsC (.ret e)) Q B := he

private theorem cpaFsC_bind {Γ : List FsT} {a b : FsT} {P : FCtx Γ → Prop} {Qa : FCtx Γ → FMD a → Prop}
    {Q : FCtx Γ → FMD b → Prop} {Ba Bb B : ℕ} {ca : Comp OO II Γ a} {cb : Comp OO II (a :: Γ) b}
    (ha : SOK P (cpaFsC ca) Qa Ba)
    (hb : SOK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (cpaFsC cb) (fun ρ' y => Q (envTl ρ') y) Bb)
    (hB : Ba + Bb ≤ B) : SOK P (cpaFsC (.bind ca cb)) Q B := by
  have heq : cpaFsC (.bind ca cb) = .bind (cpaFsC ca) (cpaFsC cb) :=
    liftReC_bind C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (compilePureAuxComp MB ca) (compilePureAuxComp MB cb)
  rw [heq]
  exact (SessOK.bind ha hb).conseq (fun _ h => h) (fun _ _ _ h => h) hB

private theorem cpaFsC_caseOpt {Γ : List FsT} {a t : FsT} {P : FCtx Γ → Prop}
    {Qe : FCtx Γ → Option (FMD a) → Prop} {Qa : FCtx Γ → FMD a → Prop} {Q : FCtx Γ → FMD t → Prop}
    {Be Bbody B : ℕ} {e : Expr OO Γ (.opt a)} {cn : Comp OO II Γ t} {cs : Comp OO II (a :: Γ) t}
    (he : SOK P (cpaFsE e) Qe Be) (hSome : ∀ ρ x, P ρ → Qe ρ (some x) → Qa ρ x)
    (hn : SOK (fun ρ => P ρ ∧ Qe ρ none) (cpaFsC cn) Q Bbody)
    (hs : SOK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (cpaFsC cs) (fun ρ' y => Q (envTl ρ') y) Bbody)
    (hB : Be + Bbody ≤ B) : SOK P (cpaFsC (.caseOpt e cn cs)) Q B :=
  (liftReC_caseOpt he hSome hn hs).conseq (fun _ h => h) (fun _ _ _ h => h) hB

private theorem cpaFsC_ite {Γ : List FsT} {t : FsT} {P : FCtx Γ → Prop} {Qb : FCtx Γ → Bool → Prop}
    {Q : FCtx Γ → FMD t → Prop} {Bb Bbody B : ℕ} {b : Expr OO Γ .bool} {ct cf : Comp OO II Γ t}
    (hb : SOK P (cpaFsE b) Qb Bb)
    (ht : SOK (fun ρ => P ρ ∧ Qb ρ true) (cpaFsC ct) Q Bbody)
    (hf : SOK (fun ρ => P ρ ∧ Qb ρ false) (cpaFsC cf) Q Bbody)
    (hB : Bb + Bbody ≤ B) : SOK P (cpaFsC (.ite b ct cf)) Q B :=
  (liftReC_ite hb ht hf).conseq (fun _ h => h) (fun _ _ _ h => h) hB

private theorem cpaFsC_caseSum {Γ : List FsT} {a b t : FsT} {P : FCtx Γ → Prop}
    {Qe : FCtx Γ → ((FMD a) ⊕ (FMD b)) → Prop} {Qa : FCtx Γ → FMD a → Prop}
    {Qb : FCtx Γ → FMD b → Prop} {Q : FCtx Γ → FMD t → Prop}
    {Be Bbody B : ℕ} {e : Expr OO Γ (.sum a b)} {cl : Comp OO II (a :: Γ) t} {cr : Comp OO II (b :: Γ) t}
    (he : SOK P (cpaFsE e) Qe Be) (hInl : ∀ ρ x, P ρ → Qe ρ (.inl x) → Qa ρ x)
    (hInr : ∀ ρ y, P ρ → Qe ρ (.inr y) → Qb ρ y)
    (hl : SOK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (cpaFsC cl) (fun ρ' z => Q (envTl ρ') z) Bbody)
    (hr : SOK (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ')) (cpaFsC cr) (fun ρ' z => Q (envTl ρ') z) Bbody)
    (hB : Be + Bbody ≤ B) : SOK P (cpaFsC (.caseSum e cl cr)) Q B :=
  (liftReC_caseSum he hInl hInr hl hr).conseq (fun _ h => h) (fun _ _ _ h => h) hB

private theorem cpaFsE_let_noOp {Γ : List FsT} {a b : FsT} {P : FCtx Γ → Prop} {Qa : FCtx Γ → FMD a → Prop}
    {Q : FCtx Γ → FMD b → Prop} {Ba B : ℕ} {arg : Expr OO Γ a} {body : Expr OO (a :: Γ) b}
    (ha : SOK P (cpaFsE arg) Qa Ba) (hno : exprHasNoOps body = true)
    (hfits : ∀ ρ' : FCtx (a :: Γ), (P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) → EnvFitsW w (aEnc ℓ Pt) ρ' →
      exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MB body) ρ')
    (hpost : ∀ ρ' : FCtx (a :: Γ), (P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) → EnvFitsW w (aEnc ℓ Pt) ρ' →
      Q (envTl ρ') ((compilePureAuxExpr MB body).eval ρ'))
    (hB : Ba ≤ B) : SOK P (cpaFsE (.letE arg body)) Q B :=
  (liftReE_letE ha (liftReE_of_hasNoOps (compilePureAuxExpr MB body)
    (compilePureAuxExpr_hasNoOps MB body hno) hfits hpost)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Internal `eqPtExpr` (`CKAOp.eqT` / `CKAOp.eqI`) asymmetric `SessOK` wrapper. -/
private theorem eqPtMacro_sessOK {ptCap₁ ptCap₂ bPtEq : ℕ}
    (hPtEq : PtEqH ptCap₁ ptCap₂ bPtEq) :
    SOK
      (fun ρ : Env [.prod PtT PtT, .prod IdKey IdKey] =>
        (BitCodec.encode (envHd ρ).1).length ≤ ptCap₁ ∧
        (BitCodec.encode (envHd ρ).2).length ≤ ptCap₂)
      (liftFsE
        (Computational.Proofs.ReductionDsl.Fig8Atomic.eqPtExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True) bPtEq := by
  dsimp only [Computational.Proofs.ReductionDsl.Fig8Atomic.eqPtExpr,
    Computational.Proofs.ReductionDsl.Fig8Atomic.opGrp]
  exact (liftReE_op_grp .ptEq (liftReE_var _ .zero) (Bq := bPtEq)
    (fun ρ x hP hx _ => by
      rcases ρ with _ | ⟨⟨p, q⟩, _⟩
      have hxeq : x = (p, q) := hx
      subst hxeq
      exact hPtEq p q hP.1 hP.2)
    (fun _ _ _ _ _ _ _ => ⟨trivial, trivial⟩)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

/-- **`tableLookupE L`**: `cost ≤ Btbl + Bik + L * bPtEq`; any found key comes from `tbl.take L`. -/
theorem tableLookupE_sessOK (L : ℕ) (hL : Fits w L) (hL1 : Fits w (L + 1))
    {ptCap bPtEq : ℕ}
    (hPtEq : PtEqH ptCap ptCap bPtEq)
    {Γ : List (FsT)}
    {P : FCtx Γ → Prop}
    {tblE : Expr OO Γ (.list (FsTableEntrySrcTy ℓ Pt))}
    {ikE : Expr OO Γ (.base CKASort.i)}
    {Qtbl : FCtx Γ → List (Pt × BitVec 256) → Prop}
    {Qik : FCtx Γ → Pt → Prop}
    {Btbl Bik : ℕ}
    (htbl : SOK P (cpaFsE tblE) Qtbl Btbl)
    (hik : SOK P (cpaFsE ikE) Qik Bik)
    (hPtTbl : ∀ ρ tbl e, P ρ → Qtbl ρ tbl → e ∈ tbl.take L → (BitCodec.encode e.1).length ≤ ptCap)
    (hPtIk : ∀ ρ ik, P ρ → Qik ρ ik → (BitCodec.encode ik).length ≤ ptCap) :
    SOK P (cpaFsE (tableLookupE L tblE ikE))
      (fun ρ (y : Option (BitVec 256)) => ∃ tbl, Qtbl ρ tbl ∧
        match y with | none => True | some kv => ∃ ik', (ik', kv) ∈ tbl.take L)
      (Btbl + Bik + L * bPtEq) := by
  let argT : FsT := .prod (.list (FsTableEntrySrcTy ℓ Pt)) (.base CKASort.i)
  let Γ1 : List (FsT) := argT :: Γ
  let P1 : FCtx Γ1 → Prop :=
    fun ρ1 => P (envTl ρ1) ∧ Qtbl (envTl ρ1) (envHd ρ1).1 ∧ Qik (envTl ρ1) (envHd ρ1).2
  let ElemOK : FCtx Γ1 → Pt × BitVec 256 → Prop :=
    fun ρ1 e => e ∈ (envHd ρ1).1.take L
  let Inv : FCtx Γ1 → ℕ → Option (BitVec 256) → Prop :=
    fun ρ1 _ acc => match acc with | none => True | some kv => ∃ ik', (ik', kv) ∈ (envHd ρ1).1.take L
  let Γf : List (FsT) :=
    FsTableEntrySrcTy ℓ Pt :: .opt (.base CKASort.k) :: Γ1
  have hStep : ∀ j < L,
      SOK
        (fun ρ' : FCtx Γf =>
          P1 (envTl (envTl ρ')) ∧ ElemOK (envTl (envTl ρ')) (envHd ρ') ∧
            Inv (envTl (envTl ρ')) j (envHd (envTl ρ')))
        (cpaFsE (.ite (.op (O := OO) CKAOp.eqI
          (.pair (.snd (.var (.succ (.succ .zero)))) (.fst (.var .zero))))
          (.some (.snd (.var .zero))) (.var (.succ .zero))))
        (fun ρ' y => Inv (envTl (envTl ρ')) (j + 1) y) bPtEq := by
    intro j _
    let Pf : FCtx Γf → Prop :=
      fun ρ' => P1 (envTl (envTl ρ')) ∧ ElemOK (envTl (envTl ρ')) (envHd ρ') ∧
        Inv (envTl (envTl ρ')) j (envHd (envTl ρ'))
    have hcond : SOK Pf
        (cpaFsE (.op (O := OO) CKAOp.eqI
          (.pair (.snd (.var (.succ (.succ .zero)))) (.fst (.var .zero)))))
        (fun _ _ => True) bPtEq :=
      (cpaFsE_op (Q := fun _ _ => True) CKAOp.eqI (.pair (.snd (.var (.succ (.succ .zero)))) (.fst (.var .zero)))
        (liftReE_pair_eq (liftReE_snd_eq (liftReE_v2 Pf)) (liftReE_fst_eq (liftReE_v0 Pf)))
        (eqPtMacro_sessOK hPtEq)
        (fun ρ' _ ⟨⟨hP, htbl', hik'⟩, he, _⟩ hx => by
          subst hx
          exact ⟨hPtIk _ _ hP hik', hPtTbl _ _ _ hP htbl' he⟩)
        (fun _ _ _ _ _ _ => trivial)).conseq (fun _ h => h) (fun _ _ _ _ => trivial)
        (Nat.zero_add bPtEq).le
    exact (liftReE_ite_u hcond
      ((liftReE_some_eq (liftReE_snd_eq (liftReE_v0 Pf))).conseq (fun _ h => h)
        (fun ρ' y ⟨_, he, _⟩ hy => by subst hy; exact ⟨(envHd ρ').1, he⟩) le_rfl)
      ((liftReE_v1 Pf).conseq (fun _ h => h)
        (fun ρ' y ⟨_, _, hacc⟩ hy => by subst hy; exact hacc) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hFold := liftReE_foldrB
    (a := mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (FsTableEntrySrcTy ℓ Pt)) (u := .opt BV256)
    L hL hL1 ElemOK Inv
    ((liftReE_fst_eq (liftReE_v0 P1)).conseq (fun _ h => h)
      (fun _ xs _ hxs e he => by rw [hxs] at he; exact he) le_rfl)
    ((liftReE_none (t := BV256) P1).conseq (fun _ h => h)
      (fun _ z _ hz => by rw [hz]; trivial) le_rfl)
    hStep
  exact (liftReE_letE (liftReE_pair htbl hik)
    (hFold.conseq (fun _ h => ⟨h.1, h.2.1, h.2.2⟩)
      (fun ρ1 y hp ⟨_, _, hinv⟩ => ⟨(envHd ρ1).1, hp.2.1, hinv⟩) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- **`lookupFC L`**: `tableLookupE L` + optional `sample CKASamp.k ()` (`cost ≤ Bh + Bik + L * bPtEq + BsK`). -/
theorem lookupFC_sessOK (L : ℕ) (hL : Fits w L) (hL1 : Fits w (L + 1))
    {ptCap bPtEq BsK : ℕ}
    (hPtEq : PtEqH ptCap ptCap bPtEq)
    (hsk : SOK (fun _ => True)
      (liftFsC ((MB).sampMacro CKASamp.k))
      (fun _ _ => True) BsK)
    {Γ : List (FsT)}
    {P : FCtx Γ → Prop}
    {hE : Expr OO Γ (FsHsSrcTy ℓ Pt)} {ikE : Expr OO Γ (.base CKASort.i)}
    {Qh : FCtx Γ → FsHs ℓ Pt → Prop}
    {Qik : FCtx Γ → Pt → Prop}
    {Bh Bik : ℕ}
    (hh : SOK P (cpaFsE hE) Qh Bh)
    (hik : SOK P (cpaFsE ikE) Qik Bik)
    (hPtTbl : ∀ ρ h e, P ρ → Qh ρ h → e ∈ h.2.1 → (BitCodec.encode e.1).length ≤ ptCap)
    (hPtIk : ∀ ρ ik, P ρ → Qik ρ ik → (BitCodec.encode ik).length ≤ ptCap)
    (hLenFit : ∀ ρ h, P ρ → Qh ρ h → Fits w (h.2.1.length + 1)) :
    SOK P (cpaFsC (lookupFC L hE ikE))
      (fun ρ (y : BitVec 256 × FsHs ℓ Pt) => ∃ h ik, Qh ρ h ∧ Qik ρ ik ∧
        (y.2 = h ∨ y.2 = (h.1, (ik, y.1) :: h.2.1, h.2.2)))
      (Bh + Bik + L * bPtEq + BsK) := by
  let argT : FsT := .prod (FsHsSrcTy ℓ Pt) (.base CKASort.i)
  let Γ1 : List (FsT) := argT :: Γ
  let P1 : FCtx Γ1 → Prop :=
    fun ρ1 => P (envTl ρ1) ∧ Qh (envTl ρ1) (envHd ρ1).1 ∧ Qik (envTl ρ1) (envHd ρ1).2
  let Qout : FCtx Γ →
      (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (.prod (.base CKASort.k) (FsHsSrcTy ℓ Pt))).denote → Prop :=
    fun ρ (y : BitVec 256 × FsHs ℓ Pt) => ∃ h ik, Qh ρ h ∧ Qik ρ ik ∧
      (y.2 = h ∨ y.2 = (h.1, (ik, y.1) :: h.2.1, h.2.2))
  have hLookup := tableLookupE_sessOK (A := A) (Wd := Wd) L hL hL1 hPtEq
    (tblE := (fsHsTable (.fst (.var .zero)) :
      Expr OO Γ1 (.list (FsTableEntrySrcTy ℓ Pt))))
    (ikE := (.snd (.var .zero) : Expr OO Γ1 (.base CKASort.i)))
    (liftReE_fst_eq (liftReE_snd_eq (liftReE_fst_eq (liftReE_v0 P1))))
    (liftReE_snd_eq (liftReE_v0 P1))
    (fun ρ1 tbl e ⟨hP, hh', _⟩ htbl he => by
      subst htbl; exact hPtTbl _ _ e hP hh' (List.mem_of_mem_take he))
    (fun ρ1 ik ⟨hP, _, hik'⟩ hikEq => by subst hikEq; exact hPtIk _ _ hP hik')
  let P1n : FCtx Γ1 → Prop :=
    fun ρ1 => P1 ρ1 ∧ True
  have hsamp := cpaFsC_sample (Q := fun _ _ => True) CKASamp.k (.unit : Expr OO Γ1 .unit) (liftReE_unit P1n) hsk
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
  let P2 : FCtx ((.base CKASort.k :: Γ1)) → Prop :=
    fun ρ2 => P1n (envTl ρ2) ∧ True
  have hRetNone : SOK P2
      (cpaFsE (.pair (.var .zero)
        (fsHsSetTable (.fst (.var (.succ .zero)))
          (.cons (.pair (.snd (.var (.succ .zero))) (.var .zero))
            (fsHsTable (.fst (.var (.succ .zero))))))))
      (fun ρ2 y => Qout (envTl (envTl ρ2)) y) 0 := by
    cpa_noOp
    · intro ρ2 ⟨⟨⟨hP, hh', _⟩, _⟩, _⟩ _
      rcases ρ2 with _ | ⟨kv, _ | ⟨⟨h0, ik0⟩, _⟩⟩
      exact ⟨trivial, trivial, ⟨⟨trivial, trivial⟩, trivial, hLenFit _ h0 hP hh'⟩,
        trivial, trivial, trivial, trivial, trivial⟩
    · intro ρ2 ⟨⟨⟨_, hh', hik'⟩, _⟩, _⟩ _
      rcases ρ2 with _ | ⟨kv, _ | ⟨⟨⟨c, tbl, ses, tr, cnt, sc, ex⟩, ik0⟩, _⟩⟩
      exact ⟨_, _, hh', hik', Or.inr rfl⟩
  have hNoneBranch : SOK P1n
      (cpaFsC (.bind (.sample (O := OO) (I := II) CKASamp.k .unit)
        (.ret (.pair (.var .zero)
          (fsHsSetTable (.fst (.var (.succ .zero)))
            (.cons (.pair (.snd (.var (.succ .zero))) (.var .zero))
              (fsHsTable (.fst (.var (.succ .zero))))))))))
      (fun ρ1 y => Qout (envTl ρ1) y) (0 + BsK + 0) :=
    SessOK.bind hsamp hRetNone
  have hSomeBranch : SOK
      (fun ρ2 : FCtx ((.base CKASort.k :: Γ1)) =>
        P1 (envTl ρ2) ∧ True)
      (cpaFsC (.ret (.pair (.var .zero) (.fst (.var (.succ .zero))))))
      (fun ρ2 y => Qout (envTl (envTl ρ2)) y) (0 + BsK + 0) :=
    (liftReE_pair_eq (liftReE_v0 _) (liftReE_fst_eq (liftReE_v1 _))).conseq
      (fun _ h => h)
      (fun ρ2 y ⟨⟨_, hh', hik'⟩, _⟩ hy => by subst hy; exact ⟨_, _, hh', hik', Or.inl rfl⟩)
      (Nat.zero_le _)
  have hCase := liftReC_caseOpt (a := BV256)
    (t := mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (.prod (.base CKASort.k) (FsHsSrcTy ℓ Pt)))
    (Qa := fun _ _ => True)
    (Q := fun (ρ1 : FCtx Γ1) y => Qout (envTl ρ1) y)
    (hLookup.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    (fun _ _ _ _ => trivial) hNoneBranch hSomeBranch
  exact (SessOK.bind (liftReE_pair hh hik)
    (hCase.conseq (fun _ h => ⟨h.1, h.2.1, h.2.2⟩) (fun _ _ _ h => h) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- **`sessionsMemE L`**: `cost ≤ Bses + Bik + L * bPtEq`. -/
theorem sessionsMemE_sessOK (L : ℕ) (hL : Fits w L) (hL1 : Fits w (L + 1))
    {ptCap bPtEq : ℕ}
    (hPtEq : PtEqH ptCap ptCap bPtEq)
    {Γ : List (FsT)}
    {P : FCtx Γ → Prop}
    {sesE : Expr OO Γ (.list (.base CKASort.i))} {ikE : Expr OO Γ (.base CKASort.i)}
    {Qses : FCtx Γ → List Pt → Prop}
    {Qik : FCtx Γ → Pt → Prop}
    {Bses Bik : ℕ}
    (hses : SOK P (cpaFsE sesE) Qses Bses)
    (hik : SOK P (cpaFsE ikE) Qik Bik)
    (hPtSes : ∀ ρ ses x, P ρ → Qses ρ ses → x ∈ ses.take L → (BitCodec.encode x).length ≤ ptCap)
    (hPtIk : ∀ ρ ik, P ρ → Qik ρ ik → (BitCodec.encode ik).length ≤ ptCap) :
    SOK P (cpaFsE (sessionsMemE L sesE ikE))
      (fun _ _ => True) (Bses + Bik + L * bPtEq) := by
  let argT : FsT := .prod (.list (.base CKASort.i)) (.base CKASort.i)
  let Γ1 : List (FsT) := argT :: Γ
  let P1 : FCtx Γ1 → Prop :=
    fun ρ1 => P (envTl ρ1) ∧ Qses (envTl ρ1) (envHd ρ1).1 ∧ Qik (envTl ρ1) (envHd ρ1).2
  let ElemOK : FCtx Γ1 → Pt → Prop :=
    fun ρ1 x => x ∈ (envHd ρ1).1.take L
  let Inv : FCtx Γ1 → ℕ → Bool → Prop :=
    fun _ _ _ => True
  let Γf : List (FsT) := .base CKASort.i :: .bool :: Γ1
  have hStep : ∀ j < L,
      SOK
        (fun ρ' : FCtx Γf =>
          P1 (envTl (envTl ρ')) ∧ ElemOK (envTl (envTl ρ')) (envHd ρ') ∧
            Inv (envTl (envTl ρ')) j (envHd (envTl ρ')))
        (cpaFsE (orE (.op (O := OO) CKAOp.eqI
          (.pair (.var .zero) (.snd (.var (.succ (.succ .zero)))))) (.var (.succ .zero))))
        (fun ρ' y => Inv (envTl (envTl ρ')) (j + 1) y) bPtEq := by
    intro j _
    let Pf : FCtx Γf → Prop :=
      fun ρ' => P1 (envTl (envTl ρ')) ∧ ElemOK (envTl (envTl ρ')) (envHd ρ') ∧
        Inv (envTl (envTl ρ')) j (envHd (envTl ρ'))
    have hcond : SOK Pf
        (cpaFsE (.op (O := OO) CKAOp.eqI
          (.pair (.var .zero) (.snd (.var (.succ (.succ .zero)))))))
        (fun _ _ => True) bPtEq :=
      (cpaFsE_op (Q := fun _ _ => True) CKAOp.eqI (.pair (.var .zero) (.snd (.var (.succ (.succ .zero)))))
        (liftReE_pair_eq (liftReE_v0 Pf) (liftReE_snd_eq (liftReE_v2 Pf)))
        (eqPtMacro_sessOK hPtEq)
        (fun ρ' _ ⟨⟨hP, hses', hik'⟩, hx, _⟩ heq => by
          subst heq
          exact ⟨hPtSes _ _ _ hP hses' hx, hPtIk _ _ hP hik'⟩)
        (fun _ _ _ _ _ _ => trivial)).conseq (fun _ h => h) (fun _ _ _ _ => trivial)
        (Nat.zero_add bPtEq).le
    exact (liftReE_ite_u hcond
      ((liftReE_bool _ true).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      ((liftReE_v1 Pf).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hFold := liftReE_foldrB (a := PtT) (u := .bool) L hL hL1 ElemOK Inv
    ((liftReE_fst_eq (liftReE_v0 P1)).conseq (fun _ h => h)
      (fun _ xs _ hxs x hx => by rw [hxs] at hx; exact hx) le_rfl)
    ((liftReE_bool P1 false).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    hStep
  exact (liftReE_letE (Qb := fun _ _ => True) (liftReE_pair hses hik)
    (hFold.conseq (fun _ h => ⟨h.1, h.2.1, h.2.2⟩) (fun _ _ _ _ => trivial) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

/-- **`sessionsIdxOfE L`**: `cost ≤ Bses + Bik + L * bPtEq`, output `≤ L`. -/
theorem sessionsIdxOfE_sessOK (L : ℕ) (hL : Fits w L) (hL1 : Fits w (L + 1))
    {ptCap bPtEq : ℕ}
    (hPtEq : PtEqH ptCap ptCap bPtEq)
    {Γ : List (FsT)}
    {P : FCtx Γ → Prop}
    {sesE : Expr OO Γ (.list (.base CKASort.i))} {ikE : Expr OO Γ (.base CKASort.i)}
    {Qses : FCtx Γ → List Pt → Prop}
    {Qik : FCtx Γ → Pt → Prop}
    {Bses Bik : ℕ}
    (hses : SOK P (cpaFsE sesE) Qses Bses)
    (hik : SOK P (cpaFsE ikE) Qik Bik)
    (hPtSes : ∀ ρ ses x, P ρ → Qses ρ ses → x ∈ ses.take L → (BitCodec.encode x).length ≤ ptCap)
    (hPtIk : ∀ ρ ik, P ρ → Qik ρ ik → (BitCodec.encode ik).length ≤ ptCap) :
    SOK P (cpaFsE (sessionsIdxOfE L sesE ikE))
      (fun _ _ => True) (Bses + Bik + L * bPtEq) := by
  let argT : FsT := .prod (.list (.base CKASort.i)) (.base CKASort.i)
  let Γ1 : List (FsT) := argT :: Γ
  let P1 : FCtx Γ1 → Prop :=
    fun ρ1 => P (envTl ρ1) ∧ Qses (envTl ρ1) (envHd ρ1).1 ∧ Qik (envTl ρ1) (envHd ρ1).2
  let ElemOK : FCtx Γ1 → Pt → Prop :=
    fun ρ1 x => x ∈ (envHd ρ1).1.take L
  let Inv : FCtx Γ1 → ℕ → ℕ → Prop :=
    fun _ j acc => acc ≤ j
  let Γf : List (FsT) := .base CKASort.i :: .nat :: Γ1
  have hStep : ∀ j < L,
      SOK
        (fun ρ' : FCtx Γf =>
          P1 (envTl (envTl ρ')) ∧ ElemOK (envTl (envTl ρ')) (envHd ρ') ∧
            Inv (envTl (envTl ρ')) j (envHd (envTl ρ')))
        (cpaFsE (.ite (.op (O := OO) CKAOp.eqI
          (.pair (.var .zero) (.snd (.var (.succ (.succ .zero))))))
          (.nat 0) (.add (.var (.succ .zero)) (.nat 1))))
        (fun ρ' y => Inv (envTl (envTl ρ')) (j + 1) y) bPtEq := by
    intro j hj
    let Pf : FCtx Γf → Prop :=
      fun ρ' => P1 (envTl (envTl ρ')) ∧ ElemOK (envTl (envTl ρ')) (envHd ρ') ∧
        Inv (envTl (envTl ρ')) j (envHd (envTl ρ'))
    have hcond : SOK Pf
        (cpaFsE (.op (O := OO) CKAOp.eqI
          (.pair (.var .zero) (.snd (.var (.succ (.succ .zero)))))))
        (fun _ _ => True) bPtEq :=
      (cpaFsE_op (Q := fun _ _ => True) CKAOp.eqI (.pair (.var .zero) (.snd (.var (.succ (.succ .zero)))))
        (liftReE_pair_eq (liftReE_v0 Pf) (liftReE_snd_eq (liftReE_v2 Pf)))
        (eqPtMacro_sessOK hPtEq)
        (fun ρ' _ ⟨⟨hP, hses', hik'⟩, hx, _⟩ heq => by
          subst heq
          exact ⟨hPtSes _ _ _ hP hses' hx, hPtIk _ _ hP hik'⟩)
        (fun _ _ _ _ _ _ => trivial)).conseq (fun _ h => h) (fun _ _ _ _ => trivial)
        (Nat.zero_add bPtEq).le
    exact (liftReE_ite_u hcond
      ((liftReE_nat Pf 0 fits_zero).conseq (fun _ h => h)
        (fun _ y _ hy => by subst hy; exact Nat.zero_le _) le_rfl)
      ((liftReE_add_eq (liftReE_v1 Pf) (liftReE_nat Pf 1 (fits_one hw0))
        (fun ρ' ⟨_, _, hacc⟩ => lt_of_le_of_lt (by omega) hL)).conseq
        (fun _ h => h) (fun ρ' y ⟨_, _, hacc⟩ hy => by subst hy; exact Nat.add_le_add_right hacc 1)
        le_rfl)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hFold := liftReE_foldrB (a := PtT) (u := .nat) L hL hL1 ElemOK Inv
    ((liftReE_fst_eq (liftReE_v0 P1)).conseq (fun _ h => h)
      (fun _ xs _ hxs x hx => by rw [hxs] at hx; exact hx) le_rfl)
    ((liftReE_nat P1 0 fits_zero).conseq (fun _ h => h)
      (fun _ z _ hz => by subst hz; exact le_rfl) le_rfl)
    hStep
  exact (liftReE_letE (Qb := fun _ _ => True) (liftReE_pair hses hik)
    (hFold.conseq (fun _ h => ⟨h.1, h.2.1, h.2.2⟩) (fun _ _ _ _ => trivial) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

/-- **`isExtE L j`**: `cost ≤ Bh + Bik + 2 * L * bPtEq`; `sessions` grows by `≤ 1`, all other
`FSState` components unchanged. -/
theorem isExtE_sessOK (L j : ℕ) (hL : Fits w L) (hL1 : Fits w (L + 1)) (hj : Fits w j)
    {ptCap bPtEq : ℕ}
    (hPtEq : PtEqH ptCap ptCap bPtEq)
    {Γ : List (FsT)}
    {P : FCtx Γ → Prop}
    {hE : Expr OO Γ (FsHsSrcTy ℓ Pt)} {ikE : Expr OO Γ (.base CKASort.i)}
    {Qh : FCtx Γ → FsHs ℓ Pt → Prop}
    {Qik : FCtx Γ → Pt → Prop}
    {Bh Bik : ℕ}
    (hh : SOK P (cpaFsE hE) Qh Bh)
    (hik : SOK P (cpaFsE ikE) Qik Bik)
    (hPtSes : ∀ ρ h x, P ρ → Qh ρ h → x ∈ h.2.2.1 → (BitCodec.encode x).length ≤ ptCap)
    (hPtIk : ∀ ρ ik, P ρ → Qik ρ ik → (BitCodec.encode ik).length ≤ ptCap)
    (hSesFit : ∀ ρ h, P ρ → Qh ρ h → Fits w (h.2.2.1.length + 1)) :
    SOK P (cpaFsE (isExtE L j hE ikE))
      (fun ρ (y : Bool × FsHs ℓ Pt) => ∃ h ik, Qh ρ h ∧ Qik ρ ik ∧
        y.2.1 = h.1 ∧ y.2.2.1 = h.2.1 ∧
        y.2.2.2.1.length ≤ h.2.2.1.length + 1 ∧
        (∀ x ∈ y.2.2.2.1, x = ik ∨ x ∈ h.2.2.1) ∧
        y.2.2.2.2 = h.2.2.2)
      (Bh + Bik + 2 * (L * bPtEq)) := by
  let argT : FsT := .prod (FsHsSrcTy ℓ Pt) (.base CKASort.i)
  let Γ1 : List (FsT) := argT :: Γ
  let P1 : FCtx Γ1 → Prop :=
    fun ρ1 => P (envTl ρ1) ∧ Qh (envTl ρ1) (envHd ρ1).1 ∧ Qik (envTl ρ1) (envHd ρ1).2
  let Qout : FCtx Γ → Bool × FsHs ℓ Pt → Prop :=
    fun ρ y => ∃ h ik, Qh ρ h ∧ Qik ρ ik ∧
      y.2.1 = h.1 ∧ y.2.2.1 = h.2.1 ∧
      y.2.2.2.1.length ≤ h.2.2.1.length + 1 ∧
      (∀ x ∈ y.2.2.2.1, x = ik ∨ x ∈ h.2.2.1) ∧
      y.2.2.2.2 = h.2.2.2
  have hMem := sessionsMemE_sessOK (A := A) (Wd := Wd) L hL hL1 hPtEq
    (sesE := (fsHsSessions (.fst (.var .zero)) : Expr OO Γ1 (.list (.base CKASort.i))))
    (ikE := (.snd (.var .zero) : Expr OO Γ1 (.base CKASort.i)))
    (liftReE_fst_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_fst_eq (liftReE_v0 P1)))))
    (liftReE_snd_eq (liftReE_v0 P1))
    (fun ρ1 ses x ⟨hP, hh', _⟩ hses hx => by
      subst hses; exact hPtSes _ _ x hP hh' (List.mem_of_mem_take hx))
    (fun ρ1 ik ⟨hP, _, hik'⟩ hikEq => by subst hikEq; exact hPtIk _ _ hP hik')
  have hIdx := sessionsIdxOfE_sessOK (A := A) (Wd := Wd) L hL hL1 hPtEq
    (sesE := (fsHsSessions (.fst (.var .zero)) : Expr OO Γ1 (.list (.base CKASort.i))))
    (ikE := (.snd (.var .zero) : Expr OO Γ1 (.base CKASort.i)))
    (liftReE_fst_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_fst_eq (liftReE_v0 P1)))))
    (liftReE_snd_eq (liftReE_v0 P1))
    (fun ρ1 ses x ⟨hP, hh', _⟩ hses hx => by
      subst hses; exact hPtSes _ _ x hP hh' (List.mem_of_mem_take hx))
    (fun ρ1 ik ⟨hP, _, hik'⟩ hikEq => by subst hikEq; exact hPtIk _ _ hP hik')
  have hThen : SOK P1
      (cpaFsE (.pair (.eqN (sessionsIdxOfE L (fsHsSessions (.fst (.var .zero))) (.snd (.var .zero)))
        (.nat j)) (.fst (.var .zero))))
      (fun ρ1 y => Qout (envTl ρ1) y) (L * bPtEq) :=
    (liftReE_pair (liftReE_eqN hIdx (liftReE_nat P1 j hj))
      (liftReE_fst_eq (liftReE_v0 P1))).conseq
      (fun _ h => h)
      (fun ρ1 ⟨b, h'⟩ ⟨_, hh', hik'⟩ ⟨_, hhEq⟩ => by
        dsimp only at hhEq; subst hhEq
        exact ⟨_, _, hh', hik', rfl, rfl, Nat.le_succ _, fun x hx => Or.inr hx, rfl⟩)
      (by omega)
  have hElse : SOK P1
      (cpaFsE (.pair (.eqN (sessionsLenE L (fsHsSessions (.fst (.var .zero)))) (.nat j))
        (fsHsSetSessions (.fst (.var .zero))
          (sessionsAppendOneE L (fsHsSessions (.fst (.var .zero))) (.snd (.var .zero))))))
      (fun ρ1 y => Qout (envTl ρ1) y) (L * bPtEq) := by
    refine (cpaFsE_noOp _ (by rfl) ?_ ?_).conseq (fun _ h => h) (fun _ _ _ h => h)
      (Nat.zero_le _)
    · intro ρ1 ⟨hP, hh', _⟩ _
      rcases ρ1 with _ | ⟨⟨⟨c, tbl, ses, tr, cnt, sc, ex⟩, ik⟩, _⟩
      have hfit1 : Fits w (ses.length + 1) := hSesFit _ _ hP hh'
      have hlenFold : ∀ (idx : ℕ) (x : Pt), (ses.take L)[idx]? = some x →
          Fits w ((((ses.take L).drop (idx + 1)).foldr (fun _ acc => acc + 1) 0) + 1) := by
        intro idx x hget
        have hlt : idx < (ses.take L).length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
          cases hget
        have hdlen : ((ses.take L).drop (idx + 1)).foldr (fun _ acc => acc + 1) 0 =
            ((ses.take L).drop (idx + 1)).length := by
          generalize ((ses.take L).drop (idx + 1)) = ds
          induction ds with
          | nil => rfl
          | cons _ tl ih => simp only [List.foldr_cons, List.length_cons, ih]
        rw [hdlen, List.length_drop]
        have htk : (ses.take L).length ≤ L := List.length_take_le L ses
        exact lt_of_le_of_lt (by omega) hL
      have happFold : ∀ (idx : ℕ) (x : Pt), (ses.take L)[idx]? = some x →
          Fits w ((((ses.take L).drop (idx + 1)).foldr List.cons [ik]).length + 1) := by
        intro idx x hget
        have hlt : idx < (ses.take L).length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
          cases hget
        have h1 := (foldr_cons_len_mem ik ((ses.take L).drop (idx + 1))).1
        rw [h1, List.length_drop]
        have htk : (ses.take L).length ≤ ses.length := List.length_take_le' L ses
        exact lt_of_le_of_lt (by omega) hfit1
      exact ⟨⟨⟨hL, trivial, fits_zero, fun idx x hg => ⟨trivial, fits_one hw0, hlenFold idx x hg⟩⟩, hj⟩,
        trivial, trivial,
        ⟨hL, trivial, ⟨trivial, trivial, fits_one hw0⟩, fun idx x hg => ⟨trivial, trivial, happFold idx x hg⟩⟩,
        trivial, trivial, trivial, trivial⟩
    · intro ρ1 ⟨_, hh', hik'⟩ _
      rcases ρ1 with _ | ⟨⟨⟨c, tbl, ses, tr, cnt, sc, ex⟩, ik⟩, _⟩
      have hcons := foldr_cons_len_mem ik (ses.take L)
      have htk : (ses.take L).length ≤ ses.length := List.length_take_le' L ses
      refine ⟨_, _, hh', hik', rfl, rfl, ?_, ?_, rfl⟩
      · change ((ses.take L).foldr List.cons [ik]).length ≤ ses.length + 1
        rw [hcons.1]; omega
      · intro x hx
        rcases hcons.2 x hx with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (List.mem_of_mem_take hmem)
  exact (liftReE_letE (liftReE_pair hh hik)
    ((liftReE_ite_u hMem hThen hElse).conseq
      (fun _ h => ⟨h.1, h.2.1, h.2.2⟩) (fun _ _ _ h => h) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- **`extOfE L j`**: `sid = none` returns `(false, h)` directly; `sid = some ik` delegates to `isExtE`. -/
theorem extOfE_sessOK (L j : ℕ) (hL : Fits w L) (hL1 : Fits w (L + 1)) (hj : Fits w j)
    {ptCap bPtEq : ℕ}
    (hPtEq : PtEqH ptCap ptCap bPtEq)
    {Γ : List (FsT)}
    {P : FCtx Γ → Prop}
    {hE : Expr OO Γ (FsHsSrcTy ℓ Pt)} {sidE : Expr OO Γ (.opt (.base CKASort.i))}
    {Qh : FCtx Γ → FsHs ℓ Pt → Prop}
    {Qsid : FCtx Γ → Option Pt → Prop}
    {Bh Bsid : ℕ}
    (hh : SOK P (cpaFsE hE) Qh Bh)
    (hsid : SOK P (cpaFsE sidE) Qsid Bsid)
    (hPtSes : ∀ ρ h x, P ρ → Qh ρ h → x ∈ h.2.2.1 → (BitCodec.encode x).length ≤ ptCap)
    (hPtSid : ∀ ρ ik, P ρ → Qsid ρ (some ik) → (BitCodec.encode ik).length ≤ ptCap)
    (hSesFit : ∀ ρ h, P ρ → Qh ρ h → Fits w (h.2.2.1.length + 1)) :
    SOK P (cpaFsE (extOfE L j hE sidE))
      (fun ρ (y : Bool × FsHs ℓ Pt) => ∃ h sid, Qh ρ h ∧ Qsid ρ sid ∧
        (sid = none → y = (false, h)) ∧
        y.2.1 = h.1 ∧ y.2.2.1 = h.2.1 ∧
        y.2.2.2.1.length ≤ h.2.2.1.length + 1 ∧
        (∀ x ∈ y.2.2.2.1, (∃ ik, sid = some ik ∧ x = ik) ∨ x ∈ h.2.2.1) ∧
        y.2.2.2.2 = h.2.2.2)
      (Bh + Bsid + 2 * (L * bPtEq)) := by
  let argT : FsT := .prod (FsHsSrcTy ℓ Pt) (.opt (.base CKASort.i))
  let Γ1 : List (FsT) := argT :: Γ
  let P1 : FCtx Γ1 → Prop :=
    fun ρ1 => P (envTl ρ1) ∧ Qh (envTl ρ1) (envHd ρ1).1 ∧ Qsid (envTl ρ1) (envHd ρ1).2
  let Qout : FCtx Γ → Bool × FsHs ℓ Pt → Prop :=
    fun ρ y => ∃ h sid, Qh ρ h ∧ Qsid ρ sid ∧
      (sid = none → y = (false, h)) ∧
      y.2.1 = h.1 ∧ y.2.2.1 = h.2.1 ∧
      y.2.2.2.1.length ≤ h.2.2.1.length + 1 ∧
      (∀ x ∈ y.2.2.2.1, (∃ ik, sid = some ik ∧ x = ik) ∨ x ∈ h.2.2.1) ∧
      y.2.2.2.2 = h.2.2.2
  have hNone : SOK
      (fun ρ1 : FCtx Γ1 =>
        P1 ρ1 ∧ none = (envHd ρ1).2)
      (cpaFsE (.pair (.bool false) (.fst (.var .zero))))
      (fun ρ1 y => Qout (envTl ρ1) y) (2 * (L * bPtEq)) :=
    (liftReE_pair_eq (liftReE_bool _ false) (liftReE_fst_eq (liftReE_v0 _))).conseq
      (fun _ h => h)
      (fun ρ1 y ⟨⟨_, hh', hsid'⟩, hnone⟩ hy => by
        subst hy
        exact ⟨_, none, hh', by rw [hnone]; exact hsid', fun _ => rfl, rfl, rfl,
          Nat.le_succ _, fun x hx => Or.inr hx, rfl⟩)
      (Nat.zero_le _)
  let P2 : FCtx ((.base CKASort.i :: Γ1)) → Prop :=
    fun ρ2 => P1 (envTl ρ2) ∧ (envHd (envTl ρ2)).2 = some (envHd ρ2)
  have hSome : SOK P2
      (cpaFsE (isExtE L j (.fst (.var (.succ .zero))) (.var .zero)))
      (fun ρ2 y => Qout (envTl (envTl ρ2)) y) (2 * (L * bPtEq)) :=
    (isExtE_sessOK (A := A) (Wd := Wd) L j hL hL1 hj hPtEq
      (hE := (.fst (.var (.succ .zero)) : Expr OO (.base CKASort.i :: Γ1) (FsHsSrcTy ℓ Pt)))
      (ikE := (.var .zero : Expr OO (.base CKASort.i :: Γ1) (.base CKASort.i)))
      (liftReE_fst_eq (liftReE_v1 P2))
      (liftReE_v0 P2)
      (fun ρ2 h x ⟨⟨hP, hh', _⟩, _⟩ hhEq hx => by subst hhEq; exact hPtSes _ _ x hP hh' hx)
      (fun ρ2 ik ⟨⟨hP, _, hsid'⟩, hsome⟩ hikEq => by
        subst hikEq; exact hPtSid _ _ hP (hsome ▸ hsid'))
      (fun ρ2 h ⟨⟨hP, hh', _⟩, _⟩ hhEq => by subst hhEq; exact hSesFit _ _ hP hh')).conseq
      (fun _ h => h)
      (fun ρ2 y ⟨⟨_, hh', hsid'⟩, hsome⟩ ⟨h, ik, hhEq, hikEq, hc, ht, hsl, hsm, hr⟩ => by
        subst hhEq hikEq
        refine ⟨_, some (envHd ρ2), hh', (by rw [← hsome]; exact hsid'), (fun hno => by cases hno), hc, ht, hsl, ?_, hr⟩
        intro x hx
        rcases hsm x hx with rfl | hm
        · exact Or.inl ⟨_, rfl, rfl⟩
        · exact Or.inr hm)
      (by omega)
  have hCase := liftReE_caseOpt (a := PtT)
    (t := .prod .bool (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (FsHsSrcTy ℓ Pt)))
    (Qa := fun (ρ1 : FCtx Γ1) (ik : Pt) =>
      (envHd ρ1).2 = some ik)
    (Q := fun (ρ1 : FCtx Γ1) y => Qout (envTl ρ1) y)
    (liftReE_snd_eq (liftReE_v0 P1))
    (fun _ _ _ h => h.symm)
    hNone hSome
  exact (liftReE_letE (liftReE_pair hh hsid)
    (hCase.conseq (fun _ h => ⟨h.1, h.2.1, h.2.2⟩) (fun _ _ _ h => h) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-! ## §2. `hooksFSC` Certificates (`rootFSC`, `fsStartSendC`, `fsStartRecvC`, `fsFsSendC`,
  `fsFsRecvC`, `fsCommitC`, `fsRevealC`) -/

/-- Closed tight `max` budget for the 4 post-arg branches of `rootFSC`. -/
@[expose] def fsRootBranchBudget (L Bup Bsi Bsk bPtEq : ℕ) : ℕ :=
  max (2 * Bup) (max (Bsi + Bsk + Bup) (max (L * bPtEq + Bsk + Bup) (Bsi + 2 * Bup)))


/-- **`rootFSC L mo`**: tracks `sid = some s → t = mo.tStar ∧ |encode s| ≤ ptCap`, `table` growth `≤ 1`,
and all other `FSState` fields unchanged. -/
theorem rootFSC_sessOK (L : ℕ) (mo : Mode)
    (hL : Fits w L) (hL1 : Fits w (L + 1)) (htStar : Fits w mo.tStar) (htH : Fits w mo.tH)
    {ptCap bPtEq Bup Bsi Bsk : ℕ}
    (hPtEq : PtEqH ptCap ptCap bPtEq)
    (hup : SOK
      (fun ρ : Env [.prod BV256 PtT, .prod IdKey IdKey] =>
        (BitCodec.encode (envHd ρ).2).length ≤ ptCap)
      (liftFsE ((MB).opMacro CKAOp.prngUp))
      (fun _ _ => True) Bup)
    (hsi : SOK (fun _ => True)
      (liftFsC ((MB).sampMacro CKASamp.i))
      (fun _ (ir : Pt) => (BitCodec.encode ir).length ≤ ptCap) Bsi)
    (hsk : SOK (fun _ => True)
      (liftFsC ((MB).sampMacro CKASamp.k))
      (fun _ _ => True) Bsk)
    {Γ : List (FsT)}
    {P : FCtx Γ → Prop}
    {hE : Expr OO Γ (FsHsSrcTy ℓ Pt)} {tE : Expr OO Γ .nat}
    {ikE : Expr OO Γ (.base CKASort.i)} {σE : Expr OO Γ (.base CKASort.sig)}
    {Qh : FCtx Γ → FsHs ℓ Pt → Prop}
    {Qt : FCtx Γ → ℕ → Prop}
    {Qik : FCtx Γ → Pt → Prop}
    {Bh Bt Bik Bσ : ℕ}
    (hh : SOK P (cpaFsE hE) Qh Bh)
    (ht : SOK P (cpaFsE tE) Qt Bt)
    (hik : SOK P (cpaFsE ikE) Qik Bik)
    (hσ : SOK P (cpaFsE σE) (fun _ _ => True) Bσ)
    (hPtTbl : ∀ ρ h e, P ρ → Qh ρ h → e ∈ h.2.1 → (BitCodec.encode e.1).length ≤ ptCap)
    (hPtIk : ∀ ρ ik, P ρ → Qik ρ ik → (BitCodec.encode ik).length ≤ ptCap)
    (hTblFit : ∀ ρ h, P ρ → Qh ρ h → Fits w (h.2.1.length + 1)) :
    SOK P (cpaFsC (rootFSC L mo hE tE ikE σE))
      (fun ρ (y : (BitVec 256 × BitVec 256 × Option Pt) × FsHs ℓ Pt) => ∃ h t ik, Qh ρ h ∧ Qt ρ t ∧ Qik ρ ik ∧
        (∀ s, y.1.2.2 = some s → t = mo.tStar ∧ (BitCodec.encode s).length ≤ ptCap) ∧
        y.2.1 = h.1 ∧
        y.2.2.1.length ≤ h.2.1.length + 1 ∧
        (∀ e ∈ y.2.2.1, ((BitCodec.encode e.1).length ≤ ptCap)) ∧
        y.2.2.2 = h.2.2)
      (Bh + Bt + Bik + Bσ + fsRootBranchBudget L Bup Bsi Bsk bPtEq) := by
  dsimp only [rootFSC]
  apply sok_le
  · cpa_bind_a (fun ρ (v : FsHs ℓ Pt × ℕ × Pt × BitVec 256) =>
      Qh ρ v.1 ∧ Qt ρ v.2.1 ∧ Qik ρ v.2.2.1)
    · cpa_ret
      exact sok_post (liftReE_pair hh (liftReE_pair ht (liftReE_pair hik hσ)))
        (fun _ _ _ ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩)
    · cpa_ite_u
      · exact sok_post (liftReE_lt (liftReE_nat _ mo.tStar htStar)
          (liftReE_fst (liftReE_snd (liftReE_v0 _)))) (fun _ _ _ _ => trivial)
      · cpa_ret; name_P Pcur
        have hpIk := cpaFsE_op (P := Pcur) (Q := fun _ _ => True) CKAOp.prngUp _
          (cpaFsE_pair_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_v0 _))))
            (cpaFsE_fst_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_v0 _)))))
          hup (fun _ _ ⟨hP, _, _, hik'⟩ hx => by subst hx; exact hPtIk _ _ hP hik')
          (fun _ _ _ _ _ _ => trivial)
        refine sok_post (liftReE_pair (liftReE_pair (liftReE_fst hpIk)
            (liftReE_pair (liftReE_snd hpIk) (liftReE_none (t := PtT) _)))
            (liftReE_fst_eq (liftReE_v0 _))) ?_
        rintro ρ1 ⟨⟨_, _, sid⟩, h'⟩ ⟨hP, hh', ht', hik'⟩ ⟨⟨_, _, hsid⟩, hhEq⟩
        dsimp only at hsid hhEq; subst hsid hhEq
        exact ⟨_, _, _, hh', ht', hik', (fun _ hs => by cases hs), rfl, Nat.le_succ _,
          fun e he => hPtTbl _ _ e hP hh' he, rfl⟩
      · cpa_ite_a (fun ρ1 b => b = true → (envHd ρ1).2.1 = mo.tStar)
        · exact sok_post (liftReE_eqN_eq (liftReE_fst_eq (liftReE_snd_eq (liftReE_v0 _)))
            (liftReE_nat _ mo.tStar htStar))
            (fun _ _ _ heq hb => by subst heq; exact of_decide_eq_true hb)
        · cpa_ite_u
          · exact sok_post (liftReE_and (liftReE_bool _ mo.tL.isSome)
              (liftReE_eqN (liftReE_fst (liftReE_snd (liftReE_v0 _))) (liftReE_nat _ mo.tH htH)))
              (fun _ _ _ _ => trivial)
          · cpa_bind_a (fun _ (ir : Pt) => (BitCodec.encode ir).length ≤ ptCap)
            · exact cpaFsC_sample CKASamp.i (.unit : Expr OO _ .unit) (cpaFsE_unit _) hsi (fun _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
            · cpa_bind_a (fun _ (_ : BitVec 256) => True)
              · cpa_sample_triv hsk; exact liftReE_unit _
              · cpa_ret; name_P Pcur
                have hpIr := cpaFsE_op (P := Pcur) (Q := fun _ _ => True) CKAOp.prngUp _
                  (cpaFsE_pair_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_v2 _))))
                    (cpaFsE_v1 _))
                  hup (fun _ _ ⟨⟨_, hir⟩, _⟩ hx => by subst hx; exact hir) (fun _ _ _ _ _ _ => trivial)
                refine sok_post (liftReE_pair (liftReE_pair (liftReE_fst hpIr)
                    (liftReE_pair (liftReE_v0 _) (liftReE_some_eq (liftReE_v1 _))))
                    (liftReE_fst_eq (liftReE_v2 _))) ?_
                rintro ρ3 ⟨⟨_, _, sid⟩, h'⟩ ⟨⟨⟨⟨hP, hh', ht', hik'⟩, hts⟩, hir⟩, _⟩ ⟨⟨_, _, hsid⟩, hhEq⟩
                dsimp only at hsid hhEq; subst hhEq
                refine ⟨_, _, _, hh', ht', hik', fun s hs => ?_, rfl, Nat.le_succ _,
                  fun e he => hPtTbl _ _ e hP hh' he, rfl⟩
                rw [hsid] at hs; injection hs with hs; subst hs; exact ⟨hts rfl, hir⟩
          · cpa_bind_a (fun ρ1 (y : BitVec 256 × FsHs ℓ Pt) => ∃ h ik, h = (envHd ρ1).1 ∧ ik = (envHd ρ1).2.2.1 ∧
              (y.2 = h ∨ y.2 = (h.1, (ik, y.1) :: h.2.1, h.2.2)))
            · exact lookupFC_sessOK L hL hL1 hPtEq hsk
                (liftReE_fst_eq (liftReE_v0 _))
                (liftReE_fst_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_v0 _))))
                (fun _ _ e ⟨⟨hP, hh', _, _⟩, _⟩ hhEq he => by subst hhEq; exact hPtTbl _ _ e hP hh' he)
                (fun _ _ ⟨⟨hP, _, _, hik'⟩, _⟩ hikEq => by subst hikEq; exact hPtIk _ _ hP hik')
                (fun _ _ ⟨⟨hP, hh', _, _⟩, _⟩ hhEq => by subst hhEq; exact hTblFit _ _ hP hh')
            · cpa_ret; name_P Pcur
              have hpIk' := cpaFsE_op (P := Pcur) (Q := fun _ _ => True) CKAOp.prngUp _
                (cpaFsE_pair_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_v1 _))))
                  (cpaFsE_fst_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_v1 _)))))
                hup (fun _ _ ⟨⟨⟨hP, _, _, hik'⟩, _⟩, _⟩ hx => by subst hx; exact hPtIk _ _ hP hik')
                (fun _ _ _ _ _ _ => trivial)
              refine sok_post (liftReE_pair (liftReE_pair (liftReE_fst hpIk')
                  (liftReE_pair (liftReE_fst_eq (liftReE_v0 _))
                    (liftReE_some_eq (liftReE_fst_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_v1 _)))))))
                  (liftReE_snd_eq (liftReE_v0 _))) ?_
              rintro ρ2 ⟨⟨_, _, sid⟩, h'⟩ ⟨⟨⟨hP, hh', ht', hik'⟩, hts⟩, h0, ik0, hh0, hik0, hor⟩ ⟨⟨_, _, hsid⟩, hhEq⟩
              dsimp only at hsid hhEq; subst hh0 hik0 hhEq
              have hikPt := hPtIk _ _ hP hik'
              refine ⟨_, _, _, hh', ht', hik', fun s hs => ?_, ?_, ?_, ?_, ?_⟩
              · rw [hsid] at hs; injection hs with hs; subst hs; exact ⟨hts rfl, hikPt⟩
              · rcases hor with hEq | hEq <;> rw [hEq]
              · rcases hor with hEq | hEq <;> rw [hEq]
                · exact Nat.le_succ _
                · exact le_rfl
              · intro e he; rcases hor with hEq | hEq <;> rw [hEq] at he
                · exact hPtTbl _ _ e hP hh' he
                · rcases List.mem_cons.mp he with rfl | he'
                  · exact hikPt
                  · exact hPtTbl _ _ e hP hh' he'
              · rcases hor with hEq | hEq <;> rw [hEq]
        · cpa_ite_u
          · exact sok_post (liftReE_and (liftReE_bool _ mo.tL.isSome)
              (liftReE_eqN (liftReE_fst (liftReE_snd (liftReE_v0 _))) (liftReE_nat _ mo.tH htH)))
              (fun _ _ _ _ => trivial)
          · cpa_bind_a (fun _ (ir : Pt) => (BitCodec.encode ir).length ≤ ptCap)
            · exact cpaFsC_sample CKASamp.i (.unit : Expr OO _ .unit) (cpaFsE_unit _) hsi (fun _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
            · cpa_ret; name_P Pcur
              have hpIr := cpaFsE_op (P := Pcur) (Q := fun _ _ => True) CKAOp.prngUp _
                (cpaFsE_pair_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_v1 _)))) (cpaFsE_v0 _))
                hup (fun _ _ ⟨_, hir⟩ hx => by subst hx; exact hir) (fun _ _ _ _ _ _ => trivial)
              refine sok_post (liftReE_pair (liftReE_pair (liftReE_fst hpIr)
                  (liftReE_pair (liftReE_snd hpIr) (liftReE_none (t := PtT) _)))
                  (liftReE_fst_eq (liftReE_v1 _))) ?_
              rintro ρ2 ⟨⟨_, _, sid⟩, h'⟩ ⟨⟨⟨hP, hh', ht', hik'⟩, _⟩, _⟩ ⟨⟨_, _, hsid⟩, hhEq⟩
              dsimp only at hsid hhEq; subst hsid hhEq
              exact ⟨_, _, _, hh', ht', hik', (fun _ hs => by cases hs), rfl, Nat.le_succ _,
                fun e he => hPtTbl _ _ e hP hh' he, rfl⟩
          · cpa_ret; name_P Pcur
            have hpIk := cpaFsE_op (P := Pcur) (Q := fun _ _ => True) CKAOp.prngUp _
              (cpaFsE_pair_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_v0 _))))
                (cpaFsE_fst_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_v0 _)))))
              hup (fun _ _ ⟨⟨hP, _, _, hik'⟩, _⟩ hx => by subst hx; exact hPtIk _ _ hP hik')
              (fun _ _ _ _ _ _ => trivial)
            refine sok_post (liftReE_pair (liftReE_pair (liftReE_fst hpIk)
                (liftReE_pair (liftReE_snd hpIk) (liftReE_none (t := PtT) _)))
                (liftReE_fst_eq (liftReE_v0 _))) ?_
            rintro ρ1 ⟨⟨_, _, sid⟩, h'⟩ ⟨⟨hP, hh', ht', hik'⟩, _⟩ ⟨⟨_, _, hsid⟩, hhEq⟩
            dsimp only at hsid hhEq; subst hsid hhEq
            exact ⟨_, _, _, hh', ht', hik', (fun _ hs => by cases hs), rfl, Nat.le_succ _,
              fun e he => hPtTbl _ _ e hP hh' he, rfl⟩
  · dsimp only [fsRootBranchBudget]; omega

/-- Standalone `SessOK` helper for `fsHsSetCache hE cE` avoiding deep nested `liftReE_pair` chains. -/
private theorem fsHsSetCache_sessOK
    {Γ : List (FsT)}
    {P : FCtx Γ → Prop}
    {hE : Expr OO Γ (FsHsSrcTy ℓ Pt)}
    {Qh : FCtx Γ → FsHs ℓ Pt → Prop}
    {Bh : ℕ}
    (hh : SOK P (cpaFsE hE) Qh Bh)
    {cE : Expr OO Γ (.tbl (.opt (.prod (.base CKASort.t) (.prod (.base CKASort.sig) (.prod (.base CKASort.k) .bool)))))}
    {Qc : FCtx Γ →
      (ℕ → Option (Pt × BitVec 256 × BitVec 256 × Bool)) → Prop}
    {Bc : ℕ}
    (hc : SOK P (cpaFsE cE) Qc Bc) :
    SOK P (cpaFsE (fsHsSetCache hE cE))
      (fun ρ (h' : FsHs ℓ Pt) =>
        Qc ρ h'.1 ∧
        (∃ h2, Qh ρ h2 ∧ h'.2.1 = h2.2.1) ∧
        (∃ h2, Qh ρ h2 ∧ h'.2.2.1 = h2.2.2.1) ∧
        (∃ h2, Qh ρ h2 ∧ h'.2.2.2.1 = h2.2.2.2.1) ∧
        (∃ h2, Qh ρ h2 ∧ h'.2.2.2.2.1 = h2.2.2.2.2.1) ∧
        (∃ h2, Qh ρ h2 ∧ h'.2.2.2.2.2.2 = h2.2.2.2.2.2.2))
      (Bc + 6 * Bh) := by
  have h1 := (liftReE_fst (liftReE_snd hh)).conseq
    (Q' := fun ρ x => ∃ h2, Qh ρ h2 ∧ x = h2.2.1) (fun _ h => h)
    (fun _ _ _ ⟨_, ⟨h2, hh2, e1⟩, e2⟩ => ⟨h2, hh2, by rw [e2, e1]⟩) le_rfl
  have h2 := (liftReE_fst (liftReE_snd (liftReE_snd hh))).conseq
    (Q' := fun ρ x => ∃ h2, Qh ρ h2 ∧ x = h2.2.2.1) (fun _ h => h)
    (fun _ _ _ ⟨_, ⟨_, ⟨h2, hh2, e1⟩, e2⟩, e3⟩ => ⟨h2, hh2, by rw [e3, e2, e1]⟩) le_rfl
  have h3 := (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd hh)))).conseq
    (Q' := fun ρ x => ∃ h2, Qh ρ h2 ∧ x = h2.2.2.2.1) (fun _ h => h)
    (fun _ _ _ ⟨_, ⟨_, ⟨_, ⟨h2, hh2, e1⟩, e2⟩, e3⟩, e4⟩ => ⟨h2, hh2, by rw [e4, e3, e2, e1]⟩) le_rfl
  have h4 := (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd hh))))).conseq
    (Q' := fun ρ x => ∃ h2, Qh ρ h2 ∧ x = h2.2.2.2.2.1) (fun _ h => h)
    (fun _ _ _ ⟨_, ⟨_, ⟨_, ⟨_, ⟨h2, hh2, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩ => ⟨h2, hh2, by rw [e5, e4, e3, e2, e1]⟩) le_rfl
  have h5 := (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd hh)))))).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  have h6 := (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd hh)))))).conseq
    (Q' := fun ρ x => ∃ h2, Qh ρ h2 ∧ x = h2.2.2.2.2.2.2) (fun _ h => h)
    (fun _ _ _ ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨h2, hh2, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩ =>
      ⟨h2, hh2, by rw [e6, e5, e4, e3, e2, e1]⟩) le_rfl
  exact (liftReE_pair hc (liftReE_pair h1 (liftReE_pair h2 (liftReE_pair h3 (liftReE_pair h4 (liftReE_pair h5 h6)))))).conseq
    (fun _ h => h)
    (fun _ _ _ ⟨hc', ha, hb, hc0, hd, _, hf⟩ => ⟨hc', ha, hb, hc0, hd, hf⟩)
    (by omega)

private abbrev fsΓOk {Pt : Type} [BitCodec Pt] (ptCap : ℕ) (g : FsΓ Pt) : Prop :=
  match g with | .inl p => (BitCodec.encode p).length ≤ ptCap | .inr _ => True



set_option maxHeartbeats 800000 in
/-- **`fsStartSendC L mo j`**: preserves `FsHsInv` (`table`/`sessions` grow by `≤ 1`, `cache` records
`ext = true → t = mo.tStar`) and outputs `γ', tMsg, ssv` with `ssv` local sender index `0`. -/
theorem fsStartSendC_sessOK (L : ℕ) (mo : Mode) (j : ℕ)
    (hL : Fits w L) (hL1 : Fits w (L + 1)) (hj : Fits w j)
    (htStar : Fits w mo.tStar) (htH : Fits w mo.tH)
    {qep k trRawCap ptCap natCap crBits bPtEq BcSend Bup BfsInitS BsCc Bsi Bsk : ℕ}
    (hTblFit : Fits w (k + 2))
    (hPtEq : PtEqH ptCap ptCap bPtEq)
    (hcSend : SOK
      (fun ρ : Env [.prod ckaStT BV256, .prod IdKey IdKey] =>
        match (envHd ρ).1 with | .inl p => (BitCodec.encode p).length ≤ ptCap | .inr _ => True)
      (liftFsE ((MB).opMacro CKAOp.ckaSend))
      (fun _ (y : FsΓ Pt × Pt × Pt) => (match y.1 with | .inl p => (BitCodec.encode p).length ≤ ptCap | .inr _ => True) ∧
        (BitCodec.encode y.2.1).length ≤ ptCap ∧ (BitCodec.encode y.2.2).length ≤ ptCap)
      BcSend)
    (hup : SOK
      (fun ρ : Env [.prod BV256 PtT, .prod IdKey IdKey] =>
        (BitCodec.encode (envHd ρ).2).length ≤ ptCap)
      (liftFsE ((MB).opMacro CKAOp.prngUp))
      (fun _ _ => True) Bup)
    (hfsInitS : SOK (fun _ => True)
      (liftFsE ((MB).opMacro CKAOp.fsInitSender))
      (fun _ (ss : FsSS) => ss.2 = 0) BfsInitS)
    (hsCc : SOK (fun _ => True)
      (liftFsC ((MB).sampMacro CKASamp.ccoins))
      (fun _ _ => True) BsCc)
    (hsi : SOK (fun _ => True)
      (liftFsC ((MB).sampMacro CKASamp.i))
      (fun _ (ir : Pt) => (BitCodec.encode ir).length ≤ ptCap) Bsi)
    (hsk : SOK (fun _ => True)
      (liftFsC ((MB).sampMacro CKASamp.k))
      (fun _ _ => True) Bsk)
    {Γ : List (FsT)}
    {P : FCtx Γ → Prop}
    {hE : Expr OO Γ (FsHsSrcTy ℓ Pt)}
    {ctxE : Expr OO Γ (cGsTy (FsVpSrcTy ℓ Pt))}
    {pE : Expr OO Γ .bool} {tE : Expr OO Γ .nat}
    {γE : Expr OO Γ (.base CKASort.γ)} {σE : Expr OO Γ (.base CKASort.sig)}
    {rE : Expr OO Γ (.opt (.base CKASort.ccoins))}
    {Bh Bt Bγ Bσ Br : ℕ}
    (hh : SOK P (cpaFsE hE)
      (fun _ h => FsHsInv qep k mo.tStar trRawCap ptCap natCap B0 crBits h) Bh)
    (ht : SOK P (cpaFsE tE) (fun _ _ => True) Bt)
    (hγ : SOK P (cpaFsE γE)
      (fun _ (g : FsΓ Pt) => match g with | .inl p => (BitCodec.encode p).length ≤ ptCap | .inr _ => True) Bγ)
    (hσ : SOK P (cpaFsE σE) (fun _ _ => True) Bσ)
    (hr : SOK P (cpaFsE rE) (fun _ _ => True) Br) :
    SOK P (cpaFsC (fsStartSendC L mo j hE ctxE pE tE γE σE rE))
      (fun _ (y : Option (FsΓ Pt × Pt × BitVec 256 × Option FsSS) × FsHs ℓ Pt) =>
        FsHsInv qep (k + 1) mo.tStar trRawCap ptCap natCap B0 crBits y.2 ∧
        (∀ γ' tMsg σ' ssv, y.1 = some (γ', (tMsg, (σ', ssv))) →
          (match γ' with | .inl p => (BitCodec.encode p).length ≤ ptCap | .inr _ => True) ∧
          (BitCodec.encode tMsg).length ≤ ptCap ∧
          (∀ ss, ssv = some ss → ss.2 = 0)))
      (Bh + Bt + Bγ + Bσ + Br + BsCc + 4 * BcSend +
        fsRootBranchBudget L Bup Bsi Bsk bPtEq + 18 * (L * bPtEq) + BfsInitS) := by
  dsimp only [fsStartSendC]
  apply sok_le
  · cpa_bind_a (fun _ (v0 : FsHs ℓ Pt × ℕ × FsΓ Pt × BitVec 256 × Option (BitVec 256)) =>
      FsHsInv qep k mo.tStar trRawCap ptCap natCap B0 crBits v0.1 ∧ fsΓOk ptCap v0.2.2.1)
    · cpa_ret
      exact sok_post (liftReE_pair hh (liftReE_pair ht (liftReE_pair hγ (liftReE_pair hσ hr))))
        (fun _ v0 _ ⟨hh', _, hγ', _, _⟩ =>
          ⟨hh', by dsimp only [fsΓOk]; (rcases h : v0.2.2.1 with p | _ <;> simp only [h] at hγ' ⊢); exact hγ'⟩)
    · cpa_bind_a (fun _ (_ : BitVec 256) => True)
      · cpa_caseOpt_u
        · exact sok_post (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_v0 _)))))
            (fun _ _ _ _ => trivial)
        · cpa_sample_triv hsCc; exact liftReE_unit _
        · cpa_ret; exact sok_post (liftReE_v0 _) (fun _ _ _ _ => trivial)
      · cpa_bind_a (fun ρ2 (v2 : (BitVec 256 × BitVec 256 × Option Pt) × FsHs ℓ Pt) =>
          let h := (envHd (envTl ρ2)).1; let t := (envHd (envTl ρ2)).2.1
          (∀ s, v2.1.2.2 = some s → t = mo.tStar ∧ (BitCodec.encode s).length ≤ ptCap) ∧
          v2.2.1 = h.1 ∧ v2.2.2.1.length ≤ h.2.1.length + 1 ∧
          (∀ e ∈ v2.2.2.1, (BitCodec.encode e.1).length ≤ ptCap) ∧ v2.2.2.2 = h.2.2)
        · name_P Pcur
          have hcOut2 := cpaFsE_op (P := Pcur)
            (Q := fun _ (y : FsΓ Pt × Pt × Pt) => fsΓOk ptCap y.1 ∧
              (BitCodec.encode y.2.1).length ≤ ptCap ∧ (BitCodec.encode y.2.2).length ≤ ptCap)
            CKAOp.ckaSend _
            (cpaFsE_pair_eq (cpaFsE_fst_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_v1 _)))) (cpaFsE_v0 _))
            hcSend
            (fun ρ2 _ ⟨⟨_, _, hγ'⟩, _⟩ hx => by
              rw [hx]; dsimp only [fsΓOk] at hγ'
              rcases h : (envHd (envTl ρ2)).2.2.1 with p | _ <;> (simp only [h] at hγ' ⊢; exact hγ'))
            (fun _ _ y _ _ ⟨h1, h2, h3⟩ =>
              ⟨match y.1, h1 with | .inl _, h1 => h1 | .inr _, _ => trivial, h2, h3⟩)
          refine sok_post (rootFSC_sessOK L mo hL hL1 htStar htH hPtEq hup hsi hsk
            (liftReE_fst_eq (liftReE_v1 _))
            (liftReE_fst_eq (liftReE_snd_eq (liftReE_v1 _)))
            (sok_post (cpaFsE_snd (cpaFsE_snd hcOut2)) (fun _ _ _ ⟨_, ⟨_, hc, h1⟩, h2⟩ => h2 ▸ h1 ▸ hc.2.2))
            (sok_post (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd (liftReE_v1 _))))) (fun _ _ _ _ => trivial))
            (fun _ _ e ⟨⟨_, hh', _⟩, _⟩ hhEq he => by rw [hhEq] at he; exact hh'.2.2.1 e he)
            (fun _ _ _ h => h)
            (fun _ _ ⟨⟨_, hh', _⟩, _⟩ hhEq => by
              rw [hhEq]; exact lt_of_le_of_lt (Nat.add_le_add_right hh'.2.1 1) hTblFit)) ?_
          rintro ρ2 y _ ⟨h, t, _, hhEq, htEq, _, h1, h2, h3, h4, h5⟩
          subst hhEq htEq; exact ⟨h1, h2, h3, h4, h5⟩
        · cpa_ret; name_P Pcur
          have hcOut3 := cpaFsE_op (P := Pcur)
            (Q := fun _ (y : FsΓ Pt × Pt × Pt) =>
              (match y.1 with | .inl p => (BitCodec.encode p).length ≤ ptCap | .inr _ => True) ∧
              (BitCodec.encode y.2.1).length ≤ ptCap ∧ (BitCodec.encode y.2.2).length ≤ ptCap)
            CKAOp.ckaSend _
            (cpaFsE_pair_eq (cpaFsE_fst_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_v2 _)))) (cpaFsE_v1 _))
            hcSend
            (fun ρ3 _ ⟨⟨⟨_, _, hγ'⟩, _⟩, _⟩ hx => by
              rw [hx]; dsimp only [fsΓOk] at hγ'
              rcases h : (envHd (envTl (envTl ρ3))).2.2.1 with p | _ <;> (simp only [h] at hγ' ⊢; exact hγ'))
            (fun _ _ _ _ _ h => h)
          have hExt3 := extOfE_sessOK (A := A) (Wd := Wd) (idOf := idOf) (B0 := B0) (P := Pcur) L j hL hL1 hj hPtEq
            (cpaFsE_snd_eq (cpaFsE_v0 (idOf := idOf) (B0 := B0) Pcur))
            (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_fst_eq (cpaFsE_v0 (idOf := idOf) (B0 := B0) Pcur))))
            (fun ρ3 _ x ⟨⟨⟨_, hh0, _⟩, _⟩, _, _, _, _, hrest⟩ hh1Eq hx => by
              subst hh1Eq; rw [congrArg Prod.fst hrest] at hx; exact hh0.2.2.2.2.1 x hx)
            (fun _ ik ⟨_, hsid, _⟩ hikEq => (hsid ik hikEq.symm).2)
            (fun ρ3 _ ⟨⟨⟨_, hh0, _⟩, _⟩, _, _, _, _, hrest⟩ hh1Eq => by
              subst hh1Eq; rw [congrArg Prod.fst hrest]
              exact lt_of_le_of_lt (Nat.add_le_add_right hh0.2.2.2.1 1) hTblFit)
          have hExtFst : SOK Pcur _ (fun ρ3 b => (envHd ρ3).1.2.2 = none → b = false) _ :=
            sok_post (liftReE_fst hExt3) (fun ρ3 b _ ⟨_, ⟨_, _, _, hsid, hno, _⟩, hb⟩ hsidN => by
              subst hb; exact congrArg Prod.fst (hno (hsid.trans hsidN)))
          have hExtSnd : SOK Pcur (cpaFsE (.snd (extOfE L j (.snd (.var .zero)) (.snd (.snd (.fst (.var .zero)))))))
            (fun ρ3 (h2 : FsHs ℓ Pt) =>
              h2.1 = (envHd ρ3).2.1 ∧ h2.2.1 = (envHd ρ3).2.2.1 ∧
              h2.2.2.1.length ≤ (envHd ρ3).2.2.2.1.length + 1 ∧
              (∀ x ∈ h2.2.2.1, (BitCodec.encode x).length ≤ ptCap) ∧ h2.2.2.2 = (envHd ρ3).2.2.2.2) _ :=
            sok_post (liftReE_snd hExt3)
            (fun ρ3 h2 ⟨⟨⟨_, hh0, _⟩, _⟩, hsidPt, _, _, _, hrest⟩
                ⟨_, ⟨_, _, hh1, hsid, _, hc, ht, hsl, hsm, hr⟩, hh2⟩ => by
              subst hh1 hsid hh2
              refine ⟨hc, ht, hsl, fun x hx => ?_, hr⟩
              rcases hsm x hx with ⟨ik, hikEq, rfl⟩ | hx'
              · exact (hsidPt x hikEq).2
              · rw [congrArg Prod.fst hrest] at hx'; exact hh0.2.2.2.2.1 x hx')
          have hSsv3 : SOK Pcur (cpaFsE (.ite (.fst (extOfE L j (.snd (.var .zero)) (.snd (.snd (.fst (.var .zero))))))
              (.none : Expr OO _ (.opt (.base CKASort.ss)))
              (.some (.op (O := OO) CKAOp.fsInitSender (.fst (.snd (.fst (.var .zero))))))))
              (fun _ (ssv : Option FsSS) => ∀ ss, ssv = some ss → ss.2 = 0) (2 * (L * bPtEq) + BfsInitS) := by
            apply sok_le
            · cpa_iteE_u
              · exact sok_post hExtFst (fun _ _ _ _ => trivial)
              · exact sok_post (liftReE_none (t := fsSendStT) _) (fun _ _ _ hEq _ hss => by subst hEq; cases hss)
              · exact sok_post (liftReE_some (cpaFsE_op CKAOp.fsInitSender _
                  (cpaFsE_fst_eq (cpaFsE_snd_eq (cpaFsE_fst_eq (cpaFsE_v0 _))))
                  hfsInitS (fun _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)))
                  (fun _ _ _ ⟨_, h0, hEq⟩ _ hss => by subst hEq; injection hss with hss; subst hss; exact h0)
            · omega
          have hFstOut : SOK Pcur
              (cpaFsE (.some (.pair
                (.fst (.op (O := OO) CKAOp.ckaSend
                  (.pair (.fst (.snd (.snd (.var (.succ (.succ .zero)))))) (.var (.succ .zero)))))
                (.pair (.fst (.snd (.op (O := OO) CKAOp.ckaSend
                    (.pair (.fst (.snd (.snd (.var (.succ (.succ .zero)))))) (.var (.succ .zero))))))
                  (.pair (.fst (.fst (.var .zero)))
                    (.ite (.fst (extOfE L j (.snd (.var .zero)) (.snd (.snd (.fst (.var .zero))))))
                      (.none : Expr OO _ (.opt (.base CKASort.ss)))
                      (.some (.op (O := OO) CKAOp.fsInitSender (.fst (.snd (.fst (.var .zero))))))))))))
              (fun _ (o : Option (FsΓ Pt × Pt × BitVec 256 × Option FsSS)) =>
              ∀ γ0 t0 σ0 ssv0, o = some (γ0, (t0, (σ0, ssv0))) →
                (match γ0 with | .inl p => (BitCodec.encode p).length ≤ ptCap | .inr _ => True) ∧
                (BitCodec.encode t0).length ≤ ptCap ∧
                (∀ ss, ssv0 = some ss → ss.2 = 0)) _ :=
            sok_post (liftReE_some (liftReE_pair (liftReE_fst hcOut3)
              (liftReE_pair (liftReE_fst (liftReE_snd hcOut3))
                (liftReE_pair (liftReE_fst (liftReE_fst (liftReE_v0 _))) hSsv3))))
            (fun _ _ _ ⟨⟨γ', tMsg, σ', ssv⟩, ⟨⟨_, hc1, e1⟩, ⟨_, ⟨_, hc2, e2a⟩, e2b⟩, _, hssv⟩, hEq⟩ => by
              subst hEq; intro γ0 t0 σ0 ssv0 hs; injection hs with hs
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
              dsimp only at e1 e2a e2b
              exact ⟨by rw [e1]; exact hc1.1, by rw [e2b, e2a]; exact hc2.2.1, hssv⟩)
          have hCache' : SOK Pcur
              (cpaFsE (.tset (fsHsCache (.snd (extOfE L j (.snd (.var .zero))
                  (.snd (.snd (.fst (.var .zero)))))))
                (.fst (.snd (.var (.succ (.succ .zero)))))
                (.some (.pair (.fst (.snd (.op (O := OO) CKAOp.ckaSend
                    (.pair (.fst (.snd (.snd (.var (.succ (.succ .zero)))))) (.var (.succ .zero))))))
                  (.pair (.fst (.fst (.var .zero)))
                    (.pair (.fst (.snd (.fst (.var .zero))))
                      (.fst (extOfE L j (.snd (.var .zero)) (.snd (.snd (.fst (.var .zero))))))))))))
              (fun _ (c' : ℕ → Option (Pt × BitVec 256 × BitVec 256 × Bool)) =>
              ∀ ep tM' σ'' kV' ex', c' ep = some (tM', (σ'', (kV', ex'))) →
                (BitCodec.encode tM').length ≤ ptCap ∧ (ex' = true → ep = mo.tStar)) _ :=
            sok_post (liftReE_tset (liftReE_fst hExtSnd)
              (liftReE_fst_eq (liftReE_snd_eq (liftReE_v2 _)))
              (liftReE_some (liftReE_pair (liftReE_fst (liftReE_snd hcOut3))
                (liftReE_pair (liftReE_fst (liftReE_fst (liftReE_v0 _)))
                  (liftReE_pair (liftReE_fst (liftReE_snd (liftReE_fst (liftReE_v0 _)))) hExtFst)))))
            (fun ρ3 c' ⟨⟨⟨_, hh0, _⟩, _⟩, hsidPt, hc1, _, _, _⟩
                ⟨c0, t0, val, ⟨_, hh2, hc0⟩, ht0, ⟨⟨tM, σ', kV, ex⟩, ⟨⟨_, ⟨_, hcOut, e2a⟩, e2b⟩, _, _, hEx⟩, hval⟩, hEq⟩ => by
              subst hc0 ht0 hval hEq; intro ep tM' σ'' kV' ex' hget
              by_cases hep : ep = (envHd (envTl (envTl ρ3))).2.1
              · subst hep; simp only [↓reduceIte] at hget; injection hget with hget
                obtain ⟨rfl, rfl, rfl, rfl⟩ := hget
                dsimp only at e2a e2b
                refine ⟨by rw [e2b, e2a]; exact hcOut.2.1, fun hexT => ?_⟩
                cases hsid : (envHd ρ3).1.2.2 with
                | none => exact absurd (hEx hsid) (by rw [hexT]; exact Bool.noConfusion)
                | some s => exact (hsidPt s hsid).1
              · simp only [hep, ↓reduceIte] at hget; rw [hh2.1, hc1] at hget
                exact hh0.1 ep tM' σ'' kV' ex' hget)
          refine sok_post (liftReE_pair hFstOut (fsHsSetCache_sessOK (A := A) (Wd := Wd) (idOf := idOf) (B0 := B0) hExtSnd hCache')) ?_
          rintro ρ3 ⟨o, h3⟩ ⟨⟨⟨_, hh0, _⟩, _⟩, _, _, htl1, htp1, hrest1⟩ ⟨ho, hc', ⟨_, hA, eA⟩, ⟨_, hB, eB⟩, ⟨_, hC, eC⟩, ⟨_, hD, eD⟩, ⟨_, hF, eF⟩⟩
          rcases ρ3 with _ | ⟨⟨_, ⟨c1, tbl1, ses1, tr1, cnt1, sc1, ex1⟩⟩, _ | ⟨_, _ | ⟨⟨⟨c0, tbl0, ses0, tr0, cnt0, sc0, ex0⟩, _⟩, _⟩⟩⟩
          simp only [envHd_cons, envTl_cons] at hh0 htl1 htp1 hrest1 hA hB hC hD hF
          obtain ⟨_, hh0_tl, _, hh0_sl, _, hh0_trL, hh0_trM, hh0_cnt, hh0_ext⟩ := hh0
          have hsesEq : ses1 = ses0 := congrArg Prod.fst hrest1
          have htrEq : (tr1, cnt1, sc1, ex1) = (tr0, cnt0, sc0, ex0) := congrArg Prod.snd hrest1
          refine ⟨⟨hc', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ho⟩
          · rw [eA, hA.2.1]; omega
          · rw [eA, hA.2.1]; exact htp1
          · rw [eB]; have := hB.2.2.1; rw [hsesEq] at this; omega
          · rw [eB]; exact hB.2.2.2.1
          · rw [eC, congrArg Prod.fst hC.2.2.2.2, congrArg Prod.fst htrEq]; dsimp only; omega
          · rw [eC, congrArg Prod.fst hC.2.2.2.2, congrArg Prod.fst htrEq]
            intro x hx; obtain ⟨ha, hb, hc, hd, he⟩ := hh0_trM x hx; exact ⟨by omega, hb, hc, hd, he⟩
          · rw [eD, congrArg (fun p => p.2.1) hD.2.2.2.2, congrArg (fun p => p.2.1) htrEq]; dsimp only; omega
          · rw [eF, congrArg (fun p => p.2.2.2) hF.2.2.2.2, congrArg (fun p => p.2.2.2) htrEq]
            intro ss rs he; obtain ⟨ha, hb, hc⟩ := hh0_ext ss rs he
            exact ⟨by omega, le_trans hb (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ k)) _), hc⟩
  · omega

/-- **`fsStartRecvC L ⟨false, tL, tStar⟩ j`** (privacy mode `mo.auth = false`):
on `honest = none`, returns `(some none, h0)` in `0` work; on `honest = some (σc, kVal, ext)` from
`cache t0`, returns `some (some (γ', σc, rsv))` with `rsv = none → t0 = tStar`! -/
theorem fsStartRecvC_priv_sessOK (L : ℕ) (tL : Option ℕ) (tStar j : ℕ)
    (htStar : Fits w tStar)
    {qep k trRawCap ptCap₁ ptCap₂ natCap crBits bPtEq BcRecv BfsInitR : ℕ}
    (hPtEq : PtEqH ptCap₁ ptCap₂ bPtEq)
    (hcRecv : SOK
      (fun ρ : Env [.prod ckaStT PtT, .prod IdKey IdKey] =>
        (match (envHd ρ).1 with | .inl p => (BitCodec.encode p).length ≤ ptCap₁ | .inr _ => True) ∧
        (BitCodec.encode (envHd ρ).2).length ≤ ptCap₂)
      (liftFsE ((MB).opMacro CKAOp.ckaReceive))
      (fun _ (y : FsΓ Pt × Pt) => (match y.1 with | .inl p => (BitCodec.encode p).length ≤ ptCap₁ | .inr _ => True) ∧
        (BitCodec.encode y.2).length ≤ ptCap₁)
      BcRecv)
    (hfsInitR : SOK (fun _ => True)
      (liftFsE ((MB).opMacro CKAOp.fsInitReceiver))
      (fun _ (rs : FsRS) => rs = (rs.1, (0, []))) BfsInitR)
    {Γ : List (FsT)}
    {P : FCtx Γ → Prop}
    {hE : Expr OO Γ (FsHsSrcTy ℓ Pt)}
    {ctxE : Expr OO Γ (cGsTy (FsVpSrcTy ℓ Pt))}
    {pE : Expr OO Γ .bool} {tE : Expr OO Γ .nat}
    {γE : Expr OO Γ (.base CKASort.γ)} {σE : Expr OO Γ (.base CKASort.sig)}
    {tnE : Expr OO Γ (.base CKASort.t)}
    {Qt : FCtx Γ → ℕ → Prop}
    {Bh Bt Bγ Bσ Btn : ℕ}
    (hh : SOK P (cpaFsE hE)
      (fun _ h => FsHsInv qep k tStar trRawCap ptCap₁ natCap B0 crBits h) Bh)
    (ht : SOK P (cpaFsE tE) Qt Bt)
    (hγ : SOK P (cpaFsE γE)
      (fun _ (g : FsΓ Pt) => match g with | .inl p => (BitCodec.encode p).length ≤ ptCap₁ | .inr _ => True) Bγ)
    (hσ : SOK P (cpaFsE σE) (fun _ _ => True) Bσ)
    (htn : SOK P (cpaFsE tnE)
      (fun _ (tn : Pt) => (BitCodec.encode tn).length ≤ ptCap₂) Btn) :
    SOK P
      (cpaFsC (fsStartRecvC L ⟨false, tL, tStar⟩ j hE ctxE pE tE γE σE tnE))
      (fun ρ (y : Option (Option (FsΓ Pt × BitVec 256 × Option FsRS)) × FsHs ℓ Pt) => ∃ t, Qt ρ t ∧
        FsHsInv qep k tStar trRawCap ptCap₁ natCap B0 crBits y.2 ∧
        (∀ γ' σ' rsv, y.1 = some (some (γ', (σ', rsv))) →
          (match γ' with | .inl p => (BitCodec.encode p).length ≤ ptCap₁ | .inr _ => True) ∧
          (rsv = none → t = tStar) ∧
          (∀ rs, rsv = some rs → rs.2.1 = 0 ∧ rs.2.2 = [])))
      (Bh + Bt + Bγ + Bσ + Btn + bPtEq + BcRecv + BfsInitR) := by
  dsimp only [fsStartRecvC]
  apply sok_le
  · cpa_bind_a (fun ρ (v0 : FsHs ℓ Pt × ℕ × FsΓ Pt × BitVec 256 × Pt) =>
      FsHsInv qep k tStar trRawCap ptCap₁ natCap B0 crBits v0.1 ∧ Qt ρ v0.2.1 ∧
      fsΓOk ptCap₁ v0.2.2.1 ∧ (BitCodec.encode v0.2.2.2.2).length ≤ ptCap₂)
    · cpa_ret
      exact sok_post (liftReE_pair hh (liftReE_pair ht (liftReE_pair hγ (liftReE_pair hσ htn))))
        (fun _ v0 _ ⟨h1, h2, h3, _, h5⟩ =>
          ⟨h1, h2, by dsimp only [fsΓOk]; (rcases h : v0.2.2.1 with p | _ <;> simp only [h] at h3 ⊢); exact h3, h5⟩)
    · cpa_caseOpt_a
        (fun ρ1 (o : Option (BitVec 256 × BitVec 256 × Bool)) =>
          ∀ σc kVal ext, o = some (σc, kVal, ext) → ext = true → (envHd ρ1).2.1 = tStar),
        (fun ρ1 (e : BitVec 256 × BitVec 256 × Bool) => e.2.2 = true → (envHd ρ1).2.1 = tStar),
        (fun _ e _ h => h e.1 e.2.1 e.2.2 rfl)
      · name_P P1
        refine liftReE_caseOpt (P := P1)
          (Qe := fun ρ1 o => o = (envHd ρ1).1.1 (envHd ρ1).2.1)
          (Qa := fun ρ1 e => (envHd ρ1).1.1 (envHd ρ1).2.1 = some e)
          (cpaFsE_noOp (P := P1) (Q := fun ρ1 o => o = (envHd ρ1).1.1 (envHd ρ1).2.1)
            (.tget (fsHsCache (.fst (.var .zero))) (.fst (.snd (.var .zero)))) rfl (fun _ _ _ => ⟨trivial, trivial⟩)
            (fun ρ1 _ _ => by rcases ρ1 with _ | ⟨_, _⟩; rfl))
          (fun _ _ _ h => h.symm)
          (sok_post_le (liftReE_none _) (fun _ _ _ h _ _ _ hs => by subst h; cases hs) (Nat.zero_le bPtEq))
          (liftReE_ite_u
            (by
              name_P P2
              exact sok_le (cpaFsE_op (A := A) (Wd := Wd) (idOf := idOf) (B0 := B0) (P := P2) (Q := fun _ _ => True) CKAOp.eqT _
                (cpaFsE_pair_eq (cpaFsE_fst_eq (cpaFsE_v0 P2))
                  (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_v1 P2))))))
                (eqPtMacro_sessOK hPtEq)
                (fun ρ2 _ ⟨⟨_, hh0, _, _, htn'⟩, hget⟩ hx => by
                  subst hx; dsimp only [envHd] at *; exact ⟨(hh0.1 _ _ _ _ _ hget).1, htn'⟩)
                (fun _ _ _ _ _ _ => trivial)) (by omega))
            (sok_post (liftReE_some_eq (liftReE_snd_eq (liftReE_v0 _)))
              (fun ρ2 _ ⟨⟨_, hh0, _, _, _⟩, hget⟩ hEq σc kV ex hs hex => by
                subst hEq; injection hs with hs
                rcases ρ2 with _ | ⟨⟨tC, σc', kV', ex'⟩, _ | ⟨_, _⟩⟩
                obtain ⟨rfl, rfl, rfl⟩ := hs
                exact (hh0.1 _ _ _ _ _ hget).2 hex))
            (sok_post (liftReE_none _) (fun _ _ _ h _ _ _ hs => by subst h; cases hs)))
      · cpa_ite_a (fun _ b => b = false)
        · exact sok_post (liftReE_and_eq (liftReE_bool _ false)
            (liftReE_eqN_eq (liftReE_fst_eq (liftReE_snd_eq (liftReE_v0 _))) (liftReE_nat _ tStar htStar)))
            (fun _ _ _ heq => by subst heq; rfl)
        · exact SessOK.mk (B := 0) (fun _ h _ => by cases h.2) (fun _ h _ _ _ => by cases h.2) (fun _ h _ => by cases h.2)
        · cpa_ret; cpa_noOp
          · intro _ _ _; exact ⟨trivial, trivial⟩
          · intro ρ1 ⟨⟨⟨_, hh0, ht0, _, _⟩, _⟩, _⟩ _; rcases ρ1 with _ | ⟨_, _⟩; exact ⟨_, ht0, hh0, fun _ _ _ hs => by cases hs⟩
      · cpa_ret; name_P Pcur
        have hcR := cpaFsE_op (P := Pcur) CKAOp.ckaReceive _
          (cpaFsE_pair_eq (cpaFsE_fst_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_v1 _))))
            (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_v1 _))))))
          hcRecv
          (fun ρ2 _ ⟨⟨_, _, _, hγ', htn'⟩, _⟩ hx => by
            rw [hx]; dsimp only [fsΓOk] at hγ'
            exact ⟨by rcases h : (envHd (envTl ρ2)).2.2.1 with p | _ <;> (simp only [h] at hγ' ⊢; exact hγ'), htn'⟩)
          (fun _ _ _ _ _ h => h)
        have hInitR : SOK Pcur
            (cpaFsE (.some (.op (O := OO) CKAOp.fsInitReceiver (.fst (.snd (.var .zero))))))
            (fun ρ2 (r : Option FsRS) =>
              (r = none → (envHd (envTl ρ2)).2.1 = tStar) ∧ (∀ rs, r = some rs → rs.2.1 = 0 ∧ rs.2.2 = []))
            BfsInitR :=
          sok_post_le (B' := BfsInitR)
            (liftReE_some (cpaFsE_op (A := A) (Wd := Wd) (idOf := idOf) (B0 := B0) (P := Pcur) CKAOp.fsInitReceiver _
              (cpaFsE_fst_eq (cpaFsE_snd_eq (cpaFsE_v0 (idOf := idOf) (B0 := B0) Pcur)))
              hfsInitR (fun _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)))
            (fun _ _ _ ⟨_, h0, hEq⟩ => by
              subst hEq; refine ⟨(fun h => by cases h), fun rs hrs => ?_⟩
              injection hrs with hrs; subst hrs
              exact ⟨congrArg (fun p => p.2.1) h0, congrArg (fun p => p.2.2) h0⟩)
            (by omega)
        have hRsv := sok_le (B' := BfsInitR) (liftReE_ite (P := Pcur) (Q := fun ρ2 (r : Option FsRS) =>
            (r = none → (envHd (envTl ρ2)).2.1 = tStar) ∧ (∀ rs, r = some rs → rs.2.1 = 0 ∧ rs.2.2 = []))
          (liftReE_snd_eq (liftReE_snd_eq (liftReE_v0 _)))
          (sok_post_le (liftReE_none (t := fsRecvStT) _)
            (fun _ _ ⟨⟨_, hExt⟩, hb⟩ hEq => by subst hEq; exact ⟨fun _ => hExt hb.symm, fun _ hs => by cases hs⟩)
            (Nat.zero_le BfsInitR))
          (hInitR.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
          (fun _ _ _ _ => Nat.zero_le BfsInitR)
          (fun hq ρ2 hp hρ => by
            simp only [LiftQFree, liftReX, Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsE,
              Computational.Proofs.ReductionDsl.OpQuery.qFree, Bool.and_eq_true] at hq
            exact (Computational.Proofs.WordRAM.Session.Fig8CkaLiftE.expr_of_liftReE_qFree _
              hq.2 hInitR hp hρ).2.2)) (by omega)
        refine sok_post (liftReE_pair (liftReE_some (liftReE_some (liftReE_pair (liftReE_fst hcR)
            (liftReE_pair (liftReE_fst (liftReE_v0 _)) hRsv)))) (liftReE_fst_eq (liftReE_v1 _))) ?_
        rintro ρ2 ⟨o, h'⟩ ⟨⟨_, hh0, ht0, _, _⟩, _⟩ ⟨⟨_, ⟨_, ⟨⟨_, hc, e1⟩, _, hrs⟩, e2⟩, e3⟩, hhEq⟩
        subst e2 e3 hhEq; refine ⟨_, ht0, hh0, fun γ' σ' rsv hs => ?_⟩
        injection hs with hs; injection hs with hs
        obtain ⟨rfl, rfl, rfl⟩ := hs
        exact ⟨by dsimp only at e1; rw [e1]; exact hc.1, hrs.1, hrs.2⟩
  · omega

theorem cSafeChE_sessOK (Δ : ℕ) (hΔ : Fits w Δ)
    {vpT : FsT} {Γ : List (FsT)}
    {P : FCtx Γ → Prop}
    {sE : Expr OO Γ (cGsTy vpT)} {pE : Expr OO Γ .bool}
    {Qs : FCtx Γ →
      (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (cGsTy vpT)).denote → Prop}
    {Bs Bp : ℕ}
    (hs : SOK P (cpaFsE sE) Qs Bs)
    (hp : SOK P (cpaFsE pE) (fun _ _ => True) Bp)
    (htLFit : ∀ ρ g l, P ρ → Qs ρ g → g.2.2.2.2.2.1 = some l → Fits w (l + Δ)) :
    SOK P (cpaFsE (cSafeChE Δ sE pE)) (fun _ _ => True) (Bs + Bp) := by
  dsimp only [cSafeChE]
  exact cpaFsE_let_noOp (liftReE_pair hs hp) rfl
    (fun ρ' ⟨hP, hgs, _⟩ _ => by
      rcases ρ' with _ | ⟨⟨g, pb⟩, _⟩
      exact exprFitsW_healedByE _ Δ _ _ trivial (exprFitsW_pGet _ _ _ trivial trivial) hΔ
        (fun l hl => htLFit _ g l hP hgs hl))
    (fun _ _ _ => trivial) le_rfl

/-- Standalone `SessOK` helper for `fsHsSetExt hE extE` when `hE` is op-free (`exprHasNoOps hE = true`),
avoiding deep nested `liftReE_pair` chains inside large hook proofs. -/
private theorem fsHsSetExt_eq_sessOK
    {Γ : List (FsT)}
    {P : FCtx Γ → Prop}
    {hE : Expr OO Γ (FsHsSrcTy ℓ Pt)}
    {f : FCtx Γ → FsHs ℓ Pt}
    (hh0 : SOK P (cpaFsE hE) (fun ρ h => h = f ρ) 0)
    {extE : Expr OO Γ (.opt (.prod (.base CKASort.ss) (.base CKASort.rs)))}
    {Qext : FCtx Γ → Option (FsSS × FsRS) → Prop}
    {Bext : ℕ}
    (hext : SOK P (cpaFsE extE) Qext Bext) :
    SOK P (cpaFsE (fsHsSetExt hE extE))
      (fun ρ (h' : FsHs ℓ Pt) =>
        let h0 := f ρ
        ∃ ext', Qext ρ ext' ∧
          h' = (h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, ext'))
      Bext := by
  refine (liftReE_pair (liftReE_fst_eq hh0)
    (liftReE_pair (liftReE_fst_eq (liftReE_snd_eq hh0))
      (liftReE_pair (liftReE_fst_eq (liftReE_snd_eq (liftReE_snd_eq hh0)))
        (liftReE_pair (liftReE_fst_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq hh0))))
          (liftReE_pair
            (liftReE_fst_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq hh0)))))
            (liftReE_pair
              (liftReE_fst_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq hh0))))))
              hext)))))).conseq
    (fun _ h => h) ?_ (by omega)
  intro ρ ⟨c, t, s, tr, cnt, sc, ex⟩ _ ⟨hc, ht, hs, htr, hcnt, hsc, hex⟩
  dsimp only at hc ht hs htr hcnt hsc hex
  exact ⟨ex, hex, by rw [hc, ht, hs, htr, hcnt, hsc]⟩

/-- Standalone `SessOK` helper for `fsHsSetTrans hE trE` when `hE` is op-free (`exprHasNoOps hE = true`),
avoiding deep nested `liftReE_pair` chains inside large hook proofs. -/
private theorem fsHsSetTrans_eq_sessOK
    {Γ : List (FsT)}
    {P : FCtx Γ → Prop}
    {hE : Expr OO Γ (FsHsSrcTy ℓ Pt)}
    {f : FCtx Γ → FsHs ℓ Pt}
    (hh0 : SOK P (cpaFsE hE) (fun ρ h => h = f ρ) 0)
    {trE : Expr OO Γ (.list (FsTransEntrySrcTy ℓ Pt))}
    {Qtr : FCtx Γ → List (FsTransEntry Pt) → Prop}
    {Btr : ℕ}
    (htr : SOK P (cpaFsE trE) Qtr Btr) :
    SOK P (cpaFsE (fsHsSetTrans hE trE))
      (fun ρ (h' : FsHs ℓ Pt) =>
        let h0 := f ρ
        ∃ tr', Qtr ρ tr' ∧
          h' = (h0.1, h0.2.1, h0.2.2.1, tr', h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2))
      Btr := by
  refine (liftReE_pair (liftReE_fst_eq hh0)
    (liftReE_pair (liftReE_fst_eq (liftReE_snd_eq hh0))
      (liftReE_pair (liftReE_fst_eq (liftReE_snd_eq (liftReE_snd_eq hh0)))
        (liftReE_pair htr
          (liftReE_pair
            (liftReE_fst_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq hh0)))))
            (liftReE_pair
              (liftReE_fst_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq hh0))))))
              (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq hh0)))))))))))).conseq
    (fun _ h => h) ?_ (by omega)
  intro ρ ⟨c, t, s, tr, cnt, sc, ex⟩ _ ⟨hc, ht, hs, htr', hcnt, hsc, hex⟩
  dsimp only at hc ht hs htr' hcnt hsc hex
  exact ⟨tr, htr', by rw [hc, ht, hs, hcnt, hsc, hex]⟩



set_option maxHeartbeats 800000 in
/-- **`fsFsSendC Δcka`**: handles challenger `.cs`/`.tr`/`.ch` queries (`ssv = none, ext = none`),
post-`.cr` cached `ext` local `fsSend` (`ssv = none, ext = some (ss, rs)`), and local `ssv = some ss`
`fsSend` (`max` across the 3 disjoint `ssv`/`ext` arms!). -/
theorem fsFsSendC_sessOK (Δcka : ℕ) (hΔ : Fits w (2 + Δcka))
    {qep k tStar trRawCap localRawCap pqCap adCap ptCap natCap crBits Bcs Btr Bch BfsSend : ℕ}
    (hRawLe : localRawCap ≤ trRawCap)
    (hk1Fit : Fits w (k + 1))
    (hExtSsFit : Fits w (natCap + k + 1))
    {TrPre : ((fsaeadHeaderIface ℓ Pt).dom .tr).denote → Prop}
    {ChPre : ((fsaeadHeaderIface ℓ Pt).dom .ch).denote → Prop}
    (hcs : SOK (fun _ => True)
      (liftFsC ((MB).queryMacro FSHdrTag.cs))
      (fun _ _ => True) Bcs)
    (htr : SOK (fun ρ => TrPre (envHd ρ))
      (liftFsC ((MB).queryMacro FSHdrTag.tr))
      (fun _ (y : Option FsLct) => ∀ ct, y = some ct → ct.1 ≤ natCap ∧ ct.2.1.1.length ≤ trRawCap) Btr)
    (hch : SOK (fun ρ => ChPre (envHd ρ))
      (liftFsC ((MB).queryMacro FSHdrTag.ch))
      (fun _ (y : Option FsLct) => ∀ ct, y = some ct → ct.1 ≤ natCap ∧ ct.2.1.1.length ≤ trRawCap) Bch)
    (hfsSend : SOK
      (fun ρ : Env [.prod fsSendStT (.prod fig8HdrT (.prod lpubT PlainT)), .prod IdKey IdKey] =>
        let (ss, hdr, pub, _) := envHd ρ
        Fits w (ss.2 + 1) ∧ optPtBitsLe ptCap hdr.2 ∧
        pub.2.1.length ≤ pqCap ∧ optBytesLen pub.2.2.2 ≤ adCap)
      (liftFsE ((MB).opMacro CKAOp.fsSend))
      (fun ρ (res : FsSS × FsLct) => res.1.2 = (envHd ρ).1.2 + 1 ∧ res.2.1 = (envHd ρ).1.2 + 1 ∧
        res.2.2.1.1.length ≤ localRawCap)
      BfsSend)
    {Γ : List (FsT)}
    {P : FCtx Γ → Prop}
    {hE : Expr OO Γ (FsHsSrcTy ℓ Pt)}
    {ctxE : Expr OO Γ (cGsTy (FsVpSrcTy ℓ Pt))}
    {pE : Expr OO Γ .bool} {tE : Expr OO Γ .nat}
    {ssvE : Expr OO Γ (.opt (.base CKASort.ss))}
    {hdrE : Expr OO Γ (FsHdrSrcTy ℓ Pt)}
    {mE : Expr OO Γ (.base CKASort.msg)}
    {pairE : Expr OO Γ (.opt (.prod (.base CKASort.msg) (.base CKASort.msg)))}
    {Bh Bctx Bp Bssv Bhdr Bm Bpair : ℕ}
    (hh : SOK P (cpaFsE hE)
      (fun _ h => FsHsInv qep k tStar trRawCap ptCap natCap B0 crBits h) Bh)
    (hctx : SOK P (cpaFsE ctxE)
      (fun _ (g : FsCGs ℓ Pt) => ∀ l, g.2.2.2.2.2.1 = some l → Fits w (l + (2 + Δcka))) Bctx)
    (hp : SOK P (cpaFsE pE) (fun _ _ => True) Bp)
    (hssv : SOK P (cpaFsE ssvE)
      (fun _ (ssv : Option FsSS) => ∀ ss, ssv = some ss → ss.2 ≤ k) Bssv)
    (hhdr : SOK P (cpaFsE hdrE)
      (fun _ (hdr : FsHdr Pt) => hdr.1 ≤ qep + 1 ∧ optPtBitsLe ptCap hdr.2) Bhdr)
    (hm : SOK P (cpaFsE mE)
      (fun _ (m : FsMsg ℓ) => m.1.2.1.length ≤ pqCap ∧ optBytesLen m.1.2.2.2 ≤ adCap) Bm)
    (hpair : SOK P (cpaFsE pairE)
      (fun _ (mp? : Option (FsMsg ℓ × FsMsg ℓ)) => (mp? = none → ∀ hdr m, hdr.1 ≤ qep + 1 → optPtBitsLe ptCap hdr.2 →
          m.1.2.1.length ≤ pqCap → optBytesLen m.1.2.2.2 ≤ adCap → TrPre (hdr, m)) ∧
        (∀ mp, mp? = some mp → ∀ hdr, hdr.1 ≤ qep + 1 → optPtBitsLe ptCap hdr.2 →
          ChPre (hdr, mp))) Bpair) :
    SOK P
      (cpaFsC (fsFsSendC Δcka hE ctxE pE tE ssvE hdrE mE pairE))
      (fun _ (y : Option (Option FsSS × FsLct) × FsHs ℓ Pt) =>
        FsHsInv qep (k + 1) tStar trRawCap ptCap natCap B0 crBits y.2 ∧
        (∀ ssv' ct, y.1 = some (ssv', ct) →
          (∀ ss', ssv' = some ss' → ss'.2 ≤ k + 1) ∧
          ct.1 ≤ natCap + k + 1 ∧
          ct.2.1.1.length ≤ trRawCap))
      (Bh + Bctx + Bp + Bssv + Bhdr + Bm + Bpair +
        max (Bcs + max Btr Bch) (2 * BfsSend)) := by
  dsimp only [fsFsSendC]
  apply sok_le
  · cpa_bind_a (fun _ (v : FsHs ℓ Pt × FsCGs ℓ Pt × Bool × Option FsSS × FsHdr Pt × FsMsg ℓ × Option (FsMsg ℓ × FsMsg ℓ)) =>
      FsHsInv qep k tStar trRawCap ptCap natCap B0 crBits v.1 ∧
      (∀ l, v.2.1.2.2.2.2.2.1 = some l → Fits w (l + (2 + Δcka))) ∧
      (∀ ss, v.2.2.2.1 = some ss → ss.2 ≤ k) ∧
      v.2.2.2.2.1.1 ≤ qep + 1 ∧ optPtBitsLe ptCap v.2.2.2.2.1.2 ∧
      v.2.2.2.2.2.1.1.2.1.length ≤ pqCap ∧ optBytesLen v.2.2.2.2.2.1.1.2.2.2 ≤ adCap ∧
      (v.2.2.2.2.2.2 = none → ∀ hdr m, hdr.1 ≤ qep + 1 → optPtBitsLe ptCap hdr.2 →
          m.1.2.1.length ≤ pqCap → optBytesLen m.1.2.2.2 ≤ adCap → TrPre (hdr, m)) ∧
      (∀ mp, v.2.2.2.2.2.2 = some mp → ∀ hdr, hdr.1 ≤ qep + 1 → optPtBitsLe ptCap hdr.2 → ChPre (hdr, mp)))
    · cpa_ret
      exact sok_post (liftReE_pair hh (liftReE_pair hctx (liftReE_pair hp
          (liftReE_pair hssv (liftReE_pair hhdr (liftReE_pair hm hpair))))))
        (fun _ _ _ ⟨h1, h2, _, h4, ⟨h5a, h5b⟩, ⟨h6a, h6b⟩, ⟨h7a, h7b⟩⟩ =>
          ⟨h1, h2, h4, h5a, h5b, h6a, h6b, h7a, h7b⟩)
    · cpa_caseOpt_a
        (fun ρ1 o => o = (envHd ρ1).2.2.2.1),
        (fun ρ1 ss => (envHd ρ1).2.2.2.1 = some ss),
        (fun _ _ _ h => h.symm)
      · exact liftReE_fst_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_v0 _))))
      · cpa_caseOpt_a
          (fun ρ1 o => o = (envHd ρ1).1.2.2.2.2.2.2),
          (fun ρ1 p => (envHd ρ1).1.2.2.2.2.2.2 = some p),
          (fun _ _ _ h => h.symm)
        · cpa_noOp
          · intro _ _ _; exact trivial
          · intro ρ1 _ _; rcases ρ1 with _ | ⟨⟨⟨_, _, _, _, _, _, _⟩, _⟩, _⟩; rfl
        · cpa_bind_a (fun _ (okH : Bool × FsHs ℓ Pt) => FsHsInv qep k tStar trRawCap ptCap natCap B0 crBits okH.2)
          · cpa_ite_u
            · exact sok_post (liftReE_and (liftReE_not (cSafeChE_sessOK (2 + Δcka) hΔ
                (liftReE_fst_eq (liftReE_snd_eq (liftReE_v0 _)))
                (sok_post (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_v0 _)))) (fun _ _ _ _ => trivial))
                (fun _ _ l ⟨⟨⟨_, _, hctx', _⟩, _⟩, _⟩ hgEq hl => by subst hgEq; exact hctx' l hl)))
                (liftReE_not (sok_post (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_snd
                  (liftReE_snd (liftReE_snd (liftReE_fst (liftReE_v0 _)))))))) (fun _ _ _ _ => trivial))))
                (fun _ _ _ _ => trivial)
            · cpa_bind_a (fun _ (_ : Option FsSS) => True)
              · exact cpaFsC_query FSHdrTag.cs (.unit : Expr OO _ .unit) (cpaFsE_unit _) hcs (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
              · cpa_caseOpt_u
                · exact sok_post (liftReE_v0 _) (fun _ _ _ _ => trivial)
                · cpa_ret; cpa_noOp
                  · intro _ _ _; exact ⟨trivial, trivial⟩
                  · intro ρ2 ⟨⟨⟨⟨_, hh0, _⟩, _⟩, _⟩, _⟩ _; rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hh0
                · cpa_ret; cpa_noOp
                  · intro _ _ _; exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
                  · intro ρ3 hP _
                    rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, _, _, _, _, _, _⟩, _⟩, _⟩⟩⟩
                    exact hP.1.1.1.2.1
            · cpa_ret; cpa_noOp
              · intro _ _ _; exact ⟨trivial, trivial⟩
              · intro ρ1 ⟨⟨⟨_, hh0, _⟩, _⟩, _⟩ _; rcases ρ1 with _ | ⟨_, _⟩; exact hh0
          · cpa_ite_u
            · exact sok_post (liftReE_not (liftReE_fst (liftReE_v0 _))) (fun _ _ _ _ => trivial)
            · cpa_ret; cpa_noOp
              · intro _ _ _; exact ⟨trivial, trivial⟩
              · intro ρ2 ⟨_, hh1⟩ _; rcases ρ2 with _ | ⟨_, _⟩; exact ⟨hh1.mono (Nat.le_succ k), fun _ _ h => by cases h⟩
            · cpa_bind_a (fun _ (y : Option FsLct) => ∀ ct, y = some ct → ct.1 ≤ natCap ∧ ct.2.1.1.length ≤ trRawCap)
              · cpa_caseOpt_a
                  (fun ρ2 o => o = (envHd (envTl ρ2)).2.2.2.2.2.2),
                  (fun ρ2 mp => (envHd (envTl ρ2)).2.2.2.2.2.2 = some mp),
                  (fun _ _ _ h => h.symm)
                · exact liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_v1 _))))))
                · name_P Pcur
                  exact cpaFsC_query (P := Pcur) FSHdrTag.tr _
                    (cpaFsE_pair_eq (cpaFsE_fst_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_v1 _))))))
                      (cpaFsE_fst_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_v1 _))))))))
                    htr (fun _ _ ⟨⟨⟨⟨⟨_, _, _, _, h5a, h5b, h6a, h6b, h7a, _⟩, _⟩, _⟩, _⟩, hno⟩ hx => by
                      subst hx; exact h7a hno.symm _ _ h5a h5b h6a h6b)
                    (fun _ _ _ _ _ h => h)
                · name_P Pcur
                  exact cpaFsC_query (P := Pcur) FSHdrTag.ch _
                    (cpaFsE_pair_eq (cpaFsE_fst_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_v2 _))))))
                      (cpaFsE_v0 _))
                    hch (fun _ _ ⟨⟨⟨⟨⟨_, _, _, _, h5a, h5b, _, _, _, h7b⟩, _⟩, _⟩, _⟩, hsome⟩ hx => by
                      subst hx; exact h7b _ hsome _ h5a h5b)
                    (fun _ _ _ _ _ h => h)
              · cpa_caseOpt_a
                  (fun ρ3 o => ∀ ct, o = some ct → ct.1 ≤ natCap ∧ ct.2.1.1.length ≤ trRawCap),
                  (fun _ ct => ct.1 ≤ natCap ∧ ct.2.1.1.length ≤ trRawCap),
                  (fun _ ct _ h => h ct rfl)
                · exact sok_post (liftReE_v0 _) (fun _ _ ⟨_, hct⟩ hEq => hEq ▸ hct)
                · cpa_ret; cpa_noOp
                  · intro _ _ _; exact ⟨trivial, trivial⟩
                  · intro ρ3 ⟨⟨⟨_, hh1⟩, _⟩, _⟩ _; rcases ρ3 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨hh1.mono (Nat.le_succ k), fun _ _ h => by cases h⟩
                · cpa_ret
                  cpa_noOp
                  · intro ρ4 ⟨⟨⟨_, hh1⟩, _⟩, _⟩ _
                    rcases ρ4 with _ | ⟨ct, _ | ⟨_, _ | ⟨⟨_, ⟨c, t, s, tr, cnt, sc, ex⟩⟩, _ | ⟨_, _⟩⟩⟩⟩
                    simp only [envHd_cons, envTl_cons] at hh1
                    have hcnt1 : Fits w (cnt + 1) := lt_of_le_of_lt (Nat.add_le_add_right hh1.2.2.2.2.2.2.2.1 1) hk1Fit
                    have htr1 : Fits w (tr.length + 1) := lt_of_le_of_lt (Nat.add_le_add_right hh1.2.2.2.2.2.1 1) hk1Fit
                    dsimp only [fsHsSetCountTrans, fsHsCache, fsHsTable, fsHsSessions, fsHsTrans, fsHsCount, fsHsSCorr, fsHsExt,
                      compilePureAuxExpr, Expr.eval, exprFitsW,
                      Computational.Proofs.ReductionDsl.MacroLift.mapVarAux]
                    exact ⟨⟨trivial, trivial⟩, trivial, trivial, trivial,
                      ⟨⟨⟨trivial, fits_one hw0, hcnt1⟩, ⟨trivial, trivial⟩⟩, trivial, htr1⟩,
                      ⟨trivial, fits_one hw0, hcnt1⟩, trivial, trivial⟩
                  · intro ρ4 hP _
                    rcases ρ4 with _ | ⟨ct, _ | ⟨_, _ | ⟨⟨_, ⟨c, t, s, tr, cnt, sc, ex⟩⟩, _ | ⟨tup, _⟩⟩⟩⟩
                    obtain ⟨⟨⟨⟨⟨⟨_, _, _, _, h5a, h5b, _⟩, _⟩, _⟩, hh1⟩, _⟩, hct1, hct2⟩ := hP
                    simp only [envHd_cons, envTl_cons] at h5a h5b hh1 hct1 hct2
                    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hh1
                    change FsHsInv qep (k + 1) tStar trRawCap ptCap natCap B0 crBits
                        (c, t, s, ((cnt + 1, (tup.2.2.2.2.1, ct)) :: tr), cnt + 1, sc, ex) ∧
                      ∀ ssv' ct', some ((none : Option FsSS), ct) = some (ssv', ct') →
                        (∀ ss', ssv' = some ss' → ss'.2 ≤ k + 1) ∧ ct'.1 ≤ natCap + k + 1 ∧ ct'.2.1.1.length ≤ trRawCap
                    refine ⟨⟨h1, by omega, h3, by omega, h5, by rw [List.length_cons]; omega, fun x hx => ?_, by omega, fun ss rs he => ?_⟩,
                      fun _ _ hs => ?_⟩
                    · rcases List.mem_cons.mp hx with rfl | hx'
                      · exact ⟨by omega, h5a, h5b, hct1, hct2⟩
                      · obtain ⟨ha, hb, hc, hd, he⟩ := h7 x hx'; exact ⟨by omega, hb, hc, hd, he⟩
                    · obtain ⟨ha, hb, hc⟩ := h9 ss rs he
                      exact ⟨by omega, le_trans hb (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ k)) _), hc⟩
                    · injection hs with hs; rcases Prod.mk.inj hs with ⟨rfl, rfl⟩
                      exact ⟨(fun _ hs => by cases hs), Nat.le_trans hct1 (by omega), hct2⟩
        · cpa_ret; name_P Pcur
          have hFs : SOK Pcur (cpaFsE (.op (O := OO) CKAOp.fsSend
              (.pair (.fst (.var .zero))
                (.pair (.fst (.snd (.snd (.snd (.snd (.var (.succ .zero)))))))
                  (.fst (.snd (.snd (.snd (.snd (.snd (.var (.succ .zero))))))))))))
              (fun ρ2 (res : FsSS × FsLct) => res.1.2 = (envHd ρ2).1.2 + 1 ∧ res.2.1 = (envHd ρ2).1.2 + 1 ∧
                res.2.2.1.1.length ≤ localRawCap) BfsSend :=
            sok_le (cpaFsE_op (P := Pcur)
              (Q := fun ρ2 (res : FsSS × FsLct) => res.1.2 = (envHd ρ2).1.2 + 1 ∧ res.2.1 = (envHd ρ2).1.2 + 1 ∧
                res.2.2.1.1.length ≤ localRawCap)
              CKAOp.fsSend _
              (cpaFsE_pair_eq (cpaFsE_fst_eq (cpaFsE_v0 Pcur))
                (cpaFsE_pair_eq (cpaFsE_fst_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_v1 Pcur))))))
                  (cpaFsE_fst_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_v1 Pcur)))))))))
              hfsSend
              (fun ρ2 _ ⟨⟨⟨_, hh0, _, _, _, h5b, h6a, h6b, _⟩, _⟩, hext⟩ hx => by
                subst hx
                have hss := (hh0.2.2.2.2.2.2.2.2 (envHd ρ2).1 (envHd ρ2).2 hext).1
                exact ⟨lt_of_le_of_lt (Nat.add_le_add_right hss 1) hExtSsFit, h5b, h6a, h6b⟩)
              (fun _ _ _ _ hx h => by subst hx; exact h)) (by omega)
          have hExtVal : SOK Pcur (cpaFsE (.some (.pair
              (.fst (.op (O := OO) CKAOp.fsSend
                (.pair (.fst (.var .zero))
                  (.pair (.fst (.snd (.snd (.snd (.snd (.var (.succ .zero)))))))
                    (.fst (.snd (.snd (.snd (.snd (.snd (.var (.succ .zero))))))))))))
              (.snd (.var .zero))))) _ _ :=
            liftReE_some (liftReE_pair (liftReE_fst hFs) (liftReE_snd_eq (liftReE_v0 Pcur)))
          have hSet := fsHsSetExt_eq_sessOK (A := A) (Wd := Wd) (idOf := idOf) (B0 := B0)
            (cpaFsE_fst_eq (cpaFsE_v1 Pcur)) hExtVal
          refine sok_post (liftReE_pair (liftReE_some (liftReE_pair (liftReE_none (t := fsSendStT) Pcur) (liftReE_snd hFs))) hSet) ?_
          rintro ρ2 ⟨o, h1⟩ ⟨⟨⟨_, hh0, _⟩, _⟩, hext⟩ ⟨⟨⟨a1, b1⟩, ⟨hno, ⟨_, hfs1, e1⟩⟩, ho⟩, ⟨ext', ⟨⟨ss', rs'⟩, ⟨⟨_, hfs2, e2⟩, ers⟩, hexEq⟩, hh1⟩⟩
          rcases ρ2 with _ | ⟨⟨ssE, rsE⟩, _ | ⟨⟨⟨c0, t0, s0, tr0, cnt0, sc0, ex0⟩, _⟩, _⟩⟩
          simp only [envHd_cons, envTl_cons] at hh0 hext hfs1 hfs2 e1 e2 ers hh1
          dsimp only at hno ers e1 e2; subst hno ho hexEq hh1 ers
          obtain ⟨h1a, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hh0
          have hssLe := (h9 ssE rs' hext).1
          have hrsLe := (h9 ssE rs' hext).2
          refine ⟨⟨h1a, by omega, h3, by omega, h5, by omega,
            fun x hx => let ⟨ha, hb, hc, hd, he⟩ := h7 x hx; ⟨by omega, hb, hc, hd, he⟩,
            by omega, fun ss0 rs0 hEq => ?_⟩, fun ssv' ct hs => ?_⟩
          · injection hEq with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            exact ⟨by rw [e2, hfs2.1]; omega,
              le_trans hrsLe.1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ k)) _), hrsLe.2⟩
          · injection hs with hs; rcases Prod.mk.inj hs with ⟨rfl, rfl⟩
            exact ⟨(fun _ hs => by cases hs), by rw [e1, hfs1.2.1]; omega, le_trans (e1 ▸ hfs1.2.2) hRawLe⟩
      · cpa_ret; name_P Pcur
        have hFs : SOK Pcur (cpaFsE (.op (O := OO) CKAOp.fsSend
            (.pair (.var .zero)
              (.pair (.fst (.snd (.snd (.snd (.snd (.var (.succ .zero)))))))
                (.fst (.snd (.snd (.snd (.snd (.snd (.var (.succ .zero))))))))))))
            (fun ρ2 (res : FsSS × FsLct) => res.1.2 = (envHd ρ2).2 + 1 ∧ res.2.1 = (envHd ρ2).2 + 1 ∧
              res.2.2.1.1.length ≤ localRawCap) BfsSend :=
          sok_le (cpaFsE_op (P := Pcur)
            (Q := fun ρ2 (res : FsSS × FsLct) => res.1.2 = (envHd ρ2).2 + 1 ∧ res.2.1 = (envHd ρ2).2 + 1 ∧
              res.2.2.1.1.length ≤ localRawCap)
            CKAOp.fsSend _
            (cpaFsE_pair_eq (cpaFsE_v0 Pcur)
              (cpaFsE_pair_eq (cpaFsE_fst_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_v1 Pcur))))))
                (cpaFsE_fst_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_v1 Pcur)))))))))
            hfsSend
            (fun ρ2 _ ⟨⟨_, _, _, hssv', _, h5b, h6a, h6b, _⟩, hsome⟩ hx => by
              subst hx
              exact ⟨lt_of_le_of_lt (Nat.add_le_add_right (hssv' _ hsome) 1) hk1Fit, h5b, h6a, h6b⟩)
            (fun _ _ _ _ hx h => by subst hx; exact h)) (by omega)
        refine sok_post (liftReE_pair (liftReE_some (liftReE_pair (liftReE_some (liftReE_fst hFs)) (liftReE_snd hFs)))
            (liftReE_fst_eq (liftReE_v1 Pcur))) ?_
        rintro ρ2 ⟨o, h'⟩ ⟨⟨_, hh0, _, hssv', _⟩, hsome⟩ ⟨⟨⟨a1, b1⟩, ⟨⟨_, ⟨_, hfs1, e1⟩, es⟩, ⟨_, hfs2, e2⟩⟩, ho⟩, hhEq⟩
        dsimp only at es e1 e2; subst es ho hhEq
        have hssK := hssv' _ hsome
        refine ⟨hh0.mono (Nat.le_succ k), fun ssv' ct hs => ?_⟩
        injection hs with hs; rcases Prod.mk.inj hs with ⟨rfl, rfl⟩
        refine ⟨fun ss' hss => ?_, by rw [e2, hfs2.2.1]; omega, le_trans (e2 ▸ hfs2.2.2) hRawLe⟩
        injection hss with hss; subst hss; rw [e1, hfs1.1]; omega
  · omega

theorem fsTransFindE_sessOK (hw64 : 64 ≤ w) (L k : ℕ) (hL : Fits w L)
    {trRawCap wLen ptCap₁ ptCap₂ bPtEq bSer bU64 bBv : ℕ}
    (hsFit : Fits w (opFitsK * w * (1 + ((trRawCap + 31) / 32 + 1) + ((wLen + 31) / 32 + 1) + 2)))
    (hPtEq : PtEqH ptCap₁ ptCap₂ bPtEq)
    (hSer : ∀ (x y : List (BitVec 8)), x.length ≤ trRawCap → y.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ bSer)
    (hU64 : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u64Eq) p ≤ bU64)
    (hBv : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ bBv)
    {Γ : List (FsT)}
    {P : FCtx Γ → Prop}
    {trE : Expr OO Γ (.list (FsTransEntrySrcTy ℓ Pt))}
    {hcE : Expr OO Γ (FsHdrCtSrcTy ℓ Pt)}
    {Btr Bhc : ℕ}
    (htr : SOK P (cpaFsE trE)
      (fun _ (xs : List (FsTransEntry Pt)) => xs.length ≤ k ∧
        ∀ x ∈ xs, optPtBitsLe ptCap₁ x.2.1.2 ∧ x.2.2.2.1.1.length ≤ trRawCap) Btr)
    (hhc : SOK P (cpaFsE hcE)
      (fun _ (c : FsHdrCt Pt) => optPtBitsLe ptCap₂ c.1.2 ∧ c.2.2.1.1.length ≤ wLen) Bhc) :
    SOK P (cpaFsE (fsTransFindE L trE hcE))
      (fun _ _ => True) (Btr + Bhc + k * (bPtEq + bSer + bU64 + bBv)) := by
  let trEntryT : FsT := FsTransEntrySrcTy ℓ Pt
  let hcTy : FsT := FsHdrCtSrcTy ℓ Pt
  let argT : FsT := .prod (.list trEntryT) hcTy
  let Γ1 : List (FsT) := argT :: Γ
  let P1 : FCtx Γ1 → Prop :=
    fun ρ1 => P (envTl ρ1) ∧
      ((envHd ρ1).1.length ≤ k ∧
        ∀ x ∈ (envHd ρ1).1, optPtBitsLe ptCap₁ x.2.1.2 ∧ x.2.2.2.1.1.length ≤ trRawCap) ∧
      (optPtBitsLe ptCap₂ (envHd ρ1).2.1.2 ∧ (envHd ρ1).2.2.2.1.1.length ≤ wLen)
  let ElemOK : FCtx Γ1 →
      (FMD trEntryT) → Prop :=
    fun _ x => optPtBitsLe ptCap₁ x.2.1.2 ∧ x.2.2.2.1.1.length ≤ trRawCap
  let Pf : FCtx ((trEntryT :: Γ1)) → Prop :=
    fun ρ' => P1 (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ')
  -- `hdrCtEqE x.2 hc0` inside `findB`
  let hcPairT : FsT := .prod hcTy hcTy
  let Phc : FCtx ((hcPairT :: trEntryT :: Γ1)) → Prop :=
    fun ρ2 => Pf (envTl ρ2) ∧
      (optPtBitsLe ptCap₁ (envHd ρ2).1.1.2 ∧ (envHd ρ2).1.2.2.1.1.length ≤ trRawCap) ∧
      (optPtBitsLe ptCap₂ (envHd ρ2).2.1.2 ∧ (envHd ρ2).2.2.2.1.1.length ≤ wLen)
  have hOptTEq : SOK Phc
      (cpaFsE (optTEqE (.snd (.fst (.fst (.var .zero)))) (.snd (.fst (.snd (.var .zero))))))
      (fun _ _ => True) bPtEq := by
    dsimp only [optTEqE]
    refine (liftReE_letE (a := .prod (.opt PtT) (.opt PtT)) (b := .bool)
      (Qa := fun _ (ab : Option Pt × Option Pt) => optPtBitsLe ptCap₁ ab.1 ∧ optPtBitsLe ptCap₂ ab.2)
      (Qb := fun _ _ => True)
      (cpaFsE_noOp (w := w) (A := A) (Wd := Wd)
        (.pair (.snd (.fst (.fst (.var .zero)))) (.snd (.fst (.snd (.var .zero)))) :
          Expr OO (hcPairT :: trEntryT :: Γ1) (.prod (.opt (.base CKASort.t)) (.opt (.base CKASort.t))))
        rfl (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ2 ⟨_, h1, h2⟩ _ => by
          rcases ρ2 with _ | ⟨⟨a, b⟩, _⟩
          exact ⟨h1.1, h2.1⟩)) ?_).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add bPtEq).le
    let P_ab : Env (mapCtx (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        (.prod (.opt (.base CKASort.t)) (.opt (.base CKASort.t)) :: hcPairT :: trEntryT :: Γ1)) → Prop :=
      fun ρ3 => Phc (envTl ρ3) ∧ optPtBitsLe ptCap₁ (envHd ρ3).1 ∧ optPtBitsLe ptCap₂ (envHd ρ3).2
    let P_s1 : Env (mapCtx (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        (.base CKASort.t :: .prod (.opt (.base CKASort.t)) (.opt (.base CKASort.t)) :: hcPairT :: trEntryT :: Γ1)) → Prop :=
      fun ρ4 => P_ab (envTl ρ4) ∧ (BitCodec.encode (envHd ρ4)).length ≤ ptCap₁
    let P_s2 : Env (mapCtx (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        (.base CKASort.t :: .base CKASort.t :: .prod (.opt (.base CKASort.t)) (.opt (.base CKASort.t)) :: hcPairT :: trEntryT :: Γ1)) → Prop :=
      fun ρ5 => P_s1 (envTl ρ5) ∧ (BitCodec.encode (envHd ρ5)).length ≤ ptCap₂
    exact (liftReE_caseOpt (a := PtT) (t := .bool)
      (Qa := fun _ (x : Pt) => (BitCodec.encode x).length ≤ ptCap₁)
      (Q := fun _ _ => True)
      (liftReE_fst_eq (liftReE_v0 P_ab))
      (fun _ x hp hx => by have h1 := hp.2.1; rw [← hx] at h1; exact h1)
      ((liftReE_caseOpt (a := PtT) (t := .bool) (Qa := fun _ _ => True) (Q := fun _ _ => True)
        (liftReE_snd (liftReE_v0 _)) (fun _ _ _ _ => trivial)
        ((liftReE_bool _ true).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
        ((liftReE_bool _ false).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le bPtEq))
      ((liftReE_caseOpt (a := PtT) (t := .bool)
        (Qa := fun _ (y : Pt) => (BitCodec.encode y).length ≤ ptCap₂)
        (Q := fun _ _ => True)
        (liftReE_snd_eq (liftReE_v1 P_s1))
        (fun _ y hp hy => by have h2 := hp.1.2.2; rw [← hy] at h2; exact h2)
        ((liftReE_bool _ false).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le bPtEq))
        (have hPairS2 : SOK P_s2
            (cpaFsE (.pair (.var (.succ .zero)) (.var .zero)))
            (fun ρ5 x => x = (envHd (envTl ρ5), envHd ρ5)) 0 :=
          cpaFsE_noOp _ (by rfl) (fun _ _ _ => ⟨trivial, trivial⟩)
            (fun ρ5 _ _ => by rcases ρ5 with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl)
        (cpaFsE_op (P := P_s2) (Qa := fun ρ5 x => x = (envHd (envTl ρ5), envHd ρ5))
          (Q := fun _ _ => True) CKAOp.eqT
          (.pair (.var (.succ .zero)) (.var .zero))
          hPairS2
          (eqPtMacro_sessOK hPtEq)
          (fun _ _ hp hx => by rw [hx]; dsimp only [envHd]; exact ⟨hp.1.2, hp.2⟩)
          (fun _ _ _ _ _ _ => trivial)).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add bPtEq).le)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add bPtEq).le)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add bPtEq).le
  have hHdrCtEq : SOK Pf
      (cpaFsE (hdrCtEqE (.snd (.var .zero)) (.snd (.var (.succ .zero)))))
      (fun _ _ => True) (bPtEq + bSer + bU64 + bBv) := by
    dsimp only [hdrCtEqE]
    have hPairHc : SOK Pf
        (cpaFsE (.pair (.snd (.var .zero)) (.snd (.var (.succ .zero))) : Expr OO (trEntryT :: Γ1) hcPairT))
        (fun _ (ab : FsHdrCt Pt × FsHdrCt Pt) =>
          (optPtBitsLe ptCap₁ ab.1.1.2 ∧ ab.1.2.2.1.1.length ≤ trRawCap) ∧
          (optPtBitsLe ptCap₂ ab.2.1.2 ∧ ab.2.2.2.1.1.length ≤ wLen)) 0 :=
      cpaFsE_noOp _ (by rfl) (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ' ⟨⟨_, _, hhc'⟩, hx'⟩ _ => by
          rcases ρ' with _ | ⟨x, _ | ⟨⟨_, hc0⟩, _⟩⟩
          exact ⟨hx', hhc'⟩)
    refine (liftReE_letE (a := mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) hcPairT) (b := .bool)
      (Qa := fun _ (ab : FsHdrCt Pt × FsHdrCt Pt) =>
        (optPtBitsLe ptCap₁ ab.1.1.2 ∧ ab.1.2.2.1.1.length ≤ trRawCap) ∧
        (optPtBitsLe ptCap₂ ab.2.1.2 ∧ ab.2.2.2.1.1.length ≤ wLen))
      (Qb := fun _ _ => True)
      hPairHc ?_).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add (bPtEq + bSer + bU64 + bBv)).le
    exact (liftReE_and
      (liftReE_and
        (liftReE_eqN (liftReE_fst (liftReE_fst (liftReE_fst (liftReE_v0 Phc))))
          (liftReE_fst (liftReE_fst (liftReE_snd (liftReE_v0 Phc)))))
        hOptTEq)
      (cpaFsE_op (Q := fun _ _ => True) CKAOp.eqE
        (.pair (.snd (.fst (.var .zero))) (.snd (.snd (.var .zero))))
        (cpaFsE_noOp (w := w) (A := A) (Wd := Wd)
          (.pair (.snd (.fst (.var .zero))) (.snd (.snd (.var .zero))) :
            Expr OO (hcPairT :: trEntryT :: Γ1) (.prod (.base CKASort.ct) (.base CKASort.ct)))
          rfl (fun _ _ _ => ⟨trivial, trivial⟩)
          (fun ρ2 ⟨_, h1, h2⟩ _ => by
            rcases ρ2 with _ | ⟨⟨a, b⟩, _⟩
            exact (⟨h1.2, h2.2⟩ : a.2.2.1.1.length ≤ trRawCap ∧ b.2.2.1.1.length ≤ wLen)))
        (eqEExpr_sessOK_asym hw64 (sLen₁ := trRawCap) (sLen₂ := wLen) hsFit hSer hU64 hBv)
        (fun _ _ _ h => h) (fun _ _ _ _ _ _ => trivial))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hFind := liftReE_findB (a := mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) trEntryT) L k hL (ElemOK := ElemOK)
    ((liftReE_fst_eq (liftReE_v0 P1)).conseq (fun _ h => h)
      (fun _ xs ⟨_, ⟨hlen, hmem⟩, _⟩ hxs => by
        subst hxs
        exact ⟨le_trans (List.length_take_le' L _) hlen,
          fun x hx => hmem x (List.mem_of_mem_take hx)⟩) le_rfl)
    hHdrCtEq
  exact (liftReE_letE (Qb := fun _ _ => True) (liftReE_pair htr hhc)
    (hFind.conseq (fun _ h => ⟨h.1, h.2.1, h.2.2⟩) (fun _ _ _ _ => trivial) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

/-- **`fsTransFilterE L`**: zero-cost op-free filter (`B = Btr + Bdrop`, shrinks `fsTrans` subset!). -/
theorem fsTransFilterE_sessOK (L : ℕ) (hL : Fits w L)
    {Γ : List (FsT)}
    {P : FCtx Γ → Prop}
    {trE : Expr OO Γ (.list (FsTransEntrySrcTy ℓ Pt))}
    {dropE : Expr OO Γ .nat}
    {Qtr : FCtx Γ →
      List (FsTransEntry Pt) → Prop}
    {Btr Bdrop : ℕ}
    (htr : SOK P (cpaFsE trE) Qtr Btr)
    (hdrop : SOK P (cpaFsE dropE) (fun _ _ => True) Bdrop) :
    SOK P (cpaFsE (fsTransFilterE L trE dropE))
      (fun ρ (ys : List (FsTransEntry Pt)) => ∃ xs, Qtr ρ xs ∧ ys.length ≤ xs.length ∧ ∀ y ∈ ys, y ∈ xs)
      (Btr + Bdrop) := by
  dsimp only [fsTransFilterE]
  refine cpaFsE_let_noOp (liftReE_pair htr hdrop) rfl ?_ ?_ le_rfl
  · intro ρ' _ hρ'
    rcases ρ' with _ | ⟨⟨tr0, drop0⟩, _⟩
    have htrVal : Fits w tr0.length := hρ'.1.1.1
    dsimp only [compilePureAuxExpr, Computational.Proofs.ReductionDsl.MacroLift.mapVarAux,
      exprFitsW, Expr.eval, Expr.v0, Expr.v1, Expr.v2]
    refine ⟨hL, trivial, trivial, fun idx x hget => ?_⟩
    change (tr0.take L)[idx]? = some x at hget
    have hlt : idx < (tr0.take L).length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
      cases hget
    let stepP : FsTransEntry Pt → Bool := fun z => !(decide (z.1 = drop0))
    change (True ∧ True) ∧
      (if (!decide (x.1 = drop0)) = true then
        True ∧ True ∧ Fits w ((((tr0.take L).drop (idx + 1)).foldr
          (fun z acc => if stepP z then z :: acc else acc) []).length + 1)
       else True)
    refine ⟨⟨trivial, trivial⟩, ?_⟩
    split_ifs with hcond
    refine ⟨trivial, trivial, ?_⟩
    have hfl := (foldr_filter_len_mem stepP ((tr0.take L).drop (idx + 1))).1
    have htk : (tr0.take L).length ≤ tr0.length := List.length_take_le' L tr0
    rw [List.length_drop] at hfl
    exact lt_of_le_of_lt (by omega) htrVal
  · intro ρ' ⟨_, htr', _⟩ _
    rcases ρ' with _ | ⟨⟨tr0, drop0⟩, _⟩
    have hf := foldr_filter_len_mem
      (fun z : (mapTy (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (FsTransEntrySrcTy ℓ Pt)).denote =>
        !(decide (z.1 = drop0)))
      (tr0.take L)
    exact ⟨tr0, htr', le_trans hf.1 (List.length_take_le' L tr0),
      fun y hy => List.mem_of_mem_take (hf.2 y hy)⟩



set_option maxHeartbeats 800000 in
/-- **`fsFsRecvC L B`**: handles challenger `.ij`/`.dl` queries (`rsv = none, ext = none`),
post-`.cr` cached `ext` local `fsReceive B` (`rsv = none, ext = some (ss, rs)`), and local
`rsv = some rs` `fsReceive B` (`max` across the 3 disjoint `rsv`/`ext` arms!), with exact
relational tracking between input `rsv0` (`Qrsv`) and output `rsv'`. -/
theorem fsFsRecvC_sessOK (hw64 : 64 ≤ w) (L B : ℕ) (hL : Fits w L)
    {qep k tStar trRawCap wLen mCap ptCap₁ ptCap₂ natCap crBits
      bPtEq bSer bU64 bBv Bij Bdl BfsRecv : ℕ}
    (hsFit : Fits w (opFitsK * w * (1 + ((trRawCap + 31) / 32 + 1) + ((wLen + 31) / 32 + 1) + 2)))
    (hB0Fit : Fits w (B0 + maxForwardJumps))
    (hExtRsFit : Fits w (natCap + (k + 1) * (maxForwardJumps + 1)))
    (hLocRsFit : Fits w ((k + 1) * (maxForwardJumps + 1)))
    (hBLeNat : B ≤ natCap)
    (hmCapLe : 2 * mCap ≤ wLen + 8)
    {IjPre : ((fsaeadHeaderIface ℓ Pt).dom .ij).denote → Prop}
    {DlPre : ((fsaeadHeaderIface ℓ Pt).dom .dl).denote → Prop}
    {ChalMsgOK : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ → Prop}
    (hRecMsgOK : ∀ m : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ,
      m.1.2.1.length + optBytesLen m.1.2.2.2 ≤ wLen + 8 → ChalMsgOK m)
    (hPtEq : PtEqH ptCap₁ ptCap₂ bPtEq)
    (hSer : ∀ (x y : List (BitVec 8)), x.length ≤ trRawCap → y.length ≤ wLen →
      Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ bSer)
    (hU64 : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u64Eq) p ≤ bU64)
    (hBv : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ bBv)
    (hij : SOK (fun ρ => IjPre (envHd ρ))
      (liftFsC ((MB).queryMacro FSHdrTag.ij))
      (fun _ (y : Option (Unit ⊕ (ℕ × Option (FsMsg ℓ)))) => ∀ idx mo', y = some (.inr (idx, mo')) →
        idx ≤ natCap ∧ ∀ m, mo' = some m → ChalMsgOK m) Bij)
    (hdl : SOK (fun ρ => DlPre (envHd ρ))
      (liftFsC ((MB).queryMacro FSHdrTag.dl))
      (fun _ (y : Option (Unit ⊕ (ℕ × Option (FsMsg ℓ)))) => ∀ idx mo', y = some (.inr (idx, mo')) →
        idx ≤ natCap ∧ ∀ m, mo' = some m → ChalMsgOK m) Bdl)
    (hfsRecv : SOK
      (fun ρ : Env [.prod fsRecvStT (.prod fig8HdrT lctT), .prod IdKey IdKey] =>
        let (rs, hdr, (_, wsc)) := envHd ρ
        Fits w (rs.2.1 + maxForwardJumps + 1) ∧ Fits w (B0 + maxForwardJumps) ∧
        wsc.1.1.length ≤ wLen ∧ optPtBitsLe ptCap₂ hdr.2)
      (liftFsE ((MB).opMacro (.fsReceive B)))
      (fun ρ (res : Option (FsRS × ℕ × FsMsg ℓ)) => ∀ rs' i' pub m, res = some (rs', (i', (pub, m))) →
        rs'.2.1 ≤ (envHd ρ).1.2.1 + maxForwardJumps + 1 ∧
        rs'.2.2.length ≤ min B0 (envHd ρ).1.2.2.length + maxForwardJumps ∧
        i' ≤ B ∧
        pub.2.1.length + optBytesLen pub.2.2.2 ≤ (envHd ρ).2.2.2.1.1.length + 8)
      BfsRecv)
    {Γ : List (FsT)}
    {P : FCtx Γ → Prop}
    {hE : Expr OO Γ (FsHsSrcTy ℓ Pt)}
    {ctxE : Expr OO Γ (cGsTy (FsVpSrcTy ℓ Pt))}
    {pE : Expr OO Γ .bool} {tE : Expr OO Γ .nat}
    {rsvE : Expr OO Γ (.opt (.base CKASort.rs))}
    {hdrE : Expr OO Γ (FsHdrSrcTy ℓ Pt)}
    {eE : Expr OO Γ (.base CKASort.ct)}
    {recE : Expr OO Γ (.opt cRecTy)}
    {Qrsv : FCtx Γ →
      Option FsRS → Prop}
    {Bh Brsv Bhdr Be Brec : ℕ}
    (hh : SOK P (cpaFsE hE)
      (fun _ h => FsHsInv qep k tStar trRawCap ptCap₁ natCap B0 crBits h) Bh)
    (hrsv : SOK P (cpaFsE rsvE) Qrsv Brsv)
    (hRsvBound : ∀ ρ rs, P ρ → Qrsv ρ (some rs) → rs.2.1 ≤ k * (maxForwardJumps + 1))
    (hhdr : SOK P (cpaFsE hdrE)
      (fun _ (hdr : FsHdr Pt) => optPtBitsLe ptCap₂ hdr.2) Bhdr)
    (he : SOK P (cpaFsE eE)
      (fun _ (ct : FsLct) => ct.2.1.1.length ≤ wLen ∧
        (∀ hdr, optPtBitsLe ptCap₂ hdr.2 → IjPre (hdr, ct) ∧ DlPre (hdr, ct))) Be)
    (hrec : SOK P (cpaFsE recE)
      (fun _ (r? : Option (FsRec ℓ Pt)) => ∀ r, r? = some r →
        r.2.1.1.2.1.length ≤ mCap ∧ optBytesLen r.2.1.1.2.2.2 ≤ mCap) Brec) :
    SOK P
      (cpaFsC (fsFsRecvC L B hE ctxE pE tE rsvE hdrE eE recE))
      (fun ρ (y : Option (Option (Option FsRS × ℕ × FsMsg ℓ)) × FsHs ℓ Pt) => ∃ rsv0, Qrsv ρ rsv0 ∧
        FsHsInv qep (k + 1) tStar trRawCap ptCap₁ natCap B0 crBits y.2 ∧
        (∀ rsv' idx m, y.1 = some (some (rsv', (idx, m))) →
          idx ≤ natCap ∧
          ChalMsgOK m ∧
          (rsv' = none → rsv0 = none) ∧
          (∀ rs', rsv' = some rs' →
            ∃ rs, rsv0 = some rs ∧
              rs'.2.1 ≤ rs.2.1 + maxForwardJumps + 1 ∧
              rs'.2.2.length ≤ min B0 rs.2.2.length + maxForwardJumps)))
      (Bh + Brsv + Bhdr + Be + Brec +
        max (2 * (k * (bPtEq + bSer + bU64 + bBv)) + max Bij Bdl) BfsRecv) := by
  dsimp only [fsFsRecvC]
  apply sok_le
  · cpa_bind_a (fun ρ (v : FsHs ℓ Pt × Option FsRS × FsHdr Pt × FsLct × Option (FsRec ℓ Pt)) =>
      FsHsInv qep k tStar trRawCap ptCap₁ natCap B0 crBits v.1 ∧ Qrsv ρ v.2.1 ∧
      optPtBitsLe ptCap₂ v.2.2.1.2 ∧
      (v.2.2.2.1.2.1.1.length ≤ wLen ∧ ∀ hdr, optPtBitsLe ptCap₂ hdr.2 → IjPre (hdr, v.2.2.2.1) ∧ DlPre (hdr, v.2.2.2.1)) ∧
      (∀ r, v.2.2.2.2 = some r → r.2.1.1.2.1.length ≤ mCap ∧ optBytesLen r.2.1.1.2.2.2 ≤ mCap))
    · cpa_ret
      exact sok_post (liftReE_pair hh (liftReE_pair hrsv (liftReE_pair hhdr (liftReE_pair he hrec))))
        (fun _ _ _ ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩)
    · cpa_caseOpt_a
        (fun ρ1 o => o = (envHd ρ1).2.1),
        (fun ρ1 rs => (envHd ρ1).2.1 = some rs),
        (fun _ _ _ h => h.symm)
      · exact liftReE_fst_eq (liftReE_snd_eq (liftReE_v0 _))
      · cpa_caseOpt_a
          (fun ρ1 o => o = (envHd ρ1).1.2.2.2.2.2.2),
          (fun ρ1 p => (envHd ρ1).1.2.2.2.2.2.2 = some p),
          (fun _ _ _ h => h.symm)
        · cpa_noOp
          · intro _ _ _; exact trivial
          · intro ρ1 _ _; rcases ρ1 with _ | ⟨⟨⟨_, _, _, _, _, _, _⟩, _⟩, _⟩; rfl
        · cpa_bind_a (fun _ (y : Option (Unit ⊕ (ℕ × Option (FsMsg ℓ)))) =>
            ∀ idx mo', y = some (.inr (idx, mo')) → idx ≤ natCap ∧ ∀ m, mo' = some m → ChalMsgOK m)
          · cpa_caseOpt_u
            · apply fsTransFindE_sessOK hw64 L k hL hsFit hPtEq hSer hU64 hBv
              · refine cpaFsE_noOp _ (by rfl) (fun _ _ _ => trivial) (fun ρ1 ⟨⟨⟨_, hh0, _⟩, _⟩, _⟩ _ => by
                  rcases ρ1 with _ | ⟨⟨⟨_, _, _, _, _, _, _⟩, _⟩, _⟩
                  exact ⟨hh0.2.2.2.2.2.1, fun x hx => let ⟨_, _, hp, _, hl⟩ := hh0.2.2.2.2.2.2.1 x hx; ⟨hp, hl⟩⟩)
              · refine cpaFsE_noOp _ (by rfl) ?_ (fun ρ1 ⟨⟨⟨_, _, _, hhdr', he', _⟩, _⟩, _⟩ _ => by
                  rcases ρ1 with _ | ⟨_, _⟩; exact ⟨hhdr', he'.1⟩)
                intro _ _ _; exact ⟨trivial, trivial⟩
            · name_P Pcur
              exact cpaFsC_query (P := Pcur) FSHdrTag.ij _
                (cpaFsE_pair_eq (cpaFsE_fst_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_v0 _))))
                  (cpaFsE_fst_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_v0 _))))))
                hij (fun _ _ ⟨⟨⟨_, _, _, hhdr', he', _⟩, _⟩, _⟩ hx => by subst hx; exact (he'.2 _ hhdr').1)
                (fun _ _ _ _ _ h => h)
            · name_P Pcur
              exact cpaFsC_query (P := Pcur) FSHdrTag.dl _
                (cpaFsE_pair_eq (cpaFsE_fst_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_v1 _))))
                  (cpaFsE_fst_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_v1 _))))))
                hdl (fun _ _ ⟨⟨⟨_, _, _, hhdr', he', _⟩, _⟩, _⟩ hx => by subst hx; exact (he'.2 _ hhdr').2)
                (fun _ _ _ _ _ h => h)
          · cpa_caseOpt_a
              (fun ρ2 o => ∀ idx mo', o = some (.inr (idx, mo')) → idx ≤ natCap ∧ ∀ m, mo' = some m → ChalMsgOK m),
              (fun _ s => ∀ idx mo', s = .inr (idx, mo') → idx ≤ natCap ∧ ∀ m, mo' = some m → ChalMsgOK m),
              (fun _ s _ h idx mo' hs => h idx mo' (congrArg some hs))
            · exact sok_post (liftReE_v0 _) (fun _ _ ⟨_, hs⟩ hEq => hEq ▸ hs)
            · cpa_ret; cpa_noOp
              · intro _ _ _; exact ⟨trivial, trivial⟩
              · intro ρ2 ⟨⟨⟨⟨⟨_, hh0, hrsv0, _⟩, hrsvN⟩, _⟩, _⟩, _⟩ _
                rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩
                exact ⟨none, hrsvN ▸ hrsv0, hh0.mono (Nat.le_succ k), fun _ _ _ hm => by cases hm⟩
            · cpa_caseSum_a
                (fun ρ3 s => ∀ idx mo', s = .inr (idx, mo') → idx ≤ natCap ∧ ∀ m, mo' = some m → ChalMsgOK m),
                (fun _ _ => True),
                (fun _ p => p.1 ≤ natCap ∧ ∀ m, p.2 = some m → ChalMsgOK m),
                (fun _ _ _ _ => trivial),
                (fun _ p _ h => h p.1 p.2 rfl)
              · exact sok_post (liftReE_v0 _) (fun _ _ ⟨_, hs⟩ hEq => hEq ▸ hs)
              · cpa_ret; cpa_noOp
                · intro _ _ _; exact ⟨trivial, trivial⟩
                · intro ρ4 ⟨⟨⟨⟨⟨⟨_, hh0, hrsv0, _⟩, hrsvN⟩, _⟩, _⟩, _⟩, _⟩ _
                  rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
                  exact ⟨none, hrsvN ▸ hrsv0, hh0.mono (Nat.le_succ k), fun _ _ _ hm => by cases hm⟩
              · cpa_ret; name_P Pcur
                have hDrop : SOK Pcur (cpaFsE (.caseOpt (fsTransFindE L (fsHsTrans (.fst (.var (.succ (.succ (.succ .zero))))))
                    (.pair (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero))))))) (.fst (.snd (.snd (.snd (.var (.succ (.succ (.succ .zero))))))))))
                    (.fst (.var .zero)) (.fst (.var .zero)))) (fun _ _ => True) (k * (bPtEq + bSer + bU64 + bBv)) := by
                  apply sok_le
                  · exact liftReE_caseOpt (P := Pcur) (Qa := fun _ _ => True) (Q := fun _ _ => True)
                      (fsTransFindE_sessOK (A := A) (Wd := Wd) (idOf := idOf) (B0 := B0) hw64 L k hL hsFit hPtEq hSer hU64 hBv
                        (cpaFsE_noOp (A := A) (Wd := Wd) (idOf := idOf) (B0 := B0) (P := Pcur) (fsHsTrans (.fst (.var (.succ (.succ (.succ .zero)))))) rfl (fun _ _ _ => trivial)
                          (fun ρ4 ⟨⟨⟨⟨⟨⟨_, hh0, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ _ => by
                            rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, _, _, _, _, _, _⟩, _⟩, _⟩⟩⟩⟩
                            exact ⟨hh0.2.2.2.2.2.1, fun x hx => let ⟨_, _, hp, _, hl⟩ := hh0.2.2.2.2.2.2.1 x hx; ⟨hp, hl⟩⟩))
                        (cpaFsE_noOp (A := A) (Wd := Wd) (idOf := idOf) (B0 := B0) (P := Pcur) (.pair (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero))))))) (.fst (.snd (.snd (.snd (.var (.succ (.succ (.succ .zero))))))))) rfl
                          (fun _ _ _ => ⟨trivial, trivial⟩)
                          (fun ρ4 ⟨⟨⟨⟨⟨⟨_, _, _, hhdr', he', _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ _ => by
                            rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact ⟨hhdr', he'.1⟩)))
                      (fun _ _ _ _ => trivial)
                      (sok_post (liftReE_fst (liftReE_v0 _)) (fun _ _ _ _ => trivial))
                      (sok_post (liftReE_fst (liftReE_v0 _)) (fun _ _ _ _ => trivial))
                  · omega
                have hH4 : SOK Pcur (cpaFsE (fsHsSetTrans (.fst (.var (.succ (.succ (.succ .zero)))))
                    (fsTransFilterE L (fsHsTrans (.fst (.var (.succ (.succ (.succ .zero))))))
                      (.caseOpt (fsTransFindE L (fsHsTrans (.fst (.var (.succ (.succ (.succ .zero))))))
                        (.pair (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero))))))) (.fst (.snd (.snd (.snd (.var (.succ (.succ (.succ .zero))))))))))
                        (.fst (.var .zero)) (.fst (.var .zero))))))
                    (fun _ h4 => FsHsInv qep (k + 1) tStar trRawCap ptCap₁ natCap B0 crBits h4)
                    (k * (bPtEq + bSer + bU64 + bBv)) := by
                  have hH0_4 : SOK Pcur (cpaFsE (.fst (.var (.succ (.succ (.succ .zero))))))
                      (fun ρ4 h0 => h0 = (envHd (envTl (envTl (envTl ρ4)))).1) 0 :=
                    liftReE_fst_eq (liftReE_v3 Pcur)
                  have hTr0_4 : SOK Pcur (cpaFsE (fsHsTrans (.fst (.var (.succ (.succ (.succ .zero)))))))
                      (fun ρ4 xs => xs = (envHd (envTl (envTl (envTl ρ4)))).1.2.2.2.1) 0 :=
                    liftReE_fst_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq hH0_4)))
                  have hFilt := fsTransFilterE_sessOK (A := A) (Wd := Wd) (idOf := idOf) (B0 := B0) L hL hTr0_4 hDrop
                  refine (fsHsSetTrans_eq_sessOK (A := A) (Wd := Wd) (idOf := idOf) (B0 := B0) hH0_4 hFilt).conseq
                    (fun _ h => h) ?_ (by omega)
                  intro ρ4 h4 hP ⟨tr4, ⟨xs, hxsEq, htrLen, htrMem⟩, hh4Eq⟩
                  obtain ⟨⟨⟨⟨⟨⟨_, hh0, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hP
                  dsimp only at hxsEq hh4Eq
                  rw [hh4Eq]; subst hxsEq; obtain ⟨h1, h2, h3, h4a, h5, h6, h7, h8, h9⟩ := hh0
                  exact FsHsInv.mono (Nat.le_succ k) ⟨h1, h2, h3, h4a, h5, le_trans htrLen h6,
                    fun y hy => h7 y (htrMem y hy), h8, h9⟩
                have hOutE : SOK Pcur (cpaFsE (.caseOpt (.snd (.var .zero))
                    (.caseOpt (.snd (.snd (.snd (.snd (.var (.succ (.succ (.succ .zero))))))))
                      (.none : Expr OO _ _)
                      (.some (.some (.pair (.none : Expr OO _ (.opt (.base CKASort.rs)))
                        (.pair (.fst (.var (.succ .zero))) (cRecMsg (.var .zero)))))))
                    (.some (.some (.pair (.none : Expr OO _ (.opt (.base CKASort.rs)))
                      (.pair (.fst (.var (.succ .zero))) (.var .zero)))))))
                    (fun _ (o : Option (Option (Option FsRS × ℕ × FsMsg ℓ))) =>
                      ∀ rsv' idx m, o = some (some (rsv', (idx, m))) → rsv' = none ∧ idx ≤ natCap ∧ ChalMsgOK m) 0 := by
                  cpa_noOp
                  · intro ρ4 _ _
                    rcases ρ4 with _ | ⟨⟨_, mo'⟩, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, _, rec0⟩, _⟩⟩⟩⟩
                    simp only [cRecMsg, compilePureAuxExpr,
                      Computational.Proofs.ReductionDsl.MacroLift.mapVarAux, exprFitsW, Expr.eval, env_get_zero, env_get_succ]
                    refine ⟨trivial, ?_⟩
                    cases mo' with
                    | none => refine ⟨trivial, ?_⟩; cases rec0 with | none => exact trivial | some _ => exact ⟨trivial, trivial, trivial⟩
                    | some _ => exact ⟨trivial, trivial, trivial⟩
                  · intro ρ4 ⟨⟨⟨⟨⟨⟨_, _, _, _, _, hrec'⟩, _⟩, _⟩, _⟩, _⟩, hidx, hmo⟩ _ rsv' idx m ho
                    rcases ρ4 with _ | ⟨⟨msgIdx, mo'⟩, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, _, rec0⟩, _⟩⟩⟩⟩
                    simp only [envHd_cons, envTl_cons] at hrec' hidx hmo
                    simp only [cRecMsg, compilePureAuxExpr,
                      Computational.Proofs.ReductionDsl.MacroLift.mapVarAux, Expr.eval, env_get_zero, env_get_succ] at ho
                    cases mo' with
                    | none =>
                      cases hrecEq : rec0 with
                      | none => rw [hrecEq] at ho; cases ho
                      | some r =>
                        rw [hrecEq] at ho; cases ho
                        have hr := hrec' r hrecEq
                        exact ⟨rfl, hidx, hRecMsgOK r.2.1 (by have := hr.1; have := hr.2; omega)⟩
                    | some msg => cases ho; exact ⟨rfl, hidx, hmo m rfl⟩
                refine sok_post (liftReE_pair hOutE hH4) ?_
                rintro ρ4 ⟨o, h4⟩ ⟨⟨⟨⟨⟨⟨_, _, hrsv0, _⟩, hrsvN⟩, _⟩, _⟩, _⟩, _⟩ ⟨ho, hh4⟩
                exact ⟨none, hrsvN ▸ hrsv0, hh4, fun rsv' idx m hm => by
                  obtain ⟨rfl, h1, h2⟩ := ho rsv' idx m hm
                  exact ⟨h1, h2, fun _ => rfl, fun _ hs => by cases hs⟩⟩
        · cpa_caseOpt_a
            (fun ρ2 (res : Option (FsRS × ℕ × FsMsg ℓ)) => ∀ rs' i' pub m, res = some (rs', (i', (pub, m))) →
              rs'.2.1 ≤ (envHd ρ2).2.2.1 + maxForwardJumps + 1 ∧
              rs'.2.2.length ≤ min B0 (envHd ρ2).2.2.2.length + maxForwardJumps ∧
              i' ≤ B ∧ pub.2.1.length + optBytesLen pub.2.2.2 ≤ (envHd (envTl ρ2)).2.2.2.1.2.1.1.length + 8),
            (fun ρ2 (res : FsRS × ℕ × FsMsg ℓ) =>
              res.1.2.1 ≤ (envHd ρ2).2.2.1 + maxForwardJumps + 1 ∧
              res.1.2.2.length ≤ min B0 (envHd ρ2).2.2.2.length + maxForwardJumps ∧
              res.2.1 ≤ B ∧ res.2.2.1.2.1.length + optBytesLen res.2.2.1.2.2.2 ≤ (envHd (envTl ρ2)).2.2.2.1.2.1.1.length + 8),
            (fun _ x _ h => h x.1 x.2.1 x.2.2.1 x.2.2.2 rfl)
          · exact cpaFsE_op (.fsReceive B) _
              (cpaFsE_pair_eq (cpaFsE_snd_eq (cpaFsE_v0 _))
                (cpaFsE_pair_eq (cpaFsE_fst_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_v1 _))))
                  (cpaFsE_fst_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_v1 _)))))))
              hfsRecv
              (fun ρ2 _ ⟨⟨⟨_, hh0, _, hhdr', he', _⟩, _⟩, hext⟩ hx => by
                subst hx
                have hrsLe := (hh0.2.2.2.2.2.2.2.2 (envHd ρ2).1 (envHd ρ2).2 hext).2.1
                have hmul : (k + 1) * (maxForwardJumps + 1) = k * (maxForwardJumps + 1) + (maxForwardJumps + 1) :=
                  Nat.succ_mul k (maxForwardJumps + 1)
                exact ⟨lt_of_le_of_lt (by omega) hExtRsFit, hB0Fit, he'.1, hhdr'⟩)
              (fun _ _ _ _ hx h => by subst hx; exact h)
          · cpa_ret; cpa_noOp
            · exact fun _ _ _ => ⟨trivial, trivial⟩
            · intro ρ2 ⟨⟨⟨⟨_, hh0, hrsv0, _⟩, hrsvN⟩, _⟩, _⟩ _
              rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩
              exact ⟨none, hrsvN ▸ hrsv0, hh0.mono (Nat.le_succ k), fun _ _ _ hm => by cases hm⟩
          · cpa_ret; name_P Pcur
            have hOut3 : SOK Pcur (cpaFsE (.some (.some (.pair (.none : Expr OO _ (.opt (.base CKASort.rs)))
                (.snd (.var .zero))))))
                (fun ρ3 o => o = some (some (none, (envHd ρ3).2))) 0 :=
              cpaFsE_noOp (P := Pcur) _ (by rfl) (fun _ _ _ => ⟨trivial, trivial⟩)
                (fun ρ3 _ _ => by rcases ρ3 with _ | ⟨_, _⟩; rfl)
            have hExtVal : SOK Pcur (cpaFsE (.some (.pair (.fst (.var (.succ .zero))) (.fst (.var .zero))))) _ _ :=
              liftReE_some (liftReE_pair (liftReE_fst_eq (liftReE_v1 Pcur)) (liftReE_fst_eq (liftReE_v0 Pcur)))
            refine sok_post (liftReE_pair hOut3
              (fsHsSetExt_eq_sessOK (A := A) (Wd := Wd) (idOf := idOf) (B0 := B0)
                (cpaFsE_fst_eq (cpaFsE_v2 Pcur)) hExtVal)) ?_
            rintro ρ3 ⟨o, h1⟩ ⟨⟨⟨⟨_, hh0, hrsv0, _, he', _⟩, hrsvN⟩, hext⟩, h1r, h2r, h3r, h4r⟩ ⟨ho, ⟨_, ⟨⟨a1, b1⟩, ⟨e1, e2⟩, e3⟩, hh1⟩⟩
            rcases ρ3 with _ | ⟨⟨rs', idx', msg'⟩, _ | ⟨⟨ssE, rsE⟩, _ | ⟨⟨⟨c0, t0, s0, tr0, cnt0, sc0, ex0⟩, _⟩, _⟩⟩⟩
            simp only [envHd_cons, envTl_cons] at hh0 hrsv0 he' hrsvN hext h1r h2r h3r h4r ho e1 e2 hh1
            subst ho e1 e2 e3 hh1
            obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9⟩ := hh0
            have hssLe := (ha9 a1 rsE hext).1
            have hrsLe := (ha9 a1 rsE hext).2.1
            refine ⟨none, hrsvN ▸ hrsv0, ⟨ha1, by omega, ha3, by omega, ha5, by omega,
              fun x hx => let ⟨a, b, c, d, e⟩ := ha7 x hx; ⟨by omega, b, c, d, e⟩, by omega,
              fun ss0 rs0 hEq => ?_⟩, fun rsv' idx m hm => ?_⟩
            · injection hEq with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
              exact ⟨by omega, by have hmul : (k + 1) * (maxForwardJumps + 1) = k * (maxForwardJumps + 1) + (maxForwardJumps + 1) := Nat.succ_mul k (maxForwardJumps + 1); omega,
                Or.inr (le_trans h2r (Nat.add_le_add_right (Nat.min_le_left _ _) _))⟩
            · injection hm with hm; injection hm with hm
              obtain ⟨rfl, rfl, rfl⟩ := hm
              exact ⟨le_trans h3r hBLeNat, hRecMsgOK _ (by have := he'.1; omega), fun _ => rfl, fun _ hs => by cases hs⟩
      · cpa_caseOpt_a
          (fun ρ2 (res : Option (FsRS × ℕ × FsMsg ℓ)) => ∀ rs' i' pub m, res = some (rs', (i', (pub, m))) →
            rs'.2.1 ≤ (envHd ρ2).2.1 + maxForwardJumps + 1 ∧
            rs'.2.2.length ≤ min B0 (envHd ρ2).2.2.length + maxForwardJumps ∧
            i' ≤ B ∧ pub.2.1.length + optBytesLen pub.2.2.2 ≤ (envHd (envTl ρ2)).2.2.2.1.2.1.1.length + 8),
          (fun ρ2 (res : FsRS × ℕ × FsMsg ℓ) =>
            res.1.2.1 ≤ (envHd ρ2).2.1 + maxForwardJumps + 1 ∧
            res.1.2.2.length ≤ min B0 (envHd ρ2).2.2.length + maxForwardJumps ∧
            res.2.1 ≤ B ∧ res.2.2.1.2.1.length + optBytesLen res.2.2.1.2.2.2 ≤ (envHd (envTl ρ2)).2.2.2.1.2.1.1.length + 8),
          (fun _ x _ h => h x.1 x.2.1 x.2.2.1 x.2.2.2 rfl)
        · exact cpaFsE_op (.fsReceive B) _
            (cpaFsE_pair_eq (cpaFsE_v0 _)
              (cpaFsE_pair_eq (cpaFsE_fst_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_v1 _))))
                (cpaFsE_fst_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_v1 _)))))))
            hfsRecv
            (fun ρ2 _ ⟨⟨hP, _, hrsv0, hhdr', he', _⟩, hsome⟩ hx => by
              subst hx
              have hrsLe := hRsvBound _ _ hP (hsome ▸ hrsv0)
              have hmul : (k + 1) * (maxForwardJumps + 1) = k * (maxForwardJumps + 1) + (maxForwardJumps + 1) :=
                Nat.succ_mul k (maxForwardJumps + 1)
              exact ⟨lt_of_le_of_lt (by omega) hLocRsFit, hB0Fit, he'.1, hhdr'⟩)
            (fun _ _ _ _ hx h => by subst hx; exact h)
        · cpa_ret; cpa_noOp
          · exact fun _ _ _ => ⟨trivial, trivial⟩
          · intro ρ2 ⟨⟨⟨_, hh0, hrsv0, _⟩, hsome⟩, _⟩ _
            rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩
            exact ⟨some _, hsome ▸ hrsv0, hh0.mono (Nat.le_succ k), fun _ _ _ hm => by cases hm⟩
        · cpa_ret; cpa_noOp
          · exact fun _ _ _ => ⟨⟨trivial, trivial⟩, trivial⟩
          · intro ρ3 ⟨⟨⟨_, hh0, hrsv0, _, he', _⟩, hsome⟩, h1r, h2r, h3r, h4r⟩ _
            rcases ρ3 with _ | ⟨⟨rs', idx', msg'⟩, _ | ⟨rs0, _ | ⟨_, _⟩⟩⟩
            simp only [envHd_cons, envTl_cons] at hh0 hrsv0 he' hsome h1r h2r h3r h4r
            refine ⟨some rs0, hsome ▸ hrsv0, hh0.mono (Nat.le_succ k), fun rsv' idx m hm => ?_⟩
            change some (some (some rs', idx', msg')) = some (some (rsv', idx, m)) at hm
            injection hm with hm; injection hm with hm
            obtain ⟨rfl, rfl, rfl⟩ := hm
            refine ⟨le_trans h3r hBLeNat, hRecMsgOK _ (by have := he'.1; omega), (fun h => by cases h), fun rs1 hrs => ?_⟩
            injection hrs with hrs; subst hrs; exact ⟨rs0, rfl, h1r, h2r⟩
  · omega

/-- **`fsCommitC`**: pure `return (some newE, hE)` (`cost = Bnew + Bh`). -/
theorem fsCommitC_sessOK
    {Γ : List (FsT)}
    {P : FCtx Γ → Prop}
    {hE : Expr OO Γ (FsHsSrcTy ℓ Pt)}
    {ctxE : Expr OO Γ (cGsTy (FsVpSrcTy ℓ Pt))}
    {pE : Expr OO Γ .bool}
    {oldE newE : Expr OO Γ (FsVpSrcTy ℓ Pt)}
    {Qh : FCtx Γ → FsHs ℓ Pt → Prop}
    {Qnew : FCtx Γ → FsVp ℓ Pt → Prop}
    {Bh Bnew : ℕ}
    (hh : SOK P (cpaFsE hE) Qh Bh)
    (hnew : SOK P (cpaFsE newE) Qnew Bnew) :
    SOK P
      (cpaFsC (fsCommitC hE ctxE pE oldE newE))
      (fun ρ (y : Option (FsVp ℓ Pt) × FsHs ℓ Pt) => (∃ vp, y.1 = some vp ∧ Qnew ρ vp) ∧ Qh ρ y.2)
      (Bnew + Bh) :=
  (liftReE_pair (liftReE_some hnew) hh).conseq
    (fun _ h => h)
    (fun _ (y : Option (FsVp ℓ Pt) × FsHs ℓ Pt) _ ⟨⟨vp, hvp, hy1⟩, hh'⟩ => ⟨⟨vp, hy1, hvp⟩, hh'⟩)
    (by omega)

/-- **`rangeListC L`**: builds `[L - 1, ..., 0]` in `0` op-work (`cost = 0`), containing every `m < L`
and only `m < L`. -/
theorem rangeListC_sessOK (L : ℕ) (hL : Fits w L) (_hL1 : Fits w (L + 1))
    {Γ : List (FsT)}
    (P : FCtx Γ → Prop) :
    SOK P
      (cpaFsC (rangeListC (O' := OO) (I' := II) L))
      (fun _ (xs : List ℕ) => xs.length = L ∧ ∀ m, m ∈ xs ↔ m < L) 0 := by
  let accT : Ty (atomicSig ℓ Pt) := .prod .nat (.list .nat)
  let Inv : FCtx Γ → ℕ → (ℕ × List ℕ) → Prop :=
    fun _ j p => p.1 = j ∧ p.2.length = j ∧ ∀ m : ℕ, m ∈ p.2 ↔ m < j
  have hInit : SOK P
      (cpaFsE (.pair (.nat 0) (.nil : Expr OO Γ (.list .nat))))
      (fun ρ y => Inv ρ 0 y) 0 :=
    cpaFsE_noOp _ (by rfl)
      (fun _ _ _ => ⟨fits_zero, trivial⟩)
      (fun _ _ _ => ⟨rfl, rfl, fun _ => Iff.intro (fun h => by cases h) (fun h => absurd h (Nat.not_lt_zero _))⟩)
  have hStep : ∀ j < L,
      SOK
        (fun ρ' : Env (accT :: mapCtx (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) =>
          P (envTl ρ') ∧ Inv (envTl ρ') j (envHd ρ'))
        (cpaFsC (.ret (.pair (.add (.fst (.var .zero)) (.nat 1))
          (.cons (.fst (.var .zero)) (.snd (.var .zero))))))
        (fun ρ' y => Inv (envTl ρ') (j + 1) y) 0 := by
    intro j hj
    exact cpaFsE_noOp
      (Γ := .prod .nat (.list .nat) :: Γ)
      (.pair (.add (.fst (.var .zero)) (.nat 1))
        (.cons (.fst (.var .zero)) (.snd (.var .zero))))
      rfl
      (fun ρ' ⟨_, hc, hlen, _⟩ _ => by
        rcases ρ' with _ | ⟨⟨c, xs⟩, _⟩
        change c = j at hc
        change xs.length = j at hlen
        simp only [fsPureAuxBundle, compilePureAuxExpr, Computational.Proofs.ReductionDsl.MacroLift.mapVarAux,
          exprFitsW, Expr.eval, env_get_zero]
        have hjFit : Fits w (c + 1) := by rw [hc]; exact lt_of_le_of_lt (by omega) hL
        have hxsFit : Fits w (xs.length + 1) := by rw [hlen]; exact lt_of_le_of_lt (by omega) hL
        exact ⟨⟨trivial, fits_one hw0, hjFit⟩, trivial, trivial, hxsFit⟩)
      (fun ρ' ⟨_, hc, hlen, hmem⟩ _ => by
        rcases ρ' with _ | ⟨⟨c, xs⟩, _⟩
        change ℕ at c; change List ℕ at xs
        change c = j at hc
        change xs.length = j at hlen
        change (∀ m, m ∈ xs ↔ m < j) at hmem
        simp only [fsPureAuxBundle, compilePureAuxExpr, Computational.Proofs.ReductionDsl.MacroLift.mapVarAux,
          Expr.eval, env_get_zero, Inv]
        subst hc
        refine ⟨rfl, by simp only [List.length_cons, hlen], fun m => ?_⟩
        simp only [List.mem_cons, hmem]
        omega)

  have hIter := liftReC_iter (t := accT) L hL Inv hInit hStep
  exact (SessOK.bind hIter
    ((liftReE_snd_eq (liftReE_v0 _)).conseq (fun _ h => h)
      (fun _ ys ⟨_, _, hlen, hmem⟩ hEq => by subst hEq; exact ⟨hlen, hmem⟩) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- **`unliftVRE L`**: pure `foldrB L` building the unlifted receiver table `vR'` in `0` op-work. -/
theorem unliftVRE_sessOK (L : ℕ) (hL : Fits w L)
    {Γ : List (FsT)}
    {P : FCtx Γ → Prop}
    {vRE : Expr OO Γ (.tbl (.opt (.opt (.base CKASort.rs))))}
    {rsExtE : Expr OO Γ (.opt (.base CKASort.rs))}
    {rngE : Expr OO Γ (.list .nat)}
    {QvR : FCtx Γ →
      (ℕ → Option (Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote)) → Prop}
    {Qext : FCtx Γ →
      Option FsRS → Prop}
    {BvR Bext Brng : ℕ}
    (hvR : SOK P (cpaFsE vRE) QvR BvR)
    (hext : SOK P (cpaFsE rsExtE) Qext Bext)
    (hrng : SOK P (cpaFsE rngE)
      (fun _ (xs : List ℕ) => xs.length = L ∧ ∀ m, m ∈ xs ↔ m < L) Brng) :
    SOK P (cpaFsE (unliftVRE L vRE rsExtE rngE))
      (fun ρ (vR' : ℕ → Option FsRS) => ∃ vR0 rsExt0, QvR ρ vR0 ∧ Qext ρ rsExt0 ∧
        ∀ m, vR' m =
          if m < L then
            match vR0 m with
            | none => none
            | some none => rsExt0
            | some (some rs) => some rs
          else none)
      (BvR + Bext + Brng) := by
  dsimp only [unliftVRE]
  refine cpaFsE_let_noOp (liftReE_pair (liftReE_pair hvR hext) hrng) rfl ?_ ?_ (by omega)
  · intro ρ' _ _
    rcases ρ' with _ | ⟨⟨⟨vR0, rsExt0⟩, rng0⟩, _⟩
    dsimp only [unliftEntryE, compilePureAuxExpr,
      Computational.Proofs.ReductionDsl.MacroLift.mapVarAux,
      exprFitsW, Expr.eval, Expr.v0, Expr.v1, Expr.v2]
    refine ⟨hL, trivial, trivial, fun _ _ _ =>
      ⟨trivial, trivial, ⟨⟨trivial, trivial⟩, trivial⟩, trivial, ?_⟩⟩
    split
    · exact trivial
    · refine ⟨trivial, ?_⟩
      split <;> exact trivial
  · intro ρ' ⟨_, ⟨hvR0, hext0⟩, hlen, hmem⟩ _
    rcases ρ' with _ | ⟨⟨⟨vR0, rsExt0⟩, rng0⟩, _⟩
    change List ℕ at rng0
    change rng0.length = L at hlen
    change ∀ m, m ∈ rng0 ↔ m < L at hmem
    have htk : rng0.take L = rng0 := List.take_of_length_le hlen.le
    refine ⟨vR0, rsExt0, hvR0, hext0, fun m => ?_⟩
    simp only [fsPureAuxBundle, unliftEntryE, compilePureAuxExpr,
      Computational.Proofs.ReductionDsl.MacroLift.mapVarAux,
      Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_zero, env_get_succ]
    rw [htk]
    refine (foldr_tset_eval none _ rng0 m).trans ?_
    by_cases hm : m < L
    · have hmMem : m ∈ rng0 := (hmem m).mpr hm
      simp only [hm, hmMem, ↓reduceIte]
      cases vR0 m with
      | none => rfl
      | some inner => cases inner <;> rfl
    · have hmNotMem : m ∉ rng0 := fun hc => hm ((hmem m).mp hc)
      simp only [hm, hmNotMem, ↓reduceIte]

private abbrev FsRevealArgSrcTy (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  .prod (FsHsSrcTy ℓ Pt) (FsVpSrcTy ℓ Pt)

private abbrev FsSsStepSrcTy (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  .prod (.opt (.opt (.base CKASort.ss))) (FsHsSrcTy ℓ Pt)

private abbrev FsRsExtStepSrcTy (ℓ : ℕ) (Pt : Type) : Ty (FsSig ℓ Pt) :=
  .prod (.opt (.opt (.base CKASort.rs))) (FsHsSrcTy ℓ Pt)

@[expose] def FsRevealVpPre {Pt : Type} [BitCodec Pt]
    (k k_vp tStar : ℕ) (vp : FsVp 0 Pt) : Prop :=
  let (_id, _root, vS, vR, _γ, _tcur, tcurNat) := vp
  (∀ o ss, vS = some o → o = some ss → ss.2 ≤ k) ∧
  (∀ ep, tcurNat < ep → vR ep = none) ∧
  (∀ ep, vR ep = some none → ep = tStar) ∧
  vrSkSum vp ≤ k_vp * maxForwardJumps ∧
  tcurNat ≤ k_vp



set_option maxHeartbeats 800000 in
/-- **`fsRevealC L ⟨false, tL, tStar⟩`** (privacy mode `mo.auth = false`):
preserves `FsHsInv`, and on `some ps` establishes:
1. `∀ m > ps.2.2.2.2.2.2, ps.2.2.2.1 m = none` (`Fig8RMatch` on `.cr`!),
2. `ps.2.2.2.2.2.2 ≤ k` (`tc ≤ k`), `ss.2 ≤ natCap + k`,
3. via **`SessOK.conseq_valFitsW`**, every reachable `rs` at `ep ≤ tc` has `rs.2.1 < 2 ^ w` and
   `∀ e ∈ rs.2.2, e.1 < 2 ^ w`,
4. at `tStar`, either `|encode (fsRecvStOfV rs)| ≤ crBits` or `rs.2.2.length ≤ max (k * maxForwardJumps) (B0 + maxForwardJumps)`,
5. across all `ep ≤ tc` with `ep ≠ tStar`, total skipped keys `≤ k * maxForwardJumps`! -/
theorem fsRevealC_priv_sessOK (L : ℕ) (tL : Option ℕ) (tStar : ℕ)
    (hL : Fits w L) (hL1 : Fits w (L + 1)) (htStar : Fits w tStar)
    {qep k k_vp trRawCap ptCap natCap crBits Bcs Bcr : ℕ}
    (hkLtL : k_vp < L)
    (hcs : SOK (fun _ => True)
      (liftFsC ((MB).queryMacro FSHdrTag.cs))
      (fun _ (y : Option FsSS) => ∀ ss, y = some ss → ss.2 ≤ natCap) Bcs)
    (hcr : SOK (fun _ => True)
      (liftFsC ((MB).queryMacro FSHdrTag.cr))
      (fun _ (y : Option (FsSS × FsRS)) => ∀ ss rs, y = some (ss, rs) →
        ss.2 ≤ natCap ∧
        rs.2.1 ≤ natCap ∧
        (BitCodec.encode (fsRecvStOfV (ℓ := ℓ) (Pt := Pt) rs)).length ≤ crBits) Bcr)
    {Γ : List (FsT)}
    {P : FCtx Γ → Prop}
    {hE : Expr OO Γ (FsHsSrcTy ℓ Pt)}
    {ctxE : Expr OO Γ (cGsTy (FsVpSrcTy ℓ Pt))}
    {pE : Expr OO Γ .bool}
    {vpE : Expr OO Γ (FsVpSrcTy ℓ Pt)}
    {Bh Bvp : ℕ}
    (hh : SOK P (cpaFsE hE)
      (fun _ h => FsHsInv qep k tStar trRawCap ptCap natCap B0 crBits h) Bh)
    (hvp : SOK P (cpaFsE vpE)
      (fun _ vp => FsRevealVpPre k k_vp tStar vp) Bvp) :
    SOK P
      (cpaFsC (fsRevealC L ⟨false, tL, tStar⟩ hE ctxE pE vpE))
      (fun _ (y : Option (FsPs Pt) × FsHs ℓ Pt) =>
        FsHsInv qep k tStar trRawCap ptCap natCap B0 crBits y.2 ∧
        (∀ ps, y.1 = some ps →
          let (_p, (_rk, (vs?, (vrTbl, (_γv, (_cur?, tc)))))) := ps
          tc ≤ k_vp ∧
          Fits w tc ∧
          (∀ m, tc < m → vrTbl m = none) ∧
          (∀ ss, vs? = some ss → ss.2 ≤ natCap + k) ∧
          (∀ ep ≤ tc, ∀ rck ri sk, vrTbl ep = some (rck, (ri, sk)) →
            Fits w ri ∧ ∀ e ∈ sk, Fits w e.1) ∧
          (∀ rs, vrTbl tStar = some rs →
            (BitCodec.encode (fsRecvStOfV (ℓ := ℓ) (Pt := Pt) rs)).length ≤ crBits ∨
              rs.2.2.length ≤ max (k_vp * maxForwardJumps) (B0 + maxForwardJumps)) ∧
          ((List.range (tc + 1)).map fun ep =>
            if ep = tStar then 0 else
              match vrTbl ep with | none => 0 | some (_, (_, sk)) => sk.length).sum ≤
            k_vp * maxForwardJumps))
      (Bh + Bvp + Bcs + Bcr) := by
  let Qraw : (Option (FsPs Pt) × FsHs ℓ Pt) → Prop := fun y =>
    FsHsInv qep k tStar trRawCap ptCap natCap B0 crBits y.2 ∧
    (∀ ps, y.1 = some ps →
      let (_p, (_rk, (vs?, (vrTbl, (_γv, (_cur?, tc)))))) := ps
      tc ≤ k_vp ∧
      (∀ m, tc < m → vrTbl m = none) ∧
      (∀ ss, vs? = some ss → ss.2 ≤ natCap + k) ∧
      (∀ rs, vrTbl tStar = some rs →
        (BitCodec.encode (fsRecvStOfV (ℓ := ℓ) (Pt := Pt) rs)).length ≤ crBits ∨
          rs.2.2.length ≤ max (k_vp * maxForwardJumps) (B0 + maxForwardJumps)) ∧
      ((List.range (tc + 1)).map fun ep =>
        if ep = tStar then 0 else
          match vrTbl ep with | none => 0 | some (_, (_, sk)) => sk.length).sum ≤
        k_vp * maxForwardJumps)
  have hRawAll : SOK P (cpaFsC (fsRevealC L ⟨false, tL, tStar⟩ hE ctxE pE vpE))
      (fun _ y => Qraw y) (Bh + Bvp + Bcs + Bcr) := by
    dsimp only [fsRevealC]
    apply sok_le
    · cpa_bind_a (fun _ (v : FsHs ℓ Pt × FsVp ℓ Pt) =>
        FsHsInv qep k tStar trRawCap ptCap natCap B0 crBits v.1 ∧ FsRevealVpPre k k_vp tStar v.2)
      · cpa_ret; exact liftReE_pair hh hvp
      · cpa_bind_a (fun _ (y : Option (Option FsSS) × FsHs ℓ Pt) =>
          FsHsInv qep k tStar trRawCap ptCap natCap B0 crBits y.2 ∧
          (∀ ss?, y.1 = some ss? → ∀ ss, ss? = some ss → ss.2 ≤ natCap + k))
        · cpa_caseOpt_a
            (fun ρ1 o => o = (envHd ρ1).2.2.2.1),
            (fun ρ1 ssv => (envHd ρ1).2.2.2.1 = some ssv),
            (fun _ _ _ h => h.symm)
          · cpa_noOp
            · intro _ _ _; exact trivial
            · intro ρ1 _ _; rcases ρ1 with _ | ⟨⟨_, _, _, _, _, _, _⟩, _⟩; rfl
          · cpa_ret; cpa_noOp
            · intro _ _ _; exact ⟨trivial, trivial⟩
            · intro ρ1 ⟨⟨_, hh0, _⟩, _⟩ _; rcases ρ1 with _ | ⟨_, _⟩
              exact ⟨hh0, fun ss? h => by injection h with h; subst h; intro _ hs; cases hs⟩
          · cpa_caseOpt_a
              (fun ρ2 o => o = envHd ρ2),
              (fun ρ2 ss => envHd ρ2 = some ss),
              (fun _ _ _ h => h.symm)
            · exact liftReE_v0 _
            · cpa_caseOpt_a
                (fun ρ2 o => o = (envHd (envTl ρ2)).1.2.2.2.2.2.2),
                (fun ρ2 p => (envHd (envTl ρ2)).1.2.2.2.2.2.2 = some p),
                (fun _ _ _ h => h.symm)
              · cpa_noOp
                · intro _ _ _; exact trivial
                · intro ρ2 _ _; rcases ρ2 with _ | ⟨_, _ | ⟨⟨⟨_, _, _, _, _, _, _⟩, _⟩, _⟩⟩; rfl
              · cpa_bind_a (fun _ (y : Option FsSS) => ∀ ss, y = some ss → ss.2 ≤ natCap)
                · exact cpaFsC_query FSHdrTag.cs (.unit : Expr OO _ .unit) (cpaFsE_unit _) hcs (fun _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
                · cpa_caseOpt_a
                    (fun ρ3 o => ∀ ss, o = some ss → ss.2 ≤ natCap),
                    (fun _ ss => ss.2 ≤ natCap),
                    (fun _ ss _ h => h ss rfl)
                  · exact sok_post (liftReE_v0 _) (fun _ _ ⟨_, h⟩ hEq => hEq ▸ h)
                  · cpa_ret; cpa_noOp
                    · intro _ _ _; exact ⟨trivial, trivial⟩
                    · intro ρ3 ⟨⟨⟨⟨⟨⟨_, hh0, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ _; rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact ⟨hh0, fun _ h => by cases h⟩
                  · cpa_ret; cpa_noOp
                    · intro _ _ _; exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
                    · intro ρ4 hP _
                      rcases ρ4 with _ | ⟨ss0, _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, _, _, _, _, _, _⟩, _⟩, _⟩⟩⟩⟩
                      obtain ⟨⟨⟨⟨⟨⟨_, hh0, _⟩, _⟩, _⟩, _⟩, _⟩, hss⟩ := hP
                      simp only [envHd_cons] at hss
                      exact ⟨hh0, fun ss? h => by injection h with h; subst h; intro _ hs; injection hs with hs; subst hs; simp only [compilePureAuxExpr, Expr.v0, Expr.eval, env_get_zero, Computational.Proofs.ReductionDsl.MacroLift.mapVarAux]; exact Nat.le_trans hss (Nat.le_add_right _ _)⟩
              · cpa_ret; cpa_noOp
                · intro _ _ _; exact ⟨trivial, trivial⟩
                · intro ρ3 ⟨⟨⟨⟨_, hh0, _⟩, _⟩, _⟩, hext⟩ _
                  rcases ρ3 with _ | ⟨⟨ss0, rs0⟩, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
                  have hss := (hh0.2.2.2.2.2.2.2.2 ss0 rs0 hext).1
                  exact ⟨hh0, fun ss? h => by injection h with h; subst h; intro _ hs; injection hs with hs; subst hs; exact hss⟩
            · cpa_ret; cpa_noOp
              · intro _ _ _; exact ⟨trivial, trivial⟩
              · intro ρ3 ⟨⟨⟨_, hh0, hvp0⟩, hvs⟩, hss⟩ _
                rcases ρ3 with _ | ⟨ss0, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
                simp only [envHd_cons] at hvs hss
                have hle := hvp0.1 _ ss0 hvs hss
                exact ⟨hh0, fun ss? h => by injection h with h; subst h; intro _ hs; injection hs with hs; subst hs; simp only [compilePureAuxExpr, Expr.v0, Expr.eval, env_get_zero, Computational.Proofs.ReductionDsl.MacroLift.mapVarAux]; omega⟩
        · cpa_caseOpt_a
            (fun ρ2 o => ∀ ss?, o = some ss? → ∀ ss, ss? = some ss → ss.2 ≤ natCap + k),
            (fun _ ss? => ∀ ss, ss? = some ss → ss.2 ≤ natCap + k),
            (fun _ ss? _ h => h ss? rfl)
          · exact sok_post (liftReE_fst (liftReE_v0 _)) (fun _ _ ⟨_, _, h⟩ ⟨_, heq, hf⟩ => by subst heq; subst hf; exact h)
          · cpa_ret; cpa_noOp
            · intro _ _ _; exact ⟨trivial, trivial⟩
            · intro ρ2 ⟨⟨_, hh1, _⟩, _⟩ _; rcases ρ2 with _ | ⟨_, _⟩; exact ⟨hh1, fun _ h => by cases h⟩
          · cpa_bind_a (fun ρ3 (yh : Option (Option FsRS) × FsHs ℓ Pt) =>
              FsHsInv qep k tStar trRawCap ptCap natCap B0 crBits yh.2 ∧
              (∀ rsExt, yh.1 = some rsExt →
                (envHd (envTl (envTl ρ3))).2.2.2.2.1 tStar = some none →
                ∀ rs, rsExt = some rs →
                  (BitCodec.encode (fsRecvStOfV (ℓ := ℓ) (Pt := Pt) rs)).length ≤ crBits ∨
                    rs.2.2.length ≤ B0 + maxForwardJumps))
            · cpa_caseOpt_a
                (fun ρ3 o => o = (envHd (envTl (envTl ρ3))).2.2.2.2.1 tStar),
                (fun ρ3 rsv => (envHd (envTl (envTl ρ3))).2.2.2.2.1 tStar = some rsv),
                (fun _ _ _ h => h.symm)
              · cpa_noOp
                · intro _ _ _; exact ⟨trivial, htStar⟩
                · intro ρ3 _ _; rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, _, _, _, _⟩, _⟩⟩⟩; rfl
              · cpa_ret; cpa_noOp
                · intro _ _ _; exact ⟨trivial, trivial⟩
                · intro ρ3 ⟨⟨⟨_, hh1, _⟩, _⟩, hno⟩ _; rcases ρ3 with _ | ⟨_, _ | ⟨_, _⟩⟩
                  exact ⟨hh1, fun _ _ hsn => by rw [← hno] at hsn; cases hsn⟩
              · cpa_caseOpt_a
                  (fun ρ4 o => o = envHd ρ4),
                  (fun ρ4 rs => envHd ρ4 = some rs),
                  (fun _ _ _ h => h.symm)
                · exact liftReE_v0 _
                · cpa_caseOpt_a
                    (fun ρ4 o => o = (envHd (envTl (envTl ρ4))).2.2.2.2.2.2.2),
                    (fun ρ4 p => (envHd (envTl (envTl ρ4))).2.2.2.2.2.2.2 = some p),
                    (fun _ _ _ h => h.symm)
                  · cpa_noOp
                    · intro _ _ _; exact trivial
                    · intro ρ4 _ _; rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, ⟨_, _, _, _, _, _, _⟩⟩, _⟩⟩⟩; rfl
                  · cpa_ite_a (fun _ b => b = false)
                    · exact liftReE_bool _ false
                    · cpa_ret; cpa_noOp
                      · intro _ _ _; exact ⟨trivial, trivial⟩
                      · intro _ h _; cases h.2
                    · cpa_bind_a (fun _ (y : Option (FsSS × FsRS)) => ∀ ss rs, y = some (ss, rs) →
                        ss.2 ≤ natCap ∧ rs.2.1 ≤ natCap ∧ (BitCodec.encode (fsRecvStOfV (ℓ := ℓ) (Pt := Pt) rs)).length ≤ crBits)
                      · exact cpaFsC_query FSHdrTag.cr (.unit : Expr OO _ .unit) (cpaFsE_unit _) hcr (fun _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
                      · cpa_caseOpt_a
                          (fun ρ5 o => ∀ ss rs, o = some (ss, rs) →
                            ss.2 ≤ natCap ∧ rs.2.1 ≤ natCap ∧ (BitCodec.encode (fsRecvStOfV (ℓ := ℓ) (Pt := Pt) rs)).length ≤ crBits),
                          (fun _ p => p.1.2 ≤ natCap ∧ p.2.2.1 ≤ natCap ∧
                            (BitCodec.encode (fsRecvStOfV (ℓ := ℓ) (Pt := Pt) p.2)).length ≤ crBits),
                          (fun _ p _ h => h p.1 p.2 rfl)
                        · exact sok_post (liftReE_v0 _) (fun _ _ ⟨_, h⟩ hEq => hEq ▸ h)
                        · cpa_ret; cpa_noOp
                          · intro _ _ _; exact ⟨trivial, trivial⟩
                          · intro ρ5 ⟨⟨⟨⟨⟨⟨⟨⟨_, hh1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ _
                            rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact ⟨hh1, fun _ h => by cases h⟩
                        · cpa_ret; cpa_noOp
                          · intro _ _ _
                            simp only [fsHsSetExt, compilePureAuxExpr, exprFitsW]
                            exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
                          · intro ρ6 hP _
                            rcases ρ6 with _ | ⟨⟨ss0, rs0⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, ⟨_, _, _, _, _, _, _⟩⟩, _⟩⟩⟩⟩⟩
                            obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hh1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hss, hrs, hcrB⟩ := hP
                            simp only [envHd_cons] at hss hrs hcrB
                            obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := hh1
                            simp only [fsHsSetExt, compilePureAuxExpr, Expr.v0, Expr.eval,
                              env_get_zero, Computational.Proofs.ReductionDsl.MacroLift.mapVarAux]
                            refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, fun ss1 rs1 hEq => ?_⟩, fun rsExt hEq _ rs hrs' => ?_⟩
                            · injection hEq with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
                              exact ⟨Nat.le_trans hss (Nat.le_add_right _ _), Nat.le_trans hrs (Nat.le_add_right _ _), Or.inl hcrB⟩
                            · cases hEq; cases hrs'; exact Or.inl hcrB
                  · cpa_ret; cpa_noOp
                    · intro _ _ _; exact ⟨trivial, trivial⟩
                    · intro ρ5 hP _
                      rcases ρ5 with _ | ⟨⟨ss0, rs0⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
                      obtain ⟨⟨⟨⟨⟨_, hh1, _⟩, _⟩, _⟩, _⟩, hext⟩ := hP
                      simp only [envHd_cons, envTl_cons] at hext
                      simp only [compilePureAuxExpr, Expr.v0, Expr.eval,
                        env_get_zero, Computational.Proofs.ReductionDsl.MacroLift.mapVarAux]
                      have hcrOr := (hh1.2.2.2.2.2.2.2.2 ss0 rs0 hext).2.2
                      exact ⟨hh1, fun rsExt hEq _ rs hrs => by cases hEq; cases hrs; exact hcrOr⟩
                · cpa_ret; cpa_noOp
                  · intro _ _ _; exact ⟨trivial, trivial⟩
                  · intro ρ5 ⟨⟨⟨⟨_, hh1, _⟩, _⟩, hsn1⟩, hsome⟩ _
                    rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
                    simp only [envHd_cons, envTl_cons] at hh1 hsn1 hsome
                    exact ⟨hh1, fun _ _ hsn2 => by simp only [envHd_cons, envTl_cons] at hsn2; rw [hsn1] at hsn2; cases hsn2; cases hsome⟩
            · cpa_caseOpt_a
                (fun ρ4 o => ∀ rsExt, o = some rsExt →
                  (envHd (envTl (envTl (envTl ρ4)))).2.2.2.2.1 tStar = some none →
                  ∀ rs, rsExt = some rs →
                    (BitCodec.encode (fsRecvStOfV (ℓ := ℓ) (Pt := Pt) rs)).length ≤ crBits ∨
                      rs.2.2.length ≤ B0 + maxForwardJumps),
                (fun ρ4 rsExt =>
                  (envHd (envTl (envTl (envTl ρ4)))).2.2.2.2.1 tStar = some none →
                  ∀ rs, rsExt = some rs →
                    (BitCodec.encode (fsRecvStOfV (ℓ := ℓ) (Pt := Pt) rs)).length ≤ crBits ∨
                      rs.2.2.length ≤ B0 + maxForwardJumps),
                (fun _ rsExt _ h => h rsExt rfl)
              · exact sok_post (liftReE_fst (liftReE_v0 _)) (fun _ _ ⟨_, _, h⟩ ⟨_, heq, hf⟩ => hf ▸ heq ▸ h)
              · cpa_ret
                exact sok_post (liftReE_pair (liftReE_none _) (liftReE_snd_eq (liftReE_v0 _)))
                  (fun _ _ ⟨⟨_, hh2, _⟩, _⟩ ⟨ho, hh⟩ => ⟨hh ▸ hh2, fun _ hs => by rw [ho] at hs; cases hs⟩)
              · cpa_bind_a (fun _ (xs : List ℕ) => xs.length = L ∧ ∀ m, m ∈ xs ↔ m < L)
                · exact rangeListC_sessOK (A := A) (Wd := Wd) (idOf := idOf) (B0 := B0)
                    (Γ := (.opt (.base CKASort.rs)) :: (.prod (.opt (.opt (.base CKASort.rs))) (FsHsSrcTy ℓ Pt)) ::
                      (.opt (.base CKASort.ss)) :: (.prod (.opt (.opt (.base CKASort.ss))) (FsHsSrcTy ℓ Pt)) ::
                      (.prod (FsHsSrcTy ℓ Pt) (FsVpSrcTy ℓ Pt)) :: Γ) L hL hL1 _
                · cpa_ret; name_P Pcur
                  have hVp6 : SOK Pcur (cpaFsE (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
                      (fun ρ6 v => v = (envHd (envTl (envTl (envTl (envTl (envTl ρ6)))))).2) 0 :=
                    liftReE_snd_eq (liftReE_v5 Pcur)
                  have hUnlift6 := unliftVRE_sessOK (A := A) (Wd := Wd) L hL
                    (cpaFsE_noOp (A := A) (Wd := Wd) (idOf := idOf) (B0 := B0) (P := Pcur)
                      (Q := fun ρ6 vR0 => vR0 = (envHd (envTl (envTl (envTl (envTl (envTl ρ6)))))).2.2.2.2.1)
                      (vpVR (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))) rfl (fun _ _ _ => trivial)
                      (fun ρ6 _ _ => by rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, ⟨_, _, _, _, _⟩⟩, _⟩⟩⟩⟩⟩⟩; rfl))
                    (cpaFsE_v1 Pcur)
                    (sok_post (cpaFsE_v0 Pcur) (fun _ _ ⟨_, hlen, hmem⟩ hEq => by subst hEq; exact ⟨hlen, hmem⟩))
                  have hRealP : SOK Pcur (cpaFsE (realPartyE
                      (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
                      (vpΓ (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
                      (vpRoot (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
                      (.var (.succ (.succ (.succ .zero))))
                      (unliftVRE L (vpVR (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
                        (.var (.succ .zero)) (.var .zero))))
                      (fun ρ6 (ps : FsPs Pt) =>
                        let vp0 := (envHd (envTl (envTl (envTl (envTl (envTl ρ6)))))).2
                        ps.2.2.1 = envHd (envTl (envTl (envTl ρ6))) ∧
                        ps.2.2.2.2.2.2 = vp0.2.2.2.2.2.2 ∧
                        (∀ m, ps.2.2.2.1 m =
                          if m < L then match vp0.2.2.2.1 m with | none => none | some none => envHd (envTl ρ6) | some (some rs) => some rs
                          else none)) 0 := by
                    dsimp only [realPartyE]
                    refine cpaFsE_let_noOp
                      (liftReE_pair hVp6 (liftReE_pair (liftReE_fst_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq (liftReE_snd_eq hVp6)))))
                        (liftReE_pair (liftReE_fst_eq (liftReE_snd_eq hVp6)) (liftReE_pair (liftReE_v3 _) hUnlift6))))
                      rfl (fun _ _ _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩) ?_ (by omega)
                    intro ρ' ⟨_, e1, _, _, e4, vR0, rsExt0, e5, e6, htbl⟩ _
                    rcases ρ' with _ | ⟨⟨vp0, _, _, vS0, vR0'⟩, ρ6⟩
                    subst e5 e6; exact ⟨e4, congrArg (fun x => x.2.2.2.2.2.2) e1, htbl⟩
                  refine sok_post (liftReE_pair (liftReE_some hRealP) (liftReE_snd_eq (liftReE_v2 _))) ?_
                  intro ρ6 ⟨o, h2⟩ ⟨⟨⟨⟨⟨⟨_, _, hvp0⟩, _, _⟩, hssReal⟩, hh2, _⟩, hrsExt⟩, _⟩ ⟨⟨ps0, ⟨hvsEq, htcEq, htbl⟩, eo⟩, eh2⟩
                  subst eo eh2; refine ⟨hh2, fun ps hps => ?_⟩
                  injection hps with hps; subst hps
                  rcases ps0 with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
                  dsimp only at hvsEq htcEq htbl ⊢
                  obtain ⟨_, hvpAbove, hvpExtOnly, hvpSk, hvpTc⟩ := hvp0
                  have htcLe : tc ≤ k_vp := htcEq ▸ hvpTc
                  refine ⟨htcLe, fun m hm => ?_, fun ss hss => hssReal ss (hvsEq ▸ hss), fun rs hrs => ?_, ?_⟩
                  · rw [htbl m]
                    split_ifs with hmL
                    · rw [hvpAbove m (htcEq ▸ hm)]
                    · rfl
                  · rw [htbl tStar] at hrs; split_ifs at hrs with htL'
                    cases hvStar : (envHd (envTl (envTl (envTl (envTl (envTl ρ6)))))).2.2.2.2.1 tStar with
                    | none => rw [hvStar] at hrs; cases hrs
                    | some inner =>
                      cases inner with
                      | none =>
                        rw [hvStar] at hrs
                        rcases hrsExt hvStar rs hrs with hcrB | hb0
                        · exact Or.inl hcrB
                        · exact Or.inr (le_trans hb0 (Nat.le_max_right _ _))
                      | some rsLoc =>
                        rw [hvStar] at hrs; injection hrs with hrs; subst hrs
                        rcases rsLoc with ⟨rckL, riL, skL⟩
                        have htLeTc : tStar ≤ (envHd (envTl (envTl (envTl (envTl (envTl ρ6)))))).2.2.2.2.2.2.2 := by
                          by_contra hgt; have hno := hvpAbove tStar (Nat.lt_of_not_le hgt); rw [hvStar] at hno; cases hno
                        have hleSum : skL.length ≤ vrSkSum (envHd (envTl (envTl (envTl (envTl (envTl ρ6)))))).2 := by
                          let vpStar : FsVp 0 Pt := (envHd (envTl (envTl (envTl (envTl (envTl ρ6)))))).2
                          let f : ℕ → ℕ := fun ep => match vpStar.2.2.2.1 ep with | some (some (_, (_, sk))) => sk.length | _ => 0
                          have hfx : f tStar = skL.length := by dsimp only [f]; rw [hvStar]
                          rw [← hfx]; exact List.le_sum_of_mem (List.mem_map_of_mem (f := f) (List.mem_range.mpr (Nat.lt_succ_of_le htLeTc)))
                        exact Or.inr (le_trans (le_trans hleSum hvpSk) (Nat.le_max_left _ _))
                  · let vp0 : FsVp 0 Pt := (envHd (envTl (envTl (envTl (envTl (envTl ρ6)))))).2
                    let fR : ℕ → ℕ := fun ep => match vp0.2.2.2.1 ep with | some (some (_, (_, sk))) => sk.length | _ => 0
                    have hsumLe : ∀ xs : List ℕ,
                        (∀ ep ∈ xs, (if ep = tStar then 0 else match vrTbl ep with | none => 0 | some (_, (_, sk)) => sk.length) ≤ fR ep) →
                        (xs.map fun ep => if ep = tStar then 0 else match vrTbl ep with | none => 0 | some (_, (_, sk)) => sk.length).sum ≤
                        (xs.map fR).sum := by
                      intro xs hxs; induction xs with
                      | nil => exact le_rfl
                      | cons x tl ih => simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (hxs x List.mem_cons_self) (ih fun y hy => hxs y (List.mem_cons_of_mem x hy))
                    have h1 := hsumLe (List.range (tc + 1)) fun ep hep => by
                      have hepL : ep < L := lt_of_le_of_lt (le_trans (Nat.lt_succ_iff.mp (List.mem_range.mp hep)) htcLe) hkLtL
                      dsimp only [fR]; by_cases heq : ep = tStar
                      · simp only [heq, ↓reduceIte]; exact Nat.zero_le _
                      · simp only [heq, ↓reduceIte, htbl ep, hepL, ↓reduceIte]
                        cases hvep : vp0.2.2.2.1 ep with
                        | none => exact le_rfl
                        | some inner => cases inner with
                          | none => exact absurd (hvpExtOnly ep hvep) heq
                          | some _ => exact le_rfl
                    have h2 : ((List.range (tc + 1)).map fR).sum ≤ k_vp * maxForwardJumps := by
                      rw [htcEq]; exact hvpSk
                    refine le_trans ?_ h2
                    refine le_trans (le_of_eq ?_) h1
                    congr 1; apply List.map_congr_left; intro ep _; split_ifs
                    · rfl
                    · cases vrTbl ep <;> rfl
    · omega
  refine SessOK.conseq_valFitsW hRawAll (fun _ h => h) ?_ le_rfl
  intro _ ⟨o, h2⟩ _ _ ⟨hValOpt, _⟩ ⟨hh2, hpsRaw⟩
  refine ⟨hh2, fun ps hps => ?_⟩; subst hps
  rcases ps with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
  obtain ⟨htcLe, hAbove, hvs, hStar, hSkSum⟩ := hpsRaw (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc)))))) rfl
  obtain ⟨_, _, _, hVrVal, _, _, htcFit⟩ := hValOpt
  refine ⟨htcLe, htcFit, hAbove, hvs, fun ep hepLe rck ri sk hvrEp => ?_, hStar, hSkSum⟩
  have hEntryFit := hVrVal ep (lt_of_le_of_lt hepLe htcFit)
  dsimp only at hEntryFit; rw [hvrEp] at hEntryFit
  exact ⟨hEntryFit.2.1, fun e he => (hEntryFit.2.2.2 e he).1⟩

/-! ## §3. Phase Endpoints (`initFSEStateC`, `privValidUniE`, `redFSPrivUni*` `finish`) -/

/-- **`initFSEStateC L mo j bE`**: initializes both virtual parties (`FsVpInv 0 mo.tStar ptCap`),
`FSState` (`FsHsInv qep 0 mo.tStar ...`), and `cGsInitE` at `k = 0` (`esAbort = false`). -/
theorem initFSEStateC_sessOK (hw64 : 64 ≤ w) (L : ℕ) (mo : Mode) (j : ℕ)
    (hL : Fits w L) (hL1 : Fits w (L + 1)) (hj : Fits w j)
    (htStar : Fits w mo.tStar) (htH : Fits w mo.tH)
    {qep trRawCap ptCap natCap crBits bPtEq
      BsKr BsKc BlamI BprngInit Bup Bsi Bsk BcInitA BcInitB BfsInitS BfsInitR : ℕ}
    (hPtEq : PtEqH ptCap ptCap bPtEq)
    (hsKr : SOK (fun _ => True)
      (liftFsC ((MB).sampMacro CKASamp.kr))
      (fun _ _ => True) BsKr)
    (hsKc : SOK (fun _ => True)
      (liftFsC ((MB).sampMacro CKASamp.kc))
      (fun _ _ => True) BsKc)
    (hlamI : SOK (fun _ => True)
      (liftFsE ((MB).opMacro CKAOp.lamI))
      (fun _ (ik : Pt) => (BitCodec.encode ik).length ≤ ptCap) BlamI)
    (hprngInit : SOK (fun _ => True)
      (liftFsE ((MB).opMacro CKAOp.prngInit))
      (fun _ _ => True) BprngInit)
    (hup : SOK
      (fun ρ : Env [.prod BV256 PtT, .prod IdKey IdKey] =>
        (BitCodec.encode (envHd ρ).2).length ≤ ptCap)
      (liftFsE ((MB).opMacro CKAOp.prngUp))
      (fun _ _ => True) Bup)
    (hsi : SOK (fun _ => True)
      (liftFsC ((MB).sampMacro CKASamp.i))
      (fun _ (ir : Pt) => (BitCodec.encode ir).length ≤ ptCap) Bsi)
    (hsk : SOK (fun _ => True)
      (liftFsC ((MB).sampMacro CKASamp.k))
      (fun _ _ => True) Bsk)
    (hcInitA : SOK (fun _ => True)
      (liftFsE ((MB).opMacro CKAOp.ckaInitA))
      (fun _ (g : FsΓ Pt) => match g with | .inl p => (BitCodec.encode p).length ≤ ptCap | .inr _ => True)
      BcInitA)
    (hcInitB : SOK (fun _ => True)
      (liftFsE ((MB).opMacro CKAOp.ckaInitB))
      (fun _ (g : FsΓ Pt) => match g with | .inl p => (BitCodec.encode p).length ≤ ptCap | .inr _ => True)
      BcInitB)
    (hfsInitS : SOK (fun _ => True)
      (liftFsE ((MB).opMacro CKAOp.fsInitSender))
      (fun _ (ss : FsSS) => ss.2 = 0) BfsInitS)
    (hfsInitR : SOK (fun _ => True)
      (liftFsE ((MB).opMacro CKAOp.fsInitReceiver))
      (fun _ (rs : FsRS) => rs = (rs.1, (0, []))) BfsInitR)
    {Γ : List (FsT)}
    {P : FCtx Γ → Prop}
    {bE : Expr OO Γ .bool} {Bb : ℕ}
    (hb : SOK P (cpaFsE bE) (fun _ _ => True) Bb) :
    SOK P (cpaFsC (initFSEStateC L mo j bE))
      (fun _ (es : FsEs ℓ Pt) =>
        (∃ vA vB b0,
          es.1 = ((vA, vB), b0, false, (0, 0), (0, 0), none, [], [],
            ((fun _ _ => false), (fun _ _ => false)), ((fun _ => 0), (fun _ => 0)), [], []) ∧
          FsVpInv 0 mo.tStar ptCap vA ∧
          FsVpInv 0 mo.tStar ptCap vB) ∧
        FsHsInv qep 0 mo.tStar trRawCap ptCap natCap B0 crBits es.2.1 ∧
        es.2.2 = false)
      (Bb + BsKr + BsKc + BlamI + BprngInit +
        fsRootBranchBudget L Bup Bsi Bsk bPtEq +
        10 * (L * bPtEq) + 2 * BcInitA + 2 * BcInitB + 2 * BfsInitS + 2 * BfsInitR) := by
  have _ := hw64
  dsimp only [initFSEStateC]
  apply sok_le
  · cpa_bind_a (fun _ (_ : Bool) => True)
    · cpa_ret; exact hb
    · cpa_bind_a (fun _ (_ : BitVec 256) => True)
      · cpa_sample_triv hsKr; exact liftReE_unit _
      · cpa_bind_a (fun _ (_ : BitVec 256) => True)
        · cpa_sample_triv hsKc; exact liftReE_unit _
        · cpa_bind_a (fun _ (yh : (BitVec 256 × BitVec 256 × Option Pt) × FsHs ℓ Pt) =>
            (∀ s, yh.1.2.2 = some s → 0 = mo.tStar ∧ (BitCodec.encode s).length ≤ ptCap) ∧
            yh.2.1 = (fun _ => none) ∧ yh.2.2.1.length ≤ 1 ∧
            (∀ e ∈ yh.2.2.1, (BitCodec.encode e.1).length ≤ ptCap) ∧ yh.2.2.2 = ([], [], 0, false, none))
          · apply sok_post
            · apply rootFSC_sessOK (A := A) (Wd := Wd) (idOf := idOf) (B0 := B0)
                (Γ := .base CKASort.kc :: .base CKASort.kr :: .bool :: Γ)
                (Qh := fun _ h => h = ((fun _ => none), [], [], [], 0, false, none))
                (Qt := fun _ t => t = 0)
                (Qik := fun _ ik => (BitCodec.encode ik).length ≤ ptCap)
                L mo hL hL1 htStar htH hPtEq hup hsi hsk
              · cpa_noOp
                · intro _ _ _; exact ⟨trivial, trivial, trivial, trivial, fits_zero, trivial, trivial⟩
                · intro _ _ _; rfl
              · exact liftReE_nat _ 0 fits_zero
              · name_P Pcur; exact cpaFsE_op (P := Pcur) CKAOp.lamI _ (cpaFsE_unit Pcur) hlamI (fun _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
              · name_P Pcur; exact cpaFsE_op (P := Pcur) CKAOp.prngInit _ (cpaFsE_v1 Pcur) hprngInit (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
              · intro _ _ _ _ hhEq he; subst hhEq; cases he
              · intro _ _ _ h; exact h
              · intro _ _ _ hhEq; subst hhEq; exact fits_one hw0
            rintro _ _ _ ⟨_, _, _, hhEq, htEq, _, h1, h2, h3, h4, h5⟩
            subst hhEq htEq; exact ⟨h1, h2, h3, h4, h5⟩
          · cpa_ret; name_P Pcur
            have hExt4 := extOfE_sessOK (A := A) (Wd := Wd) (idOf := idOf) (B0 := B0) (P := Pcur) L j hL hL1 hj hPtEq
              (cpaFsE_snd_eq (cpaFsE_v0 (idOf := idOf) (B0 := B0) Pcur))
              (cpaFsE_snd_eq (cpaFsE_snd_eq (cpaFsE_fst_eq (cpaFsE_v0 (idOf := idOf) (B0 := B0) Pcur))))
              (fun _ _ x ⟨_, _, _, _, _, hrest⟩ hh1 hx => by subst hh1; rw [congrArg Prod.fst hrest] at hx; cases hx)
              (fun _ ik ⟨_, hsid, _⟩ hik => (hsid ik hik.symm).2)
              (fun _ _ ⟨_, _, _, _, _, hrest⟩ hh1 => by subst hh1; rw [congrArg Prod.fst hrest]; exact fits_one hw0)
            have hExtFst4 := sok_post (liftReE_fst hExt4) (Q' := fun _ b => b = true → 0 = mo.tStar) (fun ρ4 b ⟨_, hsidPt, _⟩ ⟨_, ⟨_, _, _, hsid, hno, _⟩, hb⟩ hbT => by
              subst hb; cases hs : (envHd ρ4).1.2.2 with
              | none => exact absurd (congrArg Prod.fst (hno (hsid.trans hs))) (by rw [hbT]; exact Bool.noConfusion)
              | some s => exact (hsidPt s hs).1)
            have hH2_4 := sok_post (liftReE_snd hExt4) (Q' := fun _ h2 => FsHsInv qep 0 mo.tStar trRawCap ptCap natCap B0 crBits h2)
              (fun ρ4 h2 ⟨_, hsidPt, hc1, htl1, htp1, hrest1⟩ ⟨_, ⟨_, _, hh1, hsid, _, hc, ht, hsl, hsm, hr⟩, hh2⟩ => by
                subst hh1 hsid hh2
                have hses0 : (envHd ρ4).2.2.2.1 = [] := congrArg Prod.fst hrest1
                have hrest0 := congrArg Prod.snd hrest1
                refine ⟨fun _ _ _ _ _ h => (by rw [hc, hc1] at h; cases h),
                  (by rw [ht]; exact htl1), (by rw [ht]; exact htp1),
                  (by rw [hses0] at hsl; exact hsl),
                  fun x hx => (by
                    rcases hsm x hx with ⟨ik, hikEq, rfl⟩ | hx'
                    · exact (hsidPt x hikEq).2
                    · rw [hses0] at hx'; cases hx'),
                  (by rw [congrArg Prod.fst hr, congrArg Prod.fst hrest0]; exact le_rfl),
                  fun x hx => (by rw [congrArg Prod.fst hr, congrArg Prod.fst hrest0] at hx; cases hx),
                  (by rw [congrArg (fun p => p.2.1) hr, congrArg (fun p => p.2.1) hrest0]),
                  fun _ _ h => (by rw [congrArg (fun p => p.2.2.2) hr, congrArg (fun p => p.2.2.2) hrest0] at h; cases h)⟩)
            have hSsB4 : SOK Pcur (cpaFsE (.ite (.fst (extOfE L j (.snd (.var .zero)) (.snd (.snd (.fst (.var .zero))))))
                (.none : Expr OO _ (.opt (.base CKASort.ss)))
                (.some (.op (O := OO) CKAOp.fsInitSender (.fst (.snd (.fst (.var .zero))))))))
                (fun _ (ssv : Option FsSS) => ∀ ss, ssv = some ss → ss.2 = 0) (2 * (L * bPtEq) + BfsInitS) := by
              apply sok_le
              · cpa_iteE_u
                · exact sok_post hExtFst4 (fun _ _ _ _ => trivial)
                · exact sok_post (liftReE_none (t := fsSendStT) _) (fun _ _ _ h _ hs => by subst h; cases hs)
                · exact sok_post (liftReE_some (cpaFsE_op CKAOp.fsInitSender _
                    (cpaFsE_fst_eq (cpaFsE_snd_eq (cpaFsE_fst_eq (cpaFsE_v0 _))))
                    hfsInitS (fun _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)))
                    (fun _ _ _ ⟨_, h0, hEq⟩ _ hs => by subst hEq; injection hs with hs; subst hs; exact h0)
              · omega
            have hRsA4 : SOK Pcur (cpaFsE (.ite (.fst (extOfE L j (.snd (.var .zero)) (.snd (.snd (.fst (.var .zero))))))
                (.none : Expr OO _ (.opt (.base CKASort.rs)))
                (.some (.op (O := OO) CKAOp.fsInitReceiver (.fst (.snd (.fst (.var .zero))))))))
                (fun _ (rsv : Option FsRS) => (rsv = none → 0 = mo.tStar) ∧ (∀ rs, rsv = some rs → rs.2.1 = 0 ∧ rs.2.2 = []))
                (2 * (L * bPtEq) + BfsInitR) := by
              have hIR : SOK Pcur
                  (cpaFsE (.some (.op (O := OO) CKAOp.fsInitReceiver (.fst (.snd (.fst (.var .zero)))))))
                  (fun _ (rsv : Option FsRS) => (rsv = none → 0 = mo.tStar) ∧ (∀ rs, rsv = some rs → rs.2.1 = 0 ∧ rs.2.2 = []))
                  BfsInitR :=
                sok_post_le (liftReE_some (cpaFsE_op CKAOp.fsInitReceiver _
                  (cpaFsE_fst_eq (cpaFsE_snd_eq (cpaFsE_fst_eq (cpaFsE_v0 _))))
                  hfsInitR (fun _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)))
                (fun _ _ _ ⟨_, h0, hEq⟩ => by
                  subst hEq; refine ⟨(fun h => by cases h), fun rs hrs => ?_⟩
                  injection hrs with hrs; subst hrs
                  exact ⟨congrArg (fun p => p.2.1) h0, congrArg (fun p => p.2.2) h0⟩) (by omega)
              exact sok_le (liftReE_ite hExtFst4
                (sok_post_le (liftReE_none (t := fsRecvStT) _)
                  (fun _ _ ⟨_, h0ts⟩ hEq => by subst hEq; exact ⟨fun _ => h0ts rfl, fun _ hs => by cases hs⟩)
                  (Nat.zero_le BfsInitR))
                (sok_pre hIR (fun _ h => h.1))
                (fun _ _ _ _ => Nat.zero_le _)
                (fun hq ρ4 hp hρ => by
                  simp only [LiftQFree, liftReX, Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsE,
                    Computational.Proofs.ReductionDsl.OpQuery.qFree, Bool.and_eq_true] at hq
                  exact (Computational.Proofs.WordRAM.Session.Fig8CkaLiftE.expr_of_liftReE_qFree _
                    hq.2 hIR hp hρ).2.2)) (by omega)
            have hMkParties4 : SOK Pcur (cpaFsE (mkPartiesE
                (.op (O := OO) CKAOp.ckaInitA (.var (.succ .zero)))
                (.op (O := OO) CKAOp.ckaInitB (.var (.succ .zero)))
                (.fst (.fst (.var .zero)))
                (.ite (.fst (extOfE L j (.snd (.var .zero)) (.snd (.snd (.fst (.var .zero))))))
                  (.none : Expr OO _ (.opt (.base CKASort.ss)))
                  (.some (.op (O := OO) CKAOp.fsInitSender (.fst (.snd (.fst (.var .zero)))))))
                (.ite (.fst (extOfE L j (.snd (.var .zero)) (.snd (.snd (.fst (.var .zero))))))
                  (.none : Expr OO _ (.opt (.base CKASort.rs)))
                  (.some (.op (O := OO) CKAOp.fsInitReceiver (.fst (.snd (.fst (.var .zero)))))))))
                (fun _ (pAB : FsVp ℓ Pt × FsVp ℓ Pt) => FsVpInv 0 mo.tStar ptCap pAB.1 ∧ FsVpInv 0 mo.tStar ptCap pAB.2)
                (BcInitA + BcInitB + 4 * (L * bPtEq) + BfsInitS + BfsInitR) := by
              dsimp only [mkPartiesE]
              refine cpaFsE_let_noOp
                (liftReE_pair (cpaFsE_op CKAOp.ckaInitA _ (cpaFsE_v1 _) hcInitA (fun _ _ _ _ => trivial) (fun _ _ _ _ _ h => h))
                  (liftReE_pair (cpaFsE_op CKAOp.ckaInitB _ (cpaFsE_v1 _) hcInitB (fun _ _ _ _ => trivial) (fun _ _ _ _ _ h => h))
                    (liftReE_pair (liftReE_fst_eq (liftReE_fst_eq (liftReE_v0 _))) (liftReE_pair hSsB4 hRsA4))))
                rfl
                (fun _ _ _ => ⟨⟨trivial, trivial, trivial, ⟨trivial, fits_zero, trivial⟩, trivial, trivial, fits_zero⟩,
                  ⟨trivial, trivial, trivial, trivial, trivial, trivial, fits_zero⟩⟩) ?_ (by omega)
              intro ρ' ⟨_, hgA, hgB, _, hssB, hrsA⟩ _
              rcases ρ' with _ | ⟨⟨γA0, γB0, σ0, ssB0, rsA0⟩, _⟩
              simp only [envHd_cons] at hgA hgB hssB hrsA
              change FsVpInv 0 mo.tStar ptCap
                  (false, σ0, none, (fun ep => if ep = 0 then some rsA0 else none), γA0, none, 0) ∧
                FsVpInv 0 mo.tStar ptCap (true, σ0, some ssB0, (fun _ => none), γB0, none, 0)
              refine ⟨⟨(fun _ _ h => by cases h),
                (fun ep hep => by have hne : ep ≠ 0 := (by omega); simp [hne]),
                (fun ep hep => by
                  by_cases h : ep = 0
                  · subst h; simp at hep; exact hrsA.1 hep
                  · simp [h] at hep),
                (fun ep rs hep => by
                  by_cases h : ep = 0
                  · subst h; simp at hep; rw [(hrsA.2 rs hep).1]; exact Nat.zero_le _
                  · simp [h] at hep),
                ?_, (match γA0, hgA with | .inl _, h => h | .inr _, _ => trivial), trivial, le_rfl⟩,
                ⟨(fun o ss ho hs => by injection ho with ho; subst ho; rw [hssB ss hs]),
                  (fun _ _ => rfl), (fun _ h => by cases h), (fun _ _ h => by cases h),
                  le_rfl, (match γB0, hgB with | .inl _, h => h | .inr _, _ => trivial), trivial, le_rfl⟩⟩
              cases hr : rsA0 with
              | none =>
                dsimp only [vrSkSum, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte]
                exact le_rfl
              | some rs =>
                rcases rs with ⟨rck, ri, sk⟩
                have hsk : sk = [] := (hrsA.2 (rck, (ri, sk)) hr).2
                simp only [vrSkSum, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ↓reduceIte, hsk, List.length_nil, Nat.add_zero, Nat.zero_mul, le_rfl]
            have hCgsInit4 : SOK Pcur (cpaFsE (cGsInitE (vpT := FsVpSrcTy ℓ Pt)
                (.fst (mkPartiesE (.op (O := OO) CKAOp.ckaInitA (.var (.succ .zero)))
                  (.op (O := OO) CKAOp.ckaInitB (.var (.succ .zero))) (.fst (.fst (.var .zero)))
                  (.ite (.fst (extOfE L j (.snd (.var .zero)) (.snd (.snd (.fst (.var .zero))))))
                    (.none : Expr OO _ (.opt (.base CKASort.ss)))
                    (.some (.op (O := OO) CKAOp.fsInitSender (.fst (.snd (.fst (.var .zero)))))))
                  (.ite (.fst (extOfE L j (.snd (.var .zero)) (.snd (.snd (.fst (.var .zero))))))
                    (.none : Expr OO _ (.opt (.base CKASort.rs)))
                    (.some (.op (O := OO) CKAOp.fsInitReceiver (.fst (.snd (.fst (.var .zero)))))))))
                (.snd (mkPartiesE (.op (O := OO) CKAOp.ckaInitA (.var (.succ .zero)))
                  (.op (O := OO) CKAOp.ckaInitB (.var (.succ .zero))) (.fst (.fst (.var .zero)))
                  (.ite (.fst (extOfE L j (.snd (.var .zero)) (.snd (.snd (.fst (.var .zero))))))
                    (.none : Expr OO _ (.opt (.base CKASort.ss)))
                    (.some (.op (O := OO) CKAOp.fsInitSender (.fst (.snd (.fst (.var .zero)))))))
                  (.ite (.fst (extOfE L j (.snd (.var .zero)) (.snd (.snd (.fst (.var .zero))))))
                    (.none : Expr OO _ (.opt (.base CKASort.rs)))
                    (.some (.op (O := OO) CKAOp.fsInitReceiver (.fst (.snd (.fst (.var .zero)))))))))
                (.var (.succ (.succ (.succ .zero))))))
                (fun _ (g : FsCGs ℓ Pt) => ∃ vA vB b0,
                  g = ((vA, vB), b0, false, (0, 0), (0, 0), none, [], [],
                    ((fun _ _ => false), (fun _ _ => false)), ((fun _ => 0), (fun _ => 0)), [], []) ∧
                  FsVpInv 0 mo.tStar ptCap vA ∧ FsVpInv 0 mo.tStar ptCap vB)
                (2 * BcInitA + 2 * BcInitB + 8 * (L * bPtEq) + 2 * BfsInitS + 2 * BfsInitR) := by
              dsimp only [cGsInitE, CryptoGames.SM.Engine.cGsMk]
              refine sok_post_le (liftReE_pair (liftReE_pair (liftReE_fst hMkParties4) (liftReE_snd hMkParties4))
                (cpaFsE_noOp (P := Pcur)
                  (Q := fun ρ4 y => y = (envHd (envTl (envTl (envTl ρ4))), false, (0, 0), (0, 0), none, [], [],
                    ((fun _ _ => false), (fun _ _ => false)), ((fun _ => 0), (fun _ => 0)), [], []))
                  _ (by rfl) (fun _ _ _ => ⟨trivial, trivial, ⟨fits_zero, fits_zero⟩, ⟨fits_zero, fits_zero⟩,
                    trivial, trivial, trivial, ⟨trivial, trivial⟩, ⟨fits_zero, fits_zero⟩, trivial, trivial⟩)
                  (fun ρ4 _ _ => by rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨b0, _⟩⟩⟩⟩; rfl))) ?_ (by omega)
              rintro ρ4 ⟨⟨vA, vB⟩, rest⟩ _ ⟨⟨⟨p1, hp1, e1⟩, ⟨p2, hp2, e2⟩⟩, hrest⟩
              rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨b0, _⟩⟩⟩⟩
              simp only [envHd_cons, envTl_cons] at hrest
              subst e1 e2 hrest; exact ⟨p1.1, p2.2, b0, rfl, hp1.1, hp2.2⟩
            exact sok_post (liftReE_pair hCgsInit4 (liftReE_pair hH2_4 (liftReE_bool _ false)))
              (fun _ _ _ ⟨hg, hh2, hab⟩ => ⟨hg, hh2, hab⟩)
  · omega

/-- **`privValidUniE L Δ t`**: op-free (`cost = Bes`) and state-invariant-free (`cCanonE` only emits
`some l` with `l < t`, so `Fits w (t + Δ)` suffices for `l + Δ`!). -/
theorem privValidUniE_sessOK (L Δ t : ℕ)
    (hL : Fits w L) (htΔ : Fits w (t + Δ))
    {Γ : List (FsT)}
    {P : FCtx Γ → Prop}
    {esE : Expr OO Γ (FsEsSrcTy ℓ Pt)} {Bes : ℕ}
    (hes : SOK P (cpaFsE esE) (fun _ _ => True) Bes) :
    SOK P (cpaFsE (privValidUniE L Δ t esE))
      (fun _ _ => True) Bes := by
  have ht : Fits w t := lt_of_le_of_lt (Nat.le_add_right t Δ) htΔ
  have hΔ : Fits w Δ := lt_of_le_of_lt (Nat.le_add_left Δ t) htΔ
  dsimp only [privValidUniE]
  refine cpaFsE_let_noOp hes rfl ?_ (fun _ _ _ => trivial) le_rfl
  intro ρ' _ _
  rcases ρ' with _ | ⟨es0, _⟩
  simp only [compilePureAuxExpr, exprFitsW, Expr.v0]
  refine ⟨trivial, ?_⟩
  refine exprFitsW_healedByE _ Δ _ _ ?_ ht hΔ ?_
  · simp only [fsPureAuxBundle, cCanonE, esG, CryptoGames.SM.Engine.cGsLeaks, maxN, CryptoGames.SM.leN,
      compilePureAuxExpr, Computational.Proofs.ReductionDsl.MacroLift.mapVarAux,
      exprFitsW, Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_zero, env_get_succ]
    refine ⟨⟨ht, trivial⟩, hL, trivial, trivial, fun _ x _ => ?_⟩
    refine ⟨⟨trivial, trivial⟩, ?_⟩
    have hIte : ∀ (P : Prop) [inst : Decidable P] {A : Prop}, A → (if P then A else True) := by
      intro P inst A hA
      cases inst with
      | isFalse _ => exact trivial
      | isTrue _ => exact hA
    refine hIte _ ⟨trivial, ?_⟩
    generalize List.foldr _ none _ = accVal
    rcases accVal with _ | prev
    · exact trivial
    · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, hIte _ trivial⟩
  · intro l hl
    change FsEs ℓ Pt at es0
    change ℕ at l
    simp only [fsPureAuxBundle, cCanonE, esG, CryptoGames.SM.Engine.cGsLeaks, maxN, CryptoGames.SM.leN,
      compilePureAuxExpr, Computational.Proofs.ReductionDsl.MacroLift.mapVarAux,
      Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_zero, env_get_succ] at hl
    have hlt : l < t := by
      revert l hl
      generalize (List.take L es0.1.2.2.2.2.2.2.2.2.2.2.1) = xs
      induction xs with
      | nil => intro _ h; cases h
      | cons x tl ih =>
        intro l0 h
        dsimp only [List.foldr_cons] at h
        have hStep : ∀ {P : Prop} [inst : Decidable P] {th el : Option (Ty.nat : Ty (atomicSig ℓ Pt)).denote},
            (P → ∀ v : ℕ, th = some v → v < t) →
            (∀ v : ℕ, el = some v → v < t) →
            (if P then th else el) = some l0 → l0 < t := by
          intro P inst th el hth hel hEq
          cases inst with
          | isFalse _ => exact hel l0 hEq
          | isTrue hp => exact hth hp l0 hEq
        refine hStep (fun hp v hv => ?_) ih h
        have hxt' : x < t := of_decide_eq_true hp
        cases htl : List.foldr _ none tl with
        | none =>
          rw [htl] at hv; dsimp only at hv
          injection hv with hv; subst hv; exact hxt'
        | some prev =>
          rw [htl] at hv; dsimp only at hv
          injection hv with hv
          have hprev : (prev : ℕ) < t := ih prev htl
          have hIteLt : ∀ {Q : Prop} [instQ : Decidable Q] (a b : ℕ),
              a < t → b < t → (if Q then a else b) = v → v < t := by
            intro Q instQ a b ha hb heq; subst heq
            cases instQ with
            | isFalse _ => exact hb
            | isTrue _ => exact ha
          exact hIteLt prev x hprev hxt' hv
    exact lt_of_le_of_lt (by omega) htΔ

/-- **`(redFSPrivUniProg L B Δcka qep maxSkip t).finish`**: `cost ≤ BsBit` (since `es` and `guess`
are pure environment variables in `[FsEsSrcTy ℓ Pt, .bool]`!). -/
theorem redFSPrivUni_finish_sessOK (L B Δcka qep maxSkip t : ℕ)
    (hL : Fits w L) (htΔ : Fits w (t + (2 + Δcka)))
    {BsBit : ℕ}
    (hsBit : SOK (fun _ => True)
      (liftFsC ((MB).sampMacro CKASamp.bit))
      (fun _ _ => True) BsBit)
    {P : FCtx ([FsEsSrcTy ℓ Pt, .bool]) → Prop} :
    SOK P
      (cpaFsC ((redFSPrivUniProg L B Δcka qep maxSkip t :
        ReductionDsl.CostedReduction OO II _ _ .unit .unit .bool .bool).finish))
      (fun _ _ => True) BsBit := by
  have hCond := privValidUniE_sessOK (idOf := idOf) (B0 := B0) (A := A) (Wd := Wd)
    L (2 + Δcka) t hL htΔ
    (esE := (.var .zero : Expr OO [FsEsSrcTy ℓ Pt, .bool] (FsEsSrcTy ℓ Pt)))
    ((liftReE_v0 P).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
  have hSamp := cpaFsC_sample (Q := fun _ _ => True) CKASamp.bit
    (.unit : Expr OO [FsEsSrcTy ℓ Pt, .bool] .unit)
    (liftReE_unit (fun _ => True)) hsBit
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
  exact (liftReC_ite hCond
    ((liftReE_v1 _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le BsBit))
    (hSamp.conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) (Nat.zero_add BsBit).le)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

/-- **`(redFSPrivUniCoinProg L B Δcka qep maxSkip t).finish`**: single `CKASamp.bit` sample
(`cost ≤ BsBit`). -/
theorem redFSPrivUniCoin_finish_sessOK (L B Δcka qep maxSkip t : ℕ)
    {BsBit : ℕ}
    (hsBit : SOK (fun _ => True)
      (liftFsC ((MB).sampMacro CKASamp.bit))
      (fun _ _ => True) BsBit)
    {P : FCtx ([FsEsSrcTy ℓ Pt, .bool]) → Prop} :
    SOK P
      (cpaFsC ((redFSPrivUniCoinProg L B Δcka qep maxSkip t :
        ReductionDsl.CostedReduction OO II _ _ .unit .unit .bool .bool).finish))
      (fun _ _ => True) BsBit :=
  (cpaFsC_sample (Q := fun _ _ => True) CKASamp.bit (.unit : Expr OO _ .unit) (cpaFsE_unit P) hsBit
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

end FsBundleHooks

end Computational.Proofs.WordRAM.Session.Fig8FsHooksSOK

