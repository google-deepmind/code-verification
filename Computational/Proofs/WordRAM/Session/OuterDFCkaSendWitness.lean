/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.Bundles  -- proof-setup: allow-public-import ckaPureAuxBundle and fSortCKA appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFCkaHooksSOK  -- proof-setup: allow-public-import CkaOpCerts appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts  -- proof-setup: allow-public-import ckaTagTightXQ and ckaSrcSig appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK  -- proof-setup: allow-public-import GsOK and EngineWordFit appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK  -- proof-setup: allow-public-import SendHooksSOK appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPrngOps  -- proof-setup: allow-public-import PrimAnsOk, PrimQueryBnd, FitsBytesHead, and optBytesLen appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap  -- proof-setup: allow-public-import re-exports sessOpByteCap, primAnsOk_*, primQueryBnd_of_sessDynKit_opCap, and fitsBytesHead_of_ramWidthOK
public import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsRecv  -- proof-setup: allow-public-import ckaOpMacro_fsReceive_ok appears in exported proofs
public import Computational.Proofs.WordRAM.Session.OuterDFSliceInst  -- proof-setup: allow-public-import outerDFXI, outerDFXS, outerDFXF, and outerPrimCap appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import sessOpAnsCap, ckaChalAnsA_opCap, and ckaSessQueryCode_opCap appear in exported signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.InlineWordOps

/-!
# Concrete `CkaOpCerts` & `SendHooksSOK` Regime A/B Witnesses (`OuterDFCkaSendWitness`)

**Not trusted.** Instantiates `OuterDFCkaHooksSOK.CkaOpCerts` and
`OuterDFEngineSendSOK.SendHooksSOK` concretely against `SessOpAnsCap` (`ckaChalAnsA_opCap
(sessOpAnsCap ℓ) ckaPrngAnsCap` & `ckaSessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap`),
with **zero residual hypotheses** and machine-checked Regime A (`w = 64, n = 2 ^ 20, q ≤ 2 ^ 24`)
and Regime B (`w = 192, n = 2 ^ 130, q ≤ 2 ^ 30`) witnesses on the real `hooksCKABucketParPaperC`
hooks (`#57` / `SESS-ODF-7`):

* **§1. Per-`SessOp` `PrimAnsOk`, `PrimQueryBnd`, & `FitsBytesHead`:** concrete `cka` family
  specializations at `sessOpAnsCap ℓ` and `ckaPrngAnsCap = 2048`.
* **§2. Zero-residual `CkaOpCerts` (`ckaOpCerts_opCap`):** instantiates all 12 `ckaOpMacro` fields
  (`ckaInitA`, `ckaInitB`, `ckaSend`, `ckaReceive`, `prngInit`, `prngUp`, `fsInitSender`,
  `fsInitReceiver`, `fsSend`, `fsReceive`, `eqT`, `lamI`) via `OuterDFPrngOps` +
  `OuterDFPrngOpsRecv.ckaOpMacro_fsReceive_ok`.
* **§3. Realistic party/message/ciphertext invariants & `SendHooksSOK` (`sendHooksSOK_bucket_opCap`):**
  `ckaBucketVpInv` (tracking `tcur`, `senderIndex`, `< 2 ^ 60` receiver fields, `vrTbl k = none`
  above `tcur`, and skipped-key sum), `ckaSendMsgOK`, `ckaSendCtOK`, and `SendHooksSOK` for
  `hooksCKABucketParPaperC B Δcka Δbucket tL par`.
* **§4. Standard Regime A (`w = 64, n = 2 ^ 20, q ≤ 2 ^ 24`) & Regime B
  (`w = 192, n = 2 ^ 130, q ≤ 2 ^ 30`) witnesses:** `sendHooksSOK_witness_regimeA` and
  `sendHooksSOK_witness_regimeB` with `≥ 4×` step-budget slack against `outerDFXS ℓ n q`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp DHFun ckaHdrCtTy)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (ckaVpTy healEpoch hooksCKABucketParPaperC)
open CryptoGames.SM.Engine (cGsTy cRecTy)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (CkaG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (CKATag IdKey Iface Ty atomicSessionOps atomicSig ckaTargetIface fsRecvStT
  fsSendStT lctT lpubT)
open SessionPrim (SessOp SessPrimQuery sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.OuterDFCkaSendWitness

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_prod_length
  encode_sum_inl encode_unit_length)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaPureAuxBundle fig8CkaOpsShallow fSortCKA)
open Computational.Proofs.WordRAM.Compile.CompMFTable (encode_plain_length encode_publicKey_length)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_bytes_length)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessBaseWireBij sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaWireBij)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxSlot
  sessQueryMaxSlot_fits_headroom48)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFCkaHooksSOK (CkaOpCerts ckaFsSendC_sessOK
  ckaStartSendC_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts (ckaSessQueryCode_tight_chal_le
  ckaSrcSig ckaTagTightXQ)
open Computational.Proofs.WordRAM.Session.OuterDFCkaUBucket (admissibleLastLeakGuesses_some_add_le)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (EngineWordFit GsOK)
open Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK (SendHooksSOK)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (FitsBytesHead PrimAnsOk PrimQueryBnd
  ckaInitAExpr_ok ckaInitBExpr_ok ckaRecvExpr_ok ckaSendExpr_ok defaultEExpr_ok encode_idKey_length
  encode_opt_bv_length encode_opt_bytes_le eqPtExpr_ok fits_const_le fits_mono fsInitRecvExpr_ok
  fsInitSendExpr_ok fsRecv_n_slope_exact fsSendExpr_ok lamIExpr_ok optBytesLen
  primAnsOk_of_sessWireAnsA prngInitExpr_ok prngUpExpr_ok sessOpTag_len_grp sessOpTag_len_ptEnc
  sessOpTag_len_samplePt sessOpTag_len_sym_hmac1 sessOpTag_len_sym_nonHmac)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (shiftedCkaOpCerts_of_prim)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsRecv (ckaOpMacro_fsReceive_ok)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_of_noOps)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDFXS outerPrimCap)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaChalAnsA_opCap ckaPrngAnsCap
  ckaSessQueryCode_opCap cka_gsuppFiniteAll_opCap mkSessQueryCodeOfChal_opCap
  mkSessQueryCodeOfChal_opCap_prim_XQ_le sessAnsPred_opCap sessOpAnsCap sessOpAnsCap_le_primCap)

/-! ## §1. Per-`SessOp` `PrimAnsOk`, `PrimQueryBnd`, & `FitsBytesHead` -/

export OuterDFPrngOpsOpCap (sessOpByteCap sessOpByteCap_eq primAnsOk_of_sessAnsPred_opCap
  primAnsOk_cka_opCap primQueryBnd_of_sessDynKit_opCap)
export OuterDFPrngOpsOpCap (fitsBytesHead_of_ramWidthOK)

/-- Send-query `(pq, addr)` byte-length cap `4 * ℓ + 116509` (`9 * cap ≤ sessSendMaxF8 ℓ =
36 * ℓ + 2 ^ 20`). -/
@[expose] def sessSendByteCap (ℓ : ℕ) : ℕ := 4 * ℓ + 116509

/-- Concrete `PrimQueryBnd` for `ckaSessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap`. -/
@[expose] noncomputable def primQueryBnd_cka_opCap {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {A : AnsPred (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
    (hfin : GsuppFiniteAll (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0) A)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    PrimQueryBnd C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0
      (sessDynKit hw64 hw192 RAMMacros.none hfin
        (ckaSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap)).W :=
  primQueryBnd_of_sessDynKit_opCap (ckaWireBij ℓ Pt) hw0 (sessOpAnsCap ℓ) _ hw64 hw192 hfin hPt

/-- Challenger `.XQ + 6` bound on `ckaSessQueryCode_opCap`. -/
theorem ckaSessQueryCode_opCap_chal_le {ℓ w capChal : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (capOp : SessOp → ℕ) (g₀ : CKATag) (x : ((ckaTargetIface ℓ Pt).dom g₀).denote) :
    (ckaSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w hw0 capOp capChal).XQ (.inr (.inr g₀)) x + 6 ≤
      ckaTagTightXQ w capChal g₀ :=
  ckaSessQueryCode_tight_chal_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (cap := capChal) hw0 g₀ x

/-! ## §2. Zero-Residual `CkaOpCerts` (`ckaOpCerts_opCap`) -/

/-- Concrete `SsInitPost` produced by `fsInitSender` (`ss.2 = 0`). -/
@[expose] def ckaSsInitPost {ℓ : ℕ} {Pt : Type}
    (ss : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  ss.2 = 0

/-- Concrete `RsInitPost` produced by `fsInitReceiver` (`rs.2.1 = 0 ∧ rs.2.2 = []`). -/
@[expose] def ckaRsInitPost {ℓ : ℕ} {Pt : Type}
    (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  rs.2.1 = 0 ∧ rs.2.2 = []

/-- Concrete `FsSendPre` for `fsSend`: sender index `< 2 ^ 60 - 1` and header `(pq, addr)`
byte-length bounds `(pqB, addrB)`. -/
@[expose] def ckaFsSendPre {ℓ : ℕ} {Pt : Type} (pqB addrB : ℕ)
    (x : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ×
      (ℕ × Option Pt) × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)) : Prop :=
  x.1.2 + 1 < 2 ^ 60 ∧ x.2.2.1.2.1.length ≤ pqB ∧ optBytesLen x.2.2.1.2.2.2 ≤ addrB

/-- Concrete `FsSendPost` for `fsSend`: incremented sender index, matching message index, and
wire ciphertext length `≤ capRaw`. -/
@[expose] def ckaFsSendPost {ℓ : ℕ} {Pt : Type} (capRaw : ℕ)
    (x : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote × (ℕ × Option Pt) × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ))
    (res : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote × (lctT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  res.1.2 = x.1.2 + 1 ∧ res.2.1 = x.1.2 + 1 ∧ res.2.2.1.1.length ≤ capRaw

/-- Concrete `FsRecvPre` for `fsReceive B`: wire ciphertext length `≤ serB`, message counter
`< 2 ^ 60`, receiver `last < 2 ^ 60`, and every skipped-key index `< 2 ^ 60`. -/
@[expose] def ckaFsRecvPre {ℓ : ℕ} {Pt : Type} (serB : ℕ)
    (x : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  x.2.2.2.1.1.length ≤ serB ∧ x.2.2.1 < 2 ^ 60 ∧ x.1.2.1 < 2 ^ 60 ∧
    ∀ p ∈ x.1.2.2, p.1 < 2 ^ 60

/-- Concrete `FsRecvPost` for `fsReceive B`. -/
@[expose] def ckaFsRecvPost {ℓ : ℕ} {Pt : Type} (B0 B serB : ℕ)
    (x : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) :
    Option ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote × ℕ × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)) → Prop
  | none => True
  | some (rs', (idx', (pub, _))) =>
      rs'.2.1 < 2 ^ 60 ∧
      (∀ p ∈ rs'.2.2, p.1 < 2 ^ 60) ∧
      rs'.2.2.length ≤ min B0 x.1.2.2.length + maxForwardJumps ∧
      idx' ≤ B ∧
      idx' < 2 ^ 60 ∧
      pub.2.1.length + optBytesLen pub.2.2.2 ≤ serB + 8

/-- Closed `fsSend` work bound under `sessOpAnsCap ℓ` (`capEnc = capRaw = sessOpByteCap ℓ`). -/
@[expose] def ckaBfsSendOpCap (ℓ pqB addrB : ℕ) : ℕ := 112000 * ℓ + 873 * (pqB + addrB) + 120000000

/-- Closed `fsReceive` work bound under `sessOpAnsCap ℓ` for wire ciphertext cap `serB`. -/
@[expose] def ckaBfsRecvOpCap (ℓ w serB : ℕ) : ℕ :=
  1377 * (10 * (serB / 32)) + 1377 * ((serB + 8) / w) + (873 + max 873 873) * (serB + 8) +
    55000 * ℓ + 157000000000

/-- When `9 * serB ≤ 2 * n + 36 * ℓ + 2 ^ 22` (`sessQueryMaxF8 ℓ n`), `ckaBfsRecvOpCap` is bounded
by `489 * n + 64000 * ℓ + 158100000000` (fitting inside `outerDFXS ℓ n q` with `111 * n` wire slack,
`> 16×` `ℓ` slack, and `> 55×` constant slack). -/
theorem ckaBfsRecvOpCap_le_of_queryMaxF8 {ℓ w serB n : ℕ}
    (hw64 : 64 ≤ w) (hser : 9 * serB ≤ 2 * n + 36 * ℓ + 2 ^ 22) :
    ckaBfsRecvOpCap ℓ w serB ≤ 489 * n + 64000 * ℓ + 158100000000 := by
  have hdiv : (serB + 8) / w ≤ (serB + 8) / 64 := Nat.div_le_div_left hw64 (by decide)
  have hm := Nat.mul_le_mul_left 1377 hdiv
  have hmax : 873 + max 873 873 = 1746 := by decide
  dsimp only [ckaBfsRecvOpCap]
  rw [hmax]
  omega

/-- Generic zero-residual `CkaOpCerts` constructor from `PrimAnsOk` + `PrimQueryBnd`. -/
theorem ckaOpCerts_of_prim {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {hw0 : 0 < w}
    {A : AnsPred (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (idOf : Party → IdentityKey) (B0 B capEnc capRaw pqB addrB serB : ℕ)
    (pa : PrimAnsOk C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 A capEnc capRaw)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 Wd)
    (hB0 : Fits w (B0 + maxForwardJumps)) (hB : Fits w B)
    (hHeadSend : FitsBytesHead w ℓ (max (capEnc + pqB + addrB) capRaw))
    (hHeadRecv : FitsBytesHead w ℓ (2 * serB + 80))
    {BinitA BckaSend BckaRecv BprngUp BfsSend BfsRecv BeqT BlamI : ℕ} (hbInitA : qb.qPtBase + qb.qPtDh ≤ BinitA)
    (hbSend : max (qb.qPtBase + 2 * qb.qPtDh) (2 * qb.qPtBase + qb.qPtDh) ≤ BckaSend)
    (hbRecv : max qb.qPtBase qb.qPtDh ≤ BckaRecv) (hbPrngUp : qb.qExtractPrf + qb.qRootExpand ≤ BprngUp)
    (hbFsSend : (2 * qb.qHmac1 + 20000) + (qb.qDerive + qb.qAesEnc + max 160000 qb.qPtEnc +
        (qb.qSigEncSlope * (capEnc + pqB + addrB) + qb.qSigEncBase) +
        1377 * (6 * (capRaw / 32)) + 260000) ≤ BfsSend)
    (hbFsRecv : 2 * (1377 * (ℓ / 32)) + 1377 * (10 * (serB / 32)) + 1377 * ((serB + 8) / w) +
      (qb.qMacSlope + max qb.qMacSlope qb.qAesDecSlope) * (serB + 8) +
      25001 * (2 * qb.qHmac1 + 20000) +
      qb.qDerive + max 160000 qb.qPtEnc + qb.qMacBase + qb.qAesDecBase + 510000 ≤ BfsRecv)
    (hbEqT : qb.qPtEq ≤ BeqT) (hbLamI : qb.qPtLam ≤ BlamI) :
    CkaOpCerts (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (A := A) (Wd := Wd)
      idOf B0 B ckaSsInitPost ckaRsInitPost
      (ckaFsSendPre pqB addrB) (ckaFsSendPost capRaw)
      (ckaFsRecvPre serB) (ckaFsRecvPost B0 B serB)
      BinitA 0 BckaSend BckaRecv 0 BprngUp 0 0 BfsSend BfsRecv BeqT BlamI :=
  let s := shiftedCkaOpCerts_of_prim hw64 hPt idOf B0 B capEnc capRaw pqB addrB serB pa qb
    hB0 hB hHeadSend hHeadRecv hbSend hbRecv hbPrngUp hbFsSend hbFsRecv hbEqT hbLamI
  { ckaInitA := (ckaInitAExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd)
      hw64 hPt qb (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) hbInitA
    ckaInitB := ckaInitBExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd)
      (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
    ckaSend := s.ckaSend
    ckaReceive := s.ckaReceive
    prngInit := s.prngInit
    prngUp := s.prngUp
    fsInitSender := s.fsInitSender
    fsInitReceiver := s.fsInitReceiver
    fsSend := s.fsSend
    fsReceive := s.fsReceive
    eqT := s.eqT
    lamI := s.lamI }

/-- **Concrete zero-residual `CkaOpCerts` instance** on `ckaChalAnsA_opCap (sessOpAnsCap ℓ)
ckaPrngAnsCap` and `(sessDynKit … (ckaSessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap)).W`,
instantiating all 12 `ckaOpMacro` fields (including `fsReceive B`). -/
theorem ckaOpCerts_opCap {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)
      (ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap))
    (idOf : Party → IdentityKey) (B0 B pqB addrB serB : ℕ) (hB0 : Fits w (B0 + maxForwardJumps)) (hB : Fits w B)
    (hHeadSend : FitsBytesHead w ℓ (max (sessOpByteCap ℓ + pqB + addrB) (sessOpByteCap ℓ)))
    (hHeadRecv : FitsBytesHead w ℓ (2 * serB + 80)) :
    CkaOpCerts (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0)
      (A := ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (Wd := (sessDynKit hw64 hw192 RAMMacros.none hfin
        (ckaSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap)).W)
      idOf B0 B ckaSsInitPost ckaRsInitPost
      (ckaFsSendPre pqB addrB) (ckaFsSendPost (sessOpByteCap ℓ))
      (ckaFsRecvPre serB) (ckaFsRecvPost B0 B serB)
      6360000 0 9500000 3200000 0 6350000 0 0
      (ckaBfsSendOpCap ℓ pqB addrB) (ckaBfsRecvOpCap ℓ w serB) 3250000 3100000 := by
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by decide)
  let pa := primAnsOk_cka_opCap (ℓ := ℓ) (capChal := ckaPrngAnsCap) C K Dh encPt encT decT lam hw0
  let qb := primQueryBnd_cka_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) hw0 hw64 hw192 hfin hPt768
  have hbc : sessOpByteCap ℓ = 2 * ℓ + 1820 := sessOpByteCap_eq ℓ
  refine ckaOpCerts_of_prim hw64 hPt768 idOf B0 B (sessOpByteCap ℓ) (sessOpByteCap ℓ)
    pqB addrB serB pa qb hB0 hB hHeadSend hHeadRecv ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · dsimp only [qb, primQueryBnd_cka_opCap, primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]; omega
  · dsimp only [qb, primQueryBnd_cka_opCap, primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]; omega
  · dsimp only [qb, primQueryBnd_cka_opCap, primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]; omega
  · dsimp only [qb, primQueryBnd_cka_opCap, primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]; omega
  · dsimp only [ckaBfsSendOpCap, qb, primQueryBnd_cka_opCap, primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]
    rw [hbc]; omega
  · dsimp only [ckaBfsRecvOpCap, qb, primQueryBnd_cka_opCap, primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]
    omega
  · dsimp only [qb, primQueryBnd_cka_opCap, primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]; omega
  · dsimp only [qb, primQueryBnd_cka_opCap, primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]; omega

/-! ## §3. Realistic Party / Message / Ciphertext Invariants & `SendHooksSOK` -/

/-- Realistic virtual-party invariant for `B_cka_u` (`#57`): tracks epoch bound `tc ≤ tcCap`,
sender index `ss.2 ≤ sendCap`, `vrTbl k = none` above `tc`, `< 2 ^ 60` receiver index/skipped-key
invariants, and total skipped-key sum `≤ skSumCap` across `0..tc`. -/
@[expose] def ckaBucketVpInv {ℓ : ℕ} {Pt : Type} (tcCap sendCap skSumCap : ℕ)
    (v : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaVpTy).denote) : Prop :=
  let vs? := v.2.2.1
  let vrTbl := v.2.2.2.1
  let tc := v.2.2.2.2.2.2
  tc ≤ tcCap ∧
  (∀ ss, vs? = some ss → ss.2 ≤ sendCap) ∧
  (∀ k > tc, vrTbl k = none) ∧
  (∀ k ≤ tc, ∀ rck ri sk, vrTbl k = some (rck, (ri, sk)) → ri < 2 ^ 60 ∧ ∀ e ∈ sk, e.1 < 2 ^ 60) ∧
  ((List.range (tc + 1)).map fun k =>
    match vrTbl k with | none => 0 | some (_, (_, sk)) => sk.length).sum ≤ skSumCap

theorem ckaBucketVpInv.mono {ℓ : ℕ} {Pt : Type} {tc1 tc2 s1 s2 sk1 sk2 : ℕ}
    (htc : tc1 ≤ tc2) (hs : s1 ≤ s2) (hsk : sk1 ≤ sk2)
    {v : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaVpTy).denote}
    (h : ckaBucketVpInv tc1 s1 sk1 v) : ckaBucketVpInv tc2 s2 sk2 v :=
  ⟨h.1.trans htc, fun ss hss => (h.2.1 ss hss).trans hs, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans hsk⟩

/-- Send-side message header byte-length invariant (`pq.length ≤ pqB ∧ optBytesLen addr ≤ addrB`). -/
@[expose] def ckaSendMsgOK {ℓ : ℕ} {Pt : Type} (pqB addrB : ℕ)
    (m : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) : Prop :=
  m.1.2.1.length ≤ pqB ∧ optBytesLen m.1.2.2.2 ≤ addrB

/-- Send-side wire ciphertext invariant (`ep < 2 ^ 60`, `idx < 2 ^ 60`, `wire.length ≤ capRaw`). -/
@[expose] def ckaSendCtOK {ℓ : ℕ} {Pt : Type} (capRaw : ℕ)
    (hc : (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  hc.1.1 < 2 ^ 60 ∧ hc.2.1 < 2 ^ 60 ∧ hc.2.2.1.1.length ≤ capRaw

/--Closed `startSend` work bound under `sessOpAnsCap ℓ` and `ckaPrngAnsCap = 2048` (`70,000,000`). -/
@[expose] def ckaBstartSendOpCap : ℕ := 70000000

private theorem sessOK_of_and_envFitsW {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S}
    {ι : Type} {T : OracleSpec ι} {I : Iface S T} {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Wd : SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {P : ReductionDsl.Env Γ → Prop} {c : ReductionDsl.Comp O I Γ t}
    {Q : ReductionDsl.Env Γ → t.denote → Prop} {B : ℕ} (h : SessOK w enc A Wd
      (fun ρ => P ρ ∧ Computational.Proofs.WordRAM.Compile.Interface.EnvFitsW w enc ρ) c Q B) :
    SessOK w enc A Wd P c Q B :=
  ⟨fun ρ hp hρ => h.fits ρ ⟨hp, hρ⟩ hρ, fun ρ hp hρ => h.post ρ ⟨hp, hρ⟩ hρ, fun ρ hp hρ => h.dyn ρ ⟨hp, hρ⟩ hρ⟩

/-- Generic `SendHooksSOK` constructor over opaque `{A} {Wd}` from `CkaOpCerts` + `PrimQueryBnd`. -/
theorem sendHooksSOK_of_certs {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {hw0 : 0 < w}
    {A : AnsPred (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (idOf : Party → IdentityKey)
    (B0 B Δcka Δbucket : ℕ) (tL : Option ℕ) (par : Bool)
    (epCap idxCap maxAccCap used tcPre sendCap skSumCap pqB addrB serB : ℕ)
    {RecOK : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
      (cRecTy (KC := BitVec 256) (Γ := CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (CCoins := BitVec 256) (T := Pt) (I := Pt) (KR := BitVec 256) (RSt := BitVec 256)
        (K := BitVec 256) (SS := CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (RS := CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (M := CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × Plain ℓ)
        (E := ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32))).denote → Prop}
    {BinitA BinitB BfsRecv BeqT BlamI : ℕ}
    (hOps : CkaOpCerts (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (A := A) (Wd := Wd)
      idOf B0 B ckaSsInitPost ckaRsInitPost
      (ckaFsSendPre pqB addrB) (ckaFsSendPost (sessOpByteCap ℓ))
      (ckaFsRecvPre serB) (ckaFsRecvPost B0 B serB)
      BinitA BinitB 9500000 3200000 0 6350000 0 0
      (ckaBfsSendOpCap ℓ pqB addrB) BfsRecv BeqT BlamI)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 Wd) (hBv : Wd.s (.base .bv256) () ≤ 6)
    (hQCh : ∀ x, Wd.q (.inr (.inr .chall)) x ≤ 750000) (hQS : ∀ x, Wd.q (.inr (.inr .send)) x ≤ 750000)
    (hQSB : ∀ x, Wd.q (.inr (.inr .sendBad)) x ≤ 750000) (hQCr : ∀ x, Wd.q (.inr (.inr .corr)) x ≤ 800000)
    (hTH : Fits w (healEpoch tL + Δcka)) (htcEp : tcPre + 1 ≤ epCap) (hep60 : epCap + 1 < 2 ^ 60)
    (hsend60 : sendCap + 1 < 2 ^ 60) :
    SendHooksSOK (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) (enc := aEnc ℓ Pt)
      (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
      (hooksCKABucketParPaperC B Δcka Δbucket tL par)
      (fun aux => aux = (idOf .A, idOf .B))
      (fun _ => True)
      (GsOK (fSortCKA ℓ Pt) epCap idxCap maxAccCap used (ckaBucketVpInv tcPre sendCap skSumCap) RecOK)
      (ckaBucketVpInv tcPre sendCap skSumCap)
      (ckaBucketVpInv (tcPre + 1) sendCap skSumCap)
      (ckaBucketVpInv (tcPre + 1) (sendCap + 1) skSumCap)
      (ckaSendMsgOK pqB addrB)
      (ckaSendCtOK (sessOpByteCap ℓ))
      epCap ckaBstartSendOpCap (ckaBfsSendOpCap ℓ pqB addrB) 65000 := by
  let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
  refine
    { vpPre_mid := fun _ hv => hv.mono (Nat.le_succ _) le_rfl le_rfl
      vpMid_post := fun _ hv => hv.mono le_rfl (Nat.le_succ _) le_rfl
      vpPre_tcur := fun _ hv => Nat.le_trans hv.1 (by omega)
      vpMid_tcur := fun _ hv => Nat.le_trans hv.1 (by omega)
      startSend_ok := ?_
      fsSend_ok := ?_
      defaultE_ok := ?_ }
  · intro Γ hE ctxE pE tE γvE σE rE s0E P hNo hPre
    let P' : ReductionDsl.Env (Computational.Proofs.ReductionDsl.MacroLift.mapCtx
        (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop :=
      fun ρ => P ρ ∧ Computational.Proofs.WordRAM.Compile.Interface.EnvFitsW w (aEnc ℓ Pt) ρ
    have haux : ∀ ρ, P' ρ → ρ.get (Computational.Proofs.ReductionDsl.MacroLift.auxVar (fSortCKA ℓ Pt)
          (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B) :=
      fun ρ hp => (hPre ρ hp.1 hp.2).1
    have hh := pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) M hE
      (P := P') (Q := fun _ _ => True)
      hNo.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.1) (fun _ _ _ => trivial)
    have hp := pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) M pE
      (P := P') (Q := fun _ _ => True)
      hNo.2.2.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.1) (fun _ _ _ => trivial)
    have ht := pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) M tE
      (P := P') (Q := fun _ _ => True)
      hNo.2.2.2.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.1) (fun _ _ _ => trivial)
    have hγ := pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) M γvE
      (P := P') (Q := fun _ _ => True)
      hNo.2.2.2.2.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.1)
      (fun _ _ _ => trivial)
    have hσ := pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) M σE
      (P := P') (Q := fun _ _ => True)
      hNo.2.2.2.2.2.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun _ _ _ => trivial)
    have hr := pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) M rE
      (P := P') (Q := fun _ _ => True)
      hNo.2.2.2.2.2.2 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.2.2)
      (fun _ _ _ => trivial)
    have hTH0 : Fits w (healEpoch tL) := fits_mono (Nat.le_add_right _ _) hTH
    have hCore := ckaStartSendC_sessOK (A := A) (Wd := Wd) (hw0 := hw0)
      idOf B0 B Δcka ⟨true, tL, 0⟩ hw64 hPt hTH hTH0 hOps
      (BsBv256 := 6) hBv hQCh hQS hQSB hQCr
      hE ctxE pE tE γvE σE rE haux hh hp ht hγ hσ hr
    refine sessOK_of_and_envFitsW (hCore.conseq (fun _ h => h) ?_ ?_)
    · intro ρ y hp hy
      have hs0 : ckaBucketVpInv tcPre sendCap skSumCap ((compilePureAuxExpr M s0E).eval ρ) :=
        (hPre ρ hp.1 hp.2).2.2.2.1
      refine ⟨trivial, fun γ' T' σ' ss hEq => ?_⟩
      rw [hEq] at hy
      have hss0 : ss.2 = 0 := hy
      rcases hEval : (compilePureAuxExpr M s0E).eval ρ with
        ⟨s_id, s_rk, s_vs, vrTbl, s_γ, s_cur, tc⟩
      rw [hEval] at hs0
      show ckaBucketVpInv (tcPre + 1) sendCap skSumCap (s_id, σ', some ss, vrTbl, γ', some T', tc + 1)
      dsimp only [ckaBucketVpInv] at hs0 ⊢
      have hNoneSucc : vrTbl (tc + 1) = none := hs0.2.2.1 (tc + 1) (Nat.lt_succ_self tc)
      refine ⟨Nat.succ_le_succ hs0.1,
        fun ss' hss' => by cases Option.some.inj hss'; rw [hss0]; exact Nat.zero_le sendCap,
        fun k hk => hs0.2.2.1 k (Nat.lt_of_succ_lt hk),
        fun k hk rck ri sk hvr => ?_, ?_⟩
      · by_cases hktc : k ≤ tc
        · exact hs0.2.2.2.1 k hktc rck ri sk hvr
        · have hkEq : k = tc + 1 := Nat.le_antisymm hk (Nat.gt_of_not_le hktc)
          rw [hkEq, hNoneSucc] at hvr
          cases hvr
      · rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hNoneSucc, Nat.add_zero]
        exact hs0.2.2.2.2
    · dsimp only [ckaBstartSendOpCap]; omega
  · intro Γ hE ctxE pE tE ssE hdrE mE pairE s1E P hNo hPre
    let P' : ReductionDsl.Env (Computational.Proofs.ReductionDsl.MacroLift.mapCtx
        (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop :=
      fun ρ => P ρ ∧ Computational.Proofs.WordRAM.Compile.Interface.EnvFitsW w (aEnc ℓ Pt) ρ
    have haux : ∀ ρ, P' ρ → ρ.get (Computational.Proofs.ReductionDsl.MacroLift.auxVar (fSortCKA ℓ Pt)
          (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B) :=
      fun ρ hp => (hPre ρ hp.1 hp.2).1
    have hh := pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) M hE
      (P := P') (Q := fun _ _ => True)
      hNo.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.1) (fun _ _ _ => trivial)
    have hss := pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) M ssE
      (P := P') (Q := fun ρ y => y = (compilePureAuxExpr M ssE).eval ρ)
      hNo.2.2.2.2.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun _ _ _ => rfl)
    have hhdr := pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) M hdrE
      (P := P') (Q := fun ρ y => y = (compilePureAuxExpr M hdrE).eval ρ)
      hNo.2.2.2.2.2.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun _ _ _ => rfl)
    have hm := pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) M mE
      (P := P') (Q := fun ρ y => y = (compilePureAuxExpr M mE).eval ρ)
      hNo.2.2.2.2.2.2.1 (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun _ _ _ => rfl)
    have hCore := ckaFsSendC_sessOK (A := A) (Wd := Wd) (hw0 := hw0)
      idOf B0 B hOps hE ctxE pE tE ssE hdrE mE pairE haux hh hss hhdr hm
      (fun ρ ss _ m hp hssEq _ hmEq => by
        have hpr := hPre ρ hp.1 hp.2
        have hs1 := hpr.2.2.2.1
        have hssLe : ss.2 ≤ sendCap := hs1.2.1 ss (hpr.2.2.2.2.1.trans (congrArg some hssEq.symm))
        have hmOK : ckaSendMsgOK pqB addrB m := hmEq ▸ hpr.2.2.2.2.2.2.2.1
        exact ⟨Nat.lt_of_le_of_lt (Nat.succ_le_succ hssLe) hsend60, hmOK.1, hmOK.2⟩)
    refine sessOK_of_and_envFitsW (hCore.conseq (fun _ h => h) ?_
      (by simp only [Nat.add_zero, Nat.zero_add]; exact le_rfl))
    intro ρ y hp hy
    have hpr := hPre ρ hp.1 hp.2
    have hs1 := hpr.2.2.2.1
    refine ⟨trivial, fun v' ct hEq => ?_⟩
    rcases hy.1 with ⟨ss, hdr, m, out, hssEq, _, _, hPost, hOutEq⟩
    cases Option.some.inj (hEq.symm.trans hOutEq)
    have hssLe : ss.2 ≤ sendCap := hs1.2.1 ss (hpr.2.2.2.2.1.trans (congrArg some hssEq.symm))
    rcases hEval : (compilePureAuxExpr M s1E).eval ρ with
      ⟨s_id, s_rk, s_vs, vrTbl, s_γ, s_cur, tc⟩
    change ckaBucketVpInv (tcPre + 1) sendCap skSumCap ((compilePureAuxExpr M s1E).eval ρ) at hs1
    rw [hEval] at hs1
    show ckaBucketVpInv (tcPre + 1) (sendCap + 1) skSumCap (s_id, s_rk, some v', vrTbl, s_γ, s_cur, tc) ∧
      ckaSendCtOK (sessOpByteCap ℓ) ((tc, s_cur), ct)
    dsimp only [ckaBucketVpInv, ckaSendCtOK] at hs1 ⊢
    refine ⟨⟨hs1.1, fun ss' hss' => by cases Option.some.inj hss'; rw [hPost.1]; exact Nat.succ_le_succ hssLe,
        hs1.2.2.1, hs1.2.2.2.1, hs1.2.2.2.2⟩,
      ⟨Nat.lt_of_le_of_lt (hs1.1.trans (htcEp.trans (Nat.le_succ epCap))) hep60,
        by rw [hPost.2.1]; exact Nat.lt_of_le_of_lt (Nat.succ_le_succ hssLe) hsend60,
        hPost.2.2⟩⟩
  · exact (defaultEExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd)
      hw64 qb (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))).conseq
      (fun _ h => h)
      (fun _ ct _ hct ep hep _ =>
        ⟨show ep < 2 ^ 60 by omega, by rw [hct.1]; norm_num, by rw [hct.2]; simp⟩)
      le_rfl

end Computational.Proofs.WordRAM.Session.OuterDFCkaSendWitness
