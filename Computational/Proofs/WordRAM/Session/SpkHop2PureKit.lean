/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge  -- proof-setup: allow-public-import spqrSendAtomicC, spqrRecvAtomicC, drSendAtomicC, drReceiveAtomicC, and atomic op smart constructors appear in exported SessOK theorems
public import Computational.Proofs.WordRAM.Session.SpkHop2LiftKit  -- proof-setup: allow-public-import SpkLiftCtx, GhostSnapWFW, Sat, and aEnc appear in exported SessOK theorems
import Computational.Proofs.E2E.Dsl.DrSessionSimHooks
import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
import Computational.Proofs.E2E.Dsl.DrSessionSimSend
import Computational.Proofs.E2E.Dsl.SmReachInvParty
import Computational.Proofs.E2E.Dsl.SpqrSim
import Computational.Proofs.E2E.Dsl.SpqrSimChain
import Computational.Proofs.E2E.Dsl.SpqrSimHist
import Computational.Proofs.E2E.Dsl.SpqrSimRecv
import Computational.Proofs.E2E.Dsl.SpqrSimSend
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
import Computational.Proofs.SpecLemmas.Session.ACD19.SM.CostedTables
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.InlineGhostState
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.BlobLenLe
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Computational.Specifications.Session.PrimOracle
import Mathlib.Tactic.Linarith

/-!
# `SessOK` for `spqrSendAtomicC`, `spqrRecvAtomicC`, `drSendAtomicC`, & `drReceiveAtomicC` (`Session/SpkHop2PureKit`)

**Not trusted.** Discharges `ctx.OK` (`SpkLiftCtx`) for the closed SPQR V1 and Double Ratchet
simulators lifted into `atomicSessionOps`:

1. **Fast Pure-Expression, Bounded-`foldrB`, & Atomic Pure-Op `SessOK` Kit (`§1`)**:
   * `isFixedIoPureOp`, `isFixedPureOpSession`, `isNoGrowFixedPureE`, and `ok_noGrowFixedPureE`:
     zero-`whnf` static discharge of pure expressions whose operators have constant I/O width and
     no value-growing arithmetic/list constructors.
   * `foldr_take_inv_measure`: generic invariant + `+1`-step measure bound for `.foldrB K` loops.
   * Atomic pure/tabled wrappers: `ok_u8OfNat`, `ok_bytesLen32`, `ok_bytesEq35`,
     `ok_spqrAssembleMsg`, `ok_spqrChainNextKey_general`, `encode_list_take_le`,
     `encode_list_drop_le`, `encode_list_set_getElem?_le`, `ghostSnapWFW_mono`, and
     `sat_ghostJoinPartsShpW_of_invs`.
2. **SPQR V1 Send & Receive `SessOK` (`§2`)**:
   * `ok_spqrSendAtomicC` (`Ba + 2 ^ 38`) and `ok_spqrRecvAtomicC` (`Ba + 128 * B_wire + 69 * 2 ^ 33`),
     both preserving `Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1)` on the updated SPQR state.
3. **Double Ratchet + SPQR V1 Send & Receive `SessOK` (`§3`)**:
   * `ok_drSendAtomicC` (`Ba + 16384 * ℓ + 2 ^ 38 + 2 ^ 35`) and `ok_drReceiveAtomicC`
     (`Ba + 512 * B_wire + 8192 * ℓ + 2 ^ 39 + 2 ^ 37`), advancing `GhostSnapWFW epMax` to
     `GhostSnapWFW (epMax + 1)`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey)
open CryptoGames.SM (sendsInE)
open CryptoVerification.E2E (Bytes serializedPartyAddresses)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicPureOp AtomicSort AtomicSpqrKemOp AtomicSymOp B BV128 BV256 BV512 Comp Env
  Expr GhostStT IdKey Iface Ops PK PU32 PlainT PtT Sig Ty U32 U64 U8 Var atomicPureOps
  atomicSessionOps atomicSig bits drRecvChainT drSenderChainT ghostJoinEval ghostPartsT
  ghostSplitEval signalHdrT signalParsedT spqrChainT spqrDirT spqrEpochLinkT spqrJoinEval
  spqrParamsT spqrPrevEntryT spqrSplitEval spqrStatePartsT spqrVnT)
open Computational.Proofs.E2E.Dsl.DrSessionSimHooks (advanceSingleChainC chainAdvAccT drop1BE
  expectedAddrsE findChainWithIdx5E getDZero5E gpCEps gpEp gpIsB gpLocId gpMk gpPend gpPqSt
  gpPrevCtr gpRcs gpRemId gpRk gpSc gpVer optBytes32LitE pushEvict5E replaceFirstChain5E sendAddrsE
  sessionVersionEffE takeSkippedFromListE)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drChainActiveT drRatchetMidT drReceiveC
  drRecvAfterAdvE drRecvChainSetupE drRecvConsumeC drRecvConsumeOutT drRecvDhStepE drRecvFinishE
  drRecvMsgT drRecvOutT drRecvPreE drRecvPreT drRecvSetupOutT drRecvTakeSkippedE)
open Computational.Proofs.E2E.Dsl.DrSessionSimSend (drSendC drSendPostE drSendPreE drSendPreT)
open Computational.Proofs.E2E.Dsl.SmReachInvParty (serializedPartyAddresses_length_le_128)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.E2E.Dsl.SpqrSimChain (clearLinkSendNext clearLinkSendNextExpr
  clearSendPrefixV linksClearSendPrefixExpr listDropExpr listGetExpr listSetExpr spqrAddEpochOptComp
  spqrBraidRecvC spqrBraidSendC spqrChainAddEpochC spqrChainFromVnC spqrChainNextKeyC
  spqrChainSendKeyComp spqrEpochIdxExpr spqrNegotiateInitC spqrResolveChainComp)
open Computational.Proofs.E2E.Dsl.SpqrSimHist (spqrCatchAccT spqrChainRecvKeyComp spqrDirKeyComp
  spqrDirKeyFwdComp spqrKeyAdvanceComp spqrKeyAdvanceFuelComp spqrKeyAdvanceStep spqrListRevExpr
  spqrPrevGcExpr spqrPrevGcFuelExpr spqrPrevGetExpr spqrPrevGetFuelExpr)
open Computational.Proofs.E2E.Dsl.SpqrSimRecv (spqrPreambleT spqrRecvComp spqrRecvGreaterComp
  spqrRecvPrepStateComp spqrRecvV1BodyComp spqrRunRecvChainComp)
open Computational.Proofs.E2E.Dsl.SpqrSimSend (spqrRunSendChainComp spqrSendComp)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (cost_sessPureOp
  drReceiveAtomicC drRecvAtomicOutT drSendAtomicC emptyE2EIface eval_sessPureOp liftCompEmpty
  liftCryptoOpExpr liftCtx liftCurveOpExpr liftExpr liftOpExpr liftPureOpExpr liftSort liftTy
  liftVar sessCurveOp sessGroupOp sessPtDecOp sessPtEncOp sessPureOp sessSpqrKemOp sessSymOp
  spqrRecvAtomicC spqrSendAtomicC wk1Comp zeroPqxdhPrims)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_bool_length
  lawfulBitCodec_bitVec)
open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps exprWork exprWork_le_cost_on)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables (e2eOps e2eSig)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encode_identityKey_len)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW gsupp opFitsK
  wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (Caps Sat Shp valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax fits_mono)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (bits_mono)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessPureOpSz_le_ioW)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (withAtomicSmp)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (spkSessXS)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (outerPureHooks_sound
  spqrStatePartsConstShp)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit (bitCodec_encode_len_le_shpEncCap
 caps_spqrStatePartsConstShp noPtUnit_io_le_two_mul_encode ok_aes256CbcDec ok_aes256CbcEnc
 ok_chainStep ok_deriveMsgKeys ok_ghostStateJoin ok_sessOp_of_domLen
 ok_sessionKeyPairGen ok_sessionRootCreateChain ok_signalMsgEncode ok_signalMsgParse
 ok_signalMsgVerifyMac 
 ok_spqrNegotiateInit ok_spqrParsePreamble ok_spqrStateJoin ok_spqrStateSplit
 shpEncCap spqrChain_noTbl spqrStatePartsConstShp_enc_le spqrStateParts_noTbl)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.SpkLiftCtxExt (ok_bind ok_bool ok_caseOptE
  ok_caseOpt_any ok_fstE ok_iteE ok_ite_any ok_nat ok_none ok_notE ok_pureOpE ok_sndE
  ok_var)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (hop2CoinLiftCtx hop2PtPrfLiftCtx oPtEq)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW SpkLiftCtx ghostJoinEval_wfW_and_fits
 ghostJoinPartsShpW ghostSnapPartsShpW noPtEqE spkOpDomSlope spkOpQConst
 spkPureOnlyE)
open CryptoVerification.E2E.RAM (sessionRAMTimeMax)
open MainSecurity (RAMWidthOK RAMWordWindow)

namespace Computational.Proofs.WordRAM.Session.SpkHop2PureKit

private abbrev EB {ℓ : ℕ} (w : ℕ+) : Ty (e2eSig ℓ) := CryptoVerification.E2E.Costed.B (ℓ := ℓ) w
private abbrev EU8 {ℓ : ℕ} : Ty (e2eSig ℓ) := CryptoVerification.E2E.Costed.U8 (ℓ := ℓ)
private abbrev EU32 {ℓ : ℕ} : Ty (e2eSig ℓ) := CryptoVerification.E2E.Costed.U32 (ℓ := ℓ)
private abbrev EU64 {ℓ : ℕ} : Ty (e2eSig ℓ) := CryptoVerification.E2E.Costed.U64 (ℓ := ℓ)
private abbrev EBV256 {ℓ : ℕ} : Ty (e2eSig ℓ) := CryptoVerification.E2E.Costed.BV256 (ℓ := ℓ)

section PureKit

theorem ghostSnapWFW_mono {epMax epMax' : ℕ} (h : epMax ≤ epMax') {g : GhostState Bytes}
    (hg : GhostSnapWFW epMax g) : GhostSnapWFW epMax' g :=
  ⟨hg.1, hg.2.1.trans h, (fun ep hep => (hg.2.2.1 ep hep).trans h), hg.2.2.2.1, hg.2.2.2.2⟩

private theorem fits_of_lt64 {w : ℕ} (hw64 : 64 ≤ w) (k : ℕ) (hk : k < 2 ^ 64) : Fits w k :=
  lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hw64)

/-- O(1) GMP kernel-`rfl` natural strict inequality (`n < m` when `0 < m`), avoiding unary `Nat.ble`! -/
@[expose] def fastNatLt (n m : ℕ) : Bool :=
  Nat.beq (n / m) 0

theorem fastNatLt_iff {n m : ℕ} (hm : 0 < m) :
    fastNatLt n m = true ↔ n < m := by
  simp only [fastNatLt, Nat.beq_eq, Nat.div_eq_zero_iff]
  omega

/-- Pure `AtomicPureOp`s whose input/output word counts, output `ValFitsW w` (`64 ≤ w`), and
`1600 * (cost + ioW) ≤ 32768 * cost` hold unconditionally for ALL arguments `x`. -/
@[expose] def isFixedIoPureOp : AtomicPureOp → Bool
  | .u8Lit _ | .u8ToNat | .u8Eq | .u8Lt
  | .u32Lit _ | .u32ToNat | .u32Eq | .u32Lt | .u32Add | .u32Sub | .u32BeBytes
  | .pu32Lit _ | .pu32ToNat | .pu32Eq | .pu32ToU32 | .u32ToPu32
  | .u64Lit _ | .u64ToNat | .u64Eq | .u64Lt | .u64Add | .u64Sub | .u64Trunc8 | .u64LeBytes
  | .bv128Lit _ | .bv128Eq | .bv128Xor | .bv128ToBytes16
  | .bv256Lit _ | .bv256Eq | .bv256ToBytes32 | .bv256ToPbytes32
  | .bv512Lit _ | .bv512ToBytes64 | .bv512ToPbytes64
  | .idKeyEq | .pkEq => true
  | .finEq n => fastNatLt n 0x8000000000000001
  | .finVal n => fastNatLt n 0x8000000000000001
  | .bytesLit w0 v => fastNatLt (w0 : ℕ) 0x100000000000 && fastNatLt v.length 129
  | .pbytesLit w0 v => fastNatLt (w0 : ℕ) 0x100000000000 && fastNatLt v.length 129
  | _ => false

/-- Session-level operator predicate lifting `isFixedIoPureOp`. -/
@[expose] def isFixedPureOpSession {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Bool
  | .inl (.inl (.inl (.inl p))) => isFixedIoPureOp p
  | _ => false

theorem fixedIoPureOp_bounds {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (p : AtomicPureOp) (hp : isFixedIoPureOp p = true) (x : (p.dom ℓ Pt).denote) :
    (atomicPureOps ℓ Pt).ioW p x ≤ 12 ∧
    1 ≤ p.cost ℓ ∧
    ValFitsW w (aEnc ℓ Pt) (p.cod ℓ Pt) (p.eval ℓ Pt x) ∧
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW p x + 1)) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hf : ∀ k, k < 2 ^ 64 → Fits w k := fun k hk => lt_of_lt_of_le hk h2pow
  have hio_and_val :
      (atomicPureOps ℓ Pt).ioW p x ≤ 12 ∧ 1 ≤ p.cost ℓ ∧
      ValFitsW w (aEnc ℓ Pt) (p.cod ℓ Pt) (p.eval ℓ Pt x) := by
    cases p <;> try exact Bool.noConfusion hp
    case pbytesLit w0 v =>
      obtain ⟨_, hv0⟩ := Bool.and_eq_true_iff.mp hp
      have hv : v.length ≤ 128 := by have := (fastNatLt_iff (by decide)).mp hv0; omega
      have hw0_pos : 0 < (w0 : ℕ) := w0.pos
      refine ⟨?_, ?_, ?_⟩
      · show 1 + ((v.length + 31) / 32 + 1) ≤ 12; omega
      · show 1 ≤ (w0 : ℕ) + v.length; omega
      · show Fits w (aEnc ℓ Pt (.pbytes w0) v).length
        rw [aEnc_pbytes_length]; exact hf _ (by omega)
    case bytesLit w0 v =>
      obtain ⟨_, hv0⟩ := Bool.and_eq_true_iff.mp hp
      have hv : v.length ≤ 128 := by have := (fastNatLt_iff (by decide)).mp hv0; omega
      have hw0_pos : 0 < (w0 : ℕ) := w0.pos
      refine ⟨?_, ?_, ?_⟩
      · show 1 + ((v.length + 31) / 32 + 1) ≤ 12; omega
      · show 1 ≤ (w0 : ℕ) + v.length; omega
      · show Fits w (aEnc ℓ Pt (.bytes w0) v).length
        rw [aEnc_bytes_length]; exact hf _ (by omega)
    case pu32Lit k0 =>
      refine ⟨by show 1 + 1 ≤ 12; decide, by show 1 ≤ 1; decide, ?_⟩
      show Fits w (BitCodec.encode k0.toBitVec).length
      rw [encode_bv_length]; exact hf _ (by decide)
    case pu32ToNat =>
      have hlt : (x : UInt32).toNat < 2 ^ 32 := x.toBitVec.isLt
      have hb : bits x.toNat ≤ 33 := (bits_mono (le_of_lt hlt)).trans (by decide)
      refine ⟨by show 1 + (bits x.toNat / 256 + 1) ≤ 12; omega,
        by show 1 ≤ 32; decide, ?_⟩
      show Fits w x.toNat
      exact hf x.toNat (by omega)
    case pu32Eq =>
      exact ⟨by show (1 + 1 + 1) + 1 ≤ 12; decide, by show 1 ≤ 1; decide, trivial⟩
    case pu32ToU32 =>
      refine ⟨by show 1 + 1 ≤ 12; decide, by show 1 ≤ 1; decide, ?_⟩
      show Fits w (BitCodec.encode (AtomicPureOp.eval ℓ Pt .pu32ToU32 x)).length
      rw [encode_bv_length]; exact hf _ (by decide)
    case u32ToPu32 =>
      refine ⟨by show 1 + 1 ≤ 12; decide, by show 1 ≤ 1; decide, ?_⟩
      show Fits w (BitCodec.encode (AtomicPureOp.eval ℓ Pt .u32ToPu32 x).toBitVec).length
      rw [encode_bv_length]; exact hf _ (by decide)
    case u8Lit v0 =>
      refine ⟨by show 1 + 1 ≤ 12; decide, by show 1 ≤ 1; decide, ?_⟩
      show Fits w (BitCodec.encode v0).length
      rw [encode_bv_length]; exact hf _ (by decide)
    case u8ToNat =>
      have hlt : (x : BitVec 8).toNat < 2 ^ 8 := x.isLt
      have hb : bits x.toNat ≤ 9 := (bits_mono (le_of_lt hlt)).trans (by decide)
      refine ⟨by show 1 + (bits x.toNat / 256 + 1) ≤ 12; omega,
        by show 1 ≤ 8; decide, ?_⟩
      show Fits w x.toNat
      exact hf x.toNat (by omega)
    case u8Eq =>
      exact ⟨by show (1 + 1 + 1) + 1 ≤ 12; decide, by show 1 ≤ 1; decide, trivial⟩
    case u8Lt =>
      exact ⟨by show (1 + 1 + 1) + 1 ≤ 12; decide, by show 1 ≤ 1; decide, trivial⟩
    case u32Lit v0 =>
      refine ⟨by show 1 + 1 ≤ 12; decide, by show 1 ≤ 1; decide, ?_⟩
      show Fits w (BitCodec.encode v0).length
      rw [encode_bv_length]; exact hf _ (by decide)
    case u32ToNat =>
      have hlt : (x : BitVec 32).toNat < 2 ^ 32 := x.isLt
      have hb : bits x.toNat ≤ 33 := (bits_mono (le_of_lt hlt)).trans (by decide)
      refine ⟨by show 1 + (bits x.toNat / 256 + 1) ≤ 12; omega,
        by show 1 ≤ 32; decide, ?_⟩
      show Fits w x.toNat
      exact hf x.toNat (by omega)
    case u32Eq =>
      exact ⟨by show (1 + 1 + 1) + 1 ≤ 12; decide, by show 1 ≤ 1; decide, trivial⟩
    case u32Lt =>
      exact ⟨by show (1 + 1 + 1) + 1 ≤ 12; decide, by show 1 ≤ 1; decide, trivial⟩
    case u32Add =>
      refine ⟨by show (1 + 1 + 1) + 1 ≤ 12; decide, by show 1 ≤ 1; decide, ?_⟩
      show Fits w (BitCodec.encode (AtomicPureOp.eval ℓ Pt .u32Add x)).length
      rw [encode_bv_length]; exact hf _ (by decide)
    case u32Sub =>
      refine ⟨by show (1 + 1 + 1) + 1 ≤ 12; decide, by show 1 ≤ 1; decide, ?_⟩
      show Fits w (BitCodec.encode (AtomicPureOp.eval ℓ Pt .u32Sub x)).length
      rw [encode_bv_length]; exact hf _ (by decide)
    case u32BeBytes =>
      have hlen : (CryptoGames.HMAC.toBEBytes 4 x).length = 4 := rfl
      refine ⟨?_, by show 1 ≤ 4; decide, ?_⟩
      · show 1 + (((CryptoGames.HMAC.toBEBytes 4 x).length + 31) / 32 + 1) ≤ 12
        rw [hlen]; decide
      · show Fits w (aEnc ℓ Pt (.bytes 4) (CryptoGames.HMAC.toBEBytes 4 x)).length
        rw [aEnc_bytes_length, hlen]; exact hf _ (by decide)
    case u64Lit v0 =>
      refine ⟨by show 1 + 1 ≤ 12; decide, by show 1 ≤ 2; decide, ?_⟩
      show Fits w (BitCodec.encode v0).length
      rw [encode_bv_length]; exact hf _ (by decide)
    case u64ToNat =>
      have hlt : (x : BitVec 64).toNat < 2 ^ 64 := x.isLt
      have hb : bits x.toNat ≤ 65 := (bits_mono (le_of_lt hlt)).trans (by decide)
      refine ⟨by show 1 + (bits x.toNat / 256 + 1) ≤ 12; omega,
        by show 1 ≤ 64; decide, ?_⟩
      show Fits w x.toNat
      exact hf x.toNat hlt
    case u64Eq =>
      exact ⟨by show (1 + 1 + 1) + 1 ≤ 12; decide, by show 1 ≤ 2; decide, trivial⟩
    case u64Lt =>
      exact ⟨by show (1 + 1 + 1) + 1 ≤ 12; decide, by show 1 ≤ 2; decide, trivial⟩
    case u64Add =>
      refine ⟨by show (1 + 1 + 1) + 1 ≤ 12; decide, by show 1 ≤ 2; decide, ?_⟩
      show Fits w (BitCodec.encode (AtomicPureOp.eval ℓ Pt .u64Add x)).length
      rw [encode_bv_length]; exact hf _ (by decide)
    case u64Sub =>
      refine ⟨by show (1 + 1 + 1) + 1 ≤ 12; decide, by show 1 ≤ 2; decide, ?_⟩
      show Fits w (BitCodec.encode (AtomicPureOp.eval ℓ Pt .u64Sub x)).length
      rw [encode_bv_length]; exact hf _ (by decide)
    case u64Trunc8 =>
      refine ⟨by show 1 + 1 ≤ 12; decide, by show 1 ≤ 1; decide, ?_⟩
      show Fits w (BitCodec.encode (AtomicPureOp.eval ℓ Pt .u64Trunc8 x)).length
      rw [encode_bv_length]; exact hf _ (by decide)
    case u64LeBytes =>
      have hlen : (ReductionDsl.toLEBytes 8 x).length = 8 := by simp [ReductionDsl.toLEBytes]
      refine ⟨?_, by show 1 ≤ 8; decide, ?_⟩
      · show 1 + (((ReductionDsl.toLEBytes 8 x).length + 31) / 32 + 1) ≤ 12
        rw [hlen]; decide
      · show Fits w (aEnc ℓ Pt (.bytes 8) (ReductionDsl.toLEBytes 8 x)).length
        rw [aEnc_bytes_length, hlen]; exact hf _ (by decide)
    case finVal n =>
      have hn : n ≤ 2 ^ 63 := by
        have hlt := (fastNatLt_iff (by decide)).mp hp
        have hpow : (0x8000000000000001 : ℕ) = 2 ^ 63 + 1 := by decide
        omega
      have hlt : (x : Fin n).val < n := x.isLt
      have hb : bits x.val ≤ 64 := (bits_mono ((le_of_lt hlt).trans hn)).trans (by decide)
      refine ⟨by show (bits x.val / 256 + 1) + (bits x.val / 256 + 1) ≤ 12; omega,
        by show 1 ≤ 1; decide, ?_⟩
      show Fits w x.val
      exact hf x.val (by omega)
    case finEq n =>
      have hn : n ≤ 2 ^ 63 := by
        have hlt := (fastNatLt_iff (by decide)).mp hp
        have hpow : (0x8000000000000001 : ℕ) = 2 ^ 63 + 1 := by decide
        omega
      have h1 : bits (x.1 : Fin n).val ≤ 64 :=
        (bits_mono ((le_of_lt x.1.isLt).trans hn)).trans (by decide)
      have h2 : bits (x.2 : Fin n).val ≤ 64 :=
        (bits_mono ((le_of_lt x.2.isLt).trans hn)).trans (by decide)
      refine ⟨by show (1 + (bits x.1.val / 256 + 1) + (bits x.2.val / 256 + 1)) + 1 ≤ 12; omega,
        by show 1 ≤ 2; decide, trivial⟩
    case bv128Lit v0 =>
      refine ⟨by show 1 + 1 ≤ 12; decide, by show 1 ≤ 2; decide, ?_⟩
      show Fits w (BitCodec.encode v0).length
      rw [encode_bv_length]; exact hf _ (by decide)
    case bv128Eq =>
      exact ⟨by show (1 + 1 + 1) + 1 ≤ 12; decide, by show 1 ≤ 2; decide, trivial⟩
    case bv128Xor =>
      refine ⟨by show (1 + 1 + 1) + 1 ≤ 12; decide, by show 1 ≤ 2; decide, ?_⟩
      show Fits w (BitCodec.encode (AtomicPureOp.eval ℓ Pt .bv128Xor x)).length
      rw [encode_bv_length]; exact hf _ (by decide)
    case bv128ToBytes16 =>
      have hlen : (ReductionDsl.toLEBytes 16 x).length = 16 := by simp [ReductionDsl.toLEBytes]
      refine ⟨?_, by show 1 ≤ 16; decide, ?_⟩
      · show 1 + (((ReductionDsl.toLEBytes 16 x).length + 31) / 32 + 1) ≤ 12
        rw [hlen]; decide
      · show Fits w (aEnc ℓ Pt (.bytes 16) (ReductionDsl.toLEBytes 16 x)).length
        rw [aEnc_bytes_length, hlen]; exact hf _ (by decide)
    case bv256Lit v0 =>
      refine ⟨by show 1 + 1 ≤ 12; decide, by show 1 ≤ 2; decide, ?_⟩
      show Fits w (BitCodec.encode v0).length
      rw [encode_bv_length]; exact hf _ (by decide)
    case bv256Eq =>
      exact ⟨by show (1 + 1 + 1) + 1 ≤ 12; decide, by show 1 ≤ 2; decide, trivial⟩
    case bv256ToPbytes32 =>
      have hlen : (SignalPqxdh.word256ToBytes x).length = 32 := by simp [SignalPqxdh.word256ToBytes]
      refine ⟨?_, by show 1 ≤ 32; decide, ?_⟩
      · show 1 + (((SignalPqxdh.word256ToBytes x).length + 31) / 32 + 1) ≤ 12
        rw [hlen]; decide
      · show Fits w (aEnc ℓ Pt (.pbytes 32) (SignalPqxdh.word256ToBytes x)).length
        rw [aEnc_pbytes_length, hlen]; exact hf _ (by decide)
    case bv256ToBytes32 =>
      have hlen : (CryptoGames.HMAC.keyToBytes32 x).length = 32 := by
        simp [CryptoGames.HMAC.keyToBytes32]
      refine ⟨?_, by show 1 ≤ 32; decide, ?_⟩
      · show 1 + (((CryptoGames.HMAC.keyToBytes32 x).length + 31) / 32 + 1) ≤ 12
        rw [hlen]; decide
      · show Fits w (aEnc ℓ Pt (.bytes 32) (CryptoGames.HMAC.keyToBytes32 x)).length
        rw [aEnc_bytes_length, hlen]; exact hf _ (by decide)
    case bv512Lit v0 =>
      refine ⟨by show 1 + 2 ≤ 12; decide, by show 1 ≤ 3; decide, ?_⟩
      show Fits w (BitCodec.encode v0).length
      rw [encode_bv_length]; exact hf _ (by decide)
    case bv512ToBytes64 =>
      have hlen : (CryptoVerification.LibsignalSpqrV1.coinBytes x).length = 64 :=
        CryptoVerification.LibsignalSpqrV1.coinBytes_length x
      refine ⟨?_, by show 1 ≤ 64; decide, ?_⟩
      · show 2 + (((CryptoVerification.LibsignalSpqrV1.coinBytes x).length + 31) / 32 + 1) ≤ 12
        rw [hlen]; decide
      · show Fits w (aEnc ℓ Pt (.bytes 64) (CryptoVerification.LibsignalSpqrV1.coinBytes x)).length
        rw [aEnc_bytes_length, hlen]; exact hf _ (by decide)
    case bv512ToPbytes64 =>
      have hlen : (CryptoVerification.E2E.toU8
          (CryptoVerification.LibsignalSpqrV1.coinBytes x)).length = 64 := by
        simp [CryptoVerification.E2E.toU8, CryptoVerification.LibsignalSpqrV1.coinBytes_length]
      refine ⟨?_, by show 1 ≤ 64; decide, ?_⟩
      · show 2 + (((CryptoVerification.E2E.toU8
          (CryptoVerification.LibsignalSpqrV1.coinBytes x)).length + 31) / 32 + 1) ≤ 12
        rw [hlen]; decide
      · show Fits w (aEnc ℓ Pt (.pbytes 64) (CryptoVerification.E2E.toU8
          (CryptoVerification.LibsignalSpqrV1.coinBytes x))).length
        rw [aEnc_pbytes_length, hlen]; exact hf _ (by decide)
    case idKeyEq =>
      exact ⟨by show (1 + 2 + 2) + 1 ≤ 12; decide, by show 1 ≤ 2; decide, trivial⟩
    case pkEq =>
      exact ⟨by show (1 + 2 + 2) + 1 ≤ 12; decide, by show 1 ≤ 2; decide, trivial⟩
  obtain ⟨hio, hcost, hval⟩ := hio_and_val
  refine ⟨hio, hcost, hval, hf _ ?_⟩
  dsimp only [opFitsK]
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192) (Nat.add_le_add_right hio 1)
  omega

/-- Every expression whose `.op` nodes satisfy `isFixedPureOpSession` has `noPtEqE = true`,
`spkPureOnlyE = true`, and `exprWork ctx.W.f e ρ ≤ 32768 * e.cost` for ALL `ρ`. -/
theorem exprWork_le_cost_fixedPure {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (he : ExprOps (fun o => isFixedPureOpSession o = true) e) :
    noPtEqE e = true ∧ spkPureOnlyE e = true ∧
      ∀ ρ : Env Γ, exprWork ctx.W.f e ρ ≤ 32768 * e.cost := by
  have hflags : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
      (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ' t'),
      ExprOps (fun o => isFixedPureOpSession o = true) a →
      noPtEqE a = true ∧ spkPureOnlyE a = true := by
    intro Γ' t' a ha
    induction a with
    | var _ | unit | bool _ | nat _ | none | nil => exact ⟨rfl, rfl⟩
    | op o sub ih =>
        rcases o with (((p | (_ | _)) | _) | (_ | _)) | _ <;>
          try exact Bool.noConfusion ha.1
        obtain ⟨h1, h2⟩ := ih ha.2
        exact ⟨h1, h2⟩
    | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
    | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih ha
    | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
    | and _ _ iha ihb | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
    | appendL _ _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb
    | mapB _ _ _ iha ihb | tget _ _ iha ihb | letE _ _ iha ihb =>
        obtain ⟨na, pa⟩ := iha ha.1
        obtain ⟨nb, pb⟩ := ihb ha.2
        dsimp only [noPtEqE, spkPureOnlyE]
        rw [na, nb, pa, pb]; exact ⟨rfl, rfl⟩
    | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
    | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
        obtain ⟨na, pa⟩ := iha ha.1
        obtain ⟨nb, pb⟩ := ihb ha.2.1
        obtain ⟨nc, pc⟩ := ihc ha.2.2
        dsimp only [noPtEqE, spkPureOnlyE]
        rw [na, nb, nc, pa, pb, pc]; exact ⟨rfl, rfl⟩
  obtain ⟨hno, hpure⟩ := hflags e he
  refine ⟨hno, hpure, fun ρ => exprWork_le_cost_on (cOp := 32768) (fun o ho x => ?_) e he ρ⟩
  rcases o with (((p | (_ | _)) | _) | (_ | _)) | _ <;>
    try exact Bool.noConfusion ho
  have hne :
      (Sum.inl (Sum.inl (Sum.inl (Sum.inl p))) :
        (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) ≠ oPtEq := by rintro ⟨⟩
  have h1 := ctx.wf_le_nonPtEq (.inl (.inl (.inl (.inl p)))) hne x
  have h2 := sessPureOpSz_le_ioW (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) ctx.hw64 (.inl (.inl (.inl (.inl p)))) x
  obtain ⟨hio, hcost, -, -⟩ := fixedIoPureOp_bounds (ℓ := ℓ) (Pt := Pt) ctx.hw64 ctx.hw192 p ho x
  have hc_eq :
      (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cost (.inl (.inl (.inl (.inl p)))) =
        p.cost ℓ := rfl
  have hio_eq :
      (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).ioW (.inl (.inl (.inl (.inl p)))) x =
        (atomicPureOps ℓ Pt).ioW p x := rfl
  change ctx.W.f (.inl (.inl (.inl (.inl p)))) x ≤ _ at h1
  rw [hc_eq] at h1 ⊢; rw [hio_eq] at h2
  nlinarith

/-- Syntactic check for pure expressions with only `isFixedPureOpSession` ops, all static constants
`< 2 ^ 64`, and no `.add`, `.mulK`, or `.cons` nodes (`exprFitsW` holds unconditionally for ALL `ρ`).
Defined directly via `@Expr.rec` with constant motive `Bool` so `whnf` reduces in `O(size)` steps
with zero `Expr.below` overhead on large context lists `Γ`! -/
@[expose] noncomputable def isNoGrowFixedPureE {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) : Bool :=
  @Expr.rec (atomicSig ℓ Pt) (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (fun _ _ _ => Bool)
    (fun _ => true)
    true
    (fun _ => true)
    (fun n => fastNatLt n 0x10000000000000000)
    (fun _ _ _ _ => false)
    (fun _ _ ha hb => ha && hb)
    (fun _ _ _ => false)
    (fun k _ ha => fastNatLt k 0x10000000000000000 && ha)
    (fun k _ ha => fastNatLt k 0x10000000000000000 && ha)
    (fun _ _ ha hb => ha && hb)
    (fun _ _ ha hb => ha && hb)
    (fun _ ha => ha)
    (fun _ _ ha hb => ha && hb)
    (fun _ _ _ hc ha hb => hc && ha && hb)
    (fun _ _ ha hb => ha && hb)
    (fun _ ha => ha)
    (fun _ ha => ha)
    (fun _ ha => ha)
    (fun _ ha => ha)
    true
    (fun _ ha => ha)
    (fun _ _ _ hc ha hb => hc && ha && hb)
    (fun _ _ _ hc ha hb => hc && ha && hb)
    (fun _ _ ha hb => ha && hb)
    (fun o _ ha => isFixedPureOpSession o && ha)
    true
    (fun _ _ _ _ => false)
    (fun _ ha => ha)
    (fun _ _ ha hb => ha && hb)
    (fun K _ _ ha hb => fastNatLt K 0x10000000000000000 && ha && hb)
    (fun K _ _ hl hp => fastNatLt K 0x10000000000000000 && hl && hp)
    (fun K _ _ hl hp => fastNatLt K 0x10000000000000000 && hl && hp)
    (fun K _ _ hl hp => fastNatLt K 0x10000000000000000 && hl && hp)
    (fun K _ _ _ hl hz hf => fastNatLt K 0x10000000000000000 && hl && hz && hf)
    (fun _ ha => ha)
    (fun _ _ hm hi => hm && hi)
    (fun _ _ _ hm hi ha => hm && hi && ha)
    Γ t e

theorem isNoGrowFixedPureE_imp {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t),
      isNoGrowFixedPureE e = true →
      ExprOps (fun o => isFixedPureOpSession o = true) e ∧
        ∀ ρ : Env Γ, exprFitsW w (aEnc ℓ Pt) e ρ := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hf : ∀ k, k < 2 ^ 64 → Fits w k := fun k hk => lt_of_lt_of_le hk h2pow
  have hf64 : ∀ k, fastNatLt k 0x10000000000000000 = true → Fits w k := fun k hk => by
    have hlt := (fastNatLt_iff (by decide)).mp hk
    have hpow : (0x10000000000000000 : ℕ) = 2 ^ 64 := by decide
    exact hf k (hpow ▸ hlt)
  intro Γ t e he
  induction e with
  | var _ | unit | bool _ | none | nil => exact ⟨trivial, fun _ => trivial⟩
  | nat n => exact ⟨trivial, fun _ => hf64 n he⟩
  | add _ _ | mulK _ _ | cons _ _ => exact Bool.noConfusion he
  | divK k a iha =>
      obtain ⟨hk, ha⟩ := Bool.and_eq_true_iff.mp he
      obtain ⟨hoa, hfa⟩ := iha ha
      exact ⟨hoa, fun ρ => ⟨hf64 k hk, hfa ρ⟩⟩
  | modK k a iha =>
      obtain ⟨hk, ha⟩ := Bool.and_eq_true_iff.mp he
      obtain ⟨hoa, hfa⟩ := iha ha
      exact ⟨hoa, fun ρ => ⟨hf64 k hk, hfa ρ⟩⟩
  | not a iha | fst a iha | snd a iha | inl a iha | inr a iha | some a iha | len a iha
  | tconst a iha => exact iha he
  | op o a iha =>
      obtain ⟨ho, ha⟩ := Bool.and_eq_true_iff.mp he
      obtain ⟨hoa, hfa⟩ := iha ha
      refine ⟨⟨ho, hoa⟩, fun ρ => ⟨hfa ρ, ?_⟩⟩
      rcases o with (((p | (_ | _)) | _) | (_ | _)) | _ <;>
        try exact Bool.noConfusion ho
      obtain ⟨_, _, hval, hio⟩ := fixedIoPureOp_bounds (ℓ := ℓ) (Pt := Pt) hw64 hw192 p ho (a.eval ρ)
      exact ⟨hval, hio⟩
  | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb | pair a b iha ihb
  | take a b iha ihb | tget a b iha ihb =>
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp he
      obtain ⟨hoa, hfa⟩ := iha ha
      obtain ⟨hob, hfb⟩ := ihb hb
      exact ⟨⟨hoa, hob⟩, fun ρ => ⟨hfa ρ, hfb ρ⟩⟩
  | letE a b iha ihb =>
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp he
      obtain ⟨hoa, hfa⟩ := iha ha
      obtain ⟨hob, hfb⟩ := ihb hb
      exact ⟨⟨hoa, hob⟩, fun ρ => ⟨hfa ρ, hfb (.cons (a.eval ρ) ρ)⟩⟩
  | appendL K a b iha ihb =>
      obtain ⟨hKa, hb⟩ := Bool.and_eq_true_iff.mp he
      obtain ⟨hKd, ha'⟩ := Bool.and_eq_true_iff.mp hKa
      obtain ⟨hoa, hfa⟩ := iha ha'
      obtain ⟨hob, hfb⟩ := ihb hb
      exact ⟨⟨hoa, hob⟩, fun ρ => ⟨hf64 K hKd, hfa ρ, hfb ρ⟩⟩
  | findB K l p ihl ihp =>
      obtain ⟨hKl, hp⟩ := Bool.and_eq_true_iff.mp he
      obtain ⟨hK, hl⟩ := Bool.and_eq_true_iff.mp hKl
      obtain ⟨hol, hfl⟩ := ihl hl
      obtain ⟨hop, hfp⟩ := ihp hp
      exact ⟨⟨hol, hop⟩, fun ρ => ⟨hf64 K hK, hfl ρ, fun x _ => hfp (.cons x ρ)⟩⟩
  | anyB K l p ihl ihp =>
      obtain ⟨hKl, hp⟩ := Bool.and_eq_true_iff.mp he
      obtain ⟨hK, hl⟩ := Bool.and_eq_true_iff.mp hKl
      obtain ⟨hol, hfl⟩ := ihl hl
      obtain ⟨hop, hfp⟩ := ihp hp
      exact ⟨⟨hol, hop⟩, fun ρ => ⟨hf64 K hK, hfl ρ, fun x _ => hfp (.cons x ρ)⟩⟩
  | mapB K l p ihl ihp =>
      obtain ⟨hKl, hp⟩ := Bool.and_eq_true_iff.mp he
      obtain ⟨hK, hl⟩ := Bool.and_eq_true_iff.mp hKl
      obtain ⟨hol, hfl⟩ := ihl hl
      obtain ⟨hop, hfp⟩ := ihp hp
      exact ⟨⟨hol, hop⟩, fun ρ => ⟨hf64 K hK, hfl ρ, fun x _ => hfp (.cons x ρ)⟩⟩
  | ite c a b ihc iha ihb =>
      obtain ⟨hca, hb⟩ := Bool.and_eq_true_iff.mp he
      obtain ⟨hc, ha⟩ := Bool.and_eq_true_iff.mp hca
      obtain ⟨hoc, hfc⟩ := ihc hc
      obtain ⟨hoa, hfa⟩ := iha ha
      obtain ⟨hob, hfb⟩ := ihb hb
      exact ⟨⟨hoc, hoa, hob⟩, fun ρ => ⟨hfc ρ, by cases c.eval ρ; exact hfb ρ; exact hfa ρ⟩⟩
  | caseOpt a b c iha ihb ihc =>
      obtain ⟨hab, hc⟩ := Bool.and_eq_true_iff.mp he
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
      obtain ⟨hoa, hfa⟩ := iha ha
      obtain ⟨hob, hfb⟩ := ihb hb
      obtain ⟨hoc, hfc⟩ := ihc hc
      refine ⟨⟨hoa, hob, hoc⟩, fun ρ => ⟨hfa ρ, ?_⟩⟩
      cases a.eval ρ with
      | none => exact hfb ρ
      | some x => exact hfc (.cons x ρ)
  | caseSum a b c iha ihb ihc =>
      obtain ⟨hab, hc⟩ := Bool.and_eq_true_iff.mp he
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
      obtain ⟨hoa, hfa⟩ := iha ha
      obtain ⟨hob, hfb⟩ := ihb hb
      obtain ⟨hoc, hfc⟩ := ihc hc
      refine ⟨⟨hoa, hob, hoc⟩, fun ρ => ⟨hfa ρ, ?_⟩⟩
      cases a.eval ρ with
      | inl x => exact hfb (.cons x ρ)
      | inr y => exact hfc (.cons y ρ)
  | tset a b c iha ihb ihc =>
      obtain ⟨hab, hc⟩ := Bool.and_eq_true_iff.mp he
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
      obtain ⟨hoa, hfa⟩ := iha ha
      obtain ⟨hob, hfb⟩ := ihb hb
      obtain ⟨hoc, hfc⟩ := ihc hc
      exact ⟨⟨hoa, hob, hoc⟩, fun ρ => ⟨hfa ρ, hfb ρ, hfc ρ⟩⟩
  | foldrB K l z f ihl ihz ihf =>
      obtain ⟨hKlz, hf0⟩ := Bool.and_eq_true_iff.mp he
      obtain ⟨hKl, hz⟩ := Bool.and_eq_true_iff.mp hKlz
      obtain ⟨hK, hl⟩ := Bool.and_eq_true_iff.mp hKl
      obtain ⟨hol, hfl⟩ := ihl hl
      obtain ⟨hoz, hfz⟩ := ihz hz
      obtain ⟨hof, hff⟩ := ihf hf0
      exact ⟨⟨hol, hoz, hof⟩, fun ρ =>
        ⟨hf64 K hK, hfl ρ, hfz ρ, fun _ _ _ => hff _⟩⟩

@[simp] private theorem env_get_zero {S : Sig} {Γ : List (Ty S)} {t : Ty S}
    (x : t.denote) (ρ : Env Γ) :
    (Env.cons x ρ).get .zero = x := rfl

@[simp] private theorem env_get_succ {S : Sig} {Γ : List (Ty S)} {a t : Ty S}
    (x : a.denote) (ρ : Env Γ) (v : Var Γ t) :
    (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

/-- Little-endian binary natural value (`[] = 0`, `(b :: bs) = b.toNat + 2 * bVal bs`) so cost
upper bounds reduce in `O(log cost) ≤ 25` steps by kernel `rfl` without unary `Nat.ble`! -/
@[expose] def bVal : List Bool → ℕ
  | [] => 0
  | false :: bs => 2 * bVal bs
  | true :: bs => 2 * bVal bs + 1

@[expose] def bSucc : List Bool → List Bool
  | [] => [true]
  | false :: bs => true :: bs
  | true :: bs => false :: bSucc bs

private theorem bVal_bSucc : ∀ bs : List Bool, bVal (bSucc bs) = bVal bs + 1
  | [] => rfl
  | false :: _ => rfl
  | true :: bs => by dsimp only [bSucc, bVal]; rw [bVal_bSucc bs]; omega

@[expose] def bAdd : List Bool → List Bool → List Bool
  | [], ys => ys
  | xs, [] => xs
  | false :: xs, false :: ys => false :: bAdd xs ys
  | false :: xs, true :: ys => true :: bAdd xs ys
  | true :: xs, false :: ys => true :: bAdd xs ys
  | true :: xs, true :: ys => false :: bSucc (bAdd xs ys)

private theorem bVal_bAdd : ∀ xs ys : List Bool, bVal (bAdd xs ys) = bVal xs + bVal ys
  | [], ys => by simp [bAdd, bVal]
  | false :: xs, [] => by simp [bAdd, bVal]
  | true :: xs, [] => by simp [bAdd, bVal]
  | false :: xs, false :: ys => by dsimp only [bAdd, bVal]; rw [bVal_bAdd xs ys]; omega
  | false :: xs, true :: ys => by dsimp only [bAdd, bVal]; rw [bVal_bAdd xs ys]; omega
  | true :: xs, false :: ys => by dsimp only [bAdd, bVal]; rw [bVal_bAdd xs ys]; omega
  | true :: xs, true :: ys => by dsimp only [bAdd, bVal]; rw [bVal_bSucc, bVal_bAdd xs ys]; omega

@[expose] def bMul : List Bool → List Bool → List Bool
  | [], _ => []
  | false :: xs, ys => false :: bMul xs ys
  | true :: xs, ys => bAdd ys (false :: bMul xs ys)

private theorem bVal_bMul : ∀ xs ys : List Bool, bVal (bMul xs ys) = bVal xs * bVal ys
  | [], _ => by simp [bMul, bVal]
  | false :: xs, ys => by dsimp only [bMul, bVal]; rw [bVal_bMul xs ys]; ring
  | true :: xs, ys => by dsimp only [bMul, bVal]; rw [bVal_bAdd, bVal, bVal_bMul xs ys]; ring

@[expose] def bAllFalse : List Bool → Bool
  | [] => true
  | false :: xs => bAllFalse xs
  | true :: _ => false

private theorem bAllFalse_iff : ∀ xs : List Bool, bAllFalse xs = true ↔ bVal xs = 0
  | [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | false :: xs => by dsimp only [bAllFalse, bVal]; rw [bAllFalse_iff xs]; omega
  | true :: _ => ⟨fun h => Bool.noConfusion h, fun h => by dsimp only [bVal] at h; omega⟩

@[expose] def bLtPow2 : ℕ → List Bool → Bool
  | 0, xs => bAllFalse xs
  | _ + 1, [] => true
  | m + 1, _ :: xs => bLtPow2 m xs

private theorem bLtPow2_imp : ∀ (m : ℕ) (xs : List Bool), bLtPow2 m xs = true → bVal xs < 2 ^ m
  | 0, xs, h => by have h0 := (bAllFalse_iff xs).mp h; omega
  | m + 1, [], _ => Nat.two_pow_pos (m + 1)
  | m + 1, false :: xs, h => by
      have ih := bLtPow2_imp m xs h; dsimp only [bVal]; rw [Nat.pow_succ]; omega
  | m + 1, true :: xs, h => by
      have ih := bLtPow2_imp m xs h; dsimp only [bVal]; rw [Nat.pow_succ]; omega

@[expose] def bLePow2 : ℕ → List Bool → Bool
  | 0, [] => true
  | 0, _ :: xs => bAllFalse xs
  | _ + 1, [] => true
  | m + 1, false :: xs => bLePow2 m xs
  | m + 1, true :: xs => bLtPow2 m xs

private theorem bLePow2_imp : ∀ (m : ℕ) (xs : List Bool), bLePow2 m xs = true → bVal xs ≤ 2 ^ m
  | 0, [], _ => by decide
  | 0, false :: xs, h => by have h0 := (bAllFalse_iff xs).mp h; dsimp only [bVal]; omega
  | 0, true :: xs, h => by have h0 := (bAllFalse_iff xs).mp h; dsimp only [bVal]; omega
  | m + 1, [], _ => Nat.zero_le _
  | m + 1, false :: xs, h => by
      have ih := bLePow2_imp m xs h; dsimp only [bVal]; rw [Nat.pow_succ]; omega
  | m + 1, true :: xs, h => by
      have ih := bLtPow2_imp m xs h; dsimp only [bVal]; rw [Nat.pow_succ]; omega

@[expose] def bOfNatFuel : ℕ → ℕ → List Bool
  | 0, _ => []
  | fuel + 1, n =>
      if Nat.beq n 0 then []
      else Nat.beq (n % 2) 1 :: bOfNatFuel fuel (n / 2)

private theorem bVal_bOfNatFuel : ∀ (fuel n : ℕ), n < 2 ^ fuel → bVal (bOfNatFuel fuel n) = n
  | 0, n, hn => by
      have h1 : 2 ^ 0 = 1 := rfl
      have h0 : n = 0 := by omega
      subst h0; rfl
  | fuel + 1, n, hn => by
      dsimp only [bOfNatFuel]
      cases hb : Nat.beq n 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hlt : n / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hn; omega
        have ih := bVal_bOfNatFuel fuel (n / 2) hlt
        cases hm : Nat.beq (n % 2) 1
        · have hne1 : n % 2 ≠ 1 := fun he => Bool.noConfusion (hm.symm.trans (Nat.beq_eq.mpr he))
          dsimp only [bVal]; rw [ih]; omega
        · have hmod1 : n % 2 = 1 := Nat.beq_eq.mp hm
          dsimp only [bVal]; rw [ih]; omega
      · have h0 : n = 0 := Nat.beq_eq.mp hb
        subst h0; rfl

@[expose] def bBitsFuel : ℕ → ℕ → List Bool
  | 0, _ => [true]
  | fuel + 1, n =>
      if Nat.beq (n / 2) 0 then [true]
      else bSucc (bBitsFuel fuel (n / 2))

private theorem bits_le_bBitsFuel : ∀ (fuel n : ℕ), n < 2 ^ (fuel + 1) → bits n ≤ bVal (bBitsFuel fuel n)
  | 0, n, hn => by
      have h1 : 2 ^ 1 = 2 := rfl
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp [bits, bBitsFuel, bVal]
  | fuel + 1, n, hn => by
      dsimp only [bBitsFuel]
      cases hb : Nat.beq (n / 2) 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [bVal_bSucc]
        have hne : n / 2 ≠ 0 := fun he => Bool.noConfusion (hb.symm.trans (Nat.beq_eq.mpr he))
        have h2 : 2 ≤ n := by omega
        have hlt : n / 2 < 2 ^ (fuel + 1) := by rw [Nat.pow_succ] at hn; omega
        have ih := bits_le_bBitsFuel fuel (n / 2) hlt
        have hlog : bits n = bits (n / 2) + 1 := by
          simp only [bits]
          rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) h2]
        omega
      · simp only [↓reduceIte, bVal]
        have hd0 : n / 2 = 0 := Nat.beq_eq.mp hb
        rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp [bits]

@[expose] def fpcOpBin {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → List Bool
  | .inl (.inl (.inl (.inl p))) => bOfNatFuel 64 (p.cost 0)
  | _ => []

private theorem fixedIoPureOp_cost0_lt (p : AtomicPureOp) (hp : isFixedIoPureOp p = true) :
    p.cost 0 < 2 ^ 64 := by
  cases p <;> try exact Bool.noConfusion hp
  case pbytesLit w0 v =>
    obtain ⟨hw0, hv0⟩ := Bool.and_eq_true_iff.mp hp
    have hw := (fastNatLt_iff (by decide)).mp hw0
    have hv := (fastNatLt_iff (by decide)).mp hv0
    have h1 : (0x100000000000 : ℕ) = 2 ^ 44 := by decide
    show (w0 : ℕ) + v.length < 2 ^ 64; omega
  case bytesLit w0 v =>
    obtain ⟨hw0, hv0⟩ := Bool.and_eq_true_iff.mp hp
    have hw := (fastNatLt_iff (by decide)).mp hw0
    have hv := (fastNatLt_iff (by decide)).mp hv0
    have h1 : (0x100000000000 : ℕ) = 2 ^ 44 := by decide
    show (w0 : ℕ) + v.length < 2 ^ 64; omega
  all_goals (dsimp only [AtomicPureOp.cost]; decide)

@[expose] noncomputable def fpcConstsOk {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) : Bool :=
  @Expr.rec (atomicSig ℓ Pt) (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (fun _ _ _ => Bool)
    (fun _ => true)
    true
    (fun _ => true)
    (fun n => fastNatLt n 0x10000000000000000)
    (fun _ _ ha hb => ha && hb)
    (fun _ _ ha hb => ha && hb)
    (fun k _ ha => fastNatLt k 0x10000000000000000 && ha)
    (fun k _ ha => fastNatLt k 0x10000000000000000 && ha)
    (fun k _ ha => fastNatLt k 0x10000000000000000 && ha)
    (fun _ _ ha hb => ha && hb)
    (fun _ _ ha hb => ha && hb)
    (fun _ ha => ha)
    (fun _ _ ha hb => ha && hb)
    (fun _ _ _ hc ha hb => hc && ha && hb)
    (fun _ _ ha hb => ha && hb)
    (fun _ ha => ha)
    (fun _ ha => ha)
    (fun _ ha => ha)
    (fun _ ha => ha)
    true
    (fun _ ha => ha)
    (fun _ _ _ hc ha hb => hc && ha && hb)
    (fun _ _ _ hc ha hb => hc && ha && hb)
    (fun _ _ ha hb => ha && hb)
    (fun _ _ ha => ha)
    true
    (fun _ _ ha hb => ha && hb)
    (fun _ ha => ha)
    (fun _ _ ha hb => ha && hb)
    (fun K _ _ ha hb => fastNatLt K 0x10000000000000000 && ha && hb)
    (fun K _ _ hl hp => fastNatLt K 0x10000000000000000 && hl && hp)
    (fun K _ _ hl hp => fastNatLt K 0x10000000000000000 && hl && hp)
    (fun K _ _ hl hp => fastNatLt K 0x10000000000000000 && hl && hp)
    (fun K _ _ _ hl hz hf => fastNatLt K 0x10000000000000000 && hl && hz && hf)
    (fun _ ha => ha)
    (fun _ _ hm hi => hm && hi)
    (fun _ _ _ hm hi ha => hm && hi && ha)
    Γ t e

/-- Little-endian binary step-cost upper bound via `@Expr.rec` (zero `Expr.below` overhead!). -/
@[expose] noncomputable def fpcBin {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) : List Bool :=
  @Expr.rec (atomicSig ℓ Pt) (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (fun _ _ _ => List Bool)
    (fun _ => [true])
    [true]
    (fun _ => [true])
    (fun n => bBitsFuel 63 n)
    (fun _ _ ha hb => bSucc (bAdd ha hb))
    (fun _ _ ha hb => bSucc (bAdd ha hb))
    (fun k _ ha => bAdd ha (bBitsFuel 63 k))
    (fun k _ ha => bAdd ha (bBitsFuel 63 k))
    (fun k _ ha => bAdd ha (bBitsFuel 63 k))
    (fun _ _ ha hb => bSucc (bAdd ha hb))
    (fun _ _ ha hb => bSucc (bAdd ha hb))
    (fun _ ha => bSucc ha)
    (fun _ _ ha hb => bSucc (bAdd ha hb))
    (fun _ _ _ hc ha hb => bSucc (bAdd hc (bAdd ha hb)))
    (fun _ _ ha hb => bSucc (bAdd ha hb))
    (fun _ ha => bSucc ha)
    (fun _ ha => bSucc ha)
    (fun _ ha => bSucc ha)
    (fun _ ha => bSucc ha)
    [true]
    (fun _ ha => bSucc ha)
    (fun _ _ _ hc ha hb => bSucc (bAdd hc (bAdd ha hb)))
    (fun _ _ _ hc ha hb => bSucc (bAdd hc (bAdd ha hb)))
    (fun _ _ ha hb => bSucc (bAdd ha hb))
    (fun o _ ha => bAdd ha (fpcOpBin o))
    [true]
    (fun _ _ ha hb => bSucc (bAdd ha hb))
    (fun _ ha => bSucc ha)
    (fun _ _ ha hb => bSucc (bAdd ha hb))
    (fun K _ _ ha hb => bSucc (bAdd (bAdd ha hb) (bOfNatFuel 64 K)))
    (fun K _ _ hl hp => bSucc (bAdd hl (bMul (bOfNatFuel 64 K) (bSucc hp))))
    (fun K _ _ hl hp => bSucc (bAdd hl (bMul (bOfNatFuel 64 K) (bSucc hp))))
    (fun K _ _ hl hp => bSucc (bAdd hl (bMul (bOfNatFuel 64 K) (bSucc hp))))
    (fun K _ _ _ hl hz hf => bSucc (bAdd (bAdd hl hz) (bMul (bOfNatFuel 64 K) (bSucc hf))))
    (fun _ ha => bSucc ha)
    (fun _ _ hm hi => bAdd (bAdd hm hi) [false, false, false, false, false, false, true])
    (fun _ _ _ hm hi ha =>
      bAdd (bAdd (bAdd hm hi) ha) [false, false, false, false, false, false, false, true])
    Γ t e

private theorem exprCost_le_fpcBin {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t),
      ExprOps (fun o => isFixedPureOpSession o = true) e →
      fpcConstsOk e = true →
      e.cost ≤ bVal (fpcBin e) := by
  have hlt64 : ∀ k, fastNatLt k 0x10000000000000000 = true → k < 2 ^ 64 := fun k hk => by
    have hlt := (fastNatLt_iff (by decide)).mp hk
    have hpow : (0x10000000000000000 : ℕ) = 2 ^ 64 := by decide
    exact hpow ▸ hlt
  intro Γ t e he hc
  induction e with
  | var _ | unit | bool _ | none | nil => exact le_rfl
  | nat n => exact bits_le_bBitsFuel 63 n (hlt64 n hc)
  | op o a iha =>
      rcases o with (((p | (_ | _)) | _) | (_ | _)) | _ <;>
        try exact Bool.noConfusion he.1
      have hp0 : p.cost ℓ = p.cost 0 := by
        have hp : isFixedIoPureOp p = true := he.1
        cases p <;> first | exact Bool.noConfusion hp | rfl
      have hcost : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).cost
          (.inl (.inl (.inl (.inl p)))) = p.cost ℓ := rfl
      dsimp only [Expr.cost]
      change _ ≤ bVal (bAdd (fpcBin a) (bOfNatFuel 64 (p.cost 0)))
      rw [bVal_bAdd, bVal_bOfNatFuel 64 (p.cost 0) (fixedIoPureOp_cost0_lt p he.1), hcost, hp0]
      exact Nat.add_le_add_right (iha he.2 hc) _
  | mulK k a iha | divK k a iha | modK k a iha =>
      obtain ⟨hk, ha⟩ := Bool.and_eq_true_iff.mp hc
      dsimp only [Expr.cost]; change _ ≤ bVal (bAdd (fpcBin a) (bBitsFuel 63 k))
      rw [bVal_bAdd]
      exact Nat.add_le_add (iha he ha) (bits_le_bBitsFuel 63 k (hlt64 k hk))
  | not a iha | fst a iha | snd a iha | inl a iha | inr a iha | some a iha | len a iha
  | tconst a iha =>
      dsimp only [Expr.cost]; change _ ≤ bVal (bSucc (fpcBin a))
      rw [bVal_bSucc]
      exact Nat.add_le_add_right (iha he hc) 1
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb
  | and a b iha ihb | pair a b iha ihb | letE a b iha ihb | cons a b iha ihb
  | take a b iha ihb =>
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hc
      dsimp only [Expr.cost]; change _ ≤ bVal (bSucc (bAdd (fpcBin a) (fpcBin b)))
      rw [bVal_bSucc, bVal_bAdd]
      have h1 := iha he.1 ha; have h2 := ihb he.2 hb; omega
  | tget a b iha ihb =>
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hc
      dsimp only [Expr.cost]
      change _ ≤ bVal (bAdd (bAdd (fpcBin a) (fpcBin b)) [false, false, false, false, false, false, true])
      rw [bVal_bAdd, bVal_bAdd]
      have h64 : bVal [false, false, false, false, false, false, true] = 64 := rfl
      rw [h64]; have h1 := iha he.1 ha; have h2 := ihb he.2 hb; omega
  | appendL K a b iha ihb =>
      obtain ⟨hKa, hb⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hK, ha⟩ := Bool.and_eq_true_iff.mp hKa
      dsimp only [Expr.cost]
      change _ ≤ bVal (bSucc (bAdd (bAdd (fpcBin a) (fpcBin b)) (bOfNatFuel 64 K)))
      rw [bVal_bSucc, bVal_bAdd, bVal_bAdd, bVal_bOfNatFuel 64 K (hlt64 K hK)]
      have h1 := iha he.1 ha; have h2 := ihb he.2 hb; omega
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
      obtain ⟨hKl, hp⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hK, hl⟩ := Bool.and_eq_true_iff.mp hKl
      dsimp only [Expr.cost]
      change _ ≤ bVal (bSucc (bAdd (fpcBin l) (bMul (bOfNatFuel 64 K) (bSucc (fpcBin p)))))
      rw [bVal_bSucc, bVal_bAdd, bVal_bMul, bVal_bOfNatFuel 64 K (hlt64 K hK), bVal_bSucc]
      have h1 := ihl he.1 hl
      have h2 := Nat.mul_le_mul_left K (Nat.add_le_add_right (ihp he.2 hp) 1)
      omega
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb =>
      obtain ⟨hca, hb⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hc0, ha⟩ := Bool.and_eq_true_iff.mp hca
      dsimp only [Expr.cost]
      change _ ≤ bVal (bSucc (bAdd (fpcBin c) (bAdd (fpcBin a) (fpcBin b))))
      rw [bVal_bSucc, bVal_bAdd, bVal_bAdd]
      have h0 := ihc he.1 hc0; have h1 := iha he.2.1 ha; have h2 := ihb he.2.2 hb; omega
  | tset m i a ihm ihi iha =>
      obtain ⟨hmi, ha⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hm, hi⟩ := Bool.and_eq_true_iff.mp hmi
      dsimp only [Expr.cost]
      change _ ≤ bVal (bAdd (bAdd (bAdd (fpcBin m) (fpcBin i)) (fpcBin a))
        [false, false, false, false, false, false, false, true])
      rw [bVal_bAdd, bVal_bAdd, bVal_bAdd]
      have h128 : bVal [false, false, false, false, false, false, false, true] = 128 := rfl
      rw [h128]; have h0 := ihm he.1 hm; have h1 := ihi he.2.1 hi; have h2 := iha he.2.2 ha; omega
  | foldrB K l z f ihl ihz ihf =>
      obtain ⟨hKlz, hf0⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hKl, hz⟩ := Bool.and_eq_true_iff.mp hKlz
      obtain ⟨hK, hl⟩ := Bool.and_eq_true_iff.mp hKl
      dsimp only [Expr.cost]
      change _ ≤ bVal (bSucc (bAdd (bAdd (fpcBin l) (fpcBin z)) (bMul (bOfNatFuel 64 K) (bSucc (fpcBin f)))))
      rw [bVal_bSucc, bVal_bAdd, bVal_bAdd, bVal_bMul, bVal_bOfNatFuel 64 K (hlt64 K hK), bVal_bSucc]
      have h1 := ihl he.1 hl; have h2 := ihz he.2.1 hz
      have h3 := Nat.mul_le_mul_left K (Nat.add_le_add_right (ihf he.2.2 hf0) 1)
      omega

/-- O(log cost) kernel-`rfl` check certifying `32768 * e.cost ≤ 2 ^ k` (`15 ≤ k`) even when
`ℓ, Pt, C, K, Dh, encPt, encT, decT, lam` are free variables! -/
@[expose] noncomputable def fpcPowLe {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (k : ℕ) (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) : Bool :=
  decide (15 ≤ k) && fpcConstsOk e && bLePow2 (k - 15) (fpcBin e)

theorem fpcPowLe_imp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {k : ℕ} (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (he : ExprOps (fun o => isFixedPureOpSession o = true) e)
    (hB : fpcPowLe k e = true) :
    32768 * e.cost ≤ 2 ^ k := by
  obtain ⟨hkc, hle⟩ := Bool.and_eq_true_iff.mp hB
  obtain ⟨hkd, hc⟩ := Bool.and_eq_true_iff.mp hkc
  have hk : 15 ≤ k := of_decide_eq_true hkd
  have h1 := exprCost_le_fpcBin e he hc
  have h2 := bLePow2_imp (k - 15) (fpcBin e) hle
  have h32768 : (32768 : ℕ) = 2 ^ 15 := by decide
  have hk_add : 15 + (k - 15) = k := by omega
  calc 32768 * e.cost
      ≤ 2 ^ 15 * 2 ^ (k - 15) := by rw [h32768]; exact Nat.mul_le_mul_left _ (h1.trans h2)
    _ = 2 ^ k := by rw [← Nat.pow_add, hk_add]

/-- General `ctx.OK` for any pure expression whose `.op`s satisfy `isFixedPureOpSession`, requiring
only `exprFitsW` and `32768 * e.cost ≤ B`. -/
theorem ok_fixedPureE {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (he : ExprOps (fun o => isFixedPureOpSession o = true) e)
    (hfit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) e ρ)
    (hQ : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ))
    (hB : 32768 * e.cost ≤ B) :
    ctx.OK P (.ret e) Q B := by
  obtain ⟨hno, hpure, hwork⟩ := exprWork_le_cost_fixedPure ctx e he
  change SessOK w (aEnc ℓ Pt) ctx.A ctx.W P (ctx.liftReE e) Q B
  rw [ctx.liftReE_of_qFree e (ctx.qFree_of_pure e hno hpure)]
  exact SessOK.ret ctx.A ctx.W hfit hQ (fun ρ _ _ => (hwork ρ).trans hB)

/-- Concrete-AST `ok_fixedPureE` at budget `2 ^ k` discharging cost by fast binary kernel `rfl`! -/
theorem ok_fixedPurePow {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (k : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    {Q : Env Γ → t.denote → Prop}
    (he : ExprOps (fun o => isFixedPureOpSession o = true) e)
    (hfit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) e ρ)
    (hQ : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ))
    (hB : fpcPowLe k e = true) :
    ctx.OK P (.ret e) Q (2 ^ k) :=
  ok_fixedPureE ctx e he hfit hQ (fpcPowLe_imp e he hB)

/-- Zero-effort `ctx.OK` for any `isNoGrowFixedPureE e = true` expression! -/
theorem ok_noGrowFixedPureE {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (he : isNoGrowFixedPureE e = true)
    (hQ : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ))
    (hB : 32768 * e.cost ≤ B) :
    ctx.OK P (.ret e) Q B := by
  obtain ⟨hop, hfit⟩ := isNoGrowFixedPureE_imp ctx.hw64 ctx.hw192 e he
  exact ok_fixedPureE ctx e hop (fun ρ _ _ => hfit ρ) hQ hB

/-- Concrete-AST `ok_noGrowFixedPureE` at budget `2 ^ k` discharging both `he` and `hB` by `rfl`! -/
theorem ok_noGrowPow {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (k : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    {Q : Env Γ → t.denote → Prop}
    (he : isNoGrowFixedPureE e = true)
    (hQ : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ))
    (hB : fpcPowLe k e = true) :
    ctx.OK P (.ret e) Q (2 ^ k) := by
  obtain ⟨hop, hfit⟩ := isNoGrowFixedPureE_imp ctx.hw64 ctx.hw192 e he
  exact ok_fixedPurePow ctx k e hop (fun ρ _ _ => hfit ρ) hQ hB

/-- Fixed-`2 ^ 20`-budget exact-evaluation specialization of `ok_noGrowPow` (`y = e.eval ρ`). -/
theorem ok_eval20 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (he : isNoGrowFixedPureE e = true)
    (hB : fpcPowLe 20 e = true) :
    ctx.OK P (.ret e) (fun ρ y => y = e.eval ρ) (2 ^ 20) :=
  ok_noGrowPow ctx 20 e he (fun _ _ _ => rfl) hB

/-- Fixed-`2 ^ 20`-budget trivial-postcondition specialization of `ok_noGrowPow` (`True`). -/
theorem ok_trivial20 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (he : isNoGrowFixedPureE e = true)
    (hB : fpcPowLe 20 e = true) :
    ctx.OK P (.ret e) (fun _ _ => True) (2 ^ 20) :=
  ok_noGrowPow ctx 20 e he (fun _ _ _ => trivial) hB

/-- Continuation-friendly `ok_bind` with concrete residual budget `B - Ba` (zero unassigned `?Bb`). -/
theorem ok_bind_sub {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) Γ a}
    {k : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) (a :: Γ) b}
    {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → b.denote → Prop} {Ba B : ℕ}
    (hBa : Ba ≤ B)
    (hc : ctx.OK P c Qa Ba)
    (hk : ctx.OK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) k
      (fun ρ' y => Q (envTl ρ') y) (B - Ba)) :
    ctx.OK P (.bind c k) Q B :=
  (ok_bind ctx hc hk).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Continuation-friendly `ok_letE` with concrete residual budget `B - Be` (zero unassigned `?Bb`). -/
theorem ok_letE_sub {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ a)
    (body : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (a :: Γ) u)
    {Qe : Env Γ → a.denote → Prop} {Q : Env Γ → u.denote → Prop} {Be B : ℕ}
    (hBe : Be ≤ B)
    (he : ctx.OK P (.ret e) Qe Be)
    (hb : ctx.OK (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (envHd ρ')) (.ret body)
      (fun ρ' y => Q (envTl ρ') y) (B - Be)) :
    ctx.OK P (.ret (.letE e body)) Q B :=
  (ctx.ok_letE e body he hb).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Plain-postcondition `ok_iteE` when the condition carries `True` (`Qc = fun _ _ => True`). -/
theorem ok_iteE_plain {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (ec : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    (ea eb : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    {Q : Env Γ → t.denote → Prop} {Bc Bbody : ℕ}
    (hc : ctx.OK P (.ret ec) (fun _ _ => True) Bc)
    (ha : ctx.OK P (.ret ea) Q Bbody)
    (hb : ctx.OK P (.ret eb) Q Bbody) :
    ctx.OK P (.ret (.ite ec ea eb)) Q (Bc + Bbody) :=
  ok_iteE ctx ec ea eb hc
    (ha.conseq (fun _ h => h) (fun _ _ _ h _ => h) le_rfl)
    (hb.conseq (fun _ h => h) (fun _ _ _ h _ => h) le_rfl)

/-! ### Zero-`brecOn` E2E Pure-AST Checkers & 1-Step `liftExpr` / `liftCompEmpty` Combinators -/

theorem liftExpr_letE {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ a)
    (body : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) (a :: Γ) b) :
    liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (.letE e body) =
    .letE (liftExpr e) (liftExpr body) := by simp only [liftExpr]

theorem liftExpr_pair {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)}
    (ea : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ a)
    (eb : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ b) :
    liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (.pair ea eb) =
    .pair (liftExpr ea) (liftExpr eb) := by simp only [liftExpr]

theorem liftExpr_some {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t) :
    liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (.some e) =
    .some (liftExpr e) := by simp only [liftExpr]

theorem liftExpr_none {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} :
    liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (.none : Expr _ Γ (.opt t)) = .none := by
  simp only [liftExpr]

theorem liftExpr_ite {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ .bool)
    (a b : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t) :
    liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (.ite c a b) =
    .ite (liftExpr c) (liftExpr a) (liftExpr b) := by simp only [liftExpr]

theorem liftExpr_caseOpt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (e2eSig ℓ))} {a t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ (.opt a))
    (n : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t)
    (s : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) (a :: Γ) t) :
    liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (.caseOpt e n s) =
    .caseOpt (liftExpr e) (liftExpr n) (liftExpr s) := by simp only [liftExpr]

theorem liftExpr_e2ePureOp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (e2eSig ℓ))}
    (o : Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EPureOp)
    (a : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ (o.dom ℓ)) :
    liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (e2ePureOp o a) =
    liftPureOpExpr o (liftExpr a) := rfl

theorem liftExpr_e2eCryptoOp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (e2eSig ℓ))}
    (c : Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2ECryptoOp)
    (a : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ (c.dom ℓ)) :
    liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (e2eCryptoOp c a) =
    liftCryptoOpExpr c (liftExpr a) := rfl

private theorem env_get_zero_hd {S : Sig} {t : Ty S} {Γ : List (Ty S)} (ρ : Env (t :: Γ)) :
    ρ.get .zero = envHd ρ := by
  cases ρ; rfl

private theorem env_get_succ_tl {S : Sig} {t u : Ty S} {Γ : List (Ty S)}
    (ρ : Env (t :: Γ)) (v : Var Γ u) :
    ρ.get (.succ v) = (envTl ρ).get v := by
  cases ρ; rfl

theorem ok_letE_lift {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (e2eSig ℓ))} {a u : Ty (e2eSig ℓ)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (e : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ a)
    (body : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) (a :: Γ) u)
    {Qe : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) a).denote → Prop}
    {Q : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) u).denote → Prop} {Be B : ℕ}
    (hBe : Be ≤ B)
    (he : ctx.OK P (.ret (liftExpr e)) Qe Be)
    (hb : ctx.OK (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (envHd ρ')) (.ret (liftExpr body))
      (fun ρ' y => Q (envTl ρ') y) (B - Be)) :
    ctx.OK P (.ret (liftExpr (.letE e body))) Q B := by
  rw [liftExpr_letE]
  exact ok_letE_sub ctx (liftExpr e) (liftExpr body) hBe he hb

theorem ok_pairE_lift {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (e2eSig ℓ))} {a b : Ty (e2eSig ℓ)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (ea : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ a)
    (eb : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ b)
    {Qa : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) a).denote → Prop}
    {Qb : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) b).denote → Prop}
    {Ba Bb : ℕ}
    (ha : ctx.OK P (.ret (liftExpr ea)) Qa Ba)
    (hb : ctx.OK P (.ret (liftExpr eb)) Qb Bb) :
    ctx.OK P (.ret (liftExpr (.pair ea eb)))
      (fun ρ y => Qa ρ y.1 ∧ Qb ρ y.2) (Ba + Bb + 25600) := by
  rw [liftExpr_pair]
  exact (ctx.ok_pairE (liftExpr ea) (liftExpr eb) ha hb).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem ok_someE_lift {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (ea : Expr (e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ t)
    {Qa : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) t).denote → Prop} {Ba : ℕ}
    (ha : ctx.OK P (.ret (liftExpr ea)) Qa Ba) :
    ctx.OK P (.ret (liftExpr (.some ea)))
      (fun ρ y => ∃ v, y = some v ∧ Qa ρ v) (Ba + 25600) := by
  rw [liftExpr_some]
  exact (ctx.ok_someE (liftExpr ea) ha).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Direct `ctx.OK` for `sessPureOp .spqrAssembleMsg ea` when `|aEnc x.2.2| ≤ 2 ^ 20`
(`Ba + 2 ^ 24`), producing `|aEnc pqMsg| ≤ 1024`. -/
theorem ok_spqrAssembleMsg {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (.prod U64 (.prod U32 (B 64))))
    {Ba : ℕ}
    (ha : ctx.OK P (.ret ea)
      (fun _ x => (aEnc ℓ Pt (.bytes 64) x.2.2).length ≤ 2 ^ 20) Ba) :
    ctx.OK P (.ret (sessPureOp .spqrAssembleMsg ea))
      (fun _ pqMsg => (aEnc ℓ Pt (.bytes 32) pqMsg).length ≤ 1024) (Ba + 2 ^ 24) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) ctx.hw64
  have hout : ∀ x : BitVec 64 × BitVec 32 × Bytes,
      (AtomicPureOp.eval ℓ Pt .spqrAssembleMsg x).length ≤ 96 :=
    fun ⟨_, _, _⟩ => List.length_take_le 96 _
  refine ok_pureOpE ctx .spqrAssembleMsg ea ha ?_ ?_ ?_ ?_
  · intro _ x _ _
    have hlen := hout x
    show Fits w (aEnc ℓ Pt (.bytes 32) (AtomicPureOp.eval ℓ Pt .spqrAssembleMsg x)).length
    rw [aEnc_bytes_length]
    exact lt_of_lt_of_le (by omega : 9 * _ + 1 < 2 ^ 64) h2pow
  · intro _ x _ hx
    have h9 := aEnc_bytes_length ℓ Pt 64 x.2.2
    have hlen := hout x
    have hio : (atomicPureOps ℓ Pt).ioW .spqrAssembleMsg x ≤ 2 ^ 13 := by
      show (1 + 1 + (1 + 1 + ((x.2.2.length + 31) / 32 + 1))) +
        (((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg x).length + 31) / 32 + 1) ≤ 2 ^ 13
      omega
    dsimp only [opFitsK]
    have hw192 := ctx.hw192
    have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192) (Nat.add_le_add_right hio 1)
    exact lt_of_lt_of_le (by omega) h2pow
  · intro _ x _ hx
    have h9 := aEnc_bytes_length ℓ Pt 64 x.2.2
    have hlen := hout x
    have hio : (atomicPureOps ℓ Pt).ioW .spqrAssembleMsg x ≤ 2 ^ 13 := by
      show (1 + 1 + (1 + 1 + ((x.2.2.length + 31) / 32 + 1))) +
        (((AtomicPureOp.eval ℓ Pt .spqrAssembleMsg x).length + 31) / 32 + 1) ≤ 2 ^ 13
      omega
    show 1600 * (6 + (atomicPureOps ℓ Pt).ioW .spqrAssembleMsg x) ≤ 2 ^ 24
    omega
  · intro _ x _ _
    have hlen := hout x
    rw [aEnc_bytes_length]; omega

/-- Structural `Sat` constructor for `ghostJoinPartsShpW epMax` from the four dynamic invariants! -/
theorem sat_ghostJoinPartsShpW_of_invs {ℓ epMax : ℕ} {Pt : Type} [BitCodec Pt]
    (p : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote)
    (hep : p.2.2.2.2.2.2.2.1 ≤ epMax)
    (hcEpsLen : p.2.2.2.2.2.2.2.2.1.length ≤ 5)
    (hcEps : ∀ e ∈ p.2.2.2.2.2.2.2.2.1, e ≤ epMax)
    (hrcsLen : p.2.2.2.2.2.2.2.2.2.2.1.length ≤ 5)
    (hrcsEl : ∀ rc ∈ p.2.2.2.2.2.2.2.2.2.2.1, rc.2.2.length ≤ 2000)
    (hpq : Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) p.2.2.2.2.2.2.2.2.2.2.2) :
    Sat (aEnc ℓ Pt) (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostJoinPartsShpW epMax) p := by
  rcases p with ⟨isB, ver, locId, remId?, rk, prevCtr, pend, ep, cEps, sc?, rcs, pqSt⟩
  dsimp only at hep hcEpsLen hcEps hrcsLen hrcsEl hpq
  dsimp only [ghostPartsT, drSenderChainT, drRecvChainT, Ty.opt, Ty.prod, Ty.list,
    PK, IdKey, BV256, U32, B, ghostJoinPartsShpW, Sat, atomicSig, AtomicSort.blocks]
  refine ⟨trivial, ⟨⟨le_rfl, by change (BitCodec.encode ver).length ≤ 32; rw [encode_bv_length]⟩,
    ⟨⟨le_rfl, by change (BitCodec.encode locId).length ≤ 256; rw [encode_identityKey_len]⟩,
     ⟨?_, ⟨⟨le_rfl, by change (BitCodec.encode rk).length ≤ 256; rw [encode_bv_length]⟩,
      ⟨⟨le_rfl, by change (BitCodec.encode prevCtr).length ≤ 32; rw [encode_bv_length]⟩,
       ⟨trivial, ⟨hep, ⟨⟨hcEpsLen, hcEps⟩,
        ⟨?_, ⟨⟨hrcsLen, ?_⟩, hpq⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · cases remId? with
    | none => exact trivial
    | some rid =>
        exact ⟨le_rfl, by change (BitCodec.encode rid).length ≤ 256; rw [encode_identityKey_len]⟩
  · cases sc? with
    | none => exact trivial
    | some sc =>
        exact ⟨⟨⟨le_rfl, by change (BitCodec.encode sc.1.1).length ≤ 256; rw [pk_len]⟩,
                ⟨le_rfl, by change (BitCodec.encode sc.1.2).length ≤ 256; rw [encode_bv_length]⟩⟩,
               ⟨⟨le_rfl, by change (BitCodec.encode sc.2.1).length ≤ 256; rw [encode_bv_length]⟩,
                ⟨le_rfl, by change (BitCodec.encode sc.2.2).length ≤ 32; rw [encode_bv_length]⟩⟩⟩
  · intro rc hrc
    refine ⟨⟨le_rfl, by change (BitCodec.encode rc.1).length ≤ 256; rw [pk_len]⟩,
      ⟨?_, ⟨hrcsEl rc hrc, fun mk _ =>
        ⟨⟨le_rfl, by change (BitCodec.encode mk.1).length ≤ 256; rw [encode_bv_length]⟩,
         ⟨le_rfl, by change (BitCodec.encode mk.2).length ≤ 32; rw [encode_bv_length]⟩⟩⟩⟩⟩
    cases rc.2.1 with
    | none => exact trivial
    | some ck =>
        exact ⟨⟨le_rfl, by change (BitCodec.encode ck.1).length ≤ 256; rw [encode_bv_length]⟩,
               ⟨le_rfl, by change (BitCodec.encode ck.2).length ≤ 32; rw [encode_bv_length]⟩⟩

end PureKit

end Computational.Proofs.WordRAM.Session.SpkHop2PureKit
