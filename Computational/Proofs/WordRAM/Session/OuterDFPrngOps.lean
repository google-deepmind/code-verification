/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.Bundles  -- proof-setup: allow-public-import prngSampMacro and prngPureAuxBundle appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift  -- proof-setup: allow-public-import mkSessQueryCodeOfChal_cap, prngSessQueryCode_tight, and sLayPtK appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE  -- proof-setup: allow-public-import liftReE and liftReC appear in exported signatures
public import LibsignalBinary.Specifications.LibsignalSignalMessage  -- proof-setup: allow-public-import SignalMessage, ProtoSignalMessage, and protoSignalCodec appear in exported signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.InlineWordOps
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Session.Fig8CkaFsRecvLift
import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift
import Computational.Proofs.WordRAM.Session.Fig8ProtoLen

/-!
# Shared Lifted `SessOK` Macro Certificates for `Fig8Atomic` (`OuterDFPrngOps`)

**Not trusted.** Provides reusable, game-parametric `liftReE` / `liftReC` `SessOK` certificates
(over arbitrary `{ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}`,
answer predicate `A`, and site cost model `Wd`) for 15 of 16 `CKAOp` operator macros (with
`fsRecvExpr_ok` in `OuterDFPrngOpsRecv`), `aeadEncExpr`, `aeadDecExpr`, and `PRNG` sample/query
macros, designed for reuse across `#54` (`B_cka`), `#55` (`B_prng`), `#56` (`B_fs`), `#57`
(`B_cka_u`), `#58` (`B_prng_u`), and `#59` (`B_fs_u`):

* **§1 Additive protobuf conservation** (`signalMsgParse_eval_sum_le`): `ct.len + pq.len +
  optBytesLen addr? ≤ body.len` for every parsed `SignalMessage` (eliminating `194 * n` double
  counting in `aeadDecExpr`).
* **§2 `BitCodec` / `aEnc` length lemmas & `ValFitsW` fixed-width helpers**.
* **§3 Sharp per-tag `PrimAnsOk` & `PrimSiteOk`**: parametric per-tag `Wd.q` (`XQ + 6` via
  `primTagXQCap_XQ_le` with exact `sLayPtK`: `25` for `.signalMsgVerifyMac`/`.ptEq`, `147` for
  `.hmacSha256Op 1`/`.ptEncPk`/`.aes256CbcEnc`/`.signalMsgEncode`/group points, `182` for
  `.aes256CbcDec`, `306` for `.rootExpandPrg`, `624` for `.deriveMsgKeys`) and `Wd.f`
  (`1377 * cost + 1377 * compSz`). Instantiating `chainGenExpr` at `.hmacSha256Op 1` gives
  `149 * cap` per call (`298 * cap` per `chainGenExpr`), rather than the naive `3002 * cap`.
* **§4 `liftReE` `SessOK` certificates for all 16 `ckaOpMacro` expressions** (plus helpers
  `lPubOfExpr`, `chainGenExpr`, `aeadEncExpr`, `aeadDecExpr`, `fsSendExpr`, `fsRecvExpr`, and
  `fsRecv_n_slope_exact` witnessing `≤ 489 * n` when `9 * serB ≤ 2 * n`).
* **§5 `PRNG`-specific tail** (`prngSampMacro_ok`, `prngQueryMacro_ok`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey ProtoSignalMessage PublicKey
  SignalMessage currentVersion macLength)
open CryptoGames.Ratchet.LibsignalInst (dummyKey)
open CryptoGames.CBC (Plain)
open CryptoVerification.E2E (Bytes vecU8)
open CryptoVerification.E2E.RAM (Fig8DFG PrngG)
open CryptoVerification.LibsignalProtoCodec (WireType decode mergeBytes mergeField protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits OracleRangeCodec RAMMacros)
open ReductionDsl (AtomicBaseUnif AtomicGroupOp AtomicPureOp AtomicSort AtomicSymOp AtomicUnifBase
  B BV128 BV256 BV512 Comp Env Expr IdKey Iface PK PRNGTag PlainT PtT Ty U32 U64 U8
  UniformSamplerTag Var atomicFig8Ops atomicPureOps atomicSessionOps atomicSig bits ckaStT
  fig8HdrT fig8SmCodecDF fsRecvStT fsSendStT lctT liftRen lpubT prngTargetIface signalParsedT
  toLEBytes wireSaltCtT)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.OuterDFPrngOps

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_bool_length
  encode_prod_length encode_sum_inl encode_sum_inr encode_unit_length)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.Fig8Atomic (aeadDecExpr aeadEncExpr appAux chainGenExpr
  ckaInitAExpr ckaInitBExpr ckaRecvExpr ckaSendExpr defaultEExpr eqEExpr eqMExpr eqPtExpr
  fsInitRecvExpr fsInitSendExpr fsSendExpr idKeyLitExpr lPubOfExpr lamIExpr lctEqBody
  opGrp opPtEncPk opPure opSym optBytesEqExpr pkLitExpr prngInitExpr prngUpExpr toLEBytes8_length
  unitsPowExpr)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed WireBij guardQ liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.SessionCostedFig8.Bundles (prngPureAuxBundle prngSampMacro)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz encode_plain_length
  encode_publicKey_length)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_bytes_length)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8CkaFsRecvLift (aeadDecExpr_core)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (aeadEncExpr_core chainGenExpr_sessOK
  ckaInitAExpr_sessOK ckaInitBExpr_sessOK ckaRecvExpr_sessOK ckaSendExpr_sessOK
  defaultEExpr_sessOK fsInitRecvExpr_sessOK fsInitSendExpr_sessOK fsSendExpr_core
  lamIExpr_sessOK pkLitExpr_sessOK prngInitExpr_sessOK unitsPowExpr_sessOK)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC inlOpsC inlOpsE isSamplePt
  liftSessBaseRed noSamp noSamplePt_liftC ptStbl sessBaseIface sessBaseWireBij sessPtIface
  sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (primAddAnsBits sessWireAnsA)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree liftReX)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (mkSessQueryCodeOfChal_cap
  prngSessQueryCode_tight)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (prngWireBij)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFQueryFit sessQueryMaxF8 sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (flatTimeUpper
  primTagXQCap_XQ_le prngSessQueryCode_tight_chal_XQ_le sLayPtK)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReC_bind_ok liftReC_query
  liftReC_sample_bool_unit liftReC_sample_bv256_unit liftReC_sample_pt liftReE_add liftReE_and
  liftReE_appendL liftReE_bool liftReE_caseOpt liftReE_caseSum liftReE_cons liftReE_eqN
  liftReE_findB liftReE_foldrB_notQFree liftReE_fst liftReE_inl liftReE_inr liftReE_ite
  liftReE_ite_notQFree liftReE_letE liftReE_lt liftReE_modK liftReE_nat liftReE_nil liftReE_none
  liftReE_not liftReE_of_qFree liftReE_op_grp liftReE_op_ptEnc liftReE_op_pure liftReE_op_sym
  liftReE_pair liftReE_renameM_ok liftReE_snd liftReE_some liftReE_sub liftReE_take liftReE_unit
  liftReE_var qFree_extract)

local notation:25 h:25 " <~ " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)


/-! ## §1. Additive byte-length conservation for `signalMsgParse` -/

section ProtoLen

/-- Optional byte-list length (`0` for `none`). -/
@[expose] def optBytesLen : Option (List (BitVec 8)) → ℕ
  | none => 0
  | some v => v.length

/-- Sum of the three variable-length payload fields of `ProtoSignalMessage` (`4`, `5`, `6`). -/
@[expose] def protoPayloadSum (p : ProtoSignalMessage) : ℕ :=
  optBytesLen p.ciphertext + optBytesLen p.pqRatchet + optBytesLen p.addresses

/-- `mergeBytes` slices `(r0.take len, r0.drop len)` from `r0`,
so `v.length + rest.length ≤ bs.length`. -/
theorem mergeBytes_sum_le (wt : WireType) (bs : List (BitVec 8))
    {v rest : List (BitVec 8)} (h : mergeBytes wt bs = some (v, rest)) : v.length + rest.length ≤ bs.length :=
  Computational.Proofs.WordRAM.Session.Fig8ProtoLen.mergeBytes_sum_le wt bs h

/-- Each `mergeField` step conserves `protoPayloadSum p + bs.length` (even on duplicate tags,
where the overwritten field shrinks the sum). -/
theorem mergeField_sum_le {p p' : ProtoSignalMessage} {tag : ℕ} {wt : WireType} {bs rest : List (BitVec 8)}
    (h : mergeField p tag wt bs = some (p', rest)) :
    protoPayloadSum p' + rest.length ≤ protoPayloadSum p + bs.length :=
  Computational.Proofs.WordRAM.Session.Fig8ProtoLen.mergeField_sum_le h

/-- **Additive conservation for `protoSignalCodec.decode`**: the sum of the decoded
`ciphertext`, `pqRatchet`, and `addresses` byte lengths never exceeds `bs.length`. -/
theorem protoSignal_decode_sum_le (bs : List (BitVec 8)) {p : ProtoSignalMessage} (h : decode bs = some p) :
    protoPayloadSum p ≤ bs.length :=
  Computational.Proofs.WordRAM.Session.Fig8ProtoLen.protoSignal_decode_sum_le bs h

/-- **Additive conservation for `SignalMessage.tryFrom protoSignalCodec`**:
`m.ciphertext.length + m.pqRatchet.length + optBytesLen m.addresses ≤ body.length`. -/
theorem signalMessage_tryFrom_sum_le (body : List (BitVec 8)) {m : SignalMessage}
    (h : SignalMessage.tryFrom protoSignalCodec body = .ok m) :
    m.ciphertext.length + m.pqRatchet.length + optBytesLen m.addresses ≤ body.length :=
  Computational.Proofs.WordRAM.Session.Fig8ProtoLen.signalMessage_tryFrom_sum_le body h

/-- **Additive conservation for `atomicPureOps.eval .signalMsgParse`**: when parsing `body`
succeeds with `some (_, ct, pq, addr?)`, the sum of payload byte lengths satisfies
`ct.length + pq.length + optBytesLen addr? ≤ body.length`. -/
theorem signalMsgParse_eval_sum_le (ℓ : ℕ) (Pt : Type) (body : List (BitVec 8))
    {hdr : (ReductionDsl.signalHdrT (ℓ := ℓ) (Pt := Pt)).denote}
    {ct pq : List (BitVec 8)} {addr? : Option (List (BitVec 8))}
    (h : (atomicPureOps ℓ Pt).eval .signalMsgParse body = some (hdr, ct, pq, addr?)) :
    ct.length + pq.length + optBytesLen addr? ≤ body.length :=
  Computational.Proofs.WordRAM.Session.Fig8ProtoLen.signalMsgParse_eval_sum_le ℓ Pt body h

end ProtoLen

/-! ## §2. `BitCodec` / `aEnc` lengths & fixed-width `ValFitsW` helpers -/

section CodecLengths

theorem fits_mono {w a b : ℕ} (h : a ≤ b) (hb : Fits w b) : Fits w a := lt_of_le_of_lt h hb

theorem fits_const_le {w k : ℕ} (hw : 64 ≤ w) (hk : k < 2 ^ 64) : Fits w k :=
  lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hw)

theorem fits_mul_w {w k : ℕ} (hw : 64 ≤ w) (hk : k ≤ 2 ^ 50) : Fits w (k * w) := by
  have hw2 : ∀ m : ℕ, 64 ≤ m → 2 ^ 50 * m < 2 ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hm with h | h
      · rw [← h]; norm_num
      · have := ih (by omega)
        rw [Nat.pow_succ]
        have : 2 ^ 50 ≤ 2 ^ 50 * m := Nat.le_mul_of_pos_right _ (by omega)
        omega
  exact lt_of_le_of_lt (Nat.mul_le_mul_right w hk) (hw2 w hw)

theorem encode_opt_bytes_length (o : Option (List (BitVec 8))) :
    (BitCodec.encode o).length = 1 + match o with | none => 0 | some bs => 9 * bs.length + 1 := by
  cases o with
  | none => rfl
  | some bs =>
    change (true :: BitCodec.encode bs).length = 1 + (9 * bs.length + 1)
    rw [List.length_cons, encode_bytes_length bs]
    omega

theorem encode_opt_bytes_le (o : Option (List (BitVec 8))) :
    (BitCodec.encode o).length ≤ 9 * optBytesLen o + 2 := by
  rw [encode_opt_bytes_length]
  cases o with
  | none => simp [optBytesLen]
  | some bs => simp [optBytesLen]; omega

theorem encode_opt_bv_length {m : ℕ} (o : Option (BitVec m)) : (BitCodec.encode o).length ≤ m + 1 := by
  cases o with
  | none =>
    change ([false] : List Bool).length ≤ m + 1
    simp
  | some v =>
    change (true :: BitCodec.encode v).length ≤ m + 1
    rw [List.length_cons, encode_bitVec_length v]

theorem encode_idKey_length (ik : IdentityKey) : (BitCodec.encode ik).length = 256 :=
  encode_publicKey_length ik.publicKey

private theorem encode_nat_le_of_lt16 (n : ℕ) (hn : n < 16) : (BitCodec.encode n).length ≤ 10 := by
  have h := Computational.Proofs.WordRAM.DslBitCodecProofs.encode_nat_length_le n
  have hb : ReductionDsl.bits n ≤ 4 := by interval_cases n <;> decide
  omega

theorem sessOpTag_len_sym_hmac1 : (BitCodec.encode (SessionPrim.SessOp.sym (.hmacSha256Op 1))).length ≤ 40 := by
  change (BitCodec.encode (0 : Nat) ++ (BitCodec.encode (0 : Nat) ++ BitCodec.encode (1 : Nat))).length ≤ 40
  simp only [List.length_append]
  have h0 := encode_nat_le_of_lt16 0 (by decide)
  have h1 := encode_nat_le_of_lt16 1 (by decide)
  omega

theorem sessOpTag_len_sym_nonHmac (o : AtomicSymOp) (ho : ∀ k, o ≠ .hmacSha256Op k) :
    (BitCodec.encode (SessionPrim.SessOp.sym o)).length ≤ 40 := by
  change (BitCodec.encode (0 : Nat) ++ BitCodec.encode o).length ≤ 40
  rw [List.length_append]
  have h0 := encode_nat_le_of_lt16 0 (by decide)
  cases o with
  | hmacSha256Op k => exact (ho k rfl).elim
  | _ => exact (Nat.add_le_add h0 (encode_nat_le_of_lt16 _ (by decide))).trans (by omega)

theorem sessOpTag_len_ptEnc : (BitCodec.encode SessionPrim.SessOp.ptEnc).length ≤ 40 := by
  have h := encode_nat_le_of_lt16 3 (by decide); exact h.trans (by omega)

theorem sessOpTag_len_samplePt : (BitCodec.encode SessionPrim.SessOp.samplePt).length ≤ 40 := by
  have h := encode_nat_le_of_lt16 6 (by decide); exact h.trans (by omega)

theorem sessOpTag_len_grp (o : AtomicGroupOp) : (BitCodec.encode (SessionPrim.SessOp.grp o)).length ≤ 40 := by
  change (BitCodec.encode (1 : Nat) ++ BitCodec.encode o).length ≤ 40
  rw [List.length_append]
  have h1 := encode_nat_le_of_lt16 1 (by decide)
  have hidx : (BitCodec.encode (SessionPrim.grpOpList.idxOf o)).length ≤ 10 := by
    cases o <;> exact encode_nat_le_of_lt16 _ (by decide)
  exact (Nat.add_le_add h1 hidx).trans (by omega)

theorem aEnc_bytes_len {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (k : ℕ+) (bs : List (BitVec 8)) :
    (aEnc ℓ Pt (.bytes k) bs).length = 9 * bs.length + 1 :=
  encode_bytes_length bs

theorem aEnc_pbytes_len {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (k : ℕ+) (bs : List UInt8) :
    (aEnc ℓ Pt (.pbytes k) bs).length = 9 * bs.length + 1 := by
  exact Computational.Proofs.WordRAM.Native.PqLay.bytes_encode_length bs

theorem aEnc_bv_len_u8 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (x : BitVec 8) : (aEnc ℓ Pt .u8 x).length = 8 :=
  encode_bitVec_length x

theorem aEnc_bv_len_u32 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (x : BitVec 32) : (aEnc ℓ Pt .u32 x).length = 32 :=
  encode_bitVec_length x

theorem aEnc_bv_len_u64 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (x : BitVec 64) : (aEnc ℓ Pt .u64 x).length = 64 :=
  encode_bitVec_length x

theorem aEnc_bv_len_bv128 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (x : BitVec 128) : (aEnc ℓ Pt .bv128 x).length = 128 :=
  encode_bitVec_length x

theorem aEnc_bv_len_bv256 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (x : BitVec 256) : (aEnc ℓ Pt .bv256 x).length = 256 :=
  encode_bitVec_length x

theorem aEnc_pk_len {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (pk : PublicKey) : (aEnc ℓ Pt .pk pk).length = 256 :=
  encode_publicKey_length pk

theorem aEnc_idKey_len {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (ik : IdentityKey) : (aEnc ℓ Pt .idKey ik).length = 256 :=
  encode_idKey_length ik

theorem aEnc_plain_len {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (m : Plain ℓ) : (aEnc ℓ Pt .plain m).length = 8 * ℓ :=
  encode_plain_length ℓ m

theorem valFitsW_u8 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 64 ≤ w) (x : BitVec 8) :
    ValFitsW w (aEnc ℓ Pt) U8 x := by
  change Fits w (aEnc ℓ Pt .u8 x).length
  rw [aEnc_bv_len_u8]; exact fits_const_le hw (by norm_num)

theorem valFitsW_u32 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 64 ≤ w) (x : BitVec 32) :
    ValFitsW w (aEnc ℓ Pt) U32 x := by
  change Fits w (aEnc ℓ Pt .u32 x).length
  rw [aEnc_bv_len_u32]; exact fits_const_le hw (by norm_num)

theorem valFitsW_u64 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 64 ≤ w) (x : BitVec 64) :
    ValFitsW w (aEnc ℓ Pt) U64 x := by
  change Fits w (aEnc ℓ Pt .u64 x).length
  rw [aEnc_bv_len_u64]; exact fits_const_le hw (by norm_num)

theorem valFitsW_bv128 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 64 ≤ w) (x : BitVec 128) :
    ValFitsW w (aEnc ℓ Pt) BV128 x := by
  change Fits w (aEnc ℓ Pt .bv128 x).length
  rw [aEnc_bv_len_bv128]; exact fits_const_le hw (by norm_num)

theorem valFitsW_bv256 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 64 ≤ w) (x : BitVec 256) :
    ValFitsW w (aEnc ℓ Pt) BV256 x := by
  change Fits w (aEnc ℓ Pt .bv256 x).length
  rw [aEnc_bv_len_bv256]; exact fits_const_le hw (by norm_num)

theorem valFitsW_pk {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 64 ≤ w) (pk : PublicKey) :
    ValFitsW w (aEnc ℓ Pt) PK pk := by
  change Fits w (aEnc ℓ Pt .pk pk).length
  rw [aEnc_pk_len]; exact fits_const_le hw (by norm_num)

theorem valFitsW_idKey {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 64 ≤ w) (ik : IdentityKey) :
    ValFitsW w (aEnc ℓ Pt) IdKey ik := by
  change Fits w (aEnc ℓ Pt .idKey ik).length
  rw [aEnc_idKey_len]; exact fits_const_le hw (by norm_num)

theorem valFitsW_pt {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 64 ≤ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (p : Pt) : ValFitsW w (aEnc ℓ Pt) PtT p := by
  change Fits w (BitCodec.encode p).length
  exact fits_mono (hPt p) (fits_const_le hw (by norm_num))

theorem valFitsW_bytes {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (k : ℕ+)
    (bs : List (BitVec 8)) (h : Fits w (9 * bs.length + 1)) : ValFitsW w (aEnc ℓ Pt) (B k) bs := by
  change Fits w (aEnc ℓ Pt (.bytes k) bs).length
  rwa [aEnc_bytes_len]

theorem valFitsW_plain {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (m : Plain ℓ)
    (h : Fits w (8 * ℓ)) : ValFitsW w (aEnc ℓ Pt) PlainT m := by
  change Fits w (aEnc ℓ Pt .plain m).length
  rwa [aEnc_plain_len]

end CodecLengths

/-! ## §3. Parametric `PrimAnsOk`, `PrimQueryW`, and sharp `primTagXQCap_XQ_le` bounds -/

section PrimBounds

/-- Answer-length interface for the two variable-length `atomicFig8Ops` oracle codomains
(`.aes256CbcEnc` and `.signalMsgEncode`), instantiated once via `sessWireAnsA`. -/
structure PrimAnsOk {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (capEnc capRaw : ℕ) : Prop where
  aesEnc_len : ∀ x y,
    A (.inl ⟨.inl (.inl (.inl (.inr (.inr .aes256CbcEnc)))), rfl⟩) x y → y.length ≤ capEnc
  sigEnc_len : ∀ x y,
    A (.inl ⟨.inl (.inl (.inl (.inr (.inr .signalMsgEncode)))), rfl⟩) x y → y.length ≤ capRaw

/-- Universal instantiation of `PrimAnsOk` from `sessWireAnsA hI cap` (for any game `W`, any
interface `I` with `WireBij W I`, and any wire cap `cap`). -/
theorem primAnsOk_of_sessWireAnsA {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [OracleRangeCodec W]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (hw0 : 0 < w) :
    PrimAnsOk C K Dh encPt encT decT lam I hw0
      (sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI cap)
      (cap / 9) (cap / 9) where
  aesEnc_len x y hy := by
    have hlen : (BitCodec.encode (α := List (BitVec 8)) y).length ≤ cap := hy
    rw [encode_bytes_length (y : List (BitVec 8))] at hlen
    omega
  sigEnc_len x y hy := by
    have hlen : (BitCodec.encode (α := List (BitVec 8)) y).length ≤ cap := hy
    rw [encode_bytes_length (y : List (BitVec 8))] at hlen
    omega

/-- Per-tag dynamic query-weight parameters for all tabled `atomicFig8Ops` operators used in
`ckaOpMacro` (plus `samplePt` for `CKASamp.i`), parametric in `{ιW} {W} {I}` and compatible with
both flat `cap` and per-tag `sessOpAnsCap`. -/
structure PrimQueryBnd {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    (Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))) where
  qPtEnc : ℕ
  qHmac1 : ℕ
  qDerive : ℕ
  qAesEnc : ℕ
  qSigEncBase : ℕ
  qSigEncSlope : ℕ
  qMacBase : ℕ
  qMacSlope : ℕ
  qAesDecBase : ℕ
  qAesDecSlope : ℕ
  qPtBase : ℕ
  qPtLam : ℕ
  qPtDh : ℕ
  qExtractPrf : ℕ
  qRootExpand : ℕ
  qPtEq : ℕ
  qSamplePt : ℕ
  ok_pure : ∀ (p : AtomicPureOp) (x : (AtomicPureOp.dom ℓ Pt p).denote),
    Wd.f (.inl (.inl (.inl (.inl p)))) x ≤ 1377 * (atomicPureOps ℓ Pt).cost p + 1377 * compSz ℓ Pt w p x
  ok_ptEnc : ∀ x,
    Wd.q (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), rfl⟩) x ≤ qPtEnc
  ok_hmac1 : ∀ (ck : BitVec 256) (bs : List (BitVec 8)), bs.length ≤ 1 →
    Wd.q (.inl ⟨.inl (.inl (.inl (.inr (.inr (.hmacSha256Op 1))))), rfl⟩) (ck, bs) ≤ qHmac1
  ok_derive : ∀ x,
    Wd.q (.inl ⟨.inl (.inl (.inl (.inr (.inr .deriveMsgKeys)))), rfl⟩) x ≤ qDerive
  ok_aesEnc : ∀ x,
    Wd.q (.inl ⟨.inl (.inl (.inl (.inr (.inr .aes256CbcEnc)))), rfl⟩) x ≤ qAesEnc
  ok_sigEnc : ∀ hdr ct pq addr idA idB mk,
    Wd.q (.inl ⟨.inl (.inl (.inl (.inr (.inr .signalMsgEncode)))), rfl⟩) (hdr, ct, pq, addr, idA, idB, mk) ≤
      qSigEncSlope * (ct.length + pq.length + optBytesLen addr) + qSigEncBase
  ok_mac : ∀ wire addr idA idB mk,
    Wd.q (.inl ⟨.inl (.inl (.inl (.inr (.inr .signalMsgVerifyMac)))), rfl⟩) (wire, addr, idA, idB, mk) ≤
      qMacSlope * (wire.length + optBytesLen addr) + qMacBase
  ok_aesDec : ∀ k iv ct,
    Wd.q (.inl ⟨.inl (.inl (.inl (.inr (.inr .aes256CbcDec)))), rfl⟩) (k, iv, ct) ≤
      qAesDecSlope * ct.length + qAesDecBase
  ok_ptBase : ∀ x, Wd.q (.inl ⟨.inl (.inl (.inr .ptBase)), rfl⟩) x ≤ qPtBase
  ok_ptLam : ∀ x, Wd.q (.inl ⟨.inl (.inl (.inr .ptLam)), rfl⟩) x ≤ qPtLam
  ok_ptDh : ∀ x, Wd.q (.inl ⟨.inl (.inl (.inr .ptDh)), rfl⟩) x ≤ qPtDh
  ok_extractPrf : ∀ x, Wd.q (.inl ⟨.inl (.inl (.inr .extractPrfTag)), rfl⟩) x ≤ qExtractPrf
  ok_rootExpand : ∀ x, Wd.q (.inl ⟨.inl (.inl (.inr .rootExpandPrg)), rfl⟩) x ≤ qRootExpand
  ok_ptEq : ∀ x, Wd.q (.inl ⟨.inl (.inl (.inr .ptEq)), rfl⟩) x ≤ qPtEq
  ok_samplePt : ∀ x,
    Wd.q (.inr (.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) x ≤ qSamplePt

section SharpXQ

variable {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (hw0 : 0 < w)
  (chalQC : QueryCode I)

end SharpXQ

end PrimBounds

/-! ## §4. Game-parametric `liftReE` `SessOK` certificates for `Fig8Atomic` (`ckaOpMacro`) -/

section Fig8Macros

open CryptoGames.LibsignalSession (maxForwardJumps)
open Computational.Proofs.WordRAM.Compile.DynSites (dynX)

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

local notation "lRE" => liftReE C K Dh encPt encT decT lam

/-- Compact helper: headroom bound `Fits w (16 * w * (byteCap + ℓ / 32 + 256))` at `64 ≤ w`. -/
@[expose] def FitsBytesHead (w ℓ byteCap : ℕ) : Prop := Fits w (16 * w * (byteCap + 2 * (ℓ / 32) + 256))

theorem fitsBytesHead_bytes {k : ℕ} (hw : 64 ≤ w) {byteCap : ℕ}
    (hH : FitsBytesHead w ℓ byteCap) (hk : k ≤ byteCap + 64) : Fits w (9 * k + 1) := by
  have h1 : 1024 * (byteCap + 2 * (ℓ / 32) + 256) ≤ 16 * w * (byteCap + 2 * (ℓ / 32) + 256) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : 9 * k + 1 ≤ 1024 * (byteCap + 2 * (ℓ / 32) + 256) := by omega
  exact fits_mono (h2.trans h1) hH

theorem fitsBytesHead_plain (hw : 64 ≤ w) {byteCap : ℕ} (hH : FitsBytesHead w ℓ byteCap) : Fits w (8 * ℓ) := by
  have h1 : 1024 * (byteCap + 2 * (ℓ / 32) + 256) ≤ 16 * w * (byteCap + 2 * (ℓ / 32) + 256) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : 8 * ℓ ≤ 1024 * (byteCap + 2 * (ℓ / 32) + 256) := by omega
  exact fits_mono (h2.trans h1) hH

theorem fitsBytesHead_io {io : ℕ} {byteCap : ℕ} (hH : FitsBytesHead w ℓ byteCap)
    (hio : io + 1 ≤ byteCap + 2 * (ℓ / 32) + 256) : Fits w (opFitsK * w * (io + 1)) := by
  have : opFitsK * w * (io + 1) ≤ 16 * w * (byteCap + 2 * (ℓ / 32) + 256) := Nat.mul_le_mul_left (16 * w) hio
  exact fits_mono this hH

theorem fits_opFitsK_mul {k : ℕ} (hw : 64 ≤ w) (hk : 16 * k ≤ 2 ^ 50) : Fits w (opFitsK * w * k) := by
  have heq : opFitsK * w * k = (16 * k) * w := by change 16 * w * k = (16 * k) * w; ring
  rw [heq]
  exact fits_mul_w hw hk

/-- `liftReE` transfer through `Fig8Atomic.appAux f arg vAux`. -/
theorem liftReE_appAux {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {f : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [a, .prod IdKey IdKey] b}
    {arg : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ a} (vAux : Var Γ (.prod IdKey IdKey))
    {Qa : Env Γ → a.denote → Prop} {Pf : Env [a, .prod IdKey IdKey] → Prop}
    {Qf : Env [a, .prod IdKey IdKey] → b.denote → Prop} {Ba Bf : ℕ} (harg : SessOK w (aEnc ℓ Pt) A Wd P
      (lRE I hw0 arg) Qa Ba)
    (hP : ∀ ρ x, P ρ → Qa ρ x → Pf (.cons x (.cons (ρ.get vAux) .nil))) (hf : SessOK w (aEnc ℓ Pt) A Wd Pf
      (lRE I hw0 f) Qf Bf) :
    SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0 (appAux ℓ Pt C Dh encPt encT lam f arg vAux))
      (fun ρ y => ∃ x, Qa ρ x ∧ Qf (.cons x (.cons (ρ.get vAux) .nil)) y) (Ba + Bf) := by
  unfold appAux
  refine liftReE_letE (hw0 := hw0) (Qb := fun ρ y => ∃ x, Qa ρ x ∧
      Qf (.cons x (.cons (ρ.get vAux) .nil)) y) harg ?_
  exact liftReE_renameM_ok (fun ⦃_⦄ v => match v with
      | .zero => .zero
      | .succ .zero => .succ vAux) hf
    (P' := fun ρ' : Env (a :: Γ) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
    (Q' := fun ρ' y => ∃ x, Qa (envTl ρ') x ∧ Qf (.cons x (.cons ((envTl ρ').get vAux) .nil)) y)
    fun ρ' h hρ' => by
      rcases ρ' with _ | ⟨x, ρ⟩
      have hauxF : ValFitsW w (aEnc ℓ Pt) (.prod IdKey IdKey) (ρ.get vAux) :=
        Computational.Proofs.WordRAM.Compile.Fits.envFitsW_get w (aEnc ℓ Pt) ρ vAux hρ'.2
      exact ⟨.cons x (.cons (ρ.get vAux) .nil), hP ρ x h.1 h.2, ⟨hρ'.1, hauxF, trivial⟩,
        fun _ v => by rcases v with _ | (_ | ⟨⟨⟩⟩) <;> rfl,
        fun y hy => ⟨x, h.2, hy⟩⟩

/-- Direct `opPure` rule using `PrimQueryBnd.ok_pure`. -/
private theorem liftReE_opPure_ok {Γ : List (Ty (atomicSig ℓ Pt))} (p : AtomicPureOp) {P : Env Γ → Prop}
    {a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (AtomicPureOp.dom ℓ Pt p)}
    {Qa : Env Γ → (AtomicPureOp.dom ℓ Pt p).denote → Prop}
    {Q : Env Γ → (AtomicPureOp.cod ℓ Pt p).denote → Prop} {Ba Bo : ℕ}
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) (ha : SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0 a) Qa Ba)
    (hfit : ∀ ρ x, P ρ → Qa ρ x → ValFitsW w (aEnc ℓ Pt) (AtomicPureOp.dom ℓ Pt p) x →
      ValFitsW w (aEnc ℓ Pt) (AtomicPureOp.cod ℓ Pt p) (AtomicPureOp.eval ℓ Pt p x) ∧
      Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW p x + 1)) ∧
      1377 * (atomicPureOps ℓ Pt).cost p + 1377 * compSz ℓ Pt w p x ≤ Bo ∧
      Q ρ (AtomicPureOp.eval ℓ Pt p x)) :
    SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0 (opPure ℓ Pt C Dh encPt encT lam p a)) Q (Ba + Bo) :=
  liftReE_op_pure (hw0 := hw0) p ha fun ρ x hp hqa hx =>
    let h := hfit ρ x hp hqa hx
    ⟨h.1, h.2.1, (qb.ok_pure p x).trans h.2.2.1, h.2.2.2⟩

private theorem pbytesLit32_ok {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd)
    (P : Env Γ → Prop) (bs : List UInt8) (hlen : bs.length = 32) : SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0
        (opPure ℓ Pt C Dh encPt encT lam (.pbytesLit 32 bs) .unit))
      (fun _ y => y = bs) 95000 :=
  (liftReE_opPure_ok (A := A) (Q := fun _ y => y = bs) (Bo := 95000) (.pbytesLit 32 bs) qb
    (liftReE_unit (hw0 := hw0) P)
    fun _ _ _ _ _ => by
      have hfit : ValFitsW w (aEnc ℓ Pt) (.base (.pbytes 32)) bs := by
        show Fits w (aEnc ℓ Pt (.pbytes 32) bs).length
        rw [aEnc_pbytes_len, hlen]; exact fits_const_le hw (by norm_num)
      have hio : (atomicPureOps ℓ Pt).ioW (.pbytesLit 32 bs) () = 3 := by
        change 1 + ((bs.length + 31) / 32 + 1) = 3
        rw [hlen]
      have hcost : (atomicPureOps ℓ Pt).cost (.pbytesLit 32 bs) = 64 := by change 32 + bs.length = 64; rw [hlen]
      have hcsz : compSz ℓ Pt w (.pbytesLit 32 bs) () = 3 := hio
      refine ⟨hfit, ?_, ?_, rfl⟩
      · rw [hio]; exact fits_opFitsK_mul hw (by norm_num)
      · rw [hcost, hcsz]; omega) <~ (by omega)

private theorem vecU8_pk_len (pk : PublicKey) : (vecU8 pk.bytes).length = 32 := by
  have htu : ∀ l : List (BitVec 8), (CryptoVerification.E2E.toU8 l).length = l.length := fun l => by
    induction l with | nil => rfl | cons _ _ _ => simp [CryptoVerification.E2E.toU8]
  rw [vecU8, htu]; exact pk.bytes.toList_length

/-- Pure-op work helpers induced by `PrimQueryBnd.ok_pure` (shared with `OuterDFPrngOpsRecv`). -/
theorem qb_pbytesLit32_le (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd)
    (bs : List UInt8) (hlen : bs.length = 32) :
    Wd.f (.inl (.inl (.inl (.inl (.pbytesLit 32 bs))))) () ≤ 95000 := by
  have h := qb.ok_pure (.pbytesLit 32 bs) ()
  have hc : (atomicPureOps ℓ Pt).cost (.pbytesLit 32 bs) = 64 := by change 32 + bs.length = 64; rw [hlen]
  have hs : compSz ℓ Pt w (.pbytesLit 32 bs) () = 3 := by
    change 1 + ((bs.length + 31) / 32 + 1) = 3; rw [hlen]
  rw [hc, hs] at h; exact h.trans (by omega)

theorem qb_pkOfPbytes_le (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd)
    (bs : List UInt8) (hlen : bs.length = 32) :
    Wd.f (.inl (.inl (.inl (.inl .pkOfPbytes)))) bs ≤ 65000 := by
  have h := qb.ok_pure .pkOfPbytes bs
  have hc : (atomicPureOps ℓ Pt).cost .pkOfPbytes = 33 := rfl
  have hs : compSz ℓ Pt w .pkOfPbytes bs = 4 := by
    change ((bs.length + 31) / 32 + 1) + 2 = 4; rw [hlen]
  rw [hc, hs] at h; exact h.trans (by omega)

theorem qb_bytesLit1_le (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) (b : BitVec 8) :
    Wd.f (.inl (.inl (.inl (.inl (.bytesLit 1 [b]))))) () ≤ 10000 := by
  have h := qb.ok_pure (.bytesLit 1 [b]) ()
  have hc : (atomicPureOps ℓ Pt).cost (.bytesLit 1 [b]) = 2 := rfl
  have hs : compSz ℓ Pt w (.bytesLit 1 [b]) () = 3 := by
    simp only [compSz, ReductionDsl.Ops.ioW, ReductionDsl.Ty.io, AtomicSort.io, AtomicPureOp.eval,
      List.length_singleton]
  rw [hc, hs] at h; exact h.trans (by omega)

theorem qb_bytesLit8_le (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) :
    Wd.f (.inl (.inl (.inl (.inl (.bytesLit 8 (List.replicate 8 0#8)))))) () ≤ 28000 := by
  have h := qb.ok_pure (.bytesLit 8 (List.replicate 8 0#8)) ()
  have hc : (atomicPureOps ℓ Pt).cost (.bytesLit 8 (List.replicate 8 0#8)) = 16 := rfl
  have hs : compSz ℓ Pt w (.bytesLit 8 (List.replicate 8 0#8)) () = 3 := by
    change 1 + ((List.length (List.replicate 8 (0#8 : BitVec 8)) + 31) / 32 + 1) = 3
    rw [List.length_replicate]
  rw [hc, hs] at h; exact h.trans (by omega)

theorem qb_bytesAppend8_le (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) {serB : ℕ}
    (ser suf : List (BitVec 8)) (hser : ser.length ≤ serB) (hsuf : suf.length = 8) :
    Wd.f (.inl (.inl (.inl (.inl .bytesAppend8)))) (ser, suf) ≤
      1377 * (2 * (serB / 32)) + 16000 := by
  have h := qb.ok_pure .bytesAppend8 (ser, suf)
  have hc : (atomicPureOps ℓ Pt).cost .bytesAppend8 = 2 := rfl
  have htake : suf.take 8 = suf := List.take_of_length_le (by omega)
  have hlen : (ser ++ suf.take 8).length = ser.length + 8 := by rw [htake, List.length_append, hsuf]
  have hs : compSz ℓ Pt w .bytesAppend8 (ser, suf) =
      (1 + ((ser.length + 31) / 32 + 1) + ((suf.length + 31) / 32 + 1)) +
        (((ser ++ suf.take 8).length + 31) / 32 + 1) := rfl
  rw [hc, hs, hsuf, hlen] at h; exact h.trans (by omega)

theorem qb_u32Lit0_le (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) :
    Wd.f (.inl (.inl (.inl (.inl (.u32Lit 0#32))))) () ≤ 5000 := by
  have h := qb.ok_pure (.u32Lit 0#32) ()
  have hc : (atomicPureOps ℓ Pt).cost (.u32Lit 0#32) = 1 := rfl
  have hs : compSz ℓ Pt w (.u32Lit 0#32) () = 2 := rfl
  rw [hc, hs] at h; exact h.trans (by omega)

theorem qb_u8Lit_le (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) (v : BitVec 8) :
    Wd.f (.inl (.inl (.inl (.inl (.u8Lit v))))) () ≤ 5000 := by
  have h := qb.ok_pure (.u8Lit v) ()
  have hc : (atomicPureOps ℓ Pt).cost (.u8Lit v) = 1 := rfl
  have hs : compSz ℓ Pt w (.u8Lit v) () = 2 := rfl
  rw [hc, hs] at h; exact h.trans (by omega)

theorem qb_u64LeBytes_le (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) (tag : BitVec 64) :
    Wd.f (.inl (.inl (.inl (.inl .u64LeBytes)))) tag ≤ 16000 := by
  have h := qb.ok_pure .u64LeBytes tag
  have hc : (atomicPureOps ℓ Pt).cost .u64LeBytes = 8 := rfl
  have hl : (AtomicPureOp.eval ℓ Pt .u64LeBytes tag).length = 8 := toLEBytes8_length tag
  have hs : compSz ℓ Pt w .u64LeBytes tag = 3 := by
    change 1 + (((AtomicPureOp.eval ℓ Pt .u64LeBytes tag).length + 31) / 32 + 1) = 3; rw [hl]
  rw [hc, hs] at h; exact h.trans (by omega)

theorem qb_bv256Eq_le (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) (p : BitVec 256 × BitVec 256) :
    Wd.f (.inl (.inl (.inl (.inl .bv256Eq)))) p ≤ 10000 := by
  have h := qb.ok_pure .bv256Eq p
  have hc : (atomicPureOps ℓ Pt).cost .bv256Eq = 2 := rfl
  have hs : compSz ℓ Pt w .bv256Eq p = 4 := rfl
  rw [hc, hs] at h; exact h.trans (by omega)

theorem qb_u8Eq_le (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) (p : BitVec 8 × BitVec 8) :
    Wd.f (.inl (.inl (.inl (.inl .u8Eq)))) p ≤ 8000 := by
  have h := qb.ok_pure .u8Eq p
  have hc : (atomicPureOps ℓ Pt).cost .u8Eq = 1 := rfl
  have hs : compSz ℓ Pt w .u8Eq p = 4 := rfl
  rw [hc, hs] at h; exact h.trans (by omega)

theorem qb_pkEq_le (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) (p : PublicKey × PublicKey) :
    Wd.f (.inl (.inl (.inl (.inl .pkEq)))) p ≤ 12000 := by
  have h := qb.ok_pure .pkEq p
  have hc : (atomicPureOps ℓ Pt).cost .pkEq = 2 := rfl
  have hs : compSz ℓ Pt w .pkEq p = 6 := rfl
  rw [hc, hs] at h; exact h.trans (by omega)

theorem qb_u32Eq_le (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) (p : BitVec 32 × BitVec 32) :
    Wd.f (.inl (.inl (.inl (.inl .u32Eq)))) p ≤ 8000 := by
  have h := qb.ok_pure .u32Eq p
  have hc : (atomicPureOps ℓ Pt).cost .u32Eq = 1 := rfl
  have hs : compSz ℓ Pt w .u32Eq p = 4 := rfl
  rw [hc, hs] at h; exact h.trans (by omega)

/-- `pkLitExpr pk` (2 pure ops, zero queries). -/
theorem pkLitExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) (P : Env Γ → Prop) (pk : PublicKey) :
    SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0 (pkLitExpr ℓ Pt C Dh encPt encT lam pk))
      (fun _ y => y = pk) 160000 :=
  (pkLitExpr_sessOK hw pk (qb_pbytesLit32_le qb _ (vecU8_pk_len pk))
    (qb_pkOfPbytes_le qb _ (vecU8_pk_len pk))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- `idKeyLitExpr ik` (2 pure ops, zero queries). -/
theorem idKeyLitExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) (P : Env Γ → Prop) (ik : IdentityKey) :
    SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0 (idKeyLitExpr ℓ Pt C Dh encPt encT lam ik))
      (fun _ y => y = ik) 160000 := by
  have hlen : ∀ (bs : List UInt8), (opPure ℓ Pt C Dh encPt encT lam .idKeyOfPbytes
        (opPure ℓ Pt C Dh encPt encT lam (.pbytesLit 32 bs) (.unit : Expr _ Γ .unit))).cost = 98 →
      bs.length = 32 := by
    intro bs hc
    simp only [Computational.Proofs.ReductionDsl.Fig8Atomic.opPure_cost,
      ReductionDsl.Expr.cost, AtomicPureOp.cost, PNat.val_ofNat] at hc
    omega
  have hsz : ∀ {bs : List UInt8}, (idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) ik) =
        opPure ℓ Pt C Dh encPt encT lam .idKeyOfPbytes (opPure ℓ Pt C Dh encPt encT lam (.pbytesLit 32 bs) .unit) →
      bs.length = 32 := by
    intro bs heq
    have hcost := Computational.Proofs.ReductionDsl.Fig8Atomic.idKeyLitExpr_cost
      ℓ Pt C Dh encPt encT lam (Γ := Γ) ik
    rw [heq] at hcost
    exact hlen bs hcost
  unfold idKeyLitExpr
  have hbs : _ = 32 := hsz rfl
  refine (liftReE_opPure_ok (A := A) (Q := fun _ y => y = ik) (Bo := 65000) .idKeyOfPbytes qb
    (pbytesLit32_ok hw qb P _ hbs) fun ρ v _ hv _ => by
      have hio : (atomicPureOps ℓ Pt).ioW .idKeyOfPbytes v = 4 := by
        change ((v.length + 31) / 32 + 1) + 2 = 4; rw [hv, hbs]
      have hcost : (atomicPureOps ℓ Pt).cost .idKeyOfPbytes = 33 := rfl
      have hcsz : compSz ℓ Pt w .idKeyOfPbytes v = 4 := hio
      have hev : AtomicPureOp.eval ℓ Pt .idKeyOfPbytes v = ik := by
        rw [hv]
        exact Computational.Proofs.ReductionDsl.Fig8Atomic.idKeyLitExpr_eval ℓ Pt C Dh encPt encT lam ik ρ
      refine ⟨valFitsW_idKey hw _, ?_, ?_, hev⟩
      · rw [hio]; exact fits_opFitsK_mul hw (by norm_num)
      · rw [hcost, hcsz]; exact (by omega : 1377 * 33 + 1377 * 4 ≤ 65000)).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)

/-- `unitsPowExpr k`: pure `List.replicate (2 ^ k) ()`, `0` work, `0` queries. -/
theorem unitsPowExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w) (k : ℕ) (hk : k ≤ 20) (P : Env Γ → Prop) :
    SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0 (unitsPowExpr ℓ Pt C Dh encPt encT lam k))
      (fun _ l => l = List.replicate (2 ^ k) ()) 0 :=
  unitsPowExpr_sessOK k (fits_mono (Nat.pow_le_pow_right (by decide) hk) (fits_const_le hw (by norm_num)))

/-- `chainGenExpr ck`: runs **two** `.hmacSha256Op 1` queries (`sLayPtK = 147`, `149 * cap` each,
NOT `3002 * cap`!). -/
theorem chainGenExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) {P : Env Γ → Prop}
    {ck : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ BV256} {Bck : ℕ}
    (hck : SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0 ck) (fun _ _ => True) Bck) : SessOK w (aEnc ℓ Pt) A Wd P
      (lRE I hw0 (chainGenExpr ℓ Pt C Dh encPt encT lam ck))
      (fun _ _ => True) (Bck + (2 * qb.qHmac1 + 20000)) :=
  (chainGenExpr_sessOK hw ck hck (qb_bytesLit1_le qb _) (qb_bytesLit1_le qb _)
    (fun k s hs => qb.ok_hmac1 k s hs.le)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

/-- Exact `bytesEq` pure-op helper (`min`-gated at `mB / w`). -/
theorem bytesEq_work_le (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) (a b : List (BitVec 8)) :
    Wd.f (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) (a, b) ≤
      1377 * (min a.length b.length / w) + 90000 := by
  have h := qb.ok_pure (.bytesEq 32 32) (a, b)
  have hc : (atomicPureOps ℓ Pt).cost (.bytesEq 32 32) = 64 := rfl
  have hs : compSz ℓ Pt w (.bytesEq 32 32) (a, b) = min a.length b.length / w + 1 := rfl
  rw [hc, hs] at h
  exact h.trans (by omega)

/-- `signalMsgParse` `ValFitsW`, `ioW`, and work bound using `signalMsgParse_eval_sum_le`. -/
private theorem signalMsgParse_ok_le (hw : 64 ≤ w) (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd)
    {byteCap : ℕ} (hHead : FitsBytesHead w ℓ byteCap) (body : List (BitVec 8)) (hb : body.length ≤ byteCap + 8) :
    ValFitsW w (aEnc ℓ Pt) (.opt signalParsedT) ((atomicPureOps ℓ Pt).eval .signalMsgParse body) ∧
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .signalMsgParse body + 1)) ∧
    Wd.f (.inl (.inl (.inl (.inl .signalMsgParse)))) body ≤
      1377 * (ℓ / 32) + 1377 * (2 * (body.length / 32)) + 60000 := by
  have hcost : (atomicPureOps ℓ Pt).cost .signalMsgParse = ℓ / 32 + 18 := rfl
  have hioEq : (atomicPureOps ℓ Pt).ioW .signalMsgParse body = ((body.length + 31) / 32 + 1) +
        (ReductionDsl.Ty.opt signalParsedT).io ((atomicPureOps ℓ Pt).eval .signalMsgParse body) :=
    rfl
  have hcsz : compSz ℓ Pt w .signalMsgParse body = (atomicPureOps ℓ Pt).ioW .signalMsgParse body := rfl
  cases hres : (atomicPureOps ℓ Pt).eval .signalMsgParse body with
  | none =>
    have hio : (atomicPureOps ℓ Pt).ioW .signalMsgParse body = (body.length + 31) / 32 + 2 := by
      rw [hioEq, hres]; rfl
    refine ⟨trivial, ?_, ?_⟩
    · rw [hio]; exact fitsBytesHead_io hHead (by omega)
    · have h := qb.ok_pure .signalMsgParse body
      rw [hcost, hcsz, hio] at h
      exact h.trans (by omega)
  | some parsed =>
    rcases parsed with ⟨⟨v, rk, cnt, pn⟩, ct, pq, addr?⟩
    have hsum := signalMsgParse_eval_sum_le ℓ Pt body hres
    have hvf : ValFitsW w (aEnc ℓ Pt) (.opt signalParsedT) (some ((v, rk, cnt, pn), ct, pq, addr?)) := by
      refine ⟨⟨valFitsW_u8 hw v, valFitsW_pk hw rk, valFitsW_u32 hw cnt, valFitsW_u32 hw pn⟩,
        valFitsW_bytes 32 ct (fitsBytesHead_bytes hw hHead (by omega)),
        valFitsW_bytes 32 pq (fitsBytesHead_bytes hw hHead (by omega)), ?_⟩
      cases addr? with
      | none => trivial
      | some a =>
        dsimp only [optBytesLen] at hsum
        exact valFitsW_bytes 32 a (fitsBytesHead_bytes hw hHead (by omega))
    have haio : (ReductionDsl.Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io addr? ≤
        (optBytesLen addr? + 31) / 32 + 2 := by
      cases addr? with
      | none =>
        have : (ReductionDsl.Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io none = 1 := rfl
        rw [this]; dsimp only [optBytesLen]; omega
      | some a =>
        have : (ReductionDsl.Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io (some a) = 1 + ((a.length + 31) / 32 + 1) := rfl
        rw [this]; dsimp only [optBytesLen]; omega
    have hout : (ReductionDsl.Ty.opt (signalParsedT (ℓ := ℓ) (Pt := Pt))).io
        (some ((v, rk, cnt, pn), ct, pq, addr?)) =
        1 + (1 + (1 + (1 + (1 + 2 + (1 + 1 + 1)) + 1) + 0)) → True := fun _ => trivial
    have hout' : (ReductionDsl.Ty.opt (signalParsedT (ℓ := ℓ) (Pt := Pt))).io
        (some ((v, rk, cnt, pn), ct, pq, addr?)) =
        1 + (1 + (1 + 1 + (1 + 2 + (1 + 1 + 1))) + (1 + ((ct.length + 31) / 32 + 1) +
            (1 + ((pq.length + 31) / 32 + 1) + (ReductionDsl.Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io addr?))) := rfl
    have hio : (atomicPureOps ℓ Pt).ioW .signalMsgParse body ≤ 2 * (body.length / 32) + 24 := by
      rw [hioEq, hres, hout']
      omega
    refine ⟨hvf, fitsBytesHead_io hHead (by omega), ?_⟩
    have h := qb.ok_pure .signalMsgParse body
    rw [hcost, hcsz] at h
    exact h.trans (by omega)

/-- Fast helper: lift any pure zero-work projection `e` (`LiftQFree`, no `op` nodes). -/
theorem liftReE_proj {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (P : Env Γ → Prop) (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ a)
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    (hf : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) e ρ)
    (hwk : ∀ ρ, P ρ → exprWork (fun o x => Wd.f (.inl (.inl o)) x) e ρ = 0) :
    SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0 e) (fun ρ y => y = e.eval ρ) 0 :=
  liftReE_of_qFree (hw0 := hw0) e hq hf (fun _ _ _ => rfl) (fun ρ hp _ => by rw [hwk ρ hp])

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
/-- Exact `signalMsgParse` I/O word upper bound using `signalMsgParse_eval_sum_le`. -/
private theorem signalMsgParse_ioW_le (body : List (BitVec 8)) :
    (atomicPureOps ℓ Pt).ioW .signalMsgParse body ≤ 2 * (body.length / 32) + 24 := by
  have hioEq : (atomicPureOps ℓ Pt).ioW .signalMsgParse body = ((body.length + 31) / 32 + 1) +
        (ReductionDsl.Ty.opt signalParsedT).io ((atomicPureOps ℓ Pt).eval .signalMsgParse body) := rfl
  cases hres : (atomicPureOps ℓ Pt).eval .signalMsgParse body with
  | none =>
    rw [hioEq, hres]
    change ((body.length + 31) / 32 + 1) + 1 ≤ _
    omega
  | some parsed =>
    rcases parsed with ⟨⟨v, rk, cnt, pn⟩, ct, pq, addr?⟩
    have hsum := signalMsgParse_eval_sum_le ℓ Pt body hres
    have haio : (ReductionDsl.Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io addr? ≤
        (optBytesLen addr? + 31) / 32 + 2 := by
      cases addr? with
      | none =>
        have : (ReductionDsl.Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io none = 1 := rfl
        rw [this]; dsimp only [optBytesLen]; omega
      | some a =>
        have : (ReductionDsl.Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io (some a) = 1 + ((a.length + 31) / 32 + 1) := rfl
        rw [this]; dsimp only [optBytesLen]; omega
    have hout : (ReductionDsl.Ty.opt (signalParsedT (ℓ := ℓ) (Pt := Pt))).io
        (some ((v, rk, cnt, pn), ct, pq, addr?)) =
        1 + (1 + (1 + 1 + (1 + 2 + (1 + 1 + 1))) + (1 + ((ct.length + 31) / 32 + 1) +
            (1 + ((pq.length + 31) / 32 + 1) + (ReductionDsl.Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io addr?))) := rfl
    rw [hioEq, hres, hout]
    omega

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem signalMsgParse_cost_io_le {serB : ℕ} (body : List (BitVec 8)) (hb : body.length ≤ serB + 8) :
    1377 * (atomicPureOps ℓ Pt).cost .signalMsgParse + 1377 * compSz ℓ Pt w .signalMsgParse body ≤
      1377 * (ℓ / 32) + 1377 * (2 * (serB / 32)) + 66000 := by
  have hioLe := signalMsgParse_ioW_le (ℓ := ℓ) (Pt := Pt) body
  have hcost : (atomicPureOps ℓ Pt).cost .signalMsgParse = ℓ / 32 + 18 := rfl
  have hcsz : compSz ℓ Pt w .signalMsgParse body = (atomicPureOps ℓ Pt).ioW .signalMsgParse body := rfl
  rw [hcost, hcsz]
  set io := (atomicPureOps ℓ Pt).ioW .signalMsgParse body
  omega

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem signalMsgParse_match_sum_le (body : List (BitVec 8)) :
    match AtomicPureOp.eval ℓ Pt .signalMsgParse body with
    | none => True
    | some p => p.2.1.length + p.2.2.1.length + optBytesLen p.2.2.2 ≤ body.length := by
  cases hres : AtomicPureOp.eval ℓ Pt .signalMsgParse body with
  | none => trivial
  | some p => exact signalMsgParse_eval_sum_le ℓ Pt body hres

/-- `lPubOfExpr cV` (zero oracle queries, `signalMsgParse` bound via additive conservation). -/
theorem lPubOfExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd)
    {P : Env Γ → Prop} {cV : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ wireSaltCtT}
    {Qc : Env Γ → wireSaltCtT.denote → Prop} {Bc serB : ℕ} (hc : SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0 cV) Qc Bc)
    (hser : ∀ ρ c, P ρ → Qc ρ c → c.1.1.length ≤ serB) (hHead : FitsBytesHead w ℓ serB) :
    SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0 (lPubOfExpr ℓ Pt C Dh encPt encT lam cV))
      (fun _ y => match y with
        | none => True
        | some pub => pub.2.1.length + optBytesLen pub.2.2.2 ≤ serB + 8)
      (Bc + (1377 * (ℓ / 32) + 1377 * (4 * (serB / 32)) + 110000)) := by
  let P' : Env (wireSaltCtT :: Γ) → Prop := fun ρ' => P (envTl ρ') ∧ Qc (envTl ρ') (envHd ρ')
  have htake8 : (List.replicate 8 (0#8 : BitVec 8)).take 8 = List.replicate 8 0#8 := by decide
  have hlit : SessOK w (aEnc ℓ Pt) A Wd P' (lRE I hw0
        (opPure ℓ Pt C Dh encPt encT lam (.bytesLit 8 (List.replicate 8 0#8)) .unit))
      (fun _ bs => bs = List.replicate 8 0#8) 28000 :=
    (liftReE_opPure_ok (A := A) (Q := fun _ bs => bs = List.replicate 8 0#8) (Bo := 28000)
      (.bytesLit 8 (List.replicate 8 0#8)) qb (liftReE_unit (hw0 := hw0) P')
      fun _ _ _ _ _ => by
        have hio : (atomicPureOps ℓ Pt).ioW (.bytesLit 8 (List.replicate 8 0#8)) () = 3 := by
          change 1 + ((List.length (List.replicate 8 (0#8 : BitVec 8)) + 31) / 32 + 1) = 3
          rw [List.length_replicate]
        have hcost : (atomicPureOps ℓ Pt).cost (.bytesLit 8 (List.replicate 8 0#8)) = 16 := rfl
        have hs : compSz ℓ Pt w (.bytesLit 8 (List.replicate 8 0#8)) () = 3 := hio
        have hbl : (AtomicPureOp.eval ℓ Pt (.bytesLit 8 (List.replicate 8 0#8)) ()).length = 8 :=
          List.length_replicate
        refine ⟨valFitsW_bytes 8 _ (fits_const_le hw (by rw [hbl]; norm_num)), ?_, ?_, rfl⟩
        · rw [hio]; exact fits_opFitsK_mul hw (by norm_num)
        · rw [hcost, hs]; omega) <~ (by omega)
  have hserE := liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P' (.fst (.fst (.var .zero))) rfl
    (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork])
  have happ : SessOK w (aEnc ℓ Pt) A Wd P' (lRE I hw0 (opPure ℓ Pt C Dh encPt encT lam .bytesAppend8
          (.pair (.fst (.fst (.var .zero)))
            (opPure ℓ Pt C Dh encPt encT lam (.bytesLit 8 (List.replicate 8 0#8)) .unit))))
      (fun _ body => body.length ≤ serB + 8)
      (1377 * (2 * (serB / 32)) + 44000) :=
    (liftReE_opPure_ok (A := A) (Q := fun _ body => body.length ≤ serB + 8)
      (Bo := 1377 * (2 * (serB / 32)) + 16000) .bytesAppend8 qb
      (liftReE_pair (hw0 := hw0) hserE hlit)
      fun ρ' p hp hq _ => by
        rcases p with ⟨s, rep⟩
        have hs' : s = (envHd ρ').1.1 := by rcases ρ' with _ | ⟨_, _⟩; exact hq.1
        have hr' : rep = List.replicate 8 0#8 := hq.2
        have hsl : s.length ≤ serB := by rw [hs']; exact hser _ _ hp.1 hp.2
        have hlen : (s ++ rep.take 8).length = s.length + 8 := by
          rw [hr', htake8, List.length_append, List.length_replicate]
        have hio : (atomicPureOps ℓ Pt).ioW .bytesAppend8 (s, rep) =
            (1 + ((s.length + 31) / 32 + 1) + ((rep.length + 31) / 32 + 1)) +
              (((s ++ rep.take 8).length + 31) / 32 + 1) := rfl
        have hcost : (atomicPureOps ℓ Pt).cost .bytesAppend8 = 2 := rfl
        have hcsz : compSz ℓ Pt w .bytesAppend8 (s, rep) = (atomicPureOps ℓ Pt).ioW .bytesAppend8 (s, rep) := rfl
        have hrepl : rep.length = 8 := by rw [hr', List.length_replicate]
        have hiob : (atomicPureOps ℓ Pt).ioW .bytesAppend8 (s, rep) ≤ 2 * (serB / 32) + 8 := by
          rw [hio, hlen, hrepl]; omega
        refine ⟨valFitsW_bytes 32 _ (fitsBytesHead_bytes hw hHead (by change (s ++ rep.take 8).length ≤ _; omega)),
          fitsBytesHead_io hHead (by omega),
          by rw [hcost, hcsz]; omega,
          by change (s ++ rep.take 8).length ≤ _; omega⟩) <~ (by omega)
  have hparse : SessOK w (aEnc ℓ Pt) A Wd P' (lRE I hw0 (opPure ℓ Pt C Dh encPt encT lam .signalMsgParse
          (opPure ℓ Pt C Dh encPt encT lam .bytesAppend8 (.pair (.fst (.fst (.var .zero)))
              (opPure ℓ Pt C Dh encPt encT lam (.bytesLit 8 (List.replicate 8 0#8)) .unit)))))
      (fun _ o => match o with
        | none => True
        | some parsed => parsed.2.2.1.length + optBytesLen parsed.2.2.2 ≤ serB + 8)
      (1377 * (ℓ / 32) + 1377 * (4 * (serB / 32)) + 110000) :=
    (liftReE_opPure_ok (A := A)
      (Q := fun _ o => match o with
        | none => True
        | some parsed => parsed.2.2.1.length + optBytesLen parsed.2.2.2 ≤ serB + 8)
      (Bo := 1377 * (ℓ / 32) + 1377 * (2 * (serB / 32)) + 66000)
      .signalMsgParse qb happ fun _ body _ hb _ => by
        have hok := signalMsgParse_ok_le hw qb hHead body hb
        have hmt := signalMsgParse_match_sum_le (ℓ := ℓ) (Pt := Pt) body
        refine ⟨hok.1, hok.2.1, signalMsgParse_cost_io_le body hb, ?_⟩
        revert hmt
        cases AtomicPureOp.eval ℓ Pt .signalMsgParse body with
        | none => intro _; trivial
        | some parsed => intro hsum; omega) <~ (by omega)
  let Qpub : Env Γ → Option (lpubT (ℓ := ℓ) (Pt := Pt)).denote → Prop :=
    fun _ y => match y with
      | none => True
      | some pub => pub.2.1.length + optBytesLen pub.2.2.2 ≤ serB + 8
  unfold lPubOfExpr
  refine (liftReE_letE (hw0 := hw0) (Qb := Qpub) hc ((liftReE_caseOpt (hw0 := hw0)
      (Q := fun (ρ : Env (wireSaltCtT :: Γ)) (y : Option (lpubT (ℓ := ℓ) (Pt := Pt)).denote) => Qpub (envTl ρ) y)
      (Bbody := 0) hparse
      (fun _ x _ h => h)
      ((liftReE_none (hw0 := hw0) _).conseq (fun _ h => h) (fun _ y _ hy => by rw [hy]; trivial) le_rfl)
      ((liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) _ (.some (.pair (.snd (.snd (.snd (.fst (.var .zero)))))
          (.pair (.fst (.snd (.snd (.var .zero))))
            (.pair (.snd (.var (.succ .zero))) (.snd (.snd (.snd (.var .zero))))))))
        rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork])).conseq
        (fun _ h => h)
        (fun ρs y hp hy => by
          rcases ρs with _ | ⟨parsed, _ | ⟨wsc, ρ⟩⟩
          dsimp only [ReductionDsl.Expr.eval, Env.get] at hy
          rw [hy]; exact hp.2) le_rfl)).conseq (fun _ h => h) (fun _ _ _ h => h) (by rw [Nat.add_zero]))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by rw [Nat.add_zero])

/-! ### Simple `ckaOpMacro` certificates (12 of 16) -/

theorem ckaInitAExpr_ok (hw : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) (P : Env [BV256, .prod IdKey IdKey] → Prop) :
    SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0 (ckaInitAExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True) (qb.qPtBase + qb.qPtDh) :=
  (ckaInitAExpr_sessOK (ptCap := 768) (fits_const_le hw (by norm_num)) (qb.ok_ptBase ())
    (fun p _ => hPt p) (fun k p _ => qb.ok_ptDh (k, p)) (fun _ _ q _ _ => hPt q)).conseq
    (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl

theorem ckaInitBExpr_ok (P : Env [BV256, .prod IdKey IdKey] → Prop) : SessOK w (aEnc ℓ Pt) A Wd P
      (lRE I hw0 (ckaInitBExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True) 0 :=
  ckaInitBExpr_sessOK.conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl

theorem ckaSendExpr_ok (hw : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd)
    (P : Env [.prod ckaStT BV256, .prod IdKey IdKey] → Prop) : SessOK w (aEnc ℓ Pt) A Wd P
      (lRE I hw0 (ckaSendExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True) (max (qb.qPtBase + 2 * qb.qPtDh) (2 * qb.qPtBase + qb.qPtDh)) :=
  (ckaSendExpr_sessOK (ptCap := 768) (fits_const_le hw (by norm_num)) (qb.ok_ptBase ())
    (fun p _ => hPt p) (fun k p _ => qb.ok_ptDh (k, p)) (fun _ _ q _ _ => hPt q)).conseq
    (fun ρ _ => by cases (envHd ρ).1 with | inl p => exact hPt p | inr _ => trivial)
    (fun _ _ _ _ => trivial) (by omega)

theorem ckaRecvExpr_ok (hw : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd)
    (P : Env [.prod ckaStT PtT, .prod IdKey IdKey] → Prop) : SessOK w (aEnc ℓ Pt) A Wd P
      (lRE I hw0 (ckaRecvExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True) (max qb.qPtBase qb.qPtDh) :=
  (ckaRecvExpr_sessOK (ptCap := 768) (fits_const_le hw (by norm_num)) (qb.ok_ptBase ())
    (fun p _ => hPt p) (fun k p _ => qb.ok_ptDh (k, p)) (fun _ _ q _ _ => hPt q)).conseq
    (fun ρ _ => hPt (envHd ρ).2) (fun _ _ _ _ => trivial) le_rfl

theorem prngInitExpr_ok (P : Env [BV256, .prod IdKey IdKey] → Prop) : SessOK w (aEnc ℓ Pt) A Wd P
      (lRE I hw0 (prngInitExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True) 0 :=
  prngInitExpr_sessOK.conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl

theorem prngUpExpr_ok (hw : 64 ≤ w) (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd)
    (P : Env [.prod BV256 PtT, .prod IdKey IdKey] → Prop) : SessOK w (aEnc ℓ Pt) A Wd P
      (lRE I hw0 (prngUpExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True) (qb.qExtractPrf + qb.qRootExpand) := by
  unfold prngUpExpr
  exact (liftReE_op_grp (hw0 := hw0) .rootExpandPrg
    (liftReE_op_grp (hw0 := hw0) .extractPrfTag (liftReE_var (hw0 := hw0) P .zero)
      (Bq := qb.qExtractPrf) (fun _ x _ _ _ => qb.ok_extractPrf x)
      (fun _ _ y _ _ _ _ => ⟨valFitsW_bv256 hw y, trivial⟩))
    (Bq := qb.qRootExpand) (fun _ x _ _ _ => qb.ok_rootExpand x)
    (fun _ _ y _ _ _ _ => ⟨⟨valFitsW_bv256 hw y.1, valFitsW_bv256 hw y.2⟩, trivial⟩)) <~T (by omega)

theorem fsInitSendExpr_ok (_hw : 64 ≤ w) (P : Env [BV256, .prod IdKey IdKey] → Prop) : SessOK w (aEnc ℓ Pt) A Wd P
      (lRE I hw0 (fsInitSendExpr ℓ Pt C Dh encPt encT lam))
      (fun _ s => s.2 = 0) 0 :=
  fsInitSendExpr_sessOK.conseq (fun _ _ => trivial) (fun _ _ _ h => by rw [h]) le_rfl

theorem fsInitRecvExpr_ok (_hw : 64 ≤ w) (P : Env [BV256, .prod IdKey IdKey] → Prop) : SessOK w (aEnc ℓ Pt) A Wd P
      (lRE I hw0 (fsInitRecvExpr ℓ Pt C Dh encPt encT lam))
      (fun _ s => s.2.1 = 0 ∧ s.2.2 = []) 0 :=
  fsInitRecvExpr_sessOK.conseq (fun _ _ => trivial) (fun _ _ _ h => by rw [h]; exact ⟨rfl, rfl⟩) le_rfl

theorem lamIExpr_ok (hw : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) (P : Env [.unit, .prod IdKey IdKey] → Prop) :
    SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0 (lamIExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True) qb.qPtLam :=
  (lamIExpr_sessOK (ptCap := 768) (fits_const_le hw (by norm_num)) (qb.ok_ptLam ())
    (fun p _ => hPt p)).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl

theorem eqPtExpr_ok (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd)
    (P : Env [.prod PtT PtT, .prod IdKey IdKey] → Prop) : SessOK w (aEnc ℓ Pt) A Wd P
      (lRE I hw0 (eqPtExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True) qb.qPtEq := by
  unfold eqPtExpr
  exact (liftReE_op_grp (hw0 := hw0) .ptEq (liftReE_var (hw0 := hw0) P .zero)
    (Bq := qb.qPtEq) (fun _ x _ _ _ => qb.ok_ptEq x)
    (fun _ _ _ _ _ _ _ => ⟨trivial, trivial⟩)) <~T (by omega)

theorem defaultEExpr_ok (hw : 64 ≤ w) (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd)
    (P : Env [.unit, .prod IdKey IdKey] → Prop) : SessOK w (aEnc ℓ Pt) A Wd P
      (lRE I hw0 (defaultEExpr ℓ Pt C Dh encPt encT lam))
      (fun _ e => e.1 = 0 ∧ e.2.1.1 = []) 65000 :=
  (defaultEExpr_sessOK hw (bBL := 50000) (bU64 := 7500) (bBV := 7500)
    (by
      have h := qb.ok_pure (.bytesLit 32 []) ()
      have hc : (atomicPureOps ℓ Pt).cost (.bytesLit 32 []) = 32 := rfl
      have hs : compSz ℓ Pt w (.bytesLit 32 []) () = 2 := by
        change 1 + ((List.length ([] : List (BitVec 8)) + 31) / 32 + 1) = 2; rfl
      rw [hc, hs] at h; exact h.trans (by omega))
    (by
      have h := qb.ok_pure (.u64Lit 0#64) ()
      have hc : (atomicPureOps ℓ Pt).cost (.u64Lit 0#64) = 2 := rfl
      have hs : compSz ℓ Pt w (.u64Lit 0#64) () = 2 := rfl
      rw [hc, hs] at h; exact h.trans (by omega))
    (by
      have h := qb.ok_pure (.bv256Lit 0#256) ()
      have hc : (atomicPureOps ℓ Pt).cost (.bv256Lit 0#256) = 2 := rfl
      have hs : compSz ℓ Pt w (.bv256Lit 0#256) () = 2 := rfl
      rw [hc, hs] at h; exact h.trans (by omega))).conseq
    (fun _ _ => trivial) (fun _ _ _ h => by rw [h]; exact ⟨rfl, rfl⟩) (by omega)

/-- `eqEExpr` (`lctEqBody`): **pure**, zero queries, **`min`-gated** (`bytesEq 32 32` is bounded by
`min c1.ser.length c2.ser.length / w`!). -/
theorem eqEExpr_ok (hw : 64 ≤ w) (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd)
    {P : Env [.prod lctT lctT, .prod IdKey IdKey] → Prop} {mB hB : ℕ} (hmin : ∀ ρ, P ρ →
      min (envHd ρ).1.2.1.1.length (envHd ρ).2.2.1.1.length ≤ mB ∧
      (envHd ρ).1.2.1.1.length ≤ hB ∧ (envHd ρ).2.2.1.1.length ≤ hB)
    (hHead : FitsBytesHead w ℓ (2 * hB)) : SessOK w (aEnc ℓ Pt) A Wd P
      (lRE I hw0 (eqEExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True) (1377 * (mB / w) + 120000) := by
  refine liftReE_of_qFree (hw0 := hw0) (eqEExpr ℓ Pt C Dh encPt encT lam) rfl
    (fun ρ hp _ => by
      rcases ρ with _ | ⟨⟨⟨i1, ⟨s1, t1⟩, b1⟩, ⟨i2, ⟨s2, t2⟩, b2⟩⟩, _ | ⟨aux, _⟩⟩
      have hm := hmin _ hp
      dsimp only [envHd] at hm
      have hio64 : (atomicPureOps ℓ Pt).ioW .u64Eq (t1, t2) = 4 := rfl
      have hio256 : (atomicPureOps ℓ Pt).ioW .bv256Eq (b1, b2) = 4 := rfl
      have hioBe : (atomicPureOps ℓ Pt).ioW (.bytesEq 32 32) (s1, s2) ≤
          (s1.length + 31) / 32 + (s2.length + 31) / 32 + 4 := by
        dsimp [atomicPureOps, ReductionDsl.Ops.ioW, ReductionDsl.Ty.io, AtomicSort.io]; omega
      have hs1 : s1.length ≤ hB := hm.2.1
      have hs2 : s2.length ≤ hB := hm.2.2
      dsimp only [eqEExpr, lctEqBody, opPure, exprFitsW, Expr.eval]
      refine ⟨⟨trivial, trivial⟩, ⟨⟨⟨trivial, trivial⟩, trivial,
          fitsBytesHead_io hHead (show (atomicPureOps ℓ Pt).ioW (.bytesEq 32 32) (s1, s2) + 1 ≤ _ from by omega)⟩,
         ⟨⟨⟨trivial, trivial⟩, trivial, by
            change Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .u64Eq (t1, t2) + 1))
            rw [hio64]; exact fits_opFitsK_mul hw (by norm_num)⟩,
          ⟨⟨trivial, trivial⟩, trivial, by
            change Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .bv256Eq (b1, b2) + 1))
            rw [hio256]; exact fits_opFitsK_mul hw (by norm_num)⟩⟩⟩⟩)
    (fun _ _ _ => trivial) (fun ρ hp _ => by
      rcases ρ with _ | ⟨⟨⟨i1, ⟨s1, t1⟩, b1⟩, ⟨i2, ⟨s2, t2⟩, b2⟩⟩, _ | ⟨aux, _⟩⟩
      have hm := hmin _ hp
      dsimp only [envHd] at hm
      have hbe := bytesEq_work_le qb s1 s2
      have hdiv : min s1.length s2.length / w ≤ mB / w := Nat.div_le_div_right hm.1
      have h64 := qb.ok_pure .u64Eq (t1, t2)
      have h256 := qb.ok_pure .bv256Eq (b1, b2)
      have hb64 : Wd.f (.inl (.inl (.inl (.inl .u64Eq)))) (t1, t2) ≤ 10000 := by
        have hc : (atomicPureOps ℓ Pt).cost .u64Eq = 2 := rfl
        have hs : compSz ℓ Pt w .u64Eq (t1, t2) = 4 := rfl
        rw [hc, hs] at h64; exact h64.trans (by omega)
      have hb256 : Wd.f (.inl (.inl (.inl (.inl .bv256Eq)))) (b1, b2) ≤ 10000 := by
        have hc : (atomicPureOps ℓ Pt).cost .bv256Eq = 2 := rfl
        have hs : compSz ℓ Pt w .bv256Eq (b1, b2) = 4 := rfl
        rw [hc, hs] at h256; exact h256.trans (by omega)
      set w1 := Wd.f (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) (s1, s2)
      set w2 := Wd.f (.inl (.inl (.inl (.inl .u64Eq)))) (t1, t2)
      set w3 := Wd.f (.inl (.inl (.inl (.inl .bv256Eq)))) (b1, b2)
      change 0 + ((0 + w1) + ((0 + w2) + (0 + w3))) ≤ _
      omega)

private theorem div_add_div_le' (a b c : ℕ) : a / c + b / c ≤ (a + b) / c := by
  rcases c with _ | c
  · simp
  · rw [Nat.le_div_iff_mul_le (Nat.succ_pos c), Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self a (c + 1)) (Nat.div_mul_le_self b (c + 1))

/-- `eqMExpr`: **pure**, zero queries, **`min`-gated** on both `pq` and `addr?` byte fields! -/
theorem eqMExpr_ok (hw : 64 ≤ w) (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd)
    {P : Env [.prod (.prod lpubT PlainT) (.prod lpubT PlainT), .prod IdKey IdKey] → Prop} {mB hB : ℕ}
    (hmin : ∀ ρ, P ρ →
      let p1 := (envHd ρ).1.1; let p2 := (envHd ρ).2.1
      min p1.2.1.length p2.2.1.length + min (optBytesLen p1.2.2.2) (optBytesLen p2.2.2.2) ≤ mB ∧
      p1.2.1.length ≤ hB ∧ p2.2.1.length ≤ hB ∧
      optBytesLen p1.2.2.2 ≤ hB ∧ optBytesLen p2.2.2.2 ≤ hB)
    (hHead : FitsBytesHead w ℓ (2 * hB)) : SessOK w (aEnc ℓ Pt) A Wd P
      (lRE I hw0 (eqMExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True) (1377 * (3 * (ℓ / 32)) + 1377 * (mB / w) + 230000) := by
  refine liftReE_of_qFree (hw0 := hw0) (eqMExpr ℓ Pt C Dh encPt encT lam) rfl
    (fun ρ hp _ => by
      rcases ρ with _ | ⟨⟨⟨⟨pn1, pq1, s1, a1⟩, pl1⟩, ⟨⟨pn2, pq2, s2, a2⟩, pl2⟩⟩, _ | ⟨aux, _⟩⟩
      have hm := hmin _ hp
      dsimp only [envHd] at hm
      have hio32 : (atomicPureOps ℓ Pt).ioW .u32Eq (pn1, pn2) = 4 := rfl
      have hio256 : (atomicPureOps ℓ Pt).ioW .bv256Eq (s1, s2) = 4 := rfl
      have hioP : (atomicPureOps ℓ Pt).ioW .plainEq (pl1, pl2) ≤ 2 * (ℓ / 32) + 4 := by
        dsimp [atomicPureOps, ReductionDsl.Ops.ioW, ReductionDsl.Ty.io, AtomicSort.io]; omega
      have hioQ : (atomicPureOps ℓ Pt).ioW (.bytesEq 32 32) (pq1, pq2) ≤
          (pq1.length + 31) / 32 + (pq2.length + 31) / 32 + 4 := by
        dsimp [atomicPureOps, ReductionDsl.Ops.ioW, ReductionDsl.Ty.io, AtomicSort.io]; omega
      dsimp only [eqMExpr, optBytesEqExpr, opPure, exprFitsW, Expr.eval]
      refine ⟨⟨⟨trivial, trivial⟩, trivial, by
          change Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .u32Eq (pn1, pn2) + 1))
          rw [hio32]; exact fits_opFitsK_mul hw (by norm_num)⟩,
        ⟨⟨⟨trivial, trivial⟩, trivial,
          fitsBytesHead_io hHead (by
            have h1 : pq1.length ≤ hB := hm.2.1
            have h2 : pq2.length ≤ hB := hm.2.2.1
            change (atomicPureOps ℓ Pt).ioW (.bytesEq 32 32) (pq1, pq2) + 1 ≤ _
            omega)⟩,
         ⟨⟨⟨trivial, trivial⟩, trivial, by
            change Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .bv256Eq (s1, s2) + 1))
            rw [hio256]; exact fits_opFitsK_mul hw (by norm_num)⟩,
          ⟨⟨trivial, ?_⟩, ⟨⟨trivial, trivial⟩, trivial,
            fitsBytesHead_io hHead (show (atomicPureOps ℓ Pt).ioW .plainEq (pl1, pl2) + 1 ≤ _ from by omega)⟩⟩⟩⟩⟩
      cases a1 with
      | none =>
        cases a2 <;> trivial
      | some x1 =>
        cases a2 with
        | none => trivial
        | some x2 =>
          have hioA : (atomicPureOps ℓ Pt).ioW (.bytesEq 32 32) (x1, x2) ≤
              (x1.length + 31) / 32 + (x2.length + 31) / 32 + 4 := by
            dsimp [atomicPureOps, ReductionDsl.Ops.ioW, ReductionDsl.Ty.io, AtomicSort.io]
            omega
          have hx1 : x1.length ≤ hB := hm.2.2.2.1
          have hx2 : x2.length ≤ hB := hm.2.2.2.2
          refine ⟨trivial, ⟨trivial, trivial⟩, trivial, fitsBytesHead_io hHead ?_⟩
          change (atomicPureOps ℓ Pt).ioW (.bytesEq 32 32) (x1, x2) + 1 ≤ _
          omega)
    (fun _ _ _ => trivial) (fun ρ hp _ => by
      rcases ρ with _ | ⟨⟨⟨⟨pn1, pq1, s1, a1⟩, pl1⟩, ⟨⟨pn2, pq2, s2, a2⟩, pl2⟩⟩, _ | ⟨aux, _⟩⟩
      have hm := hmin _ hp
      dsimp only [envHd] at hm
      have h1 := qb.ok_pure .u32Eq (pn1, pn2)
      have hb1 : Wd.f (.inl (.inl (.inl (.inl .u32Eq)))) (pn1, pn2) ≤ 8000 := by
        have hc : (atomicPureOps ℓ Pt).cost .u32Eq = 1 := rfl
        have hs : compSz ℓ Pt w .u32Eq (pn1, pn2) = 4 := rfl
        rw [hc, hs] at h1; exact h1.trans (by omega)
      have h2 := bytesEq_work_le qb pq1 pq2
      have h3 := qb.ok_pure .bv256Eq (s1, s2)
      have hb3 : Wd.f (.inl (.inl (.inl (.inl .bv256Eq)))) (s1, s2) ≤ 10000 := by
        have hc : (atomicPureOps ℓ Pt).cost .bv256Eq = 2 := rfl
        have hs : compSz ℓ Pt w .bv256Eq (s1, s2) = 4 := rfl
        rw [hc, hs] at h3; exact h3.trans (by omega)
      have h4 := qb.ok_pure .plainEq (pl1, pl2)
      have hb4 : Wd.f (.inl (.inl (.inl (.inl .plainEq)))) (pl1, pl2) ≤ 1377 * (3 * (ℓ / 32)) + 10000 := by
        have hc : (atomicPureOps ℓ Pt).cost .plainEq = ℓ / 32 + 2 := rfl
        have hs : compSz ℓ Pt w .plainEq (pl1, pl2) = 1 + (ℓ / 32 + 1) + (ℓ / 32 + 1) + 1 := rfl
        rw [hc, hs] at h4; exact h4.trans (by omega)
      set w1 := Wd.f (.inl (.inl (.inl (.inl .u32Eq)))) (pn1, pn2)
      set w2 := Wd.f (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) (pq1, pq2)
      set w3 := Wd.f (.inl (.inl (.inl (.inl .bv256Eq)))) (s1, s2)
      set w4 := Wd.f (.inl (.inl (.inl (.inl .plainEq)))) (pl1, pl2)
      have hmin0 : min pq1.length pq2.length + min (optBytesLen a1) (optBytesLen a2) ≤ mB := hm.1
      cases a1 with
      | none =>
        have hdiv : min pq1.length pq2.length / w ≤ mB / w :=
          Nat.div_le_div_right (by dsimp only [optBytesLen] at hmin0; omega)
        have hbw : w2 ≤ 1377 * (mB / w) + 90000 := h2.trans (by omega)
        cases a2 <;> (
          dsimp only [eqMExpr, optBytesEqExpr, opPure, exprWork, Expr.eval]
          exact (by change (0 + 0) + w1 + ((0 + 0) + w2 + ((0 + 0) + w3 + ((0 + 0) + ((0 + 0) + w4)))) ≤ _; omega))
      | some x1 =>
        cases a2 with
        | none =>
          have hdiv : min pq1.length pq2.length / w ≤ mB / w :=
            Nat.div_le_div_right (by dsimp only [optBytesLen] at hmin0; omega)
          have hbw : w2 ≤ 1377 * (mB / w) + 90000 := h2.trans (by omega)
          dsimp only [eqMExpr, optBytesEqExpr, opPure, exprWork, Expr.eval]
          exact (by change (0 + 0) + w1 + ((0 + 0) + w2 + ((0 + 0) + w3 + ((0 + 0) + ((0 + 0) + w4)))) ≤ _; omega)
        | some x2 =>
          have h5 := bytesEq_work_le qb x1 x2
          set w5 := Wd.f (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) (x1, x2)
          have hsummin : min pq1.length pq2.length + min x1.length x2.length ≤ mB := hmin0
          have hsumdiv : min pq1.length pq2.length / w + min x1.length x2.length / w ≤ mB / w :=
            (div_add_div_le' _ _ w).trans (Nat.div_le_div_right hsummin)
          have h2' : w2 ≤ 1377 * (min pq1.length pq2.length / w) + 90000 := h2
          have h5' : w5 ≤ 1377 * (min x1.length x2.length / w) + 90000 := h5
          have hbw : w2 + w5 ≤ 1377 * (mB / w) + 180000 := by
            calc w2 + w5
                ≤ (1377 * (min pq1.length pq2.length / w) + 90000) +
                  (1377 * (min x1.length x2.length / w) + 90000) := Nat.add_le_add h2' h5'
              _ = 1377 * (min pq1.length pq2.length / w + min x1.length x2.length / w) + 180000 :=
                  by ring
              _ ≤ 1377 * (mB / w) + 180000 := Nat.add_le_add_right (Nat.mul_le_mul_left 1377 hsumdiv) _
          change (0 + 0) + w1 + ((0 + 0) + w2 + ((0 + 0) + w3 + ((0 + (0 + ((0 + 0) + w5))) + ((0 + 0) + w4)))) ≤ _
          omega)

/-! ### Exact helpers for `aeadEncExpr`, `fsSendExpr`, `aeadDecExpr`, and `fsRecvExpr` -/

/-- Pointwise environment pinning for `SessOK`: fixes `ρ₀` satisfying `P ρ₀` so inner bounds
may depend linearly on `ρ₀` (used to eliminate protobuf double counting in `aeadDecExpr`). -/
theorem sessOK_envPointwise {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : ∀ ρ₀, P ρ₀ → SessOK w (aEnc ℓ Pt) A Wd (fun ρ => ρ = ρ₀ ∧ P ρ) c Q B) :
    SessOK w (aEnc ℓ Pt) A Wd P c Q B where
  fits ρ hp hρ := (h ρ hp).fits ρ ⟨rfl, hp⟩ hρ
  post ρ hp hρ := (h ρ hp).post ρ ⟨rfl, hp⟩ hρ
  dyn ρ hp hρ := (h ρ hp).dyn ρ ⟨rfl, hp⟩ hρ

private theorem bits_le_succ' (n : ℕ) : bits n ≤ n + 1 := by
  dsimp only [bits]
  by_cases hn : n = 0
  · subst hn; simp
  · have hlt : Nat.log 2 n < n := by
      have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn
      have hlin : Nat.log 2 n < 2 ^ Nat.log 2 n := Nat.lt_two_pow_self
      omega
    omega

private theorem bits_lt_pow60 {n : ℕ} (hn : n < 2 ^ 60) : bits n ≤ 60 := by
  dsimp only [bits]
  by_cases h0 : n = 0
  · subst h0; simp
  · have hlt : Nat.log 2 n < 60 := Nat.log_lt_of_lt_pow h0 hn
    omega

theorem qb_u32OfNat_le (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) {n : ℕ}
    (hn : n < 2 ^ 60) : Wd.f (.inl (.inl (.inl (.inl .u32OfNat)))) n ≤ 5000 := by
  have h := qb.ok_pure .u32OfNat n
  have hbt : bits n ≤ 60 := bits_lt_pow60 hn
  have hc : (atomicPureOps ℓ Pt).cost .u32OfNat = 1 := rfl
  have hs : compSz ℓ Pt w .u32OfNat n = bits n / 256 + 2 := rfl
  rw [hc, hs] at h; exact h.trans (by omega)

theorem qb_signalMsgParse_le (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) {serB : ℕ}
    (ser : List (BitVec 8)) (hser : ser.length ≤ serB) :
    Wd.f (.inl (.inl (.inl (.inl .signalMsgParse)))) (ser ++ List.replicate 8 0#8) ≤
      1377 * (ℓ / 32) + 1377 * (2 * (serB / 32)) + 66000 := by
  have hlen : (ser ++ List.replicate 8 0#8).length ≤ serB + 8 := by
    rw [List.length_append, List.length_replicate]; omega
  exact (qb.ok_pure .signalMsgParse _).trans (signalMsgParse_cost_io_le _ hlen)

private theorem qb_bytesLen_le (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) {capRaw : ℕ}
    (raw : List (BitVec 8)) (hr : raw.length ≤ capRaw) :
    Wd.f (.inl (.inl (.inl (.inl (.bytesLen 32))))) raw ≤
      1377 * (capRaw / 32) + 1377 * (capRaw / 256) + 20000 := by
  have h := qb.ok_pure (.bytesLen 32) raw
  have hbl : bits raw.length ≤ raw.length + 1 := bits_le_succ' raw.length
  have hc : (atomicPureOps ℓ Pt).cost (.bytesLen 32) = 8 := rfl
  have hs : compSz ℓ Pt w (.bytesLen 32) raw =
      ((raw.length + 31) / 32 + 1) + (bits raw.length / 256 + 1) := rfl
  rw [hc, hs] at h; exact h.trans (by omega)

private theorem qb_bytesTake_le (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) {capRaw : ℕ}
    (n : ℕ) (raw : List (BitVec 8)) (hn : n ≤ capRaw) (hr : raw.length ≤ capRaw) :
    Wd.f (.inl (.inl (.inl (.inl (.bytesTake 32))))) (n, raw) ≤
      1377 * (2 * (capRaw / 32)) + 1377 * (capRaw / 256) + 60000 := by
  have h := qb.ok_pure (.bytesTake 32) (n, raw)
  have hbt : bits n ≤ n + 1 := bits_le_succ' n
  have htlen : (raw.take n).length ≤ capRaw := (List.length_take_le' n raw).trans hr
  have hc : (atomicPureOps ℓ Pt).cost (.bytesTake 32) = 33 := rfl
  have hs : compSz ℓ Pt w (.bytesTake 32) (n, raw) =
      (1 + (bits n / 256 + 1) + ((raw.length + 31) / 32 + 1)) +
        (((raw.take n).length + 31) / 32 + 1) := rfl
  rw [hc, hs] at h; exact h.trans (by omega)

private theorem qb_bytesDrop_le (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) {capRaw : ℕ}
    (n : ℕ) (raw : List (BitVec 8)) (hne : n = raw.length - 8) (hr : raw.length ≤ capRaw) :
    Wd.f (.inl (.inl (.inl (.inl (.bytesDrop 32))))) (n, raw) ≤
      1377 * (capRaw / 32) + 1377 * (capRaw / 256) + 60000 := by
  have h := qb.ok_pure (.bytesDrop 32) (n, raw)
  have hn : n ≤ capRaw := by rw [hne]; exact (Nat.sub_le _ _).trans hr
  have hbt : bits n ≤ n + 1 := bits_le_succ' n
  have hdlen : (raw.drop n).length ≤ 8 := by rw [List.length_drop, hne]; omega
  have hc : (atomicPureOps ℓ Pt).cost (.bytesDrop 32) = 33 := rfl
  have hs : compSz ℓ Pt w (.bytesDrop 32) (n, raw) =
      (1 + (bits n / 256 + 1) + ((raw.length + 31) / 32 + 1)) +
        (((raw.drop n).length + 31) / 32 + 1) := rfl
  rw [hc, hs] at h; exact h.trans (by omega)

private theorem qb_bytesTakeK8_le (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd)
    (bs : List (BitVec 8)) (hbs : bs.length ≤ 8) :
    Wd.f (.inl (.inl (.inl (.inl (.bytesTakeK 32 8))))) bs ≤ 62000 := by
  have h := qb.ok_pure (.bytesTakeK 32 8) bs
  have htlen : (bs.take 8).length ≤ 8 := List.length_take_le 8 bs
  have hc : (atomicPureOps ℓ Pt).cost (.bytesTakeK 32 8) = 40 := rfl
  have hs : compSz ℓ Pt w (.bytesTakeK 32 8) bs =
      ((bs.length + 31) / 32 + 1) + (((bs.take 8).length + 31) / 32 + 1) := rfl
  rw [hc, hs] at h; exact h.trans (by omega)

private theorem qb_bytesToU64Le_le (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd)
    (bs : List (BitVec 8)) (hbs : bs.length ≤ 8) :
    Wd.f (.inl (.inl (.inl (.inl .bytesToU64Le)))) bs ≤ 17000 := by
  have h := qb.ok_pure .bytesToU64Le bs
  have hc : (atomicPureOps ℓ Pt).cost .bytesToU64Le = 8 := rfl
  have hs : compSz ℓ Pt w .bytesToU64Le bs = ((bs.length + 31) / 32 + 1) + 1 := rfl
  rw [hc, hs] at h; exact h.trans (by omega)

/-- Joint `aeadDecExpr` conservation bound (`verifyMac + bytesEq pq + optBytesEq ad + aes256CbcDec`)
shared by `aeadDecExpr_ok` and `OuterDFPrngOpsRecv.fsRecvExpr_ok`. -/
theorem qb_aeadDec_joint_le (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) {serB : ℕ}
    (ser : List (BitVec 8)) (tag : BitVec 64)
    (ct pqP : List (BitVec 8)) (adP? : Option (List (BitVec 8)))
    (pqPub : List (BitVec 8)) (adPub? : Option (List (BitVec 8)))
    (idS idR : IdentityKey) (macKey encKey : BitVec 256) (iv : BitVec 128)
    (hser : ser.length ≤ serB)
    (hsum : ct.length + pqP.length + optBytesLen adP? ≤ ser.length + 8) :
    Wd.q (.inl ⟨.inl (.inl (.inl (.inr (.inr .signalMsgVerifyMac)))), rfl⟩)
        (ser ++ toLEBytes 8 tag, (adP?, (idS, (idR, macKey)))) +
      Wd.f (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) (pqP, pqPub) +
      (Option.elim adP? 0 fun a => Option.elim adPub? 0 fun b =>
        Wd.f (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) (a, b)) +
      Wd.q (.inl ⟨.inl (.inl (.inl (.inr (.inr .aes256CbcDec)))), rfl⟩) (encKey, (iv, ct)) ≤
    1377 * ((serB + 8) / w) + (qb.qMacSlope + max qb.qMacSlope qb.qAesDecSlope) * (serB + 8) +
      qb.qMacBase + qb.qAesDecBase + 180000 := by
  have hMac := qb.ok_mac (ser ++ toLEBytes 8 tag) adP? idS idR macKey
  have hwireLen : (ser ++ toLEBytes 8 tag).length = ser.length + 8 := by
    rw [List.length_append, toLEBytes8_length]
  rw [hwireLen] at hMac
  have hPq : Wd.f (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) (pqP, pqPub) ≤
      1377 * (pqP.length / w) + 90000 :=
    (bytesEq_work_le qb pqP pqPub).trans (by
      have := Nat.div_le_div_right (c := w) (Nat.min_le_left pqP.length pqPub.length); omega)
  have hAd : (Option.elim adP? 0 fun a => Option.elim adPub? 0 fun b =>
      Wd.f (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) (a, b)) ≤
      1377 * (optBytesLen adP? / w) + 90000 := by
    cases adP? with
    | none => exact Nat.zero_le _
    | some a =>
      cases adPub? with
      | none => exact Nat.zero_le _
      | some b =>
        exact (bytesEq_work_le qb a b).trans (by
          have := Nat.div_le_div_right (c := w) (Nat.min_le_left a.length b.length)
          change _ ≤ 1377 * (a.length / w) + 90000; omega)
  have hDec := qb.ok_aesDec encKey iv ct
  have hdivSum : pqP.length / w + optBytesLen adP? / w ≤ (serB + 8) / w :=
    (div_add_div_le' pqP.length (optBytesLen adP?) w).trans (Nat.div_le_div_right (by omega))
  have hSlopeSum : qb.qMacSlope * (ser.length + 8 + optBytesLen adP?) + qb.qAesDecSlope * ct.length ≤
      (qb.qMacSlope + max qb.qMacSlope qb.qAesDecSlope) * (serB + 8) := by
    have h1 : qb.qMacSlope * (ser.length + 8 + optBytesLen adP?) =
        qb.qMacSlope * (ser.length + 8) + qb.qMacSlope * optBytesLen adP? := by ring
    have h2 : qb.qMacSlope * (ser.length + 8) ≤ qb.qMacSlope * (serB + 8) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : qb.qMacSlope * optBytesLen adP? ≤ max qb.qMacSlope qb.qAesDecSlope * optBytesLen adP? :=
      Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
    have h4 : qb.qAesDecSlope * ct.length ≤ max qb.qMacSlope qb.qAesDecSlope * ct.length :=
      Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
    have h5 : max qb.qMacSlope qb.qAesDecSlope * optBytesLen adP? +
        max qb.qMacSlope qb.qAesDecSlope * ct.length =
        max qb.qMacSlope qb.qAesDecSlope * (optBytesLen adP? + ct.length) := by ring
    have h6 : max qb.qMacSlope qb.qAesDecSlope * (optBytesLen adP? + ct.length) ≤
        max qb.qMacSlope qb.qAesDecSlope * (serB + 8) :=
      Nat.mul_le_mul_left _ (by omega)
    have h7 : (qb.qMacSlope + max qb.qMacSlope qb.qAesDecSlope) * (serB + 8) =
        qb.qMacSlope * (serB + 8) + max qb.qMacSlope qb.qAesDecSlope * (serB + 8) := by ring
    omega
  omega

/-- Length-exact `foldrB` rule for non-`qFree` expressions (`liftReE`): preserves the exact step
count `n = min Kc v.length` via `Len ρ v` (`v.length ≤ capL ρ`), needed for `skipFold1` in
`fsRecvExpr` to prove `∀ p ∈ rs'.skippedKeys, p.1 < 2 ^ 60`. -/
theorem liftReE_foldrB_notQFree_len {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (Kc : ℕ) {el : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.list a)}
    {ez : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ u}
    {f : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a :: u :: Γ) u}
    {lenCap : Env Γ → ℕ} {ElemOK : Env Γ → a.denote → Prop} {Inv : Env Γ → ℕ → u.denote → Prop} {Bl Bz Bf : ℕ}
    (hnq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam (.foldrB Kc el ez f)) = false)
    (hKc : Fits w Kc) (hKc1 : ∀ j, j ≤ Kc → Fits w j) (hl : SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0 el)
      (fun ρ (v : List a.denote) =>
        v.length ≤ lenCap ρ ∧ ∀ x ∈ v.take Kc, ElemOK ρ x) Bl)
    (hz : SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0 ez) (fun ρ v => Inv ρ 0 v) Bz) (hf : ∀ j < Kc,
      SessOK w (aEnc ℓ Pt) A Wd
        (fun ρ' => P (envTl (envTl ρ')) ∧ ElemOK (envTl (envTl ρ')) (envHd ρ') ∧
          Inv (envTl (envTl ρ')) j (envHd (envTl ρ')))
        (lRE I hw0 f)
        (fun ρ' y => Inv (envTl (envTl ρ')) (j + 1) y) Bf) :
    SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0 (.foldrB Kc el ez f))
      (fun ρ y => ∃ n, n ≤ Kc ∧ n ≤ lenCap ρ ∧ Inv ρ n y) (Bl + (Bz + Kc * Bf)) :=
  OuterDFPrngLiftE.liftReE_foldrB_notQFree_len (hw0 := hw0) Kc hnq hKc hKc1
    (hl.conseq (fun _ h => h) (fun _ _ _ h => ⟨(Nat.min_le_right _ _).trans h.1, h.2⟩) le_rfl)
    hz hf

/-! ### `aeadEncExpr`, `fsSendExpr`, and `aeadDecExpr` (delegated to `Fig8CkaOpLift`/`Fig8CkaFsRecvLift`) -/

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem optPtPred_true (x : Option Pt) : Fig8CkaOpLift.optPtPred (fun _ => True) x := by
  cases x <;> trivial

/-- `aeadEncExpr` (`deriveMsgKeys`, `aes256CbcEnc`, optional `ptEncPk`, `signalMsgEncode`, pure
slice suffix): outputs `wireSaltCtT` `((ser, tag), saltBv)` with **`ser.length ≤ capRaw`**. -/
theorem aeadEncExpr_ok (hw : 64 ≤ w) (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd)
    {capEnc capRaw pqB addrB : ℕ} (pa : PrimAnsOk C K Dh encPt encT decT lam I hw0 A capEnc capRaw)
    {P : Env [.prod BV256 (.prod (.prod (.prod .nat fig8HdrT) lpubT) PlainT), .prod IdKey IdKey] → Prop}
    (hi : ∀ ρ, P ρ → (envHd ρ).2.1.1.1 < 2 ^ 60) (hpub : ∀ ρ, P ρ → (envHd ρ).2.1.2.2.1.length ≤ pqB ∧
      optBytesLen (envHd ρ).2.1.2.2.2.2 ≤ addrB)
    (hHead : FitsBytesHead w ℓ (max (capEnc + pqB + addrB) capRaw)) : SessOK w (aEnc ℓ Pt) A Wd P
      (lRE I hw0 (aeadEncExpr ℓ Pt C Dh encPt encT lam))
      (fun _ c => c.1.1.length ≤ capRaw)
      (qb.qDerive + qb.qAesEnc + max 160000 qb.qPtEnc +
        (qb.qSigEncSlope * (capEnc + pqB + addrB) + qb.qSigEncBase) +
        1377 * (6 * (capRaw / 32)) + 260000) :=
  (aeadEncExpr_core hw (PtPre := fun _ => True) (IdxPre := fun n => n < 2 ^ 60)
    (pqCap := pqB) (adCap := addrB) (ctCap := capEnc) (rawCap := capRaw)
    (bSigEnc := qb.qSigEncSlope * (capEnc + pqB + addrB) + qb.qSigEncBase)
    (fitsBytesHead_bytes hw hHead (by omega))
    (fitsBytesHead_bytes hw hHead (by omega))
    (fitsBytesHead_io hHead (by
      have := Nat.min_le_right (w / 256) ((capRaw + 1) / 256); omega))
    (qb_u32Lit0_le qb) (fun x => qb.ok_derive x) (fun x => qb.ok_aesEnc x)
    (fun x ct hy => pa.aesEnc_len x ct hy)
    (qb_pbytesLit32_le qb _ (vecU8_pk_len dummyKey))
    (qb_pkOfPbytes_le qb _ (vecU8_pk_len dummyKey))
    (fun p _ => qb.ok_ptEnc p) (qb_u8Lit_le qb currentVersion)
    (fun n _ hn => qb_u32OfNat_le qb hn)
    (fun hdr ct pq ad? idS idR mk hct hpq had =>
      (qb.ok_sigEnc hdr ct pq ad? idS idR mk).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add hct hpq) had)) _))
    (fun x raw hy => pa.sigEnc_len x raw hy)
    (fun raw hr => qb_bytesLen_le qb raw hr)
    (fun n raw hn hr => qb_bytesTake_le qb n raw hn hr)
    (fun n raw hne hr => qb_bytesDrop_le qb n raw hne hr)
    (fun bs hbs => qb_bytesTakeK8_le qb bs hbs)
    (fun bs hbs => qb_bytesToU64Le_le qb bs hbs)).conseq
    (fun ρ h => ⟨Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (hi ρ h), optPtPred_true _,
      (hpub ρ h).1, (hpub ρ h).2⟩)
    (fun _ _ _ h => h.1)
    (by
      have : 4 * (capRaw / 256) ≤ capRaw / 32 := by omega
      omega)

/-- **`fsSendExpr` (CKAOp `.fsSend`)**: 1× `chainGenExpr` (`2 * qHmac1`) + 1× `aeadEncExpr`.
Outputs `(ss', lct)` with `ss'.2 = ss.2 + 1`, `lct.1 = ss.2 + 1`, and `lct.2.1.1.length ≤ capRaw`.
-/
theorem fsSendExpr_ok (hw : 64 ≤ w) (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd)
    {capEnc capRaw pqB addrB : ℕ} (pa : PrimAnsOk C K Dh encPt encT decT lam I hw0 A capEnc capRaw)
    {P : Env [.prod fsSendStT (.prod fig8HdrT (.prod lpubT PlainT)), .prod IdKey IdKey] → Prop}
    (hidx : ∀ ρ, P ρ → (envHd ρ).1.2 + 1 < 2 ^ 60) (hpub : ∀ ρ, P ρ → (envHd ρ).2.2.1.2.1.length ≤ pqB ∧
      optBytesLen (envHd ρ).2.2.1.2.2.2 ≤ addrB)
    (hHead : FitsBytesHead w ℓ (max (capEnc + pqB + addrB) capRaw)) : SessOK w (aEnc ℓ Pt) A Wd P
      (lRE I hw0 (fsSendExpr ℓ Pt C Dh encPt encT lam))
      (fun ρ res => res.1.2 = (envHd ρ).1.2 + 1 ∧ res.2.1 = (envHd ρ).1.2 + 1 ∧ res.2.2.1.1.length ≤ capRaw)
      ((2 * qb.qHmac1 + 20000) + (qb.qDerive + qb.qAesEnc + max 160000 qb.qPtEnc +
          (qb.qSigEncSlope * (capEnc + pqB + addrB) + qb.qSigEncBase) +
          1377 * (6 * (capRaw / 32)) + 260000)) :=
  (fsSendExpr_core hw (PtPre := fun _ => True) (IdxPre := fun n => n < 2 ^ 60)
    (pqCap := pqB) (adCap := addrB) (ctCap := capEnc) (rawCap := capRaw)
    (bSigEnc := qb.qSigEncSlope * (capEnc + pqB + addrB) + qb.qSigEncBase)
    (fitsBytesHead_bytes hw hHead (by omega))
    (fitsBytesHead_bytes hw hHead (by omega))
    (fitsBytesHead_io hHead (by
      have := Nat.min_le_right (w / 256) ((capRaw + 1) / 256); omega))
    (qb_bytesLit1_le qb _) (qb_bytesLit1_le qb _) (fun k s hs => qb.ok_hmac1 k s hs.le)
    (qb_u32Lit0_le qb) (fun x => qb.ok_derive x) (fun x => qb.ok_aesEnc x)
    (fun x ct hy => pa.aesEnc_len x ct hy)
    (qb_pbytesLit32_le qb _ (vecU8_pk_len dummyKey))
    (qb_pkOfPbytes_le qb _ (vecU8_pk_len dummyKey))
    (fun p _ => qb.ok_ptEnc p) (qb_u8Lit_le qb currentVersion)
    (fun n _ hn => qb_u32OfNat_le qb hn)
    (fun hdr ct pq ad? idS idR mk hct hpq had =>
      (qb.ok_sigEnc hdr ct pq ad? idS idR mk).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add hct hpq) had)) _))
    (fun x raw hy => pa.sigEnc_len x raw hy)
    (fun raw hr => qb_bytesLen_le qb raw hr)
    (fun n raw hn hr => qb_bytesTake_le qb n raw hn hr)
    (fun n raw hne hr => qb_bytesDrop_le qb n raw hne hr)
    (fun bs hbs => qb_bytesTakeK8_le qb bs hbs)
    (fun bs hbs => qb_bytesToU64Le_le qb bs hbs)).conseq
    (fun ρ h => ⟨fits_mono (le_of_lt (hidx ρ h)) (fits_const_le hw (by norm_num)),
      Nat.lt_of_le_of_lt (Nat.le_succ _) (hidx ρ h), optPtPred_true _,
      (hpub ρ h).1, (hpub ρ h).2⟩)
    (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
    (by
      have : 4 * (capRaw / 256) ≤ capRaw / 32 := by omega
      omega)

/-- `aeadDecExpr`: **`sessOK_envPointwise` + `signalMsgParse_eval_sum_le`** pins parsed
`(ct, pq, addr?)` per environment so `verifyMac` (`ser + 8 + addr`) and `aes256CbcDec` (`ct`)
share **`ct.len + pq.len + optBytesLen addr? ≤ ser.len + 8`** without double counting! -/
theorem aeadDecExpr_ok (hw : 64 ≤ w) (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd)
    {P : Env [.prod BV256 (.prod (.prod (.prod .nat fig8HdrT) lpubT) wireSaltCtT), .prod IdKey IdKey] → Prop}
    {serB pubB : ℕ} (hi : ∀ ρ, P ρ → (envHd ρ).2.1.1.1 < 2 ^ 60)
    (hser : ∀ ρ, P ρ → (envHd ρ).2.2.1.1.length ≤ serB) (hpub : ∀ ρ, P ρ → (envHd ρ).2.1.2.2.1.length ≤ pubB ∧
      optBytesLen (envHd ρ).2.1.2.2.2.2 ≤ pubB)
    (hHead : FitsBytesHead w ℓ (2 * max serB pubB + 64)) : SessOK w (aEnc ℓ Pt) A Wd P
      (lRE I hw0 (aeadDecExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True)
      (1377 * (ℓ / 32) + 1377 * (6 * (serB / 32)) + 1377 * ((serB + 8) / w) +
        (qb.qMacSlope + max qb.qMacSlope qb.qAesDecSlope) * (serB + 8) +
        qb.qDerive + max 160000 qb.qPtEnc + qb.qMacBase + qb.qAesDecBase + 400000) :=
  (aeadDecExpr_core hw (PtPre := fun _ => True) (IdxPre := fun i => i < 2 ^ 60)
    (wLen := serB) (pqCap := pubB) (adCap := pubB)
    (fitsBytesHead_plain hw hHead)
    (fitsBytesHead_bytes hw hHead (by omega))
    (fitsBytesHead_io hHead (by omega))
    (fitsBytesHead_io hHead (by omega))
    (fitsBytesHead_io hHead (by omega))
    (fitsBytesHead_io hHead (by omega))
    (fun p => qb_bv256Eq_le qb p) (qb_bytesLit8_le qb)
    (fun ser hs => qb_bytesAppend8_le qb ser (List.replicate 8 0#8) hs (List.length_replicate))
    (fun ser hs => qb_signalMsgParse_le qb ser hs)
    (qb_u32Lit0_le qb) (fun x => qb.ok_derive x) (fun tag => qb_u64LeBytes_le qb tag)
    (fun ser tag hs => qb_bytesAppend8_le qb ser (toLEBytes 8 tag) hs (toLEBytes8_length tag))
    (qb_pbytesLit32_le qb _ (vecU8_pk_len dummyKey))
    (qb_pkOfPbytes_le qb _ (vecU8_pk_len dummyKey))
    (fun p _ => qb.ok_ptEnc p) (qb_u8Lit_le qb currentVersion)
    (fun p => qb_u8Eq_le qb p) (fun p => qb_pkEq_le qb p) (fun p => qb_u32Eq_le qb p)
    (fun i _ hi' => qb_u32OfNat_le qb (Nat.lt_of_le_of_lt (Nat.sub_le i 1) hi'))
    (fun ser tag ct pqP adP? pqPub adPub? idS idR macKey encKey iv hs hsum _ _ =>
      qb_aeadDec_joint_le qb ser tag ct pqP adP? pqPub adPub? idS idR macKey encKey iv hs hsum)).conseq
    (fun ρ h => ⟨hser ρ h, hi ρ h, optPtPred_true _,
      (hpub ρ h).1, (hpub ρ h).2⟩)
    (fun _ _ _ _ => trivial) (by omega)

/-! ### `fsRecvExpr` (macro 10 of 16) + exact `≤ 489 * n` slope witness -/
/-! ### Exact `≤ 489 * n` slope witnesses (`fsRecvExpr_ok` in `OuterDFPrngOpsRecv`) -/

/-- Exact arithmetic check matching the C7C additive-conservation `n`-slope bound:
at `qMacSlope = qAesDecSlope = 873` and `64 ≤ w`, when **`9 * serB ≤ 2 * n`** the entire
wire-length-dependent portion of `fsRecvExpr_ok` is strictly **`≤ 489 * n + 15000`**. -/
theorem fsRecv_n_slope_exact {w serB n : ℕ} (hw : 64 ≤ w) (hser : 9 * serB ≤ 2 * n) :
    1377 * (10 * (serB / 32)) + 1377 * ((serB + 8) / w) + (873 + max 873 873) * (serB + 8) ≤
      489 * n + 15000 := by
  have hd : (serB + 8) / w ≤ (serB + 8) / 64 := Nat.div_le_div_left hw (by norm_num)
  have hmax : max 873 873 = 873 := max_self 873
  rw [hmax]
  omega

end Fig8Macros

/-! ## §5. `PRNG`-specific macro wrappers (`prngSampMacro`, `prngPureAuxBundle.queryMacro`) -/

section PrngMacros

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {hw0 : 0 < w}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt))
    (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0))}

/-- Parametric challenger query weight bundle for `prngTargetIface ℓ Pt`. -/
structure PrngChalBnd (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (hw0 : 0 < w)
    (Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt))
        (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0)))
    where
  qBound : PRNGTag → ℕ
  ok : ∀ g x, Wd.q (.inr (.inr g)) x ≤ qBound g

end PrngMacros

end Computational.Proofs.WordRAM.Session.OuterDFPrngOps
