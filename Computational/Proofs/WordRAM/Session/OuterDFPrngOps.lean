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
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessQuerySer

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
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG PrngG)
open CryptoVerification.LibsignalProtoCodec (WireType decode decodeKey decodeLoop
  decodeVarint decodeVarintAux emptyProtoSignalMessage mergeField mergeBytes mergeUint32
  protoSignalCodec skipBytes skipField skipGroup skipScalar)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits OracleRangeCodec RAMMacros)
open ReductionDsl (AtomicBaseUnif AtomicGroupOp AtomicPureOp AtomicSort AtomicSymOp AtomicUnifBase
  B BV128 BV256 BV512 Comp Env Expr IdKey Iface PK PRNGTag PlainT PtT Ty U32 U64 U8
  UniformSamplerTag Var atomicFig8Ops atomicPureOps atomicSessionOps atomicSig bits ckaStT
  fig8HdrT fig8SmCodecDF fsRecvStT fsSendStT lctT liftRen lpubT prngTargetIface signalParsedT
  wireSaltCtT)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.OuterDFPrngOps

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_bool_length
  encode_prod_length encode_sum_inl encode_sum_inr encode_unit_length)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.Fig8Atomic (aeadDecExpr aeadEncExpr appAux chainGenExpr
  ckaInitAExpr ckaInitBExpr ckaRecvExpr ckaSendExpr defaultEExpr eqEExpr eqMExpr eqPtExpr
  fsInitRecvExpr fsInitSendExpr fsSendExpr idKeyLitExpr lPubOfExpr lamIExpr lctEqBody
  opGrp opPtEncPk opPure opSym optBytesEqExpr pkLitExpr prngInitExpr prngUpExpr unitsPowExpr)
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
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode_length_le)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl grpCod_adm symCod_adm)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatTimeConst grpOpDomSer grpOpDomSer_bits
  prefixedFlatSer_time_le ptEncDomSer ptEncDomSer_bits regQ_ge13 samplePtDomSer
  samplePtDomSer_bits sessDomSer sessDomTy sessDom_tyFlat sessOpFlat sessOpTagBits symOpDomSer
  symOpDomSer_bits)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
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

private theorem decodeVarintAux_len_le (i : ℕ) (acc : BitVec 64) (bs : List (BitVec 8))
    {v : BitVec 64} {rest : List (BitVec 8)} (h : decodeVarintAux i acc bs = some (v, rest)) :
    rest.length ≤ bs.length := by
  induction bs generalizing i acc with
  | nil => simp [decodeVarintAux] at h
  | cons b tail ih =>
    simp only [decodeVarintAux] at h
    split at h
    · split at h
      · cases h
      · injection h with hp; injection hp with _ hr; subst hr; exact Nat.le_succ _
    · split at h
      · cases h
      · exact Nat.le_trans (ih _ _ h) (Nat.le_succ _)

private theorem decodeVarint_len_le (bs : List (BitVec 8)) {v : BitVec 64} {rest : List (BitVec 8)}
    (h : decodeVarint bs = some (v, rest)) : rest.length ≤ bs.length :=
  decodeVarintAux_len_le 0 0 bs h

private theorem decodeKey_len_le (bs : List (BitVec 8)) {kw : ℕ × WireType} {rest : List (BitVec 8)}
    (h : decodeKey bs = some (kw, rest)) : rest.length ≤ bs.length := by
  unfold decodeKey at h
  cases hd : decodeVarint bs with
  | none => rw [hd] at h; cases h
  | some kr =>
    rcases kr with ⟨key, r0⟩
    have hr0 := decodeVarint_len_le bs hd
    rw [hd] at h; dsimp only at h
    split at h
    · cases h
    · cases hw : WireType.ofNat? (key.toNat % 8) with
      | none => rw [hw] at h; cases h
      | some wt =>
        rw [hw] at h; dsimp only at h
        split at h
        · cases h
        · injection h with hp; injection hp with _ hr; subst hr; exact hr0

private theorem skipBytes_len_le (n : ℕ) (bs : List (BitVec 8)) {rest : List (BitVec 8)}
    (h : skipBytes n bs = some rest) : rest.length ≤ bs.length := by
  unfold skipBytes at h
  split at h
  · cases h
  · injection h with hr; subst hr; simp

private theorem skipScalar_len_le (wt : WireType) (bs : List (BitVec 8))
    {rest : List (BitVec 8)} (h : skipScalar wt bs = some rest) : rest.length ≤ bs.length := by
  unfold skipScalar at h
  cases wt with
  | varint =>
    rcases Option.mem_map.mp h with ⟨⟨_, _⟩, hd, rfl⟩
    exact decodeVarint_len_le bs hd
  | thirtyTwoBit => exact skipBytes_len_le 4 bs h
  | sixtyFourBit => exact skipBytes_len_le 8 bs h
  | lengthDelimited =>
    cases hd : decodeVarint bs with
    | none => rw [hd] at h; cases h
    | some lr =>
      rcases lr with ⟨len, r0⟩
      rw [hd] at h; dsimp only at h
      exact Nat.le_trans (skipBytes_len_le len.toNat r0 h) (decodeVarint_len_le bs hd)
  | startGroup => cases h
  | endGroup => cases h

private theorem skipField_group_len_le : ∀ fuel : ℕ,
      (∀ depth tag wt bs rest, skipField fuel depth tag wt bs = some rest → rest.length ≤ bs.length) ∧
      (∀ depth tag bs rest, skipGroup fuel depth tag bs = some rest → rest.length ≤ bs.length)
  | 0 => ⟨fun _ _ _ _ _ h => by simp [skipField] at h, fun _ _ _ _ h => by simp [skipGroup] at h⟩
  | fuel + 1 => by
    obtain ⟨ihF, ihG⟩ := skipField_group_len_le fuel
    refine ⟨?_, ?_⟩
    · intro depth tag wt bs rest h
      unfold skipField at h
      split at h
      · cases h
      · cases wt with
        | endGroup => cases h
        | startGroup => exact ihG depth tag bs rest h
        | varint => exact skipScalar_len_le .varint bs h
        | sixtyFourBit => exact skipScalar_len_le .sixtyFourBit bs h
        | lengthDelimited => exact skipScalar_len_le .lengthDelimited bs h
        | thirtyTwoBit => exact skipScalar_len_le .thirtyTwoBit bs h
    · intro depth tag bs rest h
      unfold skipGroup at h
      cases hk : decodeKey bs with
      | none => rw [hk] at h; cases h
      | some kw =>
        rcases kw with ⟨⟨itag, iwt⟩, r0⟩
        have hr0 := decodeKey_len_le bs hk
        rw [hk] at h
        cases iwt with
        | endGroup =>
          dsimp only at h
          split at h
          · injection h with hr; subst hr; exact hr0
          · cases h
        | varint =>
          dsimp only at h
          cases hf : skipField fuel (depth - 1) itag .varint r0 with
          | none => rw [hf] at h; cases h
          | some r1 =>
            rw [hf] at h; dsimp only at h
            exact Nat.le_trans (ihG depth tag r1 rest h) (Nat.le_trans (ihF _ _ _ r0 r1 hf) hr0)
        | sixtyFourBit =>
          dsimp only at h
          cases hf : skipField fuel (depth - 1) itag .sixtyFourBit r0 with
          | none => rw [hf] at h; cases h
          | some r1 =>
            rw [hf] at h; dsimp only at h
            exact Nat.le_trans (ihG depth tag r1 rest h) (Nat.le_trans (ihF _ _ _ r0 r1 hf) hr0)
        | lengthDelimited =>
          dsimp only at h
          cases hf : skipField fuel (depth - 1) itag .lengthDelimited r0 with
          | none => rw [hf] at h; cases h
          | some r1 =>
            rw [hf] at h; dsimp only at h
            exact Nat.le_trans (ihG depth tag r1 rest h) (Nat.le_trans (ihF _ _ _ r0 r1 hf) hr0)
        | startGroup =>
          dsimp only at h
          cases hf : skipField fuel (depth - 1) itag .startGroup r0 with
          | none => rw [hf] at h; cases h
          | some r1 =>
            rw [hf] at h; dsimp only at h
            exact Nat.le_trans (ihG depth tag r1 rest h) (Nat.le_trans (ihF _ _ _ r0 r1 hf) hr0)
        | thirtyTwoBit =>
          dsimp only at h
          cases hf : skipField fuel (depth - 1) itag .thirtyTwoBit r0 with
          | none => rw [hf] at h; cases h
          | some r1 =>
            rw [hf] at h; dsimp only at h
            exact Nat.le_trans (ihG depth tag r1 rest h) (Nat.le_trans (ihF _ _ _ r0 r1 hf) hr0)

/-- `mergeBytes` slices `(r0.take len, r0.drop len)` from `r0`,
so `v.length + rest.length ≤ bs.length`. -/
theorem mergeBytes_sum_le (wt : WireType) (bs : List (BitVec 8))
    {v rest : List (BitVec 8)} (h : mergeBytes wt bs = some (v, rest)) : v.length + rest.length ≤ bs.length := by
  unfold mergeBytes at h
  split at h
  · cases h
  · cases hd : decodeVarint bs with
    | none => rw [hd] at h; cases h
    | some lr =>
      rcases lr with ⟨len, r0⟩
      have hr0 := decodeVarint_len_le bs hd
      rw [hd] at h; dsimp only at h
      split at h
      · cases h
      · injection h with hp; injection hp with hv hr; subst hv hr
        simp only [List.length_take, List.length_drop]
        omega

private theorem mergeUint32_len_le (wt : WireType) (bs : List (BitVec 8)) {v : BitVec 32} {rest : List (BitVec 8)}
    (h : mergeUint32 wt bs = some (v, rest)) : rest.length ≤ bs.length := by
  unfold mergeUint32 at h
  split at h
  · cases h
  · cases hd : decodeVarint bs with
    | none => rw [hd] at h; cases h
    | some vr =>
      rcases vr with ⟨_, r0⟩
      rw [hd] at h; dsimp only at h
      injection h with hp; injection hp with _ hr; subst hr
      exact decodeVarint_len_le bs hd

/-- Each `mergeField` step conserves `protoPayloadSum p + bs.length` (even on duplicate tags,
where the overwritten field shrinks the sum). -/
theorem mergeField_sum_le {p p' : ProtoSignalMessage} {tag : ℕ} {wt : WireType} {bs rest : List (BitVec 8)}
    (h : mergeField p tag wt bs = some (p', rest)) :
    protoPayloadSum p' + rest.length ≤ protoPayloadSum p + bs.length := by
  unfold mergeField at h
  match tag with
  | 1 =>
    rcases Option.mem_map.mp h with ⟨⟨_, r⟩, hm, hp'⟩
    injection hp' with hp_eq hr_eq; subst hp_eq hr_eq
    have hle := mergeBytes_sum_le wt bs hm
    dsimp only [protoPayloadSum]; omega
  | 2 =>
    rcases Option.mem_map.mp h with ⟨⟨_, r⟩, hm, hp'⟩
    injection hp' with hp_eq hr_eq; subst hp_eq hr_eq
    have hle := mergeUint32_len_le wt bs hm
    dsimp only [protoPayloadSum]; omega
  | 3 =>
    rcases Option.mem_map.mp h with ⟨⟨_, r⟩, hm, hp'⟩
    injection hp' with hp_eq hr_eq; subst hp_eq hr_eq
    have hle := mergeUint32_len_le wt bs hm
    dsimp only [protoPayloadSum]; omega
  | 4 =>
    rcases Option.mem_map.mp h with ⟨⟨v, r⟩, hm, hp'⟩
    injection hp' with hp_eq hr_eq; subst hp_eq hr_eq
    have hle := mergeBytes_sum_le wt bs hm
    dsimp only [protoPayloadSum, optBytesLen]; omega
  | 5 =>
    rcases Option.mem_map.mp h with ⟨⟨v, r⟩, hm, hp'⟩
    injection hp' with hp_eq hr_eq; subst hp_eq hr_eq
    have hle := mergeBytes_sum_le wt bs hm
    dsimp only [protoPayloadSum, optBytesLen]; omega
  | 6 =>
    rcases Option.mem_map.mp h with ⟨⟨v, r⟩, hm, hp'⟩
    injection hp' with hp_eq hr_eq; subst hp_eq hr_eq
    have hle := mergeBytes_sum_le wt bs hm
    dsimp only [protoPayloadSum, optBytesLen]; omega
  | 0 | _ + 7 =>
    rcases Option.mem_map.mp h with ⟨r, hs, hp'⟩
    injection hp' with hp_eq hr_eq; subst hp_eq hr_eq
    have hle := (skipField_group_len_le (2 * bs.length + 2)).1 _ _ _ bs r hs
    dsimp only [protoPayloadSum]; omega

private theorem decodeLoop_sum_le (fuel : ℕ) (p : ProtoSignalMessage) (bs : List (BitVec 8))
    {p' : ProtoSignalMessage} (h : decodeLoop fuel p bs = some p') :
    protoPayloadSum p' ≤ protoPayloadSum p + bs.length := by
  induction fuel generalizing p bs with
  | zero =>
    cases bs with
    | nil => simp only [decodeLoop, Option.some.injEq] at h; subst h; simp
    | cons _ _ => simp [decodeLoop] at h
  | succ fuel ih =>
    cases bs with
    | nil => simp only [decodeLoop, Option.some.injEq] at h; subst h; simp
    | cons b tail =>
      simp only [decodeLoop] at h
      cases hk : decodeKey (b :: tail) with
      | none => rw [hk] at h; cases h
      | some kw =>
        rcases kw with ⟨⟨tag, wt⟩, rest⟩
        have hrest := decodeKey_len_le (b :: tail) hk
        rw [hk] at h; dsimp only at h
        cases hm : mergeField p tag wt rest with
        | none => rw [hm] at h; cases h
        | some pr =>
          rcases pr with ⟨p1, rest'⟩
          rw [hm] at h; dsimp only at h
          have hmf := mergeField_sum_le hm
          have hih := ih p1 rest' h
          omega

/-- **Additive conservation for `protoSignalCodec.decode`**: the sum of the decoded
`ciphertext`, `pqRatchet`, and `addresses` byte lengths never exceeds `bs.length`. -/
theorem protoSignal_decode_sum_le (bs : List (BitVec 8)) {p : ProtoSignalMessage} (h : decode bs = some p) :
    protoPayloadSum p ≤ bs.length := by
  have h0 : protoPayloadSum emptyProtoSignalMessage = 0 := rfl
  have h1 := decodeLoop_sum_le bs.length emptyProtoSignalMessage bs h
  omega

/-- **Additive conservation for `SignalMessage.tryFrom protoSignalCodec`**:
`m.ciphertext.length + m.pqRatchet.length + optBytesLen m.addresses ≤ body.length`. -/
theorem signalMessage_tryFrom_sum_le (body : List (BitVec 8)) {m : SignalMessage}
    (h : SignalMessage.tryFrom protoSignalCodec body = .ok m) :
    m.ciphertext.length + m.pqRatchet.length + optBytesLen m.addresses ≤ body.length := by
  unfold SignalMessage.tryFrom at h
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases hd : protoSignalCodec.decode
          ((body.take (body.length - CryptoGames.LibsignalSession.macLength)).drop 1) with
        | none => rw [hd] at h; cases h
        | some p =>
          rw [hd] at h; dsimp only at h
          have hsum : protoPayloadSum p ≤ body.length := by
            have h1 := protoSignal_decode_sum_le _ hd
            simp only [List.length_drop, List.length_take] at h1
            omega
          cases hrk : p.ratchetKey with
          | none => rw [hrk] at h; cases h
          | some rk =>
            rw [hrk] at h; dsimp only at h
            cases hpk : CryptoGames.LibsignalSession.PublicKey.deserialize rk with
            | error _ => rw [hpk] at h; cases h
            | ok _ =>
              rw [hpk] at h; dsimp only at h
              cases hc : p.counter with
              | none => rw [hc] at h; cases h
              | some _ =>
                rw [hc] at h; dsimp only at h
                cases hct : p.ciphertext with
                | none => rw [hct] at h; cases h
                | some ct =>
                  rw [hct] at h; dsimp only at h
                  injection h with hm; subst hm
                  dsimp only [protoPayloadSum] at hsum
                  rw [hct] at hsum
                  cases hpq : p.pqRatchet with
                  | none =>
                    simp only [hpq, Option.getD_none, List.length_nil, optBytesLen] at hsum ⊢
                    omega
                  | some pq => simp only [hpq, Option.getD_some, optBytesLen] at hsum ⊢; omega

/-- **Additive conservation for `atomicPureOps.eval .signalMsgParse`**: when parsing `body`
succeeds with `some (_, ct, pq, addr?)`, the sum of payload byte lengths satisfies
`ct.length + pq.length + optBytesLen addr? ≤ body.length`. -/
theorem signalMsgParse_eval_sum_le (ℓ : ℕ) (Pt : Type) (body : List (BitVec 8))
    {hdr : (ReductionDsl.signalHdrT (ℓ := ℓ) (Pt := Pt)).denote}
    {ct pq : List (BitVec 8)} {addr? : Option (List (BitVec 8))}
    (h : (atomicPureOps ℓ Pt).eval .signalMsgParse body = some (hdr, ct, pq, addr?)) :
    ct.length + pq.length + optBytesLen addr? ≤ body.length := by
  dsimp only [atomicPureOps, ReductionDsl.AtomicPureOp.eval] at h
  cases hm : SignalMessage.tryFrom protoSignalCodec body with
  | error _ => rw [hm] at h; cases h
  | ok m =>
    rw [hm] at h; injection h with h1
    have hct : ct = m.ciphertext.take body.length := by simpa using congrArg (fun z => z.2.1) h1.symm
    have hpq : pq = m.pqRatchet.take body.length := by simpa using congrArg (fun z => z.2.2.1) h1.symm
    have haddr : addr? = m.addresses.map (·.take body.length) := by simpa using congrArg (fun z => z.2.2.2) h1.symm
    have hsum := signalMessage_tryFrom_sum_le body hm
    subst hct hpq haddr
    have ha : optBytesLen (m.addresses.map (·.take body.length)) ≤ optBytesLen m.addresses := by
      cases m.addresses with
      | none => exact Nat.le_refl 0
      | some a => simp [optBytesLen, List.length_take]
    have h1 := List.length_take_le' body.length m.ciphertext
    have h2 := List.length_take_le' body.length m.pqRatchet
    omega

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

/-- `pkLitExpr pk` (2 pure ops, zero queries). -/
theorem pkLitExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) (P : Env Γ → Prop) (pk : PublicKey) :
    SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0 (pkLitExpr ℓ Pt C Dh encPt encT lam pk))
      (fun _ y => y = pk) 160000 := by
  have hlen : ∀ (bs : List UInt8), (opPure ℓ Pt C Dh encPt encT lam .pkOfPbytes
        (opPure ℓ Pt C Dh encPt encT lam (.pbytesLit 32 bs) (.unit : Expr _ Γ .unit))).cost = 98 →
      bs.length = 32 := by
    intro bs hc
    simp only [Computational.Proofs.ReductionDsl.Fig8Atomic.opPure_cost,
      ReductionDsl.Expr.cost, AtomicPureOp.cost, PNat.val_ofNat] at hc
    omega
  have hsz : ∀ {bs : List UInt8}, (pkLitExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) pk) =
        opPure ℓ Pt C Dh encPt encT lam .pkOfPbytes (opPure ℓ Pt C Dh encPt encT lam (.pbytesLit 32 bs) .unit) →
      bs.length = 32 := by
    intro bs heq
    have hcost := Computational.Proofs.ReductionDsl.Fig8Atomic.pkLitExpr_cost ℓ Pt C Dh encPt encT lam (Γ := Γ) pk
    rw [heq] at hcost
    exact hlen bs hcost
  unfold pkLitExpr
  have hbs : _ = 32 := hsz rfl
  refine (liftReE_opPure_ok (A := A) (Q := fun _ y => y = pk) (Bo := 65000) .pkOfPbytes qb
    (pbytesLit32_ok hw qb P _ hbs) fun ρ v _ hv _ => by
      have hio : (atomicPureOps ℓ Pt).ioW .pkOfPbytes v = 4 := by
        change ((v.length + 31) / 32 + 1) + 2 = 4; rw [hv, hbs]
      have hcost : (atomicPureOps ℓ Pt).cost .pkOfPbytes = 33 := rfl
      have hcsz : compSz ℓ Pt w .pkOfPbytes v = 4 := hio
      have hev : AtomicPureOp.eval ℓ Pt .pkOfPbytes v = pk := by
        rw [hv]
        exact Computational.Proofs.ReductionDsl.Fig8Atomic.pkLitExpr_eval ℓ Pt C Dh encPt encT lam pk ρ
      refine ⟨valFitsW_pk hw _, ?_, ?_, hev⟩
      · rw [hio]; exact fits_opFitsK_mul hw (by norm_num)
      · rw [hcost, hcsz]; exact (by omega : 1377 * 33 + 1377 * 4 ≤ 65000)).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)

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

omit [BitCodec Pt] [SampleableType Pt] in
private theorem unitsPowExpr_qFree : ∀ (k : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))},
    LiftQFree (W := W) C K Dh encPt encT decT lam (unitsPowExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) k)
  | 0, _ => rfl
  | k + 1, _ => by
    change (LiftQFree (W := W) C K Dh encPt encT decT lam (unitsPowExpr ℓ Pt C Dh encPt encT lam k) && true) = true
    simp [unitsPowExpr_qFree k]

omit [SampleableType Pt] in
private theorem unitsPowExpr_fits (hw : 64 ≤ w) :
    ∀ (k : ℕ), k ≤ 20 → ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ),
      exprFitsW w (aEnc ℓ Pt) (unitsPowExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) k) ρ
  | 0, _, _, _ => ⟨trivial, trivial, fits_const_le hw (by norm_num [ReductionDsl.Expr.eval])⟩
  | k + 1, hk, _, ρ => by
    have hpow : Fits w (2 ^ (k + 1)) :=
      fits_mono (Nat.pow_le_pow_right (by decide) hk) (fits_const_le hw (by norm_num))
    dsimp only [unitsPowExpr, exprFitsW, ReductionDsl.Expr.eval]
    refine ⟨unitsPowExpr_fits hw k (by omega) ρ, ?_, trivial, trivial⟩
    simpa [Computational.Proofs.ReductionDsl.Fig8Atomic.unitsPowExpr_eval,
      List.length_append, List.length_replicate, Nat.two_mul, Nat.pow_succ, Nat.mul_comm] using hpow

omit [BitCodec Pt] [SampleableType Pt] in
private theorem unitsPowExpr_work {opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o).denote → ℕ} :
    ∀ (k : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ),
      exprWork opW (unitsPowExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) k) ρ = 0
  | 0, _, _ => rfl
  | k + 1, _, ρ => by
    change exprWork opW (unitsPowExpr ℓ Pt C Dh encPt encT lam k) ρ + (0 + 0) = 0
    simp [unitsPowExpr_work k]

/-- `unitsPowExpr k`: pure `List.replicate (2 ^ k) ()`, `0` work, `0` queries. -/
theorem unitsPowExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w) (k : ℕ) (hk : k ≤ 20) (P : Env Γ → Prop) :
    SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0 (unitsPowExpr ℓ Pt C Dh encPt encT lam k))
      (fun _ l => l = List.replicate (2 ^ k) ()) 0 :=
  liftReE_of_qFree (hw0 := hw0) (unitsPowExpr ℓ Pt C Dh encPt encT lam k)
    (unitsPowExpr_qFree k) (fun ρ _ _ => unitsPowExpr_fits hw k hk ρ)
    (fun ρ _ _ => Computational.Proofs.ReductionDsl.Fig8Atomic.unitsPowExpr_eval ℓ Pt C Dh encPt encT lam k ρ)
    (fun ρ _ _ => by rw [unitsPowExpr_work k ρ])

/-- `chainGenExpr ck`: runs **two** `.hmacSha256Op 1` queries (`sLayPtK = 147`, `149 * cap` each,
NOT `3002 * cap`!). -/
theorem chainGenExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) {P : Env Γ → Prop}
    {ck : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ BV256} {Bck : ℕ}
    (hck : SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0 ck) (fun _ _ => True) Bck) : SessOK w (aEnc ℓ Pt) A Wd P
      (lRE I hw0 (chainGenExpr ℓ Pt C Dh encPt encT lam ck))
      (fun _ _ => True) (Bck + (2 * qb.qHmac1 + 20000)) := by
  have hseed : ∀ (b : BitVec 8) (Γ' : List (Ty (atomicSig ℓ Pt))) (P' : Env Γ' → Prop),
      SessOK w (aEnc ℓ Pt) A Wd P' (lRE I hw0 (opPure ℓ Pt C Dh encPt encT lam (.bytesLit 1 [b]) .unit))
        (fun _ bs => bs.length = 1) 10000 := fun b Γ' P' =>
    liftReE_of_qFree (hw0 := hw0) (opPure ℓ Pt C Dh encPt encT lam (.bytesLit 1 [b]) .unit) rfl
      (fun _ _ _ => ⟨trivial, valFitsW_bytes 1 [b] (fits_const_le hw (by norm_num)), by
        have hio : (atomicPureOps ℓ Pt).ioW (.bytesLit 1 [b]) () = 3 := by
          simp only [ReductionDsl.Ops.ioW, ReductionDsl.Ty.io, AtomicSort.io, AtomicPureOp.eval,
            List.length_singleton]
        show Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bytesLit 1 [b]) () + 1))
        rw [hio]; exact fits_opFitsK_mul hw (by norm_num)⟩)
      (fun _ _ _ => rfl)
      (fun _ _ _ => by
        have h := qb.ok_pure (.bytesLit 1 [b]) ()
        have hc : (atomicPureOps ℓ Pt).cost (.bytesLit 1 [b]) = 2 := rfl
        have hs : compSz ℓ Pt w (.bytesLit 1 [b]) () = 3 := by
          simp only [compSz, ReductionDsl.Ops.ioW, ReductionDsl.Ty.io, AtomicSort.io,
            AtomicPureOp.eval, List.length_singleton]
        rw [hc, hs] at h
        change 0 + Wd.f (.inl (.inl (.inl (.inl (.bytesLit 1 [b]))))) () ≤ 10000
        exact ((Nat.zero_add _).le.trans h).trans (by omega))
  unfold chainGenExpr
  refine (liftReE_letE (hw0 := hw0) (Qb := fun _ _ => True) hck ((liftReE_pair (hw0 := hw0)
      (liftReE_op_sym (hw0 := hw0) (.hmacSha256Op 1) (liftReE_pair (hw0 := hw0) (liftReE_var (hw0 := hw0) _ .zero)
          (hseed CryptoGames.Ratchet.chainKeySeed _ _))
        (Bq := qb.qHmac1)
        (fun _ p _ hp _ => qb.ok_hmac1 p.1 p.2 (by rw [hp.2]))
        (fun _ _ y _ _ _ _ => ⟨valFitsW_bv256 hw y, trivial⟩))
      (liftReE_op_sym (hw0 := hw0) (.hmacSha256Op 1) (liftReE_pair (hw0 := hw0) (liftReE_var (hw0 := hw0) _ .zero)
          (hseed CryptoGames.Ratchet.messageKeySeed _ _))
        (Bq := qb.qHmac1)
        (fun _ p _ hp _ => qb.ok_hmac1 p.1 p.2 (by rw [hp.2]))
        (fun _ _ y _ _ _ _ => ⟨valFitsW_bv256 hw y, trivial⟩))) <~T le_rfl)) <~T (by omega)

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
      (fun _ _ => True) (qb.qPtBase + qb.qPtDh) := by
  unfold ckaInitAExpr
  exact (liftReE_inl (hw0 := hw0) (liftReE_op_grp (hw0 := hw0) .ptDh
      (liftReE_pair (hw0 := hw0) (liftReE_var (hw0 := hw0) P .zero)
        (liftReE_op_grp (hw0 := hw0) .ptBase (liftReE_unit (hw0 := hw0) P)
          (Bq := qb.qPtBase) (fun _ x _ _ _ => qb.ok_ptBase x)
          (fun _ _ y _ _ _ _ => ⟨valFitsW_pt hw hPt y, trivial⟩)))
      (Bq := qb.qPtDh) (fun _ x _ _ _ => qb.ok_ptDh x)
      (fun _ _ y _ _ _ _ => ⟨valFitsW_pt hw hPt y, trivial⟩))) <~T (by omega)

theorem ckaInitBExpr_ok (P : Env [BV256, .prod IdKey IdKey] → Prop) : SessOK w (aEnc ℓ Pt) A Wd P
      (lRE I hw0 (ckaInitBExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True) 0 :=
  (liftReE_inr (hw0 := hw0) (liftReE_var (hw0 := hw0) P .zero)) <~T le_rfl

theorem ckaSendExpr_ok (hw : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd)
    (P : Env [.prod ckaStT BV256, .prod IdKey IdKey] → Prop) : SessOK w (aEnc ℓ Pt) A Wd P
      (lRE I hw0 (ckaSendExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True) (max (qb.qPtBase + 2 * qb.qPtDh) (2 * qb.qPtBase + qb.qPtDh)) := by
  unfold ckaSendExpr
  refine (liftReE_caseSum (hw0 := hw0) (Qa := fun _ _ => True) (Qb := fun _ _ => True) (Q := fun _ _ => True)
    (Bbody := max (qb.qPtBase + 2 * qb.qPtDh) (2 * qb.qPtBase + qb.qPtDh))
    (liftReE_fst (hw0 := hw0) (liftReE_var (hw0 := hw0) P .zero))
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) ((liftReE_pair (hw0 := hw0)
      (liftReE_inr (hw0 := hw0) (liftReE_snd (hw0 := hw0) (liftReE_var (hw0 := hw0) _ (.succ .zero))))
      (liftReE_pair (hw0 := hw0) (liftReE_op_grp (hw0 := hw0) .ptDh (liftReE_pair (hw0 := hw0)
            (liftReE_snd (hw0 := hw0) (liftReE_var (hw0 := hw0) _ (.succ .zero)))
            (liftReE_op_grp (hw0 := hw0) .ptBase (liftReE_unit (hw0 := hw0) _)
              (Bq := qb.qPtBase) (fun _ x _ _ _ => qb.ok_ptBase x)
              (fun _ _ y _ _ _ _ => ⟨valFitsW_pt hw hPt y, trivial⟩)))
          (Bq := qb.qPtDh) (fun _ x _ _ _ => qb.ok_ptDh x)
          (fun _ _ y _ _ _ _ => ⟨valFitsW_pt hw hPt y, trivial⟩))
        (liftReE_op_grp (hw0 := hw0) .ptDh (liftReE_pair (hw0 := hw0)
            (liftReE_snd (hw0 := hw0) (liftReE_var (hw0 := hw0) _ (.succ .zero)))
            (liftReE_var (hw0 := hw0) _ .zero))
          (Bq := qb.qPtDh) (fun _ x _ _ _ => qb.ok_ptDh x)
          (fun _ _ y _ _ _ _ => ⟨valFitsW_pt hw hPt y, trivial⟩)))) <~T (by omega))
    ((liftReE_pair (hw0 := hw0) (liftReE_inr (hw0 := hw0) (liftReE_snd (hw0 := hw0)
        (liftReE_var (hw0 := hw0) _ (.succ .zero))))
      (liftReE_pair (hw0 := hw0) (liftReE_op_grp (hw0 := hw0) .ptDh (liftReE_pair (hw0 := hw0)
            (liftReE_snd (hw0 := hw0) (liftReE_var (hw0 := hw0) _ (.succ .zero)))
            (liftReE_op_grp (hw0 := hw0) .ptBase (liftReE_unit (hw0 := hw0) _)
              (Bq := qb.qPtBase) (fun _ x _ _ _ => qb.ok_ptBase x)
              (fun _ _ y _ _ _ _ => ⟨valFitsW_pt hw hPt y, trivial⟩)))
          (Bq := qb.qPtDh) (fun _ x _ _ _ => qb.ok_ptDh x)
          (fun _ _ y _ _ _ _ => ⟨valFitsW_pt hw hPt y, trivial⟩))
        (liftReE_op_grp (hw0 := hw0) .ptBase (liftReE_unit (hw0 := hw0) _)
          (Bq := qb.qPtBase) (fun _ x _ _ _ => qb.ok_ptBase x)
          (fun _ _ y _ _ _ _ => ⟨valFitsW_pt hw hPt y, trivial⟩)))) <~T (by omega))) <~T (by omega)

theorem ckaRecvExpr_ok (hw : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd)
    (P : Env [.prod ckaStT PtT, .prod IdKey IdKey] → Prop) : SessOK w (aEnc ℓ Pt) A Wd P
      (lRE I hw0 (ckaRecvExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True) (max qb.qPtBase qb.qPtDh) := by
  unfold ckaRecvExpr
  refine (liftReE_caseSum (hw0 := hw0) (Qa := fun _ _ => True) (Qb := fun _ _ => True) (Q := fun _ _ => True)
    (Bbody := max qb.qPtBase qb.qPtDh)
    (liftReE_fst (hw0 := hw0) (liftReE_var (hw0 := hw0) P .zero))
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) ((liftReE_pair (hw0 := hw0)
      (liftReE_inl (hw0 := hw0) (liftReE_snd (hw0 := hw0) (liftReE_var (hw0 := hw0) _ (.succ .zero))))
      (liftReE_op_grp (hw0 := hw0) .ptBase (liftReE_unit (hw0 := hw0) _)
        (Bq := qb.qPtBase) (fun _ x _ _ _ => qb.ok_ptBase x)
        (fun _ _ y _ _ _ _ => ⟨valFitsW_pt hw hPt y, trivial⟩))) <~T (by omega))
    ((liftReE_pair (hw0 := hw0) (liftReE_inl (hw0 := hw0) (liftReE_snd (hw0 := hw0)
        (liftReE_var (hw0 := hw0) _ (.succ .zero))))
      (liftReE_op_grp (hw0 := hw0) .ptDh (liftReE_pair (hw0 := hw0) (liftReE_var (hw0 := hw0) _ .zero)
          (liftReE_snd (hw0 := hw0) (liftReE_var (hw0 := hw0) _ (.succ .zero))))
        (Bq := qb.qPtDh) (fun _ x _ _ _ => qb.ok_ptDh x)
        (fun _ _ y _ _ _ _ => ⟨valFitsW_pt hw hPt y, trivial⟩))) <~T (by omega))) <~T (by omega)

theorem prngInitExpr_ok (P : Env [BV256, .prod IdKey IdKey] → Prop) : SessOK w (aEnc ℓ Pt) A Wd P
      (lRE I hw0 (prngInitExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True) 0 :=
  (liftReE_var (hw0 := hw0) P .zero) <~T le_rfl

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

theorem fsInitSendExpr_ok (hw : 64 ≤ w) (P : Env [BV256, .prod IdKey IdKey] → Prop) : SessOK w (aEnc ℓ Pt) A Wd P
      (lRE I hw0 (fsInitSendExpr ℓ Pt C Dh encPt encT lam))
      (fun _ s => s.2 = 0) 0 := by
  unfold fsInitSendExpr
  exact (liftReE_pair (hw0 := hw0) (liftReE_var (hw0 := hw0) P .zero)
    (liftReE_nat (hw0 := hw0) P 0 (fits_const_le hw (by norm_num)))).conseq
    (fun _ h => h) (fun _ _ _ h => h.2) le_rfl

theorem fsInitRecvExpr_ok (hw : 64 ≤ w) (P : Env [BV256, .prod IdKey IdKey] → Prop) : SessOK w (aEnc ℓ Pt) A Wd P
      (lRE I hw0 (fsInitRecvExpr ℓ Pt C Dh encPt encT lam))
      (fun _ s => s.2.1 = 0 ∧ s.2.2 = []) 0 := by
  unfold fsInitRecvExpr
  exact (liftReE_pair (hw0 := hw0) (liftReE_var (hw0 := hw0) P .zero)
    (liftReE_pair (hw0 := hw0) (liftReE_nat (hw0 := hw0) P 0 (fits_const_le hw (by norm_num)))
      (liftReE_nil (hw0 := hw0) P))).conseq
    (fun _ h => h) (fun _ _ _ h => h.2) le_rfl

theorem lamIExpr_ok (hw : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) (P : Env [.unit, .prod IdKey IdKey] → Prop) :
    SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0 (lamIExpr ℓ Pt C Dh encPt encT lam))
      (fun _ _ => True) qb.qPtLam := by
  unfold lamIExpr
  exact (liftReE_op_grp (hw0 := hw0) .ptLam (liftReE_unit (hw0 := hw0) P)
    (Bq := qb.qPtLam) (fun _ x _ _ _ => qb.ok_ptLam x)
    (fun _ _ y _ _ _ _ => ⟨valFitsW_pt hw hPt y, trivial⟩)) <~T (by omega)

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
      (fun _ e => e.1 = 0 ∧ e.2.1.1 = []) 65000 := by
  refine liftReE_of_qFree (hw0 := hw0) (defaultEExpr ℓ Pt C Dh encPt encT lam) rfl
    (fun _ _ _ => ⟨fits_const_le hw (by norm_num),
      ⟨⟨trivial, valFitsW_bytes 32 [] (fits_const_le hw (by norm_num)),
        by have hio : (atomicPureOps ℓ Pt).ioW (.bytesLit 32 []) () = 2 := by
             change 1 + ((List.length ([] : List (BitVec 8)) + 31) / 32 + 1) = 2; rfl
           show Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bytesLit 32 []) () + 1))
           rw [hio]; exact fits_opFitsK_mul hw (by norm_num)⟩,
       ⟨trivial, valFitsW_u64 hw 0#64, by
           have hio : (atomicPureOps ℓ Pt).ioW (.u64Lit 0#64) () = 2 := rfl
           show Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.u64Lit 0#64) () + 1))
           rw [hio]; exact fits_opFitsK_mul hw (by norm_num)⟩⟩,
      ⟨trivial, valFitsW_bv256 hw 0#256, by
          have hio : (atomicPureOps ℓ Pt).ioW (.bv256Lit 0#256) () = 2 := rfl
          show Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bv256Lit 0#256) () + 1))
          rw [hio]; exact fits_opFitsK_mul hw (by norm_num)⟩⟩)
    (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => by
      have h1 := qb.ok_pure (.bytesLit 32 []) ()
      have h2 := qb.ok_pure (.u64Lit 0#64) ()
      have h3 := qb.ok_pure (.bv256Lit 0#256) ()
      have hc1 : (atomicPureOps ℓ Pt).cost (.bytesLit 32 []) = 32 := rfl
      have hs1 : compSz ℓ Pt w (.bytesLit 32 []) () = 2 := by
        change 1 + ((List.length ([] : List (BitVec 8)) + 31) / 32 + 1) = 2; rfl
      have hc2 : (atomicPureOps ℓ Pt).cost (.u64Lit 0#64) = 2 := rfl
      have hs2 : compSz ℓ Pt w (.u64Lit 0#64) () = 2 := rfl
      have hc3 : (atomicPureOps ℓ Pt).cost (.bv256Lit 0#256) = 2 := rfl
      have hs3 : compSz ℓ Pt w (.bv256Lit 0#256) () = 2 := rfl
      rw [hc1, hs1] at h1; rw [hc2, hs2] at h2; rw [hc3, hs3] at h3
      set a := Wd.f (.inl (.inl (.inl (.inl (.bytesLit 32 []))))) ()
      set b := Wd.f (.inl (.inl (.inl (.inl (.u64Lit 0#64))))) ()
      set c := Wd.f (.inl (.inl (.inl (.inl (.bv256Lit 0#256))))) ()
      show 0 + ((0 + a + (0 + b)) + (0 + c)) ≤ 65000
      omega)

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

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem noSamp_rename_local {O : ReductionDsl.Ops (atomicSig ℓ Pt)} {ιT : Type}
    {T : OracleSpec ιT} {J : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O (withAtomicSmp J) Γ t),
      noSamp isSamplePt c = true → noSamp isSamplePt (c.renameM ξ) = true
  | _, _, _, _, .ret _, h => h
  | _, _, _, _, .query _ _, h => h
  | _, _, _, _, .sample _ _, h => h
  | _, _, _, ξ, .bind c k, h => by
      simp only [Comp.renameM, noSamp, Bool.and_eq_true] at h ⊢
      exact ⟨noSamp_rename_local ξ c h.1, noSamp_rename_local (liftRen ξ) k h.2⟩
  | _, _, _, ξ, .ite _ c d, h => by
      simp only [Comp.renameM, noSamp, Bool.and_eq_true] at h ⊢
      exact ⟨noSamp_rename_local ξ c h.1, noSamp_rename_local ξ d h.2⟩
  | _, _, _, ξ, .caseOpt _ n s, h => by
      simp only [Comp.renameM, noSamp, Bool.and_eq_true] at h ⊢
      exact ⟨noSamp_rename_local ξ n h.1, noSamp_rename_local (liftRen ξ) s h.2⟩
  | _, _, _, ξ, .caseSum _ l r, h => by
      simp only [Comp.renameM, noSamp, Bool.and_eq_true] at h ⊢
      exact ⟨noSamp_rename_local (liftRen ξ) l h.1, noSamp_rename_local (liftRen ξ) r h.2⟩
  | _, _, _, ξ, .iter _ _ body, h =>
      noSamp_rename_local (liftRen ξ) body h
  | _, _, _, ξ, .findM _ _ p, h =>
      noSamp_rename_local (liftRen ξ) p h
  | _, _, _, ξ, .anyM _ _ p, h =>
      noSamp_rename_local (liftRen ξ) p h
  | _, _, _, ξ, .mapM _ _ f, h =>
      noSamp_rename_local (liftRen ξ) f h
  | _, _, _, ξ, .consumeFirstM _ _ p _, h =>
      noSamp_rename_local (liftRen ξ) p h
  | _, _, _, ξ, .foldM _ _ _ f, h =>
      noSamp_rename_local (liftRen (liftRen ξ)) f h

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem dropSamplePtC_renameM_local {O : ReductionDsl.Ops (atomicSig ℓ Pt)} {ιT : Type}
    {T : OracleSpec ιT} {J : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true)
      (h' : noSamp isSamplePt (c.renameM ξ) = true),
      dropSamplePtC (c.renameM ξ) h' = (dropSamplePtC c h).renameM ξ
  | _, _, _, _, .ret _, _, _ | _, _, _, _, .query _ _, _, _ => rfl
  | _, _, _, _, .sample s _, h, _ => by
      rcases s with _ | _ | (_ | _ | _ | _) <;> [rfl; rfl; rfl; rfl; rfl; exact nomatch h]
  | _, _, _, ξ, .bind c k, _, _ =>
      congrArg₂ Comp.bind (dropSamplePtC_renameM_local ξ c _ _) (dropSamplePtC_renameM_local (liftRen ξ) k _ _)
  | _, _, _, ξ, .ite b c d, _, _ =>
      congrArg₂ (Comp.ite (b.renameM ξ))
        (dropSamplePtC_renameM_local ξ c _ _) (dropSamplePtC_renameM_local ξ d _ _)
  | _, _, _, ξ, .caseOpt e n s, _, _ =>
      congrArg₂ (Comp.caseOpt (e.renameM ξ))
        (dropSamplePtC_renameM_local ξ n _ _) (dropSamplePtC_renameM_local (liftRen ξ) s _ _)
  | _, _, _, ξ, .caseSum e l r, _, _ =>
      congrArg₂ (Comp.caseSum (e.renameM ξ)) (dropSamplePtC_renameM_local (liftRen ξ) l _ _)
        (dropSamplePtC_renameM_local (liftRen ξ) r _ _)
  | _, _, _, ξ, .iter n e body, _, _ =>
      congrArg (Comp.iter n (e.renameM ξ)) (dropSamplePtC_renameM_local (liftRen ξ) body _ _)
  | _, _, _, ξ, .findM K l p, _, _ =>
      congrArg (Comp.findM K (l.renameM ξ)) (dropSamplePtC_renameM_local (liftRen ξ) p _ _)
  | _, _, _, ξ, .anyM K l p, _, _ =>
      congrArg (Comp.anyM K (l.renameM ξ)) (dropSamplePtC_renameM_local (liftRen ξ) p _ _)
  | _, _, _, ξ, .mapM K l f, _, _ =>
      congrArg (Comp.mapM K (l.renameM ξ)) (dropSamplePtC_renameM_local (liftRen ξ) f _ _)
  | _, _, _, ξ, .consumeFirstM K l p mk, _, _ =>
      congrArg (fun p' => Comp.consumeFirstM K (l.renameM ξ) p' (mk.renameM (liftRen ξ)))
        (dropSamplePtC_renameM_local (liftRen ξ) p _ _)
  | _, _, _, ξ, .foldM K l z f, _, _ =>
      congrArg (Comp.foldM K (l.renameM ξ) (z.renameM ξ)) (dropSamplePtC_renameM_local (liftRen (liftRen ξ)) f _ _)

private theorem reSampC_renameM_local {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S}
    {ι : Type} {T : OracleSpec ι} {J : Iface S T} (f : SampFn J) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O J Γ t),
      reSampC f (c.renameM ξ) = (reSampC f c).renameM ξ
  | _, _, _, _, .ret _ | _, _, _, _, .query _ _ | _, _, _, _, .sample _ _ => rfl
  | _, _, _, ξ, .bind c k =>
      congrArg₂ Comp.bind (reSampC_renameM_local f ξ c) (reSampC_renameM_local f (liftRen ξ) k)
  | _, _, _, ξ, .ite b c d =>
      congrArg₂ (Comp.ite (b.renameM ξ)) (reSampC_renameM_local f ξ c) (reSampC_renameM_local f ξ d)
  | _, _, _, ξ, .caseOpt e n s =>
      congrArg₂ (Comp.caseOpt (e.renameM ξ)) (reSampC_renameM_local f ξ n) (reSampC_renameM_local f (liftRen ξ) s)
  | _, _, _, ξ, .caseSum e l r =>
      congrArg₂ (Comp.caseSum (e.renameM ξ))
        (reSampC_renameM_local f (liftRen ξ) l) (reSampC_renameM_local f (liftRen ξ) r)
  | _, _, _, ξ, .iter n e body =>
      congrArg (Comp.iter n (e.renameM ξ)) (reSampC_renameM_local f (liftRen ξ) body)
  | _, _, _, ξ, .findM K l p =>
      congrArg (Comp.findM K (l.renameM ξ)) (reSampC_renameM_local f (liftRen ξ) p)
  | _, _, _, ξ, .anyM K l p =>
      congrArg (Comp.anyM K (l.renameM ξ)) (reSampC_renameM_local f (liftRen ξ) p)
  | _, _, _, ξ, .mapM K l g =>
      congrArg (Comp.mapM K (l.renameM ξ)) (reSampC_renameM_local f (liftRen ξ) g)
  | _, _, _, ξ, .consumeFirstM K l p mk =>
      congrArg (fun p' => Comp.consumeFirstM K (l.renameM ξ) p' (mk.renameM (liftRen ξ)))
        (reSampC_renameM_local f (liftRen ξ) p)
  | _, _, _, ξ, .foldM K l z g =>
      congrArg (Comp.foldM K (l.renameM ξ) (z.renameM ξ)) (reSampC_renameM_local f (liftRen (liftRen ξ)) g)

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem dropSamplePtC_eq_of_eq {O : ReductionDsl.Ops (atomicSig ℓ Pt)} {ιT : Type}
    {T : OracleSpec ιT} {J : Iface (atomicSig ℓ Pt) T} {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} {c₁ c₂ : Comp O (withAtomicSmp J) Γ t}
    (heq : c₁ = c₂) (h₁ : noSamp isSamplePt c₁ = true) (h₂ : noSamp isSamplePt c₂ = true) :
    dropSamplePtC c₁ h₁ = dropSamplePtC c₂ h₂ := by
  subst heq; rfl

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
      (fun ρ y => ∃ n, n ≤ Kc ∧ n ≤ lenCap ρ ∧ Inv ρ n y) (Bl + (Bz + Kc * Bf)) := by
  let lE : ∀ {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)},
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ t →
      Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)) Δ t :=
    fun e => liftE (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      (liftReX C K Dh encPt encT decT lam e)
  have hel : noSamp isSamplePt (lE el) = true :=
    noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (inlOpsC (inlOpsC (.ret el)))
  have hez : noSamp isSamplePt (lE ez) = true :=
    noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (inlOpsC (inlOpsC (.ret ez)))
  have hf1 : noSamp isSamplePt (lE f) = true :=
    noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (inlOpsC (inlOpsC (.ret f)))
  have hezw : noSamp isSamplePt ((lE ez).renameM
      (fun _ v => Var.succ (Var.succ v)) : Comp _ _ (.list a :: .list a :: Γ) u) = true :=
    noSamp_rename_local (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) _ _ hez
  have hfw : noSamp isSamplePt ((lE f).renameM (liftRen (liftRen (fun _ v => Var.succ (Var.succ (Var.succ v))))) :
      Comp _ _ (a :: u :: u :: .list a :: .list a :: Γ) u) = true :=
    noSamp_rename_local (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) _ _ hf1
  have hlt : lE (.foldrB Kc el ez f) = .bind (lE el)
        (.bind (.foldM Kc (.var .zero) .nil (.ret (.cons (.var .zero) (.var (.succ .zero))))) (.bind ((lE ez).wk2)
            (.foldM Kc (.var (.succ .zero)) (.var .zero)
              ((lE f).renameM (liftRen (liftRen (fun _ v => .succ (.succ (.succ v))))))))) := by
    have hq : guardQ (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (liftReX C K Dh encPt encT decT lam (.foldrB Kc el ez f))
        (.bind (lE el) (.bind (.foldM Kc (.var .zero) .nil (.ret (.cons (.var .zero) (.var (.succ .zero)))))
            (.bind ((lE ez).wk2) (.foldM Kc (.var (.succ .zero)) (.var .zero)
                ((lE f).renameM (liftRen (liftRen (fun _ v => .succ (.succ (.succ v)))))))))) =
        .bind (lE el)
          (.bind (.foldM Kc (.var .zero) .nil (.ret (.cons (.var .zero) (.var (.succ .zero)))))
            (.bind ((lE ez).wk2) (.foldM Kc (.var (.succ .zero)) (.var .zero)
                ((lE f).renameM (liftRen (liftRen (fun _ v => .succ (.succ (.succ v))))))))) := by
      simp [guardQ, hnq]
    exact hq
  have hcomp : lRE I hw0 (.foldrB Kc el ez f) = .bind (lRE I hw0 el)
        (.bind (.foldM Kc (.var .zero) .nil (.ret (.cons (.var .zero) (.var (.succ .zero)))))
          (.bind (lRE I hw0 ez).wk2 (.foldM Kc (.var (.succ .zero)) (.var .zero) ((lRE I hw0 f).renameM
                (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ (.succ v))))))))) := by
    have h1 : reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (dropSamplePtC (lE (.foldrB Kc el ez f)) (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
            (inlOpsC (inlOpsC (.ret (.foldrB Kc el ez f)))))) =
        reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
          (dropSamplePtC (.bind (lE el)
            (.bind (.foldM Kc (.var .zero) .nil (.ret (.cons (.var .zero) (.var (.succ .zero)))))
              (.bind ((lE ez).wk2) (.foldM Kc (.var (.succ .zero)) (.var .zero)
                  ((lE f).renameM (liftRen (liftRen (fun _ v => .succ (.succ (.succ v))))))))))
            (by
              change (noSamp isSamplePt (lE el) && ((true && noSamp isSamplePt (lE ez).wk2) &&
                  noSamp isSamplePt ((lE f).renameM _))) = true
              simp only [hel, hezw, hfw, Bool.true_and])) :=
      congrArg (reSampC _) (dropSamplePtC_eq_of_eq (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) hlt
        (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
          (inlOpsC (inlOpsC (.ret (.foldrB Kc el ez f)))))
        (by
          change (noSamp isSamplePt (lE el) && ((true && noSamp isSamplePt (lE ez).wk2) &&
              noSamp isSamplePt ((lE f).renameM _))) = true
          simp only [hel, hezw, hfw, Bool.true_and]))
    change reSampC _ (dropSamplePtC (lE (.foldrB Kc el ez f)) _) = _
    rw [h1]
    change Comp.bind _ (Comp.bind _ (Comp.bind _ (Comp.foldM _ _ _ _))) = _
    congr 1; congr 1; congr 1
    · exact (congrArg (reSampC _) (dropSamplePtC_renameM_local
        (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
        (fun _ v => .succ (.succ v)) (lE ez) hez hezw)).trans
        (reSampC_renameM_local _ (fun _ v => .succ (.succ v)) _)
    · congr 1
      exact (congrArg (reSampC _) (dropSamplePtC_renameM_local
        (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
        (liftRen (liftRen (fun _ v => .succ (.succ (.succ v))))) (lE f) hf1 hfw)).trans
        (reSampC_renameM_local _ (liftRen (liftRen (fun _ v => .succ (.succ (.succ v))))) _)
  rw [hcomp]
  have hrev : SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ' : Env (.list a :: Γ) =>
        P (envTl ρ') ∧ (envHd ρ').length ≤ lenCap (envTl ρ') ∧
          ∀ x ∈ (envHd ρ').take Kc, ElemOK (envTl ρ') x)
      (.foldM Kc (.var .zero) .nil (.ret (.cons (.var .zero) (.var (.succ .zero)))))
      (fun ρ' rev =>
        rev.length = min Kc (envHd ρ').length ∧ rev.length ≤ lenCap (envTl ρ') ∧
          ∀ x ∈ rev, ElemOK (envTl ρ') x) 0 := by
    refine (SessOK.foldM (w := w) (enc := aEnc ℓ Pt) (A := A) (W := Wd) (Bl := 0) (Bz := 0) (Bf := 0)
      Kc (.var .zero) .nil (.ret (.cons (.var .zero) (.var (.succ .zero))))
      (ElemOK := fun ρ' x => ElemOK (envTl ρ') x)
      (Inv := fun ρ' j acc => acc.length = j ∧ ∀ x ∈ acc, ElemOK (envTl ρ') x)
      hKc
      (fun ρ' h _ => ⟨by trivial, le_rfl, by cases ρ'; exact h.2.2⟩)
      (fun _ _ _ => ⟨by trivial, le_rfl, rfl, fun _ hx => (List.not_mem_nil hx).elim⟩)
      (fun j hj => SessOK.ret A Wd (e := .cons (.var .zero) (.var (.succ .zero)))
        (fun ρ'' h _ => ⟨trivial, trivial, by
          rcases ρ'' with _ | ⟨_, _ | ⟨acc, _⟩⟩
          change acc.length + 1 < 2 ^ w
          have hacc : acc.length = j := h.2.2.1
          rw [hacc]; exact hKc1 (j + 1) (by omega)⟩)
        (fun ρ'' h _ => by
          rcases ρ'' with _ | ⟨x, _ | ⟨acc, _⟩⟩
          exact ⟨by have hacc : acc.length = j := h.2.2.1
                    change acc.length + 1 = j + 1; omega,
            fun z hz => by
              rcases List.mem_cons.mp hz with rfl | hz
              · exact h.2.1
              · exact h.2.2.2 z hz⟩)
        (fun _ _ _ => le_rfl))).conseq
      (fun _ h => h)
      (fun ρ' y h hy => by
        rcases ρ' with _ | ⟨orig, ρ⟩
        refine ⟨hy.1, ?_, hy.2⟩
        have hm : min Kc orig.length ≤ orig.length := Nat.min_le_right _ _
        have hlen : y.length = min Kc orig.length := hy.1
        rw [hlen]
        exact hm.trans h.2.1)
      (by simp)
  have hstep : SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ3 : Env (u :: .list a :: .list a :: Γ) =>
        P (envTl (envTl (envTl ρ3))) ∧
        ((envHd (envTl ρ3)).length = min Kc (envHd (envTl (envTl ρ3))).length ∧
          (envHd (envTl ρ3)).length ≤ lenCap (envTl (envTl (envTl ρ3))) ∧
          ∀ x ∈ envHd (envTl ρ3), ElemOK (envTl (envTl (envTl ρ3))) x) ∧
        Inv (envTl (envTl (envTl ρ3))) 0 (envHd ρ3))
      (.foldM Kc (.var (.succ .zero)) (.var .zero) ((lRE I hw0 f).renameM
          (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ (.succ v)))))))
      (fun ρ3 y => ∃ n, n ≤ Kc ∧ n ≤ lenCap (envTl (envTl (envTl ρ3))) ∧
        Inv (envTl (envTl (envTl ρ3))) n y) (Kc * Bf) := by
    refine (SessOK.foldM (w := w) (enc := aEnc ℓ Pt) (A := A) (W := Wd) (Bl := 0) (Bz := 0) (Bf := Bf)
      Kc (.var (.succ .zero)) (.var .zero) _
      (ElemOK := fun ρ3 x => ElemOK (envTl (envTl (envTl ρ3))) x)
      (Inv := fun ρ3 j acc => Inv (envTl (envTl (envTl ρ3))) j acc)
      hKc
      (fun ρ3 h _ => ⟨by trivial, le_rfl, fun x hx => by
        rcases ρ3 with _ | ⟨_, _ | ⟨rev, _⟩⟩
        exact h.2.1.2.2 x (List.mem_of_mem_take hx)⟩)
      (fun ρ3 h _ => ⟨by trivial, le_rfl, by
        rcases ρ3 with _ | ⟨_, _⟩; exact h.2.2⟩)
      (fun j hj => (hf j hj).renameM _ fun ρ'' h hρ'' => by
        rcases ρ'' with _ | ⟨x, _ | ⟨acc, _ | ⟨z0, _ | ⟨rev, _ | ⟨orig, ρ⟩⟩⟩⟩⟩
        exact ⟨.cons x (.cons acc ρ), ⟨h.1.1, h.2.1, h.2.2⟩, ⟨hρ''.1, hρ''.2.1, hρ''.2.2.2.2.2⟩,
          fun _ v => by rcases v with _ | (_ | v) <;> rfl,
          fun _ hy => hy⟩)).conseq
      (fun _ h => h)
      (fun ρ3 y h hy => by
        rcases ρ3 with _ | ⟨_, _ | ⟨rev, _⟩⟩
        exact ⟨min Kc rev.length, Nat.min_le_left _ _, (Nat.min_le_right _ _).trans h.2.1.2.1, hy⟩)
      (by simp)
  have hinner : SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ2 : Env (.list a :: .list a :: Γ) =>
        (P (envTl (envTl ρ2)) ∧ (envHd (envTl ρ2)).length ≤ lenCap (envTl (envTl ρ2)) ∧
          ∀ x ∈ (envHd (envTl ρ2)).take Kc, ElemOK (envTl (envTl ρ2)) x) ∧
        (envHd ρ2).length = min Kc (envHd (envTl ρ2)).length ∧ (envHd ρ2).length ≤ lenCap (envTl (envTl ρ2)) ∧
          ∀ x ∈ envHd ρ2, ElemOK (envTl (envTl ρ2)) x)
      (.bind (lRE I hw0 ez).wk2 (.foldM Kc (.var (.succ .zero)) (.var .zero) ((lRE I hw0 f).renameM
            (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ (.succ v))))))))
      (fun ρ2 y => ∃ n, n ≤ Kc ∧ n ≤ lenCap (envTl (envTl ρ2)) ∧ Inv (envTl (envTl ρ2)) n y) (Bz + Kc * Bf) :=
    SessOK.bind
      (hz.renameM (fun _ v => .succ (.succ v))
        (P' := fun ρ2 : Env (.list a :: .list a :: Γ) =>
          (P (envTl (envTl ρ2)) ∧ (envHd (envTl ρ2)).length ≤ lenCap (envTl (envTl ρ2)) ∧
            ∀ x ∈ (envHd (envTl ρ2)).take Kc, ElemOK (envTl (envTl ρ2)) x) ∧
          (envHd ρ2).length = min Kc (envHd (envTl ρ2)).length ∧ (envHd ρ2).length ≤ lenCap (envTl (envTl ρ2)) ∧
            ∀ x ∈ envHd ρ2, ElemOK (envTl (envTl ρ2)) x)
        (Q' := fun ρ2 v => Inv (envTl (envTl ρ2)) 0 v)
        fun ρ2 h hρ2 => by
          rcases ρ2 with _ | ⟨_, _ | ⟨_, ρ⟩⟩
          exact ⟨ρ, h.1.1, hρ2.2.2, fun _ _ => rfl, fun _ hy => hy⟩)
      (hstep.conseq (fun ρ3 h => by
        rcases ρ3 with _ | ⟨z0, _ | ⟨rev, _ | ⟨orig, ρ⟩⟩⟩
        exact ⟨h.1.1.1, h.1.2, h.2⟩) (fun _ _ _ hy => hy) le_rfl)
  exact (SessOK.bind hl (SessOK.bind hrev hinner)) <~ (by omega)

/-! ### `aeadEncExpr` and `fsSendExpr` (macro 9 of 16) -/

set_option maxHeartbeats 600000 in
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
        1377 * (6 * (capRaw / 32)) + 260000) := by
  have hHeadEnc : FitsBytesHead w ℓ capEnc := by
    unfold FitsBytesHead at hHead ⊢
    exact fits_mono (Nat.mul_le_mul_left (16 * w) (by omega)) hHead
  have hHeadRaw : FitsBytesHead w ℓ capRaw := by
    unfold FitsBytesHead at hHead ⊢
    exact fits_mono (Nat.mul_le_mul_left (16 * w) (by omega)) hHead
  let argT : Ty (atomicSig ℓ Pt) := .prod BV256 (.prod (.prod (.prod .nat fig8HdrT) lpubT) PlainT)
  let mksT : Ty (atomicSig ℓ Pt) := .prod BV256 (.prod BV256 (.prod BV128 U32))
  let Γ₀ : List (Ty (atomicSig ℓ Pt)) := [argT, .prod IdKey IdKey]
  let Γ₁ : List (Ty (atomicSig ℓ Pt)) := mksT :: Γ₀
  let u32Lit0 : SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0 (opPure ℓ Pt C Dh encPt encT lam (.u32Lit 0#32) .unit))
      (fun _ _ => True) 5000 :=
    (liftReE_opPure_ok (A := A) (Q := fun _ _ => True) (Bo := 5000) (.u32Lit 0#32) qb
      (liftReE_unit (hw0 := hw0) P) fun _ _ _ _ _ => by
        have hio : (atomicPureOps ℓ Pt).ioW (.u32Lit 0#32) () = 2 := rfl
        have hc : (atomicPureOps ℓ Pt).cost (.u32Lit 0#32) = 1 := rfl
        have hs : compSz ℓ Pt w (.u32Lit 0#32) () = 2 := rfl
        refine ⟨valFitsW_u32 hw _, ?_, ?_, trivial⟩
        · rw [hio]; exact fits_opFitsK_mul hw (by norm_num)
        · rw [hc, hs]; omega) <~T (by omega)
  have hmks : SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0 (opSym ℓ Pt C Dh encPt encT lam .deriveMsgKeys
          (.pair (.fst (.var .zero)) (.pair (opPure ℓ Pt C Dh encPt encT lam (.u32Lit 0#32) .unit)
              (.some (.fst (.snd (.snd (.snd (.fst (.snd (.var .zero))))))))))))
      (fun _ _ => True) (5000 + qb.qDerive) :=
    (liftReE_op_sym (hw0 := hw0) .deriveMsgKeys (liftReE_pair (hw0 := hw0)
        (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P (.fst (.var .zero)) rfl
          (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))
        (liftReE_pair (hw0 := hw0) u32Lit0 (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P
            (.some (.fst (.snd (.snd (.snd (.fst (.snd (.var .zero))))))))
            rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))))
      (Bq := qb.qDerive) (fun _ x _ _ _ => qb.ok_derive x)
      (fun _ _ y _ _ _ _ => ⟨⟨valFitsW_bv256 hw y.1, valFitsW_bv256 hw y.2.1,
        valFitsW_bv128 hw y.2.2.1, valFitsW_u32 hw y.2.2.2⟩, trivial⟩)) <~T (by omega)
  let P₁ : Env Γ₁ → Prop := fun ρ' => P (envTl ρ')
  have hct : SessOK w (aEnc ℓ Pt) A Wd P₁ (lRE I hw0 (opSym ℓ Pt C Dh encPt encT lam .aes256CbcEnc
          (.pair (.fst (.var .zero)) (.pair (.fst (.snd (.snd (.var .zero))))
              (.snd (.snd (.var (.succ .zero))))))))
      (fun _ y => y.length ≤ capEnc) qb.qAesEnc :=
    (liftReE_op_sym (hw0 := hw0) .aes256CbcEnc (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₁
        (.pair (.fst (.var .zero)) (.pair (.fst (.snd (.snd (.var .zero)))) (.snd (.snd (.var (.succ .zero))))))
        rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))
      (Bq := qb.qAesEnc) (fun _ x _ _ _ => qb.ok_aesEnc x)
      (fun _ x y _ _ _ hy =>
        have hlen := pa.aesEnc_len x y hy
        ⟨valFitsW_bytes 32 y (fitsBytesHead_bytes hw hHeadEnc (by omega)), hlen⟩)) <~ (by omega)
  have hsrk : SessOK w (aEnc ℓ Pt) A Wd P₁ (lRE I hw0
        (.caseOpt (.snd (.snd (.fst (.fst (.snd (.var (.succ .zero)))))))
          (pkLitExpr ℓ Pt C Dh encPt encT lam dummyKey)
          (opPtEncPk ℓ Pt C Dh encPt encT lam (.var .zero))))
      (fun _ _ => True) (max 160000 qb.qPtEnc) :=
    (liftReE_caseOpt (hw0 := hw0) (Qa := fun _ _ => True) (Q := fun _ _ => True) (Bbody := max 160000 qb.qPtEnc)
      (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₁ (.snd (.snd (.fst (.fst (.snd (.var (.succ .zero)))))))
        rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))
      (fun _ _ _ _ => trivial)
      ((pkLitExpr_ok hw qb P₁ dummyKey).conseq (fun _ h => h.1) (fun _ _ _ _ => trivial) (Nat.le_max_left _ _))
      ((liftReE_op_ptEnc (hw0 := hw0) (liftReE_var (hw0 := hw0) (fun ρ'' => P₁ (envTl ρ'') ∧ True) .zero)
        (Bq := qb.qPtEnc) (fun _ x _ _ _ => qb.ok_ptEnc x)
        (fun _ _ y _ _ _ _ => ⟨valFitsW_pk hw y, trivial⟩)) <~T
        (by rw [Nat.zero_add]; exact Nat.le_max_right _ _))) <~T (by omega)
  let idsE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ₁ (.prod IdKey IdKey) :=
    .ite (.eqN (.modK 2 (.fst (.snd (.fst (.fst (.snd (.var (.succ .zero)))))))) (.nat 1))
      (.var (.succ (.succ .zero)))
      (.pair (.snd (.var (.succ (.succ .zero)))) (.fst (.var (.succ (.succ .zero)))))
  have hids : SessOK w (aEnc ℓ Pt) A Wd P₁ (lRE I hw0 idsE) (fun _ _ => True) 0 :=
    (liftReE_ite (hw0 := hw0) (Q := fun _ _ => True) (Bbody := 0) (liftReE_eqN (hw0 := hw0)
        (liftReE_modK (hw0 := hw0) 2 (fits_const_le hw (by norm_num))
          (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₁
            (.fst (.snd (.fst (.fst (.snd (.var (.succ .zero))))))) rfl
            (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork])))
        (liftReE_nat (hw0 := hw0) P₁ 1 (fits_const_le hw (by norm_num))))
      (liftReE_var (hw0 := hw0) P₁ (.succ (.succ .zero)) |>.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₁
        (.pair (.snd (.var (.succ (.succ .zero)))) (.fst (.var (.succ (.succ .zero))))) rfl
        (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]) |>.conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)) <~T (by omega)
  have hu8 : SessOK w (aEnc ℓ Pt) A Wd P₁ (lRE I hw0
        (opPure ℓ Pt C Dh encPt encT lam (.u8Lit currentVersion) .unit))
      (fun _ _ => True) 5000 :=
    (liftReE_opPure_ok (A := A) (Q := fun _ _ => True) (Bo := 5000) (.u8Lit currentVersion) qb
      (liftReE_unit (hw0 := hw0) P₁) fun _ _ _ _ _ => by
        have hio : (atomicPureOps ℓ Pt).ioW (.u8Lit currentVersion) () = 2 := rfl
        have hc : (atomicPureOps ℓ Pt).cost (.u8Lit currentVersion) = 1 := rfl
        have hs : compSz ℓ Pt w (.u8Lit currentVersion) () = 2 := rfl
        refine ⟨valFitsW_u8 hw _, ?_, ?_, trivial⟩
        · rw [hio]; exact fits_opFitsK_mul hw (by norm_num)
        · rw [hc, hs]; omega) <~T (by omega)
  have hcnt : SessOK w (aEnc ℓ Pt) A Wd P₁ (lRE I hw0 (opPure ℓ Pt C Dh encPt encT lam .u32OfNat
          (.sub (.fst (.fst (.fst (.snd (.var (.succ .zero)))))) (.nat 1))))
      (fun _ _ => True) 5000 :=
    (liftReE_opPure_ok (A := A) (Q := fun _ _ => True) (Bo := 5000) .u32OfNat qb
      (liftReE_of_qFree (hw0 := hw0) (Q := fun _ x => x < 2 ^ 60)
        (.sub (.fst (.fst (.fst (.snd (.var (.succ .zero)))))) (.nat 1)) rfl
        (fun _ _ _ => by dsimp only [exprFitsW]; exact ⟨trivial, fits_const_le hw (by norm_num)⟩)
        (fun ρ' hp _ => by
          rcases ρ' with _ | ⟨_, _ | ⟨arg, aux⟩⟩
          have hlt : arg.2.1.1.1 < 2 ^ 60 := hi (.cons arg aux) hp
          dsimp only [ReductionDsl.Expr.eval, Env.get]
          exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt)
        (fun _ _ _ => le_rfl))
      fun _ x _ hx _ => by
        have hbt : bits x ≤ 60 := bits_lt_pow60 hx
        have hio : (atomicPureOps ℓ Pt).ioW .u32OfNat x = bits x / 256 + 2 := rfl
        have hc : (atomicPureOps ℓ Pt).cost .u32OfNat = 1 := rfl
        have hs : compSz ℓ Pt w .u32OfNat x = bits x / 256 + 2 := rfl
        have hdiv : bits x / 256 = 0 := by omega
        refine ⟨valFitsW_u32 hw _, ?_, ?_, trivial⟩
        · rw [hio, hdiv]; exact fits_opFitsK_mul hw (by norm_num)
        · rw [hc, hs, hdiv]; omega) <~T
        (by rw [Nat.zero_add])
  let rawE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ₁ (B 32) :=
    opSym ℓ Pt C Dh encPt encT lam .signalMsgEncode
      (.pair (.pair (opPure ℓ Pt C Dh encPt encT lam (.u8Lit currentVersion) .unit)
          (.pair (.caseOpt (.snd (.snd (.fst (.fst (.snd (.var (.succ .zero)))))))
              (pkLitExpr ℓ Pt C Dh encPt encT lam dummyKey)
              (opPtEncPk ℓ Pt C Dh encPt encT lam (.var .zero)))
            (.pair (opPure ℓ Pt C Dh encPt encT lam .u32OfNat
                (.sub (.fst (.fst (.fst (.snd (.var (.succ .zero)))))) (.nat 1)))
              (.fst (.snd (.fst (.snd (.var (.succ .zero)))))))))
        (.pair (opSym ℓ Pt C Dh encPt encT lam .aes256CbcEnc (.pair (.fst (.var .zero))
              (.pair (.fst (.snd (.snd (.var .zero)))) (.snd (.snd (.var (.succ .zero)))))))
          (.pair (.fst (.snd (.snd (.fst (.snd (.var (.succ .zero)))))))
            (.pair (.snd (.snd (.snd (.snd (.fst (.snd (.var (.succ .zero))))))))
              (.pair (.fst idsE) (.pair (.snd idsE) (.fst (.snd (.var .zero)))))))))
  have hraw : SessOK w (aEnc ℓ Pt) A Wd P₁ (lRE I hw0 rawE) (fun _ raw => raw.length ≤ capRaw)
      (10000 + max 160000 qb.qPtEnc + qb.qAesEnc +
        (qb.qSigEncSlope * (capEnc + pqB + addrB) + qb.qSigEncBase)) := by
    refine (liftReE_op_sym (hw0 := hw0) .signalMsgEncode (liftReE_pair (hw0 := hw0) (liftReE_pair (hw0 := hw0) hu8
          (liftReE_pair (hw0 := hw0) hsrk (liftReE_pair (hw0 := hw0) hcnt
              (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₁ (.fst (.snd (.fst (.snd (.var (.succ .zero))))))
                rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork])))))
        (liftReE_pair (hw0 := hw0) hct (liftReE_pair (hw0 := hw0) (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₁
              (.fst (.snd (.snd (.fst (.snd (.var (.succ .zero)))))))
              rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))
            (liftReE_pair (hw0 := hw0) (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₁
                (.snd (.snd (.snd (.snd (.fst (.snd (.var (.succ .zero))))))))
                rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))
              (liftReE_pair (hw0 := hw0) (liftReE_fst (hw0 := hw0) hids)
                (liftReE_pair (hw0 := hw0) (liftReE_snd (hw0 := hw0) hids)
                  (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₁ (.fst (.snd (.var .zero)))
                    rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))))))))
      (Bq := qb.qSigEncSlope * (capEnc + pqB + addrB) + qb.qSigEncBase)
      (fun ρ' x hp hqx _ => by
        rcases x with ⟨hdr, ct, pq, addr, idA, idB, mk⟩
        have hpb := hpub (envTl ρ') hp
        have hctL : ct.length ≤ capEnc := hqx.2.1
        have hpqEq : pq = (envHd (envTl ρ')).2.1.2.2.1 := by
          dsimp only [Γ₁, mksT, Γ₀, argT] at ρ'
          rcases ρ' with _ | ⟨_, _ | ⟨arg, aux⟩⟩; exact hqx.2.2.1
        have haddrEq : addr = (envHd (envTl ρ')).2.1.2.2.2.2 := by
          dsimp only [Γ₁, mksT, Γ₀, argT] at ρ'
          rcases ρ' with _ | ⟨_, _ | ⟨arg, aux⟩⟩; exact hqx.2.2.2.1
        have hpqL : pq.length ≤ pqB := by rw [hpqEq]; exact hpb.1
        have haddrL : optBytesLen addr ≤ addrB := by rw [haddrEq]; exact hpb.2
        have hq := qb.ok_sigEnc hdr ct pq addr idA idB mk
        have hmul : qb.qSigEncSlope * (ct.length + pq.length + optBytesLen addr) ≤
            qb.qSigEncSlope * (capEnc + pqB + addrB) :=
          Nat.mul_le_mul_left _ (by omega)
        omega)
      (fun _ x y _ _ _ hy =>
        have hlen := pa.sigEnc_len x y hy
        ⟨valFitsW_bytes 32 y (fitsBytesHead_bytes hw hHeadRaw (by omega)), hlen⟩)) <~ (by omega)
  let Γ₂ : List (Ty (atomicSig ℓ Pt)) := B 32 :: Γ₁
  let P₂ : Env Γ₂ → Prop := fun ρ2 => (envHd ρ2).length ≤ capRaw
  have hlen_op : SessOK w (aEnc ℓ Pt) A Wd P₂ (lRE I hw0
        (opPure ℓ Pt C Dh encPt encT lam (.bytesLen 32) (.var .zero)))
      (fun ρ2 m => m = (envHd ρ2).length ∧ m ≤ capRaw)
      (1377 * (capRaw / 32) + 1377 * (capRaw / 256) + 20000) :=
    (liftReE_opPure_ok (A := A) (Q := fun (ρ2 : Env Γ₂) (m : ℕ) =>
        m = (envHd ρ2).length ∧ m ≤ capRaw)
      (Bo := 1377 * (capRaw / 32) + 1377 * (capRaw / 256) + 20000) (.bytesLen 32) qb
      (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₂ (.var .zero) rfl
        (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))
      fun ρ2 raw hp hq _ => by
        have hr0 : raw = envHd ρ2 := by
          dsimp only [Γ₂, Γ₁, mksT, Γ₀, argT] at ρ2; rcases ρ2 with _ | ⟨_, _⟩; exact hq
        have hr : raw.length ≤ capRaw := by rw [hr0]; exact hp
        have hbl : bits raw.length ≤ raw.length + 1 := bits_le_succ' raw.length
        have hfit : Fits w raw.length :=
          fits_mono (by omega : raw.length ≤ 9 * raw.length + 1) (fitsBytesHead_bytes hw hHeadRaw (by omega))
        have hio : (atomicPureOps ℓ Pt).ioW (.bytesLen 32) raw =
            ((raw.length + 31) / 32 + 1) + (bits raw.length / 256 + 1) := rfl
        have hc : (atomicPureOps ℓ Pt).cost (.bytesLen 32) = 8 := rfl
        have hs : compSz ℓ Pt w (.bytesLen 32) raw = (atomicPureOps ℓ Pt).ioW (.bytesLen 32) raw := rfl
        refine ⟨hfit, fitsBytesHead_io hHeadRaw (by rw [hio]; omega),
          by rw [hc, hs, hio]; omega, by rw [hr0]; rfl, hr⟩) <~ (by rw [Nat.zero_add])
  have hn_op : SessOK w (aEnc ℓ Pt) A Wd P₂ (lRE I hw0
        (.sub (opPure ℓ Pt C Dh encPt encT lam (.bytesLen 32) (.var .zero)) (.nat 8)))
      (fun ρ2 m => m = (envHd ρ2).length - 8 ∧ m ≤ capRaw)
      (1377 * (capRaw / 32) + 1377 * (capRaw / 256) + 20000) :=
    (liftReE_sub (hw0 := hw0) hlen_op (liftReE_nat (hw0 := hw0) P₂ 8 (fits_const_le hw (by norm_num)))).conseq
      (fun _ h => h) (fun _ _ _ h => by
        rcases h with ⟨a, b, ha, hb, rfl⟩
        change b = 8 at hb; subst hb
        exact ⟨by rw [ha.1], Nat.le_trans (Nat.sub_le a 8) ha.2⟩) (by rw [Nat.add_zero])
  have hser : SessOK w (aEnc ℓ Pt) A Wd P₂ (lRE I hw0 (opPure ℓ Pt C Dh encPt encT lam (.bytesTake 32)
          (.pair (.sub (opPure ℓ Pt C Dh encPt encT lam (.bytesLen 32) (.var .zero)) (.nat 8)) (.var .zero))))
      (fun _ ser => ser.length ≤ capRaw)
      (1377 * (3 * (capRaw / 32)) + 1377 * (2 * (capRaw / 256)) + 80000) :=
    (liftReE_opPure_ok (A := A) (Q := fun _ ser => ser.length ≤ capRaw)
      (Bo := 1377 * (2 * (capRaw / 32)) + 1377 * (capRaw / 256) + 60000) (.bytesTake 32) qb
      (liftReE_pair (hw0 := hw0) hn_op (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₂ (.var .zero) rfl
          (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork])))
      fun ρ2 p hp hq _ => by
        rcases p with ⟨n, raw⟩
        have hr0 : raw = envHd ρ2 := by
          dsimp only [Γ₂, Γ₁, mksT, Γ₀, argT] at ρ2; rcases ρ2 with _ | ⟨_, _⟩; exact hq.2
        have hr : raw.length ≤ capRaw := by rw [hr0]; exact hp
        have hn : n ≤ capRaw := hq.1.2
        have hbt : bits n ≤ n + 1 := bits_le_succ' n
        have htlen : (raw.take n).length ≤ capRaw :=
          (by rw [List.length_take]; exact Nat.min_le_right _ _ : (raw.take n).length ≤ raw.length).trans hr
        have hres : AtomicPureOp.eval ℓ Pt (.bytesTake 32) (n, raw) = raw.take n := rfl
        have hio : (atomicPureOps ℓ Pt).ioW (.bytesTake 32) (n, raw) =
            (1 + (bits n / 256 + 1) + ((raw.length + 31) / 32 + 1)) + (((raw.take n).length + 31) / 32 + 1) := rfl
        have hc : (atomicPureOps ℓ Pt).cost (.bytesTake 32) = 33 := rfl
        have hs : compSz ℓ Pt w (.bytesTake 32) (n, raw) = (atomicPureOps ℓ Pt).ioW (.bytesTake 32) (n, raw) := rfl
        have hbd : bits n / 256 ≤ capRaw / 256 + 1 := by
          have : bits n ≤ capRaw + 1 := Nat.le_trans hbt (Nat.add_le_add_right hn 1)
          have h1 : bits n / 256 ≤ (capRaw + 1) / 256 := Nat.div_le_div_right this
          omega
        have hd1 : (raw.length + 31) / 32 ≤ capRaw / 32 + 1 := by
          have := Nat.div_le_div_right (c := 32) (Nat.add_le_add_right hr 31)
          omega
        have hd2 : ((raw.take n).length + 31) / 32 ≤ capRaw / 32 + 1 := by
          have := Nat.div_le_div_right (c := 32) (Nat.add_le_add_right htlen 31)
          omega
        have hioLe : (atomicPureOps ℓ Pt).ioW (.bytesTake 32) (n, raw) ≤ capRaw / 256 + 2 * (capRaw / 32) + 7 := by
          rw [hio]; omega
        refine ⟨valFitsW_bytes 32 _ (by
            rw [hres]; exact fitsBytesHead_bytes hw hHeadRaw (by omega)),
          fitsBytesHead_io hHeadRaw (by omega),
          by rw [hc, hs]; omega, by rw [hres]; exact htlen⟩) <~ (by omega)
  have hdrop : SessOK w (aEnc ℓ Pt) A Wd P₂ (lRE I hw0 (opPure ℓ Pt C Dh encPt encT lam (.bytesDrop 32)
          (.pair (.sub (opPure ℓ Pt C Dh encPt encT lam (.bytesLen 32) (.var .zero)) (.nat 8)) (.var .zero))))
      (fun _ bs => bs.length ≤ 8)
      (1377 * (2 * (capRaw / 32)) + 1377 * (2 * (capRaw / 256)) + 80000) :=
    (liftReE_opPure_ok (A := A) (Q := fun _ bs => bs.length ≤ 8)
      (Bo := 1377 * (capRaw / 32) + 1377 * (capRaw / 256) + 60000) (.bytesDrop 32) qb
      (liftReE_pair (hw0 := hw0) hn_op (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₂ (.var .zero) rfl
          (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork])))
      fun ρ2 p hp hq _ => by
        rcases p with ⟨n, raw⟩
        have hr0 : raw = envHd ρ2 := by
          dsimp only [Γ₂, Γ₁, mksT, Γ₀, argT] at ρ2; rcases ρ2 with _ | ⟨_, _⟩; exact hq.2
        have hr : raw.length ≤ capRaw := by rw [hr0]; exact hp
        have hne : n = raw.length - 8 := by
          have h1 : n = (envHd ρ2).length - 8 := hq.1.1
          rw [h1, hr0]
        have hdlen : (raw.drop n).length ≤ 8 := by rw [List.length_drop, hne]; omega
        have hres : AtomicPureOp.eval ℓ Pt (.bytesDrop 32) (n, raw) = raw.drop n := rfl
        have hbt : bits n ≤ n + 1 := bits_le_succ' n
        have hio : (atomicPureOps ℓ Pt).ioW (.bytesDrop 32) (n, raw) =
            (1 + (bits n / 256 + 1) + ((raw.length + 31) / 32 + 1)) + (((raw.drop n).length + 31) / 32 + 1) := rfl
        have hc : (atomicPureOps ℓ Pt).cost (.bytesDrop 32) = 33 := rfl
        have hs : compSz ℓ Pt w (.bytesDrop 32) (n, raw) = (atomicPureOps ℓ Pt).ioW (.bytesDrop 32) (n, raw) := rfl
        have hn : n ≤ capRaw := by rw [hne]; exact (Nat.sub_le _ _).trans hr
        have hbd : bits n / 256 ≤ capRaw / 256 + 1 := by
          have : bits n ≤ capRaw + 1 := Nat.le_trans hbt (Nat.add_le_add_right hn 1)
          have h1 : bits n / 256 ≤ (capRaw + 1) / 256 := Nat.div_le_div_right this
          omega
        have hd1 : (raw.length + 31) / 32 ≤ capRaw / 32 + 1 := by
          have := Nat.div_le_div_right (c := 32) (Nat.add_le_add_right hr 31)
          omega
        have hd2 : ((raw.drop n).length + 31) / 32 ≤ 2 := by omega
        have hioLe : (atomicPureOps ℓ Pt).ioW (.bytesDrop 32) (n, raw) ≤ capRaw / 256 + capRaw / 32 + 7 := by
          rw [hio]; omega
        refine ⟨valFitsW_bytes 32 _ (by
            rw [hres]
            exact fits_mono (by omega : 9 * (raw.drop n).length + 1 ≤ 73)
              (fits_const_le hw (by norm_num))),
          fitsBytesHead_io hHeadRaw (by omega),
          by rw [hc, hs]; omega, by rw [hres]; exact hdlen⟩) <~ (by omega)
  have htk8 : SessOK w (aEnc ℓ Pt) A Wd P₂ (lRE I hw0 (opPure ℓ Pt C Dh encPt encT lam (.bytesTakeK 32 8)
          (opPure ℓ Pt C Dh encPt encT lam (.bytesDrop 32)
            (.pair (.sub (opPure ℓ Pt C Dh encPt encT lam (.bytesLen 32) (.var .zero)) (.nat 8)) (.var .zero)))))
      (fun _ bs => bs.length ≤ 8)
      (1377 * (2 * (capRaw / 32)) + 1377 * (2 * (capRaw / 256)) + 142000) :=
    (liftReE_opPure_ok (A := A) (Q := fun _ bs => bs.length ≤ 8) (Bo := 62000)
      (.bytesTakeK 32 8) qb hdrop fun _ bs _ hbs _ => by
        have htlen : (bs.take 8).length ≤ 8 := List.length_take_le 8 bs
        have hres : AtomicPureOp.eval ℓ Pt (.bytesTakeK 32 8) bs = bs.take 8 := rfl
        have hio : (atomicPureOps ℓ Pt).ioW (.bytesTakeK 32 8) bs =
            ((bs.length + 31) / 32 + 1) + (((bs.take 8).length + 31) / 32 + 1) := rfl
        have hc : (atomicPureOps ℓ Pt).cost (.bytesTakeK 32 8) = 40 := rfl
        have hs : compSz ℓ Pt w (.bytesTakeK 32 8) bs = (atomicPureOps ℓ Pt).ioW (.bytesTakeK 32 8) bs := rfl
        have hioLe : (atomicPureOps ℓ Pt).ioW (.bytesTakeK 32 8) bs ≤ 4 := by rw [hio]; omega
        refine ⟨valFitsW_bytes (ℓ := ℓ) (Pt := Pt) 32 _ (by
            rw [hres]
            exact fits_mono (by omega : 9 * (bs.take 8).length + 1 ≤ 73)
              (fits_const_le hw (by norm_num))),
          fits_mono (Nat.mul_le_mul_left (opFitsK * w) (by omega))
            (fits_opFitsK_mul hw (by norm_num : 16 * 5 ≤ 2 ^ 50)),
          by rw [hc, hs]; omega, by rw [hres]; exact htlen⟩) <~ (by omega)
  have htag : SessOK w (aEnc ℓ Pt) A Wd P₂ (lRE I hw0 (opPure ℓ Pt C Dh encPt encT lam .bytesToU64Le
          (opPure ℓ Pt C Dh encPt encT lam (.bytesTakeK 32 8) (opPure ℓ Pt C Dh encPt encT lam (.bytesDrop 32)
              (.pair (.sub (opPure ℓ Pt C Dh encPt encT lam (.bytesLen 32) (.var .zero))
                (.nat 8)) (.var .zero))))))
      (fun _ _ => True)
      (1377 * (2 * (capRaw / 32)) + 1377 * (2 * (capRaw / 256)) + 159000) :=
    (liftReE_opPure_ok (A := A) (Q := fun _ _ => True) (Bo := 17000) .bytesToU64Le qb
      htk8 fun _ bs _ hbs _ => by
        have hio : (atomicPureOps ℓ Pt).ioW .bytesToU64Le bs = ((bs.length + 31) / 32 + 1) + 1 := rfl
        have hc : (atomicPureOps ℓ Pt).cost .bytesToU64Le = 8 := rfl
        have hs : compSz ℓ Pt w .bytesToU64Le bs = (atomicPureOps ℓ Pt).ioW .bytesToU64Le bs := rfl
        refine ⟨valFitsW_u64 hw _, fits_mono (Nat.mul_le_mul_left (opFitsK * w) (by rw [hio]; omega))
            (fits_opFitsK_mul hw (by norm_num : 16 * 4 ≤ 2 ^ 50)),
          by rw [hc, hs, hio]; omega, trivial⟩) <~T (by omega)
  have hsfx := (liftReE_pair (hw0 := hw0) (liftReE_pair (hw0 := hw0) hser htag)
    (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₂
      (.fst (.snd (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero)))))))))
      rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))).conseq
    (fun _ h => h) (fun _ _ _ hy => hy.1.1) (show _ ≤ 1377 * (6 * (capRaw / 32)) + 245000 by
      have hdiv : 4 * (capRaw / 256) ≤ capRaw / 32 := by omega
      omega)
  unfold aeadEncExpr
  refine (liftReE_letE (hw0 := hw0)
    (Qb := fun _ (c : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote) => c.1.1.length ≤ capRaw) hmks
    (liftReE_letE (hw0 := hw0)
      (Qb := fun _ (c : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote) => c.1.1.length ≤ capRaw)
      (hraw.conseq (fun ρ' h => h.1) (fun _ _ _ h => h) le_rfl)
      (hsfx.conseq (fun ρ2 h => h.2) (fun _ _ _ h => h) le_rfl))) <~ (by omega)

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
          1377 * (6 * (capRaw / 32)) + 260000)) := by
  let inT : Ty (atomicSig ℓ Pt) := .prod fsSendStT (.prod fig8HdrT (.prod lpubT PlainT))
  let P₁ : Env [.prod BV256 BV256, inT, .prod IdKey IdKey] → Prop := fun ρ' => P (envTl ρ')
  have hcg := chainGenExpr_ok hw qb
    (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P (.fst (.fst (.var .zero))) rfl
      (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork])
      |>.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
  let i1E : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [.prod BV256 BV256, inT, .prod IdKey IdKey] .nat :=
    .add (.snd (.fst (.var (.succ .zero)))) (.nat 1)
  have hi1 : SessOK w (aEnc ℓ Pt) A Wd P₁ (lRE I hw0 i1E)
      (fun ρ' n => n = (envHd (envTl ρ')).1.2 + 1 ∧ n < 2 ^ 60) 0 :=
    liftReE_of_qFree (hw0 := hw0) i1E rfl
      (fun ρ' hp _ => by
        have hi := hidx (envTl ρ') hp
        dsimp only [i1E, exprFitsW, ReductionDsl.Expr.eval]
        refine ⟨trivial, fits_const_le hw (by norm_num), ?_⟩
        rcases ρ' with _ | ⟨_, _ | ⟨arg, aux⟩⟩
        have hlt : arg.1.2 + 1 < 2 ^ 60 := hidx (.cons arg aux) hp
        exact fits_mono (le_of_lt hlt) (fits_const_le hw (by norm_num)))
      (fun ρ' hp _ => by
        rcases ρ' with _ | ⟨_, _ | ⟨arg, aux⟩⟩
        exact ⟨rfl, hidx (.cons arg aux) hp⟩)
      (fun _ _ _ => le_rfl)
  let encArgE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [.prod BV256 BV256, inT, .prod IdKey IdKey]
      (.prod BV256 (.prod (.prod (.prod .nat fig8HdrT) lpubT) PlainT)) :=
    .pair (.snd (.var .zero))
      (.pair (.pair (.pair i1E (.fst (.snd (.var (.succ .zero))))) (.fst (.snd (.snd (.var (.succ .zero))))))
        (.snd (.snd (.snd (.var (.succ .zero))))))
  let Pf : Env ([(.prod BV256 (.prod (.prod (.prod .nat fig8HdrT) lpubT) PlainT)),
      .prod IdKey IdKey] : List (Ty (atomicSig ℓ Pt))) → Prop :=
    fun ρ => (envHd ρ).2.1.1.1 < 2 ^ 60 ∧ (envHd ρ).2.1.2.2.1.length ≤ pqB ∧
      optBytesLen (envHd ρ).2.1.2.2.2.2 ≤ addrB
  have harg : SessOK w (aEnc ℓ Pt) A Wd P₁ (lRE I hw0 encArgE) (fun ρ' x => x = encArgE.eval ρ') 0 :=
    liftReE_of_qFree (hw0 := hw0) encArgE rfl
      (fun ρ' hp _ => by
        rcases ρ' with _ | ⟨_, _ | ⟨arg, aux⟩⟩
        have hi : arg.1.2 + 1 < 2 ^ 60 := hidx (.cons arg aux) hp
        refine ⟨trivial, ⟨⟨⟨trivial, fits_const_le hw (by norm_num), ?_⟩, trivial⟩,
          trivial⟩, trivial⟩
        show Fits w (arg.1.2 + 1)
        exact fits_mono (le_of_lt hi)
          (fits_const_le hw (by norm_num)))
      (fun _ _ _ => rfl)
      (fun _ _ _ => le_rfl)
  have hct := liftReE_appAux (hw0 := hw0) (Pf := Pf) (.succ (.succ .zero)) harg
    (fun ρ' x hp hx => by
      subst hx
      rcases ρ' with _ | ⟨_, _ | ⟨arg, aux⟩⟩
      exact ⟨hidx (.cons arg aux) hp, hpub (.cons arg aux) hp⟩)
    (aeadEncExpr_ok hw qb pa (P := Pf) (fun _ h => h.1) (fun _ h => h.2) hHead)
  unfold fsSendExpr
  refine (liftReE_letE (hw0 := hw0) (Qb := fun (ρ : Env [inT, .prod IdKey IdKey])
        (res : ((fsSendStT (ℓ := ℓ) (Pt := Pt)).prod lctT).denote) =>
      res.1.2 = (envHd ρ).1.2 + 1 ∧ res.2.1 = (envHd ρ).1.2 + 1 ∧
      res.2.2.1.1.length ≤ capRaw)
    hcg
    ((liftReE_pair (hw0 := hw0) (liftReE_pair (hw0 := hw0)
        (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₁ (.fst (.var .zero)) rfl
          (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork])) hi1)
      (liftReE_pair (hw0 := hw0) hi1 hct)).conseq
      (fun _ h => h.1)
      (fun _ _ _ hy => ⟨hy.1.2.1, hy.2.1.1, by rcases hy.2.2 with ⟨_, _, hc⟩; exact hc⟩)
      le_rfl)) <~ (by omega)

/-! ### `aeadDecExpr` (additive zero-double-counting via `signalMsgParse_eval_sum_le`) -/

set_option maxHeartbeats 600000 in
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
        qb.qDerive + max 160000 qb.qPtEnc + qb.qMacBase + qb.qAesDecBase + 400000) := by
  have hHeadSer : FitsBytesHead w ℓ serB := by
    unfold FitsBytesHead at hHead ⊢
    exact fits_mono (Nat.mul_le_mul_left (16 * w) (by omega)) hHead
  let argT : Ty (atomicSig ℓ Pt) := .prod BV256 (.prod (.prod (.prod .nat fig8HdrT) lpubT) wireSaltCtT)
  let parsedT : Ty (atomicSig ℓ Pt) := signalParsedT
  let mksT : Ty (atomicSig ℓ Pt) := .prod BV256 (.prod BV256 (.prod BV128 U32))
  let Γ₀ := [argT, .prod IdKey IdKey]
  let Γ₁ := parsedT :: Γ₀
  let Γ₂ := mksT :: Γ₁
  have htake8 : (List.replicate 8 (0#8 : BitVec 8)).take 8 = List.replicate 8 0#8 := by decide
  have hcond : SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0 (opPure ℓ Pt C Dh encPt encT lam .bv256Eq
          (.pair (.snd (.snd (.snd (.var .zero)))) (.fst (.snd (.snd (.snd (.fst (.snd (.var .zero))))))))))
      (fun _ _ => True) 10000 :=
    (liftReE_opPure_ok (A := A) (Q := fun _ _ => True) (Bo := 10000) .bv256Eq qb
      (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P (.pair (.snd (.snd (.snd (.var .zero))))
          (.fst (.snd (.snd (.snd (.fst (.snd (.var .zero))))))))
        rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))
      fun _ x _ _ _ => by
        have hio : (atomicPureOps ℓ Pt).ioW .bv256Eq x = 4 := rfl
        have hc : (atomicPureOps ℓ Pt).cost .bv256Eq = 2 := rfl
        have hs : compSz ℓ Pt w .bv256Eq x = 4 := rfl
        refine ⟨trivial, ?_, ?_, trivial⟩
        · rw [hio]; exact fits_opFitsK_mul hw (by norm_num)
        · rw [hc, hs]; omega) <~T (by omega)
  have hlit8 : SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0
        (opPure ℓ Pt C Dh encPt encT lam (.bytesLit 8 (List.replicate 8 0#8)) .unit))
      (fun _ bs => bs = List.replicate 8 0#8) 28000 :=
    (liftReE_opPure_ok (A := A) (Q := fun _ bs => bs = List.replicate 8 0#8) (Bo := 28000)
      (.bytesLit 8 (List.replicate 8 0#8)) qb (liftReE_unit (hw0 := hw0) P)
      fun _ _ _ _ _ => by
        have hio : (atomicPureOps ℓ Pt).ioW (.bytesLit 8 (List.replicate 8 0#8)) () = 3 := by
          change 1 + ((List.length (List.replicate 8 (0#8 : BitVec 8)) + 31) / 32 + 1) = 3
          rw [List.length_replicate]
        have hc : (atomicPureOps ℓ Pt).cost (.bytesLit 8 (List.replicate 8 0#8)) = 16 := rfl
        have hs : compSz ℓ Pt w (.bytesLit 8 (List.replicate 8 0#8)) () = 3 := hio
        have hbl : (AtomicPureOp.eval ℓ Pt (.bytesLit 8 (List.replicate 8 0#8)) ()).length = 8 :=
          List.length_replicate
        refine ⟨valFitsW_bytes 8 _ (fits_const_le hw (by rw [hbl]; norm_num)), ?_, ?_, rfl⟩
        · rw [hio]; exact fits_opFitsK_mul hw (by norm_num)
        · rw [hc, hs]; omega) <~ (by omega)
  have happ8 : SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0 (opPure ℓ Pt C Dh encPt encT lam .bytesAppend8
          (.pair (.fst (.fst (.snd (.snd (.var .zero)))))
            (opPure ℓ Pt C Dh encPt encT lam (.bytesLit 8 (List.replicate 8 0#8)) .unit))))
      (fun ρ body => body = (envHd ρ).2.2.1.1 ++ List.replicate 8 0#8 ∧ body.length ≤ serB + 8)
      (1377 * (2 * (serB / 32)) + 44000) :=
    (liftReE_opPure_ok (A := A) (Q := fun (ρ : Env Γ₀) body => body = (envHd ρ).2.2.1.1 ++ List.replicate 8 0#8 ∧
        body.length ≤ serB + 8)
      (Bo := 1377 * (2 * (serB / 32)) + 16000) .bytesAppend8 qb
      (liftReE_pair (hw0 := hw0) (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P
          (.fst (.fst (.snd (.snd (.var .zero))))) rfl
          (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))
        hlit8)
      fun ρ p hp hq _ => by
        rcases p with ⟨s, rep⟩
        have hs' : s = (envHd ρ).2.2.1.1 := by dsimp only [Γ₀] at ρ; rcases ρ with _ | ⟨_, _⟩; exact hq.1
        have hr' : rep = List.replicate 8 0#8 := hq.2
        have hsl : s.length ≤ serB := by rw [hs']; exact hser ρ hp
        have hres : AtomicPureOp.eval ℓ Pt .bytesAppend8 (s, rep) = s ++ List.replicate 8 0#8 := by
          change s ++ rep.take 8 = _; rw [hr', htake8]
        have hlen : (s ++ List.replicate 8 0#8).length = s.length + 8 := by
          rw [List.length_append, List.length_replicate]
        have hio : (atomicPureOps ℓ Pt).ioW .bytesAppend8 (s, rep) =
            (1 + ((s.length + 31) / 32 + 1) + ((rep.length + 31) / 32 + 1)) +
              (((s ++ rep.take 8).length + 31) / 32 + 1) := rfl
        have hc : (atomicPureOps ℓ Pt).cost .bytesAppend8 = 2 := rfl
        have hcsz : compSz ℓ Pt w .bytesAppend8 (s, rep) = (atomicPureOps ℓ Pt).ioW .bytesAppend8 (s, rep) := rfl
        refine ⟨by
            rw [hres]; exact valFitsW_bytes 32 _ (fitsBytesHead_bytes hw hHeadSer (by omega)),
          ?_, ?_, by rw [hres, hs'], by rw [hres, hlen]; omega⟩
        · rw [hio, hr', htake8, List.length_replicate, hlen]
          exact fitsBytesHead_io hHeadSer (by omega)
        · rw [hc, hcsz, hio, hr', htake8, List.length_replicate, hlen]; omega) <~ (by omega)
  have hparse : SessOK w (aEnc ℓ Pt) A Wd P (lRE I hw0 (opPure ℓ Pt C Dh encPt encT lam .signalMsgParse
          (opPure ℓ Pt C Dh encPt encT lam .bytesAppend8 (.pair (.fst (.fst (.snd (.snd (.var .zero)))))
              (opPure ℓ Pt C Dh encPt encT lam (.bytesLit 8 (List.replicate 8 0#8)) .unit)))))
      (fun ρ y => match y with
        | none => True
        | some p => p.2.1.length + p.2.2.1.length + optBytesLen p.2.2.2 ≤
            (envHd ρ).2.2.1.1.length + 8)
      (1377 * (ℓ / 32) + 1377 * (4 * (serB / 32)) + 110000) :=
    (liftReE_opPure_ok (A := A)
      (Q := fun (ρ : Env Γ₀) y => match y with
        | none => True
        | some p => p.2.1.length + p.2.2.1.length + optBytesLen p.2.2.2 ≤
            (envHd ρ).2.2.1.1.length + 8)
      (Bo := 1377 * (ℓ / 32) + 1377 * (2 * (serB / 32)) + 66000)
      .signalMsgParse qb happ8 fun ρ body _ hq _ => by
        have hok := signalMsgParse_ok_le hw qb hHeadSer body hq.2
        have hmt := signalMsgParse_match_sum_le (ℓ := ℓ) (Pt := Pt) body
        have hbs : body.length = (envHd ρ).2.2.1.1.length + 8 := by
          rw [hq.1, List.length_append, List.length_replicate]
        refine ⟨hok.1, hok.2.1, signalMsgParse_cost_io_le body hq.2, ?_⟩
        revert hmt
        cases AtomicPureOp.eval ℓ Pt .signalMsgParse body with
        | none => intro _; trivial
        | some parsed => intro hsum; rwa [hbs] at hsum) <~ (by omega)
  let Bbody := 1377 * (2 * (serB / 32)) + 1377 * ((serB + 8) / w) +
    (qb.qMacSlope + max qb.qMacSlope qb.qAesDecSlope) * (serB + 8) +
    qb.qDerive + max 160000 qb.qPtEnc + qb.qMacBase + qb.qAesDecBase + 280000
  let idsE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ₂ (.prod IdKey IdKey) :=
    .ite (.eqN (.modK 2 (.fst (.snd (.fst (.fst (.snd (.var (.succ (.succ .zero))))))))) (.nat 1))
      (.var (.succ (.succ (.succ .zero))))
      (.pair (.snd (.var (.succ (.succ (.succ .zero))))) (.fst (.var (.succ (.succ (.succ .zero))))))
  let someE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ₁ (.opt PlainT) :=
    .letE (opSym ℓ Pt C Dh encPt encT lam .deriveMsgKeys (.pair (.fst (.var (.succ .zero)))
          (.pair (opPure ℓ Pt C Dh encPt encT lam (.u32Lit 0#32) .unit)
            (.some (.fst (.snd (.snd (.snd (.fst (.snd (.var (.succ .zero))))))))))))
      (.ite (.and (opSym ℓ Pt C Dh encPt encT lam .signalMsgVerifyMac
            (.pair (opPure ℓ Pt C Dh encPt encT lam .bytesAppend8
                (.pair (.fst (.fst (.snd (.snd (.var (.succ (.succ .zero)))))))
                  (opPure ℓ Pt C Dh encPt encT lam .u64LeBytes
                    (.snd (.fst (.snd (.snd (.var (.succ (.succ .zero))))))))))
              (.pair (.snd (.snd (.snd (.var (.succ .zero)))))
                (.pair (.fst idsE) (.pair (.snd idsE) (.fst (.snd (.var .zero))))))))
          (.and (opPure ℓ Pt C Dh encPt encT lam .u8Eq (.pair (.fst (.fst (.var (.succ .zero))))
                (opPure ℓ Pt C Dh encPt encT lam (.u8Lit currentVersion) .unit)))
            (.and (opPure ℓ Pt C Dh encPt encT lam .pkEq (.pair (.fst (.snd (.fst (.var (.succ .zero)))))
                  (.caseOpt (.snd (.snd (.fst (.fst (.snd (.var (.succ (.succ .zero))))))))
                    (pkLitExpr ℓ Pt C Dh encPt encT lam dummyKey)
                    (opPtEncPk ℓ Pt C Dh encPt encT lam (.var .zero)))))
              (.and (opPure ℓ Pt C Dh encPt encT lam .u32Eq (.pair (.fst (.snd (.snd (.fst (.var (.succ .zero))))))
                    (opPure ℓ Pt C Dh encPt encT lam .u32OfNat
                      (.sub (.fst (.fst (.fst (.snd (.var (.succ (.succ .zero))))))) (.nat 1)))))
                (.and (opPure ℓ Pt C Dh encPt encT lam .u32Eq
                    (.pair (.snd (.snd (.snd (.fst (.var (.succ .zero))))))
                      (.fst (.snd (.fst (.snd (.var (.succ (.succ .zero)))))))))
                  (.and (opPure ℓ Pt C Dh encPt encT lam (.bytesEq 32 32)
                      (.pair (.fst (.snd (.snd (.var (.succ .zero)))))
                        (.fst (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero))))))))))
                    (optBytesEqExpr ℓ Pt C Dh encPt encT lam (.snd (.snd (.snd (.var (.succ .zero)))))
                      (.snd (.snd (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero))))))))))))))))
        (opSym ℓ Pt C Dh encPt encT lam .aes256CbcDec (.pair (.fst (.var .zero))
            (.pair (.fst (.snd (.snd (.var .zero)))) (.fst (.snd (.var (.succ .zero)))))))
        .none)
  have hsome : SessOK w (aEnc ℓ Pt) A Wd (fun ρ' : Env Γ₁ => P (envTl ρ') ∧
        (envHd ρ').2.1.length + (envHd ρ').2.2.1.length +
          optBytesLen (envHd ρ').2.2.2 ≤ (envHd (envTl ρ')).2.2.1.1.length + 8)
      (lRE I hw0 someE)
      (fun _ _ => True) Bbody := by
    refine sessOK_envPointwise fun ρ₀ hρ₀ => ?_
    dsimp only [Γ₁, Γ₀, argT, parsedT] at ρ₀
    rcases ρ₀ with _ | ⟨p₀, _ | ⟨arg₀, aux₀⟩⟩
    rcases p₀ with ⟨hdr₀, ct₀, pq₀, addr₀⟩
    have hsum0 : ct₀.length + pq₀.length + optBytesLen addr₀ ≤ arg₀.2.2.1.1.length + 8 := hρ₀.2
    have hser0 : arg₀.2.2.1.1.length ≤ serB := hser (.cons arg₀ aux₀) hρ₀.1
    have hpub0 := hpub (.cons arg₀ aux₀) hρ₀.1
    let P₀ : Env Γ₁ → Prop := fun ρ' =>
      ρ' = .cons (hdr₀, ct₀, pq₀, addr₀) (.cons arg₀ aux₀) ∧ P (envTl ρ') ∧
        (envHd ρ').2.1.length + (envHd ρ').2.2.1.length +
          optBytesLen (envHd ρ').2.2.2 ≤ (envHd (envTl ρ')).2.2.1.1.length + 8
    have hu32Lit0 : SessOK w (aEnc ℓ Pt) A Wd P₀ (lRE I hw0 (opPure ℓ Pt C Dh encPt encT lam (.u32Lit 0#32) .unit))
        (fun _ _ => True) 5000 :=
      (liftReE_opPure_ok (A := A) (Q := fun _ _ => True) (Bo := 5000) (.u32Lit 0#32) qb
        (liftReE_unit (hw0 := hw0) P₀) fun _ _ _ _ _ => by
          have hio : (atomicPureOps ℓ Pt).ioW (.u32Lit 0#32) () = 2 := rfl
          have hc : (atomicPureOps ℓ Pt).cost (.u32Lit 0#32) = 1 := rfl
          have hs : compSz ℓ Pt w (.u32Lit 0#32) () = 2 := rfl
          refine ⟨valFitsW_u32 hw _, ?_, ?_, trivial⟩
          · rw [hio]; exact fits_opFitsK_mul hw (by norm_num)
          · rw [hc, hs]; omega) <~T (by omega)
    have hmks : SessOK w (aEnc ℓ Pt) A Wd P₀ (lRE I hw0 (opSym ℓ Pt C Dh encPt encT lam .deriveMsgKeys
            (.pair (.fst (.var (.succ .zero))) (.pair (opPure ℓ Pt C Dh encPt encT lam (.u32Lit 0#32) .unit)
                (.some (.fst (.snd (.snd (.snd (.fst (.snd (.var (.succ .zero)))))))))))))
        (fun _ _ => True) (5000 + qb.qDerive) :=
      (liftReE_op_sym (hw0 := hw0) .deriveMsgKeys (liftReE_pair (hw0 := hw0)
          (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₀ (.fst (.var (.succ .zero))) rfl
            (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))
          (liftReE_pair (hw0 := hw0) hu32Lit0 (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₀
              (.some (.fst (.snd (.snd (.snd (.fst (.snd (.var (.succ .zero)))))))))
              rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))))
        (Bq := qb.qDerive) (fun _ x _ _ _ => qb.ok_derive x)
        (fun _ _ y _ _ _ _ => ⟨⟨valFitsW_bv256 hw y.1, valFitsW_bv256 hw y.2.1,
          valFitsW_bv128 hw y.2.2.1, valFitsW_u32 hw y.2.2.2⟩, trivial⟩)) <~T (by omega)
    let P₂ : Env Γ₂ → Prop := fun ρ2 => P₀ (envTl ρ2)
    have htag8 : SessOK w (aEnc ℓ Pt) A Wd P₂ (lRE I hw0 (opPure ℓ Pt C Dh encPt encT lam .u64LeBytes
            (.snd (.fst (.snd (.snd (.var (.succ (.succ .zero)))))))))
        (fun _ bs => bs.length = 8) 16000 :=
      (liftReE_opPure_ok (A := A) (Q := fun _ bs => bs.length = 8) (Bo := 16000) .u64LeBytes qb
        (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₂ (.snd (.fst (.snd (.snd (.var (.succ (.succ .zero)))))))
          rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))
        fun _ tg _ _ _ => by
          have hl : (AtomicPureOp.eval ℓ Pt .u64LeBytes tg).length = 8 :=
            Computational.Proofs.ReductionDsl.Fig8Atomic.toLEBytes8_length tg
          have hio : (atomicPureOps ℓ Pt).ioW .u64LeBytes tg = 3 := by
            change 1 + (((AtomicPureOp.eval ℓ Pt .u64LeBytes tg).length + 31) / 32 + 1) = 3
            rw [hl]
          have hc : (atomicPureOps ℓ Pt).cost .u64LeBytes = 8 := rfl
          have hs : compSz ℓ Pt w .u64LeBytes tg = 3 := hio
          refine ⟨valFitsW_bytes 8 _ (fits_const_le hw (by rw [hl]; norm_num)), ?_, ?_, hl⟩
          · rw [hio]; exact fits_opFitsK_mul hw (by norm_num)
          · rw [hc, hs]; omega) <~ (by omega)
    have hfw : SessOK w (aEnc ℓ Pt) A Wd P₂ (lRE I hw0 (opPure ℓ Pt C Dh encPt encT lam .bytesAppend8
            (.pair (.fst (.fst (.snd (.snd (.var (.succ (.succ .zero)))))))
              (opPure ℓ Pt C Dh encPt encT lam .u64LeBytes
                (.snd (.fst (.snd (.snd (.var (.succ (.succ .zero)))))))))))
        (fun _ wbs => wbs.length ≤ arg₀.2.2.1.1.length + 8)
        (1377 * (2 * (serB / 32)) + 32000) :=
      (liftReE_opPure_ok (A := A) (Q := fun _ wbs => wbs.length ≤ arg₀.2.2.1.1.length + 8)
        (Bo := 1377 * (2 * (serB / 32)) + 16000) .bytesAppend8 qb
        (liftReE_pair (hw0 := hw0) (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₂
            (.fst (.fst (.snd (.snd (.var (.succ (.succ .zero)))))))
            rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))
          htag8)
        fun ρ2 p hp hq _ => by
          rcases p with ⟨s, tb⟩
          have hs' : s = arg₀.2.2.1.1 := by
            dsimp only [Γ₂, mksT] at ρ2; rcases ρ2 with _ | ⟨_, ρ1⟩
            have heq := hp.1; subst heq; exact hq.1
          have htb : tb.length = 8 := hq.2
          have hsl : s.length ≤ serB := by rw [hs']; exact hser0
          have hlen : (s ++ tb.take 8).length ≤ s.length + 8 := by rw [List.length_append, List.length_take]; omega
          have hio : (atomicPureOps ℓ Pt).ioW .bytesAppend8 (s, tb) =
              (1 + ((s.length + 31) / 32 + 1) + ((tb.length + 31) / 32 + 1)) +
                (((s ++ tb.take 8).length + 31) / 32 + 1) := rfl
          have hc : (atomicPureOps ℓ Pt).cost .bytesAppend8 = 2 := rfl
          have hcsz : compSz ℓ Pt w .bytesAppend8 (s, tb) = (atomicPureOps ℓ Pt).ioW .bytesAppend8 (s, tb) := rfl
          have hres : AtomicPureOp.eval ℓ Pt .bytesAppend8 (s, tb) = s ++ tb.take 8 := rfl
          have hlenS : (s ++ tb.take 8).length ≤ arg₀.2.2.1.1.length + 8 := by rw [← hs']; exact hlen
          refine ⟨valFitsW_bytes 32 _ (by
              rw [hres]; exact fitsBytesHead_bytes hw hHeadSer (by omega)),
            fitsBytesHead_io hHeadSer (by rw [hio, htb]; omega),
            by rw [hc, hcsz, hio, htb]; omega,
            by rw [hres]; exact hlenS⟩)
        |>.conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
    have hids : SessOK w (aEnc ℓ Pt) A Wd P₂ (lRE I hw0 idsE) (fun _ _ => True) 0 :=
      (liftReE_ite (hw0 := hw0) (Q := fun _ _ => True) (Bbody := 0) (liftReE_eqN (hw0 := hw0)
          (liftReE_modK (hw0 := hw0) 2 (fits_const_le hw (by norm_num))
            (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₂
              (.fst (.snd (.fst (.fst (.snd (.var (.succ (.succ .zero)))))))) rfl
              (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork])))
          (liftReE_nat (hw0 := hw0) P₂ 1 (fits_const_le hw (by norm_num))))
        (liftReE_var (hw0 := hw0) P₂ (.succ (.succ (.succ .zero))) |>.conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
        (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₂ (.pair (.snd (.var (.succ (.succ (.succ .zero)))))
            (.fst (.var (.succ (.succ (.succ .zero)))))) rfl
          (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]) |>.conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)) <~T (by omega)
    have hmac : SessOK w (aEnc ℓ Pt) A Wd P₂ (lRE I hw0 (opSym ℓ Pt C Dh encPt encT lam .signalMsgVerifyMac
            (.pair (opPure ℓ Pt C Dh encPt encT lam .bytesAppend8
                (.pair (.fst (.fst (.snd (.snd (.var (.succ (.succ .zero)))))))
                  (opPure ℓ Pt C Dh encPt encT lam .u64LeBytes
                    (.snd (.fst (.snd (.snd (.var (.succ (.succ .zero))))))))))
              (.pair (.snd (.snd (.snd (.var (.succ .zero)))))
                (.pair (.fst idsE) (.pair (.snd idsE) (.fst (.snd (.var .zero)))))))))
        (fun _ _ => True)
        (1377 * (2 * (serB / 32)) + 32000 +
          (qb.qMacSlope * (arg₀.2.2.1.1.length + 8 + optBytesLen addr₀) + qb.qMacBase)) :=
      (liftReE_op_sym (hw0 := hw0) .signalMsgVerifyMac (liftReE_pair (hw0 := hw0) hfw (liftReE_pair (hw0 := hw0)
            (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₂ (.snd (.snd (.snd (.var (.succ .zero))))) rfl
              (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))
            (liftReE_pair (hw0 := hw0) (liftReE_fst (hw0 := hw0) hids)
              (liftReE_pair (hw0 := hw0) (liftReE_snd (hw0 := hw0) hids)
                (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₂ (.fst (.snd (.var .zero))) rfl
                  (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))))))
        (Bq := qb.qMacSlope * (arg₀.2.2.1.1.length + 8 + optBytesLen addr₀) + qb.qMacBase)
        (fun ρ2 x hp hqx _ => by
          rcases x with ⟨wire, addr, idA, idB, mk⟩
          have ha : addr = addr₀ := by
            dsimp only [Γ₂, mksT] at ρ2; rcases ρ2 with _ | ⟨_, ρ1⟩
            have heq := hp.1; subst heq; exact hqx.2.1
          have hw' : wire.length ≤ arg₀.2.2.1.1.length + 8 := hqx.1
          have hq := qb.ok_mac wire addr idA idB mk
          have hmul : qb.qMacSlope * (wire.length + optBytesLen addr) ≤
              qb.qMacSlope * (arg₀.2.2.1.1.length + 8 + optBytesLen addr₀) :=
            Nat.mul_le_mul_left _ (by rw [ha]; omega)
          omega)
        (fun _ _ _ _ _ _ _ => ⟨trivial, trivial⟩)) <~T (by omega)
    have hsrk : SessOK w (aEnc ℓ Pt) A Wd P₂ (lRE I hw0
          (.caseOpt (.snd (.snd (.fst (.fst (.snd (.var (.succ (.succ .zero))))))))
            (pkLitExpr ℓ Pt C Dh encPt encT lam dummyKey)
            (opPtEncPk ℓ Pt C Dh encPt encT lam (.var .zero))))
        (fun _ _ => True) (max 160000 qb.qPtEnc) :=
      (liftReE_caseOpt (hw0 := hw0) (Qa := fun _ _ => True) (Q := fun _ _ => True) (Bbody := max 160000 qb.qPtEnc)
        (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₂
          (.snd (.snd (.fst (.fst (.snd (.var (.succ (.succ .zero))))))))
          rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))
        (fun _ _ _ _ => trivial)
        ((pkLitExpr_ok hw qb P₂ dummyKey).conseq (fun _ h => h.1) (fun _ _ _ _ => trivial) (Nat.le_max_left _ _))
        ((liftReE_op_ptEnc (hw0 := hw0) (liftReE_var (hw0 := hw0) (fun ρ3 => P₂ (envTl ρ3) ∧ True) .zero)
          (Bq := qb.qPtEnc) (fun _ x _ _ _ => qb.ok_ptEnc x)
          (fun _ _ y _ _ _ _ => ⟨valFitsW_pk hw y, trivial⟩)) <~T
          (by rw [Nat.zero_add]; exact Nat.le_max_right _ _))) <~T (by omega)
    have hu8Lit : SessOK w (aEnc ℓ Pt) A Wd P₂ (lRE I hw0
          (opPure ℓ Pt C Dh encPt encT lam (.u8Lit currentVersion) .unit))
        (fun _ _ => True) 5000 :=
      (liftReE_opPure_ok (A := A) (Q := fun _ _ => True) (Bo := 5000) (.u8Lit currentVersion) qb
        (liftReE_unit (hw0 := hw0) P₂) fun _ _ _ _ _ => by
          have hio : (atomicPureOps ℓ Pt).ioW (.u8Lit currentVersion) () = 2 := rfl
          have hc : (atomicPureOps ℓ Pt).cost (.u8Lit currentVersion) = 1 := rfl
          have hs : compSz ℓ Pt w (.u8Lit currentVersion) () = 2 := rfl
          refine ⟨valFitsW_u8 hw _, ?_, ?_, trivial⟩
          · rw [hio]; exact fits_opFitsK_mul hw (by norm_num)
          · rw [hc, hs]; omega) <~T (by omega)
    have hu8Eq : SessOK w (aEnc ℓ Pt) A Wd P₂ (lRE I hw0 (opPure ℓ Pt C Dh encPt encT lam .u8Eq
            (.pair (.fst (.fst (.var (.succ .zero))))
              (opPure ℓ Pt C Dh encPt encT lam (.u8Lit currentVersion) .unit))))
        (fun _ _ => True) 13000 :=
      (liftReE_opPure_ok (A := A) (Q := fun _ _ => True) (Bo := 8000) .u8Eq qb (liftReE_pair (hw0 := hw0)
          (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₂ (.fst (.fst (.var (.succ .zero)))) rfl
            (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))
          hu8Lit)
        fun _ x _ _ _ => by
          have hio : (atomicPureOps ℓ Pt).ioW .u8Eq x = 4 := rfl
          have hc : (atomicPureOps ℓ Pt).cost .u8Eq = 1 := rfl
          have hs : compSz ℓ Pt w .u8Eq x = 4 := rfl
          refine ⟨trivial, ?_, ?_, trivial⟩
          · rw [hio]; exact fits_opFitsK_mul hw (by norm_num)
          · rw [hc, hs]; omega) <~T (by omega)
    have hpkEq : SessOK w (aEnc ℓ Pt) A Wd P₂ (lRE I hw0 (opPure ℓ Pt C Dh encPt encT lam .pkEq
            (.pair (.fst (.snd (.fst (.var (.succ .zero)))))
              (.caseOpt (.snd (.snd (.fst (.fst (.snd (.var (.succ (.succ .zero))))))))
                (pkLitExpr ℓ Pt C Dh encPt encT lam dummyKey)
                (opPtEncPk ℓ Pt C Dh encPt encT lam (.var .zero))))))
        (fun _ _ => True) (max 160000 qb.qPtEnc + 12000) :=
      (liftReE_opPure_ok (A := A) (Q := fun _ _ => True) (Bo := 12000) .pkEq qb (liftReE_pair (hw0 := hw0)
          (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₂ (.fst (.snd (.fst (.var (.succ .zero))))) rfl
            (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))
          hsrk)
        fun _ x _ _ _ => by
          have hio : (atomicPureOps ℓ Pt).ioW .pkEq x = 6 := rfl
          have hc : (atomicPureOps ℓ Pt).cost .pkEq = 2 := rfl
          have hs : compSz ℓ Pt w .pkEq x = 6 := rfl
          refine ⟨trivial, ?_, ?_, trivial⟩
          · rw [hio]; exact fits_opFitsK_mul hw (by norm_num)
          · rw [hc, hs]; omega) <~T (by omega)
    have hu32c : SessOK w (aEnc ℓ Pt) A Wd P₂ (lRE I hw0 (opPure ℓ Pt C Dh encPt encT lam .u32OfNat
            (.sub (.fst (.fst (.fst (.snd (.var (.succ (.succ .zero))))))) (.nat 1))))
        (fun _ _ => True) 5000 :=
      (liftReE_opPure_ok (A := A) (Q := fun _ _ => True) (Bo := 5000) .u32OfNat qb
        (liftReE_of_qFree (hw0 := hw0) (Q := fun _ x => x < 2 ^ 60)
          (.sub (.fst (.fst (.fst (.snd (.var (.succ (.succ .zero))))))) (.nat 1)) rfl
          (fun _ _ _ => by dsimp only [exprFitsW]; exact ⟨trivial, fits_const_le hw (by norm_num)⟩)
          (fun ρ2 hp _ => by
            dsimp only [Γ₂, mksT] at ρ2; rcases ρ2 with _ | ⟨_, ρ1⟩; have heq := hp.1; subst heq
            have hlt : arg₀.2.1.1.1 < 2 ^ 60 := hi (.cons arg₀ aux₀) hρ₀.1
            dsimp only [ReductionDsl.Expr.eval, Env.get]
            exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt)
          (fun _ _ _ => le_rfl))
        fun _ x _ hx _ => by
          have hbt : bits x ≤ 60 := bits_lt_pow60 hx
          have hio : (atomicPureOps ℓ Pt).ioW .u32OfNat x = bits x / 256 + 2 := rfl
          have hc : (atomicPureOps ℓ Pt).cost .u32OfNat = 1 := rfl
          have hs : compSz ℓ Pt w .u32OfNat x = bits x / 256 + 2 := rfl
          have hdiv : bits x / 256 = 0 := by omega
          refine ⟨valFitsW_u32 hw _, ?_, ?_, trivial⟩
          · rw [hio, hdiv]; exact fits_opFitsK_mul hw (by norm_num)
          · rw [hc, hs, hdiv]; omega) <~T
            (by rw [Nat.zero_add])
    have hcntEq : SessOK w (aEnc ℓ Pt) A Wd P₂ (lRE I hw0 (opPure ℓ Pt C Dh encPt encT lam .u32Eq
            (.pair (.fst (.snd (.snd (.fst (.var (.succ .zero)))))) (opPure ℓ Pt C Dh encPt encT lam .u32OfNat
                (.sub (.fst (.fst (.fst (.snd (.var (.succ (.succ .zero))))))) (.nat 1))))))
        (fun _ _ => True) 13000 :=
      (liftReE_opPure_ok (A := A) (Q := fun _ _ => True) (Bo := 8000) .u32Eq qb (liftReE_pair (hw0 := hw0)
          (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₂ (.fst (.snd (.snd (.fst (.var (.succ .zero)))))) rfl
            (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))
          hu32c)
        fun _ x _ _ _ => by
          have hio : (atomicPureOps ℓ Pt).ioW .u32Eq x = 4 := rfl
          have hc : (atomicPureOps ℓ Pt).cost .u32Eq = 1 := rfl
          have hs : compSz ℓ Pt w .u32Eq x = 4 := rfl
          refine ⟨trivial, ?_, ?_, trivial⟩
          · rw [hio]; exact fits_opFitsK_mul hw (by norm_num)
          · rw [hc, hs]; omega) <~T (by omega)
    have hpnEq : SessOK w (aEnc ℓ Pt) A Wd P₂ (lRE I hw0 (opPure ℓ Pt C Dh encPt encT lam .u32Eq
            (.pair (.snd (.snd (.snd (.fst (.var (.succ .zero))))))
              (.fst (.snd (.fst (.snd (.var (.succ (.succ .zero))))))))))
        (fun _ _ => True) 8000 :=
      (liftReE_opPure_ok (A := A) (Q := fun _ _ => True) (Bo := 8000) .u32Eq qb
        (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₂ (.pair (.snd (.snd (.snd (.fst (.var (.succ .zero))))))
            (.fst (.snd (.fst (.snd (.var (.succ (.succ .zero))))))))
          rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))
        fun _ x _ _ _ => by
          have hio : (atomicPureOps ℓ Pt).ioW .u32Eq x = 4 := rfl
          have hc : (atomicPureOps ℓ Pt).cost .u32Eq = 1 := rfl
          have hs : compSz ℓ Pt w .u32Eq x = 4 := rfl
          refine ⟨trivial, ?_, ?_, trivial⟩
          · rw [hio]; exact fits_opFitsK_mul hw (by norm_num)
          · rw [hc, hs]; omega) <~T (by omega)
    have hpqEq : SessOK w (aEnc ℓ Pt) A Wd P₂ (lRE I hw0 (opPure ℓ Pt C Dh encPt encT lam (.bytesEq 32 32)
            (.pair (.fst (.snd (.snd (.var (.succ .zero)))))
              (.fst (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero)))))))))))
        (fun _ _ => True) (1377 * (pq₀.length / w) + 90000) :=
      (liftReE_opPure_ok (A := A) (Q := fun _ _ => True)
        (Bo := 1377 * (pq₀.length / w) + 90000) (.bytesEq 32 32) qb
        (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₂ (.pair (.fst (.snd (.snd (.var (.succ .zero)))))
            (.fst (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero)))))))))
          rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))
        fun ρ2 x hp hqx _ => by
          rcases x with ⟨s1, s2⟩
          have heq : (s1, s2) = (pq₀, arg₀.2.1.2.2.1) := by
            dsimp only [Γ₂, mksT] at ρ2; rcases ρ2 with _ | ⟨_, ρ1⟩
            have hr := hp.1; subst hr; exact hqx
          have hs1 : s1 = pq₀ := congrArg Prod.fst heq
          have hs2 : s2 = arg₀.2.1.2.2.1 := congrArg Prod.snd heq
          have hio : (atomicPureOps ℓ Pt).ioW (.bytesEq 32 32) (s1, s2) ≤
              (s1.length + 31) / 32 + (s2.length + 31) / 32 + 4 := by
            dsimp [atomicPureOps, ReductionDsl.Ops.ioW, ReductionDsl.Ty.io, AtomicSort.io]; omega
          have hc : (atomicPureOps ℓ Pt).cost (.bytesEq 32 32) = 64 := rfl
          have hs : compSz ℓ Pt w (.bytesEq 32 32) (s1, s2) = min s1.length s2.length / w + 1 := rfl
          have hm : min s1.length s2.length / w ≤ pq₀.length / w := by
            rw [hs1]; exact Nat.div_le_div_right (Nat.min_le_left _ _)
          refine ⟨trivial, fitsBytesHead_io hHead (by
            have h1 : s1.length ≤ serB + 8 := by rw [hs1]; omega
            have h2 : s2.length ≤ pubB := by rw [hs2]; exact hpub0.1
            omega), ?_, trivial⟩
          rw [hc, hs]; omega) <~T (by omega)
    have haddrEq : SessOK w (aEnc ℓ Pt) A Wd P₂ (lRE I hw0 (optBytesEqExpr ℓ Pt C Dh encPt encT lam
            (.snd (.snd (.snd (.var (.succ .zero)))))
            (.snd (.snd (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero)))))))))))
        (fun _ _ => True) (1377 * (optBytesLen addr₀ / w) + 90000) := by
      unfold optBytesEqExpr
      have hnone : SessOK w (aEnc ℓ Pt) A Wd (fun ρ2 : Env Γ₂ => P₂ ρ2 ∧ True) (lRE I hw0
            (.caseOpt (.snd (.snd (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero)))))))))
              (.bool true) (.bool false)))
          (fun _ _ => True) 0 :=
        liftReE_caseOpt (hw0 := hw0) (Bbody := 0)
          (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) _
            (.snd (.snd (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero))))))))) rfl
            (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))
          (fun _ _ _ _ => trivial)
          (liftReE_bool (hw0 := hw0) _ true
            |>.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
          (liftReE_bool (hw0 := hw0) _ false
            |>.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
          |>.conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by rw [Nat.zero_add])
      have hsome : SessOK w (aEnc ℓ Pt) A Wd (fun ρ3 : Env (B 32 :: Γ₂) => P₂ (envTl ρ3) ∧ some (envHd ρ3) = addr₀)
          (lRE I hw0 (.caseOpt (ReductionDsl.Expr.renameM (fun ⦃_⦄ v => Var.succ v)
                (.snd (.snd (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero))))))))))
              (.bool false)
              (opPure ℓ Pt C Dh encPt encT lam (.bytesEq 32 32) (.pair (.var (.succ .zero)) (.var .zero)))))
          (fun _ _ => True) (1377 * (optBytesLen addr₀ / w) + 90000) := by
        refine (liftReE_caseOpt (hw0 := hw0)
          (Qa := fun _ (y : (B (ℓ := ℓ) (Pt := Pt) 32).denote) =>
            some y = arg₀.2.1.2.2.2.2)
          (Bbody := 1377 * (optBytesLen addr₀ / w) + 90000)
          (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) _ (ReductionDsl.Expr.renameM (fun ⦃_⦄ v => Var.succ v)
              (.snd (.snd (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero)))))))))) rfl
            (fun _ _ _ => by simp [ReductionDsl.Expr.renameM, exprFitsW])
            (fun _ _ => by simp [ReductionDsl.Expr.renameM, exprWork]))
          (fun ρ3 y hp hy => by
            dsimp only [Γ₂, mksT] at ρ3
            rcases ρ3 with _ | ⟨x1, _ | ⟨_, ρ1⟩⟩
            have heq := hp.1.1; subst heq
            exact hy)
          ((liftReE_bool (hw0 := hw0) _ false) <~T (Nat.zero_le _))
          ((liftReE_op_pure (hw0 := hw0) (Q := fun _ _ => True)
            (Bo := 1377 * (optBytesLen addr₀ / w) + 90000) (.bytesEq 32 32)
            (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) _ (.pair (.var (.succ .zero)) (.var .zero)) rfl
              (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))
            fun ρ4 p hp hq _ => by
              rcases p with ⟨x1, x2⟩
              dsimp only [Γ₂, mksT] at ρ4
              rcases ρ4 with _ | ⟨y2, _ | ⟨y1, _ | ⟨_, ρ1⟩⟩⟩
              have heq := hp.1.1.1; subst heq
              have hx1 : y1 = x1 := (congrArg Prod.fst hq).symm
              have hx2 : y2 = x2 := (congrArg Prod.snd hq).symm
              have h1 : addr₀ = some x1 := by rw [← hx1]; exact hp.1.2.symm
              have h2 : arg₀.2.1.2.2.2.2 = some x2 := by rw [← hx2]; exact hp.2.symm
              have hio : (atomicPureOps ℓ Pt).ioW (.bytesEq 32 32) (x1, x2) ≤
                  (x1.length + 31) / 32 + (x2.length + 31) / 32 + 4 := by
                dsimp [atomicPureOps, ReductionDsl.Ops.ioW, ReductionDsl.Ty.io, AtomicSort.io]
                omega
              have hx1L : x1.length ≤ serB + 8 := by
                have h := hsum0
                have hopt : optBytesLen addr₀ = x1.length := by rw [h1]; rfl
                omega
              have hx2L : x2.length ≤ pubB := by
                have h : optBytesLen arg₀.2.1.2.2.2.2 ≤ pubB := hpub0.2
                have hopt : optBytesLen arg₀.2.1.2.2.2.2 = x2.length := by rw [h2]; rfl
                omega
              have hbe := bytesEq_work_le qb x1 x2
              have hdiv : min x1.length x2.length / w ≤ x1.length / w := Nat.div_le_div_right (Nat.min_le_left _ _)
              refine ⟨trivial, fitsBytesHead_io hHead (by
                change (atomicPureOps ℓ Pt).ioW (.bytesEq 32 32) (x1, x2) + 1 ≤ _
                have hd1 : (x1.length + 31) / 32 ≤ (serB + 8 + 31) / 32 :=
                  Nat.div_le_div_right (Nat.add_le_add_right hx1L 31)
                have hd2 : (x2.length + 31) / 32 ≤ (pubB + 31) / 32 :=
                  Nat.div_le_div_right (Nat.add_le_add_right hx2L 31)
                omega), ?_, trivial⟩
              have hlen : optBytesLen addr₀ = x1.length := by rw [h1]; rfl
              rw [hlen]
              exact hbe.trans (by omega)) <~T (by rw [Nat.zero_add]))).conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) (by rw [Nat.zero_add])
      refine (liftReE_caseOpt (hw0 := hw0) (Qa := fun _ (o : (B (ℓ := ℓ) (Pt := Pt) 32).denote) => some o = addr₀)
        (Bbody := 1377 * (optBytesLen addr₀ / w) + 90000)
        (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₂ (.snd (.snd (.snd (.var (.succ .zero))))) rfl
          (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))
        (fun ρ2 o hp hy => by
          dsimp only [Γ₂, mksT] at ρ2; rcases ρ2 with _ | ⟨_, ρ1⟩
          have heq := hp.1; subst heq; exact hy)
        (hnone.conseq (fun _ h => ⟨h.1, trivial⟩) (fun _ _ _ _ => trivial) (Nat.zero_le _))
        (hsome <~T le_rfl)) <~T (by rw [Nat.zero_add])
    have hdec : SessOK w (aEnc ℓ Pt) A Wd P₂ (lRE I hw0 (opSym ℓ Pt C Dh encPt encT lam .aes256CbcDec
            (.pair (.fst (.var .zero)) (.pair (.fst (.snd (.snd (.var .zero))))
                (.fst (.snd (.var (.succ .zero))))))))
        (fun _ _ => True) (qb.qAesDecSlope * ct₀.length + qb.qAesDecBase) :=
      (liftReE_op_sym (hw0 := hw0) .aes256CbcDec (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₂
          (.pair (.fst (.var .zero)) (.pair (.fst (.snd (.snd (.var .zero)))) (.fst (.snd (.var (.succ .zero))))))
          rfl (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))
        (Bq := qb.qAesDecSlope * ct₀.length + qb.qAesDecBase)
        (fun ρ2 x hp hqx _ => by
          rcases x with ⟨k, iv, ct⟩
          have hct' : ct = ct₀ := by
            dsimp only [Γ₂, mksT] at ρ2; rcases ρ2 with _ | ⟨_, ρ1⟩; have heq := hp.1; subst heq
            exact congrArg (fun p => p.2.2) hqx
          rw [hct']; exact qb.ok_aesDec k iv ct₀)
        (fun _ _ y _ _ _ _ => ⟨match y with
          | none => trivial
          | some m => valFitsW_plain m (fitsBytesHead_plain hw hHeadSer), trivial⟩)) <~T (by omega)
    have hdivSum : pq₀.length / w + optBytesLen addr₀ / w ≤ (serB + 8) / w := by
      have h1 := div_add_div_le' pq₀.length (optBytesLen addr₀) w
      have h2 : (pq₀.length + optBytesLen addr₀) / w ≤ (serB + 8) / w := Nat.div_le_div_right (by omega)
      omega
    have hSlopeSum : qb.qMacSlope * (arg₀.2.2.1.1.length + 8 + optBytesLen addr₀) + qb.qAesDecSlope * ct₀.length ≤
        (qb.qMacSlope + max qb.qMacSlope qb.qAesDecSlope) * (serB + 8) := by
      have h1 : qb.qMacSlope * (arg₀.2.2.1.1.length + 8 + optBytesLen addr₀) =
          qb.qMacSlope * (arg₀.2.2.1.1.length + 8) + qb.qMacSlope * optBytesLen addr₀ := by ring
      have h2 : qb.qMacSlope * (arg₀.2.2.1.1.length + 8) ≤ qb.qMacSlope * (serB + 8) :=
        Nat.mul_le_mul_left _ (by omega)
      have h3 : qb.qMacSlope * optBytesLen addr₀ ≤ max qb.qMacSlope qb.qAesDecSlope * optBytesLen addr₀ :=
        Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
      have h4 : qb.qAesDecSlope * ct₀.length ≤ max qb.qMacSlope qb.qAesDecSlope * ct₀.length :=
        Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
      have h5 : max qb.qMacSlope qb.qAesDecSlope * optBytesLen addr₀ +
          max qb.qMacSlope qb.qAesDecSlope * ct₀.length =
          max qb.qMacSlope qb.qAesDecSlope * (optBytesLen addr₀ + ct₀.length) := by ring
      have h6 : max qb.qMacSlope qb.qAesDecSlope * (optBytesLen addr₀ + ct₀.length) ≤
          max qb.qMacSlope qb.qAesDecSlope * (serB + 8) :=
        Nat.mul_le_mul_left _ (by omega)
      have h7 : (qb.qMacSlope + max qb.qMacSlope qb.qAesDecSlope) * (serB + 8) =
          qb.qMacSlope * (serB + 8) + max qb.qMacSlope qb.qAesDecSlope * (serB + 8) := by ring
      omega
    refine (liftReE_letE (hw0 := hw0) (Qb := fun _ _ => True) hmks
      ((liftReE_ite (hw0 := hw0) (Q := fun _ _ => True) (Bbody := qb.qAesDecSlope * ct₀.length + qb.qAesDecBase)
        (liftReE_and (hw0 := hw0) hmac (liftReE_and (hw0 := hw0) hu8Eq (liftReE_and (hw0 := hw0) hpkEq
              (liftReE_and (hw0 := hw0) hcntEq (liftReE_and (hw0 := hw0) hpnEq
                  (liftReE_and (hw0 := hw0) hpqEq haddrEq))))))
        hdec
        ((liftReE_none (hw0 := hw0) P₂) <~T (Nat.zero_le _))).conseq
        (fun _ h => h.1) (fun _ _ _ _ => trivial) le_rfl)) <~T ?_
    dsimp only [Bbody]
    omega
  unfold aeadDecExpr
  refine (liftReE_ite (hw0 := hw0) (Q := fun _ _ => True)
    (Bbody := 1377 * (ℓ / 32) + 1377 * (4 * (serB / 32)) + 110000 + Bbody)
    hcond
    (liftReE_caseOpt (hw0 := hw0) (Q := fun _ _ => True) (Bbody := Bbody) hparse (fun _ _ _ h => h)
      ((liftReE_none (hw0 := hw0) _) <~T (Nat.zero_le _))
      hsome)
    ((liftReE_none (hw0 := hw0) P) <~T (Nat.zero_le _))) <~T (by dsimp only [Bbody]; omega)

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
