/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Assumptions.Assumptions
public import Computational.Specifications.Assumptions.KemCorrect
public import Computational.Specifications.Pqxdh.Security.NativeCodecs
public import Computational.Specifications.Pqxdh.Security.AbstractInSec
public import Computational.Specifications.MainSecurity.RAMAdversaryNative
public import Computational.Proofs.SignalPqxdh.Security.ReductionsKeyInd1KeySigKem -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Syntax -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.WireCodec -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase -- proof-setup: allow-public-import

import LibsignalBinary.Specifications.SignalPqxdh.Model
import LibsignalBinary.Specifications.SignalPqxdh.Model.RefPrimitives

/-!
# Shared `FunVM` Library for `W := primSpec + sigAndDdhSpec`

Shared wire schemas, exact `BitCodec` correspondence, capacities, `ShortAnsAt` bounds,
`HandlesSigDdhOracle`, the 31-function `primSigDdhCryptoFns` bundle (19 lifted `PrimQuery`
wrappers over `primSigDdhQuerySchema`/`primSigDdhRespSchema`, 9 reused `FunVM.Lib.Crypto`
helpers, plus `sigSignOracleFn`, `ddhOracleFn`, `guardDdhOracleFn`), `evalFStmt_primSigDdh_eq_unlift`
reuse bridge, `routeUnifAssoc` & DDH-guard lemmas, and `GapSigEufCma`/`GapDhWithSign` RAM bridges.
-/

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib

open _root_.SignalPqxdh (Bytes Primitives PrimQuery primSpec primImpl SigQuery sigOracleSpec DdhQuery gapDhOracleSpec sigAndDdhSpec GapSigEufCmaAdv GapSigEufCma gapSigEufCmaExp GapDhWithSignAdv GapDhWithSign gapDhWithSignExp PrimBaseSpec MessageKeys DRKey CryptoWellFormedPrimitivesδ isPrimQuery isSigChalQuery isDdhChalQuery onPrimeSubgroupKey isCanonicalRef xeddsaVerifyRef sha256Ref hmacSha256Ref hkdfDerive96Ref hkdfExpand96Ref rootCreateChainRef chainKdfSeedRef chainKdfNextRef deriveMsgKeysRef toBlocks16 fromBlocks16 cbcEncBlocksWith cbcDecBlocksWith aes256CbcEncRef aes256CbcDecRef aes256CbcHmacEncRef aes256CbcHmacDecRef pkcs7Pad16 pkcs7Unpad16 xorBytes fitBytesRef fitBytesRef_length sampleRandom64)
open _root_.SignalPqxdh.Security.Sig1Key (primSigDdhQ sigChalQ)
open _root_.SignalPqxdh.Security.Abstract (ramWireMin SpqrOutBounded primAnsBudget sigAndDdhAnsBudget GapSigNativeRAMWithin GapDhNativeRAMWithin)
open _root_.MainSecurity (BitCodec Fits ShortAnsAt ansBudgetSum specAnsAt restrictAnsAt eqOnAnsAt routeUnifAssoc TargetRAMWithin)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FVal FVar FStmt FFunc FProg FCost FEnv WireSchema OracleHandler evalFStmt evalPureAtom mkCalleeEnv fOptBind fOptMap evalFStmt_seq evalFStmt_ifTrue_true evalFStmt_ifTrue_false)
open Computational.Proofs.WordRAMVM.FunVM.WireCodec (encode decode decodeW decode_encode decodeW_encode encode_bytes_eq decode_bytes_eq encode_bool_eq encode_nat_eq decode_nat_eq encode_pair_eq decode_pair_eq decode_sum_eq encode_bytes_length encode_nat_length_le)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (primQuerySchema primRespSchema primQueryBranches primAnsBranches primQueryTag primQueryPayToFVal primQueryToFVal fvalToPrimQuery fvalToPrimQuery_toFVal primAnsToFVal primRespToFVal primQueryCap primAnsCap primOverhead primQueryArgs primOracleDefaultCost wireSchemaEqb wireSchemaEqb_refl seqList optToFVal bytesPairToFVal drKeySchema messageKeysSchema drKeyToFVal messageKeysToFVal HandlesPrimOracle CryptoInstalled cryptoFns cryptoFns_size cryptoFns_wf_in primFnOf mkOracleWrap primX25519Fn primX25519BaseFn primIsCanonicalFn primPow8Fn primSigPkGenFn primSigSignFn primSigVerifyFn primKemKeyGenFn primKemEncapsFn primKemDecapsFn primHkdfDerive96Fn primRootCreateChainFn primChainKdfSeedFn primChainKdfNextFn primSpqrInitSendFn primSpqrInitRecvFn primDeriveMsgKeysFn primAeadEncFn primAeadDecFn encodeECFn encodeKEMFn fitBytesFn buildSecretsFn dhOptNonZeroFn pow8EqFn sampleDRKey96Fn sampleKemKeyGenFn checkBundleSigsFn primQuerySchema_fitsW primRespSchema_fitsW eval_primFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk PrimCostBounded evalPureBlock evalFStmt_of_evalPureBlock shortAns_bytes_len)

public section

private theorem fits_of_ble {w c : Nat} (hw : 20 ≤ w) (hc : Nat.ble (c + 1) (2 ^ 20) = true) : Fits w c :=
  Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true hc) (Nat.pow_le_pow_right Nat.zero_lt_two hw)
private theorem fits_mono {w a b : Nat} (hab : a ≤ b) (hb : Fits w b) : Fits w a := Nat.lt_of_le_of_lt hab hb
private theorem nat_le_of_nine_mul_succ {a k : Nat} (h : 9 * a + 1 ≤ k) : a ≤ k :=
  Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left a (Nat.succ_pos 8)) (Nat.le_succ _)) h
private theorem simulateQ_query' {ι : Type} {spec : OracleSpec.{0, 0} ι} {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl spec m) (q : spec.Domain) : simulateQ impl (query (spec := spec) q) = impl q := by
  change simulateQ impl (liftM (OracleSpec.query q)) = _; rw [simulateQ_query]; simp
private theorem simulateQ_queryBind' {ι : Type} {spec : OracleSpec.{0, 0} ι} {m : Type → Type} [Monad m] [LawfulMonad m]
    {α : Type} (impl : QueryImpl spec m) (q : spec.Domain) (k : spec.Range q → OracleComp spec α) :
    simulateQ impl (OracleComp.queryBind q k) = impl q >>= fun r => simulateQ impl (k r) := by
  change simulateQ impl ((liftM (spec.query q) : OracleComp spec _) >>= k) = _; simp [simulateQ_bind, simulateQ_query]
private theorem isQueryBoundP_queryBind_iff' {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    {p : ι → Prop} [DecidablePred p] {n : Nat} {q : spec.Domain} {k : spec.Range q → OracleComp spec α} :
    (OracleComp.queryBind q k).IsQueryBoundP p n ↔ (¬ p q ∨ 0 < n) ∧ ∀ a, (k a).IsQueryBoundP p (if p q then n - 1 else n) := by
  change ((liftM (OracleSpec.query q) : OracleComp spec _) >>= k).IsQueryBoundP p n ↔ _
  exact OracleComp.isQueryBoundP_query_bind_iff (p := p) (n := n) (t := q) (mx := k)
private theorem isQueryBoundP_query_bind_iff' {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    {p : ι → Prop} [DecidablePred p] {n : Nat} {q : spec.Domain} {k : spec.Range q → OracleComp spec α} :
    (query (spec := spec) q >>= k).IsQueryBoundP p n ↔ (¬ p q ∨ 0 < n) ∧ ∀ a, (k a).IsQueryBoundP p (if p q then n - 1 else n) :=
  isQueryBoundP_queryBind_iff'
private theorem primQueryTag_lt_19 (q : PrimQuery) : primQueryTag q < 19 := by cases q <;> exact Nat.le_of_ble_eq_true rfl

-- §1. Wire Schemas, FVal Encoders & Exact BitCodec Correspondence
abbrev SigDdhW : OracleSpec (PrimQuery ⊕ (SigQuery ⊕ DdhQuery)) := primSpec + sigAndDdhSpec
@[expose] def sigDdhAnsBudget : SigDdhW.Domain → Nat := ansBudgetSum primAnsBudget sigAndDdhAnsBudget
@[expose] def sigQuerySchema : WireSchema := .bytes
@[expose] def ddhQuerySchema : WireSchema := .pair .bytes (.pair .bytes .bytes)
@[expose] def sigAndDdhQuerySchema : WireSchema := .sum sigQuerySchema ddhQuerySchema
@[expose] def sigRespSchema : WireSchema := .pair sigQuerySchema .bytes
@[expose] def ddhRespSchema : WireSchema := .pair ddhQuerySchema .bool
@[expose] def sigAndDdhRespSchema : WireSchema := .sum sigRespSchema ddhRespSchema
@[expose] def primSigDdhQuerySchema : WireSchema := .sum primQuerySchema sigAndDdhQuerySchema
@[expose] def primSigDdhRespSchema : WireSchema := .sum primRespSchema sigAndDdhRespSchema
@[expose] def sigInSchema : WireSchema := .bytes
@[expose] def sigOutSchema : WireSchema := .pair .bytes .bytes
@[expose] def gdhInSchema : WireSchema := .pair .bytes .bytes
@[expose] def gdhOutSchema : WireSchema := .bytes
theorem sigQuerySchema_fitsW (w : Nat) : sigQuerySchema.fitsW w := trivial
theorem ddhQuerySchema_fitsW (w : Nat) : ddhQuerySchema.fitsW w := ⟨trivial, trivial, trivial⟩
theorem sigAndDdhQuerySchema_fitsW (w : Nat) : sigAndDdhQuerySchema.fitsW w := ⟨trivial, trivial, trivial, trivial⟩
theorem sigRespSchema_fitsW (w : Nat) : sigRespSchema.fitsW w := ⟨trivial, trivial⟩
theorem ddhRespSchema_fitsW (w : Nat) : ddhRespSchema.fitsW w := ⟨⟨trivial, trivial, trivial⟩, trivial⟩
theorem sigAndDdhRespSchema_fitsW (w : Nat) : sigAndDdhRespSchema.fitsW w := ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial, trivial⟩, trivial⟩⟩
theorem primSigDdhQuerySchema_fitsW {w : Nat} (hw : Fits w 19) : primSigDdhQuerySchema.fitsW w := ⟨primQuerySchema_fitsW hw, sigAndDdhQuerySchema_fitsW w⟩
theorem primSigDdhRespSchema_fitsW {w : Nat} (hw : Fits w 19) : primSigDdhRespSchema.fitsW w := ⟨primRespSchema_fitsW hw, sigAndDdhRespSchema_fitsW w⟩
theorem sigInSchema_fitsW (w : Nat) : sigInSchema.fitsW w := trivial
theorem sigOutSchema_fitsW (w : Nat) : sigOutSchema.fitsW w := ⟨trivial, trivial⟩
theorem gdhInSchema_fitsW (w : Nat) : gdhInSchema.fitsW w := ⟨trivial, trivial⟩
theorem gdhOutSchema_fitsW (w : Nat) : gdhOutSchema.fitsW w := trivial

@[expose] def sigQueryToFVal : SigQuery → FVal | .sign msg => .bytes msg
@[expose] def fvalToSigQuery : FVal → Option SigQuery | .bytes msg => some (.sign msg) | _ => none
theorem fvalToSigQuery_toFVal (q : SigQuery) : fvalToSigQuery (sigQueryToFVal q) = some q := by cases q; rfl
@[expose] def ddhQueryToFVal (q : DdhQuery) : FVal := .tuple [.bytes q.1, .tuple [.bytes q.2.1, .bytes q.2.2]]
@[expose] def fvalToDdhQuery : FVal → Option DdhQuery | .tuple [.bytes X, .tuple [.bytes Y, .bytes Z]] => some (X, Y, Z) | _ => none
theorem fvalToDdhQuery_toFVal (q : DdhQuery) : fvalToDdhQuery (ddhQueryToFVal q) = some q := by rcases q with ⟨_, _, _⟩; rfl
@[expose] def sigAndDdhQueryToFVal : (SigQuery ⊕ DdhQuery) → FVal | .inl q => .tagged 0 (sigQueryToFVal q) | .inr q => .tagged 1 (ddhQueryToFVal q)
@[expose] def fvalToSigAndDdhQuery : FVal → Option (SigQuery ⊕ DdhQuery) | .tagged 0 v => (fvalToSigQuery v).map Sum.inl | .tagged 1 v => (fvalToDdhQuery v).map Sum.inr | _ => none
theorem fvalToSigAndDdhQuery_toFVal (q : SigQuery ⊕ DdhQuery) : fvalToSigAndDdhQuery (sigAndDdhQueryToFVal q) = some q := by
  cases q <;> simp [sigAndDdhQueryToFVal, fvalToSigAndDdhQuery, fvalToSigQuery_toFVal, fvalToDdhQuery_toFVal]
@[expose] def sigRespToFVal (q : SigQuery) (a : Bytes) : FVal := .tuple [sigQueryToFVal q, .bytes a]
@[expose] def ddhRespToFVal (q : DdhQuery) (a : Bool) : FVal := .tuple [ddhQueryToFVal q, .bool a]
@[expose] def sigAndDdhRespToFVal : (q : sigAndDdhSpec.Domain) → sigAndDdhSpec.Range q → FVal
  | .inl q, a => .tagged 0 (sigRespToFVal q a) | .inr q, a => .tagged 1 (ddhRespToFVal q a)
@[expose] def primSigDdhQueryToFVal : SigDdhW.Domain → FVal | .inl q => .tagged 0 (primQueryToFVal q) | .inr q => .tagged 1 (sigAndDdhQueryToFVal q)
@[expose] def fvalToPrimSigDdhQuery : FVal → Option SigDdhW.Domain | .tagged 0 v => (fvalToPrimQuery v).map Sum.inl | .tagged 1 v => (fvalToSigAndDdhQuery v).map Sum.inr | _ => none
theorem fvalToPrimSigDdhQuery_toFVal (q : SigDdhW.Domain) : fvalToPrimSigDdhQuery (primSigDdhQueryToFVal q) = some q := by
  cases q <;> simp [primSigDdhQueryToFVal, fvalToPrimSigDdhQuery, fvalToPrimQuery_toFVal, fvalToSigAndDdhQuery_toFVal]
@[expose] def primSigDdhRespToFVal : (q : SigDdhW.Domain) → SigDdhW.Range q → FVal
  | .inl q, a => .tagged 0 (primRespToFVal q a) | .inr q, a => .tagged 1 (sigAndDdhRespToFVal q a)

private theorem bitCodec_decode_of_wire {α : Type} [BitCodec α] {s : WireSchema} {toF : α → FVal}
    (hInj : Function.Injective toF) (hEnc : ∀ x, encode s (toF x) = some (BitCodec.encode x))
    (hDec : ∀ bs, decode s bs = (BitCodec.decode (α := α) bs).map fun (x, r) => (toF x, r))
    (x : α) (rest : List Bool) : BitCodec.decode (α := α) (BitCodec.encode x ++ rest) = some (x, rest) := by
  have h := decode_encode (hEnc x) rest; rw [hDec] at h
  cases hd : BitCodec.decode (α := α) (BitCodec.encode x ++ rest) with
  | none => rw [hd] at h; cases h
  | some p => rw [hd] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h; rcases p with ⟨_, _⟩; dsimp only at h; rw [hInj h.1, h.2]
private theorem bitCodec_decode_bytes_encode (bs : Bytes) (rest : List Bool) : BitCodec.decode (α := Bytes) (BitCodec.encode bs ++ rest) = some (bs, rest) :=
  bitCodec_decode_of_wire (fun _ _ h => FVal.bytes.inj h) encode_bytes_eq decode_bytes_eq bs rest
private theorem bitCodec_decode_nat_encode (n : Nat) (rest : List Bool) : BitCodec.decode (α := Nat) (BitCodec.encode n ++ rest) = some (n, rest) :=
  bitCodec_decode_of_wire (fun _ _ h => FVal.nat.inj h) encode_nat_eq decode_nat_eq n rest
private theorem encode_drKey_eq (k : DRKey) : encode drKeySchema (drKeyToFVal k) = some (BitCodec.encode k) := by
  rcases k with ⟨_, _, _⟩; simp only [drKeySchema, drKeyToFVal, encode, Option.map_some, BitCodec.encode, _root_.SignalPqxdh.NativeCodecs.enc, List.append_assoc]
private theorem encode_messageKeys_eq (mk : MessageKeys) : encode messageKeysSchema (messageKeysToFVal mk) = some (BitCodec.encode mk) := by
  rcases mk with ⟨_, _, _⟩; simp only [messageKeysSchema, messageKeysToFVal, encode, Option.map_some, BitCodec.encode, _root_.SignalPqxdh.NativeCodecs.enc, List.append_assoc]
private theorem bitCodec_decode_messageKeys_encode (mk : MessageKeys) (rest : List Bool) : BitCodec.decode (α := MessageKeys) (BitCodec.encode mk ++ rest) = some (mk, rest) := by
  rcases mk with ⟨a, b, c⟩
  change (do let (a', r1) ← BitCodec.decode (α := Bytes) (BitCodec.encode a ++ BitCodec.encode b ++ BitCodec.encode c ++ rest); let (b', r2) ← BitCodec.decode (α := Bytes) r1; let (c', r3) ← BitCodec.decode (α := Bytes) r2; some (MessageKeys.mk a' b' c', r3)) = _
  simp [List.append_assoc, bitCodec_decode_bytes_encode]
private theorem bitCodec_decode_optBytes_encode (o : Option Bytes) (rest : List Bool) : BitCodec.decode (α := Option Bytes) (BitCodec.encode o ++ rest) = some (o, rest) := by
  cases o with | none => rfl | some b => change (BitCodec.decode (α := Bytes) (BitCodec.encode b ++ rest)).map (fun (x, r) => (some x, r)) = _; rw [bitCodec_decode_bytes_encode]; rfl

theorem encode_primQuery_eq (q : PrimQuery) : encode primQuerySchema (primQueryToFVal q) = some (BitCodec.encode q) := by
  cases q with
  | deriveMsgKeys _ salt? => cases salt? <;> simp only [primQuerySchema, primQueryToFVal, primQueryTag, primQueryPayToFVal, primQueryBranches, optToFVal, encode, FunVM.WireCodec.encodeBranch, Option.map_some, BitCodec.encode, _root_.SignalPqxdh.NativeCodecs.enc, List.append_assoc]
  | aeadEnc _ _ _ | aeadDec _ _ _ => simp only [primQuerySchema, primQueryToFVal, primQueryTag, primQueryPayToFVal, primQueryBranches, encode, FunVM.WireCodec.encodeBranch, encode_messageKeys_eq, Option.map_some, BitCodec.encode, _root_.SignalPqxdh.NativeCodecs.enc, List.append_assoc]
  | _ => simp only [primQuerySchema, primQueryToFVal, primQueryTag, primQueryPayToFVal, primQueryBranches, encode, FunVM.WireCodec.encodeBranch, Option.map_some, BitCodec.encode, _root_.SignalPqxdh.NativeCodecs.enc, List.append_assoc]

theorem bitCodec_decode_primQuery_encode (q : PrimQuery) (rest : List Bool) : BitCodec.decode (α := PrimQuery) (BitCodec.encode q ++ rest) = some (q, rest) := by
  rw [show BitCodec.decode (α := PrimQuery) (BitCodec.encode q ++ rest) = _root_.SignalPqxdh.NativeCodecs.instBitCodecPrimQuery.decode (_root_.SignalPqxdh.NativeCodecs.instBitCodecPrimQuery.encode q ++ rest) from rfl]
  unfold _root_.SignalPqxdh.NativeCodecs.instBitCodecPrimQuery; dsimp only
  cases q <;> simp [_root_.SignalPqxdh.NativeCodecs.enc, _root_.SignalPqxdh.NativeCodecs.dec, List.append_assoc, bitCodec_decode_nat_encode, bitCodec_decode_bytes_encode, bitCodec_decode_optBytes_encode, bitCodec_decode_messageKeys_encode]

private theorem encode_primAns_eq (q : PrimQuery) (a : primSpec.Range q) :
    ∃ s, primAnsBranches[primQueryTag q]? = some s ∧ encode s (primAnsToFVal q a) = some (BitCodec.encode (α := primSpec.Range q) a) := by
  cases q with
  | isCanonical _ | sigVerify _ _ _ => exact ⟨.bool, rfl, encode_bool_eq a⟩
  | kemKeyGen _ | rootCreateChain _ _ => rcases a with ⟨_, _⟩; exact ⟨.pair .bytes .bytes, rfl, by simp only [primAnsToFVal, bytesPairToFVal, encode, Option.map_some, BitCodec.encode]⟩
  | kemEncaps _ _ => cases a with | none => exact ⟨.opt (.pair .bytes .bytes), rfl, rfl⟩ | some p => rcases p with ⟨_, _⟩; exact ⟨.opt (.pair .bytes .bytes), rfl, by simp only [primAnsToFVal, optToFVal, bytesPairToFVal, encode, Option.map_some, BitCodec.encode]⟩
  | kemDecaps _ _ | aeadDec _ _ _ => cases a with | none => exact ⟨.opt .bytes, rfl, rfl⟩ | some _ => exact ⟨.opt .bytes, rfl, by simp only [primAnsToFVal, optToFVal, encode, Option.map_some, BitCodec.encode]⟩
  | hkdfDerive96 _ => exact ⟨drKeySchema, rfl, encode_drKey_eq a⟩
  | spqrInitSend _ _ => cases a with | none => exact ⟨.opt (.pair .bytes (.pair (.opt .bytes) .bytes)), rfl, rfl⟩ | some t => rcases t with ⟨_, s?, _⟩; cases s? <;> exact ⟨.opt (.pair .bytes (.pair (.opt .bytes) .bytes)), rfl, by simp only [primAnsToFVal, optToFVal, encode, Option.map_some, BitCodec.encode]⟩
  | spqrInitRecv _ _ => cases a with | none => exact ⟨.opt (.pair .bytes (.opt .bytes)), rfl, rfl⟩ | some t => rcases t with ⟨_, s?⟩; cases s? <;> exact ⟨.opt (.pair .bytes (.opt .bytes)), rfl, by simp only [primAnsToFVal, optToFVal, encode, Option.map_some, BitCodec.encode]⟩
  | deriveMsgKeys _ _ => exact ⟨messageKeysSchema, rfl, encode_messageKeys_eq a⟩
  | _ => exact ⟨.bytes, rfl, encode_bytes_eq a⟩

theorem encode_primResp_eq (q : PrimQuery) (a : primSpec.Range q) :
    encode primRespSchema (primRespToFVal q a) = some (BitCodec.encode (⟨q, a⟩ : Σ q' : primSpec.Domain, primSpec.Range q')) := by
  have hQ := encode_primQuery_eq q; simp only [primQuerySchema, primQueryToFVal, encode, FunVM.WireCodec.encodeBranch_eq] at hQ
  cases hQget : primQueryBranches[primQueryTag q]? with
  | none => rw [hQget] at hQ; cases hQ
  | some sQ =>
    rw [hQget] at hQ; dsimp only at hQ
    cases hQenc : encode sQ (primQueryPayToFVal q) with
    | none => rw [hQenc] at hQ; cases hQ
    | some qPay =>
      rw [hQenc] at hQ; simp only [Option.map_some, Option.some.injEq] at hQ
      rcases encode_primAns_eq q a with ⟨sA, hAget, hAenc⟩
      have hBr : (primQueryBranches.zipWith WireSchema.pair primAnsBranches)[primQueryTag q]? = some (.pair sQ sA) := by rw [List.getElem?_zipWith, hQget, hAget]
      have hSig : BitCodec.encode (⟨q, a⟩ : Σ q' : primSpec.Domain, primSpec.Range q') = BitCodec.encode q ++ BitCodec.encode (α := primSpec.Range q) a := by cases q <;> rfl
      simp only [primRespSchema, primRespToFVal, encode, FunVM.WireCodec.encodeBranch_eq, hBr, hQenc, hAenc, Option.map_some, hSig, ← hQ, List.append_assoc]

theorem encode_sigQuery_eq (q : SigQuery) : encode sigQuerySchema (sigQueryToFVal q) = some (BitCodec.encode q) := by cases q; exact encode_bytes_eq _
theorem decode_sigQuery_eq (bs : List Bool) : decode sigQuerySchema bs = (BitCodec.decode (α := SigQuery) bs).map fun (q, r) => (sigQueryToFVal q, r) := by
  rw [sigQuerySchema, decode_bytes_eq]
  change (BitCodec.decode (α := Bytes) bs).map (fun (x, r) => (FVal.bytes x, r)) = ((BitCodec.decode (α := Bytes) bs).map (fun (x, r) => (SigQuery.sign x, r))).map (fun (q, r) => (sigQueryToFVal q, r))
  cases BitCodec.decode (α := Bytes) bs <;> rfl
theorem bitCodec_decode_sigQuery_encode (q : SigQuery) (rest : List Bool) : BitCodec.decode (α := SigQuery) (BitCodec.encode q ++ rest) = some (q, rest) :=
  bitCodec_decode_of_wire (fun a b h => by cases a; cases b; cases h; rfl) encode_sigQuery_eq decode_sigQuery_eq q rest
theorem encode_ddhQuery_eq (q : DdhQuery) : encode ddhQuerySchema (ddhQueryToFVal q) = some (BitCodec.encode q) := by
  rcases q with ⟨_, _, _⟩; simp only [ddhQuerySchema, ddhQueryToFVal, encode, Option.map_some, BitCodec.encode]
theorem decode_ddhQuery_eq (bs : List Bool) : decode ddhQuerySchema bs = (BitCodec.decode (α := DdhQuery) bs).map fun (q, r) => (ddhQueryToFVal q, r) := by
  simpa only [ddhQuerySchema, ddhQueryToFVal] using decode_pair_eq (α := Bytes) (β := Bytes × Bytes) (toA := FVal.bytes) (toB := fun p => FVal.tuple [.bytes p.1, .bytes p.2]) decode_bytes_eq (decode_pair_eq decode_bytes_eq decode_bytes_eq) bs
theorem bitCodec_decode_ddhQuery_encode (q : DdhQuery) (rest : List Bool) : BitCodec.decode (α := DdhQuery) (BitCodec.encode q ++ rest) = some (q, rest) :=
  bitCodec_decode_of_wire (fun a b h => by rcases a with ⟨_,_,_⟩; rcases b with ⟨_,_,_⟩; cases h; rfl) encode_ddhQuery_eq decode_ddhQuery_eq q rest
theorem encode_sigAndDdhQuery_eq (q : SigQuery ⊕ DdhQuery) : encode sigAndDdhQuerySchema (sigAndDdhQueryToFVal q) = some (BitCodec.encode q) := by
  cases q with | inl sq => simpa [sigAndDdhQuerySchema, sigAndDdhQueryToFVal, encode, BitCodec.encode] using congrArg (Option.map (List.cons false)) (encode_sigQuery_eq sq) | inr dq => simpa [sigAndDdhQuerySchema, sigAndDdhQueryToFVal, encode, BitCodec.encode] using congrArg (Option.map (List.cons true)) (encode_ddhQuery_eq dq)
theorem decode_sigAndDdhQuery_eq (bs : List Bool) : decode sigAndDdhQuerySchema bs = (BitCodec.decode (α := SigQuery ⊕ DdhQuery) bs).map fun (q, r) => (sigAndDdhQueryToFVal q, r) := by
  rw [sigAndDdhQuerySchema, decode_sum_eq (toA := sigQueryToFVal) (toB := ddhQueryToFVal) decode_sigQuery_eq decode_ddhQuery_eq bs]
  cases BitCodec.decode (α := SigQuery ⊕ DdhQuery) bs with | none => rfl | some p => rcases p with ⟨q, _⟩; cases q <;> rfl
theorem bitCodec_decode_sigAndDdhQuery_encode (q : SigQuery ⊕ DdhQuery) (rest : List Bool) : BitCodec.decode (α := SigQuery ⊕ DdhQuery) (BitCodec.encode q ++ rest) = some (q, rest) := by
  cases q with
  | inl sq => change (BitCodec.decode (α := SigQuery) (BitCodec.encode sq ++ rest)).map (fun (x, r) => (Sum.inl x, r)) = _; rw [bitCodec_decode_sigQuery_encode]; rfl
  | inr dq => change (BitCodec.decode (α := DdhQuery) (BitCodec.encode dq ++ rest)).map (fun (x, r) => (Sum.inr x, r)) = _; rw [bitCodec_decode_ddhQuery_encode]; rfl
theorem encode_sigResp_eq (q : SigQuery) (a : Bytes) : encode sigRespSchema (sigRespToFVal q a) = some (BitCodec.encode (⟨q, a⟩ : Σ q' : sigOracleSpec.Domain, sigOracleSpec.Range q')) := by
  cases q; simp [sigRespSchema, sigRespToFVal, sigQuerySchema, sigQueryToFVal, encode, BitCodec.encode, _root_.SignalPqxdh.NativeCodecs.enc]
theorem encode_ddhResp_eq (q : DdhQuery) (a : Bool) : encode ddhRespSchema (ddhRespToFVal q a) = some (BitCodec.encode (⟨q, a⟩ : Σ q' : gapDhOracleSpec.Domain, gapDhOracleSpec.Range q')) := by
  rcases q with ⟨_, _, _⟩; simp [ddhRespSchema, ddhRespToFVal, encode, encode_ddhQuery_eq, BitCodec.encode, _root_.SignalPqxdh.NativeCodecs.enc]
theorem encode_sigAndDdhResp_eq (q : sigAndDdhSpec.Domain) (a : sigAndDdhSpec.Range q) : encode sigAndDdhRespSchema (sigAndDdhRespToFVal q a) = some (BitCodec.encode (⟨q, a⟩ : Σ q' : sigAndDdhSpec.Domain, sigAndDdhSpec.Range q')) := by
  cases q with | inl sq => simpa [sigAndDdhRespSchema, sigAndDdhRespToFVal, encode, BitCodec.encode] using congrArg (Option.map (List.cons false)) (encode_sigResp_eq sq a) | inr dq => simpa [sigAndDdhRespSchema, sigAndDdhRespToFVal, encode, BitCodec.encode] using congrArg (Option.map (List.cons true)) (encode_ddhResp_eq dq a)
theorem encode_primSigDdhQuery_eq (q : SigDdhW.Domain) : encode primSigDdhQuerySchema (primSigDdhQueryToFVal q) = some (BitCodec.encode q) := by
  cases q with | inl pq => simpa [primSigDdhQuerySchema, primSigDdhQueryToFVal, encode, BitCodec.encode] using congrArg (Option.map (List.cons false)) (encode_primQuery_eq pq) | inr sq => simpa [primSigDdhQuerySchema, primSigDdhQueryToFVal, encode, BitCodec.encode] using congrArg (Option.map (List.cons true)) (encode_sigAndDdhQuery_eq sq)
theorem bitCodec_decode_primSigDdhQuery_encode (q : SigDdhW.Domain) (rest : List Bool) : BitCodec.decode (α := SigDdhW.Domain) (BitCodec.encode q ++ rest) = some (q, rest) := by
  cases q with
  | inl pq => change (BitCodec.decode (α := PrimQuery) (BitCodec.encode pq ++ rest)).map (fun (x, r) => (Sum.inl x, r)) = _; rw [bitCodec_decode_primQuery_encode]; rfl
  | inr sq => change (BitCodec.decode (α := SigQuery ⊕ DdhQuery) (BitCodec.encode sq ++ rest)).map (fun (x, r) => (Sum.inr x, r)) = _; rw [bitCodec_decode_sigAndDdhQuery_encode]; rfl
theorem encode_primSigDdhResp_eq (q : SigDdhW.Domain) (a : SigDdhW.Range q) : encode primSigDdhRespSchema (primSigDdhRespToFVal q a) = some (BitCodec.encode (⟨q, a⟩ : Σ q' : SigDdhW.Domain, SigDdhW.Range q')) := by
  cases q with | inl pq => simpa [primSigDdhRespSchema, primSigDdhRespToFVal, encode, BitCodec.encode] using congrArg (Option.map (List.cons false)) (encode_primResp_eq pq a) | inr sq => simpa [primSigDdhRespSchema, primSigDdhRespToFVal, encode, BitCodec.encode] using congrArg (Option.map (List.cons true)) (encode_sigAndDdhResp_eq sq a)
theorem decode_primSigDdhResp_encode (q : SigDdhW.Domain) (a : SigDdhW.Range q) (rest : List Bool) : decode primSigDdhRespSchema (BitCodec.encode (⟨q, a⟩ : Σ q' : SigDdhW.Domain, SigDdhW.Range q') ++ rest) = some (primSigDdhRespToFVal q a, rest) :=
  decode_encode (encode_primSigDdhResp_eq q a) rest
theorem decodeW_primSigDdhResp_encode {w : Nat} (q : SigDdhW.Domain) (a : SigDdhW.Range q) (hFit : (primSigDdhRespToFVal q a).fitsW w) (rest : List Bool) :
    decodeW w primSigDdhRespSchema (BitCodec.encode (⟨q, a⟩ : Σ q' : SigDdhW.Domain, SigDdhW.Range q') ++ rest) = some (primSigDdhRespToFVal q a, rest) :=
  decodeW_encode hFit (encode_primSigDdhResp_eq q a) rest
theorem encode_sigIn_eq (pk : Bytes) : encode sigInSchema (.bytes pk) = some (BitCodec.encode pk) := encode_bytes_eq pk
theorem decode_sigIn_eq (bs : List Bool) : decode sigInSchema bs = (BitCodec.decode (α := Bytes) bs).map fun (x, r) => (.bytes x, r) := decode_bytes_eq bs
theorem decodeW_sigIn_encode {w : Nat} (pk : Bytes) (hFit : Fits w pk.length) (rest : List Bool) : decodeW w sigInSchema (BitCodec.encode pk ++ rest) = some (.bytes pk, rest) := decodeW_encode (v := .bytes pk) hFit (encode_sigIn_eq pk) rest
theorem encode_sigOut_eq (p : Bytes × Bytes) : encode sigOutSchema (bytesPairToFVal p) = some (BitCodec.encode p) := encode_pair_eq encode_bytes_eq encode_bytes_eq p
theorem decode_sigOut_eq (bs : List Bool) : decode sigOutSchema bs = (BitCodec.decode (α := Bytes × Bytes) bs).map fun (p, r) => (bytesPairToFVal p, r) := decode_pair_eq decode_bytes_eq decode_bytes_eq bs
theorem decodeW_sigOut_encode {w : Nat} (hw : 20 ≤ w) (p : Bytes × Bytes) (h1 : Fits w p.1.length) (h2 : Fits w p.2.length) (rest : List Bool) : decodeW w sigOutSchema (BitCodec.encode p ++ rest) = some (bytesPairToFVal p, rest) := decodeW_encode (v := bytesPairToFVal p) ⟨fits_of_ble hw rfl, h1, h2, trivial⟩ (encode_sigOut_eq p) rest
theorem encode_gdhIn_eq (p : Bytes × Bytes) : encode gdhInSchema (bytesPairToFVal p) = some (BitCodec.encode p) := encode_sigOut_eq p
theorem decode_gdhIn_eq (bs : List Bool) : decode gdhInSchema bs = (BitCodec.decode (α := Bytes × Bytes) bs).map fun (p, r) => (bytesPairToFVal p, r) := decode_sigOut_eq bs
theorem decodeW_gdhIn_encode {w : Nat} (hw : 20 ≤ w) (p : Bytes × Bytes) (h1 : Fits w p.1.length) (h2 : Fits w p.2.length) (rest : List Bool) : decodeW w gdhInSchema (BitCodec.encode p ++ rest) = some (bytesPairToFVal p, rest) := decodeW_sigOut_encode hw p h1 h2 rest
theorem encode_gdhOut_eq (z : Bytes) : encode gdhOutSchema (.bytes z) = some (BitCodec.encode z) := encode_bytes_eq z
theorem decode_gdhOut_eq (bs : List Bool) : decode gdhOutSchema bs = (BitCodec.decode (α := Bytes) bs).map fun (x, r) => (.bytes x, r) := decode_bytes_eq bs
theorem decodeW_gdhOut_encode {w : Nat} (z : Bytes) (hFit : Fits w z.length) (rest : List Bool) : decodeW w gdhOutSchema (BitCodec.encode z ++ rest) = some (.bytes z, rest) := decodeW_sigIn_encode z hFit rest

-- §2. Capacities, ShortAnsAt Bounds & FVal FitsW
@[expose] def sigQueryCap : SigQuery → Nat | .sign msg => 9 * msg.length + 3
@[expose] def sigAnsCap (q : SigQuery) : Nat := sigQueryCap q + 131072
@[expose] def ddhQueryCap (q : DdhQuery) : Nat := 9 * (q.1.length + q.2.1.length + q.2.2.length) + 5
@[expose] def ddhAnsCap (q : DdhQuery) : Nat := ddhQueryCap q + 1
@[expose] def sigDdhQueryCap : SigDdhW.Domain → Nat | .inl q => primQueryCap q | .inr (.inl q) => sigQueryCap q | .inr (.inr q) => ddhQueryCap q
@[expose] def sigDdhAnsCap : SigDdhW.Domain → Nat | .inl q => primAnsCap q | .inr (.inl q) => sigAnsCap q | .inr (.inr q) => ddhAnsCap q

private theorem add_rearr1 (t a : Nat) : t + (a + 1) + 1 = a + (t + 2) := by rw [Nat.add_comm t (a + 1), Nat.add_assoc a 1 t, Nat.add_assoc a (1 + t) 1, Nat.add_comm 1 t, Nat.add_assoc t 1 1]
private theorem add_rearr2 (t a b : Nat) : t + (a + 1) + (b + 1) + 1 = a + b + (t + 3) := by
  rw [Nat.add_right_comm (t + (a + 1)) (b + 1) 1, add_rearr1, Nat.add_assoc a (t + 2) (b + 1), Nat.add_comm (t + 2) (b + 1), ← Nat.add_assoc a (b + 1), ← Nat.add_assoc a b 1, Nat.add_assoc (a + b) 1 (t + 2), Nat.add_comm 1 (t + 2), Nat.add_assoc t 2 1]
private theorem add_rearr3 (t a b c : Nat) : t + (a + 1) + (b + 1) + (c + 1) + 1 = a + b + c + (t + 4) := by
  rw [Nat.add_right_comm _ (c + 1) 1, add_rearr2, Nat.add_assoc (a + b) (t + 3) (c + 1), Nat.add_comm (t + 3) (c + 1), ← Nat.add_assoc (a + b) (c + 1), ← Nat.add_assoc (a + b) c 1, Nat.add_assoc (a + b + c) 1 (t + 3), Nat.add_comm 1 (t + 3), Nat.add_assoc t 3 1]
private theorem encode_nat_le12 {t : Nat} (ht : t < 32) : (BitCodec.encode t).length ≤ 12 := encode_nat_length_le (k := 5) ht
private theorem enc_prim_len1 (q : PrimQuery) (a : Bytes) (h : BitCodec.encode q = BitCodec.encode (primQueryTag q) ++ BitCodec.encode a) : (BitCodec.encode q).length + 1 ≤ 9 * a.length + 16 := by
  rw [h, List.length_append, encode_bytes_length, add_rearr1]
  exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_right (encode_nat_le12 (Nat.lt_trans (primQueryTag_lt_19 q) (Nat.le_of_ble_eq_true rfl))) 2) (Nat.le_of_ble_eq_true rfl)) _
private theorem enc_prim_len2 (q : PrimQuery) (a b : Bytes) (h : BitCodec.encode q = BitCodec.encode (primQueryTag q) ++ BitCodec.encode a ++ BitCodec.encode b) : (BitCodec.encode q).length + 1 ≤ 9 * (a.length + b.length) + 16 := by
  rw [h, List.length_append, List.length_append, encode_bytes_length, encode_bytes_length, Nat.mul_add, add_rearr2]
  exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_right (encode_nat_le12 (Nat.lt_trans (primQueryTag_lt_19 q) (Nat.le_of_ble_eq_true rfl))) 3) (Nat.le_of_ble_eq_true rfl)) _
private theorem enc_prim_len3 (q : PrimQuery) (a b c : Bytes) (h : BitCodec.encode q = BitCodec.encode (primQueryTag q) ++ BitCodec.encode a ++ BitCodec.encode b ++ BitCodec.encode c) : (BitCodec.encode q).length + 1 ≤ 9 * (a.length + b.length + c.length) + 16 := by
  rw [h, List.length_append, List.length_append, List.length_append, encode_bytes_length, encode_bytes_length, encode_bytes_length, Nat.mul_add, Nat.mul_add, add_rearr3]
  exact Nat.add_le_add_left (Nat.add_le_add_right (encode_nat_le12 (Nat.lt_trans (primQueryTag_lt_19 q) (Nat.le_of_ble_eq_true rfl))) 4) _
private theorem enc_prim_len5 (q : PrimQuery) (a b c d e : Bytes) (h : BitCodec.encode q = BitCodec.encode (primQueryTag q) ++ ((BitCodec.encode a ++ BitCodec.encode b) ++ BitCodec.encode c) ++ BitCodec.encode d ++ BitCodec.encode e) :
    (BitCodec.encode q).length + 1 ≤ 9 * (a.length + b.length + c.length + d.length + e.length) + 24 := by
  rw [h, List.length_append, List.length_append, List.length_append, List.length_append, List.length_append, encode_bytes_length, encode_bytes_length, encode_bytes_length, encode_bytes_length, encode_bytes_length, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  have hR : ∀ x u1 u2 u3 u4 u5 : Nat, x + (u1 + 1 + (u2 + 1) + (u3 + 1)) + (u4 + 1) + (u5 + 1) + 1 = u1 + u2 + u3 + u4 + u5 + (x + 6) := fun x u1 u2 u3 u4 u5 => by
    rw [← Nat.add_assoc x (u1 + 1 + (u2 + 1)) (u3 + 1), ← Nat.add_assoc x (u1 + 1) (u2 + 1), Nat.add_right_comm _ (u5 + 1) 1, Nat.add_right_comm _ (u4 + 1) 1, add_rearr3,
      Nat.add_assoc (u1 + u2 + u3) (x + 4) (u4 + 1), Nat.add_comm (x + 4) (u4 + 1), ← Nat.add_assoc (u1 + u2 + u3) (u4 + 1), ← Nat.add_assoc (u1 + u2 + u3) u4 1, Nat.add_assoc (u1 + u2 + u3 + u4) 1 (x + 4), Nat.add_comm 1 (x + 4), Nat.add_assoc x 4 1,
      Nat.add_assoc (u1 + u2 + u3 + u4) (x + 5) (u5 + 1), Nat.add_comm (x + 5) (u5 + 1), ← Nat.add_assoc (u1 + u2 + u3 + u4) (u5 + 1), ← Nat.add_assoc (u1 + u2 + u3 + u4) u5 1, Nat.add_assoc (u1 + u2 + u3 + u4 + u5) 1 (x + 5), Nat.add_comm 1 (x + 5), Nat.add_assoc x 5 1]
  rw [hR]; exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_right (encode_nat_le12 (Nat.lt_trans (primQueryTag_lt_19 q) (Nat.le_of_ble_eq_true rfl))) 6) (Nat.le_of_ble_eq_true rfl)) _

private theorem encode_primQuery_succ_length_le (q : PrimQuery) : (BitCodec.encode q).length + 1 ≤ primQueryCap q := by
  cases q with
  | x25519Base a | isCanonical a | pow8 a | sigPkGen a | kemKeyGen a | hkdfDerive96 a | chainKdfSeed a | chainKdfNext a => exact enc_prim_len1 _ a rfl
  | x25519 a b | kemEncaps a b | kemDecaps a b | rootCreateChain a b | spqrInitSend a b | spqrInitRecv a b => exact enc_prim_len2 _ a b rfl
  | sigSign a b c | sigVerify a b c => exact enc_prim_len3 _ a b c rfl
  | aeadEnc mk ad pt | aeadDec mk ad pt => rcases mk with ⟨a, b, c⟩; exact enc_prim_len5 _ a b c ad pt rfl
  | deriveMsgKeys s salt? =>
    cases salt? with
    | none =>
      change (BitCodec.encode (16 : Nat) ++ BitCodec.encode s ++ [false]).length + 1 ≤ 9 * (s.length + 0) + 16
      rw [List.length_append, List.length_append, List.length_singleton, encode_bytes_length, Nat.add_zero,
        Nat.add_assoc ((BitCodec.encode (16 : Nat)).length + (9 * s.length + 1)) 1 1, Nat.add_comm (BitCodec.encode (16 : Nat)).length (9 * s.length + 1),
        Nat.add_assoc (9 * s.length) 1 _, Nat.add_assoc (9 * s.length) _ 2, Nat.add_comm 1 (BitCodec.encode (16 : Nat)).length, Nat.add_assoc (BitCodec.encode (16 : Nat)).length 1 2]
      exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_right (encode_nat_le12 (t := 16) (Nat.le_of_ble_eq_true rfl)) 3) (show 12 + 3 ≤ 16 from Nat.le_of_ble_eq_true rfl)) _
    | some u =>
      change (BitCodec.encode (16 : Nat) ++ BitCodec.encode s ++ (true :: BitCodec.encode u)).length + 1 ≤ 9 * (s.length + u.length) + 16
      rw [List.length_append, List.length_append, List.length_cons, encode_bytes_length, encode_bytes_length, Nat.mul_add,
        ← Nat.add_assoc ((BitCodec.encode (16 : Nat)).length + (9 * s.length + 1)) (9 * u.length + 1) 1,
        add_rearr2 (BitCodec.encode (16 : Nat)).length (9 * s.length) (9 * u.length), Nat.add_assoc (9 * s.length + 9 * u.length) _ 1, Nat.add_assoc (BitCodec.encode (16 : Nat)).length 3 1]
      exact Nat.add_le_add_left (Nat.add_le_add_right (encode_nat_le12 (t := 16) (Nat.le_of_ble_eq_true rfl)) 4) _

theorem encode_sigQuery_sigDdh_length (q : SigQuery) : (BitCodec.encode (Sum.inr (Sum.inl q) : SigDdhW.Domain)).length = sigQueryCap q := by
  cases q with | sign msg => change (true :: false :: BitCodec.encode msg).length = 9 * msg.length + 3; rw [List.length_cons, List.length_cons, encode_bytes_length, Nat.add_assoc, Nat.add_assoc]
theorem encode_ddhQuery_sigDdh_length (q : DdhQuery) : (BitCodec.encode (Sum.inr (Sum.inr q) : SigDdhW.Domain)).length = ddhQueryCap q := by
  rcases q with ⟨X, Y, Z⟩
  change (true :: true :: (BitCodec.encode X ++ (BitCodec.encode Y ++ BitCodec.encode Z))).length = 9 * (X.length + Y.length + Z.length) + 5
  rw [List.length_cons, List.length_cons, List.length_append, List.length_append, encode_bytes_length, encode_bytes_length, encode_bytes_length, Nat.mul_add, Nat.mul_add,
    ← Nat.add_assoc (9 * X.length + 1) (9 * Y.length + 1) (9 * Z.length + 1), Nat.add_comm (9 * X.length + 1 + (9 * Y.length + 1) + (9 * Z.length + 1)) 1,
    ← Nat.add_assoc 1 _ (9 * Z.length + 1), ← Nat.add_assoc 1 (9 * X.length + 1) (9 * Y.length + 1)]
  exact add_rearr3 1 (9 * X.length) (9 * Y.length) (9 * Z.length)
theorem encode_sigDdhQuery_length_le (q : SigDdhW.Domain) : (BitCodec.encode q).length ≤ sigDdhQueryCap q := by
  cases q with
  | inl pq => change (false :: BitCodec.encode pq).length ≤ primQueryCap pq; rw [List.length_cons]; exact encode_primQuery_succ_length_le pq
  | inr sq => cases sq with | inl q' => exact Nat.le_of_eq (encode_sigQuery_sigDdh_length q') | inr q' => exact Nat.le_of_eq (encode_ddhQuery_sigDdh_length q')
theorem shortAns_sigDdh_prim_iff (q : PrimQuery) (a : primSpec.Range q) : ShortAnsAt SigDdhW sigDdhAnsBudget (.inl q) a ↔ ShortAnsAt primSpec primAnsBudget q a := by
  change (false :: BitCodec.encode (⟨q, a⟩ : Σ q' : primSpec.Domain, primSpec.Range q')).length ≤ (false :: BitCodec.encode q).length + primAnsBudget q ↔ _
  rw [List.length_cons, List.length_cons, Nat.succ_add]; exact ⟨Nat.le_of_succ_le_succ, Nat.succ_le_succ⟩
theorem shortAns_sigDdh_sig_iff (q : SigQuery) (a : Bytes) : ShortAnsAt SigDdhW sigDdhAnsBudget (.inr (.inl q)) a ↔ (BitCodec.encode a).length ≤ 2 ^ 17 := by
  change (true :: false :: (BitCodec.encode q ++ BitCodec.encode a)).length ≤ (true :: false :: BitCodec.encode q).length + 2 ^ 17 ↔ _
  have hL : (true :: false :: (BitCodec.encode q ++ BitCodec.encode a)).length = (true :: false :: BitCodec.encode q).length + (BitCodec.encode a).length := by
    simp only [List.length_cons, List.length_append]; rw [Nat.add_right_comm (BitCodec.encode q).length _ 1, Nat.add_right_comm ((BitCodec.encode q).length + 1) _ 1]
  rw [hL]; exact ⟨Nat.le_of_add_le_add_left, fun h => Nat.add_le_add_left h _⟩
theorem shortAns_sigDdh_sig_len {q : SigQuery} {a : Bytes} (hS : ShortAnsAt SigDdhW sigDdhAnsBudget (.inr (.inl q)) a) : a.length ≤ 2 ^ 14 :=
  shortAns_bytes_len ((shortAns_sigDdh_sig_iff q a).1 hS)
theorem shortAns_sigDdh_ddh (q : DdhQuery) (b : Bool) : ShortAnsAt SigDdhW sigDdhAnsBudget (.inr (.inr q)) b := by
  change (true :: true :: (BitCodec.encode q ++ [b])).length ≤ (true :: true :: BitCodec.encode q).length + 2 ^ 17
  rw [List.length_cons, List.length_cons, List.length_cons, List.length_cons, List.length_append, List.length_singleton, Nat.add_right_comm (BitCodec.encode q).length 1 1, Nat.add_right_comm ((BitCodec.encode q).length + 1) 1 1]
  exact Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) _
private theorem primVar_ans_le {len cap : Nat} (hQ : len + 1 ≤ cap) : len + 1 + (2 * len + 2 ^ 18) ≤ 3 * cap + 262144 := by
  have h2 : len + 1 + 2 * len ≤ 3 * (len + 1) := by
    rw [Nat.mul_add, Nat.mul_one, show 3 * len = len + 2 * len by rw [Nat.succ_mul, Nat.add_comm]]
    simp only [Nat.add_assoc]; rw [Nat.add_comm 1 (2 * len)]; exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) _) _
  rw [show (2 : Nat) ^ 18 = 262144 from rfl, ← Nat.add_assoc (len + 1) (2 * len) 262144]
  exact Nat.add_le_add_right (Nat.le_trans h2 (Nat.mul_le_mul_left 3 hQ)) 262144

theorem encode_sigDdhSigma_length_le {q : SigDdhW.Domain} {a : SigDdhW.Range q} (hS : ShortAnsAt SigDdhW sigDdhAnsBudget q a) :
    (BitCodec.encode (⟨q, a⟩ : Σ q' : SigDdhW.Domain, SigDdhW.Range q')).length ≤ sigDdhAnsCap q := by
  cases q with
  | inl pq =>
    have hQ := encode_primQuery_succ_length_le pq
    have hB : (BitCodec.encode (⟨Sum.inl pq, a⟩ : Σ q' : SigDdhW.Domain, SigDdhW.Range q')).length ≤ (BitCodec.encode pq).length + 1 + primAnsBudget pq := by
      change _ ≤ (false :: BitCodec.encode pq).length + primAnsBudget pq at hS; rwa [List.length_cons] at hS
    cases pq with
    | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ => exact Nat.le_trans hB (primVar_ans_le hQ)
    | _ => exact Nat.le_trans hB (Nat.add_le_add_right hQ _)
  | inr sq => cases sq with
    | inl q' =>
      revert a hS; change ∀ (a : Bytes), ShortAnsAt SigDdhW sigDdhAnsBudget (.inr (.inl q')) a → (BitCodec.encode (⟨Sum.inr (Sum.inl q'), a⟩ : Σ q' : SigDdhW.Domain, SigDdhW.Range q')).length ≤ sigAnsCap q'; intro a hS
      rw [shortAns_sigDdh_sig_iff] at hS
      have hL : (BitCodec.encode (⟨Sum.inr (Sum.inl q'), a⟩ : Σ q' : SigDdhW.Domain, SigDdhW.Range q')).length = sigQueryCap q' + (BitCodec.encode a).length := by
        cases q' with | sign msg =>
          change (true :: false :: (BitCodec.encode msg ++ BitCodec.encode a)).length = (9 * msg.length + 3) + (BitCodec.encode a).length
          rw [List.length_cons, List.length_cons, List.length_append, encode_bytes_length, Nat.add_right_comm (9 * msg.length + 1) _ 1, Nat.add_right_comm (9 * msg.length + 1 + 1) _ 1, Nat.add_assoc (9 * msg.length) 1 1, Nat.add_assoc (9 * msg.length) 2 1]
      rw [hL]; exact Nat.add_le_add_left hS _
    | inr q' =>
      revert a hS; change ∀ (a : Bool), ShortAnsAt SigDdhW sigDdhAnsBudget (.inr (.inr q')) a → (BitCodec.encode (⟨Sum.inr (Sum.inr q'), a⟩ : Σ q' : SigDdhW.Domain, SigDdhW.Range q')).length ≤ ddhAnsCap q'; intro a _
      have hQ := encode_ddhQuery_sigDdh_length q'
      change (true :: true :: (BitCodec.encode q' ++ [a])).length ≤ ddhQueryCap q' + 1
      rw [← hQ]; change ((BitCodec.encode q' ++ [a]).length + 1) + 1 ≤ (((BitCodec.encode q').length + 1) + 1) + 1
      rw [List.length_append, List.length_singleton, Nat.add_right_comm (BitCodec.encode q').length 1 1, Nat.add_right_comm ((BitCodec.encode q').length + 1) 1 1]

private theorem shortAns_prim_fixed {q : PrimQuery} {a : primSpec.Range q} (hB : primAnsBudget q = 131072) (hL : (BitCodec.encode (α := primSpec.Range q) a).length ≤ 131072) : ShortAnsAt primSpec primAnsBudget q a := by
  have hEq : (BitCodec.encode (⟨q, a⟩ : Σ q' : primSpec.Domain, primSpec.Range q')).length = (BitCodec.encode q).length + (BitCodec.encode (α := primSpec.Range q) a).length := by cases q <;> exact List.length_append
  rw [ShortAnsAt, hEq, hB]; exact Nat.add_le_add_left hL _
private theorem shortAns_prim_var {q : PrimQuery} {a : primSpec.Range q} (hB : primAnsBudget q = 2 * (BitCodec.encode q).length + 2 ^ 18) (hL : (BitCodec.encode (α := primSpec.Range q) a).length ≤ 2 ^ 18) : ShortAnsAt primSpec primAnsBudget q a := by
  have hEq : (BitCodec.encode (⟨q, a⟩ : Σ q' : primSpec.Domain, primSpec.Range q')).length = (BitCodec.encode q).length + (BitCodec.encode (α := primSpec.Range q) a).length := by cases q <;> exact List.length_append
  rw [ShortAnsAt, hEq, hB]; exact Nat.add_le_add_left (Nat.le_trans hL (Nat.le_add_left _ _)) _
theorem primSigDdhSpec_shortAnsAt_nonempty (q : SigDdhW.Domain) : ∃ a : SigDdhW.Range q, ShortAnsAt SigDdhW sigDdhAnsBudget q a := by
  cases q with
  | inl pq =>
    have hP : ∃ a : primSpec.Range pq, ShortAnsAt primSpec primAnsBudget pq a := by
      cases pq
      all_goals first | exact ⟨[], shortAns_prim_fixed rfl (Nat.le_of_ble_eq_true rfl)⟩ | exact ⟨false, shortAns_prim_fixed rfl (Nat.le_of_ble_eq_true rfl)⟩ | exact ⟨([], []), shortAns_prim_fixed rfl (Nat.le_of_ble_eq_true rfl)⟩ | exact ⟨none, shortAns_prim_fixed rfl (Nat.le_of_ble_eq_true rfl)⟩ | exact ⟨DRKey.mk [] [] [], shortAns_prim_fixed rfl (Nat.le_of_ble_eq_true rfl)⟩ | exact ⟨MessageKeys.mk [] [] [], shortAns_prim_fixed rfl (Nat.le_of_ble_eq_true rfl)⟩ | exact ⟨[], shortAns_prim_var rfl (Nat.le_of_ble_eq_true rfl)⟩ | exact ⟨none, shortAns_prim_var rfl (Nat.le_of_ble_eq_true rfl)⟩
    rcases hP with ⟨a, ha⟩; exact ⟨a, (shortAns_sigDdh_prim_iff pq a).2 ha⟩
  | inr sq => cases sq with | inl q' => exact ⟨[], (shortAns_sigDdh_sig_iff q' []).2 (Nat.le_of_ble_eq_true rfl)⟩ | inr q' => exact ⟨false, shortAns_sigDdh_ddh q' false⟩

private theorem fitsW_bytes_of_enc {w cap : Nat} {bs : Bytes} (hEnc : (BitCodec.encode bs).length ≤ cap) (hCap : Fits w cap) : Fits w bs.length := by
  rw [encode_bytes_length] at hEnc; exact fits_mono (nat_le_of_nine_mul_succ hEnc) hCap
private theorem fitsW_optBytes_of_enc {w cap : Nat} (h0 : Fits w 0) (h1 : Fits w 1) {o : Option Bytes} (hEnc : (BitCodec.encode o).length ≤ cap) (hCap : Fits w cap) : (optToFVal .bytes o).fitsW w := by
  cases o with | none => exact ⟨h0, trivial⟩ | some bs => exact ⟨h1, fitsW_bytes_of_enc (Nat.le_trans (Nat.le_succ _) hEnc) hCap⟩
private theorem fitsW_bytes2_of_enc {w cap : Nat} (h2 : Fits w 2) {x y : Bytes} (hEnc : (BitCodec.encode x).length + (BitCodec.encode y).length ≤ cap) (hCap : Fits w cap) : (bytesPairToFVal (x, y)).fitsW w :=
  ⟨h2, fitsW_bytes_of_enc (Nat.le_trans (Nat.le_add_right _ _) hEnc) hCap, fitsW_bytes_of_enc (Nat.le_trans (Nat.le_add_left _ _) hEnc) hCap, trivial⟩

theorem primSigDdhRespToFVal_fitsW {w aCap : Nat} (hw : 64 ≤ w) (q : SigDdhW.Domain) (a : SigDdhW.Range q)
    (hqFit : (primSigDdhQueryToFVal q).fitsW w) (hACapFit : Fits w aCap) (hACap : sigDdhAnsCap q ≤ aCap) (hS : ShortAnsAt SigDdhW sigDdhAnsBudget q a) :
    (primSigDdhRespToFVal q a).fitsW w := by
  have hw20 : 20 ≤ w := Nat.le_trans (Nat.le_of_ble_eq_true rfl) hw
  have hF0 := fits_of_ble hw20 (c := 0) rfl; have hF1 := fits_of_ble hw20 (c := 1) rfl; have hF2 := fits_of_ble hw20 (c := 2) rfl
  have hTot : (BitCodec.encode (⟨q, a⟩ : Σ q' : SigDdhW.Domain, SigDdhW.Range q')).length ≤ aCap := Nat.le_trans (encode_sigDdhSigma_length_le hS) hACap
  cases q with
  | inl pq =>
    have hAnsLe : (BitCodec.encode (α := primSpec.Range pq) a).length ≤ aCap := by
      have hEq : (BitCodec.encode (⟨Sum.inl pq, a⟩ : Σ q' : SigDdhW.Domain, SigDdhW.Range q')).length = (BitCodec.encode pq).length + (BitCodec.encode (α := primSpec.Range pq) a).length + 1 := by
        cases pq <;> exact List.length_cons.trans (congrArg Nat.succ List.length_append)
      rw [hEq] at hTot; exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_succ _) hTot)
    refine ⟨hF0, hqFit.2.1, hF2, hqFit.2.2, ?_, trivial⟩
    cases pq with
    | isCanonical _ | sigVerify _ _ _ => exact trivial
    | kemKeyGen _ | rootCreateChain _ _ => rcases a with ⟨x, y⟩; exact fitsW_bytes2_of_enc hF2 (by simpa [BitCodec.encode] using hAnsLe) hACapFit
    | kemEncaps _ _ => cases a with | none => exact ⟨hF0, trivial⟩ | some p => rcases p with ⟨x, y⟩; exact ⟨hF1, fitsW_bytes2_of_enc hF2 (by have h' : (BitCodec.encode x ++ BitCodec.encode y).length + 1 ≤ aCap := hAnsLe; rw [List.length_append] at h'; exact Nat.le_trans (Nat.le_succ _) h') hACapFit⟩
    | kemDecaps _ _ | aeadDec _ _ _ => exact fitsW_optBytes_of_enc hF0 hF1 hAnsLe hACapFit
    | hkdfDerive96 _ | deriveMsgKeys _ _ =>
      rcases a with ⟨x, y, z⟩
      have hA : (BitCodec.encode x).length + (BitCodec.encode y).length + (BitCodec.encode z).length ≤ aCap := by simpa only [BitCodec.encode, _root_.SignalPqxdh.NativeCodecs.enc, List.length_append] using hAnsLe
      exact ⟨hF2, fitsW_bytes_of_enc (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hA)) hACapFit, ⟨hF2, fitsW_bytes_of_enc (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) hA)) hACapFit, fitsW_bytes_of_enc (Nat.le_trans (Nat.le_add_left _ _) hA) hACapFit, trivial⟩, trivial⟩
    | spqrInitSend _ _ =>
      cases a with | none => exact ⟨hF0, trivial⟩ | some t =>
        rcases t with ⟨x, y, z⟩
        have hA : (BitCodec.encode x).length + ((BitCodec.encode y).length + (BitCodec.encode z).length) ≤ aCap := by have h' : (BitCodec.encode x ++ (BitCodec.encode y ++ BitCodec.encode z)).length + 1 ≤ aCap := hAnsLe; simp only [List.length_append] at h'; exact Nat.le_trans (Nat.le_succ _) h'
        have h2 := Nat.le_trans (Nat.le_add_left _ _) hA
        exact ⟨hF1, hF2, fitsW_bytes_of_enc (Nat.le_trans (Nat.le_add_right _ _) hA) hACapFit, ⟨hF2, fitsW_optBytes_of_enc hF0 hF1 (Nat.le_trans (Nat.le_add_right _ _) h2) hACapFit, fitsW_bytes_of_enc (Nat.le_trans (Nat.le_add_left _ _) h2) hACapFit, trivial⟩, trivial⟩
    | spqrInitRecv _ _ =>
      cases a with | none => exact ⟨hF0, trivial⟩ | some t =>
        rcases t with ⟨x, y⟩
        have hA : (BitCodec.encode x).length + (BitCodec.encode y).length ≤ aCap := by have h' : (BitCodec.encode x ++ BitCodec.encode y).length + 1 ≤ aCap := hAnsLe; rw [List.length_append] at h'; exact Nat.le_trans (Nat.le_succ _) h'
        exact ⟨hF1, hF2, fitsW_bytes_of_enc (Nat.le_trans (Nat.le_add_right _ _) hA) hACapFit, fitsW_optBytes_of_enc hF0 hF1 (Nat.le_trans (Nat.le_add_left _ _) hA) hACapFit, trivial⟩
    | _ => exact fitsW_bytes_of_enc hAnsLe hACapFit
  | inr sq => cases sq with
    | inl _ => exact ⟨hF1, hF0, hF2, hqFit.2.2, fits_mono (shortAns_sigDdh_sig_len hS) (fits_of_ble hw20 rfl), trivial⟩
    | inr _ => exact ⟨hF1, hF1, hF2, hqFit.2.2, trivial, trivial⟩

-- §3. HandlesSigDdhOracle & Canonical Handlers
@[expose] def primSigDdhOp (q : PrimQuery) : OracleComp (unifSpec + SigDdhW) (primSpec.Range q) := query (spec := unifSpec + SigDdhW) (.inr (.inl q))
@[expose] def sigSignOp (q : SigQuery) : OracleComp (unifSpec + SigDdhW) Bytes := query (spec := unifSpec + SigDdhW) (.inr (.inr (.inl q)))
@[expose] def ddhOp (q : DdhQuery) : OracleComp (unifSpec + SigDdhW) Bool := query (spec := unifSpec + SigDdhW) (.inr (.inr (.inr q)))
@[expose] def guardDdhSpec {ι : Type} {W : OracleSpec ι} (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool) (X Y Z : Bytes) : OracleComp (unifSpec + W) Bool :=
  if X.length ≤ 32 ∧ Y.length ≤ 32 ∧ Z.length ≤ 32 then emitDdh (X, Y, Z) else pure false
@[expose] def guardDdhOp (X Y Z : Bytes) : OracleComp (unifSpec + SigDdhW) Bool := guardDdhSpec ddhOp X Y Z

@[expose] def HandlesSigDdhOracle {ι : Type} {W : OracleSpec ι}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes)
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool)
    (oracleSem : OracleHandler W)
    (qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost)
    (qCostSig : (q : SigQuery) → Bytes → Nat → Nat → FCost)
    (qCostDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost) : Prop :=
  (∀ q qCap aCap, oracleSem primSigDdhQuerySchema primSigDdhRespSchema (.tagged 0 (primQueryToFVal q)) qCap aCap =
    emitPrim q >>= fun ans => pure (some (primSigDdhRespToFVal (.inl q) ans, qCostPrim q ans qCap aCap))) ∧
  (∀ q qCap aCap, oracleSem primSigDdhQuerySchema primSigDdhRespSchema (.tagged 1 (.tagged 0 (sigQueryToFVal q))) qCap aCap =
    emitSig q >>= fun ans => pure (some (primSigDdhRespToFVal (.inr (.inl q)) ans, qCostSig q ans qCap aCap))) ∧
  (∀ q qCap aCap, oracleSem primSigDdhQuerySchema primSigDdhRespSchema (.tagged 1 (.tagged 1 (ddhQueryToFVal q))) qCap aCap =
    emitDdh q >>= fun ans => pure (some (primSigDdhRespToFVal (.inr (.inr q)) ans, qCostDdh q ans qCap aCap)))

@[expose] def SigCostBounded (qCostSig : (q : SigQuery) → Bytes → Nat → Nat → FCost) (cS cB cH : Nat) : Prop :=
  ∀ q ans qCap aCap, (qCostSig q ans qCap aCap).q ≤ 1 ∧ (qCostSig q ans qCap aCap).steps ≤ cS * (qCap + aCap + 1) ∧
    (qCostSig q ans qCap aCap).bulk ≤ cB * (qCap + aCap + 1) ∧ (qCostSig q ans qCap aCap).heap ≤ cH * (qCap + aCap + 1)
@[expose] def DdhCostBounded (qCostDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost) (cS cB cH : Nat) : Prop :=
  ∀ q ans qCap aCap, (qCostDdh q ans qCap aCap).q ≤ 1 ∧ (qCostDdh q ans qCap aCap).steps ≤ cS * (qCap + aCap + 1) ∧
    (qCostDdh q ans qCap aCap).bulk ≤ cB * (qCap + aCap + 1) ∧ (qCostDdh q ans qCap aCap).heap ≤ cH * (qCap + aCap + 1)

@[expose] def sigDdhOracleHandlerWith (costPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost)
    (costSig : (q : SigQuery) → Bytes → Nat → Nat → FCost) (costDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost) : OracleHandler SigDdhW :=
  fun qS aS qVal qCap aCap =>
    if wireSchemaEqb qS primSigDdhQuerySchema && wireSchemaEqb aS primSigDdhRespSchema then
      match fvalToPrimSigDdhQuery qVal with
      | some (.inl pq) => primSigDdhOp pq >>= fun a => pure (some (primSigDdhRespToFVal (.inl pq) a, costPrim pq a qCap aCap))
      | some (.inr (.inl sq)) => sigSignOp sq >>= fun a => pure (some (primSigDdhRespToFVal (.inr (.inl sq)) a, costSig sq a qCap aCap))
      | some (.inr (.inr dq)) => ddhOp dq >>= fun a => pure (some (primSigDdhRespToFVal (.inr (.inr dq)) a, costDdh dq a qCap aCap))
      | none => pure none
    else pure none
@[expose] def sigDdhOracleHandler : OracleHandler SigDdhW :=
  sigDdhOracleHandlerWith (fun _ _ q a => primOracleDefaultCost q a) (fun _ _ q a => primOracleDefaultCost q a) (fun _ _ q a => primOracleDefaultCost q a)
@[expose] def sigDdhOracleHandlerZero : OracleHandler SigDdhW :=
  sigDdhOracleHandlerWith (fun _ _ _ _ => { q := 1 }) (fun _ _ _ _ => { q := 1 }) (fun _ _ _ _ => { q := 1 })
theorem handlesSigDdhOracle_with (costPrim costSig costDdh) :
    HandlesSigDdhOracle primSigDdhOp sigSignOp ddhOp (sigDdhOracleHandlerWith costPrim costSig costDdh) costPrim costSig costDdh :=
  ⟨fun _ _ _ => by simp [sigDdhOracleHandlerWith, wireSchemaEqb_refl, fvalToPrimSigDdhQuery, fvalToPrimQuery_toFVal],
   fun _ _ _ => by simp [sigDdhOracleHandlerWith, wireSchemaEqb_refl, fvalToPrimSigDdhQuery, fvalToSigAndDdhQuery, fvalToSigQuery_toFVal],
   fun _ _ _ => by simp [sigDdhOracleHandlerWith, wireSchemaEqb_refl, fvalToPrimSigDdhQuery, fvalToSigAndDdhQuery, fvalToDdhQuery_toFVal]⟩
theorem handlesSigDdhOracle_default :
    HandlesSigDdhOracle primSigDdhOp sigSignOp ddhOp sigDdhOracleHandler (fun _ _ q a => primOracleDefaultCost q a)
      (fun _ _ q a => primOracleDefaultCost q a) (fun _ _ q a => primOracleDefaultCost q a) := handlesSigDdhOracle_with _ _ _
theorem handlesSigDdhOracle_zero :
    HandlesSigDdhOracle primSigDdhOp sigSignOp ddhOp sigDdhOracleHandlerZero (fun _ _ _ _ => { q := 1 })
      (fun _ _ _ _ => { q := 1 }) (fun _ _ _ _ => { q := 1 }) := handlesSigDdhOracle_with _ _ _

@[expose] def emitPrimSigDdhShort (q : PrimQuery) : OracleComp (unifSpec + specAnsAt SigDdhW sigDdhAnsBudget) (primSpec.Range q) := Subtype.val <$> query (spec := unifSpec + specAnsAt SigDdhW sigDdhAnsBudget) (.inr (.inl q))
@[expose] def emitSigShort (q : SigQuery) : OracleComp (unifSpec + specAnsAt SigDdhW sigDdhAnsBudget) Bytes := Subtype.val <$> query (spec := unifSpec + specAnsAt SigDdhW sigDdhAnsBudget) (.inr (.inr (.inl q)))
@[expose] def emitDdhShort (q : DdhQuery) : OracleComp (unifSpec + specAnsAt SigDdhW sigDdhAnsBudget) Bool := Subtype.val <$> query (spec := unifSpec + specAnsAt SigDdhW sigDdhAnsBudget) (.inr (.inr (.inr q)))
@[expose] def restrictSigDdhHandler (oracleSem : OracleHandler SigDdhW) : OracleHandler (specAnsAt SigDdhW sigDdhAnsBudget) :=
  fun qS aS qVal qCap aCap => simulateQ (restrictAnsAt (spec := SigDdhW) sigDdhAnsBudget) (oracleSem qS aS qVal qCap aCap)
theorem handlesSigDdhOracle_restrict {oracleSem : OracleHandler SigDdhW} {costPrim costSig costDdh}
    (hO : HandlesSigDdhOracle primSigDdhOp sigSignOp ddhOp oracleSem costPrim costSig costDdh) :
    HandlesSigDdhOracle emitPrimSigDdhShort emitSigShort emitDdhShort (restrictSigDdhHandler oracleSem) costPrim costSig costDdh :=
  ⟨fun q qc ac => by simp [restrictSigDdhHandler, hO.1 q qc ac, primSigDdhOp, emitPrimSigDdhShort, restrictAnsAt, map_eq_bind_pure_comp],
   fun q qc ac => by simp [restrictSigDdhHandler, hO.2.1 q qc ac, sigSignOp, emitSigShort, restrictAnsAt, map_eq_bind_pure_comp],
   fun q qc ac => by simp [restrictSigDdhHandler, hO.2.2 q qc ac, ddhOp, emitDdhShort, restrictAnsAt, map_eq_bind_pure_comp]⟩

-- §4. `primSigDdhCryptoFns` (31 functions), Lifting Bridge, `wf` & Eval Specs
@[expose] def idSigSignOracle : Nat := 28
@[expose] def idDdhOracle : Nat := 29
@[expose] def idGuardDdhOracle : Nat := 30
@[expose] def primSigDdhCryptoFnsCount : Nat := 31
@[expose] def liftPrimOracleStmt (tmp : FVar) : FStmt → FStmt
  | .seq s1 s2 => .seq (liftPrimOracleStmt tmp s1) (liftPrimOracleStmt tmp s2)
  | .ifTrue c sT sE => .ifTrue c (liftPrimOracleStmt tmp sT) (liftPrimOracleStmt tmp sE)
  | .whileTrue c body => .whileTrue c (liftPrimOracleStmt tmp body)
  | .oracle dst _ _ qV qcV acV => .seq (.mkTag tmp 0 qV) (.seq (.oracle dst primSigDdhQuerySchema primSigDdhRespSchema tmp qcV acV) (.getPay dst dst))
  | s => s
@[expose] def liftPrimOracleFn (fn : FFunc) : FFunc := { arity := fn.arity, nLocals := fn.nLocals + 1, body := liftPrimOracleStmt fn.nLocals fn.body }
@[expose] def sigSignOraclePre : FStmt :=
  seqList [.mkTag 1 0 0, .mkTag 1 1 1, .bytesLen 2 0, .constNat 4 9, .natOp 2 .mul 4 2, .constNat 4 3, .natOp 2 .add 2 4, .constNat 4 131072, .natOp 3 .add 2 4]
@[expose] def sigSignOracleFn : FFunc :=
  { arity := 1, nLocals := 6, body := .seq sigSignOraclePre (.seq (.oracle 5 primSigDdhQuerySchema primSigDdhRespSchema 1 2 3) (.seq (.getPay 5 5) (.seq (.getPay 5 5) (.getField 0 5 1)))) }
@[expose] def ddhOraclePre : FStmt :=
  seqList [.mkTuple 3 [1, 2], .mkTuple 3 [0, 3], .mkTag 3 1 3, .mkTag 3 1 3, .bytesLen 4 0, .bytesLen 6 1, .natOp 4 .add 4 6, .bytesLen 6 2, .natOp 4 .add 4 6, .constNat 6 9, .natOp 4 .mul 6 4, .constNat 6 5, .natOp 4 .add 4 6, .constNat 6 1, .natOp 5 .add 4 6]
@[expose] def ddhOracleFn : FFunc :=
  { arity := 3, nLocals := 8, body := .seq ddhOraclePre (.seq (.oracle 7 primSigDdhQuerySchema primSigDdhRespSchema 3 4 5) (.seq (.getPay 7 7) (.seq (.getPay 7 7) (.getField 0 7 1)))) }
@[expose] def guardDdhOracleFn : FFunc :=
  { arity := 3, nLocals := 10, body := seqList [.constNat 8 33, .bytesLen 9 0, .natOp 9 .lt 9 8, .ifTrue 9 (seqList [.bytesLen 9 1, .natOp 9 .lt 9 8, .ifTrue 9 (seqList [.bytesLen 9 2, .natOp 9 .lt 9 8, .ifTrue 9 ddhOracleFn.body (.constBool 0 false)]) (.constBool 0 false)]) (.constBool 0 false)] }
@[expose] def primSigDdhCryptoFns (baseFnId : Nat) : FProg :=
  Array.mk [liftPrimOracleFn primX25519Fn, liftPrimOracleFn primX25519BaseFn, liftPrimOracleFn primIsCanonicalFn, liftPrimOracleFn primPow8Fn,
    liftPrimOracleFn primSigPkGenFn, liftPrimOracleFn primSigSignFn, liftPrimOracleFn primSigVerifyFn, liftPrimOracleFn primKemKeyGenFn,
    liftPrimOracleFn primKemEncapsFn, liftPrimOracleFn primKemDecapsFn, liftPrimOracleFn primHkdfDerive96Fn, liftPrimOracleFn primRootCreateChainFn,
    liftPrimOracleFn primChainKdfSeedFn, liftPrimOracleFn primChainKdfNextFn, liftPrimOracleFn primSpqrInitSendFn, liftPrimOracleFn primSpqrInitRecvFn,
    liftPrimOracleFn primDeriveMsgKeysFn, liftPrimOracleFn primAeadEncFn, liftPrimOracleFn primAeadDecFn,
    encodeECFn, encodeKEMFn, fitBytesFn, buildSecretsFn, dhOptNonZeroFn, pow8EqFn baseFnId, sampleDRKey96Fn, sampleKemKeyGenFn baseFnId, checkBundleSigsFn baseFnId,
    sigSignOracleFn, ddhOracleFn, guardDdhOracleFn]

theorem primSigDdhCryptoFns_size (baseFnId : Nat) : Array.size (primSigDdhCryptoFns baseFnId) = primSigDdhCryptoFnsCount := rfl
@[expose] def PrimSigDdhInstalled (baseFnId : Nat) (p : FProg) : Prop :=
  ∀ i (hi : i < Array.size (primSigDdhCryptoFns baseFnId)), p[baseFnId + i]? = some (primSigDdhCryptoFns baseFnId)[i]
theorem primSigDdhInstalled_self : PrimSigDdhInstalled 0 (primSigDdhCryptoFns 0) := by intro i hi; simp [Array.getElem?_eq_getElem hi]
theorem primSigDdhInstalled_lookup {baseFnId : Nat} {p : FProg} (hInst : PrimSigDdhInstalled baseFnId p) {i : Nat} (hi : i < primSigDdhCryptoFnsCount) :
    p[baseFnId + i]? = some ((primSigDdhCryptoFns baseFnId)[i]'(by simpa [primSigDdhCryptoFns_size] using hi)) := hInst i (by simpa [primSigDdhCryptoFns_size] using hi)
@[expose] def primSigDdhFnOf (q : PrimQuery) : FFunc := liftPrimOracleFn (primFnOf q)
theorem primSigDdhInstalled_primFn {baseFnId : Nat} {p : FProg} (hInst : PrimSigDdhInstalled baseFnId p) (q : PrimQuery) :
    p[baseFnId + primQueryTag q]? = some (primSigDdhFnOf q) := by cases q <;> exact primSigDdhInstalled_lookup hInst (Nat.le_of_ble_eq_true rfl)

private theorem primSigDdhCryptoFns_get_lt28 (baseFnId : Nat) (i : Nat) (hi : i < 28) :
    (primSigDdhCryptoFns baseFnId)[i]'(Nat.lt_trans hi (Nat.le_of_ble_eq_true rfl)) =
      let fn := (cryptoFns baseFnId)[i]'(by rw [cryptoFns_size]; exact hi); if i < 19 then liftPrimOracleFn fn else fn := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 => rfl
  | n + 28 => exact absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 28 n))

@[expose] def unliftPrimCryptoProg (baseFnId : Nat) (p : FProg) : FProg :=
  Array.ofFn (n := Array.size p) fun i : Fin (Array.size p) =>
    if h1 : baseFnId ≤ i.val then
      if h2 : i.val - baseFnId < 19 then (cryptoFns baseFnId)[i.val - baseFnId]'(by rw [cryptoFns_size]; exact Nat.lt_trans h2 (Nat.le_of_ble_eq_true rfl)) else p[i.val]
    else p[i.val]

theorem cryptoInstalled_unliftPrimCryptoProg {baseFnId : Nat} {p : FProg} (hInst : PrimSigDdhInstalled baseFnId p) :
    CryptoInstalled baseFnId (unliftPrimCryptoProg baseFnId p) := by
  intro i hi
  have hi28 : i < 28 := by simpa [cryptoFns_size, FunVM.Lib.Crypto.cryptoFnsCount] using hi
  have hL := primSigDdhInstalled_lookup hInst (Nat.lt_trans hi28 (Nat.le_of_ble_eq_true rfl))
  have hLtP : baseFnId + i < Array.size p := by cases hEq : p[baseFnId + i]? with | none => rw [hEq] at hL; cases hL | some _ => exact (Array.getElem?_eq_some_iff.1 hEq).1
  simp only [unliftPrimCryptoProg, Array.getElem?_ofFn, hLtP, Nat.le_add_right, ↓reduceDIte, Nat.add_sub_cancel_left]
  by_cases h19 : i < 19
  · simp [h19]
  · simp only [h19, ↓reduceDIte]
    have hP : p[baseFnId + i] = (primSigDdhCryptoFns baseFnId)[i]'(Nat.lt_trans hi28 (Nat.le_of_ble_eq_true rfl)) := by
      have := Array.getElem?_eq_getElem hLtP; rw [this, Option.some.injEq] at hL; exact hL
    rw [hP, primSigDdhCryptoFns_get_lt28 baseFnId i hi28]; simp only [h19, ↓reduceIte]

theorem unliftPrimCryptoProg_arities {baseFnId : Nat} {p : FProg} (hInst : PrimSigDdhInstalled baseFnId p) :
    (unliftPrimCryptoProg baseFnId p).map FFunc.arity = p.map FFunc.arity := by
  apply Array.ext
  · simp [unliftPrimCryptoProg]
  · intro i _ h2; simp only [Array.getElem_map, unliftPrimCryptoProg, Array.getElem_ofFn]
    split
    · rename_i hge; split
      · rename_i hlt
        have hL := primSigDdhInstalled_lookup hInst (Nat.lt_trans hlt (Nat.le_of_ble_eq_true rfl))
        rw [Nat.add_sub_of_le hge, Array.getElem?_eq_getElem (by simpa using h2), Option.some.injEq] at hL
        rw [hL, primSigDdhCryptoFns_get_lt28 baseFnId _ (Nat.lt_trans hlt (Nat.le_of_ble_eq_true rfl))]; simp only [hlt, ↓reduceIte]; rfl
      · rfl
    · rfl

private theorem liftPrimOracleStmt_maxVar {n : Nat} (s : FStmt) (h : s.maxVar ≤ n) : (liftPrimOracleStmt n s).maxVar ≤ n + 1 := by
  cases s with
  | seq s1 s2 => simp only [liftPrimOracleStmt, FStmt.maxVar, Nat.max_le] at h ⊢; exact ⟨liftPrimOracleStmt_maxVar s1 h.1, liftPrimOracleStmt_maxVar s2 h.2⟩
  | ifTrue _ sT sE => simp only [liftPrimOracleStmt, FStmt.maxVar, Nat.max_le] at h ⊢; exact ⟨Nat.le_trans h.1 (Nat.le_succ _), liftPrimOracleStmt_maxVar sT h.2.1, liftPrimOracleStmt_maxVar sE h.2.2⟩
  | whileTrue _ body => simp only [liftPrimOracleStmt, FStmt.maxVar, Nat.max_le] at h ⊢; exact ⟨Nat.le_trans h.1 (Nat.le_succ _), liftPrimOracleStmt_maxVar body h.2⟩
  | oracle dst _ _ qV qcV acV =>
    have h0 : max dst (max qV (max qcV acV)) ≤ n := Nat.le_of_succ_le h; simp only [Nat.max_le] at h0; simp only [liftPrimOracleStmt, FStmt.maxVar, Nat.max_le]
    exact ⟨Nat.succ_le_succ (Nat.max_le.2 ⟨Nat.le_refl _, h0.2.1⟩), Nat.succ_le_succ (Nat.max_le.2 ⟨h0.1, Nat.max_le.2 ⟨Nat.le_refl _, Nat.max_le.2 ⟨h0.2.2.1, h0.2.2.2⟩⟩⟩), Nat.succ_le_succ (Nat.max_le.2 ⟨h0.1, h0.1⟩)⟩
  | _ => exact Nat.le_trans h (Nat.le_succ _)
private theorem liftPrimOracleStmt_wfMeta {arities : Array Nat} {w n : Nat} (hw : 20 ≤ w) (s : FStmt) (h : s.wfMeta arities w) : (liftPrimOracleStmt n s).wfMeta arities w := by
  cases s with
  | seq s1 s2 => exact ⟨liftPrimOracleStmt_wfMeta hw s1 h.1, liftPrimOracleStmt_wfMeta hw s2 h.2⟩
  | ifTrue _ sT sE => exact ⟨liftPrimOracleStmt_wfMeta hw sT h.1, liftPrimOracleStmt_wfMeta hw sE h.2⟩
  | whileTrue _ body => exact liftPrimOracleStmt_wfMeta hw body h
  | oracle _ _ _ _ _ _ => exact ⟨fits_of_ble hw rfl, ⟨primSigDdhQuerySchema_fitsW (fits_of_ble hw rfl), primSigDdhRespSchema_fitsW (fits_of_ble hw rfl)⟩, trivial⟩
  | _ => exact h
private theorem sigDdh_extraFn_wf {arities : Array Nat} {w : Nat} (hw : 20 ≤ w) {fn : FFunc}
    (h1 : Nat.ble 1 fn.nLocals = true) (h2 : Nat.ble fn.arity fn.nLocals = true) (h3 : Nat.ble (fn.nLocals + 1) (2 ^ 20) = true)
    (h4 : Nat.ble fn.body.maxVar fn.nLocals = true) (hM : fn.body.wfMeta arities w) : fn.wf arities w :=
  ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, fits_of_ble hw h3, Nat.le_of_ble_eq_true h4, hM⟩

theorem primSigDdhCryptoFns_wf_in {baseFnId w : Nat} {p : FProg} (hw : 20 ≤ w) (hInst : PrimSigDdhInstalled baseFnId p) :
    ∀ i (hi : i < Array.size (primSigDdhCryptoFns baseFnId)), ((primSigDdhCryptoFns baseFnId)[i]).wf (p.map FFunc.arity) w := by
  have hAr := unliftPrimCryptoProg_arities hInst; have hCWf := cryptoFns_wf_in hw (cryptoInstalled_unliftPrimCryptoProg hInst)
  have hf19 := fits_of_ble hw (c := 19) rfl; intro i hi
  by_cases h28 : i < 28
  · rw [primSigDdhCryptoFns_get_lt28 baseFnId i h28]
    have hCi : ((cryptoFns baseFnId)[i]'(by rw [cryptoFns_size]; exact h28)).wf (p.map FFunc.arity) w := by rw [← hAr]; exact hCWf i (by rw [cryptoFns_size]; exact h28)
    by_cases h19 : i < 19
    · simp only [h19, ↓reduceIte]
      have hNLoc : ((cryptoFns baseFnId)[i]'(by rw [cryptoFns_size]; exact h28)).nLocals + 1 < 2 ^ 20 := by
        match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18 => exact Nat.le_of_ble_eq_true rfl | n + 19 => exact absurd h19 (Nat.not_lt_of_ge (Nat.le_add_left 19 n))
      exact ⟨Nat.le_trans hCi.1 (Nat.le_succ _), Nat.le_trans hCi.2.1 (Nat.le_succ _), Nat.lt_of_lt_of_le hNLoc (Nat.pow_le_pow_right Nat.zero_lt_two hw),
        liftPrimOracleStmt_maxVar _ hCi.2.2.2.1, liftPrimOracleStmt_wfMeta hw _ hCi.2.2.2.2⟩
    · simp only [h19, ↓reduceIte]; exact hCi
  · have hDdhM : ddhOracleFn.body.wfMeta (p.map FFunc.arity) w := by
      simp only [ddhOracleFn, ddhOraclePre, seqList, FStmt.wfMeta]
      exact ⟨⟨fits_of_ble hw rfl, fits_of_ble hw rfl, fits_of_ble hw rfl, fits_of_ble hw rfl, trivial, trivial, trivial, trivial, trivial, fits_of_ble hw rfl, trivial, fits_of_ble hw rfl, trivial, fits_of_ble hw rfl, trivial⟩, ⟨primSigDdhQuerySchema_fitsW hf19, primSigDdhRespSchema_fitsW hf19⟩, trivial, trivial, fits_of_ble hw rfl⟩
    match i, hi, h28 with
    | 28, _, _ => exact sigDdh_extraFn_wf (fn := sigSignOracleFn) hw rfl rfl rfl rfl (by simp only [sigSignOracleFn, sigSignOraclePre, seqList, FStmt.wfMeta]; exact ⟨⟨fits_of_ble hw rfl, fits_of_ble hw rfl, trivial, fits_of_ble hw rfl, trivial, fits_of_ble hw rfl, trivial, fits_of_ble hw rfl, trivial⟩, ⟨primSigDdhQuerySchema_fitsW hf19, primSigDdhRespSchema_fitsW hf19⟩, trivial, trivial, fits_of_ble hw rfl⟩)
    | 29, _, _ => exact sigDdh_extraFn_wf (fn := ddhOracleFn) hw rfl rfl rfl rfl hDdhM
    | 30, _, _ => exact sigDdh_extraFn_wf (fn := guardDdhOracleFn) hw rfl rfl rfl rfl (by simp only [guardDdhOracleFn, seqList, FStmt.wfMeta]; exact ⟨fits_of_ble hw rfl, trivial, trivial, ⟨trivial, trivial, ⟨trivial, trivial, hDdhM, trivial⟩, trivial⟩, trivial⟩)
    | n + 31, hi, _ => exact absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 31 n))

theorem primSigDdhCryptoFns_wf {w : Nat} (hw : 20 ≤ w) : FProg.wf w (primSigDdhCryptoFns 0) :=
  ⟨fits_of_ble hw rfl, primSigDdhCryptoFns_wf_in hw primSigDdhInstalled_self⟩

@[expose] def lowerPrimHandler {ι : Type} {W : OracleSpec ι} (oracleSem : OracleHandler W) : OracleHandler W :=
  fun qS aS qVal qCap aCap =>
    if wireSchemaEqb qS primQuerySchema && wireSchemaEqb aS primRespSchema then
      fOptBind (oracleSem primSigDdhQuerySchema primSigDdhRespSchema (.tagged 0 qVal) qCap aCap)
        fun (v, c) => match v with | .tagged _ inner => pure (some (inner, { steps := 2, heap := 3 } + c)) | _ => pure none
    else pure none
@[expose] def primSigDdhOverhead (q : PrimQuery) : FCost := primOverhead q + { steps := 2, heap := 3 }
@[expose] def sigSignOverhead : FCost := { steps := 12, heap := 20 }
@[expose] def ddhOverhead : FCost := { steps := 22, heap := 36 }
@[expose] def guardDdhOverhead : FCost := { steps := 32, heap := 50 }
@[expose] def PrimSigDdhWrapSpec {ι : Type} {W : OracleSpec ι}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)) (oracleSem : OracleHandler W)
    (qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost) (p : FProg) (fuel : Nat) (fn : FFunc) (args : List FVal) (q : PrimQuery) (over : FCost) : Prop :=
  ∃ envK : primSpec.Range q → FEnv, (∀ ans, envK ans 0 = primAnsToFVal q ans) ∧
    evalFStmt oracleSem p fuel fn.body (mkCalleeEnv args) = emitPrim q >>= fun ans => pure (some (envK ans, over + qCostPrim q ans (primQueryCap q) (primAnsCap q)))
@[expose] def NoOracleStmt : FStmt → Prop
  | .seq s1 s2 => NoOracleStmt s1 ∧ NoOracleStmt s2 | .ifTrue _ sT sE => NoOracleStmt sT ∧ NoOracleStmt sE
  | .whileTrue _ body => NoOracleStmt body | .oracle _ _ _ _ _ _ => False | _ => True
@[expose] def StmtCallsIn (P : Nat → Prop) : FStmt → Prop
  | .seq s1 s2 => StmtCallsIn P s1 ∧ StmtCallsIn P s2 | .ifTrue _ sT sE => StmtCallsIn P sT ∧ StmtCallsIn P sE
  | .whileTrue _ body => StmtCallsIn P body | .call _ fnId _ => P fnId | _ => True

private def PureDetStmt : FStmt → Prop
  | .seq s1 s2 => PureDetStmt s1 ∧ PureDetStmt s2 | .ifTrue _ sT sE => PureDetStmt sT ∧ PureDetStmt sE
  | .whileTrue _ _ | .call _ _ _ | .randBytes _ _ | .oracle _ _ _ _ _ _ => False | _ => True
private theorem liftPrimOracleStmt_of_pureDet {n : Nat} {s : FStmt} (h : PureDetStmt s) : liftPrimOracleStmt n s = s := by
  cases s with
  | seq _ _ => exact congrArg₂ FStmt.seq (liftPrimOracleStmt_of_pureDet h.1) (liftPrimOracleStmt_of_pureDet h.2)
  | ifTrue _ _ _ => exact congrArg₂ (FStmt.ifTrue _) (liftPrimOracleStmt_of_pureDet h.1) (liftPrimOracleStmt_of_pureDet h.2)
  | whileTrue _ _ | call _ _ _ | randBytes _ _ | oracle _ _ _ _ _ _ => exact False.elim h
  | _ => rfl
private theorem evalFStmt_eq_pure_evalPureBlock {ι : Type} {W : OracleSpec ι} (os : OracleHandler W) (p : FProg) (fuel : Nat)
    {s : FStmt} (h : PureDetStmt s) (env : FEnv) : evalFStmt os p fuel s env = pure (evalPureBlock s env) := by
  cases s with
  | skip => cases fuel <;> rfl
  | seq s1 s2 =>
    rw [evalFStmt_seq, evalFStmt_eq_pure_evalPureBlock os p fuel h.1 env]
    cases h1 : evalPureBlock s1 env with | none => simp [evalPureBlock, h1, fOptBind] | some r1 => simp only [evalPureBlock, h1, fOptBind, pure_bind, evalFStmt_eq_pure_evalPureBlock os p fuel h.2 r1.1]; cases evalPureBlock s2 r1.1 <;> simp [fOptMap]
  | ifTrue c sT sE =>
    cases hc : env c with
    | bool b => cases b with
      | true => rw [evalFStmt_ifTrue_true _ _ _ _ _ _ _ hc, evalFStmt_eq_pure_evalPureBlock os p fuel h.1 env]; cases hT : evalPureBlock sT env <;> simp [evalPureBlock, hc, hT, fOptMap]
      | false => rw [evalFStmt_ifTrue_false _ _ _ _ _ _ _ hc, evalFStmt_eq_pure_evalPureBlock os p fuel h.2 env]; cases hE : evalPureBlock sE env <;> simp [evalPureBlock, hc, hE, fOptMap]
    | _ => cases fuel <;> simp [evalFStmt, FunVM.Syntax.evalFStmtStep, evalPureBlock, hc]
  | whileTrue _ _ | call _ _ _ | randBytes _ _ | oracle _ _ _ _ _ _ => exact False.elim h
  | _ => cases fuel <;> simp [evalFStmt, FunVM.Syntax.evalFStmtStep, evalPureBlock]
private theorem evalFStmt_oracle_eq {ι : Type} {W : OracleSpec ι} (os : OracleHandler W) (p : FProg) (fuel : Nat) (dst : FVar) (qS aS : WireSchema) (qV qcV acV : FVar) (env : FEnv) :
    evalFStmt os p fuel (.oracle dst qS aS qV qcV acV) env = match env qcV, env acV with
      | .nat qCap, .nat aCap => fOptMap (fun (v, c) => (Function.update env dst v, c)) (os qS aS (env qV) qCap aCap) | _, _ => pure none := by cases fuel <;> rfl
private theorem evalFStmt_getPay_eq {ι : Type} {W : OracleSpec ι} (os : OracleHandler W) (p : FProg) (fuel : Nat) (dst : FVar) (e : FEnv) :
    evalFStmt os p fuel (.getPay dst dst) e = match e dst with | .tagged _ x => pure (some (Function.update e dst x, { steps := 1 })) | _ => pure none := by
  generalize h : e dst = w; cases fuel <;> cases w <;> simp [evalFStmt, FunVM.Syntax.evalFStmtStep, evalPureAtom, h]
private theorem evalFStmt_getField1_eq {ι : Type} {W : OracleSpec ι} (os : OracleHandler W) (p : FProg) (fuel : Nat) (dst : FVar) (e : FEnv) :
    evalFStmt os p fuel (.getField 0 dst 1) e = match e dst with | .tuple vs => (match vs[1]? with | some val => pure (some (Function.update e 0 val, { steps := 1 })) | none => pure none) | _ => pure none := by
  generalize h : e dst = w; cases w with | tuple vs => cases hv : vs[1]? <;> cases fuel <;> simp [evalFStmt, FunVM.Syntax.evalFStmtStep, evalPureAtom, h, hv] | _ => cases fuel <;> simp [evalFStmt, FunVM.Syntax.evalFStmtStep, evalPureAtom, h]

private theorem evalFStmt_liftPrimOracle_mkOracleWrap {ι : Type} {W : OracleSpec ι} (os : OracleHandler W) (p0 p1 : FProg) (fuel : Nat)
    {n dst qV qcV acV : Nat} {pre : FStmt} (hPure : PureDetStmt pre) (hD : dst ≠ n) (hQC : qcV ≠ n) (hAC : acV ≠ n) (h0 : (0 : Nat) ≠ n) (env : FEnv) :
    ∃ f : FEnv → FEnv, (∀ e, f e 0 = e 0) ∧
      evalFStmt os p1 fuel (liftPrimOracleStmt n (mkOracleWrap pre dst qV qcV acV)) env =
        fOptMap (fun (e, c) => (f e, c)) (evalFStmt (lowerPrimHandler os) p0 fuel (mkOracleWrap pre dst qV qcV acV) env) := by
  have hLPre := liftPrimOracleStmt_of_pureDet (n := n) hPure
  simp only [mkOracleWrap, liftPrimOracleStmt, hLPre, evalFStmt_seq, evalFStmt_eq_pure_evalPureBlock _ _ _ hPure env]
  cases hE : evalPureBlock pre env with
  | none => exact ⟨id, fun _ => rfl, by simp [fOptBind, fOptMap]⟩
  | some r1 =>
    rcases r1 with ⟨env1, c1⟩; refine ⟨fun e => Function.update e n (.tagged 0 (env1 qV)), fun e => by simp [h0], ?_⟩
    simp only [fOptBind, fOptMap, pure_bind, bind_assoc]
    have hTag : evalFStmt os p1 fuel (.mkTag n 0 qV) env1 = pure (some (Function.update env1 n (.tagged 0 (env1 qV)), { steps := 1, heap := 3 })) := by cases fuel <;> simp [evalFStmt, FunVM.Syntax.evalFStmtStep, evalPureAtom]
    rw [hTag]; simp only [pure_bind]; rw [evalFStmt_oracle_eq, evalFStmt_oracle_eq]
    simp only [Function.update_self, Function.update_of_ne hQC, Function.update_of_ne hAC, lowerPrimHandler, wireSchemaEqb_refl, Bool.and_self, ↓reduceIte, fOptBind, fOptMap, bind_assoc]
    cases h1 : env1 qcV with
    | nat qCap => cases h2 : env1 acV with
      | nat aCap =>
        dsimp only; simp only [bind_assoc]; congr 1; funext opt; cases opt with
        | none => rfl
        | some p =>
          rcases p with ⟨v, c⟩; simp only [pure_bind]
          cases v with
          | tagged _ inner =>
            rw [evalFStmt_getPay_eq os p1, Function.update_self]; simp only [pure_bind, Function.update_idem]
            rw [evalFStmt_getPay_eq os p1, evalFStmt_getPay_eq (lowerPrimHandler os) p0, Function.update_self, Function.update_self]
            cases inner with
            | tagged _ pay =>
              simp only [pure_bind, Function.update_idem]
              rw [evalFStmt_getField1_eq os p1, evalFStmt_getField1_eq (lowerPrimHandler os) p0, Function.update_self, Function.update_self]
              cases pay with
              | tuple vs => cases hv : vs[1]? with
                | none => simp only [hv, pure_bind]
                | some val =>
                  simp only [hv, pure_bind]; apply congrArg (fun x => pure (some x)); apply Prod.ext
                  · funext x; by_cases hx0 : x = 0; · subst hx0; simp [h0]
                    by_cases hxd : x = dst; · subst hxd; simp [hx0, hD]
                    by_cases hxn : x = n; · subst hxn; simp [h0.symm, hD.symm]
                    simp [hx0, hxd, hxn]
                  · cases c1; cases c; change FCost.mk _ _ _ _ = FCost.mk _ _ _ _; dsimp only [HAdd.hAdd, Add.add, FCost.add]; congr 1
                    change _ + (1 + (_ + (1 + (1 + 1)))) = _ + (2 + _ + (1 + 1)); rw [Nat.add_comm 2 _, Nat.add_assoc _ 2 2, Nat.add_comm 1 (_ + 3), Nat.add_assoc]
              | _ => simp only [pure_bind]
            | _ => simp only [pure_bind]
          | _ => rw [evalFStmt_getPay_eq os p1, Function.update_self]; simp only [pure_bind]
      | _ => simp []
    | _ => simp []

private theorem primIdx_lift_rel {ι : Type} {W : OracleSpec ι} (os : OracleHandler W) (p0 p1 : FProg) (fuel baseFnId k : Nat) (hk : k < 19) (env : FEnv) :
    ∃ f : FEnv → FEnv, (∀ e, f e 0 = e 0) ∧
      evalFStmt os p1 fuel ((primSigDdhCryptoFns baseFnId)[k]'(Nat.lt_trans hk (Nat.le_of_ble_eq_true rfl))).body env =
        fOptMap (fun (e, c) => (f e, c)) (evalFStmt (lowerPrimHandler os) p0 fuel ((cryptoFns baseFnId)[k]'(by rw [cryptoFns_size]; exact Nat.lt_trans hk (Nat.le_of_ble_eq_true rfl))).body env) := by
  match k with
  | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18 =>
    exact evalFStmt_liftPrimOracle_mkOracleWrap os p0 p1 fuel (by simp [PureDetStmt, seqList])
      (Nat.ne_of_lt (Nat.le_of_ble_eq_true rfl)) (Nat.ne_of_lt (Nat.le_of_ble_eq_true rfl))
      (Nat.ne_of_lt (Nat.le_of_ble_eq_true rfl)) (Nat.ne_of_lt (Nat.le_of_ble_eq_true rfl)) env
  | n + 19 => exact absurd hk (Nat.not_lt_of_ge (Nat.le_add_left 19 n))

section OracleEval
variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
  {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
  {oracleSem : OracleHandler W}
  {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
  {qCostSig : (q : SigQuery) → Bytes → Nat → Nat → FCost}
  {qCostDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost}

theorem handlesPrimOracle_lower (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh) :
    HandlesPrimOracle emitPrim (lowerPrimHandler oracleSem) (fun q a qc ac => { steps := 2, heap := 3 } + qCostPrim q a qc ac) := by
  intro q qc ac _ _; simp only [lowerPrimHandler, wireSchemaEqb_refl, Bool.and_self, ↓reduceIte, hO.1 q qc ac, fOptBind, bind_assoc, pure_bind, primSigDdhRespToFVal]

theorem eval_primSigDdhFn (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh) (p : FProg) (fuel : Nat) (q : PrimQuery) :
    PrimSigDdhWrapSpec emitPrim oracleSem qCostPrim p fuel (primSigDdhFnOf q) (primQueryArgs q) q (primSigDdhOverhead q) := by
  rcases eval_primFn (handlesPrimOracle_lower hO) p fuel q with ⟨e0, h0, hEval0⟩; have hlt := primQueryTag_lt_19 q
  have hRel : ∃ f : FEnv → FEnv, (∀ e, f e 0 = e 0) ∧ evalFStmt oracleSem p fuel (primSigDdhFnOf q).body (mkCalleeEnv (primQueryArgs q)) =
      fOptMap (fun (e, c) => (f e, c)) (evalFStmt (lowerPrimHandler oracleSem) p fuel (primFnOf q).body (mkCalleeEnv (primQueryArgs q))) := by
    cases q <;> exact primIdx_lift_rel oracleSem p p fuel 0 _ hlt _
  rcases hRel with ⟨f, hf0, hEq⟩; refine ⟨fun a => f (e0 a), fun a => by dsimp only; rw [hf0, h0], ?_⟩
  rw [hEq, hEval0]; simp only [fOptMap, bind_assoc, pure_bind, FunVM.Lib.Crypto.qCostAt, primSigDdhOverhead, FCost.add_assoc]

private theorem evalOk_of_bind_some {α : Type} {p : FProg} {fuel : Nat} {s : FStmt} {env : FEnv} {comp : OracleComp (unifSpec + W) α}
    {envK : α → FEnv} {costK : α → FCost} {post : α → FEnv → FCost → Prop}
    (hEval : evalFStmt oracleSem p fuel s env = comp >>= fun a => pure (some (envK a, costK a))) (hp : ∀ a ∈ support comp, post a (envK a) (costK a)) :
    EvalOk oracleSem p fuel s env comp post := by
  refine ⟨comp >>= fun a => pure (a, envK a, costK a), by simp [map_eq_bind_pure_comp], fun ⟨a, e', c⟩ hm => ?_, by rw [hEval]; simp [map_eq_bind_pure_comp]⟩
  rw [mem_support_bind_iff] at hm; rcases hm with ⟨a0, ha0, hEq⟩; rw [mem_support_pure_iff, Prod.mk.injEq, Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl, rfl⟩; exact hp a ha0

theorem eval_primSigDdhFn_ok (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    {cS cB cH : Nat} (hC : PrimCostBounded qCostPrim cS cB cH) (p : FProg) (fuel : Nat) (q : PrimQuery) :
    EvalOk oracleSem p fuel (primSigDdhFnOf q).body (mkCalleeEnv (primQueryArgs q)) (emitPrim q)
      (fun a e' c => e' 0 = primAnsToFVal q a ∧ a ∈ support (emitPrim q) ∧ c.q ≤ 1 ∧
        c.steps ≤ (primSigDdhOverhead q).steps + cS * (primQueryCap q + primAnsCap q + 1) ∧
        c.bulk ≤ cB * (primQueryCap q + primAnsCap q + 1) ∧ c.heap ≤ (primSigDdhOverhead q).heap + cH * (primQueryCap q + primAnsCap q + 1)) := by
  rcases eval_primSigDdhFn hO p fuel q with ⟨_, h0, hEval⟩; refine evalOk_of_bind_some hEval fun a ha => ?_
  rcases hC q a (primQueryCap q) (primAnsCap q) with ⟨hs, hb, hq, hh⟩
  have hQ0 : (primSigDdhOverhead q).q = 0 := by cases q with | deriveMsgKeys _ s? => cases s? <;> rfl | _ => rfl
  have hB0 : (primSigDdhOverhead q).bulk = 0 := by cases q with | deriveMsgKeys _ s? => cases s? <;> rfl | _ => rfl
  exact ⟨h0 a, ha, by change (primSigDdhOverhead q).q + _ ≤ 1; rw [hQ0, Nat.zero_add]; exact hq, Nat.add_le_add_left hs _,
    by change (primSigDdhOverhead q).bulk + _ ≤ _; rw [hB0, Nat.zero_add]; exact hb, Nat.add_le_add_left hh _⟩

theorem evalFStmt_primSigDdh_eq_unlift (oracleSem : OracleHandler W) {baseFnId : Nat} {p : FProg} (hInst : PrimSigDdhInstalled baseFnId p)
    (P : Nat → Prop) (hClosed : ∀ id fn, P id → p[id]? = some fn → NoOracleStmt fn.body ∧ StmtCallsIn (fun j => P j ∨ (baseFnId ≤ j ∧ j < baseFnId + 19)) fn.body) :
    ∀ (fuel : Nat) (s : FStmt), NoOracleStmt s → StmtCallsIn (fun j => P j ∨ (baseFnId ≤ j ∧ j < baseFnId + 19)) s → ∀ env,
      evalFStmt oracleSem p fuel s env = evalFStmt (lowerPrimHandler oracleSem) (unliftPrimCryptoProg baseFnId p) fuel s env := by
  intro fuel; induction fuel with
  | zero =>
    intro s hNo hCalls env; induction s generalizing env with
    | seq _ _ ih1 ih2 => rw [evalFStmt_seq, evalFStmt_seq, ih1 hNo.1 hCalls.1 env]; simp only [fOptBind]; congr 1; funext o; cases o with | none => rfl | some r => dsimp only; rw [ih2 hNo.2 hCalls.2 r.1]
    | ifTrue c _ _ ihT ihE => cases hc : env c with | bool b => (cases b with | false => rw [evalFStmt_ifTrue_false _ _ _ _ _ _ _ hc, evalFStmt_ifTrue_false _ _ _ _ _ _ _ hc, ihE hNo.2 hCalls.2] | true => rw [evalFStmt_ifTrue_true _ _ _ _ _ _ _ hc, evalFStmt_ifTrue_true _ _ _ _ _ _ _ hc, ihT hNo.1 hCalls.1]) | _ => simp [evalFStmt, FunVM.Syntax.evalFStmtStep, hc]
    | call _ fnId _ => cases hp : p[fnId]? <;> cases hp0 : (unliftPrimCryptoProg baseFnId p)[fnId]? <;> simp [evalFStmt, FunVM.Syntax.evalFStmtStep, hp, hp0, fOptMap]
    | oracle _ _ _ _ _ _ => exact False.elim hNo
    | _ => simp [evalFStmt, FunVM.Syntax.evalFStmtStep]
  | succ f ihFuel =>
    intro s hNo hCalls env; induction s generalizing env with
    | seq _ _ ih1 ih2 => rw [evalFStmt_seq, evalFStmt_seq, ih1 hNo.1 hCalls.1 env]; simp only [fOptBind]; congr 1; funext o; cases o with | none => rfl | some r => dsimp only; rw [ih2 hNo.2 hCalls.2 r.1]
    | ifTrue c _ _ ihT ihE => cases hc : env c with | bool b => (cases b with | false => rw [evalFStmt_ifTrue_false _ _ _ _ _ _ _ hc, evalFStmt_ifTrue_false _ _ _ _ _ _ _ hc, ihE hNo.2 hCalls.2] | true => rw [evalFStmt_ifTrue_true _ _ _ _ _ _ _ hc, evalFStmt_ifTrue_true _ _ _ _ _ _ _ hc, ihT hNo.1 hCalls.1]) | _ => simp [evalFStmt, FunVM.Syntax.evalFStmtStep, hc]
    | whileTrue c body _ => cases hc : env c with | bool b => (cases b with | false => simp [evalFStmt, FunVM.Syntax.evalFStmtStep, hc] | true => simp only [evalFStmt, FunVM.Syntax.evalFStmtStep, hc, fOptBind]; rw [ihFuel body hNo hCalls env]; congr 1; funext o; cases o with | none => rfl | some r => dsimp only; rw [ihFuel (.whileTrue c body) hNo hCalls r.1]) | _ => simp [evalFStmt, FunVM.Syntax.evalFStmtStep, hc]
    | call _ fnId args =>
      by_cases hIn19 : baseFnId ≤ fnId ∧ fnId < baseFnId + 19
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hIn19.1; have hk19 : k < 19 := Nat.lt_of_add_lt_add_left hIn19.2
        have hL1 := primSigDdhInstalled_lookup hInst (Nat.lt_trans hk19 (Nat.le_of_ble_eq_true rfl))
        have hL0 := (cryptoInstalled_unliftPrimCryptoProg hInst) k (by rw [cryptoFns_size]; exact Nat.lt_trans hk19 (Nat.le_of_ble_eq_true rfl))
        have hAr : ((primSigDdhCryptoFns baseFnId)[k]'(Nat.lt_trans hk19 (Nat.le_of_ble_eq_true rfl))).arity = ((cryptoFns baseFnId)[k]'(by rw [cryptoFns_size]; exact Nat.lt_trans hk19 (Nat.le_of_ble_eq_true rfl))).arity := by
          rw [primSigDdhCryptoFns_get_lt28 baseFnId k (Nat.lt_trans hk19 (Nat.le_of_ble_eq_true rfl))]; simp only [hk19, ↓reduceIte]; rfl
        simp only [evalFStmt, FunVM.Syntax.evalFStmtStep, hL1, hL0, hAr]; split
        · rcases primIdx_lift_rel oracleSem (unliftPrimCryptoProg baseFnId p) p f baseFnId k hk19 (mkCalleeEnv (args.map env)) with ⟨_, hg0, hEq⟩
          rw [hEq]; simp only [fOptMap, bind_assoc]; congr 1; funext o; cases o with | none => rfl | some r => simp [hg0]
        · rfl
      · have hP : P fnId := hCalls.resolve_right hIn19
        have hEqArr : (unliftPrimCryptoProg baseFnId p)[fnId]? = p[fnId]? := by
          by_cases hSz : fnId < Array.size p
          · simp only [unliftPrimCryptoProg, Array.getElem?_ofFn, hSz, ↓reduceDIte, Array.getElem?_eq_getElem hSz]
            split
            · rename_i hg; have hN : ¬ fnId - baseFnId < 19 := fun hl => hIn19 ⟨hg, by have := Nat.add_lt_add_left hl baseFnId; rwa [Nat.add_sub_of_le hg] at this⟩; simp only [hN, ↓reduceDIte]
            · rfl
          · simp only [unliftPrimCryptoProg, Array.getElem?_ofFn, hSz, ↓reduceDIte, Array.getElem?_eq_none (Nat.not_lt.1 hSz)]
        rw [evalFStmt, evalFStmt, FunVM.Syntax.evalFStmtStep, FunVM.Syntax.evalFStmtStep, hEqArr]
        cases hp : p[fnId]? with
        | none => rfl
        | some fn =>
          dsimp only; split
          · rcases hClosed fnId fn hP hp with ⟨hFnNo, hFnCalls⟩; rw [ihFuel fn.body hFnNo hFnCalls]
          · rfl
    | oracle _ _ _ _ _ _ => exact False.elim hNo
    | _ => simp [evalFStmt, FunVM.Syntax.evalFStmtStep]

theorem eval_pow8EqFn_sigDdh {baseFnId : Nat} {p : FProg} (hInst : PrimSigDdhInstalled baseFnId p) (fuel : Nat) (a b : Bytes) :
    evalFStmt oracleSem p fuel (pow8EqFn baseFnId).body (mkCalleeEnv [.bytes a, .bytes b]) = evalFStmt (lowerPrimHandler oracleSem) (unliftPrimCryptoProg baseFnId p) fuel (pow8EqFn baseFnId).body (mkCalleeEnv [.bytes a, .bytes b]) :=
  evalFStmt_primSigDdh_eq_unlift oracleSem hInst (fun _ => False) (fun _ _ h => False.elim h) fuel _ (by simp [pow8EqFn, seqList, NoOracleStmt]) (by simp [pow8EqFn, seqList, StmtCallsIn, FunVM.Lib.Crypto.idPrimPow8]) _
theorem eval_sampleKemKeyGenFn_sigDdh {baseFnId : Nat} {p : FProg} (hInst : PrimSigDdhInstalled baseFnId p) (fuel : Nat) :
    evalFStmt oracleSem p fuel (sampleKemKeyGenFn baseFnId).body (mkCalleeEnv []) = evalFStmt (lowerPrimHandler oracleSem) (unliftPrimCryptoProg baseFnId p) fuel (sampleKemKeyGenFn baseFnId).body (mkCalleeEnv []) :=
  evalFStmt_primSigDdh_eq_unlift oracleSem hInst (fun _ => False) (fun _ _ h => False.elim h) fuel _ (by simp [sampleKemKeyGenFn, seqList, NoOracleStmt]) (by simp [sampleKemKeyGenFn, seqList, StmtCallsIn, FunVM.Lib.Crypto.idPrimKemKeyGen]) _
theorem eval_checkBundleSigsFn_sigDdh {baseFnId : Nat} {p : FProg} (hInst : PrimSigDdhInstalled baseFnId p) (fuel : Nat) (sigPkB spkB spkSig pqspkB pqspkSig : Bytes) :
    evalFStmt oracleSem p fuel (checkBundleSigsFn baseFnId).body (mkCalleeEnv [.bytes sigPkB, .bytes spkB, .bytes spkSig, .bytes pqspkB, .bytes pqspkSig]) =
      evalFStmt (lowerPrimHandler oracleSem) (unliftPrimCryptoProg baseFnId p) fuel (checkBundleSigsFn baseFnId).body (mkCalleeEnv [.bytes sigPkB, .bytes spkB, .bytes spkSig, .bytes pqspkB, .bytes pqspkSig]) := by
  refine evalFStmt_primSigDdh_eq_unlift oracleSem hInst (fun id => id = baseFnId + 19 ∨ id = baseFnId + 20) ?_ fuel _ (by simp [checkBundleSigsFn, seqList, NoOracleStmt]) (by simp [checkBundleSigsFn, seqList, StmtCallsIn, FunVM.Lib.Crypto.idEncodeEC, FunVM.Lib.Crypto.idEncodeKEM, FunVM.Lib.Crypto.idPrimSigVerify]) _
  intro id fn hId hLookup; rcases hId with rfl | rfl
  · have hL := primSigDdhInstalled_lookup hInst (i := 19) (Nat.le_of_ble_eq_true rfl); rw [hLookup, Option.some.injEq] at hL; subst hL; simp [primSigDdhCryptoFns, encodeECFn, seqList, NoOracleStmt, StmtCallsIn]
  · have hL := primSigDdhInstalled_lookup hInst (i := 20) (Nat.le_of_ble_eq_true rfl); rw [hLookup, Option.some.injEq] at hL; subst hL; simp [primSigDdhCryptoFns, encodeKEMFn, seqList, NoOracleStmt, StmtCallsIn]

private theorem eval_taggedOracleWrap (os : OracleHandler W) (p : FProg) (fuel : Nat) (pre : FStmt) (dst qV qcV acV : FVar) (env0 env1 : FEnv) (cPre : FCost)
    {α : Type} (comp : OracleComp (unifSpec + W) α) (qVal : FVal) (qCap aCap : Nat) (respOf innerOf payOf ansOf : α → FVal) (costOf : α → FCost)
    (hPre : evalPureBlock pre env0 = some (env1, cPre)) (hQ : env1 qV = qVal) (hQC : env1 qcV = .nat qCap) (hAC : env1 acV = .nat aCap)
    (hOra : os primSigDdhQuerySchema primSigDdhRespSchema qVal qCap aCap = comp >>= fun a => pure (some (respOf a, costOf a)))
    (hResp : ∀ a, ∃ t1 t2, respOf a = .tagged t1 (innerOf a) ∧ innerOf a = .tagged t2 (.tuple [payOf a, ansOf a])) :
    ∃ envK : α → FEnv, (∀ a, envK a 0 = ansOf a) ∧
      evalFStmt os p fuel (.seq pre (.seq (.oracle dst primSigDdhQuerySchema primSigDdhRespSchema qV qcV acV) (.seq (.getPay dst dst) (.seq (.getPay dst dst) (.getField 0 dst 1))))) env0 =
        comp >>= fun a => pure (some (envK a, cPre + { steps := 3 } + costOf a)) := by
  let envK : α → FEnv := fun a => Function.update (Function.update (Function.update (Function.update env1 dst (respOf a)) dst (innerOf a)) dst (.tuple [payOf a, ansOf a])) 0 (ansOf a)
  refine ⟨envK, fun a => by simp [envK], ?_⟩
  rw [evalFStmt_seq, evalFStmt_of_evalPureBlock fuel hPre]; simp only [fOptBind, fOptMap, pure_bind]; rw [evalFStmt_seq, evalFStmt_oracle_eq]
  simp only [hQC, hAC, hQ, hOra, fOptBind, fOptMap, bind_assoc, pure_bind]; congr 1; funext a; rcases hResp a with ⟨t1, t2, hR1, hR2⟩
  have hPost : evalPureBlock (.seq (.getPay dst dst) (.seq (.getPay dst dst) (.getField 0 dst 1))) (Function.update env1 dst (respOf a)) = some (envK a, { steps := 3 }) := by
    simp only [evalPureBlock, evalPureAtom, Function.update_self, hR1, hR2, envK, List.getElem?_cons_succ, List.getElem?_cons_zero]; rfl
  rw [evalFStmt_of_evalPureBlock fuel hPost]; simp only [pure_bind]; congr 2; congr 1
  cases cPre; cases costOf a; change FCost.mk _ _ _ _ = FCost.mk _ _ _ _; dsimp only [HAdd.hAdd, Add.add, FCost.add]; congr 1
  change _ + (_ + 3) = (_ + 3) + _; rw [Nat.add_comm _ 3, ← Nat.add_assoc]

private theorem evalPureBlock_of_match {s : FStmt} {env : FEnv} {c : FCost} {P : FEnv → Prop}
    (h : match evalPureBlock s env with | some (e, c') => c' = c ∧ P e | none => False) : ∃ e, evalPureBlock s env = some (e, c) ∧ P e := by
  cases he : evalPureBlock s env with | none => rw [he] at h; exact False.elim h | some r => rw [he] at h; exact ⟨r.1, h.1 ▸ rfl, h.2⟩

theorem eval_sigSignOracleFn (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh) (p : FProg) (fuel : Nat) (msg : Bytes) :
    ∃ envK : Bytes → FEnv, (∀ sig, envK sig 0 = .bytes sig) ∧
      evalFStmt oracleSem p fuel sigSignOracleFn.body (mkCalleeEnv [.bytes msg]) =
        emitSig (.sign msg) >>= fun sig => pure (some (envK sig, sigSignOverhead + qCostSig (.sign msg) sig (sigQueryCap (.sign msg)) (sigAnsCap (.sign msg)))) := by
  have hPre : ∃ e1, evalPureBlock sigSignOraclePre (mkCalleeEnv [.bytes msg]) = some (e1, { steps := 9, heap := 20 }) ∧ e1 1 = .tagged 1 (.tagged 0 (.bytes msg)) ∧ e1 2 = .nat (sigQueryCap (.sign msg)) ∧ e1 3 = .nat (sigAnsCap (.sign msg)) :=
    evalPureBlock_of_match (by simp [sigSignOraclePre, seqList, evalPureBlock, evalPureAtom, FunVM.Syntax.FBinOp.eval, MainSecurity.RAMBinOp.eval, mkCalleeEnv, sigQueryCap, sigAnsCap]; rfl)
  rcases hPre with ⟨e1, hE1, hQ, hQC, hAC⟩
  exact eval_taggedOracleWrap oracleSem p fuel sigSignOraclePre 5 1 2 3 _ e1 _ (emitSig (.sign msg)) (.tagged 1 (.tagged 0 (.bytes msg))) (sigQueryCap (.sign msg)) (sigAnsCap (.sign msg))
    (fun s => primSigDdhRespToFVal (.inr (.inl (.sign msg))) s) (fun s => sigAndDdhRespToFVal (.inl (.sign msg)) s) (fun _ => .bytes msg) (fun s => .bytes s)
    (fun s => qCostSig (.sign msg) s (sigQueryCap (.sign msg)) (sigAnsCap (.sign msg))) hE1 hQ hQC hAC (hO.2.1 (.sign msg) _ _) (fun _ => ⟨1, 0, rfl, rfl⟩)

theorem eval_sigSignOracle_ok (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh) {cS cB cH : Nat} (hC : SigCostBounded qCostSig cS cB cH) (p : FProg) (fuel : Nat) (msg : Bytes) :
    EvalOk oracleSem p fuel sigSignOracleFn.body (mkCalleeEnv [.bytes msg]) (emitSig (.sign msg))
      (fun sig e' c => e' 0 = .bytes sig ∧ sig ∈ support (emitSig (.sign msg)) ∧ c.q ≤ 1 ∧
        c.steps ≤ 12 + cS * (sigQueryCap (.sign msg) + sigAnsCap (.sign msg) + 1) ∧ c.bulk ≤ cB * (sigQueryCap (.sign msg) + sigAnsCap (.sign msg) + 1) ∧ c.heap ≤ 20 + cH * (sigQueryCap (.sign msg) + sigAnsCap (.sign msg) + 1)) := by
  rcases eval_sigSignOracleFn hO p fuel msg with ⟨_, h0, hEval⟩; refine evalOk_of_bind_some hEval fun sig hs => ?_
  rcases hC (.sign msg) sig _ _ with ⟨hq, hs', hb, hh⟩
  exact ⟨h0 sig, hs, by change 0 + _ ≤ 1; rw [Nat.zero_add]; exact hq, Nat.add_le_add_left hs' _, by change 0 + _ ≤ _; rw [Nat.zero_add]; exact hb, Nat.add_le_add_left hh _⟩

private theorem eval_ddhOracleFn_env (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh) (p : FProg) (fuel : Nat) (env : FEnv) (X Y Z : Bytes) (h0 : env 0 = .bytes X) (h1 : env 1 = .bytes Y) (h2 : env 2 = .bytes Z) :
    ∃ envK : Bool → FEnv, (∀ b, envK b 0 = .bool b) ∧
      evalFStmt oracleSem p fuel ddhOracleFn.body env = emitDdh (X, Y, Z) >>= fun b => pure (some (envK b, ddhOverhead + qCostDdh (X, Y, Z) b (ddhQueryCap (X, Y, Z)) (ddhAnsCap (X, Y, Z)))) := by
  have hPre : ∃ e1, evalPureBlock ddhOraclePre env = some (e1, { steps := 19, heap := 36 }) ∧ e1 3 = .tagged 1 (.tagged 1 (ddhQueryToFVal (X, Y, Z))) ∧ e1 4 = .nat (ddhQueryCap (X, Y, Z)) ∧ e1 5 = .nat (ddhAnsCap (X, Y, Z)) :=
    evalPureBlock_of_match (by simp [ddhOraclePre, seqList, evalPureBlock, evalPureAtom, FunVM.Syntax.FBinOp.eval, MainSecurity.RAMBinOp.eval, h0, h1, h2, ddhQueryToFVal, ddhQueryCap, ddhAnsCap]; rfl)
  rcases hPre with ⟨e1, hE1, hQ, hQC, hAC⟩
  exact eval_taggedOracleWrap oracleSem p fuel ddhOraclePre 7 3 4 5 env e1 _ (emitDdh (X, Y, Z)) (.tagged 1 (.tagged 1 (ddhQueryToFVal (X, Y, Z)))) (ddhQueryCap (X, Y, Z)) (ddhAnsCap (X, Y, Z))
    (fun b => primSigDdhRespToFVal (.inr (.inr (X, Y, Z))) b) (fun b => sigAndDdhRespToFVal (.inr (X, Y, Z)) b) (fun _ => ddhQueryToFVal (X, Y, Z)) (fun b => .bool b)
    (fun b => qCostDdh (X, Y, Z) b (ddhQueryCap (X, Y, Z)) (ddhAnsCap (X, Y, Z))) hE1 hQ hQC hAC (hO.2.2 (X, Y, Z) _ _) (fun _ => ⟨1, 1, rfl, rfl⟩)

theorem eval_ddhOracleFn (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh) (p : FProg) (fuel : Nat) (X Y Z : Bytes) :
    ∃ envK : Bool → FEnv, (∀ b, envK b 0 = .bool b) ∧
      evalFStmt oracleSem p fuel ddhOracleFn.body (mkCalleeEnv [.bytes X, .bytes Y, .bytes Z]) = emitDdh (X, Y, Z) >>= fun b => pure (some (envK b, ddhOverhead + qCostDdh (X, Y, Z) b (ddhQueryCap (X, Y, Z)) (ddhAnsCap (X, Y, Z)))) :=
  eval_ddhOracleFn_env hO p fuel _ X Y Z rfl rfl rfl

theorem eval_ddhOracle_ok (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh) {cS cB cH : Nat} (hC : DdhCostBounded qCostDdh cS cB cH) (p : FProg) (fuel : Nat) (X Y Z : Bytes) :
    EvalOk oracleSem p fuel ddhOracleFn.body (mkCalleeEnv [.bytes X, .bytes Y, .bytes Z]) (emitDdh (X, Y, Z))
      (fun b e' c => e' 0 = .bool b ∧ b ∈ support (emitDdh (X, Y, Z)) ∧ c.q ≤ 1 ∧
        c.steps ≤ 22 + cS * (ddhQueryCap (X, Y, Z) + ddhAnsCap (X, Y, Z) + 1) ∧ c.bulk ≤ cB * (ddhQueryCap (X, Y, Z) + ddhAnsCap (X, Y, Z) + 1) ∧ c.heap ≤ 36 + cH * (ddhQueryCap (X, Y, Z) + ddhAnsCap (X, Y, Z) + 1)) := by
  rcases eval_ddhOracleFn hO p fuel X Y Z with ⟨_, h0, hEval⟩; refine evalOk_of_bind_some hEval fun b hb => ?_
  rcases hC (X, Y, Z) b _ _ with ⟨hq, hs, hb', hh⟩
  exact ⟨h0 b, hb, by change 0 + _ ≤ 1; rw [Nat.zero_add]; exact hq, Nat.add_le_add_left hs _, by change 0 + _ ≤ _; rw [Nat.zero_add]; exact hb', Nat.add_le_add_left hh _⟩

theorem eval_guardDdhOracle_ok (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh) {cS cB cH : Nat} (hC : DdhCostBounded qCostDdh cS cB cH) (p : FProg) (fuel : Nat) (X Y Z : Bytes) :
    EvalOk oracleSem p fuel guardDdhOracleFn.body (mkCalleeEnv [.bytes X, .bytes Y, .bytes Z]) (guardDdhSpec emitDdh X Y Z)
      (fun b e' c => e' 0 = .bool b ∧ c.q ≤ 1 ∧ c.steps ≤ 32 + 1740 * cS ∧ c.bulk ≤ 1740 * cB ∧ c.heap ≤ 50 + 1740 * cH) := by
  let env0 := mkCalleeEnv [.bytes X, .bytes Y, .bytes Z]
  have hFalse : ∀ {ks kh : Nat}, ks ≤ 32 → kh ≤ 50 → (∃ e', evalPureBlock guardDdhOracleFn.body env0 = some (e', { steps := ks, heap := kh }) ∧ e' 0 = .bool false) →
      EvalOk oracleSem p fuel guardDdhOracleFn.body env0 (pure false) (fun b e' c => e' 0 = .bool b ∧ c.q ≤ 1 ∧ c.steps ≤ 32 + 1740 * cS ∧ c.bulk ≤ 1740 * cB ∧ c.heap ≤ 50 + 1740 * cH) :=
    fun hks hkh ⟨_, hP, h0⟩ => EvalOk.of_evalPureBlock hP ⟨h0, Nat.zero_le _, Nat.le_trans hks (Nat.le_add_right _ _), Nat.zero_le _, Nat.le_trans hkh (Nat.le_add_right _ _)⟩
  by_cases hX : X.length ≤ 32
  · have hXlt : decide (X.length < 33) = true := decide_eq_true (Nat.lt_succ_of_le hX)
    by_cases hY : Y.length ≤ 32
    · have hYlt : decide (Y.length < 33) = true := decide_eq_true (Nat.lt_succ_of_le hY)
      by_cases hZ : Z.length ≤ 32
      · have hZlt : decide (Z.length < 33) = true := decide_eq_true (Nat.lt_succ_of_le hZ)
        have hCaps : ddhQueryCap (X, Y, Z) + ddhAnsCap (X, Y, Z) + 1 ≤ 1740 := by
          have hQ : ddhQueryCap (X, Y, Z) ≤ 869 := Nat.add_le_add_right (Nat.mul_le_mul_left 9 (Nat.add_le_add (Nat.add_le_add hX hY) hZ)) 5
          exact Nat.add_le_add_right (Nat.add_le_add hQ (Nat.add_le_add_right hQ 1)) 1
        simp only [guardDdhSpec, hX, hY, hZ, and_self, ↓reduceIte]
        let env1 := Function.update (Function.update env0 8 (.nat 33)) 9 (.bool true)
        refine EvalOk.peel_prefix (n := 3) (env' := env1) (cPre := { steps := 3, heap := 6 }) (by simp [guardDdhOracleFn, seqList, FunVM.Pqxdh.KeyInd.ShcrEvalBase.evalPurePrefix, evalPureBlock, evalPureAtom, FunVM.Syntax.FBinOp.eval, env0, env1, mkCalleeEnv, hXlt, Function.update_idem]; exact ⟨rfl, rfl⟩) ?_
        refine EvalOk.ifTrue_true (by simp [env1]) (EvalOk.peel_prefix (n := 2) (env' := env1) (cPre := { steps := 2, heap := 4 }) (by simp [FunVM.Pqxdh.KeyInd.ShcrEvalBase.evalPurePrefix, evalPureBlock, evalPureAtom, FunVM.Syntax.FBinOp.eval, env0, env1, mkCalleeEnv, hYlt, Function.update_idem]; exact ⟨rfl, rfl⟩) ?_)
        refine EvalOk.ifTrue_true (by simp [env1]) (EvalOk.peel_prefix (n := 2) (env' := env1) (cPre := { steps := 2, heap := 4 }) (by simp [FunVM.Pqxdh.KeyInd.ShcrEvalBase.evalPurePrefix, evalPureBlock, evalPureAtom, FunVM.Syntax.FBinOp.eval, env0, env1, mkCalleeEnv, hZlt, Function.update_idem]; exact ⟨rfl, rfl⟩) ?_)
        refine EvalOk.ifTrue_true (by simp [env1]) ?_
        rcases eval_ddhOracleFn_env hO p fuel env1 X Y Z rfl rfl rfl with ⟨_, h0, hEvalD⟩
        refine evalOk_of_bind_some hEvalD fun b _ => ?_; rcases hC (X, Y, Z) b _ _ with ⟨hq, hs, hb', hh⟩
        refine ⟨h0 b, by change 0 + (0 + (0 + (0 + (0 + (0 + (0 + _)))))) ≤ 1; simp only [Nat.zero_add]; exact hq, ?_, ?_, ?_⟩
        · change 3 + (1 + (2 + (1 + (2 + (1 + (22 + _)))))) ≤ 32 + 1740 * cS; simp only [← Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_trans hs (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right cS hCaps)) 32
        · change 0 + (0 + (0 + (0 + (0 + (0 + (0 + _)))))) ≤ 1740 * cB; simp only [Nat.zero_add]; exact Nat.le_trans hb' (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right cB hCaps)
        · change 6 + (0 + (4 + (0 + (4 + (0 + (36 + _)))))) ≤ 50 + 1740 * cH; simp only [Nat.zero_add, ← Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_trans hh (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right cH hCaps)) 50
      · have hZge : decide (Z.length < 33) = false := decide_eq_false (fun h => hZ (Nat.le_of_lt_succ h)); simp only [guardDdhSpec, hZ, and_false, ↓reduceIte]
        exact hFalse (ks := 11) (kh := 16) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (evalPureBlock_of_match (by simp [guardDdhOracleFn, seqList, evalPureBlock, evalPureAtom, FunVM.Syntax.FBinOp.eval, env0, mkCalleeEnv, hXlt, hYlt, hZge]; rfl))
    · have hYge : decide (Y.length < 33) = false := decide_eq_false (fun h => hY (Nat.le_of_lt_succ h)); simp only [guardDdhSpec, hY, false_and, and_false, ↓reduceIte]
      exact hFalse (ks := 8) (kh := 12) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (evalPureBlock_of_match (by simp [guardDdhOracleFn, seqList, evalPureBlock, evalPureAtom, FunVM.Syntax.FBinOp.eval, env0, mkCalleeEnv, hXlt, hYge]; rfl))
  · have hXge : decide (X.length < 33) = false := decide_eq_false (fun h => hX (Nat.le_of_lt_succ h)); simp only [guardDdhSpec, hX, false_and, ↓reduceIte]
    exact hFalse (ks := 5) (kh := 8) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (evalPureBlock_of_match (by simp [guardDdhOracleFn, seqList, evalPureBlock, evalPureAtom, FunVM.Syntax.FBinOp.eval, env0, mkCalleeEnv, hXge]; rfl))

end OracleEval

-- §5. Routing (`routeUnifAssoc`), DDH Guard & `GapSig` / `GapDh` Bridges
@[expose] def unreassocSigDdhImpl : QueryImpl (PrimBaseSpec + sigAndDdhSpec) (OracleComp (unifSpec + SigDdhW)) where
  toFun
  | .inl (.inl n) => query (spec := unifSpec + SigDdhW) (.inl n)
  | .inl (.inr pq) => primSigDdhOp pq | .inr (.inl sq) => sigSignOp sq | .inr (.inr dq) => ddhOp dq
@[expose] def unreassocSigDdh {α : Type} (mx : OracleComp (PrimBaseSpec + sigAndDdhSpec) α) : OracleComp (unifSpec + SigDdhW) α := simulateQ unreassocSigDdhImpl mx
@[expose] def unreassocSigDdhGuardedImpl : QueryImpl (PrimBaseSpec + sigAndDdhSpec) (OracleComp (unifSpec + SigDdhW)) where
  toFun
  | .inl (.inl n) => query (spec := unifSpec + SigDdhW) (.inl n)
  | .inl (.inr pq) => primSigDdhOp pq | .inr (.inl sq) => sigSignOp sq | .inr (.inr (X, Y, Z)) => guardDdhOp X Y Z
@[expose] def unreassocSigDdhGuarded {α : Type} (mx : OracleComp (PrimBaseSpec + sigAndDdhSpec) α) : OracleComp (unifSpec + SigDdhW) α := simulateQ unreassocSigDdhGuardedImpl mx
@[expose] def guardDdhImpl {m : Type → Type} [Pure m] (impl : QueryImpl (PrimBaseSpec + sigAndDdhSpec) m) : QueryImpl (PrimBaseSpec + sigAndDdhSpec) m where
  toFun
  | .inl q => impl (.inl q) | .inr (.inl s) => impl (.inr (.inl s))
  | .inr (.inr (X, Y, Z)) => if X.length ≤ 32 ∧ Y.length ≤ 32 ∧ Z.length ≤ 32 then impl (.inr (.inr (X, Y, Z))) else pure false
@[expose] def DdhZBounded32 {α : Type} : OracleComp (PrimBaseSpec + sigAndDdhSpec) α → Prop
  | .pure _ => True | .queryBind (.inr (.inr (_, _, Z))) k => Z.length ≤ 32 ∧ ∀ b, DdhZBounded32 (k b) | .queryBind _ k => ∀ a, DdhZBounded32 (k a)

theorem routeUnifAssoc_unreassocSigDdh {α : Type} (mx : OracleComp (PrimBaseSpec + sigAndDdhSpec) α) :
    simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) (unreassocSigDdh mx) = mx := by
  induction mx with | pure _ => rfl | queryBind q k ih =>
    rw [unreassocSigDdh, simulateQ_queryBind']
    cases q with
    | inl q1 => cases q1 <;> (simp only [unreassocSigDdhImpl, primSigDdhOp, QueryImpl.mk_apply, simulateQ_bind]; change OracleComp.queryBind _ _ = OracleComp.queryBind _ _; congr 1; funext x; exact ih x)
    | inr q2 => cases q2 <;> (simp only [unreassocSigDdhImpl, sigSignOp, ddhOp, QueryImpl.mk_apply, simulateQ_bind]; change OracleComp.queryBind _ _ = OracleComp.queryBind _ _; congr 1; funext x; exact ih x)

theorem unreassocSigDdh_routeUnifAssoc {α : Type} (mx : OracleComp (unifSpec + SigDdhW) α) :
    unreassocSigDdh (simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) mx) = mx := by
  induction mx with | pure _ => rfl | queryBind q k ih =>
    rw [simulateQ_queryBind']
    cases q with
    | inl _ => simp only [unreassocSigDdh, routeUnifAssoc, QueryImpl.mk_apply, simulateQ_bind]; change OracleComp.queryBind _ _ = OracleComp.queryBind _ _; congr 1; funext x; exact ih x
    | inr q1 => cases q1 with
      | inl _ => simp only [unreassocSigDdh, routeUnifAssoc, QueryImpl.mk_apply, simulateQ_bind]; change OracleComp.queryBind _ _ = OracleComp.queryBind _ _; congr 1; funext x; exact ih x
      | inr q2 => cases q2 <;> (simp only [unreassocSigDdh, routeUnifAssoc, QueryImpl.mk_apply, simulateQ_bind]; change OracleComp.queryBind _ _ = OracleComp.queryBind _ _; congr 1; funext x; exact ih x)

theorem simulateQ_routeUnifAssoc_guarded {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (impl : QueryImpl (PrimBaseSpec + sigAndDdhSpec) m) (mx : OracleComp (PrimBaseSpec + sigAndDdhSpec) α) :
    simulateQ impl (simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) (unreassocSigDdhGuarded mx)) = simulateQ (guardDdhImpl impl) mx := by
  induction mx with | pure _ => rfl | queryBind q k ih =>
    rw [unreassocSigDdhGuarded, simulateQ_queryBind', simulateQ_queryBind']
    cases q with
    | inl q1 => cases q1 <;> (simp only [unreassocSigDdhGuardedImpl, primSigDdhOp, guardDdhImpl, QueryImpl.mk_apply, simulateQ_bind, simulateQ_query', routeUnifAssoc]; congr 1; funext x; exact ih x)
    | inr q2 => cases q2 with
      | inl _ => simp only [unreassocSigDdhGuardedImpl, sigSignOp, guardDdhImpl, QueryImpl.mk_apply, simulateQ_bind, simulateQ_query', routeUnifAssoc]; congr 1; funext x; exact ih x
      | inr dq =>
        rcases dq with ⟨X, Y, Z⟩
        by_cases h : X.length ≤ 32 ∧ Y.length ≤ 32 ∧ Z.length ≤ 32
        · simp only [unreassocSigDdhGuardedImpl, guardDdhOp, guardDdhSpec, ddhOp, guardDdhImpl, QueryImpl.mk_apply, h, and_self, ↓reduceIte, simulateQ_bind, simulateQ_query', routeUnifAssoc]; congr 1; funext x; exact ih x
        · simp only [unreassocSigDdhGuardedImpl, guardDdhOp, guardDdhSpec, guardDdhImpl, QueryImpl.mk_apply, h, ↓reduceIte, pure_bind]; exact ih false

theorem simulateQ_routeUnifAssoc_primSigDdhOp (q : PrimQuery) : simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) (primSigDdhOp q) = primSigDdhQ q := by simp [primSigDdhOp, primSigDdhQ, routeUnifAssoc]
theorem simulateQ_routeUnifAssoc_sigSignOp (msg : Bytes) : simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) (sigSignOp (.sign msg)) = sigChalQ msg := by simp [sigSignOp, sigChalQ, routeUnifAssoc]
theorem simulateQ_routeUnifAssoc_ddhOp (X Y Z : Bytes) : simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) (ddhOp (X, Y, Z)) = query (spec := PrimBaseSpec + sigAndDdhSpec) (.inr (.inr (X, Y, Z))) := by simp [ddhOp, routeUnifAssoc]
theorem simulateQ_routeUnifAssoc_guardDdhOp (X Y Z : Bytes) : simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) (guardDdhOp X Y Z) =
    if X.length ≤ 32 ∧ Y.length ≤ 32 ∧ Z.length ≤ 32 then query (spec := PrimBaseSpec + sigAndDdhSpec) (.inr (.inr (X, Y, Z))) else pure false := by
  by_cases h : X.length ≤ 32 ∧ Y.length ≤ 32 ∧ Z.length ≤ 32 <;> simp [guardDdhOp, guardDdhSpec, ddhOp, routeUnifAssoc, h]

private theorem qb_step {ι₁ ι₂ : Type} {W₁ : OracleSpec.{0, 0} ι₁} {W₂ : OracleSpec.{0, 0} ι₂} {α : Type}
    {p1 : ι₁ → Prop} [DecidablePred p1] {p2 : ι₂ → Prop} [DecidablePred p2] {q1 : ι₁} {q2 : ι₂} {n : Nat} {f : W₁.Range q1 → OracleComp W₂ α}
    (hImp : p2 q2 → p1 q1) (hVal : ¬ p1 q1 ∨ 0 < n) (hSub : ∀ a, (f a).IsQueryBoundP p2 (if p1 q1 then n - 1 else n)) :
    (¬ p2 q2 ∨ 0 < n) ∧ ∀ a, (f a).IsQueryBoundP p2 (if p2 q2 then n - 1 else n) := by
  refine ⟨hVal.imp (fun hnp hp2 => hnp (hImp hp2)) id, fun a => ?_⟩
  by_cases hp2 : p2 q2
  · simpa [hImp hp2, hp2] using hSub a
  · by_cases hp1 : p1 q1
    · simp only [hp2, ↓reduceIte]; have h := hSub a; simp only [hp1, ↓reduceIte] at h; exact h.mono (Nat.sub_le n 1)
    · simpa [hp1, hp2] using hSub a

theorem routeUnifAssoc_queryBound {α : Type} (p1 : (unifSpec + SigDdhW).Domain → Prop) [DecidablePred p1]
    (p2 : (PrimBaseSpec + sigAndDdhSpec).Domain → Prop) [DecidablePred p2]
    (hMap : ∀ q, (match q with | .inl u => p2 (.inl (.inl u)) | .inr (.inl pq) => p2 (.inl (.inr pq)) | .inr (.inr sq) => p2 (.inr sq)) → p1 q)
    (mx : OracleComp (unifSpec + SigDdhW) α) {n : Nat} (hB : mx.IsQueryBoundP p1 n) : (simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) mx).IsQueryBoundP p2 n := by
  induction mx generalizing n with
  | pure a => exact OracleComp.isQueryBoundP_pure p2 a n
  | queryBind q k ih =>
    rw [isQueryBoundP_queryBind_iff'] at hB; rw [simulateQ_queryBind']
    cases q with
    | inl u => simp only [routeUnifAssoc, QueryImpl.mk_apply, isQueryBoundP_query_bind_iff']; exact qb_step (p1 := p1) (p2 := p2) (q1 := .inl u) (hMap (.inl u)) hB.1 fun a => ih a (hB.2 a)
    | inr q1 => cases q1 with
      | inl pq => simp only [routeUnifAssoc, QueryImpl.mk_apply, isQueryBoundP_query_bind_iff']; exact qb_step (p1 := p1) (p2 := p2) (q1 := .inr (.inl pq)) (hMap (.inr (.inl pq))) hB.1 fun a => ih a (hB.2 a)
      | inr sq => simp only [routeUnifAssoc, QueryImpl.mk_apply, isQueryBoundP_query_bind_iff']; exact qb_step (p1 := p1) (p2 := p2) (q1 := .inr (.inr sq)) (hMap (.inr (.inr sq))) hB.1 fun a => ih a (hB.2 a)

theorem routeUnifAssoc_queryBound_prim {α : Type} (mx : OracleComp (unifSpec + SigDdhW) α) {n : Nat}
    (hB : mx.IsQueryBoundP (fun q => (match q with | .inr (.inl _) => true | _ => false) = true) n) :
    (simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) mx).IsQueryBoundP (fun q => isPrimQuery q = true) n :=
  routeUnifAssoc_queryBound _ _ (by intro q; rcases q with _ | _ | _ <;> simp [isPrimQuery]) mx hB
theorem routeUnifAssoc_queryBound_sig {α : Type} (mx : OracleComp (unifSpec + SigDdhW) α) {n : Nat}
    (hB : mx.IsQueryBoundP (fun q => (match q with | .inr (.inr (.inl _)) => true | _ => false) = true) n) :
    (simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) mx).IsQueryBoundP (fun q => isSigChalQuery q = true) n :=
  routeUnifAssoc_queryBound _ _ (by intro q; rcases q with _ | _ | (_ | _) <;> simp [isSigChalQuery]) mx hB
theorem routeUnifAssoc_queryBound_ddh {α : Type} (mx : OracleComp (unifSpec + SigDdhW) α) {n : Nat}
    (hB : mx.IsQueryBoundP (fun q => (match q with | .inr (.inr (.inr _)) => true | _ => false) = true) n) :
    (simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) mx).IsQueryBoundP (fun q => isDdhChalQuery q = true) n :=
  routeUnifAssoc_queryBound _ _ (by intro q; rcases q with _ | _ | (_ | _) <;> simp [isDdhChalQuery]) mx hB

private theorem onPrimeSubgroupKey_len32 {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) {pk : Bytes} (h : onPrimeSubgroupKey P pk) : pk.length = 32 := by
  rcases h with hCurve | hPow
  · rcases hCurve with hCan | ⟨e, _, hEq⟩
    · rw [hP.isCanonical_eq_isCanonicalRef] at hCan; unfold isCanonicalRef at hCan
      split at hCan
      · rename_i hCond; simp only [Bool.and_eq_true, beq_iff_eq] at hCond; exact hCond.1.1
      · cases hCan
    · exact hP.pow8_base_len pk e hEq
  · exact hPow.1
theorem isValidDhTriple_len32_xy {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) {X Y Z : Bytes} (h : P.isValidDhTriple X Y Z = true) : X.length = 32 ∧ Y.length = 32 :=
  let hRef := (hP.isValidDhTriple_eq_ref X Y Z).1 h; ⟨onPrimeSubgroupKey_len32 hP hRef.1, onPrimeSubgroupKey_len32 hP hRef.2.1⟩
theorem isValidDhTriple_eq_false_of_gt32_xy {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) {X Y Z : Bytes} (h : ¬ (X.length ≤ 32 ∧ Y.length ≤ 32)) : P.isValidDhTriple X Y Z = false := by
  cases hV : P.isValidDhTriple X Y Z with | false => rfl | true => rcases isValidDhTriple_len32_xy hP hV with ⟨hX, hY⟩; exact absurd ⟨Nat.le_of_eq hX, Nat.le_of_eq hY⟩ h

theorem simulateQ_guardDdhImpl_eq_of_ddhZBounded {m : Type → Type} [Monad m] [LawfulMonad m] {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (impl : QueryImpl (PrimBaseSpec + sigAndDdhSpec) m) (hDdh : ∀ X Y Z, impl (.inr (.inr (X, Y, Z))) = pure (P.isValidDhTriple X Y Z))
    {α : Type} (mx : OracleComp (PrimBaseSpec + sigAndDdhSpec) α) (hZ : DdhZBounded32 mx) : simulateQ (guardDdhImpl impl) mx = simulateQ impl mx := by
  induction mx with | pure _ => rfl | queryBind q k ih =>
    rw [simulateQ_queryBind', simulateQ_queryBind']
    cases q with
    | inl _ => simp only [guardDdhImpl, QueryImpl.mk_apply]; congr 1; funext a; exact ih a (hZ a)
    | inr q2 => cases q2 with
      | inl _ => simp only [guardDdhImpl, QueryImpl.mk_apply]; congr 1; funext a; exact ih a (hZ a)
      | inr dq =>
        rcases dq with ⟨X, Y, Z⟩; rcases hZ with ⟨hZ32, hK⟩; simp only [guardDdhImpl, QueryImpl.mk_apply]
        by_cases hXY : X.length ≤ 32 ∧ Y.length ≤ 32
        · simp only [hXY.1, hXY.2, hZ32, and_self, ↓reduceIte]; congr 1; funext b; exact ih b (hK b)
        · have hN : ¬ (X.length ≤ 32 ∧ Y.length ≤ 32 ∧ Z.length ≤ 32) := fun h => hXY ⟨h.1, h.2.1⟩
          simp only [hN, ↓reduceIte]; rw [hDdh, isValidDhTriple_eq_false_of_gt32_xy hP hXY]; congr 1; funext b; exact ih b (hK b)

theorem gapSigEufCma_eq_of_guarded {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (A B : GapSigEufCmaAdv)
    (hRun : ∀ pk, B.run pk = simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) (unreassocSigDdhGuarded (A.run pk))) (hZ : ∀ pk, DdhZBounded32 (A.run pk)) :
    GapSigEufCma P P.isValidDhTriple B = GapSigEufCma P P.isValidDhTriple A := by
  have hExp : gapSigEufCmaExp P P.isValidDhTriple B = gapSigEufCmaExp P P.isValidDhTriple A := by
    unfold gapSigEufCmaExp; congr 1; funext sk; dsimp only; rw [hRun, simulateQ_routeUnifAssoc_guarded, simulateQ_guardDdhImpl_eq_of_ddhZBounded hP _ (fun _ _ _ => rfl) (A.run _) (hZ _)]
  simp only [GapSigEufCma, hExp]
theorem gapDhWithSign_eq_of_guarded {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (A B : GapDhWithSignAdv)
    (hRun : ∀ U V, B.run U V = simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) (unreassocSigDdhGuarded (A.run U V))) (hZ : ∀ U V, DdhZBounded32 (A.run U V)) :
    GapDhWithSign P P.isValidDhTriple P.pow8 B = GapDhWithSign P P.isValidDhTriple P.pow8 A := by
  have hExp : gapDhWithSignExp P P.isValidDhTriple P.pow8 B = gapDhWithSignExp P P.isValidDhTriple P.pow8 A := by
    unfold gapDhWithSignExp; congr 1; funext u; congr 1; funext v; dsimp only; rw [hRun, simulateQ_routeUnifAssoc_guarded, simulateQ_guardDdhImpl_eq_of_ddhZBounded hP _ (fun _ _ _ => rfl) (A.run _ _) (hZ _ _)]
  simp only [GapDhWithSign, hExp]
theorem gapSigNativeRAMWithin_of_targetRAMWithin {w T D : Nat} {A : GapSigEufCmaAdv} {g : Bytes → OracleComp (unifSpec + SigDdhW) (Bytes × Bytes)}
    (hTgt : TargetRAMWithin SigDdhW w ramWireMin sigDdhAnsBudget T (A.q_sig + A.q_ddh + A.q_prim) D g)
    (hRun : ∀ pk : Bytes, (BitCodec.encode pk).length ≤ ramWireMin → A.run pk = simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) (g pk)) : GapSigNativeRAMWithin w T D A := ⟨g, hTgt, hRun⟩
theorem gapDhNativeRAMWithin_of_targetRAMWithin {w T D : Nat} {A : GapDhWithSignAdv} {g : (Bytes × Bytes) → OracleComp (unifSpec + SigDdhW) Bytes}
    (hTgt : TargetRAMWithin SigDdhW w ramWireMin sigDdhAnsBudget T (A.q_ddh + A.q_sig + A.q_prim) D g)
    (hRun : ∀ U V : Bytes, (BitCodec.encode (U, V)).length ≤ ramWireMin → A.run U V = simulateQ (routeUnifAssoc primSpec sigAndDdhSpec) (g (U, V))) : GapDhNativeRAMWithin w T D A := ⟨g, hTgt, hRun⟩

-- §6. `ShortAnsAt` for `primImpl` / `sigDdhGap{Dh,Sig}Impl` & `eqOnAnsAt` Lift
theorem sigSign_length_eq_64 {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (sk msg r : Bytes) : (P.sigSign sk msg r).length = 64 := by
  have hv := hP.sig_corr sk msg r; rw [hP.sigVerify_eq_xeddsaVerifyRef] at hv; unfold xeddsaVerifyRef at hv
  split at hv
  · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.2
  · cases hv
private theorem toBlocks16_length_mul_le : ∀ (bs : Bytes), (toBlocks16 bs).length * 16 ≤ bs.length := by
  intro bs; induction hLen : bs.length using Nat.strong_induction_on generalizing bs with
  | ind n ih =>
    unfold toBlocks16; split
    · rename_i hge; rw [List.length_cons, Nat.succ_mul]
      have hge' : 16 ≤ n := hLen ▸ hge
      have hSub := ih (n - 16) (Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos 15) hge') (Nat.succ_pos 15)) (bs.drop 16) (by rw [List.length_drop, hLen])
      exact Nat.le_trans (Nat.add_le_add_right hSub 16) (Nat.le_of_eq (Nat.sub_add_cancel hge'))
    · exact Nat.zero_le _
private theorem fromBlocks16_cons (x : Bytes) (xs : List Bytes) : fromBlocks16 (x :: xs) = x ++ fromBlocks16 xs := rfl
private theorem fromBlocks16_cbcEnc_len (f : Bytes → Bytes → Bytes) (k iv : Bytes) : ∀ blks : List Bytes, (fromBlocks16 (cbcEncBlocksWith f k iv blks)).length = blks.length * 16
  | [] => rfl | _ :: _ => by rw [cbcEncBlocksWith, fromBlocks16_cons, List.length_append, fitBytesRef_length, fromBlocks16_cbcEnc_len, List.length_cons, Nat.succ_mul, Nat.add_comm]
private theorem fromBlocks16_cbcDec_len_le (f : Bytes → Bytes → Bytes) (k iv : Bytes) : ∀ blks : List Bytes, (fromBlocks16 (cbcDecBlocksWith f k iv blks)).length ≤ blks.length * 16
  | [] => Nat.le_refl 0 | b :: blks => by
    rw [cbcDecBlocksWith, fromBlocks16_cons, List.length_append, xorBytes, List.length_zipWith, fitBytesRef_length, fitBytesRef_length, Nat.min_self, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add_right (fromBlocks16_cbcDec_len_le f k (fitBytesRef 16 b) blks) 16
theorem aeadEnc_length_le {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (mk : MessageKeys) (ad pt : Bytes) : (P.aeadEnc mk ad pt).length ≤ pt.length + 24 := by
  rw [hP.aeadEnc_eq_ref, aes256CbcHmacEncRef, aes256CbcEncRef, List.length_append, fromBlocks16_cbcEnc_len, List.length_take]
  have hPad : (pkcs7Pad16 pt).length ≤ pt.length + 16 := by simp only [pkcs7Pad16, List.length_append, List.length_replicate]; exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.sub_le 15 _)) _
  rw [show pt.length + 24 = (pt.length + 16) + 8 by rw [Nat.add_assoc]]; exact Nat.add_le_add (Nat.le_trans (toBlocks16_length_mul_le _) hPad) (Nat.min_le_left _ _)
theorem aeadDec_length_le {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (mk : MessageKeys) (ad ct pt : Bytes) (h : P.aeadDec mk ad ct = some pt) : pt.length ≤ ct.length := by
  rw [hP.aeadDec_eq_ref] at h; unfold aes256CbcHmacDecRef at h; split at h
  · dsimp only at h; split at h
    · unfold aes256CbcDecRef at h; split at h
      · unfold pkcs7Unpad16 at h
        cases hRev : (fromBlocks16 (cbcDecBlocksWith P.aesDecBlock mk.cipherKey mk.iv (toBlocks16 (ct.take (ct.length - 8))))).reverse with
        | nil => rw [hRev] at h; cases h
        | cons _ rest =>
          rw [hRev] at h; dsimp only at h; split at h
          · injection h with hEq; rw [← hEq, List.length_reverse, List.length_drop]
            have hLen : rest.length + 1 ≤ (toBlocks16 (ct.take (ct.length - 8))).length * 16 := by rw [← List.length_cons, ← hRev, List.length_reverse]; exact fromBlocks16_cbcDec_len_le P.aesDecBlock mk.cipherKey mk.iv _
            have h2 := toBlocks16_length_mul_le (ct.take (ct.length - 8)); rw [List.length_take] at h2
            exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.le_succ _) (Nat.le_trans hLen (Nat.le_trans h2 (Nat.min_le_right _ _))))
          · cases h
      · cases h
    · cases h
  · cases h

private theorem hmacSha256Ref_len (P : Primitives) (k m : Bytes) : (hmacSha256Ref P k m).length = 32 := by simp [hmacSha256Ref, sha256Ref, fitBytesRef_length]
private theorem enc_bytes_le_131072 {bs : Bytes} (hLen : bs.length ≤ 14563) : (BitCodec.encode bs).length ≤ 131072 := by
  rw [encode_bytes_length]; exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 9 hLen) 1) (Nat.le_of_ble_eq_true rfl)
private theorem spqr_q_le {t : Nat} {k r : Bytes} {q : PrimQuery} (h : BitCodec.encode q = (BitCodec.encode t ++ BitCodec.encode k) ++ BitCodec.encode r) :
    9 * (k.length + r.length) ≤ (BitCodec.encode q).length := by
  rw [h, List.length_append, List.length_append, encode_bytes_length, encode_bytes_length, Nat.mul_add]
  exact Nat.le_trans (Nat.add_le_add (Nat.le_succ _) (Nat.le_succ _)) (by rw [Nat.add_assoc]; exact Nat.le_add_left _ _)
private theorem spqr_salt_le {salt? : Option Bytes} (h : ∀ s, salt? = some s → s.length ≤ 32) : (BitCodec.encode salt?).length ≤ 290 := by
  cases salt? with | none => exact Nat.le_of_ble_eq_true rfl | some s =>
    change (true :: BitCodec.encode s).length ≤ 290; rw [List.length_cons, encode_bytes_length]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 9 (h s rfl)) 1) 1) (Nat.le_of_ble_eq_true rfl)
private theorem shortAns_prim_var_le {q : PrimQuery} {a : primSpec.Range q} (hB : primAnsBudget q = 2 * (BitCodec.encode q).length + 2 ^ 18)
    (hL : (BitCodec.encode (α := primSpec.Range q) a).length ≤ 2 * (BitCodec.encode q).length + 2 ^ 18) : ShortAnsAt primSpec primAnsBudget q a := by
  have hEq : (BitCodec.encode (⟨q, a⟩ : Σ q' : primSpec.Domain, primSpec.Range q')).length = (BitCodec.encode q).length + (BitCodec.encode (α := primSpec.Range q) a).length := by cases q <;> exact List.length_append
  rw [ShortAnsAt, hEq, hB]; exact Nat.add_le_add_left hL _

theorem primImpl_shortAnsAt {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P) (q : PrimQuery) {a : primSpec.Range q}
    (ha : a ∈ support (primImpl P q)) : ShortAnsAt primSpec primAnsBudget q a := by
  cases q with
  | x25519 sk pk => rw [primImpl, QueryImpl.mk_apply, mem_support_pure_iff] at ha; subst ha; exact shortAns_prim_fixed rfl (enc_bytes_le_131072 (Nat.le_trans (Nat.le_of_eq (hP.x25519_len sk pk)) (Nat.le_of_ble_eq_true rfl)))
  | x25519Base sk => rw [primImpl, QueryImpl.mk_apply, mem_support_pure_iff] at ha; subst ha; exact shortAns_prim_fixed rfl (enc_bytes_le_131072 (Nat.le_trans (Nat.le_of_eq (hP.x25519Base_len sk)) (Nat.le_of_ble_eq_true rfl)))
  | isCanonical _ => exact shortAns_prim_fixed rfl (Nat.le_of_ble_eq_true rfl)
  | pow8 pk => rw [primImpl, QueryImpl.mk_apply, mem_support_pure_iff] at ha; subst ha; exact shortAns_prim_fixed rfl (enc_bytes_le_131072 (Nat.le_trans (Nat.le_of_eq (hP.pow8_len pk)) (Nat.le_of_ble_eq_true rfl)))
  | sigPkGen sk => rw [primImpl, QueryImpl.mk_apply, mem_support_pure_iff] at ha; subst ha; exact shortAns_prim_fixed rfl (enc_bytes_le_131072 (by rw [hP.sigPkGen_eq_x25519Base, hP.x25519Base_len]; exact Nat.le_of_ble_eq_true rfl))
  | sigSign sk m r => rw [primImpl, QueryImpl.mk_apply, mem_support_pure_iff] at ha; subst ha; exact shortAns_prim_fixed rfl (enc_bytes_le_131072 (Nat.le_trans (Nat.le_of_eq (sigSign_length_eq_64 hP sk m r)) (Nat.le_of_ble_eq_true rfl)))
  | sigVerify _ _ _ => exact shortAns_prim_fixed rfl (Nat.le_of_ble_eq_true rfl)
  | kemKeyGen seed => rw [primImpl, QueryImpl.mk_apply, mem_support_pure_iff] at ha; subst ha; refine shortAns_prim_fixed rfl ?_; change (BitCodec.encode (P.kemKeyGen seed).1 ++ BitCodec.encode (P.kemKeyGen seed).2).length ≤ 131072; rw [List.length_append, encode_bytes_length, encode_bytes_length, (hP.kemKeyGen_valid seed).1, (hP.kemKeyGen_valid seed).2]; exact Nat.le_of_ble_eq_true rfl
  | kemEncaps pk coins =>
    rw [primImpl, QueryImpl.mk_apply, mem_support_pure_iff] at ha; subst ha; cases hE : P.kemEncaps pk coins with
    | none => exact shortAns_prim_fixed rfl (Nat.le_of_ble_eq_true rfl)
    | some p => refine shortAns_prim_fixed rfl ?_; change (true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)).length ≤ 131072; rw [List.length_cons, List.length_append, encode_bytes_length, encode_bytes_length, (hP.kemEncaps_len pk coins p.1 p.2 hE).1, (hP.kemEncaps_len pk coins p.1 p.2 hE).2]; exact Nat.le_of_ble_eq_true rfl
  | kemDecaps sk ct =>
    rw [primImpl, QueryImpl.mk_apply, mem_support_pure_iff] at ha; subst ha; cases hD : P.kemDecaps sk ct with
    | none => exact shortAns_prim_fixed rfl (Nat.le_of_ble_eq_true rfl)
    | some ss => refine shortAns_prim_fixed rfl ?_; change (true :: BitCodec.encode ss).length ≤ 131072; rw [List.length_cons, encode_bytes_length, hP.kemDecaps_len sk ct ss hD]; exact Nat.le_of_ble_eq_true rfl
  | hkdfDerive96 ikm => rw [primImpl, QueryImpl.mk_apply, mem_support_pure_iff] at ha; subst ha; refine shortAns_prim_fixed rfl ?_; change ((BitCodec.encode (P.hkdfDerive96 ikm).rootKey ++ BitCodec.encode (P.hkdfDerive96 ikm).chainKey) ++ BitCodec.encode (P.hkdfDerive96 ikm).pqrKey).length ≤ 131072; simp only [List.length_append, encode_bytes_length, hP.hkdfDerive96_eq_ref, hkdfDerive96Ref, hkdfExpand96Ref, hmacSha256Ref_len]; exact Nat.le_of_ble_eq_true rfl
  | rootCreateChain rk dh => rw [primImpl, QueryImpl.mk_apply, mem_support_pure_iff] at ha; subst ha; refine shortAns_prim_fixed rfl ?_; change (BitCodec.encode (P.rootCreateChain rk dh).1 ++ BitCodec.encode (P.rootCreateChain rk dh).2).length ≤ 131072; simp only [List.length_append, encode_bytes_length, hP.rootCreateChain_eq_ref, rootCreateChainRef, hmacSha256Ref_len]; exact Nat.le_of_ble_eq_true rfl
  | chainKdfSeed ck => rw [primImpl, QueryImpl.mk_apply, mem_support_pure_iff] at ha; subst ha; exact shortAns_prim_fixed rfl (enc_bytes_le_131072 (by rw [hP.chainKdfSeed_eq_ref, chainKdfSeedRef, hmacSha256Ref_len]; exact Nat.le_of_ble_eq_true rfl))
  | chainKdfNext ck => rw [primImpl, QueryImpl.mk_apply, mem_support_pure_iff] at ha; subst ha; exact shortAns_prim_fixed rfl (enc_bytes_le_131072 (by rw [hP.chainKdfNext_eq_ref, chainKdfNextRef, hmacSha256Ref_len]; exact Nat.le_of_ble_eq_true rfl))
  | deriveMsgKeys seed salt? => rw [primImpl, QueryImpl.mk_apply, mem_support_pure_iff] at ha; subst ha; refine shortAns_prim_fixed rfl ?_; change ((BitCodec.encode (P.deriveMsgKeys seed salt?).cipherKey ++ BitCodec.encode (P.deriveMsgKeys seed salt?).macKey) ++ BitCodec.encode (P.deriveMsgKeys seed salt?).iv).length ≤ 131072; simp only [List.length_append, encode_bytes_length, hP.deriveMsgKeys_eq_ref, deriveMsgKeysRef, List.length_take, hmacSha256Ref_len]; exact Nat.le_of_ble_eq_true rfl
  | spqrInitSend k r =>
    rw [primImpl, QueryImpl.mk_apply, mem_support_pure_iff] at ha; subst ha; cases hS : P.spqrInitSend k r with
    | none => exact shortAns_prim_var rfl (Nat.le_of_ble_eq_true rfl)
    | some t =>
      rcases t with ⟨stA, salt?, pqMsg⟩; rcases hSpqr.1 k r stA salt? pqMsg hS with ⟨hSt, hMsg⟩
      have hSalt := spqr_salt_le (salt? := salt?) fun s hs => by subst hs; rcases hP.spqr_corr k r stA (some s) pqMsg hS with ⟨stB, hR⟩; exact hP.spqrInitRecv_salt_len k pqMsg stB s hR
      have hQ := spqr_q_le (t := 14) (k := k) (r := r) (q := .spqrInitSend k r) rfl
      refine shortAns_prim_var_le rfl ?_; change (true :: (BitCodec.encode stA ++ (BitCodec.encode salt? ++ BitCodec.encode pqMsg))).length ≤ _
      rw [List.length_cons, List.length_append, List.length_append, encode_bytes_length, encode_bytes_length]
      have hM1 : 9 * stA.length ≤ 9 * (k.length + r.length) + 73152 := by have := Nat.mul_le_mul_left 9 hSt; rwa [Nat.mul_add] at this
      have hM2 : 9 * pqMsg.length ≤ 9 * (k.length + r.length) + 73152 := by have := Nat.mul_le_mul_left 9 hMsg; rwa [Nat.mul_add] at this
      have hA := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right hM1 1) (Nat.add_le_add hSalt (Nat.add_le_add_right hM2 1))) 1
      have hT : ∀ x : Nat, (x + 73152 + 1) + (290 + (x + 73152 + 1)) + 1 = (x + x) + 146597 := fun x => by
        rw [Nat.add_assoc x 73152 1, Nat.add_comm 290 (x + 73153), ← Nat.add_assoc (x + 73153) (x + 73153) 290, Nat.add_assoc x 73153 (x + 73153), Nat.add_comm 73153 (x + 73153), ← Nat.add_assoc x (x + 73153) 73153, ← Nat.add_assoc x x 73153, Nat.add_assoc (x + x) 73153 73153, Nat.add_assoc (x + x) (73153 + 73153) 290, Nat.add_assoc (x + x) (73153 + 73153 + 290) 1]
      rw [hT] at hA; exact Nat.le_trans hA (Nat.add_le_add (by rw [Nat.two_mul]; exact Nat.add_le_add hQ hQ) (Nat.le_of_ble_eq_true rfl))
  | spqrInitRecv k m =>
    rw [primImpl, QueryImpl.mk_apply, mem_support_pure_iff] at ha; subst ha; cases hR : P.spqrInitRecv k m with
    | none => exact shortAns_prim_var rfl (Nat.le_of_ble_eq_true rfl)
    | some t =>
      rcases t with ⟨stB, salt?⟩
      have hSalt := spqr_salt_le (salt? := salt?) fun s hs => by subst hs; exact hP.spqrInitRecv_salt_len k m stB s hR
      have hQ := spqr_q_le (t := 15) (k := k) (r := m) (q := .spqrInitRecv k m) rfl
      refine shortAns_prim_var_le rfl ?_; change (true :: (BitCodec.encode stB ++ BitCodec.encode salt?)).length ≤ _; rw [List.length_cons, List.length_append, encode_bytes_length]
      have hM1 : 9 * stB.length ≤ 9 * (k.length + m.length) + 73440 := by have := Nat.mul_le_mul_left 9 (hSpqr.2 k m stB salt? hR); rwa [Nat.mul_add] at this
      have hSum := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right hM1 1) hSalt) 1
      rw [show 9 * (k.length + m.length) + 73440 + 1 + 290 + 1 = 9 * (k.length + m.length) + 73732 by simp only [Nat.add_assoc]] at hSum
      exact Nat.le_trans hSum (Nat.add_le_add (Nat.le_trans hQ (Nat.le_mul_of_pos_left _ (Nat.succ_pos 1))) (Nat.le_of_ble_eq_true rfl))
  | aeadEnc mk ad pt =>
    rw [primImpl, QueryImpl.mk_apply, mem_support_pure_iff] at ha; subst ha
    have hPt : 9 * pt.length + 1 ≤ (BitCodec.encode (PrimQuery.aeadEnc mk ad pt)).length := by change 9 * pt.length + 1 ≤ (_ ++ BitCodec.encode pt).length; rw [List.length_append, encode_bytes_length]; exact Nat.le_add_left _ _
    refine shortAns_prim_var_le rfl ?_; rw [encode_bytes_length]
    have h1 : 9 * (P.aeadEnc mk ad pt).length + 1 ≤ (9 * pt.length + 1) + 216 := by have hM := Nat.mul_le_mul_left 9 (aeadEnc_length_le hP mk ad pt); rw [Nat.mul_add] at hM; have hE' := Nat.add_le_add_right hM 1; rwa [Nat.add_right_comm] at hE'
    exact Nat.le_trans h1 (Nat.add_le_add (Nat.le_trans hPt (Nat.le_mul_of_pos_left _ (Nat.succ_pos 1))) (Nat.le_of_ble_eq_true rfl))
  | aeadDec mk ad ct =>
    rw [primImpl, QueryImpl.mk_apply, mem_support_pure_iff] at ha; subst ha; cases hD : P.aeadDec mk ad ct with
    | none => exact shortAns_prim_var rfl (Nat.le_of_ble_eq_true rfl)
    | some pt =>
      have hCt : 9 * ct.length + 1 ≤ (BitCodec.encode (PrimQuery.aeadDec mk ad ct)).length := by change 9 * ct.length + 1 ≤ (_ ++ BitCodec.encode ct).length; rw [List.length_append, encode_bytes_length]; exact Nat.le_add_left _ _
      refine shortAns_prim_var_le rfl ?_; change (true :: BitCodec.encode pt).length ≤ _; rw [List.length_cons, encode_bytes_length]
      exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 9 (aeadDec_length_le hP mk ad ct pt hD)) 1) 1)
        (Nat.add_le_add (Nat.le_trans hCt (Nat.le_mul_of_pos_left _ (Nat.succ_pos 1))) (Nat.le_of_ble_eq_true rfl))

@[expose] def sigDdhGapDhImpl (P : Primitives) (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (u : Bytes) : QueryImpl SigDdhW ProbComp :=
  let sigI : QueryImpl sigOracleSpec ProbComp := QueryImpl.mk fun (.sign m) => do let r ← sampleRandom64; return P.sigSign u m r
  let ddhI : QueryImpl gapDhOracleSpec ProbComp := QueryImpl.mk fun (X, Y, Z) => pure (isValidDhTriple X Y Z)
  primImpl P + (sigI + ddhI)
@[expose] def sigDdhGapSigImpl (P : Primitives) (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (sk : Bytes) : QueryImpl SigDdhW (StateT (List Bytes) ProbComp) :=
  let sigI : QueryImpl sigOracleSpec (StateT (List Bytes) ProbComp) := QueryImpl.mk fun (.sign m) => do let r ← liftM sampleRandom64; let sig := P.sigSign sk m r; modify (m :: ·); return sig
  let ddhI : QueryImpl gapDhOracleSpec (StateT (List Bytes) ProbComp) := QueryImpl.mk fun (X, Y, Z) => pure (isValidDhTriple X Y Z)
  (primImpl P).liftTarget (StateT (List Bytes) ProbComp) + (sigI + ddhI)

theorem sigDdhImpl_shortAnsAt {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (u : Bytes) (q : SigDdhW.Domain) {a : SigDdhW.Range q}
    (ha : a ∈ support (sigDdhGapDhImpl P isValidDhTriple u q)) : ShortAnsAt SigDdhW sigDdhAnsBudget q a := by
  cases q with
  | inl pq => exact (shortAns_sigDdh_prim_iff pq a).2 (primImpl_shortAnsAt hP hSpqr pq ha)
  | inr sq => cases sq with
    | inl q' => cases q' with | sign msg => simp only [sigDdhGapDhImpl, QueryImpl.add_apply, mem_support_bind_iff, mem_support_pure_iff] at ha; rcases ha with ⟨_, _, rfl⟩; rw [shortAns_sigDdh_sig_iff, encode_bytes_length, sigSign_length_eq_64 hP]; exact Nat.le_of_ble_eq_true rfl
    | inr dq => exact shortAns_sigDdh_ddh dq a

theorem sigDdhGapSigImpl_shortAnsAt {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (sk : Bytes) (s0 : List Bytes) (q : SigDdhW.Domain) {a : SigDdhW.Range q} {s1 : List Bytes}
    (ha : (a, s1) ∈ support ((sigDdhGapSigImpl P isValidDhTriple sk q).run s0)) : ShortAnsAt SigDdhW sigDdhAnsBudget q a := by
  cases q with
  | inl pq =>
    simp only [sigDdhGapSigImpl, QueryImpl.add_apply, QueryImpl.liftTarget_apply] at ha
    change (a, s1) ∈ support (primImpl P pq >>= fun x => pure (x, s0)) at ha
    rw [mem_support_bind_iff] at ha; rcases ha with ⟨a0, ha0, hEq⟩; rw [mem_support_pure_iff, Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, _⟩
    exact (shortAns_sigDdh_prim_iff pq a).2 (primImpl_shortAnsAt hP hSpqr pq ha0)
  | inr sq => cases sq with
    | inl q' => cases q' with | sign msg =>
      simp only [sigDdhGapSigImpl, QueryImpl.add_apply, StateT.run_bind, StateT.run_modify, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq] at ha
      rcases ha with ⟨_, _, ⟨_, _, hEq, _⟩⟩; subst hEq; rw [shortAns_sigDdh_sig_iff, encode_bytes_length, sigSign_length_eq_64 hP]; exact Nat.le_of_ble_eq_true rfl
    | inr dq => exact shortAns_sigDdh_ddh dq a

private def liftSupportProb {α : Type} {p : α → Prop} : (oa : ProbComp α) → (∀ a ∈ support oa, p a) → ProbComp { a // p a }
  | .pure a, h => pure ⟨a, h a (by simp)⟩
  | .queryBind q k, h => OracleComp.queryBind q fun u => liftSupportProb (k u) (fun a ha => h a (by simp; exact ⟨u, ha⟩))
private theorem map_val_liftSupportProb {α : Type} {p : α → Prop} : ∀ (oa : ProbComp α) (h : ∀ a ∈ support oa, p a), Subtype.val <$> liftSupportProb oa h = oa
  | .pure _, _ => rfl | .queryBind q k, _ => by change OracleComp.queryBind q (fun u => Subtype.val <$> liftSupportProb (k u) _) = OracleComp.queryBind q k; congr 1; funext u; exact map_val_liftSupportProb (k u) _

theorem simulateQ_eq_of_eqOnAnsAt {α : Type} (impl : QueryImpl SigDdhW ProbComp) (hShort : ∀ q a, a ∈ support (impl q) → ShortAnsAt SigDdhW sigDdhAnsBudget q a)
    {oa1 oa2 : OracleComp (unifSpec + SigDdhW) α} (hEq : eqOnAnsAt (spec := SigDdhW) sigDdhAnsBudget oa1 oa2) :
    simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) oa1 = simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) oa2 := by
  let implSub : QueryImpl (specAnsAt SigDdhW sigDdhAnsBudget) ProbComp := QueryImpl.mk fun q => liftSupportProb (impl q) (fun a ha => hShort q a ha)
  have hFactor : ∀ (oa : OracleComp (unifSpec + SigDdhW) α), simulateQ (QueryImpl.ofLift unifSpec ProbComp + implSub) (simulateQ (restrictAnsAt (spec := SigDdhW) sigDdhAnsBudget) oa) =
      simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) oa := by
    intro oa; induction oa with | pure _ => rfl | queryBind q k ih =>
      rw [simulateQ_queryBind', simulateQ_queryBind']
      cases q with
      | inl _ => simp only [restrictAnsAt, QueryImpl.add_apply, QueryImpl.mk_apply, simulateQ_bind]; congr 1; funext x; exact ih x
      | inr w =>
        simp only [restrictAnsAt, simulateQ_bind, simulateQ_query', QueryImpl.add_apply, QueryImpl.mk_apply, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, implSub]
        have hM := map_val_liftSupportProb (impl w) (fun a ha => hShort w a ha)
        have hSub : (liftSupportProb (impl w) (fun a ha => hShort w a ha) >>= fun a => simulateQ (QueryImpl.ofLift unifSpec ProbComp + implSub) (simulateQ (restrictAnsAt sigDdhAnsBudget) (k a.1))) =
            (Subtype.val <$> liftSupportProb (impl w) (fun a ha => hShort w a ha)) >>= fun a => simulateQ (QueryImpl.ofLift unifSpec ProbComp + impl) (k a) := by
          simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]; congr 1; funext a; exact ih a.1
        rw [hM] at hSub; exact hSub
  rw [← hFactor oa1, ← hFactor oa2, hEq]

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib
