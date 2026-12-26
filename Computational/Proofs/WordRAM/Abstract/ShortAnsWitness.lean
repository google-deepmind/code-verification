/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.RAMAdversaryNative
public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.Pqxdh
public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.Session
public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.Composition
public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.LibsignalCli

/-!
# Per-Query & Game-Side `ShortAnsAt` / `ShortAns` Honest-Answer Bounds and Regression Refutations

Untrusted, machine-checked companion to the 5 abstract word-RAM headline files (`0 sorry`,
`std3` axioms only, no `native_decide`):

1. **Structural `BitCodec` bit-length laws & `ShortAnsAt` combinators (§1):**
   exact/upper bit lengths for `Bool`, `BitVec`, `UInt8`, `UInt32`, `Nat`, `Option`, `Prod`, `Sum`,
   `List`, `List.Vector`, `Bytes`, `PublicKey`, `IdentityKey`, `Plain ℓ`, `Salt32`, and sum/sigma
   `ShortAnsAt` reductions (`shortAnsAt_singleOracleSigma_iff`, `shortAnsAt_sigmaCodec_iff`,
   `shortAnsAt_sessPrimSigma_iff`, `shortAnsAt_sum_inl_iff`, `shortAnsAt_sum_inr_iff`,
   `shortAns_modelDrSigma_iff`, `shortAns_cliDrSigma_iff`).
2. **L1 PQXDH target-side honest-answer `ShortAnsAt` bounds (§2):**
   * `primImpl_shortAnsAt`: `AnswersFitAt primAnsBudget (primImpl P)` across all 19 `PrimQuery`
     constructors under `CryptoWellFormedPrimitivesδ P` and `SpqrOutBounded P`.
   * `sigAndDdh_stateless_shortAnsAt`, `sigOracle_stateful_shortAnsAt`,
     `prfMsgKeys_shortAnsAt`, `prfHmac_shortAnsAt`: honest challenger bounds across all 7 L1 games.
3. **L2 / L3 / Main Session & `MPrimGA` target-side honest-answer `ShortAnsAt` bounds (§3):**
   * `sessPrimImpl_shortAnsAt`: `AnswersFitAt (sessPrimAnsBudget ℓ) (sessPrimImpl ...)` across all
     `SessOp`s under `∀ p : Pt, (BitCodec.encode p).length ≤ 512` (implied by the fixed-width
     premise `∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k`, witnessed for `X25519Pt` at
     `k = 256` by `x25519Pt_fixed_width_le_512`).
   * `cka_shortAnsAt_all`, `prng_shortAnsAt_all`, `saltPrf_shortAnsAt_all`, `ptPrf_shortAnsAt_all`:
     every value in the codomain of those 4 Session challengers satisfies `ShortAnsAt` (`≤ 2 ^ 17`).
   * `wireOtcca_shortAnsAt`: `(lWire C protoSignalCodec ℓ).wireEncrypt + wireDecrypt` satisfies
     `AnswersFitAtStateful (wireAnsBudget ℓ)` on every `WireState`, via a byte-conservation
     invariant on `protoSignalCodec`'s `decodeLoop`.
   * `simMPrimCoin_shortAnsAt`: `AnswersFitAt (mprimAnsBudget ℓ)` on `MPrimGA ℓ Pt`.
4. **Game-side `ShortAns` honest-answer bounds across L1, L2, L3, and Main (§4):**
   * `keyInd1KeyRo_shortAns` & `keyInd1KeyReal_shortAns`: `pqxdhKeyIndImpl1KeyRo` and
     `pqxdhKeyIndImpl1KeyReal` satisfy both `ShortAns (keyIndSpec S) n` (`ramWireMin ≤ n`) and
     `ShortAnsAt (keyIndSpec S) (keyIndAnsBudget S)` (`2 ^ 17`), preserving `KeyIndStateShort`.
   * `auth1Key_shortAns_of_queryFit`: on any query `q` with `(BitCodec.encode q).length ≤ n`
     (`authWireMin ≤ n`), `pqxdhAuthImpl1Key` emits `ShortAns (authSpec S) n q r`, preserving
     `AuthStateShort`.
   * `encode_ghostState_le_v1CorrBound`, `encode_ghostState_chainPB_le_corrBound`,
     `encode_binState_le_corrBound`, `smResp_shortAnsAt_sessGameAnsBudget`,
     `modelResp_shortAnsAt_modelGameAnsBudget`, & `cliResp_shortAnsAt_cliGameAnsBudget`:
     bounded reachable `GhostState Bytes` (`≤ 5` receiver chains × `≤ maxMessageKeys = 2000`
     skipped keys, `≤ 64,000`-byte V1 or `≤ 352,000`-byte `ChainPB` SPQR state, `epoch ≤ qep + 2`)
     encode in `< 2 ^ 22` / `< 2 ^ 23` bits (`sessionGhostV1CorrBound` / `sessionCorrAnsBound`),
     `BinState` records (`≤ 768,000` bytes) encode in `< 2 ^ 23` bits (`sessionCorrAnsBound`), and
     honest game answers satisfy per-query `ShortAnsAt` under `sessGameAnsBudget`,
     `modelGameAnsBudget`, and `cliGameAnsBudget` (as well as `sessionGameAnsBound`).
5. **`modelPrims_spqrOutBounded` & regression refutations (§5):**
   proves `SpqrOutBounded (modelPrims X W)` unconditionally, and machine-checks refutations of:
   (a) omitting `SpqrOutBounded` (`inflateSpqr`), (b) `2 ^ 17` on `spqrInitSend`,
   (c) `2 ^ 17` on `spqrBraidSend`, (d) `2 ^ 17` on `spqrNegotiateInit`,
   (e) `2 ^ 20` on `spqrChainFromVn`, (f) `|encode q| + 2 ^ 16` (without `9 * ℓ`) on `aes256CbcDec`,
   and (g) zero-slack `|ct| ≤ |pt|` on `aeadEnc`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Abstract.ShortAnsWitness

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open MainSecurity (BitCodec ShortAns ShortAnsAt ansBudgetSum instBitCodecBool instBitCodecList
  instBitCodecNat instBitCodecOption instBitCodecProd instBitCodecSum instBitCodecUInt8
  instBitCodecUnit instBitCodecVector natToBits)
open SignalPqxdh (AuthQuery AuthResponse CryptoWellFormedPrimitivesδ DRKey KemDeltaCorrect
  KeyIndQuery KeyIndResponse KeyIndState PrfHmacQuery PrfMsgKeysQuery PrimQuery Primitives Setup
  SigQuery aes256CbcDecRef aes256CbcEncRef aes256CbcHmacDecRef aes256CbcHmacEncRef authSpec
  cbcDecBlocks cbcDecBlocksWith cbcEncBlocks cbcEncBlocksWith chainKdfNextRef chainKdfSeedRef
  deriveMsgKeysRef fitBytesRef fitBytesRef_length fromBlocks16 gapDhOracleSpec hkdfDerive96Ref
  hkdfExpand96Ref hmacSha256Ref keyIndSpec kyberCtLen kyberPkLen pkcs7Pad16 pkcs7Unpad16
  prfHmacSpec prfMsgKeysSpec primImpl primSpec rootCreateChainRef sampleBytes32
  sampleMessageKeys80 sampleRandom64 sha256Ref sigAndDdhSpec sigOracleSpec toBlocks16
  word128ToBytes word256ToBytes xeddsaVerifyRef xorBytes)
open SignalPqxdh.NativeCodecs (enc instBitCodecAuthQuery instBitCodecAuthResponse
  instBitCodecDRKey instBitCodecKeyIndQuery instBitCodecKeyIndResponse instBitCodecMessageKeys
  instBitCodecPrfHmacQuery instBitCodecPrfMsgKeysQuery instBitCodecPrimQuery instBitCodecSigQuery
  sigmaCodec)
open SignalPqxdh.Security.Abstract (SpqrOutBounded authWireMin keyIndAnsBudget prfHmacAnsBudget
  prfMsgKeysAnsBudget primAnsBudget ramWireMin sigAndDdhAnsBudget)
open CryptoGames (Party WireAEAD)
open CryptoGames.RFC7748 (X25519Pt x25519EncT)
open CryptoGames.CBC (AesKey Block Plain blockToBytesLE cbcDecRaw cbcDecryptBlocks
  cbcPkcs7EncryptOnly chunks16 nBlocks pkcs7Unpad)
open CryptoGames.HMAC (hmacSha256Trunc8)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.CKA (DHFun)
open CryptoGames.SM (RecvResult)
open CryptoGames.LibsignalAead (SerializedIdentityKeys libsignalReceiveWire)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PrivateKey ProtoSignalMessage
  PublicKey ShaCompress SignalHeader SignalMessage aesCbcEncrypt computeMac macLength
  maxMessageKeys serializeContent signalWireCodec)
open CryptoGames.Ratchet (keyToBytesVec32 padOrTruncatePlain)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  Salt32 lHeader lIdsPair lMultiWireRedOfIds lWire)
open CryptoGames.SM.Construction (Header)
open CryptoVerification.LibsignalProtoCodec (WireType decodeKey decodeLoop decodeVarint
  decodeVarintAux emptyProtoSignalMessage encodeBytesField encodeKey encodeUint32Field
  encodeVarint encodeVarintAux mergeBytes mergeField mergeUint32 protoSignalCodec recursionLimit
  skipBytes skipField skipGroup skipScalar)
open CryptoVerification.LibsignalSpqrV1 (Chain ChainEpochDirection ChainPB Direction
  EpochDirectionPB KeyHistory MlKem V1State chainFromVersionNegotiation spqrHkdfWith spqrV1Init)
open CryptoVerification.E2E (BinState PEParams UnreachedPqxdhPrimitives bhModelDrSpecWithSpqr
  blockLevelPrims cliGameDrSpec cliGameSmSpec modelPrims)
open CryptoVerification.E2E.Abstract (BhCliGA BhGA CkaGA MPrimGA ModelPrimBundle MultiSlotWireGA
  PrngGA PtPrfGA SaltPrfGA SessGA WireGA ckaAnsBudget cliGameAnsBudget
  instBitCodecX25519PtAbstract modelGameAnsBudget mprimAnsBudget multiSlotWireAnsBudget
  prngAnsBudget ptPrfAnsBudget saltPrfAnsBudget sessGameAnsBudget sessPrimAnsBudget
  sessionAnsSlack sessionCorrAnsBound sessionGameAnsBound sessionGhostV1CorrBound sessionIOBound
  wireAnsBudget)
open ReductionDsl (SpqrChainV SpqrDirV SpqrEpochLinkV SpqrPrevEntryV SpqrVnV splitSpqrPrev
  spqrMsgPayloadSuffix)
open SessionPrim (SessOp SessPrimQuery grpEval sessPrimImpl sessPrimSpec spqrBraidRecvEval
  spqrBraidSendEval spqrChainAddEpochEval spqrChainFromVnEval spqrChainNextKeyEval spqrChainToV
  spqrDirToV spqrEval spqrNegotiateInitEval spqrParamsToV spqrVnOfV symEval)

/-! ## 1. Structural `BitCodec` Bit-Length Laws & `ShortAnsAt` Combinators -/

/-- Stateless per-query answer-length fit: every answer in `support (impl q)` satisfies
`ShortAnsAt spec ansBudget q`. -/
@[expose] def AnswersFitAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) (impl : QueryImpl spec ProbComp) : Prop :=
  ∀ (q : spec.Domain) (a : spec.Range q), a ∈ support (impl q) → ShortAnsAt spec ansBudget q a

/-- Stateful per-query answer-length fit for `StateT σ ProbComp` challengers. -/
@[expose] def AnswersFitAtStateful {ι σ : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) (impl : QueryImpl spec (StateT σ ProbComp)) : Prop :=
  ∀ (q : spec.Domain) (s₀ : σ) (a : spec.Range q) (s₁ : σ),
    (a, s₁) ∈ support ((impl q).run s₀) → ShortAnsAt spec ansBudget q a

theorem encode_unit_len : (BitCodec.encode ()).length = 0 := rfl

theorem encode_bool_len (b : Bool) : (BitCodec.encode b).length = 1 := rfl

theorem encode_bitvec_len (w : ℕ) (v : BitVec w) : (BitCodec.encode v).length = w := by
  simp [BitCodec.encode]

theorem encode_uint8_len (b : UInt8) : (BitCodec.encode b).length = 8 := by
  simp [BitCodec.encode]

theorem encode_uint32_session_len (u : UInt32) :
    (@BitCodec.encode UInt32 MainSecurity.instBitCodecUInt32 u).length = 32 := by
  simp [BitCodec.encode]

theorem encode_uint32_pqxdh_len (u : UInt32) :
    (@BitCodec.encode UInt32 SignalPqxdh.NativeCodecs.instBitCodecUInt32 u).length = 32 := by
  simp [BitCodec.encode, SignalPqxdh.NativeCodecs.enc]

theorem encode_party_len (p : Party) : (BitCodec.encode p).length = 1 := by
  cases p <;> rfl

theorem encode_option_none_len {α : Type} [BitCodec α] :
    (BitCodec.encode (none : Option α)).length = 1 := rfl

theorem encode_option_some_len {α : Type} [BitCodec α] (x : α) :
    (BitCodec.encode (some x)).length = 1 + (BitCodec.encode x).length := by
  simp [BitCodec.encode]; omega

theorem encode_option_len_le {α : Type} [BitCodec α] (o : Option α) (B : ℕ)
    (h : ∀ x, o = some x → (BitCodec.encode x).length ≤ B) :
    (BitCodec.encode o).length ≤ 1 + B := by
  rcases o with _ | x
  · simp [BitCodec.encode]
  · rw [encode_option_some_len]; have := h x rfl; omega

theorem encode_prod_len {α β : Type} [BitCodec α] [BitCodec β] (p : α × β) :
    (BitCodec.encode p).length = (BitCodec.encode p.1).length + (BitCodec.encode p.2).length :=
  List.length_append

theorem encode_sum_inl_len {α β : Type} [BitCodec α] [BitCodec β] (a : α) :
    (BitCodec.encode (Sum.inl a : α ⊕ β)).length = 1 + (BitCodec.encode a).length := by
  simp [BitCodec.encode]; omega

theorem encode_sum_inr_len {α β : Type} [BitCodec α] [BitCodec β] (b : β) :
    (BitCodec.encode (Sum.inr b : α ⊕ β)).length = 1 + (BitCodec.encode b).length := by
  simp [BitCodec.encode]; omega

theorem encode_list_len_eq {α : Type} [BitCodec α] (k : ℕ)
    (h : ∀ x : α, (BitCodec.encode x).length = k) :
    ∀ xs : List α, (BitCodec.encode xs).length = (k + 1) * xs.length + 1
  | [] => rfl
  | x :: rest => by
      have ih := encode_list_len_eq k h rest
      change (instBitCodecList.encodeList rest).length = (k + 1) * rest.length + 1 at ih
      change (true :: (BitCodec.encode x ++ instBitCodecList.encodeList rest)).length =
        (k + 1) * (x :: rest).length + 1
      simp only [List.length_cons, List.length_append, h x, ih]
      ring

theorem encode_list_len_le {α : Type} [BitCodec α] (k : ℕ) :
    ∀ (xs : List α), (∀ x ∈ xs, (BitCodec.encode x).length ≤ k) →
      (BitCodec.encode xs).length ≤ (k + 1) * xs.length + 1
  | [], _ => by simp [BitCodec.encode, instBitCodecList.encodeList]
  | x :: rest, hx => by
      have hhead := hx x (List.mem_cons_self ..)
      have ih := encode_list_len_le k rest (fun y hy => hx y (List.mem_cons_of_mem x hy))
      change (instBitCodecList.encodeList rest).length ≤ (k + 1) * rest.length + 1 at ih
      change (true :: (BitCodec.encode x ++ instBitCodecList.encodeList rest)).length ≤
        (k + 1) * (x :: rest).length + 1
      simp only [List.length_cons, List.length_append]
      have e : (k + 1) * (rest.length + 1) + 1 = (k + 1) + ((k + 1) * rest.length + 1) := by ring
      omega

theorem encode_bytes_len (bs : SignalPqxdh.Bytes) :
    (BitCodec.encode bs).length = 9 * bs.length + 1 :=
  encode_list_len_eq 8 encode_uint8_len bs

theorem encode_bv8_list_len (bs : List (BitVec 8)) :
    (BitCodec.encode bs).length = 9 * bs.length + 1 :=
  encode_list_len_eq 8 (encode_bitvec_len 8) bs

private theorem flatMap_const_len {α : Type} [BitCodec α] (k : ℕ)
    (h : ∀ x : α, (BitCodec.encode x).length = k) :
    ∀ xs : List α, (xs.flatMap BitCodec.encode).length = k * xs.length
  | [] => by simp
  | x :: rest => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons, h x,
        flatMap_const_len k h rest]
      ring

theorem encode_vector_len_eq {α : Type} [BitCodec α] {n : ℕ} (k : ℕ)
    (h : ∀ x : α, (BitCodec.encode x).length = k) (v : List.Vector α n) :
    (BitCodec.encode v).length = k * n := by
  change (v.toList.flatMap BitCodec.encode).length = k * n
  rw [flatMap_const_len k h v.toList, v.toList_length]

theorem encode_publicKey_len (pk : PublicKey) : (BitCodec.encode pk).length = 256 :=
  encode_vector_len_eq 8 (encode_bitvec_len 8) pk.bytes

/-- Fixed-width `BitCodec` witness (`k = 256 ≤ 512`) for concrete `X25519Pt`, discharging the
`(∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)` premise of `SessionSecureAbstractAt` and
`ModelSecureAbstractAt`. -/
theorem x25519Pt_fixed_width_le_512 :
    ∃ k ≤ 512, ∀ p : X25519Pt, (BitCodec.encode p).length = k :=
  ⟨256, by decide, fun p => encode_publicKey_len (x25519EncT p)⟩

theorem encode_privateKey_len (sk : PrivateKey) : (BitCodec.encode sk).length = 256 :=
  encode_vector_len_eq 8 (encode_bitvec_len 8) sk.bytes

theorem encode_identityKey_len (ik : IdentityKey) : (BitCodec.encode ik).length = 256 :=
  encode_publicKey_len ik.publicKey

theorem encode_plain_len (ℓ : ℕ) (m : Plain ℓ) : (BitCodec.encode m).length = 8 * ℓ :=
  encode_vector_len_eq 8 (encode_bitvec_len 8) m

theorem encode_salt32_len (s : Salt32) : (BitCodec.encode s).length = 256 :=
  encode_vector_len_eq 8 (encode_bitvec_len 8) s

theorem encode_serIds_len (ids : SerializedIdentityKeys) : (BitCodec.encode ids).length = 528 :=
  encode_vector_len_eq 8 (encode_bitvec_len 8) ids

private theorem pow_pred_le_of_natToBits :
    ∀ (k n : ℕ), k ≤ (natToBits n).length → k = 0 ∨ 2 ^ (k - 1) ≤ n
  | 0, _, _ => Or.inl rfl
  | 1, 0, h => by simp [natToBits] at h
  | 1, m + 1, _ => Or.inr (by simp)
  | k + 2, 0, h => by simp [natToBits] at h
  | k + 2, m + 1, h => by
      simp only [natToBits, List.length_cons] at h
      rcases pow_pred_le_of_natToBits (k + 1) ((m + 1) / 2) (by omega) with h0 | hpow
      · omega
      · refine Or.inr ?_
        show 2 ^ (k + 1) ≤ m + 1
        have h2 : 2 * 2 ^ k ≤ 2 * ((m + 1) / 2) := Nat.mul_le_mul_left 2 hpow
        have hd : 2 * ((m + 1) / 2) ≤ m + 1 := Nat.mul_div_le (m + 1) 2
        have ep : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
        omega

theorem natToBits_len_le (n : ℕ) : (natToBits n).length ≤ Nat.log 2 (n + 1) + 1 := by
  rcases pow_pred_le_of_natToBits (natToBits n).length n le_rfl with h0 | hpow
  · omega
  · have hlog : (natToBits n).length - 1 ≤ Nat.log 2 (n + 1) :=
      Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
    omega

private theorem flatMap_two_len :
    ∀ bs : List Bool, (bs.flatMap fun b => [true, b]).length = 2 * bs.length
  | [] => rfl
  | _ :: rest => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
        flatMap_two_len rest]
      omega

theorem encode_nat_len_eq (n : ℕ) :
    (BitCodec.encode n).length = 2 * (natToBits n).length + 2 := by
  change (((natToBits n).flatMap fun b => [true, b]) ++ [false, false]).length = _
  rw [List.length_append, flatMap_two_len]
  rfl

theorem encode_nat_len_le (n : ℕ) :
    (BitCodec.encode n).length ≤ 2 * Nat.log 2 (n + 1) + 4 := by
  rw [encode_nat_len_eq]
  have := natToBits_len_le n
  omega

private theorem enc_nat_len_le_12 {k : ℕ} (hk : k ≤ 11) : (enc k).length ≤ 12 := by
  change (BitCodec.encode k).length ≤ 12
  have h1 := encode_nat_len_le k
  have h2 : Nat.log 2 (k + 1) < 4 :=
    Nat.log_lt_of_lt_pow (by positivity) (by omega : k + 1 < 2 ^ 4)
  omega

theorem shortAnsAt_singleOracleSigma_iff {Q R : Type} [BitCodec Q] [BitCodec R]
    (b : (Q →ₒ R).Domain → ℕ) (q : Q) (a : R) :
    ShortAnsAt (Q →ₒ R) b q a ↔ (BitCodec.encode a).length ≤ b q := by
  unfold ShortAnsAt
  change (BitCodec.encode q ++ BitCodec.encode a).length ≤ (BitCodec.encode q).length + b q ↔ _
  rw [List.length_append]
  omega

theorem shortAnsAt_sigmaCodec_iff {ι : Type} (spec : OracleSpec ι) [BitCodec ι]
    [∀ q, BitCodec (spec q)] (b : spec.Domain → ℕ) (q : ι) (a : spec q) :
    @ShortAnsAt _ spec _ (SignalPqxdh.NativeCodecs.sigmaCodec spec) b q a ↔
      (BitCodec.encode (α := spec q) a).length ≤ b q := by
  unfold ShortAnsAt
  change (BitCodec.encode q ++ BitCodec.encode (α := spec q) a).length ≤
    (BitCodec.encode q).length + b q ↔ _
  rw [List.length_append]
  omega

theorem shortAnsAt_sessPrimSigma_iff (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (b : (sessPrimSpec ℓ Pt).Domain → ℕ) (q : SessPrimQuery ℓ Pt) (a : SessOp.Cod ℓ Pt q.1) :
    ShortAnsAt (sessPrimSpec ℓ Pt) b q a ↔
      (BitCodec.encode (α := SessOp.Cod ℓ Pt q.1) a).length ≤ b q := by
  unfold ShortAnsAt
  change (BitCodec.encode (α := SessPrimQuery ℓ Pt) q ++
      BitCodec.encode (α := SessOp.Cod ℓ Pt q.1) a).length ≤
    (BitCodec.encode (α := SessPrimQuery ℓ Pt) q).length + b q ↔ _
  rw [List.length_append]
  omega

theorem shortAnsAt_sum_inl_iff {ι₁ ι₂ : Type} (W₁ : OracleSpec ι₁) (W₂ : OracleSpec ι₂)
    [BitCodec W₁.Domain] [BitCodec W₂.Domain]
    [BitCodec (Σ q : W₁.Domain, W₁.Range q)] [BitCodec (Σ q : W₂.Domain, W₂.Range q)]
    (b₁ : W₁.Domain → ℕ) (b₂ : W₂.Domain → ℕ) (q : W₁.Domain) (a : W₁.Range q) :
    ShortAnsAt (W₁ + W₂) (ansBudgetSum b₁ b₂) (.inl q) a ↔ ShortAnsAt W₁ b₁ q a := by
  unfold ShortAnsAt ansBudgetSum
  change (false :: BitCodec.encode (⟨q, a⟩ : Σ q' : W₁.Domain, W₁.Range q')).length ≤
    (false :: BitCodec.encode q).length + b₁ q ↔ _
  simp only [List.length_cons]
  omega

theorem shortAnsAt_sum_inr_iff {ι₁ ι₂ : Type} (W₁ : OracleSpec ι₁) (W₂ : OracleSpec ι₂)
    [BitCodec W₁.Domain] [BitCodec W₂.Domain]
    [BitCodec (Σ q : W₁.Domain, W₁.Range q)] [BitCodec (Σ q : W₂.Domain, W₂.Range q)]
    (b₁ : W₁.Domain → ℕ) (b₂ : W₂.Domain → ℕ) (q : W₂.Domain) (a : W₂.Range q) :
    ShortAnsAt (W₁ + W₂) (ansBudgetSum b₁ b₂) (.inr q) a ↔ ShortAnsAt W₂ b₂ q a := by
  unfold ShortAnsAt ansBudgetSum
  change (true :: BitCodec.encode (⟨q, a⟩ : Σ q' : W₂.Domain, W₂.Range q')).length ≤
    (true :: BitCodec.encode q).length + b₂ q ↔ _
  simp only [List.length_cons]
  omega

theorem shortAns_modelDrSigma_iff (ℓ nAns i : ℕ) (q : (SessGA ℓ).Domain)
    (r : (SessGA ℓ).Range q) :
    ShortAns (bhModelDrSpecWithSpqr ℓ (BitVec 512)) nAns (i, q) r ↔
      ShortAns (SessGA ℓ) nAns q r := by
  unfold ShortAns ShortAnsAt
  change (BitCodec.encode i ++ BitCodec.encode (⟨q, r⟩ : Σ q' : (SessGA ℓ).Domain, (SessGA ℓ).Range q')).length ≤
    (BitCodec.encode i ++ BitCodec.encode q).length + nAns ↔ _
  simp only [List.length_append]
  omega

theorem shortAns_cliDrSigma_iff (ℓ nAns i : ℕ)
    (q : (cliGameSmSpec ℓ (BitVec 512)).Domain)
    (r : (cliGameSmSpec ℓ (BitVec 512)).Range q) :
    ShortAns (cliGameDrSpec ℓ (BitVec 512)) nAns (i, q) r ↔
      ShortAns (cliGameSmSpec ℓ (BitVec 512)) nAns q r := by
  unfold ShortAns ShortAnsAt
  change (BitCodec.encode i ++ BitCodec.encode (⟨q, r⟩ :
      Σ q' : (cliGameSmSpec ℓ (BitVec 512)).Domain, (cliGameSmSpec ℓ (BitVec 512)).Range q')).length ≤
    (BitCodec.encode i ++ BitCodec.encode q).length + nAns ↔ _
  simp only [List.length_append]
  omega

theorem shortAnsAt_modelDrSigma_iff (ℓ : ℕ) (b : (SessGA ℓ).Domain → ℕ) (i : ℕ)
    (q : (SessGA ℓ).Domain) (r : (SessGA ℓ).Range q) :
    ShortAnsAt (bhModelDrSpecWithSpqr ℓ (BitVec 512)) (fun x => b x.2) (i, q) r ↔
      ShortAnsAt (SessGA ℓ) b q r := by
  unfold ShortAnsAt
  change (BitCodec.encode i ++ BitCodec.encode (⟨q, r⟩ :
      Σ q' : (SessGA ℓ).Domain, (SessGA ℓ).Range q')).length ≤
    (BitCodec.encode i ++ BitCodec.encode q).length + b q ↔ _
  simp only [List.length_append]
  omega

theorem shortAnsAt_cliDrSigma_iff (ℓ : ℕ) (b : (cliGameSmSpec ℓ (BitVec 512)).Domain → ℕ) (i : ℕ)
    (q : (cliGameSmSpec ℓ (BitVec 512)).Domain)
    (r : (cliGameSmSpec ℓ (BitVec 512)).Range q) :
    ShortAnsAt (cliGameDrSpec ℓ (BitVec 512)) (fun x => b x.2) (i, q) r ↔
      ShortAnsAt (cliGameSmSpec ℓ (BitVec 512)) b q r := by
  unfold ShortAnsAt
  change (BitCodec.encode i ++ BitCodec.encode (⟨q, r⟩ :
      Σ q' : (cliGameSmSpec ℓ (BitVec 512)).Domain, (cliGameSmSpec ℓ (BitVec 512)).Range q')).length ≤
    (BitCodec.encode i ++ BitCodec.encode q).length + b q ↔ _
  simp only [List.length_append]
  omega

theorem answersFitAt_sum {ι₁ ι₂ : Type} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    [BitCodec W₁.Domain] [BitCodec W₂.Domain]
    [BitCodec (Σ q : W₁.Domain, W₁.Range q)] [BitCodec (Σ q : W₂.Domain, W₂.Range q)]
    {b₁ : W₁.Domain → ℕ} {b₂ : W₂.Domain → ℕ}
    {impl₁ : QueryImpl W₁ ProbComp} {impl₂ : QueryImpl W₂ ProbComp}
    (h₁ : AnswersFitAt b₁ impl₁) (h₂ : AnswersFitAt b₂ impl₂) :
    AnswersFitAt (ansBudgetSum b₁ b₂) (impl₁ + impl₂) := by
  rintro (q₁ | q₂) a ha
  · rw [shortAnsAt_sum_inl_iff]; exact h₁ q₁ a ha
  · rw [shortAnsAt_sum_inr_iff]; exact h₂ q₂ a ha

/-! ## 2. L1 PQXDH Target-Side Honest-Answer `ShortAnsAt` Bounds (All 7 Games) -/

private theorem toBlocks16_len_mul_le (bs : SignalPqxdh.Bytes) :
    16 * (toBlocks16 bs).length ≤ bs.length := by
  rw [toBlocks16.eq_def]
  split_ifs with h
  · have ih := toBlocks16_len_mul_le (bs.drop 16)
    simp only [List.length_cons, List.length_drop] at ih ⊢
    omega
  · simp
termination_by bs.length
decreasing_by simp_wf; omega

private theorem fromBlocks16_len_le_16 :
    ∀ (blks : List SignalPqxdh.Bytes), (∀ b ∈ blks, b.length ≤ 16) →
      (fromBlocks16 blks).length ≤ 16 * blks.length
  | [], _ => by simp [fromBlocks16]
  | b :: rest, h => by
      have hb := h b (List.mem_cons_self ..)
      have ih := fromBlocks16_len_le_16 rest (fun x hx => h x (List.mem_cons_of_mem b hx))
      change (b ++ fromBlocks16 rest).length ≤ 16 * (rest.length + 1)
      rw [List.length_append]; omega

private theorem cbcEncBlocksWith_len (aesEnc : SignalPqxdh.Bytes → SignalPqxdh.Bytes → SignalPqxdh.Bytes)
    (key : SignalPqxdh.Bytes) :
    ∀ (blks : List SignalPqxdh.Bytes) (iv : SignalPqxdh.Bytes),
      (cbcEncBlocksWith aesEnc key iv blks).length = blks.length ∧
      (∀ c ∈ cbcEncBlocksWith aesEnc key iv blks, c.length ≤ 16)
  | [], _ => by simp [cbcEncBlocksWith]
  | blk :: rest, iv => by
      simp only [cbcEncBlocksWith, List.length_cons]
      obtain ⟨ih1, ih2⟩ := cbcEncBlocksWith_len aesEnc key rest
        (fitBytesRef 16 (aesEnc (fitBytesRef 32 key) (xorBytes (fitBytesRef 16 blk) (fitBytesRef 16 iv))))
      refine ⟨congrArg (· + 1) ih1, fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hrest
      · exact (fitBytesRef_length 16 _).le
      · exact ih2 c hrest

private theorem cbcDecBlocksWith_len (aesDec : SignalPqxdh.Bytes → SignalPqxdh.Bytes → SignalPqxdh.Bytes)
    (key : SignalPqxdh.Bytes) :
    ∀ (blks : List SignalPqxdh.Bytes) (iv : SignalPqxdh.Bytes),
      (cbcDecBlocksWith aesDec key iv blks).length = blks.length ∧
      (∀ c ∈ cbcDecBlocksWith aesDec key iv blks, c.length ≤ 16)
  | [], _ => by simp [cbcDecBlocksWith]
  | ctBlk :: rest, iv => by
      simp only [cbcDecBlocksWith, List.length_cons]
      obtain ⟨ih1, ih2⟩ := cbcDecBlocksWith_len aesDec key rest (fitBytesRef 16 ctBlk)
      refine ⟨congrArg (· + 1) ih1, fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hrest
      · simp only [xorBytes, List.length_zipWith, fitBytesRef_length]; omega
      · exact ih2 c hrest

private theorem pkcs7Unpad16_len_le {padded pt : SignalPqxdh.Bytes}
    (h : pkcs7Unpad16 padded = some pt) : pt.length ≤ padded.length := by
  unfold pkcs7Unpad16 at h
  rcases hrev : padded.reverse with _ | ⟨padByte, revRest⟩ <;> rw [hrev] at h
  · cases h
  · dsimp only at h
    split_ifs at h
    cases h
    have hlen : padded.reverse.length = padded.length := List.length_reverse
    rw [hrev, List.length_cons] at hlen
    simp only [List.length_reverse, List.length_drop]
    omega

theorem aeadEnc_byte_len_le {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (mk : SignalPqxdh.MessageKeys) (ad pt : SignalPqxdh.Bytes) :
    (P.aeadEnc mk ad pt).length ≤ pt.length + 24 := by
  rw [hP.aeadEnc_eq_ref]
  unfold aes256CbcHmacEncRef aes256CbcEncRef cbcEncBlocks
  dsimp only
  rw [List.length_append]
  have hmac_le : ((hmacSha256Ref P mk.macKey (SignalPqxdh.aeadMacInput ad
      (fromBlocks16 (cbcEncBlocksWith P.aesEncBlock mk.cipherKey mk.iv
        (toBlocks16 (pkcs7Pad16 pt)))))).take 8).length ≤ 8 := List.length_take_le 8 _
  obtain ⟨hlen, hmem⟩ := cbcEncBlocksWith_len P.aesEncBlock mk.cipherKey
    (toBlocks16 (pkcs7Pad16 pt)) mk.iv
  have hfb := fromBlocks16_len_le_16 _ hmem
  have htb := toBlocks16_len_mul_le (pkcs7Pad16 pt)
  have hpad : (pkcs7Pad16 pt).length ≤ pt.length + 16 := by
    simp only [pkcs7Pad16, List.length_append, List.length_replicate]; omega
  omega

/-- Under `AeadCpaNativeRAMWithin`'s Stage-1 plaintext bound (`9 * m₀.length ≤ n` and
`9 * m₁.length ≤ n`), every honest `aeadIndCpaExp` Stage-2 challenge `c?` encodes in
`≤ n + 2 ^ 16` bits (`n_in₂`), discharging `A.dist st c? = distW st c?`. -/
theorem aeadCpa_chall_fits_stage2 {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {n : ℕ} (b : Bool) (mk : SignalPqxdh.MessageKeys) (ad m0 m1 : SignalPqxdh.Bytes)
    (hm0 : 9 * m0.length ≤ n) (hm1 : 9 * m1.length ≤ n) :
    (BitCodec.encode
      (if m0.length == m1.length then some (P.aeadEnc mk ad (if b then m0 else m1))
       else (none : Option SignalPqxdh.Bytes))).length ≤ n + 2 ^ 16 := by
  by_cases hlen : (m0.length == m1.length) = true
  · simp only [hlen, ↓reduceIte]
    rw [encode_option_some_len, encode_bytes_len]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hct := aeadEnc_byte_len_le hP mk ad m1; omega
    · simp only [↓reduceIte]
      have hct := aeadEnc_byte_len_le hP mk ad m0; omega
  · simp only [hlen]
    change 1 ≤ n + 2 ^ 16; omega

theorem aeadDec_byte_len_le {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (mk : SignalPqxdh.MessageKeys) (ad ct pt : SignalPqxdh.Bytes)
    (h : P.aeadDec mk ad ct = some pt) :
    pt.length ≤ ct.length := by
  rw [hP.aeadDec_eq_ref] at h
  unfold aes256CbcHmacDecRef aes256CbcDecRef cbcDecBlocks at h
  dsimp only at h
  split_ifs at h
  have hunpad := pkcs7Unpad16_len_le h
  obtain ⟨hlen, hmem⟩ := cbcDecBlocksWith_len P.aesDecBlock mk.cipherKey
    (toBlocks16 (ct.take (ct.length - 8))) mk.iv
  have hfb := fromBlocks16_len_le_16 _ hmem
  have htb := toBlocks16_len_mul_le (ct.take (ct.length - 8))
  have htake : (ct.take (ct.length - 8)).length ≤ ct.length :=
    (List.length_take_le (ct.length - 8) ct).trans (Nat.sub_le _ _)
  omega

theorem sigSign_byte_len {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (sk msg r : SignalPqxdh.Bytes) : (P.sigSign sk msg r).length = 64 := by
  have hv := hP.sig_corr sk msg r
  rw [hP.sigVerify_eq_xeddsaVerifyRef] at hv
  unfold SignalPqxdh.xeddsaVerifyRef at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  split_ifs at hv with hif
  exact hif.1.2

theorem hkdfDerive96_byte_lens {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (ikm : SignalPqxdh.Bytes) :
    (P.hkdfDerive96 ikm).rootKey.length = 32 ∧
      (P.hkdfDerive96 ikm).chainKey.length = 32 ∧
      (P.hkdfDerive96 ikm).pqrKey.length = 32 := by
  rw [hP.hkdfDerive96_eq_ref]
  simp [SignalPqxdh.hkdfDerive96Ref, SignalPqxdh.hkdfExpand96Ref,
    SignalPqxdh.hmacSha256Ref, SignalPqxdh.sha256Ref, SignalPqxdh.fitBytesRef_length]

theorem rootCreateChain_byte_lens {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (rk dh : SignalPqxdh.Bytes) :
    (P.rootCreateChain rk dh).1.length = 32 ∧ (P.rootCreateChain rk dh).2.length = 32 := by
  rw [hP.rootCreateChain_eq_ref]
  simp [SignalPqxdh.rootCreateChainRef,
    SignalPqxdh.hmacSha256Ref, SignalPqxdh.sha256Ref, SignalPqxdh.fitBytesRef_length]

theorem chainKdf_byte_lens {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (ck : SignalPqxdh.Bytes) :
    (P.chainKdfSeed ck).length = 32 ∧ (P.chainKdfNext ck).length = 32 := by
  rw [hP.chainKdfSeed_eq_ref, hP.chainKdfNext_eq_ref]
  simp [SignalPqxdh.chainKdfSeedRef, SignalPqxdh.chainKdfNextRef,
    SignalPqxdh.hmacSha256Ref, SignalPqxdh.sha256Ref, SignalPqxdh.fitBytesRef_length]

theorem deriveMsgKeys_byte_lens {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (mkSeed : SignalPqxdh.Bytes) (salt? : Option SignalPqxdh.Bytes) :
    (P.deriveMsgKeys mkSeed salt?).cipherKey.length = 32 ∧
      (P.deriveMsgKeys mkSeed salt?).macKey.length = 32 ∧
      (P.deriveMsgKeys mkSeed salt?).iv.length ≤ 16 := by
  rw [hP.deriveMsgKeys_eq_ref]
  simp only [SignalPqxdh.deriveMsgKeysRef,
    SignalPqxdh.hmacSha256Ref, SignalPqxdh.sha256Ref, SignalPqxdh.fitBytesRef_length, true_and]
  exact List.length_take_le 16 _

theorem encode_drKey_len_of_32 {dk : DRKey}
    (h : dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32) :
    (BitCodec.encode dk).length = 867 := by
  change (enc dk.rootKey ++ enc dk.chainKey ++ enc dk.pqrKey).length = 867
  simp only [List.length_append, enc, encode_bytes_len, h.1, h.2.1, h.2.2]

theorem encode_msgKeys_len_le {mk : SignalPqxdh.MessageKeys}
    (h : mk.cipherKey.length ≤ 32 ∧ mk.macKey.length ≤ 32 ∧ mk.iv.length ≤ 16) :
    (BitCodec.encode mk).length ≤ 723 := by
  change (enc mk.cipherKey ++ enc mk.macKey ++ enc mk.iv).length ≤ 723
  simp only [List.length_append, enc, encode_bytes_len]
  omega

/-- **All 19 `PrimQuery` constructors of `primImpl P` satisfy `ShortAnsAt primSpec primAnsBudget`**
under `CryptoWellFormedPrimitivesδ P` and `SpqrOutBounded P`. -/
theorem primImpl_shortAnsAt {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hSpqr : SpqrOutBounded P) :
    AnswersFitAt primAnsBudget (primImpl P) := by
  intro q a ha
  rw [shortAnsAt_sigmaCodec_iff]
  cases q with
  | x25519 sk pk =>
      simp only [primImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      change (BitCodec.encode (P.x25519 sk pk)).length ≤ 2 ^ 17
      rw [encode_bytes_len, hP.x25519_len]; decide
  | x25519Base sk =>
      simp only [primImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      change (BitCodec.encode (P.x25519Base sk)).length ≤ 2 ^ 17
      rw [encode_bytes_len, hP.x25519Base_len]; decide
  | isCanonical pk =>
      simp only [primImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      change (BitCodec.encode (P.isCanonical pk)).length ≤ 2 ^ 17
      rw [encode_bool_len]; decide
  | pow8 pk =>
      simp only [primImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      change (BitCodec.encode (P.pow8 pk)).length ≤ 2 ^ 17
      rw [encode_bytes_len, hP.pow8_len]; decide
  | sigPkGen sk =>
      simp only [primImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      change (BitCodec.encode (P.sigPkGen sk)).length ≤ 2 ^ 17
      rw [encode_bytes_len, hP.sigPkGen_eq_x25519Base, hP.x25519Base_len]; decide
  | sigSign sk m r =>
      simp only [primImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      change (BitCodec.encode (P.sigSign sk m r)).length ≤ 2 ^ 17
      rw [encode_bytes_len, sigSign_byte_len hP]; decide
  | sigVerify pk m sg =>
      simp only [primImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      change (BitCodec.encode (P.sigVerify pk m sg)).length ≤ 2 ^ 17
      rw [encode_bool_len]; decide
  | kemKeyGen seed =>
      simp only [primImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      change (BitCodec.encode (P.kemKeyGen seed)).length ≤ 2 ^ 17
      have hk := hP.kemKeyGen_valid seed
      rw [encode_prod_len, encode_bytes_len, encode_bytes_len, hk.1, hk.2]
      dsimp only [kyberPkLen]; decide
  | kemEncaps pk r =>
      simp only [primImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      change (BitCodec.encode (P.kemEncaps pk r)).length ≤ 2 ^ 17
      rcases heq : P.kemEncaps pk r with _ | ⟨ss, ct⟩
      · change 1 ≤ 2 ^ 17; decide
      · have hk := hP.kemEncaps_len pk r ss ct heq
        rw [encode_option_some_len, encode_prod_len]
        dsimp only
        rw [encode_bytes_len, encode_bytes_len, hk.1, hk.2]
        decide
  | kemDecaps sk ct =>
      simp only [primImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      change (BitCodec.encode (P.kemDecaps sk ct)).length ≤ 2 ^ 17
      rcases heq : P.kemDecaps sk ct with _ | ss
      · change 1 ≤ 2 ^ 17; decide
      · have hk := hP.kemDecaps_len sk ct ss heq
        rw [encode_option_some_len, encode_bytes_len, hk]; decide
  | hkdfDerive96 ikm =>
      simp only [primImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      change (BitCodec.encode (P.hkdfDerive96 ikm)).length ≤ 2 ^ 17
      rw [encode_drKey_len_of_32 (hkdfDerive96_byte_lens hP ikm)]; decide
  | rootCreateChain rk dh =>
      simp only [primImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      change (BitCodec.encode (P.rootCreateChain rk dh)).length ≤ 2 ^ 17
      have hr := rootCreateChain_byte_lens hP rk dh
      rw [encode_prod_len, encode_bytes_len, encode_bytes_len, hr.1, hr.2]; decide
  | chainKdfSeed ck =>
      simp only [primImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      change (BitCodec.encode (P.chainKdfSeed ck)).length ≤ 2 ^ 17
      rw [encode_bytes_len, (chainKdf_byte_lens hP ck).1]; decide
  | chainKdfNext ck =>
      simp only [primImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      change (BitCodec.encode (P.chainKdfNext ck)).length ≤ 2 ^ 17
      rw [encode_bytes_len, (chainKdf_byte_lens hP ck).2]; decide
  | deriveMsgKeys m s =>
      simp only [primImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      change (BitCodec.encode (P.deriveMsgKeys m s)).length ≤ 2 ^ 17
      have hd := deriveMsgKeys_byte_lens hP m s
      exact (encode_msgKeys_len_le ⟨hd.1.le, hd.2.1.le, hd.2.2⟩).trans (by decide)
  | spqrInitSend k r =>
      simp only [primImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      change (BitCodec.encode (P.spqrInitSend k r)).length ≤
        2 * (BitCodec.encode (PrimQuery.spqrInitSend k r)).length + 2 ^ 18
      have hqLen : 9 * k.length + 9 * r.length ≤
          (BitCodec.encode (PrimQuery.spqrInitSend k r)).length := by
        change _ ≤ (enc (14 : Nat) ++ enc k ++ enc r).length
        simp only [List.length_append, enc, encode_bytes_len]; omega
      rcases heq : P.spqrInitSend k r with _ | ⟨stA, salt?, pqMsg⟩
      · simp [BitCodec.encode]
      · obtain ⟨hA, hM⟩ := hSpqr.1 k r stA salt? pqMsg heq
        have hSalt : (BitCodec.encode salt?).length ≤ 290 := by
          refine encode_option_len_le salt? 289 fun s hs => ?_
          subst hs
          obtain ⟨stB, hRecv⟩ := hP.spqr_corr k r stA (some s) pqMsg heq
          have hsl := hP.spqrInitRecv_salt_len k pqMsg stB s hRecv
          rw [encode_bytes_len]; omega
        rw [encode_option_some_len, encode_prod_len, encode_prod_len]
        dsimp only
        rw [encode_bytes_len, encode_bytes_len]
        omega
  | spqrInitRecv k m =>
      simp only [primImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      change (BitCodec.encode (P.spqrInitRecv k m)).length ≤
        2 * (BitCodec.encode (PrimQuery.spqrInitRecv k m)).length + 2 ^ 18
      have hqLen : 9 * k.length + 9 * m.length ≤
          (BitCodec.encode (PrimQuery.spqrInitRecv k m)).length := by
        change _ ≤ (enc (15 : Nat) ++ enc k ++ enc m).length
        simp only [List.length_append, enc, encode_bytes_len]; omega
      rcases heq : P.spqrInitRecv k m with _ | ⟨stB, salt?⟩
      · simp [BitCodec.encode]
      · have hB := hSpqr.2 k m stB salt? heq
        have hSalt : (BitCodec.encode salt?).length ≤ 290 := by
          refine encode_option_len_le salt? 289 fun s hs => ?_
          subst hs
          have hsl := hP.spqrInitRecv_salt_len k m stB s heq
          rw [encode_bytes_len]; omega
        rw [encode_option_some_len, encode_prod_len]
        dsimp only
        rw [encode_bytes_len]
        omega
  | aeadEnc mk ad pt =>
      simp only [primImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      change (BitCodec.encode (P.aeadEnc mk ad pt)).length ≤
        2 * (BitCodec.encode (PrimQuery.aeadEnc mk ad pt)).length + 2 ^ 18
      have hqLen : 9 * pt.length ≤ (BitCodec.encode (PrimQuery.aeadEnc mk ad pt)).length := by
        change _ ≤ (enc (17 : Nat) ++ enc mk ++ enc ad ++ enc pt).length
        simp only [List.length_append, enc, encode_bytes_len]; omega
      have hct := aeadEnc_byte_len_le hP mk ad pt
      rw [encode_bytes_len]; omega
  | aeadDec mk ad ct =>
      simp only [primImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      change (BitCodec.encode (P.aeadDec mk ad ct)).length ≤
        2 * (BitCodec.encode (PrimQuery.aeadDec mk ad ct)).length + 2 ^ 18
      have hqLen : 9 * ct.length ≤ (BitCodec.encode (PrimQuery.aeadDec mk ad ct)).length := by
        change _ ≤ (enc (18 : Nat) ++ enc mk ++ enc ad ++ enc ct).length
        simp only [List.length_append, enc, encode_bytes_len]; omega
      rcases heq : P.aeadDec mk ad ct with _ | pt
      · simp [BitCodec.encode]
      · have hpt := aeadDec_byte_len_le hP mk ad ct pt heq
        rw [encode_option_some_len, encode_bytes_len]; omega

/-- Honest `sigAndDdhSpec` answers in `GapDhWithSign` (`sigImpl + ddhImpl`) satisfy
`ShortAnsAt sigAndDdhSpec sigAndDdhAnsBudget`. -/
theorem sigAndDdh_stateless_shortAnsAt {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (u : SignalPqxdh.Bytes) (isValidDhTriple : SignalPqxdh.Bytes → SignalPqxdh.Bytes → SignalPqxdh.Bytes → Bool) :
    let sigImpl : QueryImpl sigOracleSpec ProbComp := QueryImpl.mk fun (.sign m) => do
      let r ← sampleRandom64
      return P.sigSign u m r
    let ddhImpl : QueryImpl gapDhOracleSpec ProbComp := QueryImpl.mk fun (X, Y, Z) =>
      pure (isValidDhTriple X Y Z)
    AnswersFitAt sigAndDdhAnsBudget (sigImpl + ddhImpl) := by
  intro sigImpl ddhImpl q a ha
  rcases q with sq | ⟨X, Y, Z⟩
  · cases sq with | sign m =>
    rw [show sigAndDdhAnsBudget = ansBudgetSum (fun _ => 2 ^ 17) (fun _ => 2 ^ 17) by
      funext x; rcases x with _ | _ <;> rfl]
    rw [shortAnsAt_sum_inl_iff, shortAnsAt_sigmaCodec_iff]
    simp only [QueryImpl.add_apply_inl, sigImpl, support_bind, Set.mem_iUnion,
      support_pure, Set.mem_singleton_iff] at ha
    obtain ⟨r, -, rfl⟩ := ha
    change (BitCodec.encode (P.sigSign u m r)).length ≤ 2 ^ 17
    rw [encode_bytes_len, sigSign_byte_len hP]; decide
  · change Bool at a
    rw [show sigAndDdhAnsBudget = ansBudgetSum (fun _ => 2 ^ 17) (fun _ => 2 ^ 17) by
      funext x; rcases x with _ | _ <;> rfl]
    rw [shortAnsAt_sum_inr_iff, shortAnsAt_sigmaCodec_iff]
    change (BitCodec.encode a).length ≤ 2 ^ 17
    rw [encode_bool_len]; decide

/-- Honest stateful signing answers in `GapSigEufCma` satisfy `ShortAnsAt` at `2 ^ 17`. -/
theorem sigOracle_stateful_shortAnsAt {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (sk : SignalPqxdh.Bytes) :
    let sigImpl : QueryImpl sigOracleSpec (StateT (List SignalPqxdh.Bytes) ProbComp) :=
      QueryImpl.mk fun (.sign m) => do
        modify (m :: ·)
        let r ← liftM sampleRandom64
        return P.sigSign sk m r
    AnswersFitAtStateful (fun _ => 2 ^ 17) sigImpl := by
  intro sigImpl ⟨m⟩ s a s₁ hout
  rw [shortAnsAt_sigmaCodec_iff]
  dsimp only [sigImpl, QueryImpl.mk_apply] at hout
  simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
    support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hout
  obtain ⟨⟨r, _⟩, -, rfl, -⟩ := hout
  change (BitCodec.encode (P.sigSign sk m r)).length ≤ 2 ^ 17
  rw [encode_bytes_len, sigSign_byte_len hP]; decide

/-- Cache invariant for `prfMsgKeysExp`'s lazy random-world cache. -/
def MkCacheShort (cache : List (List.Vector UInt8 32 × SignalPqxdh.MessageKeys)) : Prop :=
  ∀ e ∈ cache, e.2.cipherKey.length ≤ 32 ∧ e.2.macKey.length ≤ 32 ∧ e.2.iv.length ≤ 16

theorem prfMsgKeys_shortAnsAt {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (b : Bool) (mkSeed : SignalPqxdh.Bytes) :
    let impl : QueryImpl prfMsgKeysSpec
        (StateT (List (List.Vector UInt8 32 × SignalPqxdh.MessageKeys)) ProbComp) :=
      QueryImpl.mk fun (.derive saltVec) => do
        if b then
          return P.deriveMsgKeys mkSeed (some saltVec.toList)
        else
          let cache ← get
          match cache.find? (fun (s, _) => s == saltVec) with
          | some (_, mks) => return mks
          | none =>
            let mks ← liftM sampleMessageKeys80
            set ((saltVec, mks) :: cache)
            return mks
    ∀ s, MkCacheShort s → ∀ q out, out ∈ support ((impl q).run s) →
      ShortAnsAt prfMsgKeysSpec prfMsgKeysAnsBudget q out.1 ∧ MkCacheShort out.2 := by
  intro impl s hs ⟨saltVec⟩ out hout
  rw [shortAnsAt_sigmaCodec_iff]
  change (BitCodec.encode out.1).length ≤ 2 ^ 17 ∧ MkCacheShort out.2
  cases b
  · dsimp only [impl, QueryImpl.mk_apply] at hout
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hout
    rcases hfind : s.find? (fun x => x.1 == saltVec) with _ | ⟨sv, mks⟩
    · rw [hfind] at hout
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, support_bind, Set.mem_iUnion,
        support_pure, Set.mem_singleton_iff] at hout
      obtain ⟨⟨mks, s'⟩, hmk, _, rfl, rfl⟩ := hout
      have hmkLen : mks.cipherKey.length ≤ 32 ∧ mks.macKey.length ≤ 32 ∧ mks.iv.length ≤ 16 := by
        change (mks, s') ∈ support (sampleMessageKeys80 >>= fun a => pure (a, s)) at hmk
        simp only [sampleMessageKeys80, sampleBytes32, support_bind, Set.mem_iUnion, support_map,
          Set.mem_image, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmk
        obtain ⟨mks', ⟨c, ⟨vc, -, rfl⟩, m, ⟨vm, -, rfl⟩, iv, ⟨viv, -, rfl⟩, rfl⟩, rfl, -⟩ := hmk
        simp [word256ToBytes, word128ToBytes]
      refine ⟨(encode_msgKeys_len_le hmkLen).trans (by decide), fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | hrest
      · exact hmkLen
      · exact hs e hrest
    · rw [hfind] at hout
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
      subst hout
      have hm : mks.cipherKey.length ≤ 32 ∧ mks.macKey.length ≤ 32 ∧ mks.iv.length ≤ 16 :=
        hs (sv, mks) (List.mem_of_find?_eq_some hfind)
      exact ⟨(encode_msgKeys_len_le hm).trans (by decide), hs⟩
  · dsimp only [impl, QueryImpl.mk_apply] at hout
    simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
    subst hout
    have hd := deriveMsgKeys_byte_lens hP mkSeed (some saltVec.toList)
    exact ⟨(encode_msgKeys_len_le ⟨hd.1.le, hd.2.1.le, hd.2.2⟩).trans (by decide), hs⟩

/-- Cache invariant for `prfHmacExp`'s lazy random-world cache. -/
def HmacCacheShort (cache : List (SignalPqxdh.Bytes × SignalPqxdh.Bytes)) : Prop :=
  ∀ e ∈ cache, e.2.length ≤ 32

theorem prfHmac_shortAnsAt (P : Primitives) (b : Bool) (k : SignalPqxdh.Bytes) :
    let impl : QueryImpl prfHmacSpec
        (StateT (List (SignalPqxdh.Bytes × SignalPqxdh.Bytes)) ProbComp) :=
      QueryImpl.mk fun (.eval msg) => do
        if b then
          return hmacSha256Ref P k msg
        else
          let cache ← get
          match cache.find? (fun (m, _) => m == msg) with
          | some (_, t) => return t
          | none =>
            let t ← liftM sampleBytes32
            set ((msg, t) :: cache)
            return t
    ∀ s, HmacCacheShort s → ∀ q out, out ∈ support ((impl q).run s) →
      ShortAnsAt prfHmacSpec prfHmacAnsBudget q out.1 ∧ HmacCacheShort out.2 := by
  intro impl s hs ⟨msg⟩ out hout
  rw [shortAnsAt_sigmaCodec_iff]
  change (BitCodec.encode out.1).length ≤ 2 ^ 17 ∧ HmacCacheShort out.2
  cases b
  · dsimp only [impl, QueryImpl.mk_apply] at hout
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hout
    rcases hfind : s.find? (fun x => x.1 == msg) with _ | ⟨m, t⟩
    · rw [hfind] at hout
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, support_bind, Set.mem_iUnion,
        support_pure, Set.mem_singleton_iff] at hout
      obtain ⟨⟨t, s'⟩, ht, _, rfl, rfl⟩ := hout
      have htLen : t.length ≤ 32 := by
        change (t, s') ∈ support (sampleBytes32 >>= fun a => pure (a, s)) at ht
        simp only [sampleBytes32, support_bind, Set.mem_iUnion, support_map, Set.mem_image,
          support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at ht
        obtain ⟨t', ⟨v, -, rfl⟩, rfl, -⟩ := ht
        simp [word256ToBytes]
      refine ⟨?_, fun e he => ?_⟩
      · dsimp only; rw [encode_bytes_len]; omega
      · rcases List.mem_cons.mp he with rfl | hrest
        · exact htLen
        · exact hs e hrest
    · rw [hfind] at hout
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
      subst hout
      have htLen : t.length ≤ 32 := hs (m, t) (List.mem_of_find?_eq_some hfind)
      refine ⟨?_, hs⟩
      dsimp only; rw [encode_bytes_len]; omega
  · dsimp only [impl, QueryImpl.mk_apply] at hout
    simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
    subst hout
    refine ⟨?_, hs⟩
    dsimp only
    rw [encode_bytes_len]
    have hl : (hmacSha256Ref P k msg).length = 32 := by
      simp [hmacSha256Ref, sha256Ref, fitBytesRef_length]
    omega

/-! ## 3. Session & `MPrimGA` Target-Side Honest-Answer `ShortAnsAt` Bounds (All 8 Session Games) -/

private theorem encodeVarintAux_len_le : ∀ (k : ℕ) (v : BitVec 64),
    (encodeVarintAux k v).length ≤ k
  | 0, _ => by simp [encodeVarintAux]
  | k + 1, v => by
      simp only [encodeVarintAux]
      split_ifs
      · simp
      · simp only [List.length_cons]
        have := encodeVarintAux_len_le k (v >>> 7)
        omega

private theorem encodeVarint_len_le (v : BitVec 64) : (encodeVarint v).length ≤ 10 :=
  encodeVarintAux_len_le 10 v

private theorem encodeBytesField_len_le (tag : ℕ) (o : Option (List (BitVec 8))) :
    (encodeBytesField tag o).length ≤ 20 + (o.getD []).length := by
  rcases o with _ | v
  · simp [encodeBytesField]
  · simp only [encodeBytesField, Option.getD_some, List.length_append, encodeKey]
    have h1 := encodeVarint_len_le (BitVec.ofNat 64 (tag * 8 + WireType.lengthDelimited.toNat))
    have h2 := encodeVarint_len_le (BitVec.ofNat 64 v.length)
    omega

private theorem encodeUint32Field_len_le (tag : ℕ) (o : Option (BitVec 32)) :
    (encodeUint32Field tag o).length ≤ 20 := by
  rcases o with _ | v
  · simp [encodeUint32Field]
  · simp only [encodeUint32Field, List.length_append, encodeKey]
    have h1 := encodeVarint_len_le (BitVec.ofNat 64 (tag * 8 + WireType.varint.toNat))
    have h2 := encodeVarint_len_le (v.zeroExtend 64)
    omega

theorem serializeContent_proto_len_le (msgVer : BitVec 8) (rk : PublicKey)
    (ctr prevCtr : BitVec 32) (ct pqMsg : List (BitVec 8)) (addr? : Option (List (BitVec 8))) :
    (serializeContent protoSignalCodec msgVer rk ctr prevCtr ct pqMsg addr?).length ≤
      ct.length + pqMsg.length + (addr?.getD []).length + 154 := by
  unfold serializeContent protoSignalCodec CryptoVerification.LibsignalProtoCodec.encode
  simp only [List.length_cons, List.length_append]
  have h1 := encodeBytesField_len_le 1 (some rk.serialize)
  have hrk : rk.serialize.length = 33 := by simp [PublicKey.serialize]
  have h2 := encodeUint32Field_len_le 2 (some ctr)
  have h3 := encodeUint32Field_len_le 3 (some prevCtr)
  have h4 := encodeBytesField_len_le 4 (some ct)
  have h5 := encodeBytesField_len_le 5 (if pqMsg.isEmpty then none else some pqMsg)
  have h5' : ((if pqMsg.isEmpty then none else some pqMsg).getD []).length ≤ pqMsg.length := by
    split_ifs <;> simp
  have h6 := encodeBytesField_len_le 6 addr?
  simp only [Option.getD_some, hrk] at h1 h4
  omega

theorem signalMessageNew_serialized_len_le (F : ShaCompress) (msgVer : BitVec 8)
    (macKey : BitVec 256) (addr? : Option (List (BitVec 8))) (rk : PublicKey)
    (ctr prevCtr : BitVec 32) (ct : List (BitVec 8)) (idS idR : IdentityKey)
    (pqMsg : List (BitVec 8)) :
    (SignalMessage.new F protoSignalCodec msgVer macKey addr? rk ctr prevCtr ct idS idR
      pqMsg).serialized.length ≤
      ct.length + pqMsg.length + (addr?.getD []).length + 162 := by
  unfold SignalMessage.new
  dsimp only
  rw [List.length_append]
  have hc := serializeContent_proto_len_le msgVer rk ctr prevCtr ct pqMsg addr?
  have hm : (computeMac F idS idR macKey
      (serializeContent protoSignalCodec msgVer rk ctr prevCtr ct pqMsg addr?)).length ≤ 8 := by
    unfold computeMac hmacSha256Trunc8
    exact List.length_take_le 8 _
  omega

private theorem splitSpqrPrev_bounds :
    ∀ (fuel : ℕ) (bs : CryptoVerification.E2E.Bytes),
      (splitSpqrPrev fuel bs).1.length ≤ fuel ∧ (splitSpqrPrev fuel bs).2.length ≤ 35
  | 0, bs => ⟨by simp [splitSpqrPrev], List.length_take_le 35 bs⟩
  | fuel + 1, bs => by
      simp only [splitSpqrPrev]
      split_ifs with hlt
      · exact ⟨by simp, by dsimp only; omega⟩
      · obtain ⟨ih1, ih2⟩ := splitSpqrPrev_bounds fuel (bs.drop 36)
        exact ⟨by simp; omega, ih2⟩

private theorem encode_spqrDirToV_len_le (d : EpochDirectionPB) :
    (BitCodec.encode (spqrDirToV d)).length ≤ 637100 := by
  unfold spqrDirToV
  obtain ⟨h1, h2⟩ := splitSpqrPrev_bounds 2201 d.prev
  have hent : ∀ e : SpqrPrevEntryV, (BitCodec.encode e).length = 288 := fun ⟨i, k⟩ => by
    rw [encode_prod_len, encode_bitvec_len, encode_bitvec_len]
  have hlist := encode_list_len_eq 288 hent (splitSpqrPrev 2201 d.prev).1
  have hnext : (d.next.take 64).length ≤ 64 := List.length_take_le 64 d.next
  rcases hsp : splitSpqrPrev 2201 d.prev with ⟨entries, tail⟩
  rw [hsp] at h1 h2 hlist
  dsimp only at h1 h2 hlist ⊢
  rw [encode_prod_len, encode_prod_len, encode_prod_len]
  dsimp only
  rw [encode_bitvec_len, encode_bv8_list_len, hlist, encode_bv8_list_len]
  omega

private theorem encode_spqrChainToV_len_le (c : ChainPB) :
    (BitCodec.encode (spqrChainToV c)).length ≤ 5100000 := by
  unfold spqrChainToV
  set links := (c.links.take 4).map fun lk => (lk.send.map spqrDirToV, lk.recv.map spqrDirToV)
  have hlinkLen : links.length ≤ 4 := by
    simp only [links, List.length_map]; exact List.length_take_le 4 c.links
  have hlinkElem : ∀ x ∈ links, (BitCodec.encode x).length ≤ 1274202 := by
    intro x hx
    simp only [links, List.mem_map] at hx
    obtain ⟨lk, -, rfl⟩ := hx
    rw [encode_prod_len]
    dsimp only
    have hs : (BitCodec.encode (lk.send.map spqrDirToV)).length ≤ 1 + 637100 := by
      refine encode_option_len_le _ 637100 fun v hv => ?_
      rcases hsend : lk.send with _ | d
      · simp [hsend] at hv
      · simp [hsend] at hv
        subst hv; exact encode_spqrDirToV_len_le d
    have hr : (BitCodec.encode (lk.recv.map spqrDirToV)).length ≤ 1 + 637100 := by
      refine encode_option_len_le _ 637100 fun v hv => ?_
      rcases hrecv : lk.recv with _ | d
      · simp [hrecv] at hv
      · simp [hrecv] at hv
        subst hv; exact encode_spqrDirToV_len_le d
    omega
  have hlinksBits := encode_list_len_le 1274202 links hlinkElem
  have hnr : (c.nextRoot.take 64).length ≤ 64 := List.length_take_le 64 c.nextRoot
  have hpar : (BitCodec.encode (c.params.map spqrParamsToV)).length ≤ 65 := by
    refine encode_option_len_le _ 64 fun p hp => ?_
    rw [encode_prod_len, encode_bitvec_len, encode_bitvec_len]
  dsimp only
  rw [encode_prod_len, encode_prod_len, encode_prod_len, encode_prod_len, encode_prod_len]
  dsimp only
  rw [encode_bitvec_len, encode_bitvec_len, encode_bv8_list_len, encode_bitvec_len]
  omega

/-- **All `SessOp` constructors of `sessPrimImpl` satisfy `ShortAnsAt (sessPrimSpec ℓ Pt)
(sessPrimAnsBudget ℓ)`** whenever every group point encodes in `≤ 512` bits. -/
theorem sessPrimImpl_shortAnsAt (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → CryptoVerification.E2E.Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) :
    AnswersFitAt (sessPrimAnsBudget ℓ)
      (sessPrimImpl ℓ Pt C K Dh encPt encT decT lam) := by
  rintro ⟨o, x⟩ a ha
  rw [shortAnsAt_sessPrimSigma_iff]
  rcases o with o | o | o | _ | _ | o | _
  · -- `.sym o`
    simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
    cases o with
    | sessionKeyPairGen =>
        dsimp only [SessOp.eval, symEval, sessPrimAnsBudget]
        rw [encode_prod_len, encode_publicKey_len, encode_bitvec_len]; decide
    | sessionRootCreateChain =>
        dsimp only [SessOp.eval, sessPrimAnsBudget]
        refine (encode_option_len_le _ 512 fun p _ => ?_).trans (by decide)
        rw [encode_prod_len, encode_bitvec_len, encode_bitvec_len]
    | chainStep =>
        dsimp only [SessOp.eval, sessPrimAnsBudget]
        refine (encode_option_len_le _ 544 fun p _ => ?_).trans (by decide)
        rw [encode_prod_len, encode_prod_len, encode_bitvec_len, encode_bitvec_len, encode_bitvec_len]
    | deriveMsgKeys =>
        dsimp only [SessOp.eval, symEval, sessPrimAnsBudget]
        rw [encode_prod_len, encode_prod_len, encode_prod_len,
          encode_bitvec_len, encode_bitvec_len, encode_bitvec_len, encode_bitvec_len]; decide
    | aes256CbcEnc =>
        obtain ⟨k, iv, pt⟩ := x
        dsimp only [SessOp.eval, symEval, sessPrimAnsBudget]
        rw [encode_bv8_list_len]
        have htake := List.length_take_le (32 * (ℓ / 32 + 2)) (aesCbcEncrypt C.E k iv pt.toList)
        have hdiv : 32 * (ℓ / 32) ≤ ℓ := Nat.mul_div_le ℓ 32
        omega
    | aes256CbcDec =>
        dsimp only [SessOp.eval, sessPrimAnsBudget]
        refine (encode_option_len_le _ (8 * ℓ) fun p _ => ?_).trans (by omega)
        rw [encode_plain_len]
    | signalMsgEncode =>
        obtain ⟨⟨msgVer, rk, ctr, prevCtr⟩, ct, pqMsg, addr?, idS, idR, macKey⟩ := x
        dsimp only [SessOp.eval, symEval, sessPrimAnsBudget]
        rw [encode_bv8_list_len]
        have htake : ((SignalMessage.new C.F protoSignalCodec msgVer macKey addr? rk ctr prevCtr ct
            idS idR pqMsg).serialized.take (32 * (2 * (ℓ / 32) + 24))).length ≤
            (SignalMessage.new C.F protoSignalCodec msgVer macKey addr? rk ctr prevCtr ct
              idS idR pqMsg).serialized.length := by simp [List.length_take]
        have hnew := signalMessageNew_serialized_len_le C.F msgVer macKey addr? rk ctr prevCtr ct
          idS idR pqMsg
        have haddr : 9 * (addr?.getD []).length ≤ (BitCodec.encode addr?).length := by
          rcases addr? with _ | ad
          · simp [BitCodec.encode]
          · simp [encode_option_some_len, encode_bv8_list_len]; omega
        have hqLen : 9 * ct.length + 9 * pqMsg.length + 9 * (addr?.getD []).length ≤
            (BitCodec.encode (⟨.sym .signalMsgEncode,
              ((msgVer, rk, ctr, prevCtr), ct, pqMsg, addr?, idS, idR, macKey)⟩ :
              SessPrimQuery ℓ Pt)).length := by
          change _ ≤ (BitCodec.encode (SessOp.sym .signalMsgEncode) ++
            BitCodec.encode ((msgVer, rk, ctr, prevCtr), ct, pqMsg, addr?, idS, idR, macKey)).length
          rw [List.length_append]
          simp only [encode_prod_len, encode_bv8_list_len]
          omega
        omega
    | signalMsgVerifyMac =>
        dsimp only [SessOp.eval, sessPrimAnsBudget]
        rw [encode_bool_len]; decide
    | hmacSha256Op w =>
        dsimp only [SessOp.eval, sessPrimAnsBudget]
        rw [encode_bitvec_len]; decide
    | aes256EncBlock =>
        dsimp only [SessOp.eval, sessPrimAnsBudget]
        rw [encode_bitvec_len]; decide
    | aes256DecBlock =>
        dsimp only [SessOp.eval, sessPrimAnsBudget]
        rw [encode_bitvec_len]; decide
  · -- `.grp o`
    simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
    cases o with
    | ptBase => dsimp only [SessOp.eval, grpEval, sessPrimAnsBudget]; exact (hPt _).trans (by decide)
    | ptLam => dsimp only [SessOp.eval, grpEval, sessPrimAnsBudget]; exact (hPt _).trans (by decide)
    | ptDh => dsimp only [SessOp.eval, grpEval, sessPrimAnsBudget]; exact (hPt _).trans (by decide)
    | ptIsZero => dsimp only [SessOp.eval, grpEval, sessPrimAnsBudget]; rw [encode_bool_len]; decide
    | ptEq => dsimp only [SessOp.eval, grpEval, sessPrimAnsBudget]; rw [encode_bool_len]; decide
    | ptEncBytes =>
        dsimp only [SessOp.eval, grpEval, sessPrimAnsBudget]
        rw [encode_bv8_list_len]
        have := List.length_take_le 32 (encPt x); omega
    | extractPrfTag => dsimp only [SessOp.eval, grpEval, sessPrimAnsBudget]; rw [encode_bitvec_len]; decide
    | rootExpandPrg =>
        dsimp only [SessOp.eval, grpEval, sessPrimAnsBudget]
        rw [encode_prod_len, encode_bitvec_len, encode_bitvec_len]; decide
  · -- `.spqr o`
    simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
    cases o with
    | spqrV1InitOp =>
        dsimp only [SessOp.eval, spqrEval, sessPrimAnsBudget]
        rw [encode_bv8_list_len]
        have := List.length_take_le 512 (spqrV1Init C.F K (if x.1 then .a2b else .b2a) x.2)
        omega
    | spqrNegotiateInit =>
        dsimp only [SessOp.eval, spqrEval, sessPrimAnsBudget]
        rw [encode_prod_len, encode_bool_len]
        have hopt : (BitCodec.encode (spqrNegotiateInitEval C.F K x.1 x.2.1 x.2.2).2).length ≤
            432004 := by
          unfold spqrNegotiateInitEval
          split
          · simp [BitCodec.encode]
          · split
            · simp [BitCodec.encode]
            · split
              · simp [BitCodec.encode]
              · rename_i pb? _
                dsimp only
                rw [encode_option_some_len]
                refine (Nat.add_le_add_left
                  (encode_option_len_le _ 432001 fun bs hbs => ?_) 1).trans (by decide)
                rcases pb? with _ | pb
                · cases hbs
                · cases hbs
                  dsimp only
                  rw [encode_bv8_list_len]
                  have := List.length_take_le 48000 (V1State.encodeRaw pb); omega
        exact (Nat.add_le_add_left hopt 1).trans (by decide)
    | spqrBraidSend =>
        dsimp only [SessOp.eval, spqrEval, sessPrimAnsBudget]
        rw [encode_prod_len, encode_bool_len]
        have hopt : (BitCodec.encode (spqrBraidSendEval C.F K x.1 x.2).2).length ≤ 577000 := by
          unfold spqrBraidSendEval
          split
          · simp [BitCodec.encode]
          · split
            · simp [BitCodec.encode]
            · simp [BitCodec.encode]
            · split
              · simp [BitCodec.encode]
              · simp [BitCodec.encode]
              · rename_i sOut _ _
                dsimp only
                rw [encode_option_some_len, encode_prod_len, encode_prod_len, encode_prod_len]
                dsimp only
                rw [encode_bv8_list_len, encode_bitvec_len, encode_bv8_list_len]
                have hv1 := List.length_take_le 64000 (V1State.encodeRaw sOut.state.into_pb)
                have hsuf : (spqrMsgPayloadSuffix sOut.msg).length ≤ 64 := by
                  unfold spqrMsgPayloadSuffix; exact List.length_take_le 64 _
                have hep : (BitCodec.encode (sOut.key.map fun es =>
                    (es.epoch, bytesToKey32 es.secret))).length ≤ 321 := by
                  refine encode_option_len_le _ 320 fun p _ => ?_
                  rw [encode_prod_len, encode_bitvec_len, encode_bitvec_len]
                omega
        omega
    | spqrBraidRecv =>
        dsimp only [SessOp.eval, spqrEval, sessPrimAnsBudget]
        rw [encode_prod_len, encode_prod_len, encode_bool_len, encode_bool_len]
        have hopt : (BitCodec.encode (spqrBraidRecvEval C.F K x.1 x.2.1 x.2.2).2.2).length ≤
            577000 := by
          unfold spqrBraidRecvEval
          split
          · simp [BitCodec.encode]
          · split
            · simp [BitCodec.encode]
            · split
              · simp [BitCodec.encode]
              · simp [BitCodec.encode]
              · split
                · simp [BitCodec.encode]
                · simp [BitCodec.encode]
                · rename_i rOut _
                  dsimp only
                  rw [encode_option_some_len, encode_prod_len]
                  dsimp only
                  rw [encode_bv8_list_len]
                  have hv1 := List.length_take_le 64000 (V1State.encodeRaw rOut.state.into_pb)
                  have hep : (BitCodec.encode (rOut.key.map fun es =>
                      (es.epoch, bytesToKey32 es.secret))).length ≤ 321 := by
                    refine encode_option_len_le _ 320 fun p _ => ?_
                    rw [encode_prod_len, encode_bitvec_len, encode_bitvec_len]
                  omega
        exact (Nat.add_le_add_left (Nat.add_le_add_left hopt 1) 1).trans (by decide)
    | spqrChainFromVn =>
        dsimp only [SessOp.eval, spqrEval, spqrChainFromVnEval, sessPrimAnsBudget]
        split
        · rw [encode_option_some_len]
          have := encode_spqrChainToV_len_le ‹Chain›.intoPb
          omega
        · change 1 ≤ 2 ^ 23; decide
    | spqrChainAddEpoch =>
        dsimp only [SessOp.eval, spqrEval, spqrChainAddEpochEval, sessPrimAnsBudget]
        rw [encode_prod_len, encode_bool_len]
        split
        · simp [BitCodec.encode]
        · split
          · simp [BitCodec.encode]
          · dsimp only
            rw [encode_option_some_len]
            have := encode_spqrChainToV_len_le ‹Chain›.intoPb
            omega
    | spqrChainNextKey =>
        dsimp only [SessOp.eval, spqrEval, spqrChainNextKeyEval, sessPrimAnsBudget]
        rcases CryptoVerification.LibsignalSpqrV1.ChainEpochDirection.nextKeyInternal
            (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith C.F) x.1 x.2 with
            _ | ⟨next', _, idx, mkBytes⟩
        · dsimp only
          rw [encode_prod_len, encode_bool_len, encode_option_none_len]; decide
        · dsimp only
          rw [encode_prod_len, encode_bool_len, encode_option_some_len, encode_prod_len,
            encode_prod_len]
          dsimp only
          rw [encode_bv8_list_len, encode_bitvec_len, encode_bitvec_len]
          have := List.length_take_le 32 next'
          omega
    | kem768FromSeed =>
        dsimp only [SessOp.eval, spqrEval, sessPrimAnsBudget]
        rw [encode_prod_len, encode_prod_len, encode_bv8_list_len, encode_bv8_list_len,
          encode_bv8_list_len]
        simp only [List.Vector.toList_length]; decide
    | kem768Encaps1 =>
        dsimp only [SessOp.eval, spqrEval, sessPrimAnsBudget]
        refine (encode_option_len_le _ 27618 fun v hv => ?_).trans (by decide)
        rcases henc : K.encaps1 x.1 (keyToBytesVec32 x.2) with _ | ⟨ct1, es, ss⟩
        · simp [henc] at hv
        · simp [henc] at hv
          subst hv
          rw [encode_prod_len, encode_prod_len]
          dsimp only
          rw [encode_bv8_list_len, encode_bv8_list_len, encode_bitvec_len]
          simp only [List.Vector.toList_length]; decide
    | kem768Encaps2 =>
        dsimp only [SessOp.eval, spqrEval, sessPrimAnsBudget]
        refine (encode_option_len_le _ 1153 fun v hv => ?_).trans (by decide)
        split_ifs at hv
        simp only [Option.some.injEq] at hv
        subst hv
        rw [encode_bv8_list_len, List.Vector.toList_length]
    | kem768Decaps =>
        dsimp only [SessOp.eval, spqrEval, sessPrimAnsBudget]
        refine (encode_option_len_le _ 256 fun v _ => ?_).trans (by decide)
        rw [encode_bitvec_len]
    | kem768ValidPk =>
        dsimp only [SessOp.eval, spqrEval, sessPrimAnsBudget]
        rw [encode_bool_len]; decide
  · -- `.ptEnc`
    simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
    dsimp only [SessOp.eval, sessPrimAnsBudget]
    rw [encode_publicKey_len]; decide
  · -- `.ptDec`
    simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
    dsimp only [SessOp.eval, sessPrimAnsBudget]
    exact (encode_option_len_le _ 512 fun p _ => hPt p).trans (by decide)
  · -- `.curve o`
    simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
    dsimp only [SessOp.eval, sessPrimAnsBudget]
    rw [encode_bool_len]; decide
  · -- `.samplePt`
    dsimp only [sessPrimAnsBudget]
    exact (hPt a).trans (by decide)

/-- Combined `MPrimGA ℓ Pt` oracle (`primImpl P + sessPrimImpl ...`) satisfies
`AnswersFitAt (mprimAnsBudget ℓ)`. -/
theorem mprim_shortAnsAt (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) :
    AnswersFitAt (mprimAnsBudget ℓ)
      (primImpl MP.P +
        sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam) :=
  answersFitAt_sum (primImpl_shortAnsAt hP hSpqr)
    (sessPrimImpl_shortAnsAt ℓ Pt hPt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT
      MP.sP.decT MP.sP.lam)

/-! ### 3.1 Tight Per-Op `MPrimGA` Answer Budgets (`mprimTightBudget`) & Per-Op `< 1024` Lemmas -/

/-- Tight per-op answer-bit budget on `PrimQuery` (`primSpec`), refining `primAnsBudget` on
fixed-size handshake primitives (`1024`), ML-KEM keygen/encaps (`2 ^ 16`), and keeping `.pow8` at
`2 ^ 17` (paired with `wordBaseDesCode` in `CompQuerySer` and `primImpl_pow8_lt_1024` below). -/
@[expose] def primTightAnsBudget : PrimQuery → ℕ
  | .kemKeyGen _ | .kemEncaps _ _ => 2 ^ 16
  | .pow8 _ => 2 ^ 17
  | .spqrInitSend k r => primAnsBudget (.spqrInitSend k r)
  | .spqrInitRecv k m => primAnsBudget (.spqrInitRecv k m)
  | .aeadEnc mk ad pt => primAnsBudget (.aeadEnc mk ad pt)
  | .aeadDec mk ad ct => primAnsBudget (.aeadDec mk ad ct)
  | _ => 1024

/-- Tight per-op answer-bit budget on `SessPrimQuery ℓ Pt` (`sessPrimSpec ℓ Pt`) with zero
`|encode q|` dependence:
* `.aes256CbcEnc` / `.aes256CbcDec`: `9 * ℓ + 1024`;
* `.signalMsgEncode`: `18 * ℓ + 8192`;
* `.spqrNegotiateInit` / `.spqrBraidSend` / `.spqrBraidRecv`: `2 ^ 20`;
* `.spqrChainFromVn`: `2048` (`Chain.new` has `≤ 1` link with `prev = []`);
* `.spqrChainAddEpoch`: `6000000` (`≤ 2 ^ 23`);
* `.spqrV1InitOp` / `.kem768FromSeed` / `.kem768Encaps1` / `.kem768Encaps2`: `2 ^ 16`;
* all 20 remaining fixed-size `SessOp`s: `1024`. -/
@[expose] def sessPrimTightAnsBudget (ℓ : ℕ) {Pt : Type} (q : SessPrimQuery ℓ Pt) : ℕ :=
  match q.1 with
  | .sym .aes256CbcEnc | .sym .aes256CbcDec => 9 * ℓ + 1024
  | .sym .signalMsgEncode => 18 * ℓ + 8192
  | .spqr .spqrNegotiateInit | .spqr .spqrBraidSend | .spqr .spqrBraidRecv => 2 ^ 20
  | .spqr .spqrChainFromVn => 2048
  | .spqr .spqrChainAddEpoch => 6000000
  | .spqr .spqrV1InitOp | .spqr .kem768FromSeed
  | .spqr .kem768Encaps1 | .spqr .kem768Encaps2 => 2 ^ 16
  | _ => 1024

/-- Combined tight per-op answer-bit budget on `MPrimGA ℓ Pt`. -/
@[expose] def mprimTightBudget (ℓ : ℕ) {Pt : Type} : (MPrimGA ℓ Pt).Domain → ℕ :=
  ansBudgetSum primTightAnsBudget (sessPrimTightAnsBudget ℓ)

/-- Every `SessPrimQuery` tight cap is bounded by Session's per-op answer cap (`18 * ℓ + 2 ^ 14` on
`.aes256CbcEnc`/`.aes256CbcDec`/`.signalMsgEncode`, `2 ^ 23` on `.spqr`, and `1024` on all other
`SessOp`s). -/
theorem sessPrimTightAnsBudget_le_sessionCap (ℓ : ℕ) {Pt : Type} (q : SessPrimQuery ℓ Pt) :
    sessPrimTightAnsBudget ℓ q ≤
      match q.1 with
      | .sym .aes256CbcEnc | .sym .aes256CbcDec | .sym .signalMsgEncode => 18 * ℓ + 2 ^ 14
      | .spqr _ => 2 ^ 23
      | _ => 1024 := by
  rcases q with ⟨o, _⟩
  rcases o with os | og | osp | _ | _ | oc | _
  · cases os <;> simp only [sessPrimTightAnsBudget] <;> omega
  · cases og <;> simp only [sessPrimTightAnsBudget] <;> omega
  · cases osp <;> simp only [sessPrimTightAnsBudget] <;> omega
  · simp [sessPrimTightAnsBudget]
  · simp [sessPrimTightAnsBudget]
  · cases oc <;> simp [sessPrimTightAnsBudget]
  · simp [sessPrimTightAnsBudget]

/-- Honest `.pow8` output is `32` bytes (`289` `BitCodec` bits), strictly `< 1024` (and `≤ 2 ^ 17`). -/
theorem primImpl_pow8_encode_len {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (pk : SignalPqxdh.Bytes) :
    (BitCodec.encode (P.pow8 pk)).length = 289 ∧
      (BitCodec.encode (P.pow8 pk)).length < 1024 := by
  rw [encode_bytes_len, hP.pow8_len]
  decide

/-- Honest `.spqrChainFromVn` output (`Chain.new` with `1` link and `prev = []`) encodes in
`≤ 2029 ≤ 2048` bits. -/
theorem spqrChainFromVnEval_encode_len_le (F : ShaCompress)
    (vn : SpqrVnV) :
    (BitCodec.encode (spqrChainFromVnEval F vn)).length ≤ 2048 := by
  unfold spqrChainFromVnEval chainFromVersionNegotiation
  rcases Direction.fromI32? (spqrVnOfV vn).direction with _ | dir
  · simp [Bind.bind, Except.bind, BitCodec.encode]
  · simp only [Bind.bind, Except.bind]
    rcases (spqrVnOfV vn).chainParams with _ | params
    · simp [BitCodec.encode]
    · dsimp only
      rcases hnew : Chain.new (spqrHkdfWith F) (spqrVnOfV vn).authKey dir params with _ | ch0
      · simp [BitCodec.encode]
      · dsimp only
        rw [encode_option_some_len]
        have hch0 : ch0.intoPb.links.length = 1 ∧
            ∀ lk ∈ ch0.intoPb.links,
              (∀ d, lk.send = some d → d.prev = []) ∧
              (∀ d, lk.recv = some d → d.prev = []) := by
          unfold Chain.new at hnew
          simp only [Except.ok.injEq] at hnew
          subst hnew
          simp [Chain.intoPb, Chain.cedForDirection, ChainEpochDirection.new,
            ChainEpochDirection.intoPb, KeyHistory.new]
        have hdir : ∀ (d? : Option EpochDirectionPB),
            (∀ d, d? = some d → d.prev = []) →
            (BitCodec.encode (d?.map spqrDirToV)).length ≤ 612 := fun d? hd => by
          rcases d? with _ | d
          · simp [BitCodec.encode]
          · dsimp only [Option.map]
            rw [encode_option_some_len]
            unfold spqrDirToV
            rw [hd d rfl]
            have hsp : splitSpqrPrev 2201 ([] : CryptoVerification.E2E.Bytes) = ([], []) := rfl
            rw [hsp]
            dsimp only
            rw [encode_prod_len, encode_prod_len, encode_prod_len]
            dsimp only
            have hn : (d.next.take 64).length ≤ 64 := List.length_take_le 64 d.next
            rw [encode_bitvec_len, encode_bv8_list_len, encode_bv8_list_len]
            change 1 + (32 + ((9 * (d.next.take 64).length + 1) + (1 + 1))) ≤ 612
            omega
        unfold spqrChainToV
        set links := (ch0.intoPb.links.take 4).map fun lk =>
          (lk.send.map spqrDirToV, lk.recv.map spqrDirToV)
        have hlinkLen : links.length ≤ 1 := by
          simp [links, List.length_take, hch0.1]
        have hlinkElem : ∀ x ∈ links, (BitCodec.encode x).length ≤ 1224 := by
          intro x hx
          simp only [links, List.mem_map] at hx
          obtain ⟨lk, hmem, rfl⟩ := hx
          have hmem0 : lk ∈ ch0.intoPb.links := List.mem_of_mem_take hmem
          obtain ⟨hs0, hr0⟩ := hch0.2 lk hmem0
          rw [encode_prod_len]
          dsimp only
          have hs := hdir lk.send hs0
          have hr := hdir lk.recv hr0
          omega
        have hlinksBits := encode_list_len_le 1224 links hlinkElem
        have hnr : (ch0.intoPb.nextRoot.take 64).length ≤ 64 :=
          List.length_take_le 64 ch0.intoPb.nextRoot
        have hpar : (BitCodec.encode (ch0.intoPb.params.map spqrParamsToV)).length ≤ 65 := by
          refine encode_option_len_le _ 64 fun p _ => ?_
          rw [encode_prod_len, encode_bitvec_len, encode_bitvec_len]
        dsimp only
        rw [encode_prod_len, encode_prod_len, encode_prod_len, encode_prod_len, encode_prod_len]
        dsimp only
        rw [encode_bitvec_len, encode_bitvec_len, encode_bv8_list_len, encode_bitvec_len]
        omega

/-- Honest `.spqrChainAddEpoch` output encodes in `≤ 5,100,002 ≤ 6,000,000` bits. -/
theorem spqrChainAddEpochEval_encode_len_le (F : ShaCompress)
    (ch : SpqrChainV) (ep : BitVec 64) (sec : BitVec 256) :
    (BitCodec.encode (spqrChainAddEpochEval F ch ep sec)).length ≤ 6000000 := by
  unfold spqrChainAddEpochEval
  rw [encode_prod_len, encode_bool_len]
  split
  · simp [BitCodec.encode]
  · split
    · simp [BitCodec.encode]
    · dsimp only
      rw [encode_option_some_len]
      have := encode_spqrChainToV_len_le ‹Chain›.intoPb
      omega

/-- **Strict `< 1024`-bit honest-output bound on every `1024`-bucket `PrimQuery` op** (plus `.pow8`). -/
theorem primImpl_fixed_lt_1024 {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (q : PrimQuery) (hq : primTightAnsBudget q = 1024) (a : primSpec.Range q)
    (ha : a ∈ support (primImpl P q)) :
    (BitCodec.encode (⟨q, a⟩ : Σ q' : primSpec.Domain, primSpec.Range q')).length <
      (BitCodec.encode q).length + 1024 := by
  have hiff : ∀ b,
      (BitCodec.encode (⟨q, a⟩ : Σ q' : primSpec.Domain, primSpec.Range q')).length ≤
        (BitCodec.encode q).length + b ↔
      ShortAnsAt primSpec (fun _ => b) q a := fun _ => Iff.rfl
  suffices h1023 : ShortAnsAt primSpec (fun _ => 1023) q a by
    have := (hiff 1023).2 h1023; omega
  rw [shortAnsAt_sigmaCodec_iff]
  cases q with
  | x25519 sk pk =>
      simp only [primImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      change (BitCodec.encode (P.x25519 sk pk)).length ≤ 1023
      rw [encode_bytes_len, hP.x25519_len]; decide
  | x25519Base sk =>
      simp only [primImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      change (BitCodec.encode (P.x25519Base sk)).length ≤ 1023
      rw [encode_bytes_len, hP.x25519Base_len]; decide
  | isCanonical pk =>
      simp only [primImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      change (BitCodec.encode (P.isCanonical pk)).length ≤ 1023
      rw [encode_bool_len]; decide
  | pow8 _ => simp [primTightAnsBudget] at hq
  | sigPkGen sk =>
      simp only [primImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      change (BitCodec.encode (P.sigPkGen sk)).length ≤ 1023
      rw [encode_bytes_len, hP.sigPkGen_eq_x25519Base, hP.x25519Base_len]; decide
  | sigSign sk m r =>
      simp only [primImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      change (BitCodec.encode (P.sigSign sk m r)).length ≤ 1023
      rw [encode_bytes_len, sigSign_byte_len hP]; decide
  | sigVerify pk m sg =>
      simp only [primImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      change (BitCodec.encode (P.sigVerify pk m sg)).length ≤ 1023
      rw [encode_bool_len]; decide
  | kemKeyGen _ => simp [primTightAnsBudget] at hq
  | kemEncaps _ _ => simp [primTightAnsBudget] at hq
  | kemDecaps sk ct =>
      simp only [primImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      change (BitCodec.encode (P.kemDecaps sk ct)).length ≤ 1023
      rcases heq : P.kemDecaps sk ct with _ | ss
      · change 1 ≤ 1023; decide
      · have hk := hP.kemDecaps_len sk ct ss heq
        rw [encode_option_some_len, encode_bytes_len, hk]; decide
  | hkdfDerive96 ikm =>
      simp only [primImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      change (BitCodec.encode (P.hkdfDerive96 ikm)).length ≤ 1023
      rw [encode_drKey_len_of_32 (hkdfDerive96_byte_lens hP ikm)]; decide
  | rootCreateChain rk dh =>
      simp only [primImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      change (BitCodec.encode (P.rootCreateChain rk dh)).length ≤ 1023
      have hr := rootCreateChain_byte_lens hP rk dh
      rw [encode_prod_len, encode_bytes_len, encode_bytes_len, hr.1, hr.2]; decide
  | chainKdfSeed ck =>
      simp only [primImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      change (BitCodec.encode (P.chainKdfSeed ck)).length ≤ 1023
      rw [encode_bytes_len, (chainKdf_byte_lens hP ck).1]; decide
  | chainKdfNext ck =>
      simp only [primImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      change (BitCodec.encode (P.chainKdfNext ck)).length ≤ 1023
      rw [encode_bytes_len, (chainKdf_byte_lens hP ck).2]; decide
  | deriveMsgKeys m s =>
      simp only [primImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      change (BitCodec.encode (P.deriveMsgKeys m s)).length ≤ 1023
      have hd := deriveMsgKeys_byte_lens hP m s
      exact (encode_msgKeys_len_le ⟨hd.1.le, hd.2.1.le, hd.2.2⟩).trans (by decide)
  | spqrInitSend k r =>
      exfalso
      have : 2 ^ 18 ≤ primTightAnsBudget (.spqrInitSend k r) := by
        simp [primTightAnsBudget, primAnsBudget]
      omega
  | spqrInitRecv k m =>
      exfalso
      have : 2 ^ 18 ≤ primTightAnsBudget (.spqrInitRecv k m) := by
        simp [primTightAnsBudget, primAnsBudget]
      omega
  | aeadEnc mk ad pt =>
      exfalso
      have : 2 ^ 18 ≤ primTightAnsBudget (.aeadEnc mk ad pt) := by
        simp [primTightAnsBudget, primAnsBudget]
      omega
  | aeadDec mk ad ct =>
      exfalso
      have : 2 ^ 18 ≤ primTightAnsBudget (.aeadDec mk ad ct) := by
        simp [primTightAnsBudget, primAnsBudget]
      omega

/-- **Strict `< 1024`-bit honest-output bound on every `1024`-bucket `SessOp`** whenever every group
point encodes in `≤ 512` bits. -/
theorem sessPrimImpl_fixed_lt_1024 (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → CryptoVerification.E2E.Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt)
    (q : SessPrimQuery ℓ Pt) (hq : sessPrimTightAnsBudget ℓ q = 1024)
    (a : (sessPrimSpec ℓ Pt).Range q)
    (ha : a ∈ support (sessPrimImpl ℓ Pt C K Dh encPt encT decT lam q)) :
    (BitCodec.encode (⟨q, a⟩ : Σ q' : (sessPrimSpec ℓ Pt).Domain, (sessPrimSpec ℓ Pt).Range q')).length <
      (BitCodec.encode q).length + 1024 := by
  have h1023 : ShortAnsAt (sessPrimSpec ℓ Pt) (fun _ => 1023) q a := by
    rcases q with ⟨o, x⟩
    rw [shortAnsAt_sessPrimSigma_iff]
    rcases o with os | og | osp | _ | _ | oc | _
    · simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      cases os with
      | sessionKeyPairGen =>
          dsimp only [SessOp.eval, symEval]
          rw [encode_prod_len, encode_publicKey_len, encode_bitvec_len]; decide
      | sessionRootCreateChain =>
          dsimp only [SessOp.eval]
          refine (encode_option_len_le _ 512 fun p _ => ?_).trans (by decide)
          rw [encode_prod_len, encode_bitvec_len, encode_bitvec_len]
      | chainStep =>
          dsimp only [SessOp.eval]
          refine (encode_option_len_le _ 544 fun p _ => ?_).trans (by decide)
          rw [encode_prod_len, encode_prod_len, encode_bitvec_len, encode_bitvec_len,
            encode_bitvec_len]
      | deriveMsgKeys =>
          dsimp only [SessOp.eval, symEval]
          rw [encode_prod_len, encode_prod_len, encode_prod_len,
            encode_bitvec_len, encode_bitvec_len, encode_bitvec_len, encode_bitvec_len]; decide
      | aes256CbcEnc =>
          have hℓ0 : ℓ = 0 := by simp only [sessPrimTightAnsBudget] at hq; omega
          subst hℓ0
          obtain ⟨k, iv, pt⟩ := x
          dsimp only [SessOp.eval, symEval]
          rw [encode_bv8_list_len]
          have := List.length_take_le (32 * (0 / 32 + 2)) (aesCbcEncrypt C.E k iv pt.toList)
          omega
      | aes256CbcDec =>
          have hℓ0 : ℓ = 0 := by simp only [sessPrimTightAnsBudget] at hq; omega
          subst hℓ0
          dsimp only [SessOp.eval]
          refine (encode_option_len_le _ 0 fun p _ => ?_).trans (by decide)
          rw [encode_plain_len]
      | signalMsgEncode => exfalso; simp [sessPrimTightAnsBudget] at hq
      | signalMsgVerifyMac => dsimp only [SessOp.eval]; rw [encode_bool_len]; decide
      | hmacSha256Op w => dsimp only [SessOp.eval]; rw [encode_bitvec_len]; decide
      | aes256EncBlock => dsimp only [SessOp.eval]; rw [encode_bitvec_len]; decide
      | aes256DecBlock => dsimp only [SessOp.eval]; rw [encode_bitvec_len]; decide
    · simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      cases og with
      | ptBase => dsimp only [SessOp.eval, grpEval]; exact (hPt _).trans (by decide)
      | ptLam => dsimp only [SessOp.eval, grpEval]; exact (hPt _).trans (by decide)
      | ptDh => dsimp only [SessOp.eval, grpEval]; exact (hPt _).trans (by decide)
      | ptIsZero => dsimp only [SessOp.eval, grpEval]; rw [encode_bool_len]; decide
      | ptEq => dsimp only [SessOp.eval, grpEval]; rw [encode_bool_len]; decide
      | ptEncBytes =>
          dsimp only [SessOp.eval, grpEval]
          rw [encode_bv8_list_len]
          have := List.length_take_le 32 (encPt x); omega
      | extractPrfTag => dsimp only [SessOp.eval, grpEval]; rw [encode_bitvec_len]; decide
      | rootExpandPrg =>
          dsimp only [SessOp.eval, grpEval]
          rw [encode_prod_len, encode_bitvec_len, encode_bitvec_len]; decide
    · simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      cases osp with
      | spqrV1InitOp | spqrNegotiateInit | spqrBraidSend | spqrBraidRecv
      | spqrChainFromVn | spqrChainAddEpoch
      | kem768FromSeed | kem768Encaps1 | kem768Encaps2 =>
          exfalso; simp [sessPrimTightAnsBudget] at hq
      | spqrChainNextKey =>
          dsimp only [SessOp.eval, spqrEval, spqrChainNextKeyEval]
          rcases ChainEpochDirection.nextKeyInternal (spqrHkdfWith C.F) x.1 x.2 with
              _ | ⟨next', _, idx, mkBytes⟩
          · dsimp only
            rw [encode_prod_len, encode_bool_len, encode_option_none_len]; decide
          · dsimp only
            rw [encode_prod_len, encode_bool_len, encode_option_some_len, encode_prod_len,
              encode_prod_len]
            dsimp only
            rw [encode_bv8_list_len, encode_bitvec_len, encode_bitvec_len]
            have := List.length_take_le 32 next'
            omega
      | kem768Decaps =>
          dsimp only [SessOp.eval, spqrEval]
          refine (encode_option_len_le _ 256 fun v _ => ?_).trans (by decide)
          rw [encode_bitvec_len]
      | kem768ValidPk => dsimp only [SessOp.eval, spqrEval]; rw [encode_bool_len]; decide
    · simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      dsimp only [SessOp.eval]; rw [encode_publicKey_len]; decide
    · simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      dsimp only [SessOp.eval]; exact (encode_option_len_le _ 512 fun p _ => hPt p).trans (by decide)
    · simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      dsimp only [SessOp.eval]; rw [encode_bool_len]; decide
    · exact (hPt a).trans (by decide)
  unfold ShortAnsAt at h1023
  dsimp only at h1023
  omega

/-- **All 19 `PrimQuery` constructors of `primImpl P` satisfy `AnswersFitAt primTightAnsBudget`**. -/
theorem primImpl_tightShortAnsAt {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hSpqr : SpqrOutBounded P) :
    AnswersFitAt primTightAnsBudget (primImpl P) := by
  intro q a ha
  cases q with
  | kemKeyGen seed =>
      rw [shortAnsAt_sigmaCodec_iff]
      simp only [primImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      change (BitCodec.encode (P.kemKeyGen seed)).length ≤ 2 ^ 16
      have hk := hP.kemKeyGen_valid seed
      rw [encode_prod_len, encode_bytes_len, encode_bytes_len, hk.1, hk.2]
      dsimp only [kyberPkLen]; decide
  | kemEncaps pk r =>
      rw [shortAnsAt_sigmaCodec_iff]
      simp only [primImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
      change (BitCodec.encode (P.kemEncaps pk r)).length ≤ 2 ^ 16
      rcases heq : P.kemEncaps pk r with _ | ⟨ss, ct⟩
      · change 1 ≤ 2 ^ 16; decide
      · have hk := hP.kemEncaps_len pk r ss ct heq
        rw [encode_option_some_len, encode_prod_len]
        dsimp only
        rw [encode_bytes_len, encode_bytes_len, hk.1, hk.2]
        decide
  | pow8 _ | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ =>
      exact primImpl_shortAnsAt hP hSpqr _ a ha
  | x25519 _ _ | x25519Base _ | isCanonical _ | sigPkGen _ | sigSign _ _ _ | sigVerify _ _ _
  | kemDecaps _ _ | hkdfDerive96 _ | rootCreateChain _ _ | chainKdfSeed _ | chainKdfNext _
  | deriveMsgKeys _ _ =>
      have hlt := primImpl_fixed_lt_1024 hP _ rfl a ha
      unfold ShortAnsAt
      simp only [primTightAnsBudget]
      omega

/-- **All `SessOp` constructors of `sessPrimImpl` satisfy
`AnswersFitAt (sessPrimTightAnsBudget ℓ)`**. -/
theorem sessPrimImpl_tightShortAnsAt (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → CryptoVerification.E2E.Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) :
    AnswersFitAt (sessPrimTightAnsBudget ℓ)
      (sessPrimImpl ℓ Pt C K Dh encPt encT decT lam) := by
  rintro ⟨o, x⟩ a ha
  rcases o with os | og | osp | _ | _ | oc | _
  · cases os with
    | aes256CbcEnc =>
        rw [shortAnsAt_sessPrimSigma_iff]
        simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
        obtain ⟨k, iv, pt⟩ := x
        dsimp only [SessOp.eval, symEval, sessPrimTightAnsBudget]
        rw [encode_bv8_list_len]
        have htake := List.length_take_le (32 * (ℓ / 32 + 2)) (aesCbcEncrypt C.E k iv pt.toList)
        have hdiv : 32 * (ℓ / 32) ≤ ℓ := Nat.mul_div_le ℓ 32
        omega
    | aes256CbcDec =>
        rw [shortAnsAt_sessPrimSigma_iff]
        simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
        dsimp only [SessOp.eval, sessPrimTightAnsBudget]
        refine (encode_option_len_le _ (8 * ℓ) fun p _ => ?_).trans (by omega)
        rw [encode_plain_len]
    | signalMsgEncode =>
        rw [shortAnsAt_sessPrimSigma_iff]
        simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
        obtain ⟨⟨msgVer, rk, ctr, prevCtr⟩, ct, pqMsg, addr?, idS, idR, macKey⟩ := x
        dsimp only [SessOp.eval, symEval, sessPrimTightAnsBudget]
        rw [encode_bv8_list_len]
        have htake := List.length_take_le (32 * (2 * (ℓ / 32) + 24))
          (SignalMessage.new C.F protoSignalCodec msgVer macKey addr? rk ctr prevCtr ct
            idS idR pqMsg).serialized
        have hdiv : 32 * (ℓ / 32) ≤ ℓ := Nat.mul_div_le ℓ 32
        omega
    | sessionKeyPairGen | sessionRootCreateChain | chainStep | deriveMsgKeys
    | signalMsgVerifyMac | hmacSha256Op _ | aes256EncBlock | aes256DecBlock =>
        have hlt := sessPrimImpl_fixed_lt_1024 ℓ Pt hPt C K Dh encPt encT decT lam _ rfl a ha
        unfold ShortAnsAt
        simp only [sessPrimTightAnsBudget]
        omega
  · cases og <;> {
      have hlt := sessPrimImpl_fixed_lt_1024 ℓ Pt hPt C K Dh encPt encT decT lam _ rfl a ha
      unfold ShortAnsAt
      simp only [sessPrimTightAnsBudget]
      omega }
  · cases osp with
    | spqrV1InitOp =>
        rw [shortAnsAt_sessPrimSigma_iff]
        simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
        dsimp only [SessOp.eval, spqrEval, sessPrimTightAnsBudget]
        rw [encode_bv8_list_len]
        have := List.length_take_le 512 (spqrV1Init C.F K (if x.1 then .a2b else .b2a) x.2)
        omega
    | spqrNegotiateInit | spqrBraidSend | spqrBraidRecv =>
        exact sessPrimImpl_shortAnsAt ℓ Pt hPt C K Dh encPt encT decT lam _ a ha
    | spqrChainFromVn =>
        rw [shortAnsAt_sessPrimSigma_iff]
        simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
        exact spqrChainFromVnEval_encode_len_le C.F x
    | spqrChainAddEpoch =>
        rw [shortAnsAt_sessPrimSigma_iff]
        simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
        exact spqrChainAddEpochEval_encode_len_le C.F x.1 x.2.1 x.2.2
    | kem768FromSeed =>
        rw [shortAnsAt_sessPrimSigma_iff]
        simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
        dsimp only [SessOp.eval, spqrEval, sessPrimTightAnsBudget]
        rw [encode_prod_len, encode_prod_len, encode_bv8_list_len, encode_bv8_list_len,
          encode_bv8_list_len]
        simp only [List.Vector.toList_length]; decide
    | kem768Encaps1 =>
        rw [shortAnsAt_sessPrimSigma_iff]
        simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
        dsimp only [SessOp.eval, spqrEval, sessPrimTightAnsBudget]
        refine (encode_option_len_le _ 27618 fun v hv => ?_).trans (by decide)
        rcases henc : K.encaps1 x.1 (keyToBytesVec32 x.2) with _ | ⟨ct1, es, ss⟩
        · simp [henc] at hv
        · simp [henc] at hv
          subst hv
          rw [encode_prod_len, encode_prod_len]
          dsimp only
          rw [encode_bv8_list_len, encode_bv8_list_len, encode_bitvec_len]
          simp only [List.Vector.toList_length]; decide
    | kem768Encaps2 =>
        rw [shortAnsAt_sessPrimSigma_iff]
        simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
        dsimp only [SessOp.eval, spqrEval, sessPrimTightAnsBudget]
        refine (encode_option_len_le _ 1153 fun v hv => ?_).trans (by decide)
        split_ifs at hv
        simp only [Option.some.injEq] at hv
        subst hv
        rw [encode_bv8_list_len, List.Vector.toList_length]
    | spqrChainNextKey | kem768Decaps | kem768ValidPk =>
        have hlt := sessPrimImpl_fixed_lt_1024 ℓ Pt hPt C K Dh encPt encT decT lam _ rfl a ha
        unfold ShortAnsAt
        simp only [sessPrimTightAnsBudget]
        omega
  · have hlt := sessPrimImpl_fixed_lt_1024 ℓ Pt hPt C K Dh encPt encT decT lam _ rfl a ha
    unfold ShortAnsAt; simp only [sessPrimTightAnsBudget]; omega
  · have hlt := sessPrimImpl_fixed_lt_1024 ℓ Pt hPt C K Dh encPt encT decT lam _ rfl a ha
    unfold ShortAnsAt; simp only [sessPrimTightAnsBudget]; omega
  · cases oc <;> {
      have hlt := sessPrimImpl_fixed_lt_1024 ℓ Pt hPt C K Dh encPt encT decT lam _ rfl a ha
      unfold ShortAnsAt; simp only [sessPrimTightAnsBudget]; omega }
  · have hlt := sessPrimImpl_fixed_lt_1024 ℓ Pt hPt C K Dh encPt encT decT lam _ rfl a ha
    unfold ShortAnsAt; simp only [sessPrimTightAnsBudget]; omega

/-- Combined `MPrimGA ℓ Pt` oracle (`primImpl P + sessPrimImpl ...`) satisfies
`AnswersFitAt (mprimTightBudget ℓ)`. -/
theorem mprim_tightShortAnsAt (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) :
    AnswersFitAt (mprimTightBudget ℓ)
      (primImpl MP.P +
        sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam) :=
  answersFitAt_sum (primImpl_tightShortAnsAt hP hSpqr)
    (sessPrimImpl_tightShortAnsAt ℓ Pt hPt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT
      MP.sP.decT MP.sP.lam)

/-- **Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`) witnesses** for
`primImpl_pow8_encode_len` and `mprimTightBudget`: honest `.pow8` output (`289` bits) is strictly
`< 1024 ≤ primTightAnsBudget (.pow8 pk) = 2 ^ 17 < 2 ^ w`, and every `mprimTightBudget ℓ` cap at
`ℓ = 1024` fits well inside `2 ^ w` and `sessionIOBound ℓ 64 n`. -/
theorem mprimTightBudget_regimeA_B_witness (pk : SignalPqxdh.Bytes) :
    (289 < 1024 ∧ primTightAnsBudget (.pow8 pk) = 2 ^ 17) ∧
    (2 ^ 17 < 2 ^ 64 ∧ 18 * 1024 + 8192 ≤ sessionIOBound 1024 64 (2 ^ 20) ∧
      6000000 ≤ sessionIOBound 1024 64 (2 ^ 20)) ∧
    (2 ^ 17 < 2 ^ 192 ∧ 18 * 1024 + 8192 ≤ sessionIOBound 1024 64 (2 ^ 130) ∧
      6000000 ≤ sessionIOBound 1024 64 (2 ^ 130)) := by
  unfold primTightAnsBudget sessionIOBound sessionGameAnsBound sessionAnsSlack
  refine ⟨⟨by decide, rfl⟩, ⟨by decide, by decide, by decide⟩, ⟨by decide, ?_, ?_⟩⟩ <;> omega

/-- Every value in `(CkaGA Pt).Range q` satisfies `ShortAnsAt (CkaGA Pt) ckaAnsBudget q a`. -/
theorem cka_shortAnsAt_all {Pt : Type} [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (q : (CkaGA Pt).Domain) (a : (CkaGA Pt).Range q) :
    ShortAnsAt (CkaGA Pt) ckaAnsBudget q a := by
  have hcEq : (ckaAnsBudget (Pt := Pt)) =
      ansBudgetSum (ansBudgetSum (ansBudgetSum (ansBudgetSum
        (fun _ => 2 ^ 17) (fun _ => 2 ^ 17)) (fun _ => 2 ^ 17)) (fun _ => 2 ^ 17))
        (fun _ => 2 ^ 17) := by
    funext x
    rcases x with (((x | x) | x) | x) | x <;> rfl
  rw [hcEq]
  rcases q with (((q | q) | q) | q) | q
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff,
      shortAnsAt_sum_inl_iff, shortAnsAt_singleOracleSigma_iff]
    refine (encode_option_len_le a 1024 fun p _ => ?_).trans (by decide)
    rw [encode_prod_len]; have := hPt p.1; have := hPt p.2; omega
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff,
      shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff]
    refine (encode_option_len_le a 1024 fun p _ => ?_).trans (by decide)
    rw [encode_prod_len]; have := hPt p.1; have := hPt p.2; omega
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inr_iff,
      shortAnsAt_singleOracleSigma_iff]
    refine (encode_option_len_le a 1024 fun p _ => ?_).trans (by decide)
    rw [encode_prod_len]; have := hPt p.1; have := hPt p.2; omega
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff]
    refine (encode_option_len_le a 0 fun u _ => ?_).trans (by decide)
    cases u; rfl
  · rw [shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff]
    refine (encode_option_len_le a 513 fun st _ => ?_).trans (by decide)
    cases st with
    | pub h =>
        change (BitCodec.encode (Sum.inl h : Pt ⊕ BitVec 256)).length ≤ 513
        rw [encode_sum_inl_len]; have := hPt h; omega
    | exp x =>
        change (BitCodec.encode (Sum.inr x : Pt ⊕ BitVec 256)).length ≤ 513
        rw [encode_sum_inr_len, encode_bitvec_len]; omega

/-- Every value in `(PrngGA Pt).Range q` satisfies `ShortAnsAt (PrngGA Pt) prngAnsBudget q a`. -/
theorem prng_shortAnsAt_all {Pt : Type} [BitCodec Pt]
    (q : (PrngGA Pt).Domain) (a : (PrngGA Pt).Range q) :
    ShortAnsAt (PrngGA Pt) prngAnsBudget q a := by
  have hpEq : (prngAnsBudget (Pt := Pt)) =
      ansBudgetSum (ansBudgetSum (ansBudgetSum
        (fun _ => 2 ^ 17) (fun _ => 2 ^ 17)) (fun _ => 2 ^ 17)) (fun _ => 2 ^ 17) := by
    funext x
    rcases x with ((x | x) | x) | x <;> rfl
  rw [hpEq]
  rcases q with ((q | q) | q) | q
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff,
      shortAnsAt_singleOracleSigma_iff]
    exact (encode_option_len_le a 256 fun v _ => (encode_bitvec_len 256 v).le).trans (by decide)
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inr_iff,
      shortAnsAt_singleOracleSigma_iff]
    exact (encode_option_len_le a 256 fun v _ => (encode_bitvec_len 256 v).le).trans (by decide)
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff]
    refine (encode_option_len_le a 512 fun p _ => ?_).trans (by decide)
    rw [encode_prod_len, encode_bitvec_len, encode_bitvec_len]
  · rw [shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff]
    exact (encode_option_len_le a 256 fun v _ => (encode_bitvec_len 256 v).le).trans (by decide)

/-- Every value in `SaltPrfGA.Range q` satisfies `ShortAnsAt SaltPrfGA saltPrfAnsBudget q a`. -/
theorem saltPrf_shortAnsAt_all (q : SaltPrfGA.Domain) (a : SaltPrfGA.Range q) :
    ShortAnsAt SaltPrfGA saltPrfAnsBudget q a := by
  rw [shortAnsAt_singleOracleSigma_iff]
  change (BitCodec.encode a).length ≤ 2 ^ 17
  rw [encode_prod_len, encode_prod_len, encode_bitvec_len, encode_bitvec_len, encode_bitvec_len]
  decide

/-- Every value in `(PtPrfGA Pt).Range q` satisfies `ShortAnsAt (PtPrfGA Pt) ptPrfAnsBudget q a`. -/
theorem ptPrf_shortAnsAt_all {Pt : Type} [BitCodec Pt]
    (q : (PtPrfGA Pt).Domain) (a : (PtPrfGA Pt).Range q) :
    ShortAnsAt (PtPrfGA Pt) ptPrfAnsBudget q a := by
  rw [shortAnsAt_singleOracleSigma_iff]
  change (BitCodec.encode a).length ≤ 2 ^ 17
  rw [encode_bitvec_len]; decide

private def protoBytesSum (m : ProtoSignalMessage) : ℕ :=
  (m.ciphertext.getD []).length + (m.pqRatchet.getD []).length + (m.addresses.getD []).length

private theorem decodeVarintAux_rest_lt :
    ∀ (i : ℕ) (acc : BitVec 64) (bs : List (BitVec 8)) (v : BitVec 64) (rest : List (BitVec 8)),
      decodeVarintAux i acc bs = some (v, rest) → rest.length < bs.length
  | _, _, [], _, _, h => by simp [decodeVarintAux] at h
  | i, acc, b :: bs, v, rest, h => by
      simp only [decodeVarintAux] at h
      split_ifs at h
      · cases h; simp
      · have ih := decodeVarintAux_rest_lt (i + 1) _ bs v rest h
        simp only [List.length_cons]; omega

private theorem decodeKey_rest_lt {bs : List (BitVec 8)} {tw : ℕ × WireType}
    {rest : List (BitVec 8)} (h : decodeKey bs = some (tw, rest)) :
    rest.length < bs.length := by
  unfold decodeKey at h
  rcases hdv : decodeVarint bs with _ | ⟨key, r1⟩ <;> rw [hdv] at h
  · simp at h
  · dsimp only at h
    by_cases hk : 2 ^ 32 ≤ key.toNat
    · simp only [hk, ↓reduceIte] at h; cases h
    · simp only [hk, ↓reduceIte] at h
      rcases hwt : WireType.ofNat? (key.toNat % 8) with _ | wt <;> rw [hwt] at h
      · cases h
      · dsimp only at h
        by_cases ht : key.toNat / 8 < 1
        · simp only [ht, ↓reduceIte] at h; cases h
        · simp only [ht, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact decodeVarintAux_rest_lt 0 0 bs key r1 hdv

private theorem skipBytes_len_le {n : ℕ} {bs rest : List (BitVec 8)}
    (h : skipBytes n bs = some rest) : rest.length ≤ bs.length := by
  unfold skipBytes at h
  split_ifs at h
  cases h; simp

private theorem skipScalar_len_le {wt : WireType} {bs rest : List (BitVec 8)}
    (h : skipScalar wt bs = some rest) : rest.length ≤ bs.length := by
  unfold skipScalar at h
  cases wt with
  | varint =>
      rcases hdv : decodeVarint bs with _ | ⟨v, r⟩ <;> rw [hdv] at h <;> simp at h
      subst h; exact (decodeVarintAux_rest_lt 0 0 bs v r hdv).le
  | thirtyTwoBit => exact skipBytes_len_le h
  | sixtyFourBit => exact skipBytes_len_le h
  | lengthDelimited =>
      rcases hdv : decodeVarint bs with _ | ⟨len, r⟩ <;> rw [hdv] at h <;> simp at h
      exact (skipBytes_len_le h).trans (decodeVarintAux_rest_lt 0 0 bs len r hdv).le
  | startGroup | endGroup => simp at h

mutual

private theorem skipField_len_le :
    ∀ (fuel depth tag : ℕ) (wt : WireType) (bs rest : List (BitVec 8)),
      skipField fuel depth tag wt bs = some rest → rest.length ≤ bs.length
  | 0, _, _, _, _, _, h => by simp [skipField] at h
  | fuel + 1, depth, tag, wt, bs, rest, h => by
      unfold skipField at h
      split_ifs at h
      cases wt with
      | endGroup => simp at h
      | startGroup => exact skipGroup_len_le fuel depth tag bs rest h
      | varint | sixtyFourBit | lengthDelimited | thirtyTwoBit => exact skipScalar_len_le h

private theorem skipGroup_len_le :
    ∀ (fuel depth tag : ℕ) (bs rest : List (BitVec 8)),
      skipGroup fuel depth tag bs = some rest → rest.length ≤ bs.length
  | 0, _, _, _, _, h => by simp [skipGroup] at h
  | fuel + 1, depth, tag, bs, rest, h => by
      unfold skipGroup at h
      rcases hdk : decodeKey bs with _ | ⟨⟨itag, iwt⟩, r1⟩ <;> rw [hdk] at h
      · simp at h
      · have hr1 := (decodeKey_rest_lt hdk).le
        cases iwt with
        | endGroup =>
            dsimp only at h; split_ifs at h; cases h; exact hr1
        | varint | sixtyFourBit | lengthDelimited | startGroup | thirtyTwoBit =>
            dsimp only at h
            rcases hsf : skipField fuel (depth - 1) itag _ r1 with _ | r2 <;> rw [hsf] at h
            · simp at h
            · exact (skipGroup_len_le fuel depth tag r2 rest h).trans
                ((skipField_len_le fuel (depth - 1) itag _ r1 r2 hsf).trans hr1)

end

private theorem mergeBytes_conservation {wt : WireType} {bs v rest : List (BitVec 8)}
    (h : mergeBytes wt bs = some (v, rest)) :
    v.length + rest.length ≤ bs.length := by
  unfold mergeBytes at h
  split_ifs at h
  rcases hdv : decodeVarint bs with _ | ⟨len, r1⟩ <;> rw [hdv] at h
  · simp at h
  · dsimp only at h
    split_ifs at h with hlt
    cases h
    have hr1 := (decodeVarintAux_rest_lt 0 0 bs len r1 hdv).le
    simp only [List.length_take, List.length_drop]
    omega

private theorem mergeUint32_len_le {wt : WireType} {bs : List (BitVec 8)} {v : BitVec 32}
    {rest : List (BitVec 8)} (h : mergeUint32 wt bs = some (v, rest)) :
    rest.length ≤ bs.length := by
  unfold mergeUint32 at h
  split_ifs at h
  rcases hdv : decodeVarint bs with _ | ⟨w, r1⟩ <;> rw [hdv] at h
  · simp at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact (decodeVarintAux_rest_lt 0 0 bs w r1 hdv).le

private theorem mergeField_conservation {m m' : ProtoSignalMessage} {tag : ℕ} {wt : WireType}
    {bs rest : List (BitVec 8)} (h : mergeField m tag wt bs = some (m', rest)) :
    protoBytesSum m' + rest.length ≤ protoBytesSum m + bs.length := by
  unfold mergeField at h
  match tag with
  | 1 =>
      rcases hm : mergeBytes wt bs with _ | ⟨v, r⟩ <;> rw [hm] at h <;> simp at h
      obtain ⟨rfl, rfl⟩ := h
      have := mergeBytes_conservation hm
      unfold protoBytesSum; dsimp only; omega
  | 2 =>
      rcases hm : mergeUint32 wt bs with _ | ⟨v, r⟩ <;> rw [hm] at h <;> simp at h
      obtain ⟨rfl, rfl⟩ := h
      have := mergeUint32_len_le hm
      unfold protoBytesSum; dsimp only; omega
  | 3 =>
      rcases hm : mergeUint32 wt bs with _ | ⟨v, r⟩ <;> rw [hm] at h <;> simp at h
      obtain ⟨rfl, rfl⟩ := h
      have := mergeUint32_len_le hm
      unfold protoBytesSum; dsimp only; omega
  | 4 =>
      rcases hm : mergeBytes wt bs with _ | ⟨v, r⟩ <;> rw [hm] at h <;> simp at h
      obtain ⟨rfl, rfl⟩ := h
      have := mergeBytes_conservation hm
      unfold protoBytesSum; simp only [Option.getD_some]; omega
  | 5 =>
      rcases hm : mergeBytes wt bs with _ | ⟨v, r⟩ <;> rw [hm] at h <;> simp at h
      obtain ⟨rfl, rfl⟩ := h
      have := mergeBytes_conservation hm
      unfold protoBytesSum; simp only [Option.getD_some]; omega
  | 6 =>
      rcases hm : mergeBytes wt bs with _ | ⟨v, r⟩ <;> rw [hm] at h <;> simp at h
      obtain ⟨rfl, rfl⟩ := h
      have := mergeBytes_conservation hm
      unfold protoBytesSum; simp only [Option.getD_some]; omega
  | 0 | _ + 7 =>
      rcases hsf : skipField (2 * bs.length + 2) recursionLimit _ wt bs with _ | r <;>
        rw [hsf] at h <;> simp at h
      obtain ⟨rfl, rfl⟩ := h
      have := skipField_len_le _ _ _ _ bs r hsf
      omega

private theorem decodeLoop_conservation :
    ∀ (fuel : ℕ) (m m' : ProtoSignalMessage) (bs : List (BitVec 8)),
      decodeLoop fuel m bs = some m' →
      protoBytesSum m' ≤ protoBytesSum m + bs.length
  | _, m, m', [], h => by simp [decodeLoop] at h; subst h; simp
  | 0, _, _, _ :: _, h => by simp [decodeLoop] at h
  | fuel + 1, m, m', b :: bs, h => by
      unfold decodeLoop at h
      rcases hdk : decodeKey (b :: bs) with _ | ⟨⟨tag, wt⟩, rest⟩ <;> rw [hdk] at h
      · simp at h
      · dsimp only at h
        rcases hmf : mergeField m tag wt rest with _ | ⟨m1, rest'⟩ <;> rw [hmf] at h
        · simp at h
        · have h1 := decodeKey_rest_lt hdk
          have h2 := mergeField_conservation hmf
          have h3 := decodeLoop_conservation fuel m1 m' rest' h
          omega

private theorem cbcDecryptBlocks_len (g : Block → Block) :
    ∀ (blks : List Block) (prev : Block), (cbcDecryptBlocks g prev blks).length = blks.length
  | [], _ => rfl
  | c :: cs, prev => by simp [cbcDecryptBlocks, cbcDecryptBlocks_len g cs c]

private theorem flatMap_blockToBytesLE_len :
    ∀ xs : List Block, (xs.flatMap blockToBytesLE).length = 16 * xs.length
  | [] => rfl
  | x :: rest => by
      have hb : (blockToBytesLE x).length = 16 := by simp [blockToBytesLE]
      simp only [List.flatMap_cons, List.length_append, List.length_cons, hb,
        flatMap_blockToBytesLE_len rest]
      omega

private theorem cbcDecRaw_len_le {D : AesKey → Block → Block} {k : AesKey} {iv : Block}
    {ct pt : List (BitVec 8)} (h : cbcDecRaw D k iv ct = some pt) :
    pt.length ≤ ct.length := by
  unfold cbcDecRaw at h
  split_ifs at h
  unfold pkcs7Unpad at h
  set decBytes := (cbcDecryptBlocks (D k) iv (chunks16 ct)).flatMap blockToBytesLE
  rcases hlast : decBytes.getLast? with _ | last
  · simp [hlast] at h
  · rw [hlast] at h
    dsimp only at h
    split_ifs at h
    cases h
    have htake : (decBytes.take (decBytes.length - last.toNat)).length ≤ decBytes.length := by
      simp [List.length_take]
    have hdecLen : decBytes.length = 16 * (chunks16 ct).length := by
      rw [flatMap_blockToBytesLE_len, cbcDecryptBlocks_len]
    have hch : (chunks16 ct).length = ct.length / 16 := by simp [chunks16]
    have hdiv : 16 * (ct.length / 16) ≤ ct.length := Nat.mul_div_le ct.length 16
    omega

/-- **Honest `WireGA ℓ` answers in `(lWire C protoSignalCodec ℓ).wireOtccaGame` satisfy
`AnswersFitAtStateful (wireAnsBudget ℓ)` unconditionally on every `WireState`.** -/
theorem wireOtcca_shortAnsAt (C : Crypto) (ℓ : ℕ) :
    let ae := lWire C protoSignalCodec ℓ
    AnswersFitAtStateful (wireAnsBudget ℓ) (ae.wireEncrypt + ae.wireDecrypt) := by
  intro ae q s ans s₁ hout
  rcases q with ⟨ids, h, m⟩ | ⟨ids, ser, τ⟩
  · -- `wireEncrypt`
    change Option (List (BitVec 8) × BitVec 64) at ans
    have hShortIff : ShortAnsAt (WireGA ℓ) (wireAnsBudget ℓ) (.inl (ids, h, m)) ans ↔
        (BitCodec.encode ans).length ≤
          1 + (BitCodec.encode (ids, h, m)).length + 9 * ℓ + 2 ^ 18 := by
      unfold ShortAnsAt wireAnsBudget
      change (false :: (BitCodec.encode (ids, h, m) ++ BitCodec.encode ans)).length ≤
        (false :: BitCodec.encode (ids, h, m)).length +
          ((false :: BitCodec.encode (ids, h, m)).length + 9 * ℓ + 2 ^ 18) ↔ _
      simp only [List.length_cons, List.length_append]
      omega
    rw [hShortIff]
    dsimp only [QueryImpl.add_apply_inl, WireAEAD.wireEncrypt] at hout
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hout
    have haddr : 9 * (h.addresses.getD []).length ≤ (BitCodec.encode h.addresses).length := by
      rcases h.addresses with _ | ad
      · simp [BitCodec.encode]
      · simp [encode_option_some_len, encode_bv8_list_len]; omega
    have hqLen : 9 * h.pqRatchet.length + 9 * (h.addresses.getD []).length ≤
        (BitCodec.encode (ids, h, m)).length := by
      rw [encode_prod_len, encode_prod_len]
      dsimp only
      have hh : (BitCodec.encode h).length =
          8 + 256 + 32 + 32 + (9 * h.pqRatchet.length + 1) +
            (BitCodec.encode h.addresses).length := by
        change (BitCodec.encode
          (h.messageVersion, h.senderRatchetKey, h.counter, h.previousCounter,
            h.pqRatchet, h.addresses)).length = _
        rw [encode_prod_len, encode_prod_len, encode_prod_len, encode_prod_len, encode_prod_len]
        dsimp only
        rw [encode_bitvec_len, encode_publicKey_len, encode_bitvec_len, encode_bitvec_len,
          encode_bv8_list_len]
        omega
      omega
    have hBodyLen : ∀ v : List.Vector Block (nBlocks ℓ),
        (v.toList.flatMap blockToBytesLE).length ≤ ℓ + 16 := by
      intro v
      rw [flatMap_blockToBytesLE_len, v.toList_length]
      unfold nBlocks
      have := Nat.mul_div_le ℓ 16
      omega
    split_ifs at hout
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hout
      obtain ⟨rfl, -⟩ := hout
      change 1 ≤ _; omega
    · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure,
        support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hout
      obtain ⟨⟨⟨ser, tag⟩, _⟩, hId, _, rfl, hEqOut⟩ := hout
      obtain ⟨rfl, -⟩ := Prod.mk.inj hEqOut
      change ((ser, tag), _) ∈ support (ae.idealEnc h >>= fun a => pure (a, s)) at hId
      dsimp only [ae, lWire, WireAEAD.idealEnc] at hId
      simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hId
      obtain ⟨⟨ser', tag'⟩, ⟨c, -, τ', -, rfl, rfl⟩, ⟨rfl, rfl⟩, -⟩ := hId
      rw [encode_option_some_len, encode_prod_len, encode_bv8_list_len, encode_bitvec_len]
      have hser := serializeContent_proto_len_le h.messageVersion h.senderRatchetKey
        h.counter h.previousCounter (c.toList.flatMap blockToBytesLE) h.pqRatchet h.addresses
      have hbl := hBodyLen c
      change 1 + (9 * (serializeContent protoSignalCodec h.messageVersion h.senderRatchetKey
        h.counter h.previousCounter (c.toList.flatMap blockToBytesLE)
        h.pqRatchet h.addresses).length + 1 + 64) ≤ _
      omega
    · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
        support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hout
      obtain ⟨rfl, -⟩ := hout
      rw [encode_option_some_len, encode_prod_len, encode_bv8_list_len, encode_bitvec_len]
      have hser := serializeContent_proto_len_le h.messageVersion h.senderRatchetKey
        h.counter h.previousCounter
        (((cbcPkcs7EncryptOnly C.E ℓ).enc s.key.1 m).toList.flatMap blockToBytesLE)
        h.pqRatchet h.addresses
      have hbl := hBodyLen ((cbcPkcs7EncryptOnly C.E ℓ).enc s.key.1 m)
      change 1 + (9 * (serializeContent protoSignalCodec h.messageVersion h.senderRatchetKey
        h.counter h.previousCounter
        (((cbcPkcs7EncryptOnly C.E ℓ).enc s.key.1 m).toList.flatMap blockToBytesLE)
        h.pqRatchet h.addresses).length + 1 + 64) ≤ _
      omega
  · -- `wireDecrypt`
    change Option (SignalHeader × List (BitVec 8)) at ans
    have hShortIff : ShortAnsAt (WireGA ℓ) (wireAnsBudget ℓ) (.inr (ids, ser, τ)) ans ↔
        (BitCodec.encode ans).length ≤
          1 + (BitCodec.encode (ids, ser, τ)).length + 9 * ℓ + 2 ^ 18 := by
      unfold ShortAnsAt wireAnsBudget
      change (true :: (BitCodec.encode (ids, ser, τ) ++ BitCodec.encode ans)).length ≤
        (true :: BitCodec.encode (ids, ser, τ)).length +
          ((true :: BitCodec.encode (ids, ser, τ)).length + 9 * ℓ + 2 ^ 18) ↔ _
      simp only [List.length_cons, List.length_append]
      omega
    rw [hShortIff]
    dsimp only [QueryImpl.add_apply_inr, WireAEAD.wireDecrypt] at hout
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hout
    split_ifs at hout
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hout
      obtain ⟨rfl, -⟩ := hout
      change 1 ≤ _; omega
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hout
      obtain ⟨rfl, -⟩ := hout
      have hqLen : 9 * ser.length ≤ (BitCodec.encode (ids, ser, τ)).length := by
        rw [encode_prod_len, encode_prod_len]; dsimp only; rw [encode_bv8_list_len]; omega
      change (BitCodec.encode (libsignalReceiveWire C.D C.F (signalWireCodec protoSignalCodec)
        (fun _ => none) s.key ids none (ser, τ))).length ≤ _
      unfold libsignalReceiveWire
      split_ifs
      · rcases hparse : (signalWireCodec protoSignalCodec).parse ser with _ | ⟨hdr, body⟩
        · simp [BitCodec.encode]
        · dsimp only
          rcases hcbc : cbcDecRaw C.D s.key.1.1 s.key.1.2 body with _ | pt
          · simp [BitCodec.encode]
          · dsimp only
            split_ifs
            · rw [encode_option_some_len, encode_prod_len]
              dsimp only
              rw [encode_bv8_list_len]
              have hpt := cbcDecRaw_len_le hcbc
              -- Extract byte conservation from `signalWireCodec.parse ser = some (hdr, body)`
              have hsum : body.length + hdr.pqRatchet.length + (hdr.addresses.getD []).length ≤
                  ser.length := by
                unfold signalWireCodec at hparse
                dsimp only at hparse
                rcases htf : SignalMessage.tryFrom protoSignalCodec
                    (ser ++ List.replicate macLength 0) with _ | sm <;> rw [htf] at hparse
                · simp at hparse
                · simp only [Option.some.injEq, Prod.mk.injEq] at hparse
                  obtain ⟨rfl, rfl⟩ := hparse
                  unfold SignalMessage.tryFrom at htf
                  simp only [bind, Except.bind] at htf
                  split_ifs at htf
                  rcases hdec : protoSignalCodec.decode
                      (((ser ++ List.replicate macLength 0).take
                        ((ser ++ List.replicate macLength 0).length - macLength)).drop 1) with
                      _ | pm <;> rw [hdec] at htf
                  · simp at htf
                  · dsimp only at htf
                    rcases hrk : pm.ratchetKey with _ | rk <;> rw [hrk] at htf
                    · simp at htf
                    · dsimp only at htf
                      rcases hpk : PublicKey.deserialize rk with _ | srk <;> rw [hpk] at htf
                      · simp at htf
                      · dsimp only at htf
                        rcases hctr : pm.counter with _ | ctr <;> rw [hctr] at htf
                        · simp at htf
                        · dsimp only at htf
                          rcases hct : pm.ciphertext with _ | ctext <;> rw [hct] at htf
                          · simp at htf
                          · simp only [pure, Except.pure, Except.ok.injEq] at htf
                            subst htf
                            have hcons := decodeLoop_conservation _ emptyProtoSignalMessage pm _ hdec
                            have hslice : (((ser ++ List.replicate macLength 0).take
                                ((ser ++ List.replicate macLength 0).length - macLength)).drop 1).length ≤
                                ser.length := by
                              simp [macLength]
                            unfold protoBytesSum at hcons
                            rw [hct] at hcons
                            simp only [emptyProtoSignalMessage, Option.getD_some, Option.getD_none,
                              List.length_nil] at hcons
                            dsimp only [SignalMessage.header]
                            omega
              have haddr : (BitCodec.encode hdr.addresses).length ≤
                  2 + 9 * (hdr.addresses.getD []).length := by
                rcases hdr.addresses with _ | ad
                · simp [BitCodec.encode]
                · simp [encode_option_some_len, encode_bv8_list_len]; omega
              have hhdr : (BitCodec.encode hdr).length ≤
                  331 + 9 * hdr.pqRatchet.length + 9 * (hdr.addresses.getD []).length := by
                change (BitCodec.encode
                  (hdr.messageVersion, hdr.senderRatchetKey, hdr.counter, hdr.previousCounter,
                    hdr.pqRatchet, hdr.addresses)).length ≤ _
                rw [encode_prod_len, encode_prod_len, encode_prod_len, encode_prod_len,
                  encode_prod_len]
                dsimp only
                rw [encode_bitvec_len, encode_publicKey_len, encode_bitvec_len, encode_bitvec_len,
                  encode_bv8_list_len]
                omega
              omega
            · simp [BitCodec.encode]
      · simp [BitCodec.encode]

/-- Combined stateful challenger for `lWire.multiWireBranch` composed with `lMultiWireRedOfIds`
over `MultiSlotWireGA Pt ℓ`. -/
@[expose] def multiSlotWireChallImpl {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) :
    QueryImpl (MultiSlotWireGA Pt ℓ)
      (StateT ((ℕ → Option Salt32) ×
        WireAEAD.MultiWireState CryptoGames.HKDF.DerivedMessageKeys SerializedIdentityKeys
          (BitVec 64)) ProbComp) :=
  QueryImpl.mk fun q =>
    let ae := lWire C protoSignalCodec ℓ
    match q with
    | .inl ⟨⟨a, m⟩, ids⟩ => fun ⟨stSalt, stW⟩ => do
        if (stSalt a.1).isSome then
          return (none, (stSalt, stW))
        let stSalt' : ℕ → Option Salt32 := fun j => if j = a.1 then some a.2.2.salt else stSalt j
        let (r, stW') ← (ae.multiWireEncrypt
          (a.1, lIdsPair ids a.2.1.1, lHeader encT a.1 a.2.1 a.2.2, m)).run stW
        return (r.map fun w => (w, a.2.2.salt), (stSalt', stW'))
    | .inr ⟨⟨a, e⟩, ids⟩ => fun ⟨stSalt, stW⟩ => do
        if e.2 ≠ a.2.2.salt then
          return (none, (stSalt, stW))
        match stSalt a.1 with
        | none => return (none, (stSalt, stW))
        | some s0 =>
            if a.2.2.salt ≠ s0 then
              return (none, (stSalt, stW))
            let (r, stW') ← (ae.multiWireDecrypt
              (a.1, lIdsPair ids a.2.1.1, e.1)).run stW
            let ans := match r with
              | none => none
              | some (h, m) =>
                  if h = lHeader encT a.1 a.2.1 a.2.2 then some (padOrTruncatePlain ℓ m) else none
            return (ans, (stSalt, stW'))

private theorem simulateQ_query_eq_mw {ι : Type} {spec : OracleSpec ι} {m : Type → Type} [Monad m]
    [LawfulMonad m] (impl : QueryImpl spec m) (q : spec.Domain) :
    simulateQ impl (query (spec := spec) q) = impl q := by
  simp

private theorem simulateQ_lMultiWireRedOfIds_multiWireImpl {Pt : Type} [DecidableEq Pt] {α : Type}
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + MultiSlotWireGA Pt ℓ) α)
    (stSalt : ℕ → Option Salt32)
    (stW : WireAEAD.MultiWireState CryptoGames.HKDF.DerivedMessageKeys SerializedIdentityKeys
      (BitVec 64)) :
    let ae := lWire C protoSignalCodec ℓ
    let mwImpl : QueryImpl (CryptoGames.Ratchet.LibsignalInst.LibsignalMultiWireOracleSpec ℓ)
        (StateT (WireAEAD.MultiWireState CryptoGames.HKDF.DerivedMessageKeys SerializedIdentityKeys
          (BitVec 64)) ProbComp) :=
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (WireAEAD.MultiWireState CryptoGames.HKDF.DerivedMessageKeys SerializedIdentityKeys
            (BitVec 64)) ProbComp) +
        (ae.multiWireEncrypt + ae.multiWireDecrypt)
    let challImpl : QueryImpl (unifSpec + MultiSlotWireGA Pt ℓ)
        (StateT ((ℕ → Option Salt32) ×
          WireAEAD.MultiWireState CryptoGames.HKDF.DerivedMessageKeys SerializedIdentityKeys
            (BitVec 64)) ProbComp) :=
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT ((ℕ → Option Salt32) ×
            WireAEAD.MultiWireState CryptoGames.HKDF.DerivedMessageKeys SerializedIdentityKeys
              (BitVec 64)) ProbComp) +
        multiSlotWireChallImpl C ℓ encT
    let redImpl : QueryImpl (unifSpec + MultiSlotWireGA Pt ℓ)
        (StateT (ℕ → Option Salt32)
          (OracleComp (CryptoGames.Ratchet.LibsignalInst.LibsignalMultiWireOracleSpec ℓ))) :=
      QueryImpl.mk fun q =>
        match q with
        | .inl n => StateT.lift (query (spec := CryptoGames.Ratchet.LibsignalInst.LibsignalMultiWireOracleSpec ℓ) (.inl n))
        | .inr (.inl ⟨⟨a, m⟩, ids⟩) => do
            let st ← get
            if (st a.1).isSome then return none
            set fun j => if j = a.1 then some a.2.2.salt else st j
            let r ← StateT.lift (query (spec := CryptoGames.Ratchet.LibsignalInst.LibsignalMultiWireOracleSpec ℓ)
              (.inr (.inl (a.1, lIdsPair ids a.2.1.1, lHeader encT a.1 a.2.1 a.2.2, m))))
            return r.map fun w => (w, a.2.2.salt)
        | .inr (.inr ⟨⟨a, e⟩, ids⟩) => do
            if e.2 ≠ a.2.2.salt then return none
            let st ← get
            match st a.1 with
            | none => return none
            | some s0 =>
                if a.2.2.salt ≠ s0 then return none
                let r ← StateT.lift (query (spec := CryptoGames.Ratchet.LibsignalInst.LibsignalMultiWireOracleSpec ℓ)
                  (.inr (.inr (a.1, lIdsPair ids a.2.1.1, e.1))))
                return match r with
                  | none => none
                  | some (h, m) =>
                      if h = lHeader encT a.1 a.2.1 a.2.2 then some (padOrTruncatePlain ℓ m) else none
    ((simulateQ mwImpl ((simulateQ redImpl B).run stSalt)).run stW) =
      (fun p => ((p.1, p.2.1), p.2.2)) <$> ((simulateQ challImpl B).run (stSalt, stW)) := by
  intro ae mwImpl challImpl redImpl
  induction B using OracleComp.inductionOn generalizing stSalt stW with
  | pure x =>
      simp
  | query_bind q mx ih =>
      rcases q with u | ⟨⟨a, m⟩, ids⟩ | ⟨⟨a, e⟩, ids⟩
      · rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query]
        have hL : redImpl (.inl u) = StateT.lift
            (query (spec := CryptoGames.Ratchet.LibsignalInst.LibsignalMultiWireOracleSpec ℓ) (.inl u)) := rfl
        have hR : challImpl (.inl u) = (QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT ((ℕ → Option Salt32) ×
              WireAEAD.MultiWireState CryptoGames.HKDF.DerivedMessageKeys SerializedIdentityKeys
                (BitVec 64)) ProbComp) u := rfl
        rw [hL, hR]
        simp only [StateT.run_bind, StateT.run_lift, simulateQ_bind, simulateQ_query_eq_mw,
          QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, StateT.run_monadLift, map_bind,
          bind_assoc, pure_bind]
        have hM : mwImpl (.inl u) = (QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (WireAEAD.MultiWireState CryptoGames.HKDF.DerivedMessageKeys SerializedIdentityKeys
              (BitVec 64)) ProbComp) u := rfl
        rw [hM]
        simp only [QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, StateT.run_monadLift,
          bind_assoc, pure_bind]
        exact bind_congr fun v => ih v stSalt stW
      · rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query]
        have hR : (challImpl (.inr (.inl ((a, m), ids)))).run (stSalt, stW) =
            if (stSalt a.1).isSome then pure (none, (stSalt, stW))
            else do
              let stSalt' := fun j => if j = a.1 then some a.2.2.salt else stSalt j
              let (r, stW') ← (ae.multiWireEncrypt
                (a.1, lIdsPair ids a.2.1.1, lHeader encT a.1 a.2.1 a.2.2, m)).run stW
              return (r.map fun w => (w, a.2.2.salt), (stSalt', stW')) := rfl
        have hL : (redImpl (.inr (.inl ((a, m), ids)))).run stSalt =
            if (stSalt a.1).isSome then pure (none, stSalt)
            else
              let stSalt' := fun j => if j = a.1 then some a.2.2.salt else stSalt j
              (query (spec := CryptoGames.Ratchet.LibsignalInst.LibsignalMultiWireOracleSpec ℓ)
                (.inr (.inl (a.1, lIdsPair ids a.2.1.1, lHeader encT a.1 a.2.1 a.2.2, m))) >>=
                fun r => pure (r.map fun w => (w, a.2.2.salt), stSalt')) := by
          dsimp only [redImpl, QueryImpl.mk_apply]
          simp only [StateT.run_bind, StateT.run_get, pure_bind]
          split_ifs
          · simp [StateT.run_pure]
          · simp [StateT.run_bind, StateT.run_set, StateT.run_lift]
        simp only [StateT.run_bind, map_bind, hR, hL]
        split_ifs with hSome
        · simp only [pure_bind]
          exact ih none stSalt stW
        · simp only [bind_assoc, pure_bind, simulateQ_bind, simulateQ_query_eq_mw, StateT.run_bind]
          have hM : mwImpl (.inr (.inl (a.1, lIdsPair ids a.2.1.1, lHeader encT a.1 a.2.1 a.2.2, m))) =
              ae.multiWireEncrypt (a.1, lIdsPair ids a.2.1.1, lHeader encT a.1 a.2.1 a.2.2, m) := rfl
          rw [hM]
          refine bind_congr fun p => ?_
          exact ih (p.1.map fun w => (w, a.2.2.salt))
            (fun j => if j = a.1 then some a.2.2.salt else stSalt j) p.2
      · rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query]
        have hR : (challImpl (.inr (.inr ((a, e), ids)))).run (stSalt, stW) =
            if e.2 ≠ a.2.2.salt then pure (none, (stSalt, stW))
            else match stSalt a.1 with
              | none => pure (none, (stSalt, stW))
              | some s0 =>
                  if a.2.2.salt ≠ s0 then pure (none, (stSalt, stW))
                  else
                    (ae.multiWireDecrypt (a.1, lIdsPair ids a.2.1.1, e.1)).run stW >>= fun p =>
                      let ans := match p.1 with
                        | none => none
                        | some (h, m) =>
                            if h = lHeader encT a.1 a.2.1 a.2.2 then some (padOrTruncatePlain ℓ m) else none
                      pure (ans, (stSalt, p.2)) := by
          dsimp only [challImpl, QueryImpl.add_apply_inr, multiSlotWireChallImpl,
            QueryImpl.mk_apply, StateT.run, ae]
          split_ifs
          · rfl
          · cases stSalt a.1 with
            | none => rfl
            | some s0 =>
                dsimp only
                split_ifs
                · rfl
                · refine bind_congr fun ⟨r, stW'⟩ => ?_
                  rcases r with _ | ⟨h, m⟩ <;> rfl
        have hL : (redImpl (.inr (.inr ((a, e), ids)))).run stSalt =
            if e.2 ≠ a.2.2.salt then pure (none, stSalt)
            else match stSalt a.1 with
              | none => pure (none, stSalt)
              | some s0 =>
                  if a.2.2.salt ≠ s0 then pure (none, stSalt)
                  else
                    query (spec := CryptoGames.Ratchet.LibsignalInst.LibsignalMultiWireOracleSpec ℓ)
                      (.inr (.inr (a.1, lIdsPair ids a.2.1.1, e.1))) >>= fun r =>
                      let ans := match r with
                        | none => none
                        | some (h, m) =>
                            if h = lHeader encT a.1 a.2.1 a.2.2 then some (padOrTruncatePlain ℓ m) else none
                      pure (ans, stSalt) := by
          dsimp only [redImpl, QueryImpl.mk_apply]
          split_ifs with h1
          · simp [StateT.run_pure]
          · simp only [StateT.run_bind, StateT.run_get, pure_bind]
            cases stSalt a.1 with
            | none => simp [StateT.run_pure]
            | some s0 =>
                dsimp only
                split_ifs with h2
                · simp [StateT.run_pure]
                · simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc,
                      pure_bind]
                  refine bind_congr fun r => ?_
                  rcases r with _ | ⟨h, m⟩ <;> rfl
        simp only [StateT.run_bind, map_bind, hR, hL]
        split_ifs with hne1
        · simp only [pure_bind]
          exact ih none stSalt stW
        · cases hst : stSalt a.1 with
          | none =>
              simp only [pure_bind]
              exact ih none stSalt stW
          | some s0 =>
              dsimp only
              split_ifs with hne2
              · simp only [pure_bind]
                exact ih none stSalt stW
              · simp only [bind_assoc, pure_bind, simulateQ_bind, simulateQ_query_eq_mw,
                  StateT.run_bind]
                have hM : mwImpl (.inr (.inr (a.1, lIdsPair ids a.2.1.1, e.1))) =
                    ae.multiWireDecrypt (a.1, lIdsPair ids a.2.1.1, e.1) := rfl
                rw [hM]
                refine bind_congr fun ⟨r, stW'⟩ => ?_
                rcases r with _ | ⟨h, m⟩
                · exact ih none stSalt stW'
                · dsimp only; split_ifs <;> exact ih _ stSalt stW'

/-- `multiWireBranch` applied to `lMultiWireRedOfIds B` equals running `B` directly against
`multiSlotWireChallImpl`. -/
theorem multiWireBranch_lMultiWireRedOfIds_eq_chall {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (b : Bool)
    (B : OracleComp (unifSpec + MultiSlotWireGA Pt ℓ) Bool) :
    (lWire C protoSignalCodec ℓ).multiWireBranch b
        (lMultiWireRedOfIds C protoSignalCodec ℓ encT B) =
      (simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT ((ℕ → Option Salt32) ×
              WireAEAD.MultiWireState CryptoGames.HKDF.DerivedMessageKeys SerializedIdentityKeys
                (BitVec 64)) ProbComp) +
          multiSlotWireChallImpl C ℓ encT) B).run' (fun _ => none, { b }) := by
  have hSim := simulateQ_lMultiWireRedOfIds_multiWireImpl C ℓ encT B (fun _ => none) { b }
  unfold WireAEAD.multiWireBranch lMultiWireRedOfIds
  simp only [StateT.run'_eq, simulateQ_map, StateT.run_map, Functor.map_map]
  have hArg := congrArg (fun x => (fun p => p.1.1) <$> x) hSim
  simp only [Functor.map_map] at hArg
  exact hArg

/-- Exact bit-length bound for encrypt answers emitted by `multiSlotWireChallImpl`:
`|encode ans| ≤ 1 + (BitCodec.encode q).length + 9 * ℓ + 2 ^ 18`. -/
theorem multiSlotWireChallImpl_ans_len_le_enc {Pt : Type} [DecidableEq Pt] [BitCodec Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (q : ((ℕ × (Header Pt × LibsignalMsgPublicPart)) × Plain ℓ) × (IdentityKey × IdentityKey))
    (s₀ s₁ : (ℕ → Option Salt32) ×
      WireAEAD.MultiWireState CryptoGames.HKDF.DerivedMessageKeys SerializedIdentityKeys
        (BitVec 64))
    (ans : Option LibsignalCiphertextWithSalt32)
    (hout : (ans, s₁) ∈ support ((multiSlotWireChallImpl C ℓ encT (.inl q)).run s₀)) :
    (BitCodec.encode ans).length ≤ 1 + (BitCodec.encode q).length + 9 * ℓ + 2 ^ 18 := by
  rcases s₀ with ⟨stSalt, stW⟩
  rcases q with ⟨⟨⟨idx, hdr, pub⟩, m⟩, ids⟩
  dsimp only [multiSlotWireChallImpl, StateT.run] at hout
  have hBodyLen : ∀ v : List.Vector Block (nBlocks ℓ),
      (v.toList.flatMap blockToBytesLE).length ≤ ℓ + 16 := by
    intro v
    rw [flatMap_blockToBytesLE_len, v.toList_length]
    unfold nBlocks
    have := Nat.mul_div_le ℓ 16
    omega
  have haddr : 9 * (pub.addrs.getD []).length ≤ (BitCodec.encode pub.addrs).length := by
    rcases pub.addrs with _ | ad
    · simp [BitCodec.encode]
    · simp [encode_option_some_len, encode_bv8_list_len]; omega
  have hpubLen : 9 * pub.pqmsg.length + 9 * (pub.addrs.getD []).length ≤
      (BitCodec.encode (((idx, hdr, pub), m), ids)).length := by
    rw [encode_prod_len, encode_prod_len, encode_prod_len, encode_prod_len]
    dsimp only
    have hpub : (BitCodec.encode pub).length =
        32 + (9 * pub.pqmsg.length + 1) + 256 + (BitCodec.encode pub.addrs).length := by
      change (BitCodec.encode (pub.pn, pub.pqmsg, pub.salt, pub.addrs)).length = _
      rw [encode_prod_len, encode_prod_len, encode_prod_len]
      dsimp only
      rw [encode_bitvec_len, encode_bv8_list_len, encode_salt32_len]
      omega
    omega
  split_ifs at hout
  · simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hout
    obtain ⟨rfl, -⟩ := hout
    change 1 ≤ _; omega
  · simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff,
      Prod.mk.injEq] at hout
    obtain ⟨⟨r, stW'⟩, hr, rfl, -⟩ := hout
    rcases r with _ | ⟨ser, tag⟩
    · change 1 ≤ _; omega
    · have hr' : (some (ser, tag), stW') ∈ support ((WireAEAD.multiWireSlotGet idx).run stW >>= fun p =>
          (if p.1.2.isSome then pure none
           else do
             let st ← (get : StateT (WireAEAD.MultiWireState
               CryptoGames.HKDF.DerivedMessageKeys SerializedIdentityKeys (BitVec 64))
               ProbComp _)
             let e ← if st.b then
                 StateT.lift ((lWire C protoSignalCodec ℓ).idealEnc (lHeader encT idx hdr pub))
               else
                 pure ((lWire C protoSignalCodec ℓ).enc p.1.1 (lIdsPair ids hdr.1)
                   (lHeader encT idx hdr pub) m)
             set { st with slots := fun j =>
               if j = idx then some (p.1.1, some (lIdsPair ids hdr.1, e)) else st.slots j }
             return some e).run p.2) := hr
      rw [support_bind] at hr'
      simp only [Set.mem_iUnion] at hr'
      have hSer : ∃ body : List (BitVec 8), body.length ≤ ℓ + 16 ∧
          ser = serializeContent protoSignalCodec
            (lHeader encT idx hdr pub).messageVersion
            (lHeader encT idx hdr pub).senderRatchetKey
            (lHeader encT idx hdr pub).counter
            (lHeader encT idx hdr pub).previousCounter
            body (lHeader encT idx hdr pub).pqRatchet (lHeader encT idx hdr pub).addresses := by
        have hStep : ∀ (slot : WireAEAD.MultiWireSlotState
            CryptoGames.HKDF.DerivedMessageKeys SerializedIdentityKeys (BitVec 64))
            (stW1 : WireAEAD.MultiWireState CryptoGames.HKDF.DerivedMessageKeys
              SerializedIdentityKeys (BitVec 64)),
            (some (ser, tag), stW') ∈ support
              ((if slot.2.isSome then pure none
                else do
                  let st ← (get : StateT (WireAEAD.MultiWireState
                    CryptoGames.HKDF.DerivedMessageKeys SerializedIdentityKeys (BitVec 64))
                    ProbComp _)
                  let e ← if st.b then
                      StateT.lift ((lWire C protoSignalCodec ℓ).idealEnc (lHeader encT idx hdr pub))
                    else
                      pure ((lWire C protoSignalCodec ℓ).enc slot.1 (lIdsPair ids hdr.1)
                        (lHeader encT idx hdr pub) m)
                  set { st with slots := fun j =>
                    if j = idx then some (slot.1, some (lIdsPair ids hdr.1, e)) else st.slots j }
                  return some e).run stW1) →
            ∃ body : List (BitVec 8), body.length ≤ ℓ + 16 ∧
              ser = serializeContent protoSignalCodec
                (lHeader encT idx hdr pub).messageVersion
                (lHeader encT idx hdr pub).senderRatchetKey
                (lHeader encT idx hdr pub).counter
                (lHeader encT idx hdr pub).previousCounter
                body (lHeader encT idx hdr pub).pqRatchet (lHeader encT idx hdr pub).addresses := by
          intro slot stW1 hS
          split_ifs at hS with hCh
          · simp at hS
          · simp only [StateT.run_bind, StateT.run_get, pure_bind] at hS
            split_ifs at hS with hb
            · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure,
                support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hS
              obtain ⟨⟨⟨ser', tag'⟩, _⟩, hId, _, rfl, hEqS⟩ := hS
              obtain ⟨hOptEq, -⟩ := Prod.mk.inj hEqS
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hOptEq)
              change ((ser, tag), _) ∈ support
                ((lWire C protoSignalCodec ℓ).idealEnc (lHeader encT idx hdr pub) >>=
                  fun a => pure (a, stW1)) at hId
              dsimp only [lWire, WireAEAD.idealEnc] at hId
              simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff,
                Prod.mk.injEq] at hId
              obtain ⟨⟨ser'', tag''⟩, ⟨c, -, τ', -, rfl, rfl⟩, ⟨rfl, rfl⟩, -⟩ := hId
              exact ⟨c.toList.flatMap blockToBytesLE, hBodyLen c, rfl⟩
            · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
                support_pure, Set.mem_singleton_iff, Prod.mk.injEq, Option.some.injEq] at hS
              obtain ⟨⟨rfl, -⟩, -⟩ := hS
              exact ⟨((cbcPkcs7EncryptOnly C.E ℓ).enc slot.1.1 m).toList.flatMap blockToBytesLE,
                hBodyLen _, rfl⟩
        obtain ⟨⟨slot, stW1⟩, -, hrest⟩ := hr'
        exact hStep slot stW1 hrest
      obtain ⟨body, hbl, rfl⟩ := hSer
      have hser := serializeContent_proto_len_le
        (lHeader encT idx hdr pub).messageVersion
        (lHeader encT idx hdr pub).senderRatchetKey
        (lHeader encT idx hdr pub).counter
        (lHeader encT idx hdr pub).previousCounter
        body (lHeader encT idx hdr pub).pqRatchet (lHeader encT idx hdr pub).addresses
      have hpq : (lHeader encT idx hdr pub).pqRatchet = pub.pqmsg := rfl
      have had : (lHeader encT idx hdr pub).addresses = pub.addrs := rfl
      change (BitCodec.encode (some ((serializeContent protoSignalCodec
        (lHeader encT idx hdr pub).messageVersion
        (lHeader encT idx hdr pub).senderRatchetKey
        (lHeader encT idx hdr pub).counter
        (lHeader encT idx hdr pub).previousCounter
        body (lHeader encT idx hdr pub).pqRatchet (lHeader encT idx hdr pub).addresses, tag),
        pub.salt) : Option LibsignalCiphertextWithSalt32)).length ≤ _
      rw [encode_option_some_len, encode_prod_len, encode_prod_len]
      dsimp only
      rw [encode_bv8_list_len, encode_bitvec_len, encode_salt32_len]
      rw [hpq, had] at hser ⊢
      omega

/-- Exact bit-length bound for decrypt answers emitted by `multiSlotWireChallImpl`:
`|encode ans| ≤ 1 + 8 * ℓ`. -/
theorem multiSlotWireChallImpl_ans_len_le_dec {Pt : Type} [DecidableEq Pt]
    (ℓ : ℕ) (ans : Option (Plain ℓ)) :
    (BitCodec.encode ans).length ≤ 1 + 8 * ℓ :=
  encode_option_len_le ans (8 * ℓ) fun p _ => (encode_plain_len ℓ p).le

/-- **Honest `MultiSlotWireGA Pt ℓ` answers in `(lWire C protoSignalCodec ℓ).multiWireOtccaGame`
composed with `lMultiWireRedOfIds` satisfy `AnswersFitAtStateful (multiSlotWireAnsBudget ℓ)`
unconditionally.** -/
theorem multiWireOtcca_shortAnsAt {Pt : Type} [DecidableEq Pt] [BitCodec Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) :
    AnswersFitAtStateful (multiSlotWireAnsBudget ℓ) (multiSlotWireChallImpl C ℓ encT) := by
  intro q s₀ ans s₁ hout
  rcases q with ⟨⟨a, m⟩, ids⟩ | ⟨⟨a, e⟩, ids⟩
  · change Option LibsignalCiphertextWithSalt32 at ans
    have hlen := multiSlotWireChallImpl_ans_len_le_enc C ℓ encT ((a, m), ids) s₀ s₁ ans hout
    unfold ShortAnsAt multiSlotWireAnsBudget
    change (false :: (BitCodec.encode ((a, m), ids) ++ BitCodec.encode ans)).length ≤
      (false :: BitCodec.encode ((a, m), ids)).length +
        ((false :: BitCodec.encode ((a, m), ids)).length + 9 * ℓ + 2 ^ 18)
    simp only [List.length_cons, List.length_append]
    omega
  · change Option (Plain ℓ) at ans
    have hlen := multiSlotWireChallImpl_ans_len_le_dec (Pt := Pt) ℓ ans
    unfold ShortAnsAt multiSlotWireAnsBudget
    change (true :: (BitCodec.encode ((a, e), ids) ++ BitCodec.encode ans)).length ≤
      (true :: BitCodec.encode ((a, e), ids)).length + (8 * ℓ + 1)
    simp only [List.length_cons, List.length_append]
    omega

/-! ## 4. Game-Side `ShortAns` & Per-Query `ShortAnsAt` Bounds (L1, L2, L3, Main) -/

/-- Boundedness invariant on `GhostState Bytes` reached in `SM.gameR` / `modelIface` with V1 SPQR
state (`≤ 5` receiver chains, `≤ maxMessageKeys = 2000` skipped keys per chain, `≤ 64,000`-byte
V1 SPQR state, and `epoch ≤ qep + 2`). -/
structure SessionGhostShort (qep : ℕ) (g : GhostState CryptoVerification.E2E.Bytes) : Prop where
  epoch_le : g.epoch ≤ qep + 2
  chainEpochs_len : g.chainEpochs.length ≤ 5
  chainEpochs_le : ∀ e ∈ g.chainEpochs, e ≤ qep + 2
  pq_len : g.session.pqRatchetState.length ≤ 64000
  recv_len : g.session.receiverChains.length ≤ 5
  recv_keys : ∀ rc ∈ g.session.receiverChains,
    rc.messageKeys.length ≤ maxMessageKeys ∧ ∀ mk ∈ rc.messageKeys, mk.seed.length ≤ 32

/-- Boundedness invariant on `GhostState Bytes` covering full SPQR `ChainPB` ratchet state
(`pqRatchetState ≤ 352,000` bytes) at the actual `maxMessageKeys = 2000` per receiver chain. -/
structure SessionGhostChainPBShort (qep : ℕ) (g : GhostState CryptoVerification.E2E.Bytes) :
    Prop where
  epoch_le : g.epoch ≤ qep + 2
  chainEpochs_len : g.chainEpochs.length ≤ 5
  chainEpochs_le : ∀ e ∈ g.chainEpochs, e ≤ qep + 2
  pq_len : g.session.pqRatchetState.length ≤ 352000
  recv_len : g.session.receiverChains.length ≤ 5
  recv_keys : ∀ rc ∈ g.session.receiverChains,
    rc.messageKeys.length ≤ maxMessageKeys ∧ ∀ mk ∈ rc.messageKeys, mk.seed.length ≤ 32

theorem SessionGhostShort.toChainPB {qep : ℕ} {g : GhostState CryptoVerification.E2E.Bytes}
    (hg : SessionGhostShort qep g) : SessionGhostChainPBShort qep g :=
  ⟨hg.epoch_le, hg.chainEpochs_len, hg.chainEpochs_le, by have := hg.pq_len; omega,
    hg.recv_len, hg.recv_keys⟩

/-- Boundedness invariant on CLI `BinState` records (`≤ 768,000`-byte serialized `SessionRecord`
at `maxMessageKeys = 2000` + SPQR `ChainPB`, `≤ 5` tracked receiver-chain epochs, `epoch ≤ qep + 2`). -/
structure CliBinStateShort (qep : ℕ) (bs : BinState) : Prop where
  bytes_len : bs.bytes.length ≤ 768000
  epoch_le : bs.epochs.epoch ≤ qep + 2
  chains_len : bs.epochs.chains.length ≤ 5
  chains_le : ∀ e ∈ bs.epochs.chains, e.2 ≤ qep + 2

private theorem encode_epoch_le {qep e : ℕ} (he : e ≤ qep + 2) :
    (BitCodec.encode e).length ≤ 2 * Nat.log 2 (qep + 1) + 8 := by
  have h1 := encode_nat_len_le e
  have hsub : e + 1 ≤ 4 * (qep + 1) := by omega
  have hlog1 : Nat.log 2 (e + 1) ≤ Nat.log 2 (4 * (qep + 1)) := Nat.log_mono_right hsub
  have hlogStep1 : Nat.log 2 (2 * (qep + 1)) = Nat.log 2 (qep + 1) + 1 := by
    rw [Nat.mul_comm, Nat.log_mul_base (by decide) (by omega)]
  have hlogStep2 : Nat.log 2 (4 * (qep + 1)) = Nat.log 2 (qep + 1) + 2 := by
    rw [show 4 * (qep + 1) = (2 * (qep + 1)) * 2 by ring,
      Nat.log_mul_base (by decide) (by omega), hlogStep1]
  omega

private theorem encode_ghostState_of_pqBound {qep pqMax : ℕ}
    {g : GhostState CryptoVerification.E2E.Bytes}
    (hEpoch : g.epoch ≤ qep + 2) (hCeLen : g.chainEpochs.length ≤ 5)
    (hCeLe : ∀ e ∈ g.chainEpochs, e ≤ qep + 2)
    (hPqLen : g.session.pqRatchetState.length ≤ pqMax)
    (hRecvLen : g.session.receiverChains.length ≤ 5)
    (hRecvKeys : ∀ rc ∈ g.session.receiverChains,
      rc.messageKeys.length ≤ maxMessageKeys ∧ ∀ mk ∈ rc.messageKeys, mk.seed.length ≤ 32) :
    (BitCodec.encode g).length ≤
      3225000 + 9 * pqMax + 64 * (Nat.log 2 (qep + 1) + 1) := by
  have hepBits := encode_epoch_le hEpoch
  have hceList : (BitCodec.encode g.chainEpochs).length ≤
      (2 * Nat.log 2 (qep + 1) + 9) * 5 + 1 := by
    have hle := encode_list_len_le (2 * Nat.log 2 (qep + 1) + 8) g.chainEpochs
      (fun e he => encode_epoch_le (hCeLe e he))
    rw [show 2 * Nat.log 2 (qep + 1) + 8 + 1 = 2 * Nat.log 2 (qep + 1) + 9 by omega] at hle
    have := Nat.mul_le_mul_left (2 * Nat.log 2 (qep + 1) + 9) hCeLen
    omega
  have hscBits : (BitCodec.encode g.session.senderChain).length ≤ 801 := by
    refine encode_option_len_le _ 800 fun sc _ => ?_
    change (BitCodec.encode ((sc.ratchetKey.publicKey, sc.ratchetKey.privateKey),
      (sc.chainKey.key, sc.chainKey.index))).length ≤ 800
    simp only [encode_prod_len, encode_publicKey_len, encode_privateKey_len, encode_bitvec_len]
    omega
  have hrcElem : ∀ rc ∈ g.session.receiverChains, (BitCodec.encode rc).length ≤ 644600 := by
    intro rc hrc
    obtain ⟨hmLen, hmSeed⟩ := hRecvKeys rc hrc
    have hmkMax : maxMessageKeys = 2000 := rfl
    have hmkElem : ∀ mke ∈ rc.messageKeys, (BitCodec.encode mke).length ≤ 321 := by
      intro mke hmk
      change (BitCodec.encode (mke.seed, mke.counter)).length ≤ 321
      rw [encode_prod_len, encode_bv8_list_len, encode_bitvec_len]
      dsimp only
      have := hmSeed mke hmk; omega
    have hmkList := encode_list_len_le 321 rc.messageKeys hmkElem
    have hck : (BitCodec.encode rc.chainKey).length ≤ 289 := by
      refine encode_option_len_le _ 288 fun ck _ => ?_
      change (BitCodec.encode (ck.key, ck.index)).length ≤ 288
      rw [encode_prod_len, encode_bitvec_len, encode_bitvec_len]
    change (BitCodec.encode (rc.senderRatchetKey, rc.chainKey, rc.messageKeys)).length ≤ 644600
    rw [encode_prod_len, encode_prod_len, encode_publicKey_len]
    dsimp only at *
    omega
  have hrcList : (BitCodec.encode g.session.receiverChains).length ≤ 3223006 := by
    have hle := encode_list_len_le 644600 g.session.receiverChains hrcElem
    have := Nat.mul_le_mul_left 644601 hRecvLen
    omega
  have hremId : (BitCodec.encode g.session.remoteIdentity).length ≤ 257 := by
    refine encode_option_len_le _ 256 fun ik _ => ?_
    rw [encode_identityKey_len]
  have hpqBits : (BitCodec.encode g.session.pqRatchetState).length ≤ 9 * pqMax + 1 := by
    rw [encode_bv8_list_len]; omega
  have hsessBits : (BitCodec.encode g.session).length ≤ 3224800 + 9 * pqMax := by
    change (BitCodec.encode (g.session.sessionVersion, g.session.localIdentity,
      g.session.remoteIdentity, g.session.rootKey, g.session.previousCounter,
      g.session.senderChain, g.session.receiverChains, g.session.pendingPreKey,
      g.session.pqRatchetState)).length ≤ 3224800 + 9 * pqMax
    simp only [encode_prod_len, encode_bitvec_len, encode_identityKey_len, encode_bool_len]
    omega
  change (BitCodec.encode (g.party, g.session, g.epoch, g.chainEpochs)).length ≤ _
  simp only [encode_prod_len, encode_party_len]
  omega

/-- **Tight V1 `.corr` snapshot bound (`< 2 ^ 22` base bits):** any `SessionGhostShort qep g`
(`maxMessageKeys = 2000`, `pqRatchetState ≤ 64,000` bytes) encodes in at most
`sessionGhostV1CorrBound qep = 2 ^ 22 + 64 * (Nat.log 2 (qep + 1) + 1)` bits. -/
theorem encode_ghostState_le_v1CorrBound {qep : ℕ} {g : GhostState CryptoVerification.E2E.Bytes}
    (hg : SessionGhostShort qep g) :
    (BitCodec.encode g).length ≤ sessionGhostV1CorrBound qep := by
  have h := encode_ghostState_of_pqBound hg.epoch_le hg.chainEpochs_len hg.chainEpochs_le
    hg.pq_len hg.recv_len hg.recv_keys
  unfold sessionGhostV1CorrBound; omega

/-- **Tight SPQR `ChainPB` `.corr` snapshot bound (`< 2 ^ 23` base bits):** any
`SessionGhostChainPBShort qep g` (`maxMessageKeys = 2000`, `pqRatchetState ≤ 352,000` bytes)
encodes in at most `sessionCorrAnsBound qep = 2 ^ 23 + 64 * (Nat.log 2 (qep + 1) + 1)` bits. -/
theorem encode_ghostState_chainPB_le_corrBound {qep : ℕ}
    {g : GhostState CryptoVerification.E2E.Bytes} (hg : SessionGhostChainPBShort qep g) :
    (BitCodec.encode g).length ≤ sessionCorrAnsBound qep := by
  have h := encode_ghostState_of_pqBound hg.epoch_le hg.chainEpochs_len hg.chainEpochs_le
    hg.pq_len hg.recv_len hg.recv_keys
  unfold sessionCorrAnsBound; omega

/-- **Tight CLI `BinState` `.corr` snapshot bound (`< 2 ^ 23` base bits):** any
`CliBinStateShort qep bs` (`bytes ≤ 768,000` bytes) encodes in at most
`sessionCorrAnsBound qep = 2 ^ 23 + 64 * (Nat.log 2 (qep + 1) + 1)` bits. -/
theorem encode_binState_le_corrBound {qep : ℕ} {bs : BinState} (hb : CliBinStateShort qep bs) :
    (BitCodec.encode bs).length ≤ sessionCorrAnsBound qep := by
  have hepBits := encode_epoch_le hb.epoch_le
  have hchElem : ∀ e ∈ bs.epochs.chains,
      (BitCodec.encode e).length ≤ 2 * Nat.log 2 (qep + 1) + 272 := by
    intro e he
    rw [encode_prod_len, encode_publicKey_len]
    have := encode_epoch_le (hb.chains_le e he)
    omega
  have hchList : (BitCodec.encode bs.epochs.chains).length ≤
      (2 * Nat.log 2 (qep + 1) + 273) * 5 + 1 := by
    have hle := encode_list_len_le (2 * Nat.log 2 (qep + 1) + 272) bs.epochs.chains hchElem
    rw [show 2 * Nat.log 2 (qep + 1) + 272 + 1 = 2 * Nat.log 2 (qep + 1) + 273 by omega] at hle
    have := Nat.mul_le_mul_left (2 * Nat.log 2 (qep + 1) + 273) hb.chains_len
    omega
  have hepochs : (BitCodec.encode bs.epochs).length ≤
      12 * Nat.log 2 (qep + 1) + 1374 := by
    change (BitCodec.encode (bs.epochs.epoch, bs.epochs.chains)).length ≤ _
    rw [encode_prod_len]; dsimp only; omega
  have hbytes : (BitCodec.encode bs.bytes).length ≤ 6912001 := by
    rw [encode_bv8_list_len]; have := hb.bytes_len; omega
  change (BitCodec.encode (bs.party, bs.bytes, bs.epochs)).length ≤ sessionCorrAnsBound qep
  simp only [encode_prod_len, encode_party_len]
  unfold sessionCorrAnsBound; omega

/-- **Any bounded `GhostState Bytes` encodes in strictly fewer than
`2 ^ 26 + 64 * (Nat.log 2 (qep + 1) + 1)` bits** (corollary of `encode_ghostState_le_v1CorrBound`). -/
theorem encode_ghostState_le_slack {qep : ℕ} {g : GhostState CryptoVerification.E2E.Bytes}
    (hg : SessionGhostShort qep g) :
    (BitCodec.encode g).length ≤ 2 ^ 26 + 64 * (Nat.log 2 (qep + 1) + 1) := by
  have h := encode_ghostState_le_v1CorrBound hg
  unfold sessionGhostV1CorrBound at h; omega

private theorem encode_recvResult_le {ℓ qep t i : ℕ} {m? : Option (Plain ℓ)}
    (ht : t ≤ qep + 2) (hi : i < 2 ^ 32) :
    (BitCodec.encode (some (RecvResult.accepted t i m?))).length ≤
      8 * ℓ + 100 + 2 * Nat.log 2 (qep + 1) := by
  have htB := encode_epoch_le ht
  have hiB : (BitCodec.encode i).length ≤ 70 := by
    have h1 := encode_nat_len_le i
    have hlog : Nat.log 2 (i + 1) < 33 :=
      Nat.log_lt_of_lt_pow (by positivity) (by omega : i + 1 < 2 ^ 33)
    omega
  have hmB : (BitCodec.encode m?).length ≤ 1 + 8 * ℓ :=
    encode_option_len_le m? (8 * ℓ) fun m _ => (encode_plain_len ℓ m).le
  change (BitCodec.encode (some (some (t, i, m?)))).length ≤ _
  rw [encode_option_some_len, encode_option_some_len, encode_prod_len, encode_prod_len]
  dsimp only at *
  omega

/-- **Per-query game-side `ShortAnsAt` for `SessGA ℓ` at `sessGameAnsBudget ℓ qep`:**
every honest `SM.spec` response (bounded ciphertext `≤ 2 * ℓ + 20000` bytes on `transmit`/`chall`,
`RecvResult` at `t ≤ qep + 2` and `i < 2 ^ 32` on `deliver`/`inject`, and
`SessionGhostChainPBShort qep g` at `maxMessageKeys = 2000` on `corr`) satisfies
`ShortAnsAt (SessGA ℓ) (sessGameAnsBudget ℓ qep) q r`. -/
theorem smResp_shortAnsAt_sessGameAnsBudget (ℓ qep : ℕ) (q : (SessGA ℓ).Domain)
    (r : (SessGA ℓ).Range q)
    (hResp : match q, r with
      | .inl (.inl (.inl (.inl _))), some ct => ct.length ≤ 2 * ℓ + 20000
      | .inl (.inl (.inl (.inr _))), some ct => ct.length ≤ 2 * ℓ + 20000
      | .inl (.inl (.inr _)), some (.accepted t i _) => t ≤ qep + 2 ∧ i < 2 ^ 32
      | .inl (.inr _), some (.accepted t i _) => t ≤ qep + 2 ∧ i < 2 ^ 32
      | .inr _, some g => SessionGhostChainPBShort qep g
      | _, _ => True) :
    ShortAnsAt (SessGA ℓ) (sessGameAnsBudget ℓ qep) q r := by
  have hEq : sessGameAnsBudget ℓ qep =
      ansBudgetSum (ansBudgetSum (ansBudgetSum (ansBudgetSum
        (fun _ => 128 * ℓ + 2 ^ 27) (fun _ => 128 * ℓ + 2 ^ 27))
        (fun _ => 8 * ℓ + 1024 + 2 * (Nat.log 2 (qep + 1) + 1)))
        (fun _ => 8 * ℓ + 1024 + 2 * (Nat.log 2 (qep + 1) + 1)))
        (fun _ => 128 * ℓ + 2 ^ 27 + 64 * (Nat.log 2 (qep + 1) + 1)) := by
    funext x; rcases x with (((x | x) | x) | x) | x <;> rfl
  rw [hEq]
  rcases q with (((q | q) | q) | q) | q
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff,
      shortAnsAt_sum_inl_iff, shortAnsAt_singleOracleSigma_iff]
    rcases r with _ | ct
    · simp only [BitCodec.encode, List.length_singleton]; omega
    · rw [encode_option_some_len, encode_bv8_list_len]; dsimp only at hResp; omega
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff,
      shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff]
    rcases r with _ | ct
    · simp only [BitCodec.encode, List.length_singleton]; omega
    · rw [encode_option_some_len, encode_bv8_list_len]; dsimp only at hResp; omega
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inr_iff,
      shortAnsAt_singleOracleSigma_iff]
    rcases r with _ | (_ | ⟨t, i, m?⟩)
    · simp [BitCodec.encode]; omega
    · simp [BitCodec.encode]; omega
    · have h := encode_recvResult_le (ℓ := ℓ) (m? := m?) hResp.1 hResp.2; omega
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff]
    rcases r with _ | (_ | ⟨t, i, m?⟩)
    · simp [BitCodec.encode]; omega
    · simp [BitCodec.encode]; omega
    · have h := encode_recvResult_le (ℓ := ℓ) (m? := m?) hResp.1 hResp.2; omega
  · rw [shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff]
    rcases r with _ | g
    · simp [BitCodec.encode]; omega
    · rw [encode_option_some_len]
      have hg := encode_ghostState_chainPB_le_corrBound hResp
      unfold sessionCorrAnsBound at hg; omega

/-- **Game-side `ShortAns` for `SessGA ℓ` at `sessionGameAnsBound ℓ qep n`:**
every honest `SM.spec` response satisfies `ShortAns (SessGA ℓ) (sessionGameAnsBound ℓ qep n) q r`
for all `n` (with `SessionGhostShort` at `maxMessageKeys = 2000` on `corr`). -/
theorem smResp_shortAns_sessionGameAnsBound (ℓ qep n : ℕ) (q : (SessGA ℓ).Domain)
    (r : (SessGA ℓ).Range q)
    (hResp : match q, r with
      | .inl (.inl (.inl (.inl _))), some ct => ct.length ≤ 2 * ℓ + 20000
      | .inl (.inl (.inl (.inr _))), some ct => ct.length ≤ 2 * ℓ + 20000
      | .inl (.inl (.inr _)), some (.accepted t i _) => t ≤ qep + 2 ∧ i < 2 ^ 32
      | .inl (.inr _), some (.accepted t i _) => t ≤ qep + 2 ∧ i < 2 ^ 32
      | .inr _, some g => SessionGhostShort qep g
      | _, _ => True) :
    ShortAns (SessGA ℓ) (sessionGameAnsBound ℓ qep n) q r := by
  have hEq : (fun _ : (SessGA ℓ).Domain => sessionGameAnsBound ℓ qep n) =
      ansBudgetSum (ansBudgetSum (ansBudgetSum (ansBudgetSum
        (fun _ => sessionGameAnsBound ℓ qep n) (fun _ => sessionGameAnsBound ℓ qep n))
        (fun _ => sessionGameAnsBound ℓ qep n)) (fun _ => sessionGameAnsBound ℓ qep n))
        (fun _ => sessionGameAnsBound ℓ qep n) := by
    funext x; rcases x with (((x | x) | x) | x) | x <;> rfl
  unfold ShortAns
  rw [hEq]
  rcases q with (((q | q) | q) | q) | q
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff,
      shortAnsAt_sum_inl_iff, shortAnsAt_singleOracleSigma_iff]
    rcases r with _ | ct
    · simp [BitCodec.encode, sessionGameAnsBound, sessionAnsSlack]; omega
    · rw [encode_option_some_len, encode_bv8_list_len]
      dsimp only at hResp
      unfold sessionGameAnsBound sessionAnsSlack; omega
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff,
      shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff]
    rcases r with _ | ct
    · simp [BitCodec.encode, sessionGameAnsBound, sessionAnsSlack]; omega
    · rw [encode_option_some_len, encode_bv8_list_len]
      dsimp only at hResp
      unfold sessionGameAnsBound sessionAnsSlack; omega
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inr_iff,
      shortAnsAt_singleOracleSigma_iff]
    rcases r with _ | (_ | ⟨t, i, m?⟩)
    · simp [BitCodec.encode, sessionGameAnsBound, sessionAnsSlack]; omega
    · simp [BitCodec.encode, sessionGameAnsBound, sessionAnsSlack]; omega
    · have h := encode_recvResult_le (ℓ := ℓ) (m? := m?) hResp.1 hResp.2
      unfold sessionGameAnsBound sessionAnsSlack; omega
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff]
    rcases r with _ | (_ | ⟨t, i, m?⟩)
    · simp [BitCodec.encode, sessionGameAnsBound, sessionAnsSlack]; omega
    · simp [BitCodec.encode, sessionGameAnsBound, sessionAnsSlack]; omega
    · have h := encode_recvResult_le (ℓ := ℓ) (m? := m?) hResp.1 hResp.2
      unfold sessionGameAnsBound sessionAnsSlack; omega
  · rw [shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff]
    rcases r with _ | g
    · simp [BitCodec.encode, sessionGameAnsBound, sessionAnsSlack]; omega
    · rw [encode_option_some_len]
      have hg := encode_ghostState_le_slack hResp
      dsimp only at *
      unfold sessionGameAnsBound sessionAnsSlack; omega

/-- Honest `KeyIndState` entry-length invariant preserved by both `pqxdhKeyIndImpl1KeyRo` and
`pqxdhKeyIndImpl1KeyReal` (starting from `KeyIndState.empty`). -/
structure KeyIndStateShort {S : Setup} (st : KeyIndState S) : Prop where
  prins : ∀ p ∈ st.principals, p.2.secIKA0.length ≤ 32 ∧ p.2.ikAPk.length ≤ 32 ∧
    p.2.secIKAsign.length ≤ 32 ∧ p.2.ikSignPk.length ≤ 32
  spks : ∀ b ∈ st.spkBundles, b.2.spkSk.length ≤ 32 ∧ b.2.spkPk.length ≤ 32 ∧
    b.2.spkSig.length ≤ 64 ∧ b.2.pqspkPk.length ≤ 1568 ∧ b.2.pqspkSig.length ≤ 64
  opks : ∀ o ∈ st.opkEntries, o.2.opkSk.length ≤ 32 ∧ o.2.opkPk.length ≤ 32
  sess : ∀ e ∈ st.sessions, e.drKeyReal.rootKey.length ≤ 32 ∧ e.drKeyReal.chainKey.length ≤ 32 ∧
    e.drKeyReal.pqrKey.length ≤ 32 ∧ e.drKeyRand.rootKey.length ≤ 32 ∧
    e.drKeyRand.chainKey.length ≤ 32 ∧ e.drKeyRand.pqrKey.length ≤ 32
  resps : ∀ r ∈ st.respSessions, r.drKeyReal.rootKey.length ≤ 32 ∧
    r.drKeyReal.chainKey.length ≤ 32 ∧ r.drKeyReal.pqrKey.length ≤ 32 ∧
    r.drKeyRand.rootKey.length ≤ 32 ∧ r.drKeyRand.chainKey.length ≤ 32 ∧
    r.drKeyRand.pqrKey.length ≤ 32
  ro : ∀ c ∈ st.roCache, c.2.rootKey.length ≤ 32 ∧ c.2.chainKey.length ≤ 32 ∧
    c.2.pqrKey.length ≤ 32

theorem keyIndStateShort_empty (S : Setup) (secb : Bool) :
    KeyIndStateShort (KeyIndState.empty S secb) :=
  ⟨by simp [KeyIndState.empty], by simp [KeyIndState.empty], by simp [KeyIndState.empty],
   by simp [KeyIndState.empty], by simp [KeyIndState.empty], by simp [KeyIndState.empty]⟩

/-- Any non-`dhSecretsResp` `KeyIndResponse` with nominal field lengths encodes in `< 17,000` bits
(`≤ ramWireMin = 2 ^ 16 ≤ n` and `≤ 2 ^ 17 = keyIndAnsBudget S q`). -/
theorem keyIndResponse_shortAns_of_nominal (S : Setup) {n : ℕ} (hn : ramWireMin ≤ n)
    (q : KeyIndQuery S) (r : KeyIndResponse)
    (hr : match r with
      | .noneResp | .acceptFreshResp => True
      | .initPrinResp a b | .corrResp a b => a.length ≤ 32 ∧ b.length ≤ 32
      | .pkResp pk | .spkSkResp pk => pk.length ≤ 32
      | .drKeyResp dk => dk.rootKey.length ≤ 32 ∧ dk.chainKey.length ≤ 32 ∧ dk.pqrKey.length ≤ 32
      | .hdrResp h => h.ikAPk.length ≤ 32 ∧ h.ekAPk.length ≤ 32 ∧ h.kemCt.length ≤ 1568
      | .initUnfreshResp dk h =>
          dk.rootKey.length ≤ 32 ∧ dk.chainKey.length ≤ 32 ∧ dk.pqrKey.length ≤ 32 ∧
          h.ikAPk.length ≤ 32 ∧ h.ekAPk.length ≤ 32 ∧ h.kemCt.length ≤ 1568
      | .bundleResp b =>
          b.ikB.length ≤ 32 ∧ b.spkB.length ≤ 32 ∧ b.spkSig.length ≤ 64 ∧
          (∀ p, b.opkB? = some p → p.2.length ≤ 32) ∧ b.pqspkB.length ≤ 1568 ∧
          b.pqspkSig.length ≤ 64
      | .dhSecretsResp _ _ _ _ => False) :
    ShortAns (keyIndSpec S) n q r ∧ ShortAnsAt (keyIndSpec S) (keyIndAnsBudget S) q r := by
  have hlen : (BitCodec.encode r).length ≤ 17000 := by
    have hopt32 : ∀ o : Option UInt32, (enc o).length ≤ 33 := fun o => by
      rcases o with _ | u
      · simp [enc, BitCodec.encode]
      · change (true :: BitCodec.encode u).length ≤ 33
        simp [encode_uint32_pqxdh_len]
    cases r with
    | noneResp =>
        change (enc (0 : Nat)).length ≤ 17000
        have := enc_nat_len_le_12 (k := 0) (by decide); omega
    | acceptFreshResp =>
        change (enc (7 : Nat)).length ≤ 17000
        have := enc_nat_len_le_12 (k := 7) (by decide); omega
    | initPrinResp a b =>
        change (enc (1 : Nat) ++ enc a ++ enc b).length ≤ 17000
        have ht := enc_nat_len_le_12 (k := 1) (by decide)
        simp only [List.length_append, enc, encode_bytes_len] at ht ⊢; omega
    | pkResp pk =>
        change (enc (2 : Nat) ++ enc pk).length ≤ 17000
        have ht := enc_nat_len_le_12 (k := 2) (by decide)
        simp only [List.length_append, enc, encode_bytes_len] at ht ⊢; omega
    | corrResp a b =>
        change (enc (3 : Nat) ++ enc a ++ enc b).length ≤ 17000
        have ht := enc_nat_len_le_12 (k := 3) (by decide)
        simp only [List.length_append, enc, encode_bytes_len] at ht ⊢; omega
    | spkSkResp sk =>
        change (enc (10 : Nat) ++ enc sk).length ≤ 17000
        have ht := enc_nat_len_le_12 (k := 10) (by decide)
        simp only [List.length_append, enc, encode_bytes_len] at ht ⊢; omega
    | drKeyResp dk =>
        change (enc (8 : Nat) ++ (enc dk.rootKey ++ enc dk.chainKey ++ enc dk.pqrKey)).length ≤ 17000
        have ht := enc_nat_len_le_12 (k := 8) (by decide)
        simp only [List.length_append, enc, encode_bytes_len] at ht ⊢; omega
    | hdrResp h =>
        change (enc (5 : Nat) ++ (enc h.ikAPk ++ enc h.ekAPk ++ enc h.spkId ++ enc h.opkId? ++
          enc h.pqspkId ++ enc h.kemCt)).length ≤ 17000
        have ht := enc_nat_len_le_12 (k := 5) (by decide)
        have ho := hopt32 h.opkId?
        simp only [List.length_append, enc, encode_bytes_len, encode_uint32_pqxdh_len] at ht ho ⊢
        omega
    | initUnfreshResp dk h =>
        change (enc (6 : Nat) ++ (enc dk.rootKey ++ enc dk.chainKey ++ enc dk.pqrKey) ++
          (enc h.ikAPk ++ enc h.ekAPk ++ enc h.spkId ++ enc h.opkId? ++
            enc h.pqspkId ++ enc h.kemCt)).length ≤ 17000
        have ht := enc_nat_len_le_12 (k := 6) (by decide)
        have ho := hopt32 h.opkId?
        simp only [List.length_append, enc, encode_bytes_len, encode_uint32_pqxdh_len] at ht ho ⊢
        omega
    | bundleResp b =>
        obtain ⟨h1, h2, h3, hopk, h5, h6⟩ := hr
        have hopkB : (enc b.opkB?).length ≤ 323 := by
          rcases hop : b.opkB? with _ | ⟨uid, opk⟩
          · simp [enc, BitCodec.encode]
          · have hp := hopk (uid, opk) hop
            dsimp only at hp
            change (true :: (BitCodec.encode uid ++ BitCodec.encode opk)).length ≤ 323
            simp only [List.length_cons, List.length_append, encode_uint32_pqxdh_len,
              encode_bytes_len]
            omega
        change (enc (4 : Nat) ++ (enc b.ikB ++ enc b.spkId ++ enc b.spkB ++ enc b.spkSig ++
          enc b.opkB? ++ enc b.pqspkId ++ enc b.pqspkB ++ enc b.pqspkSig)).length ≤ 17000
        have ht := enc_nat_len_le_12 (k := 4) (by decide)
        simp only [List.length_append, enc, encode_bytes_len, encode_uint32_pqxdh_len] at ht hopkB ⊢
        omega
    | dhSecretsResp _ _ _ _ => exact False.elim hr
  unfold ramWireMin at hn
  refine ⟨?_, ?_⟩
  · unfold ShortAns
    rw [shortAnsAt_singleOracleSigma_iff]
    omega
  · rw [shortAnsAt_singleOracleSigma_iff]
    unfold keyIndAnsBudget; omega

/-- Nominal non-`dhSecretsResp` `KeyIndResponse` field-length predicate. -/
def KeyIndRespNominal : KeyIndResponse → Prop
  | .noneResp | .acceptFreshResp => True
  | .initPrinResp a b | .corrResp a b => a.length ≤ 32 ∧ b.length ≤ 32
  | .pkResp pk | .spkSkResp pk => pk.length ≤ 32
  | .drKeyResp dk => dk.rootKey.length ≤ 32 ∧ dk.chainKey.length ≤ 32 ∧ dk.pqrKey.length ≤ 32
  | .hdrResp h => h.ikAPk.length ≤ 32 ∧ h.ekAPk.length ≤ 32 ∧ h.kemCt.length ≤ 1568
  | .initUnfreshResp dk h =>
      dk.rootKey.length ≤ 32 ∧ dk.chainKey.length ≤ 32 ∧ dk.pqrKey.length ≤ 32 ∧
      h.ikAPk.length ≤ 32 ∧ h.ekAPk.length ≤ 32 ∧ h.kemCt.length ≤ 1568
  | .bundleResp b =>
      b.ikB.length ≤ 32 ∧ b.spkB.length ≤ 32 ∧ b.spkSig.length ≤ 64 ∧
      (∀ p, b.opkB? = some p → p.2.length ≤ 32) ∧ b.pqspkB.length ≤ 1568 ∧
      b.pqspkSig.length ≤ 64
  | .dhSecretsResp _ _ _ _ => False

/-- Helper SM per-query budget matching `modelGameAnsBudget`'s `.inr` arms. -/
private def modelSmBud (ℓ qep : ℕ) : (SessGA ℓ).Domain → ℕ
  | .inl (.inl (.inr _)) | .inl (.inr _) => 8 * ℓ + 1024 + 2 * (Nat.log 2 (qep + 1) + 1)
  | _ => 18 * ℓ + 2 ^ 26 + 64 * (Nat.log 2 (qep + 1) + 1)

/-- **Per-query game-side `ShortAnsAt` for Model `BhGA S ℓ` at `modelGameAnsBudget S ℓ qep`:**
every nominal `KeyInd` response, `startDR` session handle `< 2 ^ 32`, and bounded `SM` response
(with `RecvResult` in `8 * ℓ + 1024 + 2 * (Nat.log 2 (qep + 1) + 1)` on `deliver`/`inject` and
`SessionGhostChainPBShort` at `maxMessageKeys = 2000` on `corr`) fits in
`modelGameAnsBudget S ℓ qep`. -/
theorem modelResp_shortAnsAt_modelGameAnsBudget (S : Setup) (ℓ qep : ℕ)
    (q : (BhGA S ℓ).Domain) (r : (BhGA S ℓ).Range q)
    (hResp : match q, r with
      | .inl (.inl _), r => KeyIndRespNominal r
      | .inl (.inr _), some sid => sid < 2 ^ 32
      | .inl (.inr _), none => True
      | .inr (_, .inl (.inl (.inl (.inl _)))), some ct => ct.length ≤ 2 * ℓ + 20000
      | .inr (_, .inl (.inl (.inl (.inr _)))), some ct => ct.length ≤ 2 * ℓ + 20000
      | .inr (_, .inl (.inl (.inr _))), some (.accepted t i _) => t ≤ qep + 2 ∧ i < 2 ^ 32
      | .inr (_, .inl (.inr _)), some (.accepted t i _) => t ≤ qep + 2 ∧ i < 2 ^ 32
      | .inr (_, .inr _), some g => SessionGhostChainPBShort qep g
      | .inr _, _ => True) :
    ShortAnsAt (BhGA S ℓ) (modelGameAnsBudget S ℓ qep) q r := by
  have hEq : modelGameAnsBudget S ℓ qep =
      ansBudgetSum (ansBudgetSum (keyIndAnsBudget S) (fun _ => 2 ^ 17))
        (fun x => modelSmBud ℓ qep x.2) := by
    funext x; rcases x with (x | x) | ⟨_, (((x | x) | x) | x) | x⟩ <;> rfl
  rw [hEq]
  rcases q with (kq | dq) | ⟨i, sq⟩
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff]
    exact (keyIndResponse_shortAns_of_nominal S le_rfl kq r (by simpa [KeyIndRespNominal] using hResp)).2
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff]
    rcases r with _ | sid
    · simp [BitCodec.encode]
    · rw [encode_option_some_len]
      have h1 := encode_nat_len_le sid
      have hlog : Nat.log 2 (sid + 1) < 33 :=
        Nat.log_lt_of_lt_pow (by positivity) (by dsimp only at hResp; omega)
      omega
  · rw [shortAnsAt_sum_inr_iff, shortAnsAt_modelDrSigma_iff ℓ (modelSmBud ℓ qep) i sq r]
    have hEqS : modelSmBud ℓ qep =
        ansBudgetSum (ansBudgetSum (ansBudgetSum (ansBudgetSum
          (fun _ => 18 * ℓ + 2 ^ 26 + 64 * (Nat.log 2 (qep + 1) + 1))
          (fun _ => 18 * ℓ + 2 ^ 26 + 64 * (Nat.log 2 (qep + 1) + 1)))
          (fun _ => 8 * ℓ + 1024 + 2 * (Nat.log 2 (qep + 1) + 1)))
          (fun _ => 8 * ℓ + 1024 + 2 * (Nat.log 2 (qep + 1) + 1)))
          (fun _ => 18 * ℓ + 2 ^ 26 + 64 * (Nat.log 2 (qep + 1) + 1)) := by
      funext x; rcases x with (((x | x) | x) | x) | x <;> rfl
    rw [hEqS]
    rcases sq with (((sq | sq) | sq) | sq) | sq
    · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff,
        shortAnsAt_sum_inl_iff, shortAnsAt_singleOracleSigma_iff]
      rcases r with _ | ct
      · simp [BitCodec.encode]; omega
      · rw [encode_option_some_len, encode_bv8_list_len]; dsimp only at hResp; omega
    · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff,
        shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff]
      rcases r with _ | ct
      · simp [BitCodec.encode]; omega
      · rw [encode_option_some_len, encode_bv8_list_len]; dsimp only at hResp; omega
    · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inr_iff,
        shortAnsAt_singleOracleSigma_iff]
      rcases r with _ | (_ | ⟨t, j, m?⟩)
      · simp [BitCodec.encode]; omega
      · simp [BitCodec.encode]; omega
      · have h := encode_recvResult_le (ℓ := ℓ) (m? := m?) hResp.1 hResp.2; omega
    · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff]
      rcases r with _ | (_ | ⟨t, j, m?⟩)
      · simp [BitCodec.encode]; omega
      · simp [BitCodec.encode]; omega
      · have h := encode_recvResult_le (ℓ := ℓ) (m? := m?) hResp.1 hResp.2; omega
    · rw [shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff]
      rcases r with _ | g
      · simp [BitCodec.encode]; omega
      · rw [encode_option_some_len]
        have hg := encode_ghostState_chainPB_le_corrBound hResp
        unfold sessionCorrAnsBound at hg; omega

/-- Helper `ShortAnsAt` for CLI `cliGameSmSpec` under per-query `cliGameAnsBudget`'s SM arms. -/
private def cliSmBud (ℓ qep : ℕ) : (cliGameSmSpec ℓ (BitVec 512)).Domain → ℕ
  | .inl (.inl (.inl _)) => 18 * ℓ + 2 ^ 15
  | .inl (.inl (.inr _)) | .inl (.inr _) => 8 * ℓ + 1024 + 2 * (Nat.log 2 (qep + 1) + 1)
  | .inr _ => 18 * ℓ + 2 ^ 26 + 2 ^ 23 + 64 * (Nat.log 2 (qep + 1) + 1)

/-- Honest response-size predicate on `cliGameSmSpec ℓ (BitVec 512)`. -/
def CliSmRespShort (ℓ qep : ℕ) (sq : (cliGameSmSpec ℓ (BitVec 512)).Domain)
    (r : (cliGameSmSpec ℓ (BitVec 512)).Range sq) : Prop :=
  match sq, r with
  | .inl (.inl (.inl (.inl _))), some ct => ct.length ≤ 2 * ℓ + 2688
  | .inl (.inl (.inl (.inr _))), some ct => ct.length ≤ 2 * ℓ + 2688
  | .inl (.inl (.inr _)), some (.accepted t i _) => t ≤ qep + 2 ∧ i < 2 ^ 32
  | .inl (.inr _), some (.accepted t i _) => t ≤ qep + 2 ∧ i < 2 ^ 32
  | .inr _, some bs => CliBinStateShort qep bs
  | _, _ => True

private theorem cliSmResp_shortAnsAt (ℓ qep : ℕ)
    (sq : (cliGameSmSpec ℓ (BitVec 512)).Domain) (r : (cliGameSmSpec ℓ (BitVec 512)).Range sq)
    (hResp : CliSmRespShort ℓ qep sq r) :
    ShortAnsAt (cliGameSmSpec ℓ (BitVec 512)) (cliSmBud ℓ qep) sq r := by
  unfold CliSmRespShort at hResp
  have hEq : cliSmBud ℓ qep =
      ansBudgetSum (ansBudgetSum (ansBudgetSum (ansBudgetSum
        (fun _ => 18 * ℓ + 2 ^ 15) (fun _ => 18 * ℓ + 2 ^ 15))
        (fun _ => 8 * ℓ + 1024 + 2 * (Nat.log 2 (qep + 1) + 1)))
        (fun _ => 8 * ℓ + 1024 + 2 * (Nat.log 2 (qep + 1) + 1)))
        (fun _ => 18 * ℓ + 2 ^ 26 + 2 ^ 23 + 64 * (Nat.log 2 (qep + 1) + 1)) := by
    funext x; rcases x with (((x | x) | x) | x) | x <;> rfl
  rw [hEq]
  rcases sq with (((sq | sq) | sq) | sq) | sq
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff,
      shortAnsAt_sum_inl_iff, shortAnsAt_singleOracleSigma_iff]
    rcases r with _ | ct
    · simp only [BitCodec.encode, List.length_singleton]; omega
    · rw [encode_option_some_len, encode_bv8_list_len]; dsimp only at hResp; omega
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff,
      shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff]
    rcases r with _ | ct
    · simp only [BitCodec.encode, List.length_singleton]; omega
    · rw [encode_option_some_len, encode_bv8_list_len]; dsimp only at hResp; omega
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff, shortAnsAt_sum_inr_iff,
      shortAnsAt_singleOracleSigma_iff]
    rcases r with _ | (_ | ⟨t, j, m?⟩)
    · simp [BitCodec.encode]; omega
    · simp [BitCodec.encode]; omega
    · have h := encode_recvResult_le (ℓ := ℓ) (m? := m?) hResp.1 hResp.2; omega
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff]
    rcases r with _ | (_ | ⟨t, j, m?⟩)
    · simp [BitCodec.encode]; omega
    · simp [BitCodec.encode]; omega
    · have h := encode_recvResult_le (ℓ := ℓ) (m? := m?) hResp.1 hResp.2; omega
  · rw [shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff]
    rcases r with _ | bs
    · simp [BitCodec.encode]; omega
    · rw [encode_option_some_len]
      have hbs := encode_binState_le_corrBound hResp
      unfold sessionCorrAnsBound at hbs; omega

/-- **Per-query game-side `ShortAnsAt` for CLI `BhCliGA S ℓ` at `cliGameAnsBudget S ℓ qep`:**
every nominal `KeyInd` response (`≤ 2 ^ 17`), `startDR` session handle `< 2 ^ 32` (`≤ 512`),
CLI ciphertext (`≤ 2 * ℓ + 23000` bytes covering `wrapPreKeyWire`), `RecvResult` (`≤ 8 * ℓ + 1024 +
2 * (Nat.log 2 (qep + 1) + 1)`), and `CliBinStateShort` (`≤ 768,000` bytes at `maxMessageKeys =
2000`) satisfies `ShortAnsAt (BhCliGA S ℓ) (cliGameAnsBudget S ℓ qep) q r`. -/
theorem cliResp_shortAnsAt_cliGameAnsBudget (S : Setup) (ℓ qep : ℕ)
    (q : (BhCliGA S ℓ).Domain) (r : (BhCliGA S ℓ).Range q)
    (hResp : match q, r with
      | .inl (.inl _), r => KeyIndRespNominal r
      | .inl (.inr _), some sid => sid < 2 ^ 32
      | .inl (.inr _), none => True
      | .inr (_, sq), r => CliSmRespShort ℓ qep sq r) :
    ShortAnsAt (BhCliGA S ℓ) (cliGameAnsBudget S ℓ qep) q r := by
  have hEq : cliGameAnsBudget S ℓ qep =
      ansBudgetSum (ansBudgetSum (keyIndAnsBudget S) (fun _ => 512)) (fun x => cliSmBud ℓ qep x.2) := by
    funext x
    rcases x with (x | x) | ⟨_, (((x | x) | x) | x) | x⟩ <;> rfl
  rw [hEq]
  rcases q with (kq | dq) | ⟨i, sq⟩
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inl_iff]
    exact (keyIndResponse_shortAns_of_nominal S le_rfl kq r (by simpa [KeyIndRespNominal] using hResp)).2
  · rw [shortAnsAt_sum_inl_iff, shortAnsAt_sum_inr_iff, shortAnsAt_singleOracleSigma_iff]
    rcases r with _ | sid
    · simp [BitCodec.encode]
    · rw [encode_option_some_len]
      have h1 := encode_nat_len_le sid
      have hlog : Nat.log 2 (sid + 1) < 33 :=
        Nat.log_lt_of_lt_pow (by positivity) (by dsimp only at hResp; omega)
      omega
  · rw [shortAnsAt_sum_inr_iff, shortAnsAt_cliDrSigma_iff ℓ (cliSmBud ℓ qep) i sq r]
    exact cliSmResp_shortAnsAt ℓ qep sq r (by dsimp only at hResp; exact hResp)

/-- **Game-side `ShortAns` for `Auth` (`authWireMin = 2 ^ 19 ≤ n`):** on any `AuthQuery S` with
`(BitCodec.encode q).length ≤ n`, every nominal `AuthResponse` (under `SpqrOutBounded P`, so
`pqRatchetMsg.length ≤ 8192`, `m0.length = m1.length` on `send*`, and `pt.length ≤ aeadCt.length`
on `recv*`) satisfies `ShortAns (authSpec S) n q r`. -/
theorem authResponse_shortAns_of_queryFit (S : Setup) {n : ℕ} (hn : authWireMin ≤ n)
    (q : AuthQuery S) (hq : (BitCodec.encode q).length ≤ n) (r : AuthResponse)
    (hr : match q, r with
      | _, .noneResp | _, .recvHonestResp => True
      | _, .initPrinResp a b | _, .corrResp a b | _, .rootKdfResp a b =>
          a.length ≤ 32 ∧ b.length ≤ 32
      | _, .pkResp pk => pk.length ≤ 32
      | _, .drKeyResp dk =>
          dk.rootKey.length ≤ 32 ∧ dk.chainKey.length ≤ 32 ∧ dk.pqrKey.length ≤ 32
      | _, .bundleResp b =>
          b.ikB.length ≤ 32 ∧ b.spkB.length ≤ 32 ∧ b.spkSig.length ≤ 64 ∧
          (∀ p, b.opkB? = some p → p.2.length ≤ 32) ∧ b.pqspkB.length ≤ 1568 ∧
          b.pqspkSig.length ≤ 64
      | .sendOPK _ _ _ m0 m1, .sendFreshResp m
      | .sendNoOPK _ _ _ m0 m1, .sendFreshResp m =>
          m0.length = m1.length ∧ m.hdr.ikAPk.length ≤ 32 ∧ m.hdr.ekAPk.length ≤ 32 ∧
          m.hdr.kemCt.length ≤ 1568 ∧ m.ephAPk.length ≤ 32 ∧ m.pqRatchetMsg.length ≤ 8192 ∧
          m.aeadCt.length ≤ m0.length + 24
      | .sendOPK _ _ _ m0 m1, .sendUnfreshResp dk rk ck m
      | .sendNoOPK _ _ _ m0 m1, .sendUnfreshResp dk rk ck m =>
          m0.length = m1.length ∧ dk.rootKey.length ≤ 32 ∧ dk.chainKey.length ≤ 32 ∧
          dk.pqrKey.length ≤ 32 ∧ rk.length ≤ 32 ∧ ck.length ≤ 32 ∧
          m.hdr.ikAPk.length ≤ 32 ∧ m.hdr.ekAPk.length ≤ 32 ∧ m.hdr.kemCt.length ≤ 1568 ∧
          m.ephAPk.length ≤ 32 ∧ m.pqRatchetMsg.length ≤ 8192 ∧ m.aeadCt.length ≤ m0.length + 24
      | .recvOPK _ _ _ msg, .recvUnfreshResp dk rk ck pt
      | .recvNoOPK _ _ _ msg, .recvUnfreshResp dk rk ck pt =>
          msg.hdr.kemCt.length = kyberCtLen ∧
          dk.rootKey.length ≤ 32 ∧ dk.chainKey.length ≤ 32 ∧ dk.pqrKey.length ≤ 32 ∧
          rk.length ≤ 32 ∧ ck.length ≤ 32 ∧ pt.length ≤ msg.aeadCt.length
      | _, _ => False) :
    ShortAns (authSpec S) n q r := by
  unfold ShortAns
  rw [shortAnsAt_singleOracleSigma_iff]
  unfold authWireMin at hn
  have hopt32 : ∀ o : Option UInt32, (enc o).length ≤ 33 := fun o => by
    rcases o with _ | u
    · simp [enc, BitCodec.encode]
    · change (true :: BitCodec.encode u).length ≤ 33
      simp [encode_uint32_pqxdh_len]
  cases r with
  | noneResp =>
      change (enc (0 : Nat)).length ≤ n
      have := enc_nat_len_le_12 (k := 0) (by decide); omega
  | recvHonestResp =>
      change (enc (7 : Nat)).length ≤ n
      have := enc_nat_len_le_12 (k := 7) (by decide); omega
  | initPrinResp a b =>
      change (enc (1 : Nat) ++ enc a ++ enc b).length ≤ n
      have ht := enc_nat_len_le_12 (k := 1) (by decide)
      simp only [List.length_append, enc, encode_bytes_len] at ht ⊢; omega
  | pkResp pk =>
      change (enc (2 : Nat) ++ enc pk).length ≤ n
      have ht := enc_nat_len_le_12 (k := 2) (by decide)
      simp only [List.length_append, enc, encode_bytes_len] at ht ⊢; omega
  | corrResp a b =>
      change (enc (3 : Nat) ++ enc a ++ enc b).length ≤ n
      have ht := enc_nat_len_le_12 (k := 3) (by decide)
      simp only [List.length_append, enc, encode_bytes_len] at ht ⊢; omega
  | rootKdfResp rk ck =>
      change (enc (10 : Nat) ++ enc rk ++ enc ck).length ≤ n
      have ht := enc_nat_len_le_12 (k := 10) (by decide)
      simp only [List.length_append, enc, encode_bytes_len] at ht ⊢; omega
  | drKeyResp dk =>
      change (enc (9 : Nat) ++ (enc dk.rootKey ++ enc dk.chainKey ++ enc dk.pqrKey)).length ≤ n
      have ht := enc_nat_len_le_12 (k := 9) (by decide)
      simp only [List.length_append, enc, encode_bytes_len] at ht ⊢; omega
  | bundleResp b =>
      obtain ⟨h1, h2, h3, hopk, h5, h6⟩ := hr
      have hopkB : (enc b.opkB?).length ≤ 323 := by
        rcases hop : b.opkB? with _ | ⟨uid, opk⟩
        · simp [enc, BitCodec.encode]
        · have hp := hopk (uid, opk) hop
          dsimp only at hp
          change (true :: (BitCodec.encode uid ++ BitCodec.encode opk)).length ≤ 323
          simp only [List.length_cons, List.length_append, encode_uint32_pqxdh_len,
            encode_bytes_len]
          omega
      change (enc (4 : Nat) ++ (enc b.ikB ++ enc b.spkId ++ enc b.spkB ++ enc b.spkSig ++
        enc b.opkB? ++ enc b.pqspkId ++ enc b.pqspkB ++ enc b.pqspkSig)).length ≤ n
      have ht := enc_nat_len_le_12 (k := 4) (by decide)
      simp only [List.length_append, enc, encode_bytes_len, encode_uint32_pqxdh_len] at ht hopkB ⊢
      omega
  | sendFreshResp m =>
      cases q <;> try exact False.elim hr
      all_goals
        rename_i u i b m0 m1
        obtain ⟨hmEq, h1, h2, h3, h4, h5, h6⟩ := hr
        have h2m0 : 18 * m0.length ≤ n := by
          first
          | change (enc (4 : Nat) ++ enc u ++ enc i ++ enc b ++ enc m0 ++ enc m1).length ≤ n at hq
          | change (enc (5 : Nat) ++ enc u ++ enc i ++ enc b ++ enc m0 ++ enc m1).length ≤ n at hq
          simp only [List.length_append, enc, encode_bytes_len, hmEq] at hq
          omega
        change (enc (5 : Nat) ++ ((enc m.hdr.ikAPk ++ enc m.hdr.ekAPk ++ enc m.hdr.spkId ++
          enc m.hdr.opkId? ++ enc m.hdr.pqspkId ++ enc m.hdr.kemCt) ++ enc m.ephAPk ++
          enc m.pqRatchetMsg ++ enc m.aeadCt)).length ≤ n
        have ht := enc_nat_len_le_12 (k := 5) (by decide)
        have ho := hopt32 m.hdr.opkId?
        simp only [List.length_append, enc, encode_bytes_len, encode_uint32_pqxdh_len] at ht ho ⊢
        omega
  | sendUnfreshResp dk rk ck m =>
      cases q <;> try exact False.elim hr
      all_goals
        rename_i u i b m0 m1
        obtain ⟨hmEq, hd1, hd2, hd3, hrk, hck, h1, h2, h3, h4, h5, h6⟩ := hr
        have h2m0 : 18 * m0.length ≤ n := by
          first
          | change (enc (4 : Nat) ++ enc u ++ enc i ++ enc b ++ enc m0 ++ enc m1).length ≤ n at hq
          | change (enc (5 : Nat) ++ enc u ++ enc i ++ enc b ++ enc m0 ++ enc m1).length ≤ n at hq
          simp only [List.length_append, enc, encode_bytes_len, hmEq] at hq
          omega
        change (enc (6 : Nat) ++ (enc dk.rootKey ++ enc dk.chainKey ++ enc dk.pqrKey) ++
          enc rk ++ enc ck ++ ((enc m.hdr.ikAPk ++ enc m.hdr.ekAPk ++ enc m.hdr.spkId ++
          enc m.hdr.opkId? ++ enc m.hdr.pqspkId ++ enc m.hdr.kemCt) ++ enc m.ephAPk ++
          enc m.pqRatchetMsg ++ enc m.aeadCt)).length ≤ n
        have ht := enc_nat_len_le_12 (k := 6) (by decide)
        have ho := hopt32 m.hdr.opkId?
        simp only [List.length_append, enc, encode_bytes_len, encode_uint32_pqxdh_len] at ht ho ⊢
        omega
  | recvUnfreshResp dk rk ck pt =>
      cases q <;> try exact False.elim hr
      all_goals
        rename_i k j idx msg
        obtain ⟨hkem, hd1, hd2, hd3, hrk, hck, hpt⟩ := hr
        have hctFit : 9 * 1568 + 9 * msg.aeadCt.length ≤ n := by
          first
          | change (enc (6 : Nat) ++ enc k ++ enc j ++ enc idx ++
              ((enc msg.hdr.ikAPk ++ enc msg.hdr.ekAPk ++ enc msg.hdr.spkId ++
                enc msg.hdr.opkId? ++ enc msg.hdr.pqspkId ++ enc msg.hdr.kemCt) ++
                enc msg.ephAPk ++ enc msg.pqRatchetMsg ++ enc msg.aeadCt)).length ≤ n at hq
          | change (enc (7 : Nat) ++ enc k ++ enc j ++ enc idx ++
              ((enc msg.hdr.ikAPk ++ enc msg.hdr.ekAPk ++ enc msg.hdr.spkId ++
                enc msg.hdr.opkId? ++ enc msg.hdr.pqspkId ++ enc msg.hdr.kemCt) ++
                enc msg.ephAPk ++ enc msg.pqRatchetMsg ++ enc msg.aeadCt)).length ≤ n at hq
          simp only [List.length_append, enc, encode_bytes_len, hkem, kyberCtLen] at hq
          omega
        change (enc (8 : Nat) ++ (enc dk.rootKey ++ enc dk.chainKey ++ enc dk.pqrKey) ++
          enc rk ++ enc ck ++ enc pt).length ≤ n
        have ht := enc_nat_len_le_12 (k := 8) (by decide)
        simp only [List.length_append, enc, encode_bytes_len] at ht ⊢
        omega
  | dhSecretsResp _ _ _ _ => exact False.elim hr

/-! ## 5. `modelPrims_spqrOutBounded` & Regression Refutations -/

/-- **`modelPrims X W` unconditionally satisfies `SpqrOutBounded`** (with `0` bytes of `stA`,
`pqMsg`, and `stB`). -/
theorem modelPrims_spqrOutBounded (X : UnreachedPqxdhPrimitives) (W : PEParams) :
    SpqrOutBounded (modelPrims X W) := by
  refine ⟨fun k r stA salt? pqMsg h => ?_, fun k m stB salt? h => ?_⟩
  · simp only [modelPrims, blockLevelPrims, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    simp
  · simp only [modelPrims, blockLevelPrims, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp

private theorem exists_list_len {α : Type} (x : α) : ∀ n : ℕ, ∃ l : List α, l.length = n
  | 0 => ⟨[], rfl⟩
  | n + 1 =>
      let ⟨l, hl⟩ := exists_list_len x n
      ⟨x :: l, by simp [hl]⟩

private theorem plain_nonempty : ∀ ℓ : ℕ, ∃ _ : Plain ℓ, True
  | 0 => ⟨List.Vector.nil, trivial⟩
  | ℓ + 1 =>
      let ⟨v, _⟩ := plain_nonempty ℓ
      ⟨List.Vector.cons 0#8 v, trivial⟩

/-- Inflating `spqrInitSend` / `spqrInitRecv` state outputs to any fixed byte list `zs`
(`zs.length = 40000`) preserves `CryptoWellFormedPrimitivesδ` and `KemDeltaCorrect` while
**escaping** `primAnsBudget (.spqrInitSend [] [])` (`360,000 > 262,172`): refutes omitting
`SpqrOutBounded` without allocating large concrete lists in the kernel. -/
def inflateSpqrWith (zs : SignalPqxdh.Bytes) (P : Primitives) : Primitives :=
  { P with
    spqrInitSend := fun _ _ => some (zs, none, [])
    spqrInitRecv := fun _ _ => some (zs, none) }

theorem inflateSpqr_preserves_cwf_and_escapes {P : Primitives} {δ : ℝ≥0∞}
    (hP : CryptoWellFormedPrimitivesδ P) (hKem : KemDeltaCorrect P δ) :
    ∃ (P' : Primitives) (ans : primSpec.Range (.spqrInitSend [] [])),
      CryptoWellFormedPrimitivesδ P' ∧
      KemDeltaCorrect P' δ ∧
      ans ∈ support (primImpl P' (.spqrInitSend [] [])) ∧
      ¬ ShortAnsAt primSpec primAnsBudget (.spqrInitSend [] []) ans := by
  obtain ⟨zs, hzs⟩ := exists_list_len (0 : UInt8) 40000
  refine ⟨inflateSpqrWith zs P, some (zs, none, []), ?_, hKem, by simp [primImpl, inflateSpqrWith], ?_⟩
  · exact {
      kemDecaps_isSome := hP.kemDecaps_isSome
      kemEncaps_isSome := hP.kemEncaps_isSome
      kemKeyGen_valid := hP.kemKeyGen_valid
      kemEncaps_len := hP.kemEncaps_len
      kemDecaps_len := hP.kemDecaps_len
      spqrInitSend_some := fun _ _ => rfl
      spqr_corr := fun _ _ _ _ _ h => by
        change some (zs, none, []) = some _ at h
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact ⟨zs, rfl⟩
      spqrInitRecv_salt_len := fun _ _ _ _ h => by
        change some (zs, none) = some _ at h
        obtain ⟨-, hnone⟩ := Prod.mk.inj (Option.some.inj h)
        cases hnone
      x25519_clamp := hP.x25519_clamp
      x25519Base_clamp := hP.x25519Base_clamp
      x25519_base_ne_zero := hP.x25519_base_ne_zero
      x25519_zero_iff := hP.x25519_zero_iff
      x25519_comm := hP.x25519_comm
      canon_base := hP.canon_base
      canon_x25519 := hP.canon_x25519
      pow8_idemp := hP.pow8_idemp
      pow8_x25519_comm := hP.pow8_x25519_comm
      ddh_consistent := hP.ddh_consistent
      ddh_consistent_left := hP.ddh_consistent_left
      ddh_symm := hP.ddh_symm
      isValidDhTriple_eq_ref := hP.isValidDhTriple_eq_ref
      x25519_pow8_congr := hP.x25519_pow8_congr
      x25519_congr_of_base_eq := hP.x25519_congr_of_base_eq
      canon_pow8_inj := hP.canon_pow8_inj
      x25519_len := hP.x25519_len
      x25519Base_len := hP.x25519Base_len
      pow8_len := hP.pow8_len
      isCanonical_eq_isCanonicalRef := hP.isCanonical_eq_isCanonicalRef
      sha512Compress_len := hP.sha512Compress_len
      sha512_eq_ref := hP.sha512_eq_ref
      sha512_len := hP.sha512_len
      sigPkGen_eq_x25519Base := hP.sigPkGen_eq_x25519Base
      scalarMul_len := hP.scalarMul_len
      scalarAdd_len := hP.scalarAdd_len
      scalarFromBytesModOrder_len := hP.scalarFromBytesModOrder_len
      scalarFromWide_len := hP.scalarFromWide_len
      compress_len := hP.compress_len
      sigVerify_eq_xeddsaVerifyRef := hP.sigVerify_eq_xeddsaVerifyRef
      sig_corr := hP.sig_corr
      sha256Compress_len := hP.sha256Compress_len
      hkdfDerive96_eq_ref := hP.hkdfDerive96_eq_ref
      rootCreateChain_eq_ref := hP.rootCreateChain_eq_ref
      chainKdfSeed_eq_ref := hP.chainKdfSeed_eq_ref
      chainKdfNext_eq_ref := hP.chainKdfNext_eq_ref
      deriveMsgKeys_eq_ref := hP.deriveMsgKeys_eq_ref
      aesEncBlock_len := hP.aesEncBlock_len
      aesDecBlock_len := hP.aesDecBlock_len
      aesBlock_corr := hP.aesBlock_corr
      aeadEnc_eq_ref := hP.aeadEnc_eq_ref
      aeadDec_eq_ref := hP.aeadDec_eq_ref
      aead_corr := hP.aead_corr
      ec_coll_bound := hP.ec_coll_bound
      x25519_inj_pow8 := hP.x25519_inj_pow8
      pow8_base_len := hP.pow8_base_len
      kem_coll_bound := hP.kem_coll_bound
      kemDecaps_len_reject := hP.kemDecaps_len_reject
      kemEncaps_len_reject := hP.kemEncaps_len_reject
    }
  · rw [shortAnsAt_sigmaCodec_iff]
    intro hShort
    have hq : (BitCodec.encode (PrimQuery.spqrInitSend [] [])).length ≤ 20 := by
      change (enc (14 : Nat) ++ enc ([] : SignalPqxdh.Bytes) ++
        enc ([] : SignalPqxdh.Bytes)).length ≤ 20
      have h14 : (enc (14 : Nat)).length ≤ 12 := by
        change (BitCodec.encode (14 : Nat)).length ≤ 12
        have h1 := encode_nat_len_le 14
        have h2 : Nat.log 2 (14 + 1) < 4 :=
          Nat.log_lt_of_lt_pow (by positivity) (by decide : 14 + 1 < 2 ^ 4)
        omega
      simp only [List.length_append, enc, encode_bytes_len, List.length_nil] at h14 ⊢
      omega
    change (BitCodec.encode
      (some (zs, (none : Option SignalPqxdh.Bytes), ([] : SignalPqxdh.Bytes)))).length ≤
      2 * (BitCodec.encode (PrimQuery.spqrInitSend [] [])).length + 2 ^ 18 at hShort
    rw [encode_option_some_len, encode_prod_len, encode_prod_len] at hShort
    dsimp only at hShort
    rw [encode_bytes_len, encode_option_none_len, encode_bytes_len, hzs] at hShort
    simp only [List.length_nil] at hShort
    omega

/-- **Regression refutation 1 (`spqrInitSend` vs `2 ^ 17`):** an `SpqrOutBounded`-compliant
response (`stA.length = pqMsg.length = 8128`) on `.spqrInitSend [] []` takes `146,310 > 2 ^ 17`
bits, refuting a flat `2 ^ 17` budget. -/
theorem refute_const_2pow17_on_spqrInitSend :
    ∃ zs : SignalPqxdh.Bytes,
      zs.length ≤ ([] : SignalPqxdh.Bytes).length + ([] : SignalPqxdh.Bytes).length + 8128 ∧
      ¬ ShortAnsAt primSpec (fun _ => 2 ^ 17) (.spqrInitSend [] []) (some (zs, none, zs)) := by
  obtain ⟨zs, hzs⟩ := exists_list_len (0 : UInt8) 8128
  refine ⟨zs, by rw [hzs]; simp, ?_⟩
  rw [shortAnsAt_sigmaCodec_iff]
  intro h
  change (BitCodec.encode (some (zs, (none : Option SignalPqxdh.Bytes), zs))).length ≤ 2 ^ 17 at h
  rw [encode_option_some_len, encode_prod_len, encode_prod_len] at h
  dsimp only at h
  rw [encode_bytes_len, encode_option_none_len, hzs] at h
  omega

/-- **Regression refutation 2 (`spqrBraidSend` vs `2 ^ 17`):** a `64,000`-byte V1 state in
`.spqrBraidSend` takes `> 576,000 > 2 ^ 17` bits, proving `2 ^ 20` is needed. -/
theorem refute_const_2pow17_on_spqrBraidSend (ℓ : ℕ) :
    ∃ zs : List (BitVec 8), zs.length = 64000 ∧
      ¬ ShortAnsAt (sessPrimSpec ℓ X25519Pt) (fun _ => 2 ^ 17)
          ⟨.spqr .spqrBraidSend, ([], 0#512)⟩ (false, some (zs, 0#64, none, [])) := by
  obtain ⟨zs, hzs⟩ := exists_list_len (0#8) 64000
  refine ⟨zs, hzs, fun h => ?_⟩
  rw [shortAnsAt_sessPrimSigma_iff] at h
  change (BitCodec.encode
    (false, some (zs, 0#64, (none : Option (BitVec 64 × BitVec 256)), ([] : List (BitVec 8))))).length ≤
    2 ^ 17 at h
  rw [encode_prod_len, encode_bool_len] at h
  dsimp only at h
  rw [encode_option_some_len, encode_prod_len, encode_prod_len, encode_prod_len] at h
  dsimp only at h
  rw [encode_bv8_list_len, encode_bitvec_len, encode_option_none_len, encode_bv8_list_len, hzs] at h
  simp only [List.length_nil] at h
  omega

/-- **Regression refutation 3 (`spqrNegotiateInit` vs `2 ^ 17`):** a `48,000`-byte V1 state in
`.spqrNegotiateInit` takes `> 432,000 > 2 ^ 17` bits, proving `2 ^ 20` is needed. -/
theorem refute_const_2pow17_on_spqrNegotiateInit (ℓ : ℕ) :
    ∃ zs : List (BitVec 8), zs.length = 48000 ∧
      ¬ ShortAnsAt (sessPrimSpec ℓ X25519Pt) (fun _ => 2 ^ 17)
          ⟨.spqr .spqrNegotiateInit, (0#8, 0#32, [])⟩ (false, some (some zs)) := by
  obtain ⟨zs, hzs⟩ := exists_list_len (0#8) 48000
  refine ⟨zs, hzs, fun h => ?_⟩
  rw [shortAnsAt_sessPrimSigma_iff] at h
  change (BitCodec.encode (false, some (some zs))).length ≤ 2 ^ 17 at h
  rw [encode_prod_len, encode_bool_len] at h
  dsimp only at h
  rw [encode_option_some_len, encode_option_some_len, encode_bv8_list_len, hzs] at h
  omega

/-- **Regression refutation 4 (`spqrChainFromVn` vs `2 ^ 20`):** a 4-link `spqrChainToV` output with
2,201 `prev` entries per direction takes `> 5,000,000 > 2 ^ 20` bits, proving `2 ^ 23` is needed. -/
theorem refute_const_2pow20_on_spqrChainFromVn (ℓ : ℕ) :
    ∃ prevs : List SpqrPrevEntryV, prevs.length = 2201 ∧
      let dir : SpqrDirV := (0#32, [], prevs, [])
      let lk : SpqrEpochLinkV := (some dir, some dir)
      let ch : SpqrChainV := (0#32, 0#64, List.replicate 4 lk, [], 0#64, none)
      ¬ ShortAnsAt (sessPrimSpec ℓ X25519Pt) (fun _ => 2 ^ 20)
          ⟨.spqr .spqrChainFromVn, ([], 0#32, 0#32, none)⟩ (some ch) := by
  obtain ⟨prevs, hprevs⟩ := exists_list_len ((0#32, 0#256) : SpqrPrevEntryV) 2201
  refine ⟨prevs, hprevs, ?_⟩
  intro dir lk ch h
  rw [shortAnsAt_sessPrimSigma_iff] at h
  change (BitCodec.encode (some ch)).length ≤ 2 ^ 20 at h
  have hent : ∀ e : SpqrPrevEntryV, (BitCodec.encode e).length = 288 := fun ⟨_, _⟩ => by
    rw [encode_prod_len, encode_bitvec_len, encode_bitvec_len]
  have hdir : 636000 ≤ (BitCodec.encode dir).length := by
    dsimp only [dir]
    rw [encode_prod_len, encode_prod_len, encode_prod_len]
    dsimp only
    rw [encode_bitvec_len, encode_bv8_list_len, encode_list_len_eq 288 hent, hprevs]
    simp only [List.length_nil]
    omega
  have hlk : 1272000 ≤ (BitCodec.encode lk).length := by
    dsimp only [lk]
    rw [encode_prod_len]
    dsimp only
    rw [encode_option_some_len]
    omega
  have h4 : 4 * 1272000 ≤ (BitCodec.encode (List.replicate 4 lk)).length := by
    change 4 * 1272000 ≤ (true :: (BitCodec.encode lk ++
      true :: (BitCodec.encode lk ++
      true :: (BitCodec.encode lk ++
      true :: (BitCodec.encode lk ++ [false]))))).length
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega
  rw [encode_option_some_len] at h
  dsimp only [ch] at h
  rw [encode_prod_len, encode_prod_len, encode_prod_len, encode_prod_len, encode_prod_len] at h
  dsimp only at h
  rw [encode_bitvec_len, encode_bitvec_len, encode_bv8_list_len, encode_option_none_len] at h
  simp only [List.length_nil] at h
  omega

/-- **Regression refutation 5 (`aes256CbcDec` without `9 * ℓ`):** at `ℓ = 10000`, decrypting a
16-byte ciphertext query `q` (`|encode q| < 600`) to `some (Plain 10000)` (`80,001` bits) escapes
`|encode q| + 2 ^ 16`, proving why `+ 9 * ℓ` is needed. -/
theorem refute_queryPlus2pow16_on_aes256CbcDec (ℓ : ℕ) (hℓ : ℓ = 10000) :
    ∃ (z16 : List (BitVec 8)) (v : Plain ℓ), z16.length = 16 ∧
      let q : SessPrimQuery ℓ X25519Pt := ⟨.sym .aes256CbcDec, (0#256, 0#128, z16)⟩
      ¬ ShortAnsAt (sessPrimSpec ℓ X25519Pt)
          (fun q' => (BitCodec.encode q').length + 2 ^ 16) q (some v) := by
  obtain ⟨z16, hz16⟩ := exists_list_len (0#8) 16
  obtain ⟨v, -⟩ := plain_nonempty ℓ
  refine ⟨z16, v, hz16, ?_⟩
  intro q h
  rw [shortAnsAt_sessPrimSigma_iff] at h
  have hq : (BitCodec.encode q).length ≤ 600 := by
    change (BitCodec.encode (SessOp.sym .aes256CbcDec) ++
      BitCodec.encode (0#256, 0#128, z16)).length ≤ 600
    have hop : (BitCodec.encode (SessOp.sym .aes256CbcDec)).length ≤ 32 := by
      change (BitCodec.encode (0 : Nat) ++
        BitCodec.encode (SessionPrim.symOpList.idxOf .aes256CbcDec + 1)).length ≤ 32
      have hidx : SessionPrim.symOpList.idxOf .aes256CbcDec + 1 ≤ 11 := by
        have := List.idxOf_le_length (a := ReductionDsl.AtomicSymOp.aes256CbcDec)
          (l := SessionPrim.symOpList)
        have hlen : SessionPrim.symOpList.length = 10 := rfl
        omega
      have h0 : (BitCodec.encode (0 : Nat)).length ≤ 12 := enc_nat_len_le_12 (by decide)
      have h1 : (BitCodec.encode (SessionPrim.symOpList.idxOf .aes256CbcDec + 1)).length ≤ 12 :=
        enc_nat_len_le_12 hidx
      rw [List.length_append]
      exact (Nat.add_le_add h0 h1).trans (by decide)
    rw [List.length_append, encode_prod_len, encode_prod_len]
    dsimp only
    rw [encode_bitvec_len, encode_bitvec_len, encode_bv8_list_len, hz16]
    exact (Nat.add_le_add_right hop _).trans (by decide)
  change (BitCodec.encode (some v)).length ≤ (BitCodec.encode q).length + 2 ^ 16 at h
  rw [encode_option_some_len, encode_plain_len] at h
  generalize (BitCodec.encode q).length = Lq at hq h
  omega

/-- **Regression refutation 6 (`aeadEnc` zero-slack `|ct| ≤ |pt|`):** for every
`CryptoWellFormedPrimitivesδ P` and every `m : ℕ`, `P.aeadEnc default [] (List.replicate m 0)` has
strictly more than `m` bytes (`≥ m + 8`). -/
theorem refute_zeroSlack_on_aeadEnc {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (m : ℕ) :
    m < (P.aeadEnc default [] (List.replicate m 0)).length := by
  have hcorr := hP.aead_corr default [] (List.replicate m 0)
  rw [hP.aeadDec_eq_ref] at hcorr
  unfold aes256CbcHmacDecRef at hcorr
  split_ifs at hcorr with hshort
  dsimp only [aes256CbcDecRef] at hcorr
  split_ifs at hcorr
  have hunpad := pkcs7Unpad16_len_le hcorr
  unfold cbcDecBlocks at hunpad
  set ct := P.aeadEnc default [] (List.replicate m 0)
  obtain ⟨hlen, hmem⟩ := cbcDecBlocksWith_len P.aesDecBlock (default : SignalPqxdh.MessageKeys).cipherKey
    (toBlocks16 (ct.take (ct.length - 8))) (default : SignalPqxdh.MessageKeys).iv
  have hfb := fromBlocks16_len_le_16 _ hmem
  have htb := toBlocks16_len_mul_le (ct.take (ct.length - 8))
  have htake : (ct.take (ct.length - 8)).length ≤ ct.length - 8 := by
    have := List.length_take_le (ct.length - 8) ct; omega
  have hm : (List.replicate m (0 : UInt8)).length = m := List.length_replicate
  omega

end Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
