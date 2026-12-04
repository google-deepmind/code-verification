/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Pqxdh.Security.NativeCodecs
public import Computational.Proofs.MainSecurity.BitCodecProofs  -- proof-setup: allow-public-import transitive signature types

/-!
# Form-1 bridge: `LawfulBitCodec` for the native PQXDH codecs

Untrusted. Proves the prefix round-trip law `LawfulBitCodec` for every native codec of
`Specifications/Pqxdh/Security/NativeCodecs.lean`:

* fixed-shape data: `UInt32`, `DRKey`, `MessageKeys`, `PreKeyBundleInput`, `HandshakeHdr`,
  `PreKeyMsg`;
* game queries and answers: `SessionId`, `KeyIndQuery`, `KeyIndResponse`, `AuthQuery`,
  `AuthResponse`;
* assumption-oracle queries, answers and query/answer pairs: `PrimQuery`, the per-query
  `primSpec` answers, `sigmaCodec`, `SigQuery`, `PrfMsgKeysQuery`, `PrfHmacQuery`, and the
  `primSpec` / `sigOracleSpec` / `gapDhOracleSpec` / `prfMsgKeysSpec` / `prfHmacSpec` sigmas.

The challenger-interface facts consumed by `RAMTransducerBounded` / `RAMTwoStageBounded` at the
headline wires (`HeadlineRAM.lean`, `sigWire` … `cpaWire`) are `lawful_*_domain` and
`lawful_*_sigma` for `W_chal ∈ {primSpec + sigAndDdhSpec, primSpec, primSpec + prfMsgKeysSpec,
primSpec + prfHmacSpec}`; see `Form1/NativeCodecsLawfulWires.lean` for their use at the wires.
-/

public section

set_option autoImplicit false

open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_addOracleSigma lawfulBitCodec_bitVec lawfulBitCodec_bool lawfulBitCodec_fin lawfulBitCodec_list lawfulBitCodec_nat lawfulBitCodec_option lawfulBitCodec_prod lawfulBitCodec_sum lawfulBitCodec_uint8 lawfulBitCodec_vector)
open MainSecurity (BitCodec LawfulBitCodec)
open SignalPqxdh (AuthQuery AuthResponse Bytes DRKey DdhQuery HandshakeHdr KeyIndQuery KeyIndResponse MessageKeys PreKeyBundleInput PreKeyMsg PrfHmacQuery PrfMsgKeysQuery PrimQuery SessionId Setup SigQuery gapDhOracleSpec prfHmacSpec prfMsgKeysSpec primSpec sigAndDdhSpec sigOracleSpec)
open SignalPqxdh.NativeCodecs (instBitCodecAuthQuery instBitCodecAuthResponse instBitCodecDRKey instBitCodecHandshakeHdr instBitCodecKeyIndQuery instBitCodecKeyIndResponse instBitCodecMessageKeys instBitCodecPreKeyBundleInput instBitCodecPreKeyMsg instBitCodecPrfHmacQuery instBitCodecPrfMsgKeysQuery instBitCodecPrimQuery instBitCodecSessionId instBitCodecSigQuery sigmaCodec)

namespace Computational.Proofs.WordRAM.Form1.NativeCodecsLawful

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec LawfulBitCodec)

/-- `LawfulBitCodec` as a rewrite rule (simp cannot see through the `def`). -/
theorem dec_enc {α : Type} [BitCodec α] (h : LawfulBitCodec α) (x : α) (rest : List Bool) :
    MainSecurity.BitCodec.decode (MainSecurity.BitCodec.encode x ++ rest) = some (x, rest) := h x rest

/-! ## Base facts -/

theorem lawful_bytes : LawfulBitCodec Bytes := lawfulBitCodec_list lawfulBitCodec_uint8

theorem lawful_listBytes : LawfulBitCodec (List Bytes) := lawfulBitCodec_list lawful_bytes

theorem lawful_optBytes : LawfulBitCodec (Option Bytes) := lawfulBitCodec_option lawful_bytes

theorem lawful_uint32 : LawfulBitCodec UInt32 := by
  intro b rest
  change (MainSecurity.BitCodec.decode (α := BitVec 32) (MainSecurity.BitCodec.encode b.toBitVec ++ rest)).map
    (fun (v, tail) => (UInt32.ofBitVec v, tail)) = some (b, rest)
  rw [lawfulBitCodec_bitVec 32 b.toBitVec rest]
  simp

theorem lawful_optUInt32 : LawfulBitCodec (Option UInt32) := lawfulBitCodec_option lawful_uint32

theorem lawful_optOpk : LawfulBitCodec (Option (UInt32 × Bytes)) :=
  lawfulBitCodec_option (lawfulBitCodec_prod lawful_uint32 lawful_bytes)

/-! ## Fixed-shape data -/

theorem lawful_drKey : LawfulBitCodec DRKey := by
  rintro ⟨a, b, c⟩ rest
  delta instBitCodecDRKey
  simp [List.append_assoc, dec_enc lawful_bytes]

theorem lawful_messageKeys : LawfulBitCodec MessageKeys := by
  rintro ⟨a, b, c⟩ rest
  delta instBitCodecMessageKeys
  simp [List.append_assoc, dec_enc lawful_bytes]

theorem lawful_preKeyBundleInput : LawfulBitCodec PreKeyBundleInput := by
  rintro ⟨a, b, c, d, e, f, g, h⟩ rest
  delta instBitCodecPreKeyBundleInput
  simp [List.append_assoc, dec_enc lawful_bytes,
    dec_enc lawful_uint32, dec_enc lawful_optOpk]

theorem lawful_handshakeHdr : LawfulBitCodec HandshakeHdr := by
  rintro ⟨a, b, c, d, e, f⟩ rest
  delta instBitCodecHandshakeHdr
  simp [List.append_assoc, dec_enc lawful_bytes,
    dec_enc lawful_uint32, dec_enc lawful_optUInt32]

theorem lawful_preKeyMsg : LawfulBitCodec PreKeyMsg := by
  rintro ⟨a, b, c, d⟩ rest
  delta instBitCodecPreKeyMsg
  simp [List.append_assoc, dec_enc lawful_bytes,
    dec_enc lawful_handshakeHdr]

/-! ## Game queries and answers -/

theorem lawful_sessionId (S : Setup) : LawfulBitCodec (SessionId S) := by
  intro x rest
  delta instBitCodecSessionId
  cases x <;>
    simp [List.append_assoc, dec_enc lawfulBitCodec_nat,
      dec_enc (lawfulBitCodec_fin _)]

theorem lawful_keyIndQuery (S : Setup) : LawfulBitCodec (KeyIndQuery S) := by
  intro x rest
  delta instBitCodecKeyIndQuery
  cases x <;>
    simp [List.append_assoc, dec_enc lawfulBitCodec_nat,
      dec_enc (lawfulBitCodec_fin _), dec_enc lawful_bytes, dec_enc lawful_preKeyBundleInput,
      dec_enc lawful_handshakeHdr, dec_enc (lawful_sessionId S)]

theorem lawful_keyIndResponse : LawfulBitCodec KeyIndResponse := by
  intro x rest
  delta instBitCodecKeyIndResponse
  cases x <;>
    simp [List.append_assoc, dec_enc lawfulBitCodec_nat,
      dec_enc lawful_bytes, dec_enc lawful_preKeyBundleInput, dec_enc lawful_handshakeHdr,
      dec_enc lawful_drKey, dec_enc lawful_listBytes]

theorem lawful_authQuery (S : Setup) : LawfulBitCodec (AuthQuery S) := by
  intro x rest
  delta instBitCodecAuthQuery
  cases x <;>
    simp [List.append_assoc, dec_enc lawfulBitCodec_nat,
      dec_enc (lawfulBitCodec_fin _), dec_enc lawful_bytes, dec_enc lawful_preKeyBundleInput,
      dec_enc lawful_preKeyMsg]

theorem lawful_authResponse : LawfulBitCodec AuthResponse := by
  intro x rest
  delta instBitCodecAuthResponse
  cases x <;>
    simp [List.append_assoc, dec_enc lawfulBitCodec_nat,
      dec_enc lawful_bytes, dec_enc lawful_preKeyBundleInput, dec_enc lawful_preKeyMsg,
      dec_enc lawful_drKey, dec_enc lawful_listBytes]

/-! ## Assumption-oracle queries and answers -/

theorem lawful_primQuery : LawfulBitCodec PrimQuery := by
  intro x rest
  delta instBitCodecPrimQuery
  cases x <;>
    simp [List.append_assoc, dec_enc lawfulBitCodec_nat,
      dec_enc lawful_bytes, dec_enc lawful_optBytes, dec_enc lawful_messageKeys]

theorem lawful_primAnswer (q : PrimQuery) : LawfulBitCodec (primSpec q) := by
  cases q
  all_goals first
    | exact lawful_bytes
    | exact lawfulBitCodec_bool
    | exact lawfulBitCodec_prod lawful_bytes lawful_bytes
    | exact lawfulBitCodec_option (lawfulBitCodec_prod lawful_bytes lawful_bytes)
    | exact lawful_optBytes
    | exact lawful_drKey
    | exact lawfulBitCodec_option
        (lawfulBitCodec_prod lawful_bytes (lawfulBitCodec_prod lawful_optBytes lawful_bytes))
    | exact lawfulBitCodec_option (lawfulBitCodec_prod lawful_bytes lawful_optBytes)
    | exact lawful_messageKeys

/-- Generic `sigmaCodec` lawfulness: query then answer at the query's answer type. -/
theorem lawful_sigmaCodec {ι : Type} (spec : OracleSpec ι) [BitCodec ι] [∀ q, BitCodec (spec q)]
    (hι : LawfulBitCodec ι) (hR : ∀ q, LawfulBitCodec (spec q)) :
    @LawfulBitCodec (Σ q : spec.Domain, spec.Range q) (sigmaCodec spec) := by
  rintro ⟨q, a⟩ rest
  change (do
    let (q', r) ← MainSecurity.BitCodec.decode (α := ι)
      (MainSecurity.BitCodec.encode q ++ MainSecurity.BitCodec.encode (α := spec q) a ++ rest)
    let (a', r) ← MainSecurity.BitCodec.decode (α := spec q') r
    some (Sigma.mk (β := spec.Range) q' a', r)) = some (Sigma.mk (β := spec.Range) q a, rest)
  rw [List.append_assoc, hι q _]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [hR q a rest]
  rfl

theorem lawful_sigQuery : LawfulBitCodec SigQuery := by
  rintro ⟨m⟩ rest
  delta instBitCodecSigQuery
  simp [dec_enc lawful_bytes]

theorem lawful_prfMsgKeysQuery : LawfulBitCodec PrfMsgKeysQuery := by
  rintro ⟨s⟩ rest
  delta instBitCodecPrfMsgKeysQuery
  simp [dec_enc (lawfulBitCodec_vector 32 lawfulBitCodec_uint8)]

theorem lawful_prfHmacQuery : LawfulBitCodec PrfHmacQuery := by
  rintro ⟨m⟩ rest
  delta instBitCodecPrfHmacQuery
  simp [dec_enc lawful_bytes]

theorem lawful_ddhQuery : LawfulBitCodec DdhQuery :=
  lawfulBitCodec_prod lawful_bytes (lawfulBitCodec_prod lawful_bytes lawful_bytes)

/-! ## Query/answer sigmas of the assumption oracles -/

theorem lawful_primSigma : LawfulBitCodec (Σ q : primSpec.Domain, primSpec.Range q) :=
  lawful_sigmaCodec primSpec lawful_primQuery lawful_primAnswer

theorem lawful_sigSigma : LawfulBitCodec (Σ q : sigOracleSpec.Domain, sigOracleSpec.Range q) :=
  @lawful_sigmaCodec _ sigOracleSpec _ (fun _ => inferInstanceAs (BitCodec Bytes))
    lawful_sigQuery (fun _ => lawful_bytes)

theorem lawful_ddhSigma :
    LawfulBitCodec (Σ q : gapDhOracleSpec.Domain, gapDhOracleSpec.Range q) :=
  @lawful_sigmaCodec _ gapDhOracleSpec _ (fun _ => inferInstanceAs (BitCodec Bool))
    lawful_ddhQuery (fun _ => lawfulBitCodec_bool)

theorem lawful_prfMsgKeysSigma :
    LawfulBitCodec (Σ q : prfMsgKeysSpec.Domain, prfMsgKeysSpec.Range q) :=
  @lawful_sigmaCodec _ prfMsgKeysSpec _ (fun _ => inferInstanceAs (BitCodec MessageKeys))
    lawful_prfMsgKeysQuery (fun _ => lawful_messageKeys)

theorem lawful_prfHmacSigma : LawfulBitCodec (Σ q : prfHmacSpec.Domain, prfHmacSpec.Range q) :=
  @lawful_sigmaCodec _ prfHmacSpec _ (fun _ => inferInstanceAs (BitCodec Bytes))
    lawful_prfHmacQuery (fun _ => lawful_bytes)

/-! ## The four headline challenger interfaces -/

theorem lawful_prim_domain : LawfulBitCodec primSpec.Domain := lawful_primQuery

theorem lawful_prim_sigma : LawfulBitCodec (Σ q : primSpec.Domain, primSpec.Range q) :=
  lawful_primSigma

theorem lawful_primSigDdh_domain : LawfulBitCodec (primSpec + sigAndDdhSpec).Domain :=
  lawfulBitCodec_sum lawful_primQuery (lawfulBitCodec_sum lawful_sigQuery lawful_ddhQuery)

theorem lawful_primSigDdh_sigma :
    LawfulBitCodec (Σ q : (primSpec + sigAndDdhSpec).Domain, (primSpec + sigAndDdhSpec).Range q) :=
  lawfulBitCodec_addOracleSigma lawful_primSigma
    (lawfulBitCodec_addOracleSigma lawful_sigSigma lawful_ddhSigma)

theorem lawful_primPrfMsgKeys_domain : LawfulBitCodec (primSpec + prfMsgKeysSpec).Domain :=
  lawfulBitCodec_sum lawful_primQuery lawful_prfMsgKeysQuery

theorem lawful_primPrfMsgKeys_sigma :
    LawfulBitCodec
      (Σ q : (primSpec + prfMsgKeysSpec).Domain, (primSpec + prfMsgKeysSpec).Range q) :=
  lawfulBitCodec_addOracleSigma lawful_primSigma lawful_prfMsgKeysSigma

theorem lawful_primPrfHmac_domain : LawfulBitCodec (primSpec + prfHmacSpec).Domain :=
  lawfulBitCodec_sum lawful_primQuery lawful_prfHmacQuery

theorem lawful_primPrfHmac_sigma :
    LawfulBitCodec (Σ q : (primSpec + prfHmacSpec).Domain, (primSpec + prfHmacSpec).Range q) :=
  lawfulBitCodec_addOracleSigma lawful_primSigma lawful_prfHmacSigma

end Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
