/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalPqxdh.Model.Types
public import LibsignalBinary.Specifications.SignalPqxdh.Model.RefPrimitives

/-!
# Pure Byte-Level Specification of the Signal PQXDH Handshake and First Message

**Trusted: the statement.** Re-exports `SignalPqxdh/Model/{Types,RefPrimitives}` and defines the
curve/DH validity predicates (`onCurveKey`, `onPrimeSubgroupKey`, `isValidDhTripleRef`),
well-formedness bundles (`WellFormedKemδ`, `WellFormedSpqr`, `WellFormedDh`, `WellFormedSig`,
`WellFormedKdf`, `WellFormedAead`, `WellFormedPrimitivesδ`), and functional correctness
`PqxdhCorrect`. See `Computational/docs/TRUSTED_BASE.md`.
-/

@[expose] public section

set_option autoImplicit false

namespace SignalPqxdh

/-- `pk` is an X25519 input on which scalar multiplication is determined by the
    scalar's residue modulo `±ℓ`: either a canonical key (`isCanonicalRef`: 32 bytes, high bit
    clear, `u < p`, `montToEd` succeeds and torsion-free, hence a curve point of order exactly `ℓ`)
    or a point whose `pow8` projection agrees with that of an honest base-point output (so, by
    `x25519_pow8_congr`, X25519 on `pk` behaves like X25519 on a prime-subgroup curve point).
    Twist points are excluded: they satisfy neither disjunct. -/
def onCurveKey (P : Primitives) (pk : Bytes) : Prop :=
  P.isCanonical pk = true ∨ ∃ e, e.length = 32 ∧ P.pow8 pk = P.pow8 (P.x25519Base e)

/-- `pk` is a 32-byte key projecting via `pow8` into the prime-order-`ℓ` subgroup: either
    `onCurveKey P pk` or a 32-byte key whose `pow8` projection is canonical. Unlike `onCurveKey`
    alone (whose second disjunct only matches clamped `x25519Base` outputs), this accepts all
    non-canonical / bit-255-set / cofactor-8-shifted encodings of every non-identity order-`ℓ`
    point, closing the clamped-image complement `[-δ, +δ] mod ℓ` on non-canonical inputs as well
    as canonical ones while still rejecting quadratic-twist, small-order, and non-32-byte keys. -/
def onPrimeSubgroupKey (P : Primitives) (pk : Bytes) : Prop :=
  onCurveKey P pk ∨ (pk.length = 32 ∧ P.isCanonical (P.pow8 pk) = true)

/-- Left-keyed unclamped prime-order-`ℓ` DDH triple branch on `(X, Y, Z)`: either `X` is a
    clamped basepoint output `X = x25519Base a` with `pow8 Z = pow8 (x25519 a Y)`, or there exist
    32-byte scalars `a, b` with `x25519 a X = x25519Base b` and `x25519 a (pow8 Z) = x25519 b Y`.
    On Curve25519 (`realPow8` is idempotent with exponent `3ℓ + 1 ≡ 1 mod ℓ, ≡ 0 mod 8`), the
    clamped scalar set `S = 8 · [2^251, 2^252 - 1]` satisfies `|x · S| + |±S| > ℓ - 1` for every
    `x ∈ (ℤ/ℓℤ)ˣ`, so every non-identity order-`ℓ` point `X = [x]B` admits 32-byte clamped scalars
    `a, b` with `s_a · x ≡ ±s_b (mod ℓ)`. Both equations then carry the same single clamping
    factor `8`, reducing to `z ≡ ±(x · y) (mod ℓ)` across the entire prime-order-`ℓ` subgroup
    with no clamped-image complement hole. -/
def dhTripleBranch (P : Primitives) (X Y Z : Bytes) : Prop :=
  (∃ a, X = P.x25519Base a ∧ P.pow8 Z = P.pow8 (P.x25519 a Y)) ∨
  (∃ a b, a.length = 32 ∧ b.length = 32 ∧
    P.x25519 a X = P.x25519Base b ∧
    P.x25519 a (P.pow8 Z) = P.x25519 b Y)

/-- Reference unclamped prime-order-`ℓ` DDH predicate, gated on `onPrimeSubgroupKey`:
    `(X, Y, Z)` is a DH triple iff both `X` and `Y` satisfy `onPrimeSubgroupKey P` and
    `dhTripleBranch P X Y Z ∨ dhTripleBranch P Y X Z`. Requiring `onPrimeSubgroupKey P X` and
    `onPrimeSubgroupKey P Y` rejects quadratic-twist, small-order, and non-32-byte keys in either
    key slot while admitting every non-identity order-`ℓ` point (including the clamped-image
    complement `[-δ, +δ] \ {0} mod ℓ`, both canonical and bit-255-set / torsion-shifted), so the
    DDH oracle in `GapDH`, `GapDhWithSign`, and `GapSigEufCma` leaks neither cross-curve bits on
    `8k₀ mod ℓ'` nor clamped-image membership. Law `isValidDhTriple_eq_ref` pins
    `P.isValidDhTriple` to this predicate. -/
def isValidDhTripleRef (P : Primitives) (X Y Z : Bytes) : Prop :=
  onPrimeSubgroupKey P X ∧ onPrimeSubgroupKey P Y ∧
    (dhTripleBranch P X Y Z ∨ dhTripleBranch P Y X Z)

/-- Kyber-1024 structural well-formedness laws on `P : Primitives` without perfect decapsulation
    correctness (`kem_corr`, DEV-PQ21): encapsulation/decapsulation totality on well-sized inputs
    and output byte lengths. -/
structure WellFormedKemδ (P : Primitives) : Prop where
  kemDecaps_isSome       : ∀ sk ct, sk.length = 3168 → ct.length = 1568 →
                             (P.kemDecaps sk ct).isSome = true
  /-- ML-KEM-1024 encapsulation is total on well-sized inputs: `process_prekey_bundle` checks
      only `pqspkB.len == 1568` and then calls `libcrux_ml_kem::mlkem1024::kyber::encapsulate`
      with 32 coin bytes and no failure branch. -/
  kemEncaps_isSome       : ∀ pk r, pk.length = 1568 → r.length = 32 →
                             (P.kemEncaps pk r).isSome = true
  kemKeyGen_valid        : ∀ seed,
                             (P.kemKeyGen seed).1.length = kyberPkLen ∧
                             (P.kemKeyGen seed).2.length = 3168
  kemEncaps_len          : ∀ pk r ss ct,
                             P.kemEncaps pk r = some (ss, ct) →
                             ss.length = 32 ∧ ct.length = 1568
  kemDecaps_len          : ∀ sk ct ss,
                             P.kemDecaps sk ct = some ss →
                             ss.length = 32

/-- SPQR initial-step well-formedness laws on `P : Primitives`: initiator totality, initiator/responder
    salt agreement, and received salt length bound. -/
structure WellFormedSpqr (P : Primitives) : Prop where
  spqrInitSend_some      : ∀ k r, (P.spqrInitSend k r).isSome = true
  spqr_corr              : ∀ pqrKey coins stA salt? pqMsg,
                             P.spqrInitSend pqrKey coins = some (stA, salt?, pqMsg) →
                             ∃ stB, P.spqrInitRecv pqrKey pqMsg = some (stB, salt?)
  /-- `spqr::recv` yields a salt of at most 32 bytes when present (DEV-LS25). `spqr` 1.6.0:
      `MessageKey = Option<Vec<u8>>` (`src/lib.rs:42`); keys are `[u8; 32]` (`src/chain.rs:229`),
      except `recv_key(0, 0) = Ok(vec![])` (`src/chain.rs:416-418`), returned unfiltered as
      `Some([])` on `recv`'s `Ordering::Greater` path (`src/lib.rs:406`); so lengths are 0 or 32.
      With HMAC's key zero-padding, `deriveMsgKeysRef` then depends only on the 32-byte effective
      salt (`effectiveHkdfSaltBytes`, `Computational/Proofs/SignalPqxdh/TwoKeyAndAuthStatements.lean`).
      The send side follows by `spqr_corr`. A hypothesis of `CryptoWellFormedPrimitivesδ`: it narrows
      the `P` covered; real `spqr` (0 / 32) and SPQR off (`none`) satisfy it. -/
  spqrInitRecv_salt_len  : ∀ pqrKey pqMsg stB salt,
                             P.spqrInitRecv pqrKey pqMsg = some (stB, some salt) →
                             salt.length ≤ 32

/-- RFC 7748 X25519, canonicality, cofactor-8 subgroup projection (`pow8`), and DDH-oracle
    consistency laws on `P : Primitives`.

    **Satisfiability requirement.** Every law below is required to hold for real
    RFC 7748 X25519 on ALL 32-byte inputs, including twist points and small-order points (an
    adversary may supply any 32 bytes as a public key). A real-X25519 witness: let `pow8 Q := [c]Q`
    where `c` is the CRT idempotent with `c ≡ 1 (mod ℓ)`, `c ≡ 0 (mod 8)` on the curve and
    `c' ≡ 1 (mod ℓ')`, `c' ≡ 0 (mod 4)` on the twist, all torsion points mapping to `0^32`
    (encoded as a 32-byte u-coordinate); let `isValidDhTriple X Y Z` hold iff
    `isValidDhTripleRef X Y Z` (law `isValidDhTriple_eq_ref`). `canon_x25519` and
    `ddh_consistent_left` carry hypotheses (canonical input, `onCurveKey`) because their
    unrestricted forms do not hold for this witness (and for real X25519 under any choice of
    `pow8`/`isValidDhTriple`). -/
structure WellFormedDh (P : Primitives) : Prop where
  x25519_clamp           : ∀ sk pk, P.x25519 (clampScalar25519 sk) pk = P.x25519 sk pk
  x25519Base_clamp       : ∀ sk, P.x25519Base (clampScalar25519 sk) = P.x25519Base sk
  /-- Clamped X25519 scalars are non-zero mod ℓ (`2^252 + 27742317777372353535851937790883648493`),
      and `x25519Base b` lies in the prime-order subgroup of Curve25519 (order ℓ), so scalar
      multiplication by a clamped scalar `a` never yields the identity / order-2 point `u = 0`
      (all-zero 32-byte shared secret in `rust/core/src/curve.rs` `PrivateKey::calculate_agreement`). -/
  x25519_base_ne_zero    : ∀ a b, a.length = 32 → b.length = 32 →
                             P.x25519 a (P.x25519Base b) ≠ List.replicate 32 0
  /-- On Curve25519, every clamped 32-byte scalar `s = clampScalar25519 a` is a multiple of 8
      (`s = 8 * k` with `2^251 ≤ s < 2^255 < 8 * ℓ`, so `gcd(k, ℓ) = 1`), which annihilates the
      cofactor-8 torsion subgroup (`ℤ/8ℤ` on the curve, `ℤ/4ℤ` on the twist) and is invertible on
      the prime-order-`ℓ` subgroup; hence `[s] pk` produces the all-zero `u = 0` output iff `[8] pk`
      is the identity, independently of the clamped scalar `a`. -/
  x25519_zero_iff        : ∀ a1 a2 pk, a1.length = 32 → a2.length = 32 → pk.length = 32 →
                             (P.x25519 a1 pk = List.replicate 32 0 ↔
                              P.x25519 a2 pk = List.replicate 32 0)
  x25519_comm            : ∀ a b, P.x25519 a (P.x25519Base b) = P.x25519 b (P.x25519Base a)
  canon_base             : ∀ e, P.isCanonical (P.x25519Base e) = true
  /-- Scalar multiplication preserves canonicity of canonical inputs. The unconditional form
      `∀ a pk, P.isCanonical (P.x25519 a pk) = true` fails for real X25519: `pk = 0^32` (and any
      small-order point) gives output `0^32`, which is not torsion-free, and twist points give
      twist outputs, which fail `montToEd`/`isTorsionFree`. Holds for real X25519: a canonical `pk`
      has order exactly `ℓ`; the clamped scalar is `s = 8k` with `0 < k < 2^252 < ℓ`, so `[s]pk` has
      order `ℓ` and is again canonical. -/
  canon_x25519           : ∀ a pk, a.length = 32 → P.isCanonical pk = true →
                             P.isCanonical (P.x25519 a pk) = true
  pow8_idemp             : ∀ p, P.pow8 (P.pow8 p) = P.pow8 p
  pow8_x25519_comm       : ∀ a b, P.pow8 (P.x25519 a (P.x25519Base b)) = P.pow8 (P.x25519 b (P.x25519Base a))
  ddh_consistent         : ∀ a b z,
                             P.isValidDhTriple (P.x25519Base a) (P.x25519Base b) z = true ↔
                               P.pow8 z = P.pow8 (P.x25519 a (P.x25519Base b))
  /-- Restricted to `onCurveKey P pk`. The unrestricted
      form over ALL `pk` contradicts `x25519_pow8_congr` at real X25519: take clamped
      `s1 = 2^254`, `s2 = 2^254 + 8δ` with `δ = ℓ - 2^252`, so `s1 + s2 = 8ℓ`. Then
      `x25519Base s1 = x25519Base s2` (since `s2 ≡ -s1 (mod ℓ)`), so the left-hand side
      `isValidDhTriple (x25519Base s1) pk z` is the same for both scalars, while on the twist point
      `u = 2` (order divisible by the large twist prime `ℓ'`) `x25519 s1 pk ≠ x25519 s2 pk` and
      `pow8` separates them, so the right-hand sides differ. On `onCurveKey` inputs both scalars
      agree (`x25519_congr_of_base_eq`), and the law holds for the witness in the structure
      docstring. -/
  ddh_consistent_left    : ∀ a pk z, onCurveKey P pk →
                             (P.isValidDhTriple (P.x25519Base a) pk z = true ↔
                               P.pow8 z = P.pow8 (P.x25519 a pk))
  ddh_symm               : ∀ pk1 pk2 z,
                             P.isValidDhTriple pk1 pk2 z = P.isValidDhTriple pk2 pk1 z
  /-- The DDH oracle is the reference predicate `isValidDhTripleRef` on every input (including
      rejecting non-`onCurveKey` inputs such as twist and small-order points). Without this law the
      oracle is constrained only on `(base, base)` and `(base, onCurveKey)` inputs and by symmetry,
      so a `P` whose oracle answers `(x25519Base a, Y, Z)` for twist points `Y` with bits of
      `8k₀ mod ℓ'` would satisfy the other laws and make `GapDH` / `GapDhWithSign` easy. `ddh_symm`
      follows from this law, and `ddh_consistent` from it and `x25519_comm`. -/
  isValidDhTriple_eq_ref : ∀ X Y Z, P.isValidDhTriple X Y Z = true ↔ isValidDhTripleRef P X Y Z
  /-- Restricted to 32-byte public keys. The unrestricted form fails for `pqxdhModelPrims`:
      `x25519 a pk` fits `pk` to 32 bytes (`u8Vec 32`), so a 33-byte `p' = x25519Base 0 ++ [0]`
      has `x25519 a p' = x25519 a (x25519Base 0) ≠ x25519 a 0^32`, preventing `pow8 p'` from
      mapping either to `pow8 0^32` (by `x25519_pow8_congr` + `x25519_inj_pow8`) or to
      `pow8 (x25519Base 0)` (by `pow8_base_len`). For 32-byte `pk1, pk2`, equal `pow8` projections
      mean `pk1` and `pk2` differ only by cofactor torsion, which clamping (`8k`) annihilates. -/
  x25519_pow8_congr      : ∀ a pk1 pk2, pk1.length = 32 → pk2.length = 32 →
                             P.pow8 pk1 = P.pow8 pk2 → P.x25519 a pk1 = P.x25519 a pk2
  /-- (True for real X25519.) Scalars with
      equal base-point outputs agree on every `onCurveKey` input. Equal `x25519Base` outputs give
      `s1 ≡ ±s2 (mod ℓ)`. For a canonical `pk` (order `ℓ`), `u([s]Q) = u([-s]Q)`, so the outputs
      agree. For the torsion disjunct `pow8 pk = pow8 (x25519Base e)`, `x25519_pow8_congr` reduces
      both sides to `x25519 sᵢ (x25519Base e) = x25519 e (x25519Base sᵢ)`, which agree. The
      `onCurveKey` hypothesis is necessary: on the twist point `u = 2` the pair `s1 = 2^254`,
      `s2 = 2^254 + 8(ℓ - 2^252)` has equal base outputs but different outputs (the twist subgroup
      has order `ℓ' ≠ ℓ`). -/
  x25519_congr_of_base_eq : ∀ a1 a2 pk, a1.length = 32 → a2.length = 32 → onCurveKey P pk →
                             P.x25519Base a1 = P.x25519Base a2 → P.x25519 a1 pk = P.x25519 a2 pk
  canon_pow8_inj         : ∀ pk1 pk2,
                             P.isCanonical pk1 = true →
                             P.isCanonical pk2 = true →
                             P.pow8 pk1 = P.pow8 pk2 →
                             pk1 = pk2
  x25519_len             : ∀ k p, (P.x25519 k p).length = 32
  x25519Base_len         : ∀ k, (P.x25519Base k).length = 32
  pow8_len               : ∀ p, (P.pow8 p).length = 32
  isCanonical_eq_isCanonicalRef : ∀ pk, P.isCanonical pk = isCanonicalRef P pk

/-- XEdDSA signing/verification, single-key public-key identity (`sigPkGen = x25519Base`),
    SHA-512 reference link, and Curve25519 scalar and compressed-point byte lengths on `P : Primitives`. -/
structure WellFormedSig (P : Primitives) : Prop where
  sha512Compress_len           : ∀ st blk, (P.sha512Compress st blk).length = 64
  sha512_eq_ref                : ∀ m, P.sha512 m = sha512Ref P m
  sha512_len                   : ∀ m, (P.sha512 m).length = 64
  sigPkGen_eq_x25519Base       : P.sigPkGen = P.x25519Base
  scalarMul_len                : ∀ a b, (P.scalarMul a b).length = 32
  scalarAdd_len                : ∀ a b, (P.scalarAdd a b).length = 32
  scalarFromBytesModOrder_len  : ∀ b, (P.scalarFromBytesModOrder b).length = 32
  scalarFromWide_len           : ∀ b, (P.scalarFromWide b).length = 32
  compress_len                 : ∀ pt, (P.compress pt).length = 32
  sigVerify_eq_xeddsaVerifyRef : ∀ pk m sig, P.sigVerify pk m sig = xeddsaVerifyRef P pk m sig
  sig_corr                     : ∀ sk msg r, P.sigVerify (P.sigPkGen sk) msg (P.sigSign sk msg r) = true

/-- SHA-256 compression block length and reference-construction equations for the handshake,
    Epoch-1 root, chain, and message-key HKDF/HMAC derivations on `P : Primitives`. -/
structure WellFormedKdf (P : Primitives) : Prop where
  sha256Compress_len     : ∀ st blk, (P.sha256Compress st blk).length = 32
  hkdfDerive96_eq_ref    : ∀ secrets, P.hkdfDerive96 secrets = hkdfDerive96Ref P secrets
  rootCreateChain_eq_ref : ∀ rk dh, P.rootCreateChain rk dh = rootCreateChainRef P rk dh
  chainKdfSeed_eq_ref    : ∀ ck, P.chainKdfSeed ck = chainKdfSeedRef P ck
  chainKdfNext_eq_ref    : ∀ ck, P.chainKdfNext ck = chainKdfNextRef P ck
  deriveMsgKeys_eq_ref   : ∀ mkSeed salt?, P.deriveMsgKeys mkSeed salt? = deriveMsgKeysRef P mkSeed salt?

/-- AES-256 block-cipher lengths/roundtrip and first-message CBC-HMAC AEAD reference links and
    decryption roundtrip on `P : Primitives`. -/
structure WellFormedAead (P : Primitives) : Prop where
  aesEncBlock_len        : ∀ k blk, (P.aesEncBlock k blk).length = 16
  aesDecBlock_len        : ∀ k blk, (P.aesDecBlock k blk).length = 16
  aesBlock_corr          : ∀ k blk, k.length = 32 → blk.length = 16 →
                             P.aesDecBlock k (P.aesEncBlock k blk) = blk
  aeadEnc_eq_ref         : ∀ mk ad pt, P.aeadEnc mk ad pt = aes256CbcHmacEncRef P mk ad pt
  aeadDec_eq_ref         : ∀ mk ad ct, P.aeadDec mk ad ct = aes256CbcHmacDecRef P mk ad ct
  aead_corr              : ∀ mk ad pt, P.aeadDec mk ad (P.aeadEnc mk ad pt) = some pt

/-- Structural and algebraic well-formedness of `P : Primitives` without the perfect KEM
    decapsulation correctness law `kem_corr` (DEV-PQ21), assembled from the six component bundles
    `WellFormedKemδ`, `WellFormedSpqr`, `WellFormedDh`, `WellFormedSig`, `WellFormedKdf`, and
    `WellFormedAead`. KEM correctness is assumed separately via `KemDeltaCorrect P δ`
    (`Computational/Specifications/Assumptions/KemCorrect.lean`), while proof-side
    `WellFormedPrimitives` (`LibsignalBinary/Proofs/SpecLemmas/SignalPqxdh/ModelProofDefs.lean`)
    extends `WellFormedPrimitivesδ` with `kem_corr`. -/
structure WellFormedPrimitivesδ (P : Primitives) : Prop
    extends WellFormedKemδ P, WellFormedSpqr P, WellFormedDh P,
      WellFormedSig P, WellFormedKdf P, WellFormedAead P

/-- Functional correctness of PQXDH: for every honest run (authentic bundle and signatures,
    trusted peers, no replay, KEM and SPQR succeed), `Model.initiateKeys`/`Model.acceptKeys` and
    `Model.initiate`/`Model.accept` all succeed with identical `(drKey, rk1, ck1_1)` and Bob
    recovers Alice's plaintext. The correctness conjunct of the PQXDH headline statement
    (`Computational/Proofs/LegacySpec/Pqxdh/Security/Headline.lean`). -/
def PqxdhCorrect (P : Primitives) : Prop :=
  ∀ (initInp : InitiateInput) (accKeysInp : AcceptKeysInput) (ss kemCt : Bytes),
    initInp.trustedPeer = true →
    accKeysInp.trustedPeer = true →
    accKeysInp.replayOk = true →
    P.sigVerify initInp.bundle.ikB (encodeEC initInp.bundle.spkB) initInp.bundle.spkSig = true →
    P.sigVerify initInp.bundle.ikB (encodeKEM initInp.bundle.pqspkB) initInp.bundle.pqspkSig = true →
    initInp.ikAPk = P.x25519Base initInp.ikASk →
    (initInp.bundle.ikB = P.x25519Base accKeysInp.ikBSk ∧ accKeysInp.ikBPk = initInp.bundle.ikB) →
    (initInp.bundle.spkB = P.x25519Base accKeysInp.spkBSk ∧ accKeysInp.spkBPk = initInp.bundle.spkB) →
    (initInp.bundle.opkB?.map Prod.snd = accKeysInp.opkBSk?.map P.x25519Base ∧
     initInp.bundle.opkB?.isSome = accKeysInp.opkBSk?.isSome) →
    P.kemEncaps initInp.bundle.pqspkB initInp.kemCoins = some (ss, kemCt) →
    P.kemDecaps accKeysInp.pqspkBSk kemCt = some ss →
    (P.spqrInitSend (P.hkdfDerive96 (buildSecrets
      (P.x25519 initInp.ikASk initInp.bundle.spkB)
      (P.x25519 initInp.ekASk initInp.bundle.ikB)
      (P.x25519 initInp.ekASk initInp.bundle.spkB)
      (initInp.bundle.opkB?.map (fun (_, opkPk) => P.x25519 initInp.ekASk opkPk))
      ss)).pqrKey initInp.spqrCoins).isSome = true →
    ∃ drKey hdr rk1 ck1_1 msg,
      Model.initiateKeys P initInp.toInitiateKeysInput = some (drKey, hdr) ∧
      Model.acceptKeys P { accKeysInp with hdr := hdr } = some drKey ∧
      Model.initiate P initInp = some (drKey, rk1, ck1_1, msg) ∧
      Model.accept P { keysInp := { accKeysInp with hdr := hdr }, msg := msg } =
        some (drKey, rk1, ck1_1, initInp.plaintext)

end SignalPqxdh
