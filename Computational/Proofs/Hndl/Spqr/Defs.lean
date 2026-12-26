/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.AEAD.EtMDefs
public import LibsignalBinary.Specifications.CryptoGames.AEAD.HKDFDefs
public import LibsignalBinary.Specifications.CryptoGames.AEAD.WireAeadDefs
public import LibsignalBinary.Specifications.CryptoGames.CKA.DDHDefs
public import LibsignalBinary.Specifications.CryptoGames.CKA.Defs
public import LibsignalBinary.Specifications.CryptoGames.CKA.LibsignalCKA
public import LibsignalBinary.Specifications.CryptoGames.PRNG.Defs
public import LibsignalBinary.Specifications.CryptoGames.Party
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.RootKdfDefs
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Specifications.LibsignalSpqrV1.MlKem
public import LibsignalBinary.Specifications.LibsignalSpqrV1.MlKemCorrect
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import VCVio.EvalDist.Monad.Bool
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import VCVio.OracleComp.SimSemantics.Append.Core

/-!
# Hybrid DH + SPQR ML-KEM-768 CKA: Scheme, Assumptions, and Security Games

Defines the additive hybrid post-quantum Continuous Key Agreement (`CKA`) model for Signal's
Double Ratchet + SPQR V1 (`DH + ML-KEM-768`):

1. **Incremental ML-KEM-768 wrapper** over `LibsignalSpqrV1.MlKem` (`mlkemKeyGen`, `mlkemEncaps`,
   `mlkemDecaps`, `mlkemEncapsTotal`), aligned with `MlKem.honestExchangeFails` and
   `MlKem.CorrectWith` (nonzero decapsulation failure rate `δ_mlkem`).
2. **Hybrid `DH + ML-KEM-768` CKA scheme** (`hybridCkaScheme`) combining an abstract DH function
   `D : DHFun Sc Pt` and `K : MlKem` via `I_t = kdf dh_t kemSS_t`, instantiated to Signal's
   SPQR V1 HKDF-SHA256 combiners (`signalSpqrHybridKdf`, `signalSpqrChainOrderKdf`) matching
   `spqrHkdfWith`, `chainFromVersionNegotiation`, and `Chain.addEpoch`.
3. **Standard-model cryptographic assumptions:**
   - `MlKemIndCca` (`mlkemIndCcaGame`, `mlkemIndCcaAdvantage`) with real encapsulation-failure
     handling and adaptive decapsulation oracle;
   - `SpqrKdfPrf` (`spqrKdfPrf`, keyed on `mlkem_ss_t` with adversary-known `dh_t`);
   - `DhDdh` (`dhDdhGame`, `dhDdhAdvantage`) on `DHFun Sc Pt`;
   - `ClassicalKdfPrf` (`classicalKdfPrf`, keyed on `dh_t` with adversary-known `mlkem_ss_t`).
4. **Security games:**
   - **Broken-DH / `revealDh` + active decapsulation-probe CKA game** (`revealDhGame`,
     `revealDhAdvantage`), exposing ALL classical X25519 ratchet scalars at every epoch;
   - **Multi-epoch hybrid CKA games** over `q_ep` epochs (`multiEpochRevealDhGame`,
     `multiEpochHybridGame`);
   - **Post-Compromise Healing (PCS) root-key games** under broken classical DH
     (`pcsRootHealGame`, `pcsPrfPrngHealGame`).
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.Hndl.Spqr.Defs

open OracleSpec OracleComp
open scoped ENNReal
open CryptoGames (CKAScheme MACScheme PRFPRNG Party WireAEAD)
open CryptoGames.CBC (AesKey Block Plain)
open CryptoGames.CKA (DHFun dhScheme)
open CryptoGames.CKA.DDH (State)
open CryptoGames.HKDF (DerivedMessageKeys bytesToKey32 deriveMessageKeys)
open CryptoGames.HMAC (ShaState keyToBytes32 toBEBytes)
open CryptoGames.LibsignalAead (SerializedIdentityKeys WireCodec libsignalWireAead)
open CryptoGames.Ratchet (RootKey rootPRNG)
open CryptoVerification.LibsignalSpqrV1 (Bytes Chain ChainEpochDirection ChainParamsPB Direction
  EpochSecret MlKem chainAddEpochInfo chainNextInfo chainStartInfo spqrHkdfWith)

/-! ## 1. Incremental ML-KEM-768 Types and Wrappers -/

/-- 64-byte ML-KEM-768 key-generation seed (`KEY_GENERATION_SEED_SIZE`). -/
abbrev MlKemSeed := List.Vector (BitVec 8) 64

/-- 32-byte ML-KEM-768 encapsulation randomness (`SHARED_SECRET_SIZE`). -/
abbrev MlKemRand := List.Vector (BitVec 8) 32

/-- Incremental ML-KEM-768 public key `(hdr, ek)` (64 bytes + 1152 bytes = 1216 bytes). -/
abbrev MlKemPk := List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 1152

/-- Compressed ML-KEM-768 decapsulation key `dk` (2400 bytes). -/
abbrev MlKemDk := List.Vector (BitVec 8) 2400

/-- Incremental ML-KEM-768 ciphertext `(ct1, ct2)` (960 bytes + 128 bytes = 1088 bytes). -/
abbrev MlKemCt := List.Vector (BitVec 8) 960 × List.Vector (BitVec 8) 128

/-- 32-byte ML-KEM-768 shared secret. -/
abbrev MlKemSS := List.Vector (BitVec 8) 32

/-- All-zero fallback ciphertext used when `mlkemEncaps` returns `none`. -/
@[expose] def defaultMlKemCt : MlKemCt :=
  (List.Vector.replicate 960 0#8, List.Vector.replicate 128 0#8)

/-- All-zero fallback shared secret used on out-of-order state or `mlkemEncaps = none`. -/
@[expose] def defaultMlKemSS : MlKemSS :=
  List.Vector.replicate 32 0#8

/-- Incremental ML-KEM-768 key generation from a 64-byte seed (`K.fromSeed seed`). -/
@[expose] def mlkemKeyGen (K : MlKem) (seed : MlKemSeed) : MlKemPk × MlKemDk :=
  let p := K.fromSeed seed
  ((p.1, p.2.1), p.2.2)

/-- Incremental ML-KEM-768 encapsulation matching `LibsignalSpqrV1.States`: runs `encaps1`,
checks `ek_matches_header`, runs `encaps2` (with the issue-1275 fix-up), and returns
`none` on any error or length mismatch. -/
@[expose] def mlkemEncaps (K : MlKem) (pk : MlKemPk) (m : MlKemRand) :
    Option (MlKemCt × MlKemSS) :=
  match CryptoVerification.LibsignalSpqrV1.encaps1 K pk.1.toList m.toList with
  | .error _ => none
  | .ok ((ct1, es, ss), _) =>
    if !(CryptoVerification.LibsignalSpqrV1.ek_matches_header K pk.2.toList pk.1.toList) then
      none
    else
      match CryptoVerification.LibsignalSpqrV1.encaps2 K pk.2.toList es with
      | .error _ => none
      | .ok ct2 =>
        if h1 : ct1.length = 960 then
          if h2 : ct2.length = 128 then
            if hs : ss.length = 32 then
              some ((⟨ct1, h1⟩, ⟨ct2, h2⟩), ⟨ss, hs⟩)
            else none
          else none
        else none

/-- Total deterministic encapsulation returning `(defaultMlKemCt, defaultMlKemSS)` on failure. -/
@[expose] def mlkemEncapsTotal (K : MlKem) (pk : MlKemPk) (m : MlKemRand) :
    MlKemCt × MlKemSS :=
  (mlkemEncaps K pk m).getD (defaultMlKemCt, defaultMlKemSS)

/-- Compressed-key ML-KEM-768 decapsulation (`K.decaps dk ct1 ct2`). -/
@[expose] def mlkemDecaps (K : MlKem) (dk : MlKemDk) (ct : MlKemCt) : MlKemSS :=
  K.decaps dk ct.1 ct.2

/-! ## 2. Hybrid `DH + ML-KEM-768` CKA Scheme & Signal SPQR KDF Combiners -/

/-- Post-quantum KEM ratchet party state: peer's encapsulation key `ek pk` (when about to send)
or own decapsulation key `dk sk` (when waiting to receive). -/
inductive KemState where
  | ek (pk : MlKemPk)
  | dk (sk : MlKemDk)
  deriving DecidableEq

/-- Hybrid initialization key `(x₀, seed₀)` seeding both DH and ML-KEM-768. -/
abbrev HybridKey (Sc : Type) := Sc × MlKemSeed

/-- Hybrid CKA party state pairing classical DH state (`CKA.DDH.State`) and `KemState`. -/
abbrev HybridState (Sc Pt : Type) := State Sc Pt × KemState

/-- Hybrid per-epoch sender coins `(x, (seed, m))`: DH scalar `x`, next ML-KEM keygen `seed`,
and ML-KEM encapsulation randomness `m`. -/
abbrev HybridCoins (Sc : Type) := Sc × (MlKemSeed × MlKemRand)

/-- Hybrid wire message `(dhPub, pkNext, ct)` sent in one epoch. -/
abbrev HybridMsg (Pt : Type) := Pt × MlKemPk × MlKemCt

/-- Hybrid `DH + ML-KEM-768` Continuous Key Agreement (`CKAScheme`) combining `dhScheme D` and
incremental ML-KEM-768 `K` via `I_t = kdf dh_t mlkem_ss_t`.
Matches Signal's alternating Double Ratchet + SPQR V1 epoch key exchange with healing delay `Δ = 1`. -/
@[expose] def hybridCkaScheme {Sc Pt CKey : Type} [Zero Pt]
    (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey) :
    CKAScheme (HybridKey Sc) (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey where
  initA k := ((dhScheme D).initA k.1, .ek (mlkemKeyGen K k.2).1)
  initB k := ((dhScheme D).initB k.1, .dk (mlkemKeyGen K k.2).2)
  send γ r :=
    let dhOut := (dhScheme D).send γ.1 r.1
    let kpNext := mlkemKeyGen K r.2.1
    let kemOut := match γ.2 with
      | .ek pk => mlkemEncapsTotal K pk r.2.2
      | .dk _ => (defaultMlKemCt, defaultMlKemSS)
    ((dhOut.1, .dk kpNext.2), (dhOut.2.1, kpNext.1, kemOut.1), kdf dhOut.2.2 kemOut.2)
  receive γ T :=
    let dhOut := (dhScheme D).receive γ.1 T.1
    let kemSS := match γ.2 with
      | .dk dk => mlkemDecaps K dk T.2.2
      | .ek _ => defaultMlKemSS
    ((dhOut.1, .ek T.2.1), kdf dhOut.2 kemSS)

/-- Idealized `DH + ML-KEM` hybrid epoch KDF combiner keyed on `mlkem_ss` (HMAC salt slot) with
`encPt dh` in the IKM slot and domain separation `chainAddEpochInfo`
(`"Signal PQ Ratchet V1 Chain Add Epoch"`).
Note: this is an idealized hybrid root-KDF combiner; in deployed `LibsignalSession.lean`,
`rootCreateChain` takes only X25519 DH, while SPQR epoch material enters Double Ratchet
per-message via `MessageKeyGenerator.generateKeys` / `deriveMessageKeys` as the `pqrKey` HKDF
salt. -/
@[expose] def signalSpqrHybridKdf {Pt : Type}
    (F : ShaState → Bytes → ShaState) (encPt : Pt → Bytes)
    (dh : Pt) (ss : MlKemSS) : BitVec 256 :=
  bytesToKey32 (spqrHkdfWith F ss.toList (encPt dh) chainAddEpochInfo 32)

/-- Standalone dual-slot idealized `DH + ML-KEM` KDF-order variant (`encPt dh` in HMAC salt slot,
`mlkem_ss` in IKM slot, proved in
`BrokenDhPqReduction.revealDhAdvantage_signalSpqrChainOrderKdf_le_pq`), mirroring the salt/IKM
argument ordering of `LibsignalSpqrV1.Chain.addEpoch`.
Note: like `signalSpqrHybridKdf`, this is an idealized hybrid combiner rather than deployed
`LibsignalSession.lean`'s `rootCreateChain` (which takes only X25519 DH, with SPQR keys mixed
per-message via `MessageKeyGenerator.generateKeys` / `deriveMessageKeys` as `pqrKey`). -/
@[expose] def signalSpqrChainOrderKdf {Pt : Type}
    (F : ShaState → Bytes → ShaState) (encPt : Pt → Bytes)
    (dh : Pt) (ss : MlKemSS) : BitVec 256 :=
  bytesToKey32 (spqrHkdfWith F (encPt dh) ss.toList chainAddEpochInfo 32)

/-- Signal SPQR V1 chain-root advance directly modeling `LibsignalSpqrV1.Chain.addEpoch`
(`LibsignalBinary/Specifications/LibsignalSpqrV1/Chain.lean:421`): takes the previous 32-byte
`nextRoot` and `epochSecret.secret` (`sec`), returning the new 32-byte `nextRoot` via
`spqrHkdfWith F prevRoot (keyToBytes32 sec) chainAddEpochInfo 32`. -/
@[expose] def spqrChainNextRootStep (F : ShaState → Bytes → ShaState)
    (prevRoot : BitVec 256) (sec : BitVec 256) : BitVec 256 :=
  bytesToKey32 (spqrHkdfWith F (keyToBytes32 prevRoot) (keyToBytes32 sec) chainAddEpochInfo 32)

/-- Idealized hybrid root-key `PRFPRNG` feeding a 256-bit hybrid epoch key `I_t` into
`rootKdf F rk (keyToBytes32 I_t)`.
Note: in deployed `LibsignalSession.lean`, `rootCreateChain` absorbs only the X25519 DH secret,
while SPQR epoch material enters Double Ratchet per-message via
`MessageKeyGenerator.generateKeys` / `deriveMessageKeys` as the `pqrKey` HKDF salt; this
definition is retained as the comparative idealized hybrid root-chain combiner studied in
`PcsHealing.lean`. For the **actual deployed SPQR V1** root-KDF, directional key chain, and
per-message mixing construction, see Section 2b below (`spqrChainAddEpochPRNG`,
`deployedSpqrChainNextPrg`, `deployedSpqrMsgKeyPrf`). -/
@[expose] def hybridRootPRNG (F : ShaState → Bytes → ShaState) :
    PRFPRNG RootKey RootKey (BitVec 256) (BitVec 256) :=
  rootPRNG F keyToBytes32

/-! ## 2b. Deployed SPQR V1 Root-KDF, Directional Key Chain, and Message-Key Mixing

Models the **actual deployed SPQR V1** key schedule implemented in
`LibsignalBinary/Specifications/LibsignalSpqrV1/Chain.lean` and
`LibsignalBinary/Specifications/CryptoGames/AEAD/HKDFDefs.lean`:
1. **PQ-only ML-KEM-768 CKA (`spqrV1PqCkaScheme`):** zero classical DH; each epoch exchanges
   `(pkNext, ct)` and outputs the raw 32-byte ML-KEM-768 shared secret `MlKemSS`.
2. **Initial chain derivation (`spqrChainStartStep`, matching `Chain.new`):** derives
   `(nextRoot₀, a2b₀, b2a₀)` from the PQXDH `pqrKey` via `spqrHkdfWith F 0^32 pqrKey chainStartInfo 96`.
3. **Epoch chain advance (`spqrChainAddEpochStep`, `spqrChainAddEpochPRNG`, matching
   `Chain.addEpoch`):** absorbs `mlkemSS` directly into `self.nextRoot` via
   `spqrHkdfWith F prevRoot mlkemSS chainAddEpochInfo 96`, producing `(nextRoot', a2b, b2a)` with
   zero classical DH input and zero auxiliary `SpqrKdfPrf` combiner.
4. **Directional per-message chain (`spqrDirChainNextStep`, `deployedSpqrChainNextPrg`, matching
   `ChainEpochDirection.nextKeyInternal`):** advances `next` via
   `spqrHkdfWith F 0^32 next (toBEBytes 4 (ctr + 1) ++ chainNextInfo) 64` into `(next', pqrKey)`.
5. **Per-message SPQR+DR mixing (`deployedSpqrMsgKeyPrf`, matching `HKDF.deriveMessageKeys`):**
   injects `some pqrKey` as the HKDF-Extract salt alongside the Double Ratchet seed `drSeed`
   (`deriveMessageKeys F (some pqrKey) (keyToBytes32 drSeed)`), preserving confidentiality and
   authenticity even when classical DH is completely broken and `drSeed` is adversary-chosen. -/

/-- Pack the first 32 bytes of `bs` (zero-padded if shorter) into a 32-byte vector (`MlKemSS`). -/
@[expose] def bytesToVec32 (bs : Bytes) : List.Vector (BitVec 8) 32 :=
  List.Vector.ofFn fun i => bs.getD i.val 0#8

theorem bytesToVec32_toList_of_length (bs : Bytes) (hlen : bs.length = 32) :
    (bytesToVec32 bs).toList = bs := by
  refine List.ext_getElem (by simp [bytesToVec32, hlen]) fun i hi1 hi2 => ?_
  simp only [bytesToVec32, List.Vector.toList_ofFn, List.getElem_ofFn, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem hi2]
  rfl

/-- Pure post-quantum ML-KEM-768 Continuous Key Agreement (`CKAScheme`) with zero classical DH,
matching deployed SPQR V1's ML-KEM-768 epoch key exchange (`Δ = 1`). -/
@[expose] def spqrV1PqCkaScheme (K : MlKem) :
    CKAScheme MlKemSeed KemState (MlKemSeed × MlKemRand) (MlKemPk × MlKemCt) MlKemSS where
  initA seed := .ek (mlkemKeyGen K seed).1
  initB seed := .dk (mlkemKeyGen K seed).2
  send γ r :=
    let kpNext := mlkemKeyGen K r.1
    let kemOut := match γ with
      | .ek pk => mlkemEncapsTotal K pk r.2
      | .dk _ => (defaultMlKemCt, defaultMlKemSS)
    (.dk kpNext.2, (kpNext.1, kemOut.1), kemOut.2)
  receive γ T :=
    let kemSS := match γ with
      | .dk dk => mlkemDecaps K dk T.2
      | .ek _ => defaultMlKemSS
    (.ek T.1, kemSS)

/-- Deployed SPQR V1 initial chain step (`LibsignalSpqrV1.Chain.new`, `Chain.lean:395`):
computes `gen := spqrHkdfWith F (replicate 32 0#8) (keyToBytes32 pqrKey) chainStartInfo 96` and
returns `(nextRoot₀, (a2b₀, b2a₀))`. -/
@[expose] def spqrChainStartStep (F : ShaState → Bytes → ShaState) (pqrKey : BitVec 256) :
    BitVec 256 × (BitVec 256 × BitVec 256) :=
  let gen := spqrHkdfWith F (List.replicate 32 0#8) (keyToBytes32 pqrKey) chainStartInfo 96
  (bytesToKey32 (gen.take 32),
    (bytesToKey32 ((gen.drop 32).take 32), bytesToKey32 ((gen.drop 64).take 32)))

/-- Exact correspondence between `spqrChainStartStep` and `LibsignalSpqrV1.Chain.new`. -/
theorem spqrChainStartStep_eq_chainNew (F : ShaState → Bytes → ShaState) (pqrKey : BitVec 256)
    (params : ChainParamsPB) :
    ∃ ch, Chain.new (spqrHkdfWith F) (keyToBytes32 pqrKey) .a2b params = .ok ch ∧
      bytesToKey32 ch.nextRoot = (spqrChainStartStep F pqrKey).1 ∧
      ch.links.map (fun e => (bytesToKey32 e.send.next, bytesToKey32 e.recv.next)) =
        [(spqrChainStartStep F pqrKey).2] := by
  refine ⟨_, rfl, rfl, rfl⟩

/-- Deployed SPQR V1 epoch-advance root-KDF (`LibsignalSpqrV1.Chain.addEpoch`, `Chain.lean:421`):
computes `gen := spqrHkdfWith F (keyToBytes32 prevRoot) mlkemSS.toList chainAddEpochInfo 96` and
returns `(nextRoot', (a2b, b2a))` — pure PQ root-KDF with zero classical DH input. -/
@[expose] def spqrChainAddEpochStep (F : ShaState → Bytes → ShaState)
    (prevRoot : BitVec 256) (mlkemSS : MlKemSS) :
    BitVec 256 × (BitVec 256 × BitVec 256) :=
  let gen := spqrHkdfWith F (keyToBytes32 prevRoot) mlkemSS.toList chainAddEpochInfo 96
  (bytesToKey32 (gen.take 32),
    (bytesToKey32 ((gen.drop 32).take 32), bytesToKey32 ((gen.drop 64).take 32)))

/-- Exact correspondence between `spqrChainAddEpochStep` and `LibsignalSpqrV1.Chain.addEpoch`. -/
theorem spqrChainAddEpochStep_eq_chainAddEpoch (F : ShaState → Bytes → ShaState)
    (self : Chain) (prevRoot : BitVec 256) (mlkemSS : MlKemSS)
    (hdir : self.dir = .a2b) (hroot : self.nextRoot = keyToBytes32 prevRoot)
    (hnoOvf : self.currentEpoch ≠ 0xffffffffffffffff#64) :
    let epSec : EpochSecret := ⟨self.currentEpoch + 1#64, mlkemSS.toList⟩
    ∃ ch', Chain.addEpoch (spqrHkdfWith F) self epSec = .ok ch' ∧
      bytesToKey32 ch'.nextRoot = (spqrChainAddEpochStep F prevRoot mlkemSS).1 ∧
      ch'.links.getLast?.map (fun e => (bytesToKey32 e.send.next, bytesToKey32 e.recv.next)) =
        some (spqrChainAddEpochStep F prevRoot mlkemSS).2 := by
  intro epSec
  have h1 : (self.currentEpoch == 0xffffffffffffffff#64) = false := beq_false_of_ne hnoOvf
  unfold Chain.addEpoch
  simp only [epSec, h1, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
  refine ⟨_, rfl, ?_, ?_⟩
  · simp [spqrChainAddEpochStep, hroot]
  · simp [spqrChainAddEpochStep, Chain.cedForDirection, ChainEpochDirection.new,
      Direction.switch, hdir, hroot]

/-- Deployed SPQR V1 root-KDF `PRFPRNG` (`LibsignalSpqrV1.Chain.addEpoch`): absorbs each raw
32-byte ML-KEM-768 shared secret `MlKemSS` directly into `nextRoot : BitVec 256` and outputs the
directional epoch chain seeds `(a2b, b2a) : BitVec 256 × BitVec 256`, with zero DH mixing. -/
@[expose] def spqrChainAddEpochPRNG (F : ShaState → Bytes → ShaState) :
    PRFPRNG (BitVec 256) (BitVec 256) MlKemSS (BitVec 256 × BitVec 256) where
  init rk := rk
  up prevRoot ss := spqrChainAddEpochStep F prevRoot ss

/-- Deployed SPQR V1 directional message-key step (`ChainEpochDirection.nextKeyInternal`,
`Chain.lean:253-259`): computes `gen := spqrHkdfWith F 0^32 (keyToBytes32 next) (toBEBytes 4 (ctr + 1) ++ chainNextInfo) 64`
and returns `(next', pqrKey)` where `pqrKey : List.Vector (BitVec 8) 32` is the 32-byte SPQR
per-message salt passed to `HKDF.deriveMessageKeys`. -/
@[expose] def spqrDirChainNextStep (F : ShaState → Bytes → ShaState)
    (ctr : BitVec 32) (next : BitVec 256) : BitVec 256 × List.Vector (BitVec 8) 32 :=
  let info := toBEBytes 4 (ctr + 1#32) ++ chainNextInfo
  let gen := spqrHkdfWith F (List.replicate 32 0#8) (keyToBytes32 next) info 64
  (bytesToKey32 (gen.take 32), bytesToVec32 ((gen.drop 32).take 32))

/-- Exact correspondence between `spqrDirChainNextStep` and `ChainEpochDirection.nextKeyInternal`. -/
theorem spqrDirChainNextStep_eq_nextKeyInternal (F : ShaState → Bytes → ShaState)
    (ctr : BitVec 32) (next : BitVec 256) (hnoOvf : ctr ≠ 0xffffffff#32) :
    ∃ next' key,
      ChainEpochDirection.nextKeyInternal (spqrHkdfWith F) (keyToBytes32 next) ctr =
        .ok (next', ctr + 1#32, (ctr + 1#32, key)) ∧
      bytesToKey32 next' = (spqrDirChainNextStep F ctr next).1 ∧
      bytesToVec32 key = (spqrDirChainNextStep F ctr next).2 := by
  have hlen : (keyToBytes32 next).length = 32 := by simp [keyToBytes32]
  have h1 : ((keyToBytes32 next).length != 32) = false := by simp [hlen]
  have h2 : (ctr == 0xffffffff#32) = false := beq_false_of_ne hnoOvf
  refine ⟨_, _, ?_, rfl, rfl⟩
  simp [ChainEpochDirection.nextKeyInternal, h1, h2]

/-- Deployed SPQR V1 directional chain step viewed as a `PRGScheme` stretching `next : BitVec 256`
into `(next', pqrKey) : BitVec 256 × List.Vector (BitVec 8) 32`. -/
@[expose] def deployedSpqrChainNextPrg (F : ShaState → Bytes → ShaState) (ctr : BitVec 32) :
    PRGScheme (BitVec 256) (BitVec 256 × List.Vector (BitVec 8) 32) where
  gen next := spqrDirChainNextStep F ctr next

/-- Deployed SPQR V1 per-message key derivation (`HKDF.deriveMessageKeys` in `HKDFDefs.lean:79`)
viewed as a PRF keyed by the 32-byte SPQR per-message key `pqrKey` (HKDF-Extract salt slot) on
adversary-known / broken-DH Double Ratchet seeds `drSeed : BitVec 256` (HKDF-Extract IKM slot). -/
@[expose] def deployedSpqrMsgKeyPrf (F : ShaState → Bytes → ShaState) :
    MACScheme (List.Vector (BitVec 8) 32) (BitVec 256) DerivedMessageKeys where
  tag pqrKey drSeed := deriveMessageKeys F (some pqrKey) (keyToBytes32 drSeed)

theorem deployedSpqrMsgKeyPrf_eq_deriveMessageKeys (F : ShaState → Bytes → ShaState)
    (pqrKey : List.Vector (BitVec 8) 32) (drSeed : BitVec 256) :
    (deployedSpqrMsgKeyPrf F).tag pqrKey drSeed =
      deriveMessageKeys F (some pqrKey) (keyToBytes32 drSeed) := rfl

/-! ## 3. Standard-Model Cryptographic Assumptions -/

/-- Decapsulation oracle for the incremental ML-KEM-768 IND-CCA game (`none` on `ct = ct*`). -/
@[expose, reducible] def mlkemDecapsSpec : OracleSpec MlKemCt := fun _ => Option MlKemSS

/-- Query the ML-KEM-768 IND-CCA decapsulation oracle. -/
@[expose] def mlkemDecapsQuery (ct : MlKemCt) :
    OracleComp (unifSpec + mlkemDecapsSpec) (Option MlKemSS) :=
  query (spec := unifSpec + mlkemDecapsSpec) (.inr ct)

/-- Adaptive IND-CCA adversary against incremental ML-KEM-768, receiving `(pk, ct*, ss*)` and
querying the decapsulation oracle (`ct ≠ ct*`) plus uniform coins. -/
abbrev MlKemIndCcaAdv :=
  MlKemPk → MlKemCt → MlKemSS → OracleComp (unifSpec + mlkemDecapsSpec) Bool

/-- Fixed-bit branch of the ML-KEM-768 IND-CCA game: `b = false` supplies the real encapsulated
secret `ssReal`; `b = true` supplies an independent uniform `ss* ← $ᵗ MlKemSS`. When
`mlkemEncaps K pk m = none` (probability `≤ δ_mlkem`), both branches output a fair coin. -/
@[expose] def mlkemIndCcaBranch (K : MlKem) (b : Bool) (B : MlKemIndCcaAdv) : ProbComp Bool := do
  let seed ← ($ᵗ MlKemSeed : ProbComp MlKemSeed)
  let m ← ($ᵗ MlKemRand : ProbComp MlKemRand)
  let (pk, dk) := mlkemKeyGen K seed
  match mlkemEncaps K pk m with
  | none => ($ᵗ Bool : ProbComp Bool)
  | some (ctStar, ssReal) =>
    let ssStar ← if b then ($ᵗ MlKemSS : ProbComp MlKemSS) else pure ssReal
    let decImpl : QueryImpl mlkemDecapsSpec ProbComp := QueryImpl.mk fun ct =>
      if ct == ctStar then pure none else pure (some (mlkemDecaps K dk ct))
    simulateQ (QueryImpl.ofLift unifSpec ProbComp + decImpl) (B pk ctStar ssStar)

/-- Standard-model ML-KEM-768 IND-CCA hidden-bit game. -/
@[expose] def mlkemIndCcaGame (K : MlKem) (B : MlKemIndCcaAdv) : ProbComp Bool := do
  let b ← ($ᵗ Bool : ProbComp Bool)
  let b' ← mlkemIndCcaBranch K b B
  return (b == b')

/-- `Adv^{ind-cca}_{K}(B) = 2 · |Pr[b = b'] - 1/2|`. -/
@[expose] noncomputable def mlkemIndCcaAdvantage (K : MlKem) (B : MlKemIndCcaAdv) : ℝ≥0∞ :=
  𝒟[mlkemIndCcaGame K B].boolBias

theorem mlkemIndCcaAdvantage_eq_boolDist (K : MlKem) (B : MlKemIndCcaAdv) :
    mlkemIndCcaAdvantage K B =
      𝒟[mlkemIndCcaBranch K true B].boolDist 𝒟[mlkemIndCcaBranch K false B] := by
  have hcoin : ∀ x : Bool, 𝒟[($ᵗ Bool : ProbComp Bool)] {x} = 1 / 2 := fun _ => by simp
  rw [← evalDist_boolBias_bind_coin ($ᵗ Bool) _ _ (hcoin true) (hcoin false)]
  unfold mlkemIndCcaAdvantage mlkemIndCcaGame
  congr 2
  refine bind_congr fun b => ?_
  cases b <;> simp

/-- `SpqrKdfPrf`: the hybrid combiner `kdf` viewed as a PRF keyed by `mlkem_ss : MlKemSS` on
adversary-known classical DH inputs `dh : Pt`. -/
@[expose] def spqrKdfPrf {Pt CKey : Type} (kdf : Pt → MlKemSS → CKey) :
    MACScheme MlKemSS Pt CKey where
  tag ss dh := kdf dh ss

/-- `ClassicalKdfPrf`: the hybrid combiner `kdf` viewed as a PRF keyed by `dh : Pt` on
adversary-known post-quantum inputs `mlkem_ss : MlKemSS`. -/
@[expose] def classicalKdfPrf {Pt CKey : Type} (kdf : Pt → MlKemSS → CKey) :
    MACScheme Pt MlKemSS CKey where
  tag dh ss := kdf dh ss

/-- Standard-model DDH adversary over `DHFun Sc Pt`, receiving `(dh x base, dh y base, Z)`. -/
abbrev DhDdhAdv (Pt : Type) := Pt → Pt → Pt → ProbComp Bool

/-- Fixed-bit branch of the DDH game for `D : DHFun Sc Pt`: `b = false` supplies
`Z = D.dh y (D.dh x D.base)`, `b = true` supplies a uniform point `$ᵗ Pt`. -/
@[expose] def dhDdhBranch {Sc Pt : Type} [SampleableType Sc] [SampleableType Pt]
    (D : DHFun Sc Pt) (b : Bool) (B : DhDdhAdv Pt) : ProbComp Bool := do
  let x ← ($ᵗ Sc : ProbComp Sc)
  let y ← ($ᵗ Sc : ProbComp Sc)
  let Z ← if b then ($ᵗ Pt : ProbComp Pt) else pure (D.dh y (D.dh x D.base))
  B (D.dh x D.base) (D.dh y D.base) Z

/-- Standard-model DDH hidden-bit game for `D : DHFun Sc Pt`. -/
@[expose] def dhDdhGame {Sc Pt : Type} [SampleableType Sc] [SampleableType Pt]
    (D : DHFun Sc Pt) (B : DhDdhAdv Pt) : ProbComp Bool := do
  let b ← ($ᵗ Bool : ProbComp Bool)
  let b' ← dhDdhBranch D b B
  return (b == b')

/-- `Adv^{ddh}_{D}(B) = 2 · |Pr[b = b'] - 1/2|`. -/
@[expose] noncomputable def dhDdhAdvantage {Sc Pt : Type} [SampleableType Sc] [SampleableType Pt]
    (D : DHFun Sc Pt) (B : DhDdhAdv Pt) : ℝ≥0∞ :=
  𝒟[dhDdhGame D B].boolBias

theorem dhDdhAdvantage_eq_boolDist {Sc Pt : Type} [SampleableType Sc] [SampleableType Pt]
    (D : DHFun Sc Pt) (B : DhDdhAdv Pt) :
    dhDdhAdvantage D B = 𝒟[dhDdhBranch D true B].boolDist 𝒟[dhDdhBranch D false B] := by
  have hcoin : ∀ x : Bool, 𝒟[($ᵗ Bool : ProbComp Bool)] {x} = 1 / 2 := fun _ => by simp
  rw [← evalDist_boolBias_bind_coin ($ᵗ Bool) _ _ (hcoin true) (hcoin false)]
  unfold dhDdhAdvantage dhDdhGame
  congr 2
  refine bind_congr fun b => ?_
  cases b <;> simp

/-! ## 4. Broken-DH (`revealDh`) + Active-Decaps-Probe Hybrid CKA Game -/

/-- Oracle interface of the broken-DH hybrid CKA game: all five ACD19 Fig. 3 CKA oracles, plus:
- `revealDh`: unconditionally exposes party `P`'s classical X25519 state (scalar or public key)
  at ANY epoch (including `t* - 1` and `t*`);
- `probeDecaps`: active chosen-ciphertext decapsulation probe on party `P` (refusing only the
  challenge ciphertext `ct*` when `P` holds the challenge `dk*`). -/
abbrev RevealDhSpec (Sc Pt CKey : Type) :=
  CryptoGames.CKA.spec (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey
  + (Party →ₒ State Sc Pt)
  + ((Party × HybridMsg Pt) →ₒ Option CKey)

/-- Adversary in the broken-DH hybrid CKA game. -/
abbrev RevealDhAdversary (Sc Pt CKey : Type) :=
  OracleComp (unifSpec + RevealDhSpec Sc Pt CKey) Bool

/-- State of the broken-DH hybrid CKA game: `CKA.GameState` augmented with `challCt` recording
the challenge ciphertext `ct*` once `chall-P` fires at epoch `t*`. -/
structure RevealDhState (Sc Pt : Type) where
  base : CryptoGames.CKA.GameState (HybridState Sc Pt) (HybridMsg Pt)
  challCt : Option MlKemCt := none

/-- Whether party `P` currently holds the challenge ML-KEM decapsulation key `dk*`
(the receiver of epoch `t*` while at epoch `t* - 1`). -/
@[expose] def isChallengeDkParty (tStar : ℕ) (epoch : Party → ℕ) (P : Party) : Bool :=
  decide (1 ≤ tStar) && (P == (Party.senderOf tStar).other) && (epoch P == tStar - 1)

section RevealDhGame

variable {Sc Pt CKey : Type}

/-- Lift a stateful `CKA` query implementation from `CKA.GameState` to `RevealDhState`
(leaving `challCt` untouched). -/
@[expose] def liftCkaImpl {ι : Type} {S : OracleSpec ι}
    (impl : QueryImpl S
      (StateT (CryptoGames.CKA.GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp)) :
    QueryImpl S (StateT (RevealDhState Sc Pt) ProbComp) := QueryImpl.mk fun q => do
  let s : RevealDhState Sc Pt ← get
  let (a, b') ← liftM ((impl q).run s.base)
  set ({ s with base := b' } : RevealDhState Sc Pt)
  return a

/-- Challenge oracle for `revealDhGame`: identical to `CKA.challImpl` on `hybridCkaScheme`, and
records `challCt := some out.2.1.2.2` when epoch `t*` fires. -/
@[expose] def revealDhChallImpl [Zero Pt] [SampleableType Sc] [SampleableType CKey]
    (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey) (tStar : ℕ) :
    QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey))
      (StateT (RevealDhState Sc Pt) ProbComp) := QueryImpl.mk fun P => do
  let s : RevealDhState Sc Pt ← get
  if !(s.base.canSend P) || s.base.epoch P + 1 != tStar then return none
  let r ← liftM ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc))
  let out := (hybridCkaScheme D K kdf).send (s.base.st P) r
  set ({ base := s.base.afterSend P out.1 out.2.1, challCt := some out.2.1.2.2 } :
    RevealDhState Sc Pt)
  if s.base.b then
    let I' ← liftM ($ᵗ CKey : ProbComp CKey)
    return some (out.2.1, I')
  else
    return some out.2

/-- Unconditional classical DH exposure oracle: returns `(s.base.st P).1` at ANY epoch. -/
@[expose] def revealDhExposureImpl :
    QueryImpl (Party →ₒ State Sc Pt) (StateT (RevealDhState Sc Pt) ProbComp) := QueryImpl.mk fun P => do
  let s : RevealDhState Sc Pt ← get
  return (s.base.st P).1

/-- Active chosen-ciphertext decapsulation probe on party `P` holding `.dk dk`: evaluates
`(hybridCkaScheme D K kdf).receive (s.base.st P) T` without mutating state, refusing only
queries on the challenge `dk*` before `chall` or with `T.2.2 = ct*`. -/
@[expose] def revealDhProbeImpl [Zero Pt]
    (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey) (tStar : ℕ) :
    QueryImpl ((Party × HybridMsg Pt) →ₒ Option CKey)
      (StateT (RevealDhState Sc Pt) ProbComp) := QueryImpl.mk fun ⟨P, T⟩ => do
  let s : RevealDhState Sc Pt ← get
  match (s.base.st P).2 with
  | .ek _ => return none
  | .dk _ =>
    if isChallengeDkParty tStar s.base.epoch P then
      match s.challCt with
      | none => return none
      | some ctStar =>
        if T.2.2 == ctStar then return none
        else return some ((hybridCkaScheme D K kdf).receive (s.base.st P) T).2
    else
      return some ((hybridCkaScheme D K kdf).receive (s.base.st P) T).2

/-- Combined oracle implementation for the broken-DH hybrid CKA game. -/
@[expose] def revealDhOracleImpl [Zero Pt] [SampleableType Sc] [SampleableType CKey]
    (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey) (Δ tStar : ℕ) :
    QueryImpl (RevealDhSpec Sc Pt CKey) (StateT (RevealDhState Sc Pt) ProbComp) :=
  let cka := hybridCkaScheme D K kdf
  let corrH : QueryImpl (Party →ₒ Option (HybridState Sc Pt))
      (StateT (RevealDhState Sc Pt) ProbComp) :=
    liftCkaImpl (CryptoGames.CKA.corrImpl (State := HybridState Sc Pt) (Msg := HybridMsg Pt) Δ tStar)
  (liftCkaImpl (CryptoGames.CKA.sendImpl cka tStar)
    + liftCkaImpl (CryptoGames.CKA.sendWithAdversaryCoinsImpl cka tStar)
    + revealDhChallImpl D K kdf tStar
    + liftCkaImpl (CryptoGames.CKA.receiveImpl cka)
    + corrH)
  + (revealDhExposureImpl (Sc := Sc) (Pt := Pt))
  + revealDhProbeImpl D K kdf tStar

/-- Fixed-bit branch of the broken-DH hybrid CKA game. -/
@[expose] def revealDhBranch [Zero Pt] [SampleableType Sc] [SampleableType CKey]
    (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (Δ tStar : ℕ) (b : Bool) (A : RevealDhAdversary Sc Pt CKey) : ProbComp Bool := do
  let k ← ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (RevealDhState Sc Pt) ProbComp) + revealDhOracleImpl D K kdf Δ tStar
  (simulateQ impl A).run' { base := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k b }

/-- Broken-DH hybrid CKA hidden-bit game. -/
@[expose] def revealDhGame [Zero Pt] [SampleableType Sc] [SampleableType CKey]
    (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (Δ tStar : ℕ) (A : RevealDhAdversary Sc Pt CKey) : ProbComp Bool := do
  let b ← ($ᵗ Bool : ProbComp Bool)
  let b' ← revealDhBranch D K kdf Δ tStar b A
  return (b == b')

/-- Broken-DH hybrid CKA advantage (`2 · |Pr[b = b'] - 1/2|`). -/
@[expose] noncomputable def revealDhAdvantage [Zero Pt] [SampleableType Sc] [SampleableType CKey]
    (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (Δ tStar : ℕ) (A : RevealDhAdversary Sc Pt CKey) : ℝ≥0∞ :=
  𝒟[revealDhGame D K kdf Δ tStar A].boolBias

theorem revealDhAdvantage_eq_boolDist [Zero Pt] [SampleableType Sc] [SampleableType CKey]
    (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (Δ tStar : ℕ) (A : RevealDhAdversary Sc Pt CKey) :
    revealDhAdvantage D K kdf Δ tStar A =
      𝒟[revealDhBranch D K kdf Δ tStar true A].boolDist
        𝒟[revealDhBranch D K kdf Δ tStar false A] := by
  have hcoin : ∀ x : Bool, 𝒟[($ᵗ Bool : ProbComp Bool)] {x} = 1 / 2 := fun _ => by simp
  rw [← evalDist_boolBias_bind_coin ($ᵗ Bool) _ _ (hcoin true) (hcoin false)]
  unfold revealDhAdvantage revealDhGame
  congr 2
  refine bind_congr fun b => ?_
  cases b <;> simp

/-- Embed a standard passive `CKA.Adversary` into `RevealDhAdversary` (making 0 `revealDh` and
0 `probeDecaps` queries). -/
@[expose] def liftToRevealDh {α : Type}
    (A : CryptoGames.CKA.AdversaryComp (HybridState Sc Pt) (HybridCoins Sc) (HybridMsg Pt) CKey α) :
    OracleComp (unifSpec + RevealDhSpec Sc Pt CKey) α :=
  simulateQ
    (QueryImpl.mk fun
      | .inl u => query (spec := unifSpec + RevealDhSpec Sc Pt CKey) (.inl u)
      | .inr c => query (spec := unifSpec + RevealDhSpec Sc Pt CKey) (.inr (.inl (.inl c))))
    A

/-- Predicate selecting active `probeDecaps` queries in `RevealDhAdversary`. -/
@[expose] def isProbeQuery : (unifSpec + RevealDhSpec Sc Pt CKey).Domain → Prop
  | .inr (.inr _) => True
  | _ => False

instance : DecidablePred (isProbeQuery (Sc := Sc) (Pt := Pt) (CKey := CKey)) :=
  fun q => by
    rcases q with _ | ((_ | _) | _)
    · exact isFalse id
    · exact isFalse id
    · exact isFalse id
    · exact isTrue trivial

end RevealDhGame

/-! ## 5. Multi-Epoch Hybrid CKA Games (`q_ep` Epochs) -/

/-- Multi-epoch hybrid CKA oracle interface (no corruptions, unconditional `revealDh`):
- `sendEpoch P`: advance epoch `t ≤ q_ep`, returning `(T_t, I_t)` where `I_t` is real (`b = false`)
  or independent uniform (`b = true`);
- `receiveEpoch P`: deliver `lastMsg` to `P`;
- `revealDh P`: unconditionally expose `P`'s classical DH state. -/
abbrev MultiEpochRevealDhSpec (Sc Pt CKey : Type) :=
  (Party →ₒ Option (HybridMsg Pt × CKey))
  + (Party →ₒ Option Unit)
  + (Party →ₒ State Sc Pt)

/-- Multi-epoch hybrid CKA oracle interface without `revealDh` (for the hybrid `min` combinator). -/
abbrev MultiEpochHybridSpec (Pt CKey : Type) :=
  (Party →ₒ Option (HybridMsg Pt × CKey))
  + (Party →ₒ Option Unit)

abbrev MultiEpochRevealDhAdv (Sc Pt CKey : Type) :=
  OracleComp (unifSpec + MultiEpochRevealDhSpec Sc Pt CKey) Bool

abbrev MultiEpochHybridAdv (Pt CKey : Type) :=
  OracleComp (unifSpec + MultiEpochHybridSpec Pt CKey) Bool

section MultiEpochGame

variable {Sc Pt CKey : Type}

/-- Hybrid `j` (`0 ≤ j ≤ q_ep`) of the broken-DH multi-epoch game: epochs `t ≤ j` return
uniform keys `$ᵗ CKey`, epochs `j < t ≤ q_ep` return real hybrid keys, and epochs `> q_ep`
are refused. -/
@[expose] def multiEpochHybridImpl [Zero Pt] [SampleableType Sc] [SampleableType CKey]
    (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey) (q_ep j : ℕ) :
    QueryImpl (MultiEpochRevealDhSpec Sc Pt CKey)
      (StateT (CryptoGames.CKA.GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp) :=
  let cka := hybridCkaScheme D K kdf
  let sendEp : QueryImpl (Party →ₒ Option (HybridMsg Pt × CKey))
      (StateT (CryptoGames.CKA.GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp) :=
    QueryImpl.mk fun P => do
      let s : CryptoGames.CKA.GameState (HybridState Sc Pt) (HybridMsg Pt) ← get
      let nextEp := s.epoch P + 1
      if !(s.canSend P) || decide (q_ep < nextEp) then return none
      let r ← liftM ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc))
      let out := cka.send (s.st P) r
      set (s.afterSend P out.1 out.2.1)
      if nextEp ≤ j then
        let I' ← liftM ($ᵗ CKey : ProbComp CKey)
        return some (out.2.1, I')
      else
        return some out.2
  let revDh : QueryImpl (Party →ₒ State Sc Pt)
      (StateT (CryptoGames.CKA.GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp) :=
    QueryImpl.mk fun P => do
      let s : CryptoGames.CKA.GameState (HybridState Sc Pt) (HybridMsg Pt) ← get
      return (s.st P).1
  sendEp + CryptoGames.CKA.receiveImpl cka + revDh

/-- Run hybrid `j` of the broken-DH multi-epoch game. -/
@[expose] def multiEpochRevealDhHybrid [Zero Pt] [SampleableType Sc] [SampleableType CKey]
    (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (q_ep j : ℕ) (A : MultiEpochRevealDhAdv Sc Pt CKey) : ProbComp Bool := do
  let k ← ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (CryptoGames.CKA.GameState (HybridState Sc Pt) (HybridMsg Pt)) ProbComp)
    + multiEpochHybridImpl D K kdf q_ep j
  (simulateQ impl A).run' (CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k false)

/-- Broken-DH multi-epoch hidden-bit game over `q_ep` epochs (`b = false` = all real = hybrid `0`;
`b = true` = all uniform = hybrid `q_ep`). -/
@[expose] def multiEpochRevealDhGame [Zero Pt] [SampleableType Sc] [SampleableType CKey]
    (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (q_ep : ℕ) (A : MultiEpochRevealDhAdv Sc Pt CKey) : ProbComp Bool := do
  let b ← ($ᵗ Bool : ProbComp Bool)
  let b' ← multiEpochRevealDhHybrid D K kdf q_ep (if b then q_ep else 0) A
  return (b == b')

/-- Broken-DH multi-epoch advantage over `q_ep` epochs. -/
@[expose] noncomputable def multiEpochRevealDhAdvantage [Zero Pt] [SampleableType Sc]
    [SampleableType CKey] (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (q_ep : ℕ) (A : MultiEpochRevealDhAdv Sc Pt CKey) : ℝ≥0∞ :=
  𝒟[multiEpochRevealDhGame D K kdf q_ep A].boolBias

theorem multiEpochRevealDhAdvantage_eq_boolDist [Zero Pt] [SampleableType Sc]
    [SampleableType CKey] (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (q_ep : ℕ) (A : MultiEpochRevealDhAdv Sc Pt CKey) :
    multiEpochRevealDhAdvantage D K kdf q_ep A =
      𝒟[multiEpochRevealDhHybrid D K kdf q_ep q_ep A].boolDist
        𝒟[multiEpochRevealDhHybrid D K kdf q_ep 0 A] := by
  have hcoin : ∀ x : Bool, 𝒟[($ᵗ Bool : ProbComp Bool)] {x} = 1 / 2 := fun _ => by simp
  rw [← evalDist_boolBias_bind_coin ($ᵗ Bool) _ _ (hcoin true) (hcoin false)]
  unfold multiEpochRevealDhAdvantage multiEpochRevealDhGame
  congr 2
  refine bind_congr fun b => ?_
  cases b <;> simp

/-- Lift a passive multi-epoch adversary (without `revealDh`) into `MultiEpochRevealDhAdv`. -/
@[expose] def liftMultiToRevealDh {α : Type}
    (A : OracleComp (unifSpec + MultiEpochHybridSpec Pt CKey) α) :
    OracleComp (unifSpec + MultiEpochRevealDhSpec Sc Pt CKey) α :=
  simulateQ
    (QueryImpl.mk fun
      | .inl u => query (spec := unifSpec + MultiEpochRevealDhSpec Sc Pt CKey) (.inl u)
      | .inr c => query (spec := unifSpec + MultiEpochRevealDhSpec Sc Pt CKey) (.inr (.inl c)))
    A

/-- Multi-epoch hybrid CKA advantage (both DH and ML-KEM-768 active, no `revealDh`). -/
@[expose] noncomputable def multiEpochHybridAdvantage [Zero Pt] [SampleableType Sc]
    [SampleableType CKey] (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (q_ep : ℕ) (A : MultiEpochHybridAdv Pt CKey) : ℝ≥0∞ :=
  multiEpochRevealDhAdvantage D K kdf q_ep (liftMultiToRevealDh A)

end MultiEpochGame

/-! ## 6. Post-Compromise Healing (PCS) Root-Key Games Under Broken Classical DH -/

/-- Oracle interface for the Broken-DH Post-Compromise Root-Key Healing game at corruption epoch
`t_corr` (healing completes at epoch `t_heal = t_corr + 2`):
- `sendStep P`: advance pre-heal epoch `< t_corr + 2` with fresh coins, returning
  `(T_t, rk_t, out_t)`;
- `sendAdvStep (P, r)`: advance epoch `≤ t_corr` with adversary-chosen coins `r`;
- `receiveStep P`: deliver `lastMsg` to `P`;
- `corruptSession ()`: when `max(t_A, t_B) ≤ t_corr`, leak BOTH parties' full states
  `(rk, st_A, st_B)` (root key + DH state + ML-KEM state);
- `revealDh P`: unconditionally leak `P`'s classical DH state at EVERY epoch;
- `challHeal P`: at epoch `t_heal = t_corr + 2` (one honest SPQR ML-KEM-768 round-trip after
  `t_corr`), return `(T_heal, rk_heal, out_heal)` (`b = false`) or `(T_heal, rk', out')` with
  uniform `(rk', out')` (`b = true`). -/
abbrev PcsRootHealSpec (Sc Pt RKey OutKey : Type) :=
  (Party →ₒ Option (HybridMsg Pt × RKey × OutKey))
  + ((Party × HybridCoins Sc) →ₒ Option (HybridMsg Pt × RKey × OutKey))
  + (Party →ₒ Option Unit)
  + (Unit →ₒ Option (RKey × HybridState Sc Pt × HybridState Sc Pt))
  + (Party →ₒ State Sc Pt)
  + (Party →ₒ Option (HybridMsg Pt × RKey × OutKey))

abbrev PcsRootHealAdv (Sc Pt RKey OutKey : Type) :=
  OracleComp (unifSpec + PcsRootHealSpec Sc Pt RKey OutKey) Bool

/-- State of `pcsRootHealGame`: hybrid CKA game state plus shared root key `rk`. -/
structure PcsRootHealState (Sc Pt RKey : Type) where
  cka : CryptoGames.CKA.GameState (HybridState Sc Pt) (HybridMsg Pt)
  rk : RKey

section PcsRootHeal

variable {Sc Pt CKey RKey OutKey : Type}

/-- Oracle implementation of the Broken-DH Post-Compromise Root-Key Healing game for root-KDF
update `rootStep : RKey → CKey → RKey × OutKey` at corruption epoch `t_corr`
(with healing challenge at `t_heal = t_corr + 2`). -/
@[expose] def pcsRootHealOracleImpl [Zero Pt] [SampleableType Sc] [SampleableType RKey]
    [SampleableType OutKey] (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (rootStep : RKey → CKey → RKey × OutKey) (t_corr : ℕ) :
    QueryImpl (PcsRootHealSpec Sc Pt RKey OutKey)
      (StateT (PcsRootHealState Sc Pt RKey) ProbComp) :=
  let cka := hybridCkaScheme D K kdf
  let tHeal := t_corr + 2
  let sendStep : QueryImpl (Party →ₒ Option (HybridMsg Pt × RKey × OutKey))
      (StateT (PcsRootHealState Sc Pt RKey) ProbComp) := QueryImpl.mk fun P => do
    let s : PcsRootHealState Sc Pt RKey ← get
    if !(s.cka.canSend P) || decide (tHeal ≤ s.cka.epoch P + 1) then return none
    let r ← liftM ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc))
    let out := cka.send (s.cka.st P) r
    let (rk', ok) := rootStep s.rk out.2.2
    set ({ cka := s.cka.afterSend P out.1 out.2.1, rk := rk' } : PcsRootHealState Sc Pt RKey)
    return some (out.2.1, rk', ok)
  let sendAdvStep : QueryImpl ((Party × HybridCoins Sc) →ₒ Option (HybridMsg Pt × RKey × OutKey))
      (StateT (PcsRootHealState Sc Pt RKey) ProbComp) := QueryImpl.mk fun ⟨P, r⟩ => do
    let s : PcsRootHealState Sc Pt RKey ← get
    if !(s.cka.canSend P) || !decide (s.cka.epoch P + 1 ≤ t_corr) then return none
    let out := cka.send (s.cka.st P) r
    let (rk', ok) := rootStep s.rk out.2.2
    set ({ cka := s.cka.afterSend P out.1 out.2.1, rk := rk' } : PcsRootHealState Sc Pt RKey)
    return some (out.2.1, rk', ok)
  let recvStep : QueryImpl (Party →ₒ Option Unit)
      (StateT (PcsRootHealState Sc Pt RKey) ProbComp) := QueryImpl.mk fun P => do
    let s : PcsRootHealState Sc Pt RKey ← get
    if !(s.cka.canReceive P) then return none
    match s.cka.lastMsg with
    | none => return none
    | some T =>
      set ({ s with cka := s.cka.afterReceive P (cka.receive (s.cka.st P) T).1 } :
        PcsRootHealState Sc Pt RKey)
      return some ()
  let corruptSess : QueryImpl (Unit →ₒ Option (RKey × HybridState Sc Pt × HybridState Sc Pt))
      (StateT (PcsRootHealState Sc Pt RKey) ProbComp) := QueryImpl.mk fun _ => do
    let s : PcsRootHealState Sc Pt RKey ← get
    if decide (max (s.cka.epoch .A) (s.cka.epoch .B) ≤ t_corr) then
      return some (s.rk, s.cka.st .A, s.cka.st .B)
    else return none
  let revDh : QueryImpl (Party →ₒ State Sc Pt)
      (StateT (PcsRootHealState Sc Pt RKey) ProbComp) := QueryImpl.mk fun P => do
    let s : PcsRootHealState Sc Pt RKey ← get
    return (s.cka.st P).1
  let challHeal : QueryImpl (Party →ₒ Option (HybridMsg Pt × RKey × OutKey))
      (StateT (PcsRootHealState Sc Pt RKey) ProbComp) := QueryImpl.mk fun P => do
    let s : PcsRootHealState Sc Pt RKey ← get
    if !(s.cka.canSend P) || s.cka.epoch P + 1 != tHeal then return none
    let r ← liftM ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc))
    let out := cka.send (s.cka.st P) r
    let (rkReal, okReal) := rootStep s.rk out.2.2
    set ({ cka := s.cka.afterSend P out.1 out.2.1, rk := rkReal } : PcsRootHealState Sc Pt RKey)
    if s.cka.b then
      let rk' ← liftM ($ᵗ RKey : ProbComp RKey)
      let ok' ← liftM ($ᵗ OutKey : ProbComp OutKey)
      return some (out.2.1, rk', ok')
    else
      return some (out.2.1, rkReal, okReal)
  sendStep + sendAdvStep + recvStep + corruptSess + revDh + challHeal

/-- Fixed-bit branch of `pcsRootHealGame`. -/
@[expose] def pcsRootHealBranch [Zero Pt] [SampleableType Sc] [SampleableType RKey]
    [SampleableType OutKey] (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (rootStep : RKey → CKey → RKey × OutKey) (t_corr : ℕ) (b : Bool)
    (A : PcsRootHealAdv Sc Pt RKey OutKey) : ProbComp Bool := do
  let k ← ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
  let rk₀ ← ($ᵗ RKey : ProbComp RKey)
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (PcsRootHealState Sc Pt RKey) ProbComp)
    + pcsRootHealOracleImpl D K kdf rootStep t_corr
  (simulateQ impl A).run'
    { cka := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k b, rk := rk₀ }

/-- Broken-DH Post-Compromise Root-Key Healing hidden-bit game. -/
@[expose] def pcsRootHealGame [Zero Pt] [SampleableType Sc] [SampleableType RKey]
    [SampleableType OutKey] (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (rootStep : RKey → CKey → RKey × OutKey) (t_corr : ℕ)
    (A : PcsRootHealAdv Sc Pt RKey OutKey) : ProbComp Bool := do
  let b ← ($ᵗ Bool : ProbComp Bool)
  let b' ← pcsRootHealBranch D K kdf rootStep t_corr b A
  return (b == b')

/-- Broken-DH Post-Compromise Root-Key Healing advantage. -/
@[expose] noncomputable def pcsRootHealAdvantage [Zero Pt] [SampleableType Sc]
    [SampleableType RKey] [SampleableType OutKey]
    (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (rootStep : RKey → CKey → RKey × OutKey) (t_corr : ℕ)
    (A : PcsRootHealAdv Sc Pt RKey OutKey) : ℝ≥0∞ :=
  𝒟[pcsRootHealGame D K kdf rootStep t_corr A].boolBias

theorem pcsRootHealAdvantage_eq_boolDist [Zero Pt] [SampleableType Sc]
    [SampleableType RKey] [SampleableType OutKey]
    (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (rootStep : RKey → CKey → RKey × OutKey) (t_corr : ℕ)
    (A : PcsRootHealAdv Sc Pt RKey OutKey) :
    pcsRootHealAdvantage D K kdf rootStep t_corr A =
      𝒟[pcsRootHealBranch D K kdf rootStep t_corr true A].boolDist
        𝒟[pcsRootHealBranch D K kdf rootStep t_corr false A] := by
  have hcoin : ∀ x : Bool, 𝒟[($ᵗ Bool : ProbComp Bool)] {x} = 1 / 2 := fun _ => by simp
  rw [← evalDist_boolBias_bind_coin ($ᵗ Bool) _ _ (hcoin true) (hcoin false)]
  unfold pcsRootHealAdvantage pcsRootHealGame
  congr 2
  refine bind_congr fun b => ?_
  cases b <;> simp

/-- `RootHealPrf`: `rootStep` viewed as a PRF keyed by the healed CKA key `I_heal : CKey` on
the adversary-known pre-heal root key `rk : RKey`. -/
@[expose] def rootHealPrf (rootStep : RKey → CKey → RKey × OutKey) :
    MACScheme CKey RKey (RKey × OutKey) where
  tag I rk := rootStep rk I

end PcsRootHeal

/-! ### Full `PRFPRNG` Multi-Step Post-Compromise Healing Game Under Broken Classical DH -/

/-- Oracle interface for the Broken-DH `PRFPRNG` Post-Compromise Healing game:
- Epochs `≤ t_corr`: `sendStep` / `sendAdvStep` / `receiveStep` / `corruptSession` (leaking full
  root state `σ` AND both hybrid CKA states);
- Epoch `t_corr + 1`: honest `sendStep` publishes fresh ML-KEM keypair `(pk_heal, dk_heal)`;
- Epochs `≥ t_corr + 2`: `challPostHeal P` steps the hybrid CKA and feeds `I_t` into `prng.up`,
  returning `(T_t, out_t)` (`b = false`) or `(T_t, out')` with uniform `out' ← $ᵗ OutKey`
  (`b = true`) for ALL post-heal epochs `t ≥ t_corr + 2`;
- `revealDh P`: unconditionally exposes `P`'s classical DH state at EVERY epoch. -/
abbrev PcsPrfPrngSpec (Sc Pt RState OutKey : Type) :=
  (Party →ₒ Option (HybridMsg Pt × OutKey))
  + ((Party × HybridCoins Sc) →ₒ Option (HybridMsg Pt × OutKey))
  + (Party →ₒ Option Unit)
  + (Unit →ₒ Option (RState × HybridState Sc Pt × HybridState Sc Pt))
  + (Party →ₒ State Sc Pt)
  + (Party →ₒ Option (HybridMsg Pt × OutKey))

abbrev PcsPrfPrngAdv (Sc Pt RState OutKey : Type) :=
  OracleComp (unifSpec + PcsPrfPrngSpec Sc Pt RState OutKey) Bool

structure PcsPrfPrngState (Sc Pt RState : Type) where
  cka : CryptoGames.CKA.GameState (HybridState Sc Pt) (HybridMsg Pt)
  σ : RState

section PcsPrfPrng

variable {Sc Pt CKey RKey RState OutKey : Type}

/-- Oracle implementation for `pcsPrfPrngHealGame`: pre-heal epochs (`< t_corr + 2`) return real
`prng` outputs; post-heal epochs (`≥ t_corr + 2`) via `challPostHeal` return real (`b = false`) or
uniform `$ᵗ OutKey` (`b = true`), even after full session corruption at `t_corr` and unconditional
classical `revealDh` exposure at every epoch. -/
@[expose] def pcsPrfPrngOracleImpl [Zero Pt] [SampleableType Sc] [SampleableType OutKey]
    (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (prng : PRFPRNG RKey RState CKey OutKey) (t_corr : ℕ) :
    QueryImpl (PcsPrfPrngSpec Sc Pt RState OutKey)
      (StateT (PcsPrfPrngState Sc Pt RState) ProbComp) :=
  let cka := hybridCkaScheme D K kdf
  let tHeal := t_corr + 2
  let sendStep : QueryImpl (Party →ₒ Option (HybridMsg Pt × OutKey))
      (StateT (PcsPrfPrngState Sc Pt RState) ProbComp) := QueryImpl.mk fun P => do
    let s : PcsPrfPrngState Sc Pt RState ← get
    if !(s.cka.canSend P) || decide (tHeal ≤ s.cka.epoch P + 1) then return none
    let r ← liftM ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc))
    let out := cka.send (s.cka.st P) r
    let (σ', ok) := prng.up s.σ out.2.2
    set ({ cka := s.cka.afterSend P out.1 out.2.1, σ := σ' } : PcsPrfPrngState Sc Pt RState)
    return some (out.2.1, ok)
  let sendAdvStep : QueryImpl ((Party × HybridCoins Sc) →ₒ Option (HybridMsg Pt × OutKey))
      (StateT (PcsPrfPrngState Sc Pt RState) ProbComp) := QueryImpl.mk fun ⟨P, r⟩ => do
    let s : PcsPrfPrngState Sc Pt RState ← get
    if !(s.cka.canSend P) || !decide (s.cka.epoch P + 1 ≤ t_corr) then return none
    let out := cka.send (s.cka.st P) r
    let (σ', ok) := prng.up s.σ out.2.2
    set ({ cka := s.cka.afterSend P out.1 out.2.1, σ := σ' } : PcsPrfPrngState Sc Pt RState)
    return some (out.2.1, ok)
  let recvStep : QueryImpl (Party →ₒ Option Unit)
      (StateT (PcsPrfPrngState Sc Pt RState) ProbComp) := QueryImpl.mk fun P => do
    let s : PcsPrfPrngState Sc Pt RState ← get
    if !(s.cka.canReceive P) then return none
    match s.cka.lastMsg with
    | none => return none
    | some T =>
      set ({ s with cka := s.cka.afterReceive P (cka.receive (s.cka.st P) T).1 } :
        PcsPrfPrngState Sc Pt RState)
      return some ()
  let corruptSess : QueryImpl (Unit →ₒ Option (RState × HybridState Sc Pt × HybridState Sc Pt))
      (StateT (PcsPrfPrngState Sc Pt RState) ProbComp) := QueryImpl.mk fun _ => do
    let s : PcsPrfPrngState Sc Pt RState ← get
    if decide (max (s.cka.epoch .A) (s.cka.epoch .B) ≤ t_corr) then
      return some (s.σ, s.cka.st .A, s.cka.st .B)
    else return none
  let revDh : QueryImpl (Party →ₒ State Sc Pt)
      (StateT (PcsPrfPrngState Sc Pt RState) ProbComp) := QueryImpl.mk fun P => do
    let s : PcsPrfPrngState Sc Pt RState ← get
    return (s.cka.st P).1
  let challPostHeal : QueryImpl (Party →ₒ Option (HybridMsg Pt × OutKey))
      (StateT (PcsPrfPrngState Sc Pt RState) ProbComp) := QueryImpl.mk fun P => do
    let s : PcsPrfPrngState Sc Pt RState ← get
    if !(s.cka.canSend P) || !decide (tHeal ≤ s.cka.epoch P + 1) then return none
    let r ← liftM ($ᵗ (HybridCoins Sc) : ProbComp (HybridCoins Sc))
    let out := cka.send (s.cka.st P) r
    let (σ', okReal) := prng.up s.σ out.2.2
    set ({ cka := s.cka.afterSend P out.1 out.2.1, σ := σ' } : PcsPrfPrngState Sc Pt RState)
    if s.cka.b then
      let ok' ← liftM ($ᵗ OutKey : ProbComp OutKey)
      return some (out.2.1, ok')
    else
      return some (out.2.1, okReal)
  sendStep + sendAdvStep + recvStep + corruptSess + revDh + challPostHeal

/-- Fixed-bit branch of `pcsPrfPrngHealGame`. -/
@[expose] def pcsPrfPrngHealBranch [Zero Pt] [SampleableType Sc] [SampleableType RKey]
    [SampleableType OutKey] (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (prng : PRFPRNG RKey RState CKey OutKey) (t_corr : ℕ) (b : Bool)
    (A : PcsPrfPrngAdv Sc Pt RState OutKey) : ProbComp Bool := do
  let k ← ($ᵗ (HybridKey Sc) : ProbComp (HybridKey Sc))
  let kr ← ($ᵗ RKey : ProbComp RKey)
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (PcsPrfPrngState Sc Pt RState) ProbComp)
    + pcsPrfPrngOracleImpl D K kdf prng t_corr
  (simulateQ impl A).run'
    { cka := CryptoGames.CKA.initState (hybridCkaScheme D K kdf) k b, σ := prng.init kr }

/-- Broken-DH `PRFPRNG` Post-Compromise Healing hidden-bit game. -/
@[expose] def pcsPrfPrngHealGame [Zero Pt] [SampleableType Sc] [SampleableType RKey]
    [SampleableType OutKey] (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (prng : PRFPRNG RKey RState CKey OutKey) (t_corr : ℕ)
    (A : PcsPrfPrngAdv Sc Pt RState OutKey) : ProbComp Bool := do
  let b ← ($ᵗ Bool : ProbComp Bool)
  let b' ← pcsPrfPrngHealBranch D K kdf prng t_corr b A
  return (b == b')

/-- Broken-DH `PRFPRNG` Post-Compromise Healing advantage. -/
@[expose] noncomputable def pcsPrfPrngHealAdvantage [Zero Pt] [SampleableType Sc]
    [SampleableType RKey] [SampleableType OutKey]
    (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (prng : PRFPRNG RKey RState CKey OutKey) (t_corr : ℕ)
    (A : PcsPrfPrngAdv Sc Pt RState OutKey) : ℝ≥0∞ :=
  𝒟[pcsPrfPrngHealGame D K kdf prng t_corr A].boolBias

theorem pcsPrfPrngHealAdvantage_eq_boolDist [Zero Pt] [SampleableType Sc]
    [SampleableType RKey] [SampleableType OutKey]
    (D : DHFun Sc Pt) (K : MlKem) (kdf : Pt → MlKemSS → CKey)
    (prng : PRFPRNG RKey RState CKey OutKey) (t_corr : ℕ)
    (A : PcsPrfPrngAdv Sc Pt RState OutKey) :
    pcsPrfPrngHealAdvantage D K kdf prng t_corr A =
      𝒟[pcsPrfPrngHealBranch D K kdf prng t_corr true A].boolDist
        𝒟[pcsPrfPrngHealBranch D K kdf prng t_corr false A] := by
  have hcoin : ∀ x : Bool, 𝒟[($ᵗ Bool : ProbComp Bool)] {x} = 1 / 2 := fun _ => by simp
  rw [← evalDist_boolBias_bind_coin ($ᵗ Bool) _ _ (hcoin true) (hcoin false)]
  unfold pcsPrfPrngHealAdvantage pcsPrfPrngHealGame
  congr 2
  refine bind_congr fun b => ?_
  cases b <;> simp

end PcsPrfPrng

/-! ## 6. Deployed SPQR V1 Per-Message Broken-DH OT-CCA Game -/

section DeployedMsgPipeline

/-- Two-stage adversary for the deployed SPQR V1 per-message broken-DH OT-CCA game:
1. `stage1` receives the leaked forward SPQR directional chain key `next'` (testing SPQR forward
   secrecy) and adaptively chooses the broken-DH Double Ratchet message seed `drSeed : BitVec 256`
   together with arbitrary state `St`.
2. `stage2` plays full one-time wire CCA (`WireAEAD.WireAdversary`) against
   `libsignalWireAead E D F ℓ codec addrs expected` under the derived key
   `deriveMessageKeys F (some pqrKey) (keyToBytes32 drSeed)`. -/
structure DeployedSpqrMsgPipelineAdv (H : Type) (ℓ : ℕ) (St : Type) where
  stage1 : BitVec 256 → ProbComp (BitVec 256 × St)
  stage2 : St → WireAEAD.WireAdversary SerializedIdentityKeys H (Plain ℓ) (List (BitVec 8)) (BitVec 64)

/-- Fixed-bit branch of the deployed SPQR V1 per-message broken-DH OT-CCA game. -/
@[expose] def deployedSpqrMsgPipelineBranch {H St : Type}
    (E D : AesKey → Block → Block) (F : ShaState → Bytes → ShaState) (ℓ : ℕ)
    (codec : WireCodec H) (addrs : H → Option Bytes) (expected : Option Bytes)
    (ctr : BitVec 32) (b : Bool) (A : DeployedSpqrMsgPipelineAdv H ℓ St) : ProbComp Bool := do
  let next ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  let (next', pqrKey) := spqrDirChainNextStep F ctr next
  let (drSeed, st) ← A.stage1 next'
  let mk := deriveMessageKeys F (some pqrKey) (keyToBytes32 drSeed)
  let ae := libsignalWireAead E D F ℓ codec addrs expected
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (WireAEAD.WireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64)) ProbComp) +
    (ae.wireEncrypt + ae.wireDecrypt)
  (simulateQ impl (A.stage2 st)).run' { key := mk, b }

/-- Hidden-bit game for the deployed SPQR V1 per-message broken-DH OT-CCA pipeline. -/
@[expose] def deployedSpqrMsgPipelineGame {H St : Type}
    (E D : AesKey → Block → Block) (F : ShaState → Bytes → ShaState) (ℓ : ℕ)
    (codec : WireCodec H) (addrs : H → Option Bytes) (expected : Option Bytes)
    (ctr : BitVec 32) (A : DeployedSpqrMsgPipelineAdv H ℓ St) : ProbComp Bool := do
  let b ← ($ᵗ Bool : ProbComp Bool)
  let b' ← deployedSpqrMsgPipelineBranch E D F ℓ codec addrs expected ctr b A
  return (b == b')

/-- Distinguishing advantage (`boolBias`) in the deployed SPQR V1 per-message broken-DH OT-CCA game. -/
@[expose] noncomputable def deployedSpqrMsgPipelineAdvantage {H St : Type}
    (E D : AesKey → Block → Block) (F : ShaState → Bytes → ShaState) (ℓ : ℕ)
    (codec : WireCodec H) (addrs : H → Option Bytes) (expected : Option Bytes)
    (ctr : BitVec 32) (A : DeployedSpqrMsgPipelineAdv H ℓ St) : ℝ≥0∞ :=
  𝒟[deployedSpqrMsgPipelineGame E D F ℓ codec addrs expected ctr A].boolBias

theorem deployedSpqrMsgPipelineAdvantage_eq_boolDist {H St : Type}
    (E D : AesKey → Block → Block) (F : ShaState → Bytes → ShaState) (ℓ : ℕ)
    (codec : WireCodec H) (addrs : H → Option Bytes) (expected : Option Bytes)
    (ctr : BitVec 32) (A : DeployedSpqrMsgPipelineAdv H ℓ St) :
    deployedSpqrMsgPipelineAdvantage E D F ℓ codec addrs expected ctr A =
      𝒟[deployedSpqrMsgPipelineBranch E D F ℓ codec addrs expected ctr true A].boolDist
        𝒟[deployedSpqrMsgPipelineBranch E D F ℓ codec addrs expected ctr false A] := by
  have hcoin : ∀ x : Bool, 𝒟[($ᵗ Bool : ProbComp Bool)] {x} = 1 / 2 := fun _ => by simp
  rw [← evalDist_boolBias_bind_coin ($ᵗ Bool) _ _ (hcoin true) (hcoin false)]
  unfold deployedSpqrMsgPipelineAdvantage deployedSpqrMsgPipelineGame
  congr 2
  refine bind_congr fun b => ?_
  cases b <;> simp

end DeployedMsgPipeline

end Computational.Proofs.Hndl.Spqr.Defs
