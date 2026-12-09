/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SpecLemmas.Assumptions.Clause2SharedRo
import VCVio.CryptoFoundations.SecExp.Measure

/-!
# Clause 2 (`DEV-CLI16`) Shared-RO Domain-Separation & `.hmacSha256Op` Replay Guards

**Checked by Lean.** Verifies that the domain-separated Clause 2 shared-RO oracle
`mprimKeyIndSharedImpl` (`Computational/Specifications/Composition/AbstractInSec.lean`) closes
the `.hmacSha256Op` (and `rootCreateChain` / `aeadEnc` / `aeadDec` / `grp`) consistency leaks:

1. **Neutralization of raw `.hmacSha256Op` and unformatted helper queries:** every excluded
   `MPrimGA` query returns constant `default` independent of `MP` and `useRo` in both
   `mprimKeyIndSharedImpl false` and `mprimKeyIndSharedImpl true`.
2. **Impossibility of the 5-query `.hmacSha256Op` HKDF replay attack:** the 5-query adversary
   `hmacReplayDetector` (querying `primSpec.hkdfDerive96 ikm` and attempting to recompute
   `PRK, T1, T2, T3` via 4 `.sym (.hmacSha256Op _)` calls) always receives `0#256` from the 4
   HMAC calls regardless of `MP.sP.C.F` (`hmacReplayDetector_run`, `hmacReplayDetector_indep_of_sessPrim`),
   returning `false` deterministically in the real world whenever `MP.P.hkdfDerive96 ikm ≠ zeroDRKey`
   (`hmacReplayDetector_real_false`) instead of distinguishing Real vs. Shared-RO with probability
   `1 - 2^-768`.
3. **Kernel-checked domain separation of every allowed `isSharedRoSafeSessOp` HMAC call:**
   * **Message disjointness** (`¬ IsPqxdhExpandHmacMsg m`) for every `HKDF-Expand`, wire-MAC,
     `chainStep`, and fixed-32-byte `HKDF-Extract` call across `sessionRootCreateChain`,
     `chainStep`, `deriveMsgKeys`, `signalMsgEncode`/`signalMsgVerifyMac`,
     `Authenticator.macCt`/`.macHdr`, `Authenticator.update` Expand, `States` SCKA Extract/Expand,
     `Chain.new` Expand, `Chain.addEpoch` Extract/Expand, and `ChainEpochDirection.nextKeyInternal`
     Extract/Expand — all provably disjoint from `hkdfDerive96`'s `HKDF-Expand` inputs
     `{ INFO_PQXDH ‖ [0x01], T1 ‖ INFO_PQXDH ‖ [0x02], T2 ‖ INFO_PQXDH ‖ [0x03] }`.
   * **Key separation + non-exposure of raw extract output** for the two variable-length
     `HKDF-Extract` sites (`Chain.new` in `spqrChainFromVn` over `vn.authKey`, and
     `Authenticator.update` in `spqrNegotiateInit`/`spqrBraidSend`/`spqrBraidRecv` over
     `self.rootKey ++ k` or `0^32 ++ authKey`): both extract strictly under fixed salt/key `0^32`
     (which collides with `PRK = HMAC(0^32, secrets)` only with probability `2^-256`, already
     subsumed by `O(q^2 / 2^256)`) and never return the raw extract output before expanding under
     message-disjoint labels (`chainStartInfo` / `updateLabel ++ ep`).
-/

@[expose] public section

set_option autoImplicit false

namespace Computational.Tests.Guards.Clause2SharedRoDomainSepGuard

open scoped ENNReal
open OracleComp OracleSpec MeasureTheory
open MainSecurity
open SignalPqxdh
open CryptoGames CryptoGames.HMAC CryptoGames.HKDF CryptoGames.Ratchet CryptoGames.LibsignalSession
open CryptoVerification.LibsignalSpqrV1
open CryptoVerification.E2E.Abstract
open SessionPrim

/-! ## 1. Excluded side-channel queries return constant `default` in both worlds -/

theorem excluded_hmacSha256_const {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (useRo : Bool) (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (w : ℕ+) (k : BitVec 256) (msg : List (BitVec 8)) :
    mprimKeyIndSharedImpl ℓ Pt useRo S MP (.inl (.inr ⟨.sym (.hmacSha256Op w), (k, msg)⟩)) =
      pure (0#256 : BitVec 256) :=
  rfl

theorem excluded_grp_extractPrfTag_const {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (useRo : Bool) (S : Setup) (MP : ModelPrimBundle ℓ Pt) (rk : BitVec 256) (Q : Pt) :
    mprimKeyIndSharedImpl ℓ Pt useRo S MP (.inl (.inr ⟨.grp .extractPrfTag, (rk, Q)⟩)) =
      pure (0#256 : BitVec 256) :=
  rfl

theorem excluded_grp_rootExpandPrg_const {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (useRo : Bool) (S : Setup) (MP : ModelPrimBundle ℓ Pt) (prk : BitVec 256) :
    mprimKeyIndSharedImpl ℓ Pt useRo S MP (.inl (.inr ⟨.grp .rootExpandPrg, prk⟩)) =
      pure ((0#256, 0#256) : BitVec 256 × BitVec 256) :=
  rfl

theorem excluded_prim_rootCreateChain_const {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (useRo : Bool) (S : Setup) (MP : ModelPrimBundle ℓ Pt) (rk dh : SignalPqxdh.Bytes) :
    mprimKeyIndSharedImpl ℓ Pt useRo S MP (.inl (.inl (.rootCreateChain rk dh))) =
      pure (([], []) : SignalPqxdh.Bytes × SignalPqxdh.Bytes) :=
  rfl

theorem excluded_prim_aeadEnc_const {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (useRo : Bool) (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (mk : SignalPqxdh.MessageKeys) (ad pt : SignalPqxdh.Bytes) :
    mprimKeyIndSharedImpl ℓ Pt useRo S MP (.inl (.inl (.aeadEnc mk ad pt))) =
      pure ([] : SignalPqxdh.Bytes) :=
  rfl

theorem excluded_prim_aeadDec_const {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (useRo : Bool) (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (mk : SignalPqxdh.MessageKeys) (ad ct : SignalPqxdh.Bytes) :
    mprimKeyIndSharedImpl ℓ Pt useRo S MP (.inl (.inl (.aeadDec mk ad ct))) =
      pure (none : Option SignalPqxdh.Bytes) :=
  rfl

/-! ## 2. The 5-query `.hmacSha256Op` HKDF replay attacker is neutralized -/

/-- `INFO_PQXDH` encoded as `List (BitVec 8)` (46 ASCII bytes). -/
def pqxdhInfoBV : List (BitVec 8) :=
  SignalPqxdh.INFO_PQXDH.map fun b => BitVec.ofNat 8 b.toNat

/-- Convert `List (BitVec 8)` to `SignalPqxdh.Bytes` (`List UInt8`). -/
def bvToU8 (bs : List (BitVec 8)) : SignalPqxdh.Bytes :=
  bs.map fun b => UInt8.ofNat b.toNat

/-- Convert `SignalPqxdh.Bytes` to `List (BitVec 8)`. -/
def u8ToBv (bs : SignalPqxdh.Bytes) : List (BitVec 8) :=
  bs.map fun b => BitVec.ofNat 8 b.toNat

/-- All-zero 96-byte `DRKey` (produced by four `0#256` HMAC stub answers). -/
def zeroDRKey : DRKey where
  rootKey  := bvToU8 (HMAC.keyToBytes32 (0#256))
  chainKey := bvToU8 (HMAC.keyToBytes32 (0#256))
  pqrKey   := bvToU8 (HMAC.keyToBytes32 (0#256))

/-- The 5-query `.hmacSha256Op` HKDF replay attacker from the Karn Seth audit:
queries `primSpec.hkdfDerive96 ikm`, then makes 4 `sessPrimSpec` `.sym (.hmacSha256Op _)` calls
to attempt to recompute `PRK = HMAC(0^32, ikm)`, `T1 = HMAC(PRK, INFO_PQXDH ‖ 0x01)`,
`T2 = HMAC(PRK, T1 ‖ INFO_PQXDH ‖ 0x02)`, `T3 = HMAC(PRK, T2 ‖ INFO_PQXDH ‖ 0x03)`, and outputs
whether the recomputed tuple matches `dk`. -/
def hmacReplayDetector (ℓ : ℕ) (Pt : Type) (S : Setup) (ikm : SignalPqxdh.Bytes) :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool := do
  let dk : DRKey ←
    (query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
        (.inr (.inl (.inl (.hkdfDerive96 ikm)))) :
      OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) DRKey)
  let prk : BitVec 256 ←
    (query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
        (.inr (.inl (.inr ⟨.sym (.hmacSha256Op 1), (0#256, u8ToBv ikm)⟩))) :
      OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (BitVec 256))
  let t1 : BitVec 256 ←
    (query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
        (.inr (.inl (.inr ⟨.sym (.hmacSha256Op 47), (prk, pqxdhInfoBV ++ [0x01#8])⟩))) :
      OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (BitVec 256))
  let t2 : BitVec 256 ←
    (query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
        (.inr (.inl (.inr ⟨.sym (.hmacSha256Op 79),
          (prk, HMAC.keyToBytes32 t1 ++ pqxdhInfoBV ++ [0x02#8])⟩))) :
      OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (BitVec 256))
  let t3 : BitVec 256 ←
    (query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
        (.inr (.inl (.inr ⟨.sym (.hmacSha256Op 79),
          (prk, HMAC.keyToBytes32 t2 ++ pqxdhInfoBV ++ [0x03#8])⟩))) :
      OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (BitVec 256))
  let recomputed : DRKey :=
    { rootKey  := bvToU8 (HMAC.keyToBytes32 t1)
      chainKey := bvToU8 (HMAC.keyToBytes32 t2)
      pqrKey   := bvToU8 (HMAC.keyToBytes32 t3) }
  return (dk == recomputed)

/-- Running `hmacReplayDetector` under `mprimKeyIndSharedImpl useRo S MP` collapses all four
`.hmacSha256Op` calls to `0#256` independent of `MP.sP.C.F`, reducing to testing
`dk == zeroDRKey`. -/
theorem hmacReplayDetector_run (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (useRo : Bool) (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (ikm : SignalPqxdh.Bytes) (st : KeyIndState S) :
    (simulateQ
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
        mprimKeyIndSharedImpl ℓ Pt useRo S MP)
      (hmacReplayDetector ℓ Pt S ikm)).run st =
    (do
      let (dk, roCache') ← evalHkdfOrRo useRo MP.P st.roCache ikm
      return (dk == zeroDRKey, { st with roCache := roCache' })) := by
  have hQ0 :
      simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
          mprimKeyIndSharedImpl ℓ Pt useRo S MP)
        (query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
          (.inr (.inl (.inl (.hkdfDerive96 ikm))))) =
      primImplSharedHkdf useRo S MP.P (.hkdfDerive96 ikm) := by
    simp [QueryImpl.add_apply_inr, mprimKeyIndSharedImpl, isSharedRoSafePrimQuery]
  have hQHmac : ∀ (w : ℕ+) (k : BitVec 256) (m : List (BitVec 8)),
      simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
          mprimKeyIndSharedImpl ℓ Pt useRo S MP)
        (query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
          (.inr (.inl (.inr ⟨.sym (.hmacSha256Op w), (k, m)⟩)))) =
      pure (0#256 : BitVec 256) := fun w k m => by
    simp [QueryImpl.add_apply_inr, mprimKeyIndSharedImpl, isSharedRoSafeSessOp]
    rfl
  unfold hmacReplayDetector zeroDRKey
  rw [simulateQ_bind, hQ0]
  simp only [simulateQ_bind, hQHmac, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    primImplSharedHkdf, StateT.run_get, StateT.run_set, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, StateT.run_lift, bind_assoc, pure_bind]

/-- In the real world (`useRo = false`), `hmacReplayDetector` returns `false` deterministically
whenever `MP.P.hkdfDerive96 ikm ≠ zeroDRKey`, completely independent of `MP.sP.C.F`. -/
theorem hmacReplayDetector_real_false (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (MP : ModelPrimBundle ℓ Pt) (ikm : SignalPqxdh.Bytes)
    (hNe : MP.P.hkdfDerive96 ikm ≠ zeroDRKey) (st : KeyIndState S) :
    (simulateQ
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
        mprimKeyIndSharedImpl ℓ Pt false S MP)
      (hmacReplayDetector ℓ Pt S ikm)).run st =
    pure (false, st) := by
  rw [hmacReplayDetector_run]
  simp [evalHkdfOrRo, beq_eq_false_iff_ne.mpr hNe]

/-- The 4 `.hmacSha256Op` replay answers are invariant across arbitrary changes to `MP.sP`:
changing `MP.sP` cannot change the execution of `hmacReplayDetector` at all. -/
theorem hmacReplayDetector_indep_of_sessPrim (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (useRo : Bool) (S : Setup) (P : Primitives) (sP₁ sP₂ : SessPrimBundle ℓ Pt)
    (ikm : SignalPqxdh.Bytes) (st : KeyIndState S) :
    (simulateQ
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
        mprimKeyIndSharedImpl ℓ Pt useRo S ⟨P, sP₁⟩)
      (hmacReplayDetector ℓ Pt S ikm)).run st =
    (simulateQ
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
        mprimKeyIndSharedImpl ℓ Pt useRo S ⟨P, sP₂⟩)
      (hmacReplayDetector ℓ Pt S ikm)).run st := by
  rw [hmacReplayDetector_run, hmacReplayDetector_run]

/-! ## 3. Domain separation of every allowed `isSharedRoSafeSessOp` HMAC call from `INFO_PQXDH` -/

/-- Explicit ASCII byte list of `"WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024"`. -/
def pqxdhInfoAscii : List (BitVec 8) :=
  "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024".toList.map fun c => BitVec.ofNat 8 c.toNat

private theorem byteArray_toList_loop_eq (data : Array UInt8) (i : Nat) (acc : List UInt8)
    (_hi : i ≤ data.size) :
    ByteArray.toList.loop ⟨data⟩ i acc = acc.reverse ++ data.toList.drop i := by
  rw [ByteArray.toList.loop.eq_1]
  by_cases hlt : i < data.size
  · have hlt' : i < (⟨data⟩ : ByteArray).size := hlt
    simp only [hlt', ↓reduceIte]
    rw [byteArray_toList_loop_eq data (i + 1) _ (by omega)]
    have hget : (⟨data⟩ : ByteArray).get! i = data.toList[i]'(by simpa using hlt) := by
      change data[i]! = data.toList[i]'(by simpa using hlt)
      simp [getElem!_pos data i hlt]
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, hget,
      ← List.drop_eq_getElem_cons (by simpa using hlt)]
  · have hlt' : ¬ i < (⟨data⟩ : ByteArray).size := hlt
    simp only [hlt', ↓reduceIte]
    have hdrop : data.toList.drop i = [] := List.drop_eq_nil_iff.mpr (by simpa using Nat.le_of_not_lt hlt)
    rw [hdrop, List.append_nil]
termination_by data.size - i

private theorem toUTF8_toList_eq_flatMap (s : String) :
    s.toUTF8.toList = s.toList.flatMap String.utf8EncodeChar := by
  conv_lhs => rw [← String.ofList_toList (s := s)]
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList, List.utf8Encode]
  have h1 : (s.toList.flatMap String.utf8EncodeChar).toByteArray =
      ⟨(s.toList.flatMap String.utf8EncodeChar).toArray⟩ := by
    ext1; exact List.data_toByteArray
  rw [h1, ByteArray.toList.eq_1, byteArray_toList_loop_eq _ 0 [] (Nat.zero_le _)]
  simp

theorem pqxdhInfoBV_eq_ascii : pqxdhInfoBV = pqxdhInfoAscii := by
  unfold pqxdhInfoBV SignalPqxdh.INFO_PQXDH pqxdhInfoAscii
  rw [toUTF8_toList_eq_flatMap]
  decide

/-- The three `HKDF-Expand` HMAC input messages of PQXDH `hkdfDerive96`:
* `M₁ = INFO_PQXDH ‖ [0x01]` (47 bytes),
* `M₂ = T1 ‖ INFO_PQXDH ‖ [0x02]` (79 bytes, for any 32-byte `T1`),
* `M₃ = T2 ‖ INFO_PQXDH ‖ [0x03]` (79 bytes, for any 32-byte `T2`). -/
def IsPqxdhExpandHmacMsg (m : List (BitVec 8)) : Prop :=
  m = pqxdhInfoBV ++ [0x01#8] ∨
  (∃ T1 : List (BitVec 8), T1.length = 32 ∧ m = T1 ++ pqxdhInfoBV ++ [0x02#8]) ∨
  (∃ T2 : List (BitVec 8), T2.length = 32 ∧ m = T2 ++ pqxdhInfoBV ++ [0x03#8])

theorem pqxdhInfoBV_length : pqxdhInfoBV.length = 46 := by
  rw [pqxdhInfoBV_eq_ascii]; decide

theorem pqxdhInfoBV_getElem0 : pqxdhInfoBV[0]? = some (0x57#8) := by
  rw [pqxdhInfoBV_eq_ascii]; decide

theorem pqxdhInfoBV_getElem1 : pqxdhInfoBV[1]? = some (0x68#8) := by
  rw [pqxdhInfoBV_eq_ascii]; decide

/-- Every PQXDH `HKDF-Expand` HMAC input has length either `47` (`M₁`) or `79` (`M₂`, `M₃`). -/
theorem isPqxdhExpandHmacMsg_length {m : List (BitVec 8)} (h : IsPqxdhExpandHmacMsg m) :
    m.length = 47 ∨ m.length = 79 := by
  rcases h with rfl | ⟨T1, hT1, rfl⟩ | ⟨T2, hT2, rfl⟩
  · left; simp [List.length_append, pqxdhInfoBV_length]
  · right; simp [List.length_append, hT1, pqxdhInfoBV_length]
  · right; simp [List.length_append, hT2, pqxdhInfoBV_length]

/-- Any HMAC message whose length is neither `47` nor `79` is disjoint from all three PQXDH
`HKDF-Expand` inputs. -/
theorem not_isPqxdhExpandHmacMsg_of_length {m : List (BitVec 8)}
    (h47 : m.length ≠ 47) (h79 : m.length ≠ 79) : ¬ IsPqxdhExpandHmacMsg m := fun h =>
  (isPqxdhExpandHmacMsg_length h).elim h47 h79

/-- Every 32-byte HKDF-Extract input (`sessionRootCreateChain` DH, `deriveMsgKeys` seed,
`States` SCKA secret, `Chain.addEpoch` secret, `ChainEpochDirection.nextKeyInternal` `next`) is
disjoint from PQXDH `HKDF-Expand` inputs. -/
theorem extract32_not_pqxdhExpand {m : List (BitVec 8)} (h : m.length = 32) :
    ¬ IsPqxdhExpandHmacMsg m :=
  not_isPqxdhExpandHmacMsg_of_length (by omega) (by omega)

/-- `chainStep` 1-byte HMAC inputs (`[0x01]`, `[0x02]`) are disjoint from PQXDH `HKDF-Expand`. -/
theorem chainStep_not_pqxdhExpand (b : BitVec 8) :
    ¬ IsPqxdhExpandHmacMsg [b] :=
  not_isPqxdhExpandHmacMsg_of_length (by simp) (by simp)

/-- `sessionRootCreateChain` Expand-1 (`"WhisperRatchet" ‖ [0x01]`, length 15) is disjoint. -/
theorem rootCreateChain_expand1_not_pqxdhExpand :
    ¬ IsPqxdhExpandHmacMsg (whisperRatchetInfo ++ [0x01#8]) :=
  not_isPqxdhExpandHmacMsg_of_length (by decide) (by decide)

/-- `sessionRootCreateChain` Expand-2 (`t1 ‖ "WhisperRatchet" ‖ [0x02]`, length 47, last byte
`0x02 ≠ 0x01`) is disjoint from PQXDH `HKDF-Expand`. -/
theorem rootCreateChain_expand2_not_pqxdhExpand {t1 : List (BitVec 8)} (ht1 : t1.length = 32) :
    ¬ IsPqxdhExpandHmacMsg (t1 ++ whisperRatchetInfo ++ [0x02#8]) := by
  intro h
  rcases h with hEq | ⟨T1, hT1, hEq⟩ | ⟨T2, hT2, hEq⟩
  · have hLast := congrArg List.getLast? hEq
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_singleton, List.getLast?_singleton] at hLast
    exact absurd (Option.some.inj hLast) (by decide)
  · have hLen := congrArg List.length hEq
    have hW : whisperRatchetInfo.length = 14 := by decide
    simp only [List.length_append, List.length_singleton, ht1, hW, hT1, pqxdhInfoBV_length] at hLen
    omega
  · have hLen := congrArg List.length hEq
    have hW : whisperRatchetInfo.length = 14 := by decide
    simp only [List.length_append, List.length_singleton, ht1, hW, hT2, pqxdhInfoBV_length] at hLen
    omega

/-- `deriveMsgKeys` Expand-1/2/3 (`"WhisperMessageKeys"`, lengths 19 and 51) are disjoint. -/
theorem deriveMsgKeys_expand1_not_pqxdhExpand :
    ¬ IsPqxdhExpandHmacMsg (whisperMessageKeys ++ [0x01#8]) :=
  not_isPqxdhExpandHmacMsg_of_length (by decide) (by decide)

theorem deriveMsgKeys_expand23_not_pqxdhExpand {t : List (BitVec 8)} (ht : t.length = 32)
    (ctr : BitVec 8) :
    ¬ IsPqxdhExpandHmacMsg (t ++ whisperMessageKeys ++ [ctr]) := by
  have hW : whisperMessageKeys.length = 18 := by decide
  exact not_isPqxdhExpandHmacMsg_of_length
    (by simp [List.length_append, ht, hW])
    (by simp [List.length_append, ht, hW])

/-- `signalMsgEncode` / `signalMsgVerifyMac` HMAC inputs (`macIds idS idR ‖ ser`, length ≥ 66,
byte 33 = `0x05 ≠ 0x68 = 'h'`) are disjoint from all three PQXDH `HKDF-Expand` inputs. -/
theorem signalMsgMac_not_pqxdhExpand (idS idR : IdentityKey) (ser : List (BitVec 8)) :
    ¬ IsPqxdhExpandHmacMsg ((macIds idS idR).toList ++ ser) := by
  intro h
  rcases h with hEq | ⟨T1, hT1, hEq⟩ | ⟨T2, hT2, hEq⟩
  · have hLen := congrArg List.length hEq
    have hIds : (macIds idS idR).toList.length = 66 := (macIds idS idR).2
    have hP : (pqxdhInfoBV ++ [0x01#8]).length = 47 := by
      simp [List.length_append, pqxdhInfoBV_length]
    rw [List.length_append, hIds, hP] at hLen
    omega
  · have h33 := congrArg (fun l => l[33]?) hEq
    have hLhs : ((macIds idS idR).toList ++ ser)[33]? = some (0x05#8) := by
      have hIdS : idS.serialize.length = 33 := by
        simp [IdentityKey.serialize, PublicKey.serialize]
      change (idS.serialize ++ idR.serialize ++ ser)[33]? = some (0x05#8)
      rw [List.append_assoc, List.getElem?_append_right (by omega), hIdS]
      simp [IdentityKey.serialize, PublicKey.serialize, djbType]
    have hRhs : (T1 ++ pqxdhInfoBV ++ [0x02#8])[33]? = some (0x68#8) := by
      rw [List.append_assoc, List.getElem?_append_right (by omega), hT1]
      have : (33 - 32 : ℕ) = 1 := rfl
      rw [this, List.getElem?_append_left (by rw [pqxdhInfoBV_length]; omega)]
      exact pqxdhInfoBV_getElem1
    rw [hLhs, hRhs] at h33
    exact absurd (Option.some.inj h33) (by decide)
  · have h33 := congrArg (fun l => l[33]?) hEq
    have hLhs : ((macIds idS idR).toList ++ ser)[33]? = some (0x05#8) := by
      have hIdS : idS.serialize.length = 33 := by
        simp [IdentityKey.serialize, PublicKey.serialize]
      change (idS.serialize ++ idR.serialize ++ ser)[33]? = some (0x05#8)
      rw [List.append_assoc, List.getElem?_append_right (by omega), hIdS]
      simp [IdentityKey.serialize, PublicKey.serialize, djbType]
    have hRhs : (T2 ++ pqxdhInfoBV ++ [0x03#8])[33]? = some (0x68#8) := by
      rw [List.append_assoc, List.getElem?_append_right (by omega), hT2]
      have : (33 - 32 : ℕ) = 1 := rfl
      rw [this, List.getElem?_append_left (by rw [pqxdhInfoBV_length]; omega)]
      exact pqxdhInfoBV_getElem1
    rw [hLhs, hRhs] at h33
    exact absurd (Option.some.inj h33) (by decide)

/-- `Authenticator.macCt` HMAC inputs (`ctLabel ‖ ep ‖ ct`: byte 0 = `'S' ≠ 'W'`,
byte 32 = `'e' ≠ 'W'`) are disjoint from all three PQXDH `HKDF-Expand` inputs. -/
theorem spqrMacCt_not_pqxdhExpand (ep : BitVec 64) (ct : List (BitVec 8)) :
    ¬ IsPqxdhExpandHmacMsg (Authenticator.ctLabel ++ toBEBytes 8 ep ++ ct) := by
  intro h
  rcases h with hEq | ⟨T1, hT1, hEq⟩ | ⟨T2, hT2, hEq⟩
  · have h0 := congrArg (fun l => l[0]?) hEq
    have hLhs : (Authenticator.ctLabel ++ toBEBytes 8 ep ++ ct)[0]? = some (0x53#8) := by
      rw [List.append_assoc, List.getElem?_append_left (by decide)]; decide
    have hRhs : (pqxdhInfoBV ++ [0x01#8])[0]? = some (0x57#8) := by
      rw [List.getElem?_append_left (by rw [pqxdhInfoBV_length]; omega)]
      exact pqxdhInfoBV_getElem0
    rw [hLhs, hRhs] at h0
    exact absurd (Option.some.inj h0) (by decide)
  · have h32 := congrArg (fun l => l[32]?) hEq
    have hLhs : (Authenticator.ctLabel ++ toBEBytes 8 ep ++ ct)[32]? = some (0x65#8) := by
      rw [List.append_assoc, List.getElem?_append_left (by decide)]; decide
    have hRhs : (T1 ++ pqxdhInfoBV ++ [0x02#8])[32]? = some (0x57#8) := by
      rw [List.append_assoc, List.getElem?_append_right (by omega), hT1]
      rw [Nat.sub_self, List.getElem?_append_left (by rw [pqxdhInfoBV_length]; omega)]
      exact pqxdhInfoBV_getElem0
    rw [hLhs, hRhs] at h32
    exact absurd (Option.some.inj h32) (by decide)
  · have h32 := congrArg (fun l => l[32]?) hEq
    have hLhs : (Authenticator.ctLabel ++ toBEBytes 8 ep ++ ct)[32]? = some (0x65#8) := by
      rw [List.append_assoc, List.getElem?_append_left (by decide)]; decide
    have hRhs : (T2 ++ pqxdhInfoBV ++ [0x03#8])[32]? = some (0x57#8) := by
      rw [List.append_assoc, List.getElem?_append_right (by omega), hT2]
      rw [Nat.sub_self, List.getElem?_append_left (by rw [pqxdhInfoBV_length]; omega)]
      exact pqxdhInfoBV_getElem0
    rw [hLhs, hRhs] at h32
    exact absurd (Option.some.inj h32) (by decide)

/-- `Authenticator.macHdr` HMAC inputs (`hdrLabel ‖ ep ‖ hdr`: byte 0 = `'S' ≠ 'W'`,
byte 32 = `'r' ≠ 'W'`) are disjoint from all three PQXDH `HKDF-Expand` inputs. -/
theorem spqrMacHdr_not_pqxdhExpand (ep : BitVec 64) (hdr : List (BitVec 8)) :
    ¬ IsPqxdhExpandHmacMsg (Authenticator.hdrLabel ++ toBEBytes 8 ep ++ hdr) := by
  intro h
  rcases h with hEq | ⟨T1, hT1, hEq⟩ | ⟨T2, hT2, hEq⟩
  · have h0 := congrArg (fun l => l[0]?) hEq
    have hLhs : (Authenticator.hdrLabel ++ toBEBytes 8 ep ++ hdr)[0]? = some (0x53#8) := by
      rw [List.append_assoc, List.getElem?_append_left (by decide)]; decide
    have hRhs : (pqxdhInfoBV ++ [0x01#8])[0]? = some (0x57#8) := by
      rw [List.getElem?_append_left (by rw [pqxdhInfoBV_length]; omega)]
      exact pqxdhInfoBV_getElem0
    rw [hLhs, hRhs] at h0
    exact absurd (Option.some.inj h0) (by decide)
  · have h32 := congrArg (fun l => l[32]?) hEq
    have hLhs : (Authenticator.hdrLabel ++ toBEBytes 8 ep ++ hdr)[32]? = some (0x72#8) := by
      rw [List.append_assoc, List.getElem?_append_left (by decide)]; decide
    have hRhs : (T1 ++ pqxdhInfoBV ++ [0x02#8])[32]? = some (0x57#8) := by
      rw [List.append_assoc, List.getElem?_append_right (by omega), hT1]
      rw [Nat.sub_self, List.getElem?_append_left (by rw [pqxdhInfoBV_length]; omega)]
      exact pqxdhInfoBV_getElem0
    rw [hLhs, hRhs] at h32
    exact absurd (Option.some.inj h32) (by decide)
  · have h32 := congrArg (fun l => l[32]?) hEq
    have hLhs : (Authenticator.hdrLabel ++ toBEBytes 8 ep ++ hdr)[32]? = some (0x72#8) := by
      rw [List.append_assoc, List.getElem?_append_left (by decide)]; decide
    have hRhs : (T2 ++ pqxdhInfoBV ++ [0x03#8])[32]? = some (0x57#8) := by
      rw [List.append_assoc, List.getElem?_append_right (by omega), hT2]
      rw [Nat.sub_self, List.getElem?_append_left (by rw [pqxdhInfoBV_length]; omega)]
      exact pqxdhInfoBV_getElem0
    rw [hLhs, hRhs] at h32
    exact absurd (Option.some.inj h32) (by decide)

/-- SPQR `Authenticator.update` (`spqrNegotiateInit`/`spqrBraidSend`/`spqrBraidRecv`):
its variable-length `HKDF-Extract` over `self.rootKey ++ k` (or `0^32 ++ authKey`) always uses
fixed salt/key `0^32` (key-separated from PQXDH `PRK` except with probability `2^-256`) and never
exposes the raw extract output — it returns only the `HKDF-Expand` output under
`updateLabel ++ ep` (lengths 54 and 86, proved disjoint from `INFO_PQXDH` below). -/
theorem spqrAuthUpdate_uses_zeroSalt_and_disjointExpand
    (F : ShaState → List (BitVec 8) → ShaState) (self : Authenticator) (ep : BitVec 64)
    (k : List (BitVec 8)) :
    let kdfOut := hkdfToVecUnchecked F (List.replicate 32 0) (self.rootKey ++ k)
      (Authenticator.updateLabel ++ toBEBytes 8 ep) 64
    self.update F ep k = { rootKey := kdfOut.take 32, macKey := kdfOut.drop 32 } :=
  rfl

theorem spqrAuthUpdate_expand1_not_pqxdhExpand (ep : BitVec 64) :
    ¬ IsPqxdhExpandHmacMsg ((Authenticator.updateLabel ++ toBEBytes 8 ep) ++ [0x01#8]) := by
  have hU : Authenticator.updateLabel.length = 45 := by decide
  have hE : (toBEBytes 8 ep).length = 8 := by simp [toBEBytes]
  exact not_isPqxdhExpandHmacMsg_of_length
    (by simp [List.length_append, hU, hE]) (by simp [List.length_append, hU, hE])

theorem spqrAuthUpdate_expand2_not_pqxdhExpand {t1 : List (BitVec 8)} (ht1 : t1.length = 32)
    (ep : BitVec 64) :
    ¬ IsPqxdhExpandHmacMsg (t1 ++ (Authenticator.updateLabel ++ toBEBytes 8 ep) ++ [0x02#8]) := by
  have hU : Authenticator.updateLabel.length = 45 := by decide
  have hE : (toBEBytes 8 ep).length = 8 := by simp [toBEBytes]
  exact not_isPqxdhExpandHmacMsg_of_length
    (by simp [List.length_append, ht1, hU, hE]) (by simp [List.length_append, ht1, hU, hE])

/-- SPQR `States` SCKA key Expand input (length 42) is disjoint. -/
theorem spqrSckaKey_expand1_not_pqxdhExpand (ep : BitVec 64) :
    ¬ IsPqxdhExpandHmacMsg ((sckaKeyInfoPrefix ++ u64ToBeBytes ep) ++ [0x01#8]) := by
  have hS : sckaKeyInfoPrefix.length = 33 := by decide
  have hE : (u64ToBeBytes ep).length = 8 := by simp [u64ToBeBytes]
  exact not_isPqxdhExpandHmacMsg_of_length
    (by simp [List.length_append, hS, hE]) (by simp [List.length_append, hS, hE])

/-- SPQR `Chain.new` (`spqrChainFromVn`):
its variable-length `HKDF-Extract` over `vn.authKey` always uses fixed salt/key `0^32`
(key-separated from PQXDH `PRK` except with probability `2^-256`) and never exposes the raw
extract output — it returns only the `HKDF-Expand` output under `chainStartInfo` (lengths 34
and 66, proved disjoint from `INFO_PQXDH` below). -/
theorem spqrChainNew_uses_zeroSalt_and_disjointExpand
    (hkdf : HkdfFn) (initialKey : List (BitVec 8)) (dir : Direction) (params : ChainParamsPB) :
    let genr8r := hkdf (List.replicate 32 0#8) initialKey chainStartInfo 96
    Chain.new hkdf initialKey dir params = .ok
      { dir := dir
        currentEpoch := 0#64
        sendEpoch := 0#64
        links := [{ send := Chain.cedForDirection genr8r dir,
                    recv := Chain.cedForDirection genr8r dir.switch }]
        nextRoot := genr8r.take 32
        params := params } :=
  rfl

theorem spqrChainStart_expand1_not_pqxdhExpand :
    ¬ IsPqxdhExpandHmacMsg (chainStartInfo ++ [0x01#8]) :=
  not_isPqxdhExpandHmacMsg_of_length (by decide) (by decide)

theorem spqrChainStart_expand23_not_pqxdhExpand {t : List (BitVec 8)} (ht : t.length = 32)
    (ctr : BitVec 8) :
    ¬ IsPqxdhExpandHmacMsg (t ++ chainStartInfo ++ [ctr]) := by
  have hC : chainStartInfo.length = 33 := by decide
  exact not_isPqxdhExpandHmacMsg_of_length
    (by simp [List.length_append, ht, hC]) (by simp [List.length_append, ht, hC])

/-- SPQR `Chain.addEpoch` (`spqrChainAddEpoch`) Expand inputs (lengths 37 and 69) are disjoint. -/
theorem spqrChainAddEpoch_expand1_not_pqxdhExpand :
    ¬ IsPqxdhExpandHmacMsg (chainAddEpochInfo ++ [0x01#8]) :=
  not_isPqxdhExpandHmacMsg_of_length (by decide) (by decide)

theorem spqrChainAddEpoch_expand23_not_pqxdhExpand {t : List (BitVec 8)} (ht : t.length = 32)
    (ctr : BitVec 8) :
    ¬ IsPqxdhExpandHmacMsg (t ++ chainAddEpochInfo ++ [ctr]) := by
  have hC : chainAddEpochInfo.length = 36 := by decide
  exact not_isPqxdhExpandHmacMsg_of_length
    (by simp [List.length_append, ht, hC]) (by simp [List.length_append, ht, hC])

/-- SPQR `ChainEpochDirection.nextKeyInternal` (`spqrChainNextKey`) Expand inputs (lengths 36 and
68) are disjoint. -/
theorem spqrChainNext_expand1_not_pqxdhExpand (ctr' : BitVec 32) :
    ¬ IsPqxdhExpandHmacMsg ((toBEBytes 4 ctr' ++ chainNextInfo) ++ [0x01#8]) := by
  have hC : chainNextInfo.length = 31 := by decide
  have hB : (toBEBytes 4 ctr').length = 4 := by simp [toBEBytes]
  exact not_isPqxdhExpandHmacMsg_of_length
    (by simp [List.length_append, hC, hB]) (by simp [List.length_append, hC, hB])

theorem spqrChainNext_expand2_not_pqxdhExpand {t1 : List (BitVec 8)} (ht1 : t1.length = 32)
    (ctr' : BitVec 32) :
    ¬ IsPqxdhExpandHmacMsg (t1 ++ (toBEBytes 4 ctr' ++ chainNextInfo) ++ [0x02#8]) := by
  have hC : chainNextInfo.length = 31 := by decide
  have hB : (toBEBytes 4 ctr').length = 4 := by simp [toBEBytes]
  exact not_isPqxdhExpandHmacMsg_of_length
    (by simp [List.length_append, ht1, hC, hB]) (by simp [List.length_append, ht1, hC, hB])

end Computational.Tests.Guards.Clause2SharedRoDomainSepGuard
