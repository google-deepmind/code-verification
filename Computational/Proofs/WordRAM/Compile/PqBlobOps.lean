/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.BlobAIQ  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqSitesBudget  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.AtomicSizeHonest  -- proof-setup: allow-public-import

/-!
# Leaf-block closure of the PQ pure operators (`PqBlobOps`)

Untrusted. `OpsBaseBoundedQ` for `pqAtomicOps = atomicPureOps 0 Empty` under the call predicate
`pqQ L Wn`:

* `opBlobB L o`: a kernel-decidable operator filter, `opLinB` (no `ghostSt` / `binSt` codecs),
  no `bytesAppend8` / `bytesAppend16` (whose `B 32` result can exceed the argument's block count
  by one), and byte literals of at most `L` blocks. Discharged per program by `compOpsB` (kernel
  evaluation), not assumed.
* `VarQ Wn`: the `.nat` argument of `pbVarint` has at most `Wn` bits (from a nat-width guard).

`pq_opsBaseBoundedQ`: under `pqQ L Wn`, every operator maps `BaseFits W` arguments to
`BaseFits (max W (max L (max 84 (Wn + 1))))` results. The `84` is `wrapPreKeyWire` at `ℓ = 0`.
-/

public section

set_option autoImplicit false

open CryptoVerification.E2E (Bytes PreKeyMessageFields ofU8 toU8 vecU8 wirePrekey wireWhisper)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open ReductionDsl (AtomicPureOp B PB PK PlainT SampBaseBounded U32 U64 U8 atomicPureOps bits e2eDecodePreKeyMsg e2eExpectedPreKeyMsg e2eHdrOfPreKeyMsg e2ePartneredInnerBytes e2eWireInnerBytes hdrOfV hdrT hdrV pqAtomicOps pqAtomicSamplers signalParsedT toLEBytes)

namespace Computational.Proofs.WordRAM.Compile.PqBlobOps

open List Option
open Computational.Proofs.WordRAM.Compile.BlobAIQ (OpsBaseBoundedQ)
open Computational.Proofs.WordRAM.Compile.PqSitesBudget (opLinB)
open Computational.Proofs.ReductionDsl.AtomicSizeHonest (blocks_pbytes_le_iff blocks_bytes_le_iff
  pbVarint_length_le_bits)

/-- Kernel-decidable operator filter for the leaf-block closure. -/
@[expose] def opBlobB (L : ℕ) : AtomicPureOp → Bool
  | .bytesAppend8 | .bytesAppend16 => false
  | .pbytesLit w v => decide (ReductionDsl.AtomicSort.blocks 0 Empty (.pbytes w) v ≤ L)
  | .bytesLit w v => decide (ReductionDsl.AtomicSort.blocks 0 Empty (.bytes w) v ≤ L)
  | o => opLinB o

/-- The `pbVarint` argument bit-length side condition. -/
@[expose] def VarQ (Wn : ℕ) : (o : AtomicPureOp) → (ReductionDsl.AtomicPureOp.dom 0 Empty o).denote → Prop
  | .pbVarint, n => bits n ≤ Wn
  | _, _ => True

/-- The call predicate: the static filter and the `pbVarint` side condition. -/
@[expose] def pqQ (L Wn : ℕ) (o : AtomicPureOp) (x : (ReductionDsl.AtomicPureOp.dom 0 Empty o).denote) : Prop :=
  opBlobB L o = true ∧ VarQ Wn o x

theorem bf_pbytes {w : ℕ+} {M : ℕ} {x : SignalPqxdh.Bytes} :
    (PB (ℓ := 0) (Pt := Empty) w).BaseFits M x ↔ x.length ≤ M * w :=
  blocks_pbytes_le_iff 0 Empty w x M

theorem bf_bytes {w : ℕ+} {M : ℕ} {x : Bytes} :
    (B (ℓ := 0) (Pt := Empty) w).BaseFits M x ↔ x.length ≤ M * w :=
  blocks_bytes_le_iff 0 Empty w x M

theorem bf_pbytes_of_len {w : ℕ+} {M : ℕ} (hM : 1 ≤ M) {x : SignalPqxdh.Bytes}
    (hx : x.length ≤ (w : ℕ)) : (PB (ℓ := 0) (Pt := Empty) w).BaseFits M x := by
  rw [bf_pbytes]
  calc x.length ≤ 1 * (w : ℕ) := by omega
    _ ≤ M * (w : ℕ) := Nat.mul_le_mul_right _ hM

theorem bf_bytes_of_len {w : ℕ+} {M : ℕ} (hM : 1 ≤ M) {x : Bytes}
    (hx : x.length ≤ (w : ℕ)) : (B (ℓ := 0) (Pt := Empty) w).BaseFits M x := by
  rw [bf_bytes]
  calc x.length ≤ 1 * (w : ℕ) := by omega
    _ ≤ M * (w : ℕ) := Nat.mul_le_mul_right _ hM

theorem bf_bytes_take {w : ℕ+} {K M : ℕ} (hKM : K ≤ M) (x : Bytes) :
    (B (ℓ := 0) (Pt := Empty) w).BaseFits M (x.take ((w : ℕ) * K)) := by
  rw [bf_bytes]
  have hlen : (x.take ((w : ℕ) * K)).length ≤ (w : ℕ) * K := List.length_take_le _ x
  calc (x.take ((w : ℕ) * K)).length
      ≤ (w : ℕ) * K := hlen
    _ = K * (w : ℕ) := Nat.mul_comm _ _
    _ ≤ M * (w : ℕ) := Nat.mul_le_mul_right _ hKM

theorem bf_hdrV {M : ℕ} (hM : 2 ≤ M) (m : PreKeyMessageFields) :
    (hdrT (ℓ := 0) (Pt := Empty)).BaseFits M (hdrV (e2eHdrOfPreKeyMsg m)) := by
  have h1 : 1 ≤ M := by omega
  have hik : (vecU8 m.idPub).length ≤ 32 := by simp [vecU8, toU8]
  have hek : (vecU8 m.baseKey).length ≤ 32 := by simp [vecU8, toU8]
  have hct : (vecU8 m.kyberCt).length ≤ 1568 := by simp [vecU8, toU8]
  dsimp only [hdrV, e2eHdrOfPreKeyMsg]
  refine ⟨bf_pbytes_of_len h1 hik, bf_pbytes_of_len h1 hek, h1, ?_, h1,
    bf_pbytes_of_len h1 hct⟩
  rcases m.opkId with _ | _
  · trivial
  · exact h1

theorem e2eWireInnerBytes_length_le (c : Bytes) {inner : Bytes}
    (h : e2eWireInnerBytes c = some inner) : inner.length ≤ c.length := by
  unfold e2eWireInnerBytes at h
  rcases hm : e2eDecodePreKeyMsg c with _ | m
  · rw [hm] at h
    rcases c with _ | ⟨t, body⟩
    · simp at h
    · dsimp only at h
      split at h
      · injection h with h'; subst h'; simp
      · simp at h
  · rw [hm] at h
    injection h with h'; subst h'
    exact List.length_take_le c.length m.inner

theorem e2ePartneredInnerBytes_length_le (bobAcc : Bool) (regIdA : BitVec 32)
    (hdr : SignalPqxdh.HandshakeHdr) (c : Bytes) {inner : Bytes}
    (h : e2ePartneredInnerBytes bobAcc regIdA hdr c = some inner) : inner.length ≤ c.length := by
  unfold e2ePartneredInnerBytes at h
  split at h
  · rcases hm : e2eDecodePreKeyMsg c with _ | m
    · rw [hm] at h; simp at h
    · rw [hm] at h; dsimp only at h
      split at h
      · injection h with h'; subst h'; exact List.length_take_le c.length m.inner
      · simp at h
  · rcases hm : e2eDecodePreKeyMsg c with _ | m
    · rw [hm] at h
      rcases c with _ | ⟨t, body⟩
      · simp at h
      · dsimp only at h
        split at h
        · injection h with h'; subst h'; simp
        · simp at h
    · rw [hm] at h; dsimp only at h
      split at h
      · injection h with h'; subst h'; exact List.length_take_le c.length m.inner
      · simp at h

/-- **Leaf-block closure of `pqAtomicOps`** under `pqQ L Wn`. -/
theorem pq_opsBaseBoundedQ (L Wn : ℕ) :
    OpsBaseBoundedQ (O := pqAtomicOps) (pqQ L Wn) (max L (max 84 (Wn + 1))) := by
  intro o x W hq hx0
  obtain ⟨hb, hv⟩ := hq
  have hx : (ReductionDsl.AtomicPureOp.dom 0 Empty o).BaseFits (max W (max L (max 84 (Wn + 1)))) x :=
    ReductionDsl.Ty.baseFits_mono (le_max_left _ _) _ _ hx0
  have hL : L ≤ max W (max L (max 84 (Wn + 1))) := by omega
  have h84 : 84 ≤ max W (max L (max 84 (Wn + 1))) := by omega
  have hWn : Wn + 1 ≤ max W (max L (max 84 (Wn + 1))) := by omega
  generalize max W (max L (max 84 (Wn + 1))) = M at hx hL h84 hWn ⊢
  clear hx0
  have h1 : 1 ≤ M := by omega
  cases o with
  | pbytesLit w v =>
    change ReductionDsl.AtomicSort.blocks 0 Empty (.pbytes w) v ≤ M
    exact le_trans (of_decide_eq_true hb) hL
  | bytesLit w v =>
    change ReductionDsl.AtomicSort.blocks 0 Empty (.bytes w) v ≤ M
    exact le_trans (of_decide_eq_true hb) hL
  | pbytesCat m n =>
    rcases x with ⟨x₁, x₂⟩
    have hx₁ : x₁.length ≤ M * m := bf_pbytes.1 hx.1
    have hx₂ : x₂.length ≤ M * n := bf_pbytes.1 hx.2
    change (PB (ℓ := 0) (Pt := Empty) (m + n)).BaseFits M (x₁ ++ x₂)
    rw [bf_pbytes, List.length_append, PNat.add_coe, Nat.mul_add]
    omega
  | bytesCat m n =>
    rcases x with ⟨x₁, x₂⟩
    have hx₁ : x₁.length ≤ M * m := bf_bytes.1 hx.1
    have hx₂ : x₂.length ≤ M * n := bf_bytes.1 hx.2
    change (B (ℓ := 0) (Pt := Empty) (m + n)).BaseFits M (x₁ ++ x₂)
    rw [bf_bytes, List.length_append, PNat.add_coe, Nat.mul_add]
    omega
  | pbytesCons b w =>
    have hxw : x.length ≤ M * w := bf_pbytes.1 hx
    change (PB (ℓ := 0) (Pt := Empty) (w + 1)).BaseFits M (b :: x)
    rw [bf_pbytes, List.length_cons, PNat.add_coe, PNat.val_ofNat, Nat.mul_add]
    omega
  | bytesCons b w =>
    have hxw : x.length ≤ M * w := bf_bytes.1 hx
    change (B (ℓ := 0) (Pt := Empty) (w + 1)).BaseFits M (b :: x)
    rw [bf_bytes, List.length_cons, PNat.add_coe, PNat.val_ofNat, Nat.mul_add]
    omega
  | pbytesWiden w d =>
    have hxw : x.length ≤ M * w := bf_pbytes.1 hx
    change (PB (ℓ := 0) (Pt := Empty) (w + d)).BaseFits M x
    rw [bf_pbytes, PNat.add_coe, Nat.mul_add]
    omega
  | bytesWiden w d =>
    have hxw : x.length ≤ M * w := bf_bytes.1 hx
    change (B (ℓ := 0) (Pt := Empty) (w + d)).BaseFits M x
    rw [bf_bytes, PNat.add_coe, Nat.mul_add]
    omega
  | pbytesTakeK w k =>
    change (PB (ℓ := 0) (Pt := Empty) k).BaseFits M (x.take k)
    rw [bf_pbytes]
    have hlen : (x.take k).length ≤ (k : ℕ) := List.length_take_le k x
    calc (x.take k).length ≤ 1 * (k : ℕ) := by omega
      _ ≤ M * k := Nat.mul_le_mul_right _ h1
  | bytesTakeK w k =>
    change (B (ℓ := 0) (Pt := Empty) k).BaseFits M (x.take k)
    rw [bf_bytes]
    have hlen : (x.take k).length ≤ (k : ℕ) := List.length_take_le k x
    calc (x.take k).length ≤ 1 * (k : ℕ) := by omega
      _ ≤ M * k := Nat.mul_le_mul_right _ h1
  | pbytesTake w =>
    rcases x with ⟨n, s⟩
    have hs : s.length ≤ M * w := bf_pbytes.1 hx.2
    change (PB (ℓ := 0) (Pt := Empty) w).BaseFits M (s.take n)
    rw [bf_pbytes]
    have hlen : (s.take n).length ≤ s.length := List.length_take_le' n s
    omega
  | bytesTake w =>
    rcases x with ⟨n, s⟩
    have hs : s.length ≤ M * w := bf_bytes.1 hx.2
    change (B (ℓ := 0) (Pt := Empty) w).BaseFits M (s.take n)
    rw [bf_bytes]
    have hlen : (s.take n).length ≤ s.length := List.length_take_le' n s
    omega
  | pbytesDrop w =>
    rcases x with ⟨n, s⟩
    have hs : s.length ≤ M * w := bf_pbytes.1 hx.2
    change (PB (ℓ := 0) (Pt := Empty) w).BaseFits M (s.drop n)
    rw [bf_pbytes, List.length_drop]
    omega
  | bytesDrop w =>
    rcases x with ⟨n, s⟩
    have hs : s.length ≤ M * w := bf_bytes.1 hx.2
    change (B (ℓ := 0) (Pt := Empty) w).BaseFits M (s.drop n)
    rw [bf_bytes, List.length_drop]
    omega
  | pbVarint =>
    change bits x ≤ Wn at hv
    change (PB (ℓ := 0) (Pt := Empty) 10).BaseFits M (SignalPqxdh.pbVarint x)
    rw [bf_pbytes]
    have hlen := pbVarint_length_le_bits x
    simp only [PNat.val_ofNat]
    omega
  | bytesAppend8 | bytesAppend16 => simp [opBlobB] at hb
  | spqrStateSplit | spqrStateJoin | ghostStateSplit | ghostStateJoin | encodeSessionRecord =>
    simp [opBlobB, opLinB] at hb
  | pbytesToBytes w =>
    have hxw : x.length ≤ M * w := bf_pbytes.1 hx
    change (B (ℓ := 0) (Pt := Empty) w).BaseFits M (ofU8 x)
    rw [bf_bytes]
    have hlen : (ofU8 x).length = x.length := by simp [ofU8]
    omega
  | bytesToPbytes w =>
    have hxw : x.length ≤ M * w := bf_bytes.1 hx
    change (PB (ℓ := 0) (Pt := Empty) w).BaseFits M (toU8 x)
    rw [bf_pbytes]
    have hlen : (toU8 x).length = x.length := by simp [toU8]
    omega
  | pu32Lit _ | pu32OfNat | pu32ToU32 | u32ToPu32 | u8Lit _ | u8OfNat | u64Trunc8
  | u32Lit _ | u32OfNat | u32Add | u32Sub | u64Lit _ | u64OfNat | u64Add | u64Sub | bytesToU64Le
  | bv128Lit _ | bv128Xor | bytesToBv128 | bv256Lit _ | pbytesToBv256 | bytesToBv256 =>
    change 1 ≤ M; exact h1
  | bv512Lit _ | idKeyOfPbytes | pkOfPbytes =>
    change 2 ≤ M; omega
  | plainDefault | fitPlain =>
    change 0 / 32 + 1 ≤ M; omega
  | pbytesLen _ | bytesLen _ | pu32ToNat | u8ToNat | u32ToNat | u64ToNat | finVal _ => trivial
  | pbytesEq _ _ | bytesEq _ _ | bytesLtOp _ _ | pu32Eq | u8Eq | u8Lt | u32Eq | u32Lt
  | u64Eq | u64Lt | finEq _ | bv128Eq | bv256Eq | idKeyEq | pkEq | plainEq
  | checkShortCiphertext | isValidSignalWire => trivial
  | u32BeBytes =>
    change (B (ℓ := 0) (Pt := Empty) 4).BaseFits M (CryptoGames.HMAC.toBEBytes 4 x)
    exact bf_bytes_of_len h1 (by simp [CryptoGames.HMAC.toBEBytes])
  | u64LeBytes =>
    change (B (ℓ := 0) (Pt := Empty) 8).BaseFits M (toLEBytes 8 x)
    exact bf_bytes_of_len h1 (by simp [toLEBytes])
  | bv128ToBytes16 =>
    change (B (ℓ := 0) (Pt := Empty) 16).BaseFits M (toLEBytes 16 x)
    exact bf_bytes_of_len h1 (by simp [toLEBytes])
  | bv256ToPbytes32 =>
    change (PB (ℓ := 0) (Pt := Empty) 32).BaseFits M (SignalPqxdh.word256ToBytes x)
    exact bf_pbytes_of_len h1 (by simp [SignalPqxdh.word256ToBytes])
  | bv256ToBytes32 =>
    change (B (ℓ := 0) (Pt := Empty) 32).BaseFits M (CryptoGames.HMAC.keyToBytes32 x)
    exact bf_bytes_of_len h1 (by simp [CryptoGames.HMAC.keyToBytes32])
  | bv512ToBytes64 =>
    change (B (ℓ := 0) (Pt := Empty) 64).BaseFits M (CryptoVerification.LibsignalSpqrV1.coinBytes x)
    exact bf_bytes_of_len h1 (by simp [CryptoVerification.LibsignalSpqrV1.coinBytes_length])
  | bv512ToPbytes64 =>
    change (PB (ℓ := 0) (Pt := Empty) 64).BaseFits M (toU8 (CryptoVerification.LibsignalSpqrV1.coinBytes x))
    exact bf_pbytes_of_len h1 (by simp [toU8, CryptoVerification.LibsignalSpqrV1.coinBytes_length])
  | idKeySerialize =>
    change (B (ℓ := 0) (Pt := Empty) 33).BaseFits M x.serialize
    exact bf_bytes_of_len h1 (by simp [CryptoGames.LibsignalSession.IdentityKey.serialize, CryptoGames.LibsignalSession.PublicKey.serialize])
  | pkSerialize =>
    change (B (ℓ := 0) (Pt := Empty) 33).BaseFits M x.serialize
    exact bf_bytes_of_len h1 (by simp [CryptoGames.LibsignalSession.PublicKey.serialize])
  | pkDeserialize =>
    change (ReductionDsl.Ty.opt (PK (ℓ := 0) (Pt := Empty))).BaseFits M (CryptoGames.LibsignalSession.PublicKey.deserialize x).toOption
    rcases (CryptoGames.LibsignalSession.PublicKey.deserialize x).toOption with _ | _
    · trivial
    · change 2 ≤ M; omega
  | plainToBytes =>
    change (B (ℓ := 0) (Pt := Empty) 32).BaseFits M x.toList
    rw [bf_bytes]
    simp only [List.Vector.toList_length]
    omega
  | bytesToPlain =>
    change (ReductionDsl.Ty.opt (PlainT (ℓ := 0) (Pt := Empty))).BaseFits M
      (if h : x.length = 0 then some ⟨x, h⟩ else none)
    split
    · change 0 / 32 + 1 ≤ M; omega
    · trivial
  | parsePreKeyWire =>
    have hxc : x.length ≤ M * 32 := bf_bytes.1 hx
    change (ReductionDsl.Ty.opt (.prod (U32 (ℓ := 0) (Pt := Empty)) (.prod hdrT (B 32)))).BaseFits M
      ((e2eDecodePreKeyMsg x).map fun m =>
        (m.regId, (hdrV (e2eHdrOfPreKeyMsg m), m.inner.take x.length)))
    rcases e2eDecodePreKeyMsg x with _ | m
    · trivial
    · refine ⟨h1, bf_hdrV (by omega) m, ?_⟩
      rw [bf_bytes]
      have ht := List.length_take_le x.length m.inner
      simp only [PNat.val_ofNat] at hxc ⊢
      omega
  | partneredInnerBytes =>
    rcases x with ⟨bobAcc, regIdA, hdr, c⟩
    have hcc : c.length ≤ M * 32 := bf_bytes.1 hx.2.2.2
    change (ReductionDsl.Ty.opt (B (ℓ := 0) (Pt := Empty) 32)).BaseFits M
      (e2ePartneredInnerBytes bobAcc regIdA (hdrOfV hdr) c)
    rcases h : e2ePartneredInnerBytes bobAcc regIdA (hdrOfV hdr) c with _ | inner
    · trivial
    · change (B (ℓ := 0) (Pt := Empty) 32).BaseFits M inner
      rw [bf_bytes]
      have hlen := e2ePartneredInnerBytes_length_le bobAcc regIdA (hdrOfV hdr) c h
      simp only [PNat.val_ofNat] at hcc ⊢
      omega
  | wireInnerBytes =>
    have hxc : x.length ≤ M * 32 := bf_bytes.1 hx
    change (ReductionDsl.Ty.opt (B (ℓ := 0) (Pt := Empty) 32)).BaseFits M (e2eWireInnerBytes x)
    rcases h : e2eWireInnerBytes x with _ | inner
    · trivial
    · change (B (ℓ := 0) (Pt := Empty) 32).BaseFits M inner
      rw [bf_bytes]
      have hlen := e2eWireInnerBytes_length_le x h
      simp only [PNat.val_ofNat] at hxc ⊢
      omega
  | splitWhisperWire =>
    have hxc : x.length ≤ M * 32 := bf_bytes.1 hx
    dsimp only [pqAtomicOps, atomicPureOps, ReductionDsl.AtomicPureOp.cod, ReductionDsl.AtomicPureOp.eval]
    rcases x with _ | ⟨t, body⟩
    · trivial
    · dsimp only
      split
      · change (B (ℓ := 0) (Pt := Empty) 32).BaseFits M body
        rw [bf_bytes]
        simp only [List.length_cons, PNat.val_ofNat] at hxc ⊢
        omega
      · trivial
  | signalMsgParse =>
    have hxb : x.length ≤ M * 32 := bf_bytes.1 hx
    have hslice : ∀ s : Bytes, (B (ℓ := 0) (Pt := Empty) 32).BaseFits M (s.take x.length) := by
      intro s
      rw [bf_bytes]
      have ht := List.length_take_le x.length s
      simp only [PNat.val_ofNat] at hxb ⊢
      omega
    change (ReductionDsl.Ty.opt (signalParsedT (ℓ := 0) (Pt := Empty))).BaseFits M
      (match CryptoGames.LibsignalSession.SignalMessage.tryFrom protoSignalCodec x with
        | .ok m =>
          some ((m.messageVersion, (m.senderRatchetKey, (m.counter, m.previousCounter))),
                (m.ciphertext.take x.length,
                 (m.pqRatchet.take x.length, m.addresses.map (·.take x.length))))
        | .error _ => none)
    rcases CryptoGames.LibsignalSession.SignalMessage.tryFrom protoSignalCodec x with _ | m
    · trivial
    · refine ⟨⟨h1, (by change 2 ≤ M; omega), h1, h1⟩, hslice m.ciphertext, hslice m.pqRatchet, ?_⟩
      rcases m.addresses with _ | addr
      · trivial
      · exact hslice addr
  | wrapWhisperWire =>
    change (B (ℓ := 0) (Pt := Empty) 32).BaseFits M
      (if x.isEmpty then [] else (wireWhisper :: x).take (32 * (2 * (0 / 32) + 26)))
    split
    · rw [bf_bytes]; simp
    · exact bf_bytes_take (K := 2 * (0 / 32) + 26) (by omega) _
  | wrapPreKeyWire =>
    rcases x with ⟨regIdA, hdr, inner⟩
    change (B (ℓ := 0) (Pt := Empty) 32).BaseFits M
      (if inner.isEmpty then []
       else (wirePrekey :: (e2eExpectedPreKeyMsg regIdA (hdrOfV hdr) inner).bytes).take
        (32 * (2 * (0 / 32) + 84)))
    split
    · rw [bf_bytes]; simp
    · exact bf_bytes_take (K := 2 * (0 / 32) + 84) (by omega) _
  | spqrParsePreamble =>
    have hxm : x.length ≤ M * 32 := bf_bytes.1 hx
    change (ReductionDsl.Ty.opt (.prod (U8 (ℓ := 0) (Pt := Empty)) (.prod U64 (.prod U32 (B 32))))).BaseFits M
      (match CryptoVerification.LibsignalSpqrV1.msgPreamble x with
        | .ok p => some (p.version, (p.epoch, (p.index, p.remaining.take x.length)))
        | .error _ => none)
    rcases CryptoVerification.LibsignalSpqrV1.msgPreamble x with _ | p
    · trivial
    · refine ⟨h1, h1, h1, ?_⟩
      rw [bf_bytes]
      have ht := List.length_take_le x.length p.remaining
      simp only [PNat.val_ofNat] at hxm ⊢
      omega
  | spqrAssembleMsg =>
    rcases x with ⟨ep, idx, sfx⟩
    exact bf_bytes_take (w := 32) (K := 3) (by omega)
      (CryptoVerification.LibsignalSpqrV1.encode_varint (idx.zeroExtend 64)
        (CryptoVerification.LibsignalSpqrV1.encode_varint ep [1#8]) ++ sfx.take 64)

/-- **Leaf-block closure of `pqAtomicSamplers`**: bits and indices have no base leaves; the
`bv128` / `bv256` / `bv512` draws have at most `2` blocks. -/
theorem pq_sampBaseBounded : SampBaseBounded pqAtomicSamplers 2
  | .bool, _, _, _, _, _ => trivial
  | .index _, _, _, _, _, _ => trivial
  | .base b, _, W, _, y, hy => by
    clear hy
    have h : ReductionDsl.AtomicSort.blocks 0 Empty b.sort y ≤ 2 := by
      cases b <;>
        first | exact (show (1 : ℕ) ≤ 2 by decide) | exact (show (2 : ℕ) ≤ 2 by decide)
    change ReductionDsl.AtomicSort.blocks 0 Empty b.sort y ≤ max W 2
    omega

/-- **The operator width fits `Kb`**, symbolically: for every `B_A` and every word width
`64 ≤ w`, with literal blocks `L ≤ 2` and `pbVarint` argument bits `Wn ≤ w`,
`max L (max 84 (Wn + 1)) ≤ B_A + w + 66`. -/
theorem wop_le_Kb {L Wn B_A w : ℕ} (hL : L ≤ 2) (hw : 64 ≤ w) (hWn : Wn ≤ w) :
    max L (max 84 (Wn + 1)) ≤ B_A + w + 66 := by
  omega

/-- The sampler width fits `Kb`, symbolically. -/
theorem wsamp_le_Kb {B_A w : ℕ} : 2 ≤ B_A + w + 66 := by omega

end Computational.Proofs.WordRAM.Compile.PqBlobOps
