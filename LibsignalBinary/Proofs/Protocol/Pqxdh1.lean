/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge
import LibsignalBinary.Proofs.SpecLemmas.LibsignalE2E.PqxdhModelLink

/-!
# PQXDH Canonicality & Bob Session Soundness Bridges (`LibsignalBinary.Proofs.Protocol.Pqxdh1`)

Re-exports `Pqxdh1a`'s `aarch64` layouts and pure evaluators, and proves the pure soundness
bridges `publicKeyIsCanonicalPure_eq_modelPrims` and `pqxdhBob_sound_acceptInput` connecting
`pqxdhBobPreDecapsOk` and `pqxdhBobEval` to `SignalPqxdh.Model.acceptKeys`,
`initializeRecipientSession`, and `ProtoSessionData.ofSession` (`PqDir.lean` /
`PqxdhCorrectModel.lean`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.Pqxdh1

export LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  handshakeKeysDeriveSym pqxdhAcceptSym initializeBobSessionSym
  publicKeyIsCanonicalSym sessionStateWithSenderChainSym
)
export LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  OptKeyPairAt HandshakeKeysAt RecipientParamsOwn SessionStructureResultOwn
)
export LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  pqxdhInfoBytes pqxdhInfoBytes_length pqxdhInfoBytes_eq_rodata pqxdhInfoBytes_eq_ofU8
)
export LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  pqxdhDeriveKeys pqxdhBobPreDecapsOk pqxdhAcceptEval pqxdhBobEval
)
export LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  hkdfExpand_96_eq hkdfExpand_96_length pqxdhDeriveKeys_lengths
  ofU8_hmacSha256Ref pqxdhDeriveKeys_eq_modelPrims
)

open VerifiedLibraries.Common (
  p25519 edOrderL leBytesToNat edZero edSmul fpInv recoverXEven
)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.LibsignalSession (
  PublicKey IdentityKey SessionState currentVersion initializeRecipientSession
)
open CryptoGames.LibsignalSessionApi (Session)
open CryptoVerification.LibsignalSpqrV1 (spqrV1Init)
open CryptoVerification.E2E (
  UnreachedPqxdhPrimitives PEParams LocalIdentity ResponderPreKeySecrets PreKeyMessageFields
  ofU8 toU8 kyberKey u8Vec vecU8 blockLevelPrims modelPrims keyPairOf pqxdhSpqrSession acceptInput
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProtoChainData ProtoChainKeyData ProtoSessionData
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (publicKeyIsCanonicalPure)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (protoSessionNew)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (ofU8_append ofU8_replicate)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (
  keyToBytes32_bytesToKey32
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge (
  ofU8_toU8 toU8_ofU8 ofU8_length u8Vec_vecU8 montLiftEd isCanonicalRef_blockLevelPrims_eq
)

attribute [local irreducible] fpInv recoverXEven edSmul

private theorem leBytesToNat_cons_eq (b : BitVec 8) (bs : List (BitVec 8)) :
    leBytesToNat (b :: bs) = b.toNat + 256 * leBytesToNat bs := by
  unfold leBytesToNat
  change leBytesToNat bs * 256 + b.toNat = b.toNat + 256 * leBytesToNat bs
  omega

private theorem leBytesToNat_append_eq :
    ∀ (xs ys : List (BitVec 8)),
      leBytesToNat (xs ++ ys) = leBytesToNat xs + 256 ^ xs.length * leBytesToNat ys
  | [], _ => by simp [leBytesToNat]
  | x :: xs, ys => by
    simp only [List.cons_append, List.length_cons, leBytesToNat_cons_eq,
      leBytesToNat_append_eq xs ys, Nat.pow_succ]
    rw [Nat.mul_add, ← Nat.mul_assoc (256 : Nat), Nat.mul_comm 256 (256 ^ xs.length),
        Nat.mul_assoc, Nat.add_assoc]

private theorem leBytesToNat_lt_pow :
    ∀ (xs : List (BitVec 8)), leBytesToNat xs < 256 ^ xs.length
  | [] => by simp [leBytesToNat]
  | x :: xs => by
    rw [leBytesToNat_cons_eq, List.length_cons, Nat.pow_succ]
    have hx := x.isLt
    have ih := leBytesToNat_lt_pow xs
    omega

private theorem leBytesToNat_eq_all_ff_iff :
    ∀ (n : Nat) (xs : List (BitVec 8)), xs.length = n →
      (leBytesToNat xs = 256 ^ n - 1 ↔ xs = List.replicate n 0xff#8)
  | 0, xs, hlen => by
    have hnil := List.eq_nil_of_length_eq_zero hlen; subst hnil; simp [leBytesToNat]
  | n + 1, [], hlen => by simp at hlen
  | n + 1, x :: xs, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    rw [leBytesToNat_cons_eq, List.replicate_succ, List.cons.injEq, Nat.pow_succ]
    have hx_lt : x.toNat < 256 := x.isLt
    have hxs_lt : leBytesToNat xs < 256 ^ n := by simpa [hlen] using leBytesToNat_lt_pow xs
    have hpow_pos : 1 ≤ 256 ^ n := Nat.one_le_pow n 256 (by decide)
    constructor
    · intro heq
      have hx255 : x.toNat = 255 := by omega
      have hxs_max : leBytesToNat xs = 256 ^ n - 1 := by omega
      exact ⟨BitVec.eq_of_toNat_eq hx255, (leBytesToNat_eq_all_ff_iff n xs hlen).mp hxs_max⟩
    · rintro ⟨rfl, rfl⟩
      have hxs_max := (leBytesToNat_eq_all_ff_iff n (List.replicate n 0xff#8)
        List.length_replicate).mpr rfl
      change (255 : Nat) + 256 * leBytesToNat (List.replicate n 0xff#8) = 256 ^ n * 256 - 1
      omega

private theorem bv8_80_aux : ∀ hi lo : Fin 16,
    let bv := BitVec.ofNat 8 (16 * hi.val + lo.val)
    (bv &&& 0x80#8 == 0#8) = decide (bv.toNat < 128) := by decide

private theorem uint8_and_80_eq_zero (b : UInt8) :
    ((b &&& 0x80) == 0) = decide (b.toNat < 128) := by
  rcases b with ⟨bv⟩
  have hlt := bv.isLt
  have hbv : bv = BitVec.ofNat 8 (16 * (bv.toNat / 16) + bv.toNat % 16) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.div_add_mod, Nat.mod_eq_of_lt hlt]
  change (bv &&& 0x80#8 == 0#8) = decide (bv.toNat < 128)
  rw [hbv]
  exact bv8_80_aux ⟨bv.toNat / 16, by omega⟩ ⟨bv.toNat % 16, by omega⟩

private theorem bv8_7f_aux : ∀ hi lo : Fin 16,
    let bv := BitVec.ofNat 8 (16 * hi.val + lo.val)
    (bv &&& 0x7f#8 == 0x7f#8) = decide (bv.toNat = 127 ∨ bv.toNat = 255) := by decide

private theorem uint8_and_7f_eq_7f (b : UInt8) :
    ((b &&& 0x7F) == 0x7F) = decide (b.toNat = 127 ∨ b.toNat = 255) := by
  rcases b with ⟨bv⟩
  have hlt := bv.isLt
  have hbv : bv = BitVec.ofNat 8 (16 * (bv.toNat / 16) + bv.toNat % 16) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.div_add_mod, Nat.mod_eq_of_lt hlt]
  change (bv &&& 0x7f#8 == 0x7f#8) = decide (bv.toNat = 127 ∨ bv.toNat = 255)
  rw [hbv]
  exact bv8_7f_aux ⟨bv.toNat / 16, by omega⟩ ⟨bv.toNat % 16, by omega⟩

private theorem scalarIsInRange_vecU8_eq (v : List.Vector (BitVec 8) 32) :
    (((vecU8 v).getD 31 0 &&& 0x80) == 0 && SignalPqxdh.scalarIsInRange (vecU8 v)) =
      decide (leBytesToNat v.toList < p25519) := by
  rcases v with ⟨bs, hbs⟩
  have hpk_len : (toU8 bs).length = 32 := by simp [toU8, hbs]
  set pk := toU8 bs
  set b0 : UInt8 := pk.getD 0 0
  set mid : List UInt8 := (pk.drop 1).take 30
  set b31 : UInt8 := pk.getD 31 0
  have hmid_len : mid.length = 30 := by simp [mid, hpk_len]
  have hpk_split : pk = [b0] ++ mid ++ [b31] := by
    refine List.ext_getElem (by simp [hmid_len, hpk_len]) fun i hi1 hi2 => ?_
    by_cases h0 : i = 0
    · subst h0
      have h0_eq : ([b0] ++ mid ++ [b31])[0]'hi2 = b0 := rfl
      rw [h0_eq]
      dsimp only [b0]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      rfl
    · by_cases h31 : i = 31
      · subst h31
        have hm : ([b0] ++ mid ++ [b31])[31]'(by simp [hmid_len]) = b31 := by
          rw [List.getElem_append_right (by simp [hmid_len])]; simp [hmid_len]
        rw [hm]
        dsimp only [b31]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        rfl
      · have him : i - 1 < mid.length := by omega
        have hstep : ([b0] ++ (mid ++ [b31]))[i]'(by simp [hmid_len]; omega) =
            (mid ++ [b31])[i - 1]'(by simp [hmid_len]; omega) := by
          cases i with | zero => contradiction | succ _ => rfl
        simp only [List.append_assoc] at *
        rw [List.getElem_append_left him] at hstep
        rw [hstep]; simp only [mid, List.getElem_take, List.getElem_drop]; congr 1; omega
  have hbs_eq : bs = [b0.toBitVec] ++ ofU8 mid ++ [b31.toBitVec] := by
    have h1 := congrArg ofU8 hpk_split
    dsimp only [pk] at h1
    rw [ofU8_toU8, ofU8_append, ofU8_append] at h1
    exact h1
  have hval : leBytesToNat bs =
      b0.toNat + 256 * leBytesToNat (ofU8 mid) + 256 ^ 31 * b31.toNat := by
    rw [hbs_eq, leBytesToNat_append_eq, leBytesToNat_append_eq]
    simp only [List.length_append, List.length_singleton, ofU8_length, hmid_len,
      leBytesToNat_cons_eq, show leBytesToNat [] = 0 from rfl]
    change (b0.toBitVec.toNat + 256 * 0 + 256 ^ 1 * leBytesToNat (ofU8 mid)) +
      256 ^ 31 * (b31.toBitVec.toNat + 256 * 0) = _
    have hb0n : b0.toBitVec.toNat = b0.toNat := rfl
    have hb31n : b31.toBitVec.toNat = b31.toNat := rfl
    rw [hb0n, hb31n]; omega
  have hmid_ff : (mid == List.replicate 30 (0xFF : UInt8)) = true ↔
      leBytesToNat (ofU8 mid) = 256 ^ 30 - 1 := by
    rw [beq_iff_eq, leBytesToNat_eq_all_ff_iff 30 (ofU8 mid) (by rw [ofU8_length]; exact hmid_len)]
    constructor
    · intro h; rw [h]; exact ofU8_replicate 30 0xFF
    · intro h
      have h1 := congrArg toU8 h
      rw [toU8_ofU8] at h1
      rw [h1]
      simp only [toU8, List.map_replicate]
      rfl
  have h80 := uint8_and_80_eq_zero
  have h7f := uint8_and_7f_eq_7f
  have hed : ∀ b : UInt8, decide (b ≥ (0xED : UInt8)) = decide (b.toNat ≥ 237) := fun _ => rfl
  have hb0_lt : b0.toNat < 256 := b0.toBitVec.isLt
  have hb31_lt : b31.toNat < 256 := b31.toBitVec.isLt
  have hmid_lt : leBytesToNat (ofU8 mid) < 256 ^ 30 := by
    simpa [ofU8_length, hmid_len] using leBytesToNat_lt_pow (ofU8 mid)
  have hp30_val : 256 ^ 30 = 2 ^ 240 := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
  have hp31 : 256 ^ 31 = 256 * 256 ^ 30 := by rw [Nat.pow_succ, Nat.mul_comm]
  have hp30 : 1 ≤ 256 ^ 30 := Nat.one_le_pow 30 256 (by decide)
  have hp : p25519 = 237 + 256 * (256 ^ 30 - 1) + 256 ^ 31 * 127 := by
    have h255 : (2 : Nat) ^ 255 = 256 ^ 31 * 128 := by
      rw [hp31, hp30_val, show (256 : Nat) = 2 ^ 8 from rfl, show (128 : Nat) = 2 ^ 7 from rfl,
          ← Nat.pow_add, ← Nat.pow_add]
    unfold p25519
    omega
  apply Bool.eq_iff_iff.mpr
  change (((b31 &&& 0x80) == 0) && (((b31 &&& 0x80) == 0) &&
    !(decide (b0 ≥ (0xED : UInt8)) && (mid == List.replicate 30 0xFF) &&
      ((b31 &&& 0x7F) == 0x7F)))) = true ↔ decide (leBytesToNat bs < p25519) = true
  rw [← Bool.and_assoc, Bool.and_self, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      ne_eq, Bool.and_eq_true, Bool.and_eq_true, h80, hed, hmid_ff, h7f,
      decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq,
      hval, hp]
  constructor
  · rintro ⟨h128, hnot⟩
    by_cases h127 : b31.toNat < 127
    · have hle : b31.toNat + 1 ≤ 127 := by omega
      have hmul := Nat.mul_le_mul_left (256 ^ 31) hle
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    · have hb31_eq : b31.toNat = 127 := by omega
      by_cases hm_eq : leBytesToNat (ofU8 mid) = 256 ^ 30 - 1
      · have hnot_ed : ¬ (b0.toNat ≥ 237) := fun hge => hnot ⟨⟨hge, hm_eq⟩, Or.inl hb31_eq⟩
        omega
      · omega
  · intro hlt
    have h128 : b31.toNat < 128 := by
      by_contra hge
      have hge128 : 128 ≤ b31.toNat := by omega
      have : 256 ^ 31 * 128 ≤ 256 ^ 31 * b31.toNat := Nat.mul_le_mul_left _ hge128
      omega
    refine ⟨h128, fun ⟨⟨hge, hm_eq⟩, h7f_or⟩ => ?_⟩
    rcases h7f_or with h127 | h255 <;> omega

private theorem modelPrims_eq_def (X : UnreachedPqxdhPrimitives) (W : PEParams) :
    modelPrims X W =
      let B := blockLevelPrims X W
      let B1 : SignalPqxdh.Primitives := { B with sha512 := SignalPqxdh.sha512Ref B }
      { B1 with
        sigVerify := SignalPqxdh.xeddsaVerifyRef B1
        isCanonical := SignalPqxdh.isCanonicalRef B1
        hkdfDerive96 := SignalPqxdh.hkdfDerive96Ref B1
        rootCreateChain := SignalPqxdh.rootCreateChainRef B1
        chainKdfSeed := SignalPqxdh.chainKdfSeedRef B1
        chainKdfNext := SignalPqxdh.chainKdfNextRef B1
        deriveMsgKeys := SignalPqxdh.deriveMsgKeysRef B1
        aeadEnc := SignalPqxdh.aes256CbcHmacEncRef B1
        aeadDec := SignalPqxdh.aes256CbcHmacDecRef B1 } := rfl

private theorem upd_isCanonical (B : SignalPqxdh.Primitives) (sv f h96 rcc cks ckn dmk ae ad)
    (pk : List UInt8) :
    ({ B with sigVerify := sv, isCanonical := f, hkdfDerive96 := h96, rootCreateChain := rcc,
              chainKdfSeed := cks, chainKdfNext := ckn, deriveMsgKeys := dmk,
              aeadEnc := ae, aeadDec := ad } : SignalPqxdh.Primitives).isCanonical pk = f pk := rfl

private theorem upd_sha512_isCanonicalRef (B : SignalPqxdh.Primitives)
    (s : List UInt8 → List UInt8) (pk : List UInt8) :
    SignalPqxdh.isCanonicalRef { B with sha512 := s } pk =
      SignalPqxdh.isCanonicalRef B pk := rfl

private theorem defsMontLiftEd_eq (u : List.Vector (BitVec 8) 32) (s : BitVec 8) :
    LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.montLiftEd u s = montLiftEd u s := by
  unfold LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto.montLiftEd montLiftEd
  rfl

private theorem match_can_bool_eq (opt : Option VerifiedLibraries.Common.EdPoint)
    (q : VerifiedLibraries.Common.EdPoint → Bool) (b : Bool) :
    (match opt with | none => false | some P => q P && b) =
      (if b = true then match opt with | some P => q P | none => false else false) := by
  cases opt <;> cases b <;> simp

/-- Equivalence of `publicKeyIsCanonicalPure` and `(modelPrims X W).isCanonical`. -/
theorem publicKeyIsCanonicalPure_eq_modelPrims
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (pk : PublicKey) :
    publicKeyIsCanonicalPure pk = (modelPrims X W).isCanonical (vecU8 pk.bytes) := by
  have hmp_can : (modelPrims X W).isCanonical (vecU8 pk.bytes) =
      SignalPqxdh.isCanonicalRef (blockLevelPrims X W) (vecU8 pk.bytes) :=
    (congrArg (fun M : SignalPqxdh.Primitives => M.isCanonical (vecU8 pk.bytes))
      (modelPrims_eq_def X W)).trans
      ((upd_isCanonical _ _ _ _ _ _ _ _ _ _ (vecU8 pk.bytes)).trans
        (upd_sha512_isCanonicalRef _ _ (vecU8 pk.bytes)))
  rw [hmp_can, isCanonicalRef_blockLevelPrims_eq, u8Vec_vecU8]
  have hlen32 : ((vecU8 pk.bytes).length == 32) = true := by
    simp [vecU8, toU8]
  rw [hlen32, Bool.true_and, scalarIsInRange_vecU8_eq pk.bytes]
  unfold publicKeyIsCanonicalPure
  rw [defsMontLiftEd_eq pk.bytes 0#8]
  exact match_can_bool_eq (montLiftEd pk.bytes 0#8) (fun P => edSmul edOrderL P == edZero)
    (decide (leBytesToNat pk.bytes.toList < p25519))

private theorem dh_nonZero_vecU8_iff (v : List.Vector (BitVec 8) 32) :
    (v.toList != List.replicate 32 0#8) = (vecU8 v != List.replicate 32 (0 : UInt8)) := by
  unfold vecU8
  cases h : (v.toList == List.replicate 32 0#8)
  · have hne : v.toList ≠ List.replicate 32 0#8 := by simpa [beq_eq_false_iff_ne] using h
    have hv_ne : toU8 v.toList ≠ List.replicate 32 (0 : UInt8) := by
      intro hc; apply hne
      have h1 := congrArg ofU8 hc
      rw [ofU8_toU8, ofU8_replicate] at h1
      exact h1
    simp only [bne, h, Bool.not_false]
    exact (bne_iff_ne.mpr hv_ne).symm
  · have heq : v.toList = List.replicate 32 0#8 := by simpa [beq_iff_eq] using h
    have hv_eq : toU8 v.toList = List.replicate 32 (0 : UInt8) := by
      rw [heq]; simp only [toU8, List.map_replicate]; rfl
    simp only [bne, h, Bool.not_true]
    exact (bne_eq_false_iff_eq.mpr hv_eq).symm

private theorem dh_zero_beq_eq (v : List.Vector (BitVec 8) 32) :
    (v.toList == List.replicate 32 0#8) = !(vecU8 v != List.replicate 32 (0 : UInt8)) := by
  rw [← dh_nonZero_vecU8_iff, bne, Bool.not_not]

/-- Exact soundness bridge between `pqxdhBobPreDecapsOk`, `pqxdhBobEval`,
`SignalPqxdh.Model.acceptKeys`, and `initializeRecipientSession` (`PqDir.lean` /
`PqxdhCorrectModel.lean`). -/
theorem pqxdhBob_sound_acceptInput
    (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8))
    (me : LocalIdentity) (k : ResponderPreKeySecrets) (m : PreKeyMessageFields)
    (hX : W.C.X = x25519Ref)
    (hdecaps : ∀ (sk : List.Vector (BitVec 8) 3168) (ct : List.Vector (BitVec 8) 1568),
      kyberDecaps sk.toList ct.toList = (W.Q.decaps sk ct).toList)
    (hspqr : ∀ pqrKey : List (BitVec 8), pqrKey.length = 32 →
      spqrInitB2A false pqrKey = spqrV1Init W.C.F W.Q.K .b2a (bytesToKey32 pqrKey))
    (hopk_match : ∀ i sk j, k.opk = some (i, sk) → m.opkId = some j → i = j)
    (hopk_present : k.opk.isSome = m.opkId.isSome) :
    let idB := keyPairOf W.C me.idPriv
    let spk := keyPairOf W.C k.spkPriv
    let ourOpkKp := k.opk.map fun (_, sk) => keyPairOf W.C sk
    let theirIk : IdentityKey := ⟨⟨m.idPub⟩⟩
    let theirEk : PublicKey := ⟨m.baseKey⟩
    let ctBs := kyberKey m.kyberCt
    (pqxdhBobPreDecapsOk ⟨idB.publicKey⟩ idB.privateKey spk theirIk theirEk ctBs ourOpkKp =
      (SignalPqxdh.Model.acceptKeys (modelPrims X W) (acceptInput W me k m)).isSome) ∧
    (match pqxdhBobEval W.C.F kyberDecaps spqrInitB2A ⟨idB.publicKey⟩ idB.privateKey spk
        theirIk theirEk k.kpkPub.toList k.kpkSec.toList ctBs ourOpkKp false spk,
        SignalPqxdh.Model.acceptKeys (modelPrims X W) (acceptInput W me k m) with
     | .ok sd, some dk =>
       let st0 : SessionState (List (BitVec 8)) :=
         initializeRecipientSession (pqxdhSpqrSession W) ⟨idB.publicKey⟩ theirIk spk
           (bytesToKey32 (ofU8 dk.rootKey))
           (bytesToKey32 (ofU8 dk.chainKey))
           (bytesToKey32 (ofU8 dk.pqrKey))
       let sess0 : Session (List (BitVec 8)) :=
         { state := st0
           pendingPreKey := none
           pendingKyberPreKey := none
           localRegistrationId := 0#32
           remoteRegistrationId := 0#32
           aliceBaseKey := theirEk.serialize }
       sd = ProtoSessionData.ofSession sess0
     | .error _, none => True
     | _, _ => False) := by
  intro idB spk ourOpkKp theirIk theirEk ctBs
  let MP := modelPrims X W
  have hx_eq : ∀ (sk pk : List.Vector (BitVec 8) 32),
      MP.x25519 (vecU8 sk) (vecU8 pk) = vecU8 (x25519Ref sk pk) := by
    intro sk pk
    change vecU8 (W.C.X (CryptoGames.Ratchet.clampScalar (u8Vec 32 (vecU8 sk)))
      (u8Vec 32 (vecU8 pk))) = _
    rw [u8Vec_vecU8, u8Vec_vecU8, hX,
      LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref.x25519Ref_clampScalar_eq]
  have hcan_eq : publicKeyIsCanonicalPure theirEk = MP.isCanonical (vecU8 m.baseKey) :=
    publicKeyIsCanonicalPure_eq_modelPrims X W theirEk
  have hct_head : (ctBs.head? == some 8#8) = true := by
    simp [ctBs, kyberKey]
  have hct_len : ctBs.length = 1569 := by
    simp [ctBs, kyberKey]
  have hkem_eq : MP.kemDecaps (vecU8 k.kpkSec) (vecU8 m.kyberCt) =
      some (vecU8 (W.Q.decaps k.kpkSec m.kyberCt)) := by
    change (if (vecU8 m.kyberCt).length == 1568 then
      some (vecU8 (W.Q.decaps (u8Vec 3168 (vecU8 k.kpkSec))
        (u8Vec 1568 (vecU8 m.kyberCt))))
      else none) = _
    have hl : ((vecU8 m.kyberCt).length == 1568) = true := by
      simp [vecU8, toU8]
    simp only [hl, ↓reduceIte, u8Vec_vecU8]
  have hik_len : ((vecU8 m.idPub).length == 32) = true := by simp [vecU8, toU8]
  have hek_len : ((vecU8 m.baseKey).length == 32) = true := by simp [vecU8, toU8]
  have hct_m_len : ((vecU8 m.kyberCt).length == SignalPqxdh.kyberCtLen) = true := by
    simp [vecU8, toU8, SignalPqxdh.kyberCtLen]
  have hopk_cases :
      (k.opk = none ∧ m.opkId = none) ∨
      (∃ i sk, k.opk = some (i, sk) ∧ m.opkId = some i) := by
    rcases hk : k.opk with _ | ⟨i, sk⟩ <;> rcases hm : m.opkId with _ | j
    · exact Or.inl ⟨rfl, rfl⟩
    · rw [hk, hm] at hopk_present; cases hopk_present
    · rw [hk, hm] at hopk_present; cases hopk_present
    · have hij := hopk_match i sk j hk hm; subst hij; exact Or.inr ⟨i, sk, rfl, rfl⟩
  unfold pqxdhBobPreDecapsOk pqxdhBobEval pqxdhAcceptEval
  change _ ∧ _
  rw [hcan_eq, hct_head, show (ctBs.length == 1569) = true by simp [hct_len]]
  have hct_cons : ctBs = 8#8 :: m.kyberCt.toList := rfl
  rw [hct_cons]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    show (8#8 :: m.kyberCt.toList).length = 1569 from hct_len, Bool.and_true]
  unfold SignalPqxdh.Model.acceptKeys acceptInput
  dsimp only [theirIk, theirEk]
  simp only [show modelPrims X W = MP from rfl,
    show keyPairOf W.C me.idPriv = idB from rfl,
    show keyPairOf W.C k.spkPriv = spk from rfl,
    hik_len, hek_len, hct_m_len, hkem_eq, hx_eq,
    dh_nonZero_vecU8_iff, dh_zero_beq_eq, guard, bind, pure, Option.bind]
  cases hcan : MP.isCanonical (vecU8 m.baseKey) <;>
    simp only [Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
  · exact ⟨rfl, trivial⟩
  cases hdh1 : (vecU8 (x25519Ref spk.privateKey.bytes m.idPub) != List.replicate 32 0) <;>
    simp only [Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
  · exact ⟨rfl, trivial⟩
  cases hdh2 : (vecU8 (x25519Ref idB.privateKey.bytes m.baseKey) != List.replicate 32 0) <;>
    simp only [Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
  · exact ⟨rfl, trivial⟩
  cases hdh3 : (vecU8 (x25519Ref spk.privateKey.bytes m.baseKey) != List.replicate 32 0) <;>
    simp only [Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
  · exact ⟨rfl, trivial⟩
  rcases hopk_cases with ⟨hk0, hm0⟩ | ⟨opkId, opkSk, hk1, hm1⟩
  · dsimp only [ourOpkKp]
    simp only [hk0, hm0, Option.map_none, SignalPqxdh.dhOptNonZero, ↓reduceIte, Option.isSome_some]
    refine ⟨trivial, ?_⟩
    have hsec_eq :
        List.replicate 32 0xff#8 ++
          (x25519Ref spk.privateKey.bytes m.idPub).toList ++
          (x25519Ref idB.privateKey.bytes m.baseKey).toList ++
          (x25519Ref spk.privateKey.bytes m.baseKey).toList ++ [] ++
          kyberDecaps k.kpkSec.toList m.kyberCt.toList =
        ofU8 (SignalPqxdh.buildSecrets
          (vecU8 (x25519Ref spk.privateKey.bytes m.idPub))
          (vecU8 (x25519Ref idB.privateKey.bytes m.baseKey))
          (vecU8 (x25519Ref spk.privateKey.bytes m.baseKey))
          none (vecU8 (W.Q.decaps k.kpkSec m.kyberCt))) := by
      unfold SignalPqxdh.buildSecrets SignalPqxdh.F_X25519
      simp only [ofU8_append, ofU8_replicate, vecU8, ofU8_toU8, hdecaps, List.append_nil,
        List.append_assoc]
      rfl
    rw [hsec_eq, pqxdhDeriveKeys_eq_modelPrims X W]
    set dk := (modelPrims X W).hkdfDerive96 _
    have hlen_dk := pqxdhDeriveKeys_lengths W.C.F (ofU8 (SignalPqxdh.buildSecrets
      (vecU8 (x25519Ref spk.privateKey.bytes m.idPub))
      (vecU8 (x25519Ref idB.privateKey.bytes m.baseKey))
      (vecU8 (x25519Ref spk.privateKey.bytes m.baseKey))
      none (vecU8 (W.Q.decaps k.kpkSec m.kyberCt))))
    rw [pqxdhDeriveKeys_eq_modelPrims X W] at hlen_dk
    obtain ⟨hrk32, _, hpqr32⟩ := hlen_dk
    change (ofU8 dk.rootKey).length = 32 at hrk32
    change (ofU8 dk.pqrKey).length = 32 at hpqr32
    dsimp only
    rw [hspqr (ofU8 dk.pqrKey) hpqr32]
    unfold protoSessionNew ProtoSessionData.ofSession initializeRecipientSession
      SessionState.new SessionState.setSenderChain pqxdhSpqrSession
      ProtoChainData.ofSenderChain ProtoChainKeyData.ofChainKey currentVersion
    simp only [Option.map_some, Option.map_none, Option.getD_some, List.map_nil,
      CryptoVerification.LibsignalSpqrV1.spqrV1Session_init]
    rw [keyToBytes32_bytesToKey32 hrk32]
    rfl
  · dsimp only [ourOpkKp]
    simp only [hk1, hm1, Option.map_some, ↓reduceIte, hx_eq, SignalPqxdh.dhOptNonZero]
    change _ ∧ _
    cases hdh4 : (vecU8 (x25519Ref (keyPairOf W.C opkSk).privateKey.bytes m.baseKey) !=
        List.replicate 32 0) <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Option.isSome_some]
    · exact ⟨rfl, trivial⟩
    · refine ⟨trivial, ?_⟩
      have hsec_eq :
          List.replicate 32 0xff#8 ++
            (x25519Ref spk.privateKey.bytes m.idPub).toList ++
            (x25519Ref idB.privateKey.bytes m.baseKey).toList ++
            (x25519Ref spk.privateKey.bytes m.baseKey).toList ++
            (x25519Ref (keyPairOf W.C opkSk).privateKey.bytes m.baseKey).toList ++
            kyberDecaps k.kpkSec.toList m.kyberCt.toList =
          ofU8 (SignalPqxdh.buildSecrets
            (vecU8 (x25519Ref spk.privateKey.bytes m.idPub))
            (vecU8 (x25519Ref idB.privateKey.bytes m.baseKey))
            (vecU8 (x25519Ref spk.privateKey.bytes m.baseKey))
            (some (vecU8 (x25519Ref (keyPairOf W.C opkSk).privateKey.bytes m.baseKey)))
            (vecU8 (W.Q.decaps k.kpkSec m.kyberCt))) := by
        unfold SignalPqxdh.buildSecrets SignalPqxdh.F_X25519
        simp only [ofU8_append, ofU8_replicate, vecU8, ofU8_toU8, hdecaps, List.append_assoc]
        rfl
      rw [hsec_eq, pqxdhDeriveKeys_eq_modelPrims X W]
      set dk := (modelPrims X W).hkdfDerive96 _
      have hlen_dk := pqxdhDeriveKeys_lengths W.C.F (ofU8 (SignalPqxdh.buildSecrets
        (vecU8 (x25519Ref spk.privateKey.bytes m.idPub))
        (vecU8 (x25519Ref idB.privateKey.bytes m.baseKey))
        (vecU8 (x25519Ref spk.privateKey.bytes m.baseKey))
        (some (vecU8 (x25519Ref (keyPairOf W.C opkSk).privateKey.bytes m.baseKey)))
        (vecU8 (W.Q.decaps k.kpkSec m.kyberCt))))
      rw [pqxdhDeriveKeys_eq_modelPrims X W] at hlen_dk
      obtain ⟨hrk32, _, hpqr32⟩ := hlen_dk
      change (ofU8 dk.rootKey).length = 32 at hrk32
      change (ofU8 dk.pqrKey).length = 32 at hpqr32
      dsimp only
      rw [hspqr (ofU8 dk.pqrKey) hpqr32]
      unfold protoSessionNew ProtoSessionData.ofSession initializeRecipientSession
        SessionState.new SessionState.setSenderChain pqxdhSpqrSession
        ProtoChainData.ofSenderChain ProtoChainKeyData.ofChainKey currentVersion
      simp only [Option.map_some, Option.map_none, Option.getD_some, List.map_nil,
        CryptoVerification.LibsignalSpqrV1.spqrV1Session_init]
      rw [keyToBytes32_bytesToKey32 hrk32]
      rfl

end LibsignalBinary.Proofs.Protocol.Pqxdh1
