/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Kdf
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ChainDefs

/-!
# SPQR v1.6.0 `EkSentCt1Received::recv_ct2_chunk` Pure & Byte-Shuffle Lemmas (`ChunkedRecvEkCt2Pure`)

Pure non-panic spec unpacking, `compare_prefix` / `horizOr64` bit-level equivalences, unaligned
stack/output `writeSlice` byte-shuffle reassembly lemmas, and `PolyDecoderOwn` (`ptsNeeded = 48`)
output-slot folding for `EkSentCt1Received::recv_ct2_chunk` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Pure

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU8 ptsToU64 ptsToUninit Reaches
  sepConj_assoc sepConj_mono
  sepExists_elim sepExists_sepConj_left
  pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro
  ptsTo_append ptsTo_uninit_of_full
)
open CryptoGames.HMAC (hmacWith toBEBytes)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch Chunk PolyDecoder Authenticator MlKem
  StatesResult isNonZero compare compare_prefix compare_eq_ok_prefix
  hkdfToSliceUnchecked hkdfToVec_of_le
  sckaKeyInfoPrefix u64ToBeBytes bytesToVector?
  spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Chunked.SendEk (EkSentCt1ReceivedRecvChunk)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord
  SortedSetSliceOwn PolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (Relocatable)
open LibsignalBinary.Proofs.Spqr.ChainDefs (spqrHkdfWith_length)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase (emptyPolyDecoder)

/-! ## 1. `mov` Immediate Lemmas & Separation-Logic Pull Helpers -/

theorem movw_3 :
    ((0#64 &&& 18446744073709486080#64 ||| 3#64) &&& 4294967295#64) = 3#64 := by decide

theorem movw_8 :
    ((0#64 &&& 18446744073709486080#64 ||| 8#64) &&& 4294967295#64) = 8#64 := by decide

theorem movw_32 :
    ((0#64 &&& 18446744073709486080#64 ||| 32#64) &&& 4294967295#64) = 32#64 := by decide

theorem movw_33 :
    ((0#64 &&& 18446744073709486080#64 ||| 33#64) &&& 4294967295#64) = 33#64 := by decide

theorem movw_35 :
    ((0#64 &&& 18446744073709486080#64 ||| 35#64) &&& 4294967295#64) = 35#64 := by decide

theorem movw_48 :
    ((0#64 &&& 18446744073709486080#64 ||| 48#64) &&& 4294967295#64) = 48#64 := by decide

theorem movw_128 :
    ((0#64 &&& 18446744073709486080#64 ||| 128#64) &&& 4294967295#64) = 128#64 := by decide

theorem movw_504 :
    ((0#64 &&& 18446744073709486080#64 ||| 504#64) &&& 4294967295#64) = 504#64 := by decide

theorem movw_960 :
    ((0#64 &&& 18446744073709486080#64 ||| 960#64) &&& 4294967295#64) = 960#64 := by decide

theorem reaches_reloc_pull {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pre frame : SepProp} {post : BitVec 64 → SepProp}
    {sz : Nat} {P : BitVec 64 → SepProp} (src : BitVec 64)
    (hrel : Relocatable sz P) (hbnd : src.toNat + sz ≤ 2 ^ 64)
    (hpull : pre ⊢ P src ∗ frame)
    (hk : ∀ (bs : List (BitVec 8)) (H : SepProp),
      bs.length = sz →
      (∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ P dst) →
      Reaches onExit pc (ptsTo src .full bs ∗ H ∗ frame) post) :
    Reaches onExit pc pre post := by
  refine Reaches.mono_pre (Entails.trans hpull (sepConj_mono (hrel src hbnd) Entails.rfl)) ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro bs
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro H
  rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨hlen, hrec⟩
  exact Reaches.mono_pre (by sep_perm :
    ((ptsTo src .full bs ∗ H) ∗ frame) ⊢ (ptsTo src .full bs ∗ H ∗ frame)) (hk bs H hlen hrec)

theorem reaches_materialize_pull {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pre frame : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (len : Nat)
    (hpull : pre ⊢ ptsToUninit addr len ∗ frame)
    (hk : ∀ bs : List (BitVec 8), bs.length = len →
      Reaches onExit pc (ptsTo addr .full bs ∗ frame) post) :
    Reaches onExit pc pre post :=
  Reaches.mono_pre hpull (Carbon.Reaches.materialize_uninit addr len hk)

theorem reaches_exists_pull {α : Type} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pre frame : SepProp} {F : α → SepProp} {post : BitVec 64 → SepProp}
    (hpull : pre ⊢ (∃ₛ x : α, F x) ∗ frame)
    (hk : ∀ x : α, Reaches onExit pc (F x ∗ frame) post) :
    Reaches onExit pc pre post := by
  refine Reaches.mono_pre hpull ?_
  rw [sepExists_sepConj_left]
  exact Reaches.exists_left hk

theorem reaches_pure_pull {φ : Prop} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pre frame : SepProp} {post : BitVec 64 → SepProp}
    (hpull : pre ⊢ ⌜φ⌝ ∗ frame)
    (hk : φ → Reaches onExit pc frame post) :
    Reaches onExit pc pre post :=
  Reaches.mono_pre hpull (Reaches.pure_left hk)

theorem u64_pair_eq_ptsTo16 (p a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) =
      ptsTo p .full (leBytes64 a ++ leBytes64 b) := by
  have h8 : (leBytes64 a).length = 8 := by simp
  change (ptsTo p .full (leBytes64 a) ∗ ptsTo (p + 8#64) .full (leBytes64 b)) = _
  rw [ptsTo_append (by simp), h8]

theorem leBytes128_append64 (hi lo : BitVec 64) :
    leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi :=
  Carbon.Pure.leBytes128_append hi lo

theorem add_one_eq_zero_iff (w : BitVec 64) :
    w + 1#64 = 0#64 ↔ w = vecNoneNicheWord := by
  constructor
  · intro h
    have hsub := congrArg (· - 1#64) h
    simpa [BitVec.add_sub_cancel, vecNoneNicheWord] using hsub
  · rintro rfl; rfl

theorem polyDecoder_prepare_drop (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dec : PolyDecoder) :
    PolyDecoderOwn block ptr .full dec ⊢
      |==> (⌜dec.pts.length = 16⌝ ∗
            SortedSetSliceOwn block ptr .full dec.pts ∗
            ptsToUninit (ptr + 0x180#64) 16) := by
  unfold PolyDecoderOwn
  apply sepExists_elim; intro pad7
  apply pure_sepConj_elim_left; rintro ⟨_, h16, _, hpad7⟩
  let b1 : BitVec 8 := if dec.isComplete then 1#8 else 0#8
  have htail_eq :
      (ptsToU64 (ptr + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
       ptsToU8 (ptr + 0x188#64) .full b1 ∗
       ptsTo (ptr + 0x189#64) .full pad7) =
        ptsTo (ptr + 0x180#64) .full
          (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ ([b1] ++ pad7)) := by
    have h89 : (ptr + 0x188#64) + 1#64 = ptr + 0x189#64 := by rw [BitVec.add_assoc]; rfl
    have h88 : (ptr + 0x180#64) + 8#64 = ptr + 0x188#64 := by rw [BitVec.add_assoc]; rfl
    have h8L : (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded)).length = 8 := by simp
    change (ptsTo (ptr + 0x180#64) .full (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded)) ∗
      ptsTo (ptr + 0x188#64) .full [b1] ∗ ptsTo (ptr + 0x189#64) .full pad7) = _
    rw [ptsTo_append (bs1 := leBytes64 (BitVec.ofNat 64 dec.ptsNeeded)) (by simp [hpad7]),
        h8L, h88,
        ptsTo_append (bs1 := [b1]) (by simp [hpad7])]
    change _ =
      (ptsTo (ptr + 0x180#64) .full (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded)) ∗
       ptsTo (ptr + 0x188#64) .full [b1] ∗
       ptsTo ((ptr + 0x188#64) + 1#64) .full pad7)
    rw [h89]
  have htail_uninit :
      (ptsToU64 (ptr + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
       ptsToU8 (ptr + 0x188#64) .full b1 ∗
       ptsTo (ptr + 0x189#64) .full pad7) ⊢ |==> ptsToUninit (ptr + 0x180#64) 16 := by
    have hlen16 : (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ ([b1] ++ pad7)).length = 16 := by
      simp [hpad7]
    rw [htail_eq]
    simpa only [hlen16] using
      ptsTo_uninit_of_full (ptr + 0x180#64)
        (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ ([b1] ++ pad7))
  change (SortedSetSliceOwn block ptr .full dec.pts ∗
    (ptsToU64 (ptr + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
     ptsToU8 (ptr + 0x188#64) .full b1 ∗
     ptsTo (ptr + 0x189#64) .full pad7)) ⊢ _
  sep_rw [htail_uninit]
  refine Entails.trans ?_ (bupd_intro _)
  apply pure_sepConj_intro_left h16
  sep_cancel

/-! ## 2. Big-Endian `rev64`, HKDF/Authenticator Lengths, & Non-Panic Unpacker -/

theorem leBytes64_rev64_eq_u64ToBeBytes (v : BitVec 64) :
    leBytes64 (rev64 v) = u64ToBeBytes v := by
  unfold rev64 u64ToBeBytes leBytes64
  refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_
    (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_
    (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl))))))) <;>
    · apply BitVec.eq_of_getLsbD_eq; intro k hk
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
          rfl

theorem u64ToBeBytes_eq_toBEBytes8 (v : BitVec 64) :
    u64ToBeBytes v = toBEBytes 8 v := by
  unfold u64ToBeBytes toBEBytes
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, Nat.sub_zero]

theorem hkdfToSliceUnchecked_length (F : ShaCompress)
    (salt ikm info : List (BitVec 8)) (n : Nat) :
    (hkdfToSliceUnchecked F salt ikm info n).length = n :=
  spqrHkdfWith_length F salt ikm info n

theorem authUpdate_lengths (F : ShaCompress) (auth : Authenticator)
    (ep : Epoch) (k : List (BitVec 8)) :
    (auth.update F ep k).rootKey.length = 32 ∧ (auth.update F ep k).macKey.length = 32 := by
  simp [Authenticator.update, CryptoVerification.LibsignalSpqrV1.hkdfToVecUnchecked,
    hkdfToSliceUnchecked_length]

attribute [local irreducible] hkdfToSliceUnchecked hmacWith

private theorem ofPanic_eq_of_not_panic {ε α β : Type}
    [CryptoVerification.LibsignalSpqrV1.ToStatesPanic ε]
    {r : Except ε α} {k : α → StatesResult β}
    (hnp : !(StatesResult.ofPanic r >>= k).isPanic = true) :
    ∃ a : α, r = .ok a ∧ !(k a).isPanic = true ∧ (StatesResult.ofPanic r >>= k) = k a := by
  cases r with
  | error e =>
    simp [StatesResult.ofPanic, Bind.bind, Except.bind, StatesResult.isPanic,
      CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hnp
  | ok a =>
    exact ⟨a, rfl, hnp, rfl⟩

/-- Unpacked pure witnesses for the `some decoded` branch of `EkSentCt1Received::recv_ct2_chunk`. -/
structure EkSentCt1SomeWitness (F : ShaCompress) (K : MlKem)
    (ep : Epoch) (auth : Authenticator) (dk ct1 decoded : List (BitVec 8))
    (res : StatesResult (EkSentCt1ReceivedRecvChunk spqrPolyApi (spqrAuthApi F))) where
  hlen_ge : 128 ≤ decoded.length
  dkVec : List.Vector (BitVec 8) 2400
  ct1Vec : List.Vector (BitVec 8) 960
  ct2Vec : List.Vector (BitVec 8) 128
  hdk_eq : dkVec.toList = dk
  hct1_eq : ct1Vec.toList = ct1
  hct2_eq : ct2Vec.toList = decoded.take 128
  hmac_le : (decoded.drop 128).length ≤ 32
  herr :
    let ss0 := (K.decaps dkVec ct1Vec ct2Vec).toList
    let info := sckaKeyInfoPrefix ++ u64ToBeBytes ep
    let ss := hkdfToSliceUnchecked F (List.replicate 32 0#8) ss0 info 32
    let auth' := auth.update F ep ss
    let computedMac := (hmacWith F auth'.macKey
      (Authenticator.ctLabel ++ toBEBytes 8 ep ++ (ct1 ++ decoded.take 128))).take 32
    (compare_prefix (decoded.drop 128) computedMac != 0#8) = true →
      res = .error (.err .macVerifyFailed)
  hok :
    let ss0 := (K.decaps dkVec ct1Vec ct2Vec).toList
    let info := sckaKeyInfoPrefix ++ u64ToBeBytes ep
    let ss := hkdfToSliceUnchecked F (List.replicate 32 0#8) ss0 info 32
    let auth' := auth.update F ep ss
    let computedMac := (hmacWith F auth'.macKey
      (Authenticator.ctLabel ++ toBEBytes 8 ep ++ (ct1 ++ decoded.take 128))).take 32
    (compare_prefix (decoded.drop 128) computedMac != 0#8) = false →
      ep ≠ BitVec.allOnes 64 ∧
        res = .ok (.done (⟨⟨ep + 1#64, auth'⟩, emptyPolyDecoder 48⟩, ⟨ep, ss⟩))

theorem unpack_ekSentCt1_nonPanic {F : ShaCompress} {K : MlKem}
    {epSelf epoch : Epoch} {authSelf : Authenticator}
    {dkSelf ct1Self : List (BitVec 8)}
    {receivingCt2 : PolyDecoder} {chunk : Chunk}
    (hnp : !((⟨⟨epSelf, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ :
      CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
        spqrPolyApi (spqrAuthApi F)).recv_ct2_chunk K epoch chunk).isPanic = true) :
    epoch = epSelf ∧
    ∃ (dec1 : PolyDecoder) (optMsg : Option (List (BitVec 8))),
      receivingCt2.addChunk chunk = .ok dec1 ∧
      dec1.decodedMessage = .ok optMsg ∧
      match optMsg with
      | none =>
        ((⟨⟨epSelf, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ :
          CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
            spqrPolyApi (spqrAuthApi F)).recv_ct2_chunk K epoch chunk) =
          .ok (.stillReceiving ⟨⟨epSelf, authSelf, dkSelf, ct1Self⟩, dec1⟩)
      | some decoded =>
        Nonempty (EkSentCt1SomeWitness F K epSelf authSelf dkSelf ct1Self decoded
          ((⟨⟨epSelf, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ :
            CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
              spqrPolyApi (spqrAuthApi F)).recv_ct2_chunk K epoch chunk)) := by
  generalize hdef_symm :
    ((⟨⟨epSelf, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩ :
      CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
        spqrPolyApi (spqrAuthApi F)).recv_ct2_chunk K epoch chunk) = origRes at *
  have hdef := hdef_symm.symm
  unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.recv_ct2_chunk at hdef
  by_cases hne : (epoch != epSelf) = true
  · rw [hdef] at hnp
    simp [hne, StatesResult.isPanic, CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hnp
  · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hdef
    have hep : epoch = epSelf := by simpa [bne_iff_ne] using hne
    have hnp1 := hnp; rw [hdef] at hnp1
    rcases ofPanic_eq_of_not_panic hnp1 with ⟨dec1, hadd_map, hnp2, heq1⟩
    replace hdef := hdef.trans heq1
    dsimp only [spqrPolyApi] at hadd_map
    have hadd : receivingCt2.addChunk chunk = .ok dec1 := by
      cases h : receivingCt2.addChunk chunk with
      | error e => rw [h] at hadd_map; simp [Except.mapError] at hadd_map
      | ok d => rw [h] at hadd_map; injection hadd_map with hd; exact congrArg Except.ok hd
    rcases ofPanic_eq_of_not_panic hnp2 with ⟨optMsg, hmsg_map, hnp3, heq2⟩
    replace hdef := hdef.trans heq2
    dsimp only [spqrPolyApi] at hmsg_map
    have hmsg : dec1.decodedMessage = .ok optMsg := by
      cases h : dec1.decodedMessage with
      | error e => rw [h] at hmsg_map; simp [Except.mapError] at hmsg_map
      | ok m => rw [h] at hmsg_map; injection hmsg_map with hm; exact congrArg Except.ok hm
    refine ⟨hep, dec1, optMsg, hadd, hmsg, ?_⟩
    cases optMsg with
    | none => exact hdef
    | some decoded =>
      dsimp only [CryptoVerification.LibsignalSpqrV1.CIPHERTEXT2_SIZE] at hdef hnp3
      by_cases hlt128 : decoded.length < 128
      · simp [hlt128, StatesResult.isPanic,
          CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hnp3
      · simp only [hlt128, ↓reduceIte] at hdef hnp3
        have hge128 : 128 ≤ decoded.length := Nat.le_of_not_lt hlt128
        have hstep_uc :
            CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSentCt1Received.recv_ct2 K
              ({ epoch := epSelf, auth := authSelf, dk := dkSelf, ct1 := ct1Self } :
                CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSentCt1Received (spqrAuthApi F))
              (decoded.take 128) (decoded.drop 128) =
            (do
              let ss0 ← StatesResult.ofPanic
                (CryptoVerification.LibsignalSpqrV1.decaps K dkSelf ct1Self (decoded.take 128))
              let ss ← StatesResult.ofPanic
                (CryptoVerification.LibsignalSpqrV1.hkdfToVec F (List.replicate 32 0#8) ss0
                  (sckaKeyInfoPrefix ++ u64ToBeBytes epSelf) 32)
              let auth' : (spqrAuthApi F).Authenticator := Authenticator.update F authSelf epSelf ss
              let v ← StatesResult.ofPanic
                (Authenticator.verifyCtError F auth' epSelf (ct1Self ++ decoded.take 128) (decoded.drop 128))
              match v with
              | .error _ => .error (.err .macVerifyFailed)
              | .ok () =>
                if epSelf == BitVec.allOnes 64 then
                  .error (.panic .unchunkedRecvCt2EpochOverflow)
                else
                  .ok (({ epoch := epSelf + 1#64, auth := auth' } :
                    CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived (spqrAuthApi F)),
                    { epoch := epSelf, secret := ss })) := rfl
        rw [hstep_uc] at hdef hnp3
        have hbind_assoc : ∀ {α β γ : Type} (m : StatesResult α)
            (f : α → StatesResult β) (g : β → StatesResult γ),
            ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := fun _ _ _ => by
          cases ‹StatesResult _› <;> rfl
        rw [hbind_assoc] at hdef hnp3
        rcases ofPanic_eq_of_not_panic hnp3 with ⟨ss0, hdecaps, hnp4, heq3⟩
        replace hdef := hdef.trans heq3
        rw [hbind_assoc] at hdef hnp4
        rcases ofPanic_eq_of_not_panic hnp4 with ⟨ss, hhkdf_res, hnp5, heq4⟩
        replace hdef := hdef.trans heq4
        rw [hbind_assoc] at hdef hnp5
        rcases ofPanic_eq_of_not_panic hnp5 with ⟨vres, hver_res, hnp6, heq5⟩
        replace hdef := hdef.trans heq5
        unfold CryptoVerification.LibsignalSpqrV1.decaps at hdecaps
        dsimp only [CryptoVerification.LibsignalSpqrV1.CIPHERTEXT1_SIZE,
          CryptoVerification.LibsignalSpqrV1.CIPHERTEXT2_SIZE,
          CryptoVerification.LibsignalSpqrV1.DECAPSULATION_KEY_SIZE] at hdecaps
        cases hv1 : bytesToVector? 960 ct1Self <;>
        cases hv2 : bytesToVector? 128 (decoded.take 128) <;>
        cases hv3 : bytesToVector? 2400 dkSelf <;>
          (simp only [hv1, hv2, hv3] at hdecaps; try contradiction)
        case some.some.some ct1Vec ct2Vec dkVec =>
          injection hdecaps with hss0_eq
          subst hss0_eq
          have hct1_eq : ct1Vec.toList = ct1Self := by
            unfold bytesToVector? at hv1
            split at hv1
            · injection hv1 with hv; rw [← hv]; rfl
            · contradiction
          have hct2_eq : ct2Vec.toList = decoded.take 128 := by
            unfold bytesToVector? at hv2
            split at hv2
            · injection hv2 with hv; rw [← hv]; rfl
            · contradiction
          have hdk_eq : dkVec.toList = dkSelf := by
            unfold bytesToVector? at hv3
            split at hv3
            · injection hv3 with hv; rw [← hv]; rfl
            · contradiction
          have hhkdf := hkdfToVec_of_le F (List.replicate 32 0#8)
            (K.decaps dkVec ct1Vec ct2Vec).toList (sckaKeyInfoPrefix ++ u64ToBeBytes epSelf)
            (okmLen := 32) (by decide)
          rw [hhkdf] at hhkdf_res
          injection hhkdf_res with hss_eq
          replace hss_eq : ss = hkdfToSliceUnchecked F (List.replicate 32 0#8)
              (K.decaps dkVec ct1Vec ct2Vec).toList (sckaKeyInfoPrefix ++ u64ToBeBytes epSelf) 32 :=
            hss_eq.symm
          subst hss_eq
          let auth' : Authenticator := Authenticator.update F authSelf epSelf
            (hkdfToSliceUnchecked F (List.replicate 32 0#8)
              (K.decaps dkVec ct1Vec ct2Vec).toList (sckaKeyInfoPrefix ++ u64ToBeBytes epSelf) 32)
          let computedMac := auth'.macCtUnchecked F epSelf (ct1Self ++ decoded.take 128)
          have hcomp_len : computedMac.length = 32 :=
            Authenticator.length_macCtUnchecked F auth' epSelf (ct1Self ++ decoded.take 128)
          unfold Authenticator.verifyCtError Authenticator.verifyCt at hver_res
          cases hmct : auth'.macCt F epSelf (ct1Self ++ decoded.take 128) with
          | error p =>
            rw [hmct] at hver_res
            cases hver_res
          | ok macVal =>
            rw [hmct] at hver_res
            have hmacVal_eq : macVal = computedMac := by
              unfold Authenticator.macCt at hmct
              dsimp only at hmct
              split at hmct
              · injection hmct with h; exact h.symm
              · contradiction
            subst hmacVal_eq
            have hbind_err : ∀ {α β : Type}
                (e : CryptoVerification.LibsignalSpqrV1.StatesError) (f : α → StatesResult β),
                (Except.error e >>= f) = Except.error e := fun _ _ => rfl
            have hbind_ok : ∀ {α β : Type} (x : α) (f : α → StatesResult β),
                (Except.ok x >>= f) = f x := fun _ _ => rfl
            by_cases hmac_le : (decoded.drop 128).length ≤ 32
            · have hmac_le' : (decoded.drop 128).length ≤ computedMac.length := by omega
              have hcmp_rw := compare_eq_ok_prefix (lhs := decoded.drop 128) hmac_le'
              dsimp only [Bind.bind, Except.bind, Except.map] at hver_res
              rw [hcmp_rw] at hver_res
              dsimp only [Pure.pure, Except.pure] at hver_res
              injection hver_res with hvres_eq
              replace hvres_eq := hvres_eq.symm
              subst hvres_eq
              refine ⟨⟨hge128, dkVec, ct1Vec, ct2Vec, hdk_eq, hct1_eq, hct2_eq, hmac_le, ?_, ?_⟩⟩
              · dsimp only
                intro hcmp_ne
                have hcmp_ne' : (compare_prefix (decoded.drop 128) computedMac != 0#8) = true := hcmp_ne
                simp only [hcmp_ne', ↓reduceIte, Except.mapError] at hdef
                rw [hbind_err] at hdef
                exact hdef
              · dsimp only
                intro hcmp_eq
                have hcmp_eq' : (compare_prefix (decoded.drop 128) computedMac != 0#8) = false := hcmp_eq
                simp only [hcmp_eq', Bool.false_eq_true, ↓reduceIte, Except.mapError] at hdef hnp6
                by_cases hep_max : (epSelf == BitVec.allOnes 64) = true
                · simp only [hep_max, ↓reduceIte] at hnp6
                  rw [hbind_err] at hnp6
                  simp [StatesResult.isPanic,
                    CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hnp6
                · simp only [hep_max, Bool.false_eq_true, ↓reduceIte] at hdef
                  have hep_ne : epSelf ≠ BitVec.allOnes 64 := by simpa using hep_max
                  have hdec48 :
                      StatesResult.ofPanic
                        (CryptoVerification.LibsignalSpqrV1.expectDecoderNew spqrPolyApi
                          "v1/chunked/send_ek.rs:218"
                          (CryptoVerification.LibsignalSpqrV1.HEADER_SIZE +
                            CryptoVerification.LibsignalSpqrV1.AUTHENTICATOR_MACSIZE)) =
                        .ok (emptyPolyDecoder 48) := rfl
                  rw [hbind_ok, hdec48] at hdef
                  exact ⟨hep_ne, hdef⟩
            · have hlt_not : ¬ ((decoded.drop 128).length ≤ computedMac.length) := by
                rw [hcomp_len]; omega
              have hcmp_err :
                  CryptoVerification.LibsignalSpqrV1.compare (decoded.drop 128) computedMac =
                    .error .compareBounds := by
                unfold CryptoVerification.LibsignalSpqrV1.compare
                simp only [hlt_not, ↓reduceIte]
              dsimp only [Bind.bind, Except.bind, Except.map] at hver_res
              rw [hcmp_err] at hver_res
              cases hver_res

/-! ## 3. Pure Constant-Time Compare Reduction (`compare_prefix` & `horizOr64`) -/

theorem isNonZero_eq_if (v : BitVec 8) :
    isNonZero v = if v = 0#8 then 0#8 else 1#8 := by
  revert v; decide

theorem bv8_or_eq_zero_iff (a b : BitVec 8) :
    (a ||| b) = 0#8 ↔ a = 0#8 ∧ b = 0#8 := by
  constructor
  · intro h
    constructor <;>
      · apply BitVec.eq_of_getLsbD_eq; intro k hk
        have hbit := congrArg (fun x : BitVec 8 => x.getLsbD k) h
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hbit
        simp [BitVec.getLsbD_zero, hbit]
  · rintro ⟨rfl, rfl⟩; rfl

theorem bv8_xor_eq_zero_iff (a b : BitVec 8) :
    (a ^^^ b) = 0#8 ↔ a = b :=
  BitVec.xor_eq_zero_iff

private def foldXorOr (lhs rhs : List (BitVec 8)) (acc : BitVec 8) : BitVec 8 :=
  (lhs.zip rhs).foldl (fun r (a, b) => r ||| (a ^^^ b)) acc

private theorem foldXorOr_eq_zero_iff :
    ∀ (lhs rhs : List (BitVec 8)) (acc : BitVec 8),
      lhs.length ≤ rhs.length →
      (foldXorOr lhs rhs acc = 0#8 ↔ acc = 0#8 ∧ lhs = rhs.take lhs.length)
  | [], _, acc, _ => by
    simp [foldXorOr]
  | _ :: _, [], _, hle => by
    simp at hle
  | a :: ls, b :: rs, acc, hle => by
    have hle' : ls.length ≤ rs.length := by simpa using hle
    simp only [List.length_cons, List.take_succ_cons]
    have hstep : foldXorOr (a :: ls) (b :: rs) acc = foldXorOr ls rs (acc ||| (a ^^^ b)) := rfl
    rw [hstep, foldXorOr_eq_zero_iff ls rs (acc ||| (a ^^^ b)) hle',
        bv8_or_eq_zero_iff, bv8_xor_eq_zero_iff, List.cons.injEq, and_assoc]

theorem compare_prefix_of_zero_iff {b : BitVec 8} {lhs rhs : List (BitVec 8)}
    (hle : lhs.length ≤ rhs.length)
    (hiff : b = 0#8 ↔ lhs = rhs.take lhs.length) :
    isNonZero b = compare_prefix lhs rhs := by
  unfold compare_prefix
  change isNonZero b = isNonZero (foldXorOr lhs rhs 0#8)
  rw [isNonZero_eq_if, isNonZero_eq_if]
  have hf := foldXorOr_eq_zero_iff lhs rhs 0#8 hle
  by_cases h0 : b = 0#8
  · have heq : lhs = rhs.take lhs.length := hiff.mp h0
    have hf0 : foldXorOr lhs rhs 0#8 = 0#8 := hf.mpr ⟨rfl, heq⟩
    simp [h0, hf0]
  · have hne : lhs ≠ rhs.take lhs.length := fun heq => h0 (hiff.mpr heq)
    have hfn0 : foldXorOr lhs rhs 0#8 ≠ 0#8 := fun hf0 => hne (hf.mp hf0).2
    simp [h0, hfn0]

@[expose] def horizOr64 (d : BitVec 64) : BitVec 8 :=
  let x1 := d ||| (d >>> 32)
  let x2 := x1 ||| (x1 >>> 16)
  (x2 ||| (x2 >>> 8)).truncate 8

theorem horizOr64_eq_zero_iff (d : BitVec 64) :
    horizOr64 d = 0#8 ↔ d = 0#64 := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hbit := congrArg (fun b : BitVec 8 => b.getLsbD (k % 8)) h
    have hmod : k % 8 < 8 := Nat.mod_lt k (by decide)
    dsimp only [horizOr64] at hbit
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hmod, decide_true,
      Bool.true_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero,
      Bool.or_eq_false_iff] at hbit
    rcases hbit with ⟨⟨⟨h0, h4⟩, ⟨h2, h6⟩⟩, ⟨⟨h1, h5⟩, ⟨h3, h7⟩⟩⟩
    have hdiv : k = k % 8 + 8 * (k / 8) := (Nat.mod_add_div k 8).symm
    rcases (by omega : k / 8 = 0 ∨ k / 8 = 1 ∨ k / 8 = 2 ∨ k / 8 = 3 ∨
        k / 8 = 4 ∨ k / 8 = 5 ∨ k / 8 = 6 ∨ k / 8 = 7) with
      hq | hq | hq | hq | hq | hq | hq | hq
    · rw [BitVec.getLsbD_zero]; rw [show k = k % 8 by omega]; exact h0
    · rw [BitVec.getLsbD_zero, ← show 8 + k % 8 = k by omega]; exact h1
    · rw [BitVec.getLsbD_zero, ← show 16 + k % 8 = k by omega]; exact h2
    · rw [BitVec.getLsbD_zero, ← show 16 + (8 + k % 8) = k by omega]; exact h3
    · rw [BitVec.getLsbD_zero, ← show 32 + k % 8 = k by omega]; exact h4
    · rw [BitVec.getLsbD_zero, ← show 32 + (8 + k % 8) = k by omega]; exact h5
    · rw [BitVec.getLsbD_zero, ← show 32 + (16 + k % 8) = k by omega]; exact h6
    · rw [BitVec.getLsbD_zero, ← show 32 + (16 + (8 + k % 8)) = k by omega]; exact h7
  · rintro rfl; rfl

theorem mask32_getLsbD_of_lt8 {k : Nat} (hk : k < 8) :
    (4294967295#64 : BitVec 64).getLsbD k = true := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem horizOr64_w0_eq (d : BitVec 64) :
    let x1 := d ||| (d >>> 32)
    let x2 := x1 ||| (x1 >>> 16)
    (((x2 &&& 4294967295#64) ||| ((x2 >>> 8) &&& 4294967295#64)) &&& 4294967295#64).truncate 8 =
      horizOr64 d := by
  dsimp only [horizOr64]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    BitVec.getLsbD_or, hk, decide_true, Bool.true_and, mask32_getLsbD_of_lt8 hk, Bool.and_true]

theorem word64_xor_eq_zero_iff {a b : List (BitVec 8)} (ha : a.length = 8) (hb : b.length = 8) :
    (word64OfBytesLE b 0 ^^^ word64OfBytesLE a 0) = 0#64 ↔ a = b := by
  rw [BitVec.xor_eq_zero_iff]
  constructor
  · intro heq
    have hle := congrArg leBytes64 heq
    rw [Carbon.Pure.leBytes64_word64OfBytesLE (by omega),
        Carbon.Pure.leBytes64_word64OfBytesLE (by omega)] at hle
    simp only [List.drop_zero] at hle
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hle
    exact hle.symm
  · rintro rfl; rfl

theorem word128_xor_eq_zero_iff {a b : List (BitVec 8)} (ha : a.length = 16) (hb : b.length = 16) :
    (word128OfBytesLE b 0 ^^^ word128OfBytesLE a 0) = 0#128 ↔ a = b := by
  rw [BitVec.xor_eq_zero_iff]
  constructor
  · intro heq
    have hle := congrArg leBytes128 heq
    rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
        Carbon.Pure.leBytes128_word128OfBytesLE (by omega)] at hle
    simp only [List.drop_zero] at hle
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hle
    exact hle.symm
  · rintro rfl; rfl

/-! ## 4. Stack-Pointer & AdvSIMD (`d8..d15`) Callee-Saved Preservation Across Block Cuts -/

/-- Combined `sp` equality and low 64-bit AdvSIMD callee-saved preservation (`d8..d15`). -/
structure SpSimdEq (pre post : MachineRegs) : Prop where
  sp_eq  : post.sp  = pre.sp  := by rfl
  d8_eq  : post.simd.v8.truncate 64  = pre.simd.v8.truncate 64  := by rfl
  d9_eq  : post.simd.v9.truncate 64  = pre.simd.v9.truncate 64  := by rfl
  d10_eq : post.simd.v10.truncate 64 = pre.simd.v10.truncate 64 := by rfl
  d11_eq : post.simd.v11.truncate 64 = pre.simd.v11.truncate 64 := by rfl
  d12_eq : post.simd.v12.truncate 64 = pre.simd.v12.truncate 64 := by rfl
  d13_eq : post.simd.v13.truncate 64 = pre.simd.v13.truncate 64 := by rfl
  d14_eq : post.simd.v14.truncate 64 = pre.simd.v14.truncate 64 := by rfl
  d15_eq : post.simd.v15.truncate 64 = pre.simd.v15.truncate 64 := by rfl

theorem spSimdEq_refl (rb : MachineRegs) : SpSimdEq rb rb := {}

theorem spSimdEq_trans {a b c : MachineRegs} (h1 : SpSimdEq a b) (h2 : SpSimdEq b c) :
    SpSimdEq a c :=
  { sp_eq  := h2.sp_eq.trans h1.sp_eq
    d8_eq  := h2.d8_eq.trans h1.d8_eq
    d9_eq  := h2.d9_eq.trans h1.d9_eq
    d10_eq := h2.d10_eq.trans h1.d10_eq
    d11_eq := h2.d11_eq.trans h1.d11_eq
    d12_eq := h2.d12_eq.trans h1.d12_eq
    d13_eq := h2.d13_eq.trans h1.d13_eq
    d14_eq := h2.d14_eq.trans h1.d14_eq
    d15_eq := h2.d15_eq.trans h1.d15_eq }

theorem calleeSavedPreserved_of_spSimdEq {rb0 rb2 : MachineRegs}
    {sp0 : BitVec 64} (h : SpSimdEq { rb0 with sp := sp0 } rb2) :
    CalleeSavedPreserved rb0
      { rb2 with
        x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
        x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
        x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } :=
  { d8_eq := h.d8_eq, d9_eq := h.d9_eq, d10_eq := h.d10_eq, d11_eq := h.d11_eq
    d12_eq := h.d12_eq, d13_eq := h.d13_eq, d14_eq := h.d14_eq, d15_eq := h.d15_eq }

macro "prove_sp_simd_core" : tactic => `(tactic|
  (try dsimp only at *
   refine { sp_eq := ?_, d8_eq := ?_, d9_eq := ?_, d10_eq := ?_, d11_eq := ?_,
            d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_ } <;>
   first
   | rfl
   | assumption
   | exact Eq.trans ‹_› ‹_›
   | exact Eq.trans ‹_› (Eq.trans ‹_› ‹_›)
   | exact Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› ‹_›))
   | exact Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› ‹_›)))
   | exact Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› ‹_›))))
   | exact Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› ‹_›)))))
   | exact Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› ‹_›))))))
   | exact Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› ‹_›)))))))
   | exact Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› (Eq.trans ‹_› ‹_›))))))))))

syntax "prove_sp_simd" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| prove_sp_simd) => `(tactic|
    (repeat cases ‹CalleeSavedPreserved _ _›
     repeat cases ‹SpSimdEq _ _›
     prove_sp_simd_core))
  | `(tactic| prove_sp_simd [$hrs,*]) => `(tactic|
    (repeat cases ‹CalleeSavedPreserved _ _›
     repeat cases ‹SpSimdEq _ _›
     simp only [$hrs,*]
     prove_sp_simd_core))

end LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Pure
