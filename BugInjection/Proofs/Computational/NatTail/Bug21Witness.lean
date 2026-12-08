/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.ComputationalDisproof
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Proofs.Computational.NatTail.SharedInitWitness
public import BugInjection.Proofs.Computational.NatTail.Bug35Witness
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.E2E.Pqxdh.FirstMessageRoundtrip
import LibsignalBinary.Proofs.ProtoCodecRoundTrip
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Birational
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref
import LibsignalBinary.Proofs.SpqrV1.Top.StateSizeBase
import LibsignalBinary.Proofs.SpqrV1Sync.Codec.PbState
import LibsignalBinary.Proofs.Cli.AddressParamDefs
import LibsignalBinary.Proofs.Cli.MainBridge3
import LibsignalBinary.Proofs.Common.RflKernel

/-!
# Image-Free Computational Witness for `Natural/Bug21` (`NatTail.Bug21Witness`)

Constructs a domain-valid `PqParty` state `nat21StA5` obtained by applying 4 valid
DH-ratchet `ReachablePqxdhSession.recv` steps (`nat21Ek 1 .. nat21Ek 4`) to Alice's
post-`init` state `natStA1`, yielding 5 distinct receiver chains `[ek0, ek1, ek2, ek3, ek4]`
(`length = MAX_RECEIVER_CHAINS = 5`).

Feeding a 6th valid whisper message `nat21Msg6` carrying a fresh peer ratchet key
`nat21Ek 5 ∉ {ek0, ek1, ek2, ek3, ek4}` and `counter = 0#32`:
- Under clean libsignal (`pqRecvWhisperModel`), `dh_ratchet_step` evicts `ek0` (`remove(0)`),
  retains `ek5`, and decrypts `nat21Msg6` cleanly (`Outcome.exited 0 ... ≠ Outcome.aborted`).
- Under `Natural/Bug21` (`double_ratchet.rs:308`: `self.receiver_chains.pop()`), `dh_ratchet_step`
  evicts the newly pushed `ek5` instead of `ek0`, so the immediately following
  `consume_message_key` panics in `set_receiver_chain_key` (`double_ratchet.rs:366:14`),
  exiting with `SIGABRT` and stderr in `cliAbortStderrBanners` (`Outcome.aborted`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.NatTail.Bug21Witness

open Arm64.Process (ElfImage)
open CryptoGames.LibsignalSession (
  ChainKey GhostState IdentityKey KeyPair MessageType Mut PrivateKey ProtoSignalMessage
  PublicKey RatchetState ReceiverChain SenderChain SessionState SignalMessage TripleRatchet
  aesCbcDecrypt aesCbcEncrypt computeMac currentVersion macLength
)
open CryptoGames.Ratchet (clampScalar)
open CryptoVerification.E2E (
  Bytes ReachablePqxdhSession UnreachedPqxdhPrimitives keyPairOf pqxdhSessionParams
  pqxdhSpqrSession wireWhisper
)
open CryptoVerification.SignalSession (
  Inputs Outcome PqParty PqxdhPartyInSpecDomain cliRun encodeDir pqRecvInputs
  pqRecvWhisperModel pqxdhExpectedOutcome realCrypto realPEParams stdinCapBytes
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip (
  aes256Dec_aes256Enc
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  reachablePqxdhSessionFor_partyAddress_iff
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  reachPqFor_encodeRecord_le_1209331_of_eq
)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open BugInjection.Computational (
  BinaryRefinementRefuted binaryRefinementRefuted_of_not_correct
)
open BugInjection.Proofs.Computational.NatTail.SharedInitWitness (
  initPbA natBundleB natGA natMeA natSpkPriv natStA1 natXA nat_init_spec
  nat_spqrDecodeState_initA nat_stA1_in_domain realCrypto_x25519_ne_zero
)
open CryptoVerification.LibsignalSession (
  publicKey_deserialize_serialize publicKey_serialize_length
)
open BugInjection.Proofs.Computational.NatTail.Bug35Witness (
  nat35Plaintext nat35PqMsg
)

attribute [local irreducible] CryptoGames.MLKEM.kyber1024KeyPair
  CryptoGames.MLKEM.kyber1024KemKeyGen
  CryptoGames.MLKEM.kyber1024EncapsVec CryptoGames.MLKEM.kyber1024DecapsVec
  CryptoGames.MLKEM.mlkem768Incremental
  CryptoGames.RFC7748.x25519Ref CryptoGames.RFC7748.x25519PubFromSecretRef
  CryptoGames.XEdDSA.realXeddsaSign CryptoGames.SHA512.sha512CompressState
  CryptoVerification.LibsignalSpqrV1.sha256Compress
  CryptoGames.AES256.aes256Enc CryptoGames.AES256.aes256Dec
  CryptoGames.MLKEM.toByteVec CryptoVerification.E2E.fitVec
  CryptoGames.Ratchet.rootKdf CryptoGames.Ratchet.chainHmac
  CryptoGames.HMAC.hmacWith CryptoGames.HMAC.sha256With
  CryptoGames.LibsignalSession.MessageKeyGenerator.generateKeys
  CryptoGames.LibsignalSession.aesCbcEncrypt CryptoGames.LibsignalSession.computeMac
  CryptoGames.LibsignalSession.KeyPair.generate
  CryptoVerification.LibsignalSpqrV1.spqrHkdfWith

/-! ## 1. Aborted-Whisper Refutation Carrier -/

/-- If `cliRun elf` produces `some .aborted` on a domain-valid whisper `recv` input within
`stdinCapBytes` whose expected clean outcome is not `.aborted`, `BinaryRefinementRefuted bytes`
holds unconditionally. -/
theorem binaryRefinementRefuted_of_recv_whisper_aborted {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    (st : PqParty) (hDom : PqxdhPartyInSpecDomain realPEParams st)
    (c : List (BitVec 8)) (hcLen : c.length < 2 ^ 32)
    (hcCap : (wireWhisper :: c).length ≤ stdinCapBytes) (rc : BitVec 256)
    (hRun : cliRun elf (pqRecvInputs realPEParams st (wireWhisper :: c) rc) = some .aborted)
    (hNe : Outcome.aborted ≠ pqxdhExpectedOutcome realPEParams
      (pqRecvInputs realPEParams st (wireWhisper :: c) rc)
      (pqRecvWhisperModel realPEParams st c rc)) :
    BinaryRefinementRefuted bytes := by
  refine binaryRefinementRefuted_of_not_correct hParse ?_
  intro hCorr
  let dummyX : UnreachedPqxdhPrimitives :=
    { sigPkGen := fun _ => [], sigSign := fun _ _ _ => [], scalarMul := fun _ _ => [],
      scalarAdd := fun _ _ => [], kemKeyGen := fun _ => ([], []), pow8 := fun _ => [],
      isValidDhTriple := fun _ _ _ => false }
  have hSpec := (hCorr dummyX).1
  have hRecv := (hSpec st hDom).2.2.1 c rc hcLen
  rcases hRecv with ⟨o, hSome, hEq⟩ | ⟨hNone, _⟩
  · have ho : o = .aborted := Option.some.inj (hSome.symm.trans hRun)
    subst ho
    have hNotCap : ¬ (wireWhisper :: c).length > stdinCapBytes := Nat.not_lt.mpr hcCap
    simp only [hNotCap, ↓reduceIte] at hEq
    exact hNe hEq
  · rw [hRun] at hNone; cases hNone

/-! ## 2. Six Pairwise-Distinct Valid X25519 Ratchet Keys (`ek0 .. ek5`) -/

private def foldHalf21 (r : Nat) : Nat :=
  if r ≤ (VerifiedLibraries.Common.edOrderL - 1) / 2 then r
  else VerifiedLibraries.Common.edOrderL - r

private theorem foldHalf21_le {r : Nat} (hr : r < VerifiedLibraries.Common.edOrderL) :
    foldHalf21 r ≤ (VerifiedLibraries.Common.edOrderL - 1) / 2 := by
  have hhalf : 2 * ((VerifiedLibraries.Common.edOrderL - 1) / 2) =
      VerifiedLibraries.Common.edOrderL - 1 := by
    unfold VerifiedLibraries.Common.edOrderL; decide +kernel
  unfold foldHalf21
  split <;> omega

private theorem edNatSmul_mod_ord21 {Q : VerifiedLibraries.Common.EdPoint}
    (hQ : VerifiedLibraries.Common.edOnCurve Q = true)
    (hord : LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edNatSmul
      VerifiedLibraries.Common.edOrderL Q = VerifiedLibraries.Common.edZero) (n : Nat) :
    LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edNatSmul n Q =
      LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edNatSmul
        (n % VerifiedLibraries.Common.edOrderL) Q := by
  open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards in
  have hmul : edNatSmul (VerifiedLibraries.Common.edOrderL *
      (n / VerifiedLibraries.Common.edOrderL)) Q = VerifiedLibraries.Common.edZero := by
    rw [Nat.mul_comm, edNatSmul_mul (n / VerifiedLibraries.Common.edOrderL)
      VerifiedLibraries.Common.edOrderL hQ, hord, edNatSmul_edZero]
  have hdiv : n = n % VerifiedLibraries.Common.edOrderL +
      VerifiedLibraries.Common.edOrderL * (n / VerifiedLibraries.Common.edOrderL) := by
    have := Nat.div_add_mod n VerifiedLibraries.Common.edOrderL
    omega
  conv => lhs; rw [hdiv]
  rw [LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edNatSmul_add
        (n % VerifiedLibraries.Common.edOrderL)
        (VerifiedLibraries.Common.edOrderL * (n / VerifiedLibraries.Common.edOrderL)) hQ,
      hmul,
      LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edAdd_edZero
        (LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edOnCurve_edNatSmul
          _ hQ)]

private theorem edToMontU_edNatSmul_foldHalf21 {Q : VerifiedLibraries.Common.EdPoint}
    (hQ : VerifiedLibraries.Common.edOnCurve Q = true)
    (hord : LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edNatSmul
      VerifiedLibraries.Common.edOrderL Q = VerifiedLibraries.Common.edZero)
    {r : Nat} (hr : r < VerifiedLibraries.Common.edOrderL) :
    LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Birational.edToMontU
      (LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edNatSmul r Q) =
      LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Birational.edToMontU
        (LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards.edNatSmul
          (foldHalf21 r) Q) := by
  open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards in
  unfold foldHalf21
  split
  · rfl
  · have hsum : VerifiedLibraries.Common.edAdd (edNatSmul r Q)
        (edNatSmul (VerifiedLibraries.Common.edOrderL - r) Q) = VerifiedLibraries.Common.edZero := by
      rw [← edNatSmul_add r (VerifiedLibraries.Common.edOrderL - r) hQ,
        show r + (VerifiedLibraries.Common.edOrderL - r) = VerifiedLibraries.Common.edOrderL by omega,
        hord]
    have hr_on := edOnCurve_edNatSmul r hQ
    have hsub_on := edOnCurve_edNatSmul (VerifiedLibraries.Common.edOrderL - r) hQ
    have hneg_on := edOnCurve_edNeg hsub_on
    have heq_neg : edNatSmul r Q =
        VerifiedLibraries.Common.edNeg (edNatSmul (VerifiedLibraries.Common.edOrderL - r) Q) := by
      have h1 := congrArg (fun X => VerifiedLibraries.Common.edAdd X
        (VerifiedLibraries.Common.edNeg (edNatSmul (VerifiedLibraries.Common.edOrderL - r) Q))) hsum
      rw [edAdd_assoc hr_on hsub_on hneg_on, edAdd_edNeg_self hsub_on, edAdd_edZero hr_on,
        edZero_edAdd hneg_on] at h1
      exact h1
    rw [heq_neg,
      LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder.edToMontU_edNeg_of_onCurve
        hsub_on]

private theorem foldHalf21_eq_of_pubKey_eq {a1 a2 : List.Vector (BitVec 8) 32}
    (heq : realPEParams.C.pubKey (clampScalar a1) = realPEParams.C.pubKey (clampScalar a2)) :
    foldHalf21 (VerifiedLibraries.Common.clampScalar a1.toList % VerifiedLibraries.Common.edOrderL) =
      foldHalf21 (VerifiedLibraries.Common.clampScalar a2.toList % VerifiedLibraries.Common.edOrderL) := by
  open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards in
  open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Birational in
  open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec in
  open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder in
  have hpk : CryptoGames.RFC7748.x25519Pubkey a1.toList =
      CryptoGames.RFC7748.x25519Pubkey a2.toList := by
    have h1 : CryptoGames.RFC7748.x25519PubFromSecretRef (clampScalar a1) =
        CryptoGames.RFC7748.x25519PubFromSecretRef (clampScalar a2) := heq
    rw [LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref.x25519PubFromSecretRef_clampScalar_eq,
        LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref.x25519PubFromSecretRef_clampScalar_eq] at h1
    rw [← LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref.x25519PubFromSecretRef_toList,
        ← LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref.x25519PubFromSecretRef_toList]
    exact congrArg List.Vector.toList h1
  have hordB : edNatSmul VerifiedLibraries.Common.edOrderL VerifiedLibraries.Common.edBasepoint =
      VerifiedLibraries.Common.edZero := by
    rw [← edNatSmul_mod_edOrderL_edBasepoint VerifiedLibraries.Common.edOrderL,
      Nat.mod_self, edNatSmul_zero]
  have hu_eq : edToMontU (edNatSmul (VerifiedLibraries.Common.clampScalar a1.toList)
        VerifiedLibraries.Common.edBasepoint) =
      edToMontU (edNatSmul (VerifiedLibraries.Common.clampScalar a2.toList)
        VerifiedLibraries.Common.edBasepoint) := by
    rw [x25519Pubkey_eq_edNatSmul a1.toList, x25519Pubkey_eq_edNatSmul a2.toList] at hpk
    have hp_lt : VerifiedLibraries.Common.p25519 < 256 ^ 32 := by
      unfold VerifiedLibraries.Common.p25519; decide +kernel
    have h1_lt := Nat.lt_trans
      (edToMontU_lt (edNatSmul (VerifiedLibraries.Common.clampScalar a1.toList)
        VerifiedLibraries.Common.edBasepoint)) hp_lt
    have h2_lt := Nat.lt_trans
      (edToMontU_lt (edNatSmul (VerifiedLibraries.Common.clampScalar a2.toList)
        VerifiedLibraries.Common.edBasepoint)) hp_lt
    have hinj := congrArg VerifiedLibraries.Common.leBytesToNat hpk
    rwa [leBytesToNat_natToLeBytes_of_lt h1_lt, leBytesToNat_natToLeBytes_of_lt h2_lt] at hinj
  have hr1_lt := Nat.mod_lt (VerifiedLibraries.Common.clampScalar a1.toList) edOrderL_pos
  have hr2_lt := Nat.mod_lt (VerifiedLibraries.Common.clampScalar a2.toList) edOrderL_pos
  have hf1_le := foldHalf21_le hr1_lt
  have hf2_le := foldHalf21_le hr2_lt
  have hf1_lt256 : foldHalf21 (VerifiedLibraries.Common.clampScalar a1.toList %
      VerifiedLibraries.Common.edOrderL) < 2 ^ 256 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hf1_le (by have := edOrderL_pos; omega)) edOrderL_lt_two_pow_256
  have hf2_lt256 : foldHalf21 (VerifiedLibraries.Common.clampScalar a2.toList %
      VerifiedLibraries.Common.edOrderL) < 2 ^ 256 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hf2_le (by have := edOrderL_pos; omega)) edOrderL_lt_two_pow_256
  rw [edNatSmul_mod_ord21 edOnCurve_edBasepoint hordB (VerifiedLibraries.Common.clampScalar a1.toList),
      edNatSmul_mod_ord21 edOnCurve_edBasepoint hordB (VerifiedLibraries.Common.clampScalar a2.toList),
      edToMontU_edNatSmul_foldHalf21 edOnCurve_edBasepoint hordB hr1_lt,
      edToMontU_edNatSmul_foldHalf21 edOnCurve_edBasepoint hordB hr2_lt,
      ← edSmul_eq_edNatSmul hf1_lt256 edOnCurve_edBasepoint,
      ← edSmul_eq_edNatSmul hf2_lt256 edOnCurve_edBasepoint] at hu_eq
  exact (edToMontU_edSmul_edBasepoint_eq_iff hf1_le hf2_le).mp hu_eq

/-- Concrete 32-byte raw secret seed for peer DH-ratchet key `k` (`k ∈ {1..5}`). -/
@[expose] def nat21Sk (k : Nat) : List.Vector (BitVec 8) 32 :=
  List.Vector.replicate 32 (BitVec.ofNat 8 (0x50 + k))

/-- Concrete peer DH-ratchet public key `k` (`k ∈ {1..5}`). -/
@[expose] noncomputable def nat21Ek (k : Nat) : PublicKey :=
  ⟨realPEParams.C.pubKey (clampScalar (nat21Sk k))⟩

private theorem nat21Ek_ne_of_fold {a1 a2 : List.Vector (BitVec 8) 32}
    (hne : foldHalf21 (VerifiedLibraries.Common.clampScalar a1.toList %
        VerifiedLibraries.Common.edOrderL) ≠
      foldHalf21 (VerifiedLibraries.Common.clampScalar a2.toList %
        VerifiedLibraries.Common.edOrderL)) :
    (⟨realPEParams.C.pubKey (clampScalar a1)⟩ : PublicKey) ≠
      ⟨realPEParams.C.pubKey (clampScalar a2)⟩ := by
  intro h
  exact hne (foldHalf21_eq_of_pubKey_eq (congrArg PublicKey.bytes h))

private def nat21FoldNeB (i j : Nat) : Bool :=
  foldHalf21 (VerifiedLibraries.Common.clampScalar (nat21Sk i).toList %
    VerifiedLibraries.Common.edOrderL) !=
  foldHalf21 (VerifiedLibraries.Common.clampScalar (nat21Sk j).toList %
    VerifiedLibraries.Common.edOrderL)

private theorem nat21FoldNeB_all :
    (nat21FoldNeB 1 2 && nat21FoldNeB 1 3 && nat21FoldNeB 1 4 && nat21FoldNeB 1 5 && nat21FoldNeB 1 6 &&
     nat21FoldNeB 2 3 && nat21FoldNeB 2 4 && nat21FoldNeB 2 5 && nat21FoldNeB 2 6 &&
     nat21FoldNeB 3 4 && nat21FoldNeB 3 5 && nat21FoldNeB 3 6 &&
     nat21FoldNeB 4 5 && nat21FoldNeB 4 6 &&
     nat21FoldNeB 5 6) = true := by rfl_kernel

theorem nat21Ek_ne {i j : Nat} (hi1 : 1 ≤ i) (hij : i < j) (hj6 : j ≤ 6) :
    nat21Ek i ≠ nat21Ek j := by
  have hall := nat21FoldNeB_all
  simp only [Bool.and_eq_true] at hall
  have hneB : nat21FoldNeB i j = true := by
    have hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · have hj : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> tauto
    · have hj : j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
      rcases hj with rfl | rfl | rfl | rfl <;> tauto
    · have hj : j = 4 ∨ j = 5 ∨ j = 6 := by omega
      rcases hj with rfl | rfl | rfl <;> tauto
    · have hj : j = 5 ∨ j = 6 := by omega
      rcases hj with rfl | rfl <;> tauto
    · have hj : j = 6 := by omega
      subst hj; tauto
  exact nat21Ek_ne_of_fold (bne_iff_ne.mp hneB)

private theorem nat21Ek_ne_of_ne {i j : Nat} (hi : 1 ≤ i ∧ i ≤ 6) (hj : 1 ≤ j ∧ j ≤ 6)
    (hne : i ≠ j) : nat21Ek i ≠ nat21Ek j := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact nat21Ek_ne hi.1 hlt hj.2
  · exact (nat21Ek_ne hj.1 hgt hi.2).symm

/-- Five concrete indices `k1 < k2 < k3 < k4 < k5 ∈ {1..6}` whose public keys are pairwise
distinct and all distinct from `⟨natBundleB.spkPub⟩`. -/
theorem nat21_pick5_indices :
    ∃ k1 k2 k3 k4 k5 : Nat,
      1 ≤ k1 ∧ k1 < k2 ∧ k2 < k3 ∧ k3 < k4 ∧ k4 < k5 ∧ k5 ≤ 6 ∧
      (⟨natBundleB.spkPub⟩ : PublicKey) ≠ nat21Ek k1 ∧
      (⟨natBundleB.spkPub⟩ : PublicKey) ≠ nat21Ek k2 ∧
      (⟨natBundleB.spkPub⟩ : PublicKey) ≠ nat21Ek k3 ∧
      (⟨natBundleB.spkPub⟩ : PublicKey) ≠ nat21Ek k4 ∧
      (⟨natBundleB.spkPub⟩ : PublicKey) ≠ nat21Ek k5 := by
  let spk : PublicKey := ⟨natBundleB.spkPub⟩
  by_cases h1 : spk = nat21Ek 1
  · refine ⟨2, 3, 4, 5, 6, by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (change spk ≠ _; rw [h1]; exact nat21Ek_ne (by omega) (by omega) (by omega))
  · by_cases h2 : spk = nat21Ek 2
    · refine ⟨1, 3, 4, 5, 6, by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (change spk ≠ _; rw [h2]; exact nat21Ek_ne_of_ne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega))
    · by_cases h3 : spk = nat21Ek 3
      · refine ⟨1, 2, 4, 5, 6, by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
          (change spk ≠ _; rw [h3]; exact nat21Ek_ne_of_ne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega))
      · by_cases h4 : spk = nat21Ek 4
        · refine ⟨1, 2, 3, 5, 6, by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
            (change spk ≠ _; rw [h4]; exact nat21Ek_ne_of_ne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega))
        · by_cases h5 : spk = nat21Ek 5
          · refine ⟨1, 2, 3, 4, 6, by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
              (change spk ≠ _; rw [h5]; exact nat21Ek_ne_of_ne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega))
          · exact ⟨1, 2, 3, 4, 5, by omega, by omega, by omega, by omega, by omega, by omega,
              h1, h2, h3, h4, h5⟩

@[expose] noncomputable def nat21Idx1 : Nat := Classical.choose nat21_pick5_indices
@[expose] noncomputable def nat21Idx2 : Nat := Classical.choose (Classical.choose_spec nat21_pick5_indices)
@[expose] noncomputable def nat21Idx3 : Nat := Classical.choose (Classical.choose_spec (Classical.choose_spec nat21_pick5_indices))
@[expose] noncomputable def nat21Idx4 : Nat := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec nat21_pick5_indices)))
@[expose] noncomputable def nat21Idx5 : Nat := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec nat21_pick5_indices))))

theorem nat21Idx_spec :
    1 ≤ nat21Idx1 ∧ nat21Idx1 < nat21Idx2 ∧ nat21Idx2 < nat21Idx3 ∧
    nat21Idx3 < nat21Idx4 ∧ nat21Idx4 < nat21Idx5 ∧ nat21Idx5 ≤ 6 ∧
    (⟨natBundleB.spkPub⟩ : PublicKey) ≠ nat21Ek nat21Idx1 ∧
    (⟨natBundleB.spkPub⟩ : PublicKey) ≠ nat21Ek nat21Idx2 ∧
    (⟨natBundleB.spkPub⟩ : PublicKey) ≠ nat21Ek nat21Idx3 ∧
    (⟨natBundleB.spkPub⟩ : PublicKey) ≠ nat21Ek nat21Idx4 ∧
    (⟨natBundleB.spkPub⟩ : PublicKey) ≠ nat21Ek nat21Idx5 :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec nat21_pick5_indices))))

/-! ## 3. SPQR `nat35PqMsg` Fixed-Point Post-Receive State -/

private theorem hmacWith_len_32 (F : CryptoGames.LibsignalSession.ShaCompress)
    (key msg : Bytes) :
    (CryptoGames.HMAC.hmacWith F key msg).length = 32 := by
  unfold CryptoGames.HMAC.hmacWith CryptoGames.HMAC.sha256With
  have hmap : ∀ l : List (BitVec 32),
      (l.flatMap (CryptoGames.HMAC.toBEBytes 4)).length = 4 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
      have h4 : (CryptoGames.HMAC.toBEBytes 4 x).length = 4 := by
        simp [CryptoGames.HMAC.toBEBytes]
      omega
  rw [hmap, List.Vector.toList_length]

private theorem hkdfExpand_len (F : CryptoGames.LibsignalSession.ShaCompress)
    (prk info : Bytes) (n : Nat) :
    (CryptoGames.HKDF.hkdfExpand F prk info n).length = n := by
  have hblk : ∀ (k : Nat),
      (CryptoGames.HKDF.hkdfBlocks F prk info k).flatten.length = 32 * k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      simp only [CryptoGames.HKDF.hkdfBlocks, List.flatten_append, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.length_append, ih, hmacWith_len_32]
      omega
  unfold CryptoGames.HKDF.hkdfExpand
  rw [List.length_take, hblk]
  omega

private theorem spqrHkdfWith_len (F : CryptoGames.LibsignalSession.ShaCompress)
    (salt ikm info : Bytes) (n : Nat) :
    (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith F salt ikm info n).length = n := by
  unfold CryptoVerification.LibsignalSpqrV1.spqrHkdfWith
  exact hkdfExpand_len F _ _ n

private theorem nat21_spqr_step1_and_fixed_aux
    (F : CryptoGames.LibsignalSession.ShaCompress)
    (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (ak rk mk stBytes : Bytes)
    (hrk : rk.length = 32) (hmk : mk.length = 32)
    (hne : stBytes.isEmpty = false)
    (hdec : CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState stBytes =
      .ok (CryptoVerification.LibsignalSpqrV1.pbToPqRatchetState (initPbA ak rk mk))) :
    ∃ st1 : Bytes,
      (CryptoVerification.LibsignalSpqrV1.spqrV1Session F K).recvPanics stBytes nat35PqMsg = false ∧
      (CryptoVerification.LibsignalSpqrV1.spqrV1Session F K).recv stBytes nat35PqMsg = .ok (st1, none) ∧
      (CryptoVerification.LibsignalSpqrV1.spqrV1Session F K).recvPanics st1 nat35PqMsg = false ∧
      (CryptoVerification.LibsignalSpqrV1.spqrV1Session F K).recv st1 nat35PqMsg = .ok (st1, none) := by
  open CryptoVerification.LibsignalSpqrV1 in
  have hdec' : Proto.decodeState stBytes = .ok (pbToPqRatchetState (initPbA ak rk mk)) := by
    dsimp only [Proto.spqrDecodeState] at hdec
    rw [hne] at hdec; simp only [Bool.false_eq_true, ↓reduceIte] at hdec
    dsimp only [Proto.decodeState]
    cases hd : PqRatchetState.decode stBytes with
    | ok st => rw [hd] at hdec; exact congrArg Except.ok (Except.ok.inj hdec)
    | error e => rw [hd] at hdec; cases hdec
  have hds0 : decodeState (spqrDeps F K) stBytes = .ok (initPbA ak rk mk) := by
    unfold decodeState; rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte, spqrDeps, hdec', pqRatchetStateToPb,
      pbToPqRatchetState, initPbA, Option.map]
  have hpre : msgPreamble nat35PqMsg =
      .ok { version := 1#8, epoch := 1#64, index := 0#32, remaining := [0#8] } := rfl
  let st0Inner : Chunked.SendEk.KeysUnsampled (spqrAuthApi F) :=
    { uc := { epoch := 1#64, auth := Authenticator.fromPb { rootKey := rk, macKey := mk } } }
  let genr8r : CryptoVerification.LibsignalSpqrV1.Bytes :=
    spqrHkdfWith F (List.replicate 32 0#8) ak chainStartInfo 96
  have hgen96 : genr8r.length = 96 := spqrHkdfWith_len F _ _ _ 96
  let ch0 : Chain :=
    { dir := .a2b
      currentEpoch := 0#64
      sendEpoch := 0#64
      links := [{ send := Chain.cedForDirection genr8r .a2b
                  recv := Chain.cedForDirection genr8r .b2a }]
      nextRoot := genr8r.take 32
      params := { maxJump := 0#32, maxOooKeys := 0#32 } }
  let pb1 : PqRatchetStatePB V1State :=
    { inner := some (States.into_pb (P := spqrPolyApi) (Au := spqrAuthApi F) (.keysUnsampled st0Inner))
      versionNegotiation := none
      chain := some ch0.intoPb }
  let st1 : CryptoVerification.E2E.Bytes := (spqrDeps F K).encodeState pb1
  have hch_new : Chain.new (spqrHkdfWith F) ak .a2b { maxJump := 0#32, maxOooKeys := 0#32 } =
      .ok ch0 := rfl
  have hrecv0 : recv (spqrDeps F K) (spqrHkdfWith F) stBytes nat35PqMsg =
      .ok { state := st1, key := none } := by
    unfold recv; rw [hpre]
    dsimp only [SpqrApiResult.ofError, Bind.bind, Except.bind]; rw [hds0]
    simp only [SpqrApiResult.ofChainResult, stateVersion, initPbA, Version.toU8, spqrDeps,
      Message.deserialize, MessageType.tryFromU8, States.from_pb,
      Unchunked.SendEk.KeysUnsampled.from_pb, Chunked.SendEk.KeysUnsampled.from_pb,
      States.recv, chainFrom, chainFromVersionNegotiation, Direction.fromI32?, hch_new,
      Chain.recvKey, Bind.bind, Except.bind, Pure.pure, Except.pure,
      Functor.map, Except.map,
      show (1#8 : BitVec 8) < (1#32 : BitVec 32).truncate 8 ↔ False by decide,
      show ¬ ((1#8 : BitVec 8) > 1#8) by decide,
      show ((1#8 : BitVec 8) != 1#8) = false from rfl,
      show ((1#8 : BitVec 8) == 0#8) = false from rfl,
      show ((1#8 : BitVec 8) == 1#8) = true from rfl,
      show ((1#64 : BitVec 64) == 0#64) = false from rfl,
      show ((1#64 : BitVec 64) - 1#64 == 0#64) = true from rfl,
      show ((0#32 : BitVec 32) == 0#32) = true from rfl,
      show ((0#8 : BitVec 8) == 0#8) = true from rfl,
      Bool.false_and, Bool.false_eq_true, Bool.and_self, ↓reduceIte, List.isEmpty_nil]
    rfl
  have hst1_lt : st1.length < 2 ^ 64 := by
    have hle := CryptoVerification.SpqrV1.Top.StateSize.encodeState_length_le_rawPqState
      (pbToPqRatchetState pb1)
    have hraw : CryptoVerification.SpqrV1.Top.StateSize.rawPqState (pbToPqRatchetState pb1) ≤ 1024 := by
      simp only [pb1, pbToPqRatchetState, States.into_pb,
        Chunked.SendEk.KeysUnsampled.into_pb, Unchunked.SendEk.KeysUnsampled.into_pb,
        st0Inner, spqrAuthApi, Authenticator.intoPb, ch0, Chain.intoPb,
        ChainEpochDirection.intoPb, Chain.cedForDirection, ChainEpochDirection.new, KeyHistory.new,
        CryptoVerification.SpqrV1.Top.StateSize.rawPqState,
        CryptoVerification.SpqrV1.Top.StateSize.optRaw,
        CryptoVerification.SpqrV1.Top.StateSize.rawChain,
        CryptoVerification.SpqrV1.Top.StateSize.rawChainEpoch,
        CryptoVerification.SpqrV1.Top.StateSize.rawEpochDir,
        CryptoVerification.SpqrV1.Top.StateSize.rawPqInner,
        CryptoVerification.SpqrV1.Top.StateSize.rawV1State,
        CryptoVerification.SpqrV1.Top.StateSize.rawInnerState,
        CryptoVerification.SpqrV1.Top.StateSize.rawChKeysUnsampled,
        CryptoVerification.SpqrV1.Top.StateSize.rawUcKeysUnsampled,
        CryptoVerification.SpqrV1.Top.StateSize.rawAuth,
        Authenticator.fromPb,
        Option.map_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.length_nil, List.length_take, List.length_drop, hgen96, hrk, hmk]
      omega
    dsimp only [st1, spqrDeps]
    omega
  have hds1 : decodeState (spqrDeps F K) st1 = .ok pb1 :=
    CryptoVerification.SpqrV1Sync.Codec.decodeState_spqrDeps_encodeState F K pb1 hst1_lt
  have hch_rt : Chain.fromPb ch0.intoPb = .ok ch0 := by
    have hsnd : (Chain.cedForDirection genr8r .a2b).next.length = 32 := by
      simp [Chain.cedForDirection, ChainEpochDirection.new, hgen96]
    have hrcv : (Chain.cedForDirection genr8r .b2a).next.length = 32 := by
      simp [Chain.cedForDirection, ChainEpochDirection.new, hgen96]
    simp only [ch0, Chain.intoPb, Chain.fromPb, Direction.toI32, Direction.fromI32?,
      List.map_cons, List.map_nil, Chain.linksFromPb, ChainEpochDirection.intoPb,
      ChainEpochDirection.fromPb, hsnd, hrcv,
      show ((32 : Nat) != 32) = false from rfl, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hrecv1 : recv (spqrDeps F K) (spqrHkdfWith F) st1 nat35PqMsg =
      .ok { state := st1, key := none } := by
    unfold recv; rw [hpre]
    dsimp only [SpqrApiResult.ofError, Bind.bind, Except.bind]; rw [hds1]
    simp only [SpqrApiResult.ofChainResult, stateVersion, pb1, Version.toU8, spqrDeps,
      Message.deserialize, MessageType.tryFromU8, States.from_pb, States.into_pb,
      Chunked.SendEk.KeysUnsampled.from_pb, Chunked.SendEk.KeysUnsampled.into_pb,
      Unchunked.SendEk.KeysUnsampled.from_pb, Unchunked.SendEk.KeysUnsampled.into_pb,
      States.recv, chainFrom, hch_rt, Chain.recvKey,
      Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map,
      show (1#8 : BitVec 8) < 1#8 ↔ False by decide,
      show ((1#8 : BitVec 8) != 1#8) = false from rfl,
      show ((1#8 : BitVec 8) == 0#8) = false from rfl,
      show ((1#8 : BitVec 8) == 1#8) = true from rfl,
      show ((1#64 : BitVec 64) == 0#64) = false from rfl,
      show ((1#64 : BitVec 64) - 1#64 == 0#64) = true from rfl,
      show ((0#32 : BitVec 32) == 0#32) = true from rfl,
      show ((0#8 : BitVec 8) == 0#8) = true from rfl,
      Bool.false_and, Bool.false_eq_true, Bool.and_self, ↓reduceIte, List.isEmpty_nil]
    rfl
  refine ⟨st1, ?_, ?_, ?_, ?_⟩
  · dsimp only [spqrV1Session, CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith]
    rw [spqrV1_eq]; dsimp only [toSpqrModel, recvPanicsSaltB, recvPanicsB]; rw [hrecv0]
  · dsimp only [spqrV1Session, CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith]
    rw [spqrV1_eq]; dsimp only [toSpqrModel]; rw [hrecv0]; rfl
  · dsimp only [spqrV1Session, CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith]
    rw [spqrV1_eq]; dsimp only [toSpqrModel, recvPanicsSaltB, recvPanicsB]; rw [hrecv1]
  · dsimp only [spqrV1Session, CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith]
    rw [spqrV1_eq]; dsimp only [toSpqrModel]; rw [hrecv1]; rfl

/-- Step-1 SPQR receive on `init .a2b pqr0` produces a fixed-point state `st1` that accepts
`nat35PqMsg` arbitrarily many times without panicking and returns `(st1, none)`. -/
theorem nat21_spqr_step1_and_fixed (pqr0 : BitVec 256) :
    ∃ st1 : Bytes,
      (pqxdhSpqrSession realPEParams).recvPanics
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0) nat35PqMsg = false ∧
      (pqxdhSpqrSession realPEParams).recv
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0) nat35PqMsg = .ok (st1, none) ∧
      (pqxdhSpqrSession realPEParams).recvPanics st1 nat35PqMsg = false ∧
      (pqxdhSpqrSession realPEParams).recv st1 nat35PqMsg = .ok (st1, none) := by
  have hdec := nat_spqrDecodeState_initA pqr0
  have hauth_lens :
      (CryptoVerification.LibsignalSpqrV1.Authenticator.new realCrypto.F
        (CryptoGames.HMAC.keyToBytes32 pqr0) 1#64).rootKey.length = 32 ∧
      (CryptoVerification.LibsignalSpqrV1.Authenticator.new realCrypto.F
        (CryptoGames.HMAC.keyToBytes32 pqr0) 1#64).macKey.length = 32 := by
    dsimp only [CryptoVerification.LibsignalSpqrV1.Authenticator.new,
      CryptoVerification.LibsignalSpqrV1.Authenticator.update,
      CryptoVerification.LibsignalSpqrV1.hkdfToVecUnchecked,
      CryptoVerification.LibsignalSpqrV1.hkdfToSliceUnchecked]
    exact ⟨by rw [List.length_take, hkdfExpand_len]; decide,
      by rw [List.length_drop, hkdfExpand_len]⟩
  dsimp only [pqxdhSpqrSession] at hdec ⊢
  generalize (CryptoVerification.LibsignalSpqrV1.spqrV1Session realPEParams.C.F
    realPEParams.Q.K).init .a2b pqr0 = stBytes at hdec ⊢
  have hne : stBytes.isEmpty = false := by
    cases stBytes with
    | nil =>
      have hnil : CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState [] = .ok default := rfl
      rw [hnil] at hdec
      have hvn := congrArg (fun r => match r with
        | .ok s => s.versionNegotiation.isSome | .error _ => false) hdec
      dsimp only [CryptoVerification.LibsignalSpqrV1.pbToPqRatchetState, initPbA] at hvn
      cases hvn
    | cons _ _ => rfl
  exact nat21_spqr_step1_and_fixed_aux realPEParams.C.F realPEParams.Q.K _ _ _ stBytes
    hauth_lens.1 hauth_lens.2 hne hdec

/-! ## 4. Generic 1-Step DH-Ratchet Whisper Message & Receive Lemma -/

@[expose] noncomputable def nat21IdA : IdentityKey :=
  ⟨(keyPairOf realPEParams.C natMeA.idPriv).publicKey⟩

@[expose] noncomputable def nat21IdB : IdentityKey :=
  ⟨⟨natBundleB.idPub⟩⟩

@[expose] noncomputable def nat21MkWhisper (rk : CryptoGames.Ratchet.RootKey)
    (ourPriv : PrivateKey) (k : Nat) :
    List (BitVec 8) × SignalMessage × CryptoGames.Ratchet.RootKey × ChainKey :=
  let ek := nat21Ek k
  let pair1 := CryptoGames.Ratchet.rootKdf realPEParams.C.F rk
    (realPEParams.C.X (clampScalar ourPriv.bytes) ek.bytes).toList
  let rk1 := pair1.1
  let ck0 : ChainKey := ⟨pair1.2, 0#32⟩
  let mk := (ck0.messageKeys realPEParams.C.F).generateKeys realPEParams.C.F none
  let ct := aesCbcEncrypt realPEParams.C.E mk.cipherKey mk.iv nat35Plaintext
  let proto : ProtoSignalMessage :=
    { ratchetKey := some ek.serialize
      counter := some 0#32
      previousCounter := some 0#32
      ciphertext := some ct
      pqRatchet := some nat35PqMsg
      addresses := none }
  let content := 0x44#8 :: CryptoVerification.LibsignalProtoCodec.protoSignalCodec.encode proto
  let mac := computeMac realPEParams.C.F nat21IdB nat21IdA mk.macKey content
  let msgBytes := content ++ mac
  let sm : SignalMessage :=
    { messageVersion := currentVersion
      senderRatchetKey := ek
      counter := 0#32
      previousCounter := 0#32
      ciphertext := ct
      pqRatchet := nat35PqMsg
      addresses := none
      serialized := msgBytes }
  (msgBytes, sm, rk1, ck0)

private theorem nat21_mac_len (key : BitVec 256) (content : List (BitVec 8)) :
    (computeMac realPEParams.C.F nat21IdB nat21IdA key content).length = 8 := by
  unfold computeMac CryptoGames.HMAC.hmacSha256Trunc8
  have hfull : (CryptoGames.HMAC.hmacWith realPEParams.C.F (CryptoGames.HMAC.keyToBytes32 key)
      ((CryptoGames.LibsignalSession.macIds nat21IdB nat21IdA).toList ++ content)).length = 32 := by
    unfold CryptoGames.HMAC.hmacWith CryptoGames.HMAC.sha256With
    have hmap : ∀ l : List (BitVec 32),
        (l.flatMap (CryptoGames.HMAC.toBEBytes 4)).length = 4 * l.length := by
      intro l; induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
        have h4 : (CryptoGames.HMAC.toBEBytes 4 x).length = 4 := by
          simp [CryptoGames.HMAC.toBEBytes]
        omega
    rw [hmap, List.Vector.toList_length]
  rw [List.length_take, hfull]; decide

private theorem nat21_encodeBytesField_le (tag : Nat) (bs : List (BitVec 8)) :
    (CryptoVerification.LibsignalProtoCodec.encodeBytesField tag (some bs)).length ≤ bs.length + 20 := by
  unfold CryptoVerification.LibsignalProtoCodec.encodeBytesField
    CryptoVerification.LibsignalProtoCodec.encodeKey
    CryptoVerification.LibsignalProtoCodec.WireType.toNat
  have h1 := CryptoVerification.E2E.encodeVarint_length_le (BitVec.ofNat 64 (tag * 8 + 2))
  have h2 := CryptoVerification.E2E.encodeVarint_length_le (BitVec.ofNat 64 bs.length)
  simp only [List.length_append]; omega

private theorem nat21_encodeUint32Field_le (tag : Nat) (v : BitVec 32) :
    (CryptoVerification.LibsignalProtoCodec.encodeUint32Field tag (some v)).length ≤ 20 := by
  unfold CryptoVerification.LibsignalProtoCodec.encodeUint32Field
    CryptoVerification.LibsignalProtoCodec.encodeKey
    CryptoVerification.LibsignalProtoCodec.WireType.toNat
  have h1 := CryptoVerification.E2E.encodeVarint_length_le (BitVec.ofNat 64 (tag * 8))
  have h2 := CryptoVerification.E2E.encodeVarint_length_le (v.zeroExtend 64)
  simp only [List.length_append, Nat.add_zero]; omega

private theorem nat21MkWhisper_props (rk : CryptoGames.Ratchet.RootKey)
    (ourPriv : PrivateKey) (k : Nat) :
    let (msgBytes, sm, _, _) := nat21MkWhisper rk ourPriv k
    9 ≤ msgBytes.length ∧ msgBytes.length ≤ 300 ∧
    SignalMessage.tryFrom CryptoVerification.LibsignalProtoCodec.protoSignalCodec msgBytes =
      .ok sm := by
  dsimp only [nat21MkWhisper]
  set ek := nat21Ek k
  set pair := CryptoGames.Ratchet.rootKdf realPEParams.C.F rk
    (realPEParams.C.X (clampScalar ourPriv.bytes) ek.bytes).toList
  set ck0 : ChainKey := ⟨pair.2, 0#32⟩
  set mk := (ck0.messageKeys realPEParams.C.F).generateKeys realPEParams.C.F none
  set ct := aesCbcEncrypt realPEParams.C.E mk.cipherKey mk.iv nat35Plaintext
  set proto : ProtoSignalMessage :=
    { ratchetKey := some ek.serialize, counter := some 0#32, previousCounter := some 0#32,
      ciphertext := some ct, pqRatchet := some nat35PqMsg, addresses := none }
  set content := 0x44#8 :: CryptoVerification.LibsignalProtoCodec.protoSignalCodec.encode proto
  set mac := computeMac realPEParams.C.F nat21IdB nat21IdA mk.macKey content
  have hct_len : ct.length = 16 := by
    dsimp only [ct]; rw [CryptoVerification.E2E.aesCbcEncrypt_length]; decide
  have hmac_len : mac.length = 8 := nat21_mac_len mk.macKey content
  have hge9 : 9 ≤ (content ++ mac).length := by
    simp only [content, List.length_append, List.length_cons, hmac_len]; omega
  have hle300 : (content ++ mac).length ≤ 300 := by
    have hp_le : (CryptoVerification.LibsignalProtoCodec.protoSignalCodec.encode proto).length ≤ 256 := by
      dsimp only [CryptoVerification.LibsignalProtoCodec.protoSignalCodec,
        CryptoVerification.LibsignalProtoCodec.encode, proto]
      have h1 := nat21_encodeBytesField_le 1 ek.serialize
      have h2 := nat21_encodeUint32Field_le 2 0#32
      have h3 := nat21_encodeUint32Field_le 3 0#32
      have h4 := nat21_encodeBytesField_le 4 ct
      have h5 := nat21_encodeBytesField_le 5 nat35PqMsg
      have h6 : (CryptoVerification.LibsignalProtoCodec.encodeBytesField 6 none).length = 0 := rfl
      have hrk : ek.serialize.length = 33 := publicKey_serialize_length _
      have hpq : nat35PqMsg.length = 4 := rfl
      simp only [List.length_append]; omega
    simp only [content, List.length_append, List.length_cons, hmac_len]; omega
  refine ⟨hge9, hle300, ?_⟩
  have hlen : ¬ (content ++ mac).length < macLength + 1 := by dsimp only [macLength]; omega
  have hhead : (content ++ mac).headD 0 >>> 4 = currentVersion := by
    have h0 : (content ++ mac).headD 0 = 0x44#8 := by simp [content]
    rw [h0]; decide
  have hdec : CryptoVerification.LibsignalProtoCodec.protoSignalCodec.decode
      (((content ++ mac).take ((content ++ mac).length - macLength)).drop 1) = some proto := by
    have htake : (((content ++ mac).take ((content ++ mac).length - macLength)).drop 1) =
        CryptoVerification.LibsignalProtoCodec.protoSignalCodec.encode proto := by
      dsimp only [content, macLength]
      rw [List.length_append, hmac_len, Nat.add_sub_cancel, List.take_left]; rfl
    rw [htake]
    refine CryptoVerification.LibsignalProtoCodec.protoSignalCodec_roundTrip proto ?_
    intro v hv
    rcases hv with hv | hv | hv | hv
    · simp only [proto, Option.some.injEq] at hv; subst hv; rw [publicKey_serialize_length]; decide
    · simp only [proto, Option.some.injEq] at hv; subst hv; rw [hct_len]; decide
    · simp only [proto, Option.some.injEq] at hv; subst hv; decide
    · simp only [proto] at hv; cases hv
  have h34 : ¬ currentVersion < CryptoGames.LibsignalSession.preKyberVersion := by decide
  have h44 : ¬ currentVersion < currentVersion := by decide
  unfold SignalMessage.tryFrom
  simp only [hlen, hhead, h34, h44, hdec, proto, publicKey_deserialize_serialize,
    ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure, Option.getD_some]

private theorem findIdx?_eq_none_of_forall {α : Type} (p : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, p x = false) → l.findIdx? p = none := by
  intro l h
  rw [List.findIdx?_eq_none_iff]
  intro x hx; exact h x hx

private theorem nat21_dh_step_core (C : CryptoGames.LibsignalSession.Crypto)
    (spqr : CryptoGames.LibsignalSession.Spqr Bytes Bytes) (addrs : Option Bytes)
    (s : SessionState Bytes) (sc : SenderChain)
    (ek : PublicKey) (sm : SignalMessage) (rk1 : BitVec 256) (ck0 : ChainKey)
    (rk2 ckS0 : BitVec 256) (pqr' : Bytes)
    (hver : s.version = currentVersion.zeroExtend 32)
    (hloc : s.localIdentity = nat21IdA)
    (hrem : s.remoteIdentity = some nat21IdB)
    (hsc : s.senderChain = some sc)
    (hmiss : ∀ rc ∈ s.receiverChains, rc.senderRatchetKey ≠ ek)
    (hsm_ver : sm.messageVersion = currentVersion)
    (hsm_ek : sm.senderRatchetKey = ek)
    (hsm_ctr : sm.counter = 0#32)
    (hsm_pqr : sm.pqRatchet = nat35PqMsg)
    (hck0_idx : ck0.index = 0#32)
    (hcc1 : CryptoGames.LibsignalSession.rootCreateChain C s.rootKey ek
        sc.ratchetKey.privateKey = .ok (rk1, ck0))
    (hcc2 : CryptoGames.LibsignalSession.rootCreateChain C rk1 ek
        (KeyPair.generate C 0#256).privateKey = .ok (rk2, ⟨ckS0, 0#32⟩))
    (hpan : spqr.recvPanics s.pqRatchetState nat35PqMsg = false)
    (hspqr : spqr.recv s.pqRatchetState nat35PqMsg = .ok (pqr', none))
    (hmac : sm.verifyMacWithAddresses C.F addrs nat21IdB nat21IdA
        ((ck0.messageKeys C.F).generateKeys C.F none).macKey = true)
    (hdec_ct : aesCbcDecrypt C.D
        ((ck0.messageKeys C.F).generateKeys C.F none).cipherKey
        ((ck0.messageKeys C.F).generateKeys C.F none).iv
        sm.ciphertext = some nat35Plaintext) :
    ∃ (s' : SessionState Bytes) (ck1Key : BitVec 256) (sc' : SenderChain),
      SessionState.tryDecryptFromRecord C spqr addrs
        sm .whisper 0#256 s = (.ok nat35Plaintext, s') ∧
      s'.version = currentVersion.zeroExtend 32 ∧
      s'.localIdentity = nat21IdA ∧
      s'.remoteIdentity = some nat21IdB ∧
      s'.senderChain = some sc' ∧
      s'.pqRatchetState = pqr' ∧
      s'.receiverChains =
        let appended := s.receiverChains ++
          [{ senderRatchetKey := ek
             chainKey := some { key := ck1Key, index := 1#32 }
             messageKeys := [] }]
        appended.drop (appended.length - CryptoGames.LibsignalSession.maxReceiverChains) := by
  let newKp : KeyPair := KeyPair.generate C 0#256
  have hfind_none : s.receiverChains.findIdx? (fun c => c.senderRatchetKey == ek) = none := by
    refine findIdx?_eq_none_of_forall _ s.receiverChains fun rc hmem => ?_
    exact beq_false_of_ne (hmiss rc hmem)
  let app0 := s.receiverChains ++
    [{ senderRatchetKey := ek, chainKey := some ck0, messageKeys := [] }]
  let trimmed0 := app0.drop (app0.length - CryptoGames.LibsignalSession.maxReceiverChains)
  have htrim_len : 0 < trimmed0.length := by
    dsimp only [trimmed0, app0, CryptoGames.LibsignalSession.maxReceiverChains]
    simp only [List.length_drop, List.length_append, List.length_singleton]; omega
  have htrim_not_before : ∀ i, i < trimmed0.length - 1 →
      (trimmed0[i]?.map (fun c => c.senderRatchetKey == ek)) = some false := by
    intro i hi
    have hlt : i < trimmed0.length := by omega
    rw [List.getElem?_eq_getElem hlt]
    dsimp only [Option.map]
    have hidx_lt_app0 : app0.length - 5 + i < app0.length := by
      dsimp only [trimmed0, app0, CryptoGames.LibsignalSession.maxReceiverChains] at hlt ⊢
      simp only [List.length_drop, List.length_append, List.length_singleton] at hlt ⊢; omega
    have hget : trimmed0[i]'hlt = app0[app0.length - 5 + i]'hidx_lt_app0 := by
      simp [trimmed0, CryptoGames.LibsignalSession.maxReceiverChains]
    rw [hget]
    have hlt_orig : app0.length - 5 + i < s.receiverChains.length := by
      dsimp only [trimmed0, app0, CryptoGames.LibsignalSession.maxReceiverChains] at hi ⊢
      simp only [List.length_drop, List.length_append, List.length_singleton] at hi ⊢; omega
    have hmem : app0[app0.length - 5 + i]'hidx_lt_app0 ∈ s.receiverChains := by
      dsimp only [app0]; rw [List.getElem_append_left hlt_orig]; exact List.getElem_mem hlt_orig
    exact congrArg some (beq_false_of_ne (hmiss _ hmem))
  have htrim_last : trimmed0[trimmed0.length - 1]? =
      some { senderRatchetKey := ek, chainKey := some ck0, messageKeys := [] } := by
    have hlt : trimmed0.length - 1 < trimmed0.length := by omega
    rw [List.getElem?_eq_getElem hlt]
    have hidx_eq : app0.length - 5 + (trimmed0.length - 1) = s.receiverChains.length := by
      dsimp only [trimmed0, app0, CryptoGames.LibsignalSession.maxReceiverChains]
      simp only [List.length_drop, List.length_append, List.length_singleton]; omega
    have hget : trimmed0[trimmed0.length - 1]'hlt = app0[s.receiverChains.length]'(by
        dsimp only [app0]; simp) := by
      simp [trimmed0, CryptoGames.LibsignalSession.maxReceiverChains]; congr 1
      simp only [trimmed0, List.length_drop, CryptoGames.LibsignalSession.maxReceiverChains] at hidx_eq
      exact hidx_eq
    rw [hget]; dsimp only [app0]; rw [List.getElem_append_right (Nat.le_refl _)]
    simp
  have hfind_last : trimmed0.findIdx? (fun c => c.senderRatchetKey == ek) =
      some (trimmed0.length - 1) := by
    have hgo : ∀ (n : Nat) (l : List ReceiverChain),
        0 < l.length →
        (∀ i, i < l.length - 1 → l[i]?.map (fun c => c.senderRatchetKey == ek) = some false) →
        (l[l.length - 1]?.map (fun c => c.senderRatchetKey == ek) = some true) →
        List.findIdx?.go (fun c => c.senderRatchetKey == ek) l n = some (n + (l.length - 1)) := by
      intro n l; induction l generalizing n with
      | nil => intro h; cases h
      | cons x xs ih =>
        intro _ hbef hlst
        cases xs with
        | nil =>
          simp only [List.length_singleton, Nat.sub_self, List.getElem?_cons_zero, Option.map_some,
            Option.some.injEq] at hlst
          simp [List.findIdx?.go, hlst]
        | cons y ys =>
          have hx : (x.senderRatchetKey == ek) = false := by
            have := hbef 0 (by simp)
            simpa using this
          unfold List.findIdx?.go
          rw [hx]
          have hih := ih (n + 1) (by simp)
            (fun i hi => by simpa using hbef (i + 1) (by simp at hi ⊢; omega))
            (by simpa [List.length_cons] using hlst)
          rw [hih]; congr 1; simp [List.length_cons]; omega
    unfold List.findIdx?
    have h1 := hgo 0 trimmed0 htrim_len htrim_not_before (by rw [htrim_last]; simp)
    simpa using h1
  let ck1Key := CryptoGames.HKDF.bytesToKey32
    (CryptoGames.Ratchet.chainHmac C.F ck0.key CryptoGames.Ratchet.chainKeySeed)
  let newRc1 : ReceiverChain :=
    { senderRatchetKey := ek, chainKey := some { key := ck1Key, index := 1#32 }, messageKeys := [] }
  have hset_last : trimmed0.set (trimmed0.length - 1) newRc1 =
      (s.receiverChains ++ [newRc1]).drop
        ((s.receiverChains ++ [newRc1]).length - CryptoGames.LibsignalSession.maxReceiverChains) := by
    apply List.ext_getElem
    · simp only [trimmed0, app0, List.length_set, List.length_drop, List.length_append,
        List.length_singleton]
    · intro i hi1 hi2
      rw [List.getElem_set]
      by_cases hlast : i = trimmed0.length - 1
      · subst hlast
        simp only [↓reduceIte]
        have hidx_eq : (s.receiverChains.length + 1) - 5 + (trimmed0.length - 1) =
            s.receiverChains.length := by
          dsimp only [trimmed0, app0, CryptoGames.LibsignalSession.maxReceiverChains]
          simp only [List.length_drop, List.length_append, List.length_singleton]; omega
        rw [List.getElem_drop]
        simp only [CryptoGames.LibsignalSession.maxReceiverChains, List.length_append,
          List.length_singleton, hidx_eq, List.getElem_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem_cons_zero]
      · rw [ite_eq_right (fun h => hlast h.symm)]
        have hlt_orig : (s.receiverChains.length + 1) - 5 + i < s.receiverChains.length := by
          dsimp only [trimmed0, app0, CryptoGames.LibsignalSession.maxReceiverChains] at hi1 hlast
          simp only [List.length_set, List.length_drop, List.length_append,
            List.length_singleton] at hi1 hlast; omega
        simp only [trimmed0, app0, CryptoGames.LibsignalSession.maxReceiverChains,
          List.getElem_drop, List.length_append, List.length_singleton]
        rw [List.getElem_append_left hlt_orig, List.getElem_append_left hlt_orig]
  have hva : s.version.toNat = sm.messageVersion.toNat := by
    rw [hver, hsm_ver]
    change (BitVec.zeroExtend 32 currentVersion).toNat = currentVersion.toNat; decide
  have hstep_bind : ∀ {σ α β : Type} (m : Mut σ α) (f : α → Mut σ β) (st : σ),
      Mut.exec (m >>= f) st =
        match Mut.exec m st with
        | (.ok a, st') => Mut.exec (f a) st'
        | (.error e, st') => (.error e, st') := by
    intro σ α β m f st
    unfold Mut.exec
    simp only [Bind.bind, ExceptT.bind, ExceptT.mk]
    unfold ExceptT.run StateT.run StateT.bind ExceptT.bindCont
    rcases m st with ⟨r, st'⟩; cases r <;> rfl
  have hstep_get : ∀ {σ : Type} (st : σ),
      Mut.exec (get : Mut σ σ) st = (.ok st, st) := fun _ => rfl
  have hstep_set : ∀ {σ : Type} (st' st : σ),
      Mut.exec (set st' : Mut σ Unit) st = (.ok (), st') := fun _ _ => rfl
  have hstep_pure : ∀ {σ α : Type} (a : α) (st : σ),
      Mut.exec (pure a : Mut σ α) st = (.ok a, st) := fun _ _ => rfl
  have hstep_liftE : ∀ {σ α : Type} (r : Except CryptoGames.LibsignalSession.SignalProtocolError α) (st : σ),
      Mut.exec (CryptoGames.LibsignalSession.liftE r : Mut σ α) st = (r, st) := by
    intro σ α r st; cases r <;> rfl
  let rs0 : RatchetState :=
    ⟨s.rootKey, s.senderChain, s.receiverChains, s.previousCounter,
      CryptoGames.LibsignalSession.maxForwardJumps⟩
  let rs1 : RatchetState :=
    { rs0 with
      rootKey := rk2
      senderChain := some ⟨newKp, ⟨ckS0, 0#32⟩⟩
      receiverChains := trimmed0
      previousCounter := if sc.chainKey.index = 0 then 0 else sc.chainKey.index - 1 }
  have hstep_ens : Mut.exec (RatchetState.ensureReceiverChain C ek 0#256) rs0 =
      (.ok ck0, rs1) := by
    have hstep_mod : ∀ {σ : Type} (f : σ → σ) (st : σ),
        Mut.exec (modify f : Mut σ Unit) st = (.ok (), f st) := fun _ _ => rfl
    have hstep_modGet : ∀ {σ α : Type} (f : σ → α × σ) (st : σ),
        Mut.exec (modifyGet f : Mut σ α) st = (.ok (f st).1, (f st).2) := fun _ _ => rfl
    unfold RatchetState.ensureReceiverChain RatchetState.findReceiverChainKey
      RatchetState.findReceiverChainIndex RatchetState.dhRatchetStep
      RatchetState.takeRootKey RatchetState.evictReceiverChains
    rw [hstep_bind, hstep_get]; dsimp only [rs0]
    rw [hfind_none]; dsimp only
    rw [hstep_bind, hstep_liftE]; dsimp only
    rw [hstep_bind, hstep_get]; dsimp only
    rw [hsc]; dsimp only
    rw [hstep_bind, hstep_modGet]; dsimp only
    rw [hstep_bind, hstep_liftE, hcc1]; dsimp only
    rw [hstep_bind, hstep_liftE, hcc2]; dsimp only
    rw [hstep_bind, hstep_mod]; dsimp only
    rw [hstep_pure]
  let rcs2 : List ReceiverChain :=
    (s.receiverChains ++ [newRc1]).drop
      ((s.receiverChains ++ [newRc1]).length - CryptoGames.LibsignalSession.maxReceiverChains)
  let rs2 : RatchetState := { rs1 with receiverChains := rcs2 }
  have hstep_cmk : Mut.exec (RatchetState.consumeMessageKey C.F ek ck0 0#32 .whisper) rs1 =
      (.ok (ck0.messageKeys C.F), rs2) := by
    unfold RatchetState.consumeMessageKey RatchetState.advanceChain
      RatchetState.setReceiverChainKey RatchetState.findReceiverChainIndex
      ChainKey.nextChainKey
    rw [hck0_idx]
    have h0lt : ¬ ((0#32 : BitVec 32) < 0#32) := by decide
    have h0j : ¬ (CryptoGames.LibsignalSession.maxForwardJumps < (0#32 - 0#32 : BitVec 32).toNat) := by
      decide
    have h0max : ¬ ((0#32 : BitVec 32) = BitVec.allOnes 32) := by decide
    rw [ite_eq_right (fun h => absurd h h0lt)]
    rw [hstep_bind, hstep_get]; dsimp only [rs1]
    rw [ite_eq_right (fun h => absurd h h0j)]
    rw [hstep_bind, show (0#32 - 0#32 : BitVec 32).toNat = 0 from rfl]
    dsimp only [RatchetState.advanceChain]
    rw [hstep_pure]; dsimp only
    rw [hstep_bind, hstep_liftE, hck0_idx, ite_eq_right (fun h => absurd h h0max)]; dsimp only
    rw [hstep_bind, hstep_bind, hstep_get]; dsimp only
    rw [hfind_last]; dsimp only
    rw [htrim_last]; dsimp only
    rw [hstep_set]; dsimp only
    rw [hstep_pure, show (0#32 : BitVec 32) + 1 = 1#32 from rfl, hset_last]
  let tr0 : TripleRatchet Bytes :=
    { ratchet := rs0, pqrState := s.pqRatchetState,
      localIdentityKey := nat21IdA, remoteIdentityKey := nat21IdB }
  have hstep_zoom : ∀ {α : Type} (m : Mut RatchetState α) (tr : TripleRatchet Bytes),
      Mut.exec (TripleRatchet.onRatchet m) tr =
        let (r, r') := Mut.exec m tr.ratchet
        (r, { tr with ratchet := r' }) := by
    intro α m tr
    unfold TripleRatchet.onRatchet CryptoGames.LibsignalSession.zoom
    rw [hstep_bind, hstep_get]; dsimp only
    rcases hm : Mut.exec m tr.ratchet with ⟨r, t⟩
    rw [hstep_bind, hstep_set]; dsimp only
    rw [hstep_liftE]
  have hstep_tr : Mut.exec (TripleRatchet.decrypt C spqr addrs sm .whisper 0#256) tr0 =
      (.ok nat35Plaintext, { tr0 with ratchet := rs2, pqrState := pqr' }) := by
    unfold TripleRatchet.decrypt
    rw [hstep_bind, hstep_zoom]
    dsimp only [tr0]
    rw [hsm_ek, hstep_ens]; dsimp only
    rw [hstep_bind, hstep_zoom]; dsimp only
    rw [hsm_ctr, hstep_cmk]; dsimp only
    rw [hstep_bind, hstep_get]; dsimp only
    rw [hsm_pqr, hpan]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hspqr]; dsimp only
    rw [hstep_bind, hstep_pure]; dsimp only
    rw [hmac]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hdec_ct]; dsimp only
    have hstep_mod : ∀ {σ : Type} (f : σ → σ) (st : σ),
        Mut.exec (modify f : Mut σ Unit) st = (.ok (), f st) := fun _ _ => rfl
    rw [hstep_bind, hstep_mod]; exact hstep_pure _ _
  let s_mid : SessionState Bytes := { s with receiverChains := [], pqRatchetState := default }
  let s_after : SessionState Bytes :=
    (TripleRatchet.applyToSessionState { tr0 with ratchet := rs2, pqrState := pqr' } s_mid).clearUnacknowledgedPreKeyMessage
  have htry_state : Mut.exec (SessionState.tryDecryptWithState C spqr addrs
      sm .whisper 0#256) s = (.ok nat35Plaintext, s_after) := by
    unfold SessionState.tryDecryptWithState
    rw [hstep_bind]
    have hfrom : Mut.exec (TripleRatchet.fromSessionState : Mut (SessionState Bytes) (TripleRatchet Bytes)) s =
        (.ok tr0, s_mid) := by
      unfold TripleRatchet.fromSessionState SessionState.takeRatchetState
        SessionState.takePqRatchetState
      have hmg : ∀ {σ α : Type} (f : σ → α × σ) (st : σ),
          Mut.exec (modifyGet f : Mut σ α) st = (.ok (f st).1, (f st).2) := fun _ _ => rfl
      rw [hstep_bind, hmg]; dsimp only
      rw [hstep_bind, hmg]; dsimp only
      rw [hstep_bind, hstep_get]; dsimp only
      rw [hrem]; dsimp only
      rw [hstep_pure]; dsimp only [tr0, s_mid]; rw [hloc, hrem]
    rw [hfrom]; dsimp only
    rw [hstep_tr]
    rfl
  have htry_rec : SessionState.tryDecryptFromRecord C spqr addrs sm .whisper 0#256 s =
      (.ok nat35Plaintext, s_after) := by
    unfold SessionState.tryDecryptFromRecord
    rw [hva]; simp only [ne_eq, not_true_eq_false, ↓reduceIte]; rw [htry_state]
  refine ⟨s_after, ck1Key, ⟨newKp, ⟨ckS0, 0#32⟩⟩, htry_rec, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · dsimp only [s_after, s_mid, SessionState.version, TripleRatchet.applyToSessionState,
      SessionState.clearUnacknowledgedPreKeyMessage] at hver ⊢
    exact hver
  · dsimp only [s_after, s_mid, TripleRatchet.applyToSessionState,
      SessionState.clearUnacknowledgedPreKeyMessage]
    exact hloc
  · dsimp only [s_after, s_mid, TripleRatchet.applyToSessionState,
      SessionState.clearUnacknowledgedPreKeyMessage]
    exact hrem

private theorem nat21_verifyMac_mk (ek : PublicKey) (ct content : List (BitVec 8))
    (macKey : BitVec 256) :
    let mac := computeMac realPEParams.C.F nat21IdB nat21IdA macKey content
    let sm : SignalMessage :=
      { messageVersion := currentVersion, senderRatchetKey := ek, counter := 0#32,
        previousCounter := 0#32, ciphertext := ct, pqRatchet := nat35PqMsg,
        addresses := none, serialized := content ++ mac }
    sm.verifyMacWithAddresses realPEParams.C.F
      ((pqxdhSessionParams realPEParams).expectedAddrs .A) nat21IdB nat21IdA macKey = true := by
  dsimp only
  unfold SignalMessage.verifyMacWithAddresses SignalMessage.verifyMac
  have haddr : CryptoGames.LibsignalAead.addressCheckPasses none
      ((pqxdhSessionParams realPEParams).expectedAddrs .A) = true := rfl
  have hmac_len := nat21_mac_len macKey content
  have hsplit : (content ++ computeMac realPEParams.C.F nat21IdB nat21IdA macKey content).take
        ((content ++ computeMac realPEParams.C.F nat21IdB nat21IdA macKey content).length - macLength) =
      content ∧
      (content ++ computeMac realPEParams.C.F nat21IdB nat21IdA macKey content).drop
        ((content ++ computeMac realPEParams.C.F nat21IdB nat21IdA macKey content).length - macLength) =
      computeMac realPEParams.C.F nat21IdB nat21IdA macKey content := by
    dsimp only [macLength]
    rw [List.length_append, hmac_len, Nat.add_sub_cancel]
    exact ⟨List.take_left, List.drop_left⟩
  rw [haddr, hsplit.1, hsplit.2, beq_self_eq_true]; rfl

private theorem nat21_realPE_D : realPEParams.C.D = CryptoGames.AES256.aes256Dec := rfl
private theorem nat21_realPE_E : realPEParams.C.E = CryptoGames.AES256.aes256Enc := rfl

private theorem nat21_dec_ct (ck : BitVec 256) (iv : BitVec 128) :
    aesCbcDecrypt realPEParams.C.D ck iv (aesCbcEncrypt realPEParams.C.E ck iv nat35Plaintext) =
      some nat35Plaintext := by
  rw [nat21_realPE_D, nat21_realPE_E]
  exact CryptoVerification.E2E.aesCbcDecrypt_aesCbcEncrypt' aes256Dec_aes256Enc ck iv nat35Plaintext

private theorem nat21_rootCreateChain_of_ne (C : CryptoGames.LibsignalSession.Crypto)
    (rk : CryptoGames.Ratchet.RootKey) (ek : PublicKey) (sk : PrivateKey)
    (hne : (C.X (clampScalar sk.bytes) ek.bytes).toList ≠ List.replicate 32 0#8) :
    CryptoGames.LibsignalSession.rootCreateChain C rk ek sk =
      .ok ((CryptoGames.Ratchet.rootKdf C.F rk (C.X (clampScalar sk.bytes) ek.bytes).toList).1,
           ⟨(CryptoGames.Ratchet.rootKdf C.F rk (C.X (clampScalar sk.bytes) ek.bytes).toList).2, 0#32⟩) := by
  unfold CryptoGames.LibsignalSession.rootCreateChain CryptoGames.Ratchet.createChain
  rw [ite_eq_right (fun h => absurd h hne)]
  cases CryptoGames.Ratchet.rootKdf C.F rk (C.X (clampScalar sk.bytes) ek.bytes).toList
  rfl

/-- Single-step DH-ratchet receive on any Alice session `s` whose receiver chains do not
contain `nat21Ek k`. Appends `nat21Ek k` (trimming oldest if `length + 1 > 5`) and succeeds
with plaintext `nat35Plaintext`. -/
private theorem nat21_dh_step_ok (s : SessionState Bytes) (sc : SenderChain)
    (pqr' : Bytes) (k : Nat)
    (hver : s.version = currentVersion.zeroExtend 32)
    (hloc : s.localIdentity = nat21IdA)
    (hrem : s.remoteIdentity = some nat21IdB)
    (hsc : s.senderChain = some sc)
    (hmiss : ∀ rc ∈ s.receiverChains, rc.senderRatchetKey ≠ nat21Ek k)
    (hpan : (pqxdhSpqrSession realPEParams).recvPanics s.pqRatchetState nat35PqMsg = false)
    (hspqr : (pqxdhSpqrSession realPEParams).recv s.pqRatchetState nat35PqMsg = .ok (pqr', none)) :
    let (_msgBytes, sm, _, _) := nat21MkWhisper s.rootKey sc.ratchetKey.privateKey k
    ∃ (s' : SessionState Bytes) (ck1Key : BitVec 256) (sc' : SenderChain),
      SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
        ((pqxdhSessionParams realPEParams).expectedAddrs .A)
        sm .whisper 0#256 s = (.ok nat35Plaintext, s') ∧
      s'.version = currentVersion.zeroExtend 32 ∧
      s'.localIdentity = nat21IdA ∧
      s'.remoteIdentity = some nat21IdB ∧
      s'.senderChain = some sc' ∧
      s'.pqRatchetState = pqr' ∧
      s'.receiverChains =
        let appended := s.receiverChains ++
          [{ senderRatchetKey := nat21Ek k
             chainKey := some { key := ck1Key, index := 1#32 }
             messageKeys := [] }]
        appended.drop (appended.length - CryptoGames.LibsignalSession.maxReceiverChains) := by
  dsimp only [nat21MkWhisper]
  let ek := nat21Ek k
  let dh1 := realPEParams.C.X (clampScalar sc.ratchetKey.privateKey.bytes) ek.bytes
  let pair1 := CryptoGames.Ratchet.rootKdf realPEParams.C.F s.rootKey dh1.toList
  let rk1 := pair1.1
  let ck0 : ChainKey := ⟨pair1.2, 0#32⟩
  let mk := (ck0.messageKeys realPEParams.C.F).generateKeys realPEParams.C.F none
  let ct := aesCbcEncrypt realPEParams.C.E mk.cipherKey mk.iv nat35Plaintext
  let proto : ProtoSignalMessage :=
    { ratchetKey := some ek.serialize, counter := some 0#32, previousCounter := some 0#32,
      ciphertext := some ct, pqRatchet := some nat35PqMsg, addresses := none }
  let content := 0x44#8 :: CryptoVerification.LibsignalProtoCodec.protoSignalCodec.encode proto
  let mac := computeMac realPEParams.C.F nat21IdB nat21IdA mk.macKey content
  let msgBytes := content ++ mac
  let sm : SignalMessage :=
    { messageVersion := currentVersion, senderRatchetKey := ek, counter := 0#32,
      previousCounter := 0#32, ciphertext := ct, pqRatchet := nat35PqMsg,
      addresses := none, serialized := msgBytes }
  have hdh1_ne : dh1.toList ≠ List.replicate 32 0#8 := by
    intro h0
    exact realCrypto_x25519_ne_zero sc.ratchetKey.privateKey.bytes (nat21Sk k)
      (List.Vector.eq _ _ h0)
  let newKp : KeyPair := KeyPair.generate realPEParams.C 0#256
  have hdh2_ne : (realPEParams.C.X (clampScalar newKp.privateKey.bytes) ek.bytes).toList ≠
      List.replicate 32 0#8 := by
    intro h0
    exact realCrypto_x25519_ne_zero newKp.privateKey.bytes (nat21Sk k)
      (List.Vector.eq _ _ h0)
  let pair2 := CryptoGames.Ratchet.rootKdf realPEParams.C.F rk1
    (realPEParams.C.X (clampScalar newKp.privateKey.bytes) ek.bytes).toList
  have hcc1 : CryptoGames.LibsignalSession.rootCreateChain realPEParams.C s.rootKey ek
      sc.ratchetKey.privateKey = .ok (rk1, ck0) :=
    nat21_rootCreateChain_of_ne realPEParams.C s.rootKey ek sc.ratchetKey.privateKey hdh1_ne
  have hcc2 : CryptoGames.LibsignalSession.rootCreateChain realPEParams.C rk1 ek
      newKp.privateKey = .ok (pair2.1, ⟨pair2.2, 0#32⟩) :=
    nat21_rootCreateChain_of_ne realPEParams.C rk1 ek newKp.privateKey hdh2_ne
  exact nat21_dh_step_core realPEParams.C (pqxdhSpqrSession realPEParams)
    ((pqxdhSessionParams realPEParams).expectedAddrs .A)
    s sc ek sm rk1 ck0 pair2.1 pair2.2 pqr'
    hver hloc hrem hsc hmiss rfl rfl rfl rfl rfl hcc1 hcc2 hpan hspqr
    (nat21_verifyMac_mk ek ct content mk.macKey)
    (nat21_dec_ct mk.cipherKey mk.iv)

/-! ## 5. Four-Step Reachable Alice State (`nat21GA5` / `nat21StA5`, 5 Receiver Chains) -/

private theorem nat21_step_ghost (g : GhostState Bytes) (sc : SenderChain)
    (pqr' : Bytes) (k : Nat)
    (hparty : g.party = .A)
    (hreach : ReachablePqxdhSession realPEParams natMeA natXA g)
    (hver : g.session.version = currentVersion.zeroExtend 32)
    (hloc : g.session.localIdentity = nat21IdA)
    (hrem : g.session.remoteIdentity = some nat21IdB)
    (hsc : g.session.senderChain = some sc)
    (hmiss : ∀ rc ∈ g.session.receiverChains, rc.senderRatchetKey ≠ nat21Ek k)
    (hpan : (pqxdhSpqrSession realPEParams).recvPanics g.session.pqRatchetState nat35PqMsg = false)
    (hspqr : (pqxdhSpqrSession realPEParams).recv g.session.pqRatchetState nat35PqMsg = .ok (pqr', none)) :
    ∃ (g' : GhostState Bytes) (ck1Key : BitVec 256) (sc' : SenderChain),
      ReachablePqxdhSession realPEParams natMeA natXA g' ∧
      g'.party = .A ∧
      g'.session.version = currentVersion.zeroExtend 32 ∧
      g'.session.localIdentity = nat21IdA ∧
      g'.session.remoteIdentity = some nat21IdB ∧
      g'.session.senderChain = some sc' ∧
      g'.session.pqRatchetState = pqr' ∧
      g'.session.receiverChains =
        let appended := g.session.receiverChains ++
          [{ senderRatchetKey := nat21Ek k
             chainKey := some { key := ck1Key, index := 1#32 }
             messageKeys := [] }]
        appended.drop (appended.length - CryptoGames.LibsignalSession.maxReceiverChains) := by
  let tup := nat21MkWhisper g.session.rootKey sc.ratchetKey.privateKey k
  have hprops := nat21MkWhisper_props g.session.rootKey sc.ratchetKey.privateKey k
  obtain ⟨_, _, htf⟩ := hprops
  obtain ⟨s', ck1Key, sc', htry, hv', hl', hrm', hs', hpq', hrc'⟩ :=
    nat21_dh_step_ok g.session sc pqr' k hver hloc hrem hsc hmiss hpan hspqr
  have hrec : ∃ g' r, (pqxdhSessionParams realPEParams).receive g tup.1 0#256 = some (g', r) ∧
      g'.party = g.party ∧ g'.session = s' := by
    unfold CryptoGames.LibsignalSession.Params.receive
    dsimp only [tup]
    change ∃ g' r, (match SignalMessage.tryFrom CryptoVerification.LibsignalProtoCodec.protoSignalCodec
        (nat21MkWhisper g.session.rootKey sc.ratchetKey.privateKey k).1 with
        | .error _ => none | .ok msg => _) = some (g', r) ∧ _
    dsimp only [nat21MkWhisper] at htf ⊢
    rw [htf]; dsimp only
    rw [show (pqxdhSessionParams realPEParams).C = realPEParams.C from rfl,
        show (pqxdhSessionParams realPEParams).spqr = pqxdhSpqrSession realPEParams from rfl,
        hparty, htry]
    exact ⟨_, _, rfl, rfl, rfl⟩
  obtain ⟨g', r, hrec_eq, hgp, hgs⟩ := hrec
  have hreachFor := reachablePqxdhSessionFor_partyAddress_iff.mpr hreach
  have hle_enc := reachPqFor_encodeRecord_le_1209331_of_eq hreachFor rfl
  have hlen_lt : (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => natXA) g).length < 2 ^ 31 := by
    omega
  refine ⟨g', ck1Key, sc', ReachablePqxdhSession.recv hreach hlen_lt hrec_eq,
    hgp.trans hparty, hgs ▸ hv', hgs ▸ hl', hgs ▸ hrm', hgs ▸ hs', hgs ▸ hpq', hgs ▸ hrc'⟩

theorem nat21_build_5chains :
    ∃ (g5 : GhostState Bytes) (ck0 ck1 ck2 ck3 ck4 : BitVec 256) (sc5 : SenderChain)
      (pqr1 : Bytes),
      ReachablePqxdhSession realPEParams natMeA natXA g5 ∧
      g5.party = .A ∧
      g5.session.version = currentVersion.zeroExtend 32 ∧
      g5.session.localIdentity = nat21IdA ∧
      g5.session.remoteIdentity = some nat21IdB ∧
      g5.session.senderChain = some sc5 ∧
      g5.session.pqRatchetState = pqr1 ∧
      (pqxdhSpqrSession realPEParams).recvPanics pqr1 nat35PqMsg = false ∧
      (pqxdhSpqrSession realPEParams).recv pqr1 nat35PqMsg = .ok (pqr1, none) ∧
      g5.session.receiverChains =
        [{ senderRatchetKey := ⟨natBundleB.spkPub⟩, chainKey := some ⟨ck0, 0#32⟩, messageKeys := [] },
         { senderRatchetKey := nat21Ek nat21Idx1, chainKey := some ⟨ck1, 1#32⟩, messageKeys := [] },
         { senderRatchetKey := nat21Ek nat21Idx2, chainKey := some ⟨ck2, 1#32⟩, messageKeys := [] },
         { senderRatchetKey := nat21Ek nat21Idx3, chainKey := some ⟨ck3, 1#32⟩, messageKeys := [] },
         { senderRatchetKey := nat21Ek nat21Idx4, chainKey := some ⟨ck4, 1#32⟩, messageKeys := [] }] := by
  obtain ⟨hi1, h12, h23, h34, h45, hi5, hspk1, hspk2, hspk3, hspk4, _⟩ := nat21Idx_spec
  obtain ⟨pA, ck0, pqr0, ephA, hinit, hparty0, _, hsess0⟩ := nat_init_spec
  have hreach0 : ReachablePqxdhSession realPEParams natMeA natXA natGA :=
    ReachablePqxdhSession.initiate _ .A natMeA natBundleB _ natXA natGA hinit
  obtain ⟨pqr1, hpan0, hspqr0, hpan1, hspqr1⟩ := nat21_spqr_step1_and_fixed pqr0
  have hrc0_len : ¬ (CryptoGames.LibsignalSession.maxReceiverChains = 0) := by decide
  have hver0 : natGA.session.version = currentVersion.zeroExtend 32 := by
    rw [hsess0]
    dsimp only [SessionState.version, SessionState.new, SessionState.addReceiverChain,
      SessionState.setSenderChain, SessionState.setUnacknowledgedPreKeyMessage]
    change (if BitVec.ofNat 32 currentVersion.toNat = 0 then 2 else BitVec.ofNat 32 currentVersion.toNat) =
      currentVersion.zeroExtend 32
    decide
  have hloc0 : natGA.session.localIdentity = nat21IdA := by rw [hsess0]; rfl
  have hrem0 : natGA.session.remoteIdentity = some nat21IdB := by rw [hsess0]; rfl
  have hsc0 : natGA.session.senderChain = some ⟨ephA, ⟨pA.2, 0#32⟩⟩ := by rw [hsess0]; rfl
  have hpq0 : natGA.session.pqRatchetState = (pqxdhSpqrSession realPEParams).init .a2b pqr0 := by
    rw [hsess0]; rfl
  have hrcs0 : natGA.session.receiverChains =
      [{ senderRatchetKey := ⟨natBundleB.spkPub⟩, chainKey := some ⟨ck0, 0#32⟩, messageKeys := [] }] := by
    rw [hsess0]
    simp [SessionState.new, SessionState.addReceiverChain, SessionState.setSenderChain,
      SessionState.setUnacknowledgedPreKeyMessage, hrc0_len]
  -- Step 1: add `nat21Ek nat21Idx1` → 2 chains
  obtain ⟨g1, ck1, sc1, hr1, hp1, hv1, hl1, hrm1, hsc1, hpq1, hrcs1⟩ :=
    nat21_step_ghost natGA ⟨ephA, ⟨pA.2, 0#32⟩⟩ pqr1 nat21Idx1 hparty0 hreach0 hver0 hloc0 hrem0 hsc0
      (by rw [hrcs0]; intro rc h; simp only [List.mem_singleton] at h; subst h; exact hspk1)
      (by rw [hpq0]; exact hpan0) (by rw [hpq0]; exact hspqr0)
  rw [hrcs0] at hrcs1
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil,
    CryptoGames.LibsignalSession.maxReceiverChains, Nat.reduceAdd, Nat.reduceSub, List.drop_zero] at hrcs1
  -- Step 2: add `nat21Ek nat21Idx2` → 3 chains
  obtain ⟨g2, ck2, sc2, hr2, hp2, hv2, hl2, hrm2, hsc2, hpq2, hrcs2⟩ :=
    nat21_step_ghost g1 sc1 pqr1 nat21Idx2 hp1 hr1 hv1 hl1 hrm1 hsc1
      (by rw [hrcs1]; intro rc h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · exact hspk2
          · exact nat21Ek_ne (by omega) (by omega) (by omega))
      (by rw [hpq1]; exact hpan1) (by rw [hpq1]; exact hspqr1)
  rw [hrcs1] at hrcs2
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil,
    CryptoGames.LibsignalSession.maxReceiverChains, Nat.reduceAdd, Nat.reduceSub, List.drop_zero] at hrcs2
  -- Step 3: add `nat21Ek nat21Idx3` → 4 chains
  obtain ⟨g3, ck3, sc3, hr3, hp3, hv3, hl3, hrm3, hsc3, hpq3, hrcs3⟩ :=
    nat21_step_ghost g2 sc2 pqr1 nat21Idx3 hp2 hr2 hv2 hl2 hrm2 hsc2
      (by rw [hrcs2]; intro rc h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl
          · exact hspk3
          · exact nat21Ek_ne (by omega) (by omega) (by omega)
          · exact nat21Ek_ne (by omega) (by omega) (by omega))
      (by rw [hpq2]; exact hpan1) (by rw [hpq2]; exact hspqr1)
  rw [hrcs2] at hrcs3
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil,
    CryptoGames.LibsignalSession.maxReceiverChains, Nat.reduceAdd, Nat.reduceSub, List.drop_zero] at hrcs3
  -- Step 4: add `nat21Ek nat21Idx4` → 5 chains
  obtain ⟨g4, ck4, sc4, hr4, hp4, hv4, hl4, hrm4, hsc4, hpq4, hrcs4⟩ :=
    nat21_step_ghost g3 sc3 pqr1 nat21Idx4 hp3 hr3 hv3 hl3 hrm3 hsc3
      (by rw [hrcs3]; intro rc h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl
          · exact hspk4
          · exact nat21Ek_ne (by omega) (by omega) (by omega)
          · exact nat21Ek_ne (by omega) (by omega) (by omega)
          · exact nat21Ek_ne (by omega) (by omega) (by omega))
      (by rw [hpq3]; exact hpan1) (by rw [hpq3]; exact hspqr1)
  rw [hrcs3] at hrcs4
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil,
    CryptoGames.LibsignalSession.maxReceiverChains, Nat.reduceAdd, Nat.reduceSub, List.drop_zero] at hrcs4
  exact ⟨g4, ck0, ck1, ck2, ck3, ck4, sc4, pqr1, hr4, hp4, hv4, hl4, hrm4, hsc4, hpq4,
    hpan1, hspqr1, hrcs4⟩

/-- Reachable Alice ghost state with 5 distinct receiver chains `[ek0, ek1, ek2, ek3, ek4]`. -/
@[expose] noncomputable def nat21GA5 : GhostState Bytes :=
  Classical.choose nat21_build_5chains

/-- Sender chain of `nat21GA5`. -/
@[expose] noncomputable def nat21Sc5 : SenderChain :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec nat21_build_5chains))))))

theorem nat21GA5_spec :
    ∃ (ck0 ck1 ck2 ck3 ck4 : BitVec 256) (pqr1 : Bytes),
      ReachablePqxdhSession realPEParams natMeA natXA nat21GA5 ∧
      nat21GA5.party = .A ∧
      nat21GA5.session.version = currentVersion.zeroExtend 32 ∧
      nat21GA5.session.localIdentity = nat21IdA ∧
      nat21GA5.session.remoteIdentity = some nat21IdB ∧
      nat21GA5.session.senderChain = some nat21Sc5 ∧
      nat21GA5.session.pqRatchetState = pqr1 ∧
      (pqxdhSpqrSession realPEParams).recvPanics pqr1 nat35PqMsg = false ∧
      (pqxdhSpqrSession realPEParams).recv pqr1 nat35PqMsg = .ok (pqr1, none) ∧
      nat21GA5.session.receiverChains =
        [{ senderRatchetKey := ⟨natBundleB.spkPub⟩, chainKey := some ⟨ck0, 0#32⟩, messageKeys := [] },
         { senderRatchetKey := nat21Ek nat21Idx1, chainKey := some ⟨ck1, 1#32⟩, messageKeys := [] },
         { senderRatchetKey := nat21Ek nat21Idx2, chainKey := some ⟨ck2, 1#32⟩, messageKeys := [] },
         { senderRatchetKey := nat21Ek nat21Idx3, chainKey := some ⟨ck3, 1#32⟩, messageKeys := [] },
         { senderRatchetKey := nat21Ek nat21Idx4, chainKey := some ⟨ck4, 1#32⟩, messageKeys := [] }] := by
  have h1 := Classical.choose_spec nat21_build_5chains
  have h2 := Classical.choose_spec h1
  have h3 := Classical.choose_spec h2
  have h4 := Classical.choose_spec h3
  have h5 := Classical.choose_spec h4
  have h6 := Classical.choose_spec h5
  have h7 := Classical.choose_spec h6
  obtain ⟨pqr1, rest⟩ := h7
  exact ⟨Classical.choose h1, Classical.choose h2, Classical.choose h3,
    Classical.choose h4, Classical.choose h5, pqr1, rest⟩

theorem nat21_reach : ReachablePqxdhSession realPEParams natMeA natXA nat21GA5 := by
  obtain ⟨_, _, _, _, _, _, hr, _⟩ := nat21GA5_spec
  exact hr

/-- Alice's reachable 5-chain `PqParty` state for `Natural/Bug21`. -/
@[expose] noncomputable def nat21StA5 : PqParty :=
  { natStA1 with session := some (natXA, nat21GA5) }

/-- `nat21StA5` lies in `PqxdhPartyInSpecDomain realPEParams`. -/
theorem nat21_stA5_in_domain : PqxdhPartyInSpecDomain realPEParams nat21StA5 := by
  obtain ⟨_, hfiles1, hn1, hn2, hn3, hn4⟩ := nat_stA1_in_domain
  obtain ⟨_, _, _, _, _, _, _, hparty, _⟩ := nat21GA5_spec
  have hreachFor := reachablePqxdhSessionFor_partyAddress_iff.mpr nat21_reach
  have hle := reachPqFor_encodeRecord_le_1209331_of_eq hreachFor rfl
  refine ⟨?_, ?_, hn1, hn2, hn3, hn4⟩
  · intro x g hEq
    dsimp only [nat21StA5] at hEq
    injection hEq with hpair
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    refine ⟨⟨nat21GA5, nat21_reach, rfl, rfl⟩, hparty, ?_⟩
    omega
  · intro f hf
    simp only [encodeDir, nat21StA5, natStA1, List.map_nil, List.flatten_nil, List.append_nil,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with ((rfl | rfl | rfl) | rfl) | rfl
    · exact hfiles1 _ (by simp only [encodeDir, natStA1, List.map_nil, List.flatten_nil,
        List.append_nil, List.mem_append, List.mem_cons]; tauto)
    · exact hfiles1 _ (by simp only [encodeDir, natStA1, List.map_nil, List.flatten_nil,
        List.append_nil, List.mem_append, List.mem_cons]; tauto)
    · exact hfiles1 _ (by simp only [encodeDir, natStA1, List.map_nil, List.flatten_nil,
        List.append_nil, List.mem_append, List.mem_cons]; tauto)
    · exact hfiles1 _ (by simp only [encodeDir, natStA1, List.map_nil, List.flatten_nil,
        List.append_nil, List.mem_append, List.mem_cons]; tauto)
    · dsimp only
      have hcap : CryptoVerification.SignalSession.fileCapBytes = 2097152 := rfl
      rw [hcap]
      exact ⟨by omega, fun _ => by omega⟩

/-! ## 6. Sixth Whisper Message (`nat21Msg6`, `nat21Ek 5`) & Clean-Model Separation -/

/-- Concrete 6th whisper `SignalMessage` wire bytes (fresh `nat21Ek nat21Idx5`, `counter = 0#32`). -/
@[expose] noncomputable def nat21Msg6 : List (BitVec 8) :=
  (nat21MkWhisper nat21GA5.session.rootKey nat21Sc5.ratchetKey.privateKey nat21Idx5).1

/-- Parsed `SignalMessage` corresponding to `nat21Msg6`. -/
@[expose] noncomputable def nat21InnerSm6 : SignalMessage :=
  (nat21MkWhisper nat21GA5.session.rootKey nat21Sc5.ratchetKey.privateKey nat21Idx5).2.1

/-- Concrete `recv` CLI input for `Natural/Bug21` (`2 || nat21Msg6`, coins `0`). -/
@[expose] noncomputable def nat21RecvInp : Inputs :=
  pqRecvInputs realPEParams nat21StA5 (wireWhisper :: nat21Msg6) 0#256

theorem nat21Msg6_len : 9 ≤ nat21Msg6.length ∧ nat21Msg6.length ≤ 300 := by
  have h := nat21MkWhisper_props nat21GA5.session.rootKey nat21Sc5.ratchetKey.privateKey nat21Idx5
  exact ⟨h.1, h.2.1⟩

theorem nat21Msg6_lt_pow32 : nat21Msg6.length < 2 ^ 32 := by
  have := nat21Msg6_len.2; omega

theorem nat21Msg6_le_stdinCap : (wireWhisper :: nat21Msg6).length ≤ stdinCapBytes := by
  have := nat21Msg6_len.2
  have hcap : stdinCapBytes = 1048576 := rfl
  simp only [List.length_cons]; omega

theorem nat21Msg6_tryFrom_ok :
    SignalMessage.tryFrom CryptoVerification.LibsignalProtoCodec.protoSignalCodec nat21Msg6 =
      .ok nat21InnerSm6 :=
  (nat21MkWhisper_props nat21GA5.session.rootKey nat21Sc5.ratchetKey.privateKey nat21Idx5).2.2

theorem nat21_ek5_not_in_chains :
    ∀ rc ∈ nat21GA5.session.receiverChains, rc.senderRatchetKey ≠ nat21InnerSm6.senderRatchetKey := by
  obtain ⟨hi1, h12, h23, h34, h45, hi5, _, _, _, _, hspk5⟩ := nat21Idx_spec
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrcs⟩ := nat21GA5_spec
  rw [hrcs]
  intro rc hmem
  change rc.senderRatchetKey ≠ nat21Ek nat21Idx5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact hspk5
  · exact nat21Ek_ne (by omega) (by omega) (by omega)
  · exact nat21Ek_ne (by omega) (by omega) (by omega)
  · exact nat21Ek_ne (by omega) (by omega) (by omega)
  · exact nat21Ek_ne (by omega) (by omega) (by omega)

/-- Under clean libsignal, `pqRecvWhisperModel realPEParams nat21StA5 nat21Msg6 0#256` does not
abort (`pqxdhExpectedOutcome ... ≠ Outcome.aborted`). -/
theorem nat21_expected_ne_aborted :
    Outcome.aborted ≠ pqxdhExpectedOutcome realPEParams nat21RecvInp
      (pqRecvWhisperModel realPEParams nat21StA5 nat21Msg6 0#256) := by
  obtain ⟨_, _, _, _, _, pqr1, _, hparty, hver, hloc, hrem, hsc, hpq, hpan, hspqr, _⟩ :=
    nat21GA5_spec
  obtain ⟨s6, _, _, htry, _, _, _, _, _, _⟩ :=
    nat21_dh_step_ok nat21GA5.session nat21Sc5 pqr1 nat21Idx5 hver hloc hrem hsc
      nat21_ek5_not_in_chains (by rw [hpq]; exact hpan) (by rw [hpq]; exact hspqr)
  have hmod : ∃ oOpt, pqRecvWhisperModel realPEParams nat21StA5 nat21Msg6 0#256 = some oOpt := by
    unfold pqRecvWhisperModel
    dsimp only [nat21StA5]
    rw [nat21Msg6_tryFrom_ok]
    unfold CryptoVerification.SignalSession.pqxdhSessionDecryptModel
    dsimp only [nat21InnerSm6, nat21MkWhisper] at htry ⊢
    rw [hparty, htry]
    dsimp only
    cases s6.remoteIdentity with
    | none => exact ⟨none, rfl⟩
    | some k =>
      dsimp only
      let p5 : PqParty :=
        { party := natStA1.party, me := natStA1.me, peerId := natStA1.peerId,
          session := some (natXA, nat21GA5), signed := natStA1.signed, oneTime := natStA1.oneTime,
          kyberOneTime := natStA1.kyberOneTime, kyberLastResort := natStA1.kyberLastResort }
      cases p5.trusts k <;> exact ⟨_, rfl⟩
  obtain ⟨oOpt, ho⟩ := hmod
  rw [ho]
  cases oOpt with
  | none => intro h; cases h
  | some p => intro h; cases h

end BugInjection.Proofs.Computational.NatTail.Bug21Witness
