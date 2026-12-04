/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftStep
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSim
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Trunc
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.EquationalTheory.Concat
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import DyLeanLemmas.DY.EquationalTheory.Literal
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation

/-!
# Clean-Prefix `+Δ` Shift Safety, MAC Shapes, and Step Extractors (`ShiftLiftSafe`)

Provides the self-contained term/trace safety infrastructure needed by `ShiftLiftExplain` and
`ShiftLiftNoCol`:

1. `MacLenOk`, `mapRandIdx_length_of_macLenOk`, `parseTrSignalMsg_mac_length`,
   `shiftTerm_parseTrSignalMsg_of_macLenOk`, `spqrHeadedKg_shiftTerm`, `assumedInjectiveKg_shiftTerm`;
2. Interpretation- and ghost-independent `StrictShiftSafe`, automatic trace invariant
   `TraceShiftSafe` (setup + single-step preservation for all clean shiftable steps), and
   `StepsNetSafe`;
3. Step-level extractors for MAC shapes (`messageEncrypt_lastSent_macLenOk`,
   `bobStart_ok_extract`, `messageDecrypt_ok_macLenOk`, `messageDecryptSkipped_ok_macLenOk`) and
   `bobDoneBaseKeys` preservation (`bobDoneBaseKeys_eq_of_ne_bobStart`, `bobDoneBaseKeys_setupTrace`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 400000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace ExecTraceTypes Participant ReachabilityConfig Trace Traceful)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH
  (BobKeyHandles BundleHandles HandshakeKeys KeyKind PQXDHEvent PQXDHState PreKeyMsgHandles
   agree aliceAgreement bobAgreement encodeEC encodeKEM lookupIdentity pqxdhIkm pqxdhKdf
   serializedIk)
open DY.Libsignal.TripleRatchet
  (DRState KeyDir PendingDecrypt RecvChain SessionInfo TREvent TRSignalMsg TRState
   chainKeyAt computeMac consumeMessageKey createChain decryptInMemory dhRatchetStep
   ensureReceiverChain findRecvChain hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac initAliceState
   initBobState kdfCk lit litByte logMessageKeyAndStore logSkippedKeys messageVersion
   parseTrSignalMsg pushRecvChain receiveSignalMsg recvHalfStep setRecvChain trHonestWireMsg
   trMsgKeys verifyMacAndDecrypt)
open DY.Libsignal.Composed (ComposedEvent)
open DY.Libsignal.Composed.Refinement
  (Ghost ProtocolSetup Step assumedInjective bobDoneBaseKeys lastSent litOf newIndices randTerm
   setupTrace spqrHeaded stepIn)
open DY.Libsignal.Composed.Refinement.Keygen (KeygenSetup assumedInjectiveKg spqrHeadedKg)
open Symbolic.Swarm.COMPOSED.CompPresPQXDH (at?_append_cases at?_append_eq at?_append_of_lt)
open Symbolic.Swarm.CREF.TR (EvE NetE RndE StE setupTr4 setupTr5)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (baseLen setupTrace_eq_explicit)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (ShiftSafe mapRandIdx mapRandIdx_assumedInjectiveKg mapRandIdx_concat mapRandIdx_dhPk
   mapRandIdx_kdf mapRandIdx_kemEncap mapRandIdx_kemPk mapRandIdx_kemRej mapRandIdx_kemSS
   mapRandIdx_literalToBytes mapRandIdx_randTerm mapRandIdx_spqrHeadedKg mapRandIdx_sym
   mapRandIdx_trWire mapRandIdx_trunc shiftIdx shiftTRSignalMsg shiftTerm
   shiftTerm_parseTrSignalMsg_of_mac_length8 shiftSafe_concat shiftSafe_dh shiftSafe_dhPk
   shiftSafe_kdf shiftSafe_kemEncap shiftSafe_kemPk shiftSafe_kemRej shiftSafe_kemSS
   shiftSafe_lit shiftSafe_randTerm shiftSafe_sign shiftSafe_spqrChainKey shiftSafe_spqrInit
   shiftSafe_spqrRecvKey shiftSafe_spqrRecvSt shiftSafe_spqrSendKey shiftSafe_spqrSendMsg
   shiftSafe_spqrSendSt shiftSafe_sym shiftSafe_trWire shiftSafe_trunc shiftSafe_var shiftSafe_vk)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftStep (IsShiftableStep)

/-! ## 1. `MacLenOk`, `parseTrSignalMsg`, `spqrHeadedKg`, and `assumedInjectiveKg` -/

/-- Structural sub-algebra of `DY.Bytes` whose symbolic `Bytes.length` is provably preserved by
`mapRandIdx f` without unfolding opaque `Spqr`/`X25519` length definitions. Includes every
`computeMac`, `trunc8`, `kdfExtract`, `litOf`, `randTerm`, `symEnc`, `kem*`, `trWireMsg`, and
concatenation thereof. -/
inductive MacLenOk : DY.Bytes → Prop where
  | rand (ts sz : Nat) : MacLenOk (randTerm ts sz)
  | lit (b : ByteArray) : MacLenOk (DY.Literal.literalToBytes b)
  | concat {a b : DY.Bytes} : MacLenOk a → MacLenOk b → MacLenOk (DY.Concat.concat a b)
  | kdf (a b : DY.Bytes) : MacLenOk (DY.KdfExtract.kdfExtract a b)
  | sym {k i m : DY.Bytes} : MacLenOk m → MacLenOk (DY.SymEnc.symEnc k i m)
  | trunc {a : DY.Bytes} : MacLenOk a → MacLenOk (DY.Trunc.trunc8 a)
  | kemPk (s : DY.Bytes) : MacLenOk (DY.PQKem.kemPk s)
  | kemEncap (pk e : DY.Bytes) : MacLenOk (DY.PQKem.kemEncap pk e).1
  | kemSS (pk e : DY.Bytes) : MacLenOk (DY.PQKem.kemEncap pk e).2
  | kemRej (sk c : DY.Bytes) : MacLenOk (DY.PQKem.kemRejKey sk c)
  | trWire (v : UInt8) (rk : DY.Bytes) (c pc : UInt32) (ct pq : DY.Bytes)
      (ev : DY.TrWire.EncodingVariation) :
      MacLenOk rk → MacLenOk ct → MacLenOk pq →
      MacLenOk (DY.TrWire.trWireMsg v rk c pc ct pq ev)

theorem macLenOk_computeMac (mk sIk rIk w : DY.Bytes) :
    MacLenOk (computeMac mk sIk rIk w) :=
  MacLenOk.trunc (MacLenOk.kdf _ _)

theorem macLenOk_litOf (bs : HwBytes) : MacLenOk (litOf bs) :=
  MacLenOk.lit _

theorem macLenOk_trunc_kdf (a b : DY.Bytes) :
    MacLenOk (DY.Trunc.trunc8 (DY.KdfExtract.kdfExtract a b)) :=
  MacLenOk.trunc (MacLenOk.kdf a b)

section LengthHelpers
unseal DY.Bytes

private theorem length_randTerm_eq (ts sz : Nat) : (randTerm ts sz).length = sz := by
  have h : DY.Bytes.length (({ timestamp := ts, size := sz } : DY.Random.Random DY.Bytes).pack) = sz := by
    rw [DY.Bytes.length.eq]
    exact DY.Random.Random.length_eq_1 ts sz _
  exact h

private theorem length_kdfExtract_eq (a b : DY.Bytes) :
    (DY.KdfExtract.kdfExtract a b).length = 32 := by
  have h : DY.Bytes.length (({ salt := a, ikm := b } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack) = 32 := by
    rw [DY.Bytes.length.eq]
    exact DY.KdfExtract.KdfExtract.SubF.length_eq_1 { salt := a, ikm := b } _
  exact h

end LengthHelpers

private theorem length_symEnc_eq (k i m : DY.Bytes) :
    (DY.SymEnc.symEnc k i m).length = 16 * (m.length / 16 + 1) := by
  simp only [DY.SymEnc.symEnc]
  grind [DY.SymEnc.Enc.SubF.length]

private theorem length_kemPk_eq (s : DY.Bytes) : (DY.PQKem.kemPk s).length = 1568 := by
  simp only [DY.PQKem.kemPk]
  grind [DY.PQKem.Pk.SubF.length]

private theorem length_kemEncap_eq (pk e : DY.Bytes) :
    (DY.PQKem.kemEncap pk e).1.length = 1568 := by
  simp only [DY.PQKem.kemEncap]
  grind [DY.PQKem.Encap.SubF.length]

private theorem length_kemSS_eq (pk e : DY.Bytes) :
    (DY.PQKem.kemEncap pk e).2.length = 32 := by
  simp only [DY.PQKem.kemEncap]
  grind [DY.PQKem.SharedSecret.SubF.length]

private theorem length_kemRej_eq (sk c : DY.Bytes) :
    (DY.PQKem.kemRejKey sk c).length = 32 := by
  simp only [DY.PQKem.kemRejKey]
  grind [DY.PQKem.RejKey.SubF.length]

private theorem length_trWireMsg_eq (v : UInt8) (rk : DY.Bytes) (c pc : UInt32)
    (ct pq : DY.Bytes) (ev : DY.TrWire.EncodingVariation) :
    (DY.TrWire.trWireMsg v rk c pc ct pq ev).length =
      1 + rk.length + 4 + 4 + ct.length + pq.length := by
  simp only [DY.TrWire.trWireMsg]
  grind [DY.TrWire.TrWireMsg.SubF.length]

theorem mapRandIdx_length_of_macLenOk (f : Nat → Nat) {u : DY.Bytes} (hu : MacLenOk u) :
    (mapRandIdx f u).length = u.length := by
  induction hu with
  | rand ts sz => rw [mapRandIdx_randTerm, length_randTerm_eq, length_randTerm_eq]
  | lit b => rw [mapRandIdx_literalToBytes]
  | concat _ _ ih1 ih2 =>
    rw [mapRandIdx_concat, DY.Concat.length_concat, DY.Concat.length_concat, ih1, ih2]
  | kdf a b => rw [mapRandIdx_kdf, length_kdfExtract_eq, length_kdfExtract_eq]
  | sym _ ih => rw [mapRandIdx_sym, length_symEnc_eq, length_symEnc_eq, ih]
  | trunc _ ih => rw [mapRandIdx_trunc, DY.Trunc.length_trunc8, DY.Trunc.length_trunc8, ih]
  | kemPk s => rw [mapRandIdx_kemPk, length_kemPk_eq, length_kemPk_eq]
  | kemEncap pk e =>
    have h1 : mapRandIdx f (DY.PQKem.kemEncap pk e).1 =
        (DY.PQKem.kemEncap (mapRandIdx f pk) (mapRandIdx f e)).1 :=
      mapRandIdx_kemEncap f { pk, entropy := e }
    rw [h1, length_kemEncap_eq, length_kemEncap_eq]
  | kemSS pk e =>
    have h1 : mapRandIdx f (DY.PQKem.kemEncap pk e).2 =
        (DY.PQKem.kemEncap (mapRandIdx f pk) (mapRandIdx f e)).2 :=
      mapRandIdx_kemSS f { pk, entropy := e }
    rw [h1, length_kemSS_eq, length_kemSS_eq]
  | kemRej sk c =>
    have h1 : mapRandIdx f (DY.PQKem.kemRejKey sk c) =
        DY.PQKem.kemRejKey (mapRandIdx f sk) (mapRandIdx f c) :=
      mapRandIdx_kemRej f { sk, cipher := c }
    rw [h1, length_kemRej_eq, length_kemRej_eq]
  | trWire v rk c pc ct pq ev _ _ _ ih1 ih2 ih3 =>
    have h1 : mapRandIdx f (DY.TrWire.trWireMsg v rk c pc ct pq ev) =
        DY.TrWire.trWireMsg v (mapRandIdx f rk) c pc (mapRandIdx f ct) (mapRandIdx f pq) ev :=
      mapRandIdx_trWire f
        { version := v, senderRatchetKey := rk, counter := c,
          previousCounter := pc, ciphertext := ct, pqRatchet := pq, encodingVariation := ev }
    rw [h1, length_trWireMsg_eq, length_trWireMsg_eq, ih1, ih2, ih3]

theorem parseTrSignalMsg_mac_length {t : DY.Bytes} {msg : TRSignalMsg}
    (hp : parseTrSignalMsg t = some msg) :
    msg.mac.length = 8 := by
  unfold parseTrSignalMsg at hp
  rcases hsp : DY.Concat.split t (t.length - DY.Trunc.trunc8Length) with _ | ⟨wire, mac⟩
  · rw [hsp] at hp; cases hp
  · rw [hsp] at hp; dsimp only [Bind.bind, Option.bind] at hp
    rcases hwf : DY.TrWire.trWireMsgFields? wire with _ | x
    · rw [hwf] at hp; cases hp
    · rw [hwf] at hp; dsimp only [Pure.pure] at hp
      injection hp with hmsg; subst hmsg
      have ⟨hlen, hsum⟩ := DY.Concat.length_split t (t.length - DY.Trunc.trunc8Length) wire mac hsp
      have hwire_eq : wire = DY.TrWire.trWireMsg x.version x.senderRatchetKey x.counter
          x.previousCounter x.ciphertext x.pqRatchet x.encodingVariation :=
        DY.TrWire.trWireMsg_of_fields? hwf
      have hwire_len : 9 ≤ wire.length := by
        rw [hwire_eq, length_trWireMsg_eq]; omega
      have htr8 : DY.Trunc.trunc8Length = 8 := rfl
      rw [htr8] at hlen hsum
      dsimp only
      omega

theorem shiftTerm_parseTrSignalMsg_of_macLenOk (L₀ Δ : Nat) {t : DY.Bytes} {msg : TRSignalMsg}
    (hp : parseTrSignalMsg t = some msg) (hm : MacLenOk msg.mac) :
    parseTrSignalMsg (shiftTerm L₀ Δ t) = some (shiftTRSignalMsg L₀ Δ msg) :=
  shiftTerm_parseTrSignalMsg_of_mac_length8 L₀ Δ hp
    ((mapRandIdx_length_of_macLenOk (shiftIdx L₀ Δ) hm).trans (parseTrSignalMsg_mac_length hp))

theorem spqrHeadedKg_shiftTerm (L₀ Δ : Nat) (t : DY.Bytes) :
    spqrHeadedKg (shiftTerm L₀ Δ t) = spqrHeaded t :=
  mapRandIdx_spqrHeadedKg (shiftIdx L₀ Δ) t

theorem assumedInjectiveKg_shiftTerm (L₀ Δ : Nat) (t : DY.Bytes) :
    assumedInjectiveKg (shiftTerm L₀ Δ t) = assumedInjective t :=
  mapRandIdx_assumedInjectiveKg (shiftIdx L₀ Δ) t

/-! ## 2. Zero-Burden `StrictShiftSafe` and Automatic `TraceShiftSafe` -/

/-- Interpretation- and ghost-independent shift safety: holds whenever `randTerm 11/16/17 64`
appear only in canonical `kemPk`/`kemRejKey`/`sign` positions and no other `kemPk`/`kemRejKey`
or `sign` nonce can collide with `fillFresh 11/16/17 64`. -/
@[expose] def StrictShiftSafe (t : DY.Bytes) : Prop :=
  ∀ (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost),
    ShiftSafe interp ks g0 t

theorem strictShiftSafe_to_shiftSafe {t : DY.Bytes} (h : StrictShiftSafe t)
    (interp : ExternInterpretation) (ks : KeygenSetup) (g0 : Ghost) :
    ShiftSafe interp ks g0 t :=
  h interp ks g0

theorem strictShiftSafe_randTerm {ts sz : Nat}
    (h : sz = 0 ∨ ¬ ((ts = 11 ∨ ts = 16 ∨ ts = 17) ∧ sz = 64)) :
    StrictShiftSafe (randTerm ts sz) :=
  fun interp ks g0 => (shiftSafe_randTerm interp ks g0 ts sz).mpr h

theorem strictShiftSafe_randTerm_of_ge18 {ts sz : Nat} (hge : 18 ≤ ts) :
    StrictShiftSafe (randTerm ts sz) :=
  strictShiftSafe_randTerm (Or.inr (by omega))

theorem strictShiftSafe_lit (b : ByteArray) : StrictShiftSafe (DY.Literal.literalToBytes b) :=
  fun interp ks g0 => shiftSafe_lit interp ks g0 b

theorem strictShiftSafe_litOf (bs : HwBytes) : StrictShiftSafe (litOf bs) :=
  strictShiftSafe_lit _

theorem strictShiftSafe_concat {l r : DY.Bytes} :
    StrictShiftSafe (DY.Concat.concat l r) ↔ StrictShiftSafe l ∧ StrictShiftSafe r := by
  constructor
  · intro h
    exact ⟨fun i ks g => ((shiftSafe_concat i ks g).mp (h i ks g)).1,
           fun i ks g => ((shiftSafe_concat i ks g).mp (h i ks g)).2⟩
  · intro ⟨hl, hr⟩ i ks g
    exact (shiftSafe_concat i ks g).mpr ⟨hl i ks g, hr i ks g⟩

theorem strictShiftSafe_dhPk {s : DY.Bytes} :
    StrictShiftSafe (DY.DiffieHellman.dhPk s) ↔ StrictShiftSafe s := by
  constructor
  · intro h i ks g; exact (shiftSafe_dhPk i ks g).mp (h i ks g)
  · intro h i ks g; exact (shiftSafe_dhPk i ks g).mpr (h i ks g)

theorem strictShiftSafe_dh {a b : DY.Bytes} (ha : StrictShiftSafe a) (hb : StrictShiftSafe b) :
    StrictShiftSafe (DY.DiffieHellman.dh a b) :=
  fun i ks g => shiftSafe_dh i ks g (ha i ks g) (hb i ks g)

theorem strictShiftSafe_kdf {a b : DY.Bytes} :
    StrictShiftSafe (DY.KdfExtract.kdfExtract a b) ↔ StrictShiftSafe a ∧ StrictShiftSafe b := by
  constructor
  · intro h
    exact ⟨fun i ks g => ((shiftSafe_kdf i ks g).mp (h i ks g)).1,
           fun i ks g => ((shiftSafe_kdf i ks g).mp (h i ks g)).2⟩
  · intro ⟨ha, hb⟩ i ks g
    exact (shiftSafe_kdf i ks g).mpr ⟨ha i ks g, hb i ks g⟩

theorem strictShiftSafe_sym {k iv m : DY.Bytes} :
    StrictShiftSafe (DY.SymEnc.symEnc k iv m) ↔
      StrictShiftSafe k ∧ StrictShiftSafe iv ∧ StrictShiftSafe m := by
  constructor
  · intro h
    exact ⟨fun i ks g => ((shiftSafe_sym i ks g).mp (h i ks g)).1,
           fun i ks g => ((shiftSafe_sym i ks g).mp (h i ks g)).2.1,
           fun i ks g => ((shiftSafe_sym i ks g).mp (h i ks g)).2.2⟩
  · intro ⟨hk, hiv, hm⟩ i ks g
    exact (shiftSafe_sym i ks g).mpr ⟨hk i ks g, hiv i ks g, hm i ks g⟩

theorem strictShiftSafe_symDec {k iv ct pt : DY.Bytes}
    (hdec : (DY.SymEnc.symDec k iv ct : Option DY.Bytes) = some pt)
    (hct : StrictShiftSafe ct) :
    StrictShiftSafe pt := by
  have heq : ct = DY.SymEnc.symEnc k iv pt := DY.SymEnc.symDec_eq_some k iv ct pt hdec
  rw [heq] at hct
  exact (strictShiftSafe_sym.mp hct).2.2

theorem strictShiftSafe_trunc {a : DY.Bytes} :
    StrictShiftSafe (DY.Trunc.trunc8 a) ↔ StrictShiftSafe a := by
  constructor
  · intro h i ks g; exact (shiftSafe_trunc i ks g).mp (h i ks g)
  · intro h i ks g; exact (shiftSafe_trunc i ks g).mpr (h i ks g)

theorem strictShiftSafe_normalizeX25519Key {t : DY.Bytes} (ht : StrictShiftSafe t) :
    StrictShiftSafe (DY.X25519.normalizeX25519Key t) := by
  unfold DY.X25519.normalizeX25519Key
  cases hv : t.view? DY.X25519.Variant.SubF with
  | none => exact ht
  | some x =>
    have hp := DY.Bytes.pack_view? DY.X25519.Variant.SubF t
    rw [hv] at hp; rw [← hp] at ht
    intro i ks g
    exact (shiftSafe_var i ks g).mp (ht i ks g)

theorem strictShiftSafe_agree {a b : DY.Bytes} (ha : StrictShiftSafe a) (hb : StrictShiftSafe b) :
    StrictShiftSafe (agree a b) :=
  strictShiftSafe_dh (strictShiftSafe_normalizeX25519Key ha) hb

theorem strictShiftSafe_kemPk_16 : StrictShiftSafe (DY.PQKem.kemPk (randTerm 16 64)) :=
  fun i ks g => (shiftSafe_kemPk i ks g).mpr (Or.inl rfl)

theorem strictShiftSafe_kemEncap {pk e : DY.Bytes}
    (hpk : StrictShiftSafe pk) (he : StrictShiftSafe e) :
    StrictShiftSafe (DY.PQKem.kemEncap pk e).1 := fun i ks g =>
  (shiftSafe_kemEncap i ks g (x := { pk, entropy := e })).mpr ⟨hpk i ks g, he i ks g⟩

theorem strictShiftSafe_kemSS {pk e : DY.Bytes}
    (hpk : StrictShiftSafe pk) (he : StrictShiftSafe e) :
    StrictShiftSafe (DY.PQKem.kemEncap pk e).2 := fun i ks g =>
  (shiftSafe_kemSS i ks g (x := { pk, entropy := e })).mpr ⟨hpk i ks g, he i ks g⟩

theorem strictShiftSafe_kemRej_16 {ct : DY.Bytes} (hct : StrictShiftSafe ct) :
    StrictShiftSafe (DY.PQKem.kemRejKey (randTerm 16 64) ct) := fun i ks g =>
  (shiftSafe_kemRej i ks g (x := { sk := randTerm 16 64, cipher := ct })).mpr
    ⟨Or.inl rfl, hct i ks g⟩

theorem strictShiftSafe_kemDecap {sk ct ss : DY.Bytes}
    (hdec : DY.PQKem.kemDecap sk ct = some ss) (hct : StrictShiftSafe ct) :
    StrictShiftSafe ss := by
  dsimp only [DY.PQKem.kemDecap, DY.PQKem.instCanPQKemBytes] at hdec
  cases hv : ct.view? DY.PQKem.Encap.SubF with
  | none => rw [hv] at hdec; cases hdec
  | some x =>
    rw [hv] at hdec; dsimp only at hdec
    have hp := DY.Bytes.pack_view? DY.PQKem.Encap.SubF ct
    rw [hv] at hp; rw [← hp] at hct
    cases hv2 : x.pk.view? DY.PQKem.Pk.SubF with
    | none => rw [hv2] at hdec; cases hdec
    | some p =>
      rw [hv2] at hdec; dsimp only at hdec
      split at hdec
      · injection hdec with hss; subst hss
        intro i ks g
        have ⟨h1, h2⟩ := (shiftSafe_kemEncap i ks g (x := x)).mp (hct i ks g)
        exact (shiftSafe_kemSS i ks g (x := { pk := x.pk, entropy := x.entropy })).mpr ⟨h1, h2⟩
      · cases hdec

theorem strictShiftSafe_vk {s : DY.Bytes} (hs : StrictShiftSafe s) :
    StrictShiftSafe (DY.Signature.vk s) :=
  fun i ks g => (shiftSafe_vk i ks g).mpr (hs i ks g)

theorem strictShiftSafe_sign_11 {sk msg : DY.Bytes}
    (hsk : StrictShiftSafe sk) (hm : StrictShiftSafe msg) :
    StrictShiftSafe (DY.Signature.sign sk (randTerm 11 64) msg) := fun i ks g =>
  (shiftSafe_sign i ks g (x := { sk, nonce := randTerm 11 64, msg })).mpr
    ⟨hsk i ks g, Or.inl rfl, hm i ks g⟩

theorem strictShiftSafe_sign_17 {sk msg : DY.Bytes}
    (hsk : StrictShiftSafe sk) (hm : StrictShiftSafe msg) :
    StrictShiftSafe (DY.Signature.sign sk (randTerm 17 64) msg) := fun i ks g =>
  (shiftSafe_sign i ks g (x := { sk, nonce := randTerm 17 64, msg })).mpr
    ⟨hsk i ks g, Or.inr (Or.inl rfl), hm i ks g⟩

theorem strictShiftSafe_spqrInit {a p : DY.Bytes} (ha : StrictShiftSafe a) (hp : StrictShiftSafe p) :
    StrictShiftSafe (DY.Spqr.spqrInit a p) := fun i ks g =>
  (shiftSafe_spqrInit i ks g (x := { authKey := a, params := p })).mpr ⟨ha i ks g, hp i ks g⟩

theorem strictShiftSafe_spqrSend {st coins : DY.Bytes}
    (h1 : StrictShiftSafe st) (h2 : StrictShiftSafe coins) :
    StrictShiftSafe (DY.Spqr.spqrSend st coins).1 ∧
    StrictShiftSafe (DY.Spqr.spqrSend st coins).2.1 ∧
    StrictShiftSafe (DY.Spqr.spqrSend st coins).2.2 := by
  simp only [DY.Spqr.spqrSend]
  refine ⟨fun i ks g => (shiftSafe_spqrSendSt i ks g (x := { st, coins })).mpr ⟨h1 i ks g, h2 i ks g⟩,
          ?_,
          fun i ks g => (shiftSafe_spqrSendMsg i ks g (x := { st, coins })).mpr ⟨h1 i ks g, h2 i ks g⟩⟩
  cases hv : st.view? DY.Spqr.InitState.SubF with
  | none =>
    exact fun i ks g => (shiftSafe_spqrSendKey i ks g (x := { st, coins })).mpr ⟨h1 i ks g, h2 i ks g⟩
  | some x =>
    have hp := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
    rw [hv] at hp; rw [← hp] at h1
    intro i ks g
    have ⟨ha, hp'⟩ := (shiftSafe_spqrInit i ks g (x := x)).mp (h1 i ks g)
    exact (shiftSafe_spqrChainKey i ks g (x := { authKey := x.authKey, params := x.params, idx := _ })).mpr
      ⟨ha, hp', shiftSafe_lit i ks g _⟩

theorem strictShiftSafe_spqrRecv {st msg : DY.Bytes} {idx : UInt32} {r : DY.Bytes × DY.Bytes}
    (h1 : StrictShiftSafe st) (h2 : StrictShiftSafe msg)
    (hr : DY.Spqr.spqrRecv st msg idx = some r) :
    StrictShiftSafe r.1 ∧ StrictShiftSafe r.2 := by
  simp only [DY.Spqr.spqrRecv] at hr
  split at hr
  · cases hr
  · cases hv : st.view? DY.Spqr.InitState.SubF with
    | none =>
      rw [hv] at hr; injection hr with hr'; subst hr'
      exact ⟨fun i ks g => (shiftSafe_spqrRecvSt i ks g (x := { st, msg })).mpr ⟨h1 i ks g, h2 i ks g⟩,
             fun i ks g => (shiftSafe_spqrRecvKey i ks g (x := { st, msg })).mpr ⟨h1 i ks g, h2 i ks g⟩⟩
    | some x =>
      rw [hv] at hr; dsimp only at hr
      have hp := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
      rw [hv] at hp; rw [← hp] at h1
      cases hd : DY.Spqr.spqrParamsDir? x.params with
      | none => rw [hd] at hr; cases hr
      | some dir =>
        rw [hd] at hr; injection hr with hr'; subst hr'
        refine ⟨fun i ks g => by
            rw [← hp]
            exact (shiftSafe_spqrRecvSt i ks g (x := { st := x.pack, msg })).mpr ⟨h1 i ks g, h2 i ks g⟩, ?_⟩
        split
        · exact strictShiftSafe_lit _
        · intro i ks g
          have ⟨ha, _⟩ := (shiftSafe_spqrInit i ks g (x := x)).mp (h1 i ks g)
          exact (shiftSafe_spqrChainKey i ks g (x := { authKey := x.authKey, params := _, idx := _ })).mpr
            ⟨ha, shiftSafe_lit i ks g _, shiftSafe_lit i ks g _⟩

theorem strictShiftSafe_encodeEC {k : DY.Bytes} (hk : StrictShiftSafe k) :
    StrictShiftSafe (encodeEC k) :=
  strictShiftSafe_concat.mpr ⟨strictShiftSafe_lit _, hk⟩

theorem strictShiftSafe_encodeKEM {k : DY.Bytes} (hk : StrictShiftSafe k) :
    StrictShiftSafe (encodeKEM k) :=
  strictShiftSafe_concat.mpr ⟨strictShiftSafe_lit _, hk⟩

theorem strictShiftSafe_serializedIk {k : DY.Bytes} (hk : StrictShiftSafe k) :
    StrictShiftSafe (serializedIk k) :=
  strictShiftSafe_concat.mpr ⟨strictShiftSafe_lit _, hk⟩

theorem strictShiftSafe_pqxdhIkm {d1 d2 d3 : DY.Bytes} {d4 : Option DY.Bytes} {ss : DY.Bytes}
    (h1 : StrictShiftSafe d1) (h2 : StrictShiftSafe d2) (h3 : StrictShiftSafe d3)
    (h4 : ∀ x, d4 = some x → StrictShiftSafe x) (hss : StrictShiftSafe ss) :
    StrictShiftSafe (pqxdhIkm d1 d2 d3 d4 ss) := by
  unfold pqxdhIkm
  cases d4 with
  | none =>
    simp only [strictShiftSafe_concat]
    exact ⟨strictShiftSafe_lit _, h1, h2, h3, hss⟩
  | some x =>
    simp only [strictShiftSafe_concat]
    exact ⟨strictShiftSafe_lit _, h1, h2, h3, h4 x rfl, hss⟩

theorem strictShiftSafe_hmac {k d : DY.Bytes} (hk : StrictShiftSafe k) (hd : StrictShiftSafe d) :
    StrictShiftSafe (hmac k d) :=
  strictShiftSafe_kdf.mpr ⟨hk, hd⟩

theorem strictShiftSafe_hkdfBlock1 {prk info : DY.Bytes}
    (hp : StrictShiftSafe prk) (hi : StrictShiftSafe info) :
    StrictShiftSafe (hkdfBlock1 prk info) :=
  strictShiftSafe_hmac hp (strictShiftSafe_concat.mpr ⟨hi, strictShiftSafe_lit _⟩)

theorem strictShiftSafe_hkdfBlock2 {prk info : DY.Bytes}
    (hp : StrictShiftSafe prk) (hi : StrictShiftSafe info) :
    StrictShiftSafe (hkdfBlock2 prk info) :=
  strictShiftSafe_hmac hp
    (strictShiftSafe_concat.mpr ⟨strictShiftSafe_hkdfBlock1 hp hi,
      strictShiftSafe_concat.mpr ⟨hi, strictShiftSafe_lit _⟩⟩)

theorem strictShiftSafe_hkdfBlock3 {prk info : DY.Bytes}
    (hp : StrictShiftSafe prk) (hi : StrictShiftSafe info) :
    StrictShiftSafe (hkdfBlock3 prk info) :=
  strictShiftSafe_hmac hp
    (strictShiftSafe_concat.mpr ⟨strictShiftSafe_hkdfBlock2 hp hi,
      strictShiftSafe_concat.mpr ⟨hi, strictShiftSafe_lit _⟩⟩)

theorem strictShiftSafe_pqxdhKdf {ikm : DY.Bytes} (h : StrictShiftSafe ikm) :
    StrictShiftSafe (pqxdhKdf ikm).rk ∧
    StrictShiftSafe (pqxdhKdf ikm).ck ∧
    StrictShiftSafe (pqxdhKdf ikm).pqr := by
  have hprk : StrictShiftSafe (hmac DY.Libsignal.PQXDH.zeroSalt ikm) :=
    strictShiftSafe_hmac (strictShiftSafe_lit _) h
  exact ⟨strictShiftSafe_hkdfBlock1 hprk (strictShiftSafe_lit _),
         strictShiftSafe_hkdfBlock2 hprk (strictShiftSafe_lit _),
         strictShiftSafe_hkdfBlock3 hprk (strictShiftSafe_lit _)⟩

theorem strictShiftSafe_createChain {rk theirPk ourSk : DY.Bytes}
    (h1 : StrictShiftSafe rk) (h2 : StrictShiftSafe theirPk) (h3 : StrictShiftSafe ourSk) :
    StrictShiftSafe (createChain rk theirPk ourSk).1 ∧
    StrictShiftSafe (createChain rk theirPk ourSk).2 := by
  have hprk := strictShiftSafe_hmac h1 (strictShiftSafe_agree h2 h3)
  exact ⟨strictShiftSafe_hkdfBlock1 hprk (strictShiftSafe_lit _),
         strictShiftSafe_hkdfBlock2 hprk (strictShiftSafe_lit _)⟩

theorem strictShiftSafe_kdfCk {ck : DY.Bytes} (h : StrictShiftSafe ck) :
    StrictShiftSafe (kdfCk ck).1 ∧ StrictShiftSafe (kdfCk ck).2 :=
  ⟨strictShiftSafe_hmac h (strictShiftSafe_lit _), strictShiftSafe_hmac h (strictShiftSafe_lit _)⟩

theorem strictShiftSafe_chainKeyAt {ck : DY.Bytes} (h : StrictShiftSafe ck) :
    ∀ n, StrictShiftSafe (chainKeyAt ck n)
  | 0 => h
  | n + 1 => strictShiftSafe_chainKeyAt (strictShiftSafe_kdfCk h).1 n

theorem strictShiftSafe_trMsgKeys {pqSalt seed : DY.Bytes}
    (h1 : StrictShiftSafe pqSalt) (h2 : StrictShiftSafe seed) :
    StrictShiftSafe (trMsgKeys pqSalt seed).cipherKey ∧
    StrictShiftSafe (trMsgKeys pqSalt seed).macKey ∧
    StrictShiftSafe (trMsgKeys pqSalt seed).iv := by
  have hprk := strictShiftSafe_hmac h1 h2
  exact ⟨strictShiftSafe_hkdfBlock1 hprk (strictShiftSafe_lit _),
         strictShiftSafe_hkdfBlock2 hprk (strictShiftSafe_lit _),
         strictShiftSafe_hkdfBlock3 hprk (strictShiftSafe_lit _)⟩

theorem strictShiftSafe_computeMac {mk sIk rIk w : DY.Bytes}
    (h1 : StrictShiftSafe mk) (h2 : StrictShiftSafe sIk)
    (h3 : StrictShiftSafe rIk) (h4 : StrictShiftSafe w) :
    StrictShiftSafe (computeMac mk sIk rIk w) :=
  strictShiftSafe_trunc.mpr
    (strictShiftSafe_hmac h1 (strictShiftSafe_concat.mpr ⟨h2, strictShiftSafe_concat.mpr ⟨h3, h4⟩⟩))

theorem strictShiftSafe_trHonestWireMsg {rk ct pq : DY.Bytes} (c pc : UInt32)
    (h1 : StrictShiftSafe rk) (h2 : StrictShiftSafe ct) (h3 : StrictShiftSafe pq) :
    StrictShiftSafe (trHonestWireMsg rk c pc ct pq) := fun i ks g =>
  (shiftSafe_trWire i ks g
    (x := { version := _, senderRatchetKey := rk, counter := c,
            previousCounter := pc, ciphertext := ct, pqRatchet := pq,
            encodingVariation := _ })).mpr
    ⟨h1 i ks g, h2 i ks g, h3 i ks g⟩

theorem strictShiftSafe_parseTrSignalMsg {t : DY.Bytes} {msg : TRSignalMsg}
    (hp : parseTrSignalMsg t = some msg) (ht : StrictShiftSafe t) :
    StrictShiftSafe msg.wire ∧ StrictShiftSafe msg.mac ∧ StrictShiftSafe msg.ratchetKey ∧
    StrictShiftSafe msg.ciphertext ∧ StrictShiftSafe msg.pqRatchet := by
  obtain ⟨hteq, x, hwire, hrk, hct, hpq⟩ :=
    BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSim.parseTrSignalMsg_subterms hp
  rw [hteq] at ht
  obtain ⟨hw, hm⟩ := strictShiftSafe_concat.mp ht
  refine ⟨hw, hm, ?_, ?_, ?_⟩
  · intro i ks g; rw [hwire] at hw; rw [← hrk]; exact ((shiftSafe_trWire i ks g (x := x)).mp (hw i ks g)).1
  · intro i ks g; rw [hwire] at hw; rw [← hct]; exact ((shiftSafe_trWire i ks g (x := x)).mp (hw i ks g)).2.1
  · intro i ks g; rw [hwire] at hw; rw [← hpq]; exact ((shiftSafe_trWire i ks g (x := x)).mp (hw i ks g)).2.2

/-- Every `DY.Bytes` field inside `TRState` satisfies `StrictShiftSafe`. -/
@[expose] def TRStateStrictSafe (st : TRState) : Prop :=
  StrictShiftSafe st.myIk ∧ StrictShiftSafe st.peerIk ∧ StrictShiftSafe st.rk ∧
  StrictShiftSafe st.dhs ∧ StrictShiftSafe st.cks ∧ StrictShiftSafe st.sid ∧
  StrictShiftSafe st.spqr ∧
  ∀ c ∈ st.recv, StrictShiftSafe c.ratchetKey ∧ StrictShiftSafe c.chainKey

/-- Every `DY.Bytes` field inside `TREvent` needed by protocol reads/views satisfies
`StrictShiftSafe`. -/
@[expose] def TREventStrictSafe : TREvent → Prop
  | .SkippedKeyStored s pk _ seed _ _ => StrictShiftSafe s.sid ∧ StrictShiftSafe pk ∧ StrictShiftSafe seed
  | .Sent _ _ pk _ m => StrictShiftSafe pk ∧ StrictShiftSafe m
  | .Received _ _ pk _ m => StrictShiftSafe pk ∧ StrictShiftSafe m
  | _ => True

/-- Every `DY.Bytes` field inside `PQXDHEvent` needed by protocol reads/views satisfies
`StrictShiftSafe`. -/
@[expose] def PQXDHEventStrictSafe : PQXDHEvent → Prop
  | .IdentityRegistered _ ik vk _ => StrictShiftSafe ik ∧ StrictShiftSafe vk
  | .BobDone _ _ ikB ikA spk pqpk opk ek ct keys =>
    StrictShiftSafe ikB ∧ StrictShiftSafe ikA ∧ StrictShiftSafe spk ∧ StrictShiftSafe pqpk ∧
    (∀ x, opk = some x → StrictShiftSafe x) ∧ StrictShiftSafe ek ∧ StrictShiftSafe ct ∧
    StrictShiftSafe keys.rk ∧ StrictShiftSafe keys.ck ∧ StrictShiftSafe keys.pqr
  | .AliceDone _ _ ikA ikB spk pqpk opk ek ct keys =>
    StrictShiftSafe ikA ∧ StrictShiftSafe ikB ∧ StrictShiftSafe spk ∧ StrictShiftSafe pqpk ∧
    (∀ x, opk = some x → StrictShiftSafe x) ∧ StrictShiftSafe ek ∧ StrictShiftSafe ct ∧
    StrictShiftSafe keys.rk ∧ StrictShiftSafe keys.ck ∧ StrictShiftSafe keys.pqr
  | _ => True

/-- Automatic trace-level invariant guaranteeing `StrictShiftSafe` on all protocol terms and exact
canonical handles for Bob's Kyber pre-key (`randTerm 16 64`) and OPK (`randTerm 22 32`). -/
structure TraceShiftSafe (L₀ : Nat) (tr0 : ExecTrace) : Prop where
  hL0 : 18 ≤ L₀
  len_ge : L₀ ≤ tr0.length
  net_safe : ∀ i m, tr0.getMessageSentAt i = some m → StrictShiftSafe m
  trSt_safe : ∀ i ls, tr0.getLocalStateAt TRState i = some ls → TRStateStrictSafe ls.state
  pqSt_safe : ∀ i ls, tr0.getLocalStateAt PQXDHState i = some ls →
    (ls.state.kind = .pqPrekey → ls.state.sk = randTerm 16 64) ∧
    (ls.state.kind = .oneTimePrekey → ls.state.sk = randTerm 22 32) ∧
    (ls.state.kind ≠ .pqPrekey → StrictShiftSafe ls.state.sk)
  trEv_safe : ∀ i ev, tr0.getEventAt TREvent i = some ev → TREventStrictSafe ev
  pqEv_safe : ∀ i ev, tr0.getEventAt PQXDHEvent i = some ev → PQXDHEventStrictSafe ev

private theorem getMessageSentAt_eq_map (tr : ExecTrace) (i : Nat) :
    tr.getMessageSentAt i = (tr.at? i : Option DY.Network.ExecEntryT).map (·.msg) := by
  rw [DY.Trace.getMessageSentAt_eq_1]; cases (tr.at? i : Option DY.Network.ExecEntryT) <;> rfl

private theorem getEventAt_eq_map (Ev : Type) [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)]
    (tr : ExecTrace) (i : Nat) :
    tr.getEventAt Ev i = (tr.at? i : Option (DY.ProtocolEvent.ExecEntryT Ev)).map (·.ev) := by
  rw [DY.Trace.getEventAt_eq_1]; cases (tr.at? i : Option (DY.ProtocolEvent.ExecEntryT Ev)) <;> rfl

private theorem traceShiftSafe_append_gen {L₀ : Nat} {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} (e : E) (hs : TraceShiftSafe L₀ tr)
    (hNet : ∀ x, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
        Option DY.Network.ExecEntryT) = some ⟨x⟩ → StrictShiftSafe x)
    (hTrSt : ∀ ls, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
        Option (DY.PersistentGlobalState.State.ExecEntryT
          (DY.PersistentLocalState.LocalState TRState))) = some ⟨ls⟩ → TRStateStrictSafe ls.state)
    (hPqSt : ∀ ls, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
        Option (DY.PersistentGlobalState.State.ExecEntryT
          (DY.PersistentLocalState.LocalState PQXDHState))) = some ⟨ls⟩ →
        (ls.state.kind = .pqPrekey → ls.state.sk = randTerm 16 64) ∧
        (ls.state.kind = .oneTimePrekey → ls.state.sk = randTerm 22 32) ∧
        (ls.state.kind ≠ .pqPrekey → StrictShiftSafe ls.state.sk))
    (hTrEv : ∀ ev, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
        Option (DY.ProtocolEvent.ExecEntryT TREvent)) = some ⟨ev⟩ → TREventStrictSafe ev)
    (hPqEv : ∀ ev, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
        Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) = some ⟨ev⟩ → PQXDHEventStrictSafe ev) :
    TraceShiftSafe L₀ (tr.append e) where
  hL0 := hs.hL0
  len_ge := by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; have := hs.len_ge; omega
  net_safe i x hx := by
    rw [getMessageSentAt_eq_map] at hx
    rcases Option.map_eq_some_iff.mp hx with ⟨a, ha, rfl⟩
    rcases at?_append_cases ha with ⟨_, hlt⟩ | ⟨_, hproj⟩
    · exact hs.net_safe i a.msg (by rw [getMessageSentAt_eq_map]; simp [hlt])
    · cases a; exact hNet _ hproj
  trSt_safe i ls hls := by
    unfold DY.ExecTrace.getLocalStateAt at hls
    rcases Option.map_eq_some_iff.mp hls with ⟨a, ha, rfl⟩
    rcases at?_append_cases ha with ⟨_, hlt⟩ | ⟨_, hproj⟩
    · exact hs.trSt_safe i a.st (by simp [DY.ExecTrace.getLocalStateAt, hlt])
    · cases a; exact hTrSt _ hproj
  pqSt_safe i ls hls := by
    unfold DY.ExecTrace.getLocalStateAt at hls
    rcases Option.map_eq_some_iff.mp hls with ⟨a, ha, rfl⟩
    rcases at?_append_cases ha with ⟨_, hlt⟩ | ⟨_, hproj⟩
    · exact hs.pqSt_safe i a.st (by simp [DY.ExecTrace.getLocalStateAt, hlt])
    · cases a; exact hPqSt _ hproj
  trEv_safe i ev hev := by
    rw [getEventAt_eq_map] at hev
    rcases Option.map_eq_some_iff.mp hev with ⟨a, ha, rfl⟩
    rcases at?_append_cases ha with ⟨_, hlt⟩ | ⟨_, hproj⟩
    · exact hs.trEv_safe i a.ev (by rw [getEventAt_eq_map]; simp [hlt])
    · cases a; exact hTrEv _ hproj
  pqEv_safe i ev hev := by
    rw [getEventAt_eq_map] at hev
    rcases Option.map_eq_some_iff.mp hev with ⟨a, ha, rfl⟩
    rcases at?_append_cases ha with ⟨_, hlt⟩ | ⟨_, hproj⟩
    · exact hs.pqEv_safe i a.ev (by rw [getEventAt_eq_map]; simp [hlt])
    · cases a; exact hPqEv _ hproj

private theorem traceShiftSafe_append_net {L₀ : Nat} {tr : ExecTrace} {m : DY.Bytes}
    (hs : TraceShiftSafe L₀ tr) (hm : StrictShiftSafe m) :
    TraceShiftSafe L₀ (tr.append (NetE m)) :=
  traceShiftSafe_append_gen (NetE m) hs
    (fun _ h => by injection h with h1; cases h1; exact hm)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)

private theorem traceShiftSafe_append_rnd {L₀ : Nat} {tr : ExecTrace} (sz : Nat)
    (hs : TraceShiftSafe L₀ tr) :
    TraceShiftSafe L₀ (tr.append (RndE sz)) :=
  traceShiftSafe_append_gen (RndE sz) hs
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ h => by cases h) (fun _ h => by cases h)

private theorem traceShiftSafe_append_trSt {L₀ : Nat} {tr : ExecTrace} {p : Participant}
    {st : TRState} (hs : TraceShiftSafe L₀ tr) (hst : TRStateStrictSafe st) :
    TraceShiftSafe L₀
      (tr.append (⟨⟨p, st⟩⟩ : DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))) :=
  traceShiftSafe_append_gen _ hs
    (fun _ h => by cases h)
    (fun _ h => by injection h with h1; cases h1; exact hst)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)

private theorem traceShiftSafe_append_trEv {L₀ : Nat} {tr : ExecTrace} {ev : TREvent}
    (hs : TraceShiftSafe L₀ tr) (hev : TREventStrictSafe ev) :
    TraceShiftSafe L₀ (tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT TREvent)) :=
  traceShiftSafe_append_gen _ hs
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ h => by injection h with h1; cases h1; exact hev) (fun _ h => by cases h)

private theorem traceShiftSafe_append_pqEv {L₀ : Nat} {tr : ExecTrace} {ev : PQXDHEvent}
    (hs : TraceShiftSafe L₀ tr) (hev : PQXDHEventStrictSafe ev) :
    TraceShiftSafe L₀ (tr.append (EvE ev)) :=
  traceShiftSafe_append_gen (EvE ev) hs
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ h => by cases h) (fun _ h => by injection h with h1; cases h1; exact hev)

private theorem traceShiftSafe_append_cEv {L₀ : Nat} {tr : ExecTrace} {ev : ComposedEvent}
    (hs : TraceShiftSafe L₀ tr) :
    TraceShiftSafe L₀ (tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT ComposedEvent)) :=
  traceShiftSafe_append_gen _ hs
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ h => by cases h) (fun _ h => by cases h)

private theorem traceShiftSafe_setup_base (a b : Participant) (withOpk : Bool) :
    TraceShiftSafe (baseLen withOpk) (if withOpk then setupTr5 a b else setupTr4 a b) := by
  let P (tr : ExecTrace) : Prop :=
    (∀ i m, tr.getMessageSentAt i = some m → StrictShiftSafe m) ∧
    (∀ i ls, tr.getLocalStateAt TRState i = some ls → False) ∧
    (∀ i ls, tr.getLocalStateAt PQXDHState i = some ls →
      (ls.state.kind = .pqPrekey → ls.state.sk = randTerm 16 64) ∧
      (ls.state.kind = .oneTimePrekey → ls.state.sk = randTerm 22 32) ∧
      (ls.state.kind ≠ .pqPrekey → StrictShiftSafe ls.state.sk)) ∧
    (∀ i ev, tr.getEventAt TREvent i = some ev → False) ∧
    (∀ i ev, tr.getEventAt PQXDHEvent i = some ev → PQXDHEventStrictSafe ev)
  have hStep : ∀ {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} (e : E),
      (∀ x, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
          Option DY.Network.ExecEntryT) = some ⟨x⟩ → StrictShiftSafe x) →
      (∀ ls, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
          Option (DY.PersistentGlobalState.State.ExecEntryT
            (DY.PersistentLocalState.LocalState TRState))) = some ⟨ls⟩ → False) →
      (∀ ls, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
          Option (DY.PersistentGlobalState.State.ExecEntryT
            (DY.PersistentLocalState.LocalState PQXDHState))) = some ⟨ls⟩ →
          (ls.state.kind = .pqPrekey → ls.state.sk = randTerm 16 64) ∧
          (ls.state.kind = .oneTimePrekey → ls.state.sk = randTerm 22 32) ∧
          (ls.state.kind ≠ .pqPrekey → StrictShiftSafe ls.state.sk)) →
      (∀ ev, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
          Option (DY.ProtocolEvent.ExecEntryT TREvent)) = some ⟨ev⟩ → False) →
      (∀ ev, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
          Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) = some ⟨ev⟩ → PQXDHEventStrictSafe ev) →
      P tr → P (tr.append e) := by
    intro E _ tr e hNet hTrSt hPqSt hTrEv hPqEv ⟨p1, p2, p3, p4, p5⟩
    refine ⟨fun i m hm => ?_, fun i ls hls => ?_, fun i ls hls => ?_, fun i ev hev => ?_, fun i ev hev => ?_⟩
    · rw [getMessageSentAt_eq_map] at hm
      rcases Option.map_eq_some_iff.mp hm with ⟨x, hx, rfl⟩
      rcases at?_append_cases hx with ⟨_, hlt⟩ | ⟨_, hp⟩
      · exact p1 i x.msg (by rw [getMessageSentAt_eq_map]; simp [hlt])
      · cases x; exact hNet _ hp
    · unfold DY.ExecTrace.getLocalStateAt at hls
      rcases Option.map_eq_some_iff.mp hls with ⟨x, hx, rfl⟩
      rcases at?_append_cases hx with ⟨_, hlt⟩ | ⟨_, hp⟩
      · exact p2 i x.st (by simp [DY.ExecTrace.getLocalStateAt, hlt])
      · cases x; exact hTrSt _ hp
    · unfold DY.ExecTrace.getLocalStateAt at hls
      rcases Option.map_eq_some_iff.mp hls with ⟨x, hx, rfl⟩
      rcases at?_append_cases hx with ⟨_, hlt⟩ | ⟨_, hp⟩
      · exact p3 i x.st (by simp [DY.ExecTrace.getLocalStateAt, hlt])
      · cases x; exact hPqSt _ hp
    · rw [getEventAt_eq_map] at hev
      rcases Option.map_eq_some_iff.mp hev with ⟨x, hx, rfl⟩
      rcases at?_append_cases hx with ⟨_, hlt⟩ | ⟨_, hp⟩
      · exact p4 i x.ev (by rw [getEventAt_eq_map]; simp [hlt])
      · cases x; exact hTrEv _ hp
    · rw [getEventAt_eq_map] at hev
      rcases Option.map_eq_some_iff.mp hev with ⟨x, hx, rfl⟩
      rcases at?_append_cases hx with ⟨_, hlt⟩ | ⟨_, hp⟩
      · exact p5 i x.ev (by rw [getEventAt_eq_map]; simp [hlt])
      · cases x; exact hPqEv _ hp
  have hNil : P Trace.nil := by
    have hatNil : ∀ {E : Type} [ExecTraceTypes.Has E] (i : Nat),
        ((Trace.nil : ExecTrace).at? i : Option E) = none := by
      intro E _ i
      have hlt : ¬ i < (Trace.nil : ExecTrace).length := by
        rw [DY.Trace.length_eq_1]; exact Nat.not_lt_zero i
      simp only [DY.Trace.at?, hlt, ↓reduceDIte]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i _ h; rw [getMessageSentAt_eq_map, hatNil] at h; cases h
    · intro i _ h; unfold DY.ExecTrace.getLocalStateAt at h; rw [hatNil] at h; cases h
    · intro i _ h; unfold DY.ExecTrace.getLocalStateAt at h; rw [hatNil] at h; cases h
    · intro i _ h; rw [getEventAt_eq_map, hatNil] at h; cases h
    · intro i _ h; rw [getEventAt_eq_map, hatNil] at h; cases h
  have hRnd := fun {tr} (sz : Nat) => hStep (tr := tr) (RndE sz)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ h => by cases h) (fun _ h => by cases h)
  have hNet := fun {tr} (m : DY.Bytes) (hm : StrictShiftSafe m) => hStep (tr := tr) (NetE m)
    (fun x h => by injection h with h1; cases h1; exact hm)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  have hEv := fun {tr} (ev : PQXDHEvent) (hev : PQXDHEventStrictSafe ev) => hStep (tr := tr) (EvE ev)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ h => by cases h) (fun x h => by injection h with h1; cases h1; exact hev)
  have hSt := fun {tr} (p : Participant) (st : PQXDHState)
      (h1 : st.kind = .pqPrekey → st.sk = randTerm 16 64)
      (h2 : st.kind = .oneTimePrekey → st.sk = randTerm 22 32)
      (h3 : st.kind ≠ .pqPrekey → StrictShiftSafe st.sk) =>
    hStep (tr := tr) (StE p st)
      (fun _ h => by cases h) (fun _ h => by cases h)
      (fun ls h => by injection h with h'; cases h'; exact ⟨h1, h2, h3⟩)
      (fun _ h => by cases h) (fun _ h => by cases h)
  have hr0 : StrictShiftSafe (randTerm 0 32) := strictShiftSafe_randTerm (Or.inr (by omega))
  have hr5 : StrictShiftSafe (randTerm 5 32) := strictShiftSafe_randTerm (Or.inr (by omega))
  have hr10 : StrictShiftSafe (randTerm 10 32) := strictShiftSafe_randTerm (Or.inr (by omega))
  have hr22 : StrictShiftSafe (randTerm 22 32) := strictShiftSafe_randTerm (Or.inr (by omega))
  have hTr1 : P (Symbolic.Swarm.CREF.TR.setupTr1 a) :=
    hSt a { kind := .identity, sk := randTerm 0 32 } (fun h => by cases h) (fun h => by cases h) (fun _ => hr0)
    (hNet _ (strictShiftSafe_vk hr0)
    (hNet _ (strictShiftSafe_dhPk.mpr hr0)
    (hEv _ ⟨strictShiftSafe_dhPk.mpr hr0, strictShiftSafe_vk hr0⟩ (hRnd 32 hNil))))
  have hTr2 : P (Symbolic.Swarm.CREF.TR.setupTr2 a b) :=
    hSt b { kind := .identity, sk := randTerm 5 32 } (fun h => by cases h) (fun h => by cases h) (fun _ => hr5)
    (hNet _ (strictShiftSafe_vk hr5)
    (hNet _ (strictShiftSafe_dhPk.mpr hr5)
    (hEv _ ⟨strictShiftSafe_dhPk.mpr hr5, strictShiftSafe_vk hr5⟩ (hRnd 32 hTr1))))
  have hTr3 : P (Symbolic.Swarm.CREF.TR.setupTr3 a b) :=
    hNet _ (strictShiftSafe_sign_11 hr5 (strictShiftSafe_encodeEC (strictShiftSafe_dhPk.mpr hr10)))
    (hNet _ (strictShiftSafe_dhPk.mpr hr10)
    (hSt b { kind := .signedPrekey, sk := randTerm 10 32 } (fun h => by cases h) (fun h => by cases h) (fun _ => hr10)
    (hEv _ trivial (hRnd 64 (hRnd 32 hTr2)))))
  have hTr4 : P (setupTr4 a b) :=
    hNet _ (strictShiftSafe_sign_17 hr5 (strictShiftSafe_encodeKEM strictShiftSafe_kemPk_16))
    (hNet _ strictShiftSafe_kemPk_16
    (hSt b { kind := .pqPrekey, sk := randTerm 16 64 } (fun _ => rfl) (fun h => by cases h) (fun h => False.elim (h rfl))
    (hEv _ trivial (hRnd 64 (hRnd 64 hTr3)))))
  cases withOpk
  · simp only [Bool.false_eq_true, ↓reduceIte, baseLen]
    exact
      { hL0 := by omega
        len_ge := by rw [BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge.setupTr4_length]
        net_safe := hTr4.1
        trSt_safe := fun i ls h => False.elim (hTr4.2.1 i ls h)
        pqSt_safe := hTr4.2.2.1
        trEv_safe := fun i ev h => False.elim (hTr4.2.2.2.1 i ev h)
        pqEv_safe := hTr4.2.2.2.2 }
  · simp only [↓reduceIte, baseLen]
    have hTr5 : P (setupTr5 a b) :=
      hNet _ (strictShiftSafe_dhPk.mpr hr22)
      (hSt b { kind := .oneTimePrekey, sk := randTerm 22 32 } (fun h => by cases h) (fun _ => rfl) (fun _ => hr22)
      (hEv _ trivial (hRnd 32 hTr4)))
    exact
      { hL0 := by omega
        len_ge := by rw [BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge.setupTr5_length]
        net_safe := hTr5.1
        trSt_safe := fun i ls h => False.elim (hTr5.2.1 i ls h)
        pqSt_safe := hTr5.2.2.1
        trEv_safe := fun i ev h => False.elim (hTr5.2.2.2.1 i ev h)
        pqEv_safe := hTr5.2.2.2.2 }

theorem traceShiftSafe_setup (r0 : ProtocolSetup) (hNe : r0.alice ≠ r0.bob) :
    TraceShiftSafe (baseLen r0.withOpk) (setupTrace r0) := by
  rw [setupTrace_eq_explicit r0 hNe]
  exact traceShiftSafe_setup_base r0.alice r0.bob r0.withOpk

/-! ### Reusable `Traceful` Decomposition Helpers -/

theorem stepIn_next_eq (c : ReachabilityConfig)
    {inst : ReachabilityConfig.HasStep c DY.Libsignal.Composed.reachability}
    (x : c.Input) (tr : ExecTrace) :
    ((DY.Libsignal.Composed.reachability.step (stepIn c x)).2.run tr).2.val =
      ((c.step x).2.run tr).2.val :=
  congrArg (fun s => (s.2.run tr).2.val) (inst.pf_step x).symm

theorem stepIn_ok_eq (c : ReachabilityConfig)
    {inst : ReachabilityConfig.HasStep c DY.Libsignal.Composed.reachability}
    (x : c.Input) (tr : ExecTrace) :
    ((DY.Libsignal.Composed.reachability.step (stepIn c x)).2.run tr).1.isSome =
      ((c.step x).2.run tr).1.isSome :=
  congrArg (fun s => (s.2.run tr).1.isSome) (inst.pf_step x).symm

theorem run_bind_some {α β : Type} {x : Traceful α} {f : α → Traceful β}
    {tr : ExecTrace} {b : β} (h : ((x >>= f).run tr).1 = some b) :
    ∃ a : α, (x.run tr).1 = some a ∧
      ((f a).run (x.run tr).2.val).1 = some b ∧
      ((x >>= f).run tr).2.val = ((f a).run (x.run tr).2.val).2.val := by
  rw [DY.Traceful.run_bind] at h ⊢
  cases hx : x.run tr with
  | mk o tr1 =>
    cases o with
    | none => rw [hx] at h; cases h
    | some a => rw [hx] at h; exact ⟨a, rfl, h, rfl⟩

private theorem run_bind_eq {α β : Type} {x : Traceful α} {f : α → Traceful β}
    {tr tr1 : ExecTrace} {a : α}
    (hx1 : (x.run tr).1 = some a) (hx2 : (x.run tr).2.val = tr1) :
    ((x >>= f).run tr).1 = ((f a).run tr1).1 ∧
    ((x >>= f).run tr).2.val = ((f a).run tr1).2.val := by
  rw [DY.Traceful.run_bind]
  cases hx : x.run tr with
  | mk o t =>
    rcases t with ⟨t', _⟩
    rw [hx] at hx1 hx2; dsimp only at hx1 hx2; subst hx1; subst hx2; exact ⟨rfl, rfl⟩

private theorem run_getGlobalState_eq (S : Type)
    [ExecTraceTypes.Has (DY.PersistentGlobalState.State.ExecEntryT S)]
    (idx : Nat) (tr : ExecTrace) :
    ((DY.PersistentGlobalState.getGlobalState idx : Traceful S).run tr).1 =
      (tr.at? idx : Option (DY.PersistentGlobalState.State.ExecEntryT S)).map (·.st) ∧
    ((DY.PersistentGlobalState.getGlobalState idx : Traceful S).run tr).2.val = tr := by
  rw [DY.PersistentGlobalState.getGlobalState_eq_1, DY.Traceful.run_bind]
  have hge : (DY.getEntry idx : Traceful (DY.PersistentGlobalState.State.ExecEntryT S)).run tr =
      ((tr.at? idx : Option (DY.PersistentGlobalState.State.ExecEntryT S)), ⟨tr, DY.Trace.le_refl tr⟩) := by
    rw [DY.getEntry_eq_1, DY.Traceful.run_mk]
  rw [hge]
  cases (tr.at? idx : Option (DY.PersistentGlobalState.State.ExecEntryT S)) with
  | none => exact ⟨rfl, rfl⟩
  | some e => simp [DY.Traceful.run_pure]

theorem run_getLocalState_some {S : Type}
    [ExecTraceTypes.Has (DY.PersistentLocalState.State.ExecEntryT S)]
    {p : Participant} {idx : Nat} {tr : ExecTrace} {st : S}
    (h : ((DY.PersistentLocalState.getLocalState p idx : Traceful S).run tr).1 = some st) :
    tr.getLocalStateAt S idx = some ⟨p, st⟩ ∧
    ((DY.PersistentLocalState.getLocalState p idx : Traceful S).run tr).2.val = tr := by
  rw [DY.PersistentLocalState.getLocalState_eq_1] at h ⊢
  obtain ⟨ls, h1, h2, htr⟩ := run_bind_some h
  have hg := run_getGlobalState_eq (DY.PersistentLocalState.LocalState S) idx tr
  rw [hg.1] at h1; rw [hg.2] at h2 htr
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h1
  by_cases hp : e.st.participant = p
  · simp only [hp, _root_.guard, ↓reduceIte, DY.Traceful.run_bind, DY.Traceful.run_pure,
      Option.some.injEq] at h2
    subst h2
    refine ⟨?_, ?_⟩
    · unfold DY.ExecTrace.getLocalStateAt; rw [he]; rcases e with ⟨⟨p', st'⟩⟩; dsimp only at hp ⊢; subst hp; rfl
    · rw [htr]; simp only [hp, _root_.guard, ↓reduceIte, DY.Traceful.run_bind, DY.Traceful.run_pure]
  · simp only [hp, _root_.guard, ↓reduceIte, DY.Traceful.run_bind, DY.Traceful.run_failure] at h2
    cases h2

theorem run_getLocalState_tr_eq (S : Type)
    [ExecTraceTypes.Has (DY.PersistentLocalState.State.ExecEntryT S)]
    (p : Participant) (idx : Nat) (tr : ExecTrace) :
    ((DY.PersistentLocalState.getLocalState p idx : Traceful S).run tr).2.val = tr := by
  rw [DY.PersistentLocalState.getLocalState_eq_1, DY.Traceful.run_bind]
  have hgs := run_getGlobalState_eq (DY.PersistentLocalState.LocalState S) idx tr
  cases h1 : (DY.PersistentGlobalState.getGlobalState idx :
      Traceful (DY.PersistentLocalState.LocalState S)).run tr with
  | mk o tr1 =>
    rw [h1] at hgs; dsimp only at hgs
    cases o with
    | none => exact hgs.2
    | some ls =>
      dsimp only; rw [hgs.2]
      by_cases hp : ls.participant = p <;>
        simp [hp, _root_.guard, DY.Traceful.run_bind, DY.Traceful.run_pure, DY.Traceful.run_failure]

theorem run_getKey_some {p : Participant} {idx : Nat} {k : KeyKind} {tr : ExecTrace}
    {sk : DY.Bytes} (h : ((DY.Libsignal.PQXDH.getKey p idx k).run tr).1 = some sk) :
    tr.getLocalStateAt PQXDHState idx = some ⟨p, { kind := k, sk }⟩ ∧
    ((DY.Libsignal.PQXDH.getKey p idx k).run tr).2.val = tr := by
  unfold DY.Libsignal.PQXDH.getKey at h ⊢
  obtain ⟨st, h1, h2, htr⟩ := run_bind_some h
  obtain ⟨hSt, htr1⟩ := run_getLocalState_some h1
  rw [htr1] at h2 htr
  by_cases hk : st.kind = k
  · simp only [hk, _root_.guard, ↓reduceIte, DY.Traceful.run_bind, DY.Traceful.run_pure,
      Option.some.injEq] at h2
    subst h2
    refine ⟨?_, ?_⟩
    · cases st; dsimp only at hk ⊢; subst hk; exact hSt
    · rw [htr]; simp only [hk, _root_.guard, ↓reduceIte, DY.Traceful.run_bind, DY.Traceful.run_pure]
  · simp only [hk, _root_.guard, ↓reduceIte, DY.Traceful.run_bind, DY.Traceful.run_failure] at h2
    cases h2

theorem run_getKey_tr_eq (p : Participant) (idx : Nat) (k : KeyKind) (tr : ExecTrace) :
    ((DY.Libsignal.PQXDH.getKey p idx k).run tr).2.val = tr := by
  unfold DY.Libsignal.PQXDH.getKey
  rw [DY.Traceful.run_bind]
  have hg := run_getLocalState_tr_eq PQXDHState p idx tr
  cases h1 : (DY.PersistentLocalState.getLocalState p idx : Traceful PQXDHState).run tr with
  | mk o tr1 =>
    rw [h1] at hg; dsimp only at hg
    cases o with
    | none => exact hg
    | some st =>
      dsimp only; rw [hg]
      by_cases hk : st.kind = k <;>
        simp [hk, _root_.guard, DY.Traceful.run_bind, DY.Traceful.run_pure, DY.Traceful.run_failure]

theorem run_receiveMessage_some {idx : Nat} {tr : ExecTrace} {m : DY.Bytes}
    (h : ((DY.Network.receiveMessage idx).run tr).1 = some m) :
    tr.getMessageSentAt idx = some m ∧ ((DY.Network.receiveMessage idx).run tr).2.val = tr := by
  rw [DY.Network.receiveMessage_eq_1] at h ⊢
  obtain ⟨e, h1, h2, htr⟩ := run_bind_some h
  have hge : (DY.getEntry idx : Traceful DY.Network.ExecEntryT).run tr =
      ((tr.at? idx : Option DY.Network.ExecEntryT), ⟨tr, DY.Trace.le_refl tr⟩) := by
    rw [DY.getEntry_eq_1, DY.Traceful.run_mk]
  rw [hge] at h1 h2 htr
  dsimp only at h1 h2 htr
  rw [DY.Traceful.run_pure] at h2
  injection h2 with hm; subst hm
  refine ⟨?_, ?_⟩
  · rw [getMessageSentAt_eq_map, h1]; rfl
  · rw [htr, DY.Traceful.run_pure]

theorem run_genRand_eq (sz : Nat) (tr : ExecTrace) :
    ((DY.Random.genRand sz).run tr).1 = some (randTerm tr.length sz) ∧
    ((DY.Random.genRand sz).run tr).2.val = tr.append (RndE sz) := by
  rw [DY.Random.genRand_eq_1, DY.Traceful.run_bind, DY.appendEntry_eq_1, DY.Traceful.run_mk]
  simp [DY.Traceful.run_pure, randTerm, RndE]

theorem run_sendMessage_eq (m : DY.Bytes) (tr : ExecTrace) :
    ((DY.Network.sendMessage m).run tr).1 = some tr.length ∧
    ((DY.Network.sendMessage m).run tr).2.val = tr.append (NetE m) := by
  rw [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact ⟨rfl, rfl⟩

theorem run_logEvent_eq {E : Type} [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT E)]
    (ev : E) (tr : ExecTrace) :
    ((DY.ProtocolEvent.logEvent ev).run tr).1 = some () ∧
    ((DY.ProtocolEvent.logEvent ev).run tr).2.val =
      tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT E) := by
  rw [DY.ProtocolEvent.logEvent_eq_1, DY.Traceful.run_bind, DY.appendEntry_eq_1, DY.Traceful.run_mk]
  simp [DY.Traceful.run_pure]

theorem run_storeLocalState_eq {S : Type}
    [ExecTraceTypes.Has (DY.PersistentLocalState.State.ExecEntryT S)]
    (p : Participant) (st : S) (tr : ExecTrace) :
    ((DY.PersistentLocalState.storeLocalState p st).run tr).1 = some tr.length ∧
    ((DY.PersistentLocalState.storeLocalState p st).run tr).2.val =
      tr.append (⟨⟨p, st⟩⟩ : DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState S)) := by
  rw [DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1,
      DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact ⟨rfl, rfl⟩

theorem run_guard_some {P : Prop} [Decidable P] {tr : ExecTrace} {u : Unit}
    (h : ((_root_.guard P : Traceful Unit).run tr).1 = some u) :
    P ∧ ((_root_.guard P : Traceful Unit).run tr).2.val = tr := by
  by_cases hp : P
  · exact ⟨hp, by simp [_root_.guard, hp, DY.Traceful.run_pure]⟩
  · simp only [_root_.guard, hp, ↓reduceIte, DY.Traceful.run_failure] at h; cases h

theorem run_guardTrace_some {p : ExecTrace → Bool} {tr : ExecTrace} {u : Unit}
    (h : ((DY.Libsignal.TripleRatchet.guardTrace p).run tr).1 = some u) :
    p tr = true ∧ ((DY.Libsignal.TripleRatchet.guardTrace p).run tr).2.val = tr := by
  unfold DY.Libsignal.TripleRatchet.guardTrace at h ⊢
  rw [DY.Traceful.run_mk] at h ⊢
  cases hp : p tr
  · simp [hp] at h
  · exact ⟨rfl, rfl⟩

theorem run_pqGuardTrace_some {p : ExecTrace → Bool} {tr : ExecTrace} {u : Unit}
    (h : ((DY.Libsignal.PQXDH.guardTrace p).run tr).1 = some u) :
    p tr = true ∧ ((DY.Libsignal.PQXDH.guardTrace p).run tr).2.val = tr := by
  unfold DY.Libsignal.PQXDH.guardTrace at h ⊢
  rw [DY.Traceful.run_mk] at h ⊢
  cases hp : p tr
  · simp [hp] at h
  · exact ⟨rfl, rfl⟩

theorem run_pqGuardTrace_tr_eq (p : ExecTrace → Bool) (tr : ExecTrace) :
    ((DY.Libsignal.PQXDH.guardTrace p).run tr).2.val = tr := by
  unfold DY.Libsignal.PQXDH.guardTrace
  rw [DY.Traceful.run_mk]

theorem run_traceLength_eq (tr : ExecTrace) :
    (DY.Libsignal.TripleRatchet.traceLength.run tr).1 = some tr.length ∧
    (DY.Libsignal.TripleRatchet.traceLength.run tr).2.val = tr := by
  simp [DY.Libsignal.TripleRatchet.traceLength, DY.Traceful.run_mk]

theorem run_lookupIdentity_some {p : Participant} {i : Nat} {tr : ExecTrace}
    {res : DY.Bytes × DY.Bytes} (h : ((lookupIdentity p i).run tr).1 = some res) :
    (∃ hon, tr.getEventAt PQXDHEvent i = some (.IdentityRegistered p res.1 res.2 hon)) ∧
    ((lookupIdentity p i).run tr).2.val = tr := by
  unfold lookupIdentity at h ⊢
  obtain ⟨e, h1, h2, htr1⟩ := run_bind_some h
  have hge_tr : ((DY.getEntry i : Traceful (DY.ProtocolEvent.ExecEntryT PQXDHEvent)).run tr).2.val = tr := by
    simp [DY.getEntry_eq_1, DY.Traceful.run_mk]
  rw [hge_tr] at h2 htr1
  simp only [DY.getEntry_eq_1, DY.Traceful.run_mk] at h1
  rw [DY.Trace.getEventAt_eq_1]
  cases hat : (tr.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
  | none => rw [hat] at h1; cases h1
  | some e0 =>
    rw [hat] at h1; injection h1 with he; subst he
    cases hev : e0.ev with
    | IdentityRegistered p' ik vk hon =>
      rw [hev] at h2 htr1
      obtain ⟨_, h3, h4, htr2⟩ := run_bind_some h2
      obtain ⟨hp, hgtr⟩ := run_guard_some h3
      rw [hgtr] at h4 htr2
      simp only [DY.Traceful.run_pure, Option.some.injEq] at h4 htr2
      subst hp; subst h4
      exact ⟨⟨hon, by simp [hev]⟩, htr1.trans htr2⟩
    | _ => rw [hev, DY.Traceful.run_failure] at h2; cases h2

theorem run_receiveSignalMsg_props {msgIdx : Nat} {tr : ExecTrace} {msg : TRSignalMsg}
    (hrun : ((receiveSignalMsg msgIdx).run tr).1 = some msg) :
    (∃ raw, tr.getMessageSentAt msgIdx = some raw ∧ parseTrSignalMsg raw = some msg) ∧
    ((receiveSignalMsg msgIdx).run tr).2.val = tr := by
  unfold receiveSignalMsg at hrun ⊢
  obtain ⟨raw, h1, h2, htr1⟩ := run_bind_some hrun
  obtain ⟨hnet, htr_rm⟩ := run_receiveMessage_some h1
  rw [htr_rm] at h2 htr1
  cases hp : parseTrSignalMsg raw with
  | none => rw [hp, DY.Traceful.run_failure] at h2; cases h2
  | some m =>
    rw [hp] at h2 htr1
    obtain ⟨_, h3, h4, htr2⟩ := run_bind_some h2
    obtain ⟨_, htr_g⟩ := run_guard_some h3
    rw [htr_g] at h4 htr2
    simp only [DY.Traceful.run_pure, Option.some.injEq] at h4 htr2
    subst h4
    exact ⟨⟨raw, hnet, hp⟩, htr1.trans htr2⟩

private theorem run_verifyMacAndDecrypt_props {st : TRState} {msg : TRSignalMsg}
    {pqSalt seed pt : DY.Bytes} {tr : ExecTrace}
    (hrun : ((verifyMacAndDecrypt st msg pqSalt seed).run tr).1 = some pt) :
    ((verifyMacAndDecrypt st msg pqSalt seed).run tr).2.val = tr ∧
    msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire ∧
    (DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
      msg.ciphertext : Option DY.Bytes) = some pt := by
  unfold verifyMacAndDecrypt at hrun ⊢
  obtain ⟨_, h1, h2, htr1⟩ := run_bind_some hrun
  obtain ⟨hmac, htr_g⟩ := run_guard_some h1
  rw [htr_g] at h2 htr1
  dsimp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift] at h2 htr1
  rw [DY.Traceful.run_mk] at h2 htr1
  exact ⟨htr1, hmac, h2⟩

private theorem strictShiftSafe_recvHalfStep {st : DRState} {pk rk' : DY.Bytes} {c : RecvChain}
    (hrk : StrictShiftSafe st.rk) (hdhs : StrictShiftSafe st.dhs) (hpk : StrictShiftSafe pk)
    (h : recvHalfStep st pk = some (rk', c)) :
    StrictShiftSafe rk' ∧ StrictShiftSafe c.ratchetKey ∧ StrictShiftSafe c.chainKey := by
  unfold recvHalfStep at h
  split at h
  · cases h
  · injection h with he; injection he with h1 h2; subst h1; subst h2
    have hcc := strictShiftSafe_createChain hrk hpk hdhs
    exact ⟨hcc.1, hpk, hcc.2⟩

private theorem strictShiftSafe_consumeMessageKey {c c' : RecvChain} {counter : UInt32}
    {seed : DY.Bytes} (hrk : StrictShiftSafe c.ratchetKey) (hck : StrictShiftSafe c.chainKey)
    (h : consumeMessageKey c counter = some (seed, c')) :
    StrictShiftSafe seed ∧ StrictShiftSafe c'.ratchetKey ∧ StrictShiftSafe c'.chainKey := by
  unfold consumeMessageKey at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · injection h with he; injection he with h1 h2; subst h1; subst h2
        have hckAt := strictShiftSafe_chainKeyAt hck (counter.toNat - c.index.toNat)
        have hkdf := strictShiftSafe_kdfCk hckAt
        exact ⟨hkdf.2, hrk, hkdf.1⟩

private theorem trStateStrictSafe_initAliceState {peer : Participant}
    {myIk peerIk dhs theirPk rk ck pqr : DY.Bytes}
    (h1 : StrictShiftSafe myIk) (h2 : StrictShiftSafe peerIk) (h3 : StrictShiftSafe dhs)
    (h4 : StrictShiftSafe theirPk) (h5 : StrictShiftSafe rk) (h6 : StrictShiftSafe ck)
    (h7 : StrictShiftSafe pqr) :
    TRStateStrictSafe (initAliceState peer myIk peerIk dhs theirPk rk ck pqr) := by
  have hcc := strictShiftSafe_createChain h5 h4 h3
  refine ⟨h1, h2, hcc.1, h3, hcc.2, strictShiftSafe_concat.mpr ⟨strictShiftSafe_dhPk.mpr h3, h5⟩,
    strictShiftSafe_spqrInit h7 (strictShiftSafe_lit _), ?_⟩
  intro c hc; simp only [initAliceState, List.mem_singleton] at hc; subst hc
  exact ⟨h4, h6⟩

private theorem trStateStrictSafe_initBobState {peer : Participant}
    {myIk peerIk spkSk theirPk rk ck pqr : DY.Bytes}
    (h1 : StrictShiftSafe myIk) (h2 : StrictShiftSafe peerIk) (h3 : StrictShiftSafe spkSk)
    (h4 : StrictShiftSafe theirPk) (h5 : StrictShiftSafe rk) (h6 : StrictShiftSafe ck)
    (h7 : StrictShiftSafe pqr) :
    TRStateStrictSafe (initBobState peer myIk peerIk spkSk theirPk rk ck pqr) := by
  refine ⟨h1, h2, h5, h3, h6,
    strictShiftSafe_concat.mpr ⟨strictShiftSafe_normalizeX25519Key h4, h5⟩,
    strictShiftSafe_spqrInit h7 (strictShiftSafe_lit _), ?_⟩
  intro c hc; simp only [initBobState, List.not_mem_nil] at hc

private theorem traceShiftSafe_logSkippedKeys {L₀ : Nat} {s : SessionInfo} {pk : DY.Bytes}
    {rIdx srcIdx : Nat} (hsid : StrictShiftSafe s.sid) (hpk : StrictShiftSafe pk) :
    ∀ k ck n tr, TraceShiftSafe L₀ tr → StrictShiftSafe ck →
      ((logSkippedKeys s pk rIdx srcIdx ck n k).run tr).1 = some () ∧
      TraceShiftSafe L₀ ((logSkippedKeys s pk rIdx srcIdx ck n k).run tr).2.val
  | 0, ck, n, tr, hs, _ => by
    unfold logSkippedKeys; rw [DY.Traceful.run_pure]; exact ⟨rfl, hs⟩
  | k + 1, ck, n, tr, hs, hck => by
    unfold logSkippedKeys
    have hl := run_logEvent_eq (TREvent.SkippedKeyStored s pk n (kdfCk ck).2 rIdx srcIdx) tr
    have hb := run_bind_eq (f := fun _ => logSkippedKeys s pk rIdx srcIdx (kdfCk ck).1 (n + 1) k) hl.1 hl.2
    rw [hb.1, hb.2]
    have hkc := strictShiftSafe_kdfCk hck
    exact traceShiftSafe_logSkippedKeys hsid hpk k (kdfCk ck).1 (n + 1) _
      (traceShiftSafe_append_trEv hs ⟨hsid, hpk, hkc.2⟩) hkc.1

private theorem traceShiftSafe_logMessageKeyAndStore {L₀ : Nat} {me : Participant}
    {s : SessionInfo} {dir : KeyDir} {seed pqSalt : DY.Bytes} {n : UInt32}
    {rIdx parentIdx : Nat} {st : TRState} {tr : ExecTrace}
    (hs : TraceShiftSafe L₀ tr) (hst : TRStateStrictSafe st) :
    TraceShiftSafe L₀ ((logMessageKeyAndStore me s dir seed pqSalt n rIdx parentIdx st).run tr).2.val := by
  unfold logMessageKeyAndStore
  have h1 := run_logEvent_eq (TREvent.MessageKey s dir seed pqSalt n rIdx parentIdx) tr
  have hb := run_bind_eq (f := fun _ => DY.PersistentLocalState.storeLocalState me st) h1.1 h1.2
  rw [hb.2, (run_storeLocalState_eq me st _).2]
  exact traceShiftSafe_append_trSt (traceShiftSafe_append_trEv hs trivial) hst

private theorem traceShiftSafe_pending_logRatchet {L₀ : Nat} {me : Participant}
    {p : PendingDecrypt} {tr : ExecTrace} (hs : TraceShiftSafe L₀ tr) :
    ((p.logRatchet me).run tr).1 = some () ∧
    TraceShiftSafe L₀ ((p.logRatchet me).run tr).2.val := by
  unfold PendingDecrypt.logRatchet
  cases p.ratcheted
  · simp [DY.Traceful.run_pure]; exact hs
  · simp only [↓reduceIte]
    have h1 := run_logEvent_eq (TREvent.DHRatchet me p.st.peer p.msg.ratchetKey (DY.DiffieHellman.dhPk p.st.dhs)) tr
    have hb := run_bind_eq (f := fun _ => DY.ProtocolEvent.logEvent (TREvent.HonestDH (p.st.sessionInfo me) p.st.dhs (p.st.rIdx - 2))) h1.1 h1.2
    have h2 := run_logEvent_eq (TREvent.HonestDH (p.st.sessionInfo me) p.st.dhs (p.st.rIdx - 2))
      (tr.append (⟨TREvent.DHRatchet me p.st.peer p.msg.ratchetKey (DY.DiffieHellman.dhPk p.st.dhs)⟩ :
        DY.ProtocolEvent.ExecEntryT TREvent))
    rw [hb.1, hb.2, h2.1, h2.2]
    exact ⟨rfl, traceShiftSafe_append_trEv (traceShiftSafe_append_trEv hs trivial) trivial⟩

private theorem traceShiftSafe_pending_commit {L₀ : Nat} {me : Participant}
    {p : PendingDecrypt} {parentIdx : Option Nat} {tr : ExecTrace}
    (hs : TraceShiftSafe L₀ tr) (hst : TRStateStrictSafe p.st)
    (hmsg_rk : StrictShiftSafe p.msg.ratchetKey) (hck : StrictShiftSafe p.c.chainKey)
    (hc'_rk : StrictShiftSafe p.c'.ratchetKey) (hc'_ck : StrictShiftSafe p.c'.chainKey)
    (hspqr' : StrictShiftSafe p.spqr') (hpt : StrictShiftSafe p.plaintext) :
    TraceShiftSafe L₀ ((p.commit me parentIdx).run tr).2.val := by
  have hst' : TRStateStrictSafe { p.st with recv := setRecvChain p.st.recv p.c', spqr := p.spqr' } := by
    refine ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1, hspqr', ?_⟩
    intro rc hrc
    unfold setRecvChain at hrc; rw [List.mem_map] at hrc
    obtain ⟨rc0, hrc0, rfl⟩ := hrc
    split
    · exact ⟨hc'_rk, hc'_ck⟩
    · exact hst.2.2.2.2.2.2.2 rc0 hrc0
  have htail : ∀ lineageIdx tr0, TraceShiftSafe L₀ tr0 →
      TraceShiftSafe L₀ ((do
        logSkippedKeys (p.st.sessionInfo me) p.msg.ratchetKey p.c.rIdx lineageIdx
          p.c.chainKey p.c.index (p.msg.counter.toNat - p.c.index.toNat)
        DY.ProtocolEvent.logEvent (TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext)
        logMessageKeyAndStore me (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter
          p.c.rIdx lineageIdx { p.st with recv := setRecvChain p.st.recv p.c', spqr := p.spqr' }).run tr0).2.val := by
    intro lineageIdx tr0 hs0
    have hsk := traceShiftSafe_logSkippedKeys (s := p.st.sessionInfo me) (pk := p.msg.ratchetKey)
      (rIdx := p.c.rIdx) (srcIdx := lineageIdx) hst.2.2.2.2.2.1 hmsg_rk
      (p.msg.counter.toNat - p.c.index.toNat) p.c.chainKey p.c.index tr0 hs0 hck
    have hb1 := run_bind_eq (f := fun _ => do
        DY.ProtocolEvent.logEvent (TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext)
        logMessageKeyAndStore me (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter
          p.c.rIdx lineageIdx { p.st with recv := setRecvChain p.st.recv p.c', spqr := p.spqr' })
      hsk.1 rfl
    have hrec := run_logEvent_eq (TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext)
      ((logSkippedKeys (p.st.sessionInfo me) p.msg.ratchetKey p.c.rIdx lineageIdx
          p.c.chainKey p.c.index (p.msg.counter.toNat - p.c.index.toNat)).run tr0).2.val
    have hb2 := run_bind_eq (f := fun _ =>
        logMessageKeyAndStore me (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter
          p.c.rIdx lineageIdx { p.st with recv := setRecvChain p.st.recv p.c', spqr := p.spqr' })
      hrec.1 hrec.2
    rw [hb1.2, hb2.2]
    exact traceShiftSafe_logMessageKeyAndStore (traceShiftSafe_append_trEv hsk.2 ⟨hmsg_rk, hpt⟩) hst'
  unfold PendingDecrypt.commit
  cases parentIdx with
  | some idx => exact htail idx tr hs
  | none =>
    have htl := run_traceLength_eq tr
    have hb := run_bind_eq (f := fun l => do
        logSkippedKeys (p.st.sessionInfo me) p.msg.ratchetKey p.c.rIdx (l + (p.msg.counter.toNat - p.c.index.toNat) + 2)
          p.c.chainKey p.c.index (p.msg.counter.toNat - p.c.index.toNat)
        DY.ProtocolEvent.logEvent (TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext)
        logMessageKeyAndStore me (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter
          p.c.rIdx (l + (p.msg.counter.toNat - p.c.index.toNat) + 2)
          { p.st with recv := setRecvChain p.st.recv p.c', spqr := p.spqr' })
      htl.1 htl.2
    rw [hb.2]
    exact htail _ tr hs

private theorem run_ensureReceiverChain_props {L₀ : Nat} {st : TRState} {theirPk : DY.Bytes}
    {tr : ExecTrace} {res : TRState × RecvChain × Bool}
    (hs : TraceShiftSafe L₀ tr) (hst : TRStateStrictSafe st) (hpk : StrictShiftSafe theirPk)
    (hrun : ((ensureReceiverChain st theirPk).run tr).1 = some res) :
    TraceShiftSafe L₀ ((ensureReceiverChain st theirPk).run tr).2.val ∧
    TRStateStrictSafe res.1 ∧
    StrictShiftSafe res.2.1.ratchetKey ∧ StrictShiftSafe res.2.1.chainKey ∧
    res.1.peerIk = st.peerIk ∧ res.1.myIk = st.myIk := by
  unfold ensureReceiverChain at hrun ⊢
  cases hfc : findRecvChain st.recv theirPk with
  | some c0 =>
    simp only [hfc, DY.Traceful.run_pure, Option.some.injEq] at hrun ⊢
    subst hrun
    have hc0 := hst.2.2.2.2.2.2.2 c0 (List.mem_of_find?_eq_some hfc)
    exact ⟨hs, hst, hc0.1, hc0.2, rfl, rfl⟩
  | none =>
    simp only [hfc] at hrun ⊢
    obtain ⟨⟨st', c0⟩, hdh, hpure, htr1⟩ := run_bind_some hrun
    dsimp only at hpure htr1
    rw [DY.Traceful.run_pure] at hpure htr1
    injection hpure with hres; subst hres
    unfold dhRatchetStep at hdh htr1 ⊢
    cases hrh : recvHalfStep st.toDRState theirPk with
    | none => simp [hrh, DY.Traceful.run_failure] at hdh
    | some p =>
      rcases p with ⟨rk1, c1⟩
      simp only [hrh] at hdh htr1 ⊢
      obtain ⟨hrk1, hc1_rk, hc1_ck⟩ := strictShiftSafe_recvHalfStep hst.2.2.1 hst.2.2.2.1 hpk hrh
      obtain ⟨dhs, hgr, hp2, htr2⟩ := run_bind_some hdh
      have hgen := run_genRand_eq 32 tr
      rw [hgen.1] at hgr; injection hgr with hdhs; subst hdhs
      rw [hgen.2] at hp2 htr2
      rw [DY.Traceful.run_pure] at hp2 htr2
      injection hp2 with hp'; injection hp' with hst' hc0; subst hst'; subst hc0
      have hdhs_s : StrictShiftSafe (randTerm tr.length 32) :=
        strictShiftSafe_randTerm_of_ge18 (Nat.le_trans hs.hL0 hs.len_ge)
      have hcc := strictShiftSafe_createChain hrk1 hpk hdhs_s
      have hpush : ∀ rc ∈ pushRecvChain st.recv c1,
          StrictShiftSafe rc.ratchetKey ∧ StrictShiftSafe rc.chainKey := by
        intro rc hrc
        rcases List.mem_append.mp (List.mem_of_mem_drop hrc) with hmem | hsing
        · exact hst.2.2.2.2.2.2.2 rc hmem
        · simp only [List.mem_singleton] at hsing; subst hsing; exact ⟨hc1_rk, hc1_ck⟩
      refine ⟨by rw [htr1, htr2]; exact traceShiftSafe_append_rnd 32 hs,
        ⟨hst.1, hst.2.1, hcc.1, hdhs_s, hcc.2, hst.2.2.2.2.2.1, hst.2.2.2.2.2.2.1, hpush⟩,
        hc1_rk, hc1_ck, rfl, rfl⟩

private theorem run_decryptInMemory_props {L₀ : Nat} {st0 : TRState} {msg : TRSignalMsg}
    {pqIdx : Nat} {spqrMsgIdx : UInt32} {tr : ExecTrace} {p : PendingDecrypt}
    (hs : TraceShiftSafe L₀ tr) (hst : TRStateStrictSafe st0)
    (hmsg : StrictShiftSafe msg.wire ∧ StrictShiftSafe msg.mac ∧ StrictShiftSafe msg.ratchetKey ∧
            StrictShiftSafe msg.ciphertext ∧ StrictShiftSafe msg.pqRatchet)
    (hrun : ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run tr).1 = some p) :
    TraceShiftSafe L₀ ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run tr).2.val ∧
    TRStateStrictSafe p.st ∧ p.msg = msg ∧
    StrictShiftSafe p.c.chainKey ∧ StrictShiftSafe p.c'.ratchetKey ∧
    StrictShiftSafe p.c'.chainKey ∧ StrictShiftSafe p.spqr' ∧ StrictShiftSafe p.plaintext ∧
    ∃ pqSalt seed, msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st0.peerIk st0.myIk msg.wire := by
  unfold decryptInMemory at hrun ⊢
  obtain ⟨⟨st1, c, rat⟩, h1, h2, htr1⟩ := run_bind_some hrun
  obtain ⟨hs1, hst1, hc_rk, hc_ck, hpeer, hmy⟩ :=
    run_ensureReceiverChain_props hs hst hmsg.2.2.1 h1
  cases hcm : consumeMessageKey c msg.counter with
  | none => simp [hcm, DY.Traceful.run_failure] at h2
  | some sc =>
    rcases sc with ⟨seed, c'⟩
    simp only [hcm] at h2 htr1
    obtain ⟨_, hc'_rk, hc'_ck⟩ := strictShiftSafe_consumeMessageKey hc_rk hc_ck hcm
    cases hsp : DY.Spqr.spqrRecv st1.spqr msg.pqRatchet spqrMsgIdx with
    | none => simp [hsp, DY.Traceful.run_failure] at h2
    | some sk =>
      rcases sk with ⟨spqr', key⟩
      simp only [hsp] at h2 htr1
      obtain ⟨hspqr', hkey⟩ := strictShiftSafe_spqrRecv hst1.2.2.2.2.2.2.1 hmsg.2.2.2.2 hsp
      obtain ⟨_, h3, h4, htr2⟩ := run_bind_some h2
      have hsm := run_sendMessage_eq key ((ensureReceiverChain st0 msg.ratchetKey).run tr).2.val
      rw [hsm.2] at h4 htr2
      have hs2 := traceShiftSafe_append_net hs1 hkey
      obtain ⟨pqSalt, h5, h6, htr3⟩ := run_bind_some h4
      obtain ⟨_, htr_pq⟩ := run_receiveMessage_some h5
      rw [htr_pq] at h6 htr3
      obtain ⟨pt, h7, hpure, htr4⟩ := run_bind_some h6
      obtain ⟨htr_vmd, hmac_eq, hdec_eq⟩ := run_verifyMacAndDecrypt_props h7
      rw [htr_vmd] at hpure htr4
      rw [DY.Traceful.run_pure] at hpure htr4
      injection hpure with hp_eq; subst hp_eq
      refine ⟨by rw [htr1, htr2, htr3, htr4]; exact hs2,
        hst1, rfl, hc_ck, hc'_rk, hc'_ck, hspqr', strictShiftSafe_symDec hdec_eq hmsg.2.2.2.1,
        pqSalt, seed, by rw [← hpeer, ← hmy]; exact hmac_eq⟩

private theorem run_decryptInMemory_mac {st0 : TRState} {msg : TRSignalMsg}
    {pqIdx : Nat} {spqrMsgIdx : UInt32} {tr : ExecTrace} {p : PendingDecrypt}
    (hrun : ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run tr).1 = some p) :
    MacLenOk msg.mac := by
  unfold decryptInMemory at hrun
  obtain ⟨⟨st1, c, rat⟩, _, h2, _⟩ := run_bind_some hrun
  cases hcm : consumeMessageKey c msg.counter with
  | none => simp [hcm, DY.Traceful.run_failure] at h2
  | some sc =>
    rcases sc with ⟨seed, c'⟩
    simp only [hcm] at h2
    cases hsp : DY.Spqr.spqrRecv st1.spqr msg.pqRatchet spqrMsgIdx with
    | none => simp [hsp, DY.Traceful.run_failure] at h2
    | some sk =>
      simp only [hsp] at h2
      obtain ⟨_, _, h4, _⟩ := run_bind_some h2
      obtain ⟨pqSalt, _, h6, _⟩ := run_bind_some h4
      obtain ⟨_, h7, _, _⟩ := run_bind_some h6
      obtain ⟨_, hmac, _⟩ := run_verifyMacAndDecrypt_props h7
      rw [hmac]; exact macLenOk_computeMac _ _ _ _

/-- Steps that preserve `TraceShiftSafe` (all shiftable steps except `compromisePQSPK` /
`invertDH` / `invertKEM`, which `checkEventsCompat` excludes). -/
@[expose] def IsCleanShiftStep (s : Step) : Prop :=
  IsShiftableStep s ∧
  (∀ b idx, s ≠ .compromisePQSPK b idx) ∧
  (∀ h, s ≠ .invertDH h) ∧
  (∀ h, s ≠ .invertKEM h)

/-- Every `.network msg` step in `ss` carries a `StrictShiftSafe` message. -/
@[expose] def StepsNetSafe (ss : List Step) : Prop :=
  ∀ s ∈ ss, ∀ msg, s = .network msg → StrictShiftSafe msg

theorem stepsNetSafe_nil : StepsNetSafe [] := fun _ h => nomatch h

theorem stepsNetSafe_cons {s : Step} {ss : List Step} :
    StepsNetSafe (s :: ss) ↔ (∀ msg, s = .network msg → StrictShiftSafe msg) ∧ StepsNetSafe ss := by
  constructor
  · intro h; exact ⟨fun msg hm => h s List.mem_cons_self msg hm,
      fun x hx => h x (List.mem_cons_of_mem _ hx)⟩
  · intro ⟨h1, h2⟩ x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h1
    · exact h2 x hx'

theorem stepsNetSafe_append {ss₁ ss₂ : List Step} :
    StepsNetSafe (ss₁ ++ ss₂) ↔ StepsNetSafe ss₁ ∧ StepsNetSafe ss₂ := by
  constructor
  · intro h; exact ⟨fun x hx => h x (List.mem_append_left _ hx),
      fun x hx => h x (List.mem_append_right _ hx)⟩
  · intro ⟨h1, h2⟩ x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact h1 x hx1
    · exact h2 x hx2

theorem stepsNetSafe_of_no_network {ss : List Step}
    (h : ∀ s ∈ ss, ∀ msg, s ≠ .network msg) : StepsNetSafe ss :=
  fun s hs msg hm => False.elim (h s hs msg hm)

theorem traceShiftSafe_step {L₀ : Nat} {tr0 : ExecTrace} {s : Step}
    (hs : TraceShiftSafe L₀ tr0)
    (hcl : IsCleanShiftStep s)
    (hnet : ∀ msg, s = .network msg → StrictShiftSafe msg)
    (hok : s.cls ≠ .invisible → s.ok tr0 = true) :
    TraceShiftSafe L₀ (s.next tr0) := by
  cases s with
  | network msg =>
    have hn : (Step.network msg).next tr0 = ((DY.Network.sendMessage msg).run tr0).2.val := by
      unfold Step.next Step.toInput
      exact stepIn_next_eq DY.Network.reachability msg tr0
    rw [hn, (run_sendMessage_eq msg tr0).2]
    exact traceShiftSafe_append_net hs (hnet msg rfl)
  | registerIdentity _ | registerCorruptIdentity _ _
  | genSignedPrekey _ _ | genPQPrekey _ _ | genOneTimePrekey _
  | messageEncryptAbort _ _ => exact False.elim hcl.1
  | compromisePQSPK b idx => exact False.elim (hcl.2.1 b idx rfl)
  | invertDH h => exact False.elim (hcl.2.2.1 h rfl)
  | invertKEM h => exact False.elim (hcl.2.2.2 h rfl)
  | breakDH =>
    have hn : Step.breakDH.next tr0 = (DY.Libsignal.PQXDH.breakDH.run tr0).2.val := by
      unfold Step.next Step.toInput
      exact stepIn_next_eq DY.Libsignal.PQXDH.breakDH.reachability () tr0
    rw [hn]; unfold DY.Libsignal.PQXDH.breakDH
    rw [(run_logEvent_eq PQXDHEvent.BrokenDH tr0).2]
    exact traceShiftSafe_append_pqEv hs trivial
  | breakKEM =>
    have hn : Step.breakKEM.next tr0 = (DY.Libsignal.PQXDH.breakKEM.run tr0).2.val := by
      unfold Step.next Step.toInput
      exact stepIn_next_eq DY.Libsignal.PQXDH.breakKEM.reachability () tr0
    rw [hn]; unfold DY.Libsignal.PQXDH.breakKEM
    rw [(run_logEvent_eq PQXDHEvent.BrokenKEM tr0).2]
    exact traceShiftSafe_append_pqEv hs trivial
  | aliceStart a b idI regB bh =>
    have ho : ((DY.Libsignal.Composed.aliceStart a b idI regB bh).run tr0).1.isSome = true := by
      have := hok (by simp [Step.cls])
      unfold Step.ok Step.toInput at this
      rwa [stepIn_ok_eq DY.Libsignal.Composed.aliceStart.reachability (a, b, idI, regB, bh) tr0] at this
    obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp ho
    have hn : (Step.aliceStart a b idI regB bh).next tr0 =
        ((DY.Libsignal.Composed.aliceStart a b idI regB bh).run tr0).2.val := by
      unfold Step.next Step.toInput
      exact stepIn_next_eq DY.Libsignal.Composed.aliceStart.reachability (a, b, idI, regB, bh) tr0
    rw [hn]
    unfold DY.Libsignal.Composed.aliceStart at hrun ⊢
    obtain ⟨o, hhs, hrest, htr1⟩ := run_bind_some hrun
    have hhs_props : TraceShiftSafe L₀ ((DY.Libsignal.PQXDH.aliceHandshake a b idI regB bh).run tr0).2.val ∧
        StrictShiftSafe o.ikA ∧ StrictShiftSafe o.ikB ∧ StrictShiftSafe o.spk ∧
        StrictShiftSafe o.pqpk ∧ (∀ x, o.opk = some x → StrictShiftSafe x) ∧
        StrictShiftSafe o.ek ∧ StrictShiftSafe o.ct ∧
        StrictShiftSafe o.keys.rk ∧ StrictShiftSafe o.keys.ck ∧ StrictShiftSafe o.keys.pqr := by
      unfold DY.Libsignal.PQXDH.aliceHandshake at hhs ⊢
      obtain ⟨ikA, h1, h2, ht1⟩ := run_bind_some hhs
      obtain ⟨hStIk, htr_ik⟩ := run_getKey_some h1; rw [htr_ik] at h2 ht1
      have hikA_s : StrictShiftSafe ikA := (hs.pqSt_safe _ _ hStIk).2.2 (by intro h; cases h)
      obtain ⟨⟨ikB, vkB⟩, h3, h4, ht2⟩ := run_bind_some h2
      obtain ⟨⟨hon, hEvAt⟩, htr_id⟩ := run_lookupIdentity_some h3; rw [htr_id] at h4 ht2
      have hikB_s : StrictShiftSafe ikB := (hs.pqEv_safe _ _ hEvAt).1
      obtain ⟨spk, h5, h6, ht3⟩ := run_bind_some h4
      obtain ⟨hSpkNet, htr_spk⟩ := run_receiveMessage_some h5; rw [htr_spk] at h6 ht3
      have hspk_s := hs.net_safe _ _ hSpkNet
      obtain ⟨spkSig, h7, h8, ht4⟩ := run_bind_some h6
      obtain ⟨_, htr_ss⟩ := run_receiveMessage_some h7; rw [htr_ss] at h8 ht4
      obtain ⟨pqpk, h9, h10, ht5⟩ := run_bind_some h8
      obtain ⟨hPqNet, htr_pq⟩ := run_receiveMessage_some h9; rw [htr_pq] at h10 ht5
      have hpqpk_s := hs.net_safe _ _ hPqNet
      obtain ⟨pqpkSig, h11, h12, ht6⟩ := run_bind_some h10
      obtain ⟨_, htr_ps⟩ := run_receiveMessage_some h11; rw [htr_ps] at h12 ht6
      obtain ⟨_, h13, h14, ht7⟩ := run_bind_some h12
      obtain ⟨_, htr_g1⟩ := run_guard_some h13; rw [htr_g1] at h14 ht7
      obtain ⟨_, h15, h16, ht8⟩ := run_bind_some h14
      obtain ⟨_, htr_g2⟩ := run_guard_some h15; rw [htr_g2] at h16 ht8
      have htail_a : ∀ (opk : Option DY.Bytes), (∀ x, opk = some x → StrictShiftSafe x) →
          let rest : Traceful DY.Libsignal.PQXDH.AliceHandshakeOut := do
            let ek ← DY.Random.genRand 32
            guard (!DY.X25519.x25519LowOrder spk)
            guard (opk.all fun o => !DY.X25519.x25519LowOrder o)
            let entropy ← DY.Random.genRand 32
            let (ct, keys) := aliceAgreement ikA ek ikB spk pqpk opk entropy
            pure { ikA := DY.DiffieHellman.dhPk ikA, ikB, spk, pqpk, opk, ek := DY.DiffieHellman.dhPk ek, ct, keys }
          (rest.run tr0).1 = some o →
          TraceShiftSafe L₀ (rest.run tr0).2.val ∧
          StrictShiftSafe o.ikA ∧ StrictShiftSafe o.ikB ∧ StrictShiftSafe o.spk ∧
          StrictShiftSafe o.pqpk ∧ (∀ x, o.opk = some x → StrictShiftSafe x) ∧
          StrictShiftSafe o.ek ∧ StrictShiftSafe o.ct ∧
          StrictShiftSafe o.keys.rk ∧ StrictShiftSafe o.keys.ck ∧ StrictShiftSafe o.keys.pqr := by
        intro opk hopk_s rest h18
        obtain ⟨ekSk, h19, h20, ht10⟩ := run_bind_some h18
        have hgr1 := run_genRand_eq 32 tr0
        rw [hgr1.1] at h19; injection h19 with hekSk; subst hekSk
        rw [hgr1.2] at h20 ht10
        obtain ⟨_, h21, h22, ht11⟩ := run_bind_some h20
        obtain ⟨_, htr_g3⟩ := run_guard_some h21; rw [htr_g3] at h22 ht11
        obtain ⟨_, h23, h24, ht12⟩ := run_bind_some h22
        obtain ⟨_, htr_g4⟩ := run_guard_some h23; rw [htr_g4] at h24 ht12
        obtain ⟨ent, h25, h26, ht13⟩ := run_bind_some h24
        have hgr2 := run_genRand_eq 32 (tr0.append (RndE 32))
        rw [hgr2.1] at h25; injection h25 with hent; subst hent
        rw [hgr2.2] at h26 ht13
        rw [DY.Traceful.run_pure] at h26 ht13
        injection h26 with ho_eq; subst ho_eq
        have hs2 : TraceShiftSafe L₀ ((tr0.append (RndE 32)).append (RndE 32)) :=
          traceShiftSafe_append_rnd 32 (traceShiftSafe_append_rnd 32 hs)
        have hek_s : StrictShiftSafe (randTerm tr0.length 32) :=
          strictShiftSafe_randTerm_of_ge18 (Nat.le_trans hs.hL0 hs.len_ge)
        have hke_s : StrictShiftSafe (randTerm (tr0.append (RndE 32)).length 32) :=
          strictShiftSafe_randTerm_of_ge18
            (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; have := hs.hL0; have := hs.len_ge; omega)
        have hct_s := strictShiftSafe_kemEncap hpqpk_s hke_s
        have hss_s := strictShiftSafe_kemSS hpqpk_s hke_s
        have hkeys_s := strictShiftSafe_pqxdhKdf (strictShiftSafe_pqxdhIkm
          (strictShiftSafe_agree hspk_s hikA_s) (strictShiftSafe_agree hikB_s hek_s)
          (strictShiftSafe_agree hspk_s hek_s)
          (fun x hx => by
            obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
            exact strictShiftSafe_agree (hopk_s y hy) hek_s)
          hss_s)
        refine ⟨by rw [ht10, ht11, ht12, ht13]; exact hs2,
          strictShiftSafe_dhPk.mpr hikA_s, hikB_s, hspk_s, hpqpk_s, hopk_s,
          strictShiftSafe_dhPk.mpr hek_s, hct_s, hkeys_s.1, hkeys_s.2.1, hkeys_s.2.2⟩
      rw [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8]
      cases hbo : bh.opk with
      | none =>
        simp only [hbo] at h16 ⊢
        rw [DY.Traceful.run_bind, DY.Traceful.run_pure] at h16 ⊢; dsimp only at h16 ⊢
        exact htail_a none (fun _ h => by cases h) h16
      | some i =>
        simp only [hbo] at h16 ⊢
        obtain ⟨x, hx, h17, htx⟩ := run_bind_some h16
        obtain ⟨hxNet, htrx⟩ := run_receiveMessage_some hx
        rw [htrx] at h17 htx
        rw [htx]
        rw [DY.Traceful.run_bind, DY.Traceful.run_pure] at h17 ⊢; dsimp only at h17 ⊢
        exact htail_a (some x) (fun y hy => by injection hy with h; subst h; exact hs.net_safe _ _ hxNet) h17
    set tr1 := ((DY.Libsignal.PQXDH.aliceHandshake a b idI regB bh).run tr0).2.val
    obtain ⟨dhs, hgr, htail1, htr2⟩ := run_bind_some hrest
    have hgen := run_genRand_eq 32 tr1
    rw [hgen.1] at hgr; injection hgr with hdhs; subst hdhs
    rw [hgen.2] at htail1 htr2
    have hdhs_s : StrictShiftSafe (randTerm tr1.length 32) :=
      strictShiftSafe_randTerm_of_ge18 (Nat.le_trans hhs_props.1.hL0 hhs_props.1.len_ge)
    have hst_s := trStateStrictSafe_initAliceState (peer := b)
      (strictShiftSafe_serializedIk hhs_props.2.1) (strictShiftSafe_serializedIk hhs_props.2.2.1)
      hdhs_s hhs_props.2.2.2.1 hhs_props.2.2.2.2.2.2.2.2.1
      hhs_props.2.2.2.2.2.2.2.2.2.1 hhs_props.2.2.2.2.2.2.2.2.2.2
    obtain ⟨_, hsm1, htail2, htr3⟩ := run_bind_some htail1
    rw [(run_sendMessage_eq o.ek _).2] at htail2 htr3
    obtain ⟨_, hsm2, htail3, htr4⟩ := run_bind_some htail2
    rw [(run_sendMessage_eq o.ct _).2] at htail3 htr4
    obtain ⟨doneIdx, htl, htail4, htr5⟩ := run_bind_some htail3
    rw [(run_traceLength_eq _).2] at htail4 htr5
    obtain ⟨_, hle1, htail5, htr6⟩ := run_bind_some htail4
    rw [(run_logEvent_eq (PQXDHEvent.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys) _).2] at htail5 htr6
    obtain ⟨_, hle2, htail6, htr7⟩ := run_bind_some htail5
    rw [(run_logEvent_eq (TREvent.InitSession a b (DY.DiffieHellman.dhPk (randTerm tr1.length 32)) o.spk) _).2] at htail6 htr7
    obtain ⟨_, hle3, hst_run, htr8⟩ := run_bind_some htail6
    rw [(run_logEvent_eq (ComposedEvent.HandshakeSession _ doneIdx) _).2] at hst_run htr8
    rw [htr1, htr2, htr3, htr4, htr5, htr6, htr7, htr8, (run_storeLocalState_eq a _ _).2]
    exact traceShiftSafe_append_trSt
      (traceShiftSafe_append_cEv
        (traceShiftSafe_append_trEv
          (traceShiftSafe_append_pqEv
            (traceShiftSafe_append_net
              (traceShiftSafe_append_net
                (traceShiftSafe_append_rnd 32 hhs_props.1)
                hhs_props.2.2.2.2.2.2.1)
              hhs_props.2.2.2.2.2.2.2.1)
            ⟨hhs_props.2.1, hhs_props.2.2.1, hhs_props.2.2.2.1, hhs_props.2.2.2.2.1,
             hhs_props.2.2.2.2.2.1, hhs_props.2.2.2.2.2.2.1, hhs_props.2.2.2.2.2.2.2.1,
             hhs_props.2.2.2.2.2.2.2.2.1, hhs_props.2.2.2.2.2.2.2.2.2.1, hhs_props.2.2.2.2.2.2.2.2.2.2⟩)
          trivial))
      hst_s
  | bobStart b a kh regA mh pqIdx spqrMsgIdx =>
    have ho : ((DY.Libsignal.Composed.bobStart b a kh regA mh pqIdx spqrMsgIdx).run tr0).1.isSome = true := by
      have := hok (by simp [Step.cls])
      unfold Step.ok Step.toInput at this
      rwa [stepIn_ok_eq DY.Libsignal.Composed.bobStart.reachability (b, a, kh, regA, mh, pqIdx, spqrMsgIdx) tr0] at this
    obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp ho
    have hn : (Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr0 =
        ((DY.Libsignal.Composed.bobStart b a kh regA mh pqIdx spqrMsgIdx).run tr0).2.val := by
      unfold Step.next Step.toInput
      exact stepIn_next_eq DY.Libsignal.Composed.bobStart.reachability (b, a, kh, regA, mh, pqIdx, spqrMsgIdx) tr0
    rw [hn]
    unfold DY.Libsignal.Composed.bobStart at hrun ⊢
    obtain ⟨o, hhs, hrest, htr1⟩ := run_bind_some hrun
    have hhs_props : ((DY.Libsignal.PQXDH.bobHandshake b a kh regA mh.ek mh.ct).run tr0).2.val = tr0 ∧
        StrictShiftSafe o.ikB ∧ StrictShiftSafe o.ikA ∧ StrictShiftSafe o.spk ∧
        StrictShiftSafe o.spkSk ∧ StrictShiftSafe o.pqpk ∧
        (∀ x, o.opk = some x → StrictShiftSafe x) ∧ StrictShiftSafe o.ek ∧ StrictShiftSafe o.ct ∧
        StrictShiftSafe o.keys.rk ∧ StrictShiftSafe o.keys.ck ∧ StrictShiftSafe o.keys.pqr := by
      unfold DY.Libsignal.PQXDH.bobHandshake at hhs ⊢
      obtain ⟨ikB, h1, h2, ht1⟩ := run_bind_some hhs
      obtain ⟨hStIk, htr_ik⟩ := run_getKey_some h1; rw [htr_ik] at h2 ht1
      have hikB_s : StrictShiftSafe ikB := (hs.pqSt_safe _ _ hStIk).2.2 (by intro h; cases h)
      obtain ⟨spk, h3, h4, ht2⟩ := run_bind_some h2
      obtain ⟨hStSpk, htr_spk⟩ := run_getKey_some h3; rw [htr_spk] at h4 ht2
      have hspk_s : StrictShiftSafe spk := (hs.pqSt_safe _ _ hStSpk).2.2 (by intro h; cases h)
      obtain ⟨pqsk, h5, h6, ht3⟩ := run_bind_some h4
      obtain ⟨hStPq, htr_pq⟩ := run_getKey_some h5; rw [htr_pq] at h6 ht3
      have hpqsk_eq : pqsk = randTerm 16 64 := (hs.pqSt_safe _ _ hStPq).1 rfl
      subst hpqsk_eq
      have htail_b : ∀ (opkSk : Option DY.Bytes), (∀ x, opkSk = some x → StrictShiftSafe x) →
          let rest : Traceful DY.Libsignal.PQXDH.BobHandshakeOut := do
            let (ikA, _) ← lookupIdentity a regA
            let ek ← DY.Network.receiveMessage mh.ek
            let ct ← DY.Network.receiveMessage mh.ct
            guard (DY.X25519.isCanonicalKey ek)
            let some keys := bobAgreement ikB spk (randTerm 16 64) opkSk ikA ek ct | failure
            pure { ikB := DY.DiffieHellman.dhPk ikB, ikA, spk := DY.DiffieHellman.dhPk spk,
                   pqpk := DY.PQKem.kemPk (randTerm 16 64), opk := opkSk.map DY.DiffieHellman.dhPk,
                   ek, ct, spkSk := spk, keys }
          (rest.run tr0).1 = some o →
          (rest.run tr0).2.val = tr0 ∧
          StrictShiftSafe o.ikB ∧ StrictShiftSafe o.ikA ∧ StrictShiftSafe o.spk ∧
          StrictShiftSafe o.spkSk ∧ StrictShiftSafe o.pqpk ∧
          (∀ x, o.opk = some x → StrictShiftSafe x) ∧ StrictShiftSafe o.ek ∧ StrictShiftSafe o.ct ∧
          StrictShiftSafe o.keys.rk ∧ StrictShiftSafe o.keys.ck ∧ StrictShiftSafe o.keys.pqr := by
        intro opkSk hopk_s rest h8
        obtain ⟨⟨ikA, _⟩, h9, h10, ht5⟩ := run_bind_some h8
        obtain ⟨⟨_, hEvAt⟩, htr_id⟩ := run_lookupIdentity_some h9; rw [htr_id] at h10 ht5
        have hikA_s : StrictShiftSafe ikA := (hs.pqEv_safe _ _ hEvAt).1
        obtain ⟨ek, h11, h12, ht6⟩ := run_bind_some h10
        obtain ⟨hEkNet, htr_ek⟩ := run_receiveMessage_some h11; rw [htr_ek] at h12 ht6
        have hek_s := hs.net_safe _ _ hEkNet
        obtain ⟨ct, h13, h14, ht7⟩ := run_bind_some h12
        obtain ⟨hCtNet, htr_ct⟩ := run_receiveMessage_some h13; rw [htr_ct] at h14 ht7
        have hct_s := hs.net_safe _ _ hCtNet
        obtain ⟨_, h15, h16, ht8⟩ := run_bind_some h14
        obtain ⟨_, htr_g⟩ := run_guard_some h15; rw [htr_g] at h16 ht8
        unfold bobAgreement at h16
        rw [show (pure _ : Option HandshakeKeys) = some _ from rfl] at h16
        dsimp only at h16
        rw [DY.Traceful.run_pure] at h16
        injection h16 with h16'; subst h16'
        have hss_s : StrictShiftSafe ((DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap (randTerm 16 64) ct)).getD
            (DY.PQKem.kemRejKey (randTerm 16 64) ct)) := by
          cases hdec : DY.PQKem.kemDecap (randTerm 16 64) ct with
          | none => exact strictShiftSafe_kemRej_16 hct_s
          | some ss => exact strictShiftSafe_kemDecap hdec hct_s
        have hkeys_s := strictShiftSafe_pqxdhKdf (strictShiftSafe_pqxdhIkm
          (strictShiftSafe_agree hikA_s hspk_s) (strictShiftSafe_agree hek_s hikB_s)
          (strictShiftSafe_agree hek_s hspk_s)
          (fun x hx => by
            obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
            exact strictShiftSafe_agree hek_s (hopk_s y hy))
          hss_s)
        refine ⟨by rw [ht5, ht6, ht7, ht8]; unfold bobAgreement; rw [show (pure _ : Option HandshakeKeys) = some _ from rfl]; dsimp only; rw [DY.Traceful.run_pure],
          strictShiftSafe_dhPk.mpr hikB_s, hikA_s, strictShiftSafe_dhPk.mpr hspk_s, hspk_s,
          strictShiftSafe_kemPk_16,
          fun x hx => by
            obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
            exact strictShiftSafe_dhPk.mpr (hopk_s y hy),
          hek_s, hct_s, hkeys_s.1, hkeys_s.2.1, hkeys_s.2.2⟩
      rw [ht1, ht2, ht3]
      cases hko : kh.opk with
      | none =>
        simp only [hko] at h6 ⊢
        rw [DY.Traceful.run_bind, DY.Traceful.run_pure] at h6 ⊢; dsimp only at h6 ⊢
        exact htail_b none (fun _ h => by cases h) h6
      | some i =>
        simp only [hko] at h6 ⊢
        obtain ⟨x, hx, h7, htx⟩ := run_bind_some h6
        obtain ⟨hStOpk, htrx⟩ := run_getKey_some hx
        rw [htrx] at h7 htx
        rw [htx]
        rw [DY.Traceful.run_bind, DY.Traceful.run_pure] at h7 ⊢; dsimp only at h7 ⊢
        exact htail_b (some x) (fun y hy => by injection hy with h; subst h; exact (hs.pqSt_safe _ _ hStOpk).2.2 (by intro h; cases h)) h7
    rw [hhs_props.1] at hrest htr1
    obtain ⟨msg, hrm, hrest2, htr2⟩ := run_bind_some hrest
    obtain ⟨⟨raw, hrawNet, hp_msg⟩, htr_rm⟩ := run_receiveSignalMsg_props hrm
    rw [htr_rm] at hrest2 htr2
    have hmsg_s := strictShiftSafe_parseTrSignalMsg hp_msg (hs.net_safe _ _ hrawNet)
    have hst0_s := trStateStrictSafe_initBobState (peer := a)
      (strictShiftSafe_serializedIk hhs_props.2.1) (strictShiftSafe_serializedIk hhs_props.2.2.1)
      hhs_props.2.2.2.2.1 hmsg_s.2.2.1 hhs_props.2.2.2.2.2.2.2.2.2.1
      hhs_props.2.2.2.2.2.2.2.2.2.2.1 hhs_props.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨pending, hdec, hrest3, htr3⟩ := run_bind_some hrest2
    obtain ⟨hs_dec, hpst_s, hpmsg_eq, hck_s, hc'_rk, hc'_ck, hspqr'_s, hppt_s, _⟩ :=
      run_decryptInMemory_props hs hst0_s hmsg_s hdec
    set trD := ((decryptInMemory _ msg pqIdx spqrMsgIdx).run tr0).2.val
    have htail_c : ∀ trO, TraceShiftSafe L₀ trO →
        let rest : Traceful Nat := do
          let doneIdx ← DY.Libsignal.TripleRatchet.traceLength
          DY.ProtocolEvent.logEvent (PQXDHEvent.BobDone b a o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys)
          pending.logRatchet b
          DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (pending.st.sessionInfo b) doneIdx)
          pending.commit b
        (rest.run trO).1.isSome = true →
        TraceShiftSafe L₀ (rest.run trO).2.val := by
      intro trO hsO rest hro
      obtain ⟨_, hro'⟩ := Option.isSome_iff_exists.mp hro
      obtain ⟨l, _, hrest5, htr5⟩ := run_bind_some hro'
      rw [(run_traceLength_eq trO).2] at hrest5 htr5
      obtain ⟨_, _, hrest6, htr6⟩ := run_bind_some hrest5
      rw [(run_logEvent_eq (PQXDHEvent.BobDone b a o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys) trO).2] at hrest6 htr6
      have hs_bd : TraceShiftSafe L₀ (trO.append (EvE (.BobDone b a o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys))) :=
        traceShiftSafe_append_pqEv hsO
          ⟨hhs_props.2.1, hhs_props.2.2.1, hhs_props.2.2.2.1, hhs_props.2.2.2.2.2.1,
           hhs_props.2.2.2.2.2.2.1, hhs_props.2.2.2.2.2.2.2.1, hhs_props.2.2.2.2.2.2.2.2.1,
           hhs_props.2.2.2.2.2.2.2.2.2.1, hhs_props.2.2.2.2.2.2.2.2.2.2.1, hhs_props.2.2.2.2.2.2.2.2.2.2.2⟩
      obtain ⟨_, _, hrest7, htr7⟩ := run_bind_some hrest6
      have hs_lr := (traceShiftSafe_pending_logRatchet (me := b) (p := pending) hs_bd).2
      obtain ⟨_, _, _, htr8⟩ := run_bind_some hrest7
      rw [(run_logEvent_eq (ComposedEvent.HandshakeSession (pending.st.sessionInfo b) l) _).2] at htr8
      rw [htr5, htr6, htr7, htr8]
      exact traceShiftSafe_pending_commit (traceShiftSafe_append_cEv hs_lr)
        hpst_s (by rw [hpmsg_eq]; exact hmsg_s.2.2.1) hck_s hc'_rk hc'_ck hspqr'_s hppt_s
    rw [htr1, htr2, htr3]
    cases hop : o.opk with
    | none =>
      simp only [hop] at hrest3 ⊢
      have hro : ((do
          let doneIdx ← DY.Libsignal.TripleRatchet.traceLength
          DY.ProtocolEvent.logEvent (PQXDHEvent.BobDone b a o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys)
          pending.logRatchet b
          DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (pending.st.sessionInfo b) doneIdx)
          pending.commit b).run trD).1.isSome = true := by rw [hop, hrest3]; rfl
      have hfin := htail_c trD hs_dec hro
      rw [hop] at hfin; exact hfin
    | some pk =>
      simp only [hop] at hrest3 ⊢
      obtain ⟨_, hg, h3', ht_opk1⟩ := run_bind_some hrest3
      obtain ⟨_, htr_g⟩ := run_guardTrace_some hg; rw [htr_g] at h3' ht_opk1
      obtain ⟨_, _, h4', ht_opk2⟩ := run_bind_some h3'
      rw [(run_logEvent_eq (PQXDHEvent.OPKUsed b pk) trD).2] at h4' ht_opk2
      rw [ht_opk1, ht_opk2]
      have hro : ((do
          let doneIdx ← DY.Libsignal.TripleRatchet.traceLength
          DY.ProtocolEvent.logEvent (PQXDHEvent.BobDone b a o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys)
          pending.logRatchet b
          DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (pending.st.sessionInfo b) doneIdx)
          pending.commit b).run (trD.append (EvE (.OPKUsed b pk)))).1.isSome = true := by
        rw [hop, h4']; rfl
      have hfin := htail_c (trD.append (EvE (.OPKUsed b pk))) (traceShiftSafe_append_pqEv hs_dec trivial) hro
      rw [hop] at hfin; exact hfin
  | messageEncrypt me stateIdx coinsLen pqIdx =>
    have ho : ((DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx coinsLen pqIdx).run tr0).1.isSome = true := by
      have := hok (by simp [Step.cls])
      unfold Step.ok Step.toInput at this
      rwa [stepIn_ok_eq DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, stateIdx, coinsLen, pqIdx) tr0] at this
    obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp ho
    have hn : (Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr0 =
        ((DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx coinsLen pqIdx).run tr0).2.val := by
      unfold Step.next Step.toInput
      exact stepIn_next_eq DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, stateIdx, coinsLen, pqIdx) tr0
    rw [hn]
    unfold DY.Libsignal.TripleRatchet.messageEncrypt at hrun ⊢
    obtain ⟨st, h1, h2, ht1⟩ := run_bind_some hrun
    obtain ⟨hSt, htr_st⟩ := run_getLocalState_some h1; rw [htr_st] at h2 ht1
    have hst_s := hs.trSt_safe _ _ hSt
    obtain ⟨_, h3, h4, ht2⟩ := run_bind_some h2
    obtain ⟨_, htr_g⟩ := run_guard_some h3; rw [htr_g] at h4 ht2
    obtain ⟨m, h5, h6, ht3⟩ := run_bind_some h4
    have hgr1 := run_genRand_eq 32 tr0
    rw [hgr1.1] at h5; injection h5 with hm; subst hm
    rw [hgr1.2] at h6 ht3
    have hm_s : StrictShiftSafe (randTerm tr0.length 32) :=
      strictShiftSafe_randTerm_of_ge18 (Nat.le_trans hs.hL0 hs.len_ge)
    have hs1 := traceShiftSafe_append_rnd 32 hs
    obtain ⟨coins, h7, h8, ht4⟩ := run_bind_some h6
    have hgr2 := run_genRand_eq coinsLen (tr0.append (RndE 32))
    rw [hgr2.1] at h7; injection h7 with hc; subst hc
    rw [hgr2.2] at h8 ht4
    have hc_s : StrictShiftSafe (randTerm (tr0.append (RndE 32)).length coinsLen) :=
      strictShiftSafe_randTerm_of_ge18 (Nat.le_trans hs1.hL0 hs1.len_ge)
    have hs2 := traceShiftSafe_append_rnd coinsLen hs1
    have hspqr := strictShiftSafe_spqrSend hst_s.2.2.2.2.2.2.1 hc_s
    obtain ⟨_, h9, h10, ht5⟩ := run_bind_some h8
    rw [(run_sendMessage_eq _ ((tr0.append (RndE 32)).append (RndE coinsLen))).2] at h10 ht5
    have hs3 := traceShiftSafe_append_net hs2 hspqr.2.1
    obtain ⟨pqSalt, h11, h12, ht6⟩ := run_bind_some h10
    obtain ⟨hpqNet, htr_pq⟩ := run_receiveMessage_some h11; rw [htr_pq] at h12 ht6
    have hpq_s := hs3.net_safe _ _ hpqNet
    have hkc := strictShiftSafe_kdfCk hst_s.2.2.2.2.1
    have hmk := strictShiftSafe_trMsgKeys hpq_s hkc.2
    have hct := strictShiftSafe_sym.mpr ⟨hmk.1, hmk.2.2, hm_s⟩
    have hwire := strictShiftSafe_trHonestWireMsg st.ns st.pn
      (strictShiftSafe_dhPk.mpr hst_s.2.2.2.1) hct hspqr.2.2
    have hmac := strictShiftSafe_computeMac hmk.2.1 hst_s.1 hst_s.2.1 hwire
    have hst'_s : TRStateStrictSafe { st with cks := (kdfCk st.cks).1, ns := st.ns + 1, spqr := (DY.Spqr.spqrSend st.spqr _).1 } :=
      ⟨hst_s.1, hst_s.2.1, hst_s.2.2.1, hst_s.2.2.2.1, hkc.1, hst_s.2.2.2.2.2.1, hspqr.1, hst_s.2.2.2.2.2.2.2⟩
    obtain ⟨_, h13, h14, ht7⟩ := run_bind_some h12
    rw [(run_logEvent_eq (TREvent.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns (randTerm tr0.length 32)) _).2] at h14 ht7
    have hs4 := traceShiftSafe_append_trEv
      (ev := TREvent.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns (randTerm tr0.length 32))
      hs3 ⟨strictShiftSafe_dhPk.mpr hst_s.2.2.2.1, hm_s⟩
    obtain ⟨_, h15, h16, ht8⟩ := run_bind_some h14
    have hs5 := traceShiftSafe_logMessageKeyAndStore
      (me := me) (s := st.sessionInfo me) (dir := .sender) (seed := (kdfCk st.cks).2)
      (pqSalt := pqSalt) (n := st.ns) (rIdx := st.rIdx) (parentIdx := stateIdx) hs4 hst'_s
    rw [ht1, ht2, ht3, ht4]
    dsimp only [DY.Spqr.spqrSend]
    rw [ht5]; dsimp only [kdfCk]
    rw [ht6, ht7, ht8, (run_sendMessage_eq _ _).2]
    exact traceShiftSafe_append_net hs5 (strictShiftSafe_concat.mpr ⟨hwire, hmac⟩)
  | messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx =>
    have ho : ((DY.Libsignal.TripleRatchet.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).run tr0).1.isSome = true := by
      have := hok (by simp [Step.cls])
      unfold Step.ok Step.toInput at this
      rwa [stepIn_ok_eq DY.Libsignal.TripleRatchet.messageDecrypt.reachability (me, stateIdx, msgIdx, pqIdx, spqrMsgIdx) tr0] at this
    obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp ho
    have hn : (Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).next tr0 =
        ((DY.Libsignal.TripleRatchet.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).run tr0).2.val := by
      unfold Step.next Step.toInput
      exact stepIn_next_eq DY.Libsignal.TripleRatchet.messageDecrypt.reachability (me, stateIdx, msgIdx, pqIdx, spqrMsgIdx) tr0
    rw [hn]
    unfold DY.Libsignal.TripleRatchet.messageDecrypt at hrun ⊢
    obtain ⟨st, h1, h2, ht1⟩ := run_bind_some hrun
    obtain ⟨hSt, htr_st⟩ := run_getLocalState_some h1; rw [htr_st] at h2 ht1
    obtain ⟨msg, h3, h4, ht2⟩ := run_bind_some h2
    obtain ⟨⟨raw, hrawNet, hp_msg⟩, htr_rm⟩ := run_receiveSignalMsg_props h3; rw [htr_rm] at h4 ht2
    have hmsg_s := strictShiftSafe_parseTrSignalMsg hp_msg (hs.net_safe _ _ hrawNet)
    obtain ⟨pending, hdec, h5, ht3⟩ := run_bind_some h4
    obtain ⟨hs_dec, hpst_s, hpmsg_eq, hck_s, hc'_rk, hc'_ck, hspqr'_s, hppt_s, _⟩ :=
      run_decryptInMemory_props hs (hs.trSt_safe _ _ hSt) hmsg_s hdec
    obtain ⟨_, hlr, hcom, ht4⟩ := run_bind_some h5
    rw [ht1, ht2, ht3, ht4]
    exact traceShiftSafe_pending_commit
      (traceShiftSafe_pending_logRatchet (me := me) (p := pending) hs_dec).2
      hpst_s (by rw [hpmsg_eq]; exact hmsg_s.2.2.1) hck_s hc'_rk hc'_ck hspqr'_s hppt_s
  | messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx =>
    have ho : ((DY.Libsignal.TripleRatchet.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).run tr0).1.isSome = true := by
      have := hok (by simp [Step.cls])
      unfold Step.ok Step.toInput at this
      rwa [stepIn_ok_eq DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability (me, stateIdx, msgIdx, skIdx, pqIdx, spqrMsgIdx) tr0] at this
    obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp ho
    have hn : (Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).next tr0 =
        ((DY.Libsignal.TripleRatchet.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).run tr0).2.val := by
      unfold Step.next Step.toInput
      exact stepIn_next_eq DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability (me, stateIdx, msgIdx, skIdx, pqIdx, spqrMsgIdx) tr0
    rw [hn]
    unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped at hrun ⊢
    obtain ⟨st, h1, h2, ht1⟩ := run_bind_some hrun
    obtain ⟨hSt, htr_st⟩ := run_getLocalState_some h1; rw [htr_st] at h2 ht1
    have hst_s := hs.trSt_safe _ _ hSt
    obtain ⟨msg, h3, h4, ht2⟩ := run_bind_some h2
    obtain ⟨⟨raw, hrawNet, hp_msg⟩, htr_rm⟩ := run_receiveSignalMsg_props h3; rw [htr_rm] at h4 ht2
    have hmsg_s := strictShiftSafe_parseTrSignalMsg hp_msg (hs.net_safe _ _ hrawNet)
    obtain ⟨evSk, h5, h6, ht3⟩ := run_bind_some h4
    have hge_tr : ((DY.getEntry skIdx : Traceful (DY.ProtocolEvent.ExecEntryT TREvent)).run tr0).2.val = tr0 := by
      simp [DY.getEntry_eq_1, DY.Traceful.run_mk]
    rw [hge_tr] at h6 ht3
    cases hev : evSk.ev with
    | SkippedKeyStored s pk n seed rIdx srcIdx =>
      simp only [hev] at h6 ht3
      obtain ⟨_, h7, h8, ht4⟩ := run_bind_some h6
      obtain ⟨hgd, htr_g1⟩ := run_guard_some h7; rw [htr_g1] at h8 ht4
      obtain ⟨_, h9, h10, ht5⟩ := run_bind_some h8
      obtain ⟨_, htr_gt⟩ := run_guardTrace_some h9; rw [htr_gt] at h10 ht5
      rw [ht1, ht2, ht3, ht4, ht5]
      cases hsp : DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with
      | none => simp [hsp, DY.Traceful.run_failure] at h10
      | some sk =>
        rcases sk with ⟨spqr', key⟩
        simp only [hsp] at h10 ⊢
        obtain ⟨hspqr', hkey⟩ := strictShiftSafe_spqrRecv hst_s.2.2.2.2.2.2.1 hmsg_s.2.2.2.2 hsp
        obtain ⟨_, h11, h12, ht6⟩ := run_bind_some h10
        rw [(run_sendMessage_eq key tr0).2] at h12 ht6
        have hs1 := traceShiftSafe_append_net hs hkey
        obtain ⟨pqSalt, h13, h14, ht7⟩ := run_bind_some h12
        obtain ⟨_, htr_pq⟩ := run_receiveMessage_some h13; rw [htr_pq] at h14 ht7
        obtain ⟨pt, h15, h16, ht8⟩ := run_bind_some h14
        obtain ⟨htr_vmd, _, hdec_eq⟩ := run_verifyMacAndDecrypt_props h15; rw [htr_vmd] at h16 ht8
        have hpt_s := strictShiftSafe_symDec hdec_eq hmsg_s.2.2.2.1
        obtain ⟨_, h17, h18, ht9⟩ := run_bind_some h16
        rw [(run_logEvent_eq (TREvent.SkippedKeyUsed s skIdx) _).2] at h18 ht9
        obtain ⟨_, h19, h20, ht10⟩ := run_bind_some h18
        rw [(run_logEvent_eq (TREvent.Received me st.peer pk n pt) _).2] at h20 ht10
        rw [ht6, ht7, ht8, ht9, ht10]
        exact traceShiftSafe_logMessageKeyAndStore
          (traceShiftSafe_append_trEv (traceShiftSafe_append_trEv hs1 trivial)
            ⟨by rw [hgd.2.1]; exact hmsg_s.2.2.1, hpt_s⟩)
          ⟨hst_s.1, hst_s.2.1, hst_s.2.2.1, hst_s.2.2.2.1, hst_s.2.2.2.2.1,
           hst_s.2.2.2.2.2.1, hspqr', hst_s.2.2.2.2.2.2.2⟩
    | _ => simp only [hev, DY.Traceful.run_failure] at h6; cases h6
  | exposeKey me stateIdx k =>
    have ho : ((DY.Libsignal.TripleRatchet.exposeKey me stateIdx k).run tr0).1.isSome = true := by
      have := hok (by simp [Step.cls])
      unfold Step.ok Step.toInput at this
      rwa [stepIn_ok_eq DY.Libsignal.TripleRatchet.exposeKey.reachability (me, stateIdx, k) tr0] at this
    obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp ho
    have hn : (Step.exposeKey me stateIdx k).next tr0 =
        ((DY.Libsignal.TripleRatchet.exposeKey me stateIdx k).run tr0).2.val := by
      unfold Step.next Step.toInput
      exact stepIn_next_eq DY.Libsignal.TripleRatchet.exposeKey.reachability (me, stateIdx, k) tr0
    rw [hn]
    unfold DY.Libsignal.TripleRatchet.exposeKey at hrun ⊢
    obtain ⟨st, h1, h2, ht1⟩ := run_bind_some hrun
    obtain ⟨hSt, htr_st⟩ := run_getLocalState_some h1; rw [htr_st] at h2 ht1
    have hst_s := hs.trSt_safe _ _ hSt
    rw [ht1]
    cases k with
    | rk =>
      obtain ⟨_, _, _, ht2⟩ := run_bind_some h2
      rw [ht2, (run_logEvent_eq _ tr0).2, (run_sendMessage_eq st.rk _).2]
      exact traceShiftSafe_append_net (traceShiftSafe_append_trEv hs trivial) hst_s.2.2.1
    | dhs =>
      obtain ⟨_, _, _, ht2⟩ := run_bind_some h2
      rw [ht2, (run_logEvent_eq _ tr0).2, (run_sendMessage_eq st.dhs _).2]
      exact traceShiftSafe_append_net (traceShiftSafe_append_trEv hs trivial) hst_s.2.2.2.1
    | cks =>
      obtain ⟨_, _, _, ht2⟩ := run_bind_some h2
      rw [ht2, (run_logEvent_eq _ tr0).2, (run_sendMessage_eq st.cks _).2]
      exact traceShiftSafe_append_net (traceShiftSafe_append_trEv hs trivial) hst_s.2.2.2.2.1
    | ckr pk =>
      cases hfc : findRecvChain st.recv pk with
      | none => simp only [hfc, DY.Traceful.run_failure] at h2; cases h2
      | some c =>
        simp only [hfc] at h2 ⊢
        have hc_s := (hst_s.2.2.2.2.2.2.2 c (List.mem_of_find?_eq_some hfc)).2
        obtain ⟨_, _, _, ht2⟩ := run_bind_some h2
        rw [ht2, (run_logEvent_eq _ tr0).2, (run_sendMessage_eq c.chainKey _).2]
        exact traceShiftSafe_append_net (traceShiftSafe_append_trEv hs trivial) hc_s
  | exposeSpqr me stateIdx =>
    have ho : ((DY.Libsignal.TripleRatchet.exposeSpqr me stateIdx).run tr0).1.isSome = true := by
      have := hok (by simp [Step.cls])
      unfold Step.ok Step.toInput at this
      rwa [stepIn_ok_eq DY.Libsignal.TripleRatchet.exposeSpqr.reachability (me, stateIdx) tr0] at this
    obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp ho
    have hn : (Step.exposeSpqr me stateIdx).next tr0 =
        ((DY.Libsignal.TripleRatchet.exposeSpqr me stateIdx).run tr0).2.val := by
      unfold Step.next Step.toInput
      exact stepIn_next_eq DY.Libsignal.TripleRatchet.exposeSpqr.reachability (me, stateIdx) tr0
    rw [hn]
    unfold DY.Libsignal.TripleRatchet.exposeSpqr at hrun ⊢
    obtain ⟨st, h1, h2, ht1⟩ := run_bind_some hrun
    obtain ⟨hSt, htr_st⟩ := run_getLocalState_some h1; rw [htr_st] at h2 ht1
    have hst_s := hs.trSt_safe _ _ hSt
    obtain ⟨_, _, _, ht2⟩ := run_bind_some h2
    rw [ht1, ht2, (run_logEvent_eq _ tr0).2, (run_sendMessage_eq st.spqr _).2]
    exact traceShiftSafe_append_net (traceShiftSafe_append_trEv hs trivial) hst_s.2.2.2.2.2.2.1
  | exposeSkipped skIdx =>
    have ho : ((DY.Libsignal.TripleRatchet.exposeSkipped skIdx).run tr0).1.isSome = true := by
      have := hok (by simp [Step.cls])
      unfold Step.ok Step.toInput at this
      rwa [stepIn_ok_eq DY.Libsignal.TripleRatchet.exposeSkipped.reachability skIdx tr0] at this
    obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp ho
    have hn : (Step.exposeSkipped skIdx).next tr0 =
        ((DY.Libsignal.TripleRatchet.exposeSkipped skIdx).run tr0).2.val := by
      unfold Step.next Step.toInput
      exact stepIn_next_eq DY.Libsignal.TripleRatchet.exposeSkipped.reachability skIdx tr0
    rw [hn]
    unfold DY.Libsignal.TripleRatchet.exposeSkipped at hrun ⊢
    obtain ⟨e, h1, h2, ht1⟩ := run_bind_some hrun
    have hge : (DY.getEntry skIdx : Traceful (DY.ProtocolEvent.ExecEntryT TREvent)).run tr0 =
        ((tr0.at? skIdx : Option (DY.ProtocolEvent.ExecEntryT TREvent)), ⟨tr0, DY.Trace.le_refl tr0⟩) := by
      rw [DY.getEntry_eq_1, DY.Traceful.run_mk]
    rw [hge] at h1 h2 ht1; dsimp only at h1 h2 ht1
    cases hev : e.ev with
    | SkippedKeyStored s pk n seed rIdx srcIdx =>
      simp only [hev] at h2 ht1
      have hEvAt : tr0.getEventAt TREvent skIdx = some (.SkippedKeyStored s pk n seed rIdx srcIdx) := by
        rw [getEventAt_eq_map, h1]; simp [hev]
      have hsk_s := hs.trEv_safe _ _ hEvAt
      obtain ⟨_, hg, h3, ht2⟩ := run_bind_some h2
      obtain ⟨_, htr_gt⟩ := run_guardTrace_some hg; rw [htr_gt] at h3 ht2
      obtain ⟨_, _, _, ht3⟩ := run_bind_some h3
      rw [ht1, ht2, ht3, (run_logEvent_eq _ tr0).2, (run_sendMessage_eq seed _).2]
      exact traceShiftSafe_append_net (traceShiftSafe_append_trEv hs trivial) hsk_s.2.2
    | _ => simp only [hev, DY.Traceful.run_failure] at h2; cases h2
  | compromiseIK p idx =>
    have ho : ((DY.Libsignal.PQXDH.compromiseIK p idx).run tr0).1.isSome = true := by
      have := hok (by simp [Step.cls])
      unfold Step.ok Step.toInput at this
      rwa [stepIn_ok_eq DY.Libsignal.PQXDH.compromiseIK.reachability (p, idx) tr0] at this
    obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp ho
    have hn : (Step.compromiseIK p idx).next tr0 =
        ((DY.Libsignal.PQXDH.compromiseIK p idx).run tr0).2.val := by
      unfold Step.next Step.toInput
      exact stepIn_next_eq DY.Libsignal.PQXDH.compromiseIK.reachability (p, idx) tr0
    rw [hn]; unfold DY.Libsignal.PQXDH.compromiseIK at hrun ⊢
    obtain ⟨sk, h1, h2, ht1⟩ := run_bind_some hrun
    obtain ⟨hSt, htr_k⟩ := run_getKey_some h1; rw [htr_k] at h2 ht1
    have hsk_s := (hs.pqSt_safe _ _ hSt).2.2 (by intro h; cases h)
    obtain ⟨_, _, _, ht2⟩ := run_bind_some h2
    rw [ht1, ht2, (run_logEvent_eq _ tr0).2, (run_sendMessage_eq sk _).2]
    exact traceShiftSafe_append_net (traceShiftSafe_append_pqEv hs trivial) hsk_s
  | compromiseSPK b idx =>
    have ho : ((DY.Libsignal.PQXDH.compromiseSPK b idx).run tr0).1.isSome = true := by
      have := hok (by simp [Step.cls])
      unfold Step.ok Step.toInput at this
      rwa [stepIn_ok_eq DY.Libsignal.PQXDH.compromiseSPK.reachability (b, idx) tr0] at this
    obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp ho
    have hn : (Step.compromiseSPK b idx).next tr0 =
        ((DY.Libsignal.PQXDH.compromiseSPK b idx).run tr0).2.val := by
      unfold Step.next Step.toInput
      exact stepIn_next_eq DY.Libsignal.PQXDH.compromiseSPK.reachability (b, idx) tr0
    rw [hn]; unfold DY.Libsignal.PQXDH.compromiseSPK at hrun ⊢
    obtain ⟨sk, h1, h2, ht1⟩ := run_bind_some hrun
    obtain ⟨hSt, htr_k⟩ := run_getKey_some h1; rw [htr_k] at h2 ht1
    have hsk_s := (hs.pqSt_safe _ _ hSt).2.2 (by intro h; cases h)
    obtain ⟨_, _, _, ht2⟩ := run_bind_some h2
    rw [ht1, ht2, (run_logEvent_eq _ tr0).2, (run_sendMessage_eq sk _).2]
    exact traceShiftSafe_append_net (traceShiftSafe_append_pqEv hs trivial) hsk_s
  | compromiseOPK b idx =>
    have ho : ((DY.Libsignal.PQXDH.compromiseOPK b idx).run tr0).1.isSome = true := by
      have := hok (by simp [Step.cls])
      unfold Step.ok Step.toInput at this
      rwa [stepIn_ok_eq DY.Libsignal.PQXDH.compromiseOPK.reachability (b, idx) tr0] at this
    obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp ho
    have hn : (Step.compromiseOPK b idx).next tr0 =
        ((DY.Libsignal.PQXDH.compromiseOPK b idx).run tr0).2.val := by
      unfold Step.next Step.toInput
      exact stepIn_next_eq DY.Libsignal.PQXDH.compromiseOPK.reachability (b, idx) tr0
    rw [hn]; unfold DY.Libsignal.PQXDH.compromiseOPK at hrun ⊢
    obtain ⟨sk, h1, h2, ht1⟩ := run_bind_some hrun
    obtain ⟨hSt, htr_k⟩ := run_getKey_some h1; rw [htr_k] at h2 ht1
    have hsk_s := (hs.pqSt_safe _ _ hSt).2.2 (by intro h; cases h)
    obtain ⟨_, hg, h3, ht2⟩ := run_bind_some h2
    obtain ⟨_, htr_g⟩ := run_pqGuardTrace_some hg; rw [htr_g] at h3 ht2
    obtain ⟨_, _, _, ht3⟩ := run_bind_some h3
    rw [ht1, ht2, ht3, (run_logEvent_eq _ tr0).2, (run_sendMessage_eq sk _).2]
    exact traceShiftSafe_append_net (traceShiftSafe_append_pqEv hs trivial) hsk_s

/-! ## 3. Step-Level Extractors (MAC Shapes, `bobStart` Key Handles, `bobDoneBaseKeys`) -/

private theorem bobDoneBaseKeys_append_nonPq {E : Type} [ExecTraceTypes.Has E]
    (trX : ExecTrace) (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
        Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) = none) :
    bobDoneBaseKeys (trX.append e) = bobDoneBaseKeys trX := by
  unfold bobDoneBaseKeys
  have hlen : (trX.append e).length = trX.length + 1 := by
    simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  rw [hlen, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  have hlast : (trX.append e).getEventAt PQXDHEvent trX.length = none := by
    rw [getEventAt_eq_map]
    cases hat : ((trX.append e).at? trX.length : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
    | none => rfl
    | some a =>
      rcases at?_append_cases hat with ⟨hlt, _⟩ | ⟨_, hp⟩
      · omega
      · rw [hnone] at hp; cases hp
  rw [hlast]; simp only [List.append_nil]
  apply List.filterMap_congr; intro i hi
  rw [List.mem_range] at hi; rw [getEventAt_eq_map, getEventAt_eq_map, at?_append_of_lt trX e hi]

private theorem bobDoneBaseKeys_append_pq (trX : ExecTrace) (ev : PQXDHEvent) :
    bobDoneBaseKeys (trX.append (EvE ev)) = bobDoneBaseKeys trX ++
      (match ev with | .BobDone _ _ _ _ _ _ _ ek _ _ => [ek] | _ => []) := by
  unfold bobDoneBaseKeys
  have hlen : (trX.append (EvE ev)).length = trX.length + 1 := by
    simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  rw [hlen, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  have hlast : (trX.append (EvE ev)).getEventAt PQXDHEvent trX.length = some ev := by
    rw [getEventAt_eq_map, at?_append_eq trX (EvE ev)]; rfl
  rw [hlast]
  congr 1
  · apply List.filterMap_congr; intro i hi
    rw [List.mem_range] at hi; rw [getEventAt_eq_map, getEventAt_eq_map, at?_append_of_lt trX _ hi]
  · cases ev <;> rfl

private theorem bobDoneBaseKeys_logSkippedKeys (s : SessionInfo) (pk : DY.Bytes)
    (rIdx srcIdx : Nat) :
    ∀ k ck n trX,
      ((logSkippedKeys s pk rIdx srcIdx ck n k).run trX).1 = some () ∧
      bobDoneBaseKeys ((logSkippedKeys s pk rIdx srcIdx ck n k).run trX).2.val = bobDoneBaseKeys trX
  | 0, ck, n, trX => by unfold logSkippedKeys; rw [DY.Traceful.run_pure]; exact ⟨rfl, rfl⟩
  | k + 1, ck, n, trX => by
    unfold logSkippedKeys
    have hl := run_logEvent_eq (TREvent.SkippedKeyStored s pk n (kdfCk ck).2 rIdx srcIdx) trX
    have hb := run_bind_eq (f := fun _ => logSkippedKeys s pk rIdx srcIdx (kdfCk ck).1 (n + 1) k) hl.1 hl.2
    rw [hb.1, hb.2]
    have ih := bobDoneBaseKeys_logSkippedKeys s pk rIdx srcIdx k (kdfCk ck).1 (n + 1)
      (trX.append (⟨TREvent.SkippedKeyStored s pk n (kdfCk ck).2 rIdx srcIdx⟩ :
        DY.ProtocolEvent.ExecEntryT TREvent))
    exact ⟨ih.1, ih.2.trans (bobDoneBaseKeys_append_nonPq _ _ rfl)⟩

private theorem bobDoneBaseKeys_logMessageKeyAndStore (me : Participant)
    (s : SessionInfo) (dir : KeyDir) (seed pqSalt : DY.Bytes) (n : UInt32)
    (rIdx parentIdx : Nat) (st : TRState) (trX : ExecTrace) :
    bobDoneBaseKeys ((logMessageKeyAndStore me s dir seed pqSalt n rIdx parentIdx st).run trX).2.val =
      bobDoneBaseKeys trX := by
  unfold logMessageKeyAndStore
  have h1 := run_logEvent_eq (TREvent.MessageKey s dir seed pqSalt n rIdx parentIdx) trX
  have hb := run_bind_eq (f := fun _ => DY.PersistentLocalState.storeLocalState me st) h1.1 h1.2
  rw [hb.2, (run_storeLocalState_eq me st _).2, bobDoneBaseKeys_append_nonPq _ _ rfl,
      bobDoneBaseKeys_append_nonPq _ _ rfl]

private theorem bobDoneBaseKeys_pendingLogRatchet (p : PendingDecrypt) (me : Participant)
    (trX : ExecTrace) :
    ((p.logRatchet me).run trX).1 = some () ∧
    bobDoneBaseKeys ((p.logRatchet me).run trX).2.val = bobDoneBaseKeys trX := by
  unfold PendingDecrypt.logRatchet
  cases p.ratcheted
  · simp [DY.Traceful.run_pure]
  · simp only [↓reduceIte]
    have h1 := run_logEvent_eq (TREvent.DHRatchet me p.st.peer p.msg.ratchetKey (DY.DiffieHellman.dhPk p.st.dhs)) trX
    have hb := run_bind_eq (f := fun _ => DY.ProtocolEvent.logEvent (TREvent.HonestDH (p.st.sessionInfo me) p.st.dhs (p.st.rIdx - 2))) h1.1 h1.2
    have h2 := run_logEvent_eq (TREvent.HonestDH (p.st.sessionInfo me) p.st.dhs (p.st.rIdx - 2))
      (trX.append (⟨TREvent.DHRatchet me p.st.peer p.msg.ratchetKey (DY.DiffieHellman.dhPk p.st.dhs)⟩ :
        DY.ProtocolEvent.ExecEntryT TREvent))
    rw [hb.1, hb.2, h2.1, h2.2]
    exact ⟨rfl, by rw [bobDoneBaseKeys_append_nonPq _ _ rfl, bobDoneBaseKeys_append_nonPq _ _ rfl]⟩

private theorem bobDoneBaseKeys_pendingCommit (p : PendingDecrypt) (me : Participant)
    (parentIdx : Option Nat) (trX : ExecTrace) :
    bobDoneBaseKeys ((p.commit me parentIdx).run trX).2.val = bobDoneBaseKeys trX := by
  have htail : ∀ lineageIdx tr0,
      bobDoneBaseKeys ((do
        logSkippedKeys (p.st.sessionInfo me) p.msg.ratchetKey p.c.rIdx lineageIdx
          p.c.chainKey p.c.index (p.msg.counter.toNat - p.c.index.toNat)
        DY.ProtocolEvent.logEvent (TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext)
        logMessageKeyAndStore me (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter
          p.c.rIdx lineageIdx { p.st with recv := setRecvChain p.st.recv p.c', spqr := p.spqr' }).run tr0).2.val =
      bobDoneBaseKeys tr0 := by
    intro lineageIdx tr0
    have hsk := bobDoneBaseKeys_logSkippedKeys (p.st.sessionInfo me) p.msg.ratchetKey p.c.rIdx
      lineageIdx (p.msg.counter.toNat - p.c.index.toNat) p.c.chainKey p.c.index tr0
    have hb1 := run_bind_eq (f := fun _ => do
        DY.ProtocolEvent.logEvent (TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext)
        logMessageKeyAndStore me (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter
          p.c.rIdx lineageIdx { p.st with recv := setRecvChain p.st.recv p.c', spqr := p.spqr' })
      hsk.1 rfl
    have hrec := run_logEvent_eq (TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext)
      ((logSkippedKeys (p.st.sessionInfo me) p.msg.ratchetKey p.c.rIdx lineageIdx
          p.c.chainKey p.c.index (p.msg.counter.toNat - p.c.index.toNat)).run tr0).2.val
    have hb2 := run_bind_eq (f := fun _ =>
        logMessageKeyAndStore me (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter
          p.c.rIdx lineageIdx { p.st with recv := setRecvChain p.st.recv p.c', spqr := p.spqr' })
      hrec.1 hrec.2
    rw [hb1.2, hb2.2, bobDoneBaseKeys_logMessageKeyAndStore, bobDoneBaseKeys_append_nonPq _ _ rfl, hsk.2]
  unfold PendingDecrypt.commit
  cases parentIdx with
  | some idx => exact htail idx trX
  | none =>
    have htl := run_traceLength_eq trX
    have hb := run_bind_eq (f := fun l => do
        logSkippedKeys (p.st.sessionInfo me) p.msg.ratchetKey p.c.rIdx (l + (p.msg.counter.toNat - p.c.index.toNat) + 2)
          p.c.chainKey p.c.index (p.msg.counter.toNat - p.c.index.toNat)
        DY.ProtocolEvent.logEvent (TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext)
        logMessageKeyAndStore me (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter
          p.c.rIdx (l + (p.msg.counter.toNat - p.c.index.toNat) + 2)
          { p.st with recv := setRecvChain p.st.recv p.c', spqr := p.spqr' })
      htl.1 htl.2
    rw [hb.2]
    exact htail _ trX

private theorem bobDoneBaseKeys_decryptInMemory {st0 : TRState} {msg : TRSignalMsg}
    {pqIdx : Nat} {spqrMsgIdx : UInt32} {trX : ExecTrace} {p : PendingDecrypt}
    (hrun : ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run trX).1 = some p) :
    bobDoneBaseKeys ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run trX).2.val =
      bobDoneBaseKeys trX := by
  unfold decryptInMemory at hrun ⊢
  obtain ⟨⟨st1, c, rat⟩, h1, h2, htr1⟩ := run_bind_some hrun
  have hbd1 : bobDoneBaseKeys ((ensureReceiverChain st0 msg.ratchetKey).run trX).2.val =
      bobDoneBaseKeys trX := by
    unfold ensureReceiverChain at h1 ⊢
    cases hfc : findRecvChain st0.recv msg.ratchetKey with
    | some _ => simp only [DY.Traceful.run_pure]
    | none =>
      simp only [hfc] at h1 ⊢
      obtain ⟨_, hdh, hpure, htr_e⟩ := run_bind_some h1
      rw [DY.Traceful.run_pure] at htr_e
      unfold dhRatchetStep at hdh htr_e ⊢
      cases hrh : recvHalfStep st0.toDRState msg.ratchetKey with
      | none => simp [hrh, DY.Traceful.run_failure] at hdh
      | some pr =>
        simp only [hrh] at hdh htr_e ⊢
        obtain ⟨_, _, _, htr_d⟩ := run_bind_some hdh
        rw [(run_genRand_eq 32 trX).2, DY.Traceful.run_pure] at htr_d
        rw [htr_e, htr_d]; exact bobDoneBaseKeys_append_nonPq trX (RndE 32) rfl
  cases hcm : consumeMessageKey c msg.counter with
  | none => simp [hcm, DY.Traceful.run_failure] at h2
  | some sc =>
    rcases sc with ⟨seed, c'⟩
    simp only [hcm] at h2 htr1
    cases hsp : DY.Spqr.spqrRecv st1.spqr msg.pqRatchet spqrMsgIdx with
    | none => simp [hsp, DY.Traceful.run_failure] at h2
    | some sk =>
      rcases sk with ⟨spqr', key⟩
      simp only [hsp] at h2 htr1
      obtain ⟨_, _, h4, htr2⟩ := run_bind_some h2
      rw [(run_sendMessage_eq key ((ensureReceiverChain st0 msg.ratchetKey).run trX).2.val).2] at h4 htr2
      obtain ⟨pqSalt, h5, h6, htr3⟩ := run_bind_some h4
      obtain ⟨_, htr_pq⟩ := run_receiveMessage_some h5; rw [htr_pq] at h6 htr3
      obtain ⟨_, h7, _, htr4⟩ := run_bind_some h6
      obtain ⟨htr_vmd, _, _⟩ := run_verifyMacAndDecrypt_props h7; rw [htr_vmd] at htr4
      rw [htr1, htr2, htr3, htr4, DY.Traceful.run_pure, bobDoneBaseKeys_append_nonPq _ _ rfl, hbd1]

theorem messageEncrypt_lastSent_macLenOk {tr0 : ExecTrace}
    {me : Participant} {stateIdx coinsLen pqIdx : Nat} {msg : DY.Bytes}
    (hok : (Step.messageEncrypt me stateIdx coinsLen pqIdx).ok tr0 = true)
    (hlast : lastSent tr0 ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr0) = some msg) :
    ∃ pm, parseTrSignalMsg msg = some pm ∧ MacLenOk pm.mac := by
  have ho : ((DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx coinsLen pqIdx).run tr0).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rwa [stepIn_ok_eq DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, stateIdx, coinsLen, pqIdx) tr0] at hok
  obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp ho
  have hn : (Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr0 =
      ((DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx coinsLen pqIdx).run tr0).2.val := by
    unfold Step.next Step.toInput
    exact stepIn_next_eq DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, stateIdx, coinsLen, pqIdx) tr0
  rw [hn] at hlast
  unfold DY.Libsignal.TripleRatchet.messageEncrypt at hrun hlast
  obtain ⟨st, h1, h2, ht1⟩ := run_bind_some hrun
  obtain ⟨_, htr_st⟩ := run_getLocalState_some h1; rw [htr_st] at h2 ht1
  obtain ⟨_, h3, h4, ht2⟩ := run_bind_some h2
  obtain ⟨_, htr_g⟩ := run_guard_some h3; rw [htr_g] at h4 ht2
  obtain ⟨m, h5, h6, ht3⟩ := run_bind_some h4
  rw [(run_genRand_eq 32 tr0).2] at h6 ht3
  obtain ⟨coins, h7, h8, ht4⟩ := run_bind_some h6
  rw [(run_genRand_eq coinsLen _).2] at h8 ht4
  obtain ⟨_, h9, h10, ht5⟩ := run_bind_some h8
  rw [(run_sendMessage_eq _ ((tr0.append (RndE 32)).append (RndE coinsLen))).2] at h10 ht5
  obtain ⟨pqSalt, h11, h12, ht6⟩ := run_bind_some h10
  obtain ⟨_, htr_pq⟩ := run_receiveMessage_some h11; rw [htr_pq] at h12 ht6
  obtain ⟨_, h13, h14, ht7⟩ := run_bind_some h12
  rw [(run_logEvent_eq _ _).2] at h14 ht7
  obtain ⟨_, h15, _, ht8⟩ := run_bind_some h14
  rw [ht1, ht2, ht3, ht4] at hlast
  dsimp only [DY.Spqr.spqrSend] at hlast
  rw [ht5] at hlast; dsimp only [kdfCk] at hlast
  rw [ht6, ht7, ht8, (run_sendMessage_eq _ _).2] at hlast
  set w := trHonestWireMsg (DY.DiffieHellman.dhPk st.dhs) st.ns st.pn
    (DY.SymEnc.symEnc (trMsgKeys pqSalt (kdfCk st.cks).2).cipherKey
      (trMsgKeys pqSalt (kdfCk st.cks).2).iv m)
    (DY.Spqr.spqrSend st.spqr coins).2.2
  set mac := computeMac (trMsgKeys pqSalt (kdfCk st.cks).2).macKey st.myIk st.peerIk w
  set stNew : TRState :=
    { st with cks := (kdfCk st.cks).1, ns := st.ns + 1, spqr := (DY.Spqr.spqrSend st.spqr coins).1 }
  set trPre := ((logMessageKeyAndStore me (st.sessionInfo me) .sender (kdfCk st.cks).2 pqSalt
    st.ns st.rIdx stateIdx stNew).run
    ((((tr0.append (RndE 32)).append (RndE coinsLen)).append
      (NetE (DY.Spqr.spqrSend st.spqr coins).2.1)).append
      (⟨TREvent.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns m⟩ :
        DY.ProtocolEvent.ExecEntryT TREvent))).2.val
  have hle_pre : tr0.length ≤ trPre.length := by
    have htrPre_eq : trPre = (((((tr0.append (RndE 32)).append (RndE coinsLen)).append
        (NetE (DY.Spqr.spqrSend st.spqr coins).2.1)).append
        (⟨TREvent.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns m⟩ :
          DY.ProtocolEvent.ExecEntryT TREvent)).append
        (⟨TREvent.MessageKey (st.sessionInfo me) .sender (kdfCk st.cks).2 pqSalt st.ns st.rIdx stateIdx⟩ :
          DY.ProtocolEvent.ExecEntryT TREvent)).append
        (⟨⟨me, stNew⟩⟩ : DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState)) := by
      dsimp only [trPre]; unfold logMessageKeyAndStore
      have hl := run_logEvent_eq (TREvent.MessageKey (st.sessionInfo me) .sender (kdfCk st.cks).2 pqSalt st.ns st.rIdx stateIdx)
        ((((tr0.append (RndE 32)).append (RndE coinsLen)).append
          (NetE (DY.Spqr.spqrSend st.spqr coins).2.1)).append
          (⟨TREvent.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns m⟩ :
            DY.ProtocolEvent.ExecEntryT TREvent))
      have hb := run_bind_eq (f := fun _ => DY.PersistentLocalState.storeLocalState me stNew) hl.1 hl.2
      rw [hb.2, (run_storeLocalState_eq me stNew _).2]
    rw [htrPre_eq]
    simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
  have hlast_eq : lastSent tr0 (trPre.append (NetE (DY.Concat.concat w mac))) =
      some (DY.Concat.concat w mac) := by
    unfold lastSent
    have hlen : (trPre.append (NetE (DY.Concat.concat w mac))).length = trPre.length + 1 := by
      simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    simp only [hlen, Nat.lt_succ_of_le hle_pre, ↓reduceIte, Nat.add_sub_cancel]
    rw [getMessageSentAt_eq_map, at?_append_eq trPre (NetE (DY.Concat.concat w mac))]; rfl
  have hmeq : msg = DY.Concat.concat w mac := by
    dsimp only [trPre, stNew, w, mac, DY.Spqr.spqrSend, kdfCk] at hlast_eq ⊢
    rw [hlast_eq] at hlast; exact Option.some.inj hlast.symm
  subst hmeq
  have hmac_len : mac.length = 8 := by
    dsimp only [mac]; unfold computeMac hmac
    rw [DY.Trunc.length_trunc8, length_kdfExtract_eq]; rfl
  let pm : TRSignalMsg :=
    { wire := w, mac := mac, version := messageVersion,
      ratchetKey := DY.DiffieHellman.dhPk st.dhs, counter := st.ns,
      ciphertext := DY.SymEnc.symEnc (trMsgKeys pqSalt (kdfCk st.cks).2).cipherKey
        (trMsgKeys pqSalt (kdfCk st.cks).2).iv m,
      pqRatchet := (DY.Spqr.spqrSend st.spqr coins).2.2 }
  refine ⟨pm, ?_, macLenOk_computeMac _ _ _ _⟩
  unfold parseTrSignalMsg
  have hsub : (DY.Concat.concat w mac).length - DY.Trunc.trunc8Length = w.length := by
    rw [DY.Concat.length_concat, hmac_len]; unfold DY.Trunc.trunc8Length; omega
  rw [hsub, DY.Concat.split_concat]
  simp only [Bind.bind, Option.bind, Pure.pure, w, trHonestWireMsg, DY.TrWire.trWireMsgFields?_trWireMsg]
  rfl

theorem bobStart_ok_extract {L₀ : Nat} {tr0 : ExecTrace}
    {b a : Participant} {kh : BobKeyHandles} {regA : Nat} {mh : PreKeyMsgHandles}
    {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (hs : TraceShiftSafe L₀ tr0)
    (hok : (Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).ok tr0 = true) :
    ((DY.Libsignal.PQXDH.getKey b kh.pqspk .pqPrekey).run tr0).1 = some (randTerm 16 64) ∧
    (∀ i, kh.opk = some i → ((DY.Libsignal.PQXDH.getKey b i .oneTimePrekey).run tr0).1 = some (randTerm 22 32)) ∧
    (∀ raw, tr0.getMessageSentAt mh.msg = some raw → ∃ pm, parseTrSignalMsg raw = some pm ∧ MacLenOk pm.mac) ∧
    ∃ ek, tr0.getMessageSentAt mh.ek = some ek ∧
      ek ∈ bobDoneBaseKeys ((Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr0) ∧
      ∀ ek', ek' ∈ bobDoneBaseKeys ((Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr0) →
        ek' ∈ bobDoneBaseKeys tr0 ∨ ek' = ek := by
  have ho : ((DY.Libsignal.Composed.bobStart b a kh regA mh pqIdx spqrMsgIdx).run tr0).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rwa [stepIn_ok_eq DY.Libsignal.Composed.bobStart.reachability (b, a, kh, regA, mh, pqIdx, spqrMsgIdx) tr0] at hok
  obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp ho
  have hn : (Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr0 =
      ((DY.Libsignal.Composed.bobStart b a kh regA mh pqIdx spqrMsgIdx).run tr0).2.val := by
    unfold Step.next Step.toInput
    exact stepIn_next_eq DY.Libsignal.Composed.bobStart.reachability (b, a, kh, regA, mh, pqIdx, spqrMsgIdx) tr0
  unfold DY.Libsignal.Composed.bobStart at hrun
  obtain ⟨o, hhs, hrest, htr1⟩ := run_bind_some hrun
  have hhs_p : ((DY.Libsignal.PQXDH.bobHandshake b a kh regA mh.ek mh.ct).run tr0).2.val = tr0 ∧
      ((DY.Libsignal.PQXDH.getKey b kh.pqspk .pqPrekey).run tr0).1 = some (randTerm 16 64) ∧
      (∀ i, kh.opk = some i → ((DY.Libsignal.PQXDH.getKey b i .oneTimePrekey).run tr0).1 = some (randTerm 22 32)) ∧
      tr0.getMessageSentAt mh.ek = some o.ek := by
    unfold DY.Libsignal.PQXDH.bobHandshake at hhs ⊢
    obtain ⟨ikB, h1, h2, ht1⟩ := run_bind_some hhs
    obtain ⟨_, htr_ik⟩ := run_getKey_some h1; rw [htr_ik] at h2 ht1
    obtain ⟨spk, h3, h4, ht2⟩ := run_bind_some h2
    obtain ⟨_, htr_spk⟩ := run_getKey_some h3; rw [htr_spk] at h4 ht2
    obtain ⟨pqsk, h5, h6, ht3⟩ := run_bind_some h4
    obtain ⟨hStPq, htr_pq⟩ := run_getKey_some h5; rw [htr_pq] at h6 ht3
    have hpqsk_eq : pqsk = randTerm 16 64 := (hs.pqSt_safe _ _ hStPq).1 rfl
    subst hpqsk_eq
    have htail_b : ∀ (opkSk : Option DY.Bytes),
        let rest : Traceful DY.Libsignal.PQXDH.BobHandshakeOut := do
          let (ikA, _) ← lookupIdentity a regA
          let ek ← DY.Network.receiveMessage mh.ek
          let ct ← DY.Network.receiveMessage mh.ct
          guard (DY.X25519.isCanonicalKey ek)
          let some keys := bobAgreement ikB spk (randTerm 16 64) opkSk ikA ek ct | failure
          pure { ikB := DY.DiffieHellman.dhPk ikB, ikA, spk := DY.DiffieHellman.dhPk spk,
                 pqpk := DY.PQKem.kemPk (randTerm 16 64), opk := opkSk.map DY.DiffieHellman.dhPk,
                 ek, ct, spkSk := spk, keys }
        (rest.run tr0).1 = some o →
        (rest.run tr0).2.val = tr0 ∧ tr0.getMessageSentAt mh.ek = some o.ek := by
      intro opkSk rest h8
      obtain ⟨⟨ikA, _⟩, h9, h10, ht5⟩ := run_bind_some h8
      obtain ⟨_, htr_id⟩ := run_lookupIdentity_some h9; rw [htr_id] at h10 ht5
      obtain ⟨ek, h11, h12, ht6⟩ := run_bind_some h10
      obtain ⟨hEkNet, htr_ek⟩ := run_receiveMessage_some h11; rw [htr_ek] at h12 ht6
      obtain ⟨ct, h13, h14, ht7⟩ := run_bind_some h12
      obtain ⟨_, htr_ct⟩ := run_receiveMessage_some h13; rw [htr_ct] at h14 ht7
      obtain ⟨_, h15, h16, ht8⟩ := run_bind_some h14
      obtain ⟨_, htr_g⟩ := run_guard_some h15; rw [htr_g] at h16 ht8
      unfold bobAgreement at h16
      rw [show (pure _ : Option HandshakeKeys) = some _ from rfl] at h16
      dsimp only at h16
      rw [DY.Traceful.run_pure] at h16
      injection h16 with h16'; subst h16'
      exact ⟨by rw [ht5, ht6, ht7, ht8]; unfold bobAgreement; rw [show (pure _ : Option HandshakeKeys) = some _ from rfl]; dsimp only; rw [DY.Traceful.run_pure], hEkNet⟩
    rw [ht1, ht2, ht3]
    cases hko : kh.opk with
    | none =>
      simp only [hko] at h6 ⊢
      rw [DY.Traceful.run_bind, DY.Traceful.run_pure] at h6 ⊢; dsimp only at h6 ⊢
      obtain ⟨htr_b, hek_b⟩ := htail_b none h6
      exact ⟨htr_b, h5, (fun _ h => by cases h), hek_b⟩
    | some i =>
      simp only [hko] at h6 ⊢
      obtain ⟨x, hx, h7, htx⟩ := run_bind_some h6
      obtain ⟨hStOpk, htrx⟩ := run_getKey_some hx
      have hx_eq : x = randTerm 22 32 := (hs.pqSt_safe _ _ hStOpk).2.1 rfl
      subst hx_eq
      rw [htrx] at h7 htx
      rw [DY.Traceful.run_bind, DY.Traceful.run_pure] at h7; dsimp only at h7
      obtain ⟨htr_b, hek_b⟩ := htail_b (some (randTerm 22 32)) h7
      refine ⟨?_, h5, (fun i' hi' => by injection hi' with he; subst he; exact hx), hek_b⟩
      rw [htx, DY.Traceful.run_bind, DY.Traceful.run_pure]; dsimp only; exact htr_b
  rw [hhs_p.1] at hrest htr1
  obtain ⟨msg, hrm, hrest2, htr2⟩ := run_bind_some hrest
  obtain ⟨⟨raw0, hrawNet, hp_msg⟩, htr_rm⟩ := run_receiveSignalMsg_props hrm
  rw [htr_rm] at hrest2 htr2
  obtain ⟨pending, hdec, hrest3, htr3⟩ := run_bind_some hrest2
  have hmac_ok : MacLenOk msg.mac := run_decryptInMemory_mac hdec
  have hbd_dec := bobDoneBaseKeys_decryptInMemory hdec
  have htail_bd : ∀ trO, bobDoneBaseKeys trO = bobDoneBaseKeys tr0 →
      let rest : Traceful Nat := do
        let doneIdx ← DY.Libsignal.TripleRatchet.traceLength
        DY.ProtocolEvent.logEvent (PQXDHEvent.BobDone b a o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys)
        pending.logRatchet b
        DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (pending.st.sessionInfo b) doneIdx)
        pending.commit b
      (rest.run trO).1.isSome = true →
      bobDoneBaseKeys (rest.run trO).2.val = bobDoneBaseKeys tr0 ++ [o.ek] := by
    intro trO hbdO rest hro
    obtain ⟨_, hro'⟩ := Option.isSome_iff_exists.mp hro
    obtain ⟨l, _, hrest5, htr5⟩ := run_bind_some hro'
    rw [(run_traceLength_eq trO).2] at hrest5 htr5
    obtain ⟨_, _, hrest6, htr6⟩ := run_bind_some hrest5
    rw [(run_logEvent_eq (PQXDHEvent.BobDone b a o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys) trO).2] at hrest6 htr6
    obtain ⟨_, _, hrest7, htr7⟩ := run_bind_some hrest6
    obtain ⟨_, _, _, htr8⟩ := run_bind_some hrest7
    rw [(run_logEvent_eq (ComposedEvent.HandshakeSession (pending.st.sessionInfo b) l) _).2] at htr8
    rw [htr5, htr6, htr7, htr8, bobDoneBaseKeys_pendingCommit, bobDoneBaseKeys_append_nonPq _ _ rfl,
        (bobDoneBaseKeys_pendingLogRatchet pending b _).2, bobDoneBaseKeys_append_pq, hbdO]
  have hbd_final : bobDoneBaseKeys ((Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr0) =
      bobDoneBaseKeys tr0 ++ [o.ek] := by
    set st0 := initBobState a (serializedIk o.ikB) (serializedIk o.ikA) o.spkSk msg.ratchetKey
      o.keys.rk o.keys.ck o.keys.pqr
    set trD := ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run tr0).2.val
    rw [hn]; unfold DY.Libsignal.Composed.bobStart
    rw [htr1, htr2, htr3]
    cases hop : o.opk with
    | none =>
      simp only [hop] at hrest3 ⊢
      have hro : ((do
          let doneIdx ← DY.Libsignal.TripleRatchet.traceLength
          DY.ProtocolEvent.logEvent (PQXDHEvent.BobDone b a o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys)
          pending.logRatchet b
          DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (pending.st.sessionInfo b) doneIdx)
          pending.commit b : Traceful Nat).run trD).1.isSome = true := by
        rw [hop, hrest3]; rfl
      have hfin := htail_bd trD hbd_dec hro
      rw [hop] at hfin; exact hfin
    | some pk =>
      simp only [hop] at hrest3 ⊢
      obtain ⟨_, hg, h3', ht_opk1⟩ := run_bind_some hrest3
      obtain ⟨_, htr_g⟩ := run_guardTrace_some hg; rw [htr_g] at h3' ht_opk1
      obtain ⟨_, _, h4', ht_opk2⟩ := run_bind_some h3'
      rw [(run_logEvent_eq (PQXDHEvent.OPKUsed b pk) _).2] at h4' ht_opk2
      rw [ht_opk1, ht_opk2]
      have hro : ((do
          let doneIdx ← DY.Libsignal.TripleRatchet.traceLength
          DY.ProtocolEvent.logEvent (PQXDHEvent.BobDone b a o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys)
          pending.logRatchet b
          DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (pending.st.sessionInfo b) doneIdx)
          pending.commit b : Traceful Nat).run (trD.append (EvE (.OPKUsed b pk)))).1.isSome = true := by
        rw [hop, h4']; rfl
      have hfin := htail_bd (trD.append (EvE (.OPKUsed b pk)))
        (by rw [bobDoneBaseKeys_append_pq, List.append_nil, hbd_dec]) hro
      rw [hop] at hfin; exact hfin
  refine ⟨hhs_p.2.1, hhs_p.2.2.1, fun raw hraw => ?_, o.ek, hhs_p.2.2.2, ?_, ?_⟩
  · have heq : raw = raw0 := Option.some.inj (hraw.symm.trans hrawNet)
    subst heq; exact ⟨msg, hp_msg, hmac_ok⟩
  · rw [hbd_final]; simp
  · intro ek' hek'; rw [hbd_final, List.mem_append, List.mem_singleton] at hek'; exact hek'

theorem messageDecrypt_ok_macLenOk {tr0 : ExecTrace}
    {me : Participant} {stateIdx msgIdx pqIdx : Nat} {spqrMsgIdx : UInt32}
    (hok : (Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).ok tr0 = true)
    {raw : DY.Bytes} (hraw : tr0.getMessageSentAt msgIdx = some raw) :
    ∃ pm, parseTrSignalMsg raw = some pm ∧ MacLenOk pm.mac := by
  have ho : ((DY.Libsignal.TripleRatchet.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).run tr0).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rwa [stepIn_ok_eq DY.Libsignal.TripleRatchet.messageDecrypt.reachability (me, stateIdx, msgIdx, pqIdx, spqrMsgIdx) tr0] at hok
  obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp ho
  unfold DY.Libsignal.TripleRatchet.messageDecrypt at hrun
  obtain ⟨st, h1, h2, _⟩ := run_bind_some hrun
  obtain ⟨_, htr_st⟩ := run_getLocalState_some h1; rw [htr_st] at h2
  obtain ⟨msg, h3, h4, _⟩ := run_bind_some h2
  obtain ⟨⟨raw0, hrawNet, hp_msg⟩, htr_rm⟩ := run_receiveSignalMsg_props h3; rw [htr_rm] at h4
  obtain ⟨pending, hdec, _, _⟩ := run_bind_some h4
  have heq : raw = raw0 := Option.some.inj (hraw.symm.trans hrawNet)
  subst heq
  exact ⟨msg, hp_msg, run_decryptInMemory_mac hdec⟩

theorem messageDecryptSkipped_ok_macLenOk {tr0 : ExecTrace}
    {me : Participant} {stateIdx msgIdx skIdx pqIdx : Nat} {spqrMsgIdx : UInt32}
    (hok : (Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).ok tr0 = true)
    {raw : DY.Bytes} (hraw : tr0.getMessageSentAt msgIdx = some raw) :
    ∃ pm, parseTrSignalMsg raw = some pm ∧ MacLenOk pm.mac := by
  have ho : ((DY.Libsignal.TripleRatchet.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).run tr0).1.isSome = true := by
    unfold Step.ok Step.toInput at hok
    rwa [stepIn_ok_eq DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability (me, stateIdx, msgIdx, skIdx, pqIdx, spqrMsgIdx) tr0] at hok
  obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp ho
  unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped at hrun
  obtain ⟨st, h1, h2, _⟩ := run_bind_some hrun
  obtain ⟨_, htr_st⟩ := run_getLocalState_some h1; rw [htr_st] at h2
  obtain ⟨msg, h3, h4, _⟩ := run_bind_some h2
  obtain ⟨⟨raw0, hrawNet, hp_msg⟩, htr_rm⟩ := run_receiveSignalMsg_props h3; rw [htr_rm] at h4
  have heq : raw = raw0 := Option.some.inj (hraw.symm.trans hrawNet)
  subst heq
  obtain ⟨evSk, _, h6, _⟩ := run_bind_some h4
  cases hev : evSk.ev with
  | SkippedKeyStored s pk n seed rIdx srcIdx =>
    simp only [hev] at h6
    obtain ⟨_, _, h8, _⟩ := run_bind_some h6
    obtain ⟨_, _, h10, _⟩ := run_bind_some h8
    cases hsp : DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with
    | none => simp [hsp, DY.Traceful.run_failure] at h10
    | some sk =>
      simp only [hsp] at h10
      obtain ⟨_, _, h12, _⟩ := run_bind_some h10
      obtain ⟨_, _, h14, _⟩ := run_bind_some h12
      obtain ⟨_, h15, _, _⟩ := run_bind_some h14
      obtain ⟨_, hmac, _⟩ := run_verifyMacAndDecrypt_props h15
      exact ⟨msg, hp_msg, by rw [hmac]; exact macLenOk_computeMac _ _ _ _⟩
  | _ => simp only [hev, DY.Traceful.run_failure] at h6; cases h6

theorem bobDoneBaseKeys_eq_of_ne_bobStart {tr0 : ExecTrace} {s : Step}
    (hcl : IsCleanShiftStep s)
    (hne : ∀ b a kh r mh p i, s ≠ .bobStart b a kh r mh p i)
    (hok : s.cls ≠ .invisible → s.ok tr0 = true) :
    bobDoneBaseKeys (s.next tr0) = bobDoneBaseKeys tr0 := by
  cases s with
  | network msg =>
    unfold Step.next Step.toInput
    rw [stepIn_next_eq DY.Network.reachability msg tr0, (run_sendMessage_eq msg tr0).2]
    exact bobDoneBaseKeys_append_nonPq tr0 (NetE msg) rfl
  | registerIdentity _ | registerCorruptIdentity _ _
  | genSignedPrekey _ _ | genPQPrekey _ _ | genOneTimePrekey _
  | messageEncryptAbort _ _ => exact False.elim hcl.1
  | compromisePQSPK b idx => exact False.elim (hcl.2.1 b idx rfl)
  | invertDH h => exact False.elim (hcl.2.2.1 h rfl)
  | invertKEM h => exact False.elim (hcl.2.2.2 h rfl)
  | bobStart b a kh r mh p i => exact False.elim (hne b a kh r mh p i rfl)
  | breakDH =>
    unfold Step.next Step.toInput
    rw [stepIn_next_eq DY.Libsignal.PQXDH.breakDH.reachability () tr0]
    change bobDoneBaseKeys ((DY.Libsignal.PQXDH.breakDH.run tr0).2.val) = _
    unfold DY.Libsignal.PQXDH.breakDH
    rw [(run_logEvent_eq PQXDHEvent.BrokenDH tr0).2, bobDoneBaseKeys_append_pq, List.append_nil]
  | breakKEM =>
    unfold Step.next Step.toInput
    rw [stepIn_next_eq DY.Libsignal.PQXDH.breakKEM.reachability () tr0]
    change bobDoneBaseKeys ((DY.Libsignal.PQXDH.breakKEM.run tr0).2.val) = _
    unfold DY.Libsignal.PQXDH.breakKEM
    rw [(run_logEvent_eq PQXDHEvent.BrokenKEM tr0).2, bobDoneBaseKeys_append_pq, List.append_nil]
  | aliceStart a b idI regB bh =>
    have ho : ((DY.Libsignal.Composed.aliceStart a b idI regB bh).run tr0).1.isSome = true := by
      have := hok (by simp [Step.cls]); unfold Step.ok Step.toInput at this
      rwa [stepIn_ok_eq DY.Libsignal.Composed.aliceStart.reachability (a, b, idI, regB, bh) tr0] at this
    obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp ho
    unfold Step.next Step.toInput
    rw [stepIn_next_eq DY.Libsignal.Composed.aliceStart.reachability (a, b, idI, regB, bh) tr0]
    change bobDoneBaseKeys (((DY.Libsignal.Composed.aliceStart a b idI regB bh).run tr0).2.val) = _
    unfold DY.Libsignal.Composed.aliceStart at hrun ⊢
    obtain ⟨o, hhs, hrest, htr1⟩ := run_bind_some hrun
    have hbd_hs : bobDoneBaseKeys ((DY.Libsignal.PQXDH.aliceHandshake a b idI regB bh).run tr0).2.val =
        bobDoneBaseKeys tr0 := by
      unfold DY.Libsignal.PQXDH.aliceHandshake at hhs ⊢
      obtain ⟨ikA, h1, h2, ht1⟩ := run_bind_some hhs; rw [(run_getKey_some h1).2] at h2 ht1
      obtain ⟨⟨ikB, vkB⟩, h3, h4, ht2⟩ := run_bind_some h2; rw [(run_lookupIdentity_some h3).2] at h4 ht2
      obtain ⟨spk, h5, h6, ht3⟩ := run_bind_some h4; rw [(run_receiveMessage_some h5).2] at h6 ht3
      obtain ⟨_, h7, h8, ht4⟩ := run_bind_some h6; rw [(run_receiveMessage_some h7).2] at h8 ht4
      obtain ⟨pqpk, h9, h10, ht5⟩ := run_bind_some h8; rw [(run_receiveMessage_some h9).2] at h10 ht5
      obtain ⟨_, h11, h12, ht6⟩ := run_bind_some h10; rw [(run_receiveMessage_some h11).2] at h12 ht6
      obtain ⟨_, h13, h14, ht7⟩ := run_bind_some h12; rw [(run_guard_some h13).2] at h14 ht7
      obtain ⟨_, h15, h16, ht8⟩ := run_bind_some h14; rw [(run_guard_some h15).2] at h16 ht8
      have htail_a : ∀ (opk : Option DY.Bytes),
          let rest : Traceful DY.Libsignal.PQXDH.AliceHandshakeOut := do
            let ek ← DY.Random.genRand 32
            guard (!DY.X25519.x25519LowOrder spk)
            guard (opk.all fun o => !DY.X25519.x25519LowOrder o)
            let entropy ← DY.Random.genRand 32
            let (ct, keys) := aliceAgreement ikA ek ikB spk pqpk opk entropy
            pure { ikA := DY.DiffieHellman.dhPk ikA, ikB, spk, pqpk, opk, ek := DY.DiffieHellman.dhPk ek, ct, keys }
          (rest.run tr0).1 = some o →
          bobDoneBaseKeys (rest.run tr0).2.val = bobDoneBaseKeys tr0 := by
        intro opk rest h18
        obtain ⟨_, h19, h20, ht10⟩ := run_bind_some h18; rw [(run_genRand_eq 32 tr0).2] at h20 ht10
        obtain ⟨_, h21, h22, ht11⟩ := run_bind_some h20; rw [(run_guard_some h21).2] at h22 ht11
        obtain ⟨_, h23, h24, ht12⟩ := run_bind_some h22; rw [(run_guard_some h23).2] at h24 ht12
        obtain ⟨_, _, _, ht13⟩ := run_bind_some h24
        rw [(run_genRand_eq 32 _).2, DY.Traceful.run_pure] at ht13
        rw [ht10, ht11, ht12, ht13,
            bobDoneBaseKeys_append_nonPq _ _ rfl, bobDoneBaseKeys_append_nonPq _ _ rfl]
      rw [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8]
      cases hbo : bh.opk with
      | none =>
        simp only [hbo] at h16 ⊢
        rw [DY.Traceful.run_bind, DY.Traceful.run_pure] at h16 ⊢; dsimp only at h16 ⊢
        exact htail_a none h16
      | some i =>
        simp only [hbo] at h16 ⊢
        obtain ⟨x, hx, h17, htx⟩ := run_bind_some h16
        rw [(run_receiveMessage_some hx).2] at h17 htx
        rw [htx]
        rw [DY.Traceful.run_bind, DY.Traceful.run_pure] at h17 ⊢; dsimp only at h17 ⊢
        exact htail_a (some x) h17
    obtain ⟨_, _, htail1, htr2⟩ := run_bind_some hrest; rw [(run_genRand_eq 32 _).2] at htail1 htr2
    obtain ⟨_, _, htail2, htr3⟩ := run_bind_some htail1; rw [(run_sendMessage_eq o.ek _).2] at htail2 htr3
    obtain ⟨_, _, htail3, htr4⟩ := run_bind_some htail2; rw [(run_sendMessage_eq o.ct _).2] at htail3 htr4
    obtain ⟨_, _, htail4, htr5⟩ := run_bind_some htail3; rw [(run_traceLength_eq _).2] at htail4 htr5
    obtain ⟨_, _, htail5, htr6⟩ := run_bind_some htail4; rw [(run_logEvent_eq (PQXDHEvent.AliceDone _ _ _ _ _ _ _ _ _ _) _).2] at htail5 htr6
    obtain ⟨_, _, htail6, htr7⟩ := run_bind_some htail5; rw [(run_logEvent_eq (TREvent.InitSession _ _ _ _) _).2] at htail6 htr7
    obtain ⟨_, _, _, htr8⟩ := run_bind_some htail6; rw [(run_logEvent_eq (ComposedEvent.HandshakeSession _ _) _).2] at htr8
    rw [htr1, htr2, htr3, htr4, htr5, htr6, htr7, htr8, (run_storeLocalState_eq a _ _).2,
        bobDoneBaseKeys_append_nonPq _ _ rfl, bobDoneBaseKeys_append_nonPq _ _ rfl,
        bobDoneBaseKeys_append_nonPq _ _ rfl, bobDoneBaseKeys_append_pq, List.append_nil,
        bobDoneBaseKeys_append_nonPq _ _ rfl, bobDoneBaseKeys_append_nonPq _ _ rfl,
        bobDoneBaseKeys_append_nonPq _ _ rfl, hbd_hs]
  | messageEncrypt me stateIdx coinsLen pqIdx =>
    have ho : ((DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx coinsLen pqIdx).run tr0).1.isSome = true := by
      have := hok (by simp [Step.cls]); unfold Step.ok Step.toInput at this
      rwa [stepIn_ok_eq DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, stateIdx, coinsLen, pqIdx) tr0] at this
    obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp ho
    unfold Step.next Step.toInput
    rw [stepIn_next_eq DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, stateIdx, coinsLen, pqIdx) tr0]
    change bobDoneBaseKeys (((DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx coinsLen pqIdx).run tr0).2.val) = _
    unfold DY.Libsignal.TripleRatchet.messageEncrypt at hrun ⊢
    obtain ⟨st, h1, h2, ht1⟩ := run_bind_some hrun; rw [(run_getLocalState_some h1).2] at h2 ht1
    obtain ⟨_, h3, h4, ht2⟩ := run_bind_some h2; rw [(run_guard_some h3).2] at h4 ht2
    obtain ⟨_, h5, h6, ht3⟩ := run_bind_some h4; rw [(run_genRand_eq 32 tr0).2] at h6 ht3
    obtain ⟨_, h7, h8, ht4⟩ := run_bind_some h6; rw [(run_genRand_eq coinsLen _).2] at h8 ht4
    obtain ⟨_, h9, h10, ht5⟩ := run_bind_some h8; rw [(run_sendMessage_eq _ _).2] at h10 ht5
    obtain ⟨_, h11, h12, ht6⟩ := run_bind_some h10; rw [(run_receiveMessage_some h11).2] at h12 ht6
    obtain ⟨_, h13, h14, ht7⟩ := run_bind_some h12; rw [(run_logEvent_eq _ _).2] at h14 ht7
    obtain ⟨_, _, _, ht8⟩ := run_bind_some h14
    rw [ht1, ht2, ht3, ht4]
    dsimp only [DY.Spqr.spqrSend]
    rw [ht5]; dsimp only [kdfCk]
    rw [ht6, ht7, ht8, (run_sendMessage_eq _ _).2,
        bobDoneBaseKeys_append_nonPq _ _ rfl, bobDoneBaseKeys_logMessageKeyAndStore,
        bobDoneBaseKeys_append_nonPq _ _ rfl, bobDoneBaseKeys_append_nonPq _ _ rfl,
        bobDoneBaseKeys_append_nonPq _ _ rfl, bobDoneBaseKeys_append_nonPq _ _ rfl]
  | messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx =>
    have ho : ((DY.Libsignal.TripleRatchet.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).run tr0).1.isSome = true := by
      have := hok (by simp [Step.cls]); unfold Step.ok Step.toInput at this
      rwa [stepIn_ok_eq DY.Libsignal.TripleRatchet.messageDecrypt.reachability (me, stateIdx, msgIdx, pqIdx, spqrMsgIdx) tr0] at this
    obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp ho
    unfold Step.next Step.toInput
    rw [stepIn_next_eq DY.Libsignal.TripleRatchet.messageDecrypt.reachability (me, stateIdx, msgIdx, pqIdx, spqrMsgIdx) tr0]
    change bobDoneBaseKeys (((DY.Libsignal.TripleRatchet.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).run tr0).2.val) = _
    unfold DY.Libsignal.TripleRatchet.messageDecrypt at hrun ⊢
    obtain ⟨st, h1, h2, ht1⟩ := run_bind_some hrun; rw [(run_getLocalState_some h1).2] at h2 ht1
    obtain ⟨msg, h3, h4, ht2⟩ := run_bind_some h2; rw [(run_receiveSignalMsg_props h3).2] at h4 ht2
    obtain ⟨pending, hdec, h5, ht3⟩ := run_bind_some h4
    obtain ⟨_, _, _, ht4⟩ := run_bind_some h5
    rw [ht1, ht2, ht3, ht4, bobDoneBaseKeys_pendingCommit,
        (bobDoneBaseKeys_pendingLogRatchet pending me _).2, bobDoneBaseKeys_decryptInMemory hdec]
  | messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx =>
    have ho : ((DY.Libsignal.TripleRatchet.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).run tr0).1.isSome = true := by
      have := hok (by simp [Step.cls]); unfold Step.ok Step.toInput at this
      rwa [stepIn_ok_eq DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability (me, stateIdx, msgIdx, skIdx, pqIdx, spqrMsgIdx) tr0] at this
    obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp ho
    unfold Step.next Step.toInput
    rw [stepIn_next_eq DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability (me, stateIdx, msgIdx, skIdx, pqIdx, spqrMsgIdx) tr0]
    change bobDoneBaseKeys (((DY.Libsignal.TripleRatchet.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).run tr0).2.val) = _
    unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped at hrun ⊢
    obtain ⟨st, h1, h2, ht1⟩ := run_bind_some hrun; rw [(run_getLocalState_some h1).2] at h2 ht1
    obtain ⟨msg, h3, h4, ht2⟩ := run_bind_some h2; rw [(run_receiveSignalMsg_props h3).2] at h4 ht2
    obtain ⟨evSk, _, h6, ht3⟩ := run_bind_some h4
    have hge_tr : ((DY.getEntry skIdx : Traceful (DY.ProtocolEvent.ExecEntryT TREvent)).run tr0).2.val = tr0 := by
      simp [DY.getEntry_eq_1, DY.Traceful.run_mk]
    rw [hge_tr] at h6 ht3
    cases hev : evSk.ev with
    | SkippedKeyStored s pk n seed rIdx srcIdx =>
      simp only [hev] at h6 ht3
      obtain ⟨_, h7, h8, ht4⟩ := run_bind_some h6; rw [(run_guard_some h7).2] at h8 ht4
      obtain ⟨_, h9, h10, ht5⟩ := run_bind_some h8; rw [(run_guardTrace_some h9).2] at h10 ht5
      rw [ht1, ht2, ht3, ht4, ht5]
      cases hsp : DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with
      | none => simp [hsp, DY.Traceful.run_failure] at h10
      | some sk =>
        simp only [hsp] at h10 ⊢
        obtain ⟨_, _, h12, ht6⟩ := run_bind_some h10; rw [(run_sendMessage_eq sk.2 tr0).2] at h12 ht6
        obtain ⟨_, h13, h14, ht7⟩ := run_bind_some h12; rw [(run_receiveMessage_some h13).2] at h14 ht7
        obtain ⟨_, h15, h16, ht8⟩ := run_bind_some h14; rw [(run_verifyMacAndDecrypt_props h15).1] at h16 ht8
        obtain ⟨_, _, h18, ht9⟩ := run_bind_some h16; rw [(run_logEvent_eq _ _).2] at h18 ht9
        obtain ⟨_, _, _, ht10⟩ := run_bind_some h18; rw [(run_logEvent_eq _ _).2] at ht10
        rw [ht6, ht7, ht8, ht9, ht10,
            bobDoneBaseKeys_logMessageKeyAndStore, bobDoneBaseKeys_append_nonPq _ _ rfl,
            bobDoneBaseKeys_append_nonPq _ _ rfl, bobDoneBaseKeys_append_nonPq _ _ rfl]
    | _ => simp only [hev, DY.Traceful.run_failure] at h6; cases h6
  | exposeKey me stateIdx k =>
    have ho : ((DY.Libsignal.TripleRatchet.exposeKey me stateIdx k).run tr0).1.isSome = true := by
      have := hok (by simp [Step.cls]); unfold Step.ok Step.toInput at this
      rwa [stepIn_ok_eq DY.Libsignal.TripleRatchet.exposeKey.reachability (me, stateIdx, k) tr0] at this
    obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp ho
    unfold Step.next Step.toInput
    rw [stepIn_next_eq DY.Libsignal.TripleRatchet.exposeKey.reachability (me, stateIdx, k) tr0]
    change bobDoneBaseKeys (((DY.Libsignal.TripleRatchet.exposeKey me stateIdx k).run tr0).2.val) = _
    unfold DY.Libsignal.TripleRatchet.exposeKey at hrun ⊢
    obtain ⟨st, h1, h2, ht1⟩ := run_bind_some hrun; rw [(run_getLocalState_some h1).2] at h2 ht1
    rw [ht1]
    cases k with
    | rk | dhs | cks =>
      obtain ⟨_, _, _, ht2⟩ := run_bind_some h2
      rw [ht2, (run_logEvent_eq _ tr0).2, (run_sendMessage_eq _ _).2,
          bobDoneBaseKeys_append_nonPq _ _ rfl, bobDoneBaseKeys_append_nonPq _ _ rfl]
    | ckr pk =>
      cases hfc : findRecvChain st.recv pk with
      | none => simp [hfc, DY.Traceful.run_failure] at h2
      | some c =>
        simp only [hfc] at h2 ⊢
        obtain ⟨_, _, _, ht2⟩ := run_bind_some h2
        rw [ht2, (run_logEvent_eq _ tr0).2, (run_sendMessage_eq _ _).2,
            bobDoneBaseKeys_append_nonPq _ _ rfl, bobDoneBaseKeys_append_nonPq _ _ rfl]
  | exposeSpqr me stateIdx =>
    have ho : ((DY.Libsignal.TripleRatchet.exposeSpqr me stateIdx).run tr0).1.isSome = true := by
      have := hok (by simp [Step.cls]); unfold Step.ok Step.toInput at this
      rwa [stepIn_ok_eq DY.Libsignal.TripleRatchet.exposeSpqr.reachability (me, stateIdx) tr0] at this
    obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp ho
    unfold Step.next Step.toInput
    rw [stepIn_next_eq DY.Libsignal.TripleRatchet.exposeSpqr.reachability (me, stateIdx) tr0]
    change bobDoneBaseKeys (((DY.Libsignal.TripleRatchet.exposeSpqr me stateIdx).run tr0).2.val) = _
    unfold DY.Libsignal.TripleRatchet.exposeSpqr at hrun ⊢
    obtain ⟨st, h1, h2, ht1⟩ := run_bind_some hrun; rw [(run_getLocalState_some h1).2] at h2 ht1
    obtain ⟨_, _, _, ht2⟩ := run_bind_some h2
    rw [ht1, ht2, (run_logEvent_eq _ tr0).2, (run_sendMessage_eq _ _).2,
        bobDoneBaseKeys_append_nonPq _ _ rfl, bobDoneBaseKeys_append_nonPq _ _ rfl]
  | exposeSkipped skIdx =>
    have ho : ((DY.Libsignal.TripleRatchet.exposeSkipped skIdx).run tr0).1.isSome = true := by
      have := hok (by simp [Step.cls]); unfold Step.ok Step.toInput at this
      rwa [stepIn_ok_eq DY.Libsignal.TripleRatchet.exposeSkipped.reachability skIdx tr0] at this
    obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp ho
    unfold Step.next Step.toInput
    rw [stepIn_next_eq DY.Libsignal.TripleRatchet.exposeSkipped.reachability skIdx tr0]
    change bobDoneBaseKeys (((DY.Libsignal.TripleRatchet.exposeSkipped skIdx).run tr0).2.val) = _
    unfold DY.Libsignal.TripleRatchet.exposeSkipped at hrun ⊢
    obtain ⟨e, _, h2, ht1⟩ := run_bind_some hrun
    have hge_tr : ((DY.getEntry skIdx : Traceful (DY.ProtocolEvent.ExecEntryT TREvent)).run tr0).2.val = tr0 := by
      simp [DY.getEntry_eq_1, DY.Traceful.run_mk]
    rw [hge_tr] at h2 ht1
    cases hev : e.ev with
    | SkippedKeyStored _ _ _ _ _ _ =>
      simp only [hev] at h2 ht1
      obtain ⟨_, hg, h3, ht2⟩ := run_bind_some h2; rw [(run_guardTrace_some hg).2] at h3 ht2
      obtain ⟨_, _, _, ht3⟩ := run_bind_some h3
      rw [ht1, ht2, ht3, (run_logEvent_eq _ tr0).2, (run_sendMessage_eq _ _).2,
          bobDoneBaseKeys_append_nonPq _ _ rfl, bobDoneBaseKeys_append_nonPq _ _ rfl]
    | _ => simp only [hev, DY.Traceful.run_failure] at h2; cases h2
  | compromiseIK p idx =>
    have ho : ((DY.Libsignal.PQXDH.compromiseIK p idx).run tr0).1.isSome = true := by
      have := hok (by simp [Step.cls]); unfold Step.ok Step.toInput at this
      rwa [stepIn_ok_eq DY.Libsignal.PQXDH.compromiseIK.reachability (p, idx) tr0] at this
    obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp ho
    unfold Step.next Step.toInput
    rw [stepIn_next_eq DY.Libsignal.PQXDH.compromiseIK.reachability (p, idx) tr0]
    change bobDoneBaseKeys (((DY.Libsignal.PQXDH.compromiseIK p idx).run tr0).2.val) = _
    unfold DY.Libsignal.PQXDH.compromiseIK at hrun ⊢
    obtain ⟨_, h1, h2, ht1⟩ := run_bind_some hrun; rw [(run_getKey_some h1).2] at h2 ht1
    obtain ⟨_, _, _, ht2⟩ := run_bind_some h2
    rw [ht1, ht2, (run_logEvent_eq _ tr0).2, (run_sendMessage_eq _ _).2,
        bobDoneBaseKeys_append_nonPq _ _ rfl, bobDoneBaseKeys_append_pq, List.append_nil]
  | compromiseSPK b idx =>
    have ho : ((DY.Libsignal.PQXDH.compromiseSPK b idx).run tr0).1.isSome = true := by
      have := hok (by simp [Step.cls]); unfold Step.ok Step.toInput at this
      rwa [stepIn_ok_eq DY.Libsignal.PQXDH.compromiseSPK.reachability (b, idx) tr0] at this
    obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp ho
    unfold Step.next Step.toInput
    rw [stepIn_next_eq DY.Libsignal.PQXDH.compromiseSPK.reachability (b, idx) tr0]
    change bobDoneBaseKeys (((DY.Libsignal.PQXDH.compromiseSPK b idx).run tr0).2.val) = _
    unfold DY.Libsignal.PQXDH.compromiseSPK at hrun ⊢
    obtain ⟨_, h1, h2, ht1⟩ := run_bind_some hrun; rw [(run_getKey_some h1).2] at h2 ht1
    obtain ⟨_, _, _, ht2⟩ := run_bind_some h2
    rw [ht1, ht2, (run_logEvent_eq _ tr0).2, (run_sendMessage_eq _ _).2,
        bobDoneBaseKeys_append_nonPq _ _ rfl, bobDoneBaseKeys_append_pq, List.append_nil]
  | compromiseOPK b idx =>
    have ho : ((DY.Libsignal.PQXDH.compromiseOPK b idx).run tr0).1.isSome = true := by
      have := hok (by simp [Step.cls]); unfold Step.ok Step.toInput at this
      rwa [stepIn_ok_eq DY.Libsignal.PQXDH.compromiseOPK.reachability (b, idx) tr0] at this
    obtain ⟨_, hrun⟩ := Option.isSome_iff_exists.mp ho
    unfold Step.next Step.toInput
    rw [stepIn_next_eq DY.Libsignal.PQXDH.compromiseOPK.reachability (b, idx) tr0]
    change bobDoneBaseKeys (((DY.Libsignal.PQXDH.compromiseOPK b idx).run tr0).2.val) = _
    unfold DY.Libsignal.PQXDH.compromiseOPK at hrun ⊢
    obtain ⟨_, h1, h2, ht1⟩ := run_bind_some hrun; rw [(run_getKey_some h1).2] at h2 ht1
    obtain ⟨_, hg, h3, ht2⟩ := run_bind_some h2; rw [(run_pqGuardTrace_some hg).2] at h3 ht2
    obtain ⟨_, _, _, ht3⟩ := run_bind_some h3
    rw [ht1, ht2, ht3, (run_logEvent_eq _ tr0).2, (run_sendMessage_eq _ _).2,
        bobDoneBaseKeys_append_nonPq _ _ rfl, bobDoneBaseKeys_append_pq, List.append_nil]

theorem bobDoneBaseKeys_setupTrace (r0 : ProtocolSetup) (hNe : r0.alice ≠ r0.bob) :
    bobDoneBaseKeys (setupTrace r0) = [] := by
  have hAux : ∀ {E : Type} [ExecTraceTypes.Has E] (trX : ExecTrace) (e : E),
      (∀ b a i1 i2 s p o ek ct k,
        (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
          Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) ≠
          some ⟨.BobDone b a i1 i2 s p o ek ct k⟩) →
      bobDoneBaseKeys (trX.append e) = bobDoneBaseKeys trX := by
    intro E _ trX e hnb
    unfold bobDoneBaseKeys
    have hlen : (trX.append e).length = trX.length + 1 := by
      simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
    rw [hlen, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
    have hstep_eq : ∀ i ∈ List.range trX.length,
        (match (trX.append e).getEventAt PQXDHEvent i with
          | some (.BobDone _ _ _ _ _ _ _ ek _ _) => some ek
          | _ => none) =
        (match trX.getEventAt PQXDHEvent i with
          | some (.BobDone _ _ _ _ _ _ _ ek _ _) => some ek
          | _ => none) := by
      intro i hi; rw [List.mem_range] at hi
      rw [getEventAt_eq_map, getEventAt_eq_map, at?_append_of_lt trX e hi]
    cases hev : (trX.append e).getEventAt PQXDHEvent trX.length with
    | none =>
      simp only [List.append_nil]
      exact List.filterMap_congr hstep_eq
    | some ev =>
      cases ev with
      | BobDone b a i1 i2 s p o ek ct k =>
        rw [getEventAt_eq_map] at hev
        cases hat : ((trX.append e).at? trX.length : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
        | none => rw [hat] at hev; cases hev
        | some evE =>
          rw [hat] at hev; dsimp only [Option.map_some] at hev
          injection hev with hev'
          rcases at?_append_cases hat with ⟨hlt, _⟩ | ⟨_, hproj⟩
          · omega
          · exact False.elim (hnb b a i1 i2 s p o ek ct k
              (by rw [hproj]; cases evE; simp only at hev'; subst hev'; rfl))
      | IdentityRegistered _ _ _ _ | SignedPrekeyPublished _ _ | PQPrekeyPublished _ _
      | OneTimePrekeyPublished _ _ | AliceDone _ _ _ _ _ _ _ _ _ _ | OPKUsed _ _
      | CompromisedIK _ _ | CompromisedSPK _ _ | CompromisedPQSPK _ _ | CompromisedOPK _ _
      | BrokenDH | BrokenKEM =>
        simp only [List.append_nil]
        exact List.filterMap_congr hstep_eq
  have hNil : bobDoneBaseKeys Trace.nil = [] := by
    simp [bobDoneBaseKeys, DY.Trace.length_eq_1]
  have h4 : bobDoneBaseKeys (setupTr4 r0.alice r0.bob) = [] := by
    unfold setupTr4 Symbolic.Swarm.CREF.TR.setupTr3 Symbolic.Swarm.CREF.TR.setupTr2 Symbolic.Swarm.CREF.TR.setupTr1
    repeat (rw [hAux _ _ (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)])
    exact hNil
  rw [setupTrace_eq_explicit r0 hNe]
  cases r0.withOpk
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact h4
  · simp only [↓reduceIte]; unfold setupTr5
    repeat (rw [hAux _ _ (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)])
    exact h4

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
