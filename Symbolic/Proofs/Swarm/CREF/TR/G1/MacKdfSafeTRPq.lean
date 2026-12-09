/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase
public import Symbolic.Proofs.Swarm.COMPOSED.CompPresBob -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompPubInv
import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra
import Symbolic.Proofs.Swarm.CREF.Prelude
import DyLeanLemmas.DY.Bytes.AttackerKnowledge

/-!
# MAC and KDF Safety Invariant with SPQR Send-Message Witness

Strengthens the `Trunc.trunc8` branch of `MacKdfSafeTR` (`MacKdfSafeTRPq`, `MacKdfPqInv`) to
record that honest `messageEncrypt` MACs carry a `Spqr.SendMsg` payload, via `SafeCoreBase`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1

cref_open
open DY DY.Comparse DY.DiffieHellman
open DY.Libsignal.TripleRatchet
open DY.Libsignal.TripleRatchet (createChain hmac kdfCk chainKeyAt lit litByte)
open DY.Libsignal.PQXDH (pqxdhKdf pqxdhLabel)
open Symbolic.Swarm.COMPOSED.CompInv
open Symbolic.Swarm.COMPOSED
open Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

/-! ## Input validity and `MacKdfSafeTRPq` -/

@[expose] def TruncInputValidTRPq (T : ExecTrace) (inp : DY.Bytes) : Prop := inp.AttackerKnows T ∨
  ∃ pqSalt seed myIk peerIk a ns pn m st coins, inp = hmac (trMsgKeys pqSalt seed).macKey
      (Concat.concat myIk (Concat.concat peerIk (trHonestWireMsg (dhPk a) ns pn
          (SymEnc.symEnc (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv m)
          ({ st := st, coins := coins } : DY.Spqr.SendMsg.SubF DY.Bytes).pack)))

@[expose] def IsRatchetOrPqxdhBlock23Pq (b1 i : DY.Bytes) : Prop :=
  i = Concat.concat b1 (Concat.concat (lit "WhisperRatchet") (litByte 2)) ∨
  i = Concat.concat b1 (Concat.concat pqxdhLabel (litByte 2)) ∨
  i = Concat.concat b1 (Concat.concat pqxdhLabel (litByte 3))

@[expose] def KdfInputValidTRPq (T : ExecTrace) (s i : DY.Bytes) : Prop := (s.AttackerKnows T ∧ i.AttackerKnows T) ∨
  (i = litByte 0x01 ∧ ∃ j ses pk n rIdx src,
      T.EventLoggedAt (TREvent.SkippedKeyStored ses pk n (KdfExtract.kdfExtract s i) rIdx src) j) ∨
  i = litByte 0x02 ∨
  i = Concat.concat (lit "WhisperRatchet") (litByte 1) ∨
  ∃ b1, IsRatchetOrPqxdhBlock23Pq b1 i

theorem KdfInputValidTRPq.mono {T T' : ExecTrace} (hle : T ≤ T') {s i : DY.Bytes}
    (h : KdfInputValidTRPq T s i) : KdfInputValidTRPq T' s i := by
  rcases h with ⟨hs, hi⟩ | ⟨h01, j, ses, pk, n, rIdx, src, hev⟩ | h02 | hwr1 | hwr2
  · exact .inl ⟨DY.Bytes.AttackerKnows_le s T T' hle hs, DY.Bytes.AttackerKnows_le i T T' hle hi⟩
  · exact .inr (.inl ⟨h01, j, ses, pk, n, rIdx, src, evAt_mono hle hev⟩)
  · exact .inr (.inr (.inl h02))
  · exact .inr (.inr (.inr (.inl hwr1)))
  · exact .inr (.inr (.inr (.inr hwr2)))

theorem TruncInputValidTRPq.mono {T T' : ExecTrace} (hle : T ≤ T') {inp : DY.Bytes}
    (h : TruncInputValidTRPq T inp) : TruncInputValidTRPq T' inp :=
  h.imp (DY.Bytes.AttackerKnows_le inp T T' hle) id

abbrev macKdfSafeTRPqSpec : SafeSpec where
  PKdf := KdfInputValidTRPq
  PTrunc := TruncInputValidTRPq
  kdf_mono hle h := h.mono hle
  trunc_mono hle h := h.mono hle
  kdf_ak hs hi := .inl ⟨hs, hi⟩
  trunc_ak hm := .inl hm

abbrev MacKdfSafeTRPq : ExecTrace → DY.Bytes → Prop := SafeTerm macKdfSafeTRPqSpec
abbrev MacKdfPqInv : ExecTrace → Prop := SafeInv macKdfSafeTRPqSpec

theorem macKdfSafeTRPq_kdfExtract_iff {T : ExecTrace} (s i : DY.Bytes) :
    MacKdfSafeTRPq T (KdfExtract.kdfExtract s i) ↔ KdfInputValidTRPq T s i :=
  safeTerm_kdfExtract_iff s i

theorem macKdfSafeTRPq_trunc8_iff {T : ExecTrace} (inp : DY.Bytes) :
    MacKdfSafeTRPq T (Trunc.trunc8 inp) ↔ TruncInputValidTRPq T inp :=
  safeTerm_trunc8_iff inp

theorem MacKdfSafeTRPq.mono {T T' : ExecTrace} (hle : T ≤ T') {b : DY.Bytes}
    (h : MacKdfSafeTRPq T b) : MacKdfSafeTRPq T' b :=
  SafeTerm.mono h hle

private theorem macKdfPqReachSpec : SafeReachSpec macKdfSafeTRPqSpec where
  pqxdh_pqr _ _ := .kdfExtract (.inr (.inr (.inr (.inr ⟨_, .inr (.inr rfl)⟩))))
  encrypt_mac := fun _ _ _ _ _ _ _ hwire hmac _ => by
    rw [hmac, hwire]; exact .trunc8 (.inr ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩)
  expose_rk hinv hst _ := by
    obtain ⟨_, _, _, _, _, _, _, ⟨_, _, _, hrk⟩, _, _⟩ := hinv.trStOK _ _ _ hst
    rw [hrk]; exact .kdfExtract (.inr (.inr (.inr (.inl rfl))))
  expose_cks hinv hst _ := by
    obtain ⟨_, _, _, _, _, _, _, _, ⟨_, _, _, n, _, hcks⟩, _⟩ := hinv.trStOK _ _ _ hst
    rw [hcks]
    exact safeTerm_chainKeyAt_of_kdf (S := macKdfSafeTRPqSpec) (fun _ => .kdfExtract (.inr (.inr (.inl rfl))))
      (.kdfExtract (.inr (.inr (.inr (.inr ⟨_, .inl rfl⟩))))) n
  expose_ckr hinv hst hmem _ := by
    obtain ⟨_, _, _, hkeys, _, _, _, _, _, hrecv⟩ := hinv.trStOK _ _ _ hst
    obtain ⟨ikm, hikm⟩ := CompInv.CompPubInv.handshakeKeysAt_eq_pqxdhKdf hinv hkeys
    rcases hrecv _ hmem with ⟨_, _, hck⟩ | ⟨n, _, _, hck⟩ | ⟨_, _, _, n, _, hck⟩
    · rw [hck, hikm]; exact .kdfExtract (.inr (.inr (.inr (.inr ⟨_, .inr (.inl rfl)⟩))))
    · rw [hck, hikm]
      exact safeTerm_chainKeyAt_of_kdf (S := macKdfSafeTRPqSpec) (fun _ => .kdfExtract (.inr (.inr (.inl rfl))))
        (.kdfExtract (.inr (.inr (.inr (.inr ⟨_, .inr (.inl rfl)⟩))))) (n + 1)
    · rw [hck]
      exact safeTerm_chainKeyAt_of_kdf (S := macKdfSafeTRPqSpec) (fun _ => .kdfExtract (.inr (.inr (.inl rfl))))
        (.kdfExtract (.inr (.inr (.inr (.inr ⟨_, .inl rfl⟩))))) n
  expose_skipped := fun {_ _ _ _ seed _ _ _ _} hinv hev hle => by
    obtain ⟨_, _, _, _, hseed⟩ := hinv.skipOK _ _ _ _ _ _ _ hev
    have hshape : ∃ c, seed = (kdfCk c).2 := by rcases hseed with ⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> exact ⟨_, rfl⟩
    obtain ⟨c, rfl⟩ := hshape
    exact .kdfExtract (.inr (.inl ⟨rfl, _, _, _, _, _, _, evAt_mono hle hev⟩))

theorem macKdfPqInv_of_reachable {tr : ExecTrace}
    (hr : tr.Reachable DY.Libsignal.Composed.reachability) : MacKdfPqInv tr :=
  safeInv_of_reachable macKdfPqReachSpec hr

theorem macKdfSafeTRPq_of_attackerKnows_reachable {T : ExecTrace}
    (hT : T.Reachable DY.Libsignal.Composed.reachability)
    {b : DY.Bytes} (hAK : b.AttackerKnows T) : MacKdfSafeTRPq T b :=
  safeTerm_of_attackerKnows_reachable macKdfPqReachSpec hT hAK

/-! ## Symbolic MAC inversion with `Spqr.SendMsg` witness -/

theorem IsRatchetOrPqxdhBlock23Pq.ne_whisperMessageKeys {b1 b1' : DY.Bytes} {n : UInt8}
    (h : IsRatchetOrPqxdhBlock23Pq b1 (Concat.concat b1' (Concat.concat (lit "WhisperMessageKeys") (litByte n)))) :
    False := by
  rcases h with h | h | h
  · exact Ne.symm CompTermAlgebra.lit_whisperRatchet_ne_whisperMessageKeys (concat_inj (concat_inj h).2).1
  · exact Ne.symm CompTermAlgebra.pqxdhLabel_ne_whisperMessageKeys (concat_inj (concat_inj h).2).1
  · exact Ne.symm CompTermAlgebra.pqxdhLabel_ne_whisperMessageKeys (concat_inj (concat_inj h).2).1

theorem IsRatchetOrPqxdhBlock23Pq.ne_trWireMsg {b1 l1 l2 : DY.Bytes} {x : TrWire.TrWireMsg.SubF DY.Bytes}
    (h : IsRatchetOrPqxdhBlock23Pq b1 (Concat.concat l1 (Concat.concat l2 x.pack))) : False := by
  rcases h with h | h | h <;> exact trWireMsg_pack_ne_literal x _ (concat_inj (concat_inj h).2).2

end Symbolic.Swarm.CREF.TR.G1
