/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.KdfProvNon01Defs
public import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTR -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompPubInv
import Symbolic.Proofs.Swarm.COMPOSED.CompRatchet
import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra
import Symbolic.Proofs.Swarm.CREF.Prelude

/-!
# KDF Provenance Invariant

Proves that `KdfProvInv` holds on every reachable composed trace via `SafeCoreBase`. As a
consequence (`kdfProv_non01_of_reachable`), if the attacker knows `kdfExtract s i` at a chain-key
or root-key label, then either the attacker knows `s` or the term is the root key, sending chain
key, or a receiving chain key of a stored `TRState`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1

cref_open
open DY DY.Comparse DY.DiffieHellman
open DY.Libsignal.TripleRatchet (createChain kdfCk lit litByte)
open DY.Libsignal.PQXDH (pqxdhLabel)
open Symbolic.Swarm.COMPOSED.CompInv
open Symbolic.Swarm.COMPOSED
open Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

abbrev KdfProvInv : ExecTrace → Prop := SafeInv kdfProvSafeSpec

private theorem kdfProvSafe_of_eq_createChain_fst {T : ExecTrace} {rk pk sk x : DY.Bytes}
    (hx : x = (createChain rk pk sk).1) (h : HonestKdfOut T x) : KdfProvSafe T x := by
  subst hx; exact kdfProvSafe_createChain_fst T rk pk sk h

private theorem kdfProvReachSpec : SafeReachSpec kdfProvSafeSpec where
  pqxdh_pqr := kdfProvSafe_pqxdhKdf_pqr
  encrypt_mac := fun _ _ _ _ _ _ _ _ hmac _ => by rw [hmac]; exact .trunc8 trivial
  expose_rk := fun {_ _ me stateIdx st} hinv hst hle => by
    obtain ⟨_, _, _, _, _, _, _, ⟨_, _, _, hrk⟩, _, _⟩ := hinv.trStOK me st stateIdx hst
    exact kdfProvSafe_of_eq_createChain_fst hrk ⟨me, st, stateIdx, hst.mono hle, .inl rfl⟩
  expose_cks := fun {_ _ me stateIdx st} hinv hst hle => by
    obtain ⟨_, _, _, _, _, _, _, _, ⟨_, _, _, _, _, hcks⟩, _⟩ := hinv.trStOK me st stateIdx hst
    exact kdfProvSafe_of_eq_chainKeyAt_createChain_snd hcks ⟨me, st, stateIdx, hst.mono hle, .inr (.inl rfl)⟩
  expose_ckr := fun {_ _ me stateIdx st c} hinv hst hmem hle => by
    obtain ⟨_, _, _, hkeys, _, _, _, _, _, hrecv⟩ := hinv.trStOK me st stateIdx hst
    have ho : HonestKdfOut _ c.chainKey := ⟨me, st, stateIdx, hst.mono hle, .inr (.inr ⟨c, hmem, rfl⟩)⟩
    obtain ⟨ikm, hikm⟩ := CompInv.CompPubInv.handshakeKeysAt_eq_pqxdhKdf hinv hkeys
    rcases hrecv c hmem with ⟨_, _, hck⟩ | ⟨n, _, _, hck⟩ | ⟨_, _, _, _, _, hck⟩
    · exact kdfProvSafe_of_eq_chainKeyAt_pqxdhKdf_ck (n := 0) (by rw [hck, hikm]; rfl) ho
    · exact kdfProvSafe_of_eq_chainKeyAt_pqxdhKdf_ck (n := n + 1) (by rw [hck, hikm]) ho
    · exact kdfProvSafe_of_eq_chainKeyAt_createChain_snd hck ho
  expose_skipped := fun {_ _ _ _ seed _ _ _ _} hinv hev hle => by
    obtain ⟨_, _, _, _, hseed⟩ := hinv.skipOK _ _ _ _ _ _ _ hev
    have hshape : ∃ c, seed = (kdfCk c).2 := by rcases hseed with ⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> exact ⟨_, rfl⟩
    obtain ⟨c, rfl⟩ := hshape
    exact kdfProvSafe_kdfCk_snd _ c ⟨_, _, _, _, _, _, evAt_mono hle hev⟩

theorem kdfProvInv_nil : KdfProvInv Trace.nil := safeInv_nil kdfProvSafeSpec

theorem kdfProvInv_of_reachable {tr : ExecTrace} (hr : ReachableTrace tr) : KdfProvInv tr :=
  safeInv_of_reachable kdfProvReachSpec hr

theorem kdfProvSafe_of_attackerKnows_reachable {T : ExecTrace} (hT : ReachableTrace T)
    {b : DY.Bytes} (hAK : b.AttackerKnows T) : KdfProvSafe T b :=
  safeTerm_of_attackerKnows_reachable kdfProvReachSpec hT hAK

theorem kdfInputValidProv_of_attackerKnows_reachable {T : ExecTrace} (hT : ReachableTrace T)
    {s i : DY.Bytes} (h : (KdfExtract.kdfExtract s i).AttackerKnows T) : KdfInputValidProv T s i :=
  (kdfProvSafe_kdfExtract_iff s i).mp (kdfProvSafe_of_attackerKnows_reachable hT h)

/-! ## Label-case provenance corollaries -/

theorem kdfProv_non01_of_reachable {T : ExecTrace} (hT : ReachableTrace T) {s i : DY.Bytes}
    (hk : (KdfExtract.kdfExtract s i).AttackerKnows T) (h01 : i ≠ litByte 0x01)
    (hpq3 : ∀ b1, i ≠ Concat.concat b1 (Concat.concat pqxdhLabel (litByte 3))) :
    s.AttackerKnows T ∨ HonestKdfOut T (KdfExtract.kdfExtract s i) := by
  rcases kdfInputValidProv_of_attackerKnows_reachable hT hk with
    ⟨hs, _⟩ | ⟨hi, _⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, _, ho⟩ | ⟨_, _, ho⟩ | ⟨b1, hi⟩
  · exact .inl hs
  · exact absurd hi h01
  · exact .inr ho
  · exact .inr ho
  · exact .inr ho
  · exact .inr ho
  · exact absurd hi (hpq3 b1)

private theorem litByte_ne_pq3 (x : UInt8) (b1 : DY.Bytes) :
    litByte x ≠ Concat.concat b1 (Concat.concat pqxdhLabel (litByte 3)) :=
  fun h => concat_ne_literal _ _ _ h.symm

private theorem concat_concat_ne_pq3 (a l : DY.Bytes) {x : UInt8} (hx : x ≠ 3) (b1 : DY.Bytes) :
    Concat.concat a (Concat.concat l (litByte x)) ≠
      Concat.concat b1 (Concat.concat pqxdhLabel (litByte 3)) := fun h =>
  hx (CompTermAlgebra.litByte_inj (CompTermAlgebra.concat_inj (CompTermAlgebra.concat_inj h).2).2)

theorem kdfProv_litByte02_of_reachable {T : ExecTrace} (hT : ReachableTrace T) {s : DY.Bytes}
    (hk : (KdfExtract.kdfExtract s (litByte 0x02)).AttackerKnows T) :
    s.AttackerKnows T ∨ HonestKdfOut T (KdfExtract.kdfExtract s (litByte 0x02)) :=
  kdfProv_non01_of_reachable hT hk (fun h => absurd (CompTermAlgebra.litByte_inj h) (by decide)) (litByte_ne_pq3 _)

theorem kdfProv_wr2_of_reachable {T : ExecTrace} (hT : ReachableTrace T) {s b1 : DY.Bytes}
    (hk : (KdfExtract.kdfExtract s
      (Concat.concat b1 (Concat.concat (lit "WhisperRatchet") (litByte 2)))).AttackerKnows T) :
    s.AttackerKnows T ∨ HonestKdfOut T (KdfExtract.kdfExtract s
      (Concat.concat b1 (Concat.concat (lit "WhisperRatchet") (litByte 2)))) :=
  kdfProv_non01_of_reachable hT hk (fun h => concat_ne_literal _ _ _ h) (concat_concat_ne_pq3 _ _ (by decide))

end Symbolic.Swarm.CREF.TR.G1
