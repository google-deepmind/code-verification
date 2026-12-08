/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Aesop.BuiltinRules
public import Mathlib.Tactic.ToDual
public import Symbolic.Proofs.Swarm.COMPOSED.CompInvDefs
public import Symbolic.Specifications.Model.Composed
public import Symbolic.Specifications.Model.Instance
public import Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase
import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra
import Symbolic.Proofs.Swarm.CREF.Prelude
import DyLeanLemmas.DY.Bytes.AttackerKnowledge

/-!
# KDF Provenance Predicate

Defines `HonestKdfOut`, `KdfInputValidProv`, and the descent predicate `KdfProvSafe` via
`SafeCoreBase`, recording stored-state provenance (`HonestKdfOut`) for `kdfExtract` terms at
chain-key and root-key labels.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1

cref_open
open DY DY.Comparse DY.DiffieHellman
open DY.Libsignal.TripleRatchet
open DY.Libsignal.TripleRatchet (createChain kdfCk chainKeyAt lit litByte)
open DY.Libsignal.PQXDH (pqxdhKdf pqxdhLabel)
open Symbolic.Swarm.COMPOSED.CompInv
open Symbolic.Swarm.COMPOSED
open Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

/-! ## Provenance predicates -/

/-- `x` is the root key, the sending chain key, or a receiving chain key of a `TRState` stored at
some index of `T`. -/
@[expose] def HonestKdfOut (T : ExecTrace) (x : DY.Bytes) : Prop :=
  ∃ me st idx, TRStoredAt T me st idx ∧ (x = st.rk ∨ x = st.cks ∨ ∃ c ∈ st.recv, x = c.chainKey)

/-- `KdfInputValidTR` with provenance in the chain-key / root-key label cases. -/
@[expose] def KdfInputValidProv (T : ExecTrace) (s i : DY.Bytes) : Prop := (s.AttackerKnows T ∧ i.AttackerKnows T) ∨
  (i = litByte 0x01 ∧ ∃ j ses pk n rIdx src,
      T.EventLoggedAt (TREvent.SkippedKeyStored ses pk n (KdfExtract.kdfExtract s i) rIdx src) j) ∨
  (i = litByte 0x02 ∧ HonestKdfOut T (KdfExtract.kdfExtract s i)) ∨
  (i = Concat.concat (lit "WhisperRatchet") (litByte 1) ∧ HonestKdfOut T (KdfExtract.kdfExtract s i)) ∨
  (∃ b1, i = Concat.concat b1 (Concat.concat (lit "WhisperRatchet") (litByte 2)) ∧
    HonestKdfOut T (KdfExtract.kdfExtract s i)) ∨
  (∃ b1, i = Concat.concat b1 (Concat.concat pqxdhLabel (litByte 2)) ∧ HonestKdfOut T (KdfExtract.kdfExtract s i)) ∨
  (∃ b1, i = Concat.concat b1 (Concat.concat pqxdhLabel (litByte 3)))

theorem HonestKdfOut.mono {T T' : ExecTrace} (hle : T ≤ T') {x : DY.Bytes}
    (h : HonestKdfOut T x) : HonestKdfOut T' x := by
  obtain ⟨me, st, idx, hst, hx⟩ := h; exact ⟨me, st, idx, hst.mono hle, hx⟩

theorem KdfInputValidProv.mono {T T' : ExecTrace} (hle : T ≤ T') {s i : DY.Bytes}
    (h : KdfInputValidProv T s i) : KdfInputValidProv T' s i := by
  rcases h with ⟨hs, hi⟩ | ⟨h01, j, ses, pk, n, rIdx, src, hev⟩ | ⟨h02, ho⟩ | ⟨hwr1, ho⟩ |
    ⟨b1, hwr2, ho⟩ | ⟨b1, hpq2, ho⟩ | hpq3
  · exact .inl ⟨DY.Bytes.AttackerKnows_le s T T' hle hs, DY.Bytes.AttackerKnows_le i T T' hle hi⟩
  · exact .inr (.inl ⟨h01, j, ses, pk, n, rIdx, src, evAt_mono hle hev⟩)
  · exact .inr (.inr (.inl ⟨h02, ho.mono hle⟩))
  · exact .inr (.inr (.inr (.inl ⟨hwr1, ho.mono hle⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨b1, hwr2, ho.mono hle⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨b1, hpq2, ho.mono hle⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr hpq3)))))

abbrev kdfProvSafeSpec : SafeSpec where
  PKdf := KdfInputValidProv
  kdf_mono hle h := h.mono hle
  kdf_ak hs hi := .inl ⟨hs, hi⟩

abbrev KdfProvSafe : ExecTrace → DY.Bytes → Prop := SafeTerm kdfProvSafeSpec

theorem KdfProvSafe.mono {T T' : ExecTrace} (hle : T ≤ T') {b : DY.Bytes} (h : KdfProvSafe T b) : KdfProvSafe T' b :=
  SafeTerm.mono h hle

theorem kdfProvSafe_kdfExtract_iff {T : ExecTrace} (s i : DY.Bytes) :
    KdfProvSafe T (KdfExtract.kdfExtract s i) ↔ KdfInputValidProv T s i :=
  safeTerm_kdfExtract_iff s i

theorem attackerKnows_imp_kdfProvSafe {T : ExecTrace}
    (hbase : ∀ b : DY.Bytes, T.BaseAttackerKnows b → KdfProvSafe T b)
    {b : DY.Bytes} (hAK : b.AttackerKnows T) : KdfProvSafe T b :=
  attackerKnows_imp_safeTerm hbase hAK

theorem kdfProvSafe_kdfCk_fst (T : ExecTrace) (ck : DY.Bytes) (h : HonestKdfOut T (kdfCk ck).1) :
    KdfProvSafe T (kdfCk ck).1 := .kdfExtract (.inr (.inr (.inl ⟨rfl, h⟩)))

theorem kdfProvSafe_kdfCk_snd (T : ExecTrace) (ck : DY.Bytes)
    (h : ∃ j ses pk n rIdx src, T.EventLoggedAt (TREvent.SkippedKeyStored ses pk n (kdfCk ck).2 rIdx src) j) :
    KdfProvSafe T (kdfCk ck).2 := .kdfExtract (.inr (.inl ⟨rfl, h⟩))

theorem kdfProvSafe_createChain_fst (T : ExecTrace) (rk pk sk : DY.Bytes)
    (h : HonestKdfOut T (createChain rk pk sk).1) :
    KdfProvSafe T (createChain rk pk sk).1 := .kdfExtract (.inr (.inr (.inr (.inl ⟨rfl, h⟩))))

theorem kdfProvSafe_createChain_snd (T : ExecTrace) (rk pk sk : DY.Bytes)
    (h : HonestKdfOut T (createChain rk pk sk).2) :
    KdfProvSafe T (createChain rk pk sk).2 := .kdfExtract (.inr (.inr (.inr (.inr (.inl ⟨_, rfl, h⟩)))))

theorem kdfProvSafe_pqxdhKdf_ck (T : ExecTrace) (ikm : DY.Bytes) (h : HonestKdfOut T (pqxdhKdf ikm).ck) :
    KdfProvSafe T (pqxdhKdf ikm).ck := .kdfExtract (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl, h⟩))))))

theorem kdfProvSafe_pqxdhKdf_pqr (T : ExecTrace) (ikm : DY.Bytes) :
    KdfProvSafe T (pqxdhKdf ikm).pqr := .kdfExtract (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, rfl⟩))))))

theorem kdfProvSafe_chainKeyAt_succ {T : ExecTrace} {ck0 x : DY.Bytes} {n : Nat}
    (hx : x = chainKeyAt ck0 (n + 1)) (h : HonestKdfOut T x) : KdfProvSafe T x := by
  subst hx
  rw [Symbolic.Swarm.COMPOSED.CompTermAlgebra.chainKeyAt_succ_eq_kdfCk_fst] at h ⊢
  exact kdfProvSafe_kdfCk_fst T _ h

theorem kdfProvSafe_of_eq_chainKeyAt_createChain_snd {T : ExecTrace} {rk pk sk x : DY.Bytes} {n : Nat}
    (hx : x = chainKeyAt (createChain rk pk sk).2 n) (h : HonestKdfOut T x) : KdfProvSafe T x := by
  cases n with
  | zero => subst hx; exact kdfProvSafe_createChain_snd T rk pk sk h
  | succ n => exact kdfProvSafe_chainKeyAt_succ hx h

theorem kdfProvSafe_of_eq_chainKeyAt_pqxdhKdf_ck {T : ExecTrace} {ikm x : DY.Bytes} {n : Nat}
    (hx : x = chainKeyAt (pqxdhKdf ikm).ck n) (h : HonestKdfOut T x) : KdfProvSafe T x := by
  cases n with
  | zero => subst hx; exact kdfProvSafe_pqxdhKdf_ck T ikm h
  | succ n => exact kdfProvSafe_chainKeyAt_succ hx h

end Symbolic.Swarm.CREF.TR.G1
