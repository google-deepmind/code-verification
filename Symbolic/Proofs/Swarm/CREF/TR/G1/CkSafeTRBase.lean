/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.LitKeyKnown -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase
import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.Prelude
import DyLeanLemmas.DY.Bytes.AttackerKnowledge

/-!
# Structural Chain-Key Safety (`SafeCkTR`)

Defines `TruncOKCkTR`, `KdfOKTR`, and `SafeCkTR` over the composed term algebra with the `0x02`
chain-key KDF clause restricted to `StoredCkTR`, by instantiating `SafeCoreBase`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1

cref_open
open DY DY.Comparse DY.DiffieHellman
open DY.Libsignal.TripleRatchet
open DY.Libsignal.TripleRatchet (createChain computeMac hmac kdfCk chainKeyAt lit litByte)
open DY.Libsignal.PQXDH (pqxdhKdf)
open Symbolic.Swarm.COMPOSED.CompInv
open Symbolic.Swarm.COMPOSED.CompRatchet
open Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

/-! ## `TruncOKCkTR`, `KdfOKTR`, and `SafeCkTR` -/

@[expose] def TruncOKCkTR (T : ExecTrace) (inp : DY.Bytes) : Prop := inp.AttackerKnows T ∨
  ∃ pqSalt seed myIk peerIk a ns pn m pqMsg, inp = hmac (trMsgKeys pqSalt seed).macKey
      (Concat.concat myIk (Concat.concat peerIk (trHonestWireMsg (dhPk a) ns pn
          (SymEnc.symEnc (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv m) pqMsg)))

@[expose] def KdfOKTR (T : ExecTrace) (s i : DY.Bytes) : Prop := (s.AttackerKnows T ∧ i.AttackerKnows T) ∨
  (i = litByte 0x01 ∧ ∃ j ses pk n rIdx src,
      T.EventLoggedAt (TREvent.SkippedKeyStored ses pk n (KdfExtract.kdfExtract s i) rIdx src) j) ∨
  (i = litByte 0x02 ∧ StoredCkTR T (KdfExtract.kdfExtract s i)) ∨
  i = Concat.concat (lit "WhisperRatchet") (litByte 1) ∨
  ∃ b1, IsRatchetOrPqxdhBlock23 b1 i

theorem StoredCkTR.mono {T T' : ExecTrace} (hle : T ≤ T') {x : DY.Bytes} (h : StoredCkTR T x) : StoredCkTR T' x := by
  obtain ⟨p, st, i, hat, hx⟩ := h
  exact ⟨p, st, i, Symbolic.Swarm.COMPOSED.CompTrace.at?_le_some hle hat, hx⟩

theorem KdfOKTR.mono {T T' : ExecTrace} (hle : T ≤ T') {s i : DY.Bytes} (h : KdfOKTR T s i) : KdfOKTR T' s i := by
  rcases h with ⟨hs, hi⟩ | ⟨h01, j, ses, pk, n, rIdx, src, hev⟩ | ⟨h02, hst⟩ | hwr1 | hwr2
  · exact .inl ⟨DY.Bytes.AttackerKnows_le s T T' hle hs, DY.Bytes.AttackerKnows_le i T T' hle hi⟩
  · exact .inr (.inl ⟨h01, j, ses, pk, n, rIdx, src, evAt_mono hle hev⟩)
  · exact .inr (.inr (.inl ⟨h02, hst.mono hle⟩))
  · exact .inr (.inr (.inr (.inl hwr1)))
  · exact .inr (.inr (.inr (.inr hwr2)))

theorem TruncOKCkTR.mono {T T' : ExecTrace} (hle : T ≤ T') {inp : DY.Bytes}
    (h : TruncOKCkTR T inp) : TruncOKCkTR T' inp :=
  h.imp (DY.Bytes.AttackerKnows_le inp T T' hle) id

abbrev safeCkTRSpec : SafeSpec where
  PKdf := KdfOKTR
  PTrunc := TruncOKCkTR
  kdf_mono hle h := h.mono hle
  trunc_mono hle h := h.mono hle
  kdf_ak hs hi := .inl ⟨hs, hi⟩
  trunc_ak hm := by unfold TruncOKCkTR; exact .inl hm

abbrev SafeCkTR : ExecTrace → DY.Bytes → Prop := SafeTerm safeCkTRSpec

theorem SafeCkTR.mono {T T' : ExecTrace} (hle : T ≤ T') {b : DY.Bytes} (h : SafeCkTR T b) : SafeCkTR T' b :=
  SafeTerm.mono h hle

theorem safeCkTR_kdfExtract_iff {T : ExecTrace} (s i : DY.Bytes) :
    SafeCkTR T (KdfExtract.kdfExtract s i) ↔ KdfOKTR T s i :=
  safeTerm_kdfExtract_iff s i

theorem attackerKnows_imp_safeCkTR {T : ExecTrace} (hbase : ∀ b : DY.Bytes, T.BaseAttackerKnows b → SafeCkTR T b)
    {b : DY.Bytes} (hAK : b.AttackerKnows T) : SafeCkTR T b :=
  attackerKnows_imp_safeTerm hbase hAK

theorem safeCkTR_kdfCk_fst {T : ExecTrace} {ck : DY.Bytes} (h : StoredCkTR T (kdfCk ck).1) :
    SafeCkTR T (kdfCk ck).1 := .kdfExtract (.inr (.inr (.inl ⟨rfl, h⟩)))

theorem safeCkTR_kdfCk_snd (T : ExecTrace) (ck : DY.Bytes)
    (h : ∃ j ses pk n rIdx src, T.EventLoggedAt (TREvent.SkippedKeyStored ses pk n (kdfCk ck).2 rIdx src) j) :
    SafeCkTR T (kdfCk ck).2 := .kdfExtract (.inr (.inl ⟨rfl, h⟩))

theorem safeCkTR_createChain_fst (T : ExecTrace) (rk pk sk : DY.Bytes) :
    SafeCkTR T (createChain rk pk sk).1 := .kdfExtract (.inr (.inr (.inr (.inl rfl))))

theorem safeCkTR_createChain_snd (T : ExecTrace) (rk pk sk : DY.Bytes) :
    SafeCkTR T (createChain rk pk sk).2 := .kdfExtract (.inr (.inr (.inr (.inr ⟨_, .inl rfl⟩))))

theorem safeCkTR_pqxdhKdf_ck (T : ExecTrace) (ikm : DY.Bytes) :
    SafeCkTR T (pqxdhKdf ikm).ck := .kdfExtract (.inr (.inr (.inr (.inr ⟨_, .inr (.inl rfl)⟩))))

theorem safeCkTR_pqxdhKdf_pqr (T : ExecTrace) (ikm : DY.Bytes) :
    SafeCkTR T (pqxdhKdf ikm).pqr := .kdfExtract (.inr (.inr (.inr (.inr ⟨_, .inr (.inr rfl)⟩))))

theorem safeCkTR_chainKeyAt (T : ExecTrace) {ck0 : DY.Bytes} (h0 : SafeCkTR T ck0) :
    ∀ n : Nat, StoredCkTR T (chainKeyAt ck0 n) → SafeCkTR T (chainKeyAt ck0 n)
  | 0, _ => h0
  | n + 1, hst => by
    rw [Symbolic.Swarm.COMPOSED.CompTermAlgebra.chainKeyAt_succ_eq_kdfCk_fst] at hst ⊢
    exact safeCkTR_kdfCk_fst hst

end Symbolic.Swarm.CREF.TR.G1
