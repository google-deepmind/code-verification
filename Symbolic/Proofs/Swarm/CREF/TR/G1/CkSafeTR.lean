/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.CkSafeTRBase
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompPubInv
import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.Prelude

/-!
# Reachable-Trace Preservation of `SafeCkTR` and Chain-Key Inversion

Proves that `CkInv` is preserved across all composed protocol transitions via `SafeCoreBase`,
yielding `safeCkTR_of_attackerKnows_reachable` and `ckKnownCasesTR : CkKnownCasesTRP`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1

cref_open
open DY DY.Comparse DY.DiffieHellman
open DY.Libsignal.TripleRatchet (kdfCk litByte)
open Symbolic.Swarm.COMPOSED.CompInv
open Symbolic.Swarm.COMPOSED.CompRatchet
open Symbolic.Swarm.COMPOSED
open Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

abbrev CkInv : ExecTrace → Prop := SafeInv safeCkTRSpec

private theorem ckReachSpec : SafeReachSpec safeCkTRSpec where
  pqxdh_pqr := safeCkTR_pqxdhKdf_pqr
  encrypt_mac := fun _ _ _ _ _ _ _ hwire hmac _ => by
    rw [hmac, hwire]; exact .trunc8 (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩)
  expose_rk hinv hst _ := by
    obtain ⟨_, _, _, _, _, _, _, ⟨r, p, s, hrk⟩, _, _⟩ := hinv.trStOK _ _ _ hst
    rw [hrk]; exact safeCkTR_createChain_fst _ r p s
  expose_cks := fun {_ _ me stateIdx st} hinv hst hle => by
    obtain ⟨_, _, _, _, _, _, _, _, ⟨rkC, pk, sk, n, _, hcks⟩, _⟩ := hinv.trStOK me st stateIdx hst
    have hsto : StoredCkTR _ st.cks := ⟨me, st, stateIdx, CompTrace.trStateStoredAt_mono hle hst, .inl rfl⟩
    rw [hcks] at hsto ⊢
    exact safeCkTR_chainKeyAt _ (safeCkTR_createChain_snd _ rkC pk sk) n hsto
  expose_ckr := fun {_ _ me stateIdx st c} hinv hst hmem hle => by
    obtain ⟨_, _, _, hkeys, _, _, _, _, _, hrecv⟩ := hinv.trStOK me st stateIdx hst
    have hsto : StoredCkTR _ c.chainKey :=
      ⟨me, st, stateIdx, CompTrace.trStateStoredAt_mono hle hst, .inr ⟨c, hmem, rfl⟩⟩
    obtain ⟨ikm, hikm⟩ := CompInv.CompPubInv.handshakeKeysAt_eq_pqxdhKdf hinv hkeys
    rcases hrecv c hmem with ⟨_, _, hck⟩ | ⟨n, _, _, hck⟩ | ⟨rkC, pk', sk', n, _, hck⟩
    · rw [hck, hikm]; exact safeCkTR_pqxdhKdf_ck _ ikm
    · rw [hck, hikm] at hsto ⊢; exact safeCkTR_chainKeyAt _ (safeCkTR_pqxdhKdf_ck _ ikm) (n + 1) hsto
    · rw [hck] at hsto ⊢; exact safeCkTR_chainKeyAt _ (safeCkTR_createChain_snd _ rkC pk' sk') n hsto
  expose_skipped := fun {_ _ _ _ seed _ _ _ _} hinv hev hle => by
    obtain ⟨_, _, _, _, hseed⟩ := hinv.skipOK _ _ _ _ _ _ _ hev
    have hshape : ∃ c, seed = (kdfCk c).2 := by rcases hseed with ⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> exact ⟨_, rfl⟩
    obtain ⟨c, rfl⟩ := hshape
    exact safeCkTR_kdfCk_snd _ c ⟨_, _, _, _, _, _, evAt_mono hle hev⟩

theorem ckInv_nil : CkInv Trace.nil := safeInv_nil safeCkTRSpec

theorem ckInv_of_reachable {tr : ExecTrace} (hr : ReachableTrace tr) : CkInv tr := safeInv_of_reachable ckReachSpec hr

/-- Every attacker-known term on a reachable composed trace `T` satisfies `SafeCkTR T`. -/
theorem safeCkTR_of_attackerKnows_reachable {T : ExecTrace} (hT : ReachableTrace T)
    {b : DY.Bytes} (hAK : b.AttackerKnows T) : SafeCkTR T b :=
  safeTerm_of_attackerKnows_reachable ckReachSpec hT hAK

/-! ## Chain-key knowledge inversion -/

theorem safeCkTR_ck_cases {T : ExecTrace} {ck : DY.Bytes} (h : SafeCkTR T (kdfCk ck).1) :
    ck.AttackerKnows T ∨ StoredCkTR T (kdfCk ck).1 := by
  rcases (safeCkTR_kdfExtract_iff ck (litByte 0x02)).mp h with ⟨hck, _⟩ | ⟨h1, _⟩ | ⟨_, hst⟩ | hwr1 | ⟨_, hwr2⟩
  · exact .inl hck
  · exact absurd (CompTermAlgebra.litByte_inj h1) (by decide)
  · exact .inr hst
  · exact absurd hwr1.symm (lkk_concat_ne_literal _ _ _)
  · exact (IsRatchetOrPqxdhBlock23.ne_literal hwr2).elim

/-- On a reachable composed trace, an attacker-known next chain key `(kdfCk ck).1` either comes
from an attacker-known `ck` or is stored on `T`. -/
theorem ckKnownCasesTR : CkKnownCasesTRP := by
  intro T hreach ck hak
  exact safeCkTR_ck_cases (safeCkTR_of_attackerKnows_reachable hreach hak)

end Symbolic.Swarm.CREF.TR.G1
