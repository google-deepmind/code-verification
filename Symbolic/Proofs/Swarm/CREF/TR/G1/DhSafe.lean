/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTR -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase
import Symbolic.Proofs.Swarm.CREF.Prelude
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.EquationalTheory.DiffieHellman

/-!
# Attacker-Known Diffie-Hellman Inversion (`DhSafe`)

Defines the `DhSafe` structural invariant on reachable composed traces by instantiating
`SafeCoreBase`, and proves `dhPack_attackerKnows_inv`, `dhPk_attackerKnows_inv`,
`dh_attackerKnows_inv`, and `agree_attackerKnows_inv`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1

cref_open
open DY DY.DiffieHellman
open Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

abbrev dhSafeSpec : SafeSpec where
  PDhPk T sk := sk.AttackerKnows T ∨ ∃ n, sk = randTerm n 32
  PDh T x := ∃ p0 s0, x.pack = DiffieHellman.dh p0 s0 ∧ p0.AttackerKnows T ∧ s0.AttackerKnows T
  dhPk_mono hle h := h.imp (DY.Bytes.AttackerKnows_le _ _ _ hle) id
  dh_mono hle h := by
    obtain ⟨p0, s0, heq, hp, hs⟩ := h
    exact ⟨p0, s0, heq, DY.Bytes.AttackerKnows_le _ _ _ hle hp, DY.Bytes.AttackerKnows_le _ _ _ hle hs⟩
  dhPk_ak hsk := .inl hsk
  dh_ak heq hpk hsk := ⟨_, _, heq, hpk, hsk⟩

abbrev DhSafe : ExecTrace → DY.Bytes → Prop := SafeTerm dhSafeSpec
abbrev DhSafeCoreInv : ExecTrace → Prop := SafeInv dhSafeSpec

theorem DhSafe.mono {T T' : ExecTrace} (hle : T ≤ T') {b : DY.Bytes} (h : DhSafe T b) : DhSafe T' b :=
  SafeTerm.mono h hle

theorem dhSafe_dhPk_iff {T : ExecTrace} (sk : DY.Bytes) :
    DhSafe T (DiffieHellman.dhPk sk) ↔ DhSafe T sk ∧ (sk.AttackerKnows T ∨ ∃ n, sk = randTerm n 32) :=
  safeTerm_dhPk_iff sk

theorem dhSafe_dh_iff {T : ExecTrace} (d : DiffieHellman.Dh.SubF DY.Bytes) :
    DhSafe T d.pack ↔ (∃ p0 s0, d.pack = DiffieHellman.dh p0 s0 ∧ p0.AttackerKnows T ∧ s0.AttackerKnows T) :=
  safeTerm_dh_iff d

section UnsealedDhInv
unseal DY.Bytes

theorem dhSafe_dh_pack_inv {T : ExecTrace} {pk₀ sk₀ : DY.Bytes}
    (h : DhSafe T (({ pk := pk₀, sk := sk₀ } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack)) :
    (pk₀.AttackerKnows T ∧ sk₀.AttackerKnows T) ∨
    (∃ c : DY.Bytes, pk₀ = DiffieHellman.dhPk c ∧ c.AttackerKnows T ∧ (DiffieHellman.dhPk sk₀).AttackerKnows T) := by
  obtain ⟨p0, s0, heq, hp0_ak, hs0_ak⟩ := (dhSafe_dh_iff { pk := pk₀, sk := sk₀ }).mp h
  unfold DiffieHellman.CanDH.dh instCanDHBytes at heq; dsimp only at heq
  have hpack := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF p0
  rcases hv : p0.view? DY.DiffieHellman.DhPk.SubF with _ | ⟨⟨a0⟩⟩
  · rw [hv] at heq; dsimp only at heq
    have hinj := pack_inj heq; injection hinj with h1 h2; subst h1; subst h2
    exact .inl ⟨hp0_ak, hs0_ak⟩
  · rw [hv] at hpack heq; dsimp only at hpack heq
    split at heq <;>
      (have hinj := pack_inj heq; injection hinj with h1 h2; subst h1; subst h2; rw [← hpack] at hp0_ak) <;>
      [exact .inl ⟨hp0_ak, hs0_ak⟩; exact .inr ⟨s0, rfl, hs0_ak, hp0_ak⟩]

theorem dhSafe_dh_inv {T : ExecTrace} {pk sk : DY.Bytes} (h : DhSafe T (DiffieHellman.dh pk sk)) :
    (pk.AttackerKnows T ∧ sk.AttackerKnows T) ∨
    (∃ c : DY.Bytes, pk = DiffieHellman.dhPk c ∧ c.AttackerKnows T ∧ (DiffieHellman.dhPk sk).AttackerKnows T) := by
  unfold DiffieHellman.CanDH.dh instCanDHBytes at h; dsimp only at h
  have hpack := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF pk
  rcases hv : pk.view? DY.DiffieHellman.DhPk.SubF with _ | ⟨⟨a⟩⟩
  · rw [hv] at h; dsimp only at h; exact dhSafe_dh_pack_inv h
  · rw [hv] at hpack h; dsimp only at hpack h
    have hpk_eq : pk = dhPk a := hpack.symm
    split at h
    · rcases dhSafe_dh_pack_inv h with ⟨hpk_ak, hsk_ak⟩ | ⟨s0, hs0_eq, hs0_ak, hdhPk_sk_ak⟩
      · exact .inl ⟨hpk_eq ▸ hpk_ak, hsk_ak⟩
      · exact .inr ⟨s0, hpk_eq.trans hs0_eq, hs0_ak, hdhPk_sk_ak⟩
    · rcases dhSafe_dh_pack_inv h with ⟨hdhPk_sk_ak, ha_ak⟩ | ⟨s0, hs0_eq, hs0_ak, hdhPk_a_ak⟩
      · exact .inr ⟨a, hpk_eq, ha_ak, hdhPk_sk_ak⟩
      · have hsk_eq : sk = s0 := dhPk_inj hs0_eq
        exact .inl ⟨hpk_eq ▸ hdhPk_a_ak, hsk_eq ▸ hs0_ak⟩

end UnsealedDhInv

private theorem dhSafeReachSpec : SafeReachSpec dhSafeSpec :=
  SafeReachSpec.ofTrueKdf (fun _ _ _ => trivial) (fun _ t => .inr ⟨t, rfl⟩)
    (fun _ _ _ _ _ _ _ _ hmac _ => by rw [hmac]; exact .trunc8 trivial)

theorem dhSafeCoreInv_of_reachable {tr : ExecTrace} (hr : ReachableTrace tr) : DhSafeCoreInv tr :=
  safeInv_of_reachable dhSafeReachSpec hr

/-- Trace-level invariant packaging `DhSafe tr b` for all `b.AttackerKnows tr`. -/
structure DhSafeInv (tr : ExecTrace) : Prop where
  safe : ∀ b, b.AttackerKnows tr → DhSafe tr b

theorem dhSafeInv_of_reachable {tr : ExecTrace} (hr : ReachableTrace tr) : DhSafeInv tr :=
  ⟨fun _ hAK => (dhSafeCoreInv_of_reachable hr).of_attackerKnows hAK⟩

theorem dhSafe_of_attackerKnows_reachable {T : ExecTrace} (hT : ReachableTrace T)
    {b : DY.Bytes} (hAK : b.AttackerKnows T) : DhSafe T b :=
  (dhSafeInv_of_reachable hT).safe b hAK

/-- If `{ pk := pk, sk := sk }.pack` is attacker-known on a reachable trace `T`, then either `pk`
and `sk` are both attacker-known, or `pk = dhPk c` with `c` and `dhPk sk` both attacker-known. -/
theorem dhPack_attackerKnows_inv {T : ExecTrace} (hT : ReachableTrace T) {pk sk : DY.Bytes}
    (hk : (({ pk := pk, sk := sk } : DiffieHellman.Dh.SubF DY.Bytes).pack).AttackerKnows T) :
    (pk.AttackerKnows T ∧ sk.AttackerKnows T) ∨
    (∃ c, pk = DiffieHellman.dhPk c ∧ c.AttackerKnows T ∧ (DiffieHellman.dhPk sk).AttackerKnows T) :=
  dhSafe_dh_pack_inv (dhSafe_of_attackerKnows_reachable hT hk)

/-- If `DiffieHellman.dhPk z` is attacker-known on a reachable trace `T`, then either
`z.AttackerKnows T` or `z = randTerm n 32` for some `n`. -/
theorem dhPk_attackerKnows_inv {T : ExecTrace} (hT : ReachableTrace T) {z : DY.Bytes}
    (hk : (DiffieHellman.dhPk z).AttackerKnows T) :
    z.AttackerKnows T ∨ ∃ n, z = randTerm n 32 :=
  ((dhSafe_dhPk_iff z).mp (dhSafe_of_attackerKnows_reachable hT hk)).2

theorem dh_attackerKnows_inv {T : ExecTrace} (hT : ReachableTrace T)
    {pk sk : DY.Bytes} (hk : (DiffieHellman.dh pk sk).AttackerKnows T) :
    (pk.AttackerKnows T ∧ sk.AttackerKnows T) ∨
    (∃ c, pk = DiffieHellman.dhPk c ∧ c.AttackerKnows T ∧ (DiffieHellman.dhPk sk).AttackerKnows T) :=
  dhSafe_dh_inv (dhSafe_of_attackerKnows_reachable hT hk)

theorem agree_attackerKnows_inv {T : ExecTrace} (hT : ReachableTrace T)
    {pk sk : DY.Bytes} (hk : (DY.Libsignal.PQXDH.agree pk sk).AttackerKnows T) :
    ((X25519.normalizeX25519Key pk).AttackerKnows T ∧ sk.AttackerKnows T) ∨
    (∃ c, X25519.normalizeX25519Key pk = DiffieHellman.dhPk c ∧ c.AttackerKnows T ∧ (DiffieHellman.dhPk sk).AttackerKnows T) :=
  dh_attackerKnows_inv hT hk

end Symbolic.Swarm.CREF.TR.G1
