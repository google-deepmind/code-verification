/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Model.Instance
import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra
import Symbolic.Proofs.Swarm.CREF.TR.G1.OneSidedPeelDefs
import Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.ALaCarte.Basic
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Spqr

/-!
# Non-Derivability of Kyber Implicit-Rejection Keys

Proves that on an arbitrary trace, attacker knowledge of `PQKem.kemRejKey sk ct` implies either
attacker knowledge of both `sk` and `ct` or base exposure in a projecting subterm position
(`rejKey_attackerKnows_or_baseExposed_proof`). On reachable composed traces, delegates to
`kemRejKey_attackerKnows_iff_of_reachable` (`rejKey_attackerKnows_iff_of_reachable_proof`).
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.Model.RejKeyNonDerivability

open DY
open DY.Libsignal.Composed
open Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase (pack_inj dh_eq_pack spqrSend_snd_fst_eq
  spqrRecv_snd_eq attackerKnows_imp_of_safeAGOps)

/-- Terms from which the projecting Dolev-Yao destructor rules (`Concat`, `SymEnc`, `X25519`,
`Spqr`, `TrWire`) can extract `target` without reconstructing it. -/
inductive ExposesSubterm (target : Bytes) : Bytes → Prop
  | refl : ExposesSubterm target target
  | concatL {l r} : ExposesSubterm target l → ExposesSubterm target (Concat.concat l r)
  | concatR {l r} : ExposesSubterm target r → ExposesSubterm target (Concat.concat l r)
  | symEnc {k iv m} : ExposesSubterm target m → ExposesSubterm target (SymEnc.symEnc k iv m)
  | variant (x : X25519.Variant.SubF Bytes) :
      ExposesSubterm target x.key → ExposesSubterm target x.pack
  | spqrInit (x : Spqr.InitState.SubF Bytes) {u : Bytes} :
      (u = x.authKey ∨ u = x.params) → ExposesSubterm target u → ExposesSubterm target x.pack
  | spqrSend (x : Spqr.SendState.SubF Bytes) {u : Bytes} :
      (u = x.st ∨ u = x.coins) → ExposesSubterm target u → ExposesSubterm target x.pack
  | spqrRecv (x : Spqr.RecvState.SubF Bytes) {u : Bytes} :
      (u = x.st ∨ u = x.msg) → ExposesSubterm target u → ExposesSubterm target x.pack
  | trWire (x : TrWire.TrWireMsg.SubF Bytes) {u : Bytes} :
      (u = x.senderRatchetKey ∨ u = x.ciphertext ∨ u = x.pqRatchet) →
      ExposesSubterm target u → ExposesSubterm target x.pack

section Unsealed
unseal DY.Bytes

private theorem not_exposes_rejKey_of_views_none {sk ct b : Bytes}
    (h1 : b.view? PQKem.RejKey.SubF = none) (h2 : b.view? Concat.Concat.SubF = none)
    (h3 : b.view? SymEnc.Enc.SubF = none) (h5 : b.view? X25519.Variant.SubF = none)
    (h6 : b.view? Spqr.InitState.SubF = none) (h7 : b.view? Spqr.SendState.SubF = none)
    (h8 : b.view? Spqr.RecvState.SubF = none) (h9 : b.view? TrWire.TrWireMsg.SubF = none) :
    ¬ ExposesSubterm (PQKem.kemRejKey sk ct) b := by
  intro hexp; cases hexp with
  | refl => dsimp [PQKem.kemRejKey, PQKem.CanPQKem.kemRejKey] at h1; rw [BytesView.view_pack] at h1; cases h1
  | concatL _ | concatR _ => dsimp [Concat.concat, Concat.CanConcat.concat] at h2; rw [BytesView.view_pack] at h2; cases h2
  | symEnc _ => dsimp [SymEnc.symEnc, SymEnc.CanSymEnc.symEnc] at h3; rw [BytesView.view_pack] at h3; cases h3
  | variant _ _ => rw [BytesView.view_pack] at h5; cases h5
  | spqrInit _ _ _ => rw [BytesView.view_pack] at h6; cases h6
  | spqrSend _ _ _ => rw [BytesView.view_pack] at h7; cases h7
  | spqrRecv _ _ _ => rw [BytesView.view_pack] at h8; cases h8
  | trWire _ _ _ => rw [BytesView.view_pack] at h9; cases h9

local macro "not_exp%" : term =>
  `(not_exposes_rejKey_of_views_none
      (DY.BytesView.view?_pack_eq_none _ _) (DY.BytesView.view?_pack_eq_none _ _)
      (DY.BytesView.view?_pack_eq_none _ _) (DY.BytesView.view?_pack_eq_none _ _)
      (DY.BytesView.view?_pack_eq_none _ _) (DY.BytesView.view?_pack_eq_none _ _)
      (DY.BytesView.view?_pack_eq_none _ _) (DY.BytesView.view?_pack_eq_none _ _))

private theorem exposes_rejKey_inv {sk ct sk' ct' : Bytes}
    (h : ExposesSubterm (PQKem.kemRejKey sk ct) (PQKem.kemRejKey sk' ct')) : sk' = sk ∧ ct' = ct := by
  generalize hy : PQKem.kemRejKey sk' ct' = y at h
  have hv : y.view? PQKem.RejKey.SubF = some { sk := sk', cipher := ct' } :=
    hy ▸ BytesView.view_pack (SubF := PQKem.RejKey.SubF) { sk := sk', cipher := ct' }
  cases h with
  | refl => have hinj := pack_inj (SubF := PQKem.RejKey.SubF) hy; injection hinj with h1 h2; exact ⟨h1, h2⟩
  | _ => erw [DY.BytesView.view?_pack_eq_none _ _] at hv; cases hv

private theorem exposes_concat {sk ct l r : Bytes}
    (h : ExposesSubterm (PQKem.kemRejKey sk ct) (Concat.concat l r)) :
    ExposesSubterm (PQKem.kemRejKey sk ct) l ∨ ExposesSubterm (PQKem.kemRejKey sk ct) r := by
  generalize hy : Concat.concat l r = y at h
  have hv : y.view? Concat.Concat.SubF = some { lhs := l, rhs := r } :=
    hy ▸ BytesView.view_pack (SubF := Concat.Concat.SubF) { lhs := l, rhs := r }
  cases h with
  | concatL hl => have hinj := pack_inj (SubF := Concat.Concat.SubF) hy; injection hinj with h1 _; exact .inl (h1 ▸ hl)
  | concatR hr => have hinj := pack_inj (SubF := Concat.Concat.SubF) hy; injection hinj with _ h2; exact .inr (h2 ▸ hr)
  | _ => erw [DY.BytesView.view?_pack_eq_none _ _] at hv; cases hv

private theorem exposes_symEnc {sk ct k iv m : Bytes}
    (h : ExposesSubterm (PQKem.kemRejKey sk ct) (SymEnc.symEnc k iv m)) :
    ExposesSubterm (PQKem.kemRejKey sk ct) m := by
  generalize hy : SymEnc.symEnc k iv m = y at h
  have hv : y.view? SymEnc.Enc.SubF = some { key := k, iv := iv, msg := m } :=
    hy ▸ BytesView.view_pack (SubF := SymEnc.Enc.SubF) { key := k, iv := iv, msg := m }
  cases h with
  | symEnc hm => have hinj := pack_inj (SubF := SymEnc.Enc.SubF) hy; injection hinj with _ _ h3; exact h3 ▸ hm
  | _ => erw [DY.BytesView.view?_pack_eq_none _ _] at hv; cases hv

private theorem exposes_variant {sk ct : Bytes} {v : X25519.Variant.SubF Bytes}
    (h : ExposesSubterm (PQKem.kemRejKey sk ct) v.pack) : ExposesSubterm (PQKem.kemRejKey sk ct) v.key := by
  generalize hy : v.pack = y at h
  have hv : y.view? X25519.Variant.SubF = some v := hy ▸ BytesView.view_pack (SubF := X25519.Variant.SubF) v
  cases h with
  | variant _ hk => obtain rfl := pack_inj (SubF := X25519.Variant.SubF) hy; exact hk
  | _ => erw [DY.BytesView.view?_pack_eq_none _ _] at hv; cases hv

private theorem exposes_spqrInit {sk ct : Bytes} {s : Spqr.InitState.SubF Bytes}
    (h : ExposesSubterm (PQKem.kemRejKey sk ct) s.pack) :
    ExposesSubterm (PQKem.kemRejKey sk ct) s.authKey ∨ ExposesSubterm (PQKem.kemRejKey sk ct) s.params := by
  generalize hy : s.pack = y at h
  have hv : y.view? Spqr.InitState.SubF = some s := hy ▸ BytesView.view_pack (SubF := Spqr.InitState.SubF) s
  cases h with
  | spqrInit _ hmem hu => obtain rfl := pack_inj (SubF := Spqr.InitState.SubF) hy; rcases hmem with rfl | rfl <;> [exact .inl hu; exact .inr hu]
  | _ => erw [DY.BytesView.view?_pack_eq_none _ _] at hv; cases hv

private theorem exposes_spqrSend {sk ct : Bytes} {s : Spqr.SendState.SubF Bytes}
    (h : ExposesSubterm (PQKem.kemRejKey sk ct) s.pack) :
    ExposesSubterm (PQKem.kemRejKey sk ct) s.st ∨ ExposesSubterm (PQKem.kemRejKey sk ct) s.coins := by
  generalize hy : s.pack = y at h
  have hv : y.view? Spqr.SendState.SubF = some s := hy ▸ BytesView.view_pack (SubF := Spqr.SendState.SubF) s
  cases h with
  | spqrSend _ hmem hu => obtain rfl := pack_inj (SubF := Spqr.SendState.SubF) hy; rcases hmem with rfl | rfl <;> [exact .inl hu; exact .inr hu]
  | _ => erw [DY.BytesView.view?_pack_eq_none _ _] at hv; cases hv

private theorem exposes_spqrRecv {sk ct : Bytes} {s : Spqr.RecvState.SubF Bytes}
    (h : ExposesSubterm (PQKem.kemRejKey sk ct) s.pack) :
    ExposesSubterm (PQKem.kemRejKey sk ct) s.st ∨ ExposesSubterm (PQKem.kemRejKey sk ct) s.msg := by
  generalize hy : s.pack = y at h
  have hv : y.view? Spqr.RecvState.SubF = some s := hy ▸ BytesView.view_pack (SubF := Spqr.RecvState.SubF) s
  cases h with
  | spqrRecv _ hmem hu => obtain rfl := pack_inj (SubF := Spqr.RecvState.SubF) hy; rcases hmem with rfl | rfl <;> [exact .inl hu; exact .inr hu]
  | _ => erw [DY.BytesView.view?_pack_eq_none _ _] at hv; cases hv

private theorem exposes_trWire {sk ct : Bytes} {w : TrWire.TrWireMsg.SubF Bytes}
    (h : ExposesSubterm (PQKem.kemRejKey sk ct) w.pack) :
    ExposesSubterm (PQKem.kemRejKey sk ct) w.senderRatchetKey ∨
    ExposesSubterm (PQKem.kemRejKey sk ct) w.ciphertext ∨
    ExposesSubterm (PQKem.kemRejKey sk ct) w.pqRatchet := by
  generalize hy : w.pack = y at h
  have hv : y.view? TrWire.TrWireMsg.SubF = some w := hy ▸ BytesView.view_pack (SubF := TrWire.TrWireMsg.SubF) w
  cases h with
  | trWire _ hmem hu =>
    obtain rfl := pack_inj (SubF := TrWire.TrWireMsg.SubF) hy
    rcases hmem with rfl | rfl | rfl <;> [exact .inl hu; exact .inr (.inl hu); exact .inr (.inr hu)]
  | _ => erw [DY.BytesView.view?_pack_eq_none _ _] at hv; cases hv

private theorem exposes_normalizeX25519Key {target pk : Bytes}
    (h : ExposesSubterm target (X25519.normalizeX25519Key pk)) : ExposesSubterm target pk := by
  unfold X25519.normalizeX25519Key at h
  have hpack := Bytes.pack_view? X25519.Variant.SubF pk
  rcases hv : pk.view? X25519.Variant.SubF with _ | x <;> rw [hv] at h hpack
  · exact h
  · dsimp only at hpack; rw [← hpack]; exact .variant x h

private theorem exposes_x25519TorsionVariant {sk ct key : Bytes} {v : Fin 4} {t : Fin 8}
    (h : ExposesSubterm (PQKem.kemRejKey sk ct) (X25519.x25519TorsionVariant key v t)) :
    ExposesSubterm (PQKem.kemRejKey sk ct) key := by
  change ExposesSubterm _ (if v = 0 ∧ t = 0 then X25519.normalizeX25519Key key else
    ({ key := X25519.normalizeX25519Key key, variation := v, torsion := t } : X25519.Variant.SubF Bytes).pack) at h
  split at h <;> [exact exposes_normalizeX25519Key h; exact exposes_normalizeX25519Key (exposes_variant h)]

/-- On any trace, attacker knowledge of `kemRejKey sk ct` comes either from knowing both `sk` and
`ct` or from a base-known term that exposes `kemRejKey sk ct` as a projecting subterm. -/
theorem rejKey_attackerKnows_or_baseExposed_proof (tr : ExecTrace) (sk ct : Bytes)
    (hak : (PQKem.kemRejKey sk ct).AttackerKnows tr) :
    (sk.AttackerKnows tr ∧ ct.AttackerKnows tr) ∨
      ∃ m, tr.BaseAttackerKnows m ∧ ExposesSubterm (PQKem.kemRejKey sk ct) m :=
  attackerKnows_imp_of_safeAGOps
    (P := fun x => ExposesSubterm (PQKem.kemRejKey sk ct) x →
      (sk.AttackerKnows tr ∧ ct.AttackerKnows tr) ∨
        ∃ m, tr.BaseAttackerKnows m ∧ ExposesSubterm (PQKem.kemRejKey sk ct) m)
    { lit := fun _ hexp => (not_exp% hexp).elim
      concat := fun hl hr hexp => (exposes_concat hexp).elim hl hr
      concat_inv := fun h => ⟨fun hl => h (.concatL hl), fun hr => h (.concatR hr)⟩
      dhPk := fun _ _ hexp => (not_exp% hexp).elim
      dh := fun {pk s} _ _ hexp => by obtain ⟨p0, s0, heq⟩ := dh_eq_pack pk s; rw [heq] at hexp; exact (not_exp% hexp).elim
      kdfExtract := fun _ _ _ _ hexp => (not_exp% hexp).elim
      symEnc := fun hm hexp => hm (exposes_symEnc hexp)
      symEnc_inv := fun h hm => h (.symEnc hm)
      trunc8 := fun _ hexp => (not_exp% hexp).elim
      x25519Variant := fun _ _ hk hexp => hk (exposes_x25519TorsionVariant hexp)
      variant_inv := fun v hv hk => hv (.variant v hk)
      kemPk := fun _ hexp => (not_exp% hexp).elim
      kemEncap_fst := fun _ _ _ _ hexp => (not_exp% hexp).elim
      kemEncap_snd := fun _ _ _ _ hexp => (not_exp% hexp).elim
      kemDecap := fun s _ _ _ _ _ _ hdec hexp => by
        obtain ⟨e, _, rfl⟩ := Symbolic.Swarm.COMPOSED.CompTermAlgebra.kemDecap_eq_some_iff.mp hdec
        exact (not_exp% hexp).elim
      kemRejKey := fun sk' ct' hsk hct hexp => by
        obtain ⟨rfl, rfl⟩ := exposes_rejKey_inv hexp; exact .inl ⟨hsk, hct⟩
      vk := fun _ hexp => (not_exp% hexp).elim
      sign := fun _ _ _ hexp => (not_exp% hexp).elim
      spqrInit := fun _ hk hp hexp => (exposes_spqrInit hexp).elim hk hp
      spqrChainKey := fun _ _ _ hexp => (not_exp% hexp).elim
      spqrSend_state := fun hst hc hexp => (exposes_spqrSend hexp).elim hst hc
      spqrSend_key := fun st coins hexp => by
        rcases spqrSend_snd_fst_eq st coins with ⟨_, _, _, heq⟩ | ⟨_, heq⟩ <;> rw [heq] at hexp <;> exact (not_exp% hexp).elim
      spqrSend_msg := fun _ _ hexp => (not_exp% hexp).elim
      spqrRecv_state := fun hrecv hst hm hexp => by
        rw [Spqr.spqrRecv_state _ _ _ _ hrecv] at hexp; exact (exposes_spqrRecv hexp).elim hst hm
      spqrRecv_key := fun hrecv hexp => by
        rcases spqrRecv_snd_eq hrecv with heq | ⟨_, _, _, heq⟩ | ⟨_, heq⟩ <;> rw [heq] at hexp <;> exact (not_exp% hexp).elim
      spqrInit_inv := fun s hs => ⟨fun h => hs (.spqrInit s (.inl rfl) h), fun h => hs (.spqrInit s (.inr rfl) h)⟩
      spqrSendState_inv := fun s hs => ⟨fun h => hs (.spqrSend s (.inl rfl) h), fun h => hs (.spqrSend s (.inr rfl) h)⟩
      spqrRecvState_inv := fun s hs => ⟨fun h => hs (.spqrRecv s (.inl rfl) h), fun h => hs (.spqrRecv s (.inr rfl) h)⟩
      trWireMsg := fun _ h1 h2 h3 hexp => by rcases exposes_trWire hexp with h | h | h; exacts [h1 h, h2 h, h3 h]
      trWireMsg_inv := fun w hw => ⟨fun h => hw (.trWire w (.inl rfl) h),
        fun h => hw (.trWire w (.inr (.inl rfl)) h), fun h => hw (.trWire w (.inr (.inr rfl)) h)⟩ }
    (fun m hm hexp => .inr ⟨m, hm, hexp⟩) hak .refl

end Unsealed

/-- On any reachable trace of the composed protocol, the attacker knows `kemRejKey sk ct` if and
only if the attacker knows both `sk` and `ct`. -/
theorem rejKey_attackerKnows_iff_of_reachable_proof (tr : ExecTrace)
    (hreach : tr.Reachable reachability) (sk ct : Bytes) :
    (PQKem.kemRejKey sk ct).AttackerKnows tr ↔
      sk.AttackerKnows tr ∧ ct.AttackerKnows tr :=
  Symbolic.Swarm.CREF.TR.G1.Spine.kemRejKey_attackerKnows_iff_of_reachable hreach sk ct

end Symbolic.Proofs.Tests.Model.RejKeyNonDerivability
