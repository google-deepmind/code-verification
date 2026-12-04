/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`e2eTargetGameCodecSat`, `BhG` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst
-- proof-setup: allow-public-import (`smRecvTailTy` in exported statements)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase

/-!
# Receive-tail ciphertext bound from the query encoding (`HaltedKindRecvTailCtLe`, #67 H-B)

Untrusted, proofs only. A companion to `HaltedKindQencFits`. If the saturating `BhG` query
encoding of `t` is a session query whose `smQT` payload is a receive tail
(`qenc t = .inr (idx, .inr (.inr tail))`), and `|BitCodec.encode t| ≤ nIO`, then the `B 32`
ciphertext of the deliver / inject payload has `aEnc` length `≤ nIO`. This is the
`RecvTailCtLe nIO tail` premise of H-B's `RecvTailKCOK`, stated arm-wise so this file does not
depend on `HaltedKindH7AsmStep`.

* `recvTail_ctLe_of_qenc`: the two arm bounds.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindRecvTailCtLe

open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Ty atomicSig B smQenc)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (BhG bhGame)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (smRecvTailTy)

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w : ℕ}

/-- **Receive-tail ciphertext bound.** From `|BitCodec.encode t| ≤ nIO` and
`qenc t = .inr (idx, .inr (.inr tail))`, the deliver / inject ciphertexts of `tail` have `aEnc`
length `≤ nIO`. -/
theorem recvTail_ctLe_of_qenc {nIO : ℕ} (t : (BhG S ℓ).Domain)
    (ht : (BitCodec.encode t).length ≤ nIO) {idx : ℕ} {tail : (smRecvTailTy ℓ Pt).denote}
    (h : (e2eTargetGameCodecSat S ℓ Pt w).qenc t = Sum.inr (idx, Sum.inr (Sum.inr tail))) :
    (∀ x, tail = Sum.inl x → (aEnc ℓ Pt (.bytes 32) x.2).length ≤ nIO) ∧
      (∀ x, tail = Sum.inr (Sum.inl x) → (aEnc ℓ Pt (.bytes 32) x.2).length ≤ nIO) := by
  rcases t with (kq | cq) | ⟨i, sq⟩
  · exact absurd h (by intro h'; cases h')
  · cases cq with
    | startDR sid => exact absurd h (by intro h'; cases h')
  · have hsq : (BitCodec.encode i).length + (BitCodec.encode sq).length + 1 ≤ nIO := by
      have hbs : (bhGame S ℓ).encQ (.inr ⟨i, sq⟩) =
          true :: (BitCodec.encode i ++ BitCodec.encode sq) := rfl
      have ht' : ((bhGame S ℓ).encQ (.inr ⟨i, sq⟩)).length ≤ nIO := ht
      rw [hbs] at ht'
      simp only [List.length_cons, List.length_append] at ht'
      omega
    have h' : (Sum.inr (min i (2 ^ (w - 2)), smQenc (ℓ := ℓ) (Pt := Pt) sq) :
        (e2eTargetGameCodecSat S ℓ Pt w).Q.denote) = Sum.inr (idx, Sum.inr (Sum.inr tail)) := h
    have h2 : smQenc (ℓ := ℓ) (Pt := Pt) sq = Sum.inr (Sum.inr tail) :=
      congrArg Prod.snd (Sum.inr.inj h')
    rcases sq with ((((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p)
    · exact absurd h2 (by intro h3; cases h3)
    · exact absurd h2 (by intro h3; cases h3)
    · have ht3 : tail = Sum.inl (_, c) := (Sum.inr.inj (Sum.inr.inj h2)).symm
      subst ht3
      refine ⟨fun x hx => ?_, fun x hx => by cases hx⟩
      cases hx
      have hl : (false :: false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤
          nIO := by
        have := hsq
        change (BitCodec.encode i).length +
          (false :: false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length + 1 ≤ nIO
          at this
        omega
      simp only [List.length_cons, List.length_append] at hl
      change (BitCodec.encode c).length ≤ nIO
      omega
    · have ht3 : tail = Sum.inr (Sum.inl (_, c)) := (Sum.inr.inj (Sum.inr.inj h2)).symm
      subst ht3
      refine ⟨fun x hx => (by cases hx), fun x hx => ?_⟩
      cases hx
      have hl : (false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ nIO := by
        have := hsq
        change (BitCodec.encode i).length +
          (false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length + 1 ≤ nIO at this
        omega
      simp only [List.length_cons, List.length_append] at hl
      change (BitCodec.encode c).length ≤ nIO
      omega
    · have ht3 : tail = Sum.inr (Sum.inr _) := (Sum.inr.inj (Sum.inr.inj h2)).symm
      subst ht3
      exact ⟨fun x hx => (by cases hx), fun x hx => by cases hx⟩

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindRecvTailCtLe
