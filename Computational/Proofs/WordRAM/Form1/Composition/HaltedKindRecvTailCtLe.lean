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

/-! # Receive-tail ciphertext bound from the query encoding (`HaltedKindRecvTailCtLe`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindRecvTailCtLe

open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (smQenc)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (BhG bhGame)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (smRecvTailTy)

theorem recvTail_ctLe_of_qenc {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w nIO : ℕ}
    (t : (BhG S ℓ).Domain) (ht : (BitCodec.encode t).length ≤ nIO)
    {idx : ℕ} {tail : (smRecvTailTy ℓ Pt).denote}
    (h : (e2eTargetGameCodecSat S ℓ Pt w).qenc t = Sum.inr (idx, Sum.inr (Sum.inr tail))) :
    (∀ x, tail = Sum.inl x → (aEnc ℓ Pt (.bytes 32) x.2).length ≤ nIO) ∧
      (∀ x, tail = Sum.inr (Sum.inl x) → (aEnc ℓ Pt (.bytes 32) x.2).length ≤ nIO) := by
  rcases t with (kq | ⟨sid⟩) | ⟨i, sq⟩
  · cases h
  · cases h
  · have hsq : (BitCodec.encode i).length + (BitCodec.encode sq).length + 1 ≤ nIO := by
      have ht' : (true :: (BitCodec.encode i ++ BitCodec.encode sq)).length ≤ nIO := ht
      simp only [List.length_cons, List.length_append] at ht'; omega
    have h2 : smQenc (ℓ := ℓ) (Pt := Pt) sq = Sum.inr (Sum.inr tail) :=
      congrArg Prod.snd (Sum.inr.inj h)
    rcases sq with ((((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨p, c⟩) | ⟨p, c⟩) | _)
    · cases h2
    · cases h2
    · obtain rfl : Sum.inl (_, c) = tail := Sum.inr.inj (Sum.inr.inj h2)
      refine ⟨fun _ hx => ?_, fun _ hx => nomatch hx⟩
      cases hx
      have hl : (BitCodec.encode i).length +
          (false :: false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length + 1 ≤ nIO := hsq
      simp only [List.length_cons, List.length_append] at hl
      change (BitCodec.encode c).length ≤ nIO; omega
    · obtain rfl : Sum.inr (Sum.inl (_, c)) = tail := Sum.inr.inj (Sum.inr.inj h2)
      refine ⟨fun _ hx => (nomatch hx), fun _ hx => ?_⟩
      cases hx
      have hl : (BitCodec.encode i).length +
          (false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length + 1 ≤ nIO := hsq
      simp only [List.length_cons, List.length_append] at hl
      change (BitCodec.encode c).length ≤ nIO; omega
    · obtain rfl : Sum.inr (Sum.inr _) = tail := Sum.inr.inj (Sum.inr.inj h2)
      exact ⟨fun _ hx => (nomatch hx), fun _ hx => nomatch hx⟩

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindRecvTailCtLe
