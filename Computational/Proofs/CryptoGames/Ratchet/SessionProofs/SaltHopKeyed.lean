/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.SaltHop

/-!
# Keyed Multi-Slot Lift (`slotLiftK`) and Global Multi-Slot MAC Forgery Hop

Re-exports the keyed multi-slot lift and global MAC forgery hop from `SaltHop.lean`.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace CryptoGames.LibsignalSM.Proofs.SaltHopKeyed

open CryptoGames.LibsignalSM.Proofs.SaltHop (AD Ct)
open CryptoGames.LibsignalSM.Proofs.WireHop
open FSAEAD.Thm5 CryptoGames.Lazy
open Ratchet LibsignalInst LibsignalSession HMAC HKDF CBC LibsignalAead SM SM.Construction CKA
  AEADScheme MACScheme WireAEAD FSAEAD

variable {Pt : Type} [DecidableEq Pt]

section Keyed

variable {A M C' S κ : Type} [DecidableEq κ]

@[expose] def slotLiftOtccaK (sk : ℕ × A → κ)
    (impl : QueryImpl (FSAEAD.Thm5.IndexedOtccaSpec A M C') (StateT S ProbComp)) :
    QueryImpl (AEADScheme.otccaSpec (ℕ × A) M C') (StateT (κ → S) ProbComp) where
  toFun
  | .inl (h, msg) => StateT.mk fun σ => do
      let (r, s') ← (impl (.inr (.inl (h, msg)))).run (σ (sk h))
      pure (r, Function.update σ (sk h) s')
  | .inr (h, e) => StateT.mk fun σ => do
      let (r, s') ← (impl (.inr (.inr (h, e)))).run (σ (sk h))
      pure (r, Function.update σ (sk h) s')

@[expose] def slotLiftK (sk : ℕ × A → κ)
    (impl : QueryImpl (FSAEAD.Thm5.IndexedOtccaSpec A M C') (StateT S ProbComp)) :
    QueryImpl (FSAEAD.Thm5.IndexedOtccaSpec A M C') (StateT (κ → S) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (κ → S) ProbComp)
    + slotLiftOtccaK sk impl

@[simp] theorem slotLiftK_inl (sk : ℕ × A → κ)
    (impl : QueryImpl (FSAEAD.Thm5.IndexedOtccaSpec A M C') (StateT S ProbComp)) (n : ℕ) :
    slotLiftK sk impl (.inl n) =
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (κ → S) ProbComp) n :=
  rfl

@[simp] theorem slotLiftK_inr (sk : ℕ × A → κ)
    (impl : QueryImpl (FSAEAD.Thm5.IndexedOtccaSpec A M C') (StateT S ProbComp))
    (q : (AEADScheme.otccaSpec (ℕ × A) M C').Domain) :
    slotLiftK sk impl (.inr q) = slotLiftOtccaK sk impl q :=
  rfl

theorem slotLiftK_fst
    (impl : QueryImpl (FSAEAD.Thm5.IndexedOtccaSpec A M C') (StateT S ProbComp)) :
    slotLiftK Prod.fst impl = FSAEAD.Thm5.slotLift impl :=
  SaltHop.KeyedHop.slotLiftK_fst impl

end Keyed

variable {κ : Type} [DecidableEq κ]

abbrev MSaltSt (κ Pt : Type) := SaltHop.KeyedHop.MSaltStK κ Pt

abbrev mKeyOfF (i : κ) (salt : Salt32) := SaltHop.KeyedHop.mKeyOfFK (Pt := Pt) i salt

abbrev multiSaltFlagNF (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (sk : AD Pt → κ) :=
  SaltHop.KeyedHop.multiSaltFlagNFK C codec ℓ encT idOf sk

abbrev SaltSlotTableInv (st : SaltSlotSt Pt) : Prop := SaltHop.KeyedHop.SaltSlotTableInvK st

abbrev MSaltTableInv (st : MSaltSt κ Pt) : Prop := SaltHop.KeyedHop.MSaltTableInvK st

omit [DecidableEq Pt] [DecidableEq κ] in
theorem MSaltTableInv.init : MSaltTableInv (κ := κ) (Pt := Pt) (fun _ => {}) :=
  SaltHop.KeyedHop.MSaltTableInvK.init

theorem slotLift_slotSaltImpl_false_le_multiSaltFlagNF (C : Crypto)
    (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (sk : AD Pt → κ)
    {α : Type} (oa : OracleComp (QSpecS Pt ℓ) α)
    (post : α → ProbComp Bool) (x : Bool) (st : MSaltSt κ Pt) :
    𝒟[(simulateQ (slotLiftK sk (slotSaltImpl C codec ℓ encT idOf false)) oa).run st >>=
        fun z => post z.1] {x} ≤
      𝒟[(simulateQ (multiSaltFlagNF C codec ℓ encT idOf sk) oa).run (st, false) >>=
        fun z => post z.1] {x} +
      𝒟[(fun z => z.2.2) <$>
        (simulateQ (multiSaltFlagNF C codec ℓ encT idOf sk) oa).run (st, false)] {true} :=
  SaltHop.KeyedHop.slotLift_slotSaltImpl_false_le_multiSaltFlagNFK C codec ℓ encT idOf sk oa post x st

theorem multiSaltFlagNF_flag_le_aux (C : Crypto) (codec : SignalMessageProtoCodec)
    (hfit : SignalEncodeFits32 codec) (ℓ : ℕ) (hℓ : ℓ + 16 < 2 ^ 31 + 16)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (sk : AD Pt → κ)
    {oa : OracleComp (QSpecS Pt ℓ) Bool}
    (hdec : GuardedSafe.GuardedSafePost otRespShort otDecLong (fun _ => True) oa) :
    ∀ (qd : ℕ) (st : MSaltSt κ Pt),
      MSaltTableInv st →
      AEADScheme.OTEncADsOk (fun a : AD Pt => a.2.2.shortB) oa →
      oa.IsQueryBoundP (fun q => isDecQuery q = true) qd →
      𝒟[(fun z : Bool × MSaltSt κ Pt × Bool => z.2.2) <$>
        (simulateQ (multiSaltFlagNF C codec ℓ encT idOf sk) oa).run (st, false)] {true} ≤
        (qd : ℝ≥0∞) * macForgeryProb C.F :=
  SaltHop.KeyedHop.multiSaltFlagNFK_flag_le_aux C codec hfit ℓ hℓ encT idOf sk hdec

theorem evalDist_multiSaltFlagNF_out_eq_slotLift_slotSaltImplNF_aux (C : Crypto)
    (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (sk : AD Pt → κ)
    (oa : OracleComp (QSpecS Pt ℓ) Bool) :
    ∀ (st : MSaltSt κ Pt) (fl : Bool),
      MSaltTableInv st →
      𝒟[(fun z : Bool × MSaltSt κ Pt × Bool => z.1) <$>
        (simulateQ (multiSaltFlagNF C codec ℓ encT idOf sk) oa).run (st, fl)] =
      𝒟[Prod.fst <$>
        (simulateQ (slotLiftK sk (slotSaltImplNF C codec ℓ encT idOf false)) oa).run st] :=
  SaltHop.KeyedHop.evalDist_multiSaltFlagNF_out_eq_slotLift_slotSaltImplNF_auxK C codec ℓ encT idOf sk oa

theorem multiSalt_false_boolDist_multiSaltNF_false_keyed (C : Crypto)
    (codec : SignalMessageProtoCodec)
    (hfit : SignalEncodeFits32 codec) (ℓ : ℕ) (hℓ : ℓ + 16 < 2 ^ 31 + 16)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (sk : AD Pt → κ)
    (B : OTCCAAdversary (AD Pt) (Plain ℓ) Ct) {qd : ℕ}
    (hB : MakesAtMostDecQueries B qd)
    (hshort : AEADScheme.OTEncADsOk (fun a : AD Pt => a.2.2.shortB) B)
    (hdec : GuardedOTDecShort B) :
    𝒟[Prod.fst <$> (simulateQ (slotLiftK sk (slotSaltImpl C codec ℓ encT idOf false)) B).run
        (fun _ => {})].boolDist
      𝒟[Prod.fst <$> (simulateQ (slotLiftK sk (slotSaltImplNF C codec ℓ encT idOf false)) B).run
        (fun _ => {})] ≤
      (qd : ℝ≥0∞) * macForgeryProb C.F :=
  SaltHop.KeyedHop.multiSalt_false_boolDist_multiSaltNF_false_keyed C codec hfit ℓ hℓ encT idOf sk B hB
    hshort hdec

theorem multiSalt_false_boolDist_multiSaltNF_false (C : Crypto) (codec : SignalMessageProtoCodec)
    (hfit : SignalEncodeFits32 codec) (ℓ : ℕ) (hℓ : ℓ + 16 < 2 ^ 31 + 16)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (B : OTCCAAdversary (AD Pt) (Plain ℓ) Ct) {qd : ℕ}
    (hB : MakesAtMostDecQueries B qd)
    (hshort : AEADScheme.OTEncADsOk (fun a : AD Pt => a.2.2.shortB) B)
    (hdec : GuardedOTDecShort B) :
    𝒟[Prod.fst <$> (simulateQ (slotLift (slotSaltImpl C codec ℓ encT idOf false)) B).run
        (fun _ => {})].boolDist
      𝒟[Prod.fst <$> (simulateQ (slotLift (slotSaltImplNF C codec ℓ encT idOf false)) B).run
        (fun _ => {})] ≤
      (qd : ℝ≥0∞) * macForgeryProb C.F :=
  SaltHop.multiSalt_false_boolDist_multiSaltNF_false C codec hfit ℓ hℓ encT idOf B hB hshort hdec

end CryptoGames.LibsignalSM.Proofs.SaltHopKeyed
