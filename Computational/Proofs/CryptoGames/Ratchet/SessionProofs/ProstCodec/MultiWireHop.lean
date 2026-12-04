/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Session.MultiWireDefs
public import Computational.Proofs.CryptoGames.FSAEAD.PubProofDefs
public import Computational.Proofs.CryptoGames.Ratchet.LibsignalSMInstanceProofDefs
public import Computational.Proofs.CryptoGames.Ratchet.LibsignalShortDefs
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.SaltHop -- proof-setup: allow-public-import slotSaltImplNF appears in public wire_mix_multi signature
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.WireHop -- proof-setup: allow-public-import lCls/ADType/CtType appear in public theorem signatures
public import Computational.Proofs.CryptoGames.Ratchet.LibsignalWireRoundTrip -- proof-setup: allow-public-import SignalRoundTripShort appears in public theorem signatures
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.MsgAeadCorrect
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RoundTrip

/-!
# Multi-Instance Wire OT-CCA Hop (`MultiWireHop`)

**Checked by Lean.** Connects the multi-slot post-MAC game (`slotLift (slotSaltImplNF false)`) and
the ideal multi-slot game (`multiOtBranch true`) directly to the single multi-instance wire OT-CCA
game (`WireAEAD.multiWireOtccaAdvantage (lWire C codec ℓ)`) via `lMultiWireRedOfIds` and
`prependIdsSlot`, hoisting the 8-byte truncated HMAC-SHA256 tag-guessing floor out of the
`fsSlotCount qR` per-slot sum.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec MeasureTheory ENNReal

namespace Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.MultiWireHop

open _root_.CryptoGames (AEADScheme WireAEAD)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.FSAEAD.Thm5 (multiOffRange multiOtBranch slotLift slotLiftOtcca
  slotLift_inl slotLift_inr)
open _root_.CryptoGames.HKDF (DerivedMessageKeys)
open _root_.CryptoGames.LibsignalAead (SerializedIdentityKeys)
open _root_.CryptoGames.LibsignalSM.Proofs.ProstMsgAeadCorrect (short_lHeader)
open _root_.CryptoGames.LibsignalSM.Proofs.RoundTrip (length_cbcBody)
open _root_.CryptoGames.LibsignalSM.Proofs.SaltHop (AD Ct evalDist_multiOtBranch_true_eq_slotLift_slotSaltImpl_true)
open _root_.CryptoGames.LibsignalSM.Proofs.WireHop (isQueryBoundP_zero_query_bind
  lAeadK_dec_eq_none_of_parse lHeader_inj)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey SignalHeader
  SignalMessageProtoCodec SignalRoundTripShort rustLenBound signalWireCodec)
open _root_.CryptoGames.Ratchet (padOrTruncatePlain)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32
  LibsignalMsgPublicPart LibsignalMultiWireOracleSpec MultiSlotIdsSpec Salt32 SaltSlotSt
  dummyKey isSlotChalSalt lAeadK lAeadR lCls lHeader lIdeal lIds lIdsPair
  lMultiWireRedOfIds lWire prependIdsSlot slotKeyOf slotSaltImpl slotSaltImplNF)
open _root_.CryptoGames.SM.Construction (Header)
open _root_.CryptoGames.WireAEAD (MultiWireAdversary MultiWireSlotState MultiWireState
  multiWireBranch multiWireDecrypt multiWireEncrypt multiWireOtccaAdvantage multiWireOtccaGame
  multiWireSlotGet multiWireSpec)

/-! ## 1. Branch decomposition, `≤ 1` bound, and mixture averaging -/

section Generic

variable {K AD H M M' C T : Type} [SampleableType K] [SampleableType C] [SampleableType T]
  [DecidableEq AD] [DecidableEq T]

/-- `multiWireOtccaAdvantage` equals the boolean distance between ideal (`true`) and real (`false`)
branches. -/
theorem multiWireOtccaAdvantage_eq_boolDist (ae : WireAEAD K AD H M M' C T)
    (A : MultiWireAdversary AD H M M' T) :
    ae.multiWireOtccaAdvantage A =
      𝒟[ae.multiWireBranch true A].boolDist 𝒟[ae.multiWireBranch false A] := by
  unfold multiWireOtccaAdvantage multiWireOtccaGame
  have hcoin : ∀ x : Bool, 𝒟[($ᵗ Bool : ProbComp Bool)] {x} = 1 / 2 := fun _ => by simp
  rw [← evalDist_boolBias_bind_coin ($ᵗ Bool) (ae.multiWireBranch true A)
    (ae.multiWireBranch false A) (hcoin true) (hcoin false)]
  congr 2
  refine bind_congr fun b => ?_
  cases b <;> simp

/-- `multiWireOtccaAdvantage` is always at most `1`. -/
theorem multiWireOtccaAdvantage_le_one (ae : WireAEAD K AD H M M' C T)
    (A : MultiWireAdversary AD H M M' T) :
    ae.multiWireOtccaAdvantage A ≤ 1 := by
  unfold multiWireOtccaAdvantage
  exact (ENNReal.absDiff_le_add _ _).trans <| by
    rw [MeasureTheory.Measure.apply_true_add_apply_false]
    exact evalDist_apply_univ_le_one _

/-- Prefix-averaged multi-instance wire OT-CCA adversary (`o ← oa; A o`). -/
@[expose] def multiWireAvg {α : Type} (oa : ProbComp α)
    (A : α → MultiWireAdversary AD H M M' T) : MultiWireAdversary AD H M M' T :=
  bind (m := OracleComp (unifSpec + multiWireSpec AD H M M' T))
    (liftM oa : OracleComp (unifSpec + multiWireSpec AD H M M' T) α) A

/-- Underlying `StateT` implementation for `multiWireBranch`. -/
@[expose] def multiWireImpl (ae : WireAEAD K AD H M M' C T) :
    QueryImpl (unifSpec + multiWireSpec AD H M M' T)
      (StateT (MultiWireState K AD T) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (MultiWireState K AD T) ProbComp) +
    (ae.multiWireEncrypt + ae.multiWireDecrypt)

theorem simulateQ_multiWireImpl_liftM_run {α : Type} (ae : WireAEAD K AD H M M' C T)
    (oa : ProbComp α) (st : MultiWireState K AD T) :
    (simulateQ (multiWireImpl ae)
      (liftM oa : OracleComp (unifSpec + multiWireSpec AD H M M' T) α)).run st =
      oa >>= fun a => pure (a, st) := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    change ((liftM (OracleSpec.query (spec := unifSpec) t) : ProbComp _) >>= fun u =>
        (simulateQ (multiWireImpl ae)
          (liftM (k u) : OracleComp (unifSpec + multiWireSpec AD H M M' T) α)).run st) = _
    simp only [ih, bind_assoc]

/-- World `b` of `multiWireAvg oa A` is the `oa`-mixture of the `A o` worlds. -/
theorem multiWireBranch_avg {α : Type} (ae : WireAEAD K AD H M M' C T) (b : Bool)
    (oa : ProbComp α) (A : α → MultiWireAdversary AD H M M' T) :
    𝒟[ae.multiWireBranch b (multiWireAvg oa A)] =
      𝒟[oa >>= fun o => ae.multiWireBranch b (A o)] := by
  unfold multiWireBranch multiWireAvg
  change 𝒟[(simulateQ (multiWireImpl ae)
      ((liftM oa : OracleComp (unifSpec + multiWireSpec AD H M M' T) α) >>= A)).run' { b }] = _
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, simulateQ_multiWireImpl_liftM_run,
    bind_assoc, pure_bind, map_bind]
  rfl

end Generic

/-! ## 2. `lMultiWireRedOfIds` decomposition, averaging commutation, and query bound -/

section Adapter

variable {Pt : Type} [DecidableEq Pt]

/-- Explicit `QueryImpl` inside `lMultiWireRedOfIds`. -/
@[expose] def lMultiWireRedOfIdsImpl (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → PublicKey) :
    QueryImpl (unifSpec + MultiSlotIdsSpec Pt ℓ)
      (StateT (ℕ → Option Salt32) (OracleComp (LibsignalMultiWireOracleSpec ℓ))) := fun q =>
  let _ := (C, codec)
  match q with
  | .inl n => StateT.lift (query (spec := LibsignalMultiWireOracleSpec ℓ) (.inl n))
  | .inr (.inl ⟨⟨a, m⟩, ids⟩) => do
      let st ← get
      if (st a.1).isSome then return none
      set fun j => if j = a.1 then some a.2.2.salt else st j
      let r ← StateT.lift (query (spec := LibsignalMultiWireOracleSpec ℓ)
        (.inr (.inl (a.1, lIdsPair ids a.2.1.1, lHeader encT a.1 a.2.1 a.2.2, m))))
      return r.map fun w => (w, a.2.2.salt)
  | .inr (.inr ⟨⟨a, e⟩, ids⟩) => do
      if e.2 ≠ a.2.2.salt then return none
      let st ← get
      match st a.1 with
      | none => return none
      | some s0 =>
          if a.2.2.salt ≠ s0 then return none
          let r ← StateT.lift (query (spec := LibsignalMultiWireOracleSpec ℓ)
            (.inr (.inr (a.1, lIdsPair ids a.2.1.1, e.1))))
          return match r with
            | none => none
            | some (h, m) =>
                if h = lHeader encT a.1 a.2.1 a.2.2 then some (padOrTruncatePlain ℓ m) else none

theorem lMultiWireRedOfIds_eq (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → PublicKey) (B : OracleComp (unifSpec + MultiSlotIdsSpec Pt ℓ) Bool) :
    lMultiWireRedOfIds C codec ℓ encT B =
      (simulateQ (lMultiWireRedOfIdsImpl C codec ℓ encT) B).run' (fun _ => none) := rfl

omit [DecidableEq Pt] in
private theorem simulateQ_lMultiWireRedOfIdsImpl_liftM {α : Type}
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
    (oa : ProbComp α) (st : ℕ → Option Salt32) :
    (simulateQ (lMultiWireRedOfIdsImpl C codec ℓ encT)
      (liftM oa : OracleComp (unifSpec + MultiSlotIdsSpec Pt ℓ) α)).run st =
      (liftM oa : OracleComp (LibsignalMultiWireOracleSpec ℓ) α) >>= fun a => pure (a, st) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    change ((query (spec := LibsignalMultiWireOracleSpec ℓ) (.inl t)) >>= fun u =>
        (simulateQ (lMultiWireRedOfIdsImpl C codec ℓ encT)
          (liftM (k u) : OracleComp (unifSpec + MultiSlotIdsSpec Pt ℓ) α)).run st) = _
    simp only [ih]
    rfl

/-- `lMultiWireRedOfIds` commutes with `liftM oa >>= D`. -/
theorem lMultiWireRedOfIds_bind_liftM {α : Type}
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
    (oa : ProbComp α) (D : α → OracleComp (unifSpec + MultiSlotIdsSpec Pt ℓ) Bool) :
    lMultiWireRedOfIds C codec ℓ encT
        ((liftM oa : OracleComp (unifSpec + MultiSlotIdsSpec Pt ℓ) α) >>= D) =
      multiWireAvg oa (fun o => lMultiWireRedOfIds C codec ℓ encT (D o)) := by
  rw [lMultiWireRedOfIds_eq]
  simp only [StateT.run'_eq, simulateQ_bind, StateT.run_bind,
    simulateQ_lMultiWireRedOfIdsImpl_liftM, bind_assoc, pure_bind, map_bind]
  rfl

private theorem isQueryBoundP_le {ι α : Type} {spec : OracleSpec ι}
    {P : spec.Domain → Prop} [DecidablePred P] {oa : OracleComp spec α} {n m : ℕ}
    (h : oa.IsQueryBoundP P n) (hnm : n ≤ m) : oa.IsQueryBoundP P m := by
  induction oa using OracleComp.inductionOn generalizing n m with
  | pure a => simp [isQueryBoundP_pure]
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h ⊢
    refine ⟨h.1.imp id (fun hlt => lt_of_lt_of_le hlt hnm), fun u => ih u (h.2 u) ?_⟩
    split_ifs <;> omega

/-- Every `.inr _` query of `B` issues at most one `.inr _` query under `lMultiWireRedOfIds`. -/
theorem lMultiWireRedOfIds_isQueryBoundP (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → PublicKey) (B : OracleComp (unifSpec + MultiSlotIdsSpec Pt ℓ) Bool) (q : ℕ)
    (hB : B.IsQueryBoundP (fun t => t.isRight = true) q) :
    (lMultiWireRedOfIds C codec ℓ encT B).IsQueryBoundP (fun t => t.isRight = true) q := by
  rw [lMultiWireRedOfIds_eq, StateT.run'_eq]
  refine (isQueryBoundP_map_iff _ _ _).mpr ?_
  suffices h : ∀ (oa : OracleComp (unifSpec + MultiSlotIdsSpec Pt ℓ) Bool)
      (st : ℕ → Option Salt32) (n : ℕ),
      oa.IsQueryBoundP (fun t => t.isRight = true) n →
      ((simulateQ (lMultiWireRedOfIdsImpl C codec ℓ encT) oa).run st).IsQueryBoundP
        (fun t => t.isRight = true) n from h B (fun _ => none) q hB
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro st n _
    simp [isQueryBoundP_pure]
  | query_bind t k ih =>
    intro st n hqb
    rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
    rcases t with u | ⟨⟨a, m⟩, ids⟩ | ⟨⟨a, e⟩, ids⟩
    · simp only [isQueryBoundP_query_bind_iff, Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte] at hqb
      change ((liftM (OracleSpec.query (spec := LibsignalMultiWireOracleSpec ℓ) (.inl u))) >>=
          fun x => (simulateQ (lMultiWireRedOfIdsImpl C codec ℓ encT) (k x)).run st).IsQueryBoundP
            (fun t => t.isRight = true) n
      rw [isQueryBoundP_query_bind_iff]
      simp only [Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte]
      exact ⟨Or.inl (by simp), fun r => ih r st n (hqb.2 r)⟩
    · simp only [isQueryBoundP_query_bind_iff, Sum.isRight_inr, ↓reduceIte] at hqb
      have hpos : 0 < n := hqb.1.resolve_left (by simp)
      by_cases hs : (st a.1).isSome = true
      · simp only [lMultiWireRedOfIdsImpl, StateT.run_bind, StateT.run_get, pure_bind, hs,
          ↓reduceIte, StateT.run_pure]
        exact isQueryBoundP_le (ih none st (n - 1) (hqb.2 none)) (Nat.sub_le n 1)
      · simp only [lMultiWireRedOfIdsImpl, StateT.run_bind, StateT.run_get, pure_bind, hs,
          Bool.false_eq_true, ↓reduceIte, StateT.run_set, StateT.run_lift, StateT.run_pure,
          bind_assoc]
        change ((liftM (OracleSpec.query (spec := LibsignalMultiWireOracleSpec ℓ)
            (.inr (.inl (a.1, lIdsPair ids a.2.1.1, lHeader encT a.1 a.2.1 a.2.2, m))))) >>=
          fun r => (simulateQ (lMultiWireRedOfIdsImpl C codec ℓ encT)
            (k (r.map fun w => (w, a.2.2.salt)))).run
            (fun j => if j = a.1 then some a.2.2.salt else st j)).IsQueryBoundP
            (fun t => t.isRight = true) n
        rw [isQueryBoundP_query_bind_iff]
        simp only [Sum.isRight_inr, ↓reduceIte]
        exact ⟨Or.inr hpos, fun r => ih _ _ (n - 1) (hqb.2 _)⟩
    · simp only [isQueryBoundP_query_bind_iff, Sum.isRight_inr, ↓reduceIte] at hqb
      have hpos : 0 < n := hqb.1.resolve_left (by simp)
      by_cases hs : e.2 ≠ a.2.2.salt
      · simp only [lMultiWireRedOfIdsImpl, hs, ne_eq, not_false_eq_true, ↓reduceIte,
          StateT.run_pure, pure_bind]
        exact isQueryBoundP_le (ih none st (n - 1) (hqb.2 none)) (Nat.sub_le n 1)
      · simp only [lMultiWireRedOfIdsImpl, hs, ne_eq, ↓reduceIte, StateT.run_bind,
          StateT.run_get, pure_bind]
        cases hst : st a.1 with
        | none =>
          simp only [StateT.run_pure, pure_bind]
          exact isQueryBoundP_le (ih none st (n - 1) (hqb.2 none)) (Nat.sub_le n 1)
        | some s0 =>
          by_cases hne : a.2.2.salt ≠ s0
          · simp only [hne, not_false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
            exact isQueryBoundP_le (ih none st (n - 1) (hqb.2 none)) (Nat.sub_le n 1)
          · simp only [hne, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_pure,
              bind_assoc, pure_bind]
            rw [show (query (spec := LibsignalMultiWireOracleSpec ℓ)
                (.inr (.inr (a.1, lIdsPair ids a.2.1.1, e.1))) :
                OracleComp (LibsignalMultiWireOracleSpec ℓ) _) =
              liftM (OracleSpec.query (spec := LibsignalMultiWireOracleSpec ℓ)
                (.inr (.inr (a.1, lIdsPair ids a.2.1.1, e.1)))) from rfl,
              isQueryBoundP_query_bind_iff]
            simp only [Sum.isRight_inr, ↓reduceIte]
            exact ⟨Or.inr hpos, fun r => ih _ st (n - 1) (hqb.2 _)⟩

end Adapter

/-! ## 3. Lockstep equivalence for real (`b = false`) and ideal (`b = true`) branches -/

section Sync

variable {Pt : Type} [DecidableEq Pt]

/-- Party-indexed identity lookup for an `(idA, idB)` pair. -/
@[expose] def idsFn (ids : IdentityKey × IdentityKey) : _root_.CryptoGames.Party → IdentityKey
  | .A => ids.1
  | .B => ids.2

private theorem lIdsPair_eq_lIds (ids : IdentityKey × IdentityKey) (t : ℕ) :
    lIdsPair ids t = lIds (idsFn ids) t := rfl

private theorem lMultiWireRedOfIds_prependIdsSlot_branch (C : Crypto)
    (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey) (b : Bool)
    (ids : IdentityKey × IdentityKey)
    (B : AEADScheme.OTCCAAdversary (AD Pt) (Plain ℓ) Ct) :
    (lWire C codec ℓ).multiWireBranch b
        (lMultiWireRedOfIds C codec ℓ encT (prependIdsSlot ids B)) =
      (fun z : (Bool × (ℕ → Option Salt32)) ×
          MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64) => z.1.1) <$>
        (simulateQ (multiWireImpl (lWire C codec ℓ))
          ((simulateQ (lMultiWireRedOfIdsImpl C codec ℓ encT) (prependIdsSlot ids B)).run
            (fun _ => none))).run { b } := by
  unfold multiWireBranch
  rw [lMultiWireRedOfIds_eq]
  simp only [StateT.run'_eq, simulateQ_map, StateT.run_map, Functor.map_map]
  rfl

private abbrev QSlotSpec (Pt : Type) (ℓ : ℕ) :=
  unifSpec + AEADScheme.otccaSpec (AD Pt) (Plain ℓ) Ct

private theorem simulateQ_query_eq {ι : Type} {spec : OracleSpec ι} {m : Type → Type} [Monad m]
    [LawfulMonad m] (impl : QueryImpl spec m) (q : spec.Domain) :
    simulateQ impl (query (spec := spec) q) = impl q := by
  simp

omit [DecidableEq Pt] in
private theorem runMW_inl (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → PublicKey) (ids : IdentityKey × IdentityKey) (n : ℕ)
    (k : (QSlotSpec Pt ℓ).Range (.inl n) → OracleComp (QSlotSpec Pt ℓ) Bool)
    (stS : ℕ → Option Salt32)
    (wst : MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64)) :
    (fun z : (Bool × (ℕ → Option Salt32)) ×
        MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64) => z.1.1) <$>
      (simulateQ (multiWireImpl (lWire C codec ℓ))
        ((simulateQ (lMultiWireRedOfIdsImpl C codec ℓ encT)
          (prependIdsSlot ids
            (bind (m := OracleComp (QSlotSpec Pt ℓ))
              (liftM (OracleSpec.query (spec := QSlotSpec Pt ℓ) (.inl n))) k))).run stS)).run wst =
      (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>= fun u =>
        (fun z : (Bool × (ℕ → Option Salt32)) ×
            MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64) => z.1.1) <$>
          (simulateQ (multiWireImpl (lWire C codec ℓ))
            ((simulateQ (lMultiWireRedOfIdsImpl C codec ℓ encT)
              (prependIdsSlot ids (k u))).run stS)).run wst := by
  simp only [prependIdsSlot, simulateQ_bind, simulateQ_spec_query, simulateQ_query_eq,
    StateT.run_bind, lMultiWireRedOfIdsImpl, StateT.run_lift, multiWireImpl,
    QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
    StateT.run_monadLift, bind_assoc, pure_bind, map_bind]
  rfl

omit [DecidableEq Pt] in
private theorem runMW_enc_some (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → PublicKey) (ids : IdentityKey × IdentityKey) (a : AD Pt) (m : Plain ℓ)
    (k : Option Ct → OracleComp (QSlotSpec Pt ℓ) Bool)
    (stS : ℕ → Option Salt32)
    (wst : MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64))
    (hs : (stS a.1).isSome = true) :
    (fun z : (Bool × (ℕ → Option Salt32)) ×
        MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64) => z.1.1) <$>
      (simulateQ (multiWireImpl (lWire C codec ℓ))
        ((simulateQ (lMultiWireRedOfIdsImpl C codec ℓ encT)
          (prependIdsSlot ids
            (bind (m := OracleComp (QSlotSpec Pt ℓ))
              (liftM (OracleSpec.query (spec := QSlotSpec Pt ℓ) (.inr (.inl (a, m))))) k))).run stS)).run wst =
      (fun z : (Bool × (ℕ → Option Salt32)) ×
          MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64) => z.1.1) <$>
        (simulateQ (multiWireImpl (lWire C codec ℓ))
          ((simulateQ (lMultiWireRedOfIdsImpl C codec ℓ encT)
            (prependIdsSlot ids (k none))).run stS)).run wst := by
  simp only [prependIdsSlot, simulateQ_bind, simulateQ_spec_query, simulateQ_query_eq,
    StateT.run_bind, lMultiWireRedOfIdsImpl, StateT.run_get, hs, ↓reduceIte, StateT.run_pure,
    pure_bind]

omit [DecidableEq Pt] in
private theorem runMW_enc_none_false (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → PublicKey) (ids : IdentityKey × IdentityKey) (a : AD Pt) (m : Plain ℓ)
    (k : Option Ct → OracleComp (QSlotSpec Pt ℓ) Bool)
    (stS : ℕ → Option Salt32)
    (wst : MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64))
    (hs : (stS a.1).isSome = false) (hb : wst.b = false) (hwslot : wst.slots a.1 = none) :
    (fun z : (Bool × (ℕ → Option Salt32)) ×
        MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64) => z.1.1) <$>
      (simulateQ (multiWireImpl (lWire C codec ℓ))
        ((simulateQ (lMultiWireRedOfIdsImpl C codec ℓ encT)
          (prependIdsSlot ids
            (bind (m := OracleComp (QSlotSpec Pt ℓ))
              (liftM (OracleSpec.query (spec := QSlotSpec Pt ℓ) (.inr (.inl (a, m))))) k))).run stS)).run wst =
      ($ᵗ DerivedMessageKeys : ProbComp DerivedMessageKeys) >>= fun k0 =>
        let w := (lWire C codec ℓ).enc k0 (lIdsPair ids a.2.1.1) (lHeader encT a.1 a.2.1 a.2.2) m
        (fun z : (Bool × (ℕ → Option Salt32)) ×
            MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64) => z.1.1) <$>
          (simulateQ (multiWireImpl (lWire C codec ℓ))
            ((simulateQ (lMultiWireRedOfIdsImpl C codec ℓ encT)
              (prependIdsSlot ids (k (some (w, a.2.2.salt))))).run
              (fun j => if j = a.1 then some a.2.2.salt else stS j))).run
            { b := false,
              slots := fun j =>
                if j = a.1 then some (k0, some (lIdsPair ids a.2.1.1, w))
                else if j = a.1 then some (k0, none) else wst.slots j } := by
  simp only [prependIdsSlot, simulateQ_bind, simulateQ_spec_query, simulateQ_query_eq,
    StateT.run_bind, lMultiWireRedOfIdsImpl, StateT.run_get, hs, Bool.false_eq_true, ↓reduceIte,
    StateT.run_set, StateT.run_lift, StateT.run_pure, multiWireImpl,
    QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, multiWireEncrypt, multiWireSlotGet,
    hwslot, Option.isSome_none, hb, Option.map_some, bind_assoc, pure_bind, map_bind]

omit [DecidableEq Pt] in
private theorem runMW_enc_none_true (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → PublicKey) (ids : IdentityKey × IdentityKey) (a : AD Pt) (m : Plain ℓ)
    (k : Option Ct → OracleComp (QSlotSpec Pt ℓ) Bool)
    (stS : ℕ → Option Salt32)
    (wst : MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64))
    (hs : (stS a.1).isSome = false) (hb : wst.b = true) (hwslot : wst.slots a.1 = none) :
    (fun z : (Bool × (ℕ → Option Salt32)) ×
        MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64) => z.1.1) <$>
      (simulateQ (multiWireImpl (lWire C codec ℓ))
        ((simulateQ (lMultiWireRedOfIdsImpl C codec ℓ encT)
          (prependIdsSlot ids
            (bind (m := OracleComp (QSlotSpec Pt ℓ))
              (liftM (OracleSpec.query (spec := QSlotSpec Pt ℓ) (.inr (.inl (a, m))))) k))).run stS)).run wst =
      ($ᵗ DerivedMessageKeys : ProbComp DerivedMessageKeys) >>= fun k0 =>
        (lWire C codec ℓ).idealEnc (lHeader encT a.1 a.2.1 a.2.2) >>= fun w =>
          (fun z : (Bool × (ℕ → Option Salt32)) ×
              MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64) => z.1.1) <$>
            (simulateQ (multiWireImpl (lWire C codec ℓ))
              ((simulateQ (lMultiWireRedOfIdsImpl C codec ℓ encT)
                (prependIdsSlot ids (k (some (w, a.2.2.salt))))).run
                (fun j => if j = a.1 then some a.2.2.salt else stS j))).run
              { b := true,
                slots := fun j =>
                  if j = a.1 then some (k0, some (lIdsPair ids a.2.1.1, w))
                  else if j = a.1 then some (k0, none) else wst.slots j } := by
  simp only [prependIdsSlot, simulateQ_bind, simulateQ_spec_query, simulateQ_query_eq,
    StateT.run_bind, lMultiWireRedOfIdsImpl, StateT.run_get, hs, Bool.false_eq_true, ↓reduceIte,
    StateT.run_set, StateT.run_lift, StateT.run_pure, multiWireImpl,
    QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, multiWireEncrypt, multiWireSlotGet,
    hwslot, Option.isSome_none, hb, Option.map_some, bind_assoc, pure_bind, map_bind]

omit [DecidableEq Pt] in
private theorem runMW_dec_reject_salt (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → PublicKey) (ids : IdentityKey × IdentityKey) (a : AD Pt) (e : Ct)
    (k : Option (Plain ℓ) → OracleComp (QSlotSpec Pt ℓ) Bool)
    (stS : ℕ → Option Salt32)
    (wst : MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64))
    (hs : e.2 ≠ a.2.2.salt) :
    (fun z : (Bool × (ℕ → Option Salt32)) ×
        MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64) => z.1.1) <$>
      (simulateQ (multiWireImpl (lWire C codec ℓ))
        ((simulateQ (lMultiWireRedOfIdsImpl C codec ℓ encT)
          (prependIdsSlot ids
            (bind (m := OracleComp (QSlotSpec Pt ℓ))
              (liftM (OracleSpec.query (spec := QSlotSpec Pt ℓ) (.inr (.inr (a, e))))) k))).run stS)).run wst =
      (fun z : (Bool × (ℕ → Option Salt32)) ×
          MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64) => z.1.1) <$>
        (simulateQ (multiWireImpl (lWire C codec ℓ))
          ((simulateQ (lMultiWireRedOfIdsImpl C codec ℓ encT)
            (prependIdsSlot ids (k none))).run stS)).run wst := by
  simp only [prependIdsSlot, simulateQ_bind, simulateQ_spec_query, simulateQ_query_eq,
    lMultiWireRedOfIdsImpl, hs, ne_eq, not_false_eq_true, ↓reduceIte, pure_bind]

omit [DecidableEq Pt] in
private theorem runMW_dec_none_slot (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → PublicKey) (ids : IdentityKey × IdentityKey) (a : AD Pt) (e : Ct)
    (k : Option (Plain ℓ) → OracleComp (QSlotSpec Pt ℓ) Bool)
    (stS : ℕ → Option Salt32)
    (wst : MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64))
    (hs : e.2 = a.2.2.salt) (hst : stS a.1 = none) :
    (fun z : (Bool × (ℕ → Option Salt32)) ×
        MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64) => z.1.1) <$>
      (simulateQ (multiWireImpl (lWire C codec ℓ))
        ((simulateQ (lMultiWireRedOfIdsImpl C codec ℓ encT)
          (prependIdsSlot ids
            (bind (m := OracleComp (QSlotSpec Pt ℓ))
              (liftM (OracleSpec.query (spec := QSlotSpec Pt ℓ) (.inr (.inr (a, e))))) k))).run stS)).run wst =
      (fun z : (Bool × (ℕ → Option Salt32)) ×
          MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64) => z.1.1) <$>
        (simulateQ (multiWireImpl (lWire C codec ℓ))
          ((simulateQ (lMultiWireRedOfIdsImpl C codec ℓ encT)
            (prependIdsSlot ids (k none))).run stS)).run wst := by
  simp only [prependIdsSlot, simulateQ_bind, simulateQ_spec_query, simulateQ_query_eq,
    StateT.run_bind, lMultiWireRedOfIdsImpl, hs, ne_eq, not_true_eq_false, ↓reduceIte,
    StateT.run_get, hst, StateT.run_pure, pure_bind]

omit [DecidableEq Pt] in
private theorem runMW_dec_ne_chal_salt (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → PublicKey) (ids : IdentityKey × IdentityKey) (a : AD Pt) (e : Ct)
    (k : Option (Plain ℓ) → OracleComp (QSlotSpec Pt ℓ) Bool)
    (stS : ℕ → Option Salt32)
    (wst : MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64))
    (s0 : Salt32) (hs : e.2 = a.2.2.salt) (hst : stS a.1 = some s0) (hne : a.2.2.salt ≠ s0) :
    (fun z : (Bool × (ℕ → Option Salt32)) ×
        MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64) => z.1.1) <$>
      (simulateQ (multiWireImpl (lWire C codec ℓ))
        ((simulateQ (lMultiWireRedOfIdsImpl C codec ℓ encT)
          (prependIdsSlot ids
            (bind (m := OracleComp (QSlotSpec Pt ℓ))
              (liftM (OracleSpec.query (spec := QSlotSpec Pt ℓ) (.inr (.inr (a, e))))) k))).run stS)).run wst =
      (fun z : (Bool × (ℕ → Option Salt32)) ×
          MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64) => z.1.1) <$>
        (simulateQ (multiWireImpl (lWire C codec ℓ))
          ((simulateQ (lMultiWireRedOfIdsImpl C codec ℓ encT)
            (prependIdsSlot ids (k none))).run stS)).run wst := by
  simp only [prependIdsSlot, simulateQ_bind, simulateQ_spec_query, simulateQ_query_eq,
    StateT.run_bind, lMultiWireRedOfIdsImpl, hs, ne_eq, not_true_eq_false, ↓reduceIte,
    StateT.run_get, hst, hne, not_false_eq_true, StateT.run_pure, pure_bind]

omit [DecidableEq Pt] in
private theorem runMW_dec_some_false (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → PublicKey) (ids : IdentityKey × IdentityKey) (a : AD Pt) (e : Ct)
    (k : Option (Plain ℓ) → OracleComp (QSlotSpec Pt ℓ) Bool)
    (stS : ℕ → Option Salt32)
    (wst : MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64))
    (s0 : Salt32) (k0 : DerivedMessageKeys)
    (chal : Option (SerializedIdentityKeys × (List (BitVec 8) × BitVec 64)))
    (hs : e.2 = a.2.2.salt) (hst : stS a.1 = some s0) (heq : a.2.2.salt = s0)
    (hb : wst.b = false) (hwslot : wst.slots a.1 = some (k0, chal)) :
    (fun z : (Bool × (ℕ → Option Salt32)) ×
        MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64) => z.1.1) <$>
      (simulateQ (multiWireImpl (lWire C codec ℓ))
        ((simulateQ (lMultiWireRedOfIdsImpl C codec ℓ encT)
          (prependIdsSlot ids
            (bind (m := OracleComp (QSlotSpec Pt ℓ))
              (liftM (OracleSpec.query (spec := QSlotSpec Pt ℓ) (.inr (.inr (a, e))))) k))).run stS)).run wst =
      (fun z : (Bool × (ℕ → Option Salt32)) ×
          MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64) => z.1.1) <$>
        (simulateQ (multiWireImpl (lWire C codec ℓ))
          ((simulateQ (lMultiWireRedOfIdsImpl C codec ℓ encT)
            (prependIdsSlot ids (k (if chal == some (lIdsPair ids a.2.1.1, e.1) then none
              else (lAeadK C codec ℓ encT (idsFn ids)).dec k0 ((a.1, a.2.1), a.2.2) e)))).run
            stS)).run wst := by
  simp only [prependIdsSlot, simulateQ_bind, simulateQ_spec_query, simulateQ_query_eq,
    StateT.run_bind, lMultiWireRedOfIdsImpl, hs, ne_eq, not_true_eq_false, ↓reduceIte,
    StateT.run_get, hst, heq, StateT.run_lift, StateT.run_pure, multiWireImpl,
    QueryImpl.add_apply_inr, multiWireDecrypt, multiWireSlotGet, hb, Bool.false_eq_true, hwslot,
    bind_assoc, pure_bind]
  by_cases hch : (chal == some (lIdsPair ids a.2.1.1, e.1)) = true
  · simp [hch]
  · simp only [hch]
    simp only [lAeadK, lIdsPair_eq_lIds]
    cases (lWire C codec ℓ).dec k0 (lIds (idsFn ids) a.2.1.1) e.1 with
    | none => rfl
    | some hm => rcases hm with ⟨h, m⟩; rfl

omit [DecidableEq Pt] in
private theorem runMW_dec_true (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → PublicKey) (ids : IdentityKey × IdentityKey) (a : AD Pt) (e : Ct)
    (k : Option (Plain ℓ) → OracleComp (QSlotSpec Pt ℓ) Bool)
    (stS : ℕ → Option Salt32)
    (wst : MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64))
    (hb : wst.b = true) :
    (fun z : (Bool × (ℕ → Option Salt32)) ×
        MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64) => z.1.1) <$>
      (simulateQ (multiWireImpl (lWire C codec ℓ))
        ((simulateQ (lMultiWireRedOfIdsImpl C codec ℓ encT)
          (prependIdsSlot ids
            (bind (m := OracleComp (QSlotSpec Pt ℓ))
              (liftM (OracleSpec.query (spec := QSlotSpec Pt ℓ) (.inr (.inr (a, e))))) k))).run stS)).run wst =
      (fun z : (Bool × (ℕ → Option Salt32)) ×
          MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64) => z.1.1) <$>
        (simulateQ (multiWireImpl (lWire C codec ℓ))
          ((simulateQ (lMultiWireRedOfIdsImpl C codec ℓ encT)
            (prependIdsSlot ids (k none))).run stS)).run wst := by
  by_cases hs : e.2 ≠ a.2.2.salt
  · exact runMW_dec_reject_salt C codec ℓ encT ids a e k stS wst hs
  · simp only [ne_eq, Decidable.not_not] at hs
    cases hst : stS a.1 with
    | none => exact runMW_dec_none_slot C codec ℓ encT ids a e k stS wst hs hst
    | some s0 =>
      by_cases hne : a.2.2.salt ≠ s0
      · exact runMW_dec_ne_chal_salt C codec ℓ encT ids a e k stS wst s0 hs hst hne
      · simp only [ne_eq, Decidable.not_not] at hne
        simp only [prependIdsSlot, simulateQ_bind, simulateQ_spec_query, simulateQ_query_eq,
          StateT.run_bind, lMultiWireRedOfIdsImpl, hs, ne_eq, not_true_eq_false, ↓reduceIte,
          StateT.run_get, hst, hne, StateT.run_lift, StateT.run_pure, multiWireImpl,
          QueryImpl.add_apply_inr, multiWireDecrypt, hb, bind_assoc, pure_bind]

/-- Per-slot synchronization invariant for the real branch (`b = false`). -/
private structure MultiRealSync (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → PublicKey) (ids : IdentityKey × IdentityKey) (epoch : ℕ)
    (stS : ℕ → Option Salt32)
    (wst : MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64))
    (sst : ℕ → SaltSlotSt Pt) : Prop where
  hb : wst.b = false
  hslot : ∀ i : ℕ,
    match stS i with
    | none => wst.slots i = none ∧ (sst i).chal = none ∧ (sst i).table = []
    | some s0 =>
      ∃ (a0 : AD Pt) (m0 : Plain ℓ) (k0 : DerivedMessageKeys),
        a0.1 = i ∧
        a0.2.2.salt = s0 ∧
        lCls a0 = epoch ∧
        1 ≤ a0.1 ∧ a0.1 ≤ 2 ^ 32 ∧
        a0.2.2.shortB = true ∧
        (sst i).table.lookup s0 = some k0 ∧
        wst.slots i = some (k0, some (lIdsPair ids a0.2.1.1,
          (lWire C codec ℓ).enc k0 (lIdsPair ids a0.2.1.1) (lHeader encT a0.1 a0.2.1 a0.2.2) m0)) ∧
        (sst i).chal = some (a0,
          ((lWire C codec ℓ).enc k0 (lIdsPair ids a0.2.1.1) (lHeader encT a0.1 a0.2.1 a0.2.2) m0,
            s0))

private theorem evalDist_multiWireBranch_false_aux (C : Crypto) (codec : SignalMessageProtoCodec)
    (ℓ : ℕ) (hℓ : ℓ + 16 < rustLenBound) (encT : Pt → PublicKey)
    (ids : IdentityKey × IdentityKey) (epoch : ℕ) (N : ℕ) (hN : N ≤ 2 ^ 32)
    (hinj : Function.Injective encT) (hdum : ∀ r, encT r ≠ dummyKey)
    (hrt : SignalRoundTripShort codec)
    (B : AEADScheme.OTCCAAdversary (AD Pt) (Plain ℓ) Ct) :
    ∀ (stS : ℕ → Option Salt32)
      (wst : MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64))
      (sst : ℕ → SaltSlotSt Pt),
      B.IsQueryBoundP (fun t => multiOffRange N t = true) 0 →
      B.IsQueryBoundP (fun t => AEADScheme.otQueryADOutsideClass lCls epoch t = true) 0 →
      B.IsQueryBoundP (fun t => AEADScheme.otEncBad (M := Plain ℓ) (C := Ct)
        (fun a : AD Pt => a.2.2.shortB) t = true) 0 →
      MultiRealSync C codec ℓ encT ids epoch stS wst sst →
      𝒟[(fun z : (Bool × (ℕ → Option Salt32)) ×
            MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64) => z.1.1) <$>
          (simulateQ (multiWireImpl (lWire C codec ℓ))
            ((simulateQ (lMultiWireRedOfIdsImpl C codec ℓ encT) (prependIdsSlot ids B)).run
              stS)).run wst] =
        𝒟[Prod.fst <$>
          (simulateQ (slotLift (slotSaltImplNF C codec ℓ encT (idsFn ids) false)) B).run sst] := by
  induction B using OracleComp.inductionOn with
  | pure a =>
    intro stS wst sst _ _ _ _
    simp [prependIdsSlot]
  | query_bind q k ih =>
    intro stS wst sst hoff hcls hshort hsync
    have ⟨hoff_q, hoff_k⟩ := isQueryBoundP_zero_query_bind q k hoff
    have ⟨hcls_q, hcls_k⟩ := isQueryBoundP_zero_query_bind q k hcls
    have ⟨hshort_q, hshort_k⟩ := isQueryBoundP_zero_query_bind q k hshort
    rcases q with n | ⟨a, m⟩ | ⟨a, e⟩
    · rw [runMW_inl]
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind, slotLift_inl,
        QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, StateT.run_monadLift, bind_assoc,
        pure_bind]
      exact evalDist_bind_congr _ _ _ fun u =>
        ih u stS wst sst (hoff_k u) (hcls_k u) (hshort_k u) hsync
    · have ha_32 : 1 ≤ a.1 ∧ a.1 ≤ 2 ^ 32 := by
        simp only [multiOffRange, Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hoff_q
        omega
      have ha_cls : lCls a = epoch := by simpa [AEADScheme.otQueryADOutsideClass] using hcls_q
      have ha_short : a.2.2.shortB = true := by simpa [AEADScheme.otEncBad] using hshort_q
      have hslot := hsync.hslot a.1
      cases hst : stS a.1 with
      | some s0 =>
        rw [hst] at hslot
        rcases hslot with ⟨_, _, _, _, _, _, _, _, _, _, _, hchal⟩
        have hcs : (sst a.1).chal.isSome = true := by simp [hchal]
        rw [runMW_enc_some C codec ℓ encT ids a m k stS wst (by simp [hst])]
        simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, slotLift_inr,
          slotLiftOtcca, slotSaltImplNF, StateT.run_mk, StateT.run_get, pure_bind, hcs, ↓reduceIte,
          StateT.run_pure, Function.update_eq_self]
        exact ih none stS wst sst (hoff_k none) (hcls_k none) (hshort_k none) hsync
      | none =>
        rw [hst] at hslot
        rcases hslot with ⟨hwslot, hchal, htab⟩
        have hcs : (sst a.1).chal.isSome = false := by simp [hchal]
        rw [runMW_enc_none_false C codec ℓ encT ids a m k stS wst (by simp [hst]) hsync.hb hwslot]
        simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind, slotLift_inr,
          slotLiftOtcca, slotSaltImplNF, slotKeyOf, StateT.run_mk, StateT.run_get, pure_bind, hcs,
          Bool.false_eq_true, ↓reduceIte, htab, List.lookup_nil, StateT.run_pure, bind_map_left,
          bind_assoc, lAeadK, lIdsPair_eq_lIds]
        refine evalDist_bind_congr ($ᵗ DerivedMessageKeys) _ _ fun k0 => ?_
        refine ih _ _ _ _ (hoff_k _) (hcls_k _) (hshort_k _) ⟨rfl, fun j => ?_⟩
        by_cases hj : j = a.1
        · subst hj
          simp only [↓reduceIte, Function.update_self, List.lookup_cons_self]
          exact ⟨a, m, k0, rfl, rfl, ha_cls, ha_32.1, ha_32.2, ha_short, rfl, rfl, rfl⟩
        · simp only [hj, ↓reduceIte, Function.update_of_ne hj]
          exact hsync.hslot j
    · have ha_32 : 1 ≤ a.1 ∧ a.1 ≤ 2 ^ 32 := by
        simp only [multiOffRange, Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hoff_q
        omega
      have ha_cls : lCls a = epoch := by simpa [AEADScheme.otQueryADOutsideClass] using hcls_q
      by_cases hs : e.2 ≠ a.2.2.salt
      · rw [runMW_dec_reject_salt C codec ℓ encT ids a e k stS wst hs]
        simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, slotLift_inr,
          slotLiftOtcca, slotSaltImplNF, hs, ne_eq, not_false_eq_true, ↓reduceIte, StateT.run_mk,
          StateT.run_pure, pure_bind, Function.update_eq_self]
        exact ih none stS wst sst (hoff_k none) (hcls_k none) (hshort_k none) hsync
      · simp only [ne_eq, Decidable.not_not] at hs
        have hslot := hsync.hslot a.1
        cases hst : stS a.1 with
        | none =>
          rw [hst] at hslot
          rcases hslot with ⟨_, hchal, _⟩
          have hics : isSlotChalSalt (sst a.1).chal a.2.2.salt = false := by
            simp [isSlotChalSalt, hchal]
          rw [runMW_dec_none_slot C codec ℓ encT ids a e k stS wst hs hst]
          simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, slotLift_inr,
            slotLiftOtcca, slotSaltImplNF, hs, ne_eq, not_true_eq_false, ↓reduceIte, StateT.run_mk,
            StateT.run_get, pure_bind, hics, Bool.not_false, Bool.false_or, Bool.true_or,
            StateT.run_pure, Function.update_eq_self]
          exact ih none stS wst sst (hoff_k none) (hcls_k none) (hshort_k none) hsync
        | some s0 =>
          rw [hst] at hslot
          rcases hslot with ⟨a0, m0, k0, _, hs0, hcls0, ha0_lo, ha0_hi, hshort0, hlk0, hwslot, hchal⟩
          by_cases hne_salt : a.2.2.salt ≠ s0
          · have hics : isSlotChalSalt (sst a.1).chal a.2.2.salt = false := by
              simp [isSlotChalSalt, hchal, hs0, beq_eq_false_iff_ne.mpr hne_salt]
            rw [runMW_dec_ne_chal_salt C codec ℓ encT ids a e k stS wst s0 hs hst hne_salt]
            simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, slotLift_inr,
              slotLiftOtcca, slotSaltImplNF, hs, ne_eq, not_true_eq_false, ↓reduceIte,
              StateT.run_mk, StateT.run_get, pure_bind, hics, Bool.not_false, Bool.false_or,
              Bool.true_or, StateT.run_pure, Function.update_eq_self]
            exact ih none stS wst sst (hoff_k none) (hcls_k none) (hshort_k none) hsync
          · simp only [ne_eq, Decidable.not_not] at hne_salt
            have hics : isSlotChalSalt (sst a.1).chal a.2.2.salt = true := by
              simp [isSlotChalSalt, hchal, hs0, hne_salt]
            have hlk_salt : (sst a.1).table.lookup a.2.2.salt = some k0 := by
              rw [hne_salt, hlk0]
            have hepoch_eq : a.2.1.1 = a0.2.1.1 := ha_cls.trans hcls0.symm
            have hids_eq : lIdsPair ids a.2.1.1 = lIdsPair ids a0.2.1.1 := by rw [hepoch_eq]
            rw [runMW_dec_some_false C codec ℓ encT ids a e k stS wst s0 k0 _ hs hst hne_salt
              hsync.hb hwslot]
            by_cases he1 : e.1 =
                (lWire C codec ℓ).enc k0 (lIdsPair ids a0.2.1.1) (lHeader encT a0.1 a0.2.1 a0.2.2) m0
            · have hwc_true : (some (lIdsPair ids a0.2.1.1,
                  (lWire C codec ℓ).enc k0 (lIdsPair ids a0.2.1.1) (lHeader encT a0.1 a0.2.1 a0.2.2) m0) ==
                  some (lIdsPair ids a.2.1.1, e.1)) = true := by
                simp [hids_eq, he1]
              by_cases ha : a = a0
              · have he_eq : e =
                    ((lWire C codec ℓ).enc k0 (lIdsPair ids a0.2.1.1)
                      (lHeader encT a0.1 a0.2.1 a0.2.2) m0, s0) :=
                  Prod.ext he1 (hs.trans hne_salt)
                have hchal_true : ((sst a.1).chal == some (a, e)) = true := by
                  rw [hchal, ha, he_eq]; simp
                simp only [hwc_true, ↓reduceIte, simulateQ_bind, simulateQ_spec_query,
                  StateT.run_bind, slotLift_inr, slotLiftOtcca, slotSaltImplNF, hs, ne_eq,
                  not_true_eq_false, StateT.run_mk, StateT.run_get, pure_bind, hics, Bool.not_true,
                  Bool.false_or, hchal_true, StateT.run_pure, Function.update_eq_self]
                exact ih none stS wst sst (hoff_k none) (hcls_k none) (hshort_k none) hsync
              · have hchal_false : ((sst a.1).chal == some (a, e)) = false := by
                  rw [hchal]
                  simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq, Prod.mk.injEq, not_and]
                  intro ha_eq _
                  exact ha ha_eq.symm
                have hdec_none : (lAeadK C codec ℓ encT (idsFn ids)).dec k0 ((a.1, a.2.1), a.2.2) e =
                    none := by
                  have hparse_ex : ∃ body, (signalWireCodec codec).parse e.1.1 =
                      some (lHeader encT a0.1 a0.2.1 a0.2.2, body) := by
                    rw [he1]
                    exact ⟨_, hrt (lHeader encT a0.1 a0.2.1 a0.2.2) _
                      (short_lHeader hℓ encT a0.1 a0.2.1 hshort0 _ (length_cbcBody _))⟩
                  rcases hparse_ex with ⟨body, hparse⟩
                  have hne_hdr : lHeader encT a0.1 a0.2.1 a0.2.2 ≠
                      lHeader encT a.1 a.2.1 a.2.2 := by
                    intro hhdr
                    exact ha (lHeader_inj hinj hdum hepoch_eq (hne_salt.trans hs0.symm)
                      ha_32 ⟨ha0_lo, ha0_hi⟩ hhdr.symm)
                  exact lAeadK_dec_eq_none_of_parse C codec ℓ encT (idsFn ids) k0 a e _ body hparse
                    hne_hdr
                simp only [hwc_true, ↓reduceIte, simulateQ_bind, simulateQ_spec_query,
                  StateT.run_bind, slotLift_inr, slotLiftOtcca, slotSaltImplNF, slotKeyOf,
                  hs, ne_eq, not_true_eq_false, StateT.run_mk, StateT.run_get, pure_bind, hics,
                  Bool.not_true, Bool.false_or, hchal_false, Bool.false_eq_true, hlk_salt,
                  hdec_none, StateT.run_pure, Function.update_eq_self]
                exact ih none stS wst sst (hoff_k none) (hcls_k none) (hshort_k none) hsync
            · have hwc_false : (some (lIdsPair ids a0.2.1.1,
                  (lWire C codec ℓ).enc k0 (lIdsPair ids a0.2.1.1) (lHeader encT a0.1 a0.2.1 a0.2.2) m0) ==
                  some (lIdsPair ids a.2.1.1, e.1)) = false := by
                rw [hids_eq]
                simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq, Prod.mk.injEq, not_and]
                intro _ he_eq
                exact he1 he_eq.symm
              have hchal_false : ((sst a.1).chal == some (a, e)) = false := by
                rw [hchal]
                simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq, Prod.mk.injEq, not_and]
                intro _ he_eq
                exact he1 (congrArg Prod.fst he_eq).symm
              simp only [hwc_false, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
                simulateQ_spec_query, StateT.run_bind, slotLift_inr, slotLiftOtcca,
                slotSaltImplNF, slotKeyOf, hs, ne_eq, not_true_eq_false, StateT.run_mk,
                StateT.run_get, pure_bind, hics, Bool.not_true, Bool.false_or, hchal_false,
                hlk_salt, StateT.run_pure, Function.update_eq_self]
              exact ih _ stS wst sst (hoff_k _) (hcls_k _) (hshort_k _) hsync

/-- Real-branch (`b = false`) equivalence between `multiWireBranch` and `slotLift (slotSaltImplNF false)`. -/
theorem evalDist_multiWireBranch_false (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (hℓ : ℓ + 16 < rustLenBound) (encT : Pt → PublicKey) (ids : IdentityKey × IdentityKey)
    (N : ℕ) (hN : N ≤ 2 ^ 32)
    (hinj : Function.Injective encT) (hdum : ∀ r, encT r ≠ dummyKey)
    (hrt : SignalRoundTripShort codec)
    (B : AEADScheme.OTCCAAdversary (AD Pt) (Plain ℓ) Ct)
    (hoff : B.IsQueryBoundP (fun t => multiOffRange N t = true) 0)
    (hcls : AEADScheme.OTAllQueriesInOneADClass lCls B)
    (hshort : AEADScheme.OTEncADsOk (fun a : AD Pt => a.2.2.shortB) B) :
    𝒟[(lWire C codec ℓ).multiWireBranch false
        (lMultiWireRedOfIds C codec ℓ encT (prependIdsSlot ids B))] =
      𝒟[Prod.fst <$>
        (simulateQ (slotLift (slotSaltImplNF C codec ℓ encT (idsFn ids) false)) B).run
          (fun _ => {})] := by
  rcases hcls with ⟨epoch, hcls_epoch⟩
  rw [lMultiWireRedOfIds_prependIdsSlot_branch]
  exact evalDist_multiWireBranch_false_aux C codec ℓ hℓ encT ids epoch N hN hinj hdum hrt B
    (fun _ => none) { b := false } (fun _ => {}) hoff hcls_epoch hshort
    ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩

/-- Per-slot synchronization invariant for the ideal branch (`b = true`). -/
private structure MultiIdealSync
    (stS : ℕ → Option Salt32)
    (wst : MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64))
    (sst : ℕ → SaltSlotSt Pt) : Prop where
  hb : wst.b = true
  hslot : ∀ i : ℕ,
    (stS i).isSome = (sst i).chal.isSome ∧ ((stS i).isSome = false → wst.slots i = none)

private theorem evalDist_multiWireBranch_true_aux (C : Crypto) (codec : SignalMessageProtoCodec)
    (ℓ : ℕ) (encT : Pt → PublicKey) (ids : IdentityKey × IdentityKey)
    (B : AEADScheme.OTCCAAdversary (AD Pt) (Plain ℓ) Ct) :
    ∀ (stS : ℕ → Option Salt32)
      (wst : MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64))
      (sst : ℕ → SaltSlotSt Pt),
      MultiIdealSync stS wst sst →
      𝒟[(fun z : (Bool × (ℕ → Option Salt32)) ×
            MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64) => z.1.1) <$>
          (simulateQ (multiWireImpl (lWire C codec ℓ))
            ((simulateQ (lMultiWireRedOfIdsImpl C codec ℓ encT) (prependIdsSlot ids B)).run
              stS)).run wst] =
        𝒟[Prod.fst <$>
          (simulateQ (slotLift (slotSaltImpl C codec ℓ encT (idsFn ids) true)) B).run sst] := by
  induction B using OracleComp.inductionOn with
  | pure a =>
    intro stS wst sst _
    simp [prependIdsSlot]
  | query_bind q k ih =>
    intro stS wst sst hsync
    rcases q with n | ⟨a, m⟩ | ⟨a, e⟩
    · rw [runMW_inl]
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind, slotLift_inl,
        QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, StateT.run_monadLift, bind_assoc,
        pure_bind]
      exact evalDist_bind_congr _ _ _ fun u => ih u stS wst sst hsync
    · obtain ⟨hdom, hw_none⟩ := hsync.hslot a.1
      by_cases hs : (stS a.1).isSome = true
      · have hcs : (sst a.1).chal.isSome = true := hdom.symm.trans hs
        rw [runMW_enc_some C codec ℓ encT ids a m k stS wst hs]
        simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, slotLift_inr,
          slotLiftOtcca, slotSaltImpl, StateT.run_mk, StateT.run_get, pure_bind, hcs, ↓reduceIte,
          StateT.run_pure, Function.update_eq_self]
        exact ih none stS wst sst hsync
      · have hsf : (stS a.1).isSome = false := Bool.eq_false_iff.mpr hs
        have hcsf : (sst a.1).chal.isSome = false := hdom.symm.trans hsf
        have hwn : wst.slots a.1 = none := hw_none hsf
        have hstep : ∀ (k0 : DerivedMessageKeys) (s' : SaltSlotSt Pt),
            𝒟[(lWire C codec ℓ).idealEnc (lHeader encT a.1 a.2.1 a.2.2) >>= fun w =>
              (fun z : (Bool × (ℕ → Option Salt32)) ×
                  MultiWireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64) => z.1.1) <$>
                (simulateQ (multiWireImpl (lWire C codec ℓ))
                  ((simulateQ (lMultiWireRedOfIdsImpl C codec ℓ encT)
                    (prependIdsSlot ids (k (some (w, a.2.2.salt))))).run
                    (fun j => if j = a.1 then some a.2.2.salt else stS j))).run
                  { b := true,
                    slots := fun j =>
                      if j = a.1 then some (k0, some (lIdsPair ids a.2.1.1, w))
                      else if j = a.1 then some (k0, none) else wst.slots j }] =
            𝒟[lIdeal C codec ℓ encT a >>= fun e =>
              Prod.fst <$>
                (simulateQ (slotLift (slotSaltImpl C codec ℓ encT (idsFn ids) true))
                  (k (some e))).run
                  (Function.update sst a.1 { s' with chal := some (a, e) })] := by
          intro k0 s'
          unfold lIdeal
          simp only [bind_assoc, pure_bind]
          refine evalDist_bind_congr _ _ _ fun w => ih (some (w, a.2.2.salt)) _ _ _ ⟨rfl, fun j => ?_⟩
          by_cases hj : j = a.1
          · subst hj; simp
          · simp only [hj, ↓reduceIte, Function.update_of_ne hj]
            exact hsync.hslot j
        rw [runMW_enc_none_true C codec ℓ encT ids a m k stS wst hsf hsync.hb hwn]
        simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind, slotLift_inr,
          slotLiftOtcca, slotSaltImpl, slotKeyOf, StateT.run_mk, StateT.run_get, pure_bind, hcsf,
          Bool.false_eq_true, ↓reduceIte, StateT.run_lift, StateT.run_modify, StateT.run_pure,
          bind_assoc]
        cases hlk : (sst a.1).table.lookup a.2.2.salt with
        | some mk =>
          simp only [pure_bind]
          exact (evalDist_bind_congr ($ᵗ DerivedMessageKeys) _
            (fun _ => lIdeal C codec ℓ encT a >>= fun e =>
              Prod.fst <$>
                (simulateQ (slotLift (slotSaltImpl C codec ℓ encT (idsFn ids) true))
                  (k (some e))).run
                  (Function.update sst a.1 { sst a.1 with chal := some (a, e) }))
            fun k0 => hstep k0 (sst a.1)).trans
            (OracleComp.evalDist_bind_const _ _)
        | none =>
          simp only [bind_map_left]
          refine evalDist_bind_congr ($ᵗ DerivedMessageKeys) _ _ fun k0 =>
            hstep k0 { sst a.1 with table := (a.2.2.salt, k0) :: (sst a.1).table }
    · rw [runMW_dec_true C codec ℓ encT ids a e k stS wst hsync.hb]
      have hR :
          Prod.fst <$>
            (simulateQ (slotLift (slotSaltImpl C codec ℓ encT (idsFn ids) true))
              (bind (m := OracleComp (QSlotSpec Pt ℓ))
                (liftM (OracleSpec.query (spec := QSlotSpec Pt ℓ) (.inr (.inr (a, e))))) k)).run sst =
          Prod.fst <$>
            (simulateQ (slotLift (slotSaltImpl C codec ℓ encT (idsFn ids) true)) (k none)).run
              sst := by
        simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, slotLift_inr,
          slotLiftOtcca, slotSaltImpl, StateT.run_mk]
        by_cases hs : e.2 ≠ a.2.2.salt
        · simp [hs]
        · simp [hs]
      rw [hR]
      exact ih none stS wst sst hsync

/-- Ideal-branch (`b = true`) equivalence between `multiWireBranch` and `multiOtBranch true`. -/
theorem evalDist_multiWireBranch_true (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → PublicKey) (ids : IdentityKey × IdentityKey) (N : ℕ)
    (B : AEADScheme.OTCCAAdversary (AD Pt) (Plain ℓ) Ct) :
    𝒟[(lWire C codec ℓ).multiWireBranch true
        (lMultiWireRedOfIds C codec ℓ encT (prependIdsSlot ids B))] =
      𝒟[multiOtBranch (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT (idsFn ids)) true N B] := by
  rw [evalDist_multiOtBranch_true_eq_slotLift_slotSaltImpl_true,
    lMultiWireRedOfIds_prependIdsSlot_branch]
  exact evalDist_multiWireBranch_true_aux C codec ℓ encT ids B (fun _ => none) { b := true }
    (fun _ => {}) ⟨rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩

/-- **Multi-instance wire OT-CCA hop on mixtures (`wire_mix_multi`):**
replaces the `N`-term per-slot `wire_mix` sum with a **single** `multiWireOtccaAdvantage` call on
`lMultiWireRedOfIds C codec ℓ encT ((liftM oa) >>= fun o => prependIdsSlot (ida o, idb o) (B o))`. -/
theorem wire_mix_multi {α : Type} (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → PublicKey) (oa : ProbComp α)
    (ida idb : α → IdentityKey)
    (B : α → AEADScheme.OTCCAAdversary (AD Pt) (Plain ℓ) Ct)
    (hrt : SignalRoundTripShort codec) (hℓ : ℓ + 16 < rustLenBound)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey) {N : ℕ} (hN : N ≤ 2 ^ 32)
    (hoff : ∀ o, (B o).IsQueryBoundP (fun t => multiOffRange N t = true) 0)
    (hcls : ∀ o, AEADScheme.OTAllQueriesInOneADClass lCls (B o))
    (hshort : ∀ o, AEADScheme.OTEncADsOk (fun a : AD Pt => a.2.2.shortB) (B o)) :
    𝒟[oa >>= fun o => Prod.fst <$> (simulateQ (slotLift (slotSaltImplNF C codec ℓ encT
        (idsFn (ida o, idb o)) false)) (B o)).run (fun _ => {})].boolDist
      𝒟[oa >>= fun o => multiOtBranch (lIdeal C codec ℓ encT)
        (lAeadR C codec ℓ encT (idsFn (ida o, idb o))) true N (B o)] ≤
      (lWire C codec ℓ).multiWireOtccaAdvantage
        (lMultiWireRedOfIds C codec ℓ encT
          ((liftM oa : OracleComp (unifSpec + MultiSlotIdsSpec Pt ℓ) α) >>=
            fun o => prependIdsSlot (ida o, idb o) (B o))) := by
  rw [lMultiWireRedOfIds_bind_liftM, multiWireOtccaAdvantage_eq_boolDist,
    multiWireBranch_avg, multiWireBranch_avg, Measure.boolDist_comm]
  refine le_of_eq (congrArg₂ Measure.boolDist ?_ ?_)
  · exact evalDist_bind_congr oa _ _ fun o =>
      (evalDist_multiWireBranch_true C codec ℓ encT (ida o, idb o) N (B o)).symm
  · exact evalDist_bind_congr oa _ _ fun o =>
      (evalDist_multiWireBranch_false C codec ℓ hℓ encT (ida o, idb o) N hN hinj hdum hrt (B o)
        (hoff o) (hcls o) (hshort o)).symm

end Sync

end Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.MultiWireHop
