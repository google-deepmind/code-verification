/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.Pqxdh.Defs
public import Computational.Proofs.Hndl.Pqxdh.SamplingBase
public import Computational.Proofs.Hndl.Pqxdh.HybridsDefs
import Computational.Proofs.GameHop.Rnd

/-!
# Shared primitive-oracle simulation helpers for standard-model HNDL reductions

**Checked by Lean.** Provides reusable `OracleComp (PrimBaseSpec + C)` building blocks shared by
the `KemIndCca` (`Hop2KemCca.lean`) and `HkdfPrf` (`Hop3HkdfPrf.lean`) standard-model HNDL
reductions:

1. `IsPrimRightBounded`, `SimPure`, and `SimProb` abstractions proving primitive/challenger query
   bounds and both stateless (`ProbComp`) and stateful (`StateT τ ProbComp`) simulations once.
2. `StateLenInv` tracking exact `Setup`-bounded lengths of all game-state lists so list-capped
   primitive-oracle scans have unconditional query bounds while matching the uncapped game
   identically on reachable states.
3. Primitive-oracle lifts of `findHonestPrincipal`, `resolveSigPk`, `isHonestUncorruptedPeer`,
   `koskBundleOk`, `koskSenderOk`, `checkBundleProvenance`, `keyIndPartner`,
   `keyIndPartnerRandKey?`, `recordKeyIndResp`, `acceptKeysPreChecks`, and `allTestedCleanHndl`
   (using precomputed `pow8` projections for `O(N_sess_tot)` complexity).
4. Fuel-bounded adversary runner `runWithFuel` with exact query-bound and stateful/stateless
   simulation soundness theorems.
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.Hndl.Pqxdh.PrimSimBase

open OracleComp OracleSpec
open Computational.Proofs.GameHop.Rnd (evalDistEq_bind_right_of_mem_support)
open SignalPqxdh (Bytes DRKey Primitives Setup SessionId PreKeyBundleInput HandshakeHdr
  AcceptKeysInput PrincipalEntry SpkBundleEntry OpkEntry KeyIndState KeyIndInitiatorEntry
  KeyIndRespEntry KeyIndQuery KeyIndResponse keyIndSpec pqxdhKeyIndImpl pqxdhKeyIndImpl1KeyReal
  recordKeyIndResp keyIndPartner keyIndPartnerRandKey? isKeyIndSessionTestable
  isKeyIndInitStillFresh isKeyIndRespStillFresh keyIndInitCorruptionClause
  findHonestPrincipal resolveSigPk isHonestUncorruptedPeer checkBundleProvenance
  isGameIdKey isGameSpk isGameOpk isAdvRegistered koskBundleOk koskSenderOk registerAdvKey
  sampleScalar32 sampleRandom64 sampleCoins32 sampleBytes32 sampleDRKey96 sampleKemKeyGen
  encodeEC encodeKEM kyberCtLen PrimQuery primSpec primImpl PrimBaseSpec isPrimQuery
  primBaseImpl isGameQuery QueryBudget)
open Computational.Proofs.Hndl.Pqxdh.Defs (allTestedCleanHndl spkFlatIdx spkFlatIdx_inj
  sendOpkFlatIdx sendNoOpkFlatIdx sendSlotIdx sendSlotIdx_inj pairFlatIdx)
open Computational.Proofs.Hndl.Pqxdh.SamplingBase (embedUnifTo primChalQ chalQ
  simulateQ_embedUnifTo simulateQ_embedUnifTo_stateT
  isQueryBoundP_embedUnifTo_right isQueryBoundP_embedUnifTo_prim
  isQueryBoundP_primChalQ_right isQueryBoundP_primChalQ_prim
  isQueryBoundP_chalQ_right isQueryBoundP_chalQ_prim sampleFinVec)
open Computational.Proofs.Hndl.Pqxdh.HybridsDefs (HndlTables kemEncAt kemCtAt
  hasPkCollision hasEkCollision hasCtCollision badHndlTable acceptKeysPreChecks)

/-! ## 1. Unified query bounds and pure/probabilistic simulation predicates -/

/-- Pure evaluation of `PrimQuery` under `P`. -/
@[expose] def evalPrim (P : Primitives) : (q : PrimQuery) → primSpec.Range q
  | .x25519 sk pk          => P.x25519 sk pk
  | .x25519Base sk         => P.x25519Base sk
  | .isCanonical pk        => P.isCanonical pk
  | .pow8 pk               => P.pow8 pk
  | .sigPkGen sk           => P.sigPkGen sk
  | .sigSign sk m r        => P.sigSign sk m r
  | .sigVerify pk m sg     => P.sigVerify pk m sg
  | .kemKeyGen seed        => P.kemKeyGen seed
  | .kemEncaps pk r        => P.kemEncaps pk r
  | .kemDecaps sk ct       => P.kemDecaps sk ct
  | .hkdfDerive96 ikm      => P.hkdfDerive96 ikm
  | .rootCreateChain rk dh => P.rootCreateChain rk dh
  | .chainKdfSeed ck       => P.chainKdfSeed ck
  | .chainKdfNext ck       => P.chainKdfNext ck
  | .spqrInitSend p r      => P.spqrInitSend p r
  | .spqrInitRecv p m      => P.spqrInitRecv p m
  | .deriveMsgKeys m s     => P.deriveMsgKeys m s
  | .aeadEnc mk ad pt      => P.aeadEnc mk ad pt
  | .aeadDec mk ad ct      => P.aeadDec mk ad ct

theorem primImpl_eq_pure_evalPrim (P : Primitives) (q : PrimQuery) :
    primImpl P q = pure (evalPrim P q) := by
  cases q <;> rfl

/-- Joint bound on primitive queries (`isPrimQuery`) and right-hand challenger queries (`isRight`)
for any computation over `PrimBaseSpec + C`. -/
@[expose] def IsPrimRightBounded {ι : Type} {C : OracleSpec.{0, 0} ι} {α : Type}
    (c : OracleComp (PrimBaseSpec + C) α) (p r : ℕ) : Prop :=
  c.IsQueryBoundP (fun q => isPrimQuery q = true) p ∧
  c.IsQueryBoundP (fun q => q.isRight = true) r

theorem IsPrimRightBounded.mono {ι : Type} {C : OracleSpec.{0, 0} ι} {α : Type}
    {c : OracleComp (PrimBaseSpec + C) α} {p₁ p₂ r₁ r₂ : ℕ}
    (h : IsPrimRightBounded c p₁ r₁) (hp : p₁ ≤ p₂) (hr : r₁ ≤ r₂) :
    IsPrimRightBounded c p₂ r₂ :=
  ⟨h.1.mono hp, h.2.mono hr⟩

theorem IsPrimRightBounded.pure {ι : Type} {C : OracleSpec.{0, 0} ι} {α : Type} (a : α) :
    IsPrimRightBounded (C := C) (pure a) 0 0 :=
  ⟨isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _⟩

theorem IsPrimRightBounded.embedUnif {ι : Type} {C : OracleSpec.{0, 0} ι} {α : Type}
    (mx : ProbComp α) :
    IsPrimRightBounded (embedUnifTo (C := C) mx) 0 0 :=
  ⟨isQueryBoundP_embedUnifTo_prim mx, isQueryBoundP_embedUnifTo_right mx⟩

theorem IsPrimRightBounded.primQ {ι : Type} {C : OracleSpec.{0, 0} ι} (q : PrimQuery) :
    IsPrimRightBounded (primChalQ (C := C) q) 1 0 :=
  ⟨isQueryBoundP_primChalQ_prim q, isQueryBoundP_primChalQ_right q⟩

theorem IsPrimRightBounded.chalQ {ι : Type} {C : OracleSpec.{0, 0} ι} (q : ι) :
    IsPrimRightBounded (chalQ (C := C) q) 0 1 :=
  ⟨isQueryBoundP_chalQ_prim q, isQueryBoundP_chalQ_right q⟩

theorem IsPrimRightBounded.bind {ι : Type} {C : OracleSpec.{0, 0} ι} {α β : Type}
    {c : OracleComp (PrimBaseSpec + C) α} {k : α → OracleComp (PrimBaseSpec + C) β}
    {p₁ p₂ r₁ r₂ : ℕ}
    (hc : IsPrimRightBounded c p₁ r₁) (hk : ∀ a, IsPrimRightBounded (k a) p₂ r₂) :
    IsPrimRightBounded (c >>= k) (p₁ + p₂) (r₁ + r₂) :=
  ⟨isQueryBoundP_bind hc.1 (fun a _ => (hk a).1), isQueryBoundP_bind hc.2 (fun a _ => (hk a).2)⟩

theorem IsPrimRightBounded.ite {ι : Type} {C : OracleSpec.{0, 0} ι} {α : Type}
    (b : Bool) {c₁ c₂ : OracleComp (PrimBaseSpec + C) α} {p r : ℕ}
    (h₁ : b = true → IsPrimRightBounded c₁ p r)
    (h₂ : b = false → IsPrimRightBounded c₂ p r) :
    IsPrimRightBounded (if b then c₁ else c₂) p r := by
  cases b
  · simpa using h₂ rfl
  · simpa using h₁ rfl

/-- Deterministic simulation of a challenger-free primitive computation into both stateless
`ProbComp` and stateful `StateT τ ProbComp` challengers. -/
@[expose] def SimPure {ι : Type} {C : OracleSpec.{0, 0} ι} {α : Type}
    (P : Primitives) (c : OracleComp (PrimBaseSpec + C) α) (v : α) : Prop :=
  (∀ cImpl : QueryImpl C ProbComp, simulateQ (primBaseImpl P + cImpl) c = pure v) ∧
  (∀ (τ : Type) (cImpl : QueryImpl C (StateT τ ProbComp)) (t : τ),
    (simulateQ ((primBaseImpl P).liftTarget (StateT τ ProbComp) + cImpl) c).run t = pure (v, t))

/-- Probabilistic simulation of a challenger-free computation into both stateless `ProbComp` and
stateful `StateT τ ProbComp` challengers. -/
@[expose] def SimProb {ι : Type} {C : OracleSpec.{0, 0} ι} {α : Type}
    (P : Primitives) (c : OracleComp (PrimBaseSpec + C) α) (mx : ProbComp α) : Prop :=
  (∀ cImpl : QueryImpl C ProbComp, simulateQ (primBaseImpl P + cImpl) c = mx) ∧
  (∀ (τ : Type) (cImpl : QueryImpl C (StateT τ ProbComp)) (t : τ),
    (simulateQ ((primBaseImpl P).liftTarget (StateT τ ProbComp) + cImpl) c).run t =
      (mx >>= fun a => pure (a, t)))

theorem SimPure.toSimProb {ι : Type} {C : OracleSpec.{0, 0} ι} {α : Type}
    {P : Primitives} {c : OracleComp (PrimBaseSpec + C) α} {v : α}
    (h : SimPure P c v) : SimProb P c (pure v) :=
  ⟨h.1, fun τ cImpl t => by rw [h.2 τ cImpl t, pure_bind]⟩

theorem SimPure.pure {ι : Type} {C : OracleSpec.{0, 0} ι} {α : Type} (P : Primitives) (v : α) :
    SimPure (C := C) P (pure v) v :=
  ⟨fun _ => by simp, fun _ _ _ => by simp⟩

theorem SimPure.primQ {ι : Type} {C : OracleSpec.{0, 0} ι} (P : Primitives) (q : PrimQuery) :
    SimPure (C := C) P (primChalQ q) (evalPrim P q) := by
  constructor
  · intro cImpl
    unfold primChalQ
    simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    exact primImpl_eq_pure_evalPrim P q
  · intro τ cImpl t
    unfold primChalQ
    simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    change (((primBaseImpl P).liftTarget (StateT τ ProbComp) (.inr q))).run t =
      Pure.pure (evalPrim P q, t)
    simp only [QueryImpl.liftTarget_apply, primBaseImpl, QueryImpl.add_apply_inr,
      primImpl_eq_pure_evalPrim, StateT.run_monadLift, monadLift_self, pure_bind]

theorem SimPure.bind {ι : Type} {C : OracleSpec.{0, 0} ι} {α β : Type}
    {P : Primitives} {c : OracleComp (PrimBaseSpec + C) α}
    {k : α → OracleComp (PrimBaseSpec + C) β} {v : α} {w : β}
    (hc : SimPure P c v) (hk : SimPure P (k v) w) :
    SimPure P (c >>= k) w := by
  constructor
  · intro cImpl
    rw [simulateQ_bind, hc.1 cImpl, pure_bind, hk.1 cImpl]
  · intro τ cImpl t
    rw [simulateQ_bind, StateT.run_bind, hc.2 τ cImpl t, pure_bind, hk.2 τ cImpl t]

theorem SimProb.pure {ι : Type} {C : OracleSpec.{0, 0} ι} {α : Type} (P : Primitives) (v : α) :
    SimProb (C := C) P (Pure.pure v) (Pure.pure v) :=
  (SimPure.pure P v).toSimProb

theorem SimProb.embedUnif {ι : Type} {C : OracleSpec.{0, 0} ι} {α : Type}
    (P : Primitives) (mx : ProbComp α) :
    SimProb (C := C) P (embedUnifTo mx) mx :=
  ⟨fun cImpl => simulateQ_embedUnifTo P cImpl mx,
   fun _ cImpl t => simulateQ_embedUnifTo_stateT P cImpl mx t⟩

theorem SimProb.bind {ι : Type} {C : OracleSpec.{0, 0} ι} {α β : Type}
    {P : Primitives} {c : OracleComp (PrimBaseSpec + C) α}
    {k : α → OracleComp (PrimBaseSpec + C) β}
    {mx : ProbComp α} {ky : α → ProbComp β}
    (hc : SimProb P c mx) (hk : ∀ a, SimProb P (k a) (ky a)) :
    SimProb P (c >>= k) (mx >>= ky) := by
  constructor
  · intro cImpl
    rw [simulateQ_bind, hc.1 cImpl]
    exact bind_congr fun a => (hk a).1 cImpl
  · intro τ cImpl t
    rw [simulateQ_bind, StateT.run_bind, hc.2 τ cImpl t, bind_assoc, bind_assoc]
    congr 1
    funext a
    exact (pure_bind (a, t) _).trans ((hk a).2 τ cImpl t)

theorem SimProb.bind_pure {ι : Type} {C : OracleSpec.{0, 0} ι} {α β : Type}
    {P : Primitives} {c : OracleComp (PrimBaseSpec + C) α}
    {k : α → OracleComp (PrimBaseSpec + C) β} {v : α} {my : ProbComp β}
    (hc : SimPure P c v) (hk : SimProb P (k v) my) :
    SimProb P (c >>= k) my := by
  constructor
  · intro cImpl
    rw [simulateQ_bind, hc.1 cImpl, pure_bind, hk.1 cImpl]
  · intro τ cImpl t
    rw [simulateQ_bind, StateT.run_bind, hc.2 τ cImpl t, pure_bind, hk.2 τ cImpl t]

theorem simulateQ_chalQ {ι : Type} {C : OracleSpec.{0, 0} ι} (P : Primitives)
    (cImpl : QueryImpl C ProbComp) (q : ι) :
    simulateQ (primBaseImpl P + cImpl) (chalQ q) = cImpl q := by
  unfold chalQ
  simp [simulateQ_query]

theorem simulateQ_chalQ_stateT {ι : Type} {C : OracleSpec.{0, 0} ι} {τ : Type} (P : Primitives)
    (cImpl : QueryImpl C (StateT τ ProbComp)) (q : ι) (t : τ) :
    (simulateQ ((primBaseImpl P).liftTarget (StateT τ ProbComp) + cImpl) (chalQ q)).run t =
      (cImpl q).run t := by
  unfold chalQ
  simp [simulateQ_query]

/-! ## 2. Generic finite-vector and list primitive combinators -/

/-- Evaluates `f : Fin n → OracleComp (PrimBaseSpec + C) α` across all indices `0 .. n-1`,
returning a total function `Fin n → α`. -/
@[expose] def mapFinPrim {ι : Type} {C : OracleSpec.{0, 0} ι} {α : Type} :
    (n : ℕ) → (Fin n → OracleComp (PrimBaseSpec + C) α) →
      OracleComp (PrimBaseSpec + C) (Fin n → α)
  | 0, _     => pure Fin.elim0
  | n + 1, f =>
    f ⟨0, Nat.zero_lt_succ n⟩ >>= fun x =>
    mapFinPrim n (fun i => f i.succ) >>= fun g =>
    pure (Fin.cases x g)

theorem mapFinPrim_bounded {ι : Type} {C : OracleSpec.{0, 0} ι} {α : Type}
    (n : ℕ) (f : Fin n → OracleComp (PrimBaseSpec + C) α) (p r : ℕ)
    (hf : ∀ i, IsPrimRightBounded (f i) p r) :
    IsPrimRightBounded (mapFinPrim n f) (n * p) (n * r) := by
  induction n with
  | zero =>
    simpa [mapFinPrim] using IsPrimRightBounded.pure (C := C) Fin.elim0
  | succ n ih =>
    dsimp only [mapFinPrim]
    have hrest := ih (fun i => f i.succ) (fun i => hf i.succ)
    refine ((hf ⟨0, Nat.zero_lt_succ n⟩).bind fun x =>
      hrest.bind fun g =>
        IsPrimRightBounded.pure (α := Fin (n + 1) → α) (Fin.cases x g)).mono ?_ ?_
    · rw [Nat.succ_mul]; omega
    · rw [Nat.succ_mul]; omega

theorem mapFinPrim_simPure {ι : Type} {C : OracleSpec.{0, 0} ι} {α : Type}
    (P : Primitives) (n : ℕ) (f : Fin n → OracleComp (PrimBaseSpec + C) α) (g : Fin n → α)
    (hf : ∀ i, SimPure P (f i) (g i)) :
    SimPure P (mapFinPrim n f) g := by
  induction n with
  | zero =>
    have hEq : (Fin.elim0 : Fin 0 → α) = g := by funext i; exact i.elim0
    simpa [mapFinPrim, hEq] using SimPure.pure (C := C) P g
  | succ n ih =>
    dsimp only [mapFinPrim]
    have hrest := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => hf i.succ)
    have hEq : (Fin.cases (g ⟨0, Nat.zero_lt_succ n⟩) (fun i => g i.succ) : Fin (n + 1) → α) = g := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    refine (hf ⟨0, Nat.zero_lt_succ n⟩).bind (hrest.bind ?_)
    rw [hEq]
    exact SimPure.pure P g

theorem mapFinPrim_simProb_const {ι : Type} {C : OracleSpec.{0, 0} ι} {α : Type}
    (P : Primitives) (n : ℕ) (c : OracleComp (PrimBaseSpec + C) α) (samp : ProbComp α)
    (hc : SimProb P c samp) :
    SimProb P (mapFinPrim n (fun _ => c)) (sampleFinVec n samp) := by
  induction n with
  | zero => exact SimProb.pure P Fin.elim0
  | succ n ih =>
    dsimp only [mapFinPrim, sampleFinVec]
    exact hc.bind fun x => ih.bind fun g =>
      SimProb.pure (α := Fin (n + 1) → α) P (Fin.cases x g)

/-- Samples a single Kyber-1024 keypair using `primChalQ (.kemKeyGen seed)`. -/
@[expose] def sampleKemKeyGenPrim {ι : Type} {C : OracleSpec.{0, 0} ι} :
    OracleComp (PrimBaseSpec + C) (Bytes × Bytes) :=
  embedUnifTo (C := C) sampleRandom64 >>= fun seed =>
    primChalQ (C := C) (.kemKeyGen seed)

theorem sampleKemKeyGenPrim_bounded {ι : Type} {C : OracleSpec.{0, 0} ι} :
    IsPrimRightBounded (sampleKemKeyGenPrim (C := C)) 1 0 :=
  ((IsPrimRightBounded.embedUnif sampleRandom64).bind fun seed =>
    IsPrimRightBounded.primQ (.kemKeyGen seed)).mono (by omega) (by omega)

theorem sampleKemKeyGenPrim_simProb {ι : Type} {C : OracleSpec.{0, 0} ι} (P : Primitives) :
    SimProb (C := C) P sampleKemKeyGenPrim (sampleKemKeyGen P) := by
  unfold sampleKemKeyGenPrim sampleKemKeyGen
  exact (SimProb.embedUnif P sampleRandom64).bind fun seed =>
    (SimPure.primQ P (.kemKeyGen seed)).toSimProb

/-- Monadic `List.any` over `OracleComp (PrimBaseSpec + C)`. -/
@[expose] def listAnyPrim {ι : Type} {C : OracleSpec.{0, 0} ι} {α : Type}
    (p : α → OracleComp (PrimBaseSpec + C) Bool) :
    List α → OracleComp (PrimBaseSpec + C) Bool
  | [] => pure false
  | x :: xs =>
    p x >>= fun b => if b then pure true else listAnyPrim p xs

theorem listAnyPrim_bounded {ι : Type} {C : OracleSpec.{0, 0} ι} {α : Type}
    (p : α → OracleComp (PrimBaseSpec + C) Bool) (k : ℕ)
    (hp : ∀ x, IsPrimRightBounded (p x) k 0) (l : List α) :
    IsPrimRightBounded (listAnyPrim p l) (l.length * k) 0 := by
  induction l with
  | nil => simpa [listAnyPrim] using IsPrimRightBounded.pure (C := C) false
  | cons x xs ih =>
    dsimp only [listAnyPrim, List.length_cons]
    refine ((hp x).bind fun b =>
      IsPrimRightBounded.ite b
        (fun _ => (IsPrimRightBounded.pure true).mono (Nat.zero_le _) le_rfl)
        (fun _ => ih)).mono ?_ le_rfl
    rw [Nat.succ_mul]; omega

theorem listAnyPrim_simPure {ι : Type} {C : OracleSpec.{0, 0} ι} {α : Type}
    (P : Primitives) (p : α → OracleComp (PrimBaseSpec + C) Bool) (q : α → Bool)
    (hp : ∀ x, SimPure P (p x) (q x)) (l : List α) :
    SimPure P (listAnyPrim p l) (l.any q) := by
  induction l with
  | nil => exact SimPure.pure P false
  | cons x xs ih =>
    dsimp only [listAnyPrim, List.any_cons]
    refine (hp x).bind ?_
    cases q x
    · simpa using ih
    · simpa using SimPure.pure P true

/-- Monadic `List.find?` over `OracleComp (PrimBaseSpec + C)`. -/
@[expose] def listFindPrim {ι : Type} {C : OracleSpec.{0, 0} ι} {α : Type}
    (p : α → OracleComp (PrimBaseSpec + C) Bool) :
    List α → OracleComp (PrimBaseSpec + C) (Option α)
  | [] => pure none
  | x :: xs =>
    p x >>= fun b => if b then pure (some x) else listFindPrim p xs

theorem listFindPrim_bounded {ι : Type} {C : OracleSpec.{0, 0} ι} {α : Type}
    (p : α → OracleComp (PrimBaseSpec + C) Bool) (k : ℕ)
    (hp : ∀ x, IsPrimRightBounded (p x) k 0) (l : List α) :
    IsPrimRightBounded (listFindPrim p l) (l.length * k) 0 := by
  induction l with
  | nil => simpa [listFindPrim] using IsPrimRightBounded.pure (C := C) (none : Option α)
  | cons x xs ih =>
    dsimp only [listFindPrim, List.length_cons]
    refine ((hp x).bind fun b =>
      IsPrimRightBounded.ite b
        (fun _ => (IsPrimRightBounded.pure (some x)).mono (Nat.zero_le _) le_rfl)
        (fun _ => ih)).mono ?_ le_rfl
    rw [Nat.succ_mul]; omega

theorem listFindPrim_simPure {ι : Type} {C : OracleSpec.{0, 0} ι} {α : Type}
    (P : Primitives) (p : α → OracleComp (PrimBaseSpec + C) Bool) (q : α → Bool)
    (hp : ∀ x, SimPure P (p x) (q x)) (l : List α) :
    SimPure P (listFindPrim p l) (l.find? q) := by
  induction l with
  | nil => exact SimPure.pure P none
  | cons x xs ih =>
    dsimp only [listFindPrim, List.find?_cons]
    refine (hp x).bind ?_
    cases q x
    · simpa using ih
    · simpa using SimPure.pure P (some x)

/-- Monadic `List.map` over `OracleComp (PrimBaseSpec + C)`. -/
@[expose] def listMapPrim {ι : Type} {C : OracleSpec.{0, 0} ι} {α β : Type}
    (f : α → OracleComp (PrimBaseSpec + C) β) :
    List α → OracleComp (PrimBaseSpec + C) (List β)
  | [] => pure []
  | x :: xs =>
    f x >>= fun y => listMapPrim f xs >>= fun ys => pure (y :: ys)

theorem listMapPrim_bounded {ι : Type} {C : OracleSpec.{0, 0} ι} {α β : Type}
    (f : α → OracleComp (PrimBaseSpec + C) β) (k : ℕ)
    (hf : ∀ x, IsPrimRightBounded (f x) k 0) (l : List α) :
    IsPrimRightBounded (listMapPrim f l) (l.length * k) 0 := by
  induction l with
  | nil => simpa [listMapPrim] using IsPrimRightBounded.pure (C := C) ([] : List β)
  | cons x xs ih =>
    dsimp only [listMapPrim, List.length_cons]
    refine ((hf x).bind fun y => ih.bind fun ys => IsPrimRightBounded.pure (y :: ys)).mono ?_ le_rfl
    rw [Nat.succ_mul]; omega

theorem listMapPrim_simPure {ι : Type} {C : OracleSpec.{0, 0} ι} {α β : Type}
    (P : Primitives) (f : α → OracleComp (PrimBaseSpec + C) β) (g : α → β)
    (hf : ∀ x, SimPure P (f x) (g x)) (l : List α) :
    SimPure P (listMapPrim f l) (l.map g) := by
  induction l with
  | nil => exact SimPure.pure P []
  | cons x xs ih =>
    dsimp only [listMapPrim, List.map_cons]
    exact (hf x).bind (ih.bind (SimPure.pure P (g x :: xs.map g)))

/-! ## 3. Primitive-oracle lifts of PQXDH game helpers -/

@[expose] def findHonestPrincipalPrim {ι : Type} {C : OracleSpec.{0, 0} ι}
    (principals : List (Nat × PrincipalEntry)) (ikB : Bytes) :
    OracleComp (PrimBaseSpec + C) (Option (Nat × PrincipalEntry)) :=
  primChalQ (C := C) (.pow8 ikB) >>= fun pIk =>
    listFindPrim (fun (_, entry) =>
      primChalQ (C := C) (.pow8 entry.ikAPk) >>= fun pE => pure (pIk == pE)) principals

theorem findHonestPrincipalPrim_bounded {ι : Type} {C : OracleSpec.{0, 0} ι}
    (principals : List (Nat × PrincipalEntry)) (ikB : Bytes) :
    IsPrimRightBounded (findHonestPrincipalPrim (C := C) principals ikB)
      (principals.length + 1) 0 := by
  unfold findHonestPrincipalPrim
  refine ((IsPrimRightBounded.primQ (.pow8 ikB)).bind fun pIk =>
    listFindPrim_bounded _ 1 (fun (_, e) =>
      ((IsPrimRightBounded.primQ (.pow8 e.ikAPk)).bind fun pE =>
        IsPrimRightBounded.pure (pIk == pE)).mono (by omega) le_rfl) principals).mono
    (by omega) le_rfl

theorem findHonestPrincipalPrim_simPure {ι : Type} {C : OracleSpec.{0, 0} ι}
    (P : Primitives) (principals : List (Nat × PrincipalEntry)) (ikB : Bytes) :
    SimPure (C := C) P (findHonestPrincipalPrim principals ikB)
      (findHonestPrincipal P principals ikB) := by
  unfold findHonestPrincipalPrim findHonestPrincipal
  refine (SimPure.primQ P (.pow8 ikB)).bind ?_
  exact listFindPrim_simPure P _ _ (fun (_, e) =>
    (SimPure.primQ P (.pow8 e.ikAPk)).bind (SimPure.pure P _)) principals

@[expose] def resolveSigPkPrim {ι : Type} {C : OracleSpec.{0, 0} ι}
    (principals : List (Nat × PrincipalEntry)) (ikB : Bytes) :
    OracleComp (PrimBaseSpec + C) Bytes :=
  findHonestPrincipalPrim principals ikB >>= fun
    | some (_, entry) => pure entry.ikSignPk
    | none            => pure ikB

theorem resolveSigPkPrim_bounded {ι : Type} {C : OracleSpec.{0, 0} ι}
    (principals : List (Nat × PrincipalEntry)) (ikB : Bytes) :
    IsPrimRightBounded (resolveSigPkPrim (C := C) principals ikB) (principals.length + 1) 0 := by
  unfold resolveSigPkPrim
  refine ((findHonestPrincipalPrim_bounded principals ikB).bind (p₂ := 0) (r₂ := 0) fun o => ?_).mono
    (by omega) le_rfl
  cases o with
  | none => exact IsPrimRightBounded.pure ikB
  | some p => exact IsPrimRightBounded.pure p.2.ikSignPk

theorem resolveSigPkPrim_simPure {ι : Type} {C : OracleSpec.{0, 0} ι}
    (P : Primitives) (principals : List (Nat × PrincipalEntry)) (ikB : Bytes) :
    SimPure (C := C) P (resolveSigPkPrim principals ikB) (resolveSigPk P principals ikB) := by
  unfold resolveSigPkPrim resolveSigPk
  refine (findHonestPrincipalPrim_simPure P principals ikB).bind ?_
  cases findHonestPrincipal P principals ikB with
  | none => exact SimPure.pure P ikB
  | some p => exact SimPure.pure P p.2.ikSignPk

@[expose] def isHonestUncorruptedPeerPrim {ι : Type} {C : OracleSpec.{0, 0} ι}
    (principals : List (Nat × PrincipalEntry)) (ikB : Bytes) :
    OracleComp (PrimBaseSpec + C) (Option Nat) :=
  findHonestPrincipalPrim principals ikB >>= fun
    | some (k, entry) => pure (if !entry.corrupted then some k else none)
    | none            => pure none

theorem isHonestUncorruptedPeerPrim_bounded {ι : Type} {C : OracleSpec.{0, 0} ι}
    (principals : List (Nat × PrincipalEntry)) (ikB : Bytes) :
    IsPrimRightBounded (isHonestUncorruptedPeerPrim (C := C) principals ikB)
      (principals.length + 1) 0 := by
  unfold isHonestUncorruptedPeerPrim
  refine ((findHonestPrincipalPrim_bounded principals ikB).bind (p₂ := 0) (r₂ := 0) fun o => ?_).mono
    (by omega) le_rfl
  cases o with
  | none => exact IsPrimRightBounded.pure none
  | some p => exact IsPrimRightBounded.pure _

theorem isHonestUncorruptedPeerPrim_simPure {ι : Type} {C : OracleSpec.{0, 0} ι}
    (P : Primitives) (principals : List (Nat × PrincipalEntry)) (ikB : Bytes) :
    SimPure (C := C) P (isHonestUncorruptedPeerPrim principals ikB)
      (isHonestUncorruptedPeer P principals ikB) := by
  unfold isHonestUncorruptedPeerPrim isHonestUncorruptedPeer
  refine (findHonestPrincipalPrim_simPure P principals ikB).bind ?_
  cases findHonestPrincipal P principals ikB with
  | none => exact SimPure.pure P none
  | some p => exact SimPure.pure P _

@[expose] def isAdvRegisteredPrim {ι : Type} {C : OracleSpec.{0, 0} ι}
    (advKeys : List (Bytes × Bytes)) (pk : Bytes) :
    OracleComp (PrimBaseSpec + C) Bool :=
  primChalQ (C := C) (.pow8 pk) >>= fun pPk =>
    listAnyPrim (fun (_, pk') =>
      primChalQ (C := C) (.pow8 pk') >>= fun p' => pure (pPk == p')) advKeys

theorem isAdvRegisteredPrim_bounded {ι : Type} {C : OracleSpec.{0, 0} ι}
    (advKeys : List (Bytes × Bytes)) (pk : Bytes) :
    IsPrimRightBounded (isAdvRegisteredPrim (C := C) advKeys pk) (advKeys.length + 1) 0 := by
  unfold isAdvRegisteredPrim
  refine ((IsPrimRightBounded.primQ (.pow8 pk)).bind fun pPk =>
    listAnyPrim_bounded _ 1 (fun (_, pk') =>
      ((IsPrimRightBounded.primQ (.pow8 pk')).bind fun p' =>
        IsPrimRightBounded.pure (pPk == p')).mono (by omega) le_rfl) advKeys).mono
    (by omega) le_rfl

theorem isAdvRegisteredPrim_simPure {ι : Type} {C : OracleSpec.{0, 0} ι}
    (P : Primitives) (advKeys : List (Bytes × Bytes)) (pk : Bytes) :
    SimPure (C := C) P (isAdvRegisteredPrim advKeys pk) (isAdvRegistered P advKeys pk) := by
  unfold isAdvRegisteredPrim isAdvRegistered
  refine (SimPure.primQ P (.pow8 pk)).bind ?_
  exact listAnyPrim_simPure P _ _ (fun (_, pk') =>
    (SimPure.primQ P (.pow8 pk')).bind (SimPure.pure P _)) advKeys

@[expose] def isGameSpkPrim {ι : Type} {C : OracleSpec.{0, 0} ι}
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) (pk : Bytes) :
    OracleComp (PrimBaseSpec + C) Bool :=
  primChalQ (C := C) (.pow8 pk) >>= fun pPk =>
    listAnyPrim (fun (_, b) =>
      primChalQ (C := C) (.pow8 b.spkPk) >>= fun pB => pure (pB == pPk)) spkBundles

theorem isGameSpkPrim_bounded {ι : Type} {C : OracleSpec.{0, 0} ι}
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) (pk : Bytes) :
    IsPrimRightBounded (isGameSpkPrim (C := C) spkBundles pk) (spkBundles.length + 1) 0 := by
  unfold isGameSpkPrim
  refine ((IsPrimRightBounded.primQ (.pow8 pk)).bind fun pPk =>
    listAnyPrim_bounded _ 1 (fun (_, b) =>
      ((IsPrimRightBounded.primQ (.pow8 b.spkPk)).bind fun pB =>
        IsPrimRightBounded.pure (pB == pPk)).mono (by omega) le_rfl) spkBundles).mono
    (by omega) le_rfl

theorem isGameSpkPrim_simPure {ι : Type} {C : OracleSpec.{0, 0} ι}
    (P : Primitives) (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) (pk : Bytes) :
    SimPure (C := C) P (isGameSpkPrim spkBundles pk) (isGameSpk P spkBundles pk) := by
  unfold isGameSpkPrim isGameSpk
  refine (SimPure.primQ P (.pow8 pk)).bind ?_
  exact listAnyPrim_simPure P _ _ (fun (_, b) =>
    (SimPure.primQ P (.pow8 b.spkPk)).bind (SimPure.pure P _)) spkBundles

@[expose] def isGameOpkPrim {ι : Type} {C : OracleSpec.{0, 0} ι}
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry)) (pk : Bytes) :
    OracleComp (PrimBaseSpec + C) Bool :=
  primChalQ (C := C) (.pow8 pk) >>= fun pPk =>
    listAnyPrim (fun (_, e) =>
      primChalQ (C := C) (.pow8 e.opkPk) >>= fun pE => pure (pE == pPk)) opkEntries

theorem isGameOpkPrim_bounded {ι : Type} {C : OracleSpec.{0, 0} ι}
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry)) (pk : Bytes) :
    IsPrimRightBounded (isGameOpkPrim (C := C) opkEntries pk) (opkEntries.length + 1) 0 := by
  unfold isGameOpkPrim
  refine ((IsPrimRightBounded.primQ (.pow8 pk)).bind fun pPk =>
    listAnyPrim_bounded _ 1 (fun (_, e) =>
      ((IsPrimRightBounded.primQ (.pow8 e.opkPk)).bind fun pE =>
        IsPrimRightBounded.pure (pE == pPk)).mono (by omega) le_rfl) opkEntries).mono
    (by omega) le_rfl

theorem isGameOpkPrim_simPure {ι : Type} {C : OracleSpec.{0, 0} ι}
    (P : Primitives) (opkEntries : List ((Nat × Nat × Nat) × OpkEntry)) (pk : Bytes) :
    SimPure (C := C) P (isGameOpkPrim opkEntries pk) (isGameOpk P opkEntries pk) := by
  unfold isGameOpkPrim isGameOpk
  refine (SimPure.primQ P (.pow8 pk)).bind ?_
  exact listAnyPrim_simPure P _ _ (fun (_, e) =>
    (SimPure.primQ P (.pow8 e.opkPk)).bind (SimPure.pure P _)) opkEntries

@[expose] def koskSenderOkPrim {ι : Type} {C : OracleSpec.{0, 0} ι}
    (principals : List (Nat × PrincipalEntry)) (advKeys : List (Bytes × Bytes)) (ikAPk : Bytes) :
    OracleComp (PrimBaseSpec + C) Bool :=
  findHonestPrincipalPrim principals ikAPk >>= fun hp =>
  isAdvRegisteredPrim advKeys ikAPk >>= fun adv =>
  pure (hp.isSome || adv)

theorem koskSenderOkPrim_bounded {ι : Type} {C : OracleSpec.{0, 0} ι}
    (principals : List (Nat × PrincipalEntry)) (advKeys : List (Bytes × Bytes)) (ikAPk : Bytes) :
    IsPrimRightBounded (koskSenderOkPrim (C := C) principals advKeys ikAPk)
      (principals.length + advKeys.length + 2) 0 := by
  unfold koskSenderOkPrim
  refine ((findHonestPrincipalPrim_bounded principals ikAPk).bind fun _ =>
    (isAdvRegisteredPrim_bounded advKeys ikAPk).bind fun _ =>
      IsPrimRightBounded.pure _).mono (by omega) le_rfl

theorem koskSenderOkPrim_simPure {ι : Type} {C : OracleSpec.{0, 0} ι}
    (P : Primitives) (principals : List (Nat × PrincipalEntry))
    (advKeys : List (Bytes × Bytes)) (ikAPk : Bytes) :
    SimPure (C := C) P (koskSenderOkPrim principals advKeys ikAPk)
      (koskSenderOk P principals advKeys ikAPk) := by
  unfold koskSenderOkPrim koskSenderOk isGameIdKey
  exact (findHonestPrincipalPrim_simPure P principals ikAPk).bind
    ((isAdvRegisteredPrim_simPure P advKeys ikAPk).bind (SimPure.pure P _))

@[expose] def koskBundleOkPrim {ι : Type} {C : OracleSpec.{0, 0} ι}
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry))
    (advKeys : List (Bytes × Bytes)) (bundle : PreKeyBundleInput) :
    OracleComp (PrimBaseSpec + C) Bool :=
  koskSenderOkPrim principals advKeys bundle.ikB >>= fun okIk =>
  isGameSpkPrim spkBundles bundle.spkB >>= fun spkG =>
  isAdvRegisteredPrim advKeys bundle.spkB >>= fun spkA =>
  (match bundle.opkB? with
   | none => pure true
   | some (_, opkPk) =>
     isGameOpkPrim opkEntries opkPk >>= fun opkG =>
     isAdvRegisteredPrim advKeys opkPk >>= fun opkA =>
     pure (opkG || opkA)) >>= fun okOpk =>
  pure (okIk && (spkG || spkA) && okOpk)

theorem koskBundleOkPrim_bounded {ι : Type} {C : OracleSpec.{0, 0} ι}
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry))
    (advKeys : List (Bytes × Bytes)) (bundle : PreKeyBundleInput) :
    IsPrimRightBounded (koskBundleOkPrim (C := C) principals spkBundles opkEntries advKeys bundle)
      (principals.length + spkBundles.length + opkEntries.length + 3 * advKeys.length + 6) 0 := by
  unfold koskBundleOkPrim
  have hOpk : IsPrimRightBounded
      (match bundle.opkB? with
       | none => pure true
       | some (_, opkPk) =>
         isGameOpkPrim (C := C) opkEntries opkPk >>= fun opkG =>
         isAdvRegisteredPrim advKeys opkPk >>= fun opkA =>
         pure (opkG || opkA))
      (opkEntries.length + advKeys.length + 2) 0 := by
    cases bundle.opkB? with
    | none => exact (IsPrimRightBounded.pure true).mono (Nat.zero_le _) le_rfl
    | some p =>
      exact ((isGameOpkPrim_bounded opkEntries p.2).bind fun _ =>
        (isAdvRegisteredPrim_bounded advKeys p.2).bind fun _ =>
          IsPrimRightBounded.pure _).mono (by omega) le_rfl
  refine ((koskSenderOkPrim_bounded principals advKeys bundle.ikB).bind fun _ =>
    (isGameSpkPrim_bounded spkBundles bundle.spkB).bind fun _ =>
    (isAdvRegisteredPrim_bounded advKeys bundle.spkB).bind fun _ =>
    hOpk.bind fun _ => IsPrimRightBounded.pure _).mono (by omega) le_rfl

theorem koskBundleOkPrim_simPure {ι : Type} {C : OracleSpec.{0, 0} ι}
    (P : Primitives) (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry))
    (advKeys : List (Bytes × Bytes)) (bundle : PreKeyBundleInput) :
    SimPure (C := C) P (koskBundleOkPrim principals spkBundles opkEntries advKeys bundle)
      (koskBundleOk P principals spkBundles opkEntries advKeys bundle) := by
  unfold koskBundleOkPrim koskBundleOk
  refine (koskSenderOkPrim_simPure P principals advKeys bundle.ikB).bind ?_
  refine (isGameSpkPrim_simPure P spkBundles bundle.spkB).bind ?_
  refine (isAdvRegisteredPrim_simPure P advKeys bundle.spkB).bind ?_
  have hOpk : SimPure (C := C) P
      (match bundle.opkB? with
       | none => pure true
       | some (_, opkPk) =>
         isGameOpkPrim opkEntries opkPk >>= fun opkG =>
         isAdvRegisteredPrim advKeys opkPk >>= fun opkA =>
         pure (opkG || opkA))
      (match bundle.opkB? with
       | none => true
       | some (_, opkPk) => isGameOpk P opkEntries opkPk || isAdvRegistered P advKeys opkPk) := by
    cases bundle.opkB? with
    | none => exact SimPure.pure P true
    | some p =>
      exact (isGameOpkPrim_simPure P opkEntries p.2).bind
        ((isAdvRegisteredPrim_simPure P advKeys p.2).bind (SimPure.pure P _))
  exact hOpk.bind (SimPure.pure P _)

@[expose] def checkBundleProvenancePrim {ι : Type} {C : OracleSpec.{0, 0} ι}
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry))
    (bundle : PreKeyBundleInput) :
    OracleComp (PrimBaseSpec + C) (Bool × Bool × Bool) :=
  findHonestPrincipalPrim principals bundle.ikB >>= fun
    | none => pure (false, false, false)
    | some (k, _) =>
      primChalQ (C := C) (.pow8 bundle.spkB) >>= fun pSpk =>
      listAnyPrim (fun ((u, _), b) =>
        if u == k then
          primChalQ (C := C) (.pow8 b.spkPk) >>= fun pB => pure (pB == pSpk)
        else pure false) spkBundles >>= fun spkHon =>
      let pqspkHon := spkBundles.any (fun ((u, _), b) => u == k && b.pqspkPk == bundle.pqspkB)
      (match bundle.opkB? with
       | none => pure false
       | some (_, opkPk) =>
         primChalQ (C := C) (.pow8 opkPk) >>= fun pOpk =>
         listAnyPrim (fun ((u, _, _), e) =>
           if u == k then
             primChalQ (C := C) (.pow8 e.opkPk) >>= fun pE => pure (pE == pOpk)
           else pure false) opkEntries) >>= fun opkHon =>
      pure (spkHon, opkHon, pqspkHon)

theorem checkBundleProvenancePrim_bounded {ι : Type} {C : OracleSpec.{0, 0} ι}
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry))
    (bundle : PreKeyBundleInput) :
    IsPrimRightBounded (checkBundleProvenancePrim (C := C) principals spkBundles opkEntries bundle)
      (principals.length + spkBundles.length + opkEntries.length + 3) 0 := by
  unfold checkBundleProvenancePrim
  refine ((findHonestPrincipalPrim_bounded principals bundle.ikB).bind
    (p₂ := spkBundles.length + opkEntries.length + 2) (r₂ := 0) fun o => ?_).mono
    (by omega) le_rfl
  cases o with
  | none =>
    exact (IsPrimRightBounded.pure (false, false, false)).mono (Nat.zero_le _) le_rfl
  | some p =>
    have hSpk : ∀ pSpk, IsPrimRightBounded
        (listAnyPrim (C := C) (fun ((u, _), b) =>
          if u == p.1 then primChalQ (.pow8 b.spkPk) >>= fun pB => pure (pB == pSpk)
          else pure false) spkBundles)
        spkBundles.length 0 := fun pSpk =>
      (listAnyPrim_bounded _ 1 (fun ((u, _), b) =>
        IsPrimRightBounded.ite (u == p.1)
          (fun _ => ((IsPrimRightBounded.primQ (.pow8 b.spkPk)).bind (p₂ := 0) (r₂ := 0) fun _ =>
            IsPrimRightBounded.pure _).mono (by omega) le_rfl)
          (fun _ => (IsPrimRightBounded.pure false).mono (Nat.zero_le _) le_rfl)) spkBundles).mono
        (by rw [Nat.mul_one]) le_rfl
    have hOpk : IsPrimRightBounded
        (match bundle.opkB? with
         | none => pure false
         | some (_, opkPk) =>
           primChalQ (C := C) (.pow8 opkPk) >>= fun pOpk =>
           listAnyPrim (fun ((u, _, _), e) =>
             if u == p.1 then primChalQ (.pow8 e.opkPk) >>= fun pE => pure (pE == pOpk)
             else pure false) opkEntries)
        (opkEntries.length + 1) 0 := by
      cases bundle.opkB? with
      | none => exact (IsPrimRightBounded.pure false).mono (Nat.zero_le _) le_rfl
      | some op =>
        refine ((IsPrimRightBounded.primQ (.pow8 op.2)).bind
          (p₂ := opkEntries.length) (r₂ := 0) fun pOpk =>
          (listAnyPrim_bounded _ 1 (fun ((u, _, _), e) =>
            IsPrimRightBounded.ite (u == p.1)
              (fun _ => ((IsPrimRightBounded.primQ (.pow8 e.opkPk)).bind (p₂ := 0) (r₂ := 0) fun _ =>
                IsPrimRightBounded.pure _).mono (by omega) le_rfl)
              (fun _ => (IsPrimRightBounded.pure false).mono (Nat.zero_le _) le_rfl))
            opkEntries).mono (by rw [Nat.mul_one]) le_rfl).mono (by omega) le_rfl
    exact ((IsPrimRightBounded.primQ (.pow8 bundle.spkB)).bind fun pSpk =>
      (hSpk pSpk).bind fun _ => hOpk.bind fun _ => IsPrimRightBounded.pure _).mono
      (by omega) le_rfl

theorem checkBundleProvenancePrim_simPure {ι : Type} {C : OracleSpec.{0, 0} ι}
    (P : Primitives) (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry))
    (bundle : PreKeyBundleInput) :
    SimPure (C := C) P (checkBundleProvenancePrim principals spkBundles opkEntries bundle)
      (checkBundleProvenance P principals spkBundles opkEntries bundle) := by
  unfold checkBundleProvenancePrim checkBundleProvenance
  refine (findHonestPrincipalPrim_simPure P principals bundle.ikB).bind ?_
  cases findHonestPrincipal P principals bundle.ikB with
  | none => exact SimPure.pure P (false, false, false)
  | some p =>
    refine (SimPure.primQ P (.pow8 bundle.spkB)).bind ?_
    have hSpk := listAnyPrim_simPure P
      (fun ((u, _), b) =>
        if u == p.1 then primChalQ (C := C) (.pow8 b.spkPk) >>= fun pB => pure (pB == P.pow8 bundle.spkB)
        else pure false)
      (fun ((u, _), b) => u == p.1 && P.pow8 b.spkPk == P.pow8 bundle.spkB)
      (fun ((u, _), b) => by
        cases h : (u == p.1)
        · simp only [h, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
          exact SimPure.pure P false
        · simp only [h, ↓reduceIte, Bool.true_and]
          exact (SimPure.primQ P (.pow8 b.spkPk)).bind (SimPure.pure P _)) spkBundles
    refine hSpk.bind ?_
    have hOpk : SimPure (C := C) P
        (match bundle.opkB? with
         | none => pure false
         | some (_, opkPk) =>
           primChalQ (.pow8 opkPk) >>= fun pOpk =>
           listAnyPrim (fun ((u, _, _), e) =>
             if u == p.1 then primChalQ (.pow8 e.opkPk) >>= fun pE => pure (pE == pOpk)
             else pure false) opkEntries)
        (match bundle.opkB? with
         | none => false
         | some (_, opkPk) =>
           opkEntries.any (fun ((u, _, _), e) => u == p.1 && P.pow8 e.opkPk == P.pow8 opkPk)) := by
      cases bundle.opkB? with
      | none => exact SimPure.pure P false
      | some op =>
        refine (SimPure.primQ P (.pow8 op.2)).bind ?_
        exact listAnyPrim_simPure P _ _ (fun ((u, _, _), e) => by
          cases h : (u == p.1)
          · simp only [h, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
            exact SimPure.pure P false
          · simp only [h, ↓reduceIte, Bool.true_and]
            exact (SimPure.primQ P (.pow8 e.opkPk)).bind (SimPure.pure P _)) opkEntries
    exact hOpk.bind (SimPure.pure P _)

/-- Primitive-oracle `Option.map P.pow8`. -/
@[expose] def optPow8Prim {ι : Type} {C : OracleSpec.{0, 0} ι} :
    Option Bytes → OracleComp (PrimBaseSpec + C) (Option Bytes)
  | none    => pure none
  | some pk => primChalQ (C := C) (.pow8 pk) >>= fun p => pure (some p)

theorem optPow8Prim_bounded {ι : Type} {C : OracleSpec.{0, 0} ι} (o : Option Bytes) :
    IsPrimRightBounded (optPow8Prim (C := C) o) 1 0 := by
  cases o with
  | none => exact (IsPrimRightBounded.pure none).mono (Nat.zero_le _) le_rfl
  | some pk =>
    exact ((IsPrimRightBounded.primQ (.pow8 pk)).bind fun _ =>
      IsPrimRightBounded.pure _).mono (by omega) le_rfl

theorem optPow8Prim_simPure {ι : Type} {C : OracleSpec.{0, 0} ι} (P : Primitives)
    (o : Option Bytes) :
    SimPure (C := C) P (optPow8Prim o) (o.map P.pow8) := by
  cases o with
  | none => exact SimPure.pure P none
  | some pk => exact (SimPure.primQ P (.pow8 pk)).bind (SimPure.pure P _)

@[expose] def keyIndPartnerPrim {ι : Type} {C : OracleSpec.{0, 0} ι} {S : Setup}
    (s : KeyIndInitiatorEntry S) (r : KeyIndRespEntry S) :
    OracleComp (PrimBaseSpec + C) Bool :=
  primChalQ (C := C) (.pow8 s.hdr.ikAPk) >>= fun a1 =>
  primChalQ (C := C) (.pow8 r.hdr.ikAPk) >>= fun b1 =>
  primChalQ (C := C) (.pow8 s.peerIkPk) >>= fun a2 =>
  primChalQ (C := C) (.pow8 r.respIkPk) >>= fun b2 =>
  primChalQ (C := C) (.pow8 s.peerSpkPk) >>= fun a3 =>
  primChalQ (C := C) (.pow8 r.spkPk) >>= fun b3 =>
  optPow8Prim s.peerOpkPk? >>= fun a4 =>
  optPow8Prim r.opkPk? >>= fun b4 =>
  pure (a1 == b1 && a2 == b2 && a3 == b3 && a4 == b4 &&
    s.hdr.ekAPk == r.hdr.ekAPk && s.peerPqspkPk == r.pqspkPk && s.hdr.kemCt == r.hdr.kemCt)

theorem keyIndPartnerPrim_bounded {ι : Type} {C : OracleSpec.{0, 0} ι} {S : Setup}
    (s : KeyIndInitiatorEntry S) (r : KeyIndRespEntry S) :
    IsPrimRightBounded (keyIndPartnerPrim (C := C) s r) 8 0 := by
  unfold keyIndPartnerPrim
  refine ((IsPrimRightBounded.primQ _).bind fun _ =>
    (IsPrimRightBounded.primQ _).bind fun _ =>
    (IsPrimRightBounded.primQ _).bind fun _ =>
    (IsPrimRightBounded.primQ _).bind fun _ =>
    (IsPrimRightBounded.primQ _).bind fun _ =>
    (IsPrimRightBounded.primQ _).bind fun _ =>
    (optPow8Prim_bounded _).bind fun _ =>
    (optPow8Prim_bounded _).bind fun _ =>
    IsPrimRightBounded.pure _).mono (by omega) le_rfl

theorem keyIndPartnerPrim_simPure {ι : Type} {C : OracleSpec.{0, 0} ι} {S : Setup}
    (P : Primitives) (s : KeyIndInitiatorEntry S) (r : KeyIndRespEntry S) :
    SimPure (C := C) P (keyIndPartnerPrim s r) (keyIndPartner P s r) := by
  unfold keyIndPartnerPrim keyIndPartner
  exact (SimPure.primQ P _).bind <| (SimPure.primQ P _).bind <|
    (SimPure.primQ P _).bind <| (SimPure.primQ P _).bind <|
    (SimPure.primQ P _).bind <| (SimPure.primQ P _).bind <|
    (optPow8Prim_simPure P _).bind <| (optPow8Prim_simPure P _).bind <| SimPure.pure P _

@[expose] def keyIndPartnerRandKeyPrim {ι : Type} {C : OracleSpec.{0, 0} ι} {S : Setup}
    (respSessions : List (KeyIndRespEntry S)) (s : KeyIndInitiatorEntry S) :
    OracleComp (PrimBaseSpec + C) (Option DRKey) :=
  listFindPrim (fun r => keyIndPartnerPrim s r) respSessions >>= fun o =>
    pure (o.map fun r => r.drKeyRand)

theorem keyIndPartnerRandKeyPrim_bounded {ι : Type} {C : OracleSpec.{0, 0} ι} {S : Setup}
    (respSessions : List (KeyIndRespEntry S)) (s : KeyIndInitiatorEntry S) :
    IsPrimRightBounded (keyIndPartnerRandKeyPrim (C := C) respSessions s)
      (8 * respSessions.length) 0 := by
  unfold keyIndPartnerRandKeyPrim
  refine ((listFindPrim_bounded _ 8 (fun r => keyIndPartnerPrim_bounded s r) respSessions).bind
    fun _ => IsPrimRightBounded.pure _).mono (by rw [Nat.mul_comm]; omega) le_rfl

theorem keyIndPartnerRandKeyPrim_simPure {ι : Type} {C : OracleSpec.{0, 0} ι} {S : Setup}
    (P : Primitives) (respSessions : List (KeyIndRespEntry S)) (s : KeyIndInitiatorEntry S) :
    SimPure (C := C) P (keyIndPartnerRandKeyPrim respSessions s)
      (keyIndPartnerRandKey? P respSessions s) := by
  unfold keyIndPartnerRandKeyPrim keyIndPartnerRandKey?
  exact (listFindPrim_simPure P _ _ (fun r => keyIndPartnerPrim_simPure P s r) respSessions).bind
    (SimPure.pure P _)

@[expose] def recordKeyIndRespPrim {ι : Type} {C : OracleSpec.{0, 0} ι} {S : Setup}
    (r : KeyIndRespEntry S) (st : KeyIndState S) :
    OracleComp (PrimBaseSpec + C) (KeyIndState S) :=
  listFindPrim (fun s => keyIndPartnerPrim s r) (st.sessions.take S.N_send_tot) >>= fun o =>
    (match o with
     | some s => pure s.drKeyRand
     | none   => embedUnifTo (C := C) sampleDRKey96) >>= fun drKeyRand =>
    pure { st with respSessions := { r with drKeyRand := drKeyRand } :: st.respSessions }

theorem recordKeyIndRespPrim_bounded {ι : Type} {C : OracleSpec.{0, 0} ι} {S : Setup}
    (r : KeyIndRespEntry S) (st : KeyIndState S) :
    IsPrimRightBounded (recordKeyIndRespPrim (C := C) r st) (8 * S.N_send_tot) 0 := by
  unfold recordKeyIndRespPrim
  have hlen : (st.sessions.take S.N_send_tot).length ≤ S.N_send_tot := List.length_take_le _ _
  refine ((listFindPrim_bounded _ 8 (fun s => keyIndPartnerPrim_bounded s r)
      (st.sessions.take S.N_send_tot)).bind (p₂ := 0) (r₂ := 0) fun o => ?_).mono ?_ le_rfl
  · have ho : IsPrimRightBounded
        (match o with
         | some s => pure s.drKeyRand
         | none   => embedUnifTo (C := C) sampleDRKey96) 0 0 := by
      cases o with
      | some s => exact IsPrimRightBounded.pure s.drKeyRand
      | none   => exact IsPrimRightBounded.embedUnif sampleDRKey96
    exact (ho.bind fun _ => IsPrimRightBounded.pure _).mono (by omega) le_rfl
  · calc (st.sessions.take S.N_send_tot).length * 8 + 0
        = 8 * (st.sessions.take S.N_send_tot).length := by ring
      _ ≤ 8 * S.N_send_tot := Nat.mul_le_mul_left 8 hlen

theorem recordKeyIndRespPrim_simProb {ι : Type} {C : OracleSpec.{0, 0} ι} {S : Setup}
    (P : Primitives) (r : KeyIndRespEntry S) (st : KeyIndState S)
    (hLen : st.sessions.length ≤ S.N_send_tot) :
    SimProb (C := C) P (recordKeyIndRespPrim r st)
      (Prod.snd <$> (recordKeyIndResp S P r).run st) := by
  unfold recordKeyIndRespPrim recordKeyIndResp
  rw [List.take_of_length_le hLen]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  refine SimProb.bind_pure
    (listFindPrim_simPure P _ _ (fun s => keyIndPartnerPrim_simPure P s r) st.sessions) ?_
  cases st.sessions.find? (fun s => keyIndPartner P s r) with
  | none =>
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
      map_bind, map_pure]
    exact (SimProb.embedUnif P sampleDRKey96).bind fun dk => SimProb.pure P _
  | some s =>
    simp only [StateT.run_set, map_pure, pure_bind]
    exact SimProb.pure P _

@[expose] def acceptKeysPreChecksPrim {ι : Type} {C : OracleSpec.{0, 0} ι}
    (inp : AcceptKeysInput) : OracleComp (PrimBaseSpec + C) Bool :=
  primChalQ (C := C) (.isCanonical inp.hdr.ekAPk) >>= fun hCan =>
  primChalQ (C := C) (.x25519 inp.spkBSk inp.hdr.ikAPk) >>= fun dh1 =>
  primChalQ (C := C) (.x25519 inp.ikBSk inp.hdr.ekAPk) >>= fun dh2 =>
  primChalQ (C := C) (.x25519 inp.spkBSk inp.hdr.ekAPk) >>= fun dh3 =>
  (match inp.hdr.opkId?, inp.opkBSk? with
   | none, none => pure true
   | some _, some opkSk =>
     primChalQ (C := C) (.x25519 opkSk inp.hdr.ekAPk) >>= fun dh4 =>
       pure (dh4 != List.replicate 32 0)
   | _, _ => pure false) >>= fun hDh4 =>
  pure (inp.trustedPeer && inp.replayOk &&
    (inp.hdr.ikAPk.length == 32) && (inp.hdr.ekAPk.length == 32) &&
    hCan &&
    (dh1 != List.replicate 32 0) && (dh2 != List.replicate 32 0) && (dh3 != List.replicate 32 0) &&
    hDh4 && (inp.hdr.kemCt.length == kyberCtLen))

theorem acceptKeysPreChecksPrim_bounded {ι : Type} {C : OracleSpec.{0, 0} ι}
    (inp : AcceptKeysInput) :
    IsPrimRightBounded (acceptKeysPreChecksPrim (C := C) inp) 5 0 := by
  unfold acceptKeysPreChecksPrim
  have h4 : IsPrimRightBounded
      (match inp.hdr.opkId?, inp.opkBSk? with
       | none, none => pure true
       | some _, some opkSk =>
         primChalQ (C := C) (.x25519 opkSk inp.hdr.ekAPk) >>= fun dh4 =>
           pure (dh4 != List.replicate 32 0)
       | _, _ => pure false) 1 0 := by
    cases inp.hdr.opkId? <;> cases inp.opkBSk? with
    | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl
    | some sk =>
      first
      | exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl
      | exact ((IsPrimRightBounded.primQ _).bind fun _ => IsPrimRightBounded.pure _).mono
          (by omega) le_rfl
  refine ((IsPrimRightBounded.primQ _).bind fun _ =>
    (IsPrimRightBounded.primQ _).bind fun _ =>
    (IsPrimRightBounded.primQ _).bind fun _ =>
    (IsPrimRightBounded.primQ _).bind fun _ =>
    h4.bind fun _ => IsPrimRightBounded.pure _).mono (by omega) le_rfl

theorem acceptKeysPreChecksPrim_simPure {ι : Type} {C : OracleSpec.{0, 0} ι}
    (P : Primitives) (inp : AcceptKeysInput) :
    SimPure (C := C) P (acceptKeysPreChecksPrim inp) (acceptKeysPreChecks P inp) := by
  unfold acceptKeysPreChecksPrim acceptKeysPreChecks
  refine (SimPure.primQ P _).bind <| (SimPure.primQ P _).bind <|
    (SimPure.primQ P _).bind <| (SimPure.primQ P _).bind ?_
  have h4 : SimPure (C := C) P
      (match inp.hdr.opkId?, inp.opkBSk? with
       | none, none => pure true
       | some _, some opkSk =>
         primChalQ (.x25519 opkSk inp.hdr.ekAPk) >>= fun dh4 => pure (dh4 != List.replicate 32 0)
       | _, _ => pure false)
      (match inp.hdr.opkId?, inp.opkBSk? with
       | none, none => true
       | some _, some opkSk => P.x25519 opkSk inp.hdr.ekAPk != List.replicate 32 0
       | _, _ => false) := by
    cases inp.hdr.opkId? with
    | none =>
      cases inp.opkBSk? with
      | none => exact SimPure.pure P true
      | some _ => exact SimPure.pure P false
    | some _ =>
      cases inp.opkBSk? with
      | none => exact SimPure.pure P false
      | some _ => exact (SimPure.primQ P _).bind (SimPure.pure P _)
  exact h4.bind (SimPure.pure P _)

/-! ## 4. Linear-query `allTestedCleanHndlPrim` via precomputed `pow8` projections -/

/-- Precomputed `pow8`-projected tuple for an initiator session. -/
structure InitPow8View where
  ikAPk8      : Bytes
  peerIkPk8   : Bytes
  peerSpkPk8  : Bytes
  peerOpkPk8? : Option Bytes
  ekAPk       : Bytes
  peerPqspkPk : Bytes
  kemCt       : Bytes
  tested      : Bool
  revealed    : Bool
  fresh       : Bool
  pqspkHonest : Bool
  deriving DecidableEq, Repr

/-- Precomputed `pow8`-projected tuple for a responder session. -/
structure RespPow8View where
  ikAPk8       : Bytes
  respIkPk8    : Bytes
  spkPk8       : Bytes
  opkPk8?      : Option Bytes
  ekAPk        : Bytes
  pqspkPk      : Bytes
  kemCt        : Bytes
  tested       : Bool
  revealed     : Bool
  senderHonest : Bool
  deriving DecidableEq, Repr

@[expose] def partnerView (s : InitPow8View) (r : RespPow8View) : Bool :=
  s.ikAPk8 == r.ikAPk8 &&
  s.peerIkPk8 == r.respIkPk8 &&
  s.peerSpkPk8 == r.spkPk8 &&
  s.peerOpkPk8? == r.opkPk8? &&
  s.ekAPk == r.ekAPk &&
  s.peerPqspkPk == r.pqspkPk &&
  s.kemCt == r.kemCt

@[expose] def initViewOf {S : Setup} (P : Primitives) (s : KeyIndInitiatorEntry S) : InitPow8View :=
  { ikAPk8 := P.pow8 s.hdr.ikAPk, peerIkPk8 := P.pow8 s.peerIkPk,
    peerSpkPk8 := P.pow8 s.peerSpkPk, peerOpkPk8? := s.peerOpkPk?.map P.pow8,
    ekAPk := s.hdr.ekAPk, peerPqspkPk := s.peerPqspkPk, kemCt := s.hdr.kemCt,
    tested := s.tested, revealed := s.revealed, fresh := s.fresh, pqspkHonest := s.pqspkHonest }

@[expose] def respViewOf {S : Setup} (P : Primitives) (r : KeyIndRespEntry S) : RespPow8View :=
  { ikAPk8 := P.pow8 r.hdr.ikAPk, respIkPk8 := P.pow8 r.respIkPk,
    spkPk8 := P.pow8 r.spkPk, opkPk8? := r.opkPk?.map P.pow8,
    ekAPk := r.hdr.ekAPk, pqspkPk := r.pqspkPk, kemCt := r.hdr.kemCt,
    tested := r.tested, revealed := r.revealed, senderHonest := r.senderHonest }

theorem partnerView_eq_keyIndPartner {S : Setup} (P : Primitives)
    (s : KeyIndInitiatorEntry S) (r : KeyIndRespEntry S) :
    partnerView (initViewOf P s) (respViewOf P r) = keyIndPartner P s r := rfl

@[expose] def initViewPrim {ι : Type} {C : OracleSpec.{0, 0} ι} {S : Setup}
    (s : KeyIndInitiatorEntry S) : OracleComp (PrimBaseSpec + C) InitPow8View :=
  primChalQ (C := C) (.pow8 s.hdr.ikAPk) >>= fun p1 =>
  primChalQ (C := C) (.pow8 s.peerIkPk) >>= fun p2 =>
  primChalQ (C := C) (.pow8 s.peerSpkPk) >>= fun p3 =>
  optPow8Prim s.peerOpkPk? >>= fun p4 =>
  pure (InitPow8View.mk p1 p2 p3 p4 s.hdr.ekAPk s.peerPqspkPk s.hdr.kemCt
    s.tested s.revealed s.fresh s.pqspkHonest)

@[expose] def respViewPrim {ι : Type} {C : OracleSpec.{0, 0} ι} {S : Setup}
    (r : KeyIndRespEntry S) : OracleComp (PrimBaseSpec + C) RespPow8View :=
  primChalQ (C := C) (.pow8 r.hdr.ikAPk) >>= fun p1 =>
  primChalQ (C := C) (.pow8 r.respIkPk) >>= fun p2 =>
  primChalQ (C := C) (.pow8 r.spkPk) >>= fun p3 =>
  optPow8Prim r.opkPk? >>= fun p4 =>
  pure (RespPow8View.mk p1 p2 p3 p4 r.hdr.ekAPk r.pqspkPk r.hdr.kemCt
    r.tested r.revealed r.senderHonest)

@[expose] def allTestedCleanHndlPure (sViews : List InitPow8View) (rViews : List RespPow8View) :
    Bool :=
  sViews.all (fun s =>
    !s.tested ||
      (s.fresh && s.pqspkHonest && !s.revealed &&
        rViews.all (fun r => !(partnerView s r) || (r.senderHonest && !r.revealed)))) &&
  rViews.all (fun r =>
    !r.tested ||
      (!r.revealed && r.senderHonest &&
        (if sViews.any (fun s => partnerView s r) then
           sViews.all (fun s =>
             !(partnerView s r) || (!s.revealed && (s.fresh && s.pqspkHonest)))
         else false)))

theorem allTestedCleanHndlPure_eq {S : Setup} (P : Primitives) (st : KeyIndState S) :
    allTestedCleanHndlPure (st.sessions.map (initViewOf P)) (st.respSessions.map (respViewOf P)) =
      allTestedCleanHndl P st := by
  unfold allTestedCleanHndlPure allTestedCleanHndl isKeyIndInitStillFresh isKeyIndRespStillFresh
    keyIndInitCorruptionClause
  simp only [List.all_map, List.any_map, Function.comp_def, partnerView_eq_keyIndPartner,
    Bool.false_eq_true, ↓reduceIte, Bool.false_and]
  rfl

/-- Primitive-oracle evaluator for `allTestedCleanHndl` using at most `4 * S.N_sess_tot` primitive
queries (linear in session count, not quadratic!). -/
@[expose] def allTestedCleanHndlPrim {ι : Type} {C : OracleSpec.{0, 0} ι} {S : Setup}
    (st : KeyIndState S) : OracleComp (PrimBaseSpec + C) Bool :=
  listMapPrim initViewPrim (st.sessions.take S.N_send_tot) >>= fun sViews =>
  listMapPrim respViewPrim (st.respSessions.take S.N_recv_tot) >>= fun rViews =>
  pure (allTestedCleanHndlPure sViews rViews)

theorem allTestedCleanHndlPrim_bounded {ι : Type} {C : OracleSpec.{0, 0} ι} {S : Setup}
    (st : KeyIndState S) :
    IsPrimRightBounded (allTestedCleanHndlPrim (C := C) st) (4 * S.N_sess_tot) 0 := by
  unfold allTestedCleanHndlPrim
  have hInit : ∀ s : KeyIndInitiatorEntry S, IsPrimRightBounded (initViewPrim (C := C) s) 4 0 :=
    fun s => ((IsPrimRightBounded.primQ _).bind fun _ =>
      (IsPrimRightBounded.primQ _).bind fun _ =>
      (IsPrimRightBounded.primQ _).bind fun _ =>
      (optPow8Prim_bounded _).bind fun _ => IsPrimRightBounded.pure _).mono (by omega) le_rfl
  have hResp : ∀ r : KeyIndRespEntry S, IsPrimRightBounded (respViewPrim (C := C) r) 4 0 :=
    fun r => ((IsPrimRightBounded.primQ _).bind fun _ =>
      (IsPrimRightBounded.primQ _).bind fun _ =>
      (IsPrimRightBounded.primQ _).bind fun _ =>
      (optPow8Prim_bounded _).bind fun _ => IsPrimRightBounded.pure _).mono (by omega) le_rfl
  have h1 := listMapPrim_bounded initViewPrim 4 hInit (st.sessions.take S.N_send_tot)
  have h2 := listMapPrim_bounded respViewPrim 4 hResp (st.respSessions.take S.N_recv_tot)
  have hl1 : (st.sessions.take S.N_send_tot).length ≤ S.N_send_tot := List.length_take_le _ _
  have hl2 : (st.respSessions.take S.N_recv_tot).length ≤ S.N_recv_tot := List.length_take_le _ _
  refine (h1.bind fun _ => h2.bind fun _ => IsPrimRightBounded.pure _).mono ?_ le_rfl
  unfold Setup.N_sess_tot
  omega

theorem allTestedCleanHndlPrim_simPure {ι : Type} {C : OracleSpec.{0, 0} ι} {S : Setup}
    (P : Primitives) (st : KeyIndState S)
    (hS : st.sessions.length ≤ S.N_send_tot) (hR : st.respSessions.length ≤ S.N_recv_tot) :
    SimPure (C := C) P (allTestedCleanHndlPrim st) (allTestedCleanHndl P st) := by
  unfold allTestedCleanHndlPrim
  rw [List.take_of_length_le hS, List.take_of_length_le hR]
  have h1 := listMapPrim_simPure P (initViewPrim (C := C)) (initViewOf P) (fun s => by
    unfold initViewPrim initViewOf
    exact (SimPure.primQ P _).bind <| (SimPure.primQ P _).bind <|
      (SimPure.primQ P _).bind <| (optPow8Prim_simPure P _).bind <| SimPure.pure P _)
    st.sessions
  have h2 := listMapPrim_simPure P (respViewPrim (C := C)) (respViewOf P) (fun r => by
    unfold respViewPrim respViewOf
    exact (SimPure.primQ P _).bind <| (SimPure.primQ P _).bind <|
      (SimPure.primQ P _).bind <| (optPow8Prim_simPure P _).bind <| SimPure.pure P _)
    st.respSessions
  rw [← allTestedCleanHndlPure_eq P st]
  exact h1.bind (h2.bind (SimPure.pure P _))

/-! ## 5. Precomputed collision predicate (zero primitive queries) -/

/-- Pure collision check on precomputed `(kemKeys, ekPks, kemEncs)`. -/
@[expose] def hasBadPrecompTable (S : Setup)
    (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (ekPks : Fin S.N_send_tot → Bytes)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes)) : Bool :=
  ((List.finRange S.N_spk_tot).any fun b₁ =>
    (List.finRange S.N_spk_tot).any fun b₂ =>
      decide (b₁.val < b₂.val) && ((kemKeys b₁).1 == (kemKeys b₂).1)) ||
  ((List.finRange S.N_send_tot).any fun s₁ =>
    (List.finRange S.N_send_tot).any fun s₂ =>
      decide (s₁.val < s₂.val) && (ekPks s₁ == ekPks s₂)) ||
  ((List.finRange S.N_spk_tot).any fun b =>
    (List.finRange S.N_send_tot).any fun s₁ =>
      (List.finRange S.N_send_tot).any fun s₂ =>
        decide (s₁.val < s₂.val) &&
          match (kemEncs (pairFlatIdx S b s₁)).map Prod.snd,
                (kemEncs (pairFlatIdx S b s₂)).map Prod.snd with
          | some ct₁, some ct₂ => ct₁ == ct₂
          | _, _ => false)

theorem hasBadPrecompTable_eq_badHndlTable {S : Setup} (P : Primitives) (tbl : HndlTables S)
    (ekPks : Fin S.N_send_tot → Bytes)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (hEk : ∀ s, ekPks s = P.x25519Base (tbl.ekSks s))
    (hEnc : ∀ b s, kemEncs (pairFlatIdx S b s) = kemEncAt P tbl b s) :
    hasBadPrecompTable S tbl.kemKeys ekPks kemEncs = badHndlTable P tbl := by
  unfold hasBadPrecompTable badHndlTable hasPkCollision hasEkCollision hasCtCollision kemCtAt
  simp_rw [hEk, hEnc]
  rfl

/-! ## 6. State-length invariant `StateLenInv` -/

/-- Flat index of an OPK entry `(u, j, o)` in `Fin S.N_opk_tot`. -/
@[expose] def opkFlatIdx (S : Setup) (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) :
    Fin S.N_opk_tot :=
  ⟨(spkFlatIdx S u j).val * S.N_opk + o.val, by
    unfold Setup.N_opk_tot
    calc (spkFlatIdx S u j).val * S.N_opk + o.val
        < (spkFlatIdx S u j).val * S.N_opk + S.N_opk := Nat.add_lt_add_left o.isLt _
      _ = ((spkFlatIdx S u j).val + 1) * S.N_opk := by ring
      _ ≤ S.N_spk_tot * S.N_opk := Nat.mul_le_mul_right S.N_opk (spkFlatIdx S u j).isLt⟩

/-- Flat index of a responder session slot (`recvOPK` or `recvNoOPK`) in `Fin S.N_recv_tot`. -/
@[expose] def recvSlotIdx {S : Setup} : SessionId S → Option (Fin S.N_recv_tot)
  | .recvOPK k j o =>
    some ⟨(opkFlatIdx S k j o).val, by
      unfold Setup.N_recv_tot; exact Nat.lt_of_lt_of_le (opkFlatIdx S k j o).isLt (Nat.le_add_right _ _)⟩
  | .recvNoOPK k j l =>
    some ⟨S.N_opk_tot + ((spkFlatIdx S k j).val * S.N_no_opk + l.val), by
      unfold Setup.N_recv_tot Setup.N_no_opk_tot
      have h1 : (spkFlatIdx S k j).val * S.N_no_opk + l.val < S.N_spk_tot * S.N_no_opk := by
        calc (spkFlatIdx S k j).val * S.N_no_opk + l.val
            < (spkFlatIdx S k j).val * S.N_no_opk + S.N_no_opk := Nat.add_lt_add_left l.isLt _
          _ = ((spkFlatIdx S k j).val + 1) * S.N_no_opk := by ring
          _ ≤ S.N_spk_tot * S.N_no_opk := Nat.mul_le_mul_right S.N_no_opk (spkFlatIdx S k j).isLt
      omega⟩
  | _ => none

theorem opkFlatIdx_inj (S : Setup) {u₁ u₂ : Fin S.N_id} {j₁ j₂ : Fin S.N_recv} {o₁ o₂ : Fin S.N_opk}
    (h : opkFlatIdx S u₁ j₁ o₁ = opkFlatIdx S u₂ j₂ o₂) :
    u₁ = u₂ ∧ j₁ = j₂ ∧ o₁ = o₂ := by
  have hval : (spkFlatIdx S u₁ j₁).val * S.N_opk + o₁.val =
      (spkFlatIdx S u₂ j₂).val * S.N_opk + o₂.val := congrArg Fin.val h
  have hpos : 0 < S.N_opk := Nat.lt_of_le_of_lt (Nat.zero_le _) o₁.isLt
  have hb : (spkFlatIdx S u₁ j₁).val = (spkFlatIdx S u₂ j₂).val := by
    have h1 : ((spkFlatIdx S u₁ j₁).val * S.N_opk + o₁.val) / S.N_opk = (spkFlatIdx S u₁ j₁).val := by
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt o₁.isLt, Nat.add_zero]
    have h2 : ((spkFlatIdx S u₂ j₂).val * S.N_opk + o₂.val) / S.N_opk = (spkFlatIdx S u₂ j₂).val := by
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt o₂.isLt, Nat.add_zero]
    rw [← h1, hval, h2]
  have ho : o₁ = o₂ := Fin.ext (Nat.add_left_cancel (hb ▸ hval))
  obtain ⟨hu, hj⟩ := spkFlatIdx_inj S u₁ u₂ j₁ j₂ (Fin.ext hb)
  exact ⟨hu, hj, ho⟩

theorem recvSlotIdx_inj {S : Setup} {sid₁ sid₂ : SessionId S} {idx : Fin S.N_recv_tot}
    (h1 : recvSlotIdx sid₁ = some idx) (h2 : recvSlotIdx sid₂ = some idx) :
    sid₁ = sid₂ := by
  cases sid₁ <;> cases sid₂ <;> simp only [recvSlotIdx, Option.some.injEq, reduceCtorEq] at h1 h2
  · rename_i k₁ j₁ o₁ k₂ j₂ o₂
    have hval : (opkFlatIdx S k₁ j₁ o₁).val = (opkFlatIdx S k₂ j₂ o₂).val := by
      have := congrArg Fin.val (h1.trans h2.symm)
      dsimp only at this
      exact this
    obtain ⟨rfl, rfl, rfl⟩ := opkFlatIdx_inj S (Fin.ext hval)
    rfl
  · rename_i k₁ j₁ o₁ _ _ _
    have hval := congrArg Fin.val (h1.trans h2.symm)
    dsimp only at hval
    have hlt := (opkFlatIdx S k₁ j₁ o₁).isLt
    omega
  · rename_i _ _ _ k₂ j₂ o₂
    have hval := congrArg Fin.val (h1.trans h2.symm)
    dsimp only at hval
    have hlt := (opkFlatIdx S k₂ j₂ o₂).isLt
    omega
  · rename_i k₁ j₁ l₁ k₂ j₂ l₂
    have hval0 := congrArg Fin.val (h1.trans h2.symm)
    dsimp only at hval0
    have hval : (spkFlatIdx S k₁ j₁).val * S.N_no_opk + l₁.val =
        (spkFlatIdx S k₂ j₂).val * S.N_no_opk + l₂.val := by omega
    have hpos : 0 < S.N_no_opk := Nat.lt_of_le_of_lt (Nat.zero_le _) l₁.isLt
    have hb : (spkFlatIdx S k₁ j₁).val = (spkFlatIdx S k₂ j₂).val := by
      have ha : ((spkFlatIdx S k₁ j₁).val * S.N_no_opk + l₁.val) / S.N_no_opk =
          (spkFlatIdx S k₁ j₁).val := by
        rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt l₁.isLt, Nat.add_zero]
      have hb' : ((spkFlatIdx S k₂ j₂).val * S.N_no_opk + l₂.val) / S.N_no_opk =
          (spkFlatIdx S k₂ j₂).val := by
        rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt l₂.isLt, Nat.add_zero]
      rw [← ha, hval, hb']
    have hl : l₁ = l₂ := Fin.ext (Nat.add_left_cancel (hb ▸ hval))
    obtain ⟨rfl, rfl⟩ := spkFlatIdx_inj S k₁ k₂ j₁ j₂ (Fin.ext hb)
    rw [hl]

/-- Generic pigeonhole length bound for duplicate-free lists injecting into `Fin n`. -/
theorem length_le_of_nodup_fin {α : Type} {n : ℕ} (l : List α) (f : α → Option (Fin n))
    (hSome : ∀ a ∈ l, (f a).isSome = true)
    (hInj : ∀ a₁ a₂, a₁ ∈ l → a₂ ∈ l → f a₁ = f a₂ → a₁ = a₂)
    (hNodup : l.Nodup) : l.length ≤ n := by
  have hFilt : ∀ (xs : List α), (∀ a ∈ xs, (f a).isSome = true) →
      (∀ a₁ a₂, a₁ ∈ xs → a₂ ∈ xs → f a₁ = f a₂ → a₁ = a₂) → xs.Nodup →
      (xs.filterMap f).length = xs.length ∧ (xs.filterMap f).Nodup := by
    intro xs hS hI hN
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hN
      obtain ⟨hLen, hNd⟩ := ih (fun a ha => hS a (List.mem_cons_of_mem _ ha))
        (fun a₁ a₂ h1 h2 => hI a₁ a₂ (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2)) hN.2
      have hxS := hS x List.mem_cons_self
      cases hfx : f x with
      | none => simp [hfx] at hxS
      | some idx =>
        simp only [List.filterMap_cons, hfx, List.length_cons, List.nodup_cons, hLen, hNd,
          and_true, true_and]
        intro hMem
        rcases List.mem_filterMap.mp hMem with ⟨y, hy, hfy⟩
        have hxy : x = y := hI x y List.mem_cons_self (List.mem_cons_of_mem _ hy) (hfx.trans hfy.symm)
        exact hN.1 (hxy ▸ hy)
  obtain ⟨hLen, hNd⟩ := hFilt l hSome hInj hNodup
  calc l.length = (l.filterMap f).length := hLen.symm
    _ = (l.filterMap f).toFinset.card := (List.toFinset_card_of_nodup hNd).symm
    _ ≤ Finset.univ.card := Finset.card_le_univ _
    _ = n := by simp

/-- Structural invariant on `KeyIndState S` guaranteeing exact `Setup`-bounded lengths on every list
plus `advKeys.length ≤ q`. -/
structure StateLenInv (S : Setup) (q : ℕ) (st : KeyIndState S) : Prop where
  prins_lt    : ∀ p ∈ st.principals, p.1 < S.N_id
  prins_nd    : (st.principals.map Prod.fst).Nodup
  spks_lt     : ∀ e ∈ st.spkBundles, e.1.1 < S.N_id ∧ e.1.2 < S.N_recv
  spks_nd     : (st.spkBundles.map Prod.fst).Nodup
  opks_lt     : ∀ e ∈ st.opkEntries, e.1.1 < S.N_id ∧ e.1.2.1 < S.N_recv ∧ e.1.2.2 < S.N_opk
  opks_nd     : (st.opkEntries.map Prod.fst).Nodup
  sess_slot   : ∀ s ∈ st.sessions, (sendSlotIdx s.sid).isSome = true
  sess_nd     : (st.sessions.map (·.sid)).Nodup
  resp_slot   : ∀ r ∈ st.respSessions, (recvSlotIdx r.sid).isSome = true
  resp_nd     : (st.respSessions.map (·.sid)).Nodup
  resp_used   : ∀ r ∈ st.respSessions,
    match r.sid with
    | .recvOPK k j o   => (k.val, j.val, o.val) ∈ st.usedRecvOPK
    | .recvNoOPK k j l => (k.val, j.val, l.val) ∈ st.usedRecvNoOPK
    | _                => False
  adv_len     : st.advKeys.length ≤ q

theorem stateLenInv_empty (S : Setup) (secb : Bool) (q : ℕ) :
    StateLenInv S q (KeyIndState.empty S secb) where
  prins_lt := by simp [KeyIndState.empty]
  prins_nd := by simp [KeyIndState.empty]
  spks_lt := by simp [KeyIndState.empty]
  spks_nd := by simp [KeyIndState.empty]
  opks_lt := by simp [KeyIndState.empty]
  opks_nd := by simp [KeyIndState.empty]
  sess_slot := by simp [KeyIndState.empty]
  sess_nd := by simp [KeyIndState.empty]
  resp_slot := by simp [KeyIndState.empty]
  resp_nd := by simp [KeyIndState.empty]
  resp_used := by simp [KeyIndState.empty]
  adv_len := by simp [KeyIndState.empty]

theorem StateLenInv.mono {S : Setup} {q₁ q₂ : ℕ} {st : KeyIndState S}
    (h : StateLenInv S q₁ st) (hq : q₁ ≤ q₂) : StateLenInv S q₂ st :=
  { h with adv_len := h.adv_len.trans hq }

theorem StateLenInv.prins_len {S : Setup} {q : ℕ} {st : KeyIndState S}
    (h : StateLenInv S q st) : st.principals.length ≤ S.N_id := by
  have h1 := length_le_of_nodup_fin (st.principals.map Prod.fst)
    (fun k => if hk : k < S.N_id then some ⟨k, hk⟩ else none)
    (fun k hk => by
      rcases List.mem_map.mp hk with ⟨p, hp, rfl⟩
      simp [h.prins_lt p hp])
    (fun k₁ k₂ hk₁ hk₂ heq => by
      rcases List.mem_map.mp hk₁ with ⟨p₁, hp₁, rfl⟩
      rcases List.mem_map.mp hk₂ with ⟨p₂, hp₂, rfl⟩
      simp only [h.prins_lt p₁ hp₁, h.prins_lt p₂ hp₂, ↓reduceDIte, Option.some.injEq, Fin.mk.injEq] at heq
      exact heq)
    h.prins_nd
  simpa using h1

theorem StateLenInv.spks_len {S : Setup} {q : ℕ} {st : KeyIndState S}
    (h : StateLenInv S q st) : st.spkBundles.length ≤ S.N_spk_tot := by
  have h1 := length_le_of_nodup_fin (st.spkBundles.map Prod.fst)
    (fun p => if hp : p.1 < S.N_id ∧ p.2 < S.N_recv then
        some (spkFlatIdx S ⟨p.1, hp.1⟩ ⟨p.2, hp.2⟩) else none)
    (fun p hp => by
      rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
      simp [h.spks_lt e he])
    (fun p₁ p₂ hp₁ hp₂ heq => by
      rcases List.mem_map.mp hp₁ with ⟨e₁, he₁, rfl⟩
      rcases List.mem_map.mp hp₂ with ⟨e₂, he₂, rfl⟩
      simp only [h.spks_lt e₁ he₁, h.spks_lt e₂ he₂, and_self, ↓reduceDIte, Option.some.injEq] at heq
      obtain ⟨hu, hj⟩ := spkFlatIdx_inj S _ _ _ _ heq
      exact Prod.ext (congrArg Fin.val hu) (congrArg Fin.val hj))
    h.spks_nd
  simpa using h1

theorem StateLenInv.opks_len {S : Setup} {q : ℕ} {st : KeyIndState S}
    (h : StateLenInv S q st) : st.opkEntries.length ≤ S.N_opk_tot := by
  have h1 := length_le_of_nodup_fin (st.opkEntries.map Prod.fst)
    (fun p => if hp : p.1 < S.N_id ∧ p.2.1 < S.N_recv ∧ p.2.2 < S.N_opk then
        some (opkFlatIdx S ⟨p.1, hp.1⟩ ⟨p.2.1, hp.2.1⟩ ⟨p.2.2, hp.2.2⟩) else none)
    (fun p hp => by
      rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
      simp [h.opks_lt e he])
    (fun p₁ p₂ hp₁ hp₂ heq => by
      rcases List.mem_map.mp hp₁ with ⟨e₁, he₁, rfl⟩
      rcases List.mem_map.mp hp₂ with ⟨e₂, he₂, rfl⟩
      have h1' := h.opks_lt e₁ he₁
      have h2' := h.opks_lt e₂ he₂
      simp only [h1', h2', and_self, ↓reduceDIte, Option.some.injEq] at heq
      obtain ⟨hu, hj, ho⟩ := opkFlatIdx_inj S heq
      exact Prod.ext (congrArg Fin.val hu) (Prod.ext (congrArg Fin.val hj) (congrArg Fin.val ho)))
    h.opks_nd
  simpa using h1

theorem StateLenInv.sess_len {S : Setup} {q : ℕ} {st : KeyIndState S}
    (h : StateLenInv S q st) : st.sessions.length ≤ S.N_send_tot := by
  have h1 := length_le_of_nodup_fin (st.sessions.map (·.sid)) sendSlotIdx
    (fun sid hsid => by
      rcases List.mem_map.mp hsid with ⟨s, hs, rfl⟩
      exact h.sess_slot s hs)
    (fun sid₁ sid₂ hsid₁ hsid₂ heq => by
      rcases List.mem_map.mp hsid₁ with ⟨s₁, hs₁, rfl⟩
      have hSome := h.sess_slot s₁ hs₁
      cases hidx : sendSlotIdx s₁.sid with
      | none => simp [hidx] at hSome
      | some idx =>
        exact sendSlotIdx_inj hidx (heq.symm.trans hidx))
    h.sess_nd
  simpa using h1

theorem StateLenInv.resp_len {S : Setup} {q : ℕ} {st : KeyIndState S}
    (h : StateLenInv S q st) : st.respSessions.length ≤ S.N_recv_tot := by
  have h1 := length_le_of_nodup_fin (st.respSessions.map (·.sid)) recvSlotIdx
    (fun sid hsid => by
      rcases List.mem_map.mp hsid with ⟨r, hr, rfl⟩
      exact h.resp_slot r hr)
    (fun sid₁ sid₂ hsid₁ hsid₂ heq => by
      rcases List.mem_map.mp hsid₁ with ⟨r₁, hr₁, rfl⟩
      have hSome := h.resp_slot r₁ hr₁
      cases hidx : recvSlotIdx r₁.sid with
      | none => simp [hidx] at hSome
      | some idx =>
        exact recvSlotIdx_inj hidx (heq.symm.trans hidx))
    h.resp_nd
  simpa using h1

/-! ## 7. Shared primitive-oracle steps and `StateLenInv` preservation -/

/-- Per-query primitive budget constant inside `hndlRedPrimBudget`. -/
@[expose] def hndlStepPrimBudget (S : Setup) (b : QueryBudget) : ℕ :=
  16 * (S.N_dh + S.N_sess_tot + b.q_total) + 32

/-- Shared primitive-oracle handler for all queries whose behavior is identical across the HNDL
`KemIndCca` and `HkdfPrf` reductions (`initPrin`, `corruptIK`, `genSPK` given precomputed
`kemKeys`, `genOPK`, `testSession`, `roQuery`, `revealDhSecrets`, `revealSessionKey`,
`registerKey`, `revealSpkSk`). -/
@[expose] def commonStepPrim {ι : Type} {C : OracleSpec.{0, 0} ι} (S : Setup)
    (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (q : KeyIndQuery S) (st : KeyIndState S) :
    OracleComp (PrimBaseSpec + C) (KeyIndResponse × KeyIndState S) :=
  match q with
  | .initPrin u =>
    if st.principals.any (fun (idx, _) => idx == u.val) then
      pure (.noneResp, st)
    else
      embedUnifTo (C := C) sampleScalar32 >>= fun secIKA0 =>
      primChalQ (C := C) (.x25519Base secIKA0) >>= fun ikAPk =>
      let entry : PrincipalEntry := {
        secIKA0 := secIKA0, ikAPk := ikAPk,
        secIKAsign := secIKA0, ikSignPk := ikAPk, corrupted := false }
      pure (.initPrinResp ikAPk ikAPk, { st with principals := (u.val, entry) :: st.principals })
  | .corruptIK u =>
    match st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => pure (.noneResp, st)
    | some (_, entry) =>
      let principals' := st.principals.map (fun (idx, e) =>
        if idx == u.val then (idx, { e with corrupted := true }) else (idx, e))
      pure (.corrResp entry.secIKA0 entry.secIKAsign, { st with principals := principals' })
  | .genSPK u j =>
    if st.spkBundles.any (fun (idx, _) => idx == (u.val, j.val)) then
      pure (.noneResp, st)
    else
      match st.principals.find? (fun (idx, _) => idx == u.val) with
      | none => pure (.noneResp, st)
      | some (_, uEntry) =>
        embedUnifTo (C := C) sampleScalar32 >>= fun spkSk =>
        primChalQ (C := C) (.x25519Base spkSk) >>= fun spkPk =>
        embedUnifTo (C := C) sampleRandom64 >>= fun rSpk =>
        primChalQ (C := C) (.sigSign uEntry.secIKAsign (encodeEC spkPk) rSpk) >>= fun spkSig =>
        let (pqspkPk, pqspkSk) := kemKeys (spkFlatIdx S u j)
        embedUnifTo (C := C) sampleRandom64 >>= fun rPq =>
        primChalQ (C := C) (.sigSign uEntry.secIKAsign (encodeKEM pqspkPk) rPq) >>= fun pqspkSig =>
        let bEntry : SpkBundleEntry := {
          spkSk := spkSk, spkPk := spkPk, spkSig := spkSig,
          pqspkSk := pqspkSk, pqspkPk := pqspkPk, pqspkSig := pqspkSig }
        let bundleOut : PreKeyBundleInput := {
          ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := spkPk,
          spkSig := spkSig, opkB? := none, pqspkId := UInt32.ofNat j.val,
          pqspkB := pqspkPk, pqspkSig := pqspkSig }
        pure (.bundleResp bundleOut,
          { st with spkBundles := ((u.val, j.val), bEntry) :: st.spkBundles })
  | .genOPK u j o =>
    if st.opkEntries.any (fun (idx, _) => idx == (u.val, j.val, o.val)) then
      pure (.noneResp, st)
    else
      embedUnifTo (C := C) sampleScalar32 >>= fun opkSk =>
      primChalQ (C := C) (.x25519Base opkSk) >>= fun opkPk =>
      let oEntry : OpkEntry := { opkSk := opkSk, opkPk := opkPk, consumed := false }
      pure (.pkResp opkPk,
        { st with opkEntries := ((u.val, j.val, o.val), oEntry) :: st.opkEntries })
  | .testSession sid =>
    if !isKeyIndSessionTestable st sid then
      pure (.noneResp, st)
    else
      match st.sessions.find? (fun e => e.sid == sid) with
      | some e =>
        let sessions' := st.sessions.map (fun s =>
          if s.sid == sid then { s with tested := true } else s)
        pure (.drKeyResp (if st.secb then e.drKeyReal else e.drKeyRand),
          { st with sessions := sessions' })
      | none =>
        match st.respSessions.find? (fun r => r.sid == sid) with
        | none => pure (.noneResp, st)
        | some r =>
          let respSessions' := st.respSessions.map (fun e =>
            if e.sid == sid then { e with tested := true } else e)
          pure (.drKeyResp (if st.secb then r.drKeyReal else r.drKeyRand),
            { st with respSessions := respSessions' })
  | .roQuery _ => pure (.noneResp, st)
  | .revealDhSecrets =>
    let ikDhSks := st.principals.map (fun (_, e) => e.secIKA0)
    let spkSks  := st.spkBundles.map (fun (_, b) => b.spkSk)
    let opkSks  := st.opkEntries.map (fun (_, o) => o.opkSk)
    let ekSks   := st.sessions.map (fun s => s.ekASk)
    pure (.dhSecretsResp ikDhSks spkSks opkSks ekSks, st)
  | .revealSessionKey sid =>
    match st.sessions.find? (fun e => e.sid == sid) with
    | some e =>
      if e.tested then pure (.noneResp, st)
      else
        let sessions' := st.sessions.map (fun s =>
          if s.sid == sid then { s with revealed := true } else s)
        pure (.drKeyResp e.drKeyReal, { st with sessions := sessions' })
    | none =>
      match st.respSessions.find? (fun r => r.sid == sid) with
      | none => pure (.noneResp, st)
      | some r =>
        if r.tested then pure (.noneResp, st)
        else
          let respSessions' := st.respSessions.map (fun e =>
            if e.sid == sid then { e with revealed := true } else e)
          pure (.drKeyResp r.drKeyReal, { st with respSessions := respSessions' })
  | .registerKey sk =>
    if sk.length != 32 then pure (.noneResp, st)
    else
      primChalQ (C := C) (.x25519Base sk) >>= fun pk =>
      pure (.pkResp pk, { st with advKeys := (sk, pk) :: st.advKeys })
  | .revealSpkSk u j =>
    match st.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) with
    | none => pure (.noneResp, st)
    | some (_, bEntry) =>
      let spkBundles' := st.spkBundles.map (fun (idx, b) =>
        if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b))
      pure (.spkSkResp bEntry.spkSk, { st with spkBundles := spkBundles' })
  | _ => pure (.noneResp, st)

theorem commonStepPrim_bounded {ι : Type} {C : OracleSpec.{0, 0} ι} (S : Setup)
    (kemKeys : Fin S.N_spk_tot → Bytes × Bytes) (q : KeyIndQuery S) (st : KeyIndState S) :
    IsPrimRightBounded (commonStepPrim (C := C) S kemKeys q st) 3 0 := by
  cases q with
  | initPrin u =>
    dsimp only [commonStepPrim]
    refine IsPrimRightBounded.ite _
      (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl)
      (fun _ => ((IsPrimRightBounded.embedUnif _).bind fun _ =>
        (IsPrimRightBounded.primQ _).bind fun _ => IsPrimRightBounded.pure _).mono
        (by omega) le_rfl)
  | corruptIK u =>
    dsimp only [commonStepPrim]
    cases st.principals.find? (fun (idx, _) => idx == u.val) <;>
      exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl
  | genSPK u j =>
    dsimp only [commonStepPrim]
    refine IsPrimRightBounded.ite _
      (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl)
      (fun _ => ?_)
    cases st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl
    | some _ =>
      exact ((IsPrimRightBounded.embedUnif _).bind fun _ =>
        (IsPrimRightBounded.primQ _).bind fun _ =>
        (IsPrimRightBounded.embedUnif _).bind fun _ =>
        (IsPrimRightBounded.primQ _).bind fun _ =>
        (IsPrimRightBounded.embedUnif _).bind fun _ =>
        (IsPrimRightBounded.primQ _).bind fun _ =>
        IsPrimRightBounded.pure _).mono (by omega) le_rfl
  | genOPK u j o =>
    dsimp only [commonStepPrim]
    refine IsPrimRightBounded.ite _
      (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl)
      (fun _ => ((IsPrimRightBounded.embedUnif _).bind fun _ =>
        (IsPrimRightBounded.primQ _).bind fun _ => IsPrimRightBounded.pure _).mono
        (by omega) le_rfl)
  | testSession sid =>
    dsimp only [commonStepPrim]
    refine IsPrimRightBounded.ite _
      (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl)
      (fun _ => ?_)
    cases st.sessions.find? (fun e => e.sid == sid) with
    | some _ => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl
    | none =>
      cases st.respSessions.find? (fun r => r.sid == sid) <;>
        exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl
  | roQuery _ => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl
  | revealDhSecrets => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl
  | revealSessionKey sid =>
    dsimp only [commonStepPrim]
    cases st.sessions.find? (fun e => e.sid == sid) with
    | some _ =>
      exact IsPrimRightBounded.ite _
        (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl)
        (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl)
    | none =>
      cases st.respSessions.find? (fun r => r.sid == sid) with
      | none => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl
      | some _ =>
        exact IsPrimRightBounded.ite _
          (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl)
          (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl)
  | registerKey sk =>
    dsimp only [commonStepPrim]
    refine IsPrimRightBounded.ite _
      (fun _ => (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl)
      (fun _ => ((IsPrimRightBounded.primQ _).bind fun _ =>
        IsPrimRightBounded.pure _).mono (by omega) le_rfl)
  | revealSpkSk u j =>
    dsimp only [commonStepPrim]
    cases st.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) <;>
      exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl
  | _ => exact (IsPrimRightBounded.pure _).mono (Nat.zero_le _) le_rfl

/-- Shared primitive-oracle tail of `initiateOPK`/`initiateNoOPK` once `(ekASk, ekAPk, kemCt,
drKeyReal)` have been computed. -/
@[expose] def finishInitiatePrim {ι : Type} {C : OracleSpec.{0, 0} ι} (S : Setup)
    (sid : SessionId S) (uEntry : PrincipalEntry) (bundle : PreKeyBundleInput)
    (ekASk ekAPk kemCt : Bytes) (drKeyReal : DRKey) (st : KeyIndState S) :
    OracleComp (PrimBaseSpec + C) (KeyIndResponse × KeyIndState S) :=
  let hdr : HandshakeHdr := {
    ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId,
    opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
  isHonestUncorruptedPeerPrim (st.principals.take S.N_id) bundle.ikB >>= fun honestPeer =>
  checkBundleProvenancePrim (st.principals.take S.N_id) (st.spkBundles.take S.N_spk_tot)
    (st.opkEntries.take S.N_opk_tot) bundle >>= fun (spkHon, opkHon, pqspkHon) =>
  let sessEntry : KeyIndInitiatorEntry S := {
    sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB,
    peerSpkPk := bundle.spkB, peerOpkPk? := bundle.opkB?.map Prod.snd,
    peerPqspkPk := bundle.pqspkB, spkHonest := spkHon, opkHonest := opkHon,
    pqspkHonest := pqspkHon, ekASk := ekASk, fresh := honestPeer.isSome,
    drKeyReal := drKeyReal, drKeyRand := drKeyReal, hdr := hdr, tested := false }
  keyIndPartnerRandKeyPrim (st.respSessions.take S.N_recv_tot) sessEntry >>= fun rk? =>
  (match rk? with
   | some dk => pure dk
   | none    => embedUnifTo (C := C) sampleDRKey96) >>= fun drKeyRand =>
  let st' := { st with sessions := { sessEntry with drKeyRand := drKeyRand } :: st.sessions }
  findHonestPrincipalPrim (st.principals.take S.N_id) bundle.ikB >>= fun hp =>
  match hp with
  | some _ => pure (.hdrResp hdr, st')
  | none   => pure (.initUnfreshResp drKeyReal hdr, st')

theorem finishInitiatePrim_bounded {ι : Type} {C : OracleSpec.{0, 0} ι} (S : Setup)
    (sid : SessionId S) (uEntry : PrincipalEntry) (bundle : PreKeyBundleInput)
    (ekASk ekAPk kemCt : Bytes) (drKeyReal : DRKey) (st : KeyIndState S) :
    IsPrimRightBounded
      (finishInitiatePrim (C := C) S sid uEntry bundle ekASk ekAPk kemCt drKeyReal st)
      (3 * S.N_id + S.N_spk_tot + S.N_opk_tot + 8 * S.N_recv_tot + 5) 0 := by
  unfold finishInitiatePrim
  have hlP : (st.principals.take S.N_id).length ≤ S.N_id := List.length_take_le _ _
  have hlS : (st.spkBundles.take S.N_spk_tot).length ≤ S.N_spk_tot := List.length_take_le _ _
  have hlO : (st.opkEntries.take S.N_opk_tot).length ≤ S.N_opk_tot := List.length_take_le _ _
  have hlR : (st.respSessions.take S.N_recv_tot).length ≤ S.N_recv_tot := List.length_take_le _ _
  refine ((isHonestUncorruptedPeerPrim_bounded (st.principals.take S.N_id) bundle.ikB).bind fun _ =>
    (checkBundleProvenancePrim_bounded (st.principals.take S.N_id)
      (st.spkBundles.take S.N_spk_tot) (st.opkEntries.take S.N_opk_tot) bundle).bind fun _ =>
    (keyIndPartnerRandKeyPrim_bounded (st.respSessions.take S.N_recv_tot) _).bind
      (p₂ := (st.principals.take S.N_id).length + 1) (r₂ := 0) fun rk? => ?_).mono ?_ le_rfl
  · have hRk : IsPrimRightBounded
        (match rk? with
         | some dk => pure dk
         | none    => embedUnifTo (C := C) sampleDRKey96) 0 0 := by
      cases rk? with
      | some dk => exact IsPrimRightBounded.pure dk
      | none    => exact IsPrimRightBounded.embedUnif sampleDRKey96
    refine (hRk.bind (p₂ := (st.principals.take S.N_id).length + 1) (r₂ := 0) fun _ => ?_).mono
      (by omega) le_rfl
    refine ((findHonestPrincipalPrim_bounded (st.principals.take S.N_id) bundle.ikB).bind
      (p₂ := 0) (r₂ := 0) fun hp => ?_).mono (by omega) le_rfl
    cases hp <;> exact IsPrimRightBounded.pure _
  · omega

/-- Pure target `ProbComp` corresponding to `finishInitiatePrim`. -/
@[expose] def finishInitiateProb (S : Setup) (P : Primitives)
    (sid : SessionId S) (uEntry : PrincipalEntry) (bundle : PreKeyBundleInput)
    (ekASk kemCt : Bytes) (drKeyReal : DRKey) (st : KeyIndState S) :
    ProbComp (KeyIndResponse × KeyIndState S) :=
  let ekAPk := P.x25519Base ekASk
  let hdr : HandshakeHdr := {
    ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId,
    opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
  let honestPeer := isHonestUncorruptedPeer P st.principals bundle.ikB
  let (spkHon, opkHon, pqspkHon) :=
    checkBundleProvenance P st.principals st.spkBundles st.opkEntries bundle
  let sessEntry : KeyIndInitiatorEntry S := {
    sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB,
    peerSpkPk := bundle.spkB, peerOpkPk? := bundle.opkB?.map Prod.snd,
    peerPqspkPk := bundle.pqspkB, spkHonest := spkHon, opkHonest := opkHon,
    pqspkHonest := pqspkHon, ekASk := ekASk, fresh := honestPeer.isSome,
    drKeyReal := drKeyReal, drKeyRand := drKeyReal, hdr := hdr, tested := false }
  (match keyIndPartnerRandKey? P st.respSessions sessEntry with
   | some dk => pure dk
   | none    => sampleDRKey96) >>= fun drKeyRand =>
  let st' := { st with sessions := { sessEntry with drKeyRand := drKeyRand } :: st.sessions }
  match findHonestPrincipal P st.principals bundle.ikB with
  | some _ => pure (.hdrResp hdr, st')
  | none   => pure (.initUnfreshResp drKeyReal hdr, st')

theorem finishInitiatePrim_simProb {ι : Type} {C : OracleSpec.{0, 0} ι} {S : Setup}
    (P : Primitives) (sid : SessionId S) (uEntry : PrincipalEntry) (bundle : PreKeyBundleInput)
    (ekASk ekAPk kemCt : Bytes) (hEk : ekAPk = P.x25519Base ekASk)
    (drKeyReal : DRKey) (st : KeyIndState S) {q : ℕ} (hInv : StateLenInv S q st) :
    SimProb (C := C) P
      (finishInitiatePrim S sid uEntry bundle ekASk ekAPk kemCt drKeyReal st)
      (finishInitiateProb S P sid uEntry bundle ekASk kemCt drKeyReal st) := by
  subst hEk
  unfold finishInitiatePrim finishInitiateProb
  rw [List.take_of_length_le hInv.prins_len, List.take_of_length_le hInv.spks_len,
    List.take_of_length_le hInv.opks_len, List.take_of_length_le hInv.resp_len]
  refine SimProb.bind_pure (isHonestUncorruptedPeerPrim_simPure P st.principals bundle.ikB) ?_
  refine SimProb.bind_pure
    (checkBundleProvenancePrim_simPure P st.principals st.spkBundles st.opkEntries bundle) ?_
  let hdr : HandshakeHdr := {
    ikAPk := uEntry.ikAPk, ekAPk := P.x25519Base ekASk, spkId := bundle.spkId,
    opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
  let honestPeer := isHonestUncorruptedPeer P st.principals bundle.ikB
  let prov := checkBundleProvenance P st.principals st.spkBundles st.opkEntries bundle
  let sessEntry : KeyIndInitiatorEntry S := {
    sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB,
    peerSpkPk := bundle.spkB, peerOpkPk? := bundle.opkB?.map Prod.snd,
    peerPqspkPk := bundle.pqspkB, spkHonest := prov.1, opkHonest := prov.2.1,
    pqspkHonest := prov.2.2, ekASk := ekASk, fresh := honestPeer.isSome,
    drKeyReal := drKeyReal, drKeyRand := drKeyReal, hdr := hdr, tested := false }
  refine SimProb.bind_pure (keyIndPartnerRandKeyPrim_simPure P st.respSessions sessEntry) ?_
  have hRand : SimProb (C := C) P
      (match keyIndPartnerRandKey? P st.respSessions sessEntry with
       | some dk => pure dk
       | none    => embedUnifTo sampleDRKey96)
      (match keyIndPartnerRandKey? P st.respSessions sessEntry with
       | some dk => pure dk
       | none    => sampleDRKey96) := by
    cases keyIndPartnerRandKey? P st.respSessions sessEntry with
    | none => exact SimProb.embedUnif P sampleDRKey96
    | some dk => exact SimProb.pure P dk
  refine hRand.bind fun drKeyRand => ?_
  refine SimProb.bind_pure (findHonestPrincipalPrim_simPure P st.principals bundle.ikB) ?_
  cases findHonestPrincipal P st.principals bundle.ikB <;> exact SimProb.pure P _

/-! ## 8. Preservation of `StateLenInv` on every transition -/

@[expose] def dummyUnitImpl : QueryImpl (fun (_ : Unit) => Unit) ProbComp := fun _ => pure ()

theorem stateLenInv_commonStep {S : Setup} {P : Primitives} {q : ℕ}
    {kemKeys : Fin S.N_spk_tot → Bytes × Bytes}
    {query : KeyIndQuery S} {st : KeyIndState S} (hInv : StateLenInv S q st)
    (hNonInitAcc : ∀ u i b, query ≠ .initiateOPK u i b)
    (hNonInitNo : ∀ u i b, query ≠ .initiateNoOPK u i b)
    (hNonAcc : ∀ k j o h, query ≠ .acceptOPK k j o h)
    (hNonAccNo : ∀ k j l h, query ≠ .acceptNoOPK k j l h)
    {p : KeyIndResponse × KeyIndState S}
    (hp : p ∈ support (simulateQ (primBaseImpl P + dummyUnitImpl)
      (commonStepPrim (C := fun (_ : Unit) => Unit) S kemKeys query st))) :
    StateLenInv S (q + 1) p.2 := by
  have hMono : StateLenInv S (q + 1) st := hInv.mono (Nat.le_succ q)
  cases query with
  | initPrin u =>
    dsimp only [commonStepPrim] at hp
    cases hAny : st.principals.any (fun (idx, _) => idx == u.val)
    · simp only [hAny, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
        simulateQ_embedUnifTo, mem_support_bind_iff] at hp
      rcases hp with ⟨sec, _, _, _, hp⟩
      simp only [simulateQ_pure, mem_support_pure_iff] at hp
      subst hp
      refine { hMono with
        prins_lt := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact u.isLt
          · exact hInv.prins_lt x hx
        prins_nd := ?_ }
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hMem => ?_, hInv.prins_nd⟩
      rcases List.mem_map.mp hMem with ⟨e, he, heEq⟩
      have hT : st.principals.any (fun (idx, _) => idx == u.val) = true :=
        List.any_eq_true.mpr ⟨e, he, by simp [heEq]⟩
      rw [hAny] at hT; exact Bool.false_ne_true hT
    · simp only [hAny, ↓reduceIte, simulateQ_pure, mem_support_pure_iff] at hp
      subst hp; exact hMono
  | corruptIK u =>
    dsimp only [commonStepPrim] at hp
    cases hFind : st.principals.find? (fun (idx, _) => idx == u.val) with
    | none =>
      simp only [hFind, simulateQ_pure, mem_support_pure_iff] at hp
      subst hp; exact hMono
    | some e =>
      simp only [hFind, simulateQ_pure, mem_support_pure_iff] at hp
      subst hp
      have hFst : (st.principals.map (fun (idx, e) =>
          if idx == u.val then (idx, { e with corrupted := true }) else (idx, e))).map Prod.fst =
          st.principals.map Prod.fst := by
        rw [List.map_map]; refine List.map_congr_left fun x _ => ?_
        dsimp only [Function.comp_def]; split_ifs <;> rfl
      refine { hMono with
        prins_lt := fun x hx => by
          rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
          split_ifs <;> exact hInv.prins_lt y hy
        prins_nd := hFst ▸ hInv.prins_nd }
  | genSPK u j =>
    dsimp only [commonStepPrim] at hp
    cases hAny : st.spkBundles.any (fun (idx, _) => idx == (u.val, j.val))
    · simp only [hAny, Bool.false_eq_true, ↓reduceIte] at hp
      cases hFind : st.principals.find? (fun (idx, _) => idx == u.val) with
      | none =>
        simp only [hFind, simulateQ_pure, mem_support_pure_iff] at hp
        subst hp; exact hMono
      | some pr =>
        simp only [hFind, simulateQ_bind, simulateQ_embedUnifTo, mem_support_bind_iff] at hp
        rcases hp with ⟨spkSk, _, _, _, _, _, _, _, _, _, _, _, hp⟩
        simp only [simulateQ_pure, mem_support_pure_iff] at hp
        subst hp
        refine { hMono with
          spks_lt := fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨u.isLt, j.isLt⟩
            · exact hInv.spks_lt x hx
          spks_nd := ?_ }
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hMem => ?_, hInv.spks_nd⟩
        rcases List.mem_map.mp hMem with ⟨e, he, heEq⟩
        have hT : st.spkBundles.any (fun (idx, _) => idx == (u.val, j.val)) = true :=
          List.any_eq_true.mpr ⟨e, he, by simp [heEq]⟩
        rw [hAny] at hT; exact Bool.false_ne_true hT
    · simp only [hAny, ↓reduceIte, simulateQ_pure, mem_support_pure_iff] at hp
      subst hp; exact hMono
  | genOPK u j o =>
    dsimp only [commonStepPrim] at hp
    cases hAny : st.opkEntries.any (fun (idx, _) => idx == (u.val, j.val, o.val))
    · simp only [hAny, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
        simulateQ_embedUnifTo, mem_support_bind_iff] at hp
      rcases hp with ⟨opkSk, _, _, _, hp⟩
      simp only [simulateQ_pure, mem_support_pure_iff] at hp
      subst hp
      refine { hMono with
        opks_lt := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨u.isLt, j.isLt, o.isLt⟩
          · exact hInv.opks_lt x hx
        opks_nd := ?_ }
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hMem => ?_, hInv.opks_nd⟩
      rcases List.mem_map.mp hMem with ⟨e, he, heEq⟩
      have hT : st.opkEntries.any (fun (idx, _) => idx == (u.val, j.val, o.val)) = true :=
        List.any_eq_true.mpr ⟨e, he, by simp [heEq]⟩
      rw [hAny] at hT; exact Bool.false_ne_true hT
    · simp only [hAny, ↓reduceIte, simulateQ_pure, mem_support_pure_iff] at hp
      subst hp; exact hMono
  | testSession sid =>
    dsimp only [commonStepPrim] at hp
    cases hT : isKeyIndSessionTestable st sid
    · simp only [hT, Bool.not_false, ↓reduceIte, simulateQ_pure, mem_support_pure_iff] at hp
      subst hp; exact hMono
    · simp only [hT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
      cases hf1 : st.sessions.find? (fun e => e.sid == sid) with
      | some e =>
        simp only [hf1, simulateQ_pure, mem_support_pure_iff] at hp
        subst hp
        have hSids : (st.sessions.map (fun s =>
            if s.sid == sid then { s with tested := true } else s)).map (·.sid) =
            st.sessions.map (·.sid) := by
          rw [List.map_map]; refine List.map_congr_left fun s _ => ?_
          dsimp only [Function.comp_def]; split_ifs <;> rfl
        refine { hMono with
          sess_slot := fun s hs => by
            rcases List.mem_map.mp hs with ⟨s₀, hs₀, rfl⟩
            split_ifs <;> exact hInv.sess_slot s₀ hs₀
          sess_nd := hSids ▸ hInv.sess_nd }
      | none =>
        simp only [hf1] at hp
        cases hf2 : st.respSessions.find? (fun r => r.sid == sid) with
        | none =>
          simp only [hf2, simulateQ_pure, mem_support_pure_iff] at hp
          subst hp; exact hMono
        | some r =>
          simp only [hf2, simulateQ_pure, mem_support_pure_iff] at hp
          subst hp
          have hSids : (st.respSessions.map (fun e =>
              if e.sid == sid then { e with tested := true } else e)).map (·.sid) =
              st.respSessions.map (·.sid) := by
            rw [List.map_map]; refine List.map_congr_left fun e _ => ?_
            dsimp only [Function.comp_def]; split_ifs <;> rfl
          refine { hMono with
            resp_slot := fun e he => by
              rcases List.mem_map.mp he with ⟨e₀, he₀, rfl⟩
              split_ifs <;> exact hInv.resp_slot e₀ he₀
            resp_nd := hSids ▸ hInv.resp_nd
            resp_used := fun e he => by
              rcases List.mem_map.mp he with ⟨e₀, he₀, rfl⟩
              split_ifs <;> exact hInv.resp_used e₀ he₀ }
  | roQuery _ =>
    simp only [commonStepPrim, simulateQ_pure, mem_support_pure_iff] at hp
    subst hp; exact hMono
  | revealDhSecrets =>
    simp only [commonStepPrim, simulateQ_pure, mem_support_pure_iff] at hp
    subst hp; exact hMono
  | revealSessionKey sid =>
    dsimp only [commonStepPrim] at hp
    cases hf1 : st.sessions.find? (fun e => e.sid == sid) with
    | some e =>
      simp only [hf1] at hp
      cases hTest : e.tested
      · simp only [hTest, Bool.false_eq_true, ↓reduceIte, simulateQ_pure,
          mem_support_pure_iff] at hp
        subst hp
        have hSids : (st.sessions.map (fun s =>
            if s.sid == sid then { s with revealed := true } else s)).map (·.sid) =
            st.sessions.map (·.sid) := by
          rw [List.map_map]; refine List.map_congr_left fun s _ => ?_
          dsimp only [Function.comp_def]; split_ifs <;> rfl
        refine { hMono with
          sess_slot := fun s hs => by
            rcases List.mem_map.mp hs with ⟨s₀, hs₀, rfl⟩
            split_ifs <;> exact hInv.sess_slot s₀ hs₀
          sess_nd := hSids ▸ hInv.sess_nd }
      · simp only [hTest, ↓reduceIte, simulateQ_pure, mem_support_pure_iff] at hp
        subst hp; exact hMono
    | none =>
      simp only [hf1] at hp
      cases hf2 : st.respSessions.find? (fun r => r.sid == sid) with
      | none =>
        simp only [hf2, simulateQ_pure, mem_support_pure_iff] at hp
        subst hp; exact hMono
      | some r =>
        simp only [hf2] at hp
        cases hTest : r.tested
        · simp only [hTest, Bool.false_eq_true, ↓reduceIte, simulateQ_pure,
            mem_support_pure_iff] at hp
          subst hp
          have hSids : (st.respSessions.map (fun e =>
              if e.sid == sid then { e with revealed := true } else e)).map (·.sid) =
              st.respSessions.map (·.sid) := by
            rw [List.map_map]; refine List.map_congr_left fun e _ => ?_
            dsimp only [Function.comp_def]; split_ifs <;> rfl
          refine { hMono with
            resp_slot := fun e he => by
              rcases List.mem_map.mp he with ⟨e₀, he₀, rfl⟩
              split_ifs <;> exact hInv.resp_slot e₀ he₀
            resp_nd := hSids ▸ hInv.resp_nd
            resp_used := fun e he => by
              rcases List.mem_map.mp he with ⟨e₀, he₀, rfl⟩
              split_ifs <;> exact hInv.resp_used e₀ he₀ }
        · simp only [hTest, ↓reduceIte, simulateQ_pure, mem_support_pure_iff] at hp
          subst hp; exact hMono
  | registerKey sk =>
    dsimp only [commonStepPrim] at hp
    cases hLen : (sk.length != 32)
    · simp only [hLen, Bool.false_eq_true, ↓reduceIte, simulateQ_bind] at hp
      rw [(SimPure.primQ (C := fun (_ : Unit) => Unit) P (.x25519Base sk)).1 _, pure_bind,
        simulateQ_pure, mem_support_pure_iff] at hp
      subst hp
      refine { hMono with adv_len := ?_ }
      simp only [List.length_cons]
      exact Nat.succ_le_succ hInv.adv_len
    · simp only [hLen, ↓reduceIte, simulateQ_pure, mem_support_pure_iff] at hp
      subst hp; exact hMono
  | revealSpkSk u j =>
    dsimp only [commonStepPrim] at hp
    cases hf : st.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) with
    | none =>
      simp only [hf, simulateQ_pure, mem_support_pure_iff] at hp
      subst hp; exact hMono
    | some b =>
      simp only [hf, simulateQ_pure, mem_support_pure_iff] at hp
      subst hp
      have hFst : (st.spkBundles.map (fun (idx, b) =>
          if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b))).map Prod.fst =
          st.spkBundles.map Prod.fst := by
        rw [List.map_map]; refine List.map_congr_left fun x _ => ?_
        dsimp only [Function.comp_def]; split_ifs <;> rfl
      refine { hMono with
        spks_lt := fun x hx => by
          rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
          split_ifs <;> exact hInv.spks_lt y hy
        spks_nd := hFst ▸ hInv.spks_nd }
  | initiateOPK u i b => exact absurd rfl (hNonInitAcc u i b)
  | initiateNoOPK u i b => exact absurd rfl (hNonInitNo u i b)
  | acceptOPK k j o h => exact absurd rfl (hNonAcc k j o h)
  | acceptNoOPK k j l h => exact absurd rfl (hNonAccNo k j l h)

theorem stateLenInv_finishInitiateProb {S : Setup} {P : Primitives} {q : ℕ}
    {sid uEntry bundle ekASk kemCt drKeyReal} {st : KeyIndState S}
    (hInv : StateLenInv S q st)
    (hSlot : (sendSlotIdx sid).isSome = true)
    (hFresh : st.sessions.any (fun e => e.sid == sid) = false)
    {p : KeyIndResponse × KeyIndState S}
    (hp : p ∈ support (finishInitiateProb S P sid uEntry bundle ekASk kemCt drKeyReal st)) :
    StateLenInv S (q + 1) p.2 := by
  unfold finishInitiateProb at hp
  simp only [mem_support_bind_iff] at hp
  rcases hp with ⟨drKeyRand, _, hp⟩
  cases hf : findHonestPrincipal P st.principals bundle.ikB <;>
    simp only [hf, mem_support_pure_iff] at hp <;> subst hp <;>
    exact { hInv.mono (Nat.le_succ q) with
      sess_slot := fun s hs => by
        rcases List.mem_cons.mp hs with rfl | hs
        · exact hSlot
        · exact hInv.sess_slot s hs
      sess_nd := by
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hMem => ?_, hInv.sess_nd⟩
        rcases List.mem_map.mp hMem with ⟨e, he, heEq⟩
        have hT : st.sessions.any (fun e => e.sid == sid) = true :=
          List.any_eq_true.mpr ⟨e, he, by simp [heEq]⟩
        rw [hFresh] at hT; exact Bool.false_ne_true hT }

theorem stateLenInv_acceptOPK_tail {S : Setup} {P : Primitives} {q : ℕ}
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (usedTriples' : List (Nat × UInt32 × UInt32 × Bytes))
    (r : KeyIndRespEntry S) (hrSid : r.sid = .recvOPK k j o)
    {st : KeyIndState S} (hInv : StateLenInv S q st)
    (hNotUsed : st.usedRecvOPK.contains (k.val, j.val, o.val) = false)
    {st' : KeyIndState S}
    (hst' : st' ∈ support (Prod.snd <$> (recordKeyIndResp S P r).run
      { st with
        opkEntries := st.opkEntries.map (fun (idx, e) =>
          if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
        usedRecvOPK := (k.val, j.val, o.val) :: st.usedRecvOPK
        seenKyberBaseKeys := usedTriples' })) :
    StateLenInv S (q + 1) st' := by
  rw [map_eq_bind_pure_comp, mem_support_bind_iff] at hst'
  rcases hst' with ⟨p1, hp1, hEq⟩
  simp only [Function.comp_def, mem_support_pure_iff] at hEq
  subst hEq
  unfold recordKeyIndResp at hp1
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp1
  have hEx : ∃ drKeyRand, p1.2 =
      { st with
        opkEntries := st.opkEntries.map (fun (idx, e) =>
          if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
        usedRecvOPK := (k.val, j.val, o.val) :: st.usedRecvOPK
        seenKyberBaseKeys := usedTriples'
        respSessions := { r with drKeyRand := drKeyRand } :: st.respSessions } := by
    cases hfp : st.sessions.find? (fun s => keyIndPartner P s r)
    · simp only [hfp, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
        mem_support_bind_iff, mem_support_pure_iff] at hp1
      rcases hp1 with ⟨⟨dk, _⟩, _, rfl⟩
      exact ⟨dk, rfl⟩
    · simp only [hfp, StateT.run_set, mem_support_pure_iff] at hp1
      rcases hp1 with rfl
      exact ⟨_, rfl⟩
  rcases hEx with ⟨dk, hstEq⟩
  rw [hstEq]
  have hOpkFst : (st.opkEntries.map (fun (idx, e) =>
      if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))).map Prod.fst =
      st.opkEntries.map Prod.fst := by
    rw [List.map_map]; refine List.map_congr_left fun x _ => ?_
    dsimp only [Function.comp_def]; split_ifs <;> rfl
  refine { hInv.mono (Nat.le_succ q) with
    opks_lt := fun x hx => by
      rcases List.mem_map.mp hx with ⟨⟨idx, e⟩, hy, rfl⟩
      dsimp only
      split_ifs <;> exact hInv.opks_lt (idx, e) hy
    opks_nd := hOpkFst ▸ hInv.opks_nd
    resp_slot := fun e he => by
      rcases List.mem_cons.mp he with rfl | he
      · simp [hrSid, recvSlotIdx]
      · exact hInv.resp_slot e he
    resp_nd := by
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hMem => ?_, hInv.resp_nd⟩
      rcases List.mem_map.mp hMem with ⟨e, he, heEq⟩
      have hU := hInv.resp_used e he
      rw [heEq, hrSid] at hU
      have hC : st.usedRecvOPK.contains (k.val, j.val, o.val) = true :=
        List.contains_iff_mem.mpr hU
      rw [hNotUsed] at hC; exact Bool.false_ne_true hC
    resp_used := fun e he => by
      rcases List.mem_cons.mp he with rfl | he
      · dsimp only
        rw [hrSid]
        exact List.mem_cons_self
      · have hU := hInv.resp_used e he
        cases heSid : e.sid with
        | recvOPK k' j' o' =>
          rw [heSid] at hU; exact List.mem_cons_of_mem _ hU
        | recvNoOPK k' j' l' =>
          rw [heSid] at hU; exact hU
        | sendOPK _ _ => rw [heSid] at hU; exact hU
        | sendNoOPK _ _ => rw [heSid] at hU; exact hU }

theorem stateLenInv_acceptNoOPK_tail {S : Setup} {P : Primitives} {q : ℕ}
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk)
    (usedTriples' : List (Nat × UInt32 × UInt32 × Bytes))
    (r : KeyIndRespEntry S) (hrSid : r.sid = .recvNoOPK k j l)
    {st : KeyIndState S} (hInv : StateLenInv S q st)
    (hNotUsed : st.usedRecvNoOPK.contains (k.val, j.val, l.val) = false)
    {st' : KeyIndState S}
    (hst' : st' ∈ support (Prod.snd <$> (recordKeyIndResp S P r).run
      { st with
        usedRecvNoOPK := (k.val, j.val, l.val) :: st.usedRecvNoOPK
        seenKyberBaseKeys := usedTriples' })) :
    StateLenInv S (q + 1) st' := by
  rw [map_eq_bind_pure_comp, mem_support_bind_iff] at hst'
  rcases hst' with ⟨p1, hp1, hEq⟩
  simp only [Function.comp_def, mem_support_pure_iff] at hEq
  subst hEq
  unfold recordKeyIndResp at hp1
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp1
  have hEx : ∃ drKeyRand, p1.2 =
      { st with
        usedRecvNoOPK := (k.val, j.val, l.val) :: st.usedRecvNoOPK
        seenKyberBaseKeys := usedTriples'
        respSessions := { r with drKeyRand := drKeyRand } :: st.respSessions } := by
    cases hfp : st.sessions.find? (fun s => keyIndPartner P s r)
    · simp only [hfp, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
        mem_support_bind_iff, mem_support_pure_iff] at hp1
      rcases hp1 with ⟨⟨dk, _⟩, _, rfl⟩
      exact ⟨dk, rfl⟩
    · simp only [hfp, StateT.run_set, mem_support_pure_iff] at hp1
      rcases hp1 with rfl
      exact ⟨_, rfl⟩
  rcases hEx with ⟨dk, hstEq⟩
  rw [hstEq]
  refine { hInv.mono (Nat.le_succ q) with
    resp_slot := fun e he => by
      rcases List.mem_cons.mp he with rfl | he
      · simp [hrSid, recvSlotIdx]
      · exact hInv.resp_slot e he
    resp_nd := by
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hMem => ?_, hInv.resp_nd⟩
      rcases List.mem_map.mp hMem with ⟨e, he, heEq⟩
      have hU := hInv.resp_used e he
      rw [heEq, hrSid] at hU
      have hC : st.usedRecvNoOPK.contains (k.val, j.val, l.val) = true :=
        List.contains_iff_mem.mpr hU
      rw [hNotUsed] at hC; exact Bool.false_ne_true hC
    resp_used := fun e he => by
      rcases List.mem_cons.mp he with rfl | he
      · dsimp only
        rw [hrSid]
        exact List.mem_cons_self
      · have hU := hInv.resp_used e he
        cases heSid : e.sid with
        | recvOPK k' j' o' =>
          rw [heSid] at hU; exact hU
        | recvNoOPK k' j' l' =>
          rw [heSid] at hU; exact List.mem_cons_of_mem _ hU
        | sendOPK _ _ => rw [heSid] at hU; exact hU
        | sendNoOPK _ _ => rw [heSid] at hU; exact hU }

/-! ## 9. Fuel-bounded adversary simulator `runWithFuel` -/

/-- Runs an adversary `oa : OracleComp (unifSpec + spec) Bool` for at most `fuel` game-oracle
queries, forwarding uniform queries via `embedUnifTo` and game queries to `step`. -/
@[expose] def runWithFuel {ι ιC : Type} {C : OracleSpec.{0, 0} ιC} {spec : OracleSpec.{0, 0} ι}
    {σ : Type}
    (step : (q : ι) → σ → OracleComp (PrimBaseSpec + C) (spec.Range q × σ))
    (oa : OracleComp (unifSpec + spec) Bool) (st : σ) (fuel : ℕ) :
    OracleComp (PrimBaseSpec + C) (Bool × σ) :=
  OracleComp.construct
    (C := fun _ => σ → ℕ → OracleComp (PrimBaseSpec + C) (Bool × σ))
    (fun b s _ => pure (b, s))
    (fun q _ r s fuel =>
      match q with
      | .inl uq =>
        embedUnifTo (C := C) (liftM (OracleSpec.query (spec := unifSpec) uq)) >>= fun u =>
          r u s fuel
      | .inr gq =>
        match fuel with
        | 0 => pure (false, s)
        | f + 1 => step gq s >>= fun (out, s') => r out s' f)
    oa st fuel

theorem runWithFuel_pure {ι ιC : Type} {C : OracleSpec.{0, 0} ιC} {spec : OracleSpec.{0, 0} ι}
    {σ : Type}
    (step : (q : ι) → σ → OracleComp (PrimBaseSpec + C) (spec.Range q × σ))
    (b : Bool) (st : σ) (fuel : ℕ) :
    runWithFuel step (pure b) st fuel = pure (b, st) := rfl

theorem runWithFuel_query_inl_bind {ι ιC : Type} {C : OracleSpec.{0, 0} ιC}
    {spec : OracleSpec.{0, 0} ι} {σ : Type}
    (step : (q : ι) → σ → OracleComp (PrimBaseSpec + C) (spec.Range q × σ))
    (uq : ℕ) (k : Fin (uq + 1) → OracleComp (unifSpec + spec) Bool) (st : σ) (fuel : ℕ) :
    runWithFuel step (liftM (OracleSpec.query (spec := unifSpec + spec) (.inl uq)) >>= k) st fuel =
      (embedUnifTo (C := C) (liftM (OracleSpec.query (spec := unifSpec) uq)) >>= fun u =>
        runWithFuel step (k u) st fuel) := rfl

theorem runWithFuel_query_inr_bind {ι ιC : Type} {C : OracleSpec.{0, 0} ιC}
    {spec : OracleSpec.{0, 0} ι} {σ : Type}
    (step : (q : ι) → σ → OracleComp (PrimBaseSpec + C) (spec.Range q × σ))
    (gq : ι) (k : spec.Range gq → OracleComp (unifSpec + spec) Bool) (st : σ) (f : ℕ) :
    runWithFuel step (liftM (OracleSpec.query (spec := unifSpec + spec) (.inr gq)) >>= k) st (f + 1) =
      (step gq st >>= fun (out, s') => runWithFuel step (k out) s' f) := rfl

theorem runWithFuel_bounded {ι ιC : Type} {C : OracleSpec.{0, 0} ιC} {spec : OracleSpec.{0, 0} ι}
    {σ : Type}
    (step : (q : ι) → σ → OracleComp (PrimBaseSpec + C) (spec.Range q × σ))
    (pStep rStep : ℕ)
    (hStep : ∀ q s, IsPrimRightBounded (step q s) pStep rStep)
    (oa : OracleComp (unifSpec + spec) Bool) (st : σ) (fuel : ℕ) :
    IsPrimRightBounded (runWithFuel step oa st fuel) (fuel * pStep) (fuel * rStep) := by
  induction oa using OracleComp.inductionOn generalizing st fuel with
  | pure b =>
    exact (IsPrimRightBounded.pure (b, st)).mono (Nat.zero_le _) (Nat.zero_le _)
  | query_bind q k ih =>
    rcases q with uq | gq
    · rw [runWithFuel_query_inl_bind]
      refine ((IsPrimRightBounded.embedUnif _).bind fun u => ih u st fuel).mono
        (by omega) (by omega)
    · cases fuel with
      | zero =>
        exact (IsPrimRightBounded.pure (false, st)).mono (Nat.zero_le _) (Nat.zero_le _)
      | succ f =>
        rw [runWithFuel_query_inr_bind]
        refine ((hStep gq st).bind fun p => ih p.1 p.2 f).mono ?_ ?_
        · rw [Nat.succ_mul]; omega
        · rw [Nat.succ_mul]; omega

/-- Stateful simulation soundness of `runWithFuel` for any adversary whose game-oracle queries are
bounded by `fuel`. -/
theorem evalDistEq_simulateQ_runWithFuel_stateT_of_inv {ι ιC : Type} {C : OracleSpec.{0, 0} ιC}
    {spec : OracleSpec.{0, 0} ι} {σ τ : Type}
    (P : Primitives)
    (cImpl : QueryImpl C (StateT τ ProbComp))
    (step : (q : ι) → σ → OracleComp (PrimBaseSpec + C) (spec.Range q × σ))
    (target : QueryImpl spec (StateT (σ × τ) ProbComp))
    (Inv : ℕ → σ → τ → Prop)
    (hStep : ∀ used q s t, Inv used s t →
      (simulateQ ((primBaseImpl P).liftTarget (StateT τ ProbComp) + cImpl) (step q s)).run t =ᵈ
        (fun p => ((p.1, p.2.1), p.2.2)) <$> (target q).run (s, t))
    (hPres : ∀ used q s t, Inv used s t →
      ∀ p ∈ support ((target q).run (s, t)), Inv (used + 1) p.2.1 p.2.2)
    (oa : OracleComp (unifSpec + spec) Bool) (used fuel : ℕ)
    (hQb : oa.IsQueryBoundP (fun q => isGameQuery q = true) fuel)
    (s₀ : σ) (t₀ : τ) (hInv₀ : Inv used s₀ t₀) :
    (simulateQ ((primBaseImpl P).liftTarget (StateT τ ProbComp) + cImpl)
      (runWithFuel step oa s₀ fuel)).run t₀ =ᵈ
      (fun p => ((p.1, p.2.1), p.2.2)) <$>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (σ × τ) ProbComp) + target)
          oa).run (s₀, t₀) := by
  induction oa using OracleComp.inductionOn generalizing used fuel s₀ t₀ with
  | pure b =>
    simp [runWithFuel_pure]
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at hQb
    rcases q with uq | gq
    · rw [runWithFuel_query_inl_bind, simulateQ_bind, StateT.run_bind,
        simulateQ_embedUnifTo_stateT, bind_assoc]
      simp only [simulateQ_query_bind, StateT.run_bind, monadLift_self, map_bind, pure_bind]
      change (liftM (OracleSpec.query (spec := unifSpec) uq) >>= fun u =>
          (simulateQ ((primBaseImpl P).liftTarget (StateT τ ProbComp) + cImpl)
            (runWithFuel step (k u) s₀ fuel)).run t₀) =ᵈ
        (liftM (OracleSpec.query (spec := unifSpec) uq) >>= fun u =>
          (fun p => ((p.1, p.2.1), p.2.2)) <$>
            (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (σ × τ) ProbComp) + target)
              (k u)).run (s₀, t₀))
      refine evalDistEq_bind_right_of_mem_support _ fun u _ => ?_
      have hF : isGameQuery (ι := ι) (.inl uq) = false := rfl
      have hQb' : (k u).IsQueryBoundP (fun q => isGameQuery q = true) fuel := by
        simpa only [hF, Bool.false_eq_true, ↓reduceIte] using hQb.2 u
      exact ih u used fuel hQb' s₀ t₀ hInv₀
    · rcases hQb with ⟨hFl | hPos, hK⟩
      · simp [isGameQuery] at hFl
      · obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
        rw [runWithFuel_query_inr_bind, simulateQ_bind, StateT.run_bind]
        simp only [simulateQ_query_bind, StateT.run_bind, map_bind]
        change ((simulateQ ((primBaseImpl P).liftTarget (StateT τ ProbComp) + cImpl)
            (step gq s₀)).run t₀ >>= fun r =>
              (simulateQ ((primBaseImpl P).liftTarget (StateT τ ProbComp) + cImpl)
                (runWithFuel step (k r.1.1) r.1.2 f)).run r.2) =ᵈ
          ((target gq).run (s₀, t₀) >>= fun p =>
            (fun r => ((r.1, r.2.1), r.2.2)) <$>
              (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (σ × τ) ProbComp) + target)
                (k p.1)).run p.2)
        refine ((hStep used gq s₀ t₀ hInv₀).bind_left _).trans ?_
        rw [bind_map_left]
        refine evalDistEq_bind_right_of_mem_support _ fun p hp => ?_
        have hT : isGameQuery (ι := ι) (.inr gq) = true := rfl
        have hQb' : (k p.1).IsQueryBoundP (fun q => isGameQuery q = true) f := by
          simpa only [hT, ↓reduceIte, Nat.succ_sub_one] using hK p.1
        exact ih p.1 (used + 1) f hQb' p.2.1 p.2.2 (hPres used gq s₀ t₀ hInv₀ p hp)

/-- Stateless simulation soundness of `runWithFuel` for any adversary whose game-oracle queries are
bounded by `fuel`. -/
theorem evalDistEq_simulateQ_runWithFuel_of_inv {ι ιC : Type} {C : OracleSpec.{0, 0} ιC}
    {spec : OracleSpec.{0, 0} ι} {σ : Type}
    (P : Primitives)
    (cImpl : QueryImpl C ProbComp)
    (step : (q : ι) → σ → OracleComp (PrimBaseSpec + C) (spec.Range q × σ))
    (target : QueryImpl spec (StateT σ ProbComp))
    (Inv : ℕ → σ → Prop)
    (hStep : ∀ used q s, Inv used s →
      simulateQ (primBaseImpl P + cImpl) (step q s) =ᵈ (target q).run s)
    (hPres : ∀ used q s, Inv used s →
      ∀ p ∈ support ((target q).run s), Inv (used + 1) p.2)
    (oa : OracleComp (unifSpec + spec) Bool) (used fuel : ℕ)
    (hQb : oa.IsQueryBoundP (fun q => isGameQuery q = true) fuel)
    (s₀ : σ) (hInv₀ : Inv used s₀) :
    simulateQ (primBaseImpl P + cImpl) (runWithFuel step oa s₀ fuel) =ᵈ
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + target)
        oa).run s₀ := by
  induction oa using OracleComp.inductionOn generalizing used fuel s₀ with
  | pure b =>
    simp [runWithFuel_pure]
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at hQb
    rcases q with uq | gq
    · rw [runWithFuel_query_inl_bind, simulateQ_bind, simulateQ_embedUnifTo]
      simp only [simulateQ_query_bind, StateT.run_bind, monadLift_self]
      change (liftM (OracleSpec.query (spec := unifSpec) uq) >>= fun u =>
          simulateQ (primBaseImpl P + cImpl) (runWithFuel step (k u) s₀ fuel)) =ᵈ
        (liftM (OracleSpec.query (spec := unifSpec) uq) >>= fun u =>
          (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + target)
            (k u)).run s₀)
      refine evalDistEq_bind_right_of_mem_support _ fun u _ => ?_
      have hF : isGameQuery (ι := ι) (.inl uq) = false := rfl
      have hQb' : (k u).IsQueryBoundP (fun q => isGameQuery q = true) fuel := by
        simpa only [hF, Bool.false_eq_true, ↓reduceIte] using hQb.2 u
      exact ih u used fuel hQb' s₀ hInv₀
    · rcases hQb with ⟨hFl | hPos, hK⟩
      · simp [isGameQuery] at hFl
      · obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
        rw [runWithFuel_query_inr_bind, simulateQ_bind]
        simp only [simulateQ_query_bind, StateT.run_bind]
        change (simulateQ (primBaseImpl P + cImpl) (step gq s₀) >>= fun p =>
            simulateQ (primBaseImpl P + cImpl) (runWithFuel step (k p.1) p.2 f)) =ᵈ
          ((target gq).run s₀ >>= fun p =>
            (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + target)
              (k p.1)).run p.2)
        refine ((hStep used gq s₀ hInv₀).bind_left _).trans ?_
        refine evalDistEq_bind_right_of_mem_support _ fun p hp => ?_
        have hT : isGameQuery (ι := ι) (.inr gq) = true := rfl
        have hQb' : (k p.1).IsQueryBoundP (fun q => isGameQuery q = true) f := by
          simpa only [hT, ↓reduceIte, Nat.succ_sub_one] using hK p.1
        exact ih p.1 (used + 1) f hQb' p.2 (hPres used gq s₀ hInv₀ p hp)

/-- Monotone step-invariant preservation over `simulateQ` for a `fuel`-bounded adversary. -/
theorem support_simulateQ_of_inv_mono {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ α : Type}
    (target : QueryImpl spec (StateT σ ProbComp))
    (Inv : ℕ → σ → Prop)
    (hMono : ∀ {m n s}, m ≤ n → Inv m s → Inv n s)
    (hPres : ∀ used q s, Inv used s → ∀ p ∈ support ((target q).run s), Inv (used + 1) p.2)
    (oa : OracleComp (unifSpec + spec) α) (used fuel : ℕ)
    (hQb : oa.IsQueryBoundP (fun q => isGameQuery q = true) fuel)
    (s₀ : σ) (hInv₀ : Inv used s₀) :
    ∀ p ∈ support ((simulateQ
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + target) oa).run s₀),
      Inv (used + fuel) p.2 := by
  induction oa using OracleComp.inductionOn generalizing used fuel s₀ with
  | pure a =>
    intro p hp
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hp
    subst hp
    exact hMono (Nat.le_add_right _ _) hInv₀
  | query_bind q k ih =>
    intro p hp
    rw [isQueryBoundP_query_bind_iff] at hQb
    rcases q with uq | gq
    · simp only [simulateQ_query_bind, StateT.run_bind] at hp
      change p ∈ support ((liftM (OracleSpec.query (spec := unifSpec) uq) >>= fun u => pure (u, s₀)) >>=
        fun r => (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + target)
          (k r.1)).run r.2) at hp
      simp only [bind_assoc, pure_bind, mem_support_bind_iff] at hp
      rcases hp with ⟨u, _, hp⟩
      have hF : isGameQuery (ι := ι) (.inl uq) = false := rfl
      have hQb' : (k u).IsQueryBoundP (fun q => isGameQuery q = true) fuel := by
        simpa only [hF, Bool.false_eq_true, ↓reduceIte] using hQb.2 u
      exact ih u used fuel hQb' s₀ hInv₀ p hp
    · rcases hQb with ⟨hFl | hPos, hK⟩
      · simp [isGameQuery] at hFl
      · obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
        simp only [simulateQ_query_bind, StateT.run_bind] at hp
        change p ∈ support ((target gq).run s₀ >>= fun r =>
          (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + target)
            (k r.1)).run r.2) at hp
        rw [mem_support_bind_iff] at hp
        rcases hp with ⟨r, hr, hp⟩
        have hT : isGameQuery (ι := ι) (.inr gq) = true := rfl
        have hQb' : (k r.1).IsQueryBoundP (fun q => isGameQuery q = true) f := by
          simpa only [hT, ↓reduceIte, Nat.succ_sub_one] using hK r.1
        have hInv1 := hPres used gq s₀ hInv₀ r hr
        have hOut := ih r.1 (used + 1) f hQb' r.2 hInv1 p hp
        exact hMono (by omega) hOut

end Computational.Proofs.Hndl.Pqxdh.PrimSimBase
