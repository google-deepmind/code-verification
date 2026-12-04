/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Pqxdh.HeadlineRAM
public import Computational.Proofs.WordRAM.Compile.ReSampDist  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.QueryCapTransfer  -- proof-setup: allow-public-import

/-!
# Advantage transfer RAM → DSL (`AdvTransfer`, lane ADV): the interface

Untrusted, proofs only. The form-1 headlines (`HeadlineRAM.lean`) bound the game advantage by the
assumption advantages `ε_X(R_X ∘ A)` of the **RAM** adversaries `sigAdvOf … R.eval …` etc., while
the DSL proofs bound it by `ε_X` of the **DSL** adversaries `KeyIndCostedReductionFamily.eval …`.
This file reduces "`ε_X(RAM) = ε_X(DSL)`" to a single relational fact per adversary run.

## The relation

* `ImplClass T`: a class of stateful implementations `impl : QueryImpl T (StateT σ ProbComp)` with
  start state `s` (for example: coins uniform (`CoinUnif`), answers inside the `AnsPred`
  (`AnswersInSInv`), primitive queries answered by `P`).
* **`RunEqD Good a b`**: under every implementation of the class, from its start state, `a` and `b`
  have equal output/final-state distributions. It is an equivalence (`refl`/`symm`/`trans`),
  antitone in `Good` (`mono`), and is produced by
  - `RunEqD.of_run_eq` from the compile simulation theorems (`compileRedB_eval_eqR_stateful`,
    `t1_*`: `(simulateQ chal (P.eval …)).run s = (simulateQ chal (R.eval …)).run s` for every
    `chal` with `AnswersInSInv … A Inv` and `Inv s`), and
  - `RunEqD.of_DEqS` from L1's sampler transfer (`ReSampDist.DEqS`: `eval_reSampR` etc.), for every
    class contained in `CoinUnif coin`.
* **`RunEqD.capQ`**: the trusted cap wrapper on the RAM side disappears: if `X ≈ Z` under the class
  `Good₁` closed under cap fusion (`capChalS`), `Z` meets the caps, and `Z ≈ Y` under `Good₂`, then
  `capQ ps b d X ≈ Y` under `Good₂`. `capChalS` is the stateful version of L5's `capChal`, and
  `run_simulateQ_capQ` is the stateful version of L5's `simulateQ_capQ`.
* `RunEqD2` / `RunEqD2.capQ`: the same for two-stage adversaries, in the continuation form `Φ` of
  `compileRed2B_eval_eq_statefulNY` (stage-1 output, stage-2 runs compared only on inputs `YOK`).

## Per-assumption transfer (all seven)

For each assumption the real challenger of the trusted experiment is spelled out (`sigReal`,
`gdhReal`, `ckReal`, `mkReal`, `intReal`, `primReal`), and
`gapSigEufCma_eq_of_runEqD`, `gapDhWithSign_eq_of_runEqD`, `prfChainKey_eq_of_runEqD`,
`prfMsgKeys_eq_of_runEqD`, `prfHmac_eq_of_runEqD`, `kemShCr_eq_of_runEqD2`,
`aeadIndCpa_eq_of_runEqD2` give equality of the trusted advantages from `RunEqD` at the real
challenger inputs.
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec capDec capImpl capQ)
open ReductionDsl (Iface Sig)
open SignalPqxdh (AeadIndCpa AeadIndCpaAdv Bytes CryptoWellFormedPrimitivesδ GapDhWithSign GapDhWithSignAdv GapSigEufCma GapSigEufCmaAdv KemShCr KemShCrAdv MessageKeys PrfChainKey PrfCkAdv PrfHmac PrfHmacAdv PrfMsgKeys PrfMsgKeysAdv PrimBaseSpec Primitives aeadIndCpaExp fitBytesRef_length gapDhOracleSpec gapDhWithSignExp gapSigEufCmaExp hmacSha256Ref kemShCrExp kyberCtLen kyberPkLen prfCkExp prfHmacExp prfHmacSpec prfMsgKeysExp prfMsgKeysSpec primBaseImpl sampleBytes32 sampleCoins32 sampleKemKeyGen sampleMessageKeys80 sampleRandom64 sha256Ref sigAndDdhSpec sigOracleSpec word256ToBytes)

namespace Computational.Proofs.WordRAM.Form1.AdvTransfer

open OracleSpec OracleComp
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif DEqS liftImpl run_liftImpl)
open _root_.MainSecurity (capDec capImpl capQ)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (run_simulateQ_stateT_query_bind)

/-- The trusted `MainSecurity.capQ` is L5's `capQ` (a verbatim copy). -/
theorem capQ_eq_L5 {ι : Type} {T : OracleSpec ι} {k : ℕ} {α : Type} (ps : Fin k → ι → Bool)
    (b : Fin k → ℕ) (d : (i : ι) → T i) (X : OracleComp T α) :
    capQ ps b d X = MainSecurity.capQ ps b d X := rfl

/-- `capQ_eq_self` for the trusted `capQ`. -/
theorem capQ_eq_self {ι : Type} {T : OracleSpec ι} {k : ℕ} {α : Type} (ps : Fin k → ι → Bool)
    (b : Fin k → ℕ) (d : (i : ι) → T i) (X : OracleComp T α)
    (hX : ∀ j, IsQueryBoundP X (fun i => ps j i = true) (b j)) : capQ ps b d X = X :=
  (capQ_eq_L5 ps b d X).trans (QueryCapTransfer.capQ_eq_self ps b d X hX)

/-! ## 1. The relation -/

section Rel

variable {ι : Type} {T : OracleSpec ι}

/-- A class of stateful implementations of `T` (with start states). -/
abbrev ImplClass (T : OracleSpec ι) : Type 1 :=
  (σ : Type) → QueryImpl T (StateT σ ProbComp) → σ → Prop

/-- **Equality in distribution under every implementation of the class `Good`.** -/
@[expose] def RunEqD (Good : ImplClass T) {α : Type} (a b : OracleComp T α) : Prop :=
  ∀ (σ : Type) (impl : QueryImpl T (StateT σ ProbComp)) (s : σ), Good σ impl s →
    (simulateQ impl a).run s =ᵈ (simulateQ impl b).run s

variable {Good Good' : ImplClass T} {α : Type}

theorem RunEqD.refl (a : OracleComp T α) : RunEqD Good a a :=
  fun _ _ _ _ => EvalDistEq.refl _

theorem RunEqD.symm {a b : OracleComp T α} (h : RunEqD Good a b) : RunEqD Good b a :=
  fun σ impl s hg => (h σ impl s hg).symm

theorem RunEqD.trans {a b c : OracleComp T α} (h₁ : RunEqD Good a b) (h₂ : RunEqD Good b c) :
    RunEqD Good a c :=
  fun σ impl s hg => (h₁ σ impl s hg).trans (h₂ σ impl s hg)

/-- Antitone in the class. -/
theorem RunEqD.mono {a b : OracleComp T α} (h : RunEqD Good a b)
    (hle : ∀ σ impl s, Good' σ impl s → Good σ impl s) : RunEqD Good' a b :=
  fun σ impl s hg => h σ impl s (hle σ impl s hg)

theorem RunEqD.of_eq {a b : OracleComp T α} (h : a = b) : RunEqD Good a b :=
  h ▸ RunEqD.refl a

/-- From pointwise equality of the simulations (the form of the compile simulation theorems). -/
theorem RunEqD.of_run_eq {a b : OracleComp T α}
    (h : ∀ σ (impl : QueryImpl T (StateT σ ProbComp)) s, Good σ impl s →
      (simulateQ impl a).run s = (simulateQ impl b).run s) : RunEqD Good a b :=
  fun σ impl s hg => (h σ impl s hg) ▸ EvalDistEq.refl _

/-- From L1's sampler transfer `DEqS`, for every class whose members have uniform coins. -/
theorem RunEqD.of_DEqS {coin : QueryImpl unifSpec (OracleComp T)} {a b : OracleComp T α}
    (h : DEqS coin a b) (hc : ∀ σ impl s, Good σ impl s → CoinUnif coin impl) : RunEqD Good a b :=
  fun σ impl s hg => h σ impl (hc σ impl s hg) s

theorem RunEqD.map {β : Type} {a b : OracleComp T α} (h : RunEqD Good a b) (f : α → β) :
    RunEqD Good (f <$> a) (f <$> b) := by
  intro σ impl s hg
  simp only [simulateQ_map, StateT.run_map]
  exact (h σ impl s hg).map _

/-- A stateless implementation: `RunEqD` at `liftImpl impl` gives equality in distribution of the
plain simulations. -/
theorem RunEqD.probComp {a b : OracleComp T α} (h : RunEqD Good a b) (impl : QueryImpl T ProbComp)
    (hg : Good Unit (liftImpl impl) ()) : simulateQ impl a =ᵈ simulateQ impl b := by
  have h' := h Unit (liftImpl impl) () hg
  rw [run_liftImpl, run_liftImpl] at h'
  simpa using h'.map Prod.fst

end Rel

/-! ## 2. Cap transfer (stateful) -/

section Cap

variable {ι : Type} {T : OracleSpec ι} {k : ℕ}

/-- L5's `capChal` for a **stateful** target implementation: the cap budget is carried next to the
target state. -/
@[expose] def capChalS (ps : Fin k → ι → Bool) (d : (i : ι) → T i) {σ : Type}
    (impl : QueryImpl T (StateT σ ProbComp)) :
    QueryImpl T (StateT ((Fin k → ℕ) × σ) ProbComp) :=
  fun i => fun bs =>
    if ∃ j, ps j i = true ∧ bs.1 j = 0 then pure (d i, bs)
    else (fun p => (p.1, (capDec ps i bs.1, p.2))) <$> (impl i).run bs.2

theorem run_simulateQ_run_capImpl (ps : Fin k → ι → Bool) (d : (i : ι) → T i) {σ : Type}
    (impl : QueryImpl T (StateT σ ProbComp)) {α : Type} (X : OracleComp T α)
    (b : Fin k → ℕ) (s : σ) :
    (simulateQ impl ((simulateQ (capImpl ps d) X).run b)).run s =
      (fun p => ((p.1, p.2.1), p.2.2)) <$> (simulateQ (capChalS ps d impl) X).run (b, s) := by
  induction X using OracleComp.inductionOn generalizing b s with
  | pure a => simp
  | query_bind i mx ih =>
    rw [run_simulateQ_stateT_query_bind, run_simulateQ_stateT_query_bind]
    change (simulateQ impl ((if ∃ j, ps j i = true ∧ b j = 0 then pure (d i, b)
        else (fun u => (u, capDec ps i b)) <$> (liftM (T.query i) : OracleComp T (T i))) >>=
          fun p => (simulateQ (capImpl ps d) (mx p.1)).run p.2)).run s =
      (fun p => ((p.1, p.2.1), p.2.2)) <$> ((if ∃ j, ps j i = true ∧ (b, s).1 j = 0 then
          pure (d i, (b, s))
        else (fun p => (p.1, (capDec ps i (b, s).1, p.2))) <$> (impl i).run (b, s).2) >>=
          fun p => (simulateQ (capChalS ps d impl) (mx p.1)).run p.2)
    split_ifs with hblk
    · simp only [pure_bind]
      exact ih (d i) b s
    · simp only [bind_map_left, simulateQ_bind, StateT.run_bind, simulateQ_spec_query,
        map_bind]
      refine bind_congr fun p => ?_
      exact ih p.1 (capDec ps i b) p.2

/-- **Stateful `simulateQ_capQ`**: running `capQ ps b d X` under `impl` is running `X` under the
fused `capChalS ps d impl` from budget `b`, forgetting the final budget. -/
theorem run_simulateQ_capQ (ps : Fin k → ι → Bool) (b : Fin k → ℕ) (d : (i : ι) → T i)
    {σ : Type} (impl : QueryImpl T (StateT σ ProbComp)) {α : Type} (X : OracleComp T α) (s : σ) :
    (simulateQ impl (capQ ps b d X)).run s =
      (fun p => (p.1, p.2.2)) <$> (simulateQ (capChalS ps d impl) X).run (b, s) := by
  unfold capQ
  rw [StateT.run'_eq, simulateQ_map, StateT.run_map, run_simulateQ_run_capImpl, Functor.map_map]

/-- **Cap transfer.** If `X ≈ Z` under `Good₁`, every `Good₂` implementation fused with the cap
lies in `Good₁`, `Z` meets the caps, and `Z ≈ Y` under `Good₂`, then `capQ ps b d X ≈ Y` under
`Good₂`. (Typically `X` is the RAM transducer's run, `Z` the compiled DSL reduction meeting the
caps, and `Y` the DSL family member.) -/
theorem RunEqD.capQ {Good₁ Good₂ : ImplClass T} {α : Type} {X Z Y : OracleComp T α}
    (ps : Fin k → ι → Bool) (b : Fin k → ℕ) (d : (i : ι) → T i)
    (hXZ : RunEqD Good₁ X Z)
    (hcl : ∀ σ (impl : QueryImpl T (StateT σ ProbComp)) s, Good₂ σ impl s →
      Good₁ _ (capChalS ps d impl) (b, s))
    (hZ : ∀ j, IsQueryBoundP Z (fun i => ps j i = true) (b j))
    (hZY : RunEqD Good₂ Z Y) :
    RunEqD Good₂ (_root_.MainSecurity.capQ ps b d X) Y := by
  intro σ impl s hg
  have h1 : (simulateQ impl (_root_.MainSecurity.capQ ps b d X)).run s =ᵈ
      (simulateQ impl (_root_.MainSecurity.capQ ps b d Z)).run s := by
    rw [run_simulateQ_capQ, run_simulateQ_capQ]
    exact (hXZ _ _ _ (hcl σ impl s hg)).map _
  rw [capQ_eq_self ps b d Z hZ] at h1
  exact h1.trans (hZY σ impl s hg)

end Cap

/-! ## 3. Two-stage relation (continuation form) -/

section Rel2

variable {ι : Type} {T : OracleSpec ι}

/-- **Two-stage equality in distribution**, in the continuation form `Φ` of
`compileRed2B_eval_eq_statefulNY`: under every stage-1 implementation of `Good₁`, for every
continuation `Φ` (the experiment between the stages and after stage 2) that cannot tell apart
stage-2 runs that are `RunEqD Good₂` on every admissible stage-2 input (`YOK`), the composed
experiments are equal in distribution. The stage-2 states `S₁` / `S₂` may differ (RAM suspension
record vs. DSL state). -/
@[expose] def RunEqD2 (Good₁ : QueryImpl T ProbComp → Prop) (Good₂ : ImplClass T)
    {C Y Out S₁ S₂ : Type} (YOK : Y → Prop)
    (a₁ : OracleComp T (C × S₁)) (a₂ : S₁ → Y → OracleComp T Out)
    (b₁ : OracleComp T (C × S₂)) (b₂ : S₂ → Y → OracleComp T Out) : Prop :=
  ∀ (impl : QueryImpl T ProbComp), Good₁ impl → ∀ (β : Type)
    (Φ : C → (Y → OracleComp T Out) → ProbComp β),
    (∀ c f g, (∀ y, YOK y → RunEqD Good₂ (f y) (g y)) → Φ c f =ᵈ Φ c g) →
    (simulateQ impl a₁ >>= fun o => Φ o.1 (a₂ o.2)) =ᵈ
      (simulateQ impl b₁ >>= fun o => Φ o.1 (b₂ o.2))

variable {Good₁ : QueryImpl T ProbComp → Prop} {Good₂ : ImplClass T}
  {C Y Out S₁ S₂ S₃ : Type} {YOK : Y → Prop}

theorem RunEqD2.refl (a₁ : OracleComp T (C × S₁)) (a₂ : S₁ → Y → OracleComp T Out) :
    RunEqD2 Good₁ Good₂ YOK a₁ a₂ a₁ a₂ :=
  fun _ _ _ _ _ => EvalDistEq.refl _

theorem RunEqD2.symm {a₁ : OracleComp T (C × S₁)} {a₂ : S₁ → Y → OracleComp T Out}
    {b₁ : OracleComp T (C × S₂)} {b₂ : S₂ → Y → OracleComp T Out}
    (h : RunEqD2 Good₁ Good₂ YOK a₁ a₂ b₁ b₂) : RunEqD2 Good₁ Good₂ YOK b₁ b₂ a₁ a₂ :=
  fun impl hg β Φ hΦ => (h impl hg β Φ hΦ).symm

theorem RunEqD2.trans {a₁ : OracleComp T (C × S₁)} {a₂ : S₁ → Y → OracleComp T Out}
    {b₁ : OracleComp T (C × S₂)} {b₂ : S₂ → Y → OracleComp T Out}
    {c₁ : OracleComp T (C × S₃)} {c₂ : S₃ → Y → OracleComp T Out}
    (h₁ : RunEqD2 Good₁ Good₂ YOK a₁ a₂ b₁ b₂) (h₂ : RunEqD2 Good₁ Good₂ YOK b₁ b₂ c₁ c₂) :
    RunEqD2 Good₁ Good₂ YOK a₁ a₂ c₁ c₂ :=
  fun impl hg β Φ hΦ => (h₁ impl hg β Φ hΦ).trans (h₂ impl hg β Φ hΦ)

/-- Antitone in the stage-1 class; monotone in the stage-2 class and in `YOK` (shrinking either
only weakens the hypothesis on `Φ`). -/
theorem RunEqD2.mono {Good₁' : QueryImpl T ProbComp → Prop} {Good₂' : ImplClass T}
    {YOK' : Y → Prop} {a₁ : OracleComp T (C × S₁)} {a₂ : S₁ → Y → OracleComp T Out}
    {b₁ : OracleComp T (C × S₂)} {b₂ : S₂ → Y → OracleComp T Out}
    (h : RunEqD2 Good₁ Good₂ YOK a₁ a₂ b₁ b₂) (h₁ : ∀ impl, Good₁' impl → Good₁ impl)
    (h₂ : ∀ σ impl s, Good₂' σ impl s → Good₂ σ impl s) (hY : ∀ y, YOK' y → YOK y) :
    RunEqD2 Good₁' Good₂' YOK' a₁ a₂ b₁ b₂ :=
  fun impl hg β Φ hΦ => h impl (h₁ impl hg) β Φ fun c f g hfg =>
    hΦ c f g fun y hy => (hfg y (hY y hy)).mono h₂

end Rel2

/-! ## 4. Per-assumption advantage transfer -/

section PerAssumption


variable (P : Primitives)

private theorem evalDistEq_bind_right_of_support {α β : Type} (mx : ProbComp α)
    {f g : α → ProbComp β} (hfg : ∀ a ∈ support mx, f a =ᵈ g a) :
    mx >>= f =ᵈ mx >>= g := by
  classical
  have hEq : mx >>= f = mx >>= fun a => if a ∈ support mx then f a else g a :=
    bind_congr_of_forall_mem_support mx fun a ha => by simp [ha]
  rw [hEq]
  refine EvalDistEq.bind_right mx fun a => ?_
  by_cases ha : a ∈ support mx
  · simp [ha, hfg a ha]
  · simp [ha]

private theorem mem_support_sampleBytes32_len {r : Bytes} (hr : r ∈ support sampleBytes32) :
    r.length ≤ 32 := by
  unfold sampleBytes32 at hr
  rw [support_map, Set.mem_image] at hr
  obtain ⟨_, _, rfl⟩ := hr
  simp [word256ToBytes]

private theorem mem_support_sampleKemKeyGen_len (hP : CryptoWellFormedPrimitivesδ P)
    {kp : Bytes × Bytes} (hkp : kp ∈ support (sampleKemKeyGen P)) :
    kp.1.length ≤ 1568 ∧ kp.2.length ≤ 3168 := by
  unfold sampleKemKeyGen at hkp
  rw [mem_support_bind_iff] at hkp
  obtain ⟨seed, _, hkp⟩ := hkp
  rw [mem_support_pure_iff] at hkp
  subst hkp
  have hv := hP.kemKeyGen_valid seed
  exact ⟨hv.1.le, hv.2.le⟩

private theorem bytes_encode_len : ∀ l : Bytes,
    (BitCodec.encode l).length = 9 * l.length + 1
  | [] => by simp [BitCodec.encode, MainSecurity.instBitCodecList.encodeList]
  | _ :: l => by
    have ih := bytes_encode_len l
    simp only [BitCodec.encode, MainSecurity.instBitCodecList.encodeList,
      List.length_cons, List.length_append, List.length_ofFn] at ih ⊢
    omega

/-! ### One-stage, stateless challengers (`GapDhWithSign`, `PrfChainKey`) -/

/-- The real `GapDhWithSign` challenger at scalar `u`. -/
@[expose] def gdhReal (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (u : Bytes) :
    QueryImpl (PrimBaseSpec + sigAndDdhSpec) ProbComp :=
  primBaseImpl P + ((fun (.sign m) => do
      let r ← sampleRandom64
      return P.sigSign u m r : QueryImpl sigOracleSpec ProbComp) +
    (fun (X, Y, Z) => pure (isValidDhTriple X Y Z) : QueryImpl gapDhOracleSpec ProbComp))

theorem gapDhWithSign_eq_of_runEqD_base {Good : ImplClass (PrimBaseSpec + sigAndDdhSpec)}
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (pow8 : Bytes → Bytes)
    (A B : GapDhWithSignAdv)
    (h : ∀ U V, ((∃ u, U = P.x25519Base u) ∧ (∃ v, V = P.x25519Base v)) →
      RunEqD Good (A.run U V) (B.run U V))
    (hg : ∀ u, Good Unit (liftImpl (gdhReal P isValidDhTriple u)) ()) :
    GapDhWithSign P isValidDhTriple pow8 A = GapDhWithSign P isValidDhTriple pow8 B := by
  have key : gapDhWithSignExp P isValidDhTriple pow8 A =ᵈ
      gapDhWithSignExp P isValidDhTriple pow8 B := by
    unfold gapDhWithSignExp
    refine EvalDistEq.bind_right _ fun u => EvalDistEq.bind_right _ fun v => ?_
    exact EvalDistEq.bind_left
      ((h _ _ ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩).probComp (gdhReal P isValidDhTriple u) (hg u)) _
  unfold GapDhWithSign
  rw [EvalDistEq.evalDist_eq key]

theorem gapDhWithSign_eq_of_runEqD {Good : ImplClass (PrimBaseSpec + sigAndDdhSpec)}
    (hP : CryptoWellFormedPrimitivesδ P)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (pow8 : Bytes → Bytes)
    (A B : GapDhWithSignAdv)
    (h : ∀ U V, (U.length ≤ 32 ∧ V.length ≤ 32) → RunEqD Good (A.run U V) (B.run U V))
    (hg : ∀ u, Good Unit (liftImpl (gdhReal P isValidDhTriple u)) ()) :
    GapDhWithSign P isValidDhTriple pow8 A = GapDhWithSign P isValidDhTriple pow8 B :=
  gapDhWithSign_eq_of_runEqD_base P isValidDhTriple pow8 A B
    (fun U V ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ =>
      h U V ⟨hu ▸ (hP.x25519Base_len u).le, hv ▸ (hP.x25519Base_len v).le⟩) hg

theorem prfChainKey_eq_of_runEqD {Good : ImplClass PrimBaseSpec}
    (hP : CryptoWellFormedPrimitivesδ P) (A B : PrfCkAdv)
    (h : ∀ a b, (a.length ≤ 32 ∧ b.length ≤ 32) → RunEqD Good (A.dist a b) (B.dist a b))
    (hg : Good Unit (liftImpl (primBaseImpl P)) ()) :
    PrfChainKey P A = PrfChainKey P B := by
  have key : prfCkExp P A =ᵈ prfCkExp P B := by
    unfold prfCkExp
    refine EvalDistEq.bind_right _ fun b => EvalDistEq.bind_right _ fun ck => ?_
    simp only [pure_bind]
    split
    · have hs : (P.chainKdfSeed ck).length ≤ 32 := by
        rw [hP.chainKdfSeed_eq_ref]
        simp [SignalPqxdh.chainKdfSeedRef, hmacSha256Ref, sha256Ref, fitBytesRef_length]
      have hn : (P.chainKdfNext ck).length ≤ 32 := by
        rw [hP.chainKdfNext_eq_ref]
        simp [SignalPqxdh.chainKdfNextRef, hmacSha256Ref, sha256Ref, fitBytesRef_length]
      exact EvalDistEq.bind_left ((h _ _ ⟨hs, hn⟩).probComp (primBaseImpl P) hg) _
    · refine evalDistEq_bind_right_of_support sampleBytes32 fun r1 hr1 => ?_
      refine evalDistEq_bind_right_of_support sampleBytes32 fun r2 hr2 => ?_
      exact EvalDistEq.bind_left
        ((h _ _ ⟨mem_support_sampleBytes32_len hr1, mem_support_sampleBytes32_len hr2⟩).probComp
          (primBaseImpl P) hg) _
  unfold PrfChainKey
  rw [EvalDistEq.evalDist_eq key]

/-! ### One-stage, stateful challengers (`GapSigEufCma`, `PrfMsgKeys`, `PrfHmac`) -/

/-- The real `GapSigEufCma` challenger at secret key `sk` (signing records the messages). -/
@[expose] def sigReal (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (sk : Bytes) :
    QueryImpl (PrimBaseSpec + sigAndDdhSpec) (StateT (List Bytes) ProbComp) :=
  (primBaseImpl P).liftTarget (StateT (List Bytes) ProbComp) +
    ((fun (.sign m) => do
        let r ← liftM sampleRandom64
        let sig := P.sigSign sk m r
        modify (m :: ·)
        return sig : QueryImpl sigOracleSpec (StateT (List Bytes) ProbComp)) +
      (fun (X, Y, Z) => pure (isValidDhTriple X Y Z) :
        QueryImpl gapDhOracleSpec (StateT (List Bytes) ProbComp)))

theorem gapSigEufCma_eq_of_runEqD_base {Good : ImplClass (PrimBaseSpec + sigAndDdhSpec)}
    (hP : CryptoWellFormedPrimitivesδ P)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (A B : GapSigEufCmaAdv) (h : ∀ pk, (∃ sk, pk = P.x25519Base sk) → RunEqD Good (A.run pk) (B.run pk))
    (hg : ∀ sk, Good (List Bytes) (sigReal P isValidDhTriple sk) []) :
    GapSigEufCma P isValidDhTriple A = GapSigEufCma P isValidDhTriple B := by
  have key : gapSigEufCmaExp P isValidDhTriple A =ᵈ gapSigEufCmaExp P isValidDhTriple B := by
    unfold gapSigEufCmaExp
    refine EvalDistEq.bind_right _ fun sk => ?_
    have hpk : ∃ sk0, P.sigPkGen sk = P.x25519Base sk0 :=
      ⟨sk, congrFun hP.toWellFormedPrimitivesδ.sigPkGen_eq_x25519Base sk⟩
    exact EvalDistEq.bind_left (h _ hpk _ (sigReal P isValidDhTriple sk) [] (hg sk)) _
  unfold GapSigEufCma
  rw [EvalDistEq.evalDist_eq key]

theorem gapSigEufCma_eq_of_runEqD {Good : ImplClass (PrimBaseSpec + sigAndDdhSpec)}
    (hP : CryptoWellFormedPrimitivesδ P)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (A B : GapSigEufCmaAdv) (h : ∀ pk, pk.length ≤ 32 → RunEqD Good (A.run pk) (B.run pk))
    (hg : ∀ sk, Good (List Bytes) (sigReal P isValidDhTriple sk) []) :
    GapSigEufCma P isValidDhTriple A = GapSigEufCma P isValidDhTriple B :=
  gapSigEufCma_eq_of_runEqD_base P hP isValidDhTriple A B
    (fun pk ⟨sk, hsk⟩ => h pk (hsk ▸ (hP.x25519Base_len sk).le)) hg

/-- The real `PrfMsgKeys` challenger at bit `b` and seed `mkSeed` (lazy cache when `b = false`). -/
@[expose] def mkReal (b : Bool) (mkSeed : Bytes) :
    QueryImpl (PrimBaseSpec + prfMsgKeysSpec)
      (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) :=
  (primBaseImpl P).liftTarget (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) +
    (fun (.derive salt) => do
      if b then
        return P.deriveMsgKeys mkSeed (some salt.toList)
      else
        let cache ← get
        match cache.find? (fun (s, _) => s == salt) with
        | some (_, out) => return out
        | none =>
          let out ← liftM sampleMessageKeys80
          set ((salt, out) :: cache)
          return out : QueryImpl prfMsgKeysSpec
        (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp))

theorem prfMsgKeys_eq_of_runEqD {Good : ImplClass (PrimBaseSpec + prfMsgKeysSpec)}
    (A B : PrfMsgKeysAdv) (h : RunEqD Good A.run B.run)
    (hg : ∀ b mkSeed, Good _ (mkReal P b mkSeed) []) :
    PrfMsgKeys P A = PrfMsgKeys P B := by
  have key : prfMsgKeysExp P A =ᵈ prfMsgKeysExp P B := by
    unfold prfMsgKeysExp
    refine EvalDistEq.bind_right _ fun b => EvalDistEq.bind_right _ fun mkSeed => ?_
    exact EvalDistEq.bind_left (h _ (mkReal P b mkSeed) [] (hg b mkSeed)) _
  unfold PrfMsgKeys
  rw [EvalDistEq.evalDist_eq key]

/-- The real `PrfHmac` challenger at bit `b` and key `k` (lazy cache when `b = false`). -/
@[expose] def intReal (b : Bool) (k : Bytes) :
    QueryImpl (PrimBaseSpec + prfHmacSpec) (StateT (List (Bytes × Bytes)) ProbComp) :=
  (primBaseImpl P).liftTarget (StateT (List (Bytes × Bytes)) ProbComp) +
    (fun (.eval msg) => do
      if b then
        return hmacSha256Ref P k msg
      else
        let cache ← get
        match cache.find? (fun (m, _) => m == msg) with
        | some (_, t) => return t
        | none =>
          let t ← liftM sampleBytes32
          set ((msg, t) :: cache)
          return t : QueryImpl prfHmacSpec (StateT (List (Bytes × Bytes)) ProbComp))

theorem prfHmac_eq_of_runEqD {Good : ImplClass (PrimBaseSpec + prfHmacSpec)}
    (A B : PrfHmacAdv) (h : RunEqD Good A.run B.run)
    (hg : ∀ b k, Good _ (intReal P b k) []) :
    PrfHmac P A = PrfHmac P B := by
  have key : prfHmacExp P A =ᵈ prfHmacExp P B := by
    unfold prfHmacExp
    refine EvalDistEq.bind_right _ fun b => EvalDistEq.bind_right _ fun k => ?_
    exact EvalDistEq.bind_left (h _ (intReal P b k) [] (hg b k)) _
  unfold PrfHmac
  rw [EvalDistEq.evalDist_eq key]

/-! ### Two-stage, stateless challengers (`KemShCr`, `AeadIndCpa`) -/

/-- Stage-2 inputs of `KemShCr` produced by the real challenger: honest encapsulations. -/
@[expose] def shcrYOK (y : Bytes × Bytes) : Prop :=
  ∃ pk r, P.kemEncaps pk r = some y

theorem kemShCr_eq_of_runEqD2 {Good₂ : ImplClass PrimBaseSpec}
    (hP : CryptoWellFormedPrimitivesδ P) (A B : KemShCrAdv)
    (h : ∀ pk sk, (pk.length ≤ 1568 ∧ sk.length ≤ 3168) →
      RunEqD2 (fun impl => impl = primBaseImpl P) Good₂ (shcrYOK P)
        (A.choosePk pk sk) (fun st y => A.findCollision st y.1 y.2)
        (B.choosePk pk sk) (fun st y => B.findCollision st y.1 y.2))
    (hg : Good₂ Unit (liftImpl (primBaseImpl P)) ()) :
    KemShCr P A = KemShCr P B := by
  have key : kemShCrExp P A =ᵈ kemShCrExp P B := by
    unfold kemShCrExp
    refine evalDistEq_bind_right_of_support (sampleKemKeyGen P) fun kp hkp => ?_
    have hlen := mem_support_sampleKemKeyGen_len P hP hkp
    obtain ⟨pk, sk⟩ := kp
    exact h pk sk hlen (primBaseImpl P) rfl Bool (fun pk' f => do
        let r ← sampleCoins32
        let some (ss, ct) := P.kemEncaps pk' r | return false
        let ct' ← simulateQ (primBaseImpl P) (f (ss, ct))
        return (decide (P.kemDecaps sk ct' = some ss) && decide (ct' ≠ ct ∨ pk' ≠ pk) &&
          decide (ct'.length = kyberCtLen ∧ pk'.length = kyberPkLen))) (by
      intro pk' f g hfg
      refine EvalDistEq.bind_right _ fun r => ?_
      rcases hE : P.kemEncaps pk' r with _ | ⟨ss, ct⟩
      · exact EvalDistEq.refl _
      · exact EvalDistEq.bind_left
          ((hfg (ss, ct) ⟨pk', r, hE⟩).probComp (primBaseImpl P) hg) _)
  unfold KemShCr
  rw [EvalDistEq.evalDist_eq key]

/-- `AeadIndCpa` stage-1 output split into the challenge `(ad, m₀, m₁)` and the state. -/
@[expose] def cpaSplit {St : Type} (r : Bytes × Bytes × Bytes × St) :
    (Bytes × Bytes × Bytes) × St :=
  ((r.1, r.2.1, r.2.2.1), r.2.2.2)

theorem aeadIndCpa_eq_of_runEqD2 {Good₂ : ImplClass PrimBaseSpec} {maxIn2 : ℕ}
    (A B : AeadIndCpaAdv)
    (hEnc : ∀ mk ad pt, (P.aeadEnc mk ad pt).length ≤ pt.length + 24)
    (hB_ch : ∀ r ∈ support (simulateQ (primBaseImpl P) B.choose),
      9 * r.2.1.length + 256 ≤ maxIn2 ∧ 9 * r.2.2.1.length + 256 ≤ maxIn2)
    (h : RunEqD2 (fun impl => impl = primBaseImpl P) Good₂
      (fun y => (BitCodec.encode y).length ≤ maxIn2)
      (cpaSplit <$> A.choose) A.dist (cpaSplit <$> B.choose) B.dist)
    (hg : Good₂ Unit (liftImpl (primBaseImpl P)) ()) :
    AeadIndCpa P A = AeadIndCpa P B := by
  let chSmall (c : Bytes × Bytes × Bytes) : Bool :=
    decide (9 * c.2.1.length + 256 ≤ maxIn2 ∧ 9 * c.2.2.length + 256 ≤ maxIn2)
  have hB_small : ∀ o ∈ support (simulateQ (primBaseImpl P) (cpaSplit <$> B.choose)),
      chSmall o.1 = true := by
    intro o ho
    rw [simulateQ_map, support_map, Set.mem_image] at ho
    obtain ⟨r, hr, rfl⟩ := ho
    simpa [chSmall, cpaSplit] using hB_ch r hr
  have hA_small : ∀ o ∈ support (simulateQ (primBaseImpl P) (cpaSplit <$> A.choose)),
      chSmall o.1 = true := by
    have hDist := h (primBaseImpl P) rfl Bool (fun c _ => pure (chSmall c))
      (fun _ _ _ _ => EvalDistEq.refl _)
    have hSupp := support_eq_of_evalDistEq hDist
    intro o ho
    have hmem : chSmall o.1 ∈ support
        (simulateQ (primBaseImpl P) (cpaSplit <$> A.choose) >>= fun z => pure (chSmall z.1)) := by
      rw [mem_support_bind_iff]
      exact ⟨o, ho, by simp⟩
    rw [hSupp, mem_support_bind_iff] at hmem
    obtain ⟨o', ho', heq⟩ := hmem
    rw [mem_support_pure_iff] at heq
    exact heq.trans (hB_small o' ho')
  have key : aeadIndCpaExp P A =ᵈ aeadIndCpaExp P B := by
    unfold aeadIndCpaExp
    refine EvalDistEq.bind_right _ fun b => EvalDistEq.bind_right _ fun mk => ?_
    let Φ₀ (c : Bytes × Bytes × Bytes)
        (f : Option Bytes → OracleComp PrimBaseSpec Bool) : ProbComp Bool := do
      if c.2.1.length != c.2.2.length then do let coin ← $ᵗ Bool; return coin
      let ct := P.aeadEnc mk c.1 (if b then c.2.2 else c.2.1)
      let b' ← simulateQ (primBaseImpl P) (f (some ct))
      return (b' == b)
    let Φ₁ (c : Bytes × Bytes × Bytes)
        (f : Option Bytes → OracleComp PrimBaseSpec Bool) : ProbComp Bool :=
      if chSmall c = true then Φ₀ c f else pure false
    have h' := h (primBaseImpl P) rfl Bool Φ₁ (by
      intro c f g hfg
      by_cases hsm : chSmall c = true
      · simp only [Φ₁, hsm, ↓reduceIte, Φ₀]
        split
        · exact EvalDistEq.refl _
        · have hsm' : 9 * c.2.1.length + 256 ≤ maxIn2 ∧ 9 * c.2.2.length + 256 ≤ maxIn2 := by
            simpa [chSmall] using hsm
          have hpt : 9 * (if b then c.2.2 else c.2.1).length + 256 ≤ maxIn2 := by
            cases b <;> simp_all
          have hct_len := hEnc mk c.1 (if b then c.2.2 else c.2.1)
          have hct_enc :
              (BitCodec.encode (some (P.aeadEnc mk c.1 (if b then c.2.2 else c.2.1)))).length ≤
              maxIn2 := by
            change (true :: BitCodec.encode (P.aeadEnc mk c.1 (if b then c.2.2 else c.2.1))).length ≤
              maxIn2
            rw [List.length_cons, bytes_encode_len]
            omega
          exact EvalDistEq.bind_left ((hfg _ hct_enc).probComp (primBaseImpl P) hg) _
      · simp only [Φ₁, hsm, Bool.false_eq_true, ↓reduceIte]
        exact EvalDistEq.refl _)
    have hL : (simulateQ (primBaseImpl P) (cpaSplit <$> A.choose) >>= fun o => Φ₀ o.1 (A.dist o.2)) =
        (simulateQ (primBaseImpl P) (cpaSplit <$> A.choose) >>= fun o => Φ₁ o.1 (A.dist o.2)) :=
      bind_congr_of_forall_mem_support _ fun o ho => by simp [Φ₁, hA_small o ho]
    have hR : (simulateQ (primBaseImpl P) (cpaSplit <$> B.choose) >>= fun o => Φ₁ o.1 (B.dist o.2)) =
        (simulateQ (primBaseImpl P) (cpaSplit <$> B.choose) >>= fun o => Φ₀ o.1 (B.dist o.2)) :=
      bind_congr_of_forall_mem_support _ fun o ho => by simp [Φ₁, hB_small o ho]
    have h'' : (simulateQ (primBaseImpl P) (cpaSplit <$> A.choose) >>= fun o => Φ₀ o.1 (A.dist o.2)) =ᵈ
        (simulateQ (primBaseImpl P) (cpaSplit <$> B.choose) >>= fun o => Φ₀ o.1 (B.dist o.2)) := by
      rw [hL, ← hR]; exact h'
    simp only [simulateQ_map, bind_map_left, Φ₀] at h''
    exact h''
  unfold AeadIndCpa
  rw [EvalDistEq.evalDist_eq key]

end PerAssumption

end Computational.Proofs.WordRAM.Form1.AdvTransfer
