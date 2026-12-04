/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.OracleWordRAM
public import Computational.Proofs.WordRAM.Form1.RestrictSupport  -- proof-setup: allow-public-import

/-!
# Wire transport: re-indexing a RAM transducer's challenger spec (SC2)

Untrusted, proofs only. The word-RAM semantics touches the challenger spec only through
`BitCodec.decode` on its domain and `BitCodec.encode` on query/answer pairs. A `WireIso S S'`
records a query renaming `toQ : S.Domain → S'.Domain` with an answer pull-back `ansBack` such that
the bits agree: `S'`-decoding is `S`-decoding followed by `toQ`, and `S'`-pairs encode as the
pulled-back `S`-pairs. Then every RAM object over `S'` is the `S` object post-composed with the
renaming `e.impl : QueryImpl (unifSpec + S) (OracleComp (unifSpec + S'))`:

* `ramStep_transport` … `evalRAMPhase_transport`, `runRAMHandleLoop_transport`,
  `evalKernel_transport`, `runRAMStage1Loop_transport`, `eval1Kernel_transport`,
  `eval2Kernel_transport`: `X_{S'} = simulateQ e.impl X_S`.
* `simulateQ_evalKernel_transport` (and the two-stage `eval1`/`eval2` forms): for any `impl` on
  `unifSpec + S'` into any lawful monad, `simulateQ impl X_{S'} = simulateQ (impl ∘ₛ e.impl) X_S`.
  This is the shape consumed by capQ wrappers over the outer spec and by stateful challengers.
* `eval_transport` / `eval1_transport` / `eval2_transport`: under bridge compatibility
  `simulateQ b'.toQueryImpl (e.impl q) = b.toQueryImpl q`, the trusted `eval` over `S'` equals
  the `eval` over `S` with bridge `b`.
* Halting: `supportAnsLe_transport_subset`, `RAMPhaseHalts_transport`,
  `RAMHandleChainHaltsWithin_transport`, `RAMStage1ChainHaltsWithin_transport`.
-/

public section

set_option autoImplicit false

open Computational.Proofs.WordRAM.Form1.RestrictSupport (mem_supportWhere_bind supportAnsLe_eq_supportWhere supportWhere supportWhere_pure)
open MainSecurity (BitCodec GameWireCodec OracleRAMTransducer RAMCfg RAMHandleChainHaltsWithin RAMHandleLoopHalts RAMMacros RAMPhaseHalts RAMProgram RAMSnapshot RAMStage1ChainHaltsWithin RAMStage1LoopHalts RAMStage2DoneHalts RAMStage2PausedHalts RAMStage2PostLoopHalts RAMTransducerMid TargetWireBridge RAMBudget TwoStageRAMBudget LawfulBitCodec CanonBitCodec RAMTransducerBounded RAMTwoStageBounded TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec WireCodec evalRAMPhase ramLiftCoins ramRunPhase ramRunWithin ramStep ramStepWithin runRAMHandleLoop runRAMStage1Loop supportAnsLe unpackWords)
open Set (iUnion)

namespace Computational.Proofs.WordRAM.Session.WireTransport

open OracleComp OracleSpec

/-! ## 1. Wire isomorphisms -/

/-- Bit-level agreement of two challenger specs along a query renaming. -/
structure WireIso {ιS ιS' : Type} (S : OracleSpec ιS) (S' : OracleSpec ιS')
    [BitCodec S.Domain] [BitCodec (Σ q : S.Domain, S.Range q)]
    [BitCodec S'.Domain] [BitCodec (Σ q : S'.Domain, S'.Range q)] where
  /-- Query renaming. -/
  toQ : S.Domain → S'.Domain
  /-- Answer pull-back. -/
  ansBack : (q : S.Domain) → S'.Range (toQ q) → S.Range q
  /-- `S'`-decoding is `S`-decoding followed by the renaming. -/
  decode_eq : ∀ bs : List Bool, MainSecurity.BitCodec.decode (α := S'.Domain) bs =
    (MainSecurity.BitCodec.decode (α := S.Domain) bs).map (fun p => (toQ p.1, p.2))
  /-- Renamed queries encode identically. -/
  encQ_eq : ∀ q : S.Domain, MainSecurity.BitCodec.encode (toQ q) = MainSecurity.BitCodec.encode q
  /-- Renamed query/answer pairs encode as the pulled-back pairs. -/
  encQA_eq : ∀ (q : S.Domain) (a : S'.Range (toQ q)),
    MainSecurity.BitCodec.encode (⟨toQ q, a⟩ : Σ q' : S'.Domain, S'.Range q') =
      MainSecurity.BitCodec.encode (⟨q, ansBack q a⟩ : Σ q' : S.Domain, S.Range q')

variable {ιS ιS' : Type} {S : OracleSpec ιS} {S' : OracleSpec ιS'}
  [BitCodec S.Domain] [BitCodec (Σ q : S.Domain, S.Range q)]
  [BitCodec S'.Domain] [BitCodec (Σ q : S'.Domain, S'.Range q)]

/-- The identity wire isomorphism. -/
@[expose] def WireIso.refl (S : OracleSpec ιS) [BitCodec S.Domain] [BitCodec (Σ q : S.Domain, S.Range q)] :
    WireIso S S where
  toQ q := q
  ansBack _ a := a
  decode_eq bs := by cases MainSecurity.BitCodec.decode (α := S.Domain) bs <;> rfl
  encQ_eq _ := rfl
  encQA_eq _ _ := rfl

/-- The renaming as a query implementation: coins pass through, `S`-queries become renamed
`S'`-queries with pulled-back answers. -/
@[expose] def WireIso.impl (e : WireIso S S') : QueryImpl (unifSpec + S) (OracleComp (unifSpec + S'))
  | .inl u => (query (spec := unifSpec + S') (.inl u) : OracleComp (unifSpec + S') (unifSpec.Range u))
  | .inr q => e.ansBack q <$>
      (query (spec := unifSpec + S') (.inr (e.toQ q)) : OracleComp (unifSpec + S') (S'.Range (e.toQ q)))

@[simp] theorem WireIso.impl_inl (e : WireIso S S') (u : ℕ) :
    e.impl (.inl u) =
      (query (spec := unifSpec + S') (.inl u) : OracleComp (unifSpec + S') (unifSpec.Range u)) := rfl

@[simp] theorem WireIso.impl_inr (e : WireIso S S') (q : S.Domain) :
    e.impl (.inr q) = e.ansBack q <$>
      (query (spec := unifSpec + S') (.inr (e.toQ q)) :
        OracleComp (unifSpec + S') (S'.Range (e.toQ q))) := rfl

/-- Coin queries pass through the renaming. -/
theorem simulateQ_impl_inl (e : WireIso S S') (u : ℕ) :
    simulateQ e.impl
        (query (spec := unifSpec + S) (.inl u) : OracleComp (unifSpec + S) (unifSpec.Range u)) =
      (query (spec := unifSpec + S') (.inl u) : OracleComp (unifSpec + S') (unifSpec.Range u)) := by
  simp [WireIso.impl]

/-! ## 2. Single instructions and phases -/

section Phase

variable (e : WireIso S S')

/-- Macro coins commute with the renaming. -/
theorem simulateQ_ramLiftCoins_transport {α : Type} (oa : OracleComp unifSpec α) :
    simulateQ e.impl (simulateQ (ramLiftCoins S) oa) = simulateQ (ramLiftCoins S') oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind u mx ih =>
    simp only [simulateQ_bind, ih]
    simp [ramLiftCoins]

theorem ramStep_transport {r : Nat} (w : Nat) (M : RAMMacros) (p : RAMProgram r) (c : RAMCfg r) :
    ramStep (spec := S') w M p c = simulateQ e.impl (ramStep (spec := S) w M p c) := by
  unfold ramStep
  dsimp only
  split
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · split_ifs
    · rw [e.decode_eq]
      cases MainSecurity.BitCodec.decode (α := S.Domain) (unpackWords w c.data.mem (c.data.regs _) (c.data.regs _))
        with
      | none => simp
      | some p =>
        obtain ⟨q, rest⟩ := p
        simp only [Option.map_some, simulateQ_bind]
        simp [e.encQA_eq]
    · simp
  · split_ifs
    · rw [simulateQ_bind, simulateQ_ramLiftCoins_transport]
      refine bind_congr fun o => ?_
      split
      · simp
      · split_ifs <;> simp
    · simp
  · split_ifs <;> simp

theorem ramStepWithin_transport {r : Nat} (w : Nat) (M : RAMMacros) (maxTime : Nat)
    (p : RAMProgram r) (c : RAMCfg r) :
    ramStepWithin (spec := S') w M maxTime p c =
      simulateQ e.impl (ramStepWithin (spec := S) w M maxTime p c) := by
  unfold ramStepWithin
  split
  · simp
  · split_ifs
    · rw [simulateQ_bind, ramStep_transport e]
      refine bind_congr fun o => ?_
      split
      · split_ifs <;> simp
      · split_ifs <;> simp
      · simp
    · simp

theorem ramRunWithin_transport {r : Nat} (w : Nat) (M : RAMMacros) (p : RAMProgram r)
    (maxTime : Nat) : ∀ (n : Nat) (c : RAMCfg r),
    ramRunWithin (spec := S') w M p maxTime n c =
      simulateQ e.impl (ramRunWithin (spec := S) w M p maxTime n c)
  | 0, _ => by simp [ramRunWithin]
  | n + 1, c => by
    unfold ramRunWithin
    rw [simulateQ_bind, ramStepWithin_transport e]
    refine bind_congr fun o => ?_
    split
    · exact ramRunWithin_transport w M p maxTime n _
    · simp
    · simp

theorem ramRunPhase_transport {r : Nat} (w : Nat) (M : RAMMacros) (p : RAMProgram r) (fuel : Nat)
    (snap : RAMSnapshot r) (bs : List Bool) :
    ramRunPhase (spec := S') w M p fuel snap bs =
      simulateQ e.impl (ramRunPhase (spec := S) w M p fuel snap bs) := by
  unfold ramRunPhase
  split
  · simp
  · exact ramRunWithin_transport e w M p fuel fuel _

theorem evalRAMPhase_transport {r : Nat} (w : Nat) (M : RAMMacros) (p : RAMProgram r) (fuel : Nat)
    (snap : RAMSnapshot r) (bs : List Bool) :
    evalRAMPhase (spec := S') w M p fuel snap bs =
      simulateQ e.impl (evalRAMPhase (spec := S) w M p fuel snap bs) := by
  unfold evalRAMPhase
  rw [simulateQ_bind, ramRunPhase_transport e]
  refine bind_congr fun o => ?_
  split <;> simp

end Phase

/-! ## 3. Handle loops and kernels -/

section Loop

variable (e : WireIso S S') {ιG : Type} {G : OracleSpec ιG} {aOut : Type} {r : Nat}
  (w : Nat) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G.Domain → Nat)
  (game : GameWireCodec G) (cAOut : WireCodec aOut)

theorem runRAMHandleLoop_transport (oa : OracleComp (unifSpec + G) aOut) :
    ∀ (fuel : Nat) (snap : RAMSnapshot r),
    runRAMHandleLoop (W_chal := S') w M handleP tStep game cAOut oa fuel snap =
      simulateQ e.impl (runRAMHandleLoop (W_chal := S) w M handleP tStep game cAOut oa fuel snap) := by
  induction oa using OracleComp.inductionOn with
  | pure b => intro fuel snap; simp [runRAMHandleLoop]
  | query_bind t mx ih =>
    intro fuel snap
    rcases t with u | t
    · have h1 : ∀ {ι' : Type} {S'' : OracleSpec ι'} [BitCodec S''.Domain]
          [BitCodec (Σ q : S''.Domain, S''.Range q)],
          runRAMHandleLoop (W_chal := S'') w M handleP tStep game cAOut
            (liftM ((unifSpec + G).query (.inl u)) >>= mx) fuel snap =
          (query (spec := unifSpec + S'') (.inl u) : OracleComp (unifSpec + S'') (unifSpec.Range u))
            >>= fun x => runRAMHandleLoop (W_chal := S'') w M handleP tStep game cAOut (mx x) fuel
              snap := by
        intros; simp [runRAMHandleLoop]
      rw [h1, h1, simulateQ_bind, simulateQ_impl_inl e]
      exact bind_congr fun x => ih x _ _
    · rcases fuel with _ | fuel
      · simp [runRAMHandleLoop]
      · have h1 : runRAMHandleLoop (W_chal := S') w M handleP tStep game cAOut
            (liftM ((unifSpec + G).query (.inr t)) >>= mx) (fuel + 1) snap =
            evalRAMPhase (spec := S') w M handleP (tStep t) snap (game.encQ t) >>= fun p =>
              runRAMHandleLoop (W_chal := S') w M handleP tStep game cAOut
                (mx (game.decR t p.1)) fuel p.2 := by simp [runRAMHandleLoop]
        have h2 : runRAMHandleLoop (W_chal := S) w M handleP tStep game cAOut
            (liftM ((unifSpec + G).query (.inr t)) >>= mx) (fuel + 1) snap =
            evalRAMPhase (spec := S) w M handleP (tStep t) snap (game.encQ t) >>= fun p =>
              runRAMHandleLoop (W_chal := S) w M handleP tStep game cAOut
                (mx (game.decR t p.1)) fuel p.2 := by simp [runRAMHandleLoop]
        rw [h1, h2, simulateQ_bind, evalRAMPhase_transport e]
        exact bind_congr fun p => ih _ _ _

end Loop

/-- Replace the bridge of a one-stage wire spec, keeping all codecs. -/
@[expose] def _root_.MainSecurity.TransducerWireSpec.withBridge {ιG ιW ιT ιW' ιT' : Type}
    {G : OracleSpec ιG} {W : OracleSpec ιW} {T : OracleSpec ιT} {W' : OracleSpec ιW'}
    {T' : OracleSpec ιT'} {In aIn aOut Out : Type} (w : TransducerWireSpec G W T In aIn aOut Out)
    (b : TargetWireBridge W' T') : TransducerWireSpec G W' T' In aIn aOut Out where
  cIn := w.cIn
  cAIn := w.cAIn
  cAOut := w.cAOut
  cOut := w.cOut
  game := w.game
  bridge := b

/-- Replace both bridges of a two-stage wire spec, keeping all codecs. -/
@[expose] def _root_.MainSecurity.TwoStageWireSpec.withBridges {ιG ιW₁ ιW₂ ιT ιW₁' ιW₂' ιT' : Type}
    {G : OracleSpec ιG} {W₁ : OracleSpec ιW₁} {W₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {W₁' : OracleSpec ιW₁'} {W₂' : OracleSpec ιW₂'} {T' : OracleSpec ιT'}
    {In₁ Ch In₂ aIn aOut Out : Type} (w : TwoStageWireSpec G W₁ W₂ T In₁ Ch In₂ aIn aOut Out)
    (b₁ : TargetWireBridge W₁' T') (b₂ : TargetWireBridge W₂' T') :
    TwoStageWireSpec G W₁' W₂' T' In₁ Ch In₂ aIn aOut Out where
  cIn₁ := w.cIn₁
  cCh := w.cCh
  cIn₂ := w.cIn₂
  cAIn := w.cAIn
  cAOut := w.cAOut
  cOut := w.cOut
  game := w.game
  bridge₁ := b₁
  bridge₂ := b₂

section Kernel

variable (e : WireIso S S') {ιG ιT' : Type} {G : OracleSpec ιG}
  {T' : OracleSpec ιT'} {In aIn aOut Out : Type}
  (R : OracleRAMTransducer) (wd : Nat) (M : RAMMacros)
  (w : TransducerWireSpec G S' T' In aIn aOut Out) (b : TargetWireBridge S T')
  (A : aIn → OracleComp (unifSpec + G) aOut) (x : In) (qFuel : Nat)

/-- **Kernel transport.** The trusted kernel over `S'` is the `S` kernel post-composed with the
renaming. -/
theorem evalKernel_transport :
    R.evalKernel wd M w A x qFuel =
      simulateQ e.impl (R.evalKernel wd M (w.withBridge b) A x qFuel) := by
  unfold MainSecurity.OracleRAMTransducer.evalKernel
  rw [simulateQ_bind, evalRAMPhase_transport e]
  refine bind_congr fun p => ?_
  rcases p with ⟨aBits, snap₀⟩
  dsimp only
  rw [simulateQ_bind, runRAMHandleLoop_transport e]
  refine bind_congr fun p => ?_
  rcases p with ⟨b', snap₁⟩
  dsimp only
  rw [simulateQ_bind, evalRAMPhase_transport e]
  refine bind_congr fun p => ?_
  rcases p with ⟨outBits, _⟩
  simp [MainSecurity.TransducerWireSpec.withBridge]

/-- **Kernel transport under any implementation** (capQ wrappers, stateful challengers). -/
theorem simulateQ_evalKernel_transport {m : Type → Type*} [Monad m] [LawfulMonad m]
    (impl : QueryImpl (unifSpec + S') m) :
    simulateQ impl (R.evalKernel wd M w A x qFuel) =
      simulateQ (impl ∘ₛ e.impl) (R.evalKernel wd M (w.withBridge b) A x qFuel) := by
  rw [evalKernel_transport e, QueryImpl.simulateQ_compose]

/-- **Eval transport.** Under bridge compatibility, the trusted `eval` over `S'` is the `eval`
over `S` with bridge `b`. -/
theorem eval_transport
    (hcompat : ∀ q, simulateQ w.bridge.toQueryImpl (e.impl q) = b.toQueryImpl q) :
    R.eval wd M w A x qFuel = R.eval wd M (w.withBridge b) A x qFuel := by
  unfold MainSecurity.OracleRAMTransducer.eval
  rw [evalKernel_transport e, ← QueryImpl.simulateQ_compose]
  congr 1
  funext q
  exact hcompat q

end Kernel

section TwoStage

variable {ιS₁ ιS₁' ιS₂ ιS₂' : Type} {S₁ : OracleSpec ιS₁} {S₁' : OracleSpec ιS₁'}
  {S₂ : OracleSpec ιS₂} {S₂' : OracleSpec ιS₂'}
  [BitCodec S₁.Domain] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
  [BitCodec S₁'.Domain] [BitCodec (Σ q : S₁'.Domain, S₁'.Range q)]
  [BitCodec S₂.Domain] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]
  [BitCodec S₂'.Domain] [BitCodec (Σ q : S₂'.Domain, S₂'.Range q)]
  (e₁ : WireIso S₁ S₁') (e₂ : WireIso S₂ S₂')

omit [BitCodec S₂.Domain] [BitCodec (Σ q : S₂.Domain, S₂.Range q)] [BitCodec S₂'.Domain]
    [BitCodec (Σ q : S₂'.Domain, S₂'.Range q)] in
theorem runRAMStage1Loop_transport {ιG : Type} {G : OracleSpec ιG} {Ch aOut : Type} {r : Nat}
    (w : Nat) (M : RAMMacros) (handlePreP : RAMProgram r) (tPre : G.Domain → Nat)
    (chDoneP : RAMProgram r) (tCD : Nat) (game : GameWireCodec G) (cCh : WireCodec Ch)
    (cAOut : WireCodec aOut) (oa : OracleComp (unifSpec + G) aOut) :
    ∀ (fuel : Nat) (snap : RAMSnapshot r),
    runRAMStage1Loop (W_chal₁ := S₁') w M handlePreP tPre chDoneP tCD game cCh cAOut oa fuel snap =
      simulateQ e₁.impl
        (runRAMStage1Loop (W_chal₁ := S₁) w M handlePreP tPre chDoneP tCD game cCh cAOut oa fuel
          snap) := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro fuel snap
    simp only [runRAMStage1Loop, OracleComp.construct_pure]
    rw [simulateQ_bind, evalRAMPhase_transport e₁]
    refine bind_congr fun p => ?_
    simp
  | query_bind t mx ih =>
    intro fuel snap
    rcases t with u | t
    · have h1 : ∀ {ι' : Type} {S'' : OracleSpec ι'} [BitCodec S''.Domain]
          [BitCodec (Σ q : S''.Domain, S''.Range q)],
          runRAMStage1Loop (W_chal₁ := S'') w M handlePreP tPre chDoneP tCD game cCh cAOut
            (liftM ((unifSpec + G).query (.inl u)) >>= mx) fuel snap =
          (query (spec := unifSpec + S'') (.inl u) : OracleComp (unifSpec + S'') (unifSpec.Range u))
            >>= fun x => runRAMStage1Loop (W_chal₁ := S'') w M handlePreP tPre chDoneP tCD game cCh
              cAOut (mx x) fuel snap := by
        intros; simp [runRAMStage1Loop]
      rw [h1, h1, simulateQ_bind, simulateQ_impl_inl e₁]
      exact bind_congr fun x => ih x _ _
    · rcases fuel with _ | fuel
      · simp only [runRAMStage1Loop, OracleComp.construct_query_bind]
        rw [simulateQ_bind, evalRAMPhase_transport e₁]
        refine bind_congr fun p => ?_
        simp
      · have h1 : ∀ {ι' : Type} {S'' : OracleSpec ι'} [BitCodec S''.Domain]
            [BitCodec (Σ q : S''.Domain, S''.Range q)],
            runRAMStage1Loop (W_chal₁ := S'') w M handlePreP tPre chDoneP tCD game cCh cAOut
              (liftM ((unifSpec + G).query (.inr t)) >>= mx) (fuel + 1) snap =
            evalRAMPhase (spec := S'') w M handlePreP (tPre t) snap (game.encQ t) >>= fun p =>
              match p.1 with
              | true :: chBits => pure (cCh.decodeOut chBits, .paused t p.2 mx)
              | false :: respBits =>
                  runRAMStage1Loop (W_chal₁ := S'') w M handlePreP tPre chDoneP tCD game cCh
                    cAOut (mx (game.decR t respBits)) fuel p.2
              | [] =>
                  runRAMStage1Loop (W_chal₁ := S'') w M handlePreP tPre chDoneP tCD game cCh
                    cAOut (mx (game.decR t [])) fuel p.2 := by
          intros
          simp only [runRAMStage1Loop, OracleComp.construct_query_bind]
          rfl
        rw [h1, h1, simulateQ_bind, evalRAMPhase_transport e₁]
        refine bind_congr fun p => ?_
        rcases p with ⟨outBits, snap'⟩
        dsimp only
        rcases outBits with _ | ⟨_ | _, rest⟩
        · exact ih _ _ _
        · exact ih _ _ _
        · simp

variable {ιG ιT' : Type} {G : OracleSpec ιG} {T' : OracleSpec ιT'}
  {In₁ Ch In₂ aIn aOut Out : Type} (R : TwoStageRAMTransducer) (wd : Nat) (M : RAMMacros)
  (w : TwoStageWireSpec G S₁' S₂' T' In₁ Ch In₂ aIn aOut Out)
  (b₁ : TargetWireBridge S₁ T') (b₂ : TargetWireBridge S₂ T')

omit [BitCodec S₂.Domain] [BitCodec (Σ q : S₂.Domain, S₂.Range q)] [BitCodec S₂'.Domain]
    [BitCodec (Σ q : S₂'.Domain, S₂'.Range q)] in
theorem eval1Kernel_transport (A : aIn → OracleComp (unifSpec + G) aOut) (x₁ : In₁)
    (qFuel₁ : Nat) :
    R.eval1Kernel wd M w A x₁ qFuel₁ =
      simulateQ e₁.impl (R.eval1Kernel wd M (w.withBridges b₁ b₂) A x₁ qFuel₁) := by
  unfold MainSecurity.TwoStageRAMTransducer.eval1Kernel
  rw [simulateQ_bind, evalRAMPhase_transport e₁]
  refine bind_congr fun p => ?_
  rcases p with ⟨aBits, snap₀⟩
  exact runRAMStage1Loop_transport e₁ _ _ _ _ _ _ _ _ _ _ _ _

omit [BitCodec S₁.Domain] [BitCodec (Σ q : S₁.Domain, S₁.Range q)] [BitCodec S₁'.Domain]
    [BitCodec (Σ q : S₁'.Domain, S₁'.Range q)] in
theorem eval2Kernel_transport (mid : RAMTransducerMid G aOut R.r) (x₂ : In₂) (qFuel₂ : Nat) :
    R.eval2Kernel wd M w mid x₂ qFuel₂ =
      simulateQ e₂.impl (R.eval2Kernel wd M (w.withBridges b₁ b₂) mid x₂ qFuel₂) := by
  unfold MainSecurity.TwoStageRAMTransducer.eval2Kernel
  rcases mid with ⟨b, snap⟩ | ⟨t, snap, cont⟩
  · dsimp only
    rw [simulateQ_bind, evalRAMPhase_transport e₂]
    refine bind_congr fun p => ?_
    simp [MainSecurity.TwoStageWireSpec.withBridges]
  · dsimp only
    rw [simulateQ_bind, evalRAMPhase_transport e₂]
    refine bind_congr fun p => ?_
    rcases p with ⟨respBits, snap₁⟩
    dsimp only
    rw [simulateQ_bind, runRAMHandleLoop_transport e₂]
    refine bind_congr fun p => ?_
    rcases p with ⟨b', snap₂⟩
    dsimp only
    rw [simulateQ_bind, evalRAMPhase_transport e₂]
    refine bind_congr fun p => ?_
    simp [MainSecurity.TwoStageWireSpec.withBridges]

omit [BitCodec S₂.Domain] [BitCodec (Σ q : S₂.Domain, S₂.Range q)] [BitCodec S₂'.Domain]
    [BitCodec (Σ q : S₂'.Domain, S₂'.Range q)] in
theorem eval1_transport
    (hcompat : ∀ q, simulateQ w.bridge₁.toQueryImpl (e₁.impl q) = b₁.toQueryImpl q)
    (A : aIn → OracleComp (unifSpec + G) aOut) (x₁ : In₁) (qFuel₁ : Nat) :
    R.eval1 wd M w A x₁ qFuel₁ = R.eval1 wd M (w.withBridges b₁ b₂) A x₁ qFuel₁ := by
  unfold MainSecurity.TwoStageRAMTransducer.eval1
  rw [eval1Kernel_transport e₁ R wd M w b₁ b₂, ← QueryImpl.simulateQ_compose]
  congr 1
  funext q
  exact hcompat q

omit [BitCodec S₁.Domain] [BitCodec (Σ q : S₁.Domain, S₁.Range q)] [BitCodec S₁'.Domain]
    [BitCodec (Σ q : S₁'.Domain, S₁'.Range q)] in
theorem eval2_transport
    (hcompat : ∀ q, simulateQ w.bridge₂.toQueryImpl (e₂.impl q) = b₂.toQueryImpl q)
    (mid : RAMTransducerMid G aOut R.r) (x₂ : In₂) (qFuel₂ : Nat) :
    R.eval2 wd M w mid x₂ qFuel₂ = R.eval2 wd M (w.withBridges b₁ b₂) mid x₂ qFuel₂ := by
  unfold MainSecurity.TwoStageRAMTransducer.eval2
  rw [eval2Kernel_transport e₂ R wd M w b₁ b₂, ← QueryImpl.simulateQ_compose]
  congr 1
  funext q
  exact hcompat q

end TwoStage

/-! ## 4. Halting and query caps -/

section Halts

omit [BitCodec S'.Domain] [BitCodec (Σ q : S'.Domain, S'.Range q)] in
/-- Restricted support of a mapped single query. -/
theorem mem_supportWhere_map_query {P : ∀ q : S'.Domain, S'.Range q → Prop} {β : Type}
    (q' : S'.Domain) (f : S'.Range q' → β) {y : β}
    (h : y ∈ supportWhere P (f <$>
      (query (spec := unifSpec + S') (.inr q') : OracleComp (unifSpec + S') (S'.Range q')))) :
    ∃ a, P q' a ∧ f a = y := by
  rw [map_eq_bind_pure_comp] at h
  change y ∈ ⋃ (a : S'.Range q') (_ : P q' a), supportWhere P (pure (f a)) at h
  simp only [Set.mem_iUnion, supportWhere_pure, Set.mem_singleton_iff] at h
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a, ha, rfl⟩

variable (e : WireIso S S')

/-- Answer-bounded support only shrinks along the renaming. -/
theorem supportAnsLe_transport_subset (nAns : Nat) {α : Type} (oa : OracleComp (unifSpec + S) α) :
    supportAnsLe (spec := S') nAns (simulateQ e.impl oa) ⊆ supportAnsLe (spec := S) nAns oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro y hy; simpa [supportAnsLe_eq_supportWhere] using hy
  | query_bind t mx ih =>
    intro y hy
    rw [simulateQ_bind, supportAnsLe_eq_supportWhere, mem_supportWhere_bind] at hy
    obtain ⟨a, ha, hv⟩ := hy
    rw [← supportAnsLe_eq_supportWhere] at hv
    rcases t with u | q
    · change y ∈ ⋃ v, supportAnsLe (spec := S) nAns (mx v)
      exact Set.mem_iUnion.2 ⟨a, ih a hv⟩
    · have ha2 : a ∈ supportWhere (fun q a =>
          (MainSecurity.BitCodec.encode (⟨q, a⟩ : Σ q' : S'.Domain, S'.Range q')).length ≤
            (MainSecurity.BitCodec.encode q).length + nAns) (e.ansBack q <$>
          (query (spec := unifSpec + S') (.inr (e.toQ q)) :
            OracleComp (unifSpec + S') (S'.Range (e.toQ q)))) := by
        simpa [WireIso.impl] using ha
      obtain ⟨a', ha', rfl⟩ := mem_supportWhere_map_query (e.toQ q) (e.ansBack q) ha2
      change y ∈ ⋃ (a : S.Range q)
        (_ : (MainSecurity.BitCodec.encode (⟨q, a⟩ : Σ q' : S.Domain, S.Range q')).length ≤
          (MainSecurity.BitCodec.encode q).length + nAns), supportAnsLe (spec := S) nAns (mx a)
      simp only [Set.mem_iUnion]
      refine ⟨e.ansBack q a', ?_, ih _ hv⟩
      rw [← e.encQA_eq, ← e.encQ_eq]
      exact ha'

include e in
/-- **Phase halting transport** (with a weakened postcondition). -/
theorem RAMPhaseHalts_transport {r : Nat} (w : Nat) (M : RAMMacros) (p : RAMProgram r)
    (T Q Sp nAns : Nat) {post post' : List Bool → RAMSnapshot r → Prop}
    (hpost : ∀ o s, post o s → post' o s) {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseHalts S w M p T Q Sp nAns post snap bs) :
    RAMPhaseHalts S' w M p T Q Sp nAns post' snap bs := by
  intro o ho
  rw [ramRunPhase_transport e] at ho
  obtain ⟨out, c, rfl, h1, h2, h3, h4⟩ := h o (supportAnsLe_transport_subset e _ _ ho)
  exact ⟨out, c, rfl, h1, h2, h3, hpost _ _ h4⟩

end Halts

section HaltsKernel

variable (e : WireIso S S') {ιG ιT' : Type} {G : OracleSpec ιG}
  {T' : OracleSpec ιT'} {In aIn aOut Out : Type}
  (R : OracleRAMTransducer) (wd : Nat) (M : RAMMacros)
  (w : TransducerWireSpec G S' T' In aIn aOut Out) (b : TargetWireBridge S T')

include e in
theorem RAMHandleLoopHalts_transport (n_in Sp : Nat) :
    ∀ (fuel : Nat) (snap : RAMSnapshot R.r),
      RAMHandleLoopHalts (w.withBridge b) R wd M n_in Sp fuel snap →
      RAMHandleLoopHalts w R wd M n_in Sp fuel snap
  | 0, _, h => fun b' hb => RAMPhaseHalts_transport e _ _ _ _ _ _ _ (fun _ _ x => x) (h b' hb)
  | fuel + 1, _, h =>
      ⟨fun b' hb => RAMPhaseHalts_transport e _ _ _ _ _ _ _ (fun _ _ x => x) (h.1 b' hb),
       fun t ht => RAMPhaseHalts_transport e _ _ _ _ _ _ _
        (fun _ s' hx => RAMHandleLoopHalts_transport n_in Sp fuel s' hx) (h.2 t ht)⟩

include e in
/-- **Chain halting transport.** -/
theorem RAMHandleChainHaltsWithin_transport (qFuel n_in Sp : Nat)
    (h : RAMHandleChainHaltsWithin (w.withBridge b) R wd M qFuel n_in Sp) :
    RAMHandleChainHaltsWithin w R wd M qFuel n_in Sp := fun x hx =>
  RAMPhaseHalts_transport e _ _ _ _ _ _ _
    (fun _ s hs => ⟨hs.1, RAMHandleLoopHalts_transport e R wd M w b n_in Sp qFuel s hs.2⟩)
    (h x hx)

end HaltsKernel

section HaltsTwoStage

variable {ιS₁ ιS₁' ιS₂ ιS₂' : Type} {S₁ : OracleSpec ιS₁} {S₁' : OracleSpec ιS₁'}
  {S₂ : OracleSpec ιS₂} {S₂' : OracleSpec ιS₂'}
  [BitCodec S₁.Domain] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
  [BitCodec S₁'.Domain] [BitCodec (Σ q : S₁'.Domain, S₁'.Range q)]
  [BitCodec S₂.Domain] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]
  [BitCodec S₂'.Domain] [BitCodec (Σ q : S₂'.Domain, S₂'.Range q)]
  (e₁ : WireIso S₁ S₁') (e₂ : WireIso S₂ S₂')
  {ιG ιT' : Type} {G : OracleSpec ιG} {T' : OracleSpec ιT'}
  {In₁ Ch In₂ aIn aOut Out : Type} (R : TwoStageRAMTransducer) (wd : Nat) (M : RAMMacros)
  (w : TwoStageWireSpec G S₁' S₂' T' In₁ Ch In₂ aIn aOut Out)
  (b₁ : TargetWireBridge S₁ T') (b₂ : TargetWireBridge S₂ T')

omit [BitCodec S₁.Domain] [BitCodec (Σ q : S₁.Domain, S₁.Range q)] [BitCodec S₁'.Domain]
    [BitCodec (Σ q : S₁'.Domain, S₁'.Range q)] in
include e₂ in
theorem RAMStage2DoneHalts_transport (n_in Sp : Nat) (b : aOut) (snap : RAMSnapshot R.r)
    (h : RAMStage2DoneHalts (w.withBridges b₁ b₂) R wd M n_in Sp b snap) :
    RAMStage2DoneHalts w R wd M n_in Sp b snap := fun x₂ hx =>
  RAMPhaseHalts_transport e₂ _ _ _ _ _ _ _ (fun _ _ y => y) (h x₂ hx)

omit [BitCodec S₁.Domain] [BitCodec (Σ q : S₁.Domain, S₁.Range q)] [BitCodec S₁'.Domain]
    [BitCodec (Σ q : S₁'.Domain, S₁'.Range q)] in
include e₂ in
theorem RAMStage2PostLoopHalts_transport (n_in Sp : Nat) (x₂ : In₂) :
    ∀ (fuel : Nat) (snap : RAMSnapshot R.r),
      RAMStage2PostLoopHalts (w.withBridges b₁ b₂) R wd M n_in Sp x₂ fuel snap →
      RAMStage2PostLoopHalts w R wd M n_in Sp x₂ fuel snap
  | 0, _, h => fun b' hb => RAMPhaseHalts_transport e₂ _ _ _ _ _ _ _ (fun _ _ y => y) (h b' hb)
  | fuel + 1, _, h =>
      ⟨fun b' hb => RAMPhaseHalts_transport e₂ _ _ _ _ _ _ _ (fun _ _ y => y) (h.1 b' hb),
       fun t ht => RAMPhaseHalts_transport e₂ _ _ _ _ _ _ _
        (fun _ s' hx => RAMStage2PostLoopHalts_transport n_in Sp x₂ fuel s' hx) (h.2 t ht)⟩

omit [BitCodec S₁.Domain] [BitCodec (Σ q : S₁.Domain, S₁.Range q)] [BitCodec S₁'.Domain]
    [BitCodec (Σ q : S₁'.Domain, S₁'.Range q)] in
include e₂ in
theorem RAMStage2PausedHalts_transport (qFuel₂ n_in Sp : Nat) (snap : RAMSnapshot R.r)
    (h : RAMStage2PausedHalts (w.withBridges b₁ b₂) R wd M qFuel₂ n_in Sp snap) :
    RAMStage2PausedHalts w R wd M qFuel₂ n_in Sp snap := fun x₂ hx =>
  RAMPhaseHalts_transport e₂ _ _ _ _ _ _ _
    (fun _ s hs => RAMStage2PostLoopHalts_transport e₂ R wd M w b₁ b₂ n_in Sp x₂ qFuel₂ s hs)
    (h x₂ hx)

include e₁ e₂ in
theorem RAMStage1LoopHalts_transport (qFuel₂ n_in Sp : Nat) :
    ∀ (fuel : Nat) (snap : RAMSnapshot R.r),
      RAMStage1LoopHalts (w.withBridges b₁ b₂) R wd M qFuel₂ n_in Sp fuel snap →
      RAMStage1LoopHalts w R wd M qFuel₂ n_in Sp fuel snap
  | 0, _, h => fun b' hb => RAMPhaseHalts_transport e₁ _ _ _ _ _ _ _
      (fun _ s hs => ⟨hs.1, RAMStage2DoneHalts_transport e₂ R wd M w b₁ b₂ n_in Sp b' s hs.2⟩)
      (h b' hb)
  | fuel + 1, _, h =>
      ⟨fun b' hb => RAMPhaseHalts_transport e₁ _ _ _ _ _ _ _
        (fun _ s hs => ⟨hs.1, RAMStage2DoneHalts_transport e₂ R wd M w b₁ b₂ n_in Sp b' s hs.2⟩)
        (h.1 b' hb),
       fun t ht => RAMPhaseHalts_transport e₁ _ _ _ _ _ _ _
        (fun o s' hx => by
          rcases o with _ | ⟨_ | _, rest⟩
          · exact hx
          · exact RAMStage1LoopHalts_transport qFuel₂ n_in Sp fuel s' hx
          · exact ⟨hx.1, RAMStage2PausedHalts_transport e₂ R wd M w b₁ b₂ qFuel₂ n_in Sp s' hx.2⟩)
        (h.2 t ht)⟩

include e₁ e₂ in
/-- **Two-stage chain halting transport.** -/
theorem RAMStage1ChainHaltsWithin_transport (qFuel₁ qFuel₂ n_in Sp : Nat)
    (h : RAMStage1ChainHaltsWithin (w.withBridges b₁ b₂) R wd M qFuel₁ qFuel₂ n_in Sp) :
    RAMStage1ChainHaltsWithin w R wd M qFuel₁ qFuel₂ n_in Sp := fun x hx =>
  RAMPhaseHalts_transport e₁ _ _ _ _ _ _ _
    (fun _ s hs => ⟨hs.1,
      RAMStage1LoopHalts_transport e₁ e₂ R wd M w b₁ b₂ qFuel₂ n_in Sp qFuel₁ s hs.2⟩)
    (h x hx)

end HaltsTwoStage

/-! ## 5. Bounded-ness transport -/

section Bounded

variable (e : WireIso S S') {ιG ιT' : Type} {G : OracleSpec ιG} {T' : OracleSpec ιT'}
  {In aIn aOut Out : Type}

include e in
/-- **One-stage `RAMTransducerBounded` transport.** The time/description conjuncts are unchanged;
chain halting transports from the `S`-wire with any bridge; the codec laws are the trusted `S'`
ones. -/
theorem ramTransducerBounded_transport (w : TransducerWireSpec G S' T' In aIn aOut Out)
    (b : TargetWireBridge S T') (R : OracleRAMTransducer) (M : RAMMacros) (qFuel : Nat)
    (B : RAMBudget) (hL : LawfulBitCodec S'.Domain) (hC : CanonBitCodec (Σ q : S'.Domain, S'.Range q))
    (hD : R.descBits ≤ B.desc) (hS : R.tStep ≤ B.steps)
    (hT : R.tInit + qFuel * R.tStep + R.tFin ≤ B.steps)
    (hCh : RAMHandleChainHaltsWithin (w.withBridge b) R B.w M qFuel B.n_in B.space) :
    RAMTransducerBounded w R M qFuel B :=
  ⟨hL, hC, hD, hS, hT, RAMHandleChainHaltsWithin_transport e R B.w M w b qFuel B.n_in B.space hCh⟩

end Bounded

section BoundedTwoStage

variable {ιS₁ ιS₁' ιS₂ ιS₂' : Type} {S₁ : OracleSpec ιS₁} {S₁' : OracleSpec ιS₁'}
  {S₂ : OracleSpec ιS₂} {S₂' : OracleSpec ιS₂'}
  [BitCodec S₁.Domain] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
  [BitCodec S₁'.Domain] [BitCodec (Σ q : S₁'.Domain, S₁'.Range q)]
  [BitCodec S₂.Domain] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]
  [BitCodec S₂'.Domain] [BitCodec (Σ q : S₂'.Domain, S₂'.Range q)]
  {ιG ιT' : Type} {G : OracleSpec ιG} {T' : OracleSpec ιT'} {In₁ Ch In₂ aIn aOut Out : Type}

/-- **Two-stage `RAMTwoStageBounded` transport.** -/
theorem ramTwoStageBounded_transport (e₁ : WireIso S₁ S₁') (e₂ : WireIso S₂ S₂')
    (w : TwoStageWireSpec G S₁' S₂' T' In₁ Ch In₂ aIn aOut Out)
    (b₁ : TargetWireBridge S₁ T') (b₂ : TargetWireBridge S₂ T') (R : TwoStageRAMTransducer)
    (M : RAMMacros) (qFuel₁ qFuel₂ : Nat) (B : TwoStageRAMBudget)
    (hL₁ : LawfulBitCodec S₁'.Domain) (hC₁ : CanonBitCodec (Σ q : S₁'.Domain, S₁'.Range q))
    (hL₂ : LawfulBitCodec S₂'.Domain) (hC₂ : CanonBitCodec (Σ q : S₂'.Domain, S₂'.Range q))
    (hD : R.descBits ≤ B.desc) (hPre : R.tPre ≤ B.steps₁)
    (hT₁ : R.tInit + qFuel₁ * R.tPre + R.tCD ≤ B.steps₁) (hPost : R.tPost ≤ B.steps₂)
    (hT₂ : R.tRes + qFuel₂ * R.tPost + R.tFin ≤ B.steps₂)
    (hCh : RAMStage1ChainHaltsWithin (w.withBridges b₁ b₂) R B.w M qFuel₁ qFuel₂ B.n_in
      B.space) :
    RAMTwoStageBounded w R M qFuel₁ qFuel₂ B :=
  ⟨hL₁, hC₁, hL₂, hC₂, hD, hPre, hT₁, hPost, hT₂,
    RAMStage1ChainHaltsWithin_transport e₁ e₂ R B.w M w b₁ b₂ qFuel₁ qFuel₂ B.n_in B.space hCh⟩

end BoundedTwoStage

end Computational.Proofs.WordRAM.Session.WireTransport
