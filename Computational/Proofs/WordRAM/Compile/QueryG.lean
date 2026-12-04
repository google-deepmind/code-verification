/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompGen  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Codec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.RamLib.Instr  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.DslWordCodecProofs  -- proof-setup: allow-public-import

/-!
# The `query` primitive: serialize, `query`, guard, deserialize

**Not trusted.**

Generic block lemmas used by the `query` template:

* `runIn_none_anti`: a region run that faults (`pure none`) against a deadline also faults against
  every earlier deadline;
* `runIn_none_of_block`: a block whose model is `pure none` makes every enclosing region run
  fault, against every deadline;
* `JSpec.queryThen`: a `query` instruction followed by a continuation that is specified (with a
  time bound) only for *good* answers and faults on the others. The time bound only needs to cover
  good answers, which matters because bad answers can be arbitrarily long.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.QueryG

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMStep RAMInstr Fits wordsFor packBits
  writeWords ramStep ramInstrPreCost ramStepWithin)
open Computational.Proofs.WordRAM.RamLib.Run (obind obind_congr mem_support_obind runIn runInK InR
  runIn_step runIn_out runIn_deadline runIn_sub)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (queryCfg queryOK queryIn ramStep_query)
open Computational.Proofs.WordRAM.Compile.SpecG (JSpec obind_map obind_pure_comp map_obind WordsAt)

section Gen

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}

/-- A region run that faults against deadline `T'` faults against every `T ≤ T'`. -/
theorem runIn_none_anti (w : Nat) (M : RAMMacros) (p : RAMProgram r) (lo hi : Nat) (n : Nat) :
    ∀ (c : RAMCfg r) (T T' : Nat), T' - c.time = n → T ≤ T' →
      runIn (spec := spec) w M p lo hi T' c = pure none →
      runIn (spec := spec) w M p lo hi T c = pure none := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c T T' hn hTT h
  by_cases hR : InR lo hi c.pc
  · by_cases hT : c.time < T
    · rw [runIn_step w M p lo hi T' c hR (by omega)] at h
      rw [runIn_step w M p lo hi T c hR hT]
      unfold ramStepWithin at h ⊢
      rcases hp : p[c.pc]? with _ | instr
      · simp [runInK]
      · simp only [hp] at h ⊢
        by_cases hpT : c.time + ramInstrPreCost w M instr c.data.regs ≤ T
        · have hpT' : c.time + ramInstrPreCost w M instr c.data.regs ≤ T' := by omega
          simp only [hpT, hpT', ite_true, bind_assoc] at h ⊢
          obtain ⟨s, hs, hk⟩ := (OracleComp.bind_eq_pure_iff _ _ _).1 h
          rw [hs, pure_bind]
          cases s with
          | next c₁ =>
            by_cases hc₁T : c₁.time ≤ T
            · have hc₁T' : c₁.time ≤ T' := by omega
              simp only [hc₁T, hc₁T', ite_true, pure_bind, runInK] at hk ⊢
              by_cases ht : c.time < c₁.time
              · rw [ite_eq_left ht] at hk ⊢
                exact ih (T' - c₁.time) (by omega) c₁ T T' rfl hTT hk
              · rw [ite_eq_right ht]
            · simp [hc₁T, runInK]
          | halt _ c₁ =>
            dsimp only at hk ⊢
            by_cases hc₁T : c₁.time ≤ T <;> simp [hc₁T, runInK]
          | fault => simp [runInK]
        · simp [hpT, runInK]
    · exact runIn_deadline w M p lo hi T c hR hT
  · rw [runIn_out w M p lo hi T' c hR] at h
    simp at h

/-- A block whose model is `pure none` makes every enclosing region run fault, at any deadline. -/
theorem runIn_none_of_block {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o lA hi tA : Nat}
    {Pre : RAMCfg r → Prop} {Post : RAMCfg r → RAMCfg r → Prop}
    (h : BlockSpec (spec := spec) w M p o lA Pre Post tA (fun _ => pure none)) (hhi : o + lA ≤ hi)
    (c : RAMCfg r) (hpc : c.pc = o) (hc : Pre c) (T : Nat) :
    runIn (spec := spec) w M p o hi T c = pure none := by
  refine runIn_none_anti w M p o hi _ c T (max T (c.time + tA)) rfl (le_max_left _ _) ?_
  rw [runIn_sub (spec := spec) w M p (a := o) (b := o + lA) _ ⟨le_rfl, hhi⟩ c,
    h.run c ⟨hpc, hc⟩ _ (le_max_right _ _)]
  simp [obind]

theorem wordsAt_writeWords (mem : Nat → Nat) (a : Nat) (ws : List Nat) :
    WordsAt (writeWords mem a ws) a ws := by
  intro k hk
  simp [writeWords, hk]

theorem wordsAt_append_right {mem : Nat → Nat} {a : Nat} {ws₁ ws₂ : List Nat}
    (h : WordsAt mem a (ws₁ ++ ws₂)) : WordsAt mem (a + ws₁.length) ws₂ := by
  intro k hk
  have := h (ws₁.length + k) (by simp; omega)
  rw [← Nat.add_assoc] at this
  rw [this, List.getElem_append_right (by omega)]
  simp

theorem writeWords_below (mem : Nat → Nat) (a : Nat) (ws : List Nat) {i : Nat} (hi : i < a) :
    writeWords mem a ws i = mem i := by
  simp [writeWords]; omega

theorem fits_pos {w n : Nat} (h : Fits w n) (hn : 0 < n) : 0 < w := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp [Fits] at h; omega
  · exact hw

/-- **`query` then a continuation on good answers.** The `query ptr len out outLen` instruction at
`o` (decoding to the fixed query `q`) followed by a region `[o + 1, o + 1 + lK)` that is specified
by a joint spec `hK a` for every good answer `a` and faults on every other answer (`hbad`, at any
deadline). The model queries `q` and continues with `FK a` on good answers, with `none` otherwise.
The time bound `t` only has to cover good answers. -/
theorem JSpec.queryThen {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o lK tK t : Nat} {β : Type}
    {Pre : RAMCfg r → Prop} (q : spec.Domain) (ptr len out outLen : Fin r)
    (hI : p[o]? = some (.query ptr len out outLen))
    (hfit : ∀ c, Pre c → Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hin : ∀ c, Pre c → ∃ rest, queryIn (spec := spec) w c ptr len = some (q, rest))
    (good : spec.Range q → Prop) [DecidablePred good]
    (hok : ∀ c a, Pre c → good a → queryOK w c out q a)
    {PreK : spec.Range q → RAMCfg r → Prop} {DK : spec.Range q → RAMCfg r → β → RAMCfg r → Prop}
    {FK : spec.Range q → RAMCfg r → OracleComp (unifSpec + spec) (Option (β × RAMCfg r))}
    (hK : ∀ a, good a → JSpec w M p (o + 1) lK (PreK a) (DK a) tK (FK a))
    (hpre : ∀ c a, c.pc = o → Pre c → good a → PreK a (queryCfg w c ptr len out outLen q a))
    (hbad : ∀ c a, c.pc = o → Pre c → ¬ good a → queryOK w c out q a → ∀ T,
      runIn (spec := spec) w M p (o + 1) (o + 1 + lK) T (queryCfg w c ptr len out outLen q a) =
        pure none)
    (ht1 : ∀ c, Pre c → 1 + wordsFor w (c.data.regs len) ≤ t)
    (ht : ∀ c a, Pre c → good a → 1 + wordsFor w (c.data.regs len) +
      (packBits w (BitCodec.encode (⟨q, a⟩ : Σ q' : spec.Domain, spec.Range q'))).length + tK ≤ t) :
    JSpec w M p o (1 + lK) Pre
      (fun c v c' => ∃ a, good a ∧ some (v, c') ∈ support (FK a (queryCfg w c ptr len out outLen q a)) ∧
        DK a (queryCfg w c ptr len out outLen q a) v c')
      t (fun c => (query (spec := unifSpec + spec) (.inr q) : OracleComp (unifSpec + spec) (spec.Range q))
        >>= fun a => if good a then FK a (queryCfg w c ptr len out outLen q a) else pure none) where
  run c hpc hc T hT := by
    have hR : InR o (o + (1 + lK)) c.pc := by simp only [InR]; omega
    obtain ⟨rest, hq⟩ := hin c hc
    have ht1c := ht1 c hc
    have hpT : c.time + ramInstrPreCost w M (.query ptr len out outLen) c.data.regs ≤ T := by
      simp [ramInstrPreCost]; omega
    rw [runIn_step w M p o (o + (1 + lK)) T c hR (by omega)]
    unfold ramStepWithin
    rw [show p[c.pc]? = some (.query ptr len out outLen) from hpc ▸ hI]
    dsimp only
    rw [ite_eq_left hpT,
      ramStep_query w M c ptr len out outLen p (hpc ▸ hI), ite_eq_left (hfit c hc), hq]
    simp only [bind_assoc, map_bind]
    refine bind_congr (fun a => ?_)
    have hpc1 : (queryCfg w c ptr len out outLen q a).pc = o + 1 := by simp [queryCfg, hpc]
    by_cases hg : good a
    · have hqcT : (queryCfg w c ptr len out outLen q a).time ≤ T := by
        have := ht c a hc hg; simp only [queryCfg]; omega
      rw [ite_eq_left (hok c a hc hg), pure_bind]
      dsimp only
      rw [ite_eq_left hqcT, pure_bind, ite_eq_left hg]
      simp only [runInK]
      rw [ite_eq_left (by simp only [queryCfg]; omega)]
      rw [runIn_sub (spec := spec) w M p (a := o + 1) (b := o + 1 + lK) T ⟨by omega, by omega⟩ _,
        (hK a hg).run _ hpc1 (hpre c a hpc hc hg) T
          (by have := ht c a hc hg; simp only [queryCfg]; omega),
        obind_map, ← obind_pure_comp]
      refine obind_congr _ (fun bc hbc => ?_)
      obtain ⟨g1, -, -⟩ := (hK a hg).post _ hpc1 (hpre c a hpc hc hg) bc.1 bc.2 hbc
      exact runIn_out w M p o (o + (1 + lK)) T bc.2 (by simp only [InR]; omega)
    · rw [ite_eq_right hg]
      by_cases hok' : queryOK w c out q a
      · rw [ite_eq_left hok', pure_bind]
        dsimp only
        by_cases hqcT : (queryCfg w c ptr len out outLen q a).time ≤ T
        · rw [ite_eq_left hqcT, pure_bind]
          simp only [runInK]
          by_cases htt : c.time < (queryCfg w c ptr len out outLen q a).time
          · rw [ite_eq_left htt, runIn_sub (spec := spec) w M p (a := o + 1) (b := o + 1 + lK) T
              ⟨by omega, by omega⟩ _, hbad c a hpc hc hg hok' T]
            simp [obind]
          · rw [ite_eq_right htt]; simp
        · rw [ite_eq_right hqcT]; simp [runInK]
      · rw [ite_eq_right hok']; simp [runInK]
  post c hpc hc v c' hv := by
    obtain ⟨a, -, hv'⟩ := (mem_support_bind_iff _ _ _).1 hv
    by_cases hg : good a
    · rw [ite_eq_left hg] at hv'
      obtain ⟨h1, h2, h3⟩ := (hK a hg).post _ (by simp [queryCfg, hpc]) (hpre c a hpc hc hg) v c' hv'
      refine ⟨by omega, ?_, a, hg, hv', h3⟩
      have := ht c a hc hg
      simp only [queryCfg] at h2
      omega
    · rw [ite_eq_right hg] at hv'; simp at hv'

omit [BitCodec spec.Domain] in
theorem queryCfg_regs_ne {w : Nat} {c : RAMCfg r} {ptr len out outLen : Fin r} {q : spec.Domain}
    {a : spec.Range q} {i : Fin r} (h : i ≠ outLen) :
    (queryCfg w c ptr len out outLen q a).data.regs i = c.data.regs i := by
  simp [queryCfg, Function.update_of_ne h]

omit [BitCodec spec.Domain] in
theorem queryCfg_regs_outLen {w : Nat} {c : RAMCfg r} {ptr len out outLen : Fin r}
    {q : spec.Domain} {a : spec.Range q} :
    (queryCfg w c ptr len out outLen q a).data.regs outLen =
      (BitCodec.encode (⟨q, a⟩ : Σ q' : spec.Domain, spec.Range q')).length := by
  simp [queryCfg]

omit [BitCodec spec.Domain] in
theorem queryCfg_mem {w : Nat} {c : RAMCfg r} {ptr len out outLen : Fin r} {q : spec.Domain}
    {a : spec.Range q} :
    (queryCfg w c ptr len out outLen q a).data.mem = writeWords c.data.mem (c.data.regs out)
      (packBits w (BitCodec.encode (⟨q, a⟩ : Σ q' : spec.Domain, spec.Range q'))) := rfl

end Gen

/-! ## The `query` template: layout and straight-line segments -/

open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots FrameRepr Repr
  FrameDiscipline wireSpec wireEval AnsPred ansGuard guardRun wireEvalA gsupp ValFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe straight_spec loadSlot
  storeSlot loadSlot_regs loadSlot_mem storeSlot_regs storeSlot_mem Repr_update)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen blockAt_cast)

/-- Scratch register of the `query` template: the frame slot address, then `|ws|`, then `fp + dst`. -/
@[expose] def regD : Fin numRegs := ⟨6, by decide⟩
/-- The serializer's bit-length register (`= qlen` of the guard, `len` of the `query`). -/
@[expose] def regQ : Fin numRegs := ⟨14, by decide⟩

/-- Segment 1: `regX := mem[fp + k]` (the argument), `regC := hp` (the serializer cursor). -/
@[expose] def qSeg1 (k : Nat) : List (RAMInstr numRegs) := loadSlot regX regD k ++ [.copy regC regHp]

/-- Segment 3 (after the guard; `regC` = answer base, `regT` = answer bit length `N`,
`regQ` = query bit length `n`, `hp` = query base): `regD := regC - hp` (`= |packBits (encode q)|`),
`hp := regC + regT`, `regC := regC + regD` (the answer suffix), `regT := regT - regQ`. -/
@[expose] def qSeg3 : List (RAMInstr numRegs) :=
  [.bin .sub regD regC regHp, .bin .add regHp regC regT, .bin .add regC regC regD,
    .bin .sub regT regT regQ]

/-- **`query` template code**: argument load, serializer (`regX` → words at `hp`, bit length in
`regQ`), `query hp regQ regC regT`, answer guard, segment 3, deserializer (`regC`/`regT` → `regX`),
store `regX` into slot `dst`. -/
@[expose] def codeQuery (serC guardC desC : Nat → List (RAMInstr numRegs)) (lS lG : Nat) : Gen :=
  fun offs dst o =>
    qSeg1 (offs.headD 0) ++ serC (o + 4) ++ [.query regHp regQ regC regT] ++
      guardC (o + 4 + lS + 1) ++ qSeg3 ++ desC (o + 4 + lS + 1 + lG + 4) ++ storeSlot regX regD dst

theorem codeQuery_length {serC guardC desC : Nat → List (RAMInstr numRegs)} {lS lG lD : Nat}
    (hS : ∀ o, (serC o).length = lS) (hG : ∀ o, (guardC o).length = lG)
    (hD : ∀ o, (desC o).length = lD) (offs : Slots) (dst o : Nat) :
    (codeQuery serC guardC desC lS lG offs dst o).length = lS + lG + lD + 12 := by
  simp [codeQuery, qSeg1, qSeg3, hS, hG, hD]; omega

theorem qSeg1_exec (k : Nat) (c : RAMCfg numRegs) :
    (execs (qSeg1 k) c).data.regs regX = c.data.mem (c.data.regs regFp + k) ∧
    (execs (qSeg1 k) c).data.regs regC = c.data.regs regHp ∧
    (execs (qSeg1 k) c).data.regs regHp = c.data.regs regHp ∧
    (execs (qSeg1 k) c).data.regs regFp = c.data.regs regFp ∧
    (execs (qSeg1 k) c).data.mem = c.data.mem := by
  simp [qSeg1, loadSlot, exec, _root_.MainSecurity.RAMData.set, Function.update, regX, regC, regD, regHp,
    regFp, _root_.MainSecurity.RAMBinOp.eval]

theorem qSeg1_safe {w : Nat} (k : Nat) (c : RAMCfg numRegs) (h : Fits w (c.data.regs regFp + k)) :
    SafeAll w (qSeg1 k) c := by
  have hk : Fits w k := Phase.fits_mono (by omega) h
  simp only [regFp] at h
  simp [qSeg1, loadSlot, SafeAll, Safe, exec, _root_.MainSecurity.RAMData.set, Function.update, regD,
    regFp, _root_.MainSecurity.RAMBinOp.eval, hk, h]

theorem qSeg3_exec (c : RAMCfg numRegs) :
    (execs qSeg3 c).data.regs regHp = c.data.regs regC + c.data.regs regT ∧
    (execs qSeg3 c).data.regs regC = c.data.regs regC + (c.data.regs regC - c.data.regs regHp) ∧
    (execs qSeg3 c).data.regs regT = c.data.regs regT - c.data.regs regQ ∧
    (execs qSeg3 c).data.regs regFp = c.data.regs regFp ∧
    (execs qSeg3 c).data.mem = c.data.mem := by
  simp [qSeg3, exec, _root_.MainSecurity.RAMData.set, Function.update, regD, regC, regT, regQ, regHp,
    regFp, _root_.MainSecurity.RAMBinOp.eval]

theorem qSeg3_safe {w : Nat} (c : RAMCfg numRegs) (h1 : c.data.regs regHp ≤ c.data.regs regC)
    (h2 : Fits w (c.data.regs regC + c.data.regs regT))
    (h3 : c.data.regs regC - c.data.regs regHp ≤ c.data.regs regT) : SafeAll w qSeg3 c := by
  have hs : Fits w (c.data.regs regC - c.data.regs regHp) := Phase.fits_mono (by omega) h2
  have hc : Fits w (c.data.regs regC + (c.data.regs regC - c.data.regs regHp)) :=
    Phase.fits_mono (by omega) h2
  have ht : Fits w (c.data.regs regT - c.data.regs regQ) := Phase.fits_mono (by omega) h2
  simp only [regC, regT, regQ, regHp] at hs hc ht h2
  simp [qSeg3, SafeAll, Safe, exec, _root_.MainSecurity.RAMData.set, Function.update, regD, regC, regT,
    regQ, regHp, _root_.MainSecurity.RAMBinOp.eval, hs, hc, ht, h2]

theorem qSeg4_exec (dst : Nat) (c : RAMCfg numRegs) :
    (execs (storeSlot regX regD dst) c).data.regs regFp = c.data.regs regFp ∧
    (execs (storeSlot regX regD dst) c).data.regs regHp = c.data.regs regHp ∧
    (execs (storeSlot regX regD dst) c).data.mem =
      Function.update c.data.mem (c.data.regs regFp + dst) (c.data.regs regX) := by
  refine ⟨?_, ?_, storeSlot_mem c _ _ _ (by decide) (by decide)⟩ <;>
    rw [storeSlot_regs c _ _ _ (by decide)] <;> simp [Function.update, regD, regFp, regHp]

theorem qSeg4_safe {w : Nat} (dst : Nat) (c : RAMCfg numRegs)
    (h : Fits w (c.data.regs regFp + dst)) : SafeAll w (storeSlot regX regD dst) c :=
  Prims.storeSlot_safe w c _ _ _ (Phase.fits_mono (by omega) h) h (by decide)

/-! ## Model lemmas -/

section Model

variable {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}

open Classical in
/-- The guarded run of the `query` template model (query, then continue on answers in `A`) is the
guarded `query`. -/
theorem guardRun_queryThen (A : AnsPred I) (g : I.Tag) (x : (I.dom g).denote) {σ : Type}
    (G : (I.cod g).denote → σ) :
    Option.map Prod.fst <$> guardRun I A
      ((query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩) :
          OracleComp (unifSpec + wireSpec I) (I.cod g).denote) >>= fun a =>
        if A g x a then pure (some (a, G a)) else pure none) =
      (simulateQ (ansGuard I A) (query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩) :
          OracleComp (unifSpec + wireSpec I) (I.cod g).denote)).run := by
  simp only [guardRun, simulateQ_bind, OptionT.run_bind, Option.elimM]
  simp [ansGuard, OptionT.run_bind, Option.elimM, OptionT.run_lift]
  refine bind_congr (fun a => ?_)
  by_cases h : A g x a <;> simp [h]

/-- Answers inside `A` are in the guarded support of the wire `query`. -/
theorem mem_gsupp_query (A : AnsPred I) (g : I.Tag) (x : (I.dom g).denote) (y : (I.cod g).denote)
    (hy : A g x y) :
    y ∈ gsupp I A (query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩) :
          OracleComp (unifSpec + wireSpec I) (I.cod g).denote) := by
  classical
  simp [gsupp, ansGuard, OptionT.run_bind, Option.elimM, OptionT.run_lift]
  refine ⟨y, ?_⟩
  simp only [hy, ite_true]
  exact ExactMonadAttach.canReturn_pure _

/-- The head slot of a `FramePre` frame. -/
theorem framePre_head {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {d : Ty S}
    {Δ : List (Ty S)} {x : d.denote} {ρ : Env Δ} {offs : Slots} {hb dst room head : Nat}
    {c : RAMCfg numRegs} (h : FramePre w enc (Env.cons x ρ) offs hb dst room head c) :
    Repr w enc hb (c.data.regs regHp) c.data.mem d x
      (c.data.mem (c.data.regs regFp + offs.headD 0)) ∧ offs.headD 0 < dst := by
  obtain ⟨hF, hlt, -⟩ := h
  cases offs with
  | nil => simp [FrameRepr] at hF
  | cons k offs => exact ⟨hF.1, hlt k (by simp)⟩

end Model

/-! ## Packing round trip -/

/-- Unpacking `n` bits from `ws` just written at `a` (when `wordsFor w n = ws.length`) gives the
`n`-bit prefix of `ws.flatMap (wordBits w)`. -/
theorem unpackWords_writeWords_take {w n : Nat} (mem : Nat → Nat) (a : Nat) (ws : List Nat)
    (hwf : wordsFor w n = ws.length) :
    _root_.MainSecurity.unpackWords w (writeWords mem a ws) a n =
      (ws.flatMap (_root_.MainSecurity.wordBits w)).take n := by
  unfold _root_.MainSecurity.unpackWords
  rw [hwf]
  congr 1
  have : (List.range ws.length).map (fun i => writeWords mem a ws (a + i)) = ws := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, writeWords]
    have hi : i < ws.length := by simpa using h1
    simp only [show a ≤ a + i ∧ a + i < a + ws.length from ⟨by omega, by omega⟩]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  conv_rhs => rw [← this]
  rw [List.flatMap_map]

/-- Unpacking the packed words of `bs`, just written at `a`, gives back `bs`. -/
theorem unpackWords_writeWords_packBits {w : Nat} (hw : 0 < w) (mem : Nat → Nat) (a : Nat)
    (bs : List Bool) : _root_.MainSecurity.unpackWords w (writeWords mem a (packBits w bs)) a bs.length = bs := by
  rw [unpackWords_writeWords_take _ _ _ (DslWordCodecProofs.packBits_length hw bs).symm]
  obtain ⟨k, -, he⟩ := DslWordCodecProofs.packBits_spec hw bs
  rw [he]
  simp

/-! ## The tail: guard, segment 3, deserializer, store -/

open Computational.Proofs.WordRAM.Compile.SpecG (AnsBits AGuardOK)
open Computational.Proofs.WordRAM.Compile.Codec (SerFOK SerFPre SerFPost DesFOK DesFPre DesFPost)
open Computational.Proofs.WordRAM.Compile.Templates.Common (det_seq block_mono)

/-- Entry condition of the `query` tail (guard, segment 3, deserializer, store), at the `query`
exit: the wire answer `eP` at `regC`/`regT`, the query bit length `|eQ|` in `regQ`, the packed query
right below `regC` from `hp` on, the frame slot below `hb ≤ hp`, and headroom `tDb` above the
answer. -/
@[expose] def TailPre (w : Nat) (eP eQ : List Bool) (hb dst tDb : Nat) (c : RAMCfg numRegs) : Prop :=
  AnsBits w regC regT c eP ∧ c.data.regs regQ = eQ.length ∧
  c.data.regs regC = c.data.regs regHp + (packBits w eQ).length ∧ 0 < hb ∧
  hb ≤ c.data.regs regHp ∧ c.data.regs regFp + dst < hb ∧
  Fits w (c.data.regs regC + eP.length + tDb)

/-- Exit condition of the `query` tail: `fp` kept, `hp` grows to at most `regC + |eP| + tDb`, slot
`dst` represents `v`, memory below `regC` is unchanged except slot `dst`. -/
@[expose] def TailPost {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (t : Ty S)
    (v : t.denote) (eP : List Bool) (hb dst tDb : Nat) (c c' : RAMCfg numRegs) : Prop :=
  c'.data.regs regFp = c.data.regs regFp ∧ c.data.regs regHp ≤ c'.data.regs regHp ∧
  c'.data.regs regHp ≤ c.data.regs regC + eP.length + tDb ∧
  Repr w enc hb (c'.data.regs regHp) c'.data.mem t v (c'.data.mem (c.data.regs regFp + dst)) ∧
  ∀ i, i < c.data.regs regC → i ≠ c.data.regs regFp + dst → c'.data.mem i = c.data.mem i

section Tail

variable {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

open Classical in
/-- Generic 4-stage `query` tail (`guard → seg3 → des → storeSlot`) unifying `queryTail`,
`QueryGN.queryTailN`, and `QueryTight.queryTail_tag`. -/
theorem queryTail_gen {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {p : RAMProgram numRegs} {oG lG lD hb dst tG_ep tD_bs : Nat}
    {seg3 : List (RAMInstr numRegs)} (hlen3 : seg3.length = 4)
    (g : I.Tag) (x : (I.dom g).denote) (a : (I.cod g).denote) (hA : A g x a)
    {eP eQ : List Bool} {gG : RAMCfg numRegs → RAMCfg numRegs}
    (hGB : BlockSpec (spec := wireSpec I) w M p oG lG
      (fun c => AnsBits w regC regT c eP ∧ c.data.regs regQ = eQ.length)
      (fun c c' => c' = gG c ∧ c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
        c'.data.regs regQ = c.data.regs regQ)
      tG_ep (fun c => pure (if A g x a then some (gG c) else none)))
    (hS3 : BlockAt p (oG + lG) seg3)
    (hS3_safe : ∀ c c1, TailPre w eP eQ hb dst tD_bs c →
      (c1.data.mem = c.data.mem ∧ c1.data.regs regFp = c.data.regs regFp ∧
       c1.data.regs regHp = c.data.regs regHp ∧ c1.data.regs regC = c.data.regs regC ∧
       c1.data.regs regT = c.data.regs regT ∧ c1.data.regs regQ = c.data.regs regQ) →
      SafeAll w seg3 c1)
    (hS3_exec : ∀ c,
      (execs seg3 c).data.regs regHp = c.data.regs regC + c.data.regs regT ∧
      (execs seg3 c).data.regs regFp = c.data.regs regFp ∧
      (execs seg3 c).data.mem = c.data.mem)
    {Keep : Fin numRegs → Prop} (hKfp : Keep regFp)
    {DesPreX : RAMCfg numRegs → Prop} {gD : RAMCfg numRegs → RAMCfg numRegs}
    (hDB : BlockSpec (spec := wireSpec I) w M p (oG + (lG + 4)) lD DesPreX
      (DesFPost w enc hb regX Keep tD_bs (I.cod g) a) tD_bs (fun c => pure (some (gD c))))
    (hBridge : ∀ c c1, TailPre w eP eQ hb dst tD_bs c →
      (c1.data.mem = c.data.mem ∧ c1.data.regs regFp = c.data.regs regFp ∧
       c1.data.regs regHp = c.data.regs regHp ∧ c1.data.regs regC = c.data.regs regC ∧
       c1.data.regs regT = c.data.regs regT ∧ c1.data.regs regQ = c.data.regs regQ) →
      DesPreX (execs seg3 c1))
    (hS4 : BlockAt p (oG + (lG + 4 + lD)) (storeSlot regX regD dst)) :
    ∃ gK : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := wireSpec I) w M p oG (lG + 4 + lD + 3)
        (TailPre w eP eQ hb dst tD_bs)
        (fun c c' => c' = gK c ∧ TailPost w enc (I.cod g) a eP hb dst tD_bs c c')
        (tG_ep + 4 + tD_bs + 3) (fun c => pure (some (gK c))) := by
  have hG1 := block_mono (hGB.congr_f (f' := fun c => pure (some (gG c))) (fun c _ => by simp [hA]))
    (Pre' := TailPre w eP eQ hb dst tD_bs)
    (Post' := fun c c' => (c' = gG c ∧ c'.data.mem = c.data.mem ∧
      c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
      c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
      c'.data.regs regQ = c.data.regs regQ) ∧ TailPre w eP eQ hb dst tD_bs c)
    (fun c _ hc => ⟨hc.1, hc.2.1⟩) (fun c c' _ hc _ h => ⟨⟨h.1, h.2.2⟩, hc⟩) le_rfl
  have h3 := straight_spec (spec := wireSpec I) w M p seg3 (oG + lG) hS3
  rw [hlen3] at h3
  have h12 := det_seq hG1 h3 (fun c _ _ _ h => hS3_safe c (gG c) h.2 h.1.2)
  have h123 := det_seq h12 hDB (fun c _ _ _ h => hBridge c (gG c) h.1.2 h.1.1.2)
  have h4 := straight_spec (spec := wireSpec I) w M p (storeSlot regX regD dst) _ hS4
  have h1234 := det_seq h123 h4 (fun c _ _ _ h => by
    obtain ⟨⟨⟨⟨-, hm, hfp, hhp, hC, hT, hQ⟩, ⟨hTl, hW, hF⟩, hQ0, hC0, hb0, hbhp, hfd, hFit⟩,
      -, -⟩, -, -, -, -, -, -, hK⟩ := h
    obtain ⟨-, hFp3, -⟩ := hS3_exec (gG c)
    refine qSeg4_safe dst _ ?_; rw [hK _ hKfp, hFp3, hfp]; exact Phase.fits_mono (by omega) hFit)
  refine ⟨_, block_mono h1234 (fun _ _ h => h) ?_ (by simp [storeSlot])⟩
  rintro c c' - ⟨⟨hTl, hW, hF⟩, hQ0, hC0, hb0, hbhp, hfd, hFit⟩ -
    ⟨⟨⟨⟨⟨-, hm, hfp, hhp, hC, hT, hQ⟩, -⟩, -, -⟩, -, hR, hle, hle', hbelow, -, hK⟩, rfl, -⟩
  obtain ⟨hHp3, hFp3, hM3⟩ := hS3_exec (gG c)
  obtain ⟨hFp4, hHp4, hM4⟩ := qSeg4_exec dst (gD (execs seg3 (gG c)))
  have hfp3 : (gD (execs seg3 (gG c))).data.regs regFp = c.data.regs regFp := by rw [hK _ hKfp, hFp3, hfp]
  refine ⟨rfl, by rw [hFp4, hfp3], by rw [hHp4]; rw [hHp3, hC, hT] at hle; omega,
    by rw [hHp4]; rw [hHp3, hC, hT, hTl] at hle'; omega,
    by rw [hHp4, hM4, hfp3, Function.update_self]; exact Repr_update w enc (Or.inl (by omega)) _ _ _ hR,
    fun i hi hne => by
      rw [hM4, hfp3, Function.update_of_ne hne, hbelow i (by rw [hHp3, hC, hT]; omega), hM3, hm]⟩

open Classical in
/-- Shared `qSeg3` specialization of `queryTail_gen` used by `queryTail` and `QueryTight.queryTail_tag`. -/
theorem queryTail_qSeg3 {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {p : RAMProgram numRegs} {oG lG lD hb dst : Nat} {tG tD : Nat → Nat}
    (hw : 0 < w) (g : I.Tag) (x : (I.dom g).denote) (a : (I.cod g).denote) (hA : A g x a)
    {eP eQ bs : List Bool} {gG : RAMCfg numRegs → RAMCfg numRegs}
    (hGB : BlockSpec (spec := wireSpec I) w M p oG lG
      (fun c => AnsBits w regC regT c eP ∧ c.data.regs regQ = eQ.length)
      (fun c c' => c' = gG c ∧ c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
        c'.data.regs regQ = c.data.regs regQ)
      (tG eP.length) (fun c => pure (if A g x a then some (gG c) else none)))
    (hS3 : BlockAt p (oG + lG) qSeg3) {Keep : Fin numRegs → Prop} (hKfp : Keep regFp)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : DesFOK (spec := wireSpec I) w M enc p (oG + (lG + 4)) lD hb regC regT regX Keep
      (I.cod g) tD In)
    (hS4 : BlockAt p (oG + (lG + 4 + lD)) (storeSlot regX regD dst))
    (hIn : In bs a) (hsplit : packBits w eP = packBits w eQ ++ packBits w bs)
    (hlen : eP.length = eQ.length + bs.length) :
    ∃ gK : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := wireSpec I) w M p oG (lG + 4 + lD + 3)
        (TailPre w eP eQ hb dst (tD bs.length))
        (fun c c' => c' = gK c ∧ TailPost w enc (I.cod g) a eP hb dst (tD bs.length) c c')
        (tG eP.length + 4 + tD bs.length + 3) (fun c => pure (some (gK c))) := by
  have hPQ : (packBits w eQ).length + (packBits w bs).length ≤ eP.length := by
    have h1 := congrArg List.length hsplit
    have h2 := DslWordCodecProofs.packBits_length_le hw eP
    simp only [List.length_append] at h1; omega
  obtain ⟨gD, hDB⟩ := hD bs a hIn
  refine queryTail_gen (show qSeg3.length = 4 from rfl) g x a hA hGB hS3
    (fun c c1 ⟨⟨hTl, _, _⟩, _, hC0, _, _, _, hFit⟩ ⟨_, _, hhp, hC, hT, _⟩ =>
      qSeg3_safe c1 (by omega) (Phase.fits_mono (by omega) hFit) (by omega))
    (fun c => let h := qSeg3_exec c; ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩)
    hKfp hDB (fun c c1 ⟨⟨hTl, hW, _⟩, hQ0, hC0, hb0, hbhp, _, hFit⟩ ⟨hm, _, hhp, hC, hT, hQ⟩ => by
      obtain ⟨hHp3, hC3, hT3, -, hM3⟩ := qSeg3_exec c1
      refine ⟨by rw [hT3, hT, hQ]; omega, ?_, by rw [hC3, hHp3, hC, hhp, hT]; omega, hb0,
        by rw [hHp3, hC, hT]; omega, by rw [hHp3, hC, hT, hTl]; exact hFit⟩
      rw [hM3, hC3, hm, hC, hhp, show c.data.regs regC + (c.data.regs regC - c.data.regs regHp) =
        c.data.regs regC + (packBits w eQ).length by omega]
      rw [hsplit] at hW; exact wordsAt_append_right hW)
    hS4

/-- **The `query` tail on a good answer** `a` (`A g x a`): the guard passes, segment 3 locates the
answer suffix `bs`, the deserializer decodes it, and the result is stored into slot `dst`. -/
theorem queryTail {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {p : RAMProgram numRegs} {oG lG lD hb dst : Nat} {tG tD : Nat → Nat}
    (hw : 0 < w) (g : I.Tag) (x : (I.dom g).denote) (a : (I.cod g).denote) (hA : A g x a)
    (hG : AGuardOK w M A p oG lG regQ regC regT tG) (hS3 : BlockAt p (oG + lG) qSeg3)
    {Keep : Fin numRegs → Prop} (hKfp : Keep regFp) {In : List Bool → (I.cod g).denote → Prop}
    (hD : DesFOK (spec := wireSpec I) w M enc p (oG + (lG + 4)) lD hb regC regT regX Keep
      (I.cod g) tD In)
    (hS4 : BlockAt p (oG + (lG + 4 + lD)) (storeSlot regX regD dst))
    (eP eQ bs : List Bool) (hIn : In bs a)
    (heP : eP = BitCodec.encode
      (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q))
    (heQ : eQ = BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))
    (hsplit : packBits w eP = packBits w eQ ++ packBits w bs)
    (hlen : eP.length = eQ.length + bs.length) :
    ∃ gK : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := wireSpec I) w M p oG (lG + 4 + lD + 3)
        (TailPre w eP eQ hb dst (tD bs.length))
        (fun c c' => c' = gK c ∧ TailPost w enc (I.cod g) a eP hb dst (tD bs.length) c c')
        (tG eP.length + 4 + tD bs.length + 3) (fun c => pure (some (gK c))) := by
  obtain ⟨gG, hGB⟩ := hG g x a (spec := wireSpec I); rw [← heP, ← heQ] at hGB
  exact queryTail_qSeg3 hw g x a hA hGB hS3 hKfp hD hS4 hIn hsplit hlen

end Tail

/-! ## The `query` primitive -/

/-- The head value of a non-empty environment. -/
@[expose] def envHead {S : Sig} {d : Ty S} {Δ : List (Ty S)} : Env (d :: Δ) → d.denote
  | .cons x _ => x

@[simp] theorem envHead_cons {S : Sig} {d : Ty S} {Δ : List (Ty S)} (x : d.denote) (ρ : Env Δ) :
    envHead (Env.cons x ρ) = x := rfl

theorem qSeg1_length (k : Nat) : (qSeg1 k).length = 4 := rfl

theorem qSeg3_length : qSeg3.length = 4 := rfl

open Computational.Proofs.WordRAM.Compile.SpecG (CompOKG)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)

/-- The wire encoding of the query `⟨g, x⟩`. -/
abbrev qEnc {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} (I : Iface S T)
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)] (g : I.Tag) (x : (I.dom g).denote) : List Bool :=
  BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)

/-- The wire encoding of the query/answer pair `⟨⟨g, x⟩, a⟩` (the `query` instruction's output). -/
abbrev aEnc {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} (I : Iface S T)
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)] (g : I.Tag)
    (x : (I.dom g).denote) (a : (I.cod g).denote) : List Bool :=
  BitCodec.encode (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)

section Prim

variable {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

open Classical in
/-- Generic loose-image `query` primitive engine unifying `queryPrimOK_loose`,
`QueryGN.queryPrimOKN_loose_suf`, and `QueryTight.queryPrimOK_loose_tightV`. -/
theorem queryPrimOK_gen {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} (hw : 0 < w) (g : I.Tag)
    {serC guardC desC : Nat → List (RAMInstr numRegs)} {seg3 : List (RAMInstr numRegs)}
    {lS lG lD : Nat}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD) (hlen3 : seg3.length = 4)
    {hS tS L tD_cap Qtime Y : (I.dom g).denote → Nat} {tG : Nat → Nat}
    {KeepS : Fin numRegs → Prop} (hKS2 : KeepS regFp)
    {OutS : Nat → List Nat → (I.dom g).denote → Prop}
    (hSer : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (serC o) →
      ∀ v : (I.dom g).denote, ∃ gS : RAMCfg numRegs → RAMCfg numRegs,
        BlockSpec (spec := wireSpec I) w M p o lS
          (fun c => Repr w enc hb (c.data.regs regHp) c.data.mem (I.dom g) v (c.data.regs regX) ∧
            c.data.regs regHp ≤ c.data.regs regC ∧ Fits w (c.data.regs regC + hS v))
          (SerFPost regC regQ KeepS (hS v) OutS v) (tS v) (fun c => pure (some (gS c))))
    (hOut : ∀ n ws x, OutS n ws x →
      ws.length = (packBits w (qEnc I g x)).length ∧ n = (qEnc I g x).length ∧
      ∃ rest, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
        ((ws.flatMap (_root_.MainSecurity.wordBits w)).take n) = some (⟨g, x⟩, rest))
    (hG : ∀ (p : RAMProgram numRegs) (o : Nat), BlockAt p o (guardC o) →
      ∀ (x : (I.dom g).denote) (y : (I.cod g).denote), ∃ gG : RAMCfg numRegs → RAMCfg numRegs,
        BlockSpec (spec := wireSpec I) w M p o lG
          (fun c => AnsBits w regC regT c (aEnc I g x y) ∧ c.data.regs regQ = (qEnc I g x).length)
          (fun c c' => c' = gG c ∧ c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
            c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
            c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
            c'.data.regs regQ = c.data.regs regQ)
          (tG (aEnc I g x y).length) (fun c => pure (if A g x y then some (gG c) else none)))
    (hTail : ∀ (p : RAMProgram numRegs) (o hb dst : Nat) (x : (I.dom g).denote)
      (a : (I.cod g).denote),
      BlockAt p (o + (4 + lS) + 1) (guardC (o + (4 + lS) + 1)) →
      BlockAt p (o + (4 + lS) + 1 + lG) seg3 →
      BlockAt p (o + (4 + lS) + 1 + (lG + 4)) (desC (o + (4 + lS) + 1 + (lG + 4))) →
      BlockAt p (o + (4 + lS) + 1 + (lG + 4 + lD)) (storeSlot regX regD dst) →
      A g x a → (∀ y, A g x y → ValFitsW w enc (I.cod g) y) →
      ∃ (gK : RAMCfg numRegs → RAMCfg numRegs) (tDa : Nat), tDa ≤ tD_cap x ∧
        BlockSpec (spec := wireSpec I) w M p (o + (4 + lS) + 1) (lG + 4 + lD + 3)
          (TailPre w (aEnc I g x a) (qEnc I g x) hb dst tDa)
          (fun c c' => c' = gK c ∧ TailPost w enc (I.cod g) a (aEnc I g x a) hb dst tDa c c')
          (tG (L x) + 4 + tD_cap x + 3) (fun c => pure (some (gK c))))
    (hL : ∀ x y, A g x y → (aEnc I g x y).length ≤ L x)
    (hFitS : ∀ x, hS x ≤ Y x)
    (hFitQ : ∀ x, (packBits w (qEnc I g x)).length ≤ hS x →
      (packBits w (qEnc I g x)).length + L x + tD_cap x ≤ Y x)
    (hQTime : ∀ x a, (packBits w (qEnc I g x)).length ≤ hS x → A g x a →
      1 + (packBits w (qEnc I g x)).length + (packBits w (aEnc I g x a)).length +
        (tG (L x) + 4 + tD_cap x + 3) ≤ Qtime x)
    (hQNoAns : ∀ x, (packBits w (qEnc I g x)).length ≤ hS x →
      1 + (packBits w (qEnc I g x)).length ≤ Qtime x)
    (hTot : ∀ x, 4 + tS x + Qtime x ≤ Y x) :
    PrimOKC (O := O) w M enc A
      (fun offs dst o => qSeg1 (offs.headD 0) ++ serC (o + 4) ++ [.query regHp regQ regC regT] ++
        guardC (o + 4 + lS + 1) ++ seg3 ++ desC (o + 4 + lS + 1 + lG + 4) ++ storeSlot regX regD dst)
      (lS + lG + lD + 12) 1 (fun _ => Comp.query g (.var .zero)) Y := by
  have hLen : ∀ (offs : Slots) (dst o : Nat),
      (qSeg1 (offs.headD 0) ++ serC (o + 4) ++ [RAMInstr.query regHp regQ regC regT] ++
        guardC (o + 4 + lS + 1) ++ seg3 ++ desC (o + 4 + lS + 1 + lG + 4) ++
        storeSlot regX regD dst).length = lS + lG + lD + 12 := fun offs dst o => by
    simp [qSeg1, loadSlot, storeSlot, hlS, hlG, hlD, hlen3]; omega
  refine ⟨hLen, fun Δ => ⟨fun ρ => Y (envHead ρ), fun _ _ => le_rfl, ?_⟩⟩
  intro p offs dst room o hroom hblk ρ hb
  cases ρ with
  | cons x ρ' =>
  simp only [envHead_cons]
  by_cases hV : ∀ y, A g x y → ValFitsW w enc (I.cod g) y
  swap
  · refine ⟨fun c => (query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩) :
        OracleComp (unifSpec + wireSpec I) (I.cod g).denote) >>= fun a =>
          if A g x a then pure (some (a, c)) else pure none,
      fun c => (guardRun_queryThen A g x (fun _ => c)).trans rfl,
      ⟨fun c _ hc => absurd (fun y hy => hc.2.2 y hy) hV,
       fun c _ hc => absurd (fun y hy => hc.2.2 y hy) hV⟩⟩
  have hoG : o + 4 + lS + 1 = o + (4 + lS) + 1 := by omega
  dsimp only at hblk; rw [hoG] at hblk
  have hB1 : BlockAt p o (qSeg1 (offs.headD 0)) := hblk.left.left.left.left.left.left
  have hBS : BlockAt p (o + 4) (serC (o + 4)) := blockAt_cast _
    hblk.left.left.left.left.left.right (by simp [qSeg1, loadSlot])
  have hBQ : BlockAt p (o + (4 + lS)) [.query regHp regQ regC regT] := blockAt_cast _
    hblk.left.left.left.left.right (by simp [qSeg1, loadSlot, hlS]; omega)
  have hBG : BlockAt p (o + (4 + lS) + 1) (guardC (o + (4 + lS) + 1)) := blockAt_cast _
    hblk.left.left.left.right (by simp [qSeg1, loadSlot, hlS]; omega)
  have hB3 : BlockAt p (o + (4 + lS) + 1 + lG) seg3 := blockAt_cast _
    hblk.left.left.right (by simp [qSeg1, loadSlot, hlS, hlG]; omega)
  have hBD : BlockAt p (o + (4 + lS) + 1 + (lG + 4)) (desC (o + (4 + lS) + 1 + (lG + 4))) := by
    have h : BlockAt p (o + (4 + lS) + 1 + (lG + 4)) (desC (o + (4 + lS) + 1 + lG + 4)) :=
      blockAt_cast _ hblk.left.right (by simp [qSeg1, hlen3, loadSlot, hlS, hlG]; omega)
    rwa [show o + (4 + lS) + 1 + lG + 4 = o + (4 + lS) + 1 + (lG + 4) by omega] at h
  have hB4 : BlockAt p (o + (4 + lS) + 1 + (lG + 4 + lD)) (storeSlot regX regD dst) :=
    blockAt_cast _ hblk.right (by simp [qSeg1, hlen3, loadSlot, hlS, hlG, hlD]; omega)
  have hIQ : p[o + (4 + lS)]? = some (.query regHp regQ regC regT) := by simpa using hBQ 0 (by simp)
  have keyK : ∀ a : (I.cod g).denote, ∃ pK : (RAMCfg numRegs → RAMCfg numRegs) × Nat, A g x a →
      pK.2 ≤ tD_cap x ∧
      BlockSpec (spec := wireSpec I) w M p (o + (4 + lS) + 1) (lG + 4 + lD + 3)
        (TailPre w (aEnc I g x a) (qEnc I g x) hb dst pK.2)
        (fun c c' => c' = pK.1 c ∧ TailPost w enc (I.cod g) a (aEnc I g x a) hb dst pK.2 c c')
        (tG (L x) + 4 + tD_cap x + 3) (fun c => pure (some (pK.1 c))) := fun a => by
    by_cases ha : A g x a
    · obtain ⟨gK, tDa, htDa, h⟩ := hTail p o hb dst x a hBG hB3 hBD hB4 ha hV
      exact ⟨(gK, tDa), fun _ => ⟨htDa, h⟩⟩
    · exact ⟨(id, 0), fun h => absurd h ha⟩
  choose pK hpK using keyK
  let gK := fun a => (pK a).1; let tDa := fun a => (pK a).2
  have hH1 := straight_spec (spec := wireSpec I) w M p (qSeg1 (offs.headD 0)) o hB1
  rw [qSeg1_length] at hH1
  obtain ⟨gS, hSB⟩ := hSer p (o + 4) hb hBS x
  have hH := det_seq (block_mono hH1
      (Pre' := FramePre w enc (Env.cons x ρ') offs hb dst room (Y x))
      (Post' := fun c c' => c' = execs (qSeg1 (offs.headD 0)) c ∧
        FramePre w enc (Env.cons x ρ') offs hb dst room (Y x) c)
      (fun c _ hc => by
        obtain ⟨-, hk⟩ := framePre_head hc; obtain ⟨-, -, -, hwin, hbhp, hfit, -⟩ := hc
        exact qSeg1_safe _ c (Phase.fits_mono (by omega) hfit))
      (fun c c' _ hc _ h => ⟨h, hc⟩) le_rfl) hSB
    (fun c _ hc _ _ => by
      obtain ⟨hR, -⟩ := framePre_head hc; obtain ⟨-, -, -, -, -, hfit, -⟩ := hc
      obtain ⟨hX, hC, hHp, -, hM⟩ := qSeg1_exec (offs.headD 0) c; have := hFitS x
      exact ⟨by rw [hX, hHp, hM]; exact hR, by rw [hC, hHp], by rw [hC]; exact Phase.fits_mono (by omega) hfit⟩)
  have hHead := JSpec.ofDet x (fun c => gS (execs (qSeg1 (offs.headD 0)) c))
    (block_mono hH (fun _ _ h => h)
      (Post' := fun c c' => c' = gS (execs (qSeg1 (offs.headD 0)) c) ∧
        (FramePre w enc (Env.cons x ρ') offs hb dst room (Y x) c ∧
          SerFPost regC regQ KeepS (hS x) OutS x (execs (qSeg1 (offs.headD 0)) c) c'))
      (fun c c' _ hc _ h => ⟨h.2.1, hc, h.2.2⟩) le_rfl)
  obtain ⟨PreQ, hPreQ⟩ : ∃ PreQ : RAMCfg numRegs → Prop, ∀ c, PreQ c ↔
      (∃ mem0 ws, OutS (c.data.regs regQ) ws x ∧ c.data.mem = writeWords mem0 (c.data.regs regHp) ws) ∧
      c.data.regs regQ = (qEnc I g x).length ∧
      c.data.regs regC = c.data.regs regHp + (packBits w (qEnc I g x)).length ∧
      (packBits w (qEnc I g x)).length ≤ hS x ∧ 0 < hb ∧ hb ≤ c.data.regs regHp ∧
      c.data.regs regFp + dst < hb ∧ Fits w (c.data.regs regHp + Y x) := ⟨_, fun _ => Iff.rfl⟩
  have hne : ∀ (c : RAMCfg numRegs) (a : (I.cod g).denote) (i : Fin numRegs), i ≠ regT →
      (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a).data.regs i = c.data.regs i :=
    fun _ _ _ hi => queryCfg_regs_ne hi
  have hQT := JSpec.queryThen (spec := wireSpec I) (o := o + (4 + lS)) (lK := lG + 4 + lD + 3)
    (t := Qtime x) (⟨g, x⟩ : (wireSpec I).Domain) regHp regQ regC regT hIQ
    (fun c hc => by
      obtain ⟨-, hQ, -, hle, -, -, -, hF⟩ := (hPreQ c).1 hc; have := hFitQ x hle
      rw [hQ, ← DslWordCodecProofs.packBits_length hw]; exact Phase.fits_mono (by omega) hF)
    (fun c hc => by
      obtain ⟨⟨mem0, ws, hO, hm⟩, hQ, -⟩ := (hPreQ c).1 hc
      obtain ⟨hwsl, _, rest, hdec⟩ := hOut _ _ _ hO
      refine ⟨rest, ?_⟩; unfold queryIn
      rw [hm, unpackWords_writeWords_take _ _ _ (by rw [hQ, ← DslWordCodecProofs.packBits_length hw, hwsl])]
      exact hdec)
    (fun a => A g x a)
    (fun c a hc ha => by
      obtain ⟨-, -, hC, hle, -, -, -, hF⟩ := (hPreQ c).1 hc
      have := hL x a ha; have := DslWordCodecProofs.packBits_length_le hw (aEnc I g x a); have := hFitQ x hle
      exact ⟨Phase.fits_mono (show (aEnc I g x a).length ≤ _ by omega) hF,
        Phase.fits_mono (show c.data.regs regC + (packBits w (aEnc I g x a)).length ≤ _ by omega) hF⟩)
    (fun a ha => JSpec.ofDet a (gK a) (hpK a ha).2)
    (fun c a _ hc ha => by
      obtain ⟨-, hQ, hC, hle, h0, hbhp, hfd, hF⟩ := (hPreQ c).1 hc
      have := hL x a ha; have := DslWordCodecProofs.packBits_length_le hw (aEnc I g x a)
      have : tDa a ≤ tD_cap x := (hpK a ha).1; have := hFitQ x hle
      exact ⟨⟨queryCfg_regs_outLen, by rw [hne c a regC (by decide)]; exact wordsAt_writeWords _ _ _,
          by rw [hne c a regC (by decide)]; exact Phase.fits_mono (show c.data.regs regC + (packBits w (aEnc I g x a)).length ≤ _ by omega) hF⟩,
        by rw [hne c a regQ (by decide)]; exact hQ,
        by rw [hne c a regC (by decide), hne c a regHp (by decide)]; exact hC, h0,
        by rw [hne c a regHp (by decide)]; exact hbhp,
        by rw [hne c a regFp (by decide)]; exact hfd,
        by rw [hne c a regC (by decide)]; exact Phase.fits_mono (show c.data.regs regC + (aEnc I g x a).length + tDa a ≤ _ by omega) hF⟩)
    (fun c a hpc hc ha hok' T => by
      obtain ⟨-, hQ, -⟩ := (hPreQ c).1 hc; obtain ⟨gG, hGB⟩ := hG p _ hBG x a
      exact runIn_none_of_block (hGB.congr_f (f' := fun _ => pure none) (fun c _ => by simp [ha]))
        (by omega) _ (by simp [queryCfg, hpc]) ⟨⟨queryCfg_regs_outLen,
          by rw [hne c a regC (by decide)]; exact wordsAt_writeWords _ _ _,
          by rw [hne c a regC (by decide)]; exact hok'.2⟩, by rw [hne c a regQ (by decide)]; exact hQ⟩ T)
    (fun c hc => by
      obtain ⟨-, hQ, -, hle, -⟩ := (hPreQ c).1 hc
      rw [hQ, ← DslWordCodecProofs.packBits_length hw]; exact hQNoAns x hle)
    (fun c a hc ha => by
      obtain ⟨-, hQ, -, hle, -⟩ := (hPreQ c).1 hc
      rw [hQ, ← DslWordCodecProofs.packBits_length hw]; exact hQTime x a hle ha)
  have hAll := JSpec.bind hHead (fun _ => hQT) (fun c v c₁ _ hc _ hD => by
    obtain ⟨-, hc₁, hFP, ws, hO, hwsl, hm, hcur, hhp, -, hKp⟩ := hD
    obtain ⟨-, -, h0, _, hbhp, hfit0, -⟩ := hFP
    obtain ⟨_, hC1, hHp1, hFp1, hM1⟩ := qSeg1_exec (offs.headD 0) c
    obtain ⟨hwslen, hn, -⟩ := hOut _ _ _ hO; subst hc₁
    have hfp : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regFp = c.data.regs regFp := by rw [hKp _ hKS2, hFp1]
    have hhp' : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regHp = c.data.regs regHp := by rw [hhp, hHp1]
    exact (hPreQ _).2 ⟨⟨c.data.mem, ws, hO, by rw [hm, hC1, hM1, hhp']⟩, hn,
      by rw [hcur, hC1, hhp', hwslen], by rw [← hwslen]; exact hwsl, h0,
      by rw [hhp']; exact hbhp, by rw [hfp]; omega, by rw [hhp']; exact hfit0⟩)
  rw [show lS + lG + lD + 12 = 4 + lS + (1 + (lG + 4 + lD + 3)) by omega]
  refine ⟨_, fun c => ?_, hAll.mono (fun c h => h.1) ?_ (by have := hTot x; omega)⟩
  · simp only [Computational.Proofs.WordRAM.RamLib.Run.obind_pure_some]
    exact (guardRun_queryThen A g x (fun a => gK a (queryCfg (spec := wireSpec I) w
      (gS (execs (qSeg1 (List.headD offs 0)) c)) regHp regQ regC regT ⟨g, x⟩ a))).trans rfl
  · rintro c v c₂ ⟨hFP0, -⟩ ⟨_, c₁, -, ⟨-, hc₁, _, ws, hO, hwsl, hm, hcur, hhp, -, hKp⟩, -,
      a, ha, -, hv_eq, rfl, hTP⟩
    obtain ⟨hTfp, hTle, hTle', hTR, hTbelow⟩ := hTP
    obtain ⟨hwslen, _, -⟩ := hOut _ _ _ hO
    obtain ⟨_, hC1, hHp1, hFp1, hM1⟩ := qSeg1_exec (offs.headD 0) c; subst hc₁; subst v
    have hfp : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regFp = c.data.regs regFp := by rw [hKp _ hKS2, hFp1]
    have hhp' : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regHp = c.data.regs regHp := by rw [hhp, hHp1]
    have hcC : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regC =
        c.data.regs regHp + (packBits w (qEnc I g x)).length := by rw [hcur, hC1, hwslen]
    have hqfp := hne (gS (execs (qSeg1 (offs.headD 0)) c)) a regFp (by decide)
    have hqhp := hne (gS (execs (qSeg1 (offs.headD 0)) c)) a regHp (by decide)
    have hqC := hne (gS (execs (qSeg1 (offs.headD 0)) c)) a regC (by decide)
    have := hL x a ha; have : (pK a).2 ≤ tD_cap x := (hpK a ha).1
    have h4 : (packBits w (qEnc I g x)).length ≤ hS x := by rw [← hwslen]; exact hwsl
    have := hFitQ x h4
    refine ⟨?_, mem_gsupp_query A g x _ ha⟩
    dsimp only [FrameDiscipline]
    refine ⟨by rw [hTfp, hqfp, hfp], by rw [hqhp, hhp'] at hTle; exact hTle,
      by rw [hqC, hcC] at hTle'; omega, by rw [hqfp, hfp] at hTR; exact hTR, fun i hi hne' => ?_⟩
    have hi' : i ≠ c.data.regs regFp + dst := by omega
    rw [hTbelow i (by rw [hqC, hcC]; omega) (by rw [hqfp, hfp]; exact hi')]
    show writeWords _ _ _ i = _
    rw [writeWords_below _ _ _ (by rw [hcC]; omega), hm,
      writeWords_below _ _ _ (by rw [hC1]; exact hi), hM1]

open Classical in
/-- **The `query` primitive (loose word-image form, one tag `g`).** As `queryPrimOK`, except that
the serializer `serC` may write any loose word image `ws` of the query `⟨g, x⟩` whose word count
matches `packBits w (encode ⟨g, x⟩)` and whose `n`-bit prefix decodes back to `⟨g, x⟩` (`hOut`). -/
theorem queryPrimOK_loose {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} (hw : 0 < w) (g : I.Tag)
    {serC guardC desC : Nat → List (RAMInstr numRegs)} {lS lG lD : Nat}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {tS L : (I.dom g).denote → Nat} {tG tD : Nat → Nat}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp)
    (hKD : KeepD regFp)
    {OutS : Nat → List Nat → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w M enc p o lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x →
      ws.length = (packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))).length ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length ∧
      ∃ rest, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
        ((ws.flatMap (_root_.MainSecurity.wordBits w)).take n) = some (⟨g, x⟩, rest))
    (hG : ∀ (p : RAMProgram numRegs) (o : Nat), BlockAt p o (guardC o) →
      AGuardOK w M A p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (desC o) →
      DesFOK (spec := wireSpec I) w M enc p o lD hb regC regT regX KeepD (I.cod g) tD In)
    (hsplit : ∀ x y, A g x y → ∃ bs, In bs y ∧
      packBits w (BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)) =
        packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ++ packBits w bs ∧
      (BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length =
        (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length + bs.length)
    (hL : ∀ x y, A g x y → (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    PrimOKC (O := O) w M enc A (codeQuery serC guardC desC lS lG) (lS + lG + lD + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD (L x) + 12) :=
  queryPrimOK_gen (O := O) hw g hlS hlG hlD qSeg3_length
    (hS := tS) (tS := tS) (L := L) (tD_cap := fun x => tD (L x))
    (Qtime := fun x => 1 + tS x + L x + (tG (L x) + 4 + tD (L x) + 3))
    (Y := fun x => 2 * tS x + L x + tG (L x) + tD (L x) + 12)
    hKS2 hS hOut (fun p o hblk x y => hG p o hblk g x y)
    (fun p o hb dst x a hBG hB3 hBD hB4 ha _ => by
      obtain ⟨bs, hIn, hsp, hln⟩ := hsplit x a ha
      obtain ⟨gK, hK⟩ := queryTail hw g x a ha (hG p _ hBG) hB3 hKD (hD p _ hb hBD) hB4 _ _ _ hIn rfl rfl hsp hln
      have hLa := hL x a ha; have := hmG hLa; have hDle := hmD (show bs.length ≤ L x by omega)
      exact ⟨gK, tD bs.length, hDle, hK.mono (fun _ h => h) (fun _ _ _ h => h) (by omega)⟩)
    hL (fun _ => by omega) (fun _ _ => by omega)
    (fun x a hle ha => by
      have := DslWordCodecProofs.packBits_length_le hw (aEnc I g x a)
      have : (aEnc I g x a).length ≤ L x := hL x a ha; omega)
    (fun _ _ => by omega) (fun _ => by omega)

omit [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)] in
/-- Exact `packBits` serializer output implies the loose word-image `hOut` contract. -/
theorem exact_to_loose {w : Nat} (hw : 0 < w) (g : I.Tag)
    {OutS : Nat → List Nat → (I.dom g).denote → Prop}
    (hOut : ∀ n ws x, OutS n ws x →
      ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length)
    (hdec : ∀ x, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) = some (⟨g, x⟩, [])) :
    ∀ n ws x, OutS n ws x →
      ws.length = (packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))).length ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length ∧
      ∃ rest, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
        ((ws.flatMap (_root_.MainSecurity.wordBits w)).take n) = some (⟨g, x⟩, rest) := by
  intro n ws x hO; obtain ⟨hws, hn⟩ := hOut n ws x hO
  refine ⟨congrArg List.length hws, hn, [], ?_⟩; rw [hws, hn]
  obtain ⟨k, -, he⟩ := DslWordCodecProofs.packBits_spec hw
    (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))
  rw [he]; simpa using hdec x

/-- **The `query` primitive** (one tag `g`). From
* a serializer `serC` (`SerFOK`, argument `regX` → words at the cursor `regC = hp`, bit length in
  `regQ`) writing `packBits w (encode ⟨g, x⟩)` with `regQ = |encode ⟨g, x⟩|` (`hOut`),
* an answer guard `guardC` (`AGuardOK`),
* a deserializer `desC` (`DesFOK`, input `regC`/`regT`, output `regX`) for the answer suffix `bs`
  of the wire answer, where the packed wire answer splits as `packed query ++ packed bs`
  (`hsplit`; e.g. a pair codec whose query part fills whole words),
* the wire query decoding back (`hdec`), and answer lengths `≤ L x` on good answers (`hL`),

the `codeQuery` block compiles `query g` on its head variable within
`2 tS x + L x + tG (L x) + tD (L x) + 12` (window `1`). -/
theorem queryPrimOK {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} (hw : 0 < w) (g : I.Tag)
    {serC guardC desC : Nat → List (RAMInstr numRegs)} {lS lG lD : Nat}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {tS L : (I.dom g).denote → Nat} {tG tD : Nat → Nat}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp)
    (hKD : KeepD regFp)
    {OutS : Nat → List Nat → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w M enc p o lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x →
      ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length)
    (hdec : ∀ x, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) = some (⟨g, x⟩, []))
    (hG : ∀ (p : RAMProgram numRegs) (o : Nat), BlockAt p o (guardC o) →
      AGuardOK w M A p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (desC o) →
      DesFOK (spec := wireSpec I) w M enc p o lD hb regC regT regX KeepD (I.cod g) tD In)
    (hsplit : ∀ x y, A g x y → ∃ bs, In bs y ∧
      packBits w (BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)) =
        packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ++ packBits w bs ∧
      (BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length =
        (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length + bs.length)
    (hL : ∀ x y, A g x y → (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    PrimOKC (O := O) w M enc A (codeQuery serC guardC desC lS lG) (lS + lG + lD + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD (L x) + 12) :=
  queryPrimOK_loose hw g hlS hlG hlD hKS2 hKD hS (exact_to_loose hw g hOut hdec)
    hG hD hsplit hL hmG hmD

omit [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)] in
/-- `PrimOKC` is monotone in the time bound. -/
theorem PrimOKC.mono_time {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {gP : Gen} {len req : Nat} {d u : Ty S}
    {cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u} {Y Y' : d.denote → Nat}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (h : PrimOKC w M enc A gP len req cmP Y) (hY : ∀ x, Y x ≤ Y' x) :
    PrimOKC w M enc A gP len req cmP Y' := by
  obtain ⟨hl, hΔ⟩ := h
  refine ⟨hl, fun Δ => ?_⟩
  obtain ⟨time, hb, ok⟩ := hΔ Δ
  exact ⟨time, fun x ρ => (hb x ρ).trans (hY x), ok⟩

end Prim

end Computational.Proofs.WordRAM.Compile.QueryG
