/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.RamLib.Spec

/-!
# RamLib.Instr: single-instruction specifications

**Not trusted.** One closed-form `ramStep_*` lemma and one spec per instruction, each in its own
lemma (so a new instruction adds lemmas, never edits these):

* straight-line (`BlockSpec … 1 …`): `spec_const`, `spec_copy`, `spec_bin` (with the `Fits` side
  condition), `spec_load`, `spec_store`, `spec_rand`, `spec_query`, `spec_macro`;
* control (`CodeSpec`): `spec_jump`, `spec_branch`.

`adv c x tc` is the configuration after a unit-cost straight-line instruction.
-/

public section

namespace Computational.Proofs.WordRAM.RamLib.Instr

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMStep RAMData RAMInstr RAMBinOp RAMCond
  Fits ramStep ramInstrPreCost ramLiftCoins wordsFor packBits unpackWords writeWords)
open Computational.Proofs.WordRAM.RamLib.Run (InR)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockSpec)

set_option autoImplicit false

variable {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}

/-- Configuration after a unit-cost straight-line instruction writing data `x`, touched `tc`. -/
@[expose] def adv (c : RAMCfg r) (x : RAMData r) (tc : Finset Nat) : RAMCfg r :=
  { c with pc := c.pc + 1, data := x, time := c.time + 1, touched := tc }

@[simp] theorem adv_pc (c : RAMCfg r) (x : RAMData r) (tc : Finset Nat) :
    (adv c x tc).pc = c.pc + 1 := rfl
@[simp] theorem adv_time (c : RAMCfg r) (x : RAMData r) (tc : Finset Nat) :
    (adv c x tc).time = c.time + 1 := rfl
@[simp] theorem adv_data (c : RAMCfg r) (x : RAMData r) (tc : Finset Nat) :
    (adv c x tc).data = x := rfl
@[simp] theorem adv_queries (c : RAMCfg r) (x : RAMData r) (tc : Finset Nat) :
    (adv c x tc).queries = c.queries := rfl
@[simp] theorem adv_touched (c : RAMCfg r) (x : RAMData r) (tc : Finset Nat) :
    (adv c x tc).touched = tc := rfl

/-- Configuration after a control instruction to `pc'`. -/
@[expose] def goto (c : RAMCfg r) (pc' : Nat) : RAMCfg r := { c with pc := pc', time := c.time + 1 }

@[simp] theorem goto_pc (c : RAMCfg r) (pc' : Nat) : (goto c pc').pc = pc' := rfl
@[simp] theorem goto_time (c : RAMCfg r) (pc' : Nat) : (goto c pc').time = c.time + 1 := rfl
@[simp] theorem goto_data (c : RAMCfg r) (pc' : Nat) : (goto c pc').data = c.data := rfl
@[simp] theorem goto_queries (c : RAMCfg r) (pc' : Nat) : (goto c pc').queries = c.queries := rfl
@[simp] theorem goto_touched (c : RAMCfg r) (pc' : Nat) : (goto c pc').touched = c.touched := rfl

/-- Whether a branch condition holds. -/
@[expose] def condHolds (c : RAMCfg r) : RAMCond r → Bool
  | .eq i j => decide (c.data.regs i = c.data.regs j)
  | .lt i j => decide (c.data.regs i < c.data.regs j)

/-! ## Closed forms of `ramStep` -/

section closed
variable (w : Nat) (M : RAMMacros) (p : RAMProgram r) (c : RAMCfg r)

theorem ramStep_const (d : Fin r) (v : Nat) (h : p[c.pc]? = some (.const d v)) (hv : Fits w v) :
    ramStep (spec := spec) w M p c = pure (.next (adv c (c.data.set d v) c.touched)) := by
  simp only [ramStep, h, hv, ite_true]; rfl

theorem ramStep_copy (d s : Fin r) (h : p[c.pc]? = some (.copy d s)) :
    ramStep (spec := spec) w M p c =
      pure (.next (adv c (c.data.set d (c.data.regs s)) c.touched)) := by
  simp only [ramStep, h]; rfl

theorem ramStep_bin (f : RAMBinOp) (d i j : Fin r) (h : p[c.pc]? = some (.bin f d i j))
    (hv : Fits w (f.eval (c.data.regs i) (c.data.regs j))) :
    ramStep (spec := spec) w M p c =
      pure (.next (adv c (c.data.set d (f.eval (c.data.regs i) (c.data.regs j))) c.touched)) := by
  simp only [ramStep, h, hv, ite_true]; rfl

theorem ramStep_load (d a : Fin r) (h : p[c.pc]? = some (.load d a)) :
    ramStep (spec := spec) w M p c =
      pure (.next (adv c (c.data.set d (c.data.mem (c.data.regs a)))
        (insert (c.data.regs a) c.touched))) := by
  simp only [ramStep, h]; rfl

theorem ramStep_store (a s : Fin r) (h : p[c.pc]? = some (.store a s)) :
    ramStep (spec := spec) w M p c =
      pure (.next (adv c ⟨c.data.regs, Function.update c.data.mem (c.data.regs a) (c.data.regs s)⟩
        (insert (c.data.regs a) c.touched))) := by
  simp only [ramStep, h]; rfl

theorem ramStep_jump (t : Nat) (h : p[c.pc]? = some (.jump t)) :
    ramStep (spec := spec) w M p c = pure (.next (goto c t)) := by
  simp only [ramStep, h]; rfl

theorem ramStep_branch (cnd : RAMCond r) (t : Nat) (h : p[c.pc]? = some (.branch cnd t)) :
    ramStep (spec := spec) w M p c =
      pure (.next (goto c (if condHolds c cnd then t else c.pc + 1))) := by
  simp only [ramStep, h]; cases cnd <;> rfl

/-- `rand`: when every sample in `[0, s]` fits, the step is a uniform sample. -/
theorem ramStep_rand (d s : Fin r) (h : p[c.pc]? = some (.rand d s))
    (hv : Fits w (c.data.regs s)) :
    ramStep (spec := spec) w M p c =
      (fun v : Fin (c.data.regs s + 1) => RAMStep.next (adv c (c.data.set d v.val) c.touched)) <$>
        (query (spec := unifSpec + spec) (.inl (c.data.regs s)) :
          OracleComp (unifSpec + spec) (Fin (c.data.regs s + 1))) := by
  simp only [ramStep, h, map_eq_bind_pure_comp]
  refine bind_congr (fun v => ?_)
  have : Fits w v.val := lt_of_le_of_lt (Nat.le_of_lt_succ v.isLt) hv
  simp only [this, ite_true, Function.comp]; rfl

end closed

/-! ## Single-step specifications -/

section specs
variable {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o : Nat}

/-- Deterministic straight-line single step at `o`. -/
theorem spec_det {Pre : RAMCfg r → Prop} (next : RAMCfg r → RAMCfg r)
    (hstep : ∀ c, c.pc = o → Pre c → ramStep (spec := spec) w M p c = pure (.next (next c)))
    (hnext : ∀ c, (next c).pc = c.pc + 1 ∧ (next c).time = c.time + 1) :
    BlockSpec (spec := spec) w M p o 1 Pre (fun c c' => c' = next c) 1
      (fun c => pure (some (next c))) := by
  refine (CodeSpec.ofStepDet next (fun c hc => ?_) le_rfl (fun c hc => hstep c hc.1 hc.2)
    (fun c hc => ?_)).mono (fun _ h => h) ?_ le_rfl
  · simp only [InR]; omega
  · obtain ⟨h1, h2⟩ := hnext c; simp only [InR]; omega
  · rintro c c' ⟨hc, -⟩ rfl; exact ⟨by rw [(hnext c).1, hc], rfl⟩

theorem spec_const (d : Fin r) (v : Nat) (h : p[o]? = some (.const d v)) (hv : Fits w v) :
    BlockSpec (spec := spec) w M p o 1 (fun _ => True)
      (fun c c' => c' = adv c (c.data.set d v) c.touched) 1
      (fun c => pure (some (adv c (c.data.set d v) c.touched))) :=
  spec_det _ (fun c hc _ => ramStep_const w M p c d v (hc ▸ h) hv) (fun _ => ⟨rfl, rfl⟩)

theorem spec_copy (d s : Fin r) (h : p[o]? = some (.copy d s)) :
    BlockSpec (spec := spec) w M p o 1 (fun _ => True)
      (fun c c' => c' = adv c (c.data.set d (c.data.regs s)) c.touched) 1
      (fun c => pure (some (adv c (c.data.set d (c.data.regs s)) c.touched))) :=
  spec_det _ (fun c hc _ => ramStep_copy w M p c d s (hc ▸ h)) (fun _ => ⟨rfl, rfl⟩)

/-- `bin`, under the `Fits` side condition on the result. -/
theorem spec_bin (f : RAMBinOp) (d i j : Fin r) (h : p[o]? = some (.bin f d i j)) :
    BlockSpec (spec := spec) w M p o 1
      (fun c => Fits w (f.eval (c.data.regs i) (c.data.regs j)))
      (fun c c' => c' = adv c (c.data.set d (f.eval (c.data.regs i) (c.data.regs j))) c.touched) 1
      (fun c => pure (some (adv c (c.data.set d (f.eval (c.data.regs i) (c.data.regs j)))
        c.touched))) :=
  spec_det _ (fun c hc hv => ramStep_bin w M p c f d i j (hc ▸ h) hv) (fun _ => ⟨rfl, rfl⟩)

theorem spec_load (d a : Fin r) (h : p[o]? = some (.load d a)) :
    BlockSpec (spec := spec) w M p o 1 (fun _ => True)
      (fun c c' => c' = adv c (c.data.set d (c.data.mem (c.data.regs a)))
        (insert (c.data.regs a) c.touched)) 1
      (fun c => pure (some (adv c (c.data.set d (c.data.mem (c.data.regs a)))
        (insert (c.data.regs a) c.touched)))) :=
  spec_det _ (fun c hc _ => ramStep_load w M p c d a (hc ▸ h)) (fun _ => ⟨rfl, rfl⟩)

theorem spec_store (a s : Fin r) (h : p[o]? = some (.store a s)) :
    BlockSpec (spec := spec) w M p o 1 (fun _ => True)
      (fun c c' => c' = adv c ⟨c.data.regs, Function.update c.data.mem (c.data.regs a)
        (c.data.regs s)⟩ (insert (c.data.regs a) c.touched)) 1
      (fun c => pure (some (adv c ⟨c.data.regs, Function.update c.data.mem (c.data.regs a)
        (c.data.regs s)⟩ (insert (c.data.regs a) c.touched)))) :=
  spec_det _ (fun c hc _ => ramStep_store w M p c a s (hc ▸ h)) (fun _ => ⟨rfl, rfl⟩)

/-- The uniform sample of `rand`: a value in `[0, s]`, as a `Nat`. -/
@[expose] def sampleUpTo (s : Nat) : OracleComp (unifSpec + spec) Nat :=
  (fun v : Fin (s + 1) => v.val) <$>
    (query (spec := unifSpec + spec) (.inl s) : OracleComp (unifSpec + spec) (Fin (s + 1)))

omit [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] in
theorem le_of_mem_support_sampleUpTo {s v : Nat}
    (hv : v ∈ support (sampleUpTo (spec := spec) s)) : v ≤ s := by
  rw [sampleUpTo, support_map] at hv
  obtain ⟨u, -, rfl⟩ := hv
  exact Nat.le_of_lt_succ u.isLt

/-- `rand`: the model is a uniform sample in `[0, s]` (requires `s` to fit, so every sample
fits). -/
theorem spec_rand (d s : Fin r) (h : p[o]? = some (.rand d s)) :
    BlockSpec (spec := spec) w M p o 1 (fun c => Fits w (c.data.regs s))
      (fun c c' => ∃ v ∈ support (sampleUpTo (spec := spec) (c.data.regs s)),
        c' = adv c (c.data.set d v) c.touched) 1
      (fun c => (fun v => some (adv c (c.data.set d v) c.touched)) <$>
        sampleUpTo (spec := spec) (c.data.regs s)) := by
  refine (CodeSpec.ofStepMap (spec := spec) (Pre := fun c => c.pc = o ∧ Fits w (c.data.regs s))
    (fun c => sampleUpTo (spec := spec) (c.data.regs s))
    (fun c v => adv c (c.data.set d v) c.touched) (fun c hc => ?_) le_rfl
    (fun c instr hc hp => ?_) (fun c hc => ?_) (fun c hc v _ => ?_)).mono (fun _ h => h) ?_ le_rfl
  · simp only [InR]; omega
  · rw [hc.1, h] at hp; cases hp; simp [ramInstrPreCost]
  · rw [ramStep_rand w M p c d s (hc.1 ▸ h) hc.2, sampleUpTo, Functor.map_map]
  · simp only [adv_time, adv_pc, InR]; omega
  · rintro c c' ⟨hc, -⟩ ⟨v, hv, rfl⟩
    exact ⟨by simp [hc], v, hv, rfl⟩

/-- `jump t` with `t` outside the one-instruction region. -/
theorem spec_jump (t : Nat) (h : p[o]? = some (.jump t)) (ht : t ≠ o) :
    CodeSpec (spec := spec) w M p o (o + 1) (fun c => c.pc = o) (fun c c' => c' = goto c t) 1
      (fun c => pure (some (goto c t))) :=
  CodeSpec.ofStepDet (goto · t) (fun c hc => by simp only [InR]; omega) le_rfl
    (fun c hc => ramStep_jump w M p c t (hc ▸ h))
    (fun c hc => by simp only [goto_time, goto_pc, InR]; omega)

/-- `branch cnd t` with `t` outside the one-instruction region. -/
theorem spec_branch (cnd : RAMCond r) (t : Nat) (h : p[o]? = some (.branch cnd t)) (ht : t ≠ o) :
    CodeSpec (spec := spec) w M p o (o + 1) (fun c => c.pc = o)
      (fun c c' => c' = goto c (if condHolds c cnd then t else o + 1)) 1
      (fun c => pure (some (goto c (if condHolds c cnd then t else o + 1)))) := by
  refine (CodeSpec.ofStepDet (Pre := fun c => c.pc = o)
    (fun c => goto c (if condHolds c cnd then t else c.pc + 1))
    (fun c hc => by simp only [InR]; omega) le_rfl
    (fun c hc => ramStep_branch w M p c cnd t (hc ▸ h)) (fun c hc => ?_)).congr_f
    (fun c hc => by rw [hc]) |>.mono (fun _ h => h) (fun c c' hc h => by rw [h, hc]) le_rfl
  simp only [goto_time, goto_pc, InR]; split <;> omega

end specs

/-! ## `query` and `macro` -/

section io
variable (w : Nat) (M : RAMMacros) (c : RAMCfg r) (ptr len out outLen : Fin r)

/-- Exit configuration of a `query` with decoded query `q` and answer `ans`. -/
@[expose] def queryCfg (q : spec.Domain) (ans : spec.Range q) : RAMCfg r :=
  { pc := c.pc + 1
    data := ⟨Function.update c.data.regs outLen
        (BitCodec.encode (⟨q, ans⟩ : Σ q' : spec.Domain, spec.Range q')).length,
      writeWords c.data.mem (c.data.regs out)
        (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q' : spec.Domain, spec.Range q')))⟩
    time := c.time + 1 + wordsFor w (c.data.regs len) +
      (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q' : spec.Domain, spec.Range q'))).length
    queries := c.queries + 1
    touched := c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
      Finset.Ico (c.data.regs out) (c.data.regs out +
        (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q' : spec.Domain, spec.Range q'))).length) }

/-- The answer of a `query` fits its output block. -/
@[expose] def queryOK (q : spec.Domain) (ans : spec.Range q) : Prop :=
  Fits w (BitCodec.encode (⟨q, ans⟩ : Σ q' : spec.Domain, spec.Range q')).length ∧
  Fits w (c.data.regs out +
    (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q' : spec.Domain, spec.Range q'))).length)

instance (q : spec.Domain) (ans : spec.Range q) : Decidable (queryOK w c out q ans) := by
  unfold queryOK; infer_instance

/-- The decoded query at the `query` instruction's input block. -/
@[expose] def queryIn : Option (spec.Domain × List Bool) :=
  BitCodec.decode (α := spec.Domain)
    (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len))

/-- Model of a `query` step (`none` = fault). -/
@[expose] def queryModel : OracleComp (unifSpec + spec) (Option (RAMCfg r)) :=
  if Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) then
    match queryIn (spec := spec) w c ptr len with
    | none => pure none
    | some (q, _) => (query (spec := unifSpec + spec) (.inr q) :
        OracleComp (unifSpec + spec) (spec.Range q)) >>= fun ans =>
          if queryOK w c out q ans then pure (some (queryCfg w c ptr len out outLen q ans))
          else pure none
  else pure none

theorem ramStep_query (p : RAMProgram r) (h : p[c.pc]? = some (.query ptr len out outLen)) :
    ramStep (spec := spec) w M p c =
      if Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) then
        match queryIn (spec := spec) w c ptr len with
        | none => pure .fault
        | some (q, _) => (query (spec := unifSpec + spec) (.inr q) :
            OracleComp (unifSpec + spec) (spec.Range q)) >>= fun ans =>
              if queryOK w c out q ans then pure (.next (queryCfg w c ptr len out outLen q ans))
              else pure .fault
      else pure .fault := by
  simp only [ramStep, h]; rfl

/-- Exit configuration of `macro id` with output bits `bits`. -/
@[expose] def macroCfg (id : Nat) (bits : List Bool) : RAMCfg r :=
  { pc := c.pc + 1
    data := ⟨Function.update c.data.regs outLen bits.length,
      writeWords c.data.mem (c.data.regs out) (packBits w bits)⟩
    time := c.time + 1 + M.cost id + wordsFor w (c.data.regs len) + (packBits w bits).length
    queries := c.queries
    touched := c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
      Finset.Ico (c.data.regs out) (c.data.regs out + (packBits w bits).length) }

/-- The macro output fits its output block. -/
@[expose] def macroOK (bits : List Bool) : Prop :=
  Fits w bits.length ∧ Fits w (c.data.regs out + (packBits w bits).length)

instance (bits : List Bool) : Decidable (macroOK w c out bits) := by
  unfold macroOK; infer_instance

/-- The macro's computation on the input block, with coins lifted. -/
@[expose] def macroRun (id : Nat) : OracleComp (unifSpec + spec) (Option (List Bool)) :=
  simulateQ (ramLiftCoins spec) (M.run id (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)))

/-- Model of a `macro` step (`none` = fault). -/
@[expose] def macroModel (id : Nat) : OracleComp (unifSpec + spec) (Option (RAMCfg r)) :=
  if Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) then
    macroRun (spec := spec) w M c ptr len id >>= fun o => match o with
      | none => pure none
      | some bits => if macroOK w c out bits then pure (some (macroCfg w M c ptr len out outLen id bits))
          else pure none
  else pure none

theorem ramStep_macro (p : RAMProgram r) (id : Nat)
    (h : p[c.pc]? = some (.macro id ptr len out outLen)) :
    ramStep (spec := spec) w M p c =
      if Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) then
        macroRun (spec := spec) w M c ptr len id >>= fun o => match o with
          | none => pure .fault
          | some bits => if macroOK w c out bits then
              pure (.next (macroCfg w M c ptr len out outLen id bits)) else pure .fault
      else pure .fault := by
  simp only [ramStep, h]; rfl

end io

section iospecs
variable {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o : Nat}

/-- `query`: the model is `queryModel`; `t` bounds `1 + input words + answer words`. -/
theorem spec_query (ptr len out outLen : Fin r) (h : p[o]? = some (.query ptr len out outLen))
    (t : Nat) (ht : 1 ≤ t) :
    BlockSpec (spec := spec) w M p o 1
      (fun c => 1 + wordsFor w (c.data.regs len) ≤ t ∧
        ∀ q rest (ans : spec.Range q), queryIn (spec := spec) w c ptr len = some (q, rest) →
        1 + wordsFor w (c.data.regs len) +
          (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q' : spec.Domain, spec.Range q'))).length ≤ t)
      (fun c c' => ∃ q rest ans, queryIn (spec := spec) w c ptr len = some (q, rest) ∧
        queryOK w c out q ans ∧ c' = queryCfg w c ptr len out outLen q ans) t
      (fun c => queryModel (spec := spec) w c ptr len out outLen) := by
  refine (CodeSpec.ofStep (spec := spec) (fun c hc => by simp only [InR]; omega) ht
    (fun c instr hc hp => by
      rw [hc.1, h] at hp; cases hp; simpa [ramInstrPreCost] using hc.2.1)
    (fun c hc s hs => ?_)).congr_f (fun c hc => ?_)
  · rw [ramStep_query w M c ptr len out outLen p (hc.1 ▸ h)] at hs
    split_ifs at hs with hfit
    · split at hs
      · simp at hs; exact Or.inl hs
      · rename_i q rest hq
        obtain ⟨ans, -, hs⟩ := (mem_support_bind_iff _ _ _).1 hs
        split_ifs at hs with hok
        · simp only [support_pure, Set.mem_singleton_iff] at hs
          have hb := hc.2.2 q rest ans hq
          refine Or.inr ⟨_, hs, ?_, ?_, ?_, ?_, q, rest, ans, hq, hok, rfl⟩
          · simp only [queryCfg]; omega
          · simp only [queryCfg]; omega
          · simp only [queryCfg, InR]; omega
          · simp only [queryCfg, hc.1]
        · simp at hs; exact Or.inl hs
    · simp at hs; exact Or.inl hs
  · rw [ramStep_query w M c ptr len out outLen p (hc.1 ▸ h), queryModel]
    split_ifs with hfit
    · split
      · simp [CodeSpec.stepK]
      · rw [bind_assoc]; refine bind_congr (fun ans => ?_)
        split_ifs with hok
        · simp only [pure_bind, CodeSpec.stepK, queryCfg]; rw [ite_eq_left (by omega)]
        · simp [CodeSpec.stepK]
    · simp [CodeSpec.stepK]

/-- `macro id`: the model is `macroModel`; `t` bounds the step cost over the macro's outputs. -/
theorem spec_macro (id : Nat) (ptr len out outLen : Fin r)
    (h : p[o]? = some (.macro id ptr len out outLen)) (t : Nat) (ht : 1 ≤ t) :
    BlockSpec (spec := spec) w M p o 1
      (fun c => 1 + M.cost id + wordsFor w (c.data.regs len) ≤ t ∧
        ∀ bits, some bits ∈ support (macroRun (spec := spec) w M c ptr len id) →
          1 + M.cost id + wordsFor w (c.data.regs len) + (packBits w bits).length ≤ t)
      (fun c c' => ∃ bits, some bits ∈ support (macroRun (spec := spec) w M c ptr len id) ∧
        macroOK w c out bits ∧ c' = macroCfg w M c ptr len out outLen id bits) t
      (fun c => macroModel (spec := spec) w M c ptr len out outLen id) := by
  refine (CodeSpec.ofStep (spec := spec) (fun c hc => by simp only [InR]; omega) ht
    (fun c instr hc hp => by
      rw [hc.1, h] at hp; cases hp; simpa [ramInstrPreCost] using hc.2.1)
    (fun c hc s hs => ?_)).congr_f (fun c hc => ?_)
  · rw [ramStep_macro w M c ptr len out outLen p id (hc.1 ▸ h)] at hs
    split_ifs at hs with hfit
    · obtain ⟨ob, hob, hs⟩ := (mem_support_bind_iff _ _ _).1 hs
      cases ob with
      | none => simp at hs; exact Or.inl hs
      | some bits =>
        simp only at hs
        split_ifs at hs with hok
        · simp only [support_pure, Set.mem_singleton_iff] at hs
          have hb := hc.2.2 bits hob
          refine Or.inr ⟨_, hs, ?_, ?_, ?_, ?_, bits, hob, hok, rfl⟩
          · simp only [macroCfg]; omega
          · simp only [macroCfg]; omega
          · simp only [macroCfg, InR]; omega
          · simp only [macroCfg, hc.1]
        · simp at hs; exact Or.inl hs
    · simp at hs; exact Or.inl hs
  · rw [ramStep_macro w M c ptr len out outLen p id (hc.1 ▸ h), macroModel]
    split_ifs with hfit
    · rw [bind_assoc]; refine bind_congr (fun ob => ?_)
      cases ob with
      | none => simp [CodeSpec.stepK]
      | some bits =>
        simp only
        split_ifs with hok
        · simp only [pure_bind, CodeSpec.stepK, macroCfg]; rw [ite_eq_left (by omega)]
        · simp [CodeSpec.stepK]
    · simp [CodeSpec.stepK]

end iospecs


end Computational.Proofs.WordRAM.RamLib.Instr
