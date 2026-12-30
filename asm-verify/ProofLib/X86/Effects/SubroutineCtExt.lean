/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import SpecsX86.Ct
public import ProofLib.X86.Effects.SubroutineCt
public import ProofLib.X86.Effects.SubroutineCtDeclass

/-!
# x86-64 Extended Constant-Time Bridges: Secret Randomness, `NoResidue`, & Streaming CT (`ProofLib.X86.Effects.SubroutineCtExt`)

- **Layer / Role**: Opt-in untrusted verification infrastructure (`ProofLib:X86`, `Role::Proof`, `0 TCB`).
- **Purpose**: Compositional proof bridges and combinators for the three extensions to `SpecsX86.Ct`:
  1. **Secret-randomness tapes (`EnvModel.withRandTape`, `ComputesCTRand`, `ComputesCTDeclassRand`):**
     `getrandomBytesDrawn` algebra and `ModelStepReaches.lift_withRandTape`.
  2. **Opt-in register & stack scrubbing (`ScrubPolicy`, `ZeroScrubbed`, `ComputesCTNoResidue`):**
     `ScrubPolicy.zeroSnapshot`, `ScrubPolicy.snapshot_eq_zeroSnapshot_of_zeroScrubbed`,
     `totalOnSecrets_withZeroScrub`, and `computesCT_withZeroScrub_implies_noResidue`.
  3. **Stateful / streaming CT (`StreamingSpec`, `StreamingCt`):**
     bundles per-stage `ComputesCT` proofs for `init`, `update`, and `finalize` over an opaque
     secret state representation `SecSt : PubSt → Type` alongside pure `PubSchedule` /
     `SecSchedule` / `evalUpdates` / `evalSequence` semantics.
-/

set_option autoImplicit false

public section

namespace X86.Effects

open AsmCore X86 X86.Process SpecsX86
open scoped SpecsX86

/-! ## 1. Secret Randomness Tapes (`EnvModel.withRandTape`, `ComputesCTRand`, `ComputesCTDeclassRand`) -/

/-- `getrandomBytesDrawn` of the empty trace is `0`. -/
@[simp] theorem getrandomBytesDrawn_nil : getrandomBytesDrawn [] = 0 := rfl

private def getrandomStep (acc : Nat) (e : X86.Effect) : Nat :=
  match e with
  | .syscall (.getrandom _ _ ret) => if ret.msb then acc else acc + ret.toNat
  | _ => acc

private theorem getrandomBytesDrawn_foldl_shift (tr : List X86.Effect) (acc : Nat) :
    tr.foldl getrandomStep acc = acc + tr.foldl getrandomStep 0 := by
  induction tr generalizing acc with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons]
    have hstep : getrandomStep acc e = acc + getrandomStep 0 e := by
      cases e with
      | syscall ev =>
        cases ev with
        | getrandom cnt flags ret =>
          cases hmsb : ret.msb <;> simp [getrandomStep, hmsb]
        | _ => simp [getrandomStep]
      | _ => simp [getrandomStep]
    rw [hstep, ih (acc + getrandomStep 0 e), ih (getrandomStep 0 e)]
    omega

/-- `getrandomBytesDrawn` distributes additively over trace concatenation. -/
theorem getrandomBytesDrawn_append (tr₁ tr₂ : List X86.Effect) :
    getrandomBytesDrawn (tr₁ ++ tr₂) = getrandomBytesDrawn tr₁ + getrandomBytesDrawn tr₂ := by
  change (tr₁ ++ tr₂).foldl getrandomStep 0 =
    tr₁.foldl getrandomStep 0 + tr₂.foldl getrandomStep 0
  rw [List.foldl_append]
  exact getrandomBytesDrawn_foldl_shift tr₂ _

/-- `getrandomBytesDrawn` for a single non-`getrandom` effect is `0`. -/
theorem getrandomBytesDrawn_singleton_nonGetrandom {e : X86.Effect}
    (h : ∀ cnt flags ret, e ≠ .syscall (.getrandom cnt flags ret)) :
    getrandomBytesDrawn [e] = 0 := by
  unfold getrandomBytesDrawn
  cases e with
  | syscall ev =>
    cases ev with
    | getrandom cnt flags ret => exact absurd rfl (h cnt flags ret)
    | _ => rfl
  | _ => rfl

/-- `getrandomBytesDrawn` for a single successful `getrandom` effect adds `ret.toNat`. -/
theorem getrandomBytesDrawn_singleton_getrandom_ok {cnt flags : Nat} {ret : BitVec 64}
    (hmsb : ret.msb = false) :
    getrandomBytesDrawn [.syscall (.getrandom cnt flags ret)] = ret.toNat := by
  simp [getrandomBytesDrawn, hmsb]

/-- Lift a `ModelStepReaches` derivation under `envM` into `envM.withRandTape tape` whenever no
    running state executes `SYS_getrandom`. -/
theorem ModelStepReaches.lift_withRandTape {model : SpecsX86.LeakageModel}
    {envM : SpecsX86.EnvModel} {oracle : envM.Oracle}
    {done : X86.State → List X86.Effect → Prop}
    {s : X86.State} {tr : List X86.Effect} (tape : List (BitVec 8))
    (hnoRand : ∀ s', s'.status = .Running → isGetrandomSvc envM.prog s' = true → False)
    (h : SpecsX86.ModelStepReaches model envM oracle done s tr) :
    SpecsX86.ModelStepReaches model (envM.withRandTape tape) oracle done s tr := by
  induction h with
  | here hd => exact .here hd
  | @step sCur trCur hrun hprog _ ih =>
    have hnot : isGetrandomSvc envM.prog sCur = false := by
      cases hg : isGetrandomSvc envM.prog sCur with
      | false => rfl
      | true => exact absurd hg (fun h => hnoRand sCur hrun h)
    refine .step hrun ?_ ?_
    · obtain ⟨s', hs'⟩ := hprog
      exact ⟨s', hs', fun hg => by rw [hnot] at hg; cases hg⟩
    · intro s' ⟨hs', _⟩
      exact ih s' hs'

/-! ## 2. Opt-in Register & Stack Scrubbing (`ScrubPolicy`, `ZeroScrubbed`, `ComputesCTNoResidue`) -/

/-- Canonical all-zero `ResidueSnapshot` for policy `pol`. -/
@[expose] def _root_.SpecsX86.ScrubPolicy.zeroSnapshot (pol : ScrubPolicy) : ResidueSnapshot where
  gprs       := callerSavedGprs.map fun _ => 0#64
  xmms       := allXmmRegs.map fun _ => 0#128
  flags      := if pol.scrubFlags then some (false, false, false, false, false, false) else none
  stackBytes := if pol.stackBytes > 0 then List.replicate pol.stackBytes 0#8 else []

private theorem reg64_beq_refl (r : Reg64) : (r == r) = true := by
  cases r <;> rfl

private theorem xmmReg_beq_refl (x : XmmReg) : (x == x) = true := by
  cases x <;> rfl

private theorem contains_of_mem_reg64 {r : Reg64} {l : List Reg64} (h : r ∈ l) :
    l.contains r = true := by
  induction l with
  | nil => cases h
  | cons a rest ih =>
    simp only [List.contains, List.elem_cons]
    rcases List.mem_cons.mp h with rfl | hrest
    · simp [reg64_beq_refl]
    · cases (r == a) <;> simp [ih hrest]

private theorem contains_of_mem_xmmReg {x : XmmReg} {l : List XmmReg} (h : x ∈ l) :
    l.contains x = true := by
  induction l with
  | nil => cases h
  | cons a rest ih =>
    simp only [List.contains, List.elem_cons]
    rcases List.mem_cons.mp h with rfl | hrest
    · simp [xmmReg_beq_refl]
    · cases (x == a) <;> simp [ih hrest]

/-- Concrete `ZeroScrubbed` implies `pol.snapshot s0 sf = pol.zeroSnapshot`, making the
    post-return residue completely independent of `Sec p`. -/
theorem _root_.SpecsX86.ScrubPolicy.snapshot_eq_zeroSnapshot_of_zeroScrubbed
    {pol : ScrubPolicy} {s0 sf : X86.State}
    (h : pol.ZeroScrubbed s0 sf) :
    pol.snapshot s0 sf = pol.zeroSnapshot := by
  obtain ⟨hgprs, hxmms, hflags, hstack⟩ := h
  unfold ScrubPolicy.snapshot ScrubPolicy.zeroSnapshot
  congr 1
  · apply List.map_congr_left
    intro r hr
    by_cases hret : pol.retGprs.contains r = true
    · simp [hret]
    · have hnot : r ∉ pol.retGprs := fun hmem => hret (contains_of_mem_reg64 hmem)
      simp [hret, hgprs r hr hnot]
  · apply List.map_congr_left
    intro x hx
    by_cases hret : pol.retXmms.contains x = true
    · simp [hret]
    · have hnot : x ∉ pol.retXmms := fun hmem => hret (contains_of_mem_xmmReg hmem)
      simp [hret, hxmms x hx hnot]
  · cases hsf : pol.scrubFlags with
    | false => simp
    | true =>
      obtain ⟨hcf, hpf, haf, hzf, hsf', hof⟩ := hflags hsf
      simp [hcf, hpf, haf, hzf, hsf', hof]
  · by_cases hst : pol.stackBytes > 0
    · simp [hst, hstack hst]
    · simp [hst]

/-- `FnEncoding.withZeroScrub` preserves `TotalOnSecrets` identically because it leaves
    `validLayout` and `pre` unchanged. -/
theorem totalOnSecrets_withZeroScrub {Layout Pub : Type} {Sec Out : Pub → Type}
    {model : SpecsX86.LeakageModel} {envM : SpecsX86.EnvModel}
    {codeLoaded : X86.Memory → Prop} {entry_rip : BitVec 64}
    {pol : ScrubPolicy}
    {enc : SpecsX86.FnEncoding Layout Pub Sec Out}
    {entryInv : X86.State → Prop} :
    (enc.withZeroScrub pol).TotalOnSecrets model envM codeLoaded entry_rip entryInv ↔
    enc.TotalOnSecrets model envM codeLoaded entry_rip entryInv :=
  Iff.rfl

private theorem heap_union_empty_right (h : SpecsX86.Heap) :
    h.union SpecsX86.Heap.empty = h := by
  cases h with
  | mk phys auth frag =>
    simp only [SpecsX86.Heap.union, SpecsX86.Heap.empty]
    congr 1
    · funext x; cases phys x <;> rfl
    · funext x; cases auth x <;> rfl
    · funext x k; cases frag x k <;> rfl

private theorem sepProp_elim_pure_middle {m : X86.Memory} {A P R : SpecsX86.SepProp} {φ : Prop}
    (h : m ⊨ A ∗ (P ∗ ⌜φ⌝) ∗ R) : (m ⊨ A ∗ P ∗ R) ∧ φ := by
  obtain ⟨hAll, ⟨hA, hPR, hdisj1, hunion1, hAok,
    ⟨hPφ, hR, hdisj2, hunion2, ⟨hP, hφh, _, hunion3, hPok, hφe, hφ⟩, hRok⟩⟩, hmatch⟩ := h
  subst hφe
  rw [heap_union_empty_right] at hunion3
  subst hPφ
  exact ⟨⟨hAll, ⟨hA, hPR, hdisj1, hunion1, hAok, ⟨hP, hR, hdisj2, hunion2, hPok, hRok⟩⟩, hmatch⟩, hφ⟩

/-- Concrete `ZeroScrubbed` under `ComputesCT` implies relational `ComputesCTNoResidue`. -/
theorem computesCT_withZeroScrub_implies_noResidue {Layout Pub : Type} {Sec Out : Pub → Type}
    {model : SpecsX86.LeakageModel} {envM : SpecsX86.EnvModel}
    {pol : ScrubPolicy} {codeLoaded : X86.Memory → Prop} {entry_rip : BitVec 64}
    {f : (p : Pub) → Sec p → Out p}
    {enc : SpecsX86.FnEncoding Layout Pub Sec Out}
    {abi : SpecsX86.AbiPolicy} {entryInv : X86.State → Prop}
    (h : ComputesCT model envM codeLoaded entry_rip f (enc.withZeroScrub pol) abi entryInv) :
    ComputesCTNoResidue model envM pol codeLoaded entry_rip f enc abi entryInv := by
  obtain ⟨htot, hsub⟩ := h
  refine ⟨htot, ?_⟩
  intro oracle horacle cenv envPub loc p hval
  obtain ⟨trace, exitEnv, exitStatus, hrun⟩ := hsub oracle horacle cenv envPub loc p hval
  refine ⟨trace, exitEnv, exitStatus, pol.zeroSnapshot, ?_⟩
  intro s R s0 hentry hpub hpre
  have hm := hrun s R s0 hentry hpub hpre
  exact hm.mono (fun sf tr ⟨hout, hst, hexit, htr⟩ => by
    rcases hout with ⟨hret, hcc, hmem⟩ | hpan | hex | hoom
    · have ⟨hmem', hscrub⟩ := sepProp_elim_pure_middle hmem
      have ⟨hmex, heenv⟩ := hexit hret
      exact ⟨Or.inl ⟨hret, hcc, hmem'⟩, hst,
        fun _ => ⟨hmex, heenv, pol.snapshot_eq_zeroSnapshot_of_zeroScrubbed hscrub⟩, htr⟩
    · refine ⟨Or.inr (Or.inl hpan), hst, ?_, htr⟩
      intro hret; have hrun' := hret.2.2; rw [hpan.1] at hrun'; cases hrun'
    · refine ⟨Or.inr (Or.inr (Or.inl hex)), hst, ?_, htr⟩
      intro hret; obtain ⟨_, hex', _⟩ := hex; have hrun' := hret.2.2; rw [hex'] at hrun'; cases hrun'
    · refine ⟨Or.inr (Or.inr (Or.inr hoom)), hst, ?_, htr⟩
      intro hret; have hrun' := hret.2.2; rw [hoom.1] at hrun'; cases hrun')

/-! ## 3. Stateful / Streaming Constant-Time Combinators (`StreamingSpec`, `StreamingCt`) -/

/-- Specification of a 3-stage stateful / streaming x86-64 cryptographic primitive (`init`, `update`,
    `finalize`, e.g., `SHAKE256` / `KECCAK1600_CTX` absorb/squeeze, `EVP_AEAD_CTX`, `HMAC_CTX`)
    sharing an opaque secret internal state `SecSt : PubSt → Type` whose public shape `PubSt`
    evolves strictly as a function of public inputs (`initPubOut`, `updPubOut`). -/
structure StreamingSpec where
  PubSt      : Type
  SecSt      : PubSt → Type
  InitLayout : Type
  UpdLayout  : Type
  FinLayout  : Type
  InitPub    : Type
  UpdPub     : PubSt → Type
  FinPub     : PubSt → Type
  InitSec    : InitPub → Type
  UpdSec     : (ps : PubSt) → UpdPub ps → Type
  FinOut     : (ps : PubSt) → FinPub ps → Type
  initPubOut : InitPub → PubSt
  updPubOut  : (ps : PubSt) → UpdPub ps → PubSt
  initFn     : (p : InitPub) → InitSec p → SecSt (initPubOut p)
  updFn      : (ps : PubSt) → SecSt ps → (p : UpdPub ps) → UpdSec ps p → SecSt (updPubOut ps p)
  finFn      : (ps : PubSt) → SecSt ps → (p : FinPub ps) → FinOut ps p
  initEnc    : SpecsX86.FnEncoding InitLayout InitPub InitSec (fun p => SecSt (initPubOut p))
  updEnc     : SpecsX86.FnEncoding UpdLayout (Sigma UpdPub)
                 (fun x => SecSt x.1 × UpdSec x.1 x.2)
                 (fun x => SecSt (updPubOut x.1 x.2))
  finEnc     : SpecsX86.FnEncoding FinLayout (Sigma FinPub)
                 (fun x => SecSt x.1)
                 (fun x => FinOut x.1 x.2)

/-- A public update schedule starting from public state `ps`. -/
inductive StreamingSpec.PubSchedule (S : StreamingSpec) : S.PubSt → S.PubSt → Type where
  | nil  {ps : S.PubSt} : StreamingSpec.PubSchedule S ps ps
  | cons {ps psFin : S.PubSt} (p : S.UpdPub ps)
      (rest : StreamingSpec.PubSchedule S (S.updPubOut ps p) psFin) :
      StreamingSpec.PubSchedule S ps psFin

/-- Secret chunk payloads matching a public update schedule `sched`. -/
inductive StreamingSpec.SecSchedule (S : StreamingSpec) :
    {ps psFin : S.PubSt} → S.PubSchedule ps psFin → Type where
  | nil {ps : S.PubSt} : StreamingSpec.SecSchedule S (@StreamingSpec.PubSchedule.nil S ps)
  | cons {ps psFin : S.PubSt} {p : S.UpdPub ps}
      {rest : S.PubSchedule (S.updPubOut ps p) psFin}
      (s : S.UpdSec ps p) (sRest : StreamingSpec.SecSchedule S rest) :
      StreamingSpec.SecSchedule S (.cons p rest)

/-- Pure fold of a streaming update schedule over secret state `st`. -/
@[expose] def StreamingSpec.evalUpdates (S : StreamingSpec) :
    {ps psFin : S.PubSt} → (sched : S.PubSchedule ps psFin) →
    S.SecSt ps → S.SecSchedule sched → S.SecSt psFin
  | _, _, .nil, st, .nil => st
  | ps, _, .cons p rest, st, .cons s sRest =>
      S.evalUpdates rest (S.updFn ps st p s) sRest

/-- End-to-end pure functional semantics of `init` followed by `sched` updates and `finalize`. -/
@[expose] def StreamingSpec.evalSequence (S : StreamingSpec) {psFin : S.PubSt}
    (pInit : S.InitPub) (sInit : S.InitSec pInit)
    (sched : S.PubSchedule (S.initPubOut pInit) psFin)
    (secChunks : S.SecSchedule sched)
    (pFin : S.FinPub psFin) : S.FinOut psFin pFin :=
  S.finFn psFin (S.evalUpdates sched (S.initFn pInit sInit) secChunks) pFin

/-- Bundle of strict constant-time proofs for all three stages (`init`, `update`, `finalize`) of a
    `StreamingSpec` at entry addresses `initRip`, `updRip`, `finRip`. -/
structure StreamingCt (S : StreamingSpec)
    (model : SpecsX86.LeakageModel) (envM : SpecsX86.EnvModel)
    (codeLoaded : X86.Memory → Prop)
    (initRip updRip finRip : BitVec 64)
    (abi : SpecsX86.AbiPolicy := .sysv)
    (entryInv : X86.State → Prop := WellFormedEntry) : Prop where
  initCt : ComputesCT model envM codeLoaded initRip S.initFn S.initEnc abi entryInv
  updCt  : ComputesCT model envM codeLoaded updRip
             (fun x sr => S.updFn x.1 sr.1 x.2 sr.2) S.updEnc abi entryInv
  finCt  : ComputesCT model envM codeLoaded finRip
             (fun x s => S.finFn x.1 s x.2) S.finEnc abi entryInv

end X86.Effects

end