/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Specs.Dsl.Ct
public import ProofLib.Arm64.Effects.SubroutineCt
public import ProofLib.Arm64.Effects.SubroutineCtDeclass

/-!
# Extended Constant-Time Bridges: Secret Randomness, `NoResidue`, & Streaming CT (`ProofLib.Effects.SubroutineCtExt`)

- **Layer / Role**: Opt-in untrusted verification infrastructure (`ProofLib:Effects`, `Role::Proof`, `0 TCB`).
- **Purpose**: Compositional proof bridges and combinators for the three extensions to `Specs.Dsl.Ct`:
  1. **Secret-randomness tapes (`EnvModel.withRandTape`, `ComputesCTRand`, `ComputesCTDeclassRand`):**
     `getrandomBytesDrawn` algebra, `ModelStepReaches.lift_withRandTape`,
     `DeclassReaches.lift_withRandTape`, and `computesCTRand_of_noGetrandom`.
  2. **Opt-in register & stack scrubbing (`ScrubPolicy`, `ZeroScrubbed`, `ComputesCTNoResidue`):**
     `ScrubPolicy.zeroSnapshot`, `ScrubPolicy.snapshot_eq_zeroSnapshot_of_zeroScrubbed`,
     `totalOnSecrets_withZeroScrub`, and `computesCT_withZeroScrub_implies_noResidue`.
  3. **Stateful / streaming CT (`StreamingSpec`, `StreamingCt`):**
     bundles per-stage `ComputesCT` proofs for `init`, `update`, and `finalize` over an opaque
     secret state representation `SecSt : PubSt → Type` with `PubSchedule` / `SecSchedule` /
     `evalUpdates` / `evalSequence`, and extracts secret-independent per-call trace witnesses
     across arbitrary `update` schedules (`StreamingSpec.UpdCallPlan.TracesMatch`,
     `StreamingCt.updateSchedule_traces`).
-/

set_option autoImplicit false

public section

namespace AtomSep.Effects

open Arm64 Arm64.Process Specs.Dsl
open scoped Specs.Dsl

/-! ## 1. Secret Randomness Tapes (`EnvModel.withRandTape`, `ComputesCTRand`, `ComputesCTDeclassRand`) -/

/-- `getrandomBytesDrawn` of the empty trace is `0`. -/
@[simp] theorem getrandomBytesDrawn_nil : getrandomBytesDrawn [] = 0 := rfl

private def getrandomStep (acc : Nat) (e : Effect) : Nat :=
  match e with
  | .syscall (.getrandom _ _ ret) => if ret.msb then acc else acc + ret.toNat
  | _ => acc

private theorem getrandomBytesDrawn_foldl_shift (tr : List Effect) (acc : Nat) :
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
theorem getrandomBytesDrawn_append (tr₁ tr₂ : List Effect) :
    getrandomBytesDrawn (tr₁ ++ tr₂) = getrandomBytesDrawn tr₁ + getrandomBytesDrawn tr₂ := by
  change (tr₁ ++ tr₂).foldl getrandomStep 0 =
    tr₁.foldl getrandomStep 0 + tr₂.foldl getrandomStep 0
  rw [List.foldl_append]
  exact getrandomBytesDrawn_foldl_shift tr₂ _

/-- `getrandomBytesDrawn` for a single non-`getrandom` effect is `0`. -/
theorem getrandomBytesDrawn_singleton_nonGetrandom {e : Effect}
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
    visited running state executes `SYS_getrandom` (so `withRandTape` adds no new constraint). -/
theorem ModelStepReaches.lift_withRandTape {model : LeakageModel} {envM : EnvModel}
    {oracle : envM.Oracle} {done : State → List Effect → Prop}
    {s : State} {tr : List Effect} (tape : List (BitVec 8))
    (hnoRand : ∀ s', s'.status = .Running → isGetrandomSvc envM.prog s' = true → False)
    (h : ModelStepReaches model envM oracle done s tr) :
    ModelStepReaches model (envM.withRandTape tape) oracle done s tr := by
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

private theorem byteLoc_writeAt?_status {addrState s s' : State} {loc : ByteLoc}
    {bs : List (BitVec 8)} (h : loc.writeAt? addrState s bs = some s') :
    s'.status = s.status := by
  cases loc with
  | gpr idx =>
    simp only [ByteLoc.writeAt?] at h
    split at h <;> cases h; rfl
  | vreg idx =>
    simp only [ByteLoc.writeAt?] at h
    split at h <;> cases h; rfl
  | memReg base off =>
    simp only [ByteLoc.writeAt?] at h
    split at h <;> cases h; rfl

private theorem spliceCopies?_status {s sCut : State} {copies : List SliceCopy}
    {bs : List (BitVec 8)} (h : spliceCopies? s copies bs = some sCut) :
    sCut.status = s.status := by
  unfold spliceCopies? at h
  split at h
  · cases h
  · have hfold : ∀ (cs : List SliceCopy) (acc out : State),
        cs.foldlM (fun acc c =>
          if 0 < c.len && c.srcOff + c.len ≤ bs.length then
            c.loc.writeAt? s acc ((bs.drop c.srcOff).take c.len)
          else none) acc = some out →
        out.status = acc.status := by
      intro cs
      induction cs with
      | nil => intro acc out h'; cases h'; rfl
      | cons c rest ih =>
        intro acc out h'
        rw [List.foldlM_cons] at h'
        obtain ⟨mid, hstep, hrest⟩ := Option.bind_eq_some_iff.mp h'
        have hmid : mid.status = acc.status := by
          split at hstep
          · exact byteLoc_writeAt?_status hstep
          · cases hstep
        exact (ih mid out hrest).trans hmid
    exact hfold copies s sCut h

/-- Lift a `DeclassReaches` derivation under `envM` into `envM.withRandTape tape` whenever no
    running state executes `SYS_getrandom`. -/
theorem DeclassReaches.lift_withRandTape {model : LeakageModel} {envM : EnvModel}
    {oracle : envM.Oracle} {sites : CutMap} {splice : Bool}
    {done : State → List Effect → Prop} {leaks : List Declass}
    {s : State} {tr : List Effect} (tape : List (BitVec 8))
    (hnoRand : ∀ s', s'.status = .Running → isGetrandomSvc envM.prog s' = true → False)
    (h : DeclassReaches model envM oracle sites splice done leaks s tr) :
    DeclassReaches model (envM.withRandTape tape) oracle sites splice done leaks s tr := by
  induction h with
  | here hd => exact .here hd
  | @stepNormal _ sCur _ hrun hnoCut hprog _ ih =>
    have hnot : isGetrandomSvc envM.prog sCur = false := by
      cases hg : isGetrandomSvc envM.prog sCur with
      | false => rfl
      | true => exact absurd hg (fun h => hnoRand sCur hrun h)
    refine .stepNormal hrun hnoCut ?_ ?_
    · obtain ⟨s', hs'⟩ := hprog
      exact ⟨s', hs', fun hg => by rw [hnot] at hg; cases hg⟩
    · intro s' ⟨hs', _⟩
      exact ih s' hs'
  | @stepValue _ _ sCur sCut _ _ hrun hcut hact hprog _ ih =>
    have hcutRun : sCut.status = ExecStatus.Running := by
      cases splice with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hact
        rw [hact.2]; exact hrun
      | true =>
        simp only [↓reduceIte] at hact
        exact (spliceCopies?_status hact).trans hrun
    refine .stepValue hrun hcut hact ?_ ?_
    · obtain ⟨s', hs'⟩ := hprog
      exact ⟨s', hs', fun hg => absurd hg (fun h => hnoRand sCut hcutRun h)⟩
    · intro s' ⟨hs', _⟩
      exact ih s' hs'
  | stepBranch hrun hcut hfetch hbr hchk _ ih =>
    exact .stepBranch hrun hcut hfetch hbr hchk ih

/-- Lift a strict CT `ComputesCT` theorem that never executes `SYS_getrandom` into
    `ComputesCTRand` for any non-empty secret randomness family `Rand`. -/
theorem computesCTRand_of_noGetrandom {Layout Pub : Type} {Sec Rand Out : Pub → Type}
    {model : LeakageModel} {envM : EnvModel}
    {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {randBytes : (p : Pub) → Rand p → List (BitVec 8)}
    {f : (p : Pub) → Sec p → Out p}
    {enc : FnEncoding Layout Pub Sec Out}
    {abi : AbiPolicy} {entryInv : State → Prop}
    (hne : ∀ p : Pub, Nonempty (Rand p))
    (hnoRand : ∀ s', s'.status = .Running → isGetrandomSvc envM.prog s' = true → False)
    (hct : ComputesCT model envM codeLoaded entry_pc f enc abi entryInv) :
    ComputesCTRand model envM codeLoaded entry_pc randBytes (fun p s _ => f p s) enc abi entryInv := by
  obtain ⟨htot, hsub⟩ := hct
  refine ⟨hne, htot, ?_⟩
  intro oracle horacle cenv envPub loc p hval
  obtain ⟨trace, exitEnv, exitStatus, hrun⟩ := hsub oracle horacle cenv envPub loc p hval
  refine ⟨trace, exitEnv, exitStatus, ?_⟩
  intro s r R s0 hentry hpub hpre
  exact ModelStepReaches.lift_withRandTape (randBytes p r) hnoRand
    (hrun s R s0 hentry hpub hpre)

/-! ## 2. Opt-in Register & Stack Scrubbing (`ScrubPolicy`, `ZeroScrubbed`, `ComputesCTNoResidue`) -/

/-- Canonical all-zero `ResidueSnapshot` for policy `pol`, calling convention `abi`, and
    public entry link register `lr` (`X30`, preserved across normal return). -/
@[expose] def _root_.Specs.Dsl.ScrubPolicy.zeroSnapshot (pol : ScrubPolicy) (abi : AbiPolicy)
    (lr : BitVec 64 := 0#64) : ResidueSnapshot where
  gprs       := (callerSavedGprs abi).map fun _ => 0#64
  lr         := lr
  vregs      := (List.range 32).map fun _ => 0#128
  fpcr       := 0#32
  fpsr       := 0#32
  zHigh      := (List.range 32).map fun _ => 0#1920
  pregs      := (List.range 16).map fun _ => 0#256
  ffr        := 0#256
  flags      := if pol.scrubFlags then some PState.zero else none
  stackBytes := if pol.stackBytes > 0 then List.replicate pol.stackBytes 0#8 else []

private theorem reg_beq_refl (r : Reg) : (r == r) = true := by
  cases r with
  | gpr idx =>
    have h : ∀ i : BitVec 5, (Reg.gpr i == Reg.gpr i) = true := by decide
    exact h idx
  | sp => rfl
  | xzr => rfl

private theorem contains_of_mem_reg {r : Reg} {l : List Reg} (h : r ∈ l) :
    l.contains r = true := by
  induction l with
  | nil => cases h
  | cons a rest ih =>
    simp only [List.contains, List.elem_cons]
    rcases List.mem_cons.mp h with rfl | hrest
    · simp [reg_beq_refl]
    · cases (r == a) <;> simp [ih hrest]

/-- Concrete `ZeroScrubbed` implies `pol.snapshot abi s0 sf = pol.zeroSnapshot abi (s0.readReg64 Reg.lr)`,
    making the post-return residue completely independent of `Sec p`. -/
theorem _root_.Specs.Dsl.ScrubPolicy.snapshot_eq_zeroSnapshot_of_zeroScrubbed
    {pol : ScrubPolicy} {abi : AbiPolicy} {s0 sf : State}
    (h : pol.ZeroScrubbed abi s0 sf) :
    pol.snapshot abi s0 sf = pol.zeroSnapshot abi (s0.readReg64 Reg.lr) := by
  obtain ⟨hgprs, hlr, hvregs, hfpcr, hfpsr, hzHigh, hpregs, hffr, hflags, hstack⟩ := h
  unfold ScrubPolicy.snapshot ScrubPolicy.zeroSnapshot
  congr 1
  · apply List.map_congr_left
    intro r hr
    by_cases hret : pol.retGprs.contains r = true
    · simp [hret]
    · have hnot : r ∉ pol.retGprs := fun hmem => hret (contains_of_mem_reg hmem)
      simp [hret, hgprs r hr hnot]
  · apply List.map_congr_left
    intro i hi
    have hlt : i < 32 := List.mem_range.mp hi
    by_cases hret : BitVec.ofNat 5 i ∈ pol.retVRegs
    · simp [hret]
    · have hv := hvregs i hlt hret
      by_cases hcs : 8 ≤ i ∧ i ≤ 15
      · simp [hcs] at hv; simp [hret, hcs, hv]
      · simp [hcs] at hv; simp [hret, hcs, hv]
  · apply List.map_congr_left
    intro i hi
    have hlt : i < 32 := List.mem_range.mp hi
    by_cases hret : BitVec.ofNat 5 i ∈ pol.retVRegs
    · simp [hret]
    · simp [hret, hzHigh i hlt hret]
  · apply List.map_congr_left
    intro i hi
    have hlt : i < 16 := List.mem_range.mp hi
    exact hpregs i hlt
  · cases hsf : pol.scrubFlags with
    | false => simp
    | true => simp [hflags hsf]
  · by_cases hst : pol.stackBytes > 0
    · simp [hst, hstack hst]
    · simp [hst]

/-- `FnEncoding.withZeroScrub` preserves `TotalOnSecrets` identically because it leaves
    `validLayout` and `pre` unchanged. -/
theorem totalOnSecrets_withZeroScrub {Layout Pub : Type} {Sec Out : Pub → Type}
    {model : LeakageModel} {envM : EnvModel}
    {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {pol : ScrubPolicy} {abi : AbiPolicy}
    {enc : FnEncoding Layout Pub Sec Out}
    {entryInv : State → Prop} :
    (enc.withZeroScrub pol abi).TotalOnSecrets model envM codeLoaded entry_pc entryInv ↔
    enc.TotalOnSecrets model envM codeLoaded entry_pc entryInv :=
  Iff.rfl

private theorem heap_union_empty_right (h : Specs.Dsl.Heap) :
    h.union Specs.Dsl.Heap.empty = h := by
  cases h with
  | mk phys auth frag =>
    simp only [Specs.Dsl.Heap.union, Specs.Dsl.Heap.empty]
    congr 1
    · funext x; cases phys x <;> rfl
    · funext x; cases auth x <;> rfl
    · funext x k; cases frag x k <;> rfl

private theorem sepProp_elim_pure_right {m : Memory} {P R : Specs.Dsl.SepProp} {φ : Prop}
    (h : m ⊨ (P ∗ ⌜φ⌝) ∗ R) : (m ⊨ P ∗ R) ∧ φ := by
  obtain ⟨hAll, ⟨hPφ, hR, hdisj1, hunion1, ⟨hP, hφh, _, hunion2, hPok, hφe, hφ⟩, hRok⟩, hmatch⟩ := h
  subst hφe
  rw [heap_union_empty_right] at hunion2
  subst hPφ
  exact ⟨⟨hAll, ⟨hP, hR, hdisj1, hunion1, hPok, hRok⟩, hmatch⟩, hφ⟩

private theorem modelStepReaches_mono {model : LeakageModel} {envM : EnvModel}
    {oracle : envM.Oracle} {d₁ d₂ : State → List Effect → Prop}
    {s : State} {tr : List Effect}
    (himp : ∀ sf tr', d₁ sf tr' → d₂ sf tr')
    (h : ModelStepReaches model envM oracle d₁ s tr) :
    ModelStepReaches model envM oracle d₂ s tr := by
  induction h with
  | here hd => exact .here (himp _ _ hd)
  | step hrun hprog _ ih => exact .step hrun hprog ih

/-- Concrete `ZeroScrubbed` under `ComputesCT` implies relational `ComputesCTNoResidue`. -/
theorem computesCT_withZeroScrub_implies_noResidue {Layout Pub : Type} {Sec Out : Pub → Type}
    {model : LeakageModel} {envM : EnvModel}
    {pol : ScrubPolicy} {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {f : (p : Pub) → Sec p → Out p}
    {enc : FnEncoding Layout Pub Sec Out}
    {abi : AbiPolicy} {entryInv : State → Prop}
    (h : ComputesCT model envM codeLoaded entry_pc f (enc.withZeroScrub pol abi) abi entryInv) :
    ComputesCTNoResidue model envM pol codeLoaded entry_pc f enc abi entryInv := by
  obtain ⟨htot, hsub⟩ := h
  refine ⟨htot, ?_⟩
  intro oracle horacle cenv envPub loc p hval
  obtain ⟨trace, exitEnv, exitStatus, hrun⟩ := hsub oracle horacle cenv envPub loc p hval
  refine ⟨trace, exitEnv, exitStatus, pol.zeroSnapshot abi cenv.lr, ?_⟩
  intro s R s0 hentry hpub hpre
  have hlr : s0.readReg64 Reg.lr = cenv.lr := congrArg CallEnv.lr hentry.2.1
  have hm := hrun s R s0 hentry hpub hpre
  exact modelStepReaches_mono (fun sf tr ⟨hout, hst, hexit, htr⟩ => by
    rcases hout with ⟨hret, hcc, hmem⟩ | hpan | hex | hoom
    · have ⟨hmem', hscrub⟩ := sepProp_elim_pure_right hmem
      have ⟨hmex, heenv⟩ := hexit hret
      refine ⟨Or.inl ⟨hret, hcc, hmem'⟩, hst, fun _ => ⟨hmex, heenv, ?_⟩, htr⟩
      rw [pol.snapshot_eq_zeroSnapshot_of_zeroScrubbed hscrub, hlr]
    · refine ⟨Or.inr (Or.inl hpan), hst, ?_, htr⟩
      intro hret; have hrun' := hret.2.2; rw [hpan.1] at hrun'; cases hrun'
    · refine ⟨Or.inr (Or.inr (Or.inl hex)), hst, ?_, htr⟩
      intro hret; obtain ⟨_, hex', _⟩ := hex; have hrun' := hret.2.2; rw [hex'] at hrun'; cases hrun'
    · refine ⟨Or.inr (Or.inr (Or.inr hoom)), hst, ?_, htr⟩
      intro hret; have hrun' := hret.2.2; rw [hoom.1] at hrun'; cases hrun') hm

/-! ## 3. Stateful / Streaming Constant-Time Combinators (`StreamingSpec`, `StreamingCt`) -/

/-- Specification of a 3-stage stateful / streaming cryptographic primitive (`init`, `update`,
    `finalize`, e.g., `SHAKE256` / `KECCAK1600_CTX` absorb/squeeze, `EVP_AEAD_CTX`, `HMAC_CTX`)
    sharing an opaque secret internal state `SecSt : PubSt → Type` whose public shape `PubSt`
    evolves strictly as a function of public inputs (`initPubOut`, `updPubOut`). -/
structure StreamingSpec where
  /-- Public state shape (e.g., absorbed rate offset, mode flag, domain separator). -/
  PubSt      : Type
  /-- Secret internal state indexed by public state shape. -/
  SecSt      : PubSt → Type
  /-- Public layout types for `init`, `update`, and `finalize`. -/
  InitLayout : Type
  UpdLayout  : Type
  FinLayout  : Type
  /-- Public input types for `init`, `update`, and `finalize`. -/
  InitPub    : Type
  UpdPub     : PubSt → Type
  FinPub     : PubSt → Type
  /-- Secret input types for `init` and `update`, and output type for `finalize`. -/
  InitSec    : InitPub → Type
  UpdSec     : (ps : PubSt) → UpdPub ps → Type
  FinOut     : (ps : PubSt) → FinPub ps → Type
  /-- Pure public state transitions (independent of all secrets). -/
  initPubOut : InitPub → PubSt
  updPubOut  : (ps : PubSt) → UpdPub ps → PubSt
  /-- Pure secret state transitions and finalization. -/
  initFn     : (p : InitPub) → InitSec p → SecSt (initPubOut p)
  updFn      : (ps : PubSt) → SecSt ps → (p : UpdPub ps) → UpdSec ps p → SecSt (updPubOut ps p)
  finFn      : (ps : PubSt) → SecSt ps → (p : FinPub ps) → FinOut ps p
  /-- Machine encodings for each stage (linking the opaque context struct via separation logic). -/
  initEnc    : FnEncoding InitLayout InitPub InitSec (fun p => SecSt (initPubOut p))
  updEnc     : FnEncoding UpdLayout (Sigma UpdPub)
                 (fun x => SecSt x.1 × UpdSec x.1 x.2)
                 (fun x => SecSt (updPubOut x.1 x.2))
  finEnc     : FnEncoding FinLayout (Sigma FinPub)
                 (fun x => SecSt x.1)
                 (fun x => FinOut x.1 x.2)

/-- A public update schedule starting from public state `ps`: a dependent list of public chunk
    parameters (e.g., chunk lengths) that statically determines the final public state. -/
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
    `StreamingSpec` at entry addresses `initPc`, `updPc`, `finPc`. -/
structure StreamingCt (S : StreamingSpec)
    (model : LeakageModel) (envM : EnvModel)
    (codeLoaded : Memory → Prop)
    (initPc updPc finPc : BitVec 64)
    (abi : AbiPolicy := .sysvPreserveTpidr)
    (entryInv : State → Prop := WellFormedEntry) : Prop where
  initCt : ComputesCT model envM codeLoaded initPc S.initFn S.initEnc abi entryInv
  updCt  : ComputesCT model envM codeLoaded updPc
             (fun x sr => S.updFn x.1 sr.1 x.2 sr.2) S.updEnc abi entryInv
  finCt  : ComputesCT model envM codeLoaded finPc
             (fun x s => S.finFn x.1 s x.2) S.finEnc abi entryInv

/-- Public per-stage call parameters for a sequence of `update` calls matching `sched`. -/
inductive StreamingSpec.UpdCallPlan (S : StreamingSpec) (envM : EnvModel) :
    {ps psFin : S.PubSt} → S.PubSchedule ps psFin → Type where
  | nil  {ps : S.PubSt} : StreamingSpec.UpdCallPlan S envM .nil
  | cons {ps psFin : S.PubSt} {p : S.UpdPub ps}
      {rest : S.PubSchedule (S.updPubOut ps p) psFin}
      (cenv : CallEnv) (envPub : envM.PubState) (loc : S.UpdLayout)
      (hval : S.updEnc.validLayout cenv.sp loc ⟨ps, p⟩)
      (restPlan : StreamingSpec.UpdCallPlan S envM rest) :
      StreamingSpec.UpdCallPlan S envM (.cons p rest)

/-- Number of `update` calls in a public streaming schedule. -/
@[expose] def StreamingSpec.PubSchedule.length {S : StreamingSpec} :
    {ps psFin : S.PubSt} → S.PubSchedule ps psFin → Nat
  | _, _, .nil => 0
  | _, _, .cons _ rest => 1 + rest.length

/-- Per-stage secret-independent trace matching for a streaming `update` call plan:
    each trace `tr` in `traces` is the unique projected CT trace realized by `ModelStepReaches`
    (with its `SubroutineOutcomeWith`, `exitEnv`, and `exitStatus`) for the corresponding `update`
    call in `plan`, independent of the secret state and secret input chunk. -/
def StreamingSpec.UpdCallPlan.TracesMatch {S : StreamingSpec}
    (model : LeakageModel) (envM : EnvModel) (oracle : envM.Oracle)
    (codeLoaded : Memory → Prop) (updPc : BitVec 64)
    (abi : AbiPolicy) (entryInv : State → Prop) :
    {ps psFin : S.PubSt} → {sched : S.PubSchedule ps psFin} →
    S.UpdCallPlan envM sched → List (List Effect) → Prop
  | _, _, .nil, .nil, traces => traces = []
  | ps, _, .cons p _, .cons cenv envPub loc _ restPlan, traces =>
      ∃ tr trs, traces = tr :: trs ∧
        (∃ (exitEnv : ExitEnv) (exitStatus : ExecStatus),
          ∀ (sr : S.SecSt ps × S.UpdSec ps p) (R : Specs.Dsl.SepProp) (s0 : State),
            CtEntryOk model codeLoaded updPc entryInv cenv s0 →
            envM.pubState s0 = envPub →
            (s0.mem ⊨ (S.updEnc.toSpec (fun x sr => S.updFn x.1 sr.1 x.2 sr.2)).pre
              (loc, ⟨⟨ps, p⟩, sr⟩) s0 ∗ R) →
            ModelStepReaches model envM oracle
              (fun sf trRun =>
                SubroutineOutcomeWith abi
                  (S.updEnc.toSpec (fun x sr => S.updFn x.1 sr.1 x.2 sr.2))
                  (loc, ⟨⟨ps, p⟩, sr⟩) R s0 sf ∧
                sf.status = exitStatus ∧
                (Returned s0 sf → model.Exit s0 sf ∧ ExitEnv.ofState sf = exitEnv) ∧
                ctTrace? trRun = some tr)
              s0 []) ∧
        restPlan.TracesMatch model envM oracle codeLoaded updPc abi entryInv trs

/-- For any public streaming update schedule and valid public call plan, `StreamingCt` yields a
    single secret-independent list of per-call traces (one per `update` in `sched`) of length
    `sched.length`, each backed by the corresponding `ModelStepReaches` CT witness. -/
theorem StreamingCt.updateSchedule_traces {S : StreamingSpec}
    {model : LeakageModel} {envM : EnvModel} {codeLoaded : Memory → Prop}
    {initPc updPc finPc : BitVec 64} {abi : AbiPolicy} {entryInv : State → Prop}
    (hct : StreamingCt S model envM codeLoaded initPc updPc finPc abi entryInv)
    {oracle : envM.Oracle} (horacle : envM.Valid oracle)
    {ps psFin : S.PubSt} {sched : S.PubSchedule ps psFin}
    (plan : S.UpdCallPlan envM sched) :
    ∃ (traces : List (List Effect)),
      traces.length = sched.length ∧
      plan.TracesMatch model envM oracle codeLoaded updPc abi entryInv traces := by
  induction plan with
  | nil => exact ⟨[], rfl, rfl⟩
  | @cons ps psFin p rest cenv envPub loc hval restPlan ih =>
    obtain ⟨tr, exitEnv, exitStatus, hstep⟩ :=
      hct.updCt.2 oracle horacle cenv envPub loc ⟨ps, p⟩ hval
    obtain ⟨trs, hlen, hmatch⟩ := ih
    exact ⟨tr :: trs, by simp [StreamingSpec.PubSchedule.length, hlen]; omega,
      tr, trs, rfl, ⟨exitEnv, exitStatus, hstep⟩, hmatch⟩

end AtomSep.Effects

end