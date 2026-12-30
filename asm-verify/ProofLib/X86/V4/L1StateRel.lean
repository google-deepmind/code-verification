/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.L1.StateRel
public import ProofLib.X86.V4.Arch
public import ProofLib.X86.Logic.Hoare

/-!
# ProofLib V4 x86-64 L0 → L1 State Relation & Simulation Combinators (`ProofLib.X86.V4.L1StateRel`)

- **Layer / Role**: Untrusted x86-64 V4 L0 → L1 bridge (`prooflib-x86`, `Role::Proof`, zero `Arm64`
  and zero `prooflib-arm64` imports).
- **Purpose**: Connects machine-level `X86.Reaches` (`ProofLib.X86.Logic.Hoare`) directly to V4
  weakest preconditions (`wpOps`, `wpTerm`, `wpFn`) under `x86V4ArchWith` / `x86V4Arch` for both
  `LeakModel.erased` and `LeakModel.traced`:
  1. `X86LocMap`, `X86LocState`, `x86LocEnv`, `x86EnvAgrees` relating real `X86Regs` to `Val`;
  2. `x86EnvMatch` and `x86StateRel` linking `regsOwn rb ∗ memFrame ∗ F` and `ditInv lm` to V4 WP;
  3. Compositional L0 → L1 simulation judgments `X86L1StepSimG` / `X86L1StepSim`, combinators
     (`l1Step_nil`, `l1Step_cons`, `l1Step_frame`, `l1Step_kill`, `l1Step_undef`, `l1Step_assert`,
     `l1Step_erased_zero_overhead`, `l1Step_traced_dit_pers`, `reaches_lift_*`), and `wpTerm`/`wpFn`;
  4. System V AMD64 ABI `CallConv` framing helpers tied to `x86CallConvTable`.
-/

set_option autoImplicit false

public section

namespace ProofLib.X86.V4

open ProofLib.V4
open _root_.X86 (X86Regs)
open AtomSep
open AtomSep.IPM
open scoped X86.SepNotation

/-! ## 1. Architectural Location Environment & State Mapping -/

/-- Bijective natural index for `X86Flag` (kernel-reducible across modules). -/
@[expose] def x86FlagIdx : X86Flag → Nat
  | .cf => 0 | .pf => 1 | .af => 2 | .zf => 3 | .sf => 4 | .of => 5 | .df => 6

/-- Bijective natural index for `X86Loc` (kernel-reducible across modules). -/
@[expose] def x86LocIdx : X86Loc → Nat
  | .gpr r => r.toNat
  | .xmm x => 16 + x.toNat
  | .flag f => 32 + x86FlagIdx f
  | .ymmHi x => 39 + x.toNat

theorem x86LocIdx_inj {a b : X86Loc} (h : x86LocIdx a = x86LocIdx b) : a = b := by
  have hr : ∀ r : X86.Reg64, r.toNat < 16 := fun r => by cases r <;> decide
  have hx : ∀ x : X86.XmmReg, x.toNat < 16 := fun x => by cases x <;> decide
  have hf : ∀ f : X86Flag, x86FlagIdx f < 7 := fun f => by cases f <;> decide
  cases a <;> cases b
  · rename_i r1 r2; cases r1 <;> cases r2 <;> simp_all [x86LocIdx, X86.Reg64.toNat]
  · rename_i r x; have := hr r; have := hx x; simp [x86LocIdx] at h; omega
  · rename_i r f; have := hr r; have := hf f; simp [x86LocIdx] at h; omega
  · rename_i r x; have := hr r; have := hx x; simp [x86LocIdx] at h; omega
  · rename_i x r; have := hr r; have := hx x; simp [x86LocIdx] at h; omega
  · rename_i x1 x2; cases x1 <;> cases x2 <;> simp_all [x86LocIdx, X86.XmmReg.toNat]
  · rename_i x f; have := hx x; have := hf f; simp [x86LocIdx] at h; omega
  · rename_i x1 x2; have := hx x1; have := hx x2; simp [x86LocIdx] at h; omega
  · rename_i f r; have := hr r; have := hf f; simp [x86LocIdx] at h; omega
  · rename_i f x; have := hx x; have := hf f; simp [x86LocIdx] at h; omega
  · rename_i f1 f2; cases f1 <;> cases f2 <;> simp_all [x86LocIdx, x86FlagIdx]
  · rename_i f x; have := hf f; have := hx x; simp [x86LocIdx] at h; omega
  · rename_i x r; have := hx x; have := hr r; simp [x86LocIdx] at h; omega
  · rename_i x1 x2; have := hx x1; have := hx x2; simp [x86LocIdx] at h; omega
  · rename_i x f; have := hx x; have := hf f; simp [x86LocIdx] at h; omega
  · rename_i x1 x2; cases x1 <;> cases x2 <;> simp_all [x86LocIdx, X86.XmmReg.toNat]

/-- Exposed kernel-reducible `DecidableEq X86Loc` (avoids non-exposed `deriving DecidableEq`
    across `module` boundaries). -/
@[expose] def x86LocDecEq (a b : X86Loc) : Decidable (a = b) :=
  if h : x86LocIdx a = x86LocIdx b then isTrue (x86LocIdx_inj h)
  else isFalse fun heq => h (congrArg x86LocIdx heq)

abbrev X86LocMap := X86Loc → Option VarId

@[expose] def x86LocValTy : X86Loc → Ty
  | .gpr _ => .int .w64 | .xmm _ => .v128 | .flag _ => .bool | .ymmHi _ => .v128

/-- Project one architectural location from a concrete `X86Regs` bank into a V4 `Val`. -/
@[expose] def x86LocEnv (rb : X86Regs) : X86Loc → Val
  | .gpr r => .int .w64 (rb.readReg64 r) | .xmm x => .v128 (rb.readXmm x)
  | .flag .cf => .bool rb.rflags.cf | .flag .pf => .bool rb.rflags.pf
  | .flag .af => .bool rb.rflags.af | .flag .zf => .bool rb.rflags.zf
  | .flag .sf => .bool rb.rflags.sf | .flag .of => .bool rb.rflags.of
  | .flag .df => .bool rb.rflags.df
  | .ymmHi x => .v128 (rb.readYmmHi x)

theorem x86LocEnv_ty (rb : X86Regs) (l : X86Loc) : (x86LocEnv rb l).ty = x86LocValTy l := by
  cases l with | gpr _ => rfl | xmm _ => rfl | flag f => cases f <;> rfl | ymmHi _ => rfl

/-- Bundled L1 tracking state pairing `locMap`, SSA stack `env`, and `X86Regs`. -/
structure X86LocState where
  locMap : X86LocMap
  env : List Val
  rb : X86Regs

/-- Agreement between a location map, functional valuation `VarId → Val`, and `X86Regs`. -/
@[expose] def x86EnvAgreesFn (locMap : X86LocMap) (env : VarId → Val) (rb : X86Regs) : Prop :=
  ∀ l v, locMap l = some v → env v = x86LocEnv rb l

/-- Agreement between a location map, De Bruijn SSA stack `env`, and `X86Regs`. -/
@[expose] def x86EnvAgrees (locMap : X86LocMap) (env : List Val) (rb : X86Regs) : Prop :=
  x86EnvAgreesFn locMap (envGet env) rb

theorem x86LocEnv_ofState (s : X86.State) (l : X86Loc) :
    x86LocEnv (X86Regs.ofState s) l = x86ReadLoc s l := by
  cases l with
  | gpr _ => rfl
  | xmm _ => rfl
  | flag f => cases f <;> rfl
  | ymmHi _ => rfl

/-- Adapter converting an association-list `ProofLib.V4.L1.LocMap X86Loc` into a functional `X86LocMap`. -/
@[expose] def x86LocMapOf (m : ProofLib.V4.L1.LocMap X86Loc) : X86LocMap :=
  fun l => @ProofLib.V4.L1.LocMap.lookup X86Loc x86LocDecEq m l

/-- `x86EnvAgrees` over `x86LocMapOf m` is equivalent to generic `ProofLib.V4.L1.LocMap.EnvMatches`. -/
theorem x86EnvAgrees_iff_envMatches (m : ProofLib.V4.L1.LocMap X86Loc) (env : List Val) (s : X86.State) :
    x86EnvAgrees (x86LocMapOf m) env (X86Regs.ofState s) ↔
      @ProofLib.V4.L1.LocMap.EnvMatches X86.State X86Loc x86LocDecEq x86ReadLoc m env s := by
  constructor
  · intro h l v hl
    rw [← x86LocEnv_ofState]
    exact (h l v hl).symm
  · intro h l v hl
    rw [x86LocEnv_ofState]
    exact (h l v hl).symm

@[expose] def shiftLocMap (k : Nat) (locMap : X86LocMap) : X86LocMap := fun l => (locMap l).map (· + k)
@[expose] def setLocMap (locMap : X86LocMap) (l : X86Loc) (v : VarId) : X86LocMap := fun l' => if l' = l then some v else locMap l'
@[expose] def setLocsMap (locMap : X86LocMap) (us : List (X86Loc × VarId)) : X86LocMap := us.foldl (fun m p => setLocMap m p.1 p.2) locMap
@[expose] def killLocMap (locMap : X86LocMap) (l : X86Loc) : X86LocMap := fun l' => if l' = l then none else locMap l'
@[expose] def killLocsMap (locMap : X86LocMap) (ls : List X86Loc) : X86LocMap := fun l' => if ls.any (· == l') then none else locMap l'
@[expose] def pushBindLoc (locMap : X86LocMap) (l : X86Loc) : X86LocMap := setLocMap (shiftLocMap 1 locMap) l 0

theorem envGet_cons_succ (x : Val) (env : List Val) (v : VarId) : envGet (x :: env) (v + 1) = envGet env v := rfl

theorem envGet_append_shift (xs env : List Val) (v : VarId) : envGet (xs ++ env) (v + xs.length) = envGet env v := by
  induction xs with
  | nil => simp [envGet]
  | cons _ ys ih => simp only [List.cons_append, List.length_cons, ← Nat.add_assoc]; exact ih

theorem x86EnvAgrees_lookup {locMap : X86LocMap} {env : List Val} {rb : X86Regs}
    (h : x86EnvAgrees locMap env rb) {l : X86Loc} {v : VarId} (hl : locMap l = some v) : envGet env v = x86LocEnv rb l := h l v hl
theorem x86EnvAgrees_lookup_gpr {locMap : X86LocMap} {env : List Val} {rb : X86Regs}
    (h : x86EnvAgrees locMap env rb) {r : X86.Reg64} {v : VarId} (hl : locMap (.gpr r) = some v) : envGet env v = .int .w64 (rb.readReg64 r) := h (.gpr r) v hl
theorem x86EnvAgrees_lookup_xmm {locMap : X86LocMap} {env : List Val} {rb : X86Regs}
    (h : x86EnvAgrees locMap env rb) {x : X86.XmmReg} {v : VarId} (hl : locMap (.xmm x) = some v) : envGet env v = .v128 (rb.readXmm x) := h (.xmm x) v hl
theorem x86EnvAgrees_lookup_ymmHi {locMap : X86LocMap} {env : List Val} {rb : X86Regs}
    (h : x86EnvAgrees locMap env rb) {x : X86.XmmReg} {v : VarId} (hl : locMap (.ymmHi x) = some v) : envGet env v = .v128 (rb.readYmmHi x) := h (.ymmHi x) v hl
theorem x86EnvAgrees_push_unused {locMap : X86LocMap} {env : List Val} {rb : X86Regs}
    (h : x86EnvAgrees locMap env rb) (x : Val) : x86EnvAgrees (shiftLocMap 1 locMap) (x :: env) rb := by
  intro l v hv; simp only [shiftLocMap, Option.map_eq_some_iff] at hv; rcases hv with ⟨v0, hv0, rfl⟩; exact h l v0 hv0
theorem x86EnvAgrees_push_list {locMap : X86LocMap} {env : List Val} {rb : X86Regs}
    (h : x86EnvAgrees locMap env rb) (xs : List Val) : x86EnvAgrees (shiftLocMap xs.length locMap) (xs ++ env) rb := by
  intro l v hv; simp only [shiftLocMap, Option.map_eq_some_iff] at hv; rcases hv with ⟨v0, hv0, rfl⟩; rw [envGet_append_shift]; exact h l v0 hv0
theorem envGet_shift_agree {locMap : X86LocMap} {env : List Val} {rb : X86Regs}
    (h : x86EnvAgrees locMap env rb) {xs : List Val} {l : X86Loc} {v : VarId}
    (hl : shiftLocMap xs.length locMap l = some v) : envGet (xs ++ env) v = x86LocEnv rb l := x86EnvAgrees_push_list h xs l v hl
theorem x86EnvAgrees_set {locMap : X86LocMap} {env : List Val} {rb : X86Regs}
    (h : x86EnvAgrees locMap env rb) {l : X86Loc} {v : VarId} (hv : envGet env v = x86LocEnv rb l) :
    x86EnvAgrees (setLocMap locMap l v) env rb := by
  intro l' v' hl'; simp only [setLocMap] at hl'; split at hl'
  · rename_i heq; subst heq; injection hl' with hv'; subst hv'; exact hv
  · exact h l' v' hl'
theorem x86EnvAgrees_kill {locMap : X86LocMap} {env : List Val} {rb : X86Regs}
    (h : x86EnvAgrees locMap env rb) (l : X86Loc) : x86EnvAgrees (killLocMap locMap l) env rb := by
  intro l' v' hl'; simp only [killLocMap] at hl'; split at hl'
  · cases hl'
  · exact h l' v' hl'
theorem x86EnvAgrees_killLocs {locMap : X86LocMap} {env : List Val} {rb : X86Regs}
    (h : x86EnvAgrees locMap env rb) (ls : List X86Loc) : x86EnvAgrees (killLocsMap locMap ls) env rb := by
  intro l' v' hl'; simp only [killLocsMap] at hl'; split at hl'
  · cases hl'
  · exact h l' v' hl'
theorem x86EnvAgrees_of_eq_on {locMap : X86LocMap} {env : List Val} {rb rb' : X86Regs}
    (h : x86EnvAgrees locMap env rb) (heq : ∀ l, (locMap l).isSome → x86LocEnv rb' l = x86LocEnv rb l) :
    x86EnvAgrees locMap env rb' := fun l v hl => by rw [heq l (by simp [hl])]; exact h l v hl
theorem x86EnvAgrees_setLocs {locMap : X86LocMap} {env : List Val} {rb : X86Regs} (us : List (X86Loc × VarId))
    (hUpd : ∀ l v, (l, v) ∈ us → envGet env v = x86LocEnv rb l)
    (hRest : ∀ l v, locMap l = some v → (∀ v', (l, v') ∉ us) → envGet env v = x86LocEnv rb l) :
    x86EnvAgrees (setLocsMap locMap us) env rb := by
  induction us generalizing locMap with
  | nil => exact fun l v hl => hRest l v hl (fun _ h => nomatch h)
  | cons p tl ih =>
      rcases p with ⟨l0, v0⟩; simp only [setLocsMap, List.foldl_cons]
      refine ih (fun l v hm => hUpd l v (List.mem_cons_of_mem _ hm)) fun l v hl hnot => ?_
      simp only [setLocMap] at hl; split at hl
      · rename_i heq; subst heq; injection hl with hv; subst hv; exact hUpd _ _ List.mem_cons_self
      · rename_i hne; exact hRest l v hl fun v' hm => by
          rcases List.mem_cons.mp hm with h1 | h2
          · cases h1; exact hne rfl
          · exact hnot v' h2
theorem x86EnvAgrees_update {locMap : X86LocMap} {env : List Val} {rb rb' : X86Regs}
    (h : x86EnvAgrees locMap env rb) {xs : List Val} {us : List (X86Loc × VarId)}
    (hUpd : ∀ l v, (l, v) ∈ us → envGet (xs ++ env) v = x86LocEnv rb' l)
    (hRest : ∀ l, (∀ v', (l, v') ∉ us) → (locMap l).isSome → x86LocEnv rb' l = x86LocEnv rb l) :
    x86EnvAgrees (setLocsMap (shiftLocMap xs.length locMap) us) (xs ++ env) rb' :=
  x86EnvAgrees_setLocs us hUpd fun l v hl hnot => by
    simp only [shiftLocMap, Option.map_eq_some_iff] at hl; rcases hl with ⟨v0, hv0, rfl⟩
    rw [envGet_append_shift, hRest l hnot (by simp [hv0])]; exact h l v0 hv0
theorem x86EnvAgrees_pushBind {locMap : X86LocMap} {env : List Val} {rb rb' : X86Regs}
    (h : x86EnvAgrees locMap env rb) {l : X86Loc} {x : Val} (hAt : x = x86LocEnv rb' l)
    (hOff : ∀ l', l' ≠ l → (locMap l').isSome → x86LocEnv rb' l' = x86LocEnv rb l') :
    x86EnvAgrees (pushBindLoc locMap l) (x :: env) rb' := by
  intro l' v' hl'; simp only [pushBindLoc, setLocMap, shiftLocMap] at hl'; split at hl'
  · rename_i heq; subst heq; injection hl' with hv'; subst hv'; exact hAt
  · rename_i hne; simp only [Option.map_eq_some_iff] at hl'
    rcases hl' with ⟨v0, hv0, rfl⟩; rw [envGet_cons_succ, hOff l' hne (by simp [hv0])]; exact h l' v0 hv0

@[expose] def rflagsMaskKills (uf : X86.RFlagsMask) : X86Flag → Bool
  | .cf => uf.cf | .pf => uf.pf | .af => uf.af | .zf => uf.zf | .sf => uf.sf | .of => uf.of | .df => false

@[expose] def agreeExceptPreservesLoc (ug : BitVec 16) (uf : X86.RFlagsMask) : X86Loc → Bool
  | .gpr r => !ug.getLsbD r.toNat | .xmm _ => true | .flag f => !rflagsMaskKills uf f | .ymmHi _ => true

theorem x86LocEnv_eq_of_agreeExcept {ug : BitVec 16} {uf : X86.RFlagsMask}
    {rb1 rb2 : X86Regs} (h : X86Regs.agreeExcept ug uf rb1 rb2)
    {l : X86Loc} (hp : agreeExceptPreservesLoc ug uf l = true) : x86LocEnv rb2 l = x86LocEnv rb1 l := by
  rcases h with ⟨hr, hxm, ⟨hcf, hpf, haf, hzf, hsf, hof, hdf⟩, _, hvh⟩
  cases l with
  | gpr r => simp only [agreeExceptPreservesLoc, Bool.not_eq_true'] at hp; simp only [x86LocEnv, X86Regs.readReg64, (hr r hp).symm]
  | xmm x => simp only [x86LocEnv, X86Regs.readXmm, hxm]
  | flag f =>
      cases f <;> simp only [agreeExceptPreservesLoc, rflagsMaskKills, Bool.not_eq_true'] at hp <;> simp only [x86LocEnv]
      all_goals first | rw [← hcf hp] | rw [← hpf hp] | rw [← haf hp] | rw [← hzf hp] | rw [← hsf hp] | rw [← hof hp] | rw [← hdf]
  | ymmHi x => simp only [x86LocEnv, X86Regs.readYmmHi, hvh]

/-- Optional persistent CPU-profile ownership resource matching `X86CallCfg.cpu`:
    `none` reduces definitionally to `X86.emp` (zero overhead for baseline callers),
    while `some c` holds persistent `X86.cpuOwn c`. -/
@[expose] def cpuRes : Option X86.CpuProfile → X86.SepProp
  | none => X86.emp
  | some c => X86.cpuOwn c

instance sepPersistent_cpuRes (cpu : Option X86.CpuProfile) :
    X86.SepPersistent (cpuRes cpu) := by
  cases cpu with
  | none => exact X86.sepPersistent_emp
  | some c => exact X86.sepPersistent_cpuOwn c

/-! ## 2. Separation-Logic State Relation (`x86EnvMatch`, `x86StateRel`) -/

@[expose] def x86EnvMatch (A : V4Arch X86.SepProp) (lm : LeakModel)
    (locMap : X86LocMap) (env : List Val) (rb : X86Regs) : X86.SepProp :=
  ⌜x86EnvAgrees locMap env rb⌝ ∗ X86.regsOwn rb ∗ A.ditInv lm

@[expose] def x86StateRel (A : V4Arch X86.SepProp) (lm : LeakModel)
    (locMap : X86LocMap) (env : List Val) (rb : X86Regs) (memFrame F : X86.SepProp) : X86.SepProp :=
  x86EnvMatch A lm locMap env rb ∗ memFrame ∗ F

/-- In `.erased` mode, `emitLeak` and `ditInv` both collapse to `emp` with zero overhead. -/
theorem l1Step_erased_zero_overhead (A : V4Arch X86.SepProp) (hL : A.logic = x86IpmLogic)
    (ev : LeakEvent) (locMap : X86LocMap) (env : List Val) (rb : X86Regs) :
    A.emitLeak .erased ev = X86.emp ∧ A.ditInv .erased = X86.emp ∧
    x86EnvMatch A .erased locMap env rb = (⌜x86EnvAgrees locMap env rb⌝ ∗ X86.regsOwn rb) := by
  have hEmit : A.emitLeak .erased ev = X86.emp := by rw [A.emitLeak_erased ev, hL]; rfl
  have hDit : A.ditInv .erased = X86.emp := by rw [A.ditInv_erased, hL]; rfl
  exact ⟨hEmit, hDit, by unfold x86EnvMatch; rw [hDit, X86.sepConj_emp]⟩

/-- In `.traced` mode (and any `lm`), `ditInv lm` is persistent and duplicable from `x86EnvMatch`. -/
theorem l1Step_traced_dit_pers (A : V4Arch X86.SepProp) (hL : A.logic = x86IpmLogic)
    (lm : LeakModel) (locMap : X86LocMap) (env : List Val) (rb : X86Regs) :
    X86.SepPersistent (A.ditInv lm) ∧ (x86EnvMatch A lm locMap env rb ⊢ (A.ditInv lm ∗ x86EnvMatch A lm locMap env rb)) := by
  have hPers : X86.SepPersistent (A.ditInv lm) := by have hp := A.ditInv_pers lm; rw [hL] at hp; exact hp
  refine ⟨hPers, X86.extract_pers ?_⟩
  unfold x86EnvMatch; exact X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_right _ _)

/-! ## 3. Compositional L0 → L1 Simulation Judgment & Combinators -/

structure X86L1Ctx (A : V4Arch X86.SepProp) where
  runCfg : X86.RunCfg
  lm : LeakModel
  envCtx : A.EnvCtx
  v4Cfg : A.CallCfg
  ab : AllocaId → BitVec 64
  onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop
  hLogic : A.logic = x86IpmLogic := by rfl
  hStatic : StaticLeakModel A lm := by infer_instance

/-- In `.traced` mode, reduce `A.emitLeakTraced ev k` to `A.emitLeak .traced ev ∗ k` via `ctx.hStatic`. -/
theorem X86L1Ctx.emitLeakTraced_eq {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    (hlm : ctx.lm = .traced) (ev : LeakEvent) (k : X86.SepProp) :
    A.emitLeakTraced ev k = (A.emitLeak .traced ev ∗ k) := by
  have h := ctx.hStatic.stepLeak_eq ev k
  rw [hlm] at h
  dsimp only [V4Arch.stepLeak] at h
  exact h.trans (by rw [ctx.hLogic]; rfl)

@[expose] def X86L1StepSimG {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (codeCtx : X86.SepProp)
    (pc : BitVec 64) (preGuard : X86Regs → List Val → Prop)
    (pcPost : BitVec 64 → X86Regs → List Val → Prop) (locMap locMap' : X86LocMap) (ops : List Op) : Prop :=
  ∀ (rb : X86Regs) (env : List Val) (k : List Val → X86.SepProp), preGuard rb env →
    X86.Reaches ctx.runCfg pc (codeCtx ∗ x86EnvMatch A ctx.lm locMap env rb ∗
        wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit ops env k)
      (fun pc' => codeCtx ∗ ∃ₛ rb' : X86Regs, ∃ₛ env' : List Val,
        ⌜pcPost pc' rb' env'⌝ ∗ x86EnvMatch A ctx.lm locMap' env' rb' ∗ k env')

@[expose] def X86L1StepSim {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (codeCtx : X86.SepProp)
    (pc : BitVec 64) (pcPost : BitVec 64 → X86Regs → List Val → Prop)
    (locMap locMap' : X86LocMap) (ops : List Op) : Prop :=
  X86L1StepSimG ctx codeCtx pc (fun _ _ => True) pcPost locMap locMap' ops

theorem l1_start {A : V4Arch X86.SepProp} {ctx : X86L1Ctx A} {codeCtx P : X86.SepProp}
    {pc : BitVec 64} {locMap : X86LocMap} {env : List Val} {rb : X86Regs} {post : BitVec 64 → X86.SepProp}
    (h : x86EnvAgrees locMap env rb → X86.Reaches ctx.runCfg pc (codeCtx ∗ X86.regsOwn rb ∗ A.ditInv ctx.lm ∗ P) post) :
    X86.Reaches ctx.runCfg pc (codeCtx ∗ x86EnvMatch A ctx.lm locMap env rb ∗ P) post :=
  X86.Reaches.mono_pre (P' := ⌜x86EnvAgrees locMap env rb⌝ ∗ (codeCtx ∗ X86.regsOwn rb ∗ A.ditInv ctx.lm ∗ P))
    (by unfold x86EnvMatch; sep_perm) (X86.Reaches.pure_left h)

theorem l1_pack_post {A : V4Arch X86.SepProp} {ctx : X86L1Ctx A} {codeCtx : X86.SepProp}
    {pc' : BitVec 64} {rb' : X86Regs} {locMap' : X86LocMap} {env' : List Val}
    {k : List Val → X86.SepProp} {pcPost : BitVec 64 → X86Regs → List Val → Prop}
    (hag : x86EnvAgrees locMap' env' rb') (hpc : pcPost pc' rb' env') :
    (codeCtx ∗ X86.regsOwn rb' ∗ A.ditInv ctx.lm ∗ k env') ⊢
      (codeCtx ∗ ∃ₛ rb1 : X86Regs, ∃ₛ env1 : List Val,
        ⌜pcPost pc' rb1 env1⌝ ∗ x86EnvMatch A ctx.lm locMap' env1 rb1 ∗ k env1) := by
  refine X86.sepConj_mono_right codeCtx ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro (fun rb1 => ∃ₛ env1, ⌜pcPost pc' rb1 env1⌝ ∗ x86EnvMatch A ctx.lm locMap' env1 rb1 ∗ k env1) rb')
  refine X86.Entails.trans ?_ (X86.sepExists_intro (fun env1 => ⌜pcPost pc' rb' env1⌝ ∗ x86EnvMatch A ctx.lm locMap' env1 rb' ∗ k env1) env')
  unfold x86EnvMatch
  exact X86.pure_sepConj_intro_left hpc (X86.Entails.trans (by sep_perm) (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left hag (X86.Entails.refl _))))

theorem l1Step_nil {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    (codeCtx : X86.SepProp) (pc : BitVec 64) (locMap : X86LocMap) :
    X86L1StepSim ctx codeCtx pc (fun pc' _ _ => pc' = pc) locMap locMap [] := by
  intro rb env k _; simp only [wpOps]
  refine X86.Reaches.mono_post (fun pc' => ?_) (X86.Reaches.refl ctx.runCfg pc _)
  refine X86.pure_sepConj_elim_left fun hpc => X86.sepConj_mono_right codeCtx ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ env)
  exact X86.pure_sepConj_intro_left hpc (X86.Entails.refl _)

theorem l1Step_frame {A : V4Arch X86.SepProp} {ctx : X86L1Ctx A} {codeCtx : X86.SepProp}
    {pc : BitVec 64} {preGuard : X86Regs → List Val → Prop}
    {pcPost : BitVec 64 → X86Regs → List Val → Prop} {locMap locMap' : X86LocMap} {ops : List Op}
    (h : X86L1StepSimG ctx codeCtx pc preGuard pcPost locMap locMap' ops)
    (rb : X86Regs) (env : List Val) (k : List Val → X86.SepProp) (F : X86.SepProp) (hg : preGuard rb env) :
    X86.Reaches ctx.runCfg pc (codeCtx ∗ x86StateRel A ctx.lm locMap env rb
        (wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit ops env k) F)
      (fun pc' => codeCtx ∗ ∃ₛ rb' : X86Regs, ∃ₛ env' : List Val,
        ⌜pcPost pc' rb' env'⌝ ∗ x86StateRel A ctx.lm locMap' env' rb' (k env') F) := by
  refine X86.Reaches.conseq (by unfold x86StateRel; sep_perm) (fun pc' => ?_) (X86.Reaches.frame F (h rb env k hg))
  rw [X86.sepConj_assoc]; refine X86.sepConj_mono_right codeCtx ?_
  rw [X86.sepExists_sepConj_left]; refine X86.sepExists_mono fun rb' => ?_
  rw [X86.sepExists_sepConj_left]; exact X86.sepExists_mono fun env' => by unfold x86StateRel; sep_perm

theorem l1Step_frame_codeCtx {A : V4Arch X86.SepProp} {ctx : X86L1Ctx A}
    {codeCtx extra : X86.SepProp} {pc : BitVec 64}
    {preGuard : X86Regs → List Val → Prop}
    {pcPost : BitVec 64 → X86Regs → List Val → Prop}
    {locMap locMap' : X86LocMap} {ops : List Op}
    (h : X86L1StepSimG ctx codeCtx pc preGuard pcPost locMap locMap' ops) :
    X86L1StepSimG ctx (codeCtx ∗ extra) pc preGuard pcPost locMap locMap' ops := by
  intro rb env k hg
  exact X86.Reaches.conseq (by sep_perm) (fun _ => by sep_perm) (X86.Reaches.frame extra (h rb env k hg))

theorem l1Step_cons {A : V4Arch X86.SepProp} {ctx : X86L1Ctx A} {codeCtx : X86.SepProp}
    {pc midPc : BitVec 64} {preGuard : X86Regs → List Val → Prop}
    {pcPost : BitVec 64 → X86Regs → List Val → Prop} {locMap0 locMap1 locMap2 : X86LocMap} {ops1 ops2 : List Op}
    (h1 : X86L1StepSimG ctx codeCtx pc preGuard (fun pc1 _ _ => pc1 = midPc) locMap0 locMap1 ops1)
    (h2 : X86L1StepSim ctx codeCtx midPc pcPost locMap1 locMap2 ops2) :
    X86L1StepSimG ctx codeCtx pc preGuard pcPost locMap0 locMap2 (ops1 ++ ops2) := by
  intro rb env k hg; rw [wpOps_append]
  refine X86.Reaches.trans (h1 rb env (fun env1 => wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit ops2 env1 k) hg) fun pc1 => ?_
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (by rw [X86.sepConj_comm, X86.sepExists_sepConj_left])) ?_
  refine X86.Reaches.exists_left fun rb1 => X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) ?_
  refine X86.Reaches.exists_left fun env1 => ?_
  refine X86.Reaches.mono_pre (P' := ⌜pc1 = midPc⌝ ∗ (codeCtx ∗ x86EnvMatch A ctx.lm locMap1 env1 rb1 ∗
      wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit ops2 env1 k)) (by sep_perm) ?_
  refine X86.Reaches.pure_left fun hpc1 => ?_; subst hpc1
  exact h2 rb1 env1 k trivial

theorem l1Step_kill {A : V4Arch X86.SepProp} {ctx : X86L1Ctx A} {codeCtx : X86.SepProp}
    {pc : BitVec 64} {preGuard : X86Regs → List Val → Prop}
    {pcPost : BitVec 64 → X86Regs → List Val → Prop} {locMap locMap' : X86LocMap} {ops : List Op}
    (l : X86Loc) (h : X86L1StepSimG ctx codeCtx pc preGuard pcPost locMap locMap' ops) :
    X86L1StepSimG ctx codeCtx pc preGuard pcPost locMap (killLocMap locMap' l) ops := by
  intro rb env k hg
  refine X86.Reaches.mono_post (fun _ => X86.sepConj_mono_right codeCtx (X86.sepExists_mono fun _ =>
    X86.sepExists_mono fun _ => X86.sepConj_mono_right _ (X86.sepConj_mono_left _ ?_))) (h rb env k hg)
  unfold x86EnvMatch; exact X86.pure_sepConj_elim_left fun hag =>
    X86.pure_sepConj_intro_left (x86EnvAgrees_kill hag l) (X86.Entails.refl _)

theorem wpOp_undef_inst {A : V4Arch X86.SepProp} (hL : A.logic = x86IpmLogic) (lm : LeakModel)
    (envCtx : A.EnvCtx) (v4Cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (ty : Ty) (env : List Val) (k : List Val → X86.SepProp) {v : Val} (hv : v.ty = ty) :
    wpOp A lm envCtx v4Cfg ab onExit (.undef ty) env k ⊢ k (v :: env) := by
  have h := ProofLib.V4.L1.wpOp_undef_val (A := A) lm envCtx v4Cfg ab onExit ty env k v hv
  rw [hL] at h
  exact h

theorem l1Step_undef {A : V4Arch X86.SepProp} {ctx : X86L1Ctx A} {codeCtx : X86.SepProp}
    {pc : BitVec 64} {preGuard : X86Regs → List Val → Prop}
    {pcPost : BitVec 64 → X86Regs → List Val → Prop} {locMap locMap' : X86LocMap} (l : X86Loc) (ops : List Op)
    (h : X86L1StepSimG ctx codeCtx pc preGuard pcPost (pushBindLoc locMap l) locMap' ops) :
    X86L1StepSimG ctx codeCtx pc (fun rb env => preGuard rb (x86LocEnv rb l :: env))
      pcPost locMap locMap' (.undef (x86LocValTy l) :: ops) := by
  intro rb env k hg; simp only [wpOps]
  refine X86.Reaches.mono_pre ?_ (h rb (x86LocEnv rb l :: env) k hg)
  refine X86.sepConj_mono_right codeCtx (X86.sepConj_mono ?_
    (wpOp_undef_inst ctx.hLogic ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (x86LocValTy l) env _ (x86LocEnv_ty rb l)))
  unfold x86EnvMatch; exact X86.pure_sepConj_elim_left fun hag =>
    X86.pure_sepConj_intro_left (x86EnvAgrees_pushBind hag rfl (fun _ _ _ => rfl)) (X86.Entails.refl _)

theorem l1Step_assert {A : V4Arch X86.SepProp} {ctx : X86L1Ctx A} {codeCtx : X86.SepProp}
    {pc : BitVec 64} {preGuard : X86Regs → List Val → Prop}
    {pcPost : BitVec 64 → X86Regs → List Val → Prop} {locMap locMap' : X86LocMap} {cond : VarId} {ops : List Op}
    (h : X86L1StepSimG ctx codeCtx pc (fun rb env => preGuard rb env ∧ (envGet env cond).asBool = true) pcPost locMap locMap' ops) :
    X86L1StepSimG ctx codeCtx pc preGuard pcPost locMap locMap' (.assert cond :: ops) := by
  intro rb env k hg; simp only [wpOps, wpOp]; rw [ctx.hLogic]
  refine X86.Reaches.mono_pre (P' := ⌜(envGet env cond).asBool = true⌝ ∗ (codeCtx ∗ x86EnvMatch A ctx.lm locMap env rb ∗
      wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit ops env k))
    (by change (codeCtx ∗ x86EnvMatch A ctx.lm locMap env rb ∗ (⌜(envGet env cond).asBool = true⌝ ∗
          wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit ops env k)) ⊢ _; sep_perm)
    (X86.Reaches.pure_left fun hCond => h rb env k ⟨hg, hCond⟩)

theorem l1Step_pure_nonDiv {A : V4Arch X86.SepProp} {ctx : X86L1Ctx A} {codeCtx : X86.SepProp}
    {pc : BitVec 64} {preGuard : X86Regs → List Val → Prop}
    {pcPost : BitVec 64 → X86Regs → List Val → Prop} {locMap locMap' : X86LocMap}
    {pop : CorePureOp} {args : List VarId} {ops : List Op} (hNonDiv : pop.isDiv = false)
    (h : X86L1StepSimG ctx codeCtx pc preGuard pcPost (shiftLocMap 1 locMap) locMap' ops) :
    X86L1StepSimG ctx codeCtx pc (fun rb env => preGuard rb (evalCorePureOp (A.symAddr ctx.envCtx) ctx.ab
        (A.tlsBase ctx.v4Cfg) pop (envGetList env args) :: env)) pcPost locMap locMap' (.pure pop args :: ops) := by
  intro rb env k hg; simp only [wpOps]
  rw [wpOp_pure_nonDiv_eq A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit pop args env _ hNonDiv]
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right codeCtx (X86.sepConj_mono_left _ (by
    unfold x86EnvMatch; exact X86.pure_sepConj_elim_left fun hag =>
      X86.pure_sepConj_intro_left (x86EnvAgrees_push_unused hag _) (X86.Entails.refl _)))) (h rb _ k hg)

theorem wpWritable_entails_ptsToUninit (a : BitVec 64) (n : Nat) :
    wpWritable x86IpmLogic a n ⊢ |==> X86.ptsToUninit a n := by
  unfold wpWritable
  exact X86.sepOr_elim (X86.bupd_intro _) (X86.sepExists_elim fun oldBs =>
    X86.pure_sepConj_elim_left fun hlen => hlen ▸ X86.ptsTo_to_uninit a oldBs)

theorem reaches_lift_det {A : V4Arch X86.SepProp} {ctx : X86L1Ctx A}
    {pc nextPc : BitVec 64} {bs : List (BitVec 8)} {rb rb' : X86Regs} {locMap' : X86LocMap}
    {env' : List Val} {k : List Val → X86.SepProp} {pcPost : BitVec 64 → X86Regs → List Val → Prop}
    (hstep : X86.Reaches ctx.runCfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb) (fun pc' => ⌜pc' = nextPc⌝ ∗ X86.regsOwn rb'))
    (hag : x86EnvAgrees locMap' env' rb') (hpc : pcPost nextPc rb' env') :
    X86.Reaches ctx.runCfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ A.ditInv ctx.lm ∗ k env')
      (fun pc' => X86.codeAt pc bs ∗ ∃ₛ rb1 : X86Regs, ∃ₛ env1 : List Val,
        ⌜pcPost pc' rb1 env1⌝ ∗ x86EnvMatch A ctx.lm locMap' env1 rb1 ∗ k env1) := by
  have hdup : X86.codeAt pc bs ⊢ (X86.codeAt pc bs ∗ X86.codeAt pc bs) := X86.extract_pers (X86.Entails.refl _)
  refine X86.Reaches.conseq (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm))
    (fun pc' => X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.pure_sepConj_elim_left fun hpc' =>
      hpc' ▸ X86.Entails.trans (Q := X86.codeAt pc bs ∗ X86.regsOwn rb' ∗ A.ditInv ctx.lm ∗ k env') (by sep_perm) (l1_pack_post hag hpc)))
    (X86.Reaches.frame (X86.codeAt pc bs ∗ A.ditInv ctx.lm ∗ k env') hstep)

theorem reaches_lift_undef {A : V4Arch X86.SepProp} {ctx : X86L1Ctx A}
    {pc nextPc : BitVec 64} {bs : List (BitVec 8)} {rb rb' : X86Regs} {ug : BitVec 16}
    {uf : X86.RFlagsMask} {locMap' : X86LocMap} {P : X86.SepProp} {k : List Val → X86.SepProp}
    {pcPost : BitVec 64 → X86Regs → List Val → Prop}
    (hstep : X86.Reaches ctx.runCfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ ∃ₛ rbF : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbF⌝ ∗ X86.regsOwn rbF))
    (hFinish : ∀ rbF : X86Regs, X86Regs.agreeExcept ug uf rb' rbF →
      ∃ env' : List Val, (P ⊢ k env') ∧ x86EnvAgrees locMap' env' rbF ∧ pcPost nextPc rbF env') :
    X86.Reaches ctx.runCfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ A.ditInv ctx.lm ∗ P)
      (fun pc' => X86.codeAt pc bs ∗ ∃ₛ rb1 : X86Regs, ∃ₛ env1 : List Val,
        ⌜pcPost pc' rb1 env1⌝ ∗ x86EnvMatch A ctx.lm locMap' env1 rb1 ∗ k env1) := by
  have hdup : X86.codeAt pc bs ⊢ (X86.codeAt pc bs ∗ X86.codeAt pc bs) := X86.extract_pers (X86.Entails.refl _)
  refine X86.Reaches.conseq (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm)) (fun pc' => ?_)
    (X86.Reaches.frame (X86.codeAt pc bs ∗ A.ditInv ctx.lm ∗ P) hstep)
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.pure_sepConj_elim_left fun hpc' => ?_)
  subst hpc'
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) (X86.sepExists_elim fun rbF => ?_)
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.pure_sepConj_elim_left fun hAgEx => ?_)
  rcases hFinish rbF hAgEx with ⟨env', hPk, hAg, hPc⟩
  exact X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ hPk)))
    (X86.Entails.trans (Q := X86.codeAt pc bs ∗ X86.regsOwn rbF ∗ A.ditInv ctx.lm ∗ k env') (by sep_perm) (l1_pack_post hAg hPc))

theorem reaches_lift_store {A : V4Arch X86.SepProp} {ctx : X86L1Ctx A}
    {pc nextPc addr : BitVec 64} {n : Nat} {bs bsNew : List (BitVec 8)} {rb rb' : X86Regs}
    {locMap' : X86LocMap} {env' : List Val} {leak : X86.SepProp} {k : List Val → X86.SepProp}
    {pcPost : BitVec 64 → X86Regs → List Val → Prop}
    (hstep : X86.Reaches ctx.runCfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit addr n)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ X86.regsOwn rb' ∗ X86.ptsTo addr .full bsNew))
    (hag : x86EnvAgrees locMap' env' rb') (hpc : pcPost nextPc rb' env') :
    X86.Reaches ctx.runCfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ A.ditInv ctx.lm ∗
        (leak ∗ |==> (wpWritable x86IpmLogic addr n ∗ (X86.ptsTo addr .full bsNew -∗ k env'))))
      (fun pc' => X86.codeAt pc bs ∗ ∃ₛ rb1 : X86Regs, ∃ₛ env1 : List Val,
        ⌜pcPost pc' rb1 env1⌝ ∗ x86EnvMatch A ctx.lm locMap' env1 rb1 ∗ k env1) := by
  have hdup : X86.codeAt pc bs ⊢ (X86.codeAt pc bs ∗ X86.codeAt pc bs) := X86.extract_pers (X86.Entails.refl _)
  let L := X86.codeAt pc bs ∗ X86.codeAt pc bs ∗ X86.regsOwn rb ∗ A.ditInv ctx.lm ∗ (X86.ptsTo addr .full bsNew -∗ k env')
  refine X86.Reaches.bupd_left
    (Q := X86.codeAt pc bs ∗ X86.regsOwn rb ∗ A.ditInv ctx.lm ∗
      (wpWritable x86IpmLogic addr n ∗ (X86.ptsTo addr .full bsNew -∗ k env'))) ?_ ?_
  · refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_elim_right _ _)))) ?_
    refine X86.Entails.trans (Q := (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ A.ditInv ctx.lm) ∗
        |==> (wpWritable x86IpmLogic addr n ∗ (X86.ptsTo addr .full bsNew -∗ k env'))) (by sep_perm) ?_
    exact X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_mono (by sep_perm))
  · refine X86.Reaches.bupd_left
      (Q := (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit addr n) ∗
        (X86.codeAt pc bs ∗ A.ditInv ctx.lm ∗ (X86.ptsTo addr .full bsNew -∗ k env'))) ?_ ?_
    · refine X86.Entails.trans (X86.sepConj_mono_left _ hdup)
        (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_left _ (wpWritable_entails_ptsToUninit addr n)))))
          (X86.Entails.trans (Q := L ∗ |==> X86.ptsToUninit addr n) (by dsimp only [L]; sep_perm)
            (X86.Entails.trans (X86.bupd_frame_l L _) (X86.bupd_mono (by dsimp only [L]; sep_perm)))))
    · refine X86.Reaches.mono_post (fun pc' => X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
        (X86.pure_sepConj_elim_left fun hpc' => hpc' ▸ X86.Entails.trans
          (Q := (X86.codeAt pc bs ∗ X86.regsOwn rb' ∗ A.ditInv ctx.lm) ∗
            (X86.ptsTo addr .full bsNew ∗ (X86.ptsTo addr .full bsNew -∗ k env'))) (by sep_perm)
          (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepImp_mp_symm _ _))
            (X86.Entails.trans (Q := X86.codeAt pc bs ∗ X86.regsOwn rb' ∗ A.ditInv ctx.lm ∗ k env')
              (by sep_perm) (l1_pack_post hag hpc)))))
        (X86.Reaches.frame _ hstep)

theorem reaches_uninitBupd_left {cfg : X86.RunCfg} {pc : BitVec 64} {Q : X86.SepProp}
    {post : BitVec 64 → X86.SepProp}
    (h : X86.Reaches cfg pc Q post) :
    X86.Reaches cfg pc (uninitBupd x86IpmLogic Q) post := by
  let K : X86.SepProp := ∀ₛ pc', post pc' -∗ X86.ExecAt cfg pc'
  let Φ : X86.SepProp := K -∗ X86.ExecAt cfg pc
  refine X86.Reaches.iff_execAt.mpr (X86.sepImp_elim (uninitBupd_elim x86IpmLogic (Φ := Φ) ?_ ?_ ?_))
  · exact X86.sepImp_intro (X86.Reaches.iff_execAt.mp h)
  · exact X86.sepImp_intro (X86.Reaches.iff_execAt.mp
      (X86.Reaches.bupd_left (X86.Entails.refl (|==> Φ)) (X86.Reaches.iff_execAt.mpr (X86.sepImp_mp K _))))
  · intro addr len P' hP'
    exact X86.sepImp_intro (X86.Reaches.iff_execAt.mp
      (X86.Reaches.materialize_uninit addr len fun bs hLen =>
        X86.Reaches.iff_execAt.mpr (X86.sepImp_elim (hP' bs hLen))))

theorem reaches_uninitBupd_elim {cfg : X86.RunCfg} {pc : BitVec 64} {P R : X86.SepProp}
    {post : BitVec 64 → X86.SepProp}
    (h : X86.Reaches cfg pc (P ∗ R) post) :
    X86.Reaches cfg pc (P ∗ uninitBupd x86IpmLogic R) post :=
  X86.Reaches.mono_pre (uninitBupd_frame_l x86IpmLogic P R) (reaches_uninitBupd_left h)

theorem reaches_lift_load {A : V4Arch X86.SepProp} {ctx : X86L1Ctx A}
    {pc addr : BitVec 64} {n : Nat} {bs : List (BitVec 8)} {rb : X86Regs} {locMap' : X86LocMap}
    {leak : X86.SepProp} {rest : List (BitVec 8) → X86.SepProp} {k : List Val → X86.SepProp}
    {pcPost : BitVec 64 → X86Regs → List Val → Prop}
    (hBody : ∀ (dq : Dfrac) (memBs : List (BitVec 8)), memBs.length = n →
      ∃ nextPc rb' env',
        X86.Reaches ctx.runCfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo addr dq memBs)
          (fun pc' => ⌜pc' = nextPc⌝ ∗ X86.regsOwn rb' ∗ X86.ptsTo addr dq memBs) ∧
        (rest memBs ⊢ k env') ∧ x86EnvAgrees locMap' env' rb' ∧ pcPost nextPc rb' env') :
    X86.Reaches ctx.runCfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ A.ditInv ctx.lm ∗
        (leak ∗
          uninitBupd x86IpmLogic
            ((∃ₛ dq : Dfrac, ∃ₛ memBs : List (BitVec 8),
              ⌜memBs.length = n⌝ ∗ X86.ptsTo addr dq memBs ∗ (X86.ptsTo addr dq memBs -∗ rest memBs)) ∨ₛ
             (X86.ptsToUninit addr n ∗
              ∀ₛ memBs : List (BitVec 8), ⌜memBs.length = n⌝ -∗ X86.ptsTo addr .full memBs -∗ rest memBs))))
      (fun pc' => X86.codeAt pc bs ∗ ∃ₛ rb1 : X86Regs, ∃ₛ env1 : List Val,
        ⌜pcPost pc' rb1 env1⌝ ∗ x86EnvMatch A ctx.lm locMap' env1 rb1 ∗ k env1) := by
  have hStepPts : ∀ (dq : Dfrac) (memBs : List (BitVec 8)), memBs.length = n →
      X86.Reaches ctx.runCfg pc
        (X86.ptsTo addr dq memBs ∗ (X86.ptsTo addr dq memBs -∗ rest memBs) ∗
          (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ A.ditInv ctx.lm))
        (fun pc' => X86.codeAt pc bs ∗ ∃ₛ rb1 : X86Regs, ∃ₛ env1 : List Val,
          ⌜pcPost pc' rb1 env1⌝ ∗ x86EnvMatch A ctx.lm locMap' env1 rb1 ∗ k env1) := fun dq memBs hlen => by
    rcases hBody dq memBs hlen with ⟨nextPc, rb', env', hstep, hRest, hAg, hPc⟩
    have hdup : X86.codeAt pc bs ⊢ (X86.codeAt pc bs ∗ X86.codeAt pc bs) := X86.extract_pers (X86.Entails.refl _)
    refine X86.Reaches.conseq (X86.Entails.trans (Q := X86.codeAt pc bs ∗ (X86.regsOwn rb ∗ A.ditInv ctx.lm ∗
        X86.ptsTo addr dq memBs ∗ (X86.ptsTo addr dq memBs -∗ rest memBs))) (by sep_perm)
        (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm)))
      (fun pc' => X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
        (X86.pure_sepConj_elim_left fun hpc' => hpc' ▸ X86.Entails.trans
          (Q := (X86.codeAt pc bs ∗ X86.regsOwn rb' ∗ A.ditInv ctx.lm) ∗
            (X86.ptsTo addr dq memBs ∗ (X86.ptsTo addr dq memBs -∗ rest memBs))) (by sep_perm)
          (X86.Entails.trans (X86.sepConj_mono_right _ (X86.Entails.trans (X86.sepImp_mp_symm _ _) hRest))
            (X86.Entails.trans (Q := X86.codeAt pc bs ∗ X86.regsOwn rb' ∗ A.ditInv ctx.lm ∗ k env')
              (by sep_perm) (l1_pack_post hAg hPc)))))
      (X86.Reaches.frame (X86.codeAt pc bs ∗ A.ditInv ctx.lm ∗ (X86.ptsTo addr dq memBs -∗ rest memBs)) hstep)
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_elim_right _ _)))) ?_
  refine X86.Reaches.mono_pre (P' :=
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ A.ditInv ctx.lm) ∗
      uninitBupd x86IpmLogic
        ((∃ₛ dq : Dfrac, ∃ₛ memBs : List (BitVec 8),
          ⌜memBs.length = n⌝ ∗ X86.ptsTo addr dq memBs ∗ (X86.ptsTo addr dq memBs -∗ rest memBs)) ∨ₛ
         (X86.ptsToUninit addr n ∗
          ∀ₛ memBs : List (BitVec 8), ⌜memBs.length = n⌝ -∗ X86.ptsTo addr .full memBs -∗ rest memBs))) (by sep_perm) ?_
  refine reaches_uninitBupd_elim ?_
  refine X86.Reaches.mono_pre (P' :=
      (((∃ₛ dq : Dfrac, ∃ₛ memBs : List (BitVec 8),
        ⌜memBs.length = n⌝ ∗ X86.ptsTo addr dq memBs ∗ (X86.ptsTo addr dq memBs -∗ rest memBs)) ∨ₛ
       (X86.ptsToUninit addr n ∗
        ∀ₛ memBs : List (BitVec 8), ⌜memBs.length = n⌝ -∗ X86.ptsTo addr .full memBs -∗ rest memBs)) ∗
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ A.ditInv ctx.lm))) (by sep_perm) ?_
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepOr_sepConj_left _ _ _)) (X86.Reaches.or_left ?_ ?_)
  · refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) (X86.Reaches.exists_left fun dq => ?_)
    refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _)) (X86.Reaches.exists_left fun memBs => ?_)
    refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (X86.Reaches.pure_left fun hlen => ?_)
    exact X86.Reaches.mono_pre (by sep_perm) (hStepPts dq memBs hlen)
  · refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.Reaches.ptsToUninit_to_ptsTo addr n fun memBs hlen => ?_)
    have hElim : (∀ₛ bs : List (BitVec 8), ⌜bs.length = n⌝ -∗ X86.ptsTo addr .full bs -∗ rest bs) ⊢
        (X86.ptsTo addr .full memBs -∗ rest memBs) :=
      X86.Entails.trans (X86.sepForall_elim _ memBs)
        (X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_emp _).symm)
          (X86.Entails.trans (X86.sepConj_mono_right _ (X86.pure_intro hlen)) (X86.sepImp_mp _ _)))
    exact X86.Reaches.mono_pre
      (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hElim)) (by sep_perm))
      (hStepPts .full memBs hlen)

/-! ## 4. Terminator, Function Bridge & SysV AMD64 ABI `CallConv` Helpers -/

theorem l1Term_condBr {A : V4Arch X86.SepProp} (hL : A.logic = x86IpmLogic) (lm : LeakModel)
    [hStatic : StaticLeakModel A lm]
    (envCtx : A.EnvCtx) (blkId : BlockId) (jump : BlockId → List Val → X86.SepProp) (post tailPost : List Val → X86.SepProp)
    (cond : VarId) (thenBlk : BlockId) (thenArgs : List VarId) (elseBlk : BlockId) (elseArgs : List VarId) (env : List Val) :
    wpTerm A lm envCtx blkId jump post tailPost (.condBr cond thenBlk thenArgs elseBlk elseArgs) env ⊢
      (if (envGet env cond).asBool then jump thenBlk (envGetList env thenArgs) else jump elseBlk (envGetList env elseArgs)) := by
  simp only [wpTerm]
  have hS := hStatic.stepLeak_eq (.branch blkId (envGet env cond).asBool)
    (if (envGet env cond).asBool = true then jump thenBlk (envGetList env thenArgs) else jump elseBlk (envGetList env elseArgs))
  dsimp only [V4Arch.stepLeak] at hS
  rw [hS, hL]
  exact X86.sepConj_elim_right _ _
theorem l1Term_ret {A : V4Arch X86.SepProp} (lm : LeakModel) (envCtx : A.EnvCtx) (blkId : BlockId)
    (jump : BlockId → List Val → X86.SepProp) (post tailPost : List Val → X86.SepProp) (vals : List VarId) (env : List Val) :
    wpTerm A lm envCtx blkId jump post tailPost (.ret vals) env = post (envGetList env vals) := rfl
theorem l1Fn_unfold_fuel {A : V4Arch X86.SepProp} (hL : A.logic = x86IpmLogic) (lm : LeakModel)
    (envCtx : A.EnvCtx) (v4Cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → X86.SepProp) (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val) (fuel : Nat) :
    wpFn A lm envCtx v4Cfg fn ab post tailPost onExit entryArgs ⊢
      wpBlockFuel A lm envCtx v4Cfg fn ab post tailPost onExit fuel fn.entry entryArgs := by
  unfold wpFn; rw [hL]; exact X86.sepForall_elim _ fuel

@[expose] def sysvCalleeSavedPreserved (rbBefore rbAfter : X86Regs) : Prop :=
  ∀ l ∈ x86PreservedLocs, x86LocEnv rbAfter l = x86LocEnv rbBefore l
private theorem x86CallConv_common {id : CallConvId} {cc : CallConv X86Loc} (h : x86CallConvTable.lookup id = some cc) :
    cc.preservedLocs = x86PreservedLocs ∧ cc.stackAlign = 16 ∧ cc.callerReturnSlot = true := by
  have hmem : cc ∈ x86CallConvs := List.mem_of_getElem? h
  simp only [x86CallConvs, mkX86Cc, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
theorem sysv_call_preserves_callee_saved (id : CallConvId) (cc : CallConv X86Loc) (h : x86CallConvTable.lookup id = some cc) :
    cc.preservedLocs = x86PreservedLocs ∧
    (∀ rb1 rb2, sysvCalleeSavedPreserved rb1 rb2 → ∀ l ∈ cc.preservedLocs, x86LocEnv rb2 l = x86LocEnv rb1 l) :=
  let hpres := (x86CallConv_common h).1; ⟨hpres, fun _ _ hP l hl => hP l (hpres ▸ hl)⟩
theorem sysv_entry_stack_align16 (id : CallConvId) (cc : CallConv X86Loc) (h : x86CallConvTable.lookup id = some cc)
    (rspCaller : BitVec 64) (hAlign : (rspCaller &&& 0xf#64) = 0#64) :
    cc.stackAlign = 16 ∧ ((rspCaller - 8#64) &&& 0xf#64) = 8#64 := by
  refine ⟨(x86CallConv_common h).2.1, ?_⟩
  have h15 : (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
  have hmod : rspCaller.toNat % 16 = 0 := by
    have h0 := congrArg BitVec.toNat hAlign; rw [BitVec.toNat_and, h15, Nat.and_two_pow_sub_one_eq_mod] at h0; exact h0
  apply BitVec.eq_of_toNat_eq; have hlt := rspCaller.isLt
  rw [BitVec.toNat_and, h15, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
theorem sysv_caller_return_slot (id : CallConvId) (cc : CallConv X86Loc) (h : x86CallConvTable.lookup id = some cc) :
    cc.callerReturnSlot = true := (x86CallConv_common h).2.2

/-! ## 5. Little-Endian Byte-Codec Roundtrip Helpers -/

private theorem bv_getLsbD_extract_byte {n : Nat} (v : BitVec n) (s i : Nat) (hi : i < 8) :
    (v.extractLsb' s 8).getLsbD i = v.getLsbD (s + i) := by simp [hi]
private theorem leBytes64_eq_append (w : BitVec 64) :
    AsmCore.leBytes64 w = AsmCore.leBytes32 (w.extractLsb' 0 32) ++ AsmCore.leBytes32 (w.extractLsb' 32 32) := by
  simp only [AsmCore.leBytes64, AsmCore.leBytes32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [bv_getLsbD_extract_byte _ _ _ hi, BitVec.getLsbD_extractLsb']; rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega)
theorem word32OfBytesLE_leBytes32 (v : BitVec 32) : AsmCore.word32OfBytesLE (AsmCore.leBytes32 v) 0 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [AsmCore.word32OfBytesLE, AsmCore.leBytes32, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, BitVec.getLsbD_append]
  split
  · rw [bv_getLsbD_extract_byte _ _ _ (by omega)]; simp
  · split
    · rw [bv_getLsbD_extract_byte _ _ _ (by omega)]; congr 1; omega
    · split <;> (rw [bv_getLsbD_extract_byte _ _ _ (by omega)]; congr 1; omega)
private theorem bv_append_extract_halves {n : Nat} (v : BitVec (n + n)) : v.extractLsb' n n ++ v.extractLsb' 0 n = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split
  · simp_all
  · rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega
theorem word64OfBytesLE_leBytes64 (v : BitVec 64) : AsmCore.word64OfBytesLE (AsmCore.leBytes64 v) 0 = v := by
  rw [leBytes64_eq_append]
  change AsmCore.word32OfBytesLE (AsmCore.leBytes32 (v.extractLsb' 32 32)) 0 ++ AsmCore.word32OfBytesLE (AsmCore.leBytes32 (v.extractLsb' 0 32)) 0 = v
  rw [word32OfBytesLE_leBytes32, word32OfBytesLE_leBytes32]; exact bv_append_extract_halves (n := 32) v
theorem word128OfBytesLE_leBytes128 (v : BitVec 128) : AsmCore.word128OfBytesLE (AsmCore.leBytes128 v) 0 = v := by
  change AsmCore.word64OfBytesLE (AsmCore.leBytes64 (v.extractLsb' 64 64)) 0 ++ AsmCore.word64OfBytesLE (AsmCore.leBytes64 (v.extractLsb' 0 64)) 0 = v
  rw [word64OfBytesLE_leBytes64, word64OfBytesLE_leBytes64]; exact bv_append_extract_halves (n := 64) v
theorem leBytes32_word32OfBytesLE {bs : List (BitVec 8)} (h : bs.length = 4) : AsmCore.leBytes32 (AsmCore.word32OfBytesLE bs 0) = bs := by
  match bs, h with
  | [b0, b1, b2, b3], _ =>
      simp only [AsmCore.leBytes32, AsmCore.word32OfBytesLE, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [bv_getLsbD_extract_byte _ _ _ hi]; simp only [BitVec.getLsbD_append]; repeat (first | (split <;> try omega) | (congr 1; omega)))
private theorem extractLsb'_low_append {n : Nat} (hi lo : BitVec n) : (hi ++ lo).extractLsb' 0 n = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi', decide_true, Bool.true_and, Nat.zero_add, ↓reduceIte]
private theorem extractLsb'_hi_append {n : Nat} (hi lo : BitVec n) : (hi ++ lo).extractLsb' n n = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi', decide_true, Bool.true_and]; split <;> first | omega | simp
theorem leBytes64_word64OfBytesLE {bs : List (BitVec 8)} (h : bs.length = 8) : AsmCore.leBytes64 (AsmCore.word64OfBytesLE bs 0) = bs := by
  match bs, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
      rw [leBytes64_eq_append, AsmCore.word64OfBytesLE, extractLsb'_low_append, extractLsb'_hi_append]
      have hlo := leBytes32_word32OfBytesLE (bs := [b0, b1, b2, b3]) rfl; have hhi := leBytes32_word32OfBytesLE (bs := [b4, b5, b6, b7]) rfl
      change AsmCore.leBytes32 (AsmCore.word32OfBytesLE [b0, b1, b2, b3] 0) ++ AsmCore.leBytes32 (AsmCore.word32OfBytesLE [b4, b5, b6, b7] 0) = _
      rw [hlo, hhi]; rfl
theorem leBytes128_word128OfBytesLE {bs : List (BitVec 8)} (h : bs.length = 16) : AsmCore.leBytes128 (AsmCore.word128OfBytesLE bs 0) = bs := by
  match bs, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], _ =>
      unfold AsmCore.leBytes128 AsmCore.word128OfBytesLE; rw [extractLsb'_low_append, extractLsb'_hi_append]
      have hlo := leBytes64_word64OfBytesLE (bs := [b0, b1, b2, b3, b4, b5, b6, b7]) rfl
      have hhi := leBytes64_word64OfBytesLE (bs := [b8, b9, b10, b11, b12, b13, b14, b15]) rfl
      change AsmCore.leBytes64 (AsmCore.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0) ++ AsmCore.leBytes64 (AsmCore.word64OfBytesLE [b8, b9, b10, b11, b12, b13, b14, b15] 0) = _
      rw [hlo, hhi]; rfl

end ProofLib.X86.V4
