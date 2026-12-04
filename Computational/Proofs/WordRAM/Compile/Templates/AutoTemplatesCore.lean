/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizeCompile -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroExtDet -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.LoopV -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.Nav -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.Ser -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW -- proof-setup: allow-public-import

/-!
# Composable `DetB` Micro-Template Core Engine (`Templates/AutoTemplatesCore`)

Untrusted, proof-only, `std3`-axiom-clean core combinators for `Compile/Templates/**`:

1. **Fits, memory/register update, & `Repr`/`AgreeOn` frame lemmas** (`fits64`, `fitsPow`,
   `ramData_mk_regs`, `ramData_mk_mem`, `reg_upd_apply`, `upd_self_eq`, `upd_ne_eq`,
   `agreeOn_upd_outside`, `agreeOn_of_mem_eq`, `agreeOn_of_keep`, `repr_upd_outside`,
   `repr_of_mem_eq`, `repr_congr_val`, `repr_congr_ptr`).
2. **Reflective register & store frame checkers** (`writesReg`, `isStore`, `NoStore`, `AvoidRegs`,
   `OnlyWrites`, `RegOnlyAvoid`, `execs_noStore`, `execs_avoidRegs`, `execs_avoidReg`,
   `execs_onlyWrites`, `execs_regOnly`) — checked by `decide` on concrete instruction lists.
3. **Reflective `SmallP` checker** (`maxField`, `maxFields`, `smallP_of_maxFields_le`,
   `smallP_loop`).
4. **Composable `BlockAt` & `DetB` / `∃ g, DetB` combinators** (`blkAt`, `blkSplit`, `blkSplitAt`,
   `loopParts`, `detStraightLen`, `detSeqEx`, `detLiftEx`, `detLiftExT`, `detParamEx`,
   `detParamEx'`, `detVacEx`, `detLoopDone`, `detLoopStep`, `detWhileEx`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond
  Fits)
open _root_.ReductionDsl (Sig Ty)
open Computational.Proofs.WordRAM.RamLib.Run (InR obind_pure_some)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_pc condHolds spec_branch)
open Computational.Proofs.WordRAM.RamLib.Control (jumpAfter)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs Repr)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_queries AgreeOn
  Repr_stable)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_of det_straight det_seq det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (det_param)

/-! ## §1. `Fits`, `RAMData`, `Function.update`, `AgreeOn`, & `Repr` Helpers -/

section BasicHelpers

theorem fits64 {w c : Nat} (hw : 64 ≤ w) (hc : c < 2 ^ 64) : Fits w c :=
  lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) hw)

theorem fitsPow {w k c : Nat} (hw : k ≤ w) (hc : c < 2 ^ k) : Fits w c :=
  lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) hw)

theorem ramData_mk_regs {r : Nat} (regs : Fin r → Nat) (mem : Nat → Nat) :
    (RAMData.mk regs mem).regs = regs := rfl

theorem ramData_mk_mem {r : Nat} (regs : Fin r → Nat) (mem : Nat → Nat) :
    (RAMData.mk regs mem).mem = mem := rfl

theorem reg_upd_apply {r : Nat} (rs : Fin r → Nat) (a b : Fin r) (v : Nat) :
    Function.update rs a v b = if b = a then v else rs b :=
  Function.update_apply rs a v b

theorem upd_self_eq {α : Type} [DecidableEq α] {β : Type} {f g : α → β} {a : α}
    {v w0 : β} (hg : g = Function.update f a v) (hv : v = w0) : g a = w0 := by
  rw [hg, Function.update_self, hv]

theorem upd_ne_eq {α : Type} [DecidableEq α] {β : Type} {f g : α → β} {a z : α}
    {v w0 : β} (hg : g = Function.update f a v) (hne : z ≠ a) (hz : f z = w0) :
    g z = w0 := by
  rw [hg, Function.update_of_ne hne, hz]

theorem upd_at_ne {β : Type} (f : Nat → β) (b : Nat) (v : β) (a : Nat)
    (h : a ≠ b := by omega) : Function.update f b v a = f a :=
  Function.update_of_ne h v f

theorem agreeOn_upd_outside {lo hi a v : Nat} {m0 m m' : Nat → Nat}
    (hag : AgreeOn lo hi m0 m) (hm : m' = Function.update m a v)
    (hout : a < lo ∨ hi ≤ a) : AgreeOn lo hi m0 m' :=
  fun z hz1 hz2 => by rw [hm, Function.update_of_ne (by omega)]; exact hag z hz1 hz2

theorem agreeOn_of_mem_eq {lo hi : Nat} {m0 m m' : Nat → Nat}
    (hag : AgreeOn lo hi m0 m) (hm : m' = m) : AgreeOn lo hi m0 m' :=
  fun z hz1 hz2 => (congrFun hm z).trans (hag z hz1 hz2)

theorem agreeOn_of_keep {lo hi hp_cur : Nat} {m0 m m' : Nat → Nat}
    (hag : AgreeOn lo hi m0 m) (hle : hi ≤ hp_cur)
    (hkeep : ∀ z, z < hp_cur → m' z = m z) : AgreeOn lo hi m0 m' :=
  fun z hz1 hz2 => (hkeep z (lt_of_lt_of_le hz2 hle)).trans (hag z hz1 hz2)

theorem repr_upd_outside {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp_cur a v : Nat} {m m' : Nat → Nat} (hm : m' = Function.update m a v)
    (hout : a < hb ∨ hp_cur ≤ a) (t : Ty S) (val : t.denote) (ptr : Nat)
    (hR : Repr w enc hb hp_cur m t val ptr) :
    Repr w enc hb hp_cur m' t val ptr :=
  Repr_stable w enc (fun z hz1 hz2 => by rw [hm, Function.update_of_ne (by omega)]) t val ptr hR

theorem repr_of_mem_eq {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp_cur : Nat} {m m' : Nat → Nat} (hm : m' = m)
    (t : Ty S) (val : t.denote) (ptr : Nat)
    (hR : Repr w enc hb hp_cur m t val ptr) :
    Repr w enc hb hp_cur m' t val ptr :=
  Repr_stable w enc (fun z _ _ => congrFun hm z : AgreeOn hb hp_cur m m') t val ptr hR

theorem repr_congr_val {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp_cur : Nat} {m : Nat → Nat} (t : Ty S) {v1 v2 : t.denote} (hv : v1 = v2) (ptr : Nat)
    (hR : Repr w enc hb hp_cur m t v1 ptr) :
    Repr w enc hb hp_cur m t v2 ptr := by
  subst hv; exact hR

theorem repr_congr_ptr {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp_cur : Nat} {m : Nat → Nat} (t : Ty S) (val : t.denote) {p1 p2 : Nat} (hp_eq : p1 = p2)
    (hR : Repr w enc hb hp_cur m t val p1) :
    Repr w enc hb hp_cur m t val p2 := by
  subst hp_eq; exact hR

end BasicHelpers

/-! ## §2. Reflective Register & Store Frame Checkers -/

section RegMemFrame

variable {r : Nat}

/-- The register written by a simple instruction (`none` for `store` and non-simple ones). -/
@[expose] def writesReg : RAMInstr r → Option (Fin r)
  | .const d _ => some d
  | .copy d _ => some d
  | .bin _ d _ _ => some d
  | .load d _ => some d
  | _ => none

/-- `true` iff `i` is a `store`. -/
@[expose] def isStore : RAMInstr r → Bool
  | .store _ _ => true
  | _ => false

/-- `true` iff `is` contains no `store` instruction. -/
@[expose] def NoStore : List (RAMInstr r) → Bool
  | [] => true
  | i :: is => !isStore i && NoStore is

/-- `true` iff `is` writes no register in `avoid` (stores are allowed). -/
@[expose] def AvoidRegs (avoid : List (Fin r)) : List (RAMInstr r) → Bool
  | [] => true
  | i :: is => (match writesReg i with
      | some d => !avoid.contains d
      | none => true) && AvoidRegs avoid is

/-- `true` iff every register written by `is` belongs to `allowed` (stores are allowed). -/
@[expose] def OnlyWrites (allowed : List (Fin r)) : List (RAMInstr r) → Bool
  | [] => true
  | i :: is => (match writesReg i with
      | some d => allowed.contains d
      | none => true) && OnlyWrites allowed is

/-- `true` iff `is` has no `store` and writes no register in `avoid`. -/
@[expose] def RegOnlyAvoid (avoid : List (Fin r)) (is : List (RAMInstr r)) : Bool :=
  NoStore is && AvoidRegs avoid is

theorem exec_noStore (i : RAMInstr r) (c : RAMCfg r) (hs : isStore i = false) :
    (exec i c).data.mem = c.data.mem := by
  cases i with
  | store => simp [isStore] at hs
  | _ => rfl

theorem execs_noStore : ∀ (is : List (RAMInstr r)) (c : RAMCfg r),
    NoStore is = true → (execs is c).data.mem = c.data.mem
  | [], _, _ => rfl
  | i :: is, c, h => by
    simp only [NoStore, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact (execs_noStore is (exec i c) h.2).trans (exec_noStore i c h.1)

theorem exec_avoidRegs (avoid : List (Fin r)) (i : RAMInstr r) (c : RAMCfg r)
    (hw : (match writesReg i with | some d => !avoid.contains d | none => true) = true) :
    ∀ x ∈ avoid, (exec i c).data.regs x = c.data.regs x := by
  cases i with
  | const d v | copy d v | bin _ d _ v | load d v =>
    simp only [writesReg, Bool.not_eq_true'] at hw
    intro x hx
    have hne : x ≠ d := fun e => by subst e; simp_all
    simp [exec, RAMData.set, Function.update_of_ne hne]
  | _ => intro _ _; rfl

theorem execs_avoidRegs (avoid : List (Fin r)) :
    ∀ (is : List (RAMInstr r)) (c : RAMCfg r), AvoidRegs avoid is = true →
      ∀ x ∈ avoid, (execs is c).data.regs x = c.data.regs x
  | [], _, _, _, _ => rfl
  | i :: is, c, h, x, hx => by
    simp only [AvoidRegs, Bool.and_eq_true] at h
    exact (execs_avoidRegs avoid is (exec i c) h.2 x hx).trans (exec_avoidRegs avoid i c h.1 x hx)

theorem execs_avoidReg (x : Fin r) (is : List (RAMInstr r)) (c : RAMCfg r)
    (h : AvoidRegs [x] is = true) :
    (execs is c).data.regs x = c.data.regs x :=
  execs_avoidRegs [x] is c h x (List.mem_singleton_self x)

theorem exec_onlyWrites (allowed : List (Fin r)) (i : RAMInstr r) (c : RAMCfg r)
    (hw : (match writesReg i with | some d => allowed.contains d | none => true) = true) :
    ∀ x, x ∉ allowed → (exec i c).data.regs x = c.data.regs x := by
  cases i with
  | const d v | copy d v | bin _ d _ v | load d v =>
    simp only [writesReg, List.contains_eq_mem, decide_eq_true_eq] at hw
    intro x hx
    have hne : x ≠ d := fun e => hx (e ▸ hw)
    simp [exec, RAMData.set, Function.update_of_ne hne]
  | _ => intro _ _; rfl

theorem execs_onlyWrites (allowed : List (Fin r)) :
    ∀ (is : List (RAMInstr r)) (c : RAMCfg r), OnlyWrites allowed is = true →
      ∀ x, x ∉ allowed → (execs is c).data.regs x = c.data.regs x
  | [], _, _, _, _ => rfl
  | i :: is, c, h, x, hx => by
    simp only [OnlyWrites, Bool.and_eq_true] at h
    exact (execs_onlyWrites allowed is (exec i c) h.2 x hx).trans (exec_onlyWrites allowed i c h.1 x hx)

theorem execs_regOnly (avoid : List (Fin r)) (is : List (RAMInstr r)) (c : RAMCfg r)
    (h : RegOnlyAvoid avoid is = true) :
    (execs is c).data.mem = c.data.mem ∧ ∀ x ∈ avoid, (execs is c).data.regs x = c.data.regs x := by
  simp only [RegOnlyAvoid, Bool.and_eq_true] at h
  exact ⟨execs_noStore is c h.1, execs_avoidRegs avoid is c h.2⟩

end RegMemFrame

/-! ## §3. Reflective `SmallP` Checker (`maxField` / `maxFields`) -/

section SmallPCheck

/-- Largest non-register immediate/target field in `i`. -/
@[expose] def maxField : RAMInstr numRegs → Nat
  | .const _ v => v
  | .jump t => t
  | .branch _ t => t
  | .macro m _ _ _ _ => m
  | _ => 0

/-- Largest non-register immediate/target field across all instructions in `xs`. -/
@[expose] def maxFields : List (RAMInstr numRegs) → Nat
  | [] => 0
  | i :: xs => max (maxField i) (maxFields xs)

theorem smallF_of_maxField_le {N : Nat} {i : RAMInstr numRegs} (h : maxField i ≤ N) :
    SmallF N i := by
  cases i <;> simp only [SmallF, maxField] at h ⊢ <;> trivial

theorem smallP_of_maxFields_le {N : Nat} :
    ∀ {xs : List (RAMInstr numRegs)}, maxFields xs ≤ N → SmallP N xs
  | [], _ => trivial
  | i :: xs, h => by
    simp only [maxFields, Nat.max_le] at h
    exact ⟨smallF_of_maxField_le h.1, smallP_of_maxFields_le h.2⟩

theorem smallP_of_maxFields_trans {N K : Nat} {xs : List (RAMInstr numRegs)}
    (hK : maxFields xs ≤ K) (hKN : K ≤ N) : SmallP N xs :=
  smallP_of_maxFields_le (le_trans hK hKN)

theorem smallP_loop {N : Nat} (cnd : RAMCond numRegs) (exitPc oL : Nat)
    {body : List (RAMInstr numRegs)} (hb : SmallP N body) (hex : exitPc ≤ N) (hoL : oL ≤ N) :
    SmallP N (.branch cnd exitPc :: (body ++ [.jump oL])) :=
  ⟨hex, smallP_append.mpr ⟨hb, hoL, trivial⟩⟩

theorem smallP_mono {N M : Nat} (hNM : N ≤ M) :
    ∀ {xs : List (RAMInstr numRegs)}, SmallP N xs → SmallP M xs
  | [], _ => trivial
  | i :: xs, ⟨h1, h2⟩ =>
    ⟨by cases i <;> simp only [SmallF] at h1 ⊢ <;> first | exact trivial | exact le_trans h1 hNM,
     smallP_mono hNM h2⟩

end SmallPCheck

/-! ## §4. Composable `BlockAt` & `DetB` / `∃ g, DetB` Combinators -/

section DetCombinators

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

theorem blkAt {o o' : Nat} {xs : List (RAMInstr numRegs)}
    (h : BlockAt p o xs) (ho : o = o' := by omega) : BlockAt p o' xs :=
  ho ▸ h

theorem blkSplit {o oB : Nat} {a b : List (RAMInstr numRegs)}
    (h : BlockAt p o (a ++ b)) (ho : o + a.length = oB := by simp; try omega) :
    BlockAt p o a ∧ BlockAt p oB b :=
  ⟨h.left, ho ▸ h.right⟩

theorem blkSplitEq (o2 : Nat) {o : Nat} {a b full : List (RAMInstr numRegs)}
    (h : BlockAt p o full) (heq : full = a ++ b) (ho : o + a.length = o2 := by simp; try omega) :
    BlockAt p o a ∧ BlockAt p o2 b := by
  rw [heq] at h; exact ⟨h.left, ho ▸ h.right⟩

theorem loopParts (lb : Nat) {cnd : RAMCond numRegs} {body : List (RAMInstr numRegs)} {oL : Nat}
    (hb : BlockAt p oL (.branch cnd (oL + lb + 2) :: (body ++ [.jump oL])))
    (hlb : body.length = lb := by simp) :
    p[oL]? = some (.branch cnd (oL + lb + 2)) ∧
    BlockAt p (oL + 1) body ∧
    p[oL + 1 + lb]? = some (.jump oL) := by
  have hb' : BlockAt p oL ([RAMInstr.branch cnd (oL + lb + 2)] ++ (body ++ [.jump oL])) := hb
  refine ⟨hb'.left.singleton, hb'.right.left, ?_⟩
  have hj := hb'.right.right.singleton
  rwa [hlb] at hj

theorem detStraightLen (code : List (RAMInstr numRegs)) (o len : Nat)
    (hb : BlockAt p o code) (hlen : code.length = len := by simp) :
    DetB (spec := spec) w M p o len (SafeAll w code) (execs code) (fun _ _ => True) len := by
  subst hlen; exact det_straight (spec := spec) (w := w) (M := M) (p := p) code o hb

theorem detSeqEx {o la lb oB l tA tB t : Nat} {Pre Mid Post : RAMCfg numRegs → Prop}
    (hA : ∃ gA, DetB (spec := spec) w M p o la Pre gA (fun _ c' => Mid c') tA)
    (hB : ∃ gB, DetB (spec := spec) w M p oB lb Mid gB (fun _ c'' => Post c'') tB)
    (ho : o + la = oB := by omega)
    (hl : la + lb = l := by first | rfl | omega)
    (ht : tA + tB ≤ t := by first | exact Nat.le_refl _ | omega) :
    ∃ g, DetB (spec := spec) w M p o l Pre g (fun _ c'' => Post c'') t := by
  subst ho; subst hl
  obtain ⟨gA, hgA⟩ := hA
  obtain ⟨gB, hgB⟩ := hB
  exact ⟨_, (det_seq hgA hgB (fun _ _ _ h => h)).mono' (fun _ h => h) (fun _ _ _ h => h.2) ht⟩

theorem detLiftEx {o l t : Nat} {Pre Pre' Post : RAMCfg numRegs → Prop}
    {g : RAMCfg numRegs → RAMCfg numRegs} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    (h : DetB (spec := spec) w M p o l Pre g Q t)
    (hPre : ∀ c, Pre' c → Pre c)
    (hPost : ∀ c c', Pre' c → Q c c' → Post c') :
    ∃ g', DetB (spec := spec) w M p o l Pre' g' (fun _ c' => Post c') t :=
  ⟨g, h.mono' hPre (fun c _ hc hq => hPost c (g c) hc hq) le_rfl⟩

theorem detLiftExT {o l t t' : Nat} {Pre Pre' Post : RAMCfg numRegs → Prop}
    {g : RAMCfg numRegs → RAMCfg numRegs} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    (h : DetB (spec := spec) w M p o l Pre g Q t)
    (hPre : ∀ c, Pre' c → Pre c)
    (hPost : ∀ c c', Pre' c → Q c c' → Post c')
    (ht : t ≤ t' := by omega) :
    ∃ g', DetB (spec := spec) w M p o l Pre' g' (fun _ c' => Post c') t' :=
  ⟨g, h.mono' hPre (fun c _ hc hq => hPost c (g c) hc hq) ht⟩

theorem detMonoEx {o l t t' : Nat} {Pre Pre' Post Post' : RAMCfg numRegs → Prop}
    (h : ∃ g, DetB (spec := spec) w M p o l Pre g (fun _ c' => Post c') t)
    (hPre : ∀ c, Pre' c → Pre c)
    (hPost : ∀ c c', Pre' c → Post c' → Post' c')
    (ht : t ≤ t' := by first | exact Nat.le_refl _ | omega) :
    ∃ g', DetB (spec := spec) w M p o l Pre' g' (fun _ c' => Post' c') t' := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, hg.mono' hPre (fun c _ hc hq => hPost c (g c) hc hq) ht⟩

theorem detParamEx {α : Type} {o l t : Nat} {Pre Post : RAMCfg numRegs → Prop}
    (param : RAMCfg numRegs → α)
    (h : ∀ v : α, ∃ g, DetB (spec := spec) w M p o l (fun c => Pre c ∧ param c = v) g
      (fun _ c' => Post c') t) :
    ∃ g, DetB (spec := spec) w M p o l Pre g (fun _ c' => Post c') t :=
  det_param Pre param (fun v c => Pre c ∧ param c = v) (fun _ c' => Post c')
    (fun _ hc => ⟨hc, rfl⟩)
    (fun v => let ⟨g, hg⟩ := h v; ⟨g, hg.mono' (fun _ hc => hc) (fun _ _ _ hp _ => hp) le_rfl⟩)

theorem detParamEx' {A : Type} {o len t : Nat} (Pre : RAMCfg numRegs → Prop)
    (φ : RAMCfg numRegs → A) (Pa : A → RAMCfg numRegs → Prop)
    (Q : RAMCfg numRegs → RAMCfg numRegs → Prop)
    (hPa : ∀ c, Pre c → Pa (φ c) c)
    (h : ∀ a, ∃ g, DetB (spec := spec) w M p o len (Pa a) g Q t) :
    ∃ g, DetB (spec := spec) w M p o len Pre g Q t :=
  det_param Pre φ Pa Q hPa fun a =>
    let ⟨g, hg⟩ := h a
    ⟨g, hg.mono' (fun _ hp => hp) (fun _ _ _ hq _ => hq) le_rfl⟩

theorem detVacEx {o l t : Nat} {Pre : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    (hF : ∀ c, Pre c → False) :
    ∃ g, DetB (spec := spec) w M p o l Pre g Q t :=
  ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) o l t id (fun _ _ => False)).mono'
    hF (fun _ _ _ h => h.elim) le_rfl⟩

/-- Parameterize a `DetB` proof by `param c` while automatically discharging vacuous values `v`
that have no witness `c` satisfying `Pre c ∧ param c = v`. Eliminates `by_cases` + `det_vac`. -/
theorem detParamWit {α : Type} {o l t : Nat} {Pre Post : RAMCfg numRegs → Prop}
    (param : RAMCfg numRegs → α)
    (h : ∀ v : α, (∃ c, Pre c ∧ param c = v) →
      ∃ g, DetB (spec := spec) w M p o l (fun c => Pre c ∧ param c = v) g
        (fun _ c' => Post c') t) :
    ∃ g, DetB (spec := spec) w M p o l Pre g (fun _ c' => Post c') t :=
  detParamEx param fun v => by
    by_cases hv : ∃ c, Pre c ∧ param c = v
    · exact h v hv
    · exact detVacEx fun c hc => hv ⟨c, hc⟩

/-- Parameterize a `DetB` proof by `param c` under an explicit guard `G (param c)`. -/
theorem detParamGuard {α : Type} {o l t : Nat} {Pre Post : RAMCfg numRegs → Prop}
    (param : RAMCfg numRegs → α) (G : α → Prop)
    (hG : ∀ c, Pre c → G (param c))
    (h : ∀ v : α, G v →
      ∃ g, DetB (spec := spec) w M p o l (fun c => Pre c ∧ param c = v) g
        (fun _ c' => Post c') t) :
    ∃ g, DetB (spec := spec) w M p o l Pre g (fun _ c' => Post c') t :=
  detParamEx param fun v => by
    by_cases hv : G v
    · exact h v hv
    · exact detVacEx fun c ⟨hp, heq⟩ => hv (heq ▸ hG c hp)

theorem detLoopDone {o lb : Nat} (cnd : RAMCond numRegs) (Pre : RAMCfg numRegs → Prop)
    (hbr : p[o]? = some (.branch cnd (o + lb + 2)))
    (hInv : ∀ c pc', Pre c → Pre (goto c pc'))
    (hcnd : ∀ c, c.pc = o → Pre c → condHolds c cnd = true) :
    ∃ g, DetB (spec := spec) w M p o (lb + 2) Pre g (fun _ c' => Pre c') 1 := by
  refine ⟨fun c => goto c (o + lb + 2), det_of ?_⟩
  have h0 := (spec_branch (spec := spec) (w := w) (M := M) (o := o) cnd (o + lb + 2) hbr
    (by omega)).mono (Pre' := fun c => c.pc = o ∧ Pre c) (fun _ h => h.1)
    (fun _ _ _ h => h) le_rfl
  have h1 := CodeSpec.widen (lo := o) (hi := o + (lb + 2)) ⟨le_rfl, by omega⟩ h0
    (fun c c' ⟨hc, hp0⟩ h => by
      rw [h, hcnd c hc hp0]; simp only [ite_true, goto_pc, InR]; omega)
  refine (h1.mono (fun _ h => h) ?_ le_rfl).congr_f ?_
  · rintro c c' ⟨hc, hp0⟩ rfl
    rw [hcnd c hc hp0]
    exact ⟨by simp; omega, hInv c _ hp0⟩
  · rintro c ⟨hc, hp0⟩
    simp [hcnd c hc hp0]

theorem detLoopStep {o lb t1 t2 : Nat} (cnd : RAMCond numRegs)
    (Pre Mid Post : RAMCfg numRegs → Prop) {g1 g2 : RAMCfg numRegs → RAMCfg numRegs}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2)))
    (hj : p[o + 1 + lb]? = some (.jump o))
    (hPre : ∀ c pc', Pre c → Pre (goto c pc'))
    (hMid : ∀ c pc', Mid c → Mid (goto c pc'))
    (hcnd : ∀ c, c.pc = o → Pre c → condHolds c cnd = false)
    (hBody : DetB (spec := spec) w M p (o + 1) lb Pre g1 (fun _ c1 => Mid c1) t1)
    (hRest : DetB (spec := spec) w M p o (lb + 2) Mid g2 (fun _ c2 => Post c2) t2) :
    ∃ g, DetB (spec := spec) w M p o (lb + 2) Pre g (fun _ c2 => Post c2) (t1 + 2 + t2) := by
  refine ⟨fun c => g2 (goto (g1 (goto c (o + 1))) o), det_of ?_⟩
  have hBk : BlockSpec (spec := spec) w M p (o + 1) lb Pre (fun _ c1 => Mid c1) t1
      (fun c => pure (some (g1 c))) :=
    hBody.mono (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.2⟩) le_rfl
  have hBJ := jumpAfter hBk hj (by simp only [InR]; omega)
  have hR : CodeSpec (spec := spec) w M p o (o + (lb + 2))
      (fun c => c.pc = o ∧ Mid c) (fun _ c2 => c2.pc = o + (lb + 2) ∧ Post c2) t2
      (fun c => pure (some (g2 c))) :=
    hRest.mono (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.2⟩) le_rfl
  have hC := CodeSpec.seq' (lo := o) (hi := o + (lb + 2)) ⟨by omega, by omega⟩ hBJ hR
    (fun _ _ _ h => by
      obtain ⟨h1, c1, h2, rfl⟩ := h
      exact ⟨h1, hMid c1 o h2⟩)
  have hA := (spec_branch (spec := spec) (w := w) (M := M) (o := o) cnd (o + lb + 2) hbr
    (by omega)).mono (Pre' := fun c => c.pc = o ∧ Pre c) (fun _ h => h.1)
    (fun _ _ _ h => h) le_rfl
  refine ((CodeSpec.seq' ⟨le_rfl, by omega⟩ hA hC ?_).congr_f ?_).mono (fun _ h => h) ?_
    (by omega)
  · rintro c c' ⟨hc, hp0⟩ rfl
    rw [hcnd c hc hp0]
    exact ⟨by simp, hPre c _ hp0⟩
  · rintro c ⟨hc, hp0⟩
    simp [hcnd c hc hp0, obind_pure_some]
  · rintro _ _ _ ⟨_, -, _, -, h⟩
    exact h

theorem detWhileEx {α : Type} {oL lb : Nat} (cnd : RAMCond numRegs)
    (St : α → RAMCfg numRegs → Prop) (meas cost : α → Nat)
    (hbr : p[oL]? = some (.branch cnd (oL + lb + 2)))
    (hjmp : p[oL + 1 + lb]? = some (.jump oL))
    (hgoto : ∀ a c pc', St a c → St a (goto c pc'))
    (hdone : ∀ a, meas a = 0 → 1 ≤ cost a ∧ ∀ c, c.pc = oL → St a c → condHolds c cnd = true)
    (hstep : ∀ a, 0 < meas a →
      (∀ c, c.pc = oL → St a c → condHolds c cnd = false) ∧
      ∃ a' tB gB, meas a' < meas a ∧ tB + 2 + cost a' ≤ cost a ∧
        DetB (spec := spec) w M p (oL + 1) lb (St a) gB (fun _ c' => St a' c') tB)
    (a0 : α) :
    ∃ a_end, meas a_end = 0 ∧
      ∃ g, DetB (spec := spec) w M p oL (lb + 2) (St a0) g (fun _ c' => St a_end c') (cost a0) := by
  suffices hmain : ∀ n (a : α), meas a = n →
      ∃ a_end, meas a_end = 0 ∧
        ∃ g, DetB (spec := spec) w M p oL (lb + 2) (St a) g (fun _ c' => St a_end c') (cost a) from
    hmain (meas a0) a0 rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · obtain ⟨hc1, hcnd0⟩ := hdone a hn
      obtain ⟨gD, hgD⟩ := detLoopDone (spec := spec) (w := w) (M := M) (p := p) cnd (St a) hbr
        (hgoto a) hcnd0
      exact ⟨a, hn, gD, hgD.mono' (fun _ h => h) (fun _ _ _ h => h) hc1⟩
    · obtain ⟨hcndF, a', tB, gB, hlt, hcost, hgB⟩ := hstep a (hn ▸ hpos)
      obtain ⟨a_end, hend0, gR, hgR⟩ := ih (meas a') (hn ▸ hlt) a' rfl
      obtain ⟨gS, hgS⟩ := detLoopStep cnd (St a) (St a') (St a_end) hbr hjmp
        (hgoto a) (hgoto a') hcndF hgB hgR
      exact ⟨a_end, hend0, gS, hgS.mono' (fun _ h => h) (fun _ _ _ h => h) hcost⟩

end DetCombinators

end Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore
