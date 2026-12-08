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

/-!
# Composable `DetB` Word-RAM Micro-Template & Continuation WP Engine (`AutoCodec/Micro`)

Untrusted, proof-only, `std3`-axiom-clean foundational engine for `Compile/AutoCodec/**` and
`Compile/Templates/**`:

1. **`Fits`, `RAMData`, `Function.update`, `AgreeOn`, & `Repr` frame lemmas** (§1).
2. **Reflective register, store, & `SmallP` checkers** (§2):
   `NoStore`, `AvoidRegs`, `OnlyWrites`, `RegOnlyAvoid`, `maxFields`.
3. **Structured `iteCode` & Algebraic `BlockAt` splitters** (§3): `iteCode`, `iteCode_length`,
   `blkAt`, `blkSplit`, `blkSplitEq`, `cons_head`, `cons_tail`, `loopParts`.
4. **Weakest-Precondition Continuation Engine `DetAt`** (§4):
   `DetAt w M p o L c Post T` eliminates manual intermediate `Mid₁, Mid₂, ...` predicates,
   `detLiftEx` wrappers, `recParam0`, and nested `detSeqEx` chains via continuation-style
   `detAt_intro`, `detAt_seq`, `detAt_straight`, `detAt_step`, `detAt_step_det`, `detAt_done`,
   and `detAt_while`.
5. **Verified atomic Word-RAM micro-combinators** (§5): `detAt_const`, `detAt_copy`, `detAt_bin`,
   `detAt_load`, `detAt_store`, `detAt_addConst`, `detAt_ldOff`, `detAt_stOff`.
6. **Classic existential `DetB` combinators** (§6): `detStraightLen`, `detSeqEx`, `detLiftEx`,
   `detLiftExT`, `detMonoEx`, `detParamEx`, `detParamWit`, `detParamGuard`, `detVacEx`,
   `detLoopDone`, `detLoopStep`, `detWhileEx`.
7. **Shared BitVec-64 varint helpers & `micro_simp`** (§7): `bv64_or_chunk`, `bv64_or_tenth`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.AutoCodec.Micro

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond
  Fits)
open _root_.ReductionDsl (Sig Ty)
open Computational.Proofs.WordRAM.RamLib.Run (InR obind_pure_some)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_pc condHolds spec_branch)
open Computational.Proofs.WordRAM.RamLib.Control (jumpAfter)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs Repr)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_queries
  execs_cons execs_nil AgreeOn Repr_stable)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_of det_straight
  det_seq det_ite_true det_ite_false det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (det_param DetB.len_eq)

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

/-! ## §2. Reflective Register, Store, `0`-Query, `0`-Halt, & `SmallP` Checkers -/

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
    exact (execs_onlyWrites allowed is (exec i c) h.2 x hx).trans
      (exec_onlyWrites allowed i c h.1 x hx)

theorem execs_regOnly (avoid : List (Fin r)) (is : List (RAMInstr r)) (c : RAMCfg r)
    (h : RegOnlyAvoid avoid is = true) :
    (execs is c).data.mem = c.data.mem ∧ ∀ x ∈ avoid, (execs is c).data.regs x = c.data.regs x := by
  simp only [RegOnlyAvoid, Bool.and_eq_true] at h
  exact ⟨execs_noStore is c h.1, execs_avoidRegs avoid is c h.2⟩

end RegMemFrame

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

/-! ## §3. Structured `iteCode` & Algebraic `BlockAt` Splitters -/

/-- Relocatable `if cnd then t else e` Word-RAM block placed at offset `o`. -/
@[expose] def iteCode (cnd : RAMCond numRegs) (e t : List (RAMInstr numRegs)) (o : Nat) :
    List (RAMInstr numRegs) :=
  .branch cnd (o + e.length + 2) :: (e ++ (.jump (o + (e.length + 2 + t.length)) :: t))

@[simp] theorem iteCode_length (cnd : RAMCond numRegs) (e t : List (RAMInstr numRegs)) (o : Nat) :
    (iteCode cnd e t o).length = e.length + 2 + t.length := by simp [iteCode]; omega

section BlockSplit

variable {p : RAMProgram numRegs}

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

theorem cons_head {i : RAMInstr numRegs} {is : List (RAMInstr numRegs)} {o : Nat}
    (hb : BlockAt p o (i :: is)) : BlockAt p o [i] :=
  (hb : BlockAt p o ([i] ++ is)).left

theorem cons_tail {i : RAMInstr numRegs} {is : List (RAMInstr numRegs)} {o : Nat}
    (hb : BlockAt p o (i :: is)) : BlockAt p (o + 1) is := by
  have hb' : BlockAt p o ([i] ++ is) := hb
  exact hb'.right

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

end BlockSplit

/-! ## §4. Classic Existential `DetB` Combinators -/

section DetCombinators

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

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

theorem detVacEx {o l t : Nat} {Pre : RAMCfg numRegs → Prop}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    (hF : ∀ c, Pre c → False) :
    ∃ g, DetB (spec := spec) w M p o l Pre g Q t :=
  ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) o l t id (fun _ _ => False)).mono'
    hF (fun _ _ _ h => h.elim) le_rfl⟩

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

/-! ## §5. Continuation-Style Weakest-Precondition Engine (`DetAt`) -/

section DetAtEngine

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

/-- Weakest-precondition continuation judgment for a deterministic Word-RAM block `p[o .. o+L)`
starting from concrete configuration `c` and ending in any configuration satisfying `Post` within
`T` steps. Eliminates intermediate `Mid` predicates, `recParam0`, and `detLiftEx` boilerplate. -/
abbrev DetAt (w : Nat) (M : RAMMacros) (p : RAMProgram numRegs) (o L : Nat)
    (c : RAMCfg numRegs) (Post : RAMCfg numRegs → Prop) (T : Nat) : Prop :=
  ∃ g, DetB (spec := spec) w M p o L (fun s => s = c) g (fun _ c' => Post c') T

/-- Enter `DetAt` WP mode from any relational `∃ g, DetB w M p o L Pre g Q T` goal. -/
theorem detAt_intro {o L T : Nat} {Pre : RAMCfg numRegs → Prop}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    (h : ∀ c, Pre c → DetAt (spec := spec) w M p o L c (Q c) T) :
    ∃ g, DetB (spec := spec) w M p o L Pre g Q T :=
  det_param Pre id (fun c0 s => Pre s ∧ s = c0) Q (fun _ hc => ⟨hc, rfl⟩) fun c0 => by
    by_cases hP : Pre c0
    · obtain ⟨g, hg⟩ := h c0 hP
      exact ⟨g, hg.mono' (fun _ hs => hs.2) (fun _ _ ⟨_, hsc⟩ hq _ => hsc ▸ hq) le_rfl⟩
    · exact detVacEx fun _ ⟨hPs, hsc⟩ => hP (hsc ▸ hPs)

/-- Enter `DetAt` WP mode while also exposing `hpc : c.pc = o`. -/
theorem detAt_intro_pc {o L T : Nat} {Pre : RAMCfg numRegs → Prop}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    (h : ∀ c, c.pc = o → Pre c → DetAt (spec := spec) w M p o L c (Q c) T) :
    ∃ g, DetB (spec := spec) w M p o L Pre g Q T :=
  det_param Pre id (fun c0 s => Pre s ∧ s = c0) Q (fun _ hc => ⟨hc, rfl⟩) fun c0 => by
    by_cases hP : c0.pc = o ∧ Pre c0
    · obtain ⟨g, hg⟩ := h c0 hP.1 hP.2
      exact ⟨g, hg.mono' (fun _ hs => hs.2) (fun _ _ ⟨_, hsc⟩ hq _ => hsc ▸ hq) le_rfl⟩
    · exact ⟨id, {
        run := fun _ ⟨hsPc, hPs, hsc⟩ => absurd ⟨hsc ▸ hsPc, hsc ▸ hPs⟩ hP
        post := fun _ ⟨hsPc, hPs, hsc⟩ => absurd ⟨hsc ▸ hsPc, hsc ▸ hPs⟩ hP }⟩

/-- Close an empty (`L = 0`) `DetAt` goal directly from `Post c`. -/
theorem detAt_done {o T : Nat} {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hPost : Post c) :
    DetAt (spec := spec) w M p o 0 c Post T :=
  ⟨execs [], (det_straight (spec := spec) (w := w) (M := M) (p := p) [] o (fun _ h => nomatch h)).mono'
    (fun _ _ => trivial) (fun _ _ hsc _ => hsc ▸ hPost) (Nat.zero_le _)⟩

/-- Monotonicity of `DetAt` in postcondition, length, and step budget. -/
theorem detAt_mono {o L L' T T' : Nat} {c : RAMCfg numRegs} {Post Post' : RAMCfg numRegs → Prop}
    (h : DetAt (spec := spec) w M p o L c Post T)
    (hPost : ∀ c', Post c' → Post' c')
    (hL : L = L' := by omega) (hT : T ≤ T' := by omega) :
    DetAt (spec := spec) w M p o L' c Post' T' := by
  subst hL
  obtain ⟨g, hg⟩ := h
  exact ⟨g, hg.mono' (fun _ h => h) (fun _ _ _ hq => hPost _ hq) hT⟩

/-- Re-index offset, length, and step budget of a `DetAt` goal via `omega`. -/
theorem detAt_reidx {o o' L L' T T' : Nat} {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (h : DetAt (spec := spec) w M p o' L' c Post T')
    (ho : o = o' := by omega) (hL : L = L' := by omega) (hT : T' ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T := by
  subst ho; subst hL
  exact detAt_mono h (fun _ h => h) rfl hT

/-- WP bind rule: compose any head block `o..o+la` with its continuation `o+la..o+L` with ZERO
intermediate `Mid` predicate! -/
theorem detAt_seq {o la L tA T : Nat} {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (h : DetAt (spec := spec) w M p o la c
      (fun c1 => DetAt (spec := spec) w M p (o + la) (L - la) c1 Post (T - tA)) tA)
    (hla : la ≤ L := by omega) (htA : tA ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T := by
  have hCont : ∃ gB, DetB (spec := spec) w M p (o + la) (L - la)
      (fun c1 => DetAt (spec := spec) w M p (o + la) (L - la) c1 Post (T - tA))
      gB (fun _ c' => Post c') (T - tA) :=
    detAt_intro (fun _ hc1 => hc1)
  exact detSeqEx h hCont rfl (by omega) (by omega)

/-- Advance a straight-line prefix `code` on a `DetAt` goal, binding the next state to
`execs code c` with ZERO intermediate `Mid` predicate. -/
theorem detAt_straight {o o1 la L T : Nat} {code : List (RAMInstr numRegs)}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o1 code)
    (hsafe : SafeAll w code c)
    (hCont : DetAt (spec := spec) w M p (o1 + la) (L - la) (execs code c) Post (T - la))
    (hla : code.length = la := by first | rfl | (simp; try omega))
    (ho : o1 = o := by omega)
    (hL : la ≤ L := by omega) (hT : la ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T := by
  subst ho
  have h1 : DetAt (spec := spec) w M p o1 la c (fun c1 => c1 = execs code c) la :=
    ⟨execs code, (detStraightLen code o1 la hb hla).mono'
      (fun s hsc => hsc ▸ hsafe) (fun _ _ hsc _ => hsc ▸ rfl) le_rfl⟩
  exact detSeqEx h1 hCont rfl (by omega) (by omega)

/-- Close a terminal straight-line `DetAt` goal directly. -/
theorem detAt_straight_end {o o1 L T : Nat} {code : List (RAMInstr numRegs)}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o1 code)
    (hsafe : SafeAll w code c)
    (hPost : Post (execs code c))
    (hL : code.length = L := by first | rfl | (simp; try omega))
    (ho : o1 = o := by omega)
    (hT : L ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T := by
  subst ho
  exact ⟨execs code, (detStraightLen code o1 L hb hL).mono'
    (fun _ hsc => hsc ▸ hsafe) (fun _ _ hsc _ => hsc ▸ hPost) hT⟩

/-- Advance any existential `∃ gA, DetB w M p o1 la PreA gA QA tA` step lemma on a `DetAt` goal. -/
theorem detAt_step {o o1 la L tA T : Nat} {c : RAMCfg numRegs}
    {PreA : RAMCfg numRegs → Prop} {QA : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {Post : RAMCfg numRegs → Prop}
    (hA : ∃ gA, DetB (spec := spec) w M p o1 la PreA gA QA tA)
    (hPreA : PreA c)
    (hCont : ∀ c1, QA c c1 → DetAt (spec := spec) w M p (o1 + la) (L - la) c1 Post (T - tA))
    (ho : o1 = o := by omega) (hla : la ≤ L := by omega) (htA : tA ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T := by
  subst ho
  obtain ⟨gA, hgA⟩ := hA
  have h1 : DetAt (spec := spec) w M p o1 la c (fun c1 => QA c c1) tA :=
    ⟨gA, hgA.mono' (fun s hsc => hsc ▸ hPreA) (fun _ _ hsc hq => hsc ▸ hq) le_rfl⟩
  have h2 : ∃ gB, DetB (spec := spec) w M p (o1 + la) (L - la) (fun c1 => QA c c1)
      gB (fun _ c' => Post c') (T - tA) :=
    detAt_intro hCont
  exact detSeqEx h1 h2 rfl (by omega) (by omega)

/-- Advance any plain `DetB w M p o1 la PreA gA QA tA` step lemma on a `DetAt` goal. -/
theorem detAt_step_det {o o1 la L tA T : Nat} {c : RAMCfg numRegs}
    {PreA : RAMCfg numRegs → Prop} {gA : RAMCfg numRegs → RAMCfg numRegs}
    {QA : RAMCfg numRegs → RAMCfg numRegs → Prop} {Post : RAMCfg numRegs → Prop}
    (hA : DetB (spec := spec) w M p o1 la PreA gA QA tA)
    (hPreA : PreA c)
    (hCont : ∀ c1, QA c c1 → DetAt (spec := spec) w M p (o1 + la) (L - la) c1 Post (T - tA))
    (ho : o1 = o := by omega) (hla : la ≤ L := by omega) (htA : tA ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T :=
  detAt_step ⟨gA, hA⟩ hPreA hCont ho hla htA

/-- Terminal existential `DetB` step (`la = L`, `tA ≤ T`) on a `DetAt` goal. -/
theorem detAt_step_end {o o1 la L tA T : Nat} {c : RAMCfg numRegs}
    {PreA : RAMCfg numRegs → Prop} {QA : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {Post : RAMCfg numRegs → Prop}
    (hA : ∃ gA, DetB (spec := spec) w M p o1 la PreA gA QA tA)
    (hPreA : PreA c)
    (hPost : ∀ c1, QA c c1 → Post c1)
    (ho : o1 = o := by omega) (hL : la = L := by omega) (htA : tA ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T := by
  subst ho; subst hL
  obtain ⟨gA, hgA⟩ := hA
  exact ⟨gA, hgA.mono' (fun s hsc => hsc ▸ hPreA) (fun _ _ hsc hq => hPost _ (hsc ▸ hq)) htA⟩

/-- Terminal plain `DetB` step (`la = L`, `tA ≤ T`) on a `DetAt` goal. -/
theorem detAt_step_det_end {o o1 la L tA T : Nat} {c : RAMCfg numRegs}
    {PreA : RAMCfg numRegs → Prop} {gA : RAMCfg numRegs → RAMCfg numRegs}
    {QA : RAMCfg numRegs → RAMCfg numRegs → Prop} {Post : RAMCfg numRegs → Prop}
    (hA : DetB (spec := spec) w M p o1 la PreA gA QA tA)
    (hPreA : PreA c)
    (hPost : ∀ c1, QA c c1 → Post c1)
    (ho : o1 = o := by omega) (hL : la = L := by omega) (htA : tA ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T :=
  detAt_step_end ⟨gA, hA⟩ hPreA hPost ho hL htA

/-- Terminal loop-exit step on `DetAt` (ZERO `Pre` / `hGoto` boilerplate!). -/
theorem detAt_loop_done {o lb L T : Nat} {cnd : RAMCond numRegs}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2)))
    (hcnd : condHolds c cnd = true)
    (hPost : Post (goto c (o + lb + 2)))
    (hL : lb + 2 = L := by omega) (hT : 1 ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T := by
  subst hL
  refine ⟨fun s => goto s (o + lb + 2), det_of ?_⟩
  have hB0 := (spec_branch (spec := spec) (w := w) (M := M) (o := o) cnd (o + lb + 2) hbr
    (by omega)).mono (Pre' := fun s => s.pc = o ∧ s = c)
    (Post' := fun _ c' => c'.pc = o + (lb + 2) ∧ Post c')
    (fun _ h => h.1)
    (fun s c' ⟨_, hsc⟩ hc' => by
      subst hsc
      simp only [hcnd, ↓reduceIte] at hc'
      subst hc'
      exact ⟨by simp [goto]; omega, hPost⟩)
    hT
  have hB : BlockSpec (spec := spec) w M p o (lb + 2) (fun s => s = c)
      (fun _ c' => Post c') T
      (fun s => pure (some (goto s (if condHolds s cnd then o + lb + 2 else o + 1)))) :=
    CodeSpec.widen (lo := o) (hi := o + (lb + 2)) ⟨le_rfl, by omega⟩ hB0
      (fun _ _ _ ⟨hpc', _⟩ => by simp only [InR]; omega)
  exact hB.congr_f fun s ⟨_, hsc⟩ => by subst hsc; simp [hcnd]

/-- Single-iteration loop unfolding step on `DetAt` (ZERO `Mid` / `hGoto` boilerplate!). -/
theorem detAt_loop_step {o lb L tB T : Nat} {cnd : RAMCond numRegs}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2)))
    (hjmp : p[o + 1 + lb]? = some (.jump o))
    (hcnd : condHolds c cnd = false)
    (hBody : DetAt (spec := spec) w M p (o + 1) lb (goto c (o + 1))
      (fun c1 => DetAt (spec := spec) w M p o (lb + 2) (goto c1 o) Post (T - (tB + 2))) tB)
    (hL : lb + 2 = L := by omega) (hT : tB + 2 ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T := by
  subst hL
  obtain ⟨gB, hgB⟩ := hBody
  have hR0 : ∃ gR, DetB (spec := spec) w M p o (lb + 2)
      (fun s => DetAt (spec := spec) w M p o (lb + 2) s Post (T - (tB + 2)))
      gR (fun _ c2 => Post c2) (T - (tB + 2)) :=
    detAt_intro (fun _ hs => hs)
  obtain ⟨gR, hgR⟩ := hR0
  refine ⟨fun s => gR (goto (gB (goto s (o + 1))) o), det_of ?_⟩
  have hBk : BlockSpec (spec := spec) w M p (o + 1) lb (fun s => s = goto c (o + 1))
      (fun _ c1 => DetAt (spec := spec) w M p o (lb + 2) (goto c1 o) Post (T - (tB + 2))) tB
      (fun s => pure (some (gB s))) :=
    hgB.mono (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.2⟩) le_rfl
  have hBJ := jumpAfter hBk hjmp (by simp only [InR]; omega)
  have hR : CodeSpec (spec := spec) w M p o (o + (lb + 2))
      (fun s => s.pc = o ∧ DetAt (spec := spec) w M p o (lb + 2) s Post (T - (tB + 2)))
      (fun _ c2 => c2.pc = o + (lb + 2) ∧ Post c2) (T - (tB + 2))
      (fun s => pure (some (gR s))) :=
    hgR.mono (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.2⟩) le_rfl
  have hC := CodeSpec.seq' (lo := o) (hi := o + (lb + 2)) ⟨by omega, by omega⟩ hBJ hR
    (fun _ _ _ h => by obtain ⟨h1, c1, h2, rfl⟩ := h; exact ⟨h1, h2⟩)
  have hA := (spec_branch (spec := spec) (w := w) (M := M) (o := o) cnd (o + lb + 2) hbr
    (by omega)).mono (Pre' := fun s => s.pc = o ∧ s = c) (fun _ h => h.1)
    (fun _ _ _ h => h) le_rfl
  have hFinal : CodeSpec (spec := spec) w M p o (o + (lb + 2))
      (fun s => s.pc = o ∧ s = c)
      (fun _ c2 => c2.pc = o + (lb + 2) ∧ Post c2) T
      (fun s => pure (some (gR (goto (gB (goto s (o + 1))) o)))) :=
    ((CodeSpec.seq' ⟨le_rfl, by omega⟩ hA hC (by
        rintro s _ ⟨_, rfl⟩ rfl
        rw [hcnd]
        exact ⟨by simp [goto], rfl⟩)).congr_f (by
        rintro s ⟨_, rfl⟩
        simp [hcnd, obind_pure_some])).mono (fun _ h => h)
      (by rintro _ _ _ ⟨_, -, _, -, h⟩; exact h) (by omega)
  exact hFinal

/-- While-loop combinator inside `DetAt` (eliminates `det_while_ex` + `detLiftEx` + `detSeqEx`). -/
theorem detAt_while {α : Type} {o oL lb L T : Nat} {c : RAMCfg numRegs}
    (cnd : RAMCond numRegs) (St : α → RAMCfg numRegs → Prop) (meas cost : α → Nat)
    {Post : RAMCfg numRegs → Prop}
    (hbr : p[oL]? = some (.branch cnd (oL + lb + 2)))
    (hjmp : p[oL + 1 + lb]? = some (.jump oL))
    (hgoto : ∀ a c pc', St a c → St a (goto c pc'))
    (a0 : α) (hSt0 : St a0 c)
    (hdone : ∀ a, meas a = 0 → 1 ≤ cost a ∧ ∀ c', c'.pc = oL → St a c' → condHolds c' cnd = true)
    (hstep : ∀ a, 0 < meas a →
      (∀ c', c'.pc = oL → St a c' → condHolds c' cnd = false) ∧
      ∃ a' tB, meas a' < meas a ∧ tB + 2 + cost a' ≤ cost a ∧
        ∀ c', St a c' → DetAt (spec := spec) w M p (oL + 1) lb c' (St a') tB)
    (hCont : ∀ a_end c1, meas a_end = 0 → St a_end c1 →
      DetAt (spec := spec) w M p (oL + (lb + 2)) (L - (lb + 2)) c1 Post (T - cost a0))
    (ho : oL = o := by omega) (hL : lb + 2 ≤ L := by omega) (hT : cost a0 ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T := by
  subst ho
  have hWh := detWhileEx (spec := spec) (w := w) (M := M) (p := p) cnd St meas cost hbr hjmp hgoto
    hdone (fun a hpos => by
      obtain ⟨hcnd, a', tB, hlt, hcost, hB⟩ := hstep a hpos
      obtain ⟨gB, hgB⟩ := detAt_intro hB
      exact ⟨hcnd, a', tB, gB, hlt, hcost, hgB⟩) a0
  obtain ⟨a_end, hm0, gL, hgL⟩ := hWh
  exact detAt_step ⟨gL, hgL⟩ hSt0 (fun c1 hS1 => hCont a_end c1 hm0 hS1) rfl hL hT

/-- Raw two-way `branch / armE / jump / armT` true-arm `DetAt` step (`+2` cycles, zero `Templates` imports). -/
theorem detAt_rawIte_true {o le lt L T : Nat} {cnd : RAMCond numRegs}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hcnd : condHolds c cnd = true)
    (hT : DetAt (spec := spec) w M p (o + le + 2) lt (goto c (o + le + 2)) Post (T - 2))
    (hL : le + 2 + lt = L := by omega) (hT2 : 2 ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T := by
  subst hL; obtain ⟨gT, hgT⟩ := hT
  exact ⟨_, (det_ite_true cnd hbr hj hgT (fun s _ hs => by rwa [hs]) (fun s _ hs => by rw [hs])).mono'
    (fun _ h => h) (fun _ _ _ h => h) (by omega)⟩

/-- Raw two-way `branch / armE / jump / armT` false-arm `DetAt` step (`+2` cycles, zero `Templates` imports). -/
theorem detAt_rawIte_false {o le lt L T : Nat} {cnd : RAMCond numRegs}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hcnd : condHolds c cnd = false)
    (hE : DetAt (spec := spec) w M p (o + 1) le (goto c (o + 1)) (fun c' => Post (goto c' (o + (le + 2 + lt)))) (T - 2))
    (hL : le + 2 + lt = L := by omega) (hT2 : 2 ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T := by
  subst hL; obtain ⟨gE, hgE⟩ := hE
  exact ⟨_, (det_ite_false cnd hbr hj hgE (fun s _ hs => by rwa [hs]) (fun s _ hs => by rw [hs])).mono'
    (fun _ h => h) (fun _ _ _ h => h) (by omega)⟩

/-- Raw two-way branch case-split on a decidable proposition `P` (`condHolds c cnd = decide P`). -/
theorem detAt_rawIte_cases (P : Prop) [Decidable P] {o le lt L T : Nat} {cnd : RAMCond numRegs}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hcnd : condHolds c cnd = decide P)
    (hT : P → DetAt (spec := spec) w M p (o + le + 2) lt (goto c (o + le + 2)) Post (T - 2))
    (hE : ¬ P → DetAt (spec := spec) w M p (o + 1) le (goto c (o + 1)) (fun c' => Post (goto c' (o + (le + 2 + lt)))) (T - 2))
    (hL : le + 2 + lt = L := by omega) (hT2 : 2 ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T := by
  by_cases hP : P
  · exact detAt_rawIte_true hbr hj (by rw [hcnd, decide_eq_true hP]) (hT hP) hL hT2
  · exact detAt_rawIte_false hbr hj (by rw [hcnd, decide_eq_false hP]) (hE hP) hL hT2

/-- Non-terminal raw two-way true-arm `DetAt` step with continuation. -/
theorem detAt_rawIte_true_seq {o le lt lIte L tT T : Nat} {cnd : RAMCond numRegs}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hcnd : condHolds c cnd = true)
    (hT : DetAt (spec := spec) w M p (o + le + 2) lt (goto c (o + le + 2))
      (fun c1 => DetAt (spec := spec) w M p (o + lIte) (L - lIte) c1 Post (T - (tT + 2))) tT)
    (hlIte : le + 2 + lt = lIte := by omega) (hL : lIte ≤ L := by omega) (hT2 : tT + 2 ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T :=
  detAt_seq (la := lIte) (tA := tT + 2) (detAt_rawIte_true hbr hj hcnd (by simpa using hT) hlIte (by omega)) hL hT2

/-- Non-terminal raw two-way false-arm `DetAt` step with continuation. -/
theorem detAt_rawIte_false_seq {o le lt lIte L tE T : Nat} {cnd : RAMCond numRegs}
    {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hcnd : condHolds c cnd = false)
    (hE : DetAt (spec := spec) w M p (o + 1) le (goto c (o + 1))
      (fun c1 => DetAt (spec := spec) w M p (o + lIte) (L - lIte) (goto c1 (o + lIte)) Post (T - (tE + 2))) tE)
    (hlIte : le + 2 + lt = lIte := by omega) (hL : lIte ≤ L := by omega) (hT2 : tE + 2 ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T :=
  detAt_seq (la := lIte) (tA := tE + 2)
    (detAt_rawIte_false hbr hj hcnd (by simpa only [hlIte, Nat.add_sub_cancel] using hE) hlIte (by omega)) hL hT2

end DetAtEngine

/-! ## §6. Verified Atomic Word-RAM Micro-Combinators (`DetAt`) -/

section AtomicMicro

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

/-- Single `.const d v` step on `DetAt`. -/
theorem detAt_const {o L T : Nat} (d : Fin numRegs) (v : Nat) {c : RAMCfg numRegs}
    {Post : RAMCfg numRegs → Prop} (hb : BlockAt p o [.const d v]) (hFit : Fits w v)
    (hCont : DetAt (spec := spec) w M p (o + 1) (L - 1) (exec (.const d v) c) Post (T - 1))
    (hL : 1 ≤ L := by omega) (hT : 1 ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T :=
  detAt_straight hb ⟨hFit, trivial⟩ (by simpa [execs_cons, execs_nil] using hCont) rfl rfl hL hT

/-- Single `.copy d s` step on `DetAt`. -/
theorem detAt_copy {o L T : Nat} (d s : Fin numRegs) {c : RAMCfg numRegs}
    {Post : RAMCfg numRegs → Prop} (hb : BlockAt p o [.copy d s])
    (hCont : DetAt (spec := spec) w M p (o + 1) (L - 1) (exec (.copy d s) c) Post (T - 1))
    (hL : 1 ≤ L := by omega) (hT : 1 ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T :=
  detAt_straight hb ⟨trivial, trivial⟩ (by simpa [execs_cons, execs_nil] using hCont) rfl rfl hL hT

/-- Single `.bin op d a b` step on `DetAt`. -/
theorem detAt_bin {o L T : Nat} (op : RAMBinOp) (d a b : Fin numRegs) {c : RAMCfg numRegs}
    {Post : RAMCfg numRegs → Prop} (hb : BlockAt p o [.bin op d a b])
    (hFit : Fits w (op.eval (c.data.regs a) (c.data.regs b)))
    (hCont : DetAt (spec := spec) w M p (o + 1) (L - 1) (exec (.bin op d a b) c) Post (T - 1))
    (hL : 1 ≤ L := by omega) (hT : 1 ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T :=
  detAt_straight hb ⟨hFit, trivial⟩ (by simpa [execs_cons, execs_nil] using hCont) rfl rfl hL hT

/-- Single `.load d a` step on `DetAt`. -/
theorem detAt_load {o L T : Nat} (d a : Fin numRegs) {c : RAMCfg numRegs}
    {Post : RAMCfg numRegs → Prop} (hb : BlockAt p o [.load d a])
    (hCont : DetAt (spec := spec) w M p (o + 1) (L - 1) (exec (.load d a) c) Post (T - 1))
    (hL : 1 ≤ L := by omega) (hT : 1 ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T :=
  detAt_straight hb ⟨trivial, trivial⟩ (by simpa [execs_cons, execs_nil] using hCont) rfl rfl hL hT

/-- Single `.store a s` step on `DetAt`. -/
theorem detAt_store {o L T : Nat} (a s : Fin numRegs) {c : RAMCfg numRegs}
    {Post : RAMCfg numRegs → Prop} (hb : BlockAt p o [.store a s])
    (hCont : DetAt (spec := spec) w M p (o + 1) (L - 1) (exec (.store a s) c) Post (T - 1))
    (hL : 1 ≤ L := by omega) (hT : 1 ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T :=
  detAt_straight hb ⟨trivial, trivial⟩ (by simpa [execs_cons, execs_nil] using hCont) rfl rfl hL hT

/-- Add constant micro-template `[.const tmp k, .bin .add dst dst tmp]` (`2` instrs). -/
theorem detAt_addConst {o L T : Nat} (tmp dst : Fin numRegs) (k : Nat) {c : RAMCfg numRegs}
    {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o [.const tmp k, .bin .add dst dst tmp])
    (hne : dst ≠ tmp) (hk : Fits w k) (hsum : Fits w (c.data.regs dst + k))
    (hCont : DetAt (spec := spec) w M p (o + 2) (L - 2)
      (execs [.const tmp k, .bin .add dst dst tmp] c) Post (T - 2))
    (hL : 2 ≤ L := by omega) (hT : 2 ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T :=
  detAt_straight hb (by
    simp only [SafeAll, Safe, exec, RAMBinOp.eval, set_regs,
      Function.update_self, Function.update_of_ne hne, and_true]
    exact ⟨hk, hsum⟩) hCont rfl rfl hL hT

/-- Load from `[base + off]` via `[.const tmp off, .bin .add tmp base tmp, .load dst tmp]` (`3` instrs). -/
theorem detAt_ldOff {o L T : Nat} (tmp base dst : Fin numRegs) (off : Nat) {c : RAMCfg numRegs}
    {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o [.const tmp off, .bin .add tmp base tmp, .load dst tmp])
    (hne : base ≠ tmp) (hoff : Fits w off) (haddr : Fits w (c.data.regs base + off))
    (hCont : DetAt (spec := spec) w M p (o + 3) (L - 3)
      (execs [.const tmp off, .bin .add tmp base tmp, .load dst tmp] c) Post (T - 3))
    (hL : 3 ≤ L := by omega) (hT : 3 ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T :=
  detAt_straight hb (by
    simp only [SafeAll, Safe, exec, RAMBinOp.eval, set_regs,
      Function.update_self, Function.update_of_ne hne, and_true]
    exact ⟨hoff, haddr⟩) hCont rfl rfl hL hT

/-- Store `src` into `[base + off]` via `[.const tmp off, .bin .add tmp base tmp, .store tmp src]` (`3` instrs). -/
theorem detAt_stOff {o L T : Nat} (tmp base src : Fin numRegs) (off : Nat) {c : RAMCfg numRegs}
    {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o [.const tmp off, .bin .add tmp base tmp, .store tmp src])
    (hneB : base ≠ tmp) (hoff : Fits w off) (haddr : Fits w (c.data.regs base + off))
    (hCont : DetAt (spec := spec) w M p (o + 3) (L - 3)
      (execs [.const tmp off, .bin .add tmp base tmp, .store tmp src] c) Post (T - 3))
    (hL : 3 ≤ L := by omega) (hT : 3 ≤ T := by omega) :
    DetAt (spec := spec) w M p o L c Post T :=
  detAt_straight hb (by
    simp only [SafeAll, Safe, exec, RAMBinOp.eval, set_regs,
      Function.update_self, Function.update_of_ne hneB, and_true]
    exact ⟨hoff, haddr⟩) hCont rfl rfl hL hT

end AtomicMicro

/-! ## §7. Shared Varint BitVec-64 Accumulation Helpers & `micro_simp` -/

section SharedVarint

theorem bv64_or_chunk {acc b vi : Nat} (hacc : acc < 2 ^ 64) (hvi : vi < 9) :
    (BitVec.ofNat 64 acc |||
      (((BitVec.ofNat 8 b &&& 0x7f#8).zeroExtend 64) <<< (vi * 7))) =
      BitVec.ofNat 64 (acc ||| ((b &&& 127) <<< (vi * 7))) ∧
    acc ||| ((b &&& 127) <<< (vi * 7)) < 2 ^ 64 := by
  have hb7 : (b &&& 127) ≤ 127 := Nat.and_le_right
  have hsh_lt : (b &&& 127) <<< (vi * 7) < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    have hp : 2 ^ (vi * 7) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc (b &&& 127) * 2 ^ (vi * 7) ≤ 127 * 2 ^ 56 := Nat.mul_le_mul hb7 hp
      _ < 2 ^ 64 := by norm_num
  have hor_lt : acc ||| ((b &&& 127) <<< (vi * 7)) < 2 ^ 64 := Nat.or_lt_two_pow hacc hsh_lt
  refine ⟨?_, hor_lt⟩
  apply BitVec.eq_of_toNat_eq
  have h127 : (0x7f#8 : BitVec 8) = 127#8 := rfl
  rw [h127, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc,
    BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  have hmod8 : (b % 2 ^ 8) &&& 127 = b &&& 127 := by
    rw [show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.and_two_pow_sub_one_eq_mod, ← Nat.mod_mod_of_dvd b (show 2 ^ 7 ∣ 2 ^ 8 by decide)]
  change (acc ||| ((((b % 256) &&& 127) % 2 ^ 64) <<< (vi * 7)) % 2 ^ 64) =
    (acc ||| ((b &&& 127) <<< (vi * 7))) % 2 ^ 64
  rw [show (256 : Nat) = 2 ^ 8 from rfl, hmod8,
    Nat.mod_eq_of_lt (by omega : b &&& 127 < 2 ^ 64),
    Nat.mod_eq_of_lt hsh_lt, Nat.mod_eq_of_lt hor_lt]

theorem bv64_or_tenth {acc b : Nat} (hacc : acc < 2 ^ 64) (hb : b ≤ 1) :
    (BitVec.ofNat 64 acc |||
      (((BitVec.ofNat 8 b &&& 0x7f#8).zeroExtend 64) <<< 63)) =
      BitVec.ofNat 64 (acc ||| (b <<< 63)) ∧
    acc ||| (b <<< 63) < 2 ^ 64 := by
  have hsh_lt : b <<< 63 < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    calc b * 2 ^ 63 ≤ 1 * 2 ^ 63 := Nat.mul_le_mul_right _ hb
      _ < 2 ^ 64 := by norm_num
  have hor_lt : acc ||| (b <<< 63) < 2 ^ 64 := Nat.or_lt_two_pow hacc hsh_lt
  refine ⟨?_, hor_lt⟩
  apply BitVec.eq_of_toNat_eq
  have h127 : (0x7f#8 : BitVec 8) = 127#8 := rfl
  rw [h127, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc,
    BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  have hbm : (b % 256) &&& 127 = b := by
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> decide
  change (acc ||| ((((b % 256) &&& 127) % 2 ^ 64) <<< 63) % 2 ^ 64) =
    (acc ||| (b <<< 63)) % 2 ^ 64
  rw [hbm, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt hsh_lt,
    Nat.mod_eq_of_lt hor_lt]

end SharedVarint

/-- Straight-line evaluation simplifier usable below `Templates/SpqrAssemble` (zero `Templates` imports). -/
macro "micro_simp" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp +decide only [
    Computational.Proofs.WordRAM.Compile.Prims.SafeAll,
    Computational.Proofs.WordRAM.Compile.Prims.Safe,
    Computational.Proofs.WordRAM.Compile.Prims.execs_cons,
    Computational.Proofs.WordRAM.Compile.Prims.execs_nil,
    Computational.Proofs.WordRAM.Compile.Prims.execs_queries,
    Computational.Proofs.WordRAM.Compile.Prims.exec_queries,
    Computational.Proofs.WordRAM.Compile.Prims.exec,
    Computational.Proofs.WordRAM.RamLib.Instr.goto,
    MainSecurity.RAMBinOp.eval,
    Computational.Proofs.WordRAM.Compile.MacroWord.Nav.set_regs,
    Computational.Proofs.WordRAM.Compile.MacroWord.Nav.set_mem,
    Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.ramData_mk_regs,
    Computational.Proofs.WordRAM.Compile.AutoCodec.Micro.ramData_mk_mem,
    List.cons_append, List.nil_append,
    Function.update_self, Function.update_apply,
    ite_true, ite_false, true_and, and_true, $args,*])

end Computational.Proofs.WordRAM.Compile.AutoCodec.Micro
