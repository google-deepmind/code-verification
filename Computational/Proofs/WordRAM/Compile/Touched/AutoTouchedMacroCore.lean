/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.Basic  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.Nav  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.LoopV  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble  -- proof-setup: allow-public-import

/-!
# Compositional `BlockPostTouched` / `PostTouched` / `DetBT` & Reflective Memory-Region Core

Untrusted, proof-only, `std3`-axiom-clean foundation for `WR-TOUCHED-MACRO`:

1. **`BlockAt` algebraic helpers**: splitting, joining, re-indexing, `iteCode`, and `while` loop
   extractors (`blockAt_split_wp`, `blockAt_join`, `blockAt_pre`, `blockAt_sub`,
   `blockAt_while_parts`, `blockAt_iteCode_parts`, `blockAt_iteCode_len_parts`).
2. **Unified `BlockPostTouched` & `PostTouched` combinators**: sequential composition (`seq`,
   `seqC`, `seqInv`), `iteCode` (`ite_const`, `ite_inv`, `of_iteCode_len`,
   `of_iteCode_empty_then_len`), `while` loops (`loop`, `loop_inv`, `loopK`, `loopExitEnd`),
   `DetB` bridging (`of_blockSpec`, `of_detB`), and monotonicity / framing.
3. **Reflective zero-memory & scratch-region checkers**:
   - `allNoMem` / `allNoMemClosed` (`noMem_blockTouched`, `noMemClosed_pt`): arbitrary
     control-flow blocks with zero memory accesses;
   - `isNoMemSimpleAll`, `progPreserves`, `progNoStore` (`execs_preserves`, `execs_noStore`,
     `PostTouched.keepRegs`, `PostTouched.keepMem`);
   - `RegOnlyAvoid` (`execs_regOnly`): register-only frame checker for `det_bt_block`;
   - `scrRegionCheck` (`scrRegion_pt`): linear-pass abstract-interpreter checker for arbitrary
     control-flow blocks whose memory accesses are base-register + bounded constant offsets
     (covering `ldScr`, `stScr`, `loadSlot`, `storeSlot`, `loadOff`, `storeOff`, branches, and
     loops in one `decide` call!).
4. **`DetBT` combinators**: `DetB` paired with `TouchedBelow`, bridging directly to both `DetB`
   and `BlockPostTouched` / `BlockExitsTouched`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMStep RAMInstr RAMBinOp
  RAMCond Fits ramStep ramStepWithin)
open Computational.Proofs.WordRAM.RamLib.Run (mem_support_obind runIn runInK InR
  runIn_out runIn_eq_ite runIn_sub runIn_some)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds ramStep_jump ramStep_branch)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_append ramStep_simple)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_vac
  det_ite_true det_ite_false det_loop)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT det_loopK)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow isSimple isSimpleAll
  isSimpleAll_cons InstrTouchedBelow InstrsTouchedBelow instrsTouchedBelow_append
  execs_touchedBelow runIn_simple_tail runIn_some_mono_T ramStep_simple_unsafe
  BlockTouched BlockExitsTouched blockTouched_of_det blockExitsTouched_of_det touchedBelow_of_det)

/-! ## §1. `BlockAt` algebraic & control-structure extractors -/

section BlockAtHelpers

variable {r : Nat} {p : RAMProgram r}

theorem blockAt_split_wp {o : Nat} (la : Nat) {a b : List (RAMInstr r)}
    (h : BlockAt p o (a ++ b)) (hla : a.length = la) :
    BlockAt p o a ∧ BlockAt p (o + la) b :=
  ⟨h.left, hla ▸ h.right⟩

theorem blockAt_of_eq {o1 : Nat} (o2 : Nat) {is : List (RAMInstr r)}
    (h : BlockAt p o1 is) (heq : o1 = o2) : BlockAt p o2 is :=
  heq ▸ h

theorem blockAt_congr_arg {o1 : Nat} (o2 : Nat) (f : Nat → List (RAMInstr r))
    {a1 : Nat} (a2 : Nat) (h : BlockAt p o1 (f a1)) (ho : o1 = o2) (ha : a1 = a2) :
    BlockAt p o2 (f a2) := by
  subst ho; subst ha; exact h

theorem blockAt_cons_wp {o : Nat} {i : RAMInstr r} {rest : List (RAMInstr r)}
    (h : BlockAt p o (i :: rest)) : BlockAt p o [i] ∧ BlockAt p (o + 1) rest :=
  have h' : BlockAt p o ([i] ++ rest) := h
  ⟨h'.left, h'.right⟩

theorem blockAt_join {o la : Nat} {a b : List (RAMInstr r)}
    (ha : BlockAt p o a) (hb : BlockAt p (o + la) b) (hla : a.length = la) :
    BlockAt p o (a ++ b) := by
  subst hla
  intro i hi
  rw [List.length_append] at hi
  by_cases h1 : i < a.length
  · rw [List.getElem?_append_left h1]; exact ha i h1
  · have h2 : i - a.length < b.length := by omega
    rw [List.getElem?_append_right (by omega), show o + i = o + a.length + (i - a.length) by omega]
    exact hb (i - a.length) h2

theorem blockAt_pre {o : Nat} {l : List (RAMInstr r)}
    (h : BlockAt p o l) (sub : List (RAMInstr r)) (hs : l.take sub.length = sub) :
    BlockAt p o sub := by
  intro i hi
  have hlen : sub.length ≤ l.length := by
    have := congrArg List.length hs; simp only [List.length_take] at this; omega
  rw [h i (by omega), ← hs, List.getElem?_take_of_lt hi]

theorem blockAt_sub {o : Nat} {l : List (RAMInstr r)}
    (h : BlockAt p o l) (k : Nat) (sub : List (RAMInstr r))
    (hs : (l.drop k).take sub.length = sub) : BlockAt p (o + k) sub := by
  intro i hi
  have hlen : sub.length ≤ l.length - k := by
    have := congrArg List.length hs; simp only [List.length_take, List.length_drop] at this; omega
  rw [Nat.add_assoc, h (k + i) (by omega), ← hs, List.getElem?_take_of_lt hi, List.getElem?_drop]

theorem blockAt_while_parts {o : Nat} {cnd : RAMCond r} {body : List (RAMInstr r)}
    (hb : BlockAt p o (.branch cnd (o + body.length + 2) :: (body ++ [.jump o]))) :
    p[o]? = some (.branch cnd (o + body.length + 2)) ∧
    BlockAt p (o + 1) body ∧
    p[o + 1 + body.length]? = some (.jump o) := by
  have h0 : p[o]? = some (.branch cnd (o + body.length + 2)) := by simpa using hb 0 (by simp)
  have htail : BlockAt p (o + 1) (body ++ [.jump o]) := (blockAt_cons_wp hb).2
  have hj : p[o + 1 + body.length]? = some (.jump o) := by simpa using htail.right 0 (by simp)
  exact ⟨h0, htail.left, hj⟩

theorem blockAt_iteCode_parts {p : RAMProgram numRegs} {o : Nat}
    {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)}
    (hb : BlockAt p o (iteCode cnd e t o)) :
    p[o]? = some (.branch cnd (o + e.length + 2)) ∧
    BlockAt p (o + 1) e ∧
    p[o + 1 + e.length]? = some (.jump (o + (e.length + 2 + t.length))) ∧
    BlockAt p (o + e.length + 2) t := by
  have h1 : BlockAt p o ([.branch cnd (o + e.length + 2)] ++ (e ++ ([.jump (o + (e.length + 2 + t.length))] ++ t))) := by
    simpa only [iteCode, List.cons_append, List.nil_append, List.append_assoc,
      show o + e.length + 2 + t.length = o + (e.length + 2 + t.length) by omega] using hb
  have hbr : p[o]? = some (.branch cnd (o + e.length + 2)) := by simpa using h1.left 0 (by simp)
  have h2 := h1.right
  have he : BlockAt p (o + 1) e := h2.left
  have h3 := h2.right
  have hj : p[o + 1 + e.length]? = some (.jump (o + (e.length + 2 + t.length))) := by
    simpa [Nat.add_assoc] using h3.left 0 (by simp)
  have ht : BlockAt p (o + e.length + 2) t := by
    simpa [show o + 1 + e.length + 1 = o + e.length + 2 by omega] using h3.right
  exact ⟨hbr, he, hj, ht⟩

theorem blockAt_iteCode_len_parts {p : RAMProgram numRegs} {o : Nat} (le : Nat)
    {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)}
    (hb : BlockAt p o (iteCode cnd e t o)) (hle : e.length = le) :
    BlockAt p (o + 1) e ∧ BlockAt p (o + le + 2) t := by
  obtain ⟨-, he, -, ht⟩ := blockAt_iteCode_parts hb
  exact ⟨he, hle ▸ ht⟩

end BlockAtHelpers

/-! ## §2. Control-step inversion and unified `BlockPostTouched` / `PostTouched` -/

section ControlAndBPT

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}

omit [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] in
@[simp] theorem condHolds_goto (c : RAMCfg r) (pc' : Nat) (cnd : RAMCond r) :
    condHolds (goto c pc') cnd = condHolds c cnd := by
  cases cnd <;> rfl

theorem runIn_jump_inv {w : Nat} {M : RAMMacros} {p : RAMProgram r} {lo hi T t : Nat}
    {c c' : RAMCfg r} (hR : InR lo hi c.pc) (hj : p[c.pc]? = some (.jump t))
    (hc' : some c' ∈ support (runIn (spec := spec) w M p lo hi T c)) :
    c.time < T ∧ c.time < (goto c t).time ∧
    some c' ∈ support (runIn (spec := spec) w M p lo hi T (goto c t)) := by
  rw [runIn_eq_ite, ite_eq_left hR] at hc'
  split_ifs at hc' with hT
  · unfold ramStepWithin at hc'
    rw [hj] at hc'; dsimp only at hc'
    split_ifs at hc' with hpre
    · rw [ramStep_jump w M p c t hj, pure_bind] at hc'; dsimp only at hc'
      split_ifs at hc' with hpost
      · rw [pure_bind] at hc'
        simp only [runInK, goto, Nat.lt_succ_self, ite_true] at hc'
        exact ⟨hT, Nat.lt_succ_self _, hc'⟩
      · simp [runInK] at hc'
    · simp [runInK] at hc'
  · simp at hc'

theorem runIn_branch_inv {w : Nat} {M : RAMMacros} {p : RAMProgram r} {lo hi T t : Nat}
    {cnd : RAMCond r} {c c' : RAMCfg r} (hR : InR lo hi c.pc)
    (hbr : p[c.pc]? = some (.branch cnd t))
    (hc' : some c' ∈ support (runIn (spec := spec) w M p lo hi T c)) :
    let pc' := if condHolds c cnd then t else c.pc + 1
    c.time < T ∧ c.time < (goto c pc').time ∧
    some c' ∈ support (runIn (spec := spec) w M p lo hi T (goto c pc')) := by
  dsimp only
  rw [runIn_eq_ite, ite_eq_left hR] at hc'
  split_ifs at hc' with hT
  · unfold ramStepWithin at hc'
    rw [hbr] at hc'; dsimp only at hc'
    split_ifs at hc' with hpre
    · rw [ramStep_branch w M p c cnd t hbr, pure_bind] at hc'; dsimp only at hc'
      by_cases hpost : (goto c (if condHolds c cnd then t else c.pc + 1)).time ≤ T
      · rw [ite_eq_left hpost, pure_bind] at hc'
        simp only [runInK, goto, Nat.lt_succ_self, ite_true] at hc'
        exact ⟨hT, Nat.lt_succ_self _, hc'⟩
      · rw [ite_eq_right hpost] at hc'; simp [runInK] at hc'
    · simp [runInK] at hc'
  · simp at hc'

theorem runIn_simple_step_inv {w : Nat} {M : RAMMacros} {p : RAMProgram r}
    {lo hi T : Nat} {c c' : RAMCfg r} {instr : RAMInstr r}
    (hR : InR lo hi c.pc) (hinst : p[c.pc]? = some instr) (hsim : isSimple instr = true)
    (hc' : some c' ∈ support (runIn (spec := spec) w M p lo hi T c)) :
    c.time < T ∧ Safe w instr c ∧
    some c' ∈ support (runIn (spec := spec) w M p lo hi T (exec instr c)) := by
  rw [runIn_eq_ite, ite_eq_left hR] at hc'
  split_ifs at hc' with hT
  · by_cases hs : Safe w instr c
    · have hst := ramStep_simple (spec := spec) w M p c instr hinst hs
      unfold ramStepWithin at hc'; rw [hinst] at hc'; dsimp only at hc'
      split_ifs at hc' with hpre
      · rw [hst, pure_bind] at hc'; dsimp only at hc'
        split_ifs at hc' with hpost
        · rw [pure_bind] at hc'
          have htime : (exec instr c).time = c.time + 1 := by
            cases instr with
            | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ => rfl
            | jump _ | branch _ _ | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ =>
              simp [isSimple] at hsim
          simp only [runInK, htime, Nat.lt_succ_self, ite_true] at hc'
          exact ⟨hT, hs, hc'⟩
        · simp [runInK] at hc'
      · simp [runInK] at hc'
    · have hfl := ramStep_simple_unsafe (spec := spec) w M p c instr hinst hsim hs
      unfold ramStepWithin at hc'; rw [hinst] at hc'; dsimp only at hc'
      split_ifs at hc' <;> simp [hfl, runInK] at hc'
  · simp at hc'

/-- Model-free block contract on `[o, o + len)` recording exit `pc = o + len`, relational
postcondition `Post c c'`, and `TouchedBelow (B c) c c'`. -/
@[expose] def BlockPostTouched (w : Nat) (M : RAMMacros) (p : RAMProgram r) (o len : Nat)
    (Pre : RAMCfg r → Prop) (Post : RAMCfg r → RAMCfg r → Prop) (B : RAMCfg r → Nat) : Prop :=
  ∀ (T : Nat) (c c' : RAMCfg r), c.pc = o → Pre c →
    some c' ∈ support (runIn (spec := spec) w M p o (o + len) T c) →
    c'.pc = o + len ∧ Post c c' ∧ TouchedBelow (B c) c c'

/-- State-predicate specialization of `BlockPostTouched` under a constant ceiling `B`. -/
abbrev PostTouched (w : Nat) (M : RAMMacros) (p : RAMProgram r) (o len : Nat)
    (Pre Post : RAMCfg r → Prop) (B : Nat) : Prop :=
  BlockPostTouched (spec := spec) w M p o len Pre (fun _ c' => Post c') (fun _ => B)

section Combinators

variable {w : Nat} {M : RAMMacros} {p : RAMProgram r}

theorem BlockPostTouched.toBlockExitsTouched {o len : Nat} {Pre : RAMCfg r → Prop}
    {Post : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : BlockPostTouched (spec := spec) w M p o len Pre Post B) :
    BlockExitsTouched (spec := spec) w M p o len Pre B :=
  fun T c c' hpc hc hc' => ⟨(h T c c' hpc hc hc').1, (h T c c' hpc hc hc').2.2⟩

theorem BlockPostTouched.toBlockTouched {o len : Nat} {Pre : RAMCfg r → Prop}
    {Post : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : BlockPostTouched (spec := spec) w M p o len Pre Post B) :
    BlockTouched (spec := spec) w M p o len Pre B :=
  h.toBlockExitsTouched.toBlockTouched

theorem BlockPostTouched.len_eq {o len len' : Nat} {Pre : RAMCfg r → Prop}
    {Post : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : BlockPostTouched (spec := spec) w M p o len Pre Post B) (he : len = len') :
    BlockPostTouched (spec := spec) w M p o len' Pre Post B := by
  subst he; exact h

theorem BlockPostTouched.off_eq {o o' len : Nat} {Pre : RAMCfg r → Prop}
    {Post : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : BlockPostTouched (spec := spec) w M p o len Pre Post B) (he : o = o') :
    BlockPostTouched (spec := spec) w M p o' len Pre Post B := by
  subst he; exact h

theorem BlockPostTouched.mono {o len : Nat} {Pre Pre' : RAMCfg r → Prop}
    {Post Post' : RAMCfg r → RAMCfg r → Prop} {B B' : RAMCfg r → Nat}
    (h : BlockPostTouched (spec := spec) w M p o len Pre Post B)
    (hPre : ∀ c, c.pc = o → Pre' c → Pre c)
    (hPost : ∀ c c', c.pc = o → Pre' c → c'.pc = o + len → Post c c' → Post' c c')
    (hB : ∀ c, c.pc = o → Pre' c → B c ≤ B' c) :
    BlockPostTouched (spec := spec) w M p o len Pre' Post' B' := by
  intro T c c' hpc hc hc'
  obtain ⟨hpc', hpst, ht⟩ := h T c c' hpc (hPre c hpc hc) hc'
  exact ⟨hpc', hPost c c' hpc hc hpc' hpst, ht.mono (hB c hpc hc)⟩

theorem BlockPostTouched.vacuous {o len : Nat} {Pre : RAMCfg r → Prop}
    {Post : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (hPre : ∀ c, c.pc = o → ¬ Pre c) :
    BlockPostTouched (spec := spec) w M p o len Pre Post B :=
  fun _ c _ hpc hc => absurd hc (hPre c hpc)

theorem BlockPostTouched.param {α : Type} {o len : Nat} {Pre : RAMCfg r → Prop}
    {Post : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (f : RAMCfg r → α)
    (h : ∀ a : α, BlockPostTouched (spec := spec) w M p o len
      (fun c => f c = a ∧ Pre c) Post B) :
    BlockPostTouched (spec := spec) w M p o len Pre Post B :=
  fun T c c' hpc hc hc' => h (f c) T c c' hpc ⟨rfl, hc⟩ hc'

theorem BlockPostTouched.of_exists {α : Type} {o len : Nat}
    {Pre : α → RAMCfg r → Prop} {Post : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : ∀ a, BlockPostTouched (spec := spec) w M p o len (Pre a) Post B) :
    BlockPostTouched (spec := spec) w M p o len (fun c => ∃ a, Pre a c) Post B := by
  intro T c c' hpc ⟨a, ha⟩ hc'
  exact h a T c c' hpc ha hc'

theorem BlockPostTouched.nil (o : Nat) (Pre : RAMCfg r → Prop) (B : RAMCfg r → Nat) :
    BlockPostTouched (spec := spec) w M p o 0 Pre (fun c c' => c' = c ∧ Pre c') B := by
  intro T c c' hpc hc hc'
  rw [runIn_out w M p o (o + 0) T c (by simp only [InR]; omega)] at hc'
  simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'
  rcases hc' with rfl
  exact ⟨by omega, ⟨rfl, hc⟩, TouchedBelow.refl (B c') c'⟩

theorem BlockPostTouched.of_blockSpec {o len t : Nat} {Pre : RAMCfg r → Prop}
    {Post : RAMCfg r → RAMCfg r → Prop}
    {f : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    {B : RAMCfg r → Nat}
    (hS : BlockSpec (spec := spec) w M p o len Pre Post t f)
    (hT : BlockTouched (spec := spec) w M p o len Pre B) :
    BlockPostTouched (spec := spec) w M p o len Pre Post B := by
  intro T c c' hpc hc hc'
  have hc'' := runIn_some_mono_T w M p o (o + len) (le_max_left T (c.time + t)) c c' hc'
  rw [hS.run c ⟨hpc, hc⟩ _ (le_max_right T (c.time + t))] at hc''
  obtain ⟨⟨hpc', hpst⟩, -⟩ := hS.post c ⟨hpc, hc⟩ c' hc''
  exact ⟨hpc', hpst, hT T c c' ⟨hpc, hc⟩ hc'⟩

theorem BlockPostTouched.of_detB {o len t : Nat} {Pre : RAMCfg r → Prop}
    {g : RAMCfg r → RAMCfg r} {Post : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (hg : DetB (spec := spec) w M p o len Pre g Post t)
    (hT : BlockTouched (spec := spec) w M p o len Pre B) :
    BlockPostTouched (spec := spec) w M p o len Pre Post B :=
  (BlockPostTouched.of_blockSpec hg hT).mono (fun _ _ h => h) (fun _ _ _ _ _ h => h.2)
    (fun _ _ _ => le_rfl)

theorem simple_blockPostTouched {o : Nat} (is : List (RAMInstr r)) {Pre : RAMCfg r → Prop}
    {Post : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (hb : BlockAt p o is) (hsimp : isSimpleAll is = true)
    (htch : ∀ c, c.pc = o → Pre c → SafeAll w is c →
      Post c (execs is c) ∧ InstrsTouchedBelow (B c) is c) :
    BlockPostTouched (spec := spec) w M p o is.length Pre Post B := by
  intro T c c' hpc hc hc'
  obtain ⟨hsafe, rfl⟩ := runIn_simple_tail w M p o T is o c c' le_rfl hpc hb hsimp hc'
  obtain ⟨hpst, hi⟩ := htch c hpc hc hsafe
  exact ⟨by simp [hpc], hpst, execs_touchedBelow hi⟩

theorem BlockPostTouched.seq {o la lb : Nat} {PreA PreB : RAMCfg r → Prop}
    {PostA PostB Post : RAMCfg r → RAMCfg r → Prop} {BA BB B : RAMCfg r → Nat}
    (hA : BlockPostTouched (spec := spec) w M p o la PreA PostA BA)
    (hB : BlockPostTouched (spec := spec) w M p (o + la) lb PreB PostB BB)
    (hBA : ∀ c, c.pc = o → PreA c → BA c ≤ B c)
    (hmid : ∀ c c₁, c.pc = o → PreA c → c₁.pc = o + la → PostA c c₁ →
      PreB c₁ ∧ BB c₁ ≤ B c)
    (hpost : ∀ c c₁ c₂, c.pc = o → PreA c → PostA c c₁ → PostB c₁ c₂ → Post c c₂) :
    BlockPostTouched (spec := spec) w M p o (la + lb) PreA Post B := by
  intro T c c₂ hpc hc hc₂
  rw [runIn_sub (spec := spec) w M p (a := o) (b := o + la) T ⟨le_rfl, by omega⟩ c] at hc₂
  obtain ⟨c₁, hc₁, hc₂'⟩ := mem_support_obind hc₂
  obtain ⟨hpc₁, hpA, t1⟩ := hA T c c₁ hpc hc hc₁
  obtain ⟨hpreB, hBB⟩ := hmid c c₁ hpc hc hpc₁ hpA
  rw [runIn_sub (spec := spec) w M p (a := o + la) (b := o + la + lb) T ⟨by omega, by omega⟩ c₁]
    at hc₂'
  obtain ⟨c₃, hc₃, hc₂''⟩ := mem_support_obind hc₂'
  obtain ⟨hpc₃, hpB, t2⟩ := hB T c₁ c₃ hpc₁ hpreB hc₃
  rw [runIn_out w M p o (o + (la + lb)) T c₃ (by simp only [InR]; omega)] at hc₂''
  simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc₂''
  rcases hc₂'' with rfl
  exact ⟨by omega, hpost c c₁ c₂ hpc hc hpA hpB,
    (t1.mono (hBA c hpc hc)).trans (t2.mono hBB)⟩

theorem BlockPostTouched.seqC {o la lb B0 : Nat} {PreA PreB : RAMCfg r → Prop}
    {PostA PostB Post : RAMCfg r → RAMCfg r → Prop}
    (hA : BlockPostTouched (spec := spec) w M p o la PreA PostA (fun _ => B0))
    (hB : BlockPostTouched (spec := spec) w M p (o + la) lb PreB PostB (fun _ => B0))
    (hmid : ∀ c c₁, c.pc = o → PreA c → PostA c c₁ → PreB c₁)
    (hpost : ∀ c c₁ c₂, c.pc = o → PreA c → PostA c c₁ → PostB c₁ c₂ → Post c c₂) :
    BlockPostTouched (spec := spec) w M p o (la + lb) PreA Post (fun _ => B0) :=
  hA.seq hB (fun _ _ _ => le_rfl) (fun c c₁ hpc hc _ hp => ⟨hmid c c₁ hpc hc hp, le_rfl⟩) hpost

/-- Invariant-preserving empty block (`len = 0`). -/
theorem BlockPostTouched.nil_inv {o B0 : Nat} {Inv : RAMCfg r → Prop} :
    BlockPostTouched (spec := spec) w M p o 0 Inv (fun _ c' => Inv c') (fun _ => B0) :=
  (BlockPostTouched.nil o Inv (fun _ => B0)).mono (fun _ _ h => h) (fun _ _ _ _ _ h => h.2)
    (fun _ _ _ => le_rfl)

/-- Invariant-preserving sequential composition with arbitrary target length `len`. -/
theorem BlockPostTouched.seqInv {o la lb len B0 : Nat} {Inv : RAMCfg r → Prop}
    (hA : BlockPostTouched (spec := spec) w M p o la Inv (fun _ c' => Inv c') (fun _ => B0))
    (hB : BlockPostTouched (spec := spec) w M p (o + la) lb Inv (fun _ c' => Inv c') (fun _ => B0))
    (hlen : la + lb = len) :
    BlockPostTouched (spec := spec) w M p o len Inv (fun _ c' => Inv c') (fun _ => B0) :=
  (hA.seqC hB (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)).len_eq hlen

theorem BlockPostTouched.ite {o le lt : Nat} (cnd : RAMCond r)
    {Pre PreT PreE : RAMCfg r → Prop}
    {PostT PostE Post : RAMCfg r → RAMCfg r → Prop}
    {BT BE B : RAMCfg r → Nat}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hT : BlockPostTouched (spec := spec) w M p (o + le + 2) lt PreT PostT BT)
    (hE : BlockPostTouched (spec := spec) w M p (o + 1) le PreE PostE BE)
    (hPT : ∀ c, c.pc = o → Pre c → condHolds c cnd = true →
      PreT (goto c (o + le + 2)) ∧ BT (goto c (o + le + 2)) ≤ B c ∧
      (∀ c', PostT (goto c (o + le + 2)) c' → Post c c'))
    (hPE : ∀ c, c.pc = o → Pre c → condHolds c cnd = false →
      PreE (goto c (o + 1)) ∧ BE (goto c (o + 1)) ≤ B c ∧
      (∀ c', PostE (goto c (o + 1)) c' → Post c (goto c' (o + (le + 2 + lt))))) :
    BlockPostTouched (spec := spec) w M p o (le + 2 + lt) Pre Post B := by
  intro T c c' hpc hc hc'
  have hR : InR o (o + (le + 2 + lt)) c.pc := by simp only [InR]; omega
  obtain ⟨-, -, hstep⟩ := runIn_branch_inv hR (hpc ▸ hbr) hc'
  rw [hpc] at hstep
  cases hq : condHolds c cnd
  · simp only [hq, Bool.false_eq_true, ite_false] at hstep
    obtain ⟨hpreE, hBE, hpostE⟩ := hPE c hpc hc hq
    rw [runIn_sub (spec := spec) w M p (a := o + 1) (b := o + 1 + le) T ⟨by omega, by omega⟩]
      at hstep
    obtain ⟨c₁, hc₁, hstep'⟩ := mem_support_obind hstep
    obtain ⟨hpc₁, hpE, tE⟩ := hE T (goto c (o + 1)) c₁ rfl hpreE hc₁
    have hR₁ : InR o (o + (le + 2 + lt)) c₁.pc := by simp only [InR]; omega
    obtain ⟨-, -, hjmp⟩ := runIn_jump_inv hR₁ (hpc₁ ▸ hj) hstep'
    rw [runIn_out w M p o (o + (le + 2 + lt)) T _ (by simp only [InR, goto]; omega)] at hjmp
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hjmp
    rcases hjmp with rfl
    exact ⟨rfl, hpostE c₁ hpE,
      TouchedBelow.goto_right.2 ((TouchedBelow.goto_left.1 tE).mono hBE)⟩
  · simp only [hq, ite_true] at hstep
    obtain ⟨hpreT, hBT, hpostT⟩ := hPT c hpc hc hq
    rw [runIn_sub (spec := spec) w M p (a := o + le + 2) (b := (o + le + 2) + lt) T
      ⟨by omega, by omega⟩] at hstep
    obtain ⟨c₁, hc₁, hstep'⟩ := mem_support_obind hstep
    obtain ⟨hpc₁, hpT, tT⟩ := hT T (goto c (o + le + 2)) c₁ rfl hpreT hc₁
    rw [runIn_out w M p o (o + (le + 2 + lt)) T c₁ (by simp only [InR]; omega)] at hstep'
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hstep'
    rcases hstep' with rfl
    exact ⟨by omega, hpostT c' hpT, (TouchedBelow.goto_left.1 tT).mono hBT⟩

/-- Invariant-preserving `iteCode` combinator: discharges both branches under the same `Inv`. -/
theorem BlockPostTouched.iteCode_inv {p : RAMProgram numRegs} {o B0 : Nat}
    {cnd : RAMCond numRegs} {e t : List (RAMInstr numRegs)} {Inv : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (iteCode cnd e t o))
    (hgoto : ∀ c pc', Inv c → Inv (goto c pc'))
    (hT : BlockPostTouched (spec := spec) w M p (o + e.length + 2) t.length
      Inv (fun _ c' => Inv c') (fun _ => B0))
    (hE : BlockPostTouched (spec := spec) w M p (o + 1) e.length
      Inv (fun _ c' => Inv c') (fun _ => B0)) :
    BlockPostTouched (spec := spec) w M p o (iteCode cnd e t o).length
      Inv (fun _ c' => Inv c') (fun _ => B0) := by
  obtain ⟨hbr, -, hj, -⟩ := blockAt_iteCode_parts hb
  exact (BlockPostTouched.ite cnd hbr hj hT hE
    (fun c _ hc _ => ⟨hgoto c _ hc, le_rfl, fun _ h => h⟩)
    (fun c _ hc _ => ⟨hgoto c _ hc, le_rfl, fun _ h => hgoto _ _ h⟩)).len_eq
    (by simp only [iteCode_length])

theorem PostTouched.of_iteCode {p : RAMProgram numRegs} {o B : Nat} (cnd : RAMCond numRegs)
    (e t : List (RAMInstr numRegs)) {Pre PreE PreT Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (iteCode cnd e t o))
    (hPost : ∀ c pc', Post c → Post (goto c pc'))
    (hE : PostTouched (spec := spec) w M p (o + 1) e.length PreE Post B)
    (hT : PostTouched (spec := spec) w M p (o + e.length + 2) t.length PreT Post B)
    (hPE : ∀ c, c.pc = o → Pre c → condHolds c cnd = false → PreE (goto c (o + 1)))
    (hPT : ∀ c, c.pc = o → Pre c → condHolds c cnd = true → PreT (goto c (o + e.length + 2))) :
    PostTouched (spec := spec) w M p o (e.length + 2 + t.length) Pre Post B := by
  obtain ⟨hbr, -, hj, -⟩ := blockAt_iteCode_parts hb
  exact BlockPostTouched.ite cnd hbr hj hT hE
    (fun c hpc hc ht => ⟨hPT c hpc hc ht, le_rfl, fun _ h => h⟩)
    (fun c hpc hc hf => ⟨hPE c hpc hc hf, le_rfl, fun _ h => hPost _ _ h⟩)

theorem PostTouched.of_iteCode_empty_then_len {p : RAMProgram numRegs} {o B : Nat} (le : Nat)
    (cnd : RAMCond numRegs) (e : List (RAMInstr numRegs)) {Pre PreE Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (iteCode cnd e [] o)) (hle : e.length = le)
    (hPost : ∀ c pc', Post c → Post (goto c pc'))
    (hE : PostTouched (spec := spec) w M p (o + 1) le PreE Post B)
    (hPE : ∀ c, c.pc = o → Pre c → condHolds c cnd = false → PreE (goto c (o + 1)))
    (hSkip : ∀ c, c.pc = o → Pre c → condHolds c cnd = true → Post c) :
    PostTouched (spec := spec) w M p o (le + 2) Pre Post B := by
  subst hle
  exact (PostTouched.of_iteCode cnd e [] hb hPost hE
    ((BlockPostTouched.nil (o + e.length + 2) Post (fun _ => B)).mono
      (fun _ _ h => h) (fun _ _ _ _ _ h => h.2) (fun _ _ _ => le_rfl))
    hPE (fun c hpc hc ht => hPost c _ (hSkip c hpc hc ht))).len_eq (by simp)

theorem BlockPostTouched.loop {o lb B0 : Nat} (cnd : RAMCond r) (Inv : RAMCfg r → Prop)
    (hbr : p[o]? = some (.branch cnd (o + lb + 2)))
    (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv : ∀ c pc', Inv c → Inv (goto c pc'))
    (hBody : BlockPostTouched (spec := spec) w M p (o + 1) lb
      (fun c => Inv c ∧ condHolds c cnd = false) (fun _ c' => Inv c') (fun _ => B0)) :
    BlockPostTouched (spec := spec) w M p o (lb + 2) Inv
      (fun _ c' => Inv c' ∧ condHolds c' cnd = true) (fun _ => B0) := by
  intro T c
  induction h : T - c.time using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    intro c' hpc hI hc'
    have hR : InR o (o + (lb + 2)) c.pc := by simp only [InR]; omega
    obtain ⟨hT, ht1, hstep⟩ := runIn_branch_inv hR (hpc ▸ hbr) hc'
    rw [hpc] at hstep
    cases hq : condHolds c cnd
    · simp only [hq, Bool.false_eq_true, ite_false] at hstep ht1
      rw [runIn_sub (spec := spec) w M p (a := o + 1) (b := (o + 1) + lb) T
        ⟨by omega, by omega⟩] at hstep
      obtain ⟨c₁, hc₁, hstep'⟩ := mem_support_obind hstep
      have hcond₁ : condHolds (goto c (o + 1)) cnd = false := by rw [condHolds_goto, hq]
      obtain ⟨hpc₁, hI₁, t1⟩ := hBody T (goto c (o + 1)) c₁ rfl
        ⟨hInv c (o + 1) hI, hcond₁⟩ hc₁
      have htime₁ := (runIn_some w M p (o + 1) ((o + 1) + lb) T (goto c (o + 1)) c₁ hc₁).2
      have hR₁ : InR o (o + (lb + 2)) c₁.pc := by simp only [InR]; omega
      have hj' : p[c₁.pc]? = some (.jump o) := by
        rw [show c₁.pc = o + 1 + lb by omega]; exact hj
      obtain ⟨_, ht2, hjmp⟩ := runIn_jump_inv hR₁ hj' hstep'
      have hdec : T - (goto c₁ o).time < n := by
        subst h; simp only [goto] at ht1 htime₁ ht2 ⊢; omega
      obtain ⟨hpc', hpst, t2⟩ := ih (T - (goto c₁ o).time) hdec (goto c₁ o) rfl c' rfl
        (hInv c₁ o hI₁) hjmp
      exact ⟨hpc', hpst,
        (TouchedBelow.goto_left.1 t1).trans (TouchedBelow.goto_left.1 t2)⟩
    · simp only [hq, ite_true] at hstep
      have heq : o + lb + 2 = o + (lb + 2) := by omega
      rw [heq, runIn_out w M p o (o + (lb + 2)) T _ (by simp only [InR, goto]; omega)] at hstep
      simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hstep
      rcases hstep with rfl
      exact ⟨rfl, ⟨hInv c _ hI, by rw [condHolds_goto, hq]⟩, TouchedBelow.goto_self B0 c _⟩

/-- Invariant-preserving `while` loop combinator directly from `BlockAt`. -/
theorem BlockPostTouched.while_inv {o B0 : Nat} {cnd : RAMCond r} {body : List (RAMInstr r)}
    {Inv : RAMCfg r → Prop}
    (hb : BlockAt p o (.branch cnd (o + body.length + 2) :: (body ++ [.jump o])))
    (hInv : ∀ c pc', Inv c → Inv (goto c pc'))
    (hBody : BlockPostTouched (spec := spec) w M p (o + 1) body.length
      Inv (fun _ c' => Inv c') (fun _ => B0)) :
    BlockPostTouched (spec := spec) w M p o (body.length + 2) Inv
      (fun _ c' => Inv c') (fun _ => B0) := by
  obtain ⟨hbr, -, hj⟩ := blockAt_while_parts hb
  exact (BlockPostTouched.loop cnd Inv hbr hj hInv
    (hBody.mono (fun _ _ h => h.1) (fun _ _ _ _ _ h => h) (fun _ _ _ => le_rfl))).mono
    (fun _ _ h => h) (fun _ _ _ _ _ h => h.1) (fun _ _ _ => le_rfl)

theorem BlockPostTouched.conseq {o len B0 : Nat} {Pre Pre' : RAMCfg r → Prop}
    {Post Post' : RAMCfg r → RAMCfg r → Prop}
    (h : BlockPostTouched (spec := spec) w M p o len Pre Post (fun _ => B0))
    (hPre : ∀ c, Pre' c → Pre c)
    (hPost : ∀ c c', Pre' c → Post c c' → Post' c c') :
    BlockPostTouched (spec := spec) w M p o len Pre' Post' (fun _ => B0) :=
  h.mono (fun c _ hc => hPre c hc) (fun c c' _ hc _ hp => hPost c c' hc hp) (fun _ _ _ => le_rfl)

theorem PostTouched.mono2 {o len B : Nat} {Pre Pre' Post Post' : RAMCfg r → Prop}
    (h : PostTouched (spec := spec) w M p o len Pre Post B)
    (hPre : ∀ c, Pre' c → Pre c) (hPost : ∀ c', Post c' → Post' c') :
    PostTouched (spec := spec) w M p o len Pre' Post' B :=
  h.conseq hPre (fun _ c' _ hp => hPost c' hp)

theorem BlockPostTouched.seq1 {o o2 la lb B0 : Nat}
    {PreA PreB PostB : RAMCfg r → Prop}
    (hA : BlockPostTouched (spec := spec) w M p o la PreA (fun _ c => PreB c) (fun _ => B0))
    (hB : BlockPostTouched (spec := spec) w M p o2 lb PreB (fun _ c => PostB c) (fun _ => B0))
    (ho2 : o + la = o2 := by omega) :
    BlockPostTouched (spec := spec) w M p o (la + lb) PreA (fun _ c => PostB c) (fun _ => B0) := by
  subst ho2
  exact hA.seqC hB (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)

theorem BlockPostTouched.seq_pt {o o2 la lb l B0 : Nat}
    {PreA PreB : RAMCfg r → Prop}
    {PostA PostB Post : RAMCfg r → RAMCfg r → Prop}
    (hA : BlockPostTouched (spec := spec) w M p o la PreA PostA (fun _ => B0))
    (hB : BlockPostTouched (spec := spec) w M p o2 lb PreB PostB (fun _ => B0))
    (ho2 : o + la = o2) (hl : la + lb = l)
    (hmid : ∀ c c₁, PreA c → PostA c c₁ → PreB c₁)
    (hpost : ∀ c c₁ c₂, PreA c → PostA c c₁ → PostB c₁ c₂ → Post c c₂) :
    BlockPostTouched (spec := spec) w M p o l PreA Post (fun _ => B0) := by
  subst ho2; subst hl
  exact hA.seqC hB (fun c c₁ _ hc hp => hmid c c₁ hc hp)
    (fun c c₁ c₂ _ hc hpA hpB => hpost c c₁ c₂ hc hpA hpB)

theorem BlockPostTouched.ite_pt {p : RAMProgram numRegs} {o le lt l B0 : Nat}
    (cnd : RAMCond numRegs) {e t : List (RAMInstr numRegs)}
    (hb : BlockAt p o (iteCode cnd e t o))
    {Pre PreT PreE : RAMCfg numRegs → Prop}
    {PostT PostE Post : RAMCfg numRegs → RAMCfg numRegs → Prop}
    (hle : e.length = le) (hlt : t.length = lt) (hl : le + 2 + lt = l)
    (hT : BlockAt p (o + le + 2) t →
      BlockPostTouched (spec := spec) w M p (o + le + 2) lt PreT PostT (fun _ => B0))
    (hE : BlockAt p (o + 1) e →
      BlockPostTouched (spec := spec) w M p (o + 1) le PreE PostE (fun _ => B0))
    (hPT : ∀ c, c.pc = o → Pre c → condHolds c cnd = true →
      PreT (goto c (o + le + 2)) ∧ (∀ c', PostT (goto c (o + le + 2)) c' → Post c c'))
    (hPE : ∀ c, c.pc = o → Pre c → condHolds c cnd = false →
      PreE (goto c (o + 1)) ∧ (∀ c', PostE (goto c (o + 1)) c' → Post c (goto c' (o + l)))) :
    BlockPostTouched (spec := spec) w M p o l Pre Post (fun _ => B0) := by
  subst hle; subst hlt; subst hl
  obtain ⟨hbr, hbE, hj, hbT⟩ := blockAt_iteCode_parts hb
  exact BlockPostTouched.ite cnd hbr hj (hT hbT) (hE hbE)
    (fun c hpc hc hq => ⟨(hPT c hpc hc hq).1, le_rfl, (hPT c hpc hc hq).2⟩)
    (fun c hpc hc hq => ⟨(hPE c hpc hc hq).1, le_rfl, (hPE c hpc hc hq).2⟩)

theorem BlockPostTouched.ite_true_pt {p : RAMProgram numRegs} {o le lt l B0 : Nat}
    (cnd : RAMCond numRegs) {e t : List (RAMInstr numRegs)}
    (hb : BlockAt p o (iteCode cnd e t o))
    {Pre PreT : RAMCfg numRegs → Prop} {Post : RAMCfg numRegs → RAMCfg numRegs → Prop}
    (hle : e.length = le) (hlt : t.length = lt) (hl : le + 2 + lt = l)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = true)
    (hPT : ∀ c, c.pc = o → Pre c → PreT (goto c (o + le + 2)))
    (hPost : ∀ c c', Post (goto c (o + le + 2)) c' → Post c c')
    (hT : BlockAt p (o + le + 2) t →
      BlockPostTouched (spec := spec) w M p (o + le + 2) lt PreT Post (fun _ => B0)) :
    BlockPostTouched (spec := spec) w M p o l Pre Post (fun _ => B0) :=
  BlockPostTouched.ite_pt cnd hb (PostE := fun _ _ => False) hle hlt hl hT
    (fun _ => BlockPostTouched.vacuous fun _ _ h => h)
    (fun c hpc hP _ => ⟨hPT c hpc hP, fun c' h => hPost c c' h⟩)
    (fun c hpc hP hq => False.elim (by rw [hc c hpc hP] at hq; cases hq))

theorem BlockPostTouched.ite_false_pt {p : RAMProgram numRegs} {o le lt l B0 : Nat}
    (cnd : RAMCond numRegs) {e t : List (RAMInstr numRegs)}
    (hb : BlockAt p o (iteCode cnd e t o))
    {Pre PreE : RAMCfg numRegs → Prop} {Post : RAMCfg numRegs → RAMCfg numRegs → Prop}
    (hle : e.length = le) (hlt : t.length = lt) (hl : le + 2 + lt = l)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = false)
    (hPE : ∀ c, c.pc = o → Pre c → PreE (goto c (o + 1)))
    (hPost : ∀ c c', Post (goto c (o + 1)) c' → Post c (goto c' (o + l)))
    (hE : BlockAt p (o + 1) e →
      BlockPostTouched (spec := spec) w M p (o + 1) le PreE Post (fun _ => B0)) :
    BlockPostTouched (spec := spec) w M p o l Pre Post (fun _ => B0) :=
  BlockPostTouched.ite_pt cnd hb (PostT := fun _ _ => False) hle hlt hl
    (fun _ => BlockPostTouched.vacuous fun _ _ h => h) hE
    (fun c hpc hP hq => False.elim (by rw [hc c hpc hP] at hq; cases hq))
    (fun c hpc hP _ => ⟨hPE c hpc hP, fun c' h => hPost c c' h⟩)

theorem BlockPostTouched.loop_done_pt {o lb B0 : Nat}
    (cnd : RAMCond r) {body : List (RAMInstr r)}
    (hb : BlockAt p o (.branch cnd (o + lb + 2) :: (body ++ [.jump o])))
    (hlb : body.length = lb) {Pre : RAMCfg r → Prop}
    (hInv : ∀ c pc', Pre c → Pre (goto c pc'))
    (hcnd : ∀ c, c.pc = o → Pre c → condHolds c cnd = true) :
    BlockPostTouched (spec := spec) w M p o (lb + 2) Pre (fun _ c' => Pre c') (fun _ => B0) := by
  subst hlb
  obtain ⟨hbr, -, -⟩ := blockAt_while_parts hb
  intro T c c' hpc hP hc'
  have hR : InR o (o + (body.length + 2)) c.pc := by simp only [InR]; omega
  obtain ⟨-, -, hstep⟩ := runIn_branch_inv hR (hpc ▸ hbr) hc'
  rw [hpc, hcnd c hpc hP] at hstep
  simp only [ite_true] at hstep
  have heq : o + body.length + 2 = o + (body.length + 2) := by omega
  rw [heq, runIn_out w M p o (o + (body.length + 2)) T _ (by simp only [InR, goto]; omega)] at hstep
  simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hstep
  subst hstep
  exact ⟨rfl, hInv c _ hP, TouchedBelow.goto_self B0 c _⟩

theorem BlockPostTouched.loop_step_pt {o lb B0 : Nat}
    (cnd : RAMCond r) {body : List (RAMInstr r)}
    (hb : BlockAt p o (.branch cnd (o + lb + 2) :: (body ++ [.jump o])))
    (hlb : body.length = lb) {Pre Mid Post : RAMCfg r → Prop}
    (hPre : ∀ c pc', Pre c → Pre (goto c pc'))
    (hMid : ∀ c pc', Mid c → Mid (goto c pc'))
    (hcnd : ∀ c, c.pc = o → Pre c → condHolds c cnd = false)
    (hBody : BlockAt p (o + 1) body →
      BlockPostTouched (spec := spec) w M p (o + 1) lb Pre (fun _ c₁ => Mid c₁) (fun _ => B0))
    (hRest : BlockPostTouched (spec := spec) w M p o (lb + 2) Mid (fun _ c' => Post c')
      (fun _ => B0)) :
    BlockPostTouched (spec := spec) w M p o (lb + 2) Pre (fun _ c' => Post c') (fun _ => B0) := by
  subst hlb
  obtain ⟨hbr, hbB, hj⟩ := blockAt_while_parts hb
  intro T c c' hpc hP hc'
  have hR : InR o (o + (body.length + 2)) c.pc := by simp only [InR]; omega
  obtain ⟨-, -, hstep⟩ := runIn_branch_inv hR (hpc ▸ hbr) hc'
  rw [hpc, hcnd c hpc hP] at hstep
  simp only [Bool.false_eq_true, ite_false] at hstep
  rw [runIn_sub (spec := spec) w M p (a := o + 1) (b := (o + 1) + body.length) T ⟨by omega, by omega⟩]
    at hstep
  obtain ⟨c₁, hc₁, hstep'⟩ := mem_support_obind hstep
  obtain ⟨hpc₁, hm₁, t1⟩ := (hBody hbB) T (goto c (o + 1)) c₁ rfl (hPre c (o + 1) hP) hc₁
  have hR₁ : InR o (o + (body.length + 2)) c₁.pc := by simp only [InR]; omega
  have hj' : p[c₁.pc]? = some (.jump o) := by
    rw [show c₁.pc = o + 1 + body.length by omega]; exact hj
  obtain ⟨-, -, hjmp⟩ := runIn_jump_inv hR₁ hj' hstep'
  obtain ⟨hpc', hpst, t2⟩ := hRest T (goto c₁ o) c' rfl (hMid c₁ o hm₁) hjmp
  exact ⟨hpc', hpst, (TouchedBelow.goto_left.1 t1).trans (TouchedBelow.goto_left.1 t2)⟩

end Combinators

end ControlAndBPT

/-! ## §3. Reflective zero-memory, register-frame, and scratch-region checkers -/

section ReflectiveCheckers

variable {r : Nat}

/-- Instruction never accesses memory (`.const`, `.copy`, `.bin`, `.jump`, `.branch`). -/
@[expose] def isNoMem : RAMInstr r → Bool
  | .const _ _ | .copy _ _ | .bin _ _ _ _ | .jump _ | .branch _ _ => true
  | _ => false

@[expose] def allNoMem : List (RAMInstr r) → Bool
  | [] => true
  | i :: is => isNoMem i && allNoMem is

@[simp] theorem allNoMem_nil : allNoMem ([] : List (RAMInstr r)) = true := rfl
@[simp] theorem allNoMem_cons (i : RAMInstr r) (is : List (RAMInstr r)) :
    allNoMem (i :: is) = (isNoMem i && allNoMem is) := rfl
@[simp] theorem allNoMem_append (a b : List (RAMInstr r)) :
    allNoMem (a ++ b) = (allNoMem a && allNoMem b) := by
  induction a with
  | nil => rfl
  | cons _ _ ih => simp [ih, Bool.and_assoc]

/-- Simple instruction with no memory access (`const`, `copy`, `bin`). -/
@[expose] def isNoMemSimple : RAMInstr r → Bool
  | .const _ _ | .copy _ _ | .bin _ _ _ _ => true
  | _ => false

@[expose] def isNoMemSimpleAll : List (RAMInstr r) → Bool
  | [] => true
  | i :: is => isNoMemSimple i && isNoMemSimpleAll is

@[simp] theorem isNoMemSimpleAll_nil : isNoMemSimpleAll ([] : List (RAMInstr r)) = true := rfl
@[simp] theorem isNoMemSimpleAll_cons (i : RAMInstr r) (is : List (RAMInstr r)) :
    isNoMemSimpleAll (i :: is) = (isNoMemSimple i && isNoMemSimpleAll is) := rfl
@[simp] theorem isNoMemSimpleAll_append (a b : List (RAMInstr r)) :
    isNoMemSimpleAll (a ++ b) = (isNoMemSimpleAll a && isNoMemSimpleAll b) := by
  induction a with
  | nil => rfl
  | cons _ _ ih => simp [ih, Bool.and_assoc]

theorem isSimpleAll_of_noMemSimpleAll {is : List (RAMInstr r)} (h : isNoMemSimpleAll is = true) :
    isSimpleAll is = true := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [isNoMemSimpleAll_cons, Bool.and_eq_true] at h
    have hi : isSimple i = true := by cases i <;> simp_all [isNoMemSimple, isSimple]
    simp [hi, ih h.2]

theorem noMemSimpleAll_instrsTouchedBelow (B : Nat) {is : List (RAMInstr r)}
    (h : isNoMemSimpleAll is = true) (c : RAMCfg r) : InstrsTouchedBelow B is c := by
  induction is generalizing c with
  | nil => trivial
  | cons i is ih =>
    simp only [isNoMemSimpleAll_cons, Bool.and_eq_true] at h
    have hi : InstrTouchedBelow B i c := by cases i <;> simp_all [isNoMemSimple, InstrTouchedBelow]
    exact ⟨hi, ih h.2 (exec i c)⟩

theorem execs_mem_of_noMemSimpleAll {is : List (RAMInstr r)}
    (h : isNoMemSimpleAll is = true) (c : RAMCfg r) :
    (execs is c).data.mem = c.data.mem := by
  induction is generalizing c with
  | nil => rfl
  | cons i is ih =>
    simp only [isNoMemSimpleAll_cons, Bool.and_eq_true] at h
    have hi : (exec i c).data.mem = c.data.mem := by
      cases i <;> simp_all [isNoMemSimple, exec, set_mem]
    rw [execs_cons, ih h.2, hi]

/-- Syntactic check that an instruction is non-macro/non-halt and preserves `keep` registers. -/
@[expose] def instrPreserves (keep : Fin r → Bool) : RAMInstr r → Bool
  | .const d _ | .copy d _ | .bin _ d _ _ | .load d _ => !keep d
  | .store _ _ | .branch _ _ | .jump _ => true
  | _ => false

@[expose] def progPreserves (keep : Fin r → Bool) (is : List (RAMInstr r)) : Bool :=
  is.all (instrPreserves keep)

@[simp] theorem progPreserves_nil (keep : Fin r → Bool) : progPreserves keep [] = true := rfl
@[simp] theorem progPreserves_cons (keep : Fin r → Bool) (i : RAMInstr r) (is : List (RAMInstr r)) :
    progPreserves keep (i :: is) = (instrPreserves keep i && progPreserves keep is) := rfl
@[simp] theorem progPreserves_append (keep : Fin r → Bool) (a b : List (RAMInstr r)) :
    progPreserves keep (a ++ b) = (progPreserves keep a && progPreserves keep b) := List.all_append
@[simp] theorem progPreserves_iteCode (keep : Fin numRegs → Bool) (cnd : RAMCond numRegs)
    (e t : List (RAMInstr numRegs)) (o : Nat) :
    progPreserves keep (iteCode cnd e t o) = (progPreserves keep e && progPreserves keep t) := by
  simp [iteCode, instrPreserves]

/-- Syntactic check that an instruction never modifies memory (and is non-macro/non-halt). -/
@[expose] def instrNoStore : RAMInstr r → Bool
  | .const _ _ | .copy _ _ | .bin _ _ _ _ | .load _ _ | .branch _ _ | .jump _ => true
  | _ => false

@[expose] def progNoStore (is : List (RAMInstr r)) : Bool := is.all instrNoStore

@[simp] theorem progNoStore_nil : progNoStore ([] : List (RAMInstr r)) = true := rfl
@[simp] theorem progNoStore_cons (i : RAMInstr r) (is : List (RAMInstr r)) :
    progNoStore (i :: is) = (instrNoStore i && progNoStore is) := rfl
@[simp] theorem progNoStore_append (a b : List (RAMInstr r)) :
    progNoStore (a ++ b) = (progNoStore a && progNoStore b) := List.all_append
@[simp] theorem progNoStore_iteCode (cnd : RAMCond numRegs)
    (e t : List (RAMInstr numRegs)) (o : Nat) :
    progNoStore (iteCode cnd e t o) = (progNoStore e && progNoStore t) := by
  simp [iteCode, instrNoStore]

theorem execs_preserves (keep : Fin r → Bool) :
    ∀ (is : List (RAMInstr r)) (c : RAMCfg r), progPreserves keep is = true →
      ∀ i, keep i = true → (execs is c).data.regs i = c.data.regs i
  | [], _, _, _, _ => rfl
  | j :: js, c, h, i, hi => by
    simp only [progPreserves, List.all_cons, Bool.and_eq_true] at h
    rw [execs_cons, execs_preserves keep js (exec j c) h.2 i hi]
    have hj := h.1
    cases j with
    | const d _ | copy d _ | bin _ d _ _ | load d _ =>
      have hd : i ≠ d := fun e => by subst e; simp [instrPreserves, hi] at hj
      simp [exec, RAMData.set, hd]
    | store _ _ | branch _ _ | jump _ => rfl
    | _ => simp [instrPreserves] at hj

theorem execs_noStore :
    ∀ (is : List (RAMInstr r)) (c : RAMCfg r), progNoStore is = true →
      (execs is c).data.mem = c.data.mem
  | [], _, _ => rfl
  | j :: js, c, h => by
    simp only [progNoStore, List.all_cons, Bool.and_eq_true] at h
    rw [execs_cons, execs_noStore js (exec j c) h.2]
    have hj := h.1
    cases j <;> first | rfl | simp [instrNoStore] at hj

theorem runIn_preserves_regs {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram r}
    {keep : Fin r → Bool} {blk : List (RAMInstr r)} {o : Nat}
    (hb : BlockAt p o blk) (hkeep : progPreserves keep blk = true) :
    ∀ (T : Nat) (c c' : RAMCfg r),
      some c' ∈ support (runIn (spec := spec) w M p o (o + blk.length) T c) →
      ∀ i, keep i = true → c'.data.regs i = c.data.regs i := by
  intro T c
  induction h : T - c.time using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    intro c' hc' i hi_keep
    by_cases hR : InR o (o + blk.length) c.pc
    · have hk : c.pc - o < blk.length := by simp only [InR] at hR; omega
      have hpc_eq : o + (c.pc - o) = c.pc := by simp only [InR] at hR; omega
      have hp_eq : p[c.pc]? = some blk[c.pc - o] := by
        have h1 := hb (c.pc - o) hk; rw [hpc_eq] at h1; exact h1.trans (List.getElem?_eq_getElem hk)
      have hinstr : instrPreserves keep blk[c.pc - o] = true :=
        (List.all_eq_true.1 hkeep) blk[c.pc - o] (List.getElem_mem hk)
      cases hbi : blk[c.pc - o] with
      | const d v | copy d v | bin _ d _ v | load d v =>
        rw [hbi] at hp_eq hinstr
        have hne : i ≠ d := fun he => by subst he; simp [instrPreserves, hi_keep] at hinstr
        obtain ⟨_, -, hstep⟩ := runIn_simple_step_inv hR hp_eq rfl hc'
        have hr1 : (exec (blk[c.pc - o]) c).data.regs i = c.data.regs i := by
          rw [hbi]; simp [exec, RAMData.set, hne]
        have ht1 : (exec (blk[c.pc - o]) c).time = c.time + 1 := by rw [hbi]; rfl
        exact (ih (T - (exec (blk[c.pc - o]) c).time) (by omega) _ rfl c' (hbi ▸ hstep) i hi_keep).trans hr1
      | store a s =>
        rw [hbi] at hp_eq
        obtain ⟨_, -, hstep⟩ := runIn_simple_step_inv hR hp_eq rfl hc'
        exact ih (T - (c.time + 1)) (by omega) (exec (.store a s) c) rfl c' hstep i hi_keep
      | branch cnd tgt =>
        rw [hbi] at hp_eq
        obtain ⟨_, -, hstep⟩ := runIn_branch_inv hR hp_eq hc'
        exact ih (T - (c.time + 1)) (by omega) _ rfl c' hstep i hi_keep
      | jump tgt =>
        rw [hbi] at hp_eq
        obtain ⟨_, -, hstep⟩ := runIn_jump_inv hR hp_eq hc'
        exact ih (T - (c.time + 1)) (by omega) _ rfl c' hstep i hi_keep
      | _ => rw [hbi] at hinstr; simp [instrPreserves] at hinstr
    · rw [runIn_eq_ite, ite_eq_right hR] at hc'
      simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'
      rcases hc' with rfl; rfl

theorem runIn_noStore_mem {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram r}
    {blk : List (RAMInstr r)} {o : Nat}
    (hb : BlockAt p o blk) (hns : progNoStore blk = true) :
    ∀ (T : Nat) (c c' : RAMCfg r),
      some c' ∈ support (runIn (spec := spec) w M p o (o + blk.length) T c) →
      c'.data.mem = c.data.mem := by
  intro T c
  induction h : T - c.time using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    intro c' hc'
    by_cases hR : InR o (o + blk.length) c.pc
    · have hk : c.pc - o < blk.length := by simp only [InR] at hR; omega
      have hpc_eq : o + (c.pc - o) = c.pc := by simp only [InR] at hR; omega
      have hp_eq : p[c.pc]? = some blk[c.pc - o] := by
        have h1 := hb (c.pc - o) hk; rw [hpc_eq] at h1; exact h1.trans (List.getElem?_eq_getElem hk)
      have hinstr : instrNoStore blk[c.pc - o] = true :=
        (List.all_eq_true.1 hns) blk[c.pc - o] (List.getElem_mem hk)
      cases hbi : blk[c.pc - o] with
      | const d v | copy d v | bin _ d _ v | load d v =>
        rw [hbi] at hp_eq
        obtain ⟨_, -, hstep⟩ := runIn_simple_step_inv hR hp_eq rfl hc'
        have hm1 : (exec (blk[c.pc - o]) c).data.mem = c.data.mem := by rw [hbi]; rfl
        have ht1 : (exec (blk[c.pc - o]) c).time = c.time + 1 := by rw [hbi]; rfl
        exact (ih (T - (exec (blk[c.pc - o]) c).time) (by omega) _ rfl c' (hbi ▸ hstep)).trans hm1
      | branch cnd tgt =>
        rw [hbi] at hp_eq
        obtain ⟨_, -, hstep⟩ := runIn_branch_inv hR hp_eq hc'
        exact ih (T - (c.time + 1)) (by omega)
          (goto c (if condHolds c cnd then tgt else c.pc + 1)) rfl c' hstep
      | jump tgt =>
        rw [hbi] at hp_eq
        obtain ⟨_, -, hstep⟩ := runIn_jump_inv hR hp_eq hc'
        exact ih (T - (c.time + 1)) (by omega) (goto c tgt) rfl c' hstep
      | _ => rw [hbi] at hinstr; simp [instrNoStore] at hinstr
    · rw [runIn_eq_ite, ite_eq_right hR] at hc'
      simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'
      rcases hc' with rfl; rfl

theorem PostTouched.keepRegs {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram r}
    {o len B : Nat} {blk : List (RAMInstr r)}
    (keep : Fin r → Bool) (K : RAMCfg r → Prop) {Pre Post : RAMCfg r → Prop}
    (hb : BlockAt p o blk) (hlen : blk.length = len)
    (hkeep : progPreserves keep blk = true)
    (hK : ∀ c c', K c → (∀ i, keep i = true → c'.data.regs i = c.data.regs i) → K c')
    (h : PostTouched (spec := spec) w M p o len Pre Post B) :
    PostTouched (spec := spec) w M p o len (fun c => Pre c ∧ K c)
      (fun c' => Post c' ∧ K c') B := by
  subst hlen
  intro T c c' hpc ⟨hPre, hcK⟩ hc'
  obtain ⟨hpc', hPost, hT⟩ := h T c c' hpc hPre hc'
  exact ⟨hpc', ⟨hPost, hK c c' hcK (runIn_preserves_regs hb hkeep T c c' hc')⟩, hT⟩

theorem PostTouched.keepMem {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram r}
    {o len B : Nat} {blk : List (RAMInstr r)}
    {Pre Post : RAMCfg r → Prop} (M0 : (Nat → Nat) → Prop)
    (hb : BlockAt p o blk) (hlen : blk.length = len)
    (hns : progNoStore blk = true)
    (h : PostTouched (spec := spec) w M p o len Pre Post B) :
    PostTouched (spec := spec) w M p o len (fun c => Pre c ∧ M0 c.data.mem)
      (fun c' => Post c' ∧ M0 c'.data.mem) B := by
  subst hlen
  intro T c c' hpc ⟨hPre, hM⟩ hc'
  obtain ⟨hpc', hPost, hT⟩ := h T c c' hpc hPre hc'
  have hmem := runIn_noStore_mem hb hns T c c' hc'
  exact ⟨hpc', ⟨hPost, hmem ▸ hM⟩, hT⟩

theorem BlockPostTouched.keepReg {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o len : Nat}
    {Pre : RAMCfg r → Prop} {Post : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (reg : Fin r) (blk : List (RAMInstr r))
    (h : BlockPostTouched (spec := spec) w M p o len Pre Post B)
    (hb : BlockAt p o blk) (hlen : blk.length = len)
    (hkeep : progPreserves (fun i => i == reg) blk = true) :
    BlockPostTouched (spec := spec) w M p o len Pre
      (fun c c' => Post c c' ∧ c'.data.regs reg = c.data.regs reg) B := by
  subst hlen
  intro T c c' hpc hc hc'
  obtain ⟨hpc', hpst, ht⟩ := h T c c' hpc hc hc'
  exact ⟨hpc', ⟨hpst, runIn_preserves_regs hb hkeep T c c' hc' reg (beq_self_eq_true reg)⟩, ht⟩

private theorem allNoMem_getElem :
    ∀ (code : List (RAMInstr r)), allNoMem code = true →
      ∀ (k : Nat) (hk : k < code.length), isNoMem (code[k]'hk) = true
  | [], _, _, hk => by simp at hk
  | _ :: _, h, 0, _ => by simp only [allNoMem_cons, Bool.and_eq_true] at h; exact h.1
  | _ :: is, h, k + 1, hk => by
    simp only [allNoMem_cons, Bool.and_eq_true] at h
    exact allNoMem_getElem is h.2 k (by simp at hk; omega)

private theorem runIn_noMem_touched_eq {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (M : RAMMacros) (p : RAMProgram r)
    (o : Nat) (code : List (RAMInstr r)) (hb : BlockAt p o code) (hnm : allNoMem code = true)
    (T : Nat) :
    ∀ (c c' : RAMCfg r),
      some c' ∈ support (runIn (spec := spec) w M p o (o + code.length) T c) →
      c'.touched = c.touched := by
  intro c
  induction h : T - c.time using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    intro c' hc'
    by_cases hR : InR o (o + code.length) c.pc
    · have hk : c.pc - o < code.length := by simp only [InR] at hR; omega
      have hpc_eq : o + (c.pc - o) = c.pc := by simp only [InR] at hR; omega
      have hi : p[c.pc]? = some (code[c.pc - o]'hk) := by
        have h0 := hb (c.pc - o) hk
        rw [hpc_eq, List.getElem?_eq_getElem hk] at h0; exact h0
      have hni := allNoMem_getElem code hnm (c.pc - o) hk
      set instr := code[c.pc - o]'hk
      cases hinstr : instr with
      | jump tgt =>
        obtain ⟨hT, -, hstep⟩ := runIn_jump_inv hR (hinstr ▸ hi) hc'
        exact ih (T - (c.time + 1)) (by omega) (goto c tgt) rfl c' hstep
      | branch cnd tgt =>
        obtain ⟨hT, -, hstep⟩ := runIn_branch_inv hR (hinstr ▸ hi) hc'
        exact ih (T - (c.time + 1)) (by omega)
          (goto c (if condHolds c cnd then tgt else c.pc + 1)) rfl c' hstep
      | const d v | copy d v | bin _ d _ v =>
        obtain ⟨hT, -, hstep⟩ := runIn_simple_step_inv hR (hinstr ▸ hi) rfl hc'
        have ht : (exec instr c).time = c.time + 1 := by rw [hinstr]; rfl
        have hto : (exec instr c).touched = c.touched := by rw [hinstr]; rfl
        exact (ih (T - (exec instr c).time) (by omega) (exec instr c) rfl c' (hinstr ▸ hstep)).trans hto
      | load _ _ | store _ _ | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ =>
        simp [hinstr, isNoMem] at hni
    · rw [runIn_eq_ite, ite_eq_right hR] at hc'
      simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'
      rw [hc']

theorem noMem_blockTouched {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram r}
    {o len : Nat} (code : List (RAMInstr r)) {Pre : RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (hb : BlockAt p o code) (hlen : code.length = len) (hnm : allNoMem code = true) :
    BlockTouched (spec := spec) w M p o len Pre B := by
  subst hlen
  intro T c c' _ hc'
  exact TouchedBelow.of_eq (runIn_noMem_touched_eq M p o code hb hnm T c c' hc')

theorem noMem_postTouched_of_det {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram r}
    {o len t : Nat} (code : List (RAMInstr r)) {Pre : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Post : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (hg : DetB (spec := spec) w M p o len Pre g Post t)
    (hb : BlockAt p o code) (hlen : code.length = len) (hnm : allNoMem code = true) :
    BlockPostTouched (spec := spec) w M p o len Pre Post B :=
  BlockPostTouched.of_detB hg (noMem_blockTouched code hb hlen hnm)

/-- Zero-memory jump-closed recognizer checking register preservation (`keep`) and jumps in `[lo, hi]`. -/
@[expose] def isNoMemClosed (keep : Fin r → Bool) (lo hi : Nat) : RAMInstr r → Bool
  | .const d _ | .copy d _ | .bin _ d _ _ => !keep d
  | .jump tgt | .branch _ tgt => decide (lo ≤ tgt ∧ tgt ≤ hi)
  | _ => false

@[expose] def allNoMemClosed (keep : Fin r → Bool) (lo hi : Nat) : List (RAMInstr r) → Bool
  | [] => true
  | i :: is => isNoMemClosed keep lo hi i && allNoMemClosed keep lo hi is

@[simp] theorem allNoMemClosed_nil (keep : Fin r → Bool) (lo hi : Nat) :
    allNoMemClosed keep lo hi [] = true := rfl
@[simp] theorem allNoMemClosed_cons (keep : Fin r → Bool) (lo hi : Nat)
    (i : RAMInstr r) (is : List (RAMInstr r)) :
    allNoMemClosed keep lo hi (i :: is) =
      (isNoMemClosed keep lo hi i && allNoMemClosed keep lo hi is) := rfl
@[simp] theorem allNoMemClosed_append (keep : Fin r → Bool) (lo hi : Nat)
    (a b : List (RAMInstr r)) :
    allNoMemClosed keep lo hi (a ++ b) =
      (allNoMemClosed keep lo hi a && allNoMemClosed keep lo hi b) := by
  induction a with
  | nil => rfl
  | cons _ _ ih => simp [ih, Bool.and_assoc]

theorem allNoMemClosed_mono (keep : Fin r → Bool) {lo' lo hi hi' : Nat}
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    ∀ (code : List (RAMInstr r)),
      allNoMemClosed keep lo hi code = true → allNoMemClosed keep lo' hi' code = true
  | [], _ => rfl
  | i :: is, h => by
    simp only [allNoMemClosed_cons, Bool.and_eq_true] at h ⊢
    refine ⟨?_, allNoMemClosed_mono keep hlo hhi is h.2⟩
    cases i with
    | const _ _ | copy _ _ | bin _ _ _ _ => exact h.1
    | jump tgt | branch _ tgt =>
      simp only [isNoMemClosed, decide_eq_true_eq] at h ⊢
      exact ⟨le_trans hlo h.1.1, le_trans h.1.2 hhi⟩
    | load _ _ | store _ _ | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ =>
      simp [isNoMemClosed] at h

private theorem allNoMemClosed_getElem (keep : Fin r → Bool) (lo hi : Nat) :
    ∀ (code : List (RAMInstr r)), allNoMemClosed keep lo hi code = true →
      ∀ (k : Nat) (hk : k < code.length), isNoMemClosed keep lo hi (code[k]'hk) = true
  | [], _, _, hk => by simp at hk
  | _ :: _, h, 0, _ => by simp only [allNoMemClosed_cons, Bool.and_eq_true] at h; exact h.1
  | _ :: is, h, k + 1, hk => by
    simp only [allNoMemClosed_cons, Bool.and_eq_true] at h
    exact allNoMemClosed_getElem keep lo hi is h.2 k (by simp at hk; omega)

/-- Any zero-memory, jump-closed block preserves memory, `keep` registers, and `touched`, and exits
at `o + code.length`. -/
theorem noMemClosed_pt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w B0 : Nat} {M : RAMMacros} {p : RAMProgram r} {o : Nat}
    (keep : Fin r → Bool) (code : List (RAMInstr r))
    (hb : BlockAt p o code) (hnm : allNoMemClosed keep o (o + code.length) code = true) :
    BlockPostTouched (spec := spec) w M p o code.length (fun _ => True)
      (fun c c' => c'.data.mem = c.data.mem ∧
        ∀ i : Fin r, keep i = true → c'.data.regs i = c.data.regs i)
      (fun _ => B0) := by
  suffices hmain : ∀ (T : Nat) (c : RAMCfg r), o ≤ c.pc → c.pc ≤ o + code.length →
      ∀ (c' : RAMCfg r),
        some c' ∈ support (runIn (spec := spec) w M p o (o + code.length) T c) →
        c'.pc = o + code.length ∧ c'.data.mem = c.data.mem ∧
        (∀ i : Fin r, keep i = true → c'.data.regs i = c.data.regs i) ∧
        c'.touched = c.touched by
    intro T c c' hpc _ hc'
    obtain ⟨hpc', hm, hreg, ht⟩ := hmain T c (by omega) (by omega) c' hc'
    exact ⟨hpc', ⟨hm, hreg⟩, TouchedBelow.of_eq ht⟩
  intro T c hlo hhi
  induction h : T - c.time using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    intro c' hc'
    by_cases hR : InR o (o + code.length) c.pc
    · have hk : c.pc - o < code.length := by simp only [InR] at hR; omega
      have hpc_eq : o + (c.pc - o) = c.pc := by simp only [InR] at hR; omega
      have hi : p[c.pc]? = some (code[c.pc - o]'hk) := by
        have h0 := hb (c.pc - o) hk
        rw [hpc_eq, List.getElem?_eq_getElem hk] at h0; exact h0
      have hni := allNoMemClosed_getElem keep o (o + code.length) code hnm (c.pc - o) hk
      set instr := code[c.pc - o]'hk
      cases hinstr : instr with
      | jump tgt =>
        simp only [hinstr, isNoMemClosed, decide_eq_true_eq] at hni
        obtain ⟨hT, -, hstep⟩ := runIn_jump_inv hR (hinstr ▸ hi) hc'
        exact ih (T - (c.time + 1)) (by omega) (goto c tgt) hni.1 hni.2 rfl c' hstep
      | branch cnd tgt =>
        simp only [hinstr, isNoMemClosed, decide_eq_true_eq] at hni
        obtain ⟨hT, -, hstep⟩ := runIn_branch_inv hR (hinstr ▸ hi) hc'
        have hpc_bounds :
            o ≤ (if condHolds c cnd then tgt else c.pc + 1) ∧
            (if condHolds c cnd then tgt else c.pc + 1) ≤ o + code.length := by
          split_ifs <;> omega
        exact ih (T - (c.time + 1)) (by omega)
          (goto c (if condHolds c cnd then tgt else c.pc + 1)) hpc_bounds.1 hpc_bounds.2 rfl c' hstep
      | const d v | copy d v | bin _ d _ v =>
        simp only [hinstr, isNoMemClosed, Bool.not_eq_true'] at hni
        obtain ⟨hT, -, hstep⟩ := runIn_simple_step_inv hR (hinstr ▸ hi) rfl hc'
        have hpc_next : (exec instr c).pc = c.pc + 1 := by rw [hinstr]; rfl
        have ht_next : (exec instr c).time = c.time + 1 := by rw [hinstr]; rfl
        have hm_next : (exec instr c).data.mem = c.data.mem := by rw [hinstr]; rfl
        have hto_next : (exec instr c).touched = c.touched := by rw [hinstr]; rfl
        have hreg_next : ∀ i : Fin r, keep i = true → (exec instr c).data.regs i = c.data.regs i := by
          intro i hki
          have hne : i ≠ d := fun he => by subst he; simp [hki] at hni
          rw [hinstr]; simp [exec, RAMData.set, hne]
        obtain ⟨hpc', hm', hreg', hto'⟩ := ih (T - (exec instr c).time) (by omega)
          (exec instr c) (by omega) (by omega) rfl c' (hinstr ▸ hstep)
        exact ⟨hpc', hm'.trans hm_next, fun i hki => (hreg' i hki).trans (hreg_next i hki),
          hto'.trans hto_next⟩
      | load _ _ | store _ _ | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ =>
        simp [hinstr, isNoMemClosed] at hni
    · rw [runIn_eq_ite, ite_eq_right hR] at hc'
      simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'
      rcases hc' with rfl
      simp only [InR] at hR
      exact ⟨by omega, rfl, fun _ _ => rfl, rfl⟩

/-- **Reflective scratch-region checker** for arbitrary control-flow blocks whose memory accesses
are base-register + bounded constant offsets (`baseReg + k`), such as `ldScr`/`stScr`/
`loadSlot`/`storeSlot`/`loadOff`/`storeOff` mixed with arbitrary `.const`/`.copy`/`.bin`/
`.jump`/`.branch`.

Tracks per-PC abstract register values (`top | k n | baseOff k`) with a single fixed-state reset
at jump/branch targets (`baseReg ↦ baseOff 0`, others `↦ top`), checking in one linear `O(n)`
pass over `code`. -/
inductive AbsRegVal where
  | top
  | k (n : Nat)
  | baseOff (n : Nat)
  deriving DecidableEq, Repr

@[expose] def absInit (baseReg : Fin r) (i : Fin r) : AbsRegVal :=
  if i == baseReg then .baseOff 0 else .top

@[expose] def absSat (baseVal : Nat) (c : RAMCfg r) (abs : Fin r → AbsRegVal) : Prop :=
  ∀ i : Fin r, match abs i with
    | .top => True
    | .k n => c.data.regs i = n
    | .baseOff n => c.data.regs i = baseVal + n

@[expose] def absSet (abs : Fin r → AbsRegVal) (d : Fin r) (v : AbsRegVal) : Fin r → AbsRegVal :=
  fun i => if i == d then v else abs i

@[expose] def absEvalBin (op : RAMBinOp) (va vb : AbsRegVal) : AbsRegVal :=
  match op, va, vb with
  | .add, .baseOff a, .k b => .baseOff (a + b)
  | .add, .k a, .baseOff b => .baseOff (b + a)
  | .add, .k a, .k b => .k (a + b)
  | _, _, _ => .top

@[expose] def absIsBaseOnly (baseReg : Fin r) (abs : Fin r → AbsRegVal) : Bool :=
  (List.finRange r).all fun i =>
    if i == baseReg then abs i == .baseOff 0 else true

/-- Check a single instruction under abstract register state `abs`, returning the next abstract
state if safe, or `none` if unsafe. -/
@[expose] def scrStepCheck (baseReg : Fin r) (keep : Fin r → Bool)
    (allowRd allowWr : Nat → Bool) (lo hi : Nat)
    (abs : Fin r → AbsRegVal) (i : RAMInstr r) : Option (Fin r → AbsRegVal) :=
  match i with
  | .const d n =>
    if !keep d && (d != baseReg) then some (absSet abs d (.k n)) else none
  | .copy d s =>
    if !keep d && (d != baseReg) then some (absSet abs d (abs s)) else none
  | .bin op d a b =>
    if !keep d && (d != baseReg) then some (absSet abs d (absEvalBin op (abs a) (abs b))) else none
  | .load d a =>
    if !keep d && (d != baseReg) then
      match abs a with
      | .baseOff k => if allowRd k then some (absSet abs d .top) else none
      | _ => none
    else none
  | .store a _ =>
    match abs a with
    | .baseOff k => if allowWr k then some abs else none
    | _ => none
  | .jump tgt =>
    if decide (lo ≤ tgt ∧ tgt ≤ hi) then some (absInit baseReg) else none
  | .branch _ tgt =>
    if decide (lo ≤ tgt ∧ tgt ≤ hi) then some (absInit baseReg) else none
  | _ => none

/-- Linear-pass verification of `code` starting from PC `o` with `targets` (set of jump/branch
targets inside `[o, o + code.length)`) where the abstract state resets to `absInit baseReg`. -/
@[expose] def collectTargets (o : Nat) : List (RAMInstr r) → List Nat
  | [] => []
  | .jump tgt :: rest => tgt :: collectTargets o rest
  | .branch _ tgt :: rest => tgt :: collectTargets o rest
  | _ :: rest => collectTargets o rest

@[expose] def scrCheckAux (baseReg : Fin r) (keep : Fin r → Bool)
    (allowRd allowWr : Nat → Bool) (o hi : Nat) (tgts : List Nat) :
    Nat → (Fin r → AbsRegVal) → List (RAMInstr r) → Bool
  | _, _, [] => true
  | pc, abs, i :: rest =>
    let abs' := if tgts.contains pc then absInit baseReg else abs
    match scrStepCheck baseReg keep allowRd allowWr o hi abs' i with
    | some nextAbs => scrCheckAux baseReg keep allowRd allowWr o hi tgts (pc + 1) nextAbs rest
    | none => false

@[expose] def scrRegionCheck (baseReg : Fin r) (keep : Fin r → Bool)
    (allowRd allowWr : Nat → Bool) (o : Nat) (code : List (RAMInstr r)) : Bool :=
  scrCheckAux baseReg keep allowRd allowWr o (o + code.length) (collectTargets o code)
    o (absInit baseReg) code

/-- Collect the abstract state at offset `k` during `scrCheckAux` execution. -/
private def scrAbsAt (baseReg : Fin r) (keep : Fin r → Bool)
    (allowRd allowWr : Nat → Bool) (o hi : Nat) (tgts : List Nat) :
    Nat → (Fin r → AbsRegVal) → List (RAMInstr r) → Nat → (Fin r → AbsRegVal)
  | _, abs, [], _ => abs
  | pc, abs, i :: rest, k =>
    let abs' := if tgts.contains pc then absInit baseReg else abs
    match k with
    | 0 => abs'
    | k' + 1 =>
      match scrStepCheck baseReg keep allowRd allowWr o hi abs' i with
      | some nextAbs => scrAbsAt baseReg keep allowRd allowWr o hi tgts (pc + 1) nextAbs rest k'
      | none => absInit baseReg

private theorem scrCheckAux_step (baseReg : Fin r) (keep : Fin r → Bool)
    (allowRd allowWr : Nat → Bool) (o hi : Nat) (tgts : List Nat) :
    ∀ (pc : Nat) (abs : Fin r → AbsRegVal) (code : List (RAMInstr r)),
      scrCheckAux baseReg keep allowRd allowWr o hi tgts pc abs code = true →
      ∀ (k : Nat) (hk : k < code.length),
        ∃ nextAbs,
          scrStepCheck baseReg keep allowRd allowWr o hi
            (scrAbsAt baseReg keep allowRd allowWr o hi tgts pc abs code k) (code[k]'hk) =
            some nextAbs ∧
          (∀ _hk1 : k + 1 < code.length,
            scrAbsAt baseReg keep allowRd allowWr o hi tgts pc abs code (k + 1) =
              if tgts.contains (pc + (k + 1)) then absInit baseReg else nextAbs) ∧
          (tgts.contains (pc + k) = true →
            scrAbsAt baseReg keep allowRd allowWr o hi tgts pc abs code k = absInit baseReg)
  | _, _, [], _, _, hk => by simp at hk
  | pc, abs, i :: rest, hchk, 0, _ => by
    simp only [scrCheckAux] at hchk
    cases hst : scrStepCheck baseReg keep allowRd allowWr o hi
        (if tgts.contains pc then absInit baseReg else abs) i with
    | none => rw [hst] at hchk; simp at hchk
    | some nextAbs =>
      refine ⟨nextAbs, ?_, fun hk1 => ?_, fun ht => ?_⟩
      · simpa only [scrAbsAt, List.getElem_cons_zero] using hst
      · cases rest with
        | nil => simp at hk1
        | cons i2 r2 => simp only [scrAbsAt, hst]
      · simp only [scrAbsAt, Nat.add_zero] at ht ⊢; rw [ht]; rfl
  | pc, abs, i :: rest, hchk, k + 1, hk => by
    simp only [scrCheckAux] at hchk
    cases hst : scrStepCheck baseReg keep allowRd allowWr o hi
        (if tgts.contains pc then absInit baseReg else abs) i with
    | none => rw [hst] at hchk; simp at hchk
    | some nextAbs =>
      rw [hst] at hchk
      have ih := scrCheckAux_step baseReg keep allowRd allowWr o hi tgts
        (pc + 1) nextAbs rest hchk k (by simp at hk; omega)
      obtain ⟨na, h1, h2, h3⟩ := ih
      refine ⟨na, ?_, fun hk1 => ?_, fun ht => ?_⟩
      · simpa only [scrAbsAt, hst, List.getElem_cons_succ] using h1
      · have := h2 (by simp at hk1; omega)
        simpa only [scrAbsAt, hst, show pc + 1 + (k + 1) = pc + (k + 1 + 1) by omega] using this
      · have := h3 (by simpa only [show pc + 1 + k = pc + (k + 1) by omega] using ht)
        simpa only [scrAbsAt, hst] using this

private theorem collectTargets_mem_jump (o : Nat) :
    ∀ (code : List (RAMInstr r)) (k : Nat) (hk : k < code.length) (tgt : Nat),
      code[k]'hk = .jump tgt → (collectTargets o code).contains tgt = true
  | [], _, hk, _, _ => by simp at hk
  | .jump t :: rest, 0, _, tgt, h => by
    simp only [List.getElem_cons_zero, RAMInstr.jump.injEq] at h
    subst h; simp [collectTargets]
  | .branch c t :: rest, 0, _, _, h => by simp at h
  | .const _ _ :: rest, 0, _, _, h => by simp at h
  | .copy _ _ :: rest, 0, _, _, h => by simp at h
  | .bin _ _ _ _ :: rest, 0, _, _, h => by simp at h
  | .load _ _ :: rest, 0, _, _, h => by simp at h
  | .store _ _ :: rest, 0, _, _, h => by simp at h
  | .rand _ _ :: rest, 0, _, _, h => by simp at h
  | .query _ _ _ _ :: rest, 0, _, _, h => by simp at h
  | .macro _ _ _ _ _ :: rest, 0, _, _, h => by simp at h
  | .halt _ _ :: rest, 0, _, _, h => by simp at h
  | i :: rest, k + 1, hk, tgt, h => by
    have ih := collectTargets_mem_jump o rest k (by simp at hk; omega) tgt h
    cases i <;> simp only [collectTargets, List.contains_cons, Bool.or_eq_true, ih, or_true]

private theorem collectTargets_mem_branch (o : Nat) :
    ∀ (code : List (RAMInstr r)) (k : Nat) (hk : k < code.length) (cnd : RAMCond r) (tgt : Nat),
      code[k]'hk = .branch cnd tgt → (collectTargets o code).contains tgt = true
  | [], _, hk, _, _, _ => by simp at hk
  | .branch c t :: rest, 0, _, cnd, tgt, h => by
    simp only [List.getElem_cons_zero, RAMInstr.branch.injEq] at h
    rcases h with ⟨_, rfl⟩; simp [collectTargets]
  | .jump _ :: rest, 0, _, _, _, h => by simp at h
  | .const _ _ :: rest, 0, _, _, _, h => by simp at h
  | .copy _ _ :: rest, 0, _, _, _, h => by simp at h
  | .bin _ _ _ _ :: rest, 0, _, _, _, h => by simp at h
  | .load _ _ :: rest, 0, _, _, _, h => by simp at h
  | .store _ _ :: rest, 0, _, _, _, h => by simp at h
  | .rand _ _ :: rest, 0, _, _, _, h => by simp at h
  | .query _ _ _ _ :: rest, 0, _, _, _, h => by simp at h
  | .macro _ _ _ _ _ :: rest, 0, _, _, _, h => by simp at h
  | .halt _ _ :: rest, 0, _, _, _, h => by simp at h
  | i :: rest, k + 1, hk, cnd, tgt, h => by
    have ih := collectTargets_mem_branch o rest k (by simp at hk; omega) cnd tgt h
    cases i <;> simp only [collectTargets, List.contains_cons, Bool.or_eq_true, ih, or_true]

private theorem absSat_init (baseReg : Fin r) (baseVal : Nat) {c : RAMCfg r}
    (hb : c.data.regs baseReg = baseVal) : absSat baseVal c (absInit baseReg) := by
  intro i
  unfold absInit
  by_cases h : i = baseReg
  · subst h; simp [hb]
  · simp [h]

private theorem absSat_set_reg (baseVal : Nat) {c c' : RAMCfg r} {abs : Fin r → AbsRegVal}
    {d : Fin r} {v : AbsRegVal}
    (hsat : absSat baseVal c abs)
    (hother : ∀ i, i ≠ d → c'.data.regs i = c.data.regs i)
    (hd : match v with | .top => True | .k n => c'.data.regs d = n | .baseOff n => c'.data.regs d = baseVal + n) :
    absSat baseVal c' (absSet abs d v) := by
  intro i
  unfold absSet
  by_cases h : i = d
  · subst h
    simp only [beq_self_eq_true, ↓reduceIte]
    cases v <;> exact hd
  · simp only [beq_iff_eq, h, ↓reduceIte]
    have hsi := hsat i
    rw [hother i h]; exact hsi

/-- **Soundness of `scrRegionCheck`**: any block passing `scrRegionCheck` preserves `Inv` (where
`Inv` depends only on `keep` registers, holds `baseReg = baseVal`, and is closed under allowed
stores `baseVal + k`) and touches only addresses `< B0`. -/
theorem scrRegion_pt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w B0 : Nat} {M : RAMMacros} {p : RAMProgram r} {o : Nat}
    (baseReg : Fin r) (baseVal : Nat) (keep : Fin r → Bool)
    (allowRd allowWr : Nat → Bool) (Inv : RAMCfg r → Prop)
    (code : List (RAMInstr r))
    (hb : BlockAt p o code)
    (hchk : scrRegionCheck baseReg keep allowRd allowWr o code = true)
    (hgoto : ∀ c pc', Inv c → Inv (goto c pc'))
    (hbase : ∀ c, Inv c → c.data.regs baseReg = baseVal)
    (hreg : ∀ c d v, Inv c → keep d = false → d ≠ baseReg →
      Inv { c with pc := c.pc + 1, data := c.data.set d v, time := c.time + 1 })
    (hload : ∀ c d a, Inv c → keep d = false → d ≠ baseReg →
      Inv { c with pc := c.pc + 1, data := c.data.set d (c.data.mem a),
                   time := c.time + 1, touched := insert a c.touched })
    (hstore : ∀ c k v, Inv c → allowWr k = true →
      Inv { c with pc := c.pc + 1,
                   data := ⟨c.data.regs, Function.update c.data.mem (baseVal + k) v⟩,
                   time := c.time + 1, touched := insert (baseVal + k) c.touched })
    (hrdB : ∀ k, allowRd k = true → baseVal + k < B0)
    (hwrB : ∀ k, allowWr k = true → baseVal + k < B0) :
    BlockPostTouched (spec := spec) w M p o code.length Inv (fun _ c' => Inv c') (fun _ => B0) := by
  let tgts := collectTargets o code
  let absOf (k : Nat) := scrAbsAt baseReg keep allowRd allowWr o (o + code.length) tgts o
    (absInit baseReg) code k
  suffices hmain : ∀ (T : Nat) (c : RAMCfg r), o ≤ c.pc → c.pc ≤ o + code.length →
      Inv c → (∀ hk : c.pc - o < code.length, absSat baseVal c (absOf (c.pc - o))) →
      ∀ (c' : RAMCfg r),
        some c' ∈ support (runIn (spec := spec) w M p o (o + code.length) T c) →
        c'.pc = o + code.length ∧ Inv c' ∧ TouchedBelow B0 c c' by
    intro T c c' hpc hI hc'
    exact hmain T c (by omega) (by omega) hI
      (fun _ => by
        rw [show c.pc - o = 0 by omega]
        cases code with
        | nil => exact absSat_init baseReg baseVal (hbase c hI)
        | cons i rest =>
          show absSat baseVal c (if tgts.contains o then absInit baseReg else absInit baseReg)
          split_ifs <;> exact absSat_init baseReg baseVal (hbase c hI))
      c' hc'
  intro T c hlo hhi hI hsat
  induction h : T - c.time using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    intro c' hc'
    by_cases hR : InR o (o + code.length) c.pc
    · have hk : c.pc - o < code.length := by simp only [InR] at hR; omega
      have hpc_eq : o + (c.pc - o) = c.pc := by simp only [InR] at hR; omega
      have hi : p[c.pc]? = some (code[c.pc - o]'hk) := by
        have h0 := hb (c.pc - o) hk
        rw [hpc_eq, List.getElem?_eq_getElem hk] at h0; exact h0
      obtain ⟨nextAbs, hstep, hnext, _⟩ :=
        scrCheckAux_step baseReg keep allowRd allowWr o (o + code.length) tgts
          o (absInit baseReg) code hchk (c.pc - o) hk
      have hsat_cur : absSat baseVal c (absOf (c.pc - o)) := hsat hk
      set instr := code[c.pc - o]'hk
      cases hinstr : instr with
      | jump tgt =>
        simp only [hinstr, scrStepCheck, decide_eq_true_eq] at hstep
        by_cases htb : o ≤ tgt ∧ tgt ≤ o + code.length
        · rw [ite_eq_left htb] at hstep
          obtain ⟨hT, -, hrun⟩ := runIn_jump_inv hR (hinstr ▸ hi) hc'
          have htgt_in : tgts.contains tgt = true :=
            collectTargets_mem_jump o code (c.pc - o) hk tgt hinstr
          have hI' := hgoto c tgt hI
          have hsat' : ∀ hk' : tgt - o < code.length, absSat baseVal (goto c tgt) (absOf (tgt - o)) := by
            intro hk'
            obtain ⟨_, _, _, hreset⟩ :=
              scrCheckAux_step baseReg keep allowRd allowWr o (o + code.length) tgts
                o (absInit baseReg) code hchk (tgt - o) hk'
            dsimp only [absOf]
            rw [hreset (by simpa [show o + (tgt - o) = tgt by omega] using htgt_in)]
            exact absSat_init baseReg baseVal (hbase _ hI')
          obtain ⟨hpc', hIf, htch⟩ := ih (T - (c.time + 1)) (by omega) (goto c tgt) htb.1 htb.2 hI'
            hsat' rfl c' hrun
          exact ⟨hpc', hIf, TouchedBelow.goto_left.1 htch⟩
        · rw [ite_eq_right htb] at hstep; simp at hstep
      | branch cnd tgt =>
        simp only [hinstr, scrStepCheck, decide_eq_true_eq] at hstep
        by_cases htb : o ≤ tgt ∧ tgt ≤ o + code.length
        · rw [ite_eq_left htb] at hstep
          obtain ⟨hT, -, hrun⟩ := runIn_branch_inv hR (hinstr ▸ hi) hc'
          set pc' := if condHolds c cnd then tgt else c.pc + 1
          have hI' := hgoto c pc' hI
          have hpc'_b : o ≤ pc' ∧ pc' ≤ o + code.length := by
            dsimp only [pc']; split_ifs <;> omega
          have hsat' : ∀ hk' : pc' - o < code.length, absSat baseVal (goto c pc') (absOf (pc' - o)) := by
            intro hk'
            by_cases hcond : condHolds c cnd = true
            · have hpeq : pc' = tgt := by simp [pc', hcond]
              have htgt_in : tgts.contains tgt = true :=
                collectTargets_mem_branch o code (c.pc - o) hk cnd tgt hinstr
              obtain ⟨_, _, _, hreset⟩ :=
                scrCheckAux_step baseReg keep allowRd allowWr o (o + code.length) tgts
                  o (absInit baseReg) code hchk (tgt - o) (hpeq ▸ hk')
              dsimp only [absOf]
              rw [hpeq, hreset (by simpa [show o + (tgt - o) = tgt by omega] using htgt_in)]
              exact absSat_init baseReg baseVal (hbase _ (hpeq ▸ hI'))
            · have hpeq : pc' = c.pc + 1 := by simp [pc', hcond]
              have hsub : pc' - o = c.pc - o + 1 := by omega
              rw [Option.some.injEq] at hstep
              dsimp only [absOf]
              rw [hsub, hnext (hsub ▸ hk'), ← hstep]
              split_ifs <;> exact absSat_init baseReg baseVal (hbase _ hI')
          obtain ⟨hpc', hIf, htch⟩ := ih (T - (c.time + 1)) (by omega) (goto c pc')
            hpc'_b.1 hpc'_b.2 hI' hsat' rfl c' hrun
          exact ⟨hpc', hIf, TouchedBelow.goto_left.1 htch⟩
        · rw [ite_eq_right htb] at hstep; simp at hstep
      | const d v =>
        simp only [hinstr, scrStepCheck, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hstep
        by_cases hkd : keep d = false ∧ d ≠ baseReg
        · rw [ite_eq_left hkd, Option.some.injEq] at hstep
          obtain ⟨hT, -, hrun⟩ := runIn_simple_step_inv hR (hinstr ▸ hi) rfl hc'
          have hI' := hreg c d v hI hkd.1 hkd.2
          have hsat' : ∀ hk' : (exec (.const d v) c).pc - o < code.length,
              absSat baseVal (exec (.const d v) c) (absOf ((exec (.const d v) c).pc - o)) := by
            intro hk'
            have hsub : (exec (.const d v) c).pc - o = c.pc - o + 1 := by simp [exec]; omega
            dsimp only [absOf]
            rw [hsub, hnext (hsub ▸ hk')]
            split_ifs
            · exact absSat_init baseReg baseVal (hbase _ hI')
            · rw [← hstep]
              exact absSat_set_reg baseVal hsat_cur
                (fun i hi => by simp [exec, RAMData.set, hi])
                (by simp [exec, RAMData.set])
          exact ih (T - (c.time + 1)) (by omega) (exec (.const d v) c)
            (by simp [exec]; omega) (by simp [exec]; omega) hI' hsat' rfl c' (hinstr ▸ hrun)
        · rw [ite_eq_right hkd] at hstep; simp at hstep
      | copy d s =>
        simp only [hinstr, scrStepCheck, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hstep
        by_cases hkd : keep d = false ∧ d ≠ baseReg
        · rw [ite_eq_left hkd, Option.some.injEq] at hstep
          obtain ⟨hT, -, hrun⟩ := runIn_simple_step_inv hR (hinstr ▸ hi) rfl hc'
          have hI' := hreg c d (c.data.regs s) hI hkd.1 hkd.2
          have hsat' : ∀ hk' : (exec (.copy d s) c).pc - o < code.length,
              absSat baseVal (exec (.copy d s) c) (absOf ((exec (.copy d s) c).pc - o)) := by
            intro hk'
            have hsub : (exec (.copy d s) c).pc - o = c.pc - o + 1 := by simp [exec]; omega
            dsimp only [absOf]
            rw [hsub, hnext (hsub ▸ hk')]
            split_ifs
            · exact absSat_init baseReg baseVal (hbase _ hI')
            · rw [← hstep]
              refine absSat_set_reg baseVal (c' := exec (.copy d s) c) hsat_cur
                (fun i hi => by simp [exec, RAMData.set, hi]) ?_
              have hs := hsat_cur s
              dsimp only [absOf] at hs ⊢
              cases hv : scrAbsAt baseReg keep allowRd allowWr o (o + code.length) tgts o
                  (absInit baseReg) code (c.pc - o) s with
              | top => trivial
              | k n => rw [hv] at hs; simpa [exec, RAMData.set] using hs
              | baseOff n => rw [hv] at hs; simpa [exec, RAMData.set] using hs
          exact ih (T - (c.time + 1)) (by omega) (exec (.copy d s) c)
            (by simp [exec]; omega) (by simp [exec]; omega) hI' hsat' rfl c' (hinstr ▸ hrun)
        · rw [ite_eq_right hkd] at hstep; simp at hstep
      | bin op d a b =>
        simp only [hinstr, scrStepCheck, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hstep
        by_cases hkd : keep d = false ∧ d ≠ baseReg
        · rw [ite_eq_left hkd, Option.some.injEq] at hstep
          obtain ⟨hT, -, hrun⟩ := runIn_simple_step_inv hR (hinstr ▸ hi) rfl hc'
          have hI' := hreg c d (op.eval (c.data.regs a) (c.data.regs b)) hI hkd.1 hkd.2
          have hsat' : ∀ hk' : (exec (.bin op d a b) c).pc - o < code.length,
              absSat baseVal (exec (.bin op d a b) c) (absOf ((exec (.bin op d a b) c).pc - o)) := by
            intro hk'
            have hsub : (exec (.bin op d a b) c).pc - o = c.pc - o + 1 := by simp [exec]; omega
            dsimp only [absOf]
            rw [hsub, hnext (hsub ▸ hk')]
            split_ifs
            · exact absSat_init baseReg baseVal (hbase _ hI')
            · rw [← hstep]
              refine absSat_set_reg baseVal (c' := exec (.bin op d a b) c) hsat_cur
                (fun i hi => by simp [exec, RAMData.set, hi]) ?_
              have ha := hsat_cur a; have hb' := hsat_cur b
              dsimp only [absOf] at ha hb' ⊢
              cases op <;>
                cases hva : scrAbsAt baseReg keep allowRd allowWr o (o + code.length) tgts o
                  (absInit baseReg) code (c.pc - o) a <;>
                cases hvb : scrAbsAt baseReg keep allowRd allowWr o (o + code.length) tgts o
                  (absInit baseReg) code (c.pc - o) b <;>
                first
                | trivial
                | (rw [hva] at ha; rw [hvb] at hb'; simp only [absEvalBin, exec, RAMData.set,
                    RAMBinOp.eval, Function.update_self]; omega)
          exact ih (T - (c.time + 1)) (by omega) (exec (.bin op d a b) c)
            (by simp [exec]; omega) (by simp [exec]; omega) hI' hsat' rfl c' (hinstr ▸ hrun)
        · rw [ite_eq_right hkd] at hstep; simp at hstep
      | load d a =>
        simp only [hinstr, scrStepCheck, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hstep
        by_cases hkd : keep d = false ∧ d ≠ baseReg
        · rw [ite_eq_left hkd] at hstep
          cases hva : absOf (c.pc - o) a with
          | top | k _ => dsimp only [absOf] at hva; rw [hva] at hstep; simp at hstep
          | baseOff off =>
            dsimp only [absOf] at hva; rw [hva] at hstep; dsimp only at hstep
            by_cases hok : allowRd off = true
            · rw [ite_eq_left hok, Option.some.injEq] at hstep
              obtain ⟨hT, -, hrun⟩ := runIn_simple_step_inv hR (hinstr ▸ hi) rfl hc'
              have ha_eq : c.data.regs a = baseVal + off := by
                have := hsat_cur a; dsimp only [absOf] at this; rw [hva] at this; exact this
              have hI' := hload c d (c.data.regs a) hI hkd.1 hkd.2
              have hsat' : ∀ hk' : (exec (.load d a) c).pc - o < code.length,
                  absSat baseVal (exec (.load d a) c) (absOf ((exec (.load d a) c).pc - o)) := by
                intro hk'
                have hsub : (exec (.load d a) c).pc - o = c.pc - o + 1 := by simp [exec]; omega
                dsimp only [absOf]
                rw [hsub, hnext (hsub ▸ hk')]
                split_ifs
                · exact absSat_init baseReg baseVal (hbase _ hI')
                · rw [← hstep]
                  exact absSat_set_reg baseVal (c' := exec (.load d a) c) (v := .top) hsat_cur
                    (fun i hi => by simp [exec, RAMData.set, hi]) trivial
              obtain ⟨hpc', hIf, htch⟩ := ih (T - (c.time + 1)) (by omega) (exec (.load d a) c)
                (by simp [exec]; omega) (by simp [exec]; omega) hI' hsat' rfl c' (hinstr ▸ hrun)
              exact ⟨hpc', hIf,
                (TouchedBelow.of_insert rfl (ha_eq ▸ hrdB off hok)).trans htch⟩
            · rw [ite_eq_right hok] at hstep; simp at hstep
        · rw [ite_eq_right hkd] at hstep; simp at hstep
      | store a v =>
        simp only [hinstr, scrStepCheck] at hstep
        cases hva : absOf (c.pc - o) a with
        | top | k _ => dsimp only [absOf] at hva; rw [hva] at hstep; simp at hstep
        | baseOff off =>
          dsimp only [absOf] at hva; rw [hva] at hstep; dsimp only at hstep
          by_cases hok : allowWr off = true
          · rw [ite_eq_left hok, Option.some.injEq] at hstep
            obtain ⟨hT, -, hrun⟩ := runIn_simple_step_inv hR (hinstr ▸ hi) rfl hc'
            have ha_eq : c.data.regs a = baseVal + off := by
              have := hsat_cur a; dsimp only [absOf] at this; rw [hva] at this; exact this
            have hI' : Inv (exec (.store a v) c) := by
              have := hstore c off (c.data.regs v) hI hok
              simpa [exec, ha_eq] using this
            have hsat' : ∀ hk' : (exec (.store a v) c).pc - o < code.length,
                absSat baseVal (exec (.store a v) c) (absOf ((exec (.store a v) c).pc - o)) := by
              intro hk'
              have hsub : (exec (.store a v) c).pc - o = c.pc - o + 1 := by simp [exec]; omega
              dsimp only [absOf]
              rw [hsub, hnext (hsub ▸ hk')]
              split_ifs
              · exact absSat_init baseReg baseVal (hbase _ hI')
              · rw [← hstep]; exact hsat_cur
            obtain ⟨hpc', hIf, htch⟩ := ih (T - (c.time + 1)) (by omega) (exec (.store a v) c)
              (by simp [exec]; omega) (by simp [exec]; omega) hI' hsat' rfl c' (hinstr ▸ hrun)
            exact ⟨hpc', hIf,
              (TouchedBelow.of_insert rfl (ha_eq ▸ hwrB off hok)).trans htch⟩
          · rw [ite_eq_right hok] at hstep; simp at hstep
      | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ =>
        simp [hinstr, scrStepCheck] at hstep
    · rw [runIn_eq_ite, ite_eq_right hR] at hc'
      simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'
      rcases hc' with rfl
      simp only [InR] at hR
      exact ⟨by omega, hI, TouchedBelow.refl B0 c'⟩

/-- Straight-line (jump-free) scratch-region checker — independent of placement offset `o`, so
`by decide` succeeds even when `o : Nat` is a free variable. -/
@[expose] def scrStraightStep (baseReg : Fin r) (keep : Fin r → Bool)
    (allowRd allowWr : Nat → Bool) (abs : Fin r → AbsRegVal) (i : RAMInstr r) :
    Option (Fin r → AbsRegVal) :=
  match i with
  | .const d n =>
    if !keep d && (d != baseReg) then some (absSet abs d (.k n)) else none
  | .copy d s =>
    if !keep d && (d != baseReg) then some (absSet abs d (abs s)) else none
  | .bin op d a b =>
    if !keep d && (d != baseReg) then some (absSet abs d (absEvalBin op (abs a) (abs b))) else none
  | .load d a =>
    if !keep d && (d != baseReg) then
      match abs a with
      | .baseOff k => if allowRd k then some (absSet abs d .top) else none
      | _ => none
    else none
  | .store a _ =>
    match abs a with
    | .baseOff k => if allowWr k then some abs else none
    | _ => none
  | _ => none

@[expose] def scrStraightAux (baseReg : Fin r) (keep : Fin r → Bool)
    (allowRd allowWr : Nat → Bool) :
    (Fin r → AbsRegVal) → List (RAMInstr r) → Bool
  | _, [] => true
  | abs, i :: rest =>
    match scrStraightStep baseReg keep allowRd allowWr abs i with
    | some nextAbs => scrStraightAux baseReg keep allowRd allowWr nextAbs rest
    | none => false

@[expose] def scrStraightCheck (baseReg : Fin r) (keep : Fin r → Bool)
    (allowRd allowWr : Nat → Bool) (code : List (RAMInstr r)) : Bool :=
  scrStraightAux baseReg keep allowRd allowWr (absInit baseReg) code

private theorem scrStraightAux_isSimpleAll (baseReg : Fin r) (keep : Fin r → Bool)
    (allowRd allowWr : Nat → Bool) :
    ∀ (abs : Fin r → AbsRegVal) (code : List (RAMInstr r)),
      scrStraightAux baseReg keep allowRd allowWr abs code = true →
      isSimpleAll code = true
  | _, [], _ => rfl
  | abs, i :: rest, h => by
    simp only [scrStraightAux] at h
    cases hst : scrStraightStep baseReg keep allowRd allowWr abs i with
    | none => rw [hst] at h; simp at h
    | some na =>
      rw [hst] at h
      have hsim : isSimple i = true := by
        cases i <;> first | rfl | simp [scrStraightStep] at hst
      simp only [isSimpleAll_cons, hsim, scrStraightAux_isSimpleAll baseReg keep allowRd allowWr na rest h,
        Bool.and_self]

private theorem scrStraightAux_sound {B0 : Nat} (baseReg : Fin r) (baseVal : Nat)
    (keep : Fin r → Bool) (allowRd allowWr : Nat → Bool) (Inv : RAMCfg r → Prop)
    (hreg : ∀ c d v, Inv c → keep d = false → d ≠ baseReg →
      Inv { c with pc := c.pc + 1, data := c.data.set d v, time := c.time + 1 })
    (hload : ∀ c d a, Inv c → keep d = false → d ≠ baseReg →
      Inv { c with pc := c.pc + 1, data := c.data.set d (c.data.mem a),
                   time := c.time + 1, touched := insert a c.touched })
    (hstore : ∀ c k v, Inv c → allowWr k = true →
      Inv { c with pc := c.pc + 1,
                   data := ⟨c.data.regs, Function.update c.data.mem (baseVal + k) v⟩,
                   time := c.time + 1, touched := insert (baseVal + k) c.touched })
    (hrdB : ∀ k, allowRd k = true → baseVal + k < B0)
    (hwrB : ∀ k, allowWr k = true → baseVal + k < B0) :
    ∀ (abs : Fin r → AbsRegVal) (code : List (RAMInstr r)) (c : RAMCfg r),
      scrStraightAux baseReg keep allowRd allowWr abs code = true →
      Inv c → absSat baseVal c abs →
      Inv (execs code c) ∧ InstrsTouchedBelow B0 code c
  | _, [], _, _, hI, _ => ⟨hI, trivial⟩
  | abs, i :: rest, c, h, hI, hsat => by
    simp only [scrStraightAux] at h
    cases hst : scrStraightStep baseReg keep allowRd allowWr abs i with
    | none => rw [hst] at h; simp at h
    | some na =>
      rw [hst] at h
      cases i with
      | const d v =>
        simp only [scrStraightStep, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hst
        by_cases hkd : keep d = false ∧ d ≠ baseReg
        · rw [ite_eq_left hkd, Option.some.injEq] at hst; subst hst
          have hI' := hreg c d v hI hkd.1 hkd.2
          have hsat' : absSat baseVal (exec (.const d v) c) (absSet abs d (.k v)) :=
            absSat_set_reg baseVal hsat
              (fun j hj => by simp [exec, RAMData.set, hj])
              (by simp [exec, RAMData.set])
          obtain ⟨hIf, htb⟩ := scrStraightAux_sound baseReg baseVal keep allowRd allowWr Inv
            hreg hload hstore hrdB hwrB _ rest (exec (.const d v) c) h hI' hsat'
          exact ⟨hIf, ⟨trivial, htb⟩⟩
        · rw [ite_eq_right hkd] at hst; simp at hst
      | copy d s =>
        simp only [scrStraightStep, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hst
        by_cases hkd : keep d = false ∧ d ≠ baseReg
        · rw [ite_eq_left hkd, Option.some.injEq] at hst; subst hst
          have hI' := hreg c d (c.data.regs s) hI hkd.1 hkd.2
          have hsat' : absSat baseVal (exec (.copy d s) c) (absSet abs d (abs s)) := by
            refine absSat_set_reg baseVal hsat
              (fun j hj => by simp [exec, RAMData.set, hj]) ?_
            have hs := hsat s
            cases hv : abs s with
            | top => trivial
            | k n => rw [hv] at hs; simpa [exec, RAMData.set] using hs
            | baseOff n => rw [hv] at hs; simpa [exec, RAMData.set] using hs
          obtain ⟨hIf, htb⟩ := scrStraightAux_sound baseReg baseVal keep allowRd allowWr Inv
            hreg hload hstore hrdB hwrB _ rest (exec (.copy d s) c) h hI' hsat'
          exact ⟨hIf, ⟨trivial, htb⟩⟩
        · rw [ite_eq_right hkd] at hst; simp at hst
      | bin op d a b =>
        simp only [scrStraightStep, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hst
        by_cases hkd : keep d = false ∧ d ≠ baseReg
        · rw [ite_eq_left hkd, Option.some.injEq] at hst; subst hst
          have hI' := hreg c d (op.eval (c.data.regs a) (c.data.regs b)) hI hkd.1 hkd.2
          have hsat' : absSat baseVal (exec (.bin op d a b) c)
              (absSet abs d (absEvalBin op (abs a) (abs b))) := by
            refine absSat_set_reg baseVal hsat
              (fun j hj => by simp [exec, RAMData.set, hj]) ?_
            have ha := hsat a; have hb' := hsat b
            cases op <;> cases hva : abs a <;> cases hvb : abs b <;>
              first
              | trivial
              | (rw [hva] at ha; rw [hvb] at hb'; simp only [absEvalBin, exec, RAMData.set,
                  RAMBinOp.eval, Function.update_self]; omega)
          obtain ⟨hIf, htb⟩ := scrStraightAux_sound baseReg baseVal keep allowRd allowWr Inv
            hreg hload hstore hrdB hwrB _ rest (exec (.bin op d a b) c) h hI' hsat'
          exact ⟨hIf, ⟨trivial, htb⟩⟩
        · rw [ite_eq_right hkd] at hst; simp at hst
      | load d a =>
        simp only [scrStraightStep, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hst
        by_cases hkd : keep d = false ∧ d ≠ baseReg
        · rw [ite_eq_left hkd] at hst
          cases hva : abs a with
          | top | k _ => rw [hva] at hst; simp at hst
          | baseOff off =>
            rw [hva] at hst; dsimp only at hst
            by_cases hok : allowRd off = true
            · rw [ite_eq_left hok, Option.some.injEq] at hst; subst hst
              have ha_eq : c.data.regs a = baseVal + off := by
                have := hsat a; rw [hva] at this; exact this
              have hI' := hload c d (c.data.regs a) hI hkd.1 hkd.2
              have hsat' : absSat baseVal (exec (.load d a) c) (absSet abs d .top) :=
                absSat_set_reg baseVal hsat
                  (fun j hj => by simp [exec, RAMData.set, hj]) trivial
              obtain ⟨hIf, htb⟩ := scrStraightAux_sound baseReg baseVal keep allowRd allowWr Inv
                hreg hload hstore hrdB hwrB _ rest (exec (.load d a) c) h hI' hsat'
              exact ⟨hIf, ⟨show c.data.regs a < B0 by rw [ha_eq]; exact hrdB off hok, htb⟩⟩
            · rw [ite_eq_right hok] at hst; simp at hst
        · rw [ite_eq_right hkd] at hst; simp at hst
      | store a v =>
        simp only [scrStraightStep] at hst
        cases hva : abs a with
        | top | k _ => rw [hva] at hst; simp at hst
        | baseOff off =>
          rw [hva] at hst; dsimp only at hst
          by_cases hok : allowWr off = true
          · rw [ite_eq_left hok, Option.some.injEq] at hst; subst hst
            have ha_eq : c.data.regs a = baseVal + off := by
              have := hsat a; rw [hva] at this; exact this
            have hI' : Inv (exec (.store a v) c) := by
              have := hstore c off (c.data.regs v) hI hok
              simpa [exec, ha_eq] using this
            obtain ⟨hIf, htb⟩ := scrStraightAux_sound baseReg baseVal keep allowRd allowWr Inv
              hreg hload hstore hrdB hwrB _ rest (exec (.store a v) c) h hI' hsat
            exact ⟨hIf, ⟨show c.data.regs a < B0 by rw [ha_eq]; exact hwrB off hok, htb⟩⟩
          · rw [ite_eq_right hok] at hst; simp at hst
      | jump _ | branch _ _ | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ =>
        simp [scrStraightStep] at hst

/-- **Free-offset straight-line scratch-region soundness**: closes any straight-line sequence of
`.const`, `.copy`, `.bin`, `ldScr`, `stScr`, `loadOff`, `storeOff`, etc. by `by decide` even when
the placement offset `o : Nat` is a free variable! -/
theorem scrStraight_pt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w B0 : Nat} {M : RAMMacros} {p : RAMProgram r} {o : Nat}
    (baseReg : Fin r) (baseVal : Nat) (keep : Fin r → Bool)
    (allowRd allowWr : Nat → Bool) (Inv : RAMCfg r → Prop)
    (code : List (RAMInstr r))
    (hb : BlockAt p o code)
    (hchk : scrStraightCheck baseReg keep allowRd allowWr code = true)
    (hbase : ∀ c, Inv c → c.data.regs baseReg = baseVal)
    (hreg : ∀ c d v, Inv c → keep d = false → d ≠ baseReg →
      Inv { c with pc := c.pc + 1, data := c.data.set d v, time := c.time + 1 })
    (hload : ∀ c d a, Inv c → keep d = false → d ≠ baseReg →
      Inv { c with pc := c.pc + 1, data := c.data.set d (c.data.mem a),
                   time := c.time + 1, touched := insert a c.touched })
    (hstore : ∀ c k v, Inv c → allowWr k = true →
      Inv { c with pc := c.pc + 1,
                   data := ⟨c.data.regs, Function.update c.data.mem (baseVal + k) v⟩,
                   time := c.time + 1, touched := insert (baseVal + k) c.touched })
    (hrdB : ∀ k, allowRd k = true → baseVal + k < B0)
    (hwrB : ∀ k, allowWr k = true → baseVal + k < B0) :
    BlockPostTouched (spec := spec) w M p o code.length Inv (fun _ c' => Inv c') (fun _ => B0) :=
  simple_blockPostTouched code hb
    (scrStraightAux_isSimpleAll baseReg keep allowRd allowWr _ code hchk)
    fun c _ hI _ =>
      scrStraightAux_sound baseReg baseVal keep allowRd allowWr Inv hreg hload hstore hrdB hwrB
        (absInit baseReg) code c hchk hI (absSat_init baseReg baseVal (hbase c hI))

/-- Register-only frame checker (no `store`, avoids registers in `avoid`). -/
@[expose] def writesReg : RAMInstr r → Option (Fin r)
  | .const d _ | .copy d _ | .bin _ d _ _ | .load d _ => some d
  | _ => none

@[expose] def isStore : RAMInstr r → Bool
  | .store _ _ => true
  | _ => false

@[expose] def RegOnlyAvoid (avoid : List (Fin r)) : List (RAMInstr r) → Bool
  | [] => true
  | i :: is => !isStore i && (match writesReg i with
      | some d => !avoid.contains d
      | none => true) && RegOnlyAvoid avoid is

theorem execs_regOnly (avoid : List (Fin r)) :
    ∀ (is : List (RAMInstr r)) (c : RAMCfg r), RegOnlyAvoid avoid is = true →
      (execs is c).data.mem = c.data.mem ∧ ∀ x ∈ avoid, (execs is c).data.regs x = c.data.regs x
  | [], _, _ => ⟨rfl, fun _ _ => rfl⟩
  | i :: is, c, h => by
    simp only [RegOnlyAvoid, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨hs, hw⟩, hr⟩ := h
    have h1 : (exec i c).data.mem = c.data.mem ∧ ∀ x ∈ avoid, (exec i c).data.regs x = c.data.regs x := by
      cases i with
      | store => simp [isStore] at hs
      | const d _ | copy d _ | bin _ d _ _ | load d _ =>
        simp only [writesReg, Bool.not_eq_eq_eq_not, Bool.not_true] at hw
        refine ⟨rfl, fun x hx => ?_⟩
        have hne : x ≠ d := fun e => by subst e; simp_all
        simp [exec, RAMData.set, Function.update_of_ne hne]
      | _ => exact ⟨rfl, fun _ _ => rfl⟩
    obtain ⟨ihm, ihr⟩ := execs_regOnly avoid is (exec i c) hr
    exact ⟨ihm.trans h1.1, fun x hx => (ihr x hx).trans (h1.2 x hx)⟩

end ReflectiveCheckers

/-! ## §4. `DetBT` combinators (unified `DetB` + `TouchedBelow`) -/

section DetBT

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {r w : Nat} {M : RAMMacros} {p : RAMProgram r}

/-- Deterministic straight-line/control block carrying both postcondition `Q` and touched bound `B`. -/
abbrev DetBT (w : Nat) (M : RAMMacros) (p : RAMProgram r) (o len : Nat) (Pre : RAMCfg r → Prop)
    (g : RAMCfg r → RAMCfg r) (Q : RAMCfg r → RAMCfg r → Prop) (t : Nat)
    (B : RAMCfg r → Nat) : Prop :=
  DetB (spec := spec) w M p o len Pre g (fun c c' => Q c c' ∧ TouchedBelow (B c) c c') t

theorem DetBT.toDetB {o len t : Nat} {Pre : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Q : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : DetBT (spec := spec) w M p o len Pre g Q t B) :
    DetB (spec := spec) w M p o len Pre g Q t :=
  h.mono' (fun _ hc => hc) (fun _ _ _ hq => hq.1) le_rfl

theorem DetBT.toBlockPostTouched {o len t : Nat} {Pre : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Q : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : DetBT (spec := spec) w M p o len Pre g Q t B) :
    BlockPostTouched (spec := spec) w M p o len Pre Q B :=
  BlockPostTouched.of_detB h.toDetB (blockTouched_of_det h (fun _ hpc hc => (h.facts hpc hc).2.1.2))

theorem DetBT.toBlockExitsTouched {o len t : Nat} {Pre : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Q : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : DetBT (spec := spec) w M p o len Pre g Q t B) :
    BlockExitsTouched (spec := spec) w M p o len Pre B :=
  h.toBlockPostTouched.toBlockExitsTouched

theorem detBT_straight (is : List (RAMInstr r)) (o : Nat) {Pre : RAMCfg r → Prop}
    {Q : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat} (hb : BlockAt p o is)
    (hsafe : ∀ c, Pre c → SafeAll w is c)
    (hpost : ∀ c, c.pc = o → Pre c → Q c (execs is c) ∧ InstrsTouchedBelow (B c) is c) :
    DetBT (spec := spec) w M p o is.length Pre (execs is) Q is.length B :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) is o hb).mono' hsafe
    (fun c hpc hc _ => ⟨(hpost c hpc hc).1, execs_touchedBelow (hpost c hpc hc).2⟩) le_rfl

theorem detBT_seq {o la lb tA tB : Nat} {PreA PreB : RAMCfg r → Prop}
    {gA gB : RAMCfg r → RAMCfg r} {QA QB : RAMCfg r → RAMCfg r → Prop}
    {BA BB B : RAMCfg r → Nat}
    (hA : DetBT (spec := spec) w M p o la PreA gA QA tA BA)
    (hB : DetBT (spec := spec) w M p (o + la) lb PreB gB QB tB BB)
    (hmid : ∀ c, c.pc = o → PreA c → QA c (gA c) → PreB (gA c))
    (hBA : ∀ c, c.pc = o → PreA c → BA c ≤ B c)
    (hBB : ∀ c, c.pc = o → PreA c → QA c (gA c) → BB (gA c) ≤ B c) :
    DetBT (spec := spec) w M p o (la + lb) PreA (fun c => gB (gA c))
      (fun c c'' => QA c (gA c) ∧ QB (gA c) c'') (tA + tB) B :=
  (det_seq hA hB (fun c hpc hc hq => hmid c hpc hc hq.1)).mono'
    (fun _ h => h)
    (fun c hpc hc ⟨⟨hqa, hta⟩, ⟨hqb, htb⟩⟩ =>
      ⟨⟨hqa, hqb⟩, (hta.mono (hBA c hpc hc)).trans (htb.mono (hBB c hpc hc hqa))⟩)
    le_rfl

end DetBT

end Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore
