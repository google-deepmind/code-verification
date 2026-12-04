/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.Basic  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.BitCopy  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.LoopV  -- proof-setup: allow-public-import

/-!
# Touched-address sidecar for `Templates.BitCopy` and deterministic loop combinators

Untrusted, strictly additive sidecar proving touched-address bounds for `BitCopy` (`rdCode`,
`wrCode`, `stepCode`, `bodyCode`, `copyLoop`), together with reusable `DetB`-loop touched bridges
(`det_loop_blockExitsTouched`, `det_loopK_blockExitsTouched`, `det_ite_true_blockExitsTouched`,
`det_ite_false_blockExitsTouched`) shared across template sidecars.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.Templates.BitCopy

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits
  ramInstrPreCost ramStepWithin)
open Computational.Proofs.WordRAM.RamLib.Run (obind mem_support_obind runIn runInK InR runIn_out
  runIn_eq_ite runIn_sub runIn_some)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_time condHolds ramStep_jump
  ramStep_branch)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll execs_pc execs_cons execs_nil)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB loopG det_loop det_ite_true
  det_ite_false)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (det_loopV)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB u1 u2 u3
  u4 u5 rdCode wrCode stepCode bodyCode copyLoop CopyInv bodyG body_det)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow isSimpleAll
  InstrTouchedBelow InstrsTouchedBelow instrsTouchedBelow_append execs_touchedBelow
  runIn_simple_tail runIn_some_mono_T BlockTouched BlockExitsTouched blockExitsTouched_of_det
  touchedBelow_of_blockSpec touchedBelow_of_det simple_blockExitsTouched simple_blockTouched)

/-! ## 1. Reusable deterministic control-flow touched bridges -/

section DetControlTouched

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {r w : Nat} {M : RAMMacros} {p : RAMProgram r}

/-- **`det_loop` → `BlockExitsTouched`**: reuses the per-iteration `DetB` body invariant as a black
box and checks `BlockTouched` only on the loop body `[o + 1, o + 1 + lb)`. -/
theorem det_loop_blockExitsTouched {o lb tB B : Nat} (cnd : RAMCond r)
    (Inv : Nat → RAMCfg r → Prop) {gB : RAMCfg r → RAMCfg r}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2)))
    (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hB : ∀ k, DetB (spec := spec) w M p (o + 1) lb (Inv (k + 1)) gB (fun _ c' => Inv k c') tB)
    (hTB : ∀ k, BlockTouched (spec := spec) w M p (o + 1) lb (Inv (k + 1)) (fun _ => B))
    (K : Nat) :
    BlockExitsTouched (spec := spec) w M p o (lb + 2) (Inv K) (fun _ => B) := by
  have hL := det_loop (spec := spec) (w := w) (M := M) (p := p) cnd Inv hbr hj hInv hcnd0 hcndS hB K
  refine blockExitsTouched_of_det hL (fun c _ hc => ?_)
  suffices ∀ (k : Nat) (c : RAMCfg r), Inv k c →
      TouchedBelow B c (loopG o (o + lb + 2) gB k c) from this K c hc
  intro k
  induction k with
  | zero =>
    intro c _
    exact TouchedBelow.goto_self B c (o + lb + 2)
  | succ k ih =>
    intro c hk
    simp only [loopG]
    have hpc₁ : (goto c (o + 1)).pc = o + 1 := rfl
    have hk₁ : Inv (k + 1) (goto c (o + 1)) := hInv (k + 1) c (o + 1) hk
    have hInv_next : Inv k (gB (goto c (o + 1))) := ((hB k).facts hpc₁ hk₁).2.1
    have hT₁ : TouchedBelow B (goto c (o + 1)) (gB (goto c (o + 1))) :=
      touchedBelow_of_det (hB k) (hTB k) hpc₁ hk₁
    have hT₂ := ih (goto (gB (goto c (o + 1))) o) (hInv k _ o hInv_next)
    exact (TouchedBelow.goto_left.1 hT₁).trans (TouchedBelow.goto_left.1 hT₂)

/-- **`det_loop` → `BlockTouched`**. -/
theorem det_loop_blockTouched {o lb tB B : Nat} (cnd : RAMCond r)
    (Inv : Nat → RAMCfg r → Prop) {gB : RAMCfg r → RAMCfg r}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2)))
    (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hB : ∀ k, DetB (spec := spec) w M p (o + 1) lb (Inv (k + 1)) gB (fun _ c' => Inv k c') tB)
    (hTB : ∀ k, BlockTouched (spec := spec) w M p (o + 1) lb (Inv (k + 1)) (fun _ => B))
    (K : Nat) :
    BlockTouched (spec := spec) w M p o (lb + 2) (Inv K) (fun _ => B) :=
  (det_loop_blockExitsTouched cnd Inv hbr hj hInv hcnd0 hcndS hB hTB K).toBlockTouched

/-- **`det_loopK` → `BlockExitsTouched`**: iteration-dependent body time and exit function. -/
theorem det_loopK_blockExitsTouched {o lb B : Nat} (tB : Nat → Nat) (cnd : RAMCond r)
    (Inv : Nat → RAMCfg r → Prop) (κ : RAMCfg r → Nat)
    (hbr : p[o]? = some (.branch cnd (o + lb + 2)))
    (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hκ : ∀ k c, Inv (k + 1) c → κ c = k + 1)
    (hB : ∀ k, ∃ g, DetB (spec := spec) w M p (o + 1) lb (Inv (k + 1)) g
      (fun _ c' => Inv k c') (tB k))
    (hTB : ∀ k, BlockTouched (spec := spec) w M p (o + 1) lb (Inv (k + 1)) (fun _ => B))
    (K : Nat) :
    BlockExitsTouched (spec := spec) w M p o (lb + 2) (Inv K) (fun _ => B) := by
  classical
  choose G hG using hB
  let gB : RAMCfg r → RAMCfg r := fun c => G (κ c - 1) c
  have hB' : ∀ k, DetB (spec := spec) w M p (o + 1) lb (Inv (k + 1)) gB
      (fun _ c' => Inv k c') (tB k) :=
    fun k => (hG k).congr_g (fun c _ hc => by dsimp only [gB]; rw [hκ k c hc]; rfl)
  have hL := det_loopV (spec := spec) (w := w) (M := M) (p := p) (gB := gB) tB cnd Inv
    hbr hj hInv hcnd0 hcndS hB' K
  refine blockExitsTouched_of_det hL (fun c _ hc => ?_)
  suffices ∀ (k : Nat) (c : RAMCfg r), Inv k c →
      TouchedBelow B c (loopG o (o + lb + 2) gB k c) from this K c hc
  intro k
  induction k with
  | zero =>
    intro c _
    exact TouchedBelow.goto_self B c (o + lb + 2)
  | succ k ih =>
    intro c hk
    simp only [loopG]
    have hpc₁ : (goto c (o + 1)).pc = o + 1 := rfl
    have hk₁ : Inv (k + 1) (goto c (o + 1)) := hInv (k + 1) c (o + 1) hk
    have hInv_next : Inv k (gB (goto c (o + 1))) := ((hB' k).facts hpc₁ hk₁).2.1
    have hT₁ : TouchedBelow B (goto c (o + 1)) (gB (goto c (o + 1))) :=
      touchedBelow_of_det (hB' k) (hTB k) hpc₁ hk₁
    have hT₂ := ih (goto (gB (goto c (o + 1))) o) (hInv k _ o hInv_next)
    exact (TouchedBelow.goto_left.1 hT₁).trans (TouchedBelow.goto_left.1 hT₂)

/-- **`det_ite_true` → `BlockExitsTouched`**. -/
theorem det_ite_true_blockExitsTouched {o le lt tT : Nat} (cnd : RAMCond r)
    {Pre PreT : RAMCfg r → Prop} {gT : RAMCfg r → RAMCfg r} {QT : RAMCfg r → RAMCfg r → Prop}
    {B : RAMCfg r → Nat}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hT : DetB (spec := spec) w M p (o + le + 2) lt PreT gT QT tT)
    (hTT : BlockTouched (spec := spec) w M p (o + le + 2) lt PreT B)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = true)
    (hPT : ∀ c, c.pc = o → Pre c → PreT (goto c (o + le + 2)))
    (hB : ∀ c, c.pc = o → Pre c → B (goto c (o + le + 2)) ≤ B c) :
    BlockExitsTouched (spec := spec) w M p o (le + 2 + lt) Pre B := by
  have hIte := det_ite_true (spec := spec) (w := w) (M := M) (p := p) cnd hbr hj hT hc hPT
  refine blockExitsTouched_of_det hIte (fun c hpc hP => ?_)
  have ht := touchedBelow_of_det hT hTT (c := goto c (o + le + 2)) rfl (hPT c hpc hP)
  exact (TouchedBelow.goto_left.1 ht).mono (hB c hpc hP)

/-- **`det_ite_false` → `BlockExitsTouched`**. -/
theorem det_ite_false_blockExitsTouched {o le lt tE : Nat} (cnd : RAMCond r)
    {Pre PreE : RAMCfg r → Prop} {gE : RAMCfg r → RAMCfg r} {QE : RAMCfg r → RAMCfg r → Prop}
    {B : RAMCfg r → Nat}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hE : DetB (spec := spec) w M p (o + 1) le PreE gE QE tE)
    (hTE : BlockTouched (spec := spec) w M p (o + 1) le PreE B)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = false)
    (hPE : ∀ c, c.pc = o → Pre c → PreE (goto c (o + 1)))
    (hB : ∀ c, c.pc = o → Pre c → B (goto c (o + 1)) ≤ B c) :
    BlockExitsTouched (spec := spec) w M p o (le + 2 + lt) Pre B := by
  have hIte := det_ite_false (spec := spec) (w := w) (M := M) (p := p) (lt := lt)
    cnd hbr hj hE hc hPE
  refine blockExitsTouched_of_det hIte (fun c hpc hP => ?_)
  have ht := touchedBelow_of_det hE hTE (c := goto c (o + 1)) rfl (hPE c hpc hP)
  exact TouchedBelow.goto_right.2 ((TouchedBelow.goto_left.1 ht).mono (hB c hpc hP))

/-! ### Model-free `BlockPostTouched` (`simple`, `seq`, `ite`, `while`, `of_blockSpec`) -/

/-- Unfold one `.jump dst` step at the head of a non-faulting `runIn` execution. -/
theorem runIn_jump_mem {lo hi T dst : Nat} {c c' : RAMCfg r} (hR : InR lo hi c.pc)
    (hj : p[c.pc]? = some (.jump dst))
    (hc' : some c' ∈ support (runIn (spec := spec) w M p lo hi T c)) :
    c.time < T ∧ some c' ∈ support (runIn (spec := spec) w M p lo hi T (goto c dst)) := by
  rw [runIn_eq_ite, ite_eq_left hR] at hc'
  split_ifs at hc' with hT
  · unfold ramStepWithin at hc'
    rw [hj] at hc'
    dsimp only at hc'
    split_ifs at hc' with hpre
    · rw [ramStep_jump (spec := spec) w M p c dst hj, pure_bind] at hc'
      dsimp only at hc'
      split_ifs at hc' with hpost
      · rw [pure_bind] at hc'
        simp only [runInK, goto_time, Nat.lt_succ_self, ite_true] at hc'
        exact ⟨hT, hc'⟩
      · simp [runInK] at hc'
    · simp [runInK] at hc'
  · simp at hc'

/-- Unfold one `.branch cnd dst` step at the head of a non-faulting `runIn` execution. -/
theorem runIn_branch_mem {lo hi T dst : Nat} {cnd : RAMCond r} {c c' : RAMCfg r}
    (hR : InR lo hi c.pc) (hbr : p[c.pc]? = some (.branch cnd dst))
    (hc' : some c' ∈ support (runIn (spec := spec) w M p lo hi T c)) :
    c.time < T ∧ some c' ∈ support (runIn (spec := spec) w M p lo hi T
      (goto c (if condHolds c cnd then dst else c.pc + 1))) := by
  rw [runIn_eq_ite, ite_eq_left hR] at hc'
  split_ifs at hc' with hT
  · unfold ramStepWithin at hc'
    rw [hbr] at hc'
    dsimp only at hc'
    split_ifs at hc' with hpre
    · rw [ramStep_branch (spec := spec) w M p c cnd dst hbr, pure_bind] at hc'
      dsimp only at hc'
      have hle2 : (goto c (if condHolds c cnd then dst else c.pc + 1)).time ≤ T := by simp; omega
      rw [ite_eq_left hle2, pure_bind] at hc'
      simp only [runInK, goto_time, Nat.lt_succ_self, ite_true] at hc'
      exact ⟨hT, hc'⟩
    · simp [runInK] at hc'
  · simp at hc'

/-- **Model-free block contract with relational postcondition**: every exit `some c'` of
`runIn w M p o (o + len) T c` from `c.pc = o` with `Pre c` exits at `o + len`, satisfies
`Post c c'`, and touches only `< B c` — with **no** existential model or `SafeAll` obligations. -/
@[expose] def BlockPostTouched (w : Nat) (M : RAMMacros) (p : RAMProgram r) (o len : Nat)
    (Pre : RAMCfg r → Prop) (Post : RAMCfg r → RAMCfg r → Prop) (B : RAMCfg r → Nat) : Prop :=
  ∀ (T : Nat) (c c' : RAMCfg r), c.pc = o → Pre c →
    some c' ∈ support (runIn (spec := spec) w M p o (o + len) T c) →
    c'.pc = o + len ∧ Post c c' ∧ TouchedBelow (B c) c c'

theorem BlockPostTouched.toBlockExitsTouched {o len : Nat} {Pre : RAMCfg r → Prop}
    {Post : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : BlockPostTouched (spec := spec) w M p o len Pre Post B) :
    BlockExitsTouched (spec := spec) w M p o len Pre B :=
  fun T c c' hpc hc hc' => let ⟨h1, _, h3⟩ := h T c c' hpc hc hc'; ⟨h1, h3⟩

theorem BlockPostTouched.toBlockTouched {o len : Nat} {Pre : RAMCfg r → Prop}
    {Post : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : BlockPostTouched (spec := spec) w M p o len Pre Post B) :
    BlockTouched (spec := spec) w M p o len Pre B :=
  h.toBlockExitsTouched.toBlockTouched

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

/-- **Simple straight-line `BlockPostTouched` (NO `SafeAll` proof needed!)**: `runIn_simple_tail`
automatically supplies `SafeAll w is c` and `c' = execs is c`. -/
theorem BlockPostTouched.of_simple {o : Nat} (is : List (RAMInstr r)) {Pre : RAMCfg r → Prop}
    {Post : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (hb : BlockAt p o is) (hsimp : isSimpleAll is = true)
    (htch : ∀ c, c.pc = o → Pre c → SafeAll w is c → InstrsTouchedBelow (B c) is c)
    (hpst : ∀ c, c.pc = o → Pre c → SafeAll w is c → Post c (execs is c)) :
    BlockPostTouched (spec := spec) w M p o is.length Pre Post B := by
  intro T c c' hpc hc hc'
  obtain ⟨hs, rfl⟩ := runIn_simple_tail w M p o T is o c c' le_rfl hpc hb hsimp hc'
  exact ⟨by rw [execs_pc, hpc], hpst c hpc hc hs, execs_touchedBelow (htch c hpc hc hs)⟩

/-- Bridge any existing `BlockSpec` + `BlockTouched` into `BlockPostTouched`. -/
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
  exact ⟨hpc', hpst, touchedBelow_of_blockSpec hS hT hpc hc hc''⟩

/-- **Model-free sequential composition** of `BlockPostTouched`. -/
theorem BlockPostTouched.seq {o la lb : Nat} {PreA PreB : RAMCfg r → Prop}
    {PostA PostB Post : RAMCfg r → RAMCfg r → Prop} {BA BB B : RAMCfg r → Nat}
    (hA : BlockPostTouched (spec := spec) w M p o la PreA PostA BA)
    (hB : BlockPostTouched (spec := spec) w M p (o + la) lb PreB PostB BB)
    (hBA : ∀ c, c.pc = o → PreA c → BA c ≤ B c)
    (hmid : ∀ c c₁, c.pc = o → PreA c → c₁.pc = o + la → PostA c c₁ →
      PreB c₁ ∧ BB c₁ ≤ B c)
    (hpost : ∀ c c₁ c₂, c.pc = o → PreA c → c₁.pc = o + la → PostA c c₁ →
      c₂.pc = o + la + lb → PostB c₁ c₂ → Post c c₂) :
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
  exact ⟨by omega, hpost c c₁ c₂ hpc hc hpc₁ hpA hpc₃ hpB,
    (t1.mono (hBA c hpc hc)).trans (t2.mono hBB)⟩

/-- **Model-free `ite` `BlockPostTouched`** (layout `branch cnd (o + le + 2) :: elseArm ++ [jump] ++
thenArm`, with **no** `BlockSpec` needed on either arm). -/
theorem BlockPostTouched.of_ite {o le lt : Nat} (cnd : RAMCond r)
    {Pre PreT PreE : RAMCfg r → Prop} {PostT PostE Post : RAMCfg r → RAMCfg r → Prop}
    {BT BE B : RAMCfg r → Nat}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hT : BlockPostTouched (spec := spec) w M p (o + le + 2) lt PreT PostT BT)
    (hE : BlockPostTouched (spec := spec) w M p (o + 1) le PreE PostE BE)
    (hPT : ∀ c, c.pc = o → Pre c → condHolds c cnd = true →
      PreT (goto c (o + le + 2)) ∧ BT (goto c (o + le + 2)) ≤ B c)
    (hPE : ∀ c, c.pc = o → Pre c → condHolds c cnd = false →
      PreE (goto c (o + 1)) ∧ BE (goto c (o + 1)) ≤ B c)
    (hQT : ∀ c c', c.pc = o → Pre c → condHolds c cnd = true →
      PostT (goto c (o + le + 2)) c' → Post c c')
    (hQE : ∀ c c₁, c.pc = o → Pre c → condHolds c cnd = false →
      PostE (goto c (o + 1)) c₁ → Post c (goto c₁ (o + (le + 2 + lt)))) :
    BlockPostTouched (spec := spec) w M p o (le + 2 + lt) Pre Post B := by
  intro T c c' hpc hc hc'
  have hbr' : p[c.pc]? = some (.branch cnd (o + le + 2)) := by rwa [hpc]
  obtain ⟨_, hc'₁⟩ := runIn_branch_mem (by simp only [InR]; omega) hbr' hc'
  rw [hpc] at hc'₁
  cases hq : condHolds c cnd
  · simp only [hq, Bool.false_eq_true, ite_false] at hc'₁
    rw [runIn_sub (spec := spec) w M p (a := o + 1) (b := o + 1 + le) T ⟨by omega, by omega⟩]
      at hc'₁
    obtain ⟨c₁, hc₁, hc'₂⟩ := mem_support_obind hc'₁
    obtain ⟨hpreE, hBE⟩ := hPE c hpc hc hq
    obtain ⟨hpc₁, hpE, tE⟩ := hE T (goto c (o + 1)) c₁ rfl hpreE hc₁
    have hj' : p[c₁.pc]? = some (.jump (o + (le + 2 + lt))) := by rwa [hpc₁]
    obtain ⟨_, hc'₃⟩ := runIn_jump_mem (by simp only [InR]; omega) hj' hc'₂
    rw [runIn_out w M p o (o + (le + 2 + lt)) T _ (by simp only [InR, goto]; omega)] at hc'₃
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'₃
    rcases hc'₃ with rfl
    exact ⟨rfl, hQE c c₁ hpc hc hq hpE,
      TouchedBelow.goto_right.2 ((TouchedBelow.goto_left.1 tE).mono hBE)⟩
  · simp only [hq, ite_true] at hc'₁
    rw [runIn_sub (spec := spec) w M p (a := o + le + 2) (b := o + le + 2 + lt) T
      ⟨by omega, by omega⟩] at hc'₁
    obtain ⟨c₁, hc₁, hc'₂⟩ := mem_support_obind hc'₁
    obtain ⟨hpreT, hBT⟩ := hPT c hpc hc hq
    obtain ⟨hpc₁, hpT, tT⟩ := hT T (goto c (o + le + 2)) c₁ rfl hpreT hc₁
    rw [runIn_out w M p o (o + (le + 2 + lt)) T c₁ (by simp only [InR]; omega)] at hc'₂
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'₂
    rcases hc'₂ with rfl
    exact ⟨by omega, hQT c c' hpc hc hq hpT, (TouchedBelow.goto_left.1 tT).mono hBT⟩

/-- **Model-free `while` loop `BlockPostTouched`** (layout `branch cnd (o + lb + 2) :: body ++
[jump o]`): needs only a single non-indexed invariant `Inv` and constant ceiling `B` — **no**
termination bound or `BlockSpec` needed! -/
theorem BlockPostTouched.of_while {o lb B : Nat} (cnd : RAMCond r) (Inv : RAMCfg r → Prop)
    (hbr : p[o]? = some (.branch cnd (o + lb + 2)))
    (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv : ∀ c pc', Inv c → Inv (goto c pc'))
    (hcond_goto : ∀ c pc', condHolds (goto c pc') cnd = condHolds c cnd)
    (hBody : BlockPostTouched (spec := spec) w M p (o + 1) lb
      (fun c => condHolds c cnd = false ∧ Inv c) (fun _ c₁ => Inv c₁) (fun _ => B)) :
    BlockPostTouched (spec := spec) w M p o (lb + 2) Inv
      (fun _ c' => condHolds c' cnd = true ∧ Inv c') (fun _ => B) := by
  intro T c
  induction h : T - c.time using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    intro c' hpc hI hc'
    have hbr' : p[c.pc]? = some (.branch cnd (o + lb + 2)) := by rwa [hpc]
    obtain ⟨hT, hc'₁⟩ := runIn_branch_mem (by simp only [InR]; omega) hbr' hc'
    rw [hpc] at hc'₁
    cases hq : condHolds c cnd
    · simp only [hq, Bool.false_eq_true, ite_false] at hc'₁
      rw [runIn_sub (spec := spec) w M p (a := o + 1) (b := o + 1 + lb) T ⟨by omega, by omega⟩]
        at hc'₁
      obtain ⟨c₁, hc₁, hc'₂⟩ := mem_support_obind hc'₁
      have htime₁ := (runIn_some w M p (o + 1) (o + 1 + lb) T (goto c (o + 1)) c₁ hc₁).2
      obtain ⟨hpc₁, hI₁, t1⟩ := hBody T (goto c (o + 1)) c₁ rfl
        ⟨by rw [hcond_goto]; exact hq, hInv c (o + 1) hI⟩ hc₁
      have hj' : p[c₁.pc]? = some (.jump o) := by rwa [hpc₁]
      obtain ⟨hT₁, hc'₃⟩ := runIn_jump_mem (by simp only [InR]; omega) hj' hc'₂
      have hlt : T - (goto c₁ o).time < n := by
        simp only [goto_time] at htime₁ ⊢; omega
      obtain ⟨hpc', hpst, t2⟩ := ih (T - (goto c₁ o).time) hlt (goto c₁ o) rfl c' rfl
        (hInv c₁ o hI₁) hc'₃
      exact ⟨hpc', hpst, (TouchedBelow.goto_left.1 t1).trans (TouchedBelow.goto_left.1 t2)⟩
    · simp only [hq, ite_true] at hc'₁
      rw [runIn_out w M p o (o + (lb + 2)) T _ (by simp only [InR, goto]; omega)] at hc'₁
      simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'₁
      rcases hc'₁ with rfl
      exact ⟨rfl, ⟨by rw [hcond_goto]; exact hq, hInv c (o + lb + 2) hI⟩,
        TouchedBelow.goto_self B c (o + lb + 2)⟩

end DetControlTouched

/-! ## 2. Straight-line `BitCopy` blocks (`rdCode`, `wrCode`, `stepCode`, `bodyCode`) -/

@[simp] theorem rdCode_isSimpleAll : isSimpleAll rdCode = true := rfl
@[simp] theorem wrCode_isSimpleAll : isSimpleAll wrCode = true := rfl
@[simp] theorem stepCode_isSimpleAll : isSimpleAll stepCode = true := rfl
@[simp] theorem bodyCode_isSimpleAll : isSimpleAll bodyCode = true := rfl

theorem rdCode_instrsTouchedBelow {w a S B : Nat} {c : RAMCfg numRegs}
    (hW : c.data.regs xW = w) (hA : c.data.regs xA = a) (hS : c.data.regs xS = S)
    (ha : a + S / w + 1 < B) :
    InstrsTouchedBelow B rdCode c := by
  simp +decide only [rdCode, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
    set_regs, set_mem, Function.update_apply, ite_true, ite_false, hW, hA, hS, true_and, and_true]
  exact ⟨by omega, ha⟩

theorem wrCode_instrsTouchedBelow {w d P B : Nat} {c : RAMCfg numRegs}
    (hW : c.data.regs xW = w) (hD : c.data.regs xD = d) (hP : c.data.regs xP = P)
    (hd : d + P / w + 1 < B) :
    InstrsTouchedBelow B wrCode c := by
  simp +decide only [wrCode, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
    set_regs, set_mem, Function.update_apply, ite_true, ite_false, hW, hD, hP, true_and, and_true]
  exact ⟨by omega, by omega, hd⟩

@[simp] theorem stepCode_instrsTouchedBelow (B : Nat) (c : RAMCfg numRegs) :
    InstrsTouchedBelow B stepCode c := by
  simp +decide [stepCode, InstrsTouchedBelow, InstrTouchedBelow]

theorem bodyCode_instrsTouchedBelow {w a S d P B : Nat} {c : RAMCfg numRegs}
    (hW : c.data.regs xW = w) (hA : c.data.regs xA = a) (hS : c.data.regs xS = S)
    (hD : c.data.regs xD = d) (hP : c.data.regs xP = P)
    (ha : a + S / w + 1 < B) (hd : d + P / w + 1 < B) :
    InstrsTouchedBelow B bodyCode c := by
  unfold bodyCode
  rw [instrsTouchedBelow_append, instrsTouchedBelow_append]
  refine ⟨⟨rdCode_instrsTouchedBelow hW hA hS ha, ?_⟩, stepCode_instrsTouchedBelow B _⟩
  have hW' : (execs rdCode c).data.regs xW = w := by
    simp +decide [rdCode, execs_cons, execs_nil, exec, set_regs, hW]
  have hD' : (execs rdCode c).data.regs xD = d := by
    simp +decide [rdCode, execs_cons, execs_nil, exec, set_regs, hD]
  have hP' : (execs rdCode c).data.regs xP = P := by
    simp +decide [rdCode, execs_cons, execs_nil, exec, set_regs, hP]
  exact wrCode_instrsTouchedBelow hW' hD' hP' hd

/-! ## 3. Block and loop touched contracts (`rd`, `wr`, `step`, `body`, `copyLoop`) -/

section Blocks

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

theorem rd_blockExitsTouched (o : Nat) (hb : BlockAt p o rdCode) (a S B : Nat)
    (ha : a + S / w + 1 < B) :
    BlockExitsTouched (spec := spec) w M p o 19
      (fun c => c.data.regs xW = w ∧ c.data.regs xA = a ∧ c.data.regs xS = S)
      (fun _ => B) :=
  simple_blockExitsTouched rdCode hb rdCode_isSimpleAll
    fun _ _ ⟨hW, hA, hS⟩ => rdCode_instrsTouchedBelow hW hA hS ha

theorem wr_blockExitsTouched (o : Nat) (hb : BlockAt p o wrCode) (d P B : Nat)
    (hd : d + P / w + 1 < B) :
    BlockExitsTouched (spec := spec) w M p o 14
      (fun c => c.data.regs xW = w ∧ c.data.regs xD = d ∧ c.data.regs xP = P)
      (fun _ => B) :=
  simple_blockExitsTouched wrCode hb wrCode_isSimpleAll
    fun _ _ ⟨hW, hD, hP⟩ => wrCode_instrsTouchedBelow hW hD hP hd

theorem step_blockExitsTouched (o B : Nat) (hb : BlockAt p o stepCode) :
    BlockExitsTouched (spec := spec) w M p o 3 (fun _ => True) (fun _ => B) :=
  simple_blockExitsTouched stepCode hb stepCode_isSimpleAll
    fun c _ _ => stepCode_instrsTouchedBelow B c

/-- One `copyLoop` iteration touches only `< B` whenever the destination words lie `< B` (the
source words `< d < B` follow automatically from `hsrc`). -/
theorem body_blockTouched (oB : Nat) (hb : BlockAt p oB bodyCode) (a d S0 P0 N B : Nat)
    (m0 : Nat → Nat) (rs : Fin numRegs → Nat) (q0 k : Nat)
    (hsrc : ∀ i, i < S0 + 9 * N → a + i / w < d)
    (hdB : ∀ t, t < 9 * N → d + (P0 + t) / w + 1 < B) :
    BlockTouched (spec := spec) w M p oB 36 (CopyInv w a d S0 P0 N m0 rs q0 (k + 1))
      (fun _ => B) := by
  refine simple_blockTouched bodyCode hb bodyCode_isSimpleAll (fun c _ hI => ?_)
  obtain ⟨hkN, -, hW, -, hA, hD, -, -, hS, hP, -⟩ := hI
  have ht : 9 * (N - (k + 1)) < 9 * N := by omega
  have hd' := hdB (9 * (N - (k + 1))) ht
  have ha' : a + (S0 + 9 * (N - (k + 1))) / w + 1 < B := by
    have h1 := hsrc (S0 + 9 * (N - (k + 1))) (by omega)
    have h2 := Nat.zero_le ((P0 + 9 * (N - (k + 1))) / w)
    omega
  exact bodyCode_instrsTouchedBelow hW hA hS hD hP ha' hd'

/-- **`copyLoop` `BlockExitsTouched`**: reuses `body_det` as a black box. When `N = 0`, `hdB` is
vacuous and no memory cell is touched; when `N > 0`, every read (`< d`) and write (`d + (P0+t)/w`
and `+ 1`) stays strictly below `B`. -/
theorem copyLoop_blockExitsTouched (oL : Nat) (hb : BlockAt p oL (copyLoop oL))
    (a d S0 P0 N B : Nat) (m0 : Nat → Nat) (rs : Fin numRegs → Nat) (q0 : Nat) (hw : 16 ≤ w)
    (hfS0 : Fits w (S0 + 9 * N)) (hfa : Fits w (a + (S0 + 9 * N) / w + 1))
    (hfP0 : Fits w (P0 + 9 * N)) (hfd : Fits w (d + (P0 + 9 * N) / w + 1))
    (hsrc : ∀ i, i < S0 + 9 * N → a + i / w < d)
    (hdB : ∀ t, t < 9 * N → d + (P0 + t) / w + 1 < B) :
    BlockExitsTouched (spec := spec) w M p oL 38 (CopyInv w a d S0 P0 N m0 rs q0 N)
      (fun _ => B) := by
  have hbr : p[oL]? = some (.branch (.eq xS xE) (oL + 36 + 2)) :=
    (hb.left (b₁ := [_]) (b₂ := bodyCode ++ [.jump oL])).singleton
  have hj : p[oL + 1 + 36]? = some (.jump oL) := by
    have := hb.get (i := 1 + bodyCode.length) (by simp [copyLoop])
    rw [← Nat.add_assoc] at this; simpa [copyLoop, bodyCode, rdCode, wrCode, stepCode] using this
  have hbody : BlockAt p (oL + 1) bodyCode := by
    have h' : BlockAt p oL ([RAMInstr.branch (.eq xS xE) (oL + 38)] ++
        (bodyCode ++ [.jump oL])) := by simpa [copyLoop] using hb
    exact h'.right.left
  refine det_loop_blockExitsTouched (.eq xS xE) (CopyInv w a d S0 P0 N m0 rs q0) (gB := bodyG)
    hbr hj ?_ ?_ ?_
    (fun k => body_det (oL + 1) hbody a d S0 P0 N m0 rs q0 k hw hfS0 hfa hfP0 hfd hsrc)
    (fun k => body_blockTouched (oL + 1) hbody a d S0 P0 N B m0 rs q0 k hsrc hdB) N
  · intro k c pc' hI; simpa [CopyInv, goto] using hI
  · intro c _ hI
    obtain ⟨-, -, -, -, -, -, hE, -, hS, -⟩ := hI
    simp [condHolds, hE, hS]
  · intro k c _ hI
    obtain ⟨hk, -, -, -, -, -, hE, -, hS, -⟩ := hI
    simp [condHolds, hE, hS]; omega

theorem copyLoop_blockTouched (oL : Nat) (hb : BlockAt p oL (copyLoop oL))
    (a d S0 P0 N B : Nat) (m0 : Nat → Nat) (rs : Fin numRegs → Nat) (q0 : Nat) (hw : 16 ≤ w)
    (hfS0 : Fits w (S0 + 9 * N)) (hfa : Fits w (a + (S0 + 9 * N) / w + 1))
    (hfP0 : Fits w (P0 + 9 * N)) (hfd : Fits w (d + (P0 + 9 * N) / w + 1))
    (hsrc : ∀ i, i < S0 + 9 * N → a + i / w < d)
    (hdB : ∀ t, t < 9 * N → d + (P0 + t) / w + 1 < B) :
    BlockTouched (spec := spec) w M p oL 38 (CopyInv w a d S0 P0 N m0 rs q0 N)
      (fun _ => B) :=
  (copyLoop_blockExitsTouched oL hb a d S0 P0 N B m0 rs q0 hw hfS0 hfa hfP0 hfd hsrc
    hdB).toBlockTouched

end Blocks

end Computational.Proofs.WordRAM.Compile.Touched.Templates.BitCopy
