/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.Templates.BitCopy  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.Common  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.ScalarWord  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.UnaryWord  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.FinVal  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBlobEq  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineScalarOps  -- proof-setup: allow-public-import

/-!
# Touched-address sidecar for shared scalar finishers and `FinVal`

Untrusted, strictly additive sidecar proving touched-address bounds and `GenOKT` / `InlineOp.OKT` /
`InlineTbl.OKT` upgrades for:
* shared `Scalar` straight-line finishers (`copyFin`, `constFin`, `projFin`, `box2`, `boxFin`,
  `unFin`, `binFin`);
* `FinVal` (`finValFin_blockExitsTouched`, `gen_finVal_OKT`, `finValOp_OKT`,
  `atomicFinValTbl_OKT`).

(`UnaryWord`, `ScalarWord`, and `BlobEqW` touched-address upgrades live in
`Touched/Inline/ScalarAndWord.lean` and `Touched/Inline/BlobEq.lean`.)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.Templates.WordPrimitives

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond
  Fits wordsFor unpackWords bitsToNat)
open _root_.ReductionDsl (Sig Ty Env Ops Expr atomicSig atomicPureOps)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots Repr BlobAt
  ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_append execs_cons
  execs_nil constR alloc loadSlot storeSlot loadOff storeOff loadSlot_regs loadSlot_mem
  loadOff_regs straight_spec)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen ExtCode codeUn)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.MacroExt (opReq)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (r2 r3 r4 r5 RegOp binFin unFin
  constFin Src box2 box2_facts boxFin projFin copyFin pre_fits)
open Computational.Proofs.WordRAM.Compile.Templates.FinVal (encN encN_length div_lt_wordsFor
  fvOpen fvBit fvTri fvTail finValFin finValExtra codeFinVal castDomBase FinValSpec gen_finVal)
open Computational.Proofs.WordRAM.Compile.InlineFinVal (finValOp atomicFinValTbl)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (isSimpleAll isSimpleAll_append
  InstrTouchedBelow InstrsTouchedBelow instrsTouchedBelow_append constR_instrsTouchedBelow
  alloc_instrsTouchedBelow loadSlot_instrsTouchedBelow storeSlot_instrsTouchedBelow
  loadOff_instrsTouchedBelow storeOff_instrsTouchedBelow BlockExitsTouched GenOKT
  genTouched_un InlineOp.OKT InlineTbl.OKT)
open Computational.Proofs.WordRAM.Compile.Touched.Templates.BitCopy (BlockPostTouched)

/-! ## 1. Shared `Scalar` straight-line finisher touched lemmas -/

@[simp] theorem copyFin_isSimpleAll (k dst : Nat) : isSimpleAll (copyFin k dst) = true := rfl
@[simp] theorem constFin_isSimpleAll (k dst : Nat) : isSimpleAll (constFin k dst) = true := rfl
@[simp] theorem projFin_isSimpleAll (i dst : Nat) : isSimpleAll (projFin i dst) = true := rfl

@[simp] theorem Src.code_isSimpleAll : ∀ s : Src, isSimpleAll s.code = true
  | .slot _ => rfl
  | .const _ => rfl

@[simp] theorem box2_isSimpleAll (s0 s1 : Src) : isSimpleAll (box2 s0 s1) = true := by
  cases s0 <;> cases s1 <;> rfl

@[simp] theorem boxFin_isSimpleAll (s0 s1 : Src) (dst : Nat) :
    isSimpleAll (boxFin s0 s1 dst) = true := by
  cases s0 <;> cases s1 <;> rfl

theorem copyFin_instrsTouchedBelow {B : Nat} (k dst : Nat) {c : RAMCfg numRegs}
    (hk : c.data.regs regFp + k < B) (hdst : c.data.regs regFp + dst < B) :
    InstrsTouchedBelow B (copyFin k dst) c := by
  unfold copyFin
  rw [instrsTouchedBelow_append]
  refine ⟨loadSlot_instrsTouchedBelow r2 r4 k (by decide) hk, ?_⟩
  have hfp : (execs (loadSlot r2 r4 k) c).data.regs regFp = c.data.regs regFp := by
    rw [loadSlot_regs (c := c) r2 r4 k (by decide)]; simp
  exact storeSlot_instrsTouchedBelow r2 r4 dst (by decide) (by rw [hfp]; exact hdst)

theorem constFin_instrsTouchedBelow {B : Nat} (k dst : Nat) {c : RAMCfg numRegs}
    (hdst : c.data.regs regFp + dst < B) :
    InstrsTouchedBelow B (constFin k dst) c := by
  unfold constFin
  rw [instrsTouchedBelow_append]
  refine ⟨constR_instrsTouchedBelow B r2 k c, ?_⟩
  have hfp : (execs (constR r2 k) c).data.regs regFp = c.data.regs regFp := by
    simp [constR, exec, set_regs]
  exact storeSlot_instrsTouchedBelow r2 r4 dst (by decide) (by rw [hfp]; exact hdst)

theorem projFin_instrsTouchedBelow {B : Nat} (i dst : Nat) {c : RAMCfg numRegs}
    (hd1 : c.data.regs regFp + (dst + 1) < B)
    (hi : c.data.mem (c.data.regs regFp + (dst + 1)) + i < B)
    (hd0 : c.data.regs regFp + dst < B) :
    InstrsTouchedBelow B (projFin i dst) c := by
  unfold projFin
  rw [instrsTouchedBelow_append, instrsTouchedBelow_append]
  have r1 := loadSlot_regs (c := c) r5 r4 (dst + 1) (by decide)
  set c1 := execs (loadSlot r5 r4 (dst + 1)) c with hc1
  have v5 : c1.data.regs r5 = c.data.mem (c.data.regs regFp + (dst + 1)) := by rw [r1]; simp
  have fp1 : c1.data.regs regFp = c.data.regs regFp := by rw [r1]; simp
  have r2' := loadOff_regs (c := c1) r2 r5 r4 i (by decide)
  have fp2 : (execs (loadOff r2 r5 r4 i) c1).data.regs regFp = c.data.regs regFp := by
    rw [r2']; simp [fp1]
  refine ⟨⟨loadSlot_instrsTouchedBelow r5 r4 (dst + 1) (by decide) hd1,
    loadOff_instrsTouchedBelow r2 r5 r4 i (by decide) (by rw [v5]; exact hi)⟩, ?_⟩
  rw [execs_append, ← hc1]
  exact storeSlot_instrsTouchedBelow r2 r4 dst (by decide) (by rw [fp2]; exact hd0)

/-- Address bound for loading a `Src`. -/
@[expose] def srcTouchedOk (B : Nat) (c : RAMCfg numRegs) : Src → Prop
  | .slot k => c.data.regs regFp + k < B
  | .const _ => True

theorem src_code_instrsTouchedBelow {B : Nat} (s : Src) {c : RAMCfg numRegs}
    (hs : srcTouchedOk B c s) : InstrsTouchedBelow B s.code c := by
  cases s with
  | slot k => exact loadSlot_instrsTouchedBelow r2 r4 k (by decide) hs
  | const v => exact constR_instrsTouchedBelow B r2 v c

theorem src_code_pres_fp_r5 (s : Src) (c : RAMCfg numRegs) :
    (execs s.code c).data.regs regFp = c.data.regs regFp ∧
    (execs s.code c).data.regs r5 = c.data.regs r5 := by
  cases s <;> simp +decide [Src.code, loadSlot, constR, execs_cons, execs_nil, exec, set_regs]

theorem box2_instrsTouchedBelow {B : Nat} (s0 s1 : Src) {c : RAMCfg numRegs}
    (hs0 : srcTouchedOk B c s0) (hs1 : srcTouchedOk B c s1) (hhp : c.data.regs regHp + 1 < B) :
    InstrsTouchedBelow B (box2 s0 s1) c := by
  unfold box2
  simp only [instrsTouchedBelow_append, execs_append]
  have ha : (execs (alloc r5 r4 2) c).data.regs regFp = c.data.regs regFp ∧
      (execs (alloc r5 r4 2) c).data.regs r5 = c.data.regs regHp := by
    simp +decide [alloc, execs_cons, execs_nil, exec, set_regs]
  set c1 := execs (alloc r5 r4 2) c
  have hs0' : srcTouchedOk B c1 s0 := by cases s0 <;> simp_all [srcTouchedOk]
  have p0 := src_code_pres_fp_r5 s0 c1
  set c2 := execs s0.code c1
  have pst0 : (execs (storeOff r5 r2 r4 0) c2).data.regs regFp = c.data.regs regFp ∧
      (execs (storeOff r5 r2 r4 0) c2).data.regs r5 = c.data.regs regHp := by
    simp +decide [storeOff, execs_cons, execs_nil, exec, set_regs, p0.1, p0.2, ha.1, ha.2]
  set c3 := execs (storeOff r5 r2 r4 0) c2
  have hs1' : srcTouchedOk B c3 s1 := by cases s1 <;> simp_all [srcTouchedOk]
  have p1 := src_code_pres_fp_r5 s1 c3
  exact ⟨⟨⟨⟨alloc_instrsTouchedBelow B r5 r4 2 c, src_code_instrsTouchedBelow s0 hs0'⟩,
    storeOff_instrsTouchedBelow r5 r2 r4 0 (by decide) (by rw [p0.2, ha.2]; omega)⟩,
    src_code_instrsTouchedBelow s1 hs1'⟩,
    storeOff_instrsTouchedBelow r5 r2 r4 1 (by decide) (by rw [p1.2, pst0.2]; exact hhp)⟩

theorem boxFin_instrsTouchedBelow {B : Nat} (s0 s1 : Src) (dst : Nat) {c : RAMCfg numRegs}
    (hs0 : srcTouchedOk B c s0) (hs1 : srcTouchedOk B c s1)
    (hhp : c.data.regs regHp + 1 < B) (hdst : c.data.regs regFp + dst < B) :
    InstrsTouchedBelow B (boxFin s0 s1 dst) c := by
  unfold boxFin
  rw [instrsTouchedBelow_append]
  refine ⟨box2_instrsTouchedBelow s0 s1 hs0 hs1 hhp, ?_⟩
  have hfp : (execs (box2 s0 s1) c).data.regs regFp = c.data.regs regFp := by
    cases s0 <;> cases s1 <;>
      simp +decide [box2, Src.code, alloc, loadSlot, constR, storeOff, execs_cons, execs_nil, exec,
        set_regs]
  exact storeSlot_instrsTouchedBelow r5 r4 dst (by decide) (by rw [hfp]; exact hdst)

theorem unFin_instrsTouchedBelow {w B : Nat} {P : Nat → Nat → Prop} {f : Nat → Nat → Nat}
    (op : RegOp w P f) (dst : Nat) {c : RAMCfg numRegs}
    (hop : ∀ c', InstrsTouchedBelow B op.ops c')
    (hd1 : c.data.regs regFp + (dst + 1) < B) (hd0 : c.data.regs regFp + dst < B) :
    InstrsTouchedBelow B (unFin op dst) c := by
  unfold unFin
  rw [instrsTouchedBelow_append, instrsTouchedBelow_append]
  have fp1 : (execs (loadSlot r2 r4 (dst + 1)) c).data.regs regFp = c.data.regs regFp := by
    rw [loadSlot_regs (c := c) r2 r4 (dst + 1) (by decide)]; simp
  refine ⟨⟨loadSlot_instrsTouchedBelow r2 r4 (dst + 1) (by decide) hd1, hop _⟩, ?_⟩
  rw [execs_append]
  exact storeSlot_instrsTouchedBelow r2 r4 dst (by decide) (by rw [op.fp, fp1]; exact hd0)

theorem binFin_instrsTouchedBelow {w B : Nat} {P : Nat → Nat → Prop} {f : Nat → Nat → Nat}
    (op : RegOp w P f) (dst : Nat) {c : RAMCfg numRegs}
    (hop : ∀ c', InstrsTouchedBelow B op.ops c')
    (hd1 : c.data.regs regFp + (dst + 1) < B) (hd2 : c.data.regs regFp + (dst + 2) < B)
    (hd0 : c.data.regs regFp + dst < B) :
    InstrsTouchedBelow B (binFin op dst) c := by
  unfold binFin
  rw [instrsTouchedBelow_append, instrsTouchedBelow_append, instrsTouchedBelow_append]
  set c1 := execs (loadSlot r2 r4 (dst + 1)) c with hc1
  have fp1 : c1.data.regs regFp = c.data.regs regFp := by
    rw [hc1, loadSlot_regs (c := c) r2 r4 (dst + 1) (by decide)]; simp
  set c2 := execs (loadSlot r3 r4 (dst + 2)) c1 with hc2
  have fp2 : c2.data.regs regFp = c.data.regs regFp := by
    rw [hc2, loadSlot_regs (c := c1) r3 r4 (dst + 2) (by decide)]; simp [fp1]
  refine ⟨⟨⟨loadSlot_instrsTouchedBelow r2 r4 (dst + 1) (by decide) hd1,
    loadSlot_instrsTouchedBelow r3 r4 (dst + 2) (by decide) (by rw [fp1]; exact hd2)⟩, hop _⟩, ?_⟩
  rw [execs_append, execs_append, ← hc1, ← hc2]
  exact storeSlot_instrsTouchedBelow r2 r4 dst (by decide) (by rw [op.fp, fp2]; exact hd0)


/-! ## 5. `FinVal` touched bounds and `GenOKT` / `InlineOp.OKT` / `InlineTbl.OKT` -/

section FinValTouched

open Computational.Proofs.WordRAM.Compile.Templates.FinVal (rOne rZero rTwo rW rDst rP rJ rQ rR
  rT rAcc rFive)

theorem div_le_wordsFor_of_lt {w L j : Nat} (hj : j < L) : j / w ≤ wordsFor w L := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  · exact (div_lt_wordsFor hw hj).le

theorem one_le_finValExtra (m : Nat) : 1 ≤ finValExtra m := by
  unfold finValExtra; omega

@[simp] theorem fvOpen_isSimpleAll (w dst : Nat) : isSimpleAll (fvOpen w dst) = true := rfl
@[simp] theorem fvBit_isSimpleAll : isSimpleAll fvBit = true := rfl

section FinValProg

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

/-- **Model-free touched bound for `finValFin`:** touches only `< c.data.regs regHp + 1`. -/
theorem finValFin_blockExitsTouched {dst oF : Nat} (hblk : BlockAt p oF (finValFin w dst oF)) :
    BlockExitsTouched (spec := spec) w M p oF 59
      (fun c =>
        let fp := c.data.regs regFp
        let hp := c.data.regs regHp
        let m0 := c.data.mem
        let pb := m0 (fp + (dst + 1))
        let L := m0 pb
        fp + dst + 2 ≤ hp ∧ 2 ≤ L ∧ pb + 1 + wordsFor w L ≤ hp)
      (fun c => c.data.regs regHp + 1) := by
  intro T c0 c' hpc0 hPre0 hc'
  dsimp only at hPre0 ⊢
  set fp := c0.data.regs regFp
  set hp := c0.data.regs regHp
  set m0 := c0.data.mem
  set pb := m0 (fp + (dst + 1)) with hpb_def
  set L := m0 pb with hL_def
  obtain ⟨hdst_hp, h2L, hpb_hp⟩ := hPre0
  have hfpd1 : fp + dst + 1 = fp + (dst + 1) := by omega
  have hOpen : BlockAt p oF (fvOpen w dst) := hblk.left
  have hTri : BlockAt p (oF + 14) (fvTri (oF + 14)) := hblk.right.left
  have hTail : BlockAt p (oF + 46) (fvTail (oF + 46)) := hblk.right.right.left
  have hSt : BlockAt p (oF + 58) [.store rDst rAcc] := hblk.right.right.right
  -- Loop invariants
  let POpen : RAMCfg numRegs → Prop := fun c =>
    c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0
  let PInv : RAMCfg numRegs → Prop := fun c =>
    c.data.regs rTwo = 2 ∧ c.data.regs rW = w ∧ c.data.regs rDst = fp + dst ∧
    c.data.regs rP = pb + 1 ∧ c.data.regs rJ < L
  -- Helper for any copy of `fvBit`
  have bBit : ∀ (o : Nat), BlockAt p o fvBit →
      BlockPostTouched (spec := spec) w M p o 10 PInv (fun _ c₁ => PInv c₁) (fun _ => hp + 1) := by
    intro o hbo
    refine BlockPostTouched.of_simple fvBit hbo rfl
      (fun c _ ⟨htwo, hw', hdst, hrp, hrj⟩ _ => ?_)
      (fun c _ ⟨htwo, hw', hdst, hrp, hrj⟩ _ => ?_)
    · have hdiv := div_le_wordsFor_of_lt (w := w) hrj
      simp +decide only [fvBit, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
        set_regs, Function.update_apply, ite_true, ite_false, hw', hrp, true_and, and_true]
      omega
    · refine ⟨by simp +decide [fvBit, execs_cons, execs_nil, exec, set_regs, htwo],
        by simp +decide [fvBit, execs_cons, execs_nil, exec, set_regs, hw'],
        by simp +decide [fvBit, execs_cons, execs_nil, exec, set_regs, hdst],
        by simp +decide [fvBit, execs_cons, execs_nil, exec, set_regs, hrp], ?_⟩
      simp +decide only [fvBit, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
        Function.update_apply, ite_true, ite_false, htwo]
      omega
  -- 1. `fvOpen`
  have bOpen : BlockPostTouched (spec := spec) w M p oF 14 POpen
      (fun _ c₁ => PInv c₁) (fun _ => hp + 1) := by
    refine BlockPostTouched.of_simple (fvOpen w dst) hOpen rfl
      (fun c _ ⟨hfp, _, hm⟩ _ => ?_) (fun c _ ⟨hfp, _, hm⟩ _ => ?_)
    · simp +decide only [fvOpen, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
        set_regs, set_mem, Function.update_apply, ite_true, ite_false, hfp, hm, hfpd1,
        ← hpb_def, true_and, and_true]
      exact ⟨by omega, by omega⟩
    · refine ⟨by simp +decide [fvOpen, execs_cons, execs_nil, exec, set_regs],
        by simp +decide [fvOpen, execs_cons, execs_nil, exec, set_regs],
        by simp +decide [fvOpen, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, hfp],
        by simp +decide [fvOpen, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
          hfp, hm, hfpd1, ← hpb_def], ?_⟩
      simp +decide only [fvOpen, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
        Function.update_apply, ite_true, ite_false, hfp, hm, hfpd1, ← hpb_def, ← hL_def]
      omega
  -- 2. `fvTri`
  have hbrTri : p[oF + 14]? = some (.branch (.lt rJ rFive) ((oF + 14) + 30 + 2)) :=
    (hTri.left (b₁ := [_]) (b₂ := (fvBit ++ (fvBit ++ fvBit)) ++ [.jump (oF + 14)])).singleton
  have hjTri : p[(oF + 14) + 1 + 30]? = some (.jump (oF + 14)) := by
    have := hTri.get (i := 1 + 30) (by simp [fvTri, fvBit])
    rw [← Nat.add_assoc] at this; simpa [fvTri, fvBit] using this
  have hbodyTri : BlockAt p ((oF + 14) + 1) ((fvBit ++ fvBit) ++ fvBit) := by
    have h' : BlockAt p (oF + 14) ([RAMInstr.branch (.lt rJ rFive) (oF + 14 + 32)] ++
        (((fvBit ++ fvBit) ++ fvBit) ++ [.jump (oF + 14)])) := by
      simpa [fvTri, List.append_assoc] using hTri
    exact h'.right.left
  have b12 := (bBit _ hbodyTri.left.left).seq (bBit _ hbodyTri.left.right)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ _ h => ⟨h, le_rfl⟩) (fun _ _ _ _ _ _ _ _ h => h)
  have b123 := b12.seq (bBit _ hbodyTri.right)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ _ h => ⟨h, le_rfl⟩) (fun _ _ _ _ _ _ _ _ h => h)
  have bTri : BlockPostTouched (spec := spec) w M p (oF + 14) 32 PInv
      (fun _ c₁ => PInv c₁) (fun _ => hp + 1) :=
    (BlockPostTouched.of_while (.lt rJ rFive) PInv hbrTri hjTri
      (fun _ _ h => by simpa [PInv, goto] using h) (fun _ _ => rfl)
      (b123.mono (fun _ _ h => h.2) (fun _ _ _ _ _ h => h) (fun _ _ _ => le_rfl))).mono
      (fun _ _ h => h) (fun _ _ _ _ _ h => h.2) (fun _ _ _ => le_rfl)
  -- 3. `fvTail`
  have hbrTail : p[oF + 46]? = some (.branch (.eq rJ rZero) ((oF + 46) + 10 + 2)) :=
    (hTail.left (b₁ := [_]) (b₂ := fvBit ++ [.jump (oF + 46)])).singleton
  have hjTail : p[(oF + 46) + 1 + 10]? = some (.jump (oF + 46)) := by
    have := hTail.get (i := 1 + fvBit.length) (by simp [fvTail, fvBit])
    rw [← Nat.add_assoc] at this; simpa [fvTail, fvBit] using this
  have hbodyTail : BlockAt p ((oF + 46) + 1) fvBit := by
    have h' : BlockAt p (oF + 46) ([RAMInstr.branch (.eq rJ rZero) (oF + 46 + 12)] ++
        (fvBit ++ [.jump (oF + 46)])) := by simpa [fvTail] using hTail
    exact h'.right.left
  have bTail : BlockPostTouched (spec := spec) w M p (oF + 46) 12 PInv
      (fun _ c₁ => PInv c₁) (fun _ => hp + 1) :=
    (BlockPostTouched.of_while (.eq rJ rZero) PInv hbrTail hjTail
      (fun _ _ h => by simpa [PInv, goto] using h) (fun _ _ => rfl)
      ((bBit _ hbodyTail).mono (fun _ _ h => h.2) (fun _ _ _ _ _ h => h)
        (fun _ _ _ => le_rfl))).mono
      (fun _ _ h => h) (fun _ _ _ _ _ h => h.2) (fun _ _ _ => le_rfl)
  -- 4. `[.store rDst rAcc]`
  have bSt : BlockPostTouched (spec := spec) w M p (oF + 58) 1 PInv
      (fun _ _ => True) (fun _ => hp + 1) :=
    BlockPostTouched.of_simple [.store rDst rAcc] hSt rfl
      (fun c _ hc _ => by
        simp +decide only [InstrsTouchedBelow, InstrTouchedBelow, hc.2.2.1, and_true]
        omega)
      (fun _ _ _ _ => trivial)
  -- Compose all 4 stages
  have bOT := bOpen.seq bTri (fun _ _ _ => le_rfl) (fun _ _ _ _ _ h => ⟨h, le_rfl⟩)
    (fun _ _ _ _ _ _ _ _ h => h)
  have bOTT := bOT.seq bTail (fun _ _ _ => le_rfl) (fun _ _ _ _ _ h => ⟨h, le_rfl⟩)
    (fun _ _ _ _ _ _ _ _ h => h)
  have bFull := bOTT.seq bSt (fun _ _ _ => le_rfl) (fun _ _ _ _ _ h => ⟨h, le_rfl⟩)
    (fun _ _ _ _ _ _ _ _ _ => trivial)
  obtain ⟨hpc', _, ht⟩ := bFull T c0 c' hpc0 ⟨rfl, rfl, rfl⟩ hc'
  exact ⟨hpc', ht⟩

end FinValProg

private theorem repr_cast_base' {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp : Nat} {mem : Nat → Nat} {ta : Ty S} {b : S.Base} (h : ta = .base b)
    (v : ta.denote) (x : Nat) :
    Repr w enc hb hp mem ta v x ↔
      Repr w enc hb hp mem (.base b) (castDomBase h v) x := by
  cases h; rfl

/-- **`GenOKT` upgrade of `FinVal.gen_finVal`** (every `B`; needs `5 ≤ w`). -/
theorem gen_finVal_OKT {S : Sig} {O : Ops S} {w B : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {Γ : List (Ty S)} (hw5 : 5 ≤ w)
    (o : O.Op) (sp : FinValSpec enc o) (a : Expr O Γ (O.dom o))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOKT w M enc B ga la ra Xa a) :
    GenOKT w M enc B (codeFinVal w ga la) (la + 59) (opReq ra)
      (fun ρ => Xa ρ + sp.extra (a.eval ρ)) (Expr.op o a) := by
  refine GenOKT.of_genOK (gen_finVal hw5 o sp a ga la ra Xa hA.toGenOK) ?_
  refine genTouched_un (Expr.op o a) a (fun _ dst oF => finValFin w dst oF) 59
    (fun ρ => sp.extra (a.eval ρ)) hA (by simp)
    (fun _ => by simp only [Expr.cost, Nat.mul_add]; omega) (fun _ h => h.1) ?_
  intro p _ dst room oP hrf hblk ρ hb ι spec _ _
  refine (finValFin_blockExitsTouched (spec := spec) hblk).mono
    (fun c _ ⟨hP, _, ha⟩ => ?_)
    (fun c _ _ => by
      have := one_le_finValExtra (sp.bits (castDomBase sp.hdom (a.eval ρ))).length
      simp only [FinValSpec.extra]; omega)
  let x : S.den sp.b := castDomBase sp.hdom (a.eval ρ)
  obtain ⟨_, _, hBlob⟩ := (repr_cast_base' sp.hdom (a.eval ρ) _).mp ha
  change BlobAt w c.data.mem hb (c.data.regs regHp)
    (c.data.mem (c.data.regs regFp + (dst + 1))) (enc sp.b x) at hBlob
  rw [sp.enc_eq] at hBlob
  obtain ⟨hmL, _, hpw, _⟩ := hBlob
  rw [encN_length] at hmL hpw
  obtain ⟨_, _, _, hwin, hbh, _, _⟩ := hP
  exact ⟨by omega, by omega, by simpa [hmL] using hpw⟩

theorem finValOp_OKT {S : Sig} {O : Ops S} (w B : Nat) (hw : 5 ≤ w)
    {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op} (sp : FinValSpec enc o) :
    InlineOp.OKT w enc B (finValOp w sp) :=
  fun _ _ a ga la ra Xa hA => gen_finVal_OKT hw o sp a ga la ra Xa hA

theorem atomicFinValTbl_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 5 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicFinValTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicFinValTbl, reduceCtorEq, Option.some.injEq] at h
  subst h
  exact finValOp_OKT w B hw _

end FinValTouched

end Computational.Proofs.WordRAM.Compile.Touched.Templates.WordPrimitives
