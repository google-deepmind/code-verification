/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import ProofLib.X86.Lowering.Placement
public import ProofLib.X86.SymExec.StepShapes
public import VerifiedLibraries.CxxAbiX86.Proofs.StepHelpers
public import VerifiedLibraries.LibcxxX86.Proofs.StepHelpers
import ProofLib.X86.Sep.Tactics

/-!
# Zero-Duplication Sequencing, Call Combinators, and Extra x86-64 Step Rules

Provides compact `Reaches` sequencing combinators (`step_seq`, `step_seq_af`,
`step_branch_seq`, `finish_ret_drop`, `finish_ret_atom`) that preserve a single
`codeAt base slice` at the head of the precondition without accumulating duplicate
persistent copies, indirect `FnSpecAt` call combinator (`call_ind_mem64_fnSpecAt`),
O(1) `X86Regs` read/write lemmas, and additional byte/comparison/SSE step rules.
-/

set_option autoImplicit false

namespace VerifiedLibraries.LibcxxX86.Helpers

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.CxxAbiX86.Helpers
open scoped X86.SepNotation

public section

/-! ## 1. Fast `X86Regs` & `computeAdd`/`computeSub` Simplification Lemmas -/

theorem readReg64_writeReg64_eq (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).readReg64 r = v := by
  cases r <;> rfl

theorem readReg64_writeReg64_ne (rb : X86Regs) {r1 r2 : Reg64} (hne : r1 ≠ r2) (v : BitVec 64) :
    (rb.writeReg64 r1 v).readReg64 r2 = rb.readReg64 r2 := by
  cases r1 <;> cases r2 <;> first | exact absurd rfl hne | rfl

theorem readReg64_mk_flags (rb : X86Regs) (fl : RFlags) (r : Reg64) :
    ({ regs := rb.regs, xmms := rb.xmms, rflags := fl, mxcsr := rb.mxcsr } : X86Regs).readReg64 r =
      rb.readReg64 r := rfl

theorem rflags_writeReg64 (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).rflags = rb.rflags := rfl

theorem computeAdd_df (sz : OpSize) (a b : BitVec 64) (c df : Bool) :
    (computeAdd sz a b c df).2.df = df := by
  simp [computeAdd]

theorem computeSub_df (sz : OpSize) (a b : BitVec 64) (c df : Bool) :
    (computeSub sz a b c df).2.df = df := by
  simp [computeSub]

theorem computeLogicFlags_df (sz : OpSize) (v : BitVec 64) (df : Bool) :
    (computeLogicFlags sz v df).1.df = df := by
  simp [computeLogicFlags]

theorem add64_compute_val (a b : BitVec 64) (df : Bool) :
    (computeAdd .Q64 a b false df).fst = a + b := by
  simp only [computeAdd, opSizeMask]
  have hm : (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 := rfl
  simp only [hm, BitVec.and_allOnes, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  bv_omega

theorem sub64_compute_val (a b : BitVec 64) (df : Bool) :
    (computeSub .Q64 a b false df).fst = a - b := by
  simp only [computeSub, opSizeMask]
  have hm : (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 := rfl
  simp only [hm, BitVec.and_allOnes, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]

/-! ## 2. Zero-Duplication `Reaches` Sequencing Combinators -/

/-- Step one instruction whose bytes come from `codeAt base slice`, keeping a single
    `codeAt base slice` at the head of the continuation precondition. -/
theorem step_seq {cfg : RunCfg} {base pc nextPc : BitVec 64}
    {slice bytes : List (BitVec 8)} {P Q R F : SepProp} {Post : BitVec 64 → SepProp}
    (hc : codeAt base slice ⊢ codeAt pc bytes)
    (hstep : Reaches cfg pc (codeAt pc bytes ∗ P) (fun pc' => ⌜pc' = nextPc⌝ ∗ Q))
    (hframe : R ⊢ P ∗ F)
    (hcont : Reaches cfg nextPc (codeAt base slice ∗ Q ∗ F) Post) :
    Reaches cfg pc (codeAt base slice ∗ R) Post := by
  have hdup : codeAt base slice ⊢ codeAt base slice ∗ codeAt base slice :=
    Entails.of_eq (pers_dup (codeAt base slice))
  refine Reaches.mono_pre
    (P' := (codeAt pc bytes ∗ P) ∗ (codeAt base slice ∗ F))
    (Entails.trans (sepConj_mono hdup hframe)
      (Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hc)) (by sep_perm))) ?_
  refine Reaches.trans (Reaches.frame (codeAt base slice ∗ F) hstep) fun pc' => ?_
  refine Reaches.mono_pre
    (P' := ⌜pc' = nextPc⌝ ∗ (codeAt base slice ∗ Q ∗ F))
    (by sep_perm) ?_
  exact Reaches.pure_left fun hpc' => hpc' ▸ hcont

/-- Step one AF-dirty instruction (`xor`/`test`/`and`/`or`/`neg`/`shr`/`shl`), extracting the
    existential post-step register state `rbFinal` and its `agreeExcept` witness directly into
    the continuation while keeping a single `codeAt base slice` at the head. -/
theorem step_seq_af {cfg : RunCfg} {base pc nextPc : BitVec 64}
    {slice bytes : List (BitVec 8)} {P R F : SepProp} {rb' : X86Regs}
    {Q : X86Regs → SepProp} {Post : BitVec 64 → SepProp}
    (hc : codeAt base slice ⊢ codeAt pc bytes)
    (hstep : Reaches cfg pc (codeAt pc bytes ∗ P)
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true } rb' rbFinal⌝ ∗ Q rbFinal)))
    (hframe : R ⊢ P ∗ F)
    (hcont : ∀ rbFinal : X86Regs,
      X86Regs.agreeExcept 0#16 { af := true } rb' rbFinal →
      Reaches cfg nextPc (codeAt base slice ∗ Q rbFinal ∗ F) Post) :
    Reaches cfg pc (codeAt base slice ∗ R) Post := by
  have hdup : codeAt base slice ⊢ codeAt base slice ∗ codeAt base slice :=
    Entails.of_eq (pers_dup (codeAt base slice))
  refine Reaches.mono_pre
    (P' := (codeAt pc bytes ∗ P) ∗ (codeAt base slice ∗ F))
    (Entails.trans (sepConj_mono hdup hframe)
      (Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hc)) (by sep_perm))) ?_
  refine Reaches.trans (Reaches.frame (codeAt base slice ∗ F) hstep) fun pc' => ?_
  refine Reaches.mono_pre
    (P' := ⌜pc' = nextPc⌝ ∗
      ((∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true } rb' rbFinal⌝ ∗ Q rbFinal) ∗
        (codeAt base slice ∗ F)))
    (by sep_perm) ?_
  refine Reaches.pure_left fun hpc' => ?_
  subst hpc'
  refine Reaches.mono_pre
    (P' := ∃ₛ rbFinal : X86Regs,
      (⌜X86Regs.agreeExcept 0#16 { af := true } rb' rbFinal⌝ ∗ Q rbFinal) ∗
        (codeAt base slice ∗ F))
    (Entails.of_eq (sepExists_sepConj_left _ _)) ?_
  refine Reaches.exists_left fun rbFinal => ?_
  refine Reaches.mono_pre
    (P' := ⌜X86Regs.agreeExcept 0#16 { af := true } rb' rbFinal⌝ ∗
      (codeAt base slice ∗ Q rbFinal ∗ F))
    (by sep_perm) ?_
  exact Reaches.pure_left fun hag => hcont rbFinal hag

/-- Step one conditional jump (`jcc`), splitting directly into taken (`cond = true`) and
    fallthrough (`cond = false`) continuations with zero `codeAt` duplication. -/
theorem step_branch_seq {cfg : RunCfg} {base pc target fall : BitVec 64}
    {slice bytes : List (BitVec 8)} {cond : Bool} {P Q R F : SepProp}
    {Post : BitVec 64 → SepProp}
    (hc : codeAt base slice ⊢ codeAt pc bytes)
    (hstep : Reaches cfg pc (codeAt pc bytes ∗ P)
      (fun pc' => ⌜pc' = if cond then target else fall⌝ ∗ Q))
    (hframe : R ⊢ P ∗ F)
    (hTaken : cond = true → Reaches cfg target (codeAt base slice ∗ Q ∗ F) Post)
    (hFall : cond = false → Reaches cfg fall (codeAt base slice ∗ Q ∗ F) Post) :
    Reaches cfg pc (codeAt base slice ∗ R) Post := by
  refine step_seq hc hstep hframe ?_
  cases hcond : cond
  · simpa [hcond] using hFall hcond
  · simpa [hcond] using hTaken hcond

/-- Finish a function at a 1-byte `ret` instruction while discarding an extra frame `Pdrop`
    (e.g. `codeAt base slice` and/or `ctx`). -/
theorem finish_ret_drop {cfg : RunCfg} {pc retAddr : BitVec 64}
    {rbPre rbFinal : X86Regs} {cap : Nat} {Pdrop PostRes : SepProp}
    (hext : cfg.prog.externAt? pc = none)
    (hRsp : rbFinal.readReg64 .rsp = rbPre.readReg64 .rsp)
    (hPres : SysvPreserved sysv6Cc rbPre (rbFinal.writeReg64 .rsp (rbFinal.readReg64 .rsp + 8#64))) :
    Reaches cfg pc
      (Pdrop ∗ codeAt pc [0xC3#8] ∗ regsOwn rbFinal ∗
        retSlot (rbPre.readReg64 .rsp) retAddr ∗
        stackBytes (rbPre.readReg64 .rsp) cap ∗ PostRes)
      (fun pc' =>
        ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved sysv6Cc rbPre rb'⌝ ∗
          regsOwn rb' ∗
          retSlot (rbPre.readReg64 .rsp) retAddr ∗
          stackBytes (rbPre.readReg64 .rsp) cap ∗ PostRes) := by
  refine Reaches.mono_pre (P' := codeAt pc [0xC3#8] ∗ regsOwn rbFinal ∗
      retSlot (rbPre.readReg64 .rsp) retAddr ∗ stackBytes (rbPre.readReg64 .rsp) cap ∗ PostRes)
    (sepConj_elim_right _ _) ?_
  exact finish_ret_step (rb := rbPre) (rbPre := rbFinal) hext Entails.rfl hRsp (hRsp ▸ hPres) Entails.rfl Entails.rfl

/-- Finish a function at a 1-byte `ret` whose byte comes from `codeAt base slice`, discarding
    any extra frame `Pdrop` and transforming `F` into `PostRes`. -/
theorem finish_ret_atom {cfg : RunCfg} {base pc retAddr : BitVec 64} {slice : List (BitVec 8)}
    {rbPre rbFinal : X86Regs} {cap : Nat} {Pdrop F PostRes : SepProp}
    (hext : cfg.prog.externAt? pc = none)
    (hc : codeAt base slice ⊢ codeAt pc [0xC3#8])
    (hRsp : rbFinal.readReg64 .rsp = rbPre.readReg64 .rsp)
    (hPres : SysvPreserved sysv6Cc rbPre (rbFinal.writeReg64 .rsp (rbFinal.readReg64 .rsp + 8#64)))
    (hPost : F ⊢ PostRes) :
    Reaches cfg pc
      (codeAt base slice ∗ Pdrop ∗ regsOwn rbFinal ∗
        retSlot (rbPre.readReg64 .rsp) retAddr ∗
        stackBytes (rbPre.readReg64 .rsp) cap ∗ F)
      (fun pc' =>
        ⌜pc' = retAddr⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜SysvPreserved sysv6Cc rbPre rb'⌝ ∗
          regsOwn rb' ∗
          retSlot (rbPre.readReg64 .rsp) retAddr ∗
          stackBytes (rbPre.readReg64 .rsp) cap ∗ PostRes) := by
  refine Reaches.mono_pre
    (P' := codeAt pc [0xC3#8] ∗ regsOwn rbFinal ∗
      retSlot (rbPre.readReg64 .rsp) retAddr ∗
      stackBytes (rbPre.readReg64 .rsp) cap ∗ PostRes)
    (Entails.trans (sepConj_mono hc (Entails.trans (sepConj_elim_right Pdrop _)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hPost)))))
      (by sep_perm)) ?_
  exact finish_ret_step (rb := rbPre) (rbPre := rbFinal) hext Entails.rfl hRsp (hRsp ▸ hPres) Entails.rfl Entails.rfl

/-! ## 3. Indirect `FnSpecAt` Call Combinator -/

/-- Execute an indirect `callq *disp(%base)` to a verified `FnSpecAt` callee, automatically
    carving the 8-byte return slot from `stackBytes` and reclaiming it via `|==>` after return. -/
theorem call_ind_mem64_fnSpecAt {runCfg : X86.RunCfg} {pc disp target : BitVec 64}
    {base : Reg64} {q : Dfrac} {bs : List (BitVec 8)}
    {ctx : X86.SepProp} {fnSpec : FnSpec} {rb : X86Regs} {cap : Nat}
    (hext : runCfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.callInd (.mem { base := some base, disp := disp }), bs.length))
    (hNoRsp : X86Loc.gpr .rsp ∉ fnSpec.cc.argLocs)
    (hAlign : X86.rspAligned16 (rb.readReg64 .rsp))
    (hRspGe : 8 ≤ (rb.readReg64 .rsp).toNat)
    (hDf : rb.rflags.df = false)
    (hCap : fnSpec.stackNeed + 8 ≤ cap)
    (hCallee : FnSpecAt runCfg target ctx fnSpec) :
    let nextRip := pc + BitVec.ofNat 64 bs.length
    let rbEntry := rb.writeReg64 .rsp (rb.readReg64 .rsp - 8#64)
    X86.Reaches runCfg pc
      (X86.codeAt pc bs ∗ X86.ptsToU64 (rb.readReg64 base + disp) q target ∗
        ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
        X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb))
      (fun pc' =>
        ⌜pc' = nextRip⌝ ∗
        ∃ₛ rb' : X86Regs,
          ⌜rb'.readReg64 .rsp = rb.readReg64 .rsp ∧ SysvPreserved fnSpec.cc rbEntry rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          X86.ptsToU64 (rb.readReg64 base + disp) q target ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')) := by
  intro nextRip rbEntry
  have h8 : 8 ≤ cap := by omega
  refine X86.Reaches.mono_pre
    (P' := ⌜cap ≤ 2 ^ 64⌝ ∗ (X86.codeAt pc bs ∗ X86.ptsToU64 (rb.readReg64 base + disp) q target ∗
      ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
      X86.regsOwn rb ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
      fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb)))
    (by
      have hlen := X86.extract_pers (X86.stackBytes_length_le (rb.readReg64 .rsp) cap)
      refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hlen))))))) ?_
      sep_perm) ?_
  refine X86.Reaches.pure_left fun h264 => ?_
  have hSplit := X86.retSlot_push_split (rsp := rb.readReg64 .rsp) h8
  refine X86.Reaches.mono_pre
    (P' := (X86.codeAt pc bs ∗ X86.regsOwn rb ∗
        X86.ptsToU64 (rb.readReg64 base + disp) q target ∗
        X86.ptsToUninit (rb.readReg64 .rsp - 8#64) 8) ∗
      (ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
        X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rb)))
    (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ hSplit))))))) (by sep_perm)) ?_
  have hStep := step_callInd_mem64 (cfg := runCfg) (pc := pc) (base := base) (disp := disp)
    (q := q) (tgt := target) (bs := bs) (rb := rb) hext hpos hle15 hdec
  refine X86.Reaches.trans (X86.Reaches.frame _ hStep) fun pc1 => ?_
  refine X86.Reaches.mono_pre
    (P' := ⌜pc1 = target⌝ ∗
      ((ctx ∗ tlsRes fnSpec.tls ∗ x86V4Arch.ditInv fnSpec.lm ∗
        X86.regsOwn rbEntry ∗ X86.retSlot (rbEntry.readReg64 .rsp) nextRip ∗
        X86.stackBytes (rbEntry.readReg64 .rsp) (cap - 8) ∗
        fnSpec.spec.pre (readCallConvArgs fnSpec.cc rbEntry)) ∗
        X86.ptsToU64 (rb.readReg64 base + disp) q target))
    (by
      have hRspEntry : rbEntry.readReg64 .rsp = rb.readReg64 .rsp - 8#64 := rfl
      have hArgsEq : readCallConvArgs fnSpec.cc rbEntry = readCallConvArgs fnSpec.cc rb :=
        readCallConvArgs_writeRsp rb (rb.readReg64 .rsp - 8#64) hNoRsp
      rw [hRspEntry, hArgsEq]
      dsimp only [X86.retSlot, nextRip, rbEntry]
      sep_perm) ?_
  refine X86.Reaches.pure_left fun hpc1 => ?_
  rw [hpc1]
  have hAlignEntry : X86.rspAlignedEntry (rbEntry.readReg64 .rsp) :=
    X86.rspAligned16_sub8_entry hAlign hRspGe
  have hCall := hCallee rbEntry nextRip (cap - 8) hAlignEntry hDf (by omega)
  refine X86.Reaches.bupd_post
    (X86.Reaches.mono_post (fun pc' => ?_) (X86.Reaches.frame _ hCall))
  have hRspEntry : rbEntry.readReg64 .rsp = rb.readReg64 .rsp - 8#64 := rfl
  have hArgsEq : readCallConvArgs fnSpec.cc rbEntry = readCallConvArgs fnSpec.cc rb :=
    readCallConvArgs_writeRsp rb (rb.readReg64 .rsp - 8#64) hNoRsp
  rw [hRspEntry, hArgsEq]
  refine X86.Entails.trans
    (by sep_perm :
      ((⌜pc' = nextRip⌝ ∗
        (∃ₛ rb' : X86Regs,
          ⌜SysvPreserved fnSpec.cc rbEntry rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp - 8#64) nextRip ∗
          X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb'))) ∗
        X86.ptsToU64 (rb.readReg64 base + disp) q target) ⊢
      (⌜pc' = nextRip⌝ ∗
        ((∃ₛ rb' : X86Regs,
          ⌜SysvPreserved fnSpec.cc rbEntry rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp - 8#64) nextRip ∗
          X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')) ∗
        X86.ptsToU64 (rb.readReg64 base + disp) q target))) ?_
  refine X86.Entails.trans
    (X86.sepConj_mono_right _ (by
      rw [X86.sepExists_sepConj_left]
      refine X86.sepExists_elim fun rb' => ?_
      refine X86.Entails.trans (by sep_perm :
        ((⌜SysvPreserved fnSpec.cc rbEntry rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp - 8#64) nextRip ∗
          X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
          fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb')) ∗
          X86.ptsToU64 (rb.readReg64 base + disp) q target) ⊢
        (⌜SysvPreserved fnSpec.cc rbEntry rb'⌝ ∗
          ((X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
            X86.retSlot (rb.readReg64 .rsp - 8#64) nextRip) ∗
          (X86.regsOwn rb' ∗ X86.ptsToU64 (rb.readReg64 base + disp) q target ∗
            fnSpec.spec.post (readCallConvArgs fnSpec.cc rb) (readCallConvRets fnSpec.cc rb'))))) ?_
      refine X86.pure_sepConj_elim_left fun hPres => ?_
      have hRspBack : rb'.readReg64 .rsp = rb.readReg64 .rsp := by
        have hr := hPres.rsp_eq
        rw [hRspEntry, BitVec.sub_add_cancel] at hr
        exact hr
      have hRejoin :
          (X86.stackBytes (rb.readReg64 .rsp - 8#64) (cap - 8) ∗
            X86.retSlot (rb.readReg64 .rsp - 8#64) nextRip) ⊢
          |==> X86.stackBytes (rb.readReg64 .rsp) cap :=
        X86.retSlot_pop_join h8 h264
      refine X86.Entails.trans (X86.sepConj_mono_left _ hRejoin) ?_
      refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
      exact X86.pure_sepConj_intro_left ⟨hRspBack, hPres⟩ (by sep_perm)))
    (X86.bupd_frame_l _ _)

/-! ## 4. Additional Single-Step Machine Rules -/

/-- `movb %src8, disp(%base)` (overwrite an initialized byte). -/
theorem step_mov_mem8_reg8 {cfg : RunCfg} {pc disp : BitVec 64} {base src : Reg64}
    {old : BitVec 8} {bs : List (BitVec 8)} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .B8 (.mem { base := some base, disp := disp }) (.reg src), bs.length)) :
    let v : BitVec 8 := (rb.readReg64 src).truncate 8
    Reaches cfg pc
      (codeAt pc bs ∗ regsOwn rb ∗ ptsToU8 (rb.readReg64 base + disp) .full old)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ regsOwn rb ∗
        ptsToU8 (rb.readReg64 base + disp) .full v) := by
  intro v
  refine X86.Reaches.conseq (by sep_perm) (fun _ => ?_)
    (X86.Reaches.step_mem_write_ptsTo (cfg := cfg) (pc := pc) (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := rb.readReg64 base + disp) (bs := bs)
      (inst := .mov .B8 (.mem { base := some base, disp := disp }) (.reg src))
      (rb := rb) (rb' := rb) (bsOld := [old]) (bsNew := [v])
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec rfl fun s hst hrip hrb hcan _ _ => ?_)
  · refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rbFinal => ?_
    rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hag => ?_
    rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl
  · subst hrip; subst hrb
    have haddr : evalAddr s { base := some base, disp := disp } bs.length = s.readReg64 base + disp := by
      simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
    have hread8 : (s.readReg8 (Reg8.lowOfReg64 src)) = v := by
      cases src <;> rfl
    have htr : ((s.readReg8 (Reg8.lowOfReg64 src)).zeroExtend 64).truncate 8 = v := by
      rw [hread8]; bv_omega
    have hcan1 : s.mem.canWrite (s.readReg64 base + disp) 1 = true := hcan
    have hwr : writeOpSize s.mem .B8 (s.readReg64 base + disp)
        ((s.readReg8 (Reg8.lowOfReg64 src)).zeroExtend 64) =
        some (s.mem.write8 (s.readReg64 base + disp) v) := by
      simp [writeOpSize, htr, hcan1]
    have hev : X86.execInstPure (.mov .B8 (.mem { base := some base, disp := disp }) (.reg src)) bs.length s =
        EvalResult.pure ((s.setMem (s.mem.write8 (s.readReg64 base + disp) v)).setRip
          (s.rip + BitVec.ofNat 64 bs.length)) := by
      simp [execInstPure, execInstWithSvc, readOperand, CpuState.readRegSize,
            writeRmOperand, haddr, hwr]
    rw [hev]
    obtain ⟨hp, ha, hr, hc⟩ := write8_mem_props s.mem (s.readReg64 base + disp) v
    exact ⟨hst, rfl, rfl, hp, ha, hr, hc, rfl, rfl, rfl, rfl, rfl⟩

/-- `movb %src8, disp(%base)` into an uninitialized byte. -/
theorem step_mov_mem8_reg8_uninit {cfg : RunCfg} {pc disp : BitVec 64} {base src : Reg64}
    {bs : List (BitVec 8)} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .B8 (.mem { base := some base, disp := disp }) (.reg src), bs.length)) :
    let v : BitVec 8 := (rb.readReg64 src).truncate 8
    Reaches cfg pc
      (codeAt pc bs ∗ regsOwn rb ∗ ptsToUninit (rb.readReg64 base + disp) 1)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ regsOwn rb ∗
        ptsToU8 (rb.readReg64 base + disp) .full v) := by
  intro v
  refine X86.Reaches.conseq (by sep_perm) (fun _ => ?_)
    (X86.Reaches.step_mem_write_uninit (cfg := cfg) (pc := pc) (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := rb.readReg64 base + disp) (bs := bs)
      (inst := .mov .B8 (.mem { base := some base, disp := disp }) (.reg src))
      (rb := rb) (rb' := rb) (bsNew := [v])
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec fun s hst hrip hrb hcan => ?_)
  · refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rbFinal => ?_
    rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hag => ?_
    rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl
  · subst hrip; subst hrb
    have haddr : evalAddr s { base := some base, disp := disp } bs.length = s.readReg64 base + disp := by
      simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
    have hread8 : (s.readReg8 (Reg8.lowOfReg64 src)) = v := by
      cases src <;> rfl
    have htr : ((s.readReg8 (Reg8.lowOfReg64 src)).zeroExtend 64).truncate 8 = v := by
      rw [hread8]; bv_omega
    have hcan1 : s.mem.canWrite (s.readReg64 base + disp) 1 = true := hcan
    have hwr : writeOpSize s.mem .B8 (s.readReg64 base + disp)
        ((s.readReg8 (Reg8.lowOfReg64 src)).zeroExtend 64) =
        some (s.mem.write8 (s.readReg64 base + disp) v) := by
      simp [writeOpSize, htr, hcan1]
    have hev : X86.execInstPure (.mov .B8 (.mem { base := some base, disp := disp }) (.reg src)) bs.length s =
        EvalResult.pure ((s.setMem (s.mem.write8 (s.readReg64 base + disp) v)).setRip
          (s.rip + BitVec.ofNat 64 bs.length)) := by
      simp [execInstPure, execInstWithSvc, readOperand, CpuState.readRegSize,
            writeRmOperand, haddr, hwr]
    rw [hev]
    obtain ⟨hp, ha, hr, hc⟩ := write8_mem_props s.mem (s.readReg64 base + disp) v
    exact ⟨hst, rfl, rfl, hp, ha, hr, hc, rfl, rfl, rfl, rfl, rfl⟩

/-- `movzbl disp(%base), %dst32`: zero-extends a loaded byte into 64-bit `dst`. -/
theorem step_movzx_reg32_mem8 {cfg : RunCfg} {pc disp : BitVec 64} {dst base : Reg64}
    {q : Dfrac} {b : BitVec 8} {bs : List (BitVec 8)} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movzx .D32 .B8 dst (.mem { base := some base, disp := disp }), bs.length)) :
    Reaches cfg pc
      (codeAt pc bs ∗ regsOwn rb ∗ ptsToU8 (rb.readReg64 base + disp) q b)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeReg64 dst (b.zeroExtend 64)) ∗ ptsToU8 (rb.readReg64 base + disp) q b) := by
  refine X86.Reaches.conseq (by sep_perm) (fun _ => ?_)
    (X86.Reaches.step_mem_read (cfg := cfg) (pc := pc) (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := rb.readReg64 base + disp) (bs := bs)
      (inst := .movzx .D32 .B8 dst (.mem { base := some base, disp := disp }))
      (rb := rb) (rb' := rb.writeReg64 dst (b.zeroExtend 64)) (q := q) (memBs := [b])
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec fun s hst hrip hrb hcan hmem => ?_)
  · refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rbFinal => ?_
    rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hag => ?_
    rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl
  · subst hrip; subst hrb
    have haddr : evalAddr s { base := some base, disp := disp } bs.length = s.readReg64 base + disp := by
      simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
    have hb0 : s.mem.read8 (s.readReg64 base + disp) = b := by
      simpa [X86Regs.ofState, X86Regs.readReg64, CpuState.readReg64] using hmem 0 (by simp)
    have hread : readOpSize s.mem .B8 (s.readReg64 base + disp) = some (b.zeroExtend 64) := by
      have hcan1 : s.mem.canRead (s.readReg64 base + disp) 1 = true := hcan
      simp [readOpSize, hcan1, hb0]
    have hev : X86.execInstPure (.movzx .D32 .B8 dst (.mem { base := some base, disp := disp })) bs.length s =
        EvalResult.pure ((s.writeReg64 dst (b.zeroExtend 64)).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
      simp [execInstPure, execInstWithSvc, readRmOperand, CpuState.writeRegSize, CpuState.writeReg32,
            CpuState.writeReg64, haddr, hread, EvalResult.pure]
    rw [hev]; exact ⟨hst, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `cmpq disp(%base), %reg` (compares `rb.readReg64 reg` against memory word `v`). -/
theorem step_cmp_reg64_mem64 {cfg : RunCfg} {pc disp v : BitVec 64} {reg base : Reg64}
    {q : Dfrac} {bs : List (BitVec 8)} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs =
      some (.alu .cmp .Q64 (.reg reg) (.mem { base := some base, disp := disp }), bs.length)) :
    let rb' := { rb with rflags := (computeSub .Q64 (rb.readReg64 reg) v false rb.rflags.df).2 }
    Reaches cfg pc
      (codeAt pc bs ∗ regsOwn rb ∗ ptsToU64 (rb.readReg64 base + disp) q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn rb' ∗ ptsToU64 (rb.readReg64 base + disp) q v) := by
  intro rb'
  refine X86.Reaches.conseq (by sep_perm) (fun _ => ?_)
    (X86.Reaches.step_mem_read (cfg := cfg) (pc := pc) (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := rb.readReg64 base + disp) (bs := bs)
      (inst := .alu .cmp .Q64 (.reg reg) (.mem { base := some base, disp := disp }))
      (rb := rb) (rb' := rb') (q := q) (memBs := AsmCore.leBytes64 v)
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec fun s hst hrip hrb hcan hmem => ?_)
  · refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rbFinal => ?_
    rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hag => ?_
    rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl
  · subst hrip; subst hrb
    have haddr : evalAddr s { base := some base, disp := disp } bs.length = s.readReg64 base + disp := by
      simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
    have hrd := read64_of_leBytes (addr := s.readReg64 base + disp) hmem
    have hcan8 : s.mem.canRead (s.readReg64 base + disp) 8 = true := hcan
    have hread : readOpSize s.mem .Q64 (s.readReg64 base + disp) = some v := by
      simp [readOpSize, hcan8, hrd]
    have hev : X86.execInstPure (.alu .cmp .Q64 (.reg reg) (.mem { base := some base, disp := disp })) bs.length s =
        EvalResult.pure ((s.setRFlags (computeSub .Q64 (s.readReg64 reg) v false s.rflags.df).2).setRip
          (s.rip + BitVec.ofNat 64 bs.length)) := by
      simp [execInstPure, execInstWithSvc, evalAlu, EvalResult.pure, readOperand, readRmOperand,
            CpuState.readRegSize, haddr, hread]
    rw [hev]; exact ⟨hst, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `cmpq %reg, disp(%base)` (compares memory word `v` against `rb.readReg64 reg`). -/
theorem step_cmp_mem64_reg64 {cfg : RunCfg} {pc disp v : BitVec 64} {base reg : Reg64}
    {q : Dfrac} {bs : List (BitVec 8)} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs =
      some (.alu .cmp .Q64 (.mem { base := some base, disp := disp }) (.reg reg), bs.length)) :
    let rb' := { rb with rflags := (computeSub .Q64 v (rb.readReg64 reg) false rb.rflags.df).2 }
    Reaches cfg pc
      (codeAt pc bs ∗ regsOwn rb ∗ ptsToU64 (rb.readReg64 base + disp) q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn rb' ∗ ptsToU64 (rb.readReg64 base + disp) q v) := by
  intro rb'
  refine X86.Reaches.conseq (by sep_perm) (fun _ => ?_)
    (X86.Reaches.step_mem_read (cfg := cfg) (pc := pc) (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := rb.readReg64 base + disp) (bs := bs)
      (inst := .alu .cmp .Q64 (.mem { base := some base, disp := disp }) (.reg reg))
      (rb := rb) (rb' := rb') (q := q) (memBs := AsmCore.leBytes64 v)
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec fun s hst hrip hrb hcan hmem => ?_)
  · refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rbFinal => ?_
    rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hag => ?_
    rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl
  · subst hrip; subst hrb
    have haddr : evalAddr s { base := some base, disp := disp } bs.length = s.readReg64 base + disp := by
      simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
    have hrd := read64_of_leBytes (addr := s.readReg64 base + disp) hmem
    have hcan8 : s.mem.canRead (s.readReg64 base + disp) 8 = true := hcan
    have hread : readOpSize s.mem .Q64 (s.readReg64 base + disp) = some v := by
      simp [readOpSize, hcan8, hrd]
    have hev : X86.execInstPure (.alu .cmp .Q64 (.mem { base := some base, disp := disp }) (.reg reg)) bs.length s =
        EvalResult.pure ((s.setRFlags (computeSub .Q64 v (s.readReg64 reg) false s.rflags.df).2).setRip
          (s.rip + BitVec.ofNat 64 bs.length)) := by
      simp [execInstPure, execInstWithSvc, evalAlu, EvalResult.pure, readOperand, readRmOperand,
            CpuState.readRegSize, haddr, hread]
    rw [hev]; exact ⟨hst, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `cmpq $imm, disp(%base)` (compares memory word `v` against `imm`). -/
theorem step_cmp_mem64_imm {cfg : RunCfg} {pc disp v imm : BitVec 64} {base : Reg64}
    {q : Dfrac} {bs : List (BitVec 8)} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs =
      some (.alu .cmp .Q64 (.mem { base := some base, disp := disp }) (.imm imm), bs.length)) :
    let rb' := { rb with rflags := (computeSub .Q64 v imm false rb.rflags.df).2 }
    Reaches cfg pc
      (codeAt pc bs ∗ regsOwn rb ∗ ptsToU64 (rb.readReg64 base + disp) q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn rb' ∗ ptsToU64 (rb.readReg64 base + disp) q v) := by
  intro rb'
  refine X86.Reaches.conseq (by sep_perm) (fun _ => ?_)
    (X86.Reaches.step_mem_read (cfg := cfg) (pc := pc) (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := rb.readReg64 base + disp) (bs := bs)
      (inst := .alu .cmp .Q64 (.mem { base := some base, disp := disp }) (.imm imm))
      (rb := rb) (rb' := rb') (q := q) (memBs := AsmCore.leBytes64 v)
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec fun s hst hrip hrb hcan hmem => ?_)
  · refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rbFinal => ?_
    rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hag => ?_
    rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl
  · subst hrip; subst hrb
    have haddr : evalAddr s { base := some base, disp := disp } bs.length = s.readReg64 base + disp := by
      simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
    have hrd := read64_of_leBytes (addr := s.readReg64 base + disp) hmem
    have hcan8 : s.mem.canRead (s.readReg64 base + disp) 8 = true := hcan
    have hread : readOpSize s.mem .Q64 (s.readReg64 base + disp) = some v := by
      simp [readOpSize, hcan8, hrd]
    have hm : (imm &&& opSizeMask .Q64) = imm := by
      rw [opSizeMask, show (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
    have hev : X86.execInstPure (.alu .cmp .Q64 (.mem { base := some base, disp := disp }) (.imm imm)) bs.length s =
        EvalResult.pure ((s.setRFlags (computeSub .Q64 v imm false s.rflags.df).2).setRip
          (s.rip + BitVec.ofNat 64 bs.length)) := by
      simp [execInstPure, execInstWithSvc, evalAlu, EvalResult.pure, readOperand, readRmOperand,
            haddr, hread, hm]
    rw [hev]; exact ⟨hst, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `movups disp(%base), %xmmDst`: unaligned 128-bit load into `xmmDst`. -/
theorem step_sse_movups_load {cfg : RunCfg} {pc disp : BitVec 64} {dst : XmmReg}
    {base : Reg64} {q : Dfrac} {v : BitVec 128} {bs : List (BitVec 8)} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs =
      some (.sseMove128 .movups (.xmm dst) (.mem { base := some base, disp := disp }), bs.length)) :
    Reaches cfg pc
      (codeAt pc bs ∗ regsOwn rb ∗ ptsToU128 (rb.readReg64 base + disp) q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn (rb.writeXmm dst v) ∗ ptsToU128 (rb.readReg64 base + disp) q v) := by
  refine X86.Reaches.conseq (by sep_perm) (fun _ => ?_)
    (X86.Reaches.step_mem_read (cfg := cfg) (pc := pc) (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := rb.readReg64 base + disp) (bs := bs)
      (inst := .sseMove128 .movups (.xmm dst) (.mem { base := some base, disp := disp }))
      (rb := rb) (rb' := rb.writeXmm dst v) (q := q) (memBs := AsmCore.leBytes128 v)
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec fun s hst hrip hrb hcan hmem => ?_)
  · refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rbFinal => ?_
    rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hag => ?_
    rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl
  · subst hrip; subst hrb
    have haddr : evalAddr s { base := some base, disp := disp } bs.length = s.readReg64 base + disp := by
      simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
    have hlen16 : (AsmCore.leBytes128 v).length = 16 := by simp [AsmCore.leBytes128]
    have hcan16 : s.mem.canRead (s.readReg64 base + disp) 16 = true := by
      simpa [hlen16, X86Regs.ofState, X86Regs.readReg64, CpuState.readReg64] using hcan
    have hr128 : s.mem.read128 (s.readReg64 base + disp) = v := by
      have hm : ∀ i (hi : i < (AsmCore.leBytes128 v).length),
          s.mem.read8 (s.readReg64 base + disp + BitVec.ofNat 64 i) = (AsmCore.leBytes128 v)[i] := by
        simpa [X86Regs.ofState, X86Regs.readReg64, CpuState.readReg64] using hmem
      have hvlo : v.extractLsb' 0 64 = v.truncate 64 := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        simp [BitVec.truncate, hk]
      have hvhi : v.extractLsb' 64 64 = (v >>> 64).truncate 64 := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        simp [BitVec.truncate, BitVec.getLsbD_ushiftRight, hk]
      have hlo : s.mem.read64 (s.readReg64 base + disp) = v.truncate 64 := by
        refine read64_of_leBytes (addr := s.readReg64 base + disp) fun i hi => ?_
        have hi8 : i < 8 := by simpa [AsmCore.leBytes64] using hi
        have h := hm i (by omega)
        have heq : (AsmCore.leBytes128 v)[i]'(by omega) = (AsmCore.leBytes64 (v.truncate 64))[i]'hi := by
          simp [AsmCore.leBytes128, List.getElem_append_left (show i < (AsmCore.leBytes64 _).length by
            simpa [AsmCore.leBytes64] using hi8), hvlo]
        rwa [← heq]
      have hhi : s.mem.read64 (s.readReg64 base + disp + 8#64) = (v >>> 64).truncate 64 := by
        refine read64_of_leBytes (addr := s.readReg64 base + disp + 8#64) fun i hi => ?_
        have hi8 : i < 8 := by simpa [AsmCore.leBytes64] using hi
        have h := hm (8 + i) (by omega)
        have hadd : s.readReg64 base + disp + BitVec.ofNat 64 (8 + i) =
            s.readReg64 base + disp + 8#64 + BitVec.ofNat 64 i := by bv_omega
        rw [hadd] at h
        have heq : (AsmCore.leBytes128 v)[8 + i]'(by omega) =
            (AsmCore.leBytes64 ((v >>> 64).truncate 64))[i]'hi := by
          have hlen8 : (AsmCore.leBytes64 (v.extractLsb' 0 64)).length = 8 := rfl
          simp [AsmCore.leBytes128,
                List.getElem_append_right (show (AsmCore.leBytes64 (v.extractLsb' 0 64)).length ≤ 8 + i by omega),
                hlen8, hvhi]
        rwa [← heq]
      simp only [AsmCore.Mem.read128, hlo, hhi]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_append]
      by_cases hj64 : j < 64
      · simp [BitVec.truncate, hj64]
      · simp [BitVec.truncate, hj64, show 64 + (j - 64) = j by omega]; intro _; omega
    have hna1 : (SseMoveKind.movups == SseMoveKind.movaps) = false := rfl
    have hna2 : (SseMoveKind.movups == SseMoveKind.movdqa) = false := rfl
    have hev : X86.execInstPure (.sseMove128 .movups (.xmm dst) (.mem { base := some base, disp := disp })) bs.length s =
        EvalResult.pure ((s.writeXmm dst v).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
      simp [execInstPure, execInstWithSvc, evalSseMove128, readXmmRm128, readMem128,
            haddr, hcan16, hr128, hna1, hna2, EvalResult.pure]
    rw [hev]; exact ⟨hst, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `movups %xmmSrc, disp(%base)`: unaligned 128-bit store into `ptsToU128`. -/
theorem step_sse_movups_store {cfg : RunCfg} {pc disp : BitVec 64} {base : Reg64}
    {src : XmmReg} {vOld : BitVec 128} {bs : List (BitVec 8)} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs =
      some (.sseMove128 .movups (.mem { base := some base, disp := disp }) (.xmm src), bs.length)) :
    let v : BitVec 128 := rb.readXmm src
    Reaches cfg pc
      (codeAt pc bs ∗ regsOwn rb ∗ ptsToU128 (rb.readReg64 base + disp) .full vOld)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        regsOwn rb ∗ ptsToU128 (rb.readReg64 base + disp) .full v) := by
  intro v
  refine X86.Reaches.conseq (by sep_perm) (fun _ => ?_)
    (X86.Reaches.step_mem_write_ptsTo (cfg := cfg) (pc := pc) (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := rb.readReg64 base + disp) (bs := bs)
      (inst := .sseMove128 .movups (.mem { base := some base, disp := disp }) (.xmm src))
      (rb := rb) (rb' := rb) (bsOld := AsmCore.leBytes128 vOld) (bsNew := AsmCore.leBytes128 v)
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec (by simp [AsmCore.leBytes128])
      fun s hst hrip hrb hcan _ _ => ?_)
  · refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rbFinal => ?_
    rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hag => ?_
    rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl
  · subst hrip; subst hrb
    have haddr : evalAddr s { base := some base, disp := disp } bs.length = s.readReg64 base + disp := by
      simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
    have hlen16 : (AsmCore.leBytes128 v).length = 16 := by simp [AsmCore.leBytes128]
    have hlenLe : (AsmCore.leBytes128 v).length ≤ 2 ^ 64 := by omega
    have hcan16 : s.mem.canWrite (s.readReg64 base + disp) 16 = true := by
      simpa [hlen16, X86Regs.ofState, X86Regs.readReg64, CpuState.readReg64] using hcan
    have hsrc : s.readXmm src = v := rfl
    have hna1 : (SseMoveKind.movups == SseMoveKind.movaps) = false := rfl
    have hna2 : (SseMoveKind.movups == SseMoveKind.movdqa) = false := rfl
    have hev : X86.execInstPure (.sseMove128 .movups (.mem { base := some base, disp := disp }) (.xmm src)) bs.length s =
        EvalResult.pure ((s.setMem (s.mem.writeBytes (s.readReg64 base + disp) (AsmCore.leBytes128 v))).setRip
          (s.rip + BitVec.ofNat 64 bs.length)) := by
      simp [execInstPure, execInstWithSvc, evalSseMove128, readXmmRm128, writeMem128,
            haddr, hcan16, hsrc, hna1, hna2, mem_write128_eq_writeBytes, EvalResult.pure]
    rw [hev]
    exact ⟨hst, rfl, rfl,
      fun a => mem_writeBytes_perm s.mem _ _ a,
      fun a => mem_writeBytes_anon s.mem _ _ a,
      fun i hi => mem_writeBytes_in s.mem _ _ hlenLe i hi,
      fun a hout => mem_writeBytes_cells_out s.mem _ _ hlenLe hout,
      rfl, rfl, rfl, rfl, rfl⟩

end

end VerifiedLibraries.LibcxxX86.Helpers
