/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodecSchema.Schema  -- proof-setup: allow-public-import WireSchema, TagSchema, BaseCodec, WireView, compileDes*, compileSer* appear in public signatures
public import Computational.Proofs.WordRAM.Compile.Touched.Basic  -- proof-setup: allow-public-import Canonical TouchedBelow, RunTouched, BlockTouched, BlockExitsTouched appear in public signatures
import Computational.Proofs.WordRAM.Compile.MacroWord.DesComb
import Computational.Proofs.WordRAM.Compile.MacroWord.LoopV
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.MacroWord.SerComb
import Computational.Proofs.WordRAM.Compile.MacroWord.SerList
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Native.BitsRd
import Computational.Proofs.WordRAM.Native.BitsRdAux
import Computational.Proofs.WordRAM.Native.BitsRdBase
import Computational.Proofs.WordRAM.Native.BitsWr
import Computational.Proofs.WordRAM.Native.BitsWrAux
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.DesList
import Computational.Proofs.WordRAM.Native.DesTag

/-!
# Touched-Address Core & Bit-Level Reader/Writer Leaf Soundness (`CodecSchema/Leaves`)

**Not trusted.** Strictly layered above `CodecSchema/Schema`, `RamLib/`, `Native/*`, and
`Compile/MacroWord/` — zero upward imports of `Templates/*`, `Touched/*`, `Session/*`, or
`Form1/*`.

Discharges EVERY verification obligation of compiled wire-format deserializers and serializers
through ONE structural induction per direction (`compileDes_sound` and `compileSer_sound`):
* `DesFOKN` / `DesFOKNT` & `Phase.DesOK` / `DesOKT` (with `BlockExitsTouched` & `BlockTouched`),
* `NSerI` / `NSerIT` / `SerFOK` / `SerFOKT` (zero-stack list-free schemas) and `SerFSOK` /
  `SerFSOKT` (stack-buffered schemas with arbitrary nested `list` / `fixed` / `tagged`),
* `SmallP N` (yielding `wideSum N = 0`) and `QFree` (zero oracle queries),
* linear bit-length and time/allocation bounds (both general `desTD` and tight `desSlopeTD`, plus
  linear `serTD`),
* exact semantic linkage to `WireSchema.encode`, `WireSchema.decode`, and `LawfulBitCodec`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CodecSchema.Leaves

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMMacros RAMProgram RAMCfg RAMData RAMStep
  RAMInstr RAMBinOp RAMCond Fits wordsFor packBits writeWords natToBits bitsToNat ramStep
  ramStepWithin)
open _root_.ReductionDsl (Sig Ty)
open Computational.Proofs.WordRAM.RamLib.Run (runIn runInK InR runIn_out runIn_step runIn_eq_ite
  mem_support_ramStep_of_ramStepWithin)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_data goto_pc goto_time goto_queries
  condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt cellPtr
  ValFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT regSt DesPre DesPost DesOK)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll safeAll_append
  execs_append execs_cons execs_nil execs_pc AgreeOn Repr_mono Repr_stable Repr_transfer)
open Computational.Proofs.WordRAM.Compile.Codec (SerFPre SerFPost SerFOK DesFPost)
open Computational.Proofs.WordRAM.Compile.QueryG (writeWords_below)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFPreN DesFOKN)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_of det_straight det_seq
  det_ite_true det_ite_false det_loop det_vac QFree QFree.append noQ_of_block DetB.queries)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB rD
  fits_mono set_regs set_mem navFrom NavIn navFrom_append navIn_append nav_stable navCode
  navCode_data navCode_safe navStep navSteps)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC iteC_parts DetB.len_eq det_param
  wordsFor_split)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (det_point blockAt_app)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerList (cellPtr_succ sum_take_le
  sum_take_succ)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT det_loopK)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (Repr_lower_all desRestoreR
  desRestoreR_facts desRestoreR_safe desProdP1 desProdP1_facts desProdP1_safe desProdP2
  desProdP2_facts desProdP2_safe desOptArmP desOptArmP_facts desSumArmP desSumArmP_facts)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Native.Layout (Frame encList Lay TagLay fixBits fixBits_length
  layEnc layEncList tagPay LayOK LayOKList TagOK)
open Computational.Proofs.WordRAM.Native.Code (BitsAt loopC rdBit maxCode rdNatBody rdNat rdFix
  putBit putD cpBit cpN cpFrame cpFrameLen baseFin rdBase wrConst wrNat wrFix blobLen wrBlob
  putBit_length wrConst_length wrNat_length wrFix_length wrBlob_length rdFix_length rdNat_length
  rdNatBody_length cpBit_length cpN_length cpFrame_length rdBase_length loopC_length)
open Computational.Proofs.WordRAM.Native.Bits (bitsAt_append bitsAt_of_packBits_append)
open Computational.Proofs.WordRAM.Native.LeafSpec (RdPre RdPost rdNatT BasePre BasePost WrPre
  WrPost)
open Computational.Proofs.WordRAM.Native.BitsWrAux (PBRegs PBPre PBPost preL tailL putBit_eq
  preL_length preL_regs preL_mem preL_safe tailL_safe bit_fits new_word new_word0 tail_word_lt
  putBit_det wordsFor_succ wordsFor_ge wordsAt_writeWords writeWords_writeWords_le)
open Computational.Proofs.WordRAM.Native.BitsWr (lenR_ne loopC_parts fits_one fits_of_le_w
  packBits_length_mono WrInv wrInv_init wrPost_of_inv wrBit_det wrConst_det wrConstOK wrLow_det
  fixBody FixInv fixBody_det wrFixOK encodeNat_length wrTB_det natBody NatInv natBody_det wrNatOK
  wordsFor_lt rdBitN_data blob_rd blob_len BlobInv blobBody blobBody_det wrBlobOK)
open Computational.Proofs.WordRAM.Native.BitsRdAux (rdBit_data rdBit_safe natIte_det encR
  encR_length encR_even encR_odd encR_end bitsAt_get pre_data rdFix_det rdNat_det)
open Computational.Proofs.WordRAM.Native.BitsRdBase (wordsFor_mono fin_fit encList_split
  encList_length tailEnc tailEnc_length drop_cons_step drop_append_step Env CpSt cp_regs cp_congr
  midL rd_mid pb_pre step_det cpN_det cpFrame_det baseFin_data rdBase_det)
open Computational.Proofs.WordRAM.Native.BitsRd (rdNatOK rdFixOK rdBaseOK)
open Computational.Proofs.WordRAM.Native.DesI (NScratch nscr_ne NDesPre NDesPost NDesI RdAll
  bitsAt_frame rdPre_of rdPre_prefix ndesUnit ndesBool ndesNat ndesFix ndesBase)
open Computational.Proofs.WordRAM.Native.DesComb (ndesProd ndesOpt ndesOptCode ndesOptAlloc
  ndesOptTime ndesSum ndesSumCode ndesSumAlloc ndesSumTime)
open Computational.Proofs.WordRAM.Native.DesList (nlPre nlB1 nlB2 nlPre_facts nlPre_safe
  nlB1_facts nlB1_safe nlB2_facts nlB2_safe encPre layEncList_split layEncList_head nhp nlAlloc
  nprev nhp_zero nhp_length nhp_succ nhp_ge nhp_ge_idx nhp_le nprev_bounds tBL loopT_tBL
  layOKList_get flag_read nlInvJ nlInv nlInv_step nlInv_body ndesListCode ndesListTime ndesList)
open Computational.Proofs.WordRAM.Native.DesTag (TagLay.depth idx_le_depth tagPay_one tagPay_inl
  tagPay_inr tagOK_one tagOK_inl tagOK_inr idx_inl idx_inr layEnc_tag layOK_tag NTagI ntagOne
  ntagP ntagP_facts ntagConsCode ntagConsAlloc ntagConsTime ntagCons ndesTagCode ndesTag)
open Computational.Proofs.WordRAM.Native.Des (rdAll LayW TagW ndes ntag)
open Computational.Proofs.WordRAM.Native.DesFOKN (div_split div_le_wordsFor bitsAt_norm nwP
  nwP_length NwRegs nwP_facts nwP_safe nwCode nwCode_length qfree_nwCode load_facts nw_desFOKN)
open Computational.Proofs.WordRAM.Native.DesCost (wordsFor_le_self ndes_cost)
open Computational.Proofs.WordRAM.Native.SerI (wrConstSeq wrConstSeq_length wrConstSeq_ok
  wrPre_mono wrPre_goto wrPre_after_post wrPost_data wrPost_nil wrPost_trans NSerPre
  nserPre_after_post nserPre_after_nav wrPost_after_nav NSerI nwSerPre nwSerPost nwSerPre_length
  nwSerPost_length nwSerCode nwSerCode_length nwSerPre_safe nwSerPre_facts nwSerPost_safe
  nwSerPost_facts SerKeepN nwSer_serFOK_of)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow InstrTouchedBelow
  InstrsTouchedBelow instrsTouchedBelow_append execs_touchedBelow RunTouched BlockTouched
  BlockExitsTouched runIn_some_mono_T blockTouched_of_det blockExitsTouched_of_det)
open Computational.Proofs.WordRAM.Compile.CodecSchema.Schema (BaseCodec WireSchema TagSchema
  WireView serListPre serListB1 serListB2 serListPostR phaseDesPrologue phaseDesPrologue_length
  compileDesNode compileTagDesNode compileDesCode compileDesPhaseCode compileSerCode
  compileTagSerCode compileSerBlock compileDesNode_len compileDesCode_length
  compileDesPhaseCode_length qfree_compileDesCode qfree_compileDesPhaseCode sp_compileDesCode
  sp_compileDesPhaseCode compileSerCode_length compileTagSerCode_length compileSerBlock_length
  qfree_compileSerCode qfree_compileSerBlock sp_compileSerCode sp_compileSerBlock)

/-! ## §1. Canonical `Touched.Basic` & `DetBT` Combinators -/

section TouchedCore

variable {r : Nat}

/-- Decidable check that an instruction performs no memory load/store/query/macro. -/
@[expose] def isNoMem : RAMInstr r → Bool
  | .const _ _ | .copy _ _ | .bin _ _ _ _ | .jump _ | .branch _ _ => true
  | _ => false

/-- Decidable check that every instruction in a block is memory-free. -/
@[expose] def allNoMem (is : List (RAMInstr r)) : Bool := is.all isNoMem

theorem instrsTouchedBelow_of_noMem (B : Nat) : ∀ (is : List (RAMInstr r)),
    allNoMem is = true → ∀ c, InstrsTouchedBelow B is c
  | [], _, _ => trivial
  | i :: is, h, c => by
      simp only [allNoMem, List.all_cons, Bool.and_eq_true] at h
      refine ⟨?_, instrsTouchedBelow_of_noMem B is h.2 (exec i c)⟩
      cases i <;> simp_all [isNoMem, InstrTouchedBelow]

section RunAndDetBT

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- **Unified deterministic + touched-address block contract**: a single `DetB` carrying
canonical `Touched.Basic.TouchedBelow (B c) c c'` directly in its postcondition. Implies BOTH
`DetB` and canonical `Touched.Basic.BlockExitsTouched` / `Touched.Basic.BlockTouched`. -/
abbrev DetBT (w : Nat) (M : RAMMacros) (p : RAMProgram r) (o len : Nat)
    (Pre : RAMCfg r → Prop) (g : RAMCfg r → RAMCfg r)
    (Q : RAMCfg r → RAMCfg r → Prop) (t : Nat) (B : RAMCfg r → Nat) : Prop :=
  DetB (spec := spec) w M p o len Pre g (fun c c' => Q c c' ∧ TouchedBelow (B c) c c') t

variable {w : Nat} {M : RAMMacros} {p : RAMProgram r}

theorem DetBT.toDetB {o len t : Nat} {Pre : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Q : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : DetBT (spec := spec) w M p o len Pre g Q t B) :
    DetB (spec := spec) w M p o len Pre g Q t :=
  h.mono' (fun _ h => h) (fun _ _ _ hq => hq.1) le_rfl

/-- Every `DetBT` implies canonical `Touched.Basic.BlockExitsTouched` for ALL deadlines `T`. -/
theorem DetBT.toBlockExitsTouched {o len t : Nat} {Pre : RAMCfg r → Prop}
    {g : RAMCfg r → RAMCfg r} {Q : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : DetBT (spec := spec) w M p o len Pre g Q t B) :
    BlockExitsTouched (spec := spec) w M p o len Pre B :=
  blockExitsTouched_of_det h fun _ hpc hpre => (h.facts hpc hpre).2.1.2

/-- Every `DetBT` implies canonical `Touched.Basic.BlockTouched` for ALL deadlines `T`. -/
theorem DetBT.toBlockTouched {o len t : Nat} {Pre : RAMCfg r → Prop}
    {g : RAMCfg r → RAMCfg r} {Q : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : DetBT (spec := spec) w M p o len Pre g Q t B) :
    BlockTouched (spec := spec) w M p o len Pre B :=
  blockTouched_of_det h fun _ hpc hpre => (h.facts hpc hpre).2.1.2

theorem DetBT.mono {o len t t' : Nat} {Pre Pre' : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Q Q' : RAMCfg r → RAMCfg r → Prop} {B B' : RAMCfg r → Nat}
    (h : DetBT (spec := spec) w M p o len Pre g Q t B)
    (hPre : ∀ c, Pre' c → Pre c)
    (hQ : ∀ c, c.pc = o → Pre' c → Q c (g c) → Q' c (g c))
    (hB : ∀ c, c.pc = o → Pre' c → B c ≤ B' c) (ht : t ≤ t') :
    DetBT (spec := spec) w M p o len Pre' g Q' t' B' :=
  h.mono' hPre (fun c hpc hc ⟨hq, htb⟩ => ⟨hQ c hpc hc hq, htb.mono (hB c hpc hc)⟩) ht

theorem DetBT.len_eq {o l l' t : Nat} {Pre : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Q : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (h : DetBT (spec := spec) w M p o l Pre g Q t B) (hl : l = l') :
    DetBT (spec := spec) w M p o l' Pre g Q t B :=
  hl ▸ h

theorem detBT_vac (o len t : Nat) (g : RAMCfg r → RAMCfg r) (Q : RAMCfg r → RAMCfg r → Prop)
    (B : RAMCfg r → Nat) :
    DetBT (spec := spec) w M p o len (fun _ => False) g Q t B :=
  det_vac o len t g _

theorem detBT_point {o len t : Nat} (Pre : RAMCfg r → Prop) (Q : RAMCfg r → RAMCfg r → Prop)
    (B : RAMCfg r → Nat)
    (h : ∀ c₀, c₀.pc = o → Pre c₀ →
      ∃ g, DetBT (spec := spec) w M p o len (fun c => c = c₀) g Q t B) :
    ∃ g, DetBT (spec := spec) w M p o len Pre g Q t B :=
  det_point Pre (fun c c' => Q c c' ∧ TouchedBelow (B c) c c') fun c₀ hpc hc =>
    let ⟨g, hg⟩ := h c₀ hpc hc
    ⟨g, hg.mono' (fun _ h => h) (fun _ _ _ hq _ => hq) le_rfl⟩

theorem detBT_param {α : Type} {o len t : Nat} (Pre : RAMCfg r → Prop) (key : RAMCfg r → α)
    (P : α → RAMCfg r → Prop) (Q : RAMCfg r → RAMCfg r → Prop) (B : RAMCfg r → Nat)
    (hP : ∀ c, Pre c → P (key c) c)
    (h : ∀ a, ∃ g, DetBT (spec := spec) w M p o len (P a) g Q t B) :
    ∃ g, DetBT (spec := spec) w M p o len Pre g Q t B :=
  det_param Pre key P (fun c c' => Q c c' ∧ TouchedBelow (B c) c c') hP fun a =>
    let ⟨g, hg⟩ := h a
    ⟨g, hg.mono' (fun _ h => h) (fun _ _ _ hq _ => hq) le_rfl⟩

/-- Straight-line simple block with `SafeAll` and `InstrsTouchedBelow` meets `DetBT`. -/
theorem detBT_straight (is : List (RAMInstr r)) (o : Nat) (hb : BlockAt p o is)
    (Pre : RAMCfg r → Prop) (B : RAMCfg r → Nat)
    (hSafe : ∀ c, Pre c → SafeAll w is c)
    (hTch : ∀ c, c.pc = o → Pre c → InstrsTouchedBelow (B c) is c) :
    DetBT (spec := spec) w M p o is.length Pre (execs is) (fun _ _ => True) is.length B :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) is o hb).mono' hSafe
    (fun c hpc hc _ => ⟨trivial, execs_touchedBelow (hTch c hpc hc)⟩) le_rfl

/-- Single-step touched invariance on a memory-free instruction. -/
private theorem ramStep_noMem_touched {c c' : RAMCfg r} {instr : RAMInstr r}
    (hp : p[c.pc]? = some instr) (hnm : isNoMem instr = true)
    (hs : RAMStep.next c' ∈ support (ramStep (spec := spec) w M p c)) :
    c'.touched = c.touched := by
  unfold ramStep at hs
  rw [hp] at hs
  cases instr with
  | const _ _ | bin _ _ _ _ =>
      dsimp only at hs; split_ifs at hs <;> simp_all
  | copy _ _ | jump _ | branch _ _ =>
      dsimp only at hs; simp_all
  | load _ _ | store _ _ | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ =>
      simp [isNoMem] at hnm

/-- Any exit of `runIn` over a region containing only memory-free instructions preserves `touched`. -/
private theorem noMem_runIn_touched {lo hi : Nat}
    (hnm : ∀ i, lo ≤ i → i < hi → ∀ instr, p[i]? = some instr → isNoMem instr = true) :
    ∀ (k T : Nat) (c c' : RAMCfg r), T - c.time ≤ k →
      some c' ∈ support (runIn (spec := spec) w M p lo hi T c) → c'.touched = c.touched
  | 0, T, c, c', hk, hmem => by
      rw [runIn_eq_ite] at hmem
      split_ifs at hmem with hR hlt
      · omega
      · simp at hmem
      · simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hmem
        subst hmem; rfl
  | k + 1, T, c, c', hk, hmem => by
      rw [runIn_eq_ite] at hmem
      split_ifs at hmem with hR hlt
      · obtain ⟨s, hs0, hs1⟩ := (mem_support_bind_iff _ _ _).1 hmem
        cases s with
        | next c₁ =>
            dsimp only [runInK] at hs1
            split_ifs at hs1 with htm
            · obtain ⟨hs, _⟩ := mem_support_ramStep_of_ramStepWithin w M T p c c₁ hs0
              rcases hp : p[c.pc]? with _ | instr
              · simp [ramStep, hp] at hs
              · have h1 := ramStep_noMem_touched hp (hnm c.pc hR.1 hR.2 instr hp) hs
                exact (noMem_runIn_touched hnm k T c₁ c' (by omega) hs1).trans h1
            · simp at hs1
        | halt _ _ => simp [runInK] at hs1
        | fault => simp [runInK] at hs1
      · simp at hmem
      · simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hmem
        subst hmem; rfl

/-- Any `DetB` over a memory-free block (`allNoMem is = true`) automatically meets `DetBT` for
EVERY bound `B`! -/
theorem detBT_noMem_block {o t : Nat} {is : List (RAMInstr r)} {Pre : RAMCfg r → Prop}
    {g : RAMCfg r → RAMCfg r} {Q : RAMCfg r → RAMCfg r → Prop}
    (hb : BlockAt p o is) (hnm : allNoMem is = true)
    (h : DetB (spec := spec) w M p o is.length Pre g Q t) (B : RAMCfg r → Nat) :
    DetBT (spec := spec) w M p o is.length Pre g Q t B := by
  refine h.mono' (fun _ h => h) (fun c hpc hc hq => ⟨hq, TouchedBelow.of_eq ?_⟩) le_rfl
  have hmem : some (g c) ∈ support (runIn (spec := spec) w M p o (o + is.length) (c.time + t) c) := by
    rw [h.run c ⟨hpc, hc⟩ (c.time + t) le_rfl]; simp
  refine noMem_runIn_touched (fun i hi1 hi2 instr hpi => ?_) (c.time + t - c.time)
    (c.time + t) c (g c) le_rfl hmem
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi1
  have hj : j < is.length := by omega
  rw [hb j hj, List.getElem?_eq_getElem hj] at hpi
  have hinstr := Option.some.inj hpi
  subst hinstr
  exact (List.all_eq_true.1 hnm) _ (List.getElem_mem hj)

/-- Sequencing of `DetBT` blocks. -/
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
  (det_seq hA hB (fun c hpc hc hq => hmid c hpc hc hq.1)).mono' (fun _ h => h)
    (fun c hpc hc ⟨⟨hqA, htA⟩, ⟨hqB, htB⟩⟩ =>
      ⟨⟨hqA, hqB⟩, (htA.mono (hBA c hpc hc)).trans (htB.mono (hBB c hpc hc hqA))⟩) le_rfl

/-- `ite` taking the `then` branch under `DetBT`. -/
theorem detBT_ite_true {o le lt tT : Nat} (cnd : RAMCond r) {Pre PreT : RAMCfg r → Prop}
    {gT : RAMCfg r → RAMCfg r} {QT : RAMCfg r → RAMCfg r → Prop} {BT B : RAMCfg r → Nat}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hT : DetBT (spec := spec) w M p (o + le + 2) lt PreT gT QT tT BT)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = true)
    (hPT : ∀ c, c.pc = o → Pre c → PreT (goto c (o + le + 2)))
    (hB : ∀ c, c.pc = o → Pre c → BT (goto c (o + le + 2)) ≤ B c) :
    DetBT (spec := spec) w M p o (le + 2 + lt) Pre (fun c => gT (goto c (o + le + 2)))
      (fun c c' => QT (goto c (o + le + 2)) c') (tT + 2) B :=
  (det_ite_true cnd hbr hj hT hc hPT).mono' (fun _ h => h)
    (fun c hpc hpre ⟨hq, ht⟩ => ⟨hq, (TouchedBelow.goto_left.mp ht).mono (hB c hpc hpre)⟩) le_rfl

/-- `ite` taking the `else` branch under `DetBT`. -/
theorem detBT_ite_false {o le lt tE : Nat} (cnd : RAMCond r) {Pre PreE : RAMCfg r → Prop}
    {gE : RAMCfg r → RAMCfg r} {QE : RAMCfg r → RAMCfg r → Prop} {BE B : RAMCfg r → Nat}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hE : DetBT (spec := spec) w M p (o + 1) le PreE gE QE tE BE)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = false)
    (hPE : ∀ c, c.pc = o → Pre c → PreE (goto c (o + 1)))
    (hB : ∀ c, c.pc = o → Pre c → BE (goto c (o + 1)) ≤ B c) :
    DetBT (spec := spec) w M p o (le + 2 + lt) Pre
      (fun c => goto (gE (goto c (o + 1))) (o + (le + 2 + lt)))
      (fun c _ => QE (goto c (o + 1)) (gE (goto c (o + 1)))) (tE + 2) B :=
  (det_ite_false cnd hbr hj hE hc hPE).mono' (fun _ h => h)
    (fun c hpc hpre ⟨hq, ht⟩ =>
      ⟨hq, (TouchedBelow.goto_right.mpr (TouchedBelow.goto_left.mp ht)).mono (hB c hpc hpre)⟩) le_rfl

/-- **Counted loop under `DetBT`** (fixed bound `B₀`, threading `TouchedBelow B₀ c₀` directly into
the loop invariant!). -/
theorem detBT_loop {o lb tB B₀ : Nat} (cnd : RAMCond r) (Inv : Nat → RAMCfg r → Prop)
    {gB : RAMCfg r → RAMCfg r}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2))) (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hB : ∀ k, DetBT (spec := spec) w M p (o + 1) lb (Inv (k + 1)) gB (fun _ c' => Inv k c')
      tB (fun _ => B₀))
    (K : Nat) :
    ∃ g, DetBT (spec := spec) w M p o (lb + 2) (Inv K) g (fun _ c' => Inv 0 c')
      (K * (tB + 2) + 1) (fun _ => B₀) := by
  refine detBT_point (Inv K) (fun _ c' => Inv 0 c') (fun _ => B₀) (fun c₀ _ hK => ?_)
  let Inv' : Nat → RAMCfg r → Prop := fun j c => Inv j c ∧ TouchedBelow B₀ c₀ c
  have hL := det_loop (spec := spec) (w := w) (M := M) (p := p) cnd Inv' hbr hj
    (fun k c pc' ⟨h1, h2⟩ => ⟨hInv k c pc' h1, TouchedBelow.goto_right.mpr h2⟩)
    (fun c hpc ⟨h1, _⟩ => hcnd0 c hpc h1)
    (fun k c hpc ⟨h1, _⟩ => hcndS k c hpc h1)
    (fun k => (hB k).mono' (fun _ h => h.1)
      (fun c _ ⟨_, ht0⟩ ⟨hi, htb⟩ => ⟨hi, ht0.trans htb⟩) le_rfl) K
  exact ⟨_, hL.mono' (fun c hc => by subst hc; exact ⟨hK, TouchedBelow.refl B₀ c⟩)
    (fun c _ hc ⟨h0, ht⟩ => by subst hc; exact ⟨h0, ht⟩) le_rfl⟩

/-- **Variable-time counted loop under `DetBT`** (`LoopV.det_loopK` with `TouchedBelow B₀ c₀`
threaded directly into the invariant!). -/
theorem detBT_loopK {o lb B₀ : Nat} (tB : Nat → Nat) (cnd : RAMCond r)
    (Inv : Nat → RAMCfg r → Prop) (κ : RAMCfg r → Nat)
    (hbr : p[o]? = some (.branch cnd (o + lb + 2))) (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hκ : ∀ k c, Inv (k + 1) c → κ c = k + 1)
    (hB : ∀ k, ∃ g, DetBT (spec := spec) w M p (o + 1) lb (Inv (k + 1)) g
      (fun _ c' => Inv k c') (tB k) (fun _ => B₀))
    (K : Nat) :
    ∃ g, DetBT (spec := spec) w M p o (lb + 2) (Inv K) g (fun _ c' => Inv 0 c')
      (loopT tB K) (fun _ => B₀) := by
  refine detBT_point (Inv K) (fun _ c' => Inv 0 c') (fun _ => B₀) (fun c₀ _ hK => ?_)
  let Inv' : Nat → RAMCfg r → Prop := fun j c => Inv j c ∧ TouchedBelow B₀ c₀ c
  obtain ⟨g, hL⟩ := det_loopK (spec := spec) (w := w) (M := M) (p := p) tB cnd Inv' κ hbr hj
    (fun k c pc' ⟨h1, h2⟩ => ⟨hInv k c pc' h1, TouchedBelow.goto_right.mpr h2⟩)
    (fun c hpc ⟨h1, _⟩ => hcnd0 c hpc h1)
    (fun k c hpc ⟨h1, _⟩ => hcndS k c hpc h1)
    (fun k c ⟨h1, _⟩ => hκ k c h1)
    (fun k => by
      obtain ⟨gk, hgk⟩ := hB k
      exact ⟨gk, hgk.mono' (fun _ h => h.1)
        (fun c _ ⟨_, ht0⟩ ⟨hi, htb⟩ => ⟨hi, ht0.trans htb⟩) le_rfl⟩) K
  exact ⟨g, hL.mono' (fun c hc => by subst hc; exact ⟨hK, TouchedBelow.refl B₀ c⟩)
    (fun c _ hc ⟨h0, ht⟩ => by subst hc; exact ⟨h0, ht⟩) le_rfl⟩

end RunAndDetBT
end TouchedCore

/-! ## §2. Touched-Aware Bit-Level Reader & Writer Leaves (`DetBT`) -/

section LeafDetBT

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

theorem rdBit_touched_rC {B : Nat} {c : RAMCfg numRegs}
    (hw : c.data.regs rWR = w) (hlt : c.data.regs rC + c.data.regs rSB / w < B) :
    InstrsTouchedBelow B (rdBit rC rSB) c := by
  simp +decide [rdBit, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, hw]
  omega

theorem rdBit_touched_rN {B : Nat} {c : RAMCfg numRegs}
    (hw : c.data.regs rWR = w) (hlt : c.data.regs rN + c.data.regs rSB / w < B) :
    InstrsTouchedBelow B (rdBit rN rSB) c := by
  simp +decide [rdBit, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, hw]
  omega

/-- `navCode π` touches strictly `< H` whenever `NavIn mem H (regs rR) π` and `H ≤ B`. -/
theorem navCode_touched {H B : Nat} (π : List Bool) {c : RAMCfg numRegs}
    (h1 : c.data.regs rONE = 1) (hnav : NavIn c.data.mem H (c.data.regs rR) π) (hHB : H ≤ B) :
    InstrsTouchedBelow B (navCode π) c := by
  unfold navCode
  refine ⟨trivial, ?_⟩
  have hgo : ∀ (π : List Bool) (d : RAMCfg numRegs),
      d.data.regs rONE = 1 → NavIn d.data.mem H (d.data.regs rX) π →
      InstrsTouchedBelow B (navSteps π) d := by
    intro π
    induction π with
    | nil => intro _ _ _; trivial
    | cons b tl ih =>
        intro d hd1 hnv
        cases b with
        | false =>
            simp only [navSteps, List.flatMap_cons, navStep, List.cons_append, List.nil_append,
              InstrsTouchedBelow, InstrTouchedBelow]
            have hlt : d.data.regs rX < B := by
              simp only [NavIn, Bool.false_eq_true, ite_false, Nat.add_zero] at hnv; omega
            refine ⟨hlt, ih (exec (.load rX rX) d) (by simp [exec, hd1]) ?_⟩
            simpa [exec, NavIn] using hnv.2
        | true =>
            simp only [navSteps, List.flatMap_cons, navStep, List.cons_append, List.nil_append,
              InstrsTouchedBelow, InstrTouchedBelow]
            have hlt : d.data.regs rX + 1 < B := by simp only [NavIn, ite_true] at hnv; omega
            refine ⟨trivial, by simp [exec, RAMBinOp.eval, hd1, hlt],
              ih (exec (.load rX rX) (exec (.bin .add rX rX rONE) d))
                (by simp [exec, hd1]) ?_⟩
            simpa [exec, RAMBinOp.eval, hd1, NavIn] using hnv.2
  exact hgo π (exec (.copy rX rR) c) (by simp [exec, h1]) (by simpa [exec] using hnav)

/-! ### 2.1 Writer leaves (`putBit`, `wrConst`, `wrConstSeq`, `wrFix`, `wrNat`, `wrBlob`) -/

/-- `putBit rb rk e` meets `DetBT`, touching `< rb + e + wordsFor w (rk + 1)`. -/
theorem putBit_detBT (rb rk : Fin numRegs) (e : Bool) (hr : PBRegs rb rk) (o : Nat)
    (hb : BlockAt p o (putBit rb rk e o)) :
    ∃ g, DetBT (spec := spec) w M p o (putBit rb rk e o).length
      (fun c => ∃ acc b, PBPre w rb rk e acc b c) g
      (fun c c' => ∀ acc b, PBPre w rb rk e acc b c → PBPost w rb rk e acc b c c')
      ((if e then 1 else 0) + 11)
      (fun c => c.data.regs rb + (if e then 1 else 0) + wordsFor w (c.data.regs rk + 1)) := by
  have hb' : BlockAt p o (preL rb rk e ++ (iteC (.eq rX rZ) (o + (preL rb rk e).length)
      (fun _ => []) (fun _ => [.store rD rZ]) ++ tailL rk)) := by rw [← putBit_eq]; exact hb
  obtain ⟨hbr, hj, _, hTb⟩ := iteC_parts hb'.right.left
  have hilen : (iteC (.eq rX rZ) (o + (preL rb rk e).length) (fun _ => [])
      (fun _ => [.store rD rZ])).length = 0 + 2 + 1 := by simp [iteC]
  have htail := hb'.right.right; rw [hilen, Nat.add_assoc] at htail
  have hlen : (preL rb rk e).length + ((0 + 2 + 1) + (tailL rk).length) = (putBit rb rk e o).length := by
    rw [putBit_eq]; simp only [List.length_append, hilen]
  refine detBT_point _ _ _ (fun c0 _ ⟨acc, b, h⟩ => ?_)
  set B₀ := c0.data.regs rb + (if e then 1 else 0) + wordsFor w (c0.data.regs rk + 1)
  set d₀ := c0.data.regs rb + (if e then 1 else 0) + acc.length / w
  have hDlt : d₀ < B₀ := by simp only [d₀, B₀, h.len, wordsFor_succ h.wpos]; omega
  have hPreNM : allNoMem (preL rb rk e) = true := by cases e <;> rfl
  have hP := detBT_straight (spec := spec) (w := w) (M := M) (p := p) (preL rb rk e) o hb'.left
    (fun c => c = c0) (fun _ => B₀)
    (fun c hc => hc ▸ preL_safe rb rk e hr c0 h.one (fits_mono h.fit (by rw [h.len]; omega)))
    (fun _ _ _ => instrsTouchedBelow_of_noMem B₀ _ hPreNM _)
  have hpr := preL_regs rb rk e hr c0 h.one
  have hpm := preL_mem rb rk e c0
  have hD1 : (execs (preL rb rk e) c0).data.regs rD = d₀ := by
    rw [hpr]; simp [h.len, h.wr, d₀]
  have hX1 : (execs (preL rb rk e) c0).data.regs rX = acc.length % w := by
    rw [hpr]; simp [h.len, h.wr]
  have hpo : ∀ i, i ≠ rD → i ≠ rX → (execs (preL rb rk e) c0).data.regs i = c0.data.regs i := by
    intro i hi1 hi2; rw [hpr]; simp [hi1, hi2]
  have hI : ∃ gI, DetBT (spec := spec) w M p (o + (preL rb rk e).length) (0 + 2 + 1)
      (fun c => c = execs (preL rb rk e) c0) gI
      (fun _ c' => c'.data.regs rD = d₀ ∧ c'.data.regs rX = acc.length % w ∧
        c'.data.regs rT = (if b then 1 else 0) ∧ c'.data.regs rONE = 1 ∧
        c'.data.regs rk = acc.length ∧
        c'.data.mem = (if acc.length % w = 0 then Function.update c0.data.mem d₀ 0 else c0.data.mem) ∧
        ∀ i, i ≠ rD → i ≠ rX → c'.data.regs i = c0.data.regs i) 3 (fun _ => B₀) := by
    by_cases hmod : acc.length % w = 0
    · have hS := detBT_straight (spec := spec) (w := w) (M := M) (p := p) [.store rD rZ] _ hTb
        (fun c => c.data.regs rD = d₀ ∧ c.data.regs rZ = 0 ∧
          c.data.regs rX = acc.length % w ∧ c.data.regs rT = (if b then 1 else 0) ∧
          c.data.regs rONE = 1 ∧ c.data.regs rk = acc.length ∧ c.data.mem = c0.data.mem ∧
          ∀ i, i ≠ rD → i ≠ rX → c.data.regs i = c0.data.regs i) (fun _ => B₀)
        (fun _ _ => by simp [SafeAll, Safe])
        (fun _ _ hc => by simp [InstrsTouchedBelow, InstrTouchedBelow, hc.1, hDlt])
      refine ⟨_, (detBT_ite_true (.eq rX rZ) hbr hj hS
        (fun c _ hc => by subst hc; simp [condHolds, hX1, hpo rZ (by decide) (by decide), h.zero, hmod])
        (fun c _ hc => by
          subst hc
          exact ⟨hD1, (hpo rZ (by decide) (by decide)).trans h.zero, hX1,
            (hpo rT (by decide) (by decide)).trans h.bit,
            (hpo rONE (by decide) (by decide)).trans h.one,
            (hpo rk hr.k_D hr.k_X).trans h.len, hpm, hpo⟩)
        (fun _ _ _ => le_rfl)).mono (fun _ h => h) (fun c _ hc _ => by
          subst hc
          refine ⟨by simp [exec, hD1], by simp [exec, hX1],
            by simp [exec, (hpo rT (by decide) (by decide)).trans h.bit],
            by simp [exec, (hpo rONE (by decide) (by decide)).trans h.one],
            by simp [exec, (hpo rk hr.k_D hr.k_X).trans h.len],
            by simp [exec, hpm, hD1, (hpo rZ (by decide) (by decide)).trans h.zero, hmod],
            fun i hi1 hi2 => by simp [exec, hpo i hi1 hi2]⟩)
        (fun _ _ _ => le_rfl) le_rfl⟩
    · have hE := detBT_straight (spec := spec) (w := w) (M := M) (p := p) [] (o + (preL rb rk e).length + 1)
        (fun _ hi => by simp at hi) (fun c => c.data = (execs (preL rb rk e) c0).data) (fun _ => B₀)
        (fun _ _ => trivial) (fun _ _ _ => trivial)
      refine ⟨_, (detBT_ite_false (.eq rX rZ) hbr hj hE
        (fun c _ hc => by subst hc; simp [condHolds, hX1, hpo rZ (by decide) (by decide), h.zero, hmod])
        (fun c _ hc => by subst hc; rfl) (fun _ _ _ => le_rfl)).mono (fun _ h => h)
        (fun c _ hc _ => by
          subst hc
          refine ⟨by simpa using hD1, by simpa using hX1,
            by simpa using (hpo rT (by decide) (by decide)).trans h.bit,
            by simpa using (hpo rONE (by decide) (by decide)).trans h.one,
            by simpa using (hpo rk hr.k_D hr.k_X).trans h.len,
            by simp [hpm, hmod], fun i hi1 hi2 => by simpa using hpo i hi1 hi2⟩)
        (fun _ _ _ => le_rfl) (by decide)⟩
  obtain ⟨gI, hI⟩ := hI
  have hT := detBT_straight (spec := spec) (w := w) (M := M) (p := p) (tailL rk) _ htail
    (fun c => c.data.regs rD = d₀ ∧ c.data.regs rX = acc.length % w ∧
      c.data.regs rT = (if b then 1 else 0) ∧ c.data.regs rONE = 1 ∧
      c.data.regs rk = acc.length ∧
      c.data.mem = (if acc.length % w = 0 then Function.update c0.data.mem d₀ 0 else c0.data.mem) ∧
      ∀ i, i ≠ rD → i ≠ rX → c.data.regs i = c0.data.regs i) (fun _ => B₀)
    (fun c hc => by
      have hfit := h.fit
      have hsh : Fits w ((if b then 1 else 0) <<< (acc.length % w)) := by
        cases b
        · simp [Fits]
        · simp only [ite_true, Nat.shiftLeft_eq, Nat.one_mul, Fits]
          exact Nat.pow_lt_pow_right (by omega) (Nat.mod_lt _ h.wpos)
      have hcur : c.data.mem d₀ < 2 ^ w := by
        rw [hc.2.2.2.2.2.1]; split_ifs with hm
        · rw [Function.update_self]; exact Nat.two_pow_pos w
        · have hj : acc.length / w < (packBits w acc).length := by
            rw [packBits_length h.wpos]
            exact Computational.Proofs.WordRAM.Native.BitsWrAux.wordsFor_of_mod_ne h.wpos _ hm
          have hw := h.words (acc.length / w) hj
          have hd : d₀ = c0.data.regs rb + (if e then 1 else 0) + acc.length / w := rfl
          rw [hd, hw, Computational.Proofs.WordRAM.Native.BitsWrAux.packBits_getElem acc _ hj]
          exact lt_of_lt_of_le (Computational.Proofs.MainSecurity.BitCodecProofs.bitsToNat_lt_two_pow _)
            (Nat.pow_le_pow_right (by omega) (by simp))
      have hor : Fits w (c.data.mem d₀ ||| ((if b then 1 else 0) <<< (acc.length % w))) :=
        Nat.or_lt_two_pow hcur hsh
      have hrk1 : Fits w (acc.length + 1) := fits_mono hfit (by omega)
      exact tailL_safe rk hr.k_X hr.k_T c (by rw [hc.2.2.1, hc.2.1]; exact hsh)
        (by rw [hc.1, hc.2.2.1, hc.2.1]; exact hor)
        (by rw [hc.2.2.2.2.1, hc.2.2.2.1]; exact hrk1))
    (fun c _ hc => by
      simp only [tailL, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, Function.update_apply,
        show (rD = rT) = False by decide, show (rD = rX) = False by decide, ite_false, hc.1, hDlt,
        and_self])
  have hIT := detBT_seq hI hT (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  have hAll := (detBT_seq hP hIT (fun c _ hc _ => hc ▸ rfl)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)).len_eq hlen
  obtain ⟨g0, h0⟩ := putBit_det (spec := spec) (w := w) (M := M) (p := p) rb rk e hr o hb
  have hTch := hAll.toBlockTouched
  refine ⟨g0, (h0.mono' (Pre' := fun c => c = c0) (Q' := fun c c' =>
    (∀ acc b, PBPre w rb rk e acc b c → PBPost w rb rk e acc b c c') ∧
      TouchedBelow (c.data.regs rb + (if e then 1 else 0) + wordsFor w (c.data.regs rk + 1)) c c')
    (fun c hc => hc ▸ ⟨acc, b, h⟩) (fun c hpc hc hq => ⟨hq, ?_⟩) le_rfl)⟩
  have hmem : some (g0 c) ∈ support (runIn (spec := spec) w M p o (o + (putBit rb rk e o).length)
      (c.time + ((if e then 1 else 0) + 11)) c) := by
    rw [h0.run c ⟨hpc, hc ▸ ⟨acc, b, h⟩⟩ _ le_rfl]; simp
  exact hc ▸ hTch _ c (g0 c) ⟨hpc, hc⟩ hmem

/-- `wrBit` (`putBit rC lenR false`) under `DetBT`. -/
theorem wrBit_detBT (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (o : Nat)
    (hb : BlockAt p o (putBit rC lenR false o)) :
    ∃ g, DetBT (spec := spec) w M p o (putBit rC lenR false o).length
      (fun c => ∃ m0 r0 acc new k, ∃ b : Bool, WrInv w lenR m0 r0 acc new (k + 1) c ∧
        c.data.regs rT = if b then 1 else 0) g
      (fun c c' => ∀ m0 r0 acc new k b, WrInv w lenR m0 r0 acc new (k + 1) c →
        c.data.regs rT = (if b then 1 else 0) → WrInv w lenR m0 r0 acc (new ++ [b]) k c' ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i) 11
      (fun c => c.data.regs rC + wordsFor w (c.data.regs lenR + 1)) := by
  have hr : PBRegs rC lenR := ⟨by decide, by decide, by decide, lenR_ne h13 (by decide),
    lenR_ne h13 (by decide), lenR_ne h13 (by decide)⟩
  obtain ⟨g0, h0⟩ := wrBit_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 o hb
  obtain ⟨_, hPB⟩ := putBit_detBT (spec := spec) (w := w) (M := M) (p := p) rC lenR false hr o hb
  have hT := hPB.toBlockTouched
  refine ⟨g0, h0.mono' (fun _ h => h) (fun c hpc hc hq => ⟨hq, ?_⟩) le_rfl⟩
  obtain ⟨_, _, acc, new, _, b, hW, hbit⟩ := hc
  have hpb : PBPre w rC lenR false (acc ++ new) b c :=
    ⟨hW.pre.wpos, hW.pre.one, hW.pre.zero, hW.pre.wr, hbit, by simpa using hW.pre.words, hW.pre.len,
      fits_mono hW.pre.fit (by simp only [Bool.false_eq_true, ite_false]; omega)⟩
  have hmem : some (g0 c) ∈ support (runIn (spec := spec) w M p o
      (o + (putBit rC lenR false o).length) (c.time + 11) c) := by
    rw [h0.run c ⟨hpc, ⟨_, _, acc, new, _, b, hW, hbit⟩⟩ _ le_rfl]; simp
  simpa using hT _ c (g0 c) ⟨hpc, ⟨acc ++ new, b, hpb⟩⟩ hmem

/-- `wrConst lenR b` under `DetBT`, also preserving `rN`. -/
private theorem wrConst_detBT_keepN (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (b : Bool) (o : Nat)
    (hb : BlockAt p o (wrConst lenR b o)) :
    ∃ g, DetBT (spec := spec) w M p o 12 (fun c => ∃ acc, WrPre w lenR acc 1 c) g
      (fun c c' => (∀ acc, WrPre w lenR acc 1 c → WrPost w lenR acc [b] c c') ∧
        c'.data.regs rN = c.data.regs rN) 16
      (fun c => c.data.regs rC + wordsFor w (c.data.regs lenR + 1)) := by
  obtain ⟨hb1, hb2⟩ := blockAt_app (b₁ := [RAMInstr.copy rT (if b then rONE else rZ)]) hb rfl
  rw [List.length_singleton] at hb2
  have h1 := detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.copy rT (if b then rONE else rZ)] o hb1 (fun c => ∃ acc, WrPre w lenR acc 1 c)
    (fun c => c.data.regs rC + wordsFor w (c.data.regs lenR + 1))
    (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ => ⟨trivial, trivial⟩)
  obtain ⟨g2, h2⟩ := wrBit_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 (o + 1) hb2
  have h2' := h2.len_eq (l' := 11) (by simp [putBit_length])
  have h12 := (detBT_seq h1 h2'
    (fun c _ ⟨acc, hpre⟩ _ =>
      ⟨c.data.mem, c.data.regs, acc, [], 0, b,
        (wrInv_init hpre).set h13 rT (Or.inr (Or.inl rfl)) _ rfl,
        by cases b <;> simp [exec, hpre.one, hpre.zero]⟩)
    (fun _ _ _ => le_rfl)
    (fun c _ _ _ => by simp [exec, show rC ≠ rT by decide, lenR_ne h13 (by decide : rT.val < 13)])).len_eq
    (l' := 12) (by simp)
  refine ⟨_, h12.mono (fun _ h => h) (fun c _ ⟨acc0, hpre0⟩ ⟨_, hq2⟩ => ?_) (fun _ _ _ => le_rfl)
    (by simp)⟩
  have hmk : ∀ acc, WrPre w lenR acc 1 c →
      WrInv w lenR c.data.mem c.data.regs acc [] 1
        (execs [RAMInstr.copy rT (if b then rONE else rZ)] c) ∧
      (execs [RAMInstr.copy rT (if b then rONE else rZ)] c).data.regs rT = if b then 1 else 0 :=
    fun acc hpre => ⟨(wrInv_init hpre).set h13 rT (Or.inr (Or.inl rfl)) _ rfl,
      by cases b <;> simp [exec, hpre.one, hpre.zero]⟩
  refine ⟨fun acc hpre => wrPost_of_inv (hq2 c.data.mem c.data.regs acc [] 0 b
      (hmk acc hpre).1 (hmk acc hpre).2).1, ?_⟩
  have hN := (hq2 c.data.mem c.data.regs acc0 [] 0 b (hmk acc0 hpre0).1 (hmk acc0 hpre0).2).2
    rN (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
  simpa [exec] using hN

/-- `wrConst lenR b` under `DetBT`. -/
theorem wrConst_detBT (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (b : Bool) (o : Nat)
    (hb : BlockAt p o (wrConst lenR b o)) :
    ∃ g, DetBT (spec := spec) w M p o 12 (fun c => ∃ acc, WrPre w lenR acc 1 c) g
      (fun c c' => ∀ acc, WrPre w lenR acc 1 c → WrPost w lenR acc [b] c c') 16
      (fun c => c.data.regs rC + wordsFor w (c.data.regs lenR + 1)) := by
  obtain ⟨g, hg⟩ := wrConst_detBT_keepN (spec := spec) (w := w) (M := M) (p := p) lenR h13 b o hb
  exact ⟨g, hg.mono (fun _ h => h) (fun _ _ _ hq => hq.1) (fun _ _ _ => le_rfl) le_rfl⟩

/-- `wrConstSeq lenR bs` under `DetBT`. -/
theorem wrConstSeq_detBT (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) :
    ∀ (bs acc : List Bool) (o : Nat), BlockAt p o (wrConstSeq lenR bs o) →
      ∃ g, DetBT (spec := spec) w M p o (12 * bs.length) (WrPre w lenR acc bs.length) g
        (WrPost w lenR acc bs) (16 * bs.length)
        (fun c => c.data.regs rC + wordsFor w (acc.length + bs.length))
  | [], acc, o, _ => by
      have h0 := detBT_straight (spec := spec) (w := w) (M := M) (p := p) [] o
        (fun _ hi => by simp at hi) (WrPre w lenR acc 0)
        (fun c => c.data.regs rC + wordsFor w (acc.length + 0))
        (fun _ _ => trivial) (fun _ _ _ => trivial)
      exact ⟨_, (h0.mono (fun _ h => h) (fun c _ hc _ => wrPost_nil c hc)
        (fun _ _ _ => le_rfl) (by simp)).len_eq (by simp)⟩
  | b :: bs, acc, o, hc => by
      obtain ⟨hb1, hb2⟩ := blockAt_app hc (wrConst_length lenR b o)
      obtain ⟨g1, h1⟩ := wrConst_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 b o hb1
      have h1' := h1.mono (Pre' := WrPre w lenR acc (b :: bs).length)
        (Q' := WrPost w lenR acc [b])
        (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (b :: bs).length))
        (fun _ hc' => ⟨acc, wrPre_mono hc' (by simp)⟩)
        (fun _ _ hc' hq => hq acc (wrPre_mono hc' (by simp)))
        (fun c _ hc' => by
          rw [hc'.len]
          exact Nat.add_le_add_left (wordsFor_mono (by simp)) _) le_rfl
      obtain ⟨g2, h2⟩ := wrConstSeq_detBT lenR h13 bs (acc ++ [b]) (o + 12) hb2
      have h12 := detBT_seq h1' h2
        (fun _ _ hc' hq1 => wrPre_after_post h13
          (wrPre_mono hc' (by simp; omega) : WrPre w lenR acc ([b].length + bs.length) _) hq1)
        (fun _ _ _ => le_rfl)
        (fun c _ _ hq1 => by
          rw [hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (lenR_ne h13 (by decide)).symm]
          exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)
      refine ⟨_, (h12.mono (fun _ h => h) (fun _ _ hc' ⟨hq1, hq2⟩ => by
        simpa using wrPost_trans h13 hc'.wpos hq1 hq2) (fun _ _ _ => le_rfl)
        (by simp [List.length_cons]; omega)).len_eq (by simp [List.length_cons]; omega)⟩

/-- Helper: `rT := rN &&& 1 ; putBit rC lenR false` under `DetBT`. -/
private theorem wrLow_detBT (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (q : Nat)
    (hb : BlockAt p q (RAMInstr.bin .and rT rN rONE :: putBit rC lenR false (q + 1))) :
    ∃ g, DetBT (spec := spec) w M p q
      (RAMInstr.bin .and rT rN rONE :: putBit rC lenR false (q + 1)).length
      (fun c => ∃ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1) c) g
      (fun c c' => ∀ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1) c →
        WrInv w lenR m0 r0 acc (new ++ [decide (c.data.regs rN % 2 = 1)]) k c' ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i) 12
      (fun c => c.data.regs rC + wordsFor w (c.data.regs lenR + 1)) := by
  obtain ⟨hb1, hb2⟩ := blockAt_app (b₁ := [RAMInstr.bin .and rT rN rONE]) hb rfl
  rw [List.length_singleton] at hb2
  have h1 := detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.bin .and rT rN rONE] q hb1
    (fun c => ∃ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1) c)
    (fun c => c.data.regs rC + wordsFor w (c.data.regs lenR + 1))
    (fun c ⟨_, _, _, _, _, hW⟩ => by
      simp only [SafeAll, Safe, RAMBinOp.eval, hW.pre.one, and_true]
      exact fits_mono (fits_one hW.pre.wpos) Nat.and_le_right)
    (fun _ _ _ => ⟨trivial, trivial⟩)
  obtain ⟨g2, h2⟩ := wrBit_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 (q + 1) hb2
  have h12 := detBT_seq h1 h2
    (fun c _ ⟨m0, r0, acc, new, k, hW⟩ _ =>
      ⟨m0, r0, acc, new, k, decide (c.data.regs rN % 2 = 1),
        hW.set h13 rT (Or.inr (Or.inl rfl)) _ rfl,
        by rcases Nat.mod_two_eq_zero_or_one (c.data.regs rN) with h2 | h2 <;>
            simp [exec, RAMBinOp.eval, hW.pre.one, h2]⟩)
    (fun _ _ _ => le_rfl)
    (fun c _ _ _ => by simp [exec, show rC ≠ rT by decide, lenR_ne h13 (by decide : rT.val < 13)])
  refine ⟨_, (h12.mono (fun _ h => h) (fun c _ _ ⟨_, hq2⟩ m0 r0 acc new k hW => ?_)
    (fun _ _ _ => le_rfl) le_rfl).len_eq (by simp; omega)⟩
  have hset := hq2 m0 r0 acc new k (decide (c.data.regs rN % 2 = 1))
    (hW.set h13 rT (Or.inr (Or.inl rfl)) _ rfl)
    (by rcases Nat.mod_two_eq_zero_or_one (c.data.regs rN) with h2 | h2 <;>
          simp [exec, RAMBinOp.eval, hW.pre.one, h2])
  exact ⟨hset.1, fun i i1 i2 i3 i4 => by rw [hset.2 i i1 i2 i3 i4]; simp [exec, i3]⟩

/-- **`wrFix lenR k` under `DetBT`**: writes `fixBits k n` and touches strictly
`< rC + wordsFor w (acc.length + k)`. -/
theorem wrFix_detBT (lenR : Fin numRegs) (k n : Nat) (acc : List Bool) (o : Nat)
    (h13 : 13 ≤ lenR.val) (hkw : k ≤ w) (hn : n < 2 ^ k) (hb : BlockAt p o (wrFix lenR k o)) :
    ∃ g, DetBT (spec := spec) w M p o 17
      (fun c => WrPre w lenR acc k c ∧ c.data.regs rN = n) g
      (WrPost w lenR acc (fixBits k n)) (24 * k + 8)
      (fun c => c.data.regs rC + wordsFor w (acc.length + k)) := by
  have hb' : BlockAt p o ([RAMInstr.const rI k] ++ loopC (.eq rI rZ) (o + 1) (fixBody lenR)) := hb
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hb'.right
  refine detBT_point _ _ _ (fun c0 _ ⟨hpre, hN0⟩ => ?_)
  set B₀ := c0.data.regs rC + wordsFor w (acc.length + k)
  have hA := detBT_straight (spec := spec) (w := w) (M := M) (p := p) [RAMInstr.const rI k] o hb'.left
    (fun c => c = c0) (fun _ => B₀)
    (fun c hc => hc ▸ by simp [SafeAll, Safe, fits_of_le_w hkw])
    (fun _ _ _ => ⟨trivial, trivial⟩)
  obtain ⟨_, hWL⟩ := wrLow_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 (o + 1 + 1)
    hbody.left
  have hTail := detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.bin .shiftRight rN rN rONE, .bin .sub rI rI rONE] _ hbody.right
    (fun c => SafeAll w [RAMInstr.bin .shiftRight rN rN rONE, .bin .sub rI rI rONE] c)
    (fun _ => B₀) (fun _ h => h) (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
  obtain ⟨gB0, hB0⟩ := fixBody_det (spec := spec) (w := w) (M := M) (p := p) lenR h13
    c0.data.mem c0.data.regs acc k n (o + 1 + 1) hbody
  have hB : ∀ j, DetBT (spec := spec) w M p (o + 1 + 1) (fixBody lenR (o + 1 + 1)).length
      (FixInv w lenR c0.data.mem c0.data.regs acc k n (j + 1)) gB0
      (fun _ c' => FixInv w lenR c0.data.mem c0.data.regs acc k n j c') 14 (fun _ => B₀) := by
    intro j
    have hBT1 : ∃ g1, DetBT (spec := spec) w M p (o + 1 + 1) (fixBody lenR (o + 1 + 1)).length
        (FixInv w lenR c0.data.mem c0.data.regs acc k n (j + 1)) g1 (fun _ _ => True) 14
        (fun _ => B₀) := by
      have hWL' := hWL.mono (Pre' := FixInv w lenR c0.data.mem c0.data.regs acc k n (j + 1))
        (Q' := fun c c' => ∀ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1) c →
          WrInv w lenR m0 r0 acc (new ++ [decide (c.data.regs rN % 2 = 1)]) k c' ∧
          ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i)
        (B' := fun _ => B₀)
        (fun _ ⟨pre, _, _, _, _, _, hW⟩ => ⟨c0.data.mem, c0.data.regs, acc, pre, j, hW⟩)
        (fun _ _ _ hq => hq)
        (fun c _ ⟨pre, hf, _, _, _, _, hW⟩ => by
          have hpl : pre.length + (j + 1) = k := by
            have := congrArg List.length hf; simp [fixBits_length] at this; omega
          rw [hW.frame rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (lenR_ne h13 (by decide)).symm, hW.pre.len, List.length_append]
          exact Nat.add_le_add_left (wordsFor_mono (by omega)) _) le_rfl
      have h12 := detBT_seq hWL' hTail
        (fun c _ ⟨pre, _, hlt, hI, hjk, hkw', hW⟩ hq => by
          have hq' := hq c0.data.mem c0.data.regs acc pre j hW
          have hN := hq'.2 rN (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
          have hI' := hq'.2 rI (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
          have hp1 : 2 ^ (j + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
          have hjw : j < 2 ^ w := lt_of_lt_of_le Nat.lt_two_pow_self
            (Nat.pow_le_pow_right (by omega) (by omega : j ≤ w))
          simp only [SafeAll, Safe, exec, RAMBinOp.eval, Fits, set_regs, Function.update_apply,
            show (rI = rN) = False by decide, show (rONE = rN) = False by decide, ite_false,
            hN, hI', hq'.1.pre.one, hI, and_true, Nat.shiftRight_one]
          exact ⟨lt_of_le_of_lt (Nat.div_le_self _ 2) (by omega), by omega⟩)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      exact ⟨_, (h12.mono (fun _ h => h) (fun _ _ _ _ => trivial) (fun _ _ _ => le_rfl)
        (by decide)).len_eq (by simp [fixBody, putBit_length])⟩
    obtain ⟨_, hBT1⟩ := hBT1
    have hT := hBT1.toBlockTouched
    refine (hB0 j).mono' (fun _ h => h) (fun c hpc hc hq => ⟨hq, ?_⟩) le_rfl
    have hmem : some (gB0 c) ∈ support (runIn (spec := spec) w M p (o + 1 + 1)
        (o + 1 + 1 + (fixBody lenR (o + 1 + 1)).length) (c.time + 14) c) := by
      rw [(hB0 j).run c ⟨hpc, hc⟩ _ le_rfl]; simp
    exact hT _ c (gB0 c) ⟨hpc, hc⟩ hmem
  obtain ⟨_, hL⟩ := detBT_loop (spec := spec) (w := w) (M := M) (p := p) (.eq rI rZ)
    (FixInv w lenR c0.data.mem c0.data.regs acc k n) hbr hj
    (fun _ _ _ ⟨pre, h1, h2, h3, h4, h5, h6⟩ =>
      ⟨pre, h1, h2, h3, h4, h5, h6.congr h13 rfl (fun _ _ _ _ _ _ _ => rfl)⟩)
    (fun _ _ ⟨_, _, _, hI, _, _, hW⟩ => by simp [condHolds, hI, hW.pre.zero])
    (fun _ _ _ ⟨_, _, _, hI, _, _, hW⟩ => by simp [condHolds, hI, hW.pre.zero]) hB k
  have hAL := (detBT_seq hA hL
    (fun c _ hc _ => by
      subst hc
      exact ⟨[], by simp [exec, hN0], by simp [exec, hN0, hn], by simp [exec], le_rfl, hkw,
        (wrInv_init hpre).set h13 rI (Or.inr (Or.inr (Or.inl rfl))) _ rfl⟩)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)).len_eq (l' := 17)
      (by simp [fixBody, putBit_length])
  refine ⟨_, hAL.mono (fun _ h => h) (fun c _ hc ⟨_, ⟨pre, hf, _, _, _, _, hW⟩⟩ => ?_)
    (fun c _ hc => hc ▸ le_rfl) (by simp; omega)⟩
  subst hc
  have hpre' : pre = fixBits k n := by simpa [fixBits] using hf.symm
  exact wrPost_of_inv (hW.new_eq hpre')

/-- **`wrNat lenR` under `DetBT`**: writes `BitCodec.encode n` and touches strictly
`< rC + wordsFor w (acc.length + (BitCodec.encode n).length)`. -/
theorem wrNat_detBT (lenR : Fin numRegs) (n : Nat) (acc : List Bool) (o : Nat)
    (h13 : 13 ≤ lenR.val) (hn : Fits w n) (hb : BlockAt p o (wrNat lenR o)) :
    ∃ g, DetBT (spec := spec) w M p o 51
      (fun c => WrPre w lenR acc (BitCodec.encode n).length c ∧ c.data.regs rN = n) g
      (WrPost w lenR acc (BitCodec.encode n)) (32 * (BitCodec.encode n).length + 40)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (BitCodec.encode n).length)) := by
  have hbl : (natBody lenR (o + 1)).length = 25 := by simp [natBody, wrConst_length, putBit_length]
  have hnb_eq : (fun o' => wrConst lenR true o' ++ RAMInstr.bin .and rT rN rONE ::
      putBit rC lenR false (o' + 13) ++ [RAMInstr.bin .shiftRight rN rN rONE]) =
      natBody lenR := by
    funext o'; simp [natBody, List.append_assoc]
  have hb' : BlockAt p o (loopC (.eq rN rZ) o (natBody lenR) ++
      (wrConst lenR false (o + 27) ++ wrConst lenR false (o + 39))) := by
    dsimp only [wrNat] at hb; rw [hnb_eq] at hb
    simpa [wrConst_length, putBit_length, hbl, Nat.add_assoc] using hb
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hb'.left
  have hf1 : BlockAt p (o + 27) (wrConst lenR false (o + 27)) := by
    have := hb'.right.left; simpa [loopC, hbl] using this
  have hf2 : BlockAt p (o + 39) (wrConst lenR false (o + 39)) := by
    have := hb'.right.right; simpa [loopC, hbl, wrConst_length] using this
  refine detBT_point _ _ _ (fun c0 _ ⟨hpre, hN0⟩ => ?_)
  set B₀ := c0.data.regs rC + wordsFor w (acc.length + (BitCodec.encode n).length)
  obtain ⟨_, hC1⟩ := wrConst_detBT_keepN (spec := spec) (w := w) (M := M) (p := p) lenR h13 true (o + 1)
    hbody.left.left
  obtain ⟨_, hWL⟩ := wrLow_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 (o + 1 + 12)
    (by simpa [wrConst_length] using hbody.left.right)
  have hSh := detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.bin .shiftRight rN rN rONE] (o + 1 + 24)
    (by simpa [wrConst_length, putBit_length] using hbody.right)
    (fun c => SafeAll w [RAMInstr.bin .shiftRight rN rN rONE] c) (fun _ => B₀)
    (fun _ h => h) (fun _ _ _ => ⟨trivial, trivial⟩)
  obtain ⟨gB0, hB0⟩ := natBody_det (spec := spec) (w := w) (M := M) (p := p) lenR h13
    c0.data.mem c0.data.regs acc n (o + 1) hbody
  have hB : ∀ j, DetBT (spec := spec) w M p (o + 1) (natBody lenR (o + 1)).length
      (NatInv w lenR c0.data.mem c0.data.regs acc n (j + 1)) gB0
      (fun _ c' => NatInv w lenR c0.data.mem c0.data.regs acc n j c') 25 (fun _ => B₀) := by
    intro j
    have hTB : ∃ g1, DetBT (spec := spec) w M p (o + 1) 25
        (NatInv w lenR c0.data.mem c0.data.regs acc n (j + 1)) g1 (fun _ _ => True) 29
        (fun _ => B₀) := by
      have hC1' := hC1.mono (Pre' := NatInv w lenR c0.data.mem c0.data.regs acc n (j + 1))
        (Q' := fun c c' => ∀ m0 r0 acc' new k, WrInv w lenR m0 r0 acc' new (k + 2) c →
          WrInv w lenR m0 r0 acc' (new ++ [true]) (k + 1) c' ∧
          c'.data.regs rN = c.data.regs rN)
        (B' := fun _ => B₀)
        (fun _ ⟨pre, _, _, _, _, hW⟩ => ⟨acc ++ (pre.flatMap fun b => [true, b]),
          wrPre_mono hW.pre (by omega)⟩)
        (fun c _ _ ⟨hq, hN⟩ m0 r0 acc' new k hW => by
          have hp := hq (acc' ++ new) (wrPre_mono hW.pre (by omega))
          have hpre1 := wrPre_after_post h13
            (wrPre_mono hW.pre (by simp; omega) :
              WrPre w lenR (acc' ++ new) ([true].length + (k + 1)) c) hp
          refine ⟨⟨by simpa [List.append_assoc] using hpre1, ?_, ?_⟩, hN⟩
          · rw [hp.2.1, hW.mem, hW.frame rC (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (lenR_ne h13 (by decide)).symm, List.append_assoc]
            exact writeWords_writeWords_le _ _ (packBits_length_mono hW.pre.wpos (by simp))
          · intro i i1 i2 i3 i4 i5 i6 i7
            rw [hp.2.2 i i1 i2 i3 i4 i5 i6 i7, hW.frame i i1 i2 i3 i4 i5 i6 i7])
        (fun c _ ⟨pre, hnb, hlj, _, _, hW⟩ => by
          have hpl : (pre.flatMap fun b => [true, b]).length + 2 * (j + 1) + 2 =
              (BitCodec.encode n).length := by
            rw [encodeNat_length, hnb, List.length_append, hlj]
            have hf : (pre.flatMap fun b => [true, b]).length = 2 * pre.length := by
              induction pre with | nil => rfl | cons _ tl ih => simp; omega
            omega
          rw [hW.frame rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (lenR_ne h13 (by decide)).symm, hW.pre.len, List.length_append]
          exact Nat.add_le_add_left (wordsFor_mono (by omega)) _) le_rfl
      have hWL' := hWL.len_eq (l' := 12) (by simp [putBit_length])
      have h12 := detBT_seq hC1' hWL'
        (fun c _ ⟨pre, _, _, _, _, hW⟩ hq => by
          have h1 := (hq c0.data.mem c0.data.regs acc (pre.flatMap fun b => [true, b]) (2 * j + 2)
            (hW.mono (by omega))).1
          exact ⟨c0.data.mem, c0.data.regs, acc, (pre.flatMap fun b => [true, b]) ++ [true], 2 * j + 2,
            h1⟩)
        (fun _ _ _ => le_rfl)
        (fun c _ ⟨pre, hnb, hlj, _, _, hW⟩ hq => by
          have h1 := (hq c0.data.mem c0.data.regs acc (pre.flatMap fun b => [true, b]) (2 * j + 2)
            (hW.mono (by omega))).1
          have hpl : (pre.flatMap fun b => [true, b]).length + 2 * (j + 1) + 2 =
              (BitCodec.encode n).length := by
            rw [encodeNat_length, hnb, List.length_append, hlj]
            have hf : (pre.flatMap fun b => [true, b]).length = 2 * pre.length := by
              induction pre with | nil => rfl | cons _ tl ih => simp; omega
            omega
          rw [h1.frame rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (lenR_ne h13 (by decide)).symm, h1.pre.len, List.length_append, List.length_append]
          simp only [List.length_singleton]
          exact Nat.add_le_add_left (wordsFor_mono (by omega)) _)
      have h123 := detBT_seq h12 hSh
        (fun c _ ⟨pre, _, _, hle, hfn, hW⟩ ⟨hq1, hq2⟩ => by
          have h1 := hq1 c0.data.mem c0.data.regs acc (pre.flatMap fun b => [true, b]) (2 * j + 2)
            (hW.mono (by omega))
          have h2 := hq2 c0.data.mem c0.data.regs acc ((pre.flatMap fun b => [true, b]) ++ [true])
            (2 * j + 2) h1.1
          have hN := (h2.2 rN (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans h1.2
          simp only [SafeAll, Safe, RAMBinOp.eval, h2.1.pre.one, hN, Nat.shiftRight_one, and_true]
          exact fits_mono hfn (le_trans (Nat.div_le_self _ 2) hle))
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      exact ⟨_, (h123.mono (fun _ h => h) (fun _ _ _ _ => trivial) (fun _ _ _ => le_rfl) le_rfl).len_eq
        (l' := 25) (by decide)⟩
    obtain ⟨_, hTB⟩ := hTB
    have hT := hTB.toBlockTouched
    refine (hB0 j).mono' (fun _ h => h) (fun c hpc hc hq => ⟨hq, ?_⟩) le_rfl
    have hmem : some (gB0 c) ∈ support (runIn (spec := spec) w M p (o + 1)
        (o + 1 + (natBody lenR (o + 1)).length) (c.time + 25) c) := by
      rw [(hB0 j).run c ⟨hpc, hc⟩ _ le_rfl]; simp
    exact hT _ c (gB0 c) ⟨hpc, hc⟩ (by rw [hbl] at hmem; exact hmem)
  obtain ⟨_, hL⟩ := detBT_loop (spec := spec) (w := w) (M := M) (p := p) (.eq rN rZ)
    (NatInv w lenR c0.data.mem c0.data.regs acc n) hbr hj
    (fun _ _ _ ⟨pre, h1, h2, h3, h4, h5⟩ =>
      ⟨pre, h1, h2, h3, h4, h5.congr h13 rfl (fun _ _ _ _ _ _ _ => rfl)⟩)
    (fun _ _ ⟨_, _, hlj, _, _, hW⟩ => by
      have hz : _ = 0 := (Computational.Proofs.WordRAM.Native.BitsWr.natToBits_eq_nil).1
        (List.eq_nil_of_length_eq_zero hlj)
      simp [condHolds, hz, hW.pre.zero])
    (fun _ c _ ⟨_, _, hlj, _, _, hW⟩ => by
      have hne : c.data.regs rN ≠ 0 := fun h => by rw [h] at hlj; simp [natToBits] at hlj
      simp [condHolds, hne, hW.pre.zero]) hB (natToBits n).length
  obtain ⟨_, hF1⟩ := wrConst_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 false (o + 27) hf1
  obtain ⟨_, hF2⟩ := wrConst_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 false (o + 39) hf2
  have hF1' := hF1.mono (Pre' := NatInv w lenR c0.data.mem c0.data.regs acc n 0)
    (Q' := fun _ c' => WrInv w lenR c0.data.mem c0.data.regs acc
      (((natToBits n).flatMap fun b => [true, b]) ++ [false]) 1 c')
    (B' := fun _ => B₀)
    (fun _ ⟨pre, hnb, hlj, _, _, hW⟩ => ⟨acc ++ (pre.flatMap fun b => [true, b]),
      wrPre_mono hW.pre (by omega)⟩)
    (fun c _ ⟨pre, hnb, hlj, _, _, hW⟩ hq => by
      have he : pre = natToBits n := by
        rw [List.eq_nil_of_length_eq_zero hlj, List.append_nil] at hnb; exact hnb.symm
      subst he
      have hp := hq _ (wrPre_mono hW.pre (by omega))
      have hpre1 := wrPre_after_post h13
        (wrPre_mono hW.pre (by simp) :
          WrPre w lenR (acc ++ ((natToBits n).flatMap fun b => [true, b])) ([false].length + 1) c) hp
      refine ⟨by simpa [List.append_assoc] using hpre1, ?_, ?_⟩
      · rw [hp.2.1, hW.mem, hW.frame rC (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (lenR_ne h13 (by decide)).symm, List.append_assoc]
        exact writeWords_writeWords_le _ _ (packBits_length_mono hW.pre.wpos (by simp))
      · intro i i1 i2 i3 i4 i5 i6 i7
        rw [hp.2.2 i i1 i2 i3 i4 i5 i6 i7, hW.frame i i1 i2 i3 i4 i5 i6 i7])
    (fun c _ ⟨pre, hnb, hlj, _, _, hW⟩ => by
      have he : pre = natToBits n := by
        rw [List.eq_nil_of_length_eq_zero hlj, List.append_nil] at hnb; exact hnb.symm
      subst he
      rw [hW.frame rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (lenR_ne h13 (by decide)).symm, hW.pre.len, List.length_append]
      exact Nat.add_le_add_left (wordsFor_mono (by
        rw [encodeNat_length]
        have hf : ((natToBits n).flatMap fun b => [true, b]).length = 2 * (natToBits n).length := by
          induction natToBits n with | nil => rfl | cons _ tl ih => simp [ih]; omega
        omega)) _) le_rfl
  have hF2' := hF2.mono
    (Pre' := WrInv w lenR c0.data.mem c0.data.regs acc
      (((natToBits n).flatMap fun b => [true, b]) ++ [false]) 1)
    (Q' := fun _ c' => WrPost w lenR acc (BitCodec.encode n) c0 c') (B' := fun _ => B₀)
    (fun _ hW => ⟨_, hW.pre⟩)
    (fun _ _ hW hq => by
      have hp := hq _ hW.pre
      have hpre2 := wrPre_after_post h13
        (show WrPre w lenR (acc ++ (((natToBits n).flatMap fun b => [true, b]) ++ [false]))
          ([false].length + 0) _ from hW.pre) hp
      have hpost := wrPost_of_inv (c := c0) (new := ((natToBits n).flatMap fun b => [true, b]) ++ [false, false])
        (⟨by simpa [List.append_assoc] using hpre2, ?_, ?_⟩ :
          WrInv w lenR c0.data.mem c0.data.regs acc
            (((natToBits n).flatMap fun b => [true, b]) ++ [false, false]) 0 _)
      · exact hpost
      · rw [hp.2.1, hW.mem, hW.frame rC (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (lenR_ne h13 (by decide)).symm, List.append_assoc, List.append_assoc]
        exact writeWords_writeWords_le _ _ (packBits_length_mono hW.pre.wpos (by simp))
      · intro i i1 i2 i3 i4 i5 i6 i7
        rw [hp.2.2 i i1 i2 i3 i4 i5 i6 i7, hW.frame i i1 i2 i3 i4 i5 i6 i7])
    (fun _ _ hW => by
      rw [hW.frame rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (lenR_ne h13 (by decide)).symm, hW.pre.len, List.length_append, List.length_append]
      simp only [List.length_singleton]
      exact Nat.add_le_add_left (wordsFor_mono (by
        rw [encodeNat_length]
        have hf : ((natToBits n).flatMap fun b => [true, b]).length = 2 * (natToBits n).length := by
          induction natToBits n with | nil => rfl | cons _ tl ih => simp [ih]; omega
        omega)) _) le_rfl
  have hL' := hL.len_eq (by rw [hbl])
  have hLF1 := detBT_seq hL' hF1' (fun _ _ _ h => h) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  have hAll := (detBT_seq hLF1 hF2' (fun _ _ _ h => h.2) (fun _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)).len_eq (l' := 51) (by decide)
  have hL_time : (natToBits n).length * (25 + 2) + 1 + 16 + 16 ≤
      32 * (BitCodec.encode n).length + 40 := by
    rw [encodeNat_length]; omega
  refine ⟨_, hAll.mono (Pre' := fun c => c = c0)
    (Q' := WrPost w lenR acc (BitCodec.encode n))
    (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (BitCodec.encode n).length))
    (fun c hc => by
      subst hc
      exact ⟨[], by simp [hN0], by simp [hN0], by omega, hn,
        by rw [encodeNat_length] at hpre; simpa using wrInv_init hpre⟩)
    (fun c _ hc ⟨_, hq⟩ => hc ▸ hq) (fun c _ hc => hc ▸ le_rfl) hL_time⟩

/-- **`wrBlob lenR` under `DetBT`**: writes blob payload `bs` and touches strictly
`< rC + wordsFor w (acc.length + bs.length)`. -/
theorem wrBlob_detBT (lenR : Fin numRegs) (hb_base hp x : Nat) (bs acc : List Bool) (o : Nat)
    (h13 : 13 ≤ lenR.val) (hb : BlockAt p o (wrBlob lenR o)) :
    ∃ g, DetBT (spec := spec) w M p o 27
      (fun c => WrPre w lenR acc bs.length c ∧ c.data.regs rN = x ∧
        BlobAt w c.data.mem hb_base hp x bs ∧ hp ≤ c.data.regs rC ∧ Fits w (x + 1 + bs.length)) g
      (WrPost w lenR acc bs) (24 * bs.length + 16)
      (fun c => c.data.regs rC + wordsFor w (acc.length + bs.length)) := by
  have hbb_eq : (fun o' => rdBit rN rSB ++ putBit rC lenR false (o' + 8) ++ blobLen) =
      blobBody lenR := by
    funext o'; simp [blobBody, blobLen, List.append_assoc]
  have hb' : BlockAt p o ([RAMInstr.bin .add rN rN rONE, .const rSB 0, .bin .sub rD rN rONE,
      .load rD rD] ++ loopC (.eq rSB rD) (o + 4) (blobBody lenR)) := by
    dsimp only [wrBlob] at hb; rw [hbb_eq] at hb; simpa [blobLen, List.append_assoc] using hb
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hb'.right
  have hbl : (blobBody lenR (o + 4 + 1)).length = 21 := by
    simp [blobBody, putBit_length, blobLen]
  refine detBT_point _ _ _ (fun c0 _ ⟨hpre, hN0, hBl, hpC, hF⟩ => ?_)
  set B₀ := c0.data.regs rC + wordsFor w (acc.length + bs.length)
  have hxlt : x < B₀ := by have := hBl.2.2.1; omega
  have hA := detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.bin .add rN rN rONE, .const rSB 0, .bin .sub rD rN rONE, .load rD rD] o hb'.left
    (fun c => c = c0) (fun _ => B₀)
    (fun c hc => hc ▸ by
      have h0 : Fits w 0 := Nat.two_pow_pos w
      have hx1 : Fits w (x + 1) := fits_mono hF (by omega)
      have hx0 : Fits w x := fits_mono hF (by omega)
      simp +decide [SafeAll, Safe, exec, RAMBinOp.eval, hN0, hpre.one, h0, hx1, hx0])
    (fun c _ hc => hc ▸ by
      simp +decide [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
        hN0, hpre.one, hxlt])
  obtain ⟨_, hWB⟩ := wrBit_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 (o + 5 + 8)
    (by simpa [blobBody] using hbody.left.right)
  have hR := detBT_straight (spec := spec) (w := w) (M := M) (p := p) (rdBit rN rSB) (o + 5)
    hbody.left.left
    (fun c => SafeAll w (rdBit rN rSB) c ∧ c.data.regs rWR = w ∧
      c.data.regs rN + c.data.regs rSB / w < B₀) (fun _ => B₀)
    (fun _ h => h.1) (fun _ _ h => rdBit_touched_rN h.2.1 h.2.2)
  have hBL := detBT_straight (spec := spec) (w := w) (M := M) (p := p) blobLen (o + 5 + 19)
    (by simpa [blobBody, putBit_length] using hbody.right)
    (fun c => SafeAll w blobLen c ∧ c.data.regs rONE = 1 ∧ c.data.regs rN - 1 < B₀) (fun _ => B₀)
    (fun _ h => h.1)
    (fun _ _ h => by
      simp only [blobLen, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
        Function.update_apply, ite_true, h.2.1, h.2.2, true_and])
  obtain ⟨gB0, hB0⟩ := blobBody_det (spec := spec) (w := w) (M := M) (p := p) lenR h13
    c0.data.mem c0.data.regs acc bs hb_base hp x (o + 5) hbody
  have hB : ∀ j, DetBT (spec := spec) w M p (o + 5) (blobBody lenR (o + 5)).length
      (BlobInv w lenR c0.data.mem c0.data.regs acc bs hb_base hp x (j + 1)) gB0
      (fun _ c' => BlobInv w lenR c0.data.mem c0.data.regs acc bs hb_base hp x j c') 21
      (fun _ => B₀) := by
    intro j
    have hTB : ∃ g1, DetBT (spec := spec) w M p (o + 5) 21
        (BlobInv w lenR c0.data.mem c0.data.regs acc bs hb_base hp x (j + 1)) g1 (fun _ _ => True)
        21 (fun _ => B₀) := by
      have hR' := hR.mono (Pre' := BlobInv w lenR c0.data.mem c0.data.regs acc bs hb_base hp x (j + 1))
        (Q' := fun c c' => c' = execs (rdBit rN rSB) c ∧
          BlobInv w lenR c0.data.mem c0.data.regs acc bs hb_base hp x (j + 1) c)
        (B' := fun _ => B₀)
        (fun c h => by
          have hsafe := (blob_rd h13 h).1
          obtain ⟨hle, hSB, hN, _, hBl', hpC', _, hW⟩ := h
          have hdiv : (bs.length - (j + 1)) / w < wordsFor w bs.length :=
            wordsFor_lt hW.pre.wpos (by omega)
          have hwf := hBl'.2.2.1
          refine ⟨hsafe, hW.pre.wr, ?_⟩
          rw [hN, hSB]; omega)
        (fun _ _ hc _ => ⟨rfl, hc⟩) (fun _ _ _ => le_rfl) le_rfl
      have hWB' := hWB.len_eq (l' := 11) (by simp [putBit_length])
      have h12 := detBT_seq hR' hWB'
        (fun c _ h ⟨_, _⟩ => by
          obtain ⟨_, hW', hT', _, _⟩ := blob_rd h13 h
          exact ⟨c0.data.mem, c0.data.regs, acc, bs.take (bs.length - (j + 1)), j,
            bs.getD (bs.length - (j + 1)) false, hW', hT'⟩)
        (fun _ _ _ => le_rfl)
        (fun c _ h _ => by
          have hle := h.1
          obtain ⟨_, hW', _, _, _⟩ := blob_rd h13 h
          rw [hW'.frame rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (lenR_ne h13 (by decide)).symm, hW'.pre.len, List.length_append, List.length_take]
          exact Nat.add_le_add_left (wordsFor_mono (by omega)) _)
      have h123 := detBT_seq h12 hBL
        (fun c _ h ⟨_, hq2⟩ => by
          obtain ⟨_, hW', hT', _, hN'⟩ := blob_rd h13 h
          have hq := hq2 c0.data.mem c0.data.regs acc (bs.take (bs.length - (j + 1))) j
            (bs.getD (bs.length - (j + 1)) false) hW' hT'
          have hN2 : _ = x + 1 := (hq.2 rN (by decide) (by decide) (by decide)
            (lenR_ne h13 (by decide)).symm).trans hN'
          refine ⟨?_, hq.1.pre.one, by rw [hN2]; omega⟩
          simp only [blobLen, SafeAll, Safe, RAMBinOp.eval, hq.1.pre.one, hN2,
            Nat.add_sub_cancel, and_true]
          exact fits_mono h.2.2.2.2.2.2.1 (by omega))
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      exact ⟨_, (h123.mono (fun _ h => h) (fun _ _ _ _ => trivial) (fun _ _ _ => le_rfl)
        (by decide)).len_eq (l' := 21) (by decide)⟩
    obtain ⟨_, hTB⟩ := hTB
    have hT := hTB.toBlockTouched
    refine (hB0 j).mono' (fun _ h => h) (fun c hpc hc hq => ⟨hq, ?_⟩) le_rfl
    have hmem : some (gB0 c) ∈ support (runIn (spec := spec) w M p (o + 5)
        (o + 5 + (blobBody lenR (o + 5)).length) (c.time + 21) c) := by
      rw [(hB0 j).run c ⟨hpc, hc⟩ _ le_rfl]; simp
    exact hT _ c (gB0 c) ⟨hpc, hc⟩ (by rw [hbl] at hmem; exact hmem)
  obtain ⟨_, hL⟩ := detBT_loop (spec := spec) (w := w) (M := M) (p := p) (.eq rSB rD)
    (BlobInv w lenR c0.data.mem c0.data.regs acc bs hb_base hp x) hbr hj
    (fun _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8.congr h13 rfl (fun _ _ _ _ _ _ _ => rfl)⟩)
    (fun _ _ ⟨_, hSB, _, hD, _, _, _, _⟩ => by simp [condHolds, hSB, hD])
    (fun j _ _ ⟨hle, hSB, _, hD, _, _, _, _⟩ => by
      have hne : bs.length - (j + 1) ≠ bs.length := by omega
      simp [condHolds, hSB, hD, hne]) hB bs.length
  have hAL := (detBT_seq hA (hL.len_eq (l' := 23) (by simpa [List.length_cons] using hbl))
    (fun c _ hc _ => by
      subst hc
      refine ⟨le_rfl, by simp [exec], by simp [exec, RAMBinOp.eval, hN0, hpre.one],
        by simp [exec, RAMBinOp.eval, hN0, hpre.one, hBl.1], hBl, hpC, hF,
        ((wrInv_init hpre).new_eq (by simp)).congr h13 (by simp [exec])
          (fun i _ _ _ h4 h5 h6 => by simp [exec, h4, h5, h6])⟩)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)).len_eq (l' := 27) (by decide)
  refine ⟨_, hAL.mono (fun _ h => h) (fun c _ hc ⟨_, ⟨_, _, _, _, _, _, _, hW⟩⟩ => ?_)
    (fun c _ hc => hc ▸ le_rfl) (by simp; omega)⟩
  subst hc
  exact wrPost_of_inv (hW.new_eq (by simp))

/-! ### 2.2 Reader leaves (`rdFix`, `rdNat`, `rdBase`) -/

/-- **`rdFix k` under `DetBT`**: reads `fixBits k n` and touches strictly
`< rC + (rSB + k) / w + 1`. -/
theorem rdFix_detBT (k n o : Nat) (hk : k ≤ w) (hn : n < 2 ^ k) (hb : BlockAt p o (rdFix k o)) :
    ∃ g, DetBT (spec := spec) w M p o 16 (RdPre w (fixBits k n)) g (RdPost (fixBits k n) n)
      (16 * k + 8) (fun c => c.data.regs rC + (c.data.regs rSB + k) / w + 1) := by
  have hb' : BlockAt p o ([RAMInstr.const rN 0, .const rI 0, .const rD k] ++
      loopC (.eq rI rD) (o + 3) (fun _ =>
        rdBit rC rSB ++ [.bin .shiftLeft rT rT rI, .bin .add rN rN rT, .bin .add rI rI rONE])) := hb
  obtain ⟨hbr, hj, hbody⟩ := Computational.Proofs.WordRAM.Native.BitsRdAux.loopC_parts hb'.right
  obtain ⟨g0, h0⟩ := rdFix_det (spec := spec) (w := w) (M := M) (p := p) k n o hk hn hb
  have h0' : DetB (spec := spec) w M p o 16 (RdPre w (fixBits k n)) g0 (RdPost (fixBits k n) n)
      (16 * k + 8) := rdFix_length k o ▸ h0
  refine detBT_point _ _ _ (fun c0 _ hpre => ?_)
  set B₀ := c0.data.regs rC + (c0.data.regs rSB + k) / w + 1
  have hA := detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.const rN 0, .const rI 0, .const rD k] o hb'.left (fun c => c = c0) (fun _ => B₀)
    (fun c hc => hc ▸ by simp [SafeAll, Safe, Fits]; exact fits_of_le_w hk)
    (fun _ _ _ => ⟨trivial, trivial, trivial, trivial⟩)
  have hB : ∀ j, DetBT (spec := spec) w M p (o + 4) 11
      (Computational.Proofs.WordRAM.Native.BitsRdAux.FixInv k n c0.data (j + 1))
      (execs (rdBit rC rSB ++ [.bin .shiftLeft rT rT rI, .bin .add rN rN rT, .bin .add rI rI rONE]))
      (fun _ c' => Computational.Proofs.WordRAM.Native.BitsRdAux.FixInv k n c0.data j c') 11
      (fun _ => B₀) := by
    intro j
    have hBT := detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      (rdBit rC rSB ++ [.bin .shiftLeft rT rT rI, .bin .add rN rN rT, .bin .add rI rI rONE])
      (o + 4) hbody (Computational.Proofs.WordRAM.Native.BitsRdAux.FixInv k n c0.data (j + 1))
      (fun _ => B₀)
      (fun c ⟨hj', hI, hD, hN, hSB, hM, hR⟩ => by
        have h1 : c.data.regs rONE = 1 :=
          (hR rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hpre.one
        have hw' : c.data.regs rWR = w :=
          (hR rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hpre.wr
        have hC : c.data.regs rC = c0.data.regs rC :=
          hR rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        rw [safeAll_append]
        have hfitR : c.data.regs rC + c.data.regs rSB + 1 < 2 ^ w := by
          have := hpre.fit; rw [fixBits_length] at this; unfold Fits at this; rw [hC, hSB]; omega
        refine ⟨rdBit_safe c hpre.wpos h1 hw' hfitR, ?_⟩
        obtain ⟨_, hT1, _, hR1⟩ := rdBit_data c h1 hw'
        have hbit : (c.data.mem (c.data.regs rC + c.data.regs rSB / w)).testBit
            (c.data.regs rSB % w) = n.testBit (k - (j + 1)) := by
          rw [hM, hC, hSB]
          have := hpre.bits (k - (j + 1)) (by rw [fixBits_length]; omega)
          simpa [fixBits] using this
        have hI1 : (execs (rdBit rC rSB) c).data.regs rI = k - (j + 1) :=
          (hR1 rI (by decide) (by decide) (by decide)).trans hI
        have hN1 : (execs (rdBit rC rSB) c).data.regs rN = n % 2 ^ (k - (j + 1)) :=
          (hR1 rN (by decide) (by decide) (by decide)).trans hN
        have h1' : (execs (rdBit rC rSB) c).data.regs rONE = 1 :=
          (hR1 rONE (by decide) (by decide) (by decide)).trans h1
        have hp2 : 2 ^ (k - (j + 1) + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
        have hsh : Fits w ((if n.testBit (k - (j + 1)) then 1 else 0) <<< (k - (j + 1))) := by
          cases n.testBit (k - (j + 1))
          · simp [Fits]
          · simp only [ite_true, Nat.shiftLeft_eq, Nat.one_mul, Fits]
            exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) (by omega)) hp2
        have hadd : Fits w (n % 2 ^ (k - (j + 1)) +
            ((if n.testBit (k - (j + 1)) then 1 else 0) <<< (k - (j + 1)))) := by
          have hm := Nat.mod_lt n (Nat.two_pow_pos (k - (j + 1)))
          cases n.testBit (k - (j + 1))
          · simp only [Fits]; rw [Nat.pow_succ] at hp2; simp; omega
          · simp only [ite_true, Nat.shiftLeft_eq, Nat.one_mul, Fits]
            rw [Nat.pow_succ] at hp2; omega
        have hiF : Fits w (k - (j + 1) + 1) := fits_of_le_w (by omega)
        simp only [SafeAll, Safe, exec, set_regs, RAMBinOp.eval, Function.update_apply,
          show (rI = rT) = False by decide,
          show (rI = rN) = False by decide, show (rONE = rT) = False by decide,
          show (rONE = rN) = False by decide, show (rN = rT) = False by decide,
          ite_true, ite_false, hT1, hbit, hI1, hN1, h1', hsh, hadd, hiF, and_self])
      (fun c _ ⟨hj', _, _, _, hSB, _, hR⟩ => by
        have hw' : c.data.regs rWR = w :=
          (hR rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hpre.wr
        have hC : c.data.regs rC = c0.data.regs rC :=
          hR rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        rw [instrsTouchedBelow_append]
        have hdiv : c.data.regs rSB / w ≤ (c0.data.regs rSB + k) / w := by
          rw [hSB]; exact Nat.div_le_div_right (by omega)
        exact ⟨rdBit_touched_rC hw' (by rw [hC]; omega), ⟨trivial, trivial, trivial, trivial⟩⟩)
    exact (hBT.mono (fun _ h => h) (fun c _ ⟨hj', hI, hD, hN, hSB, hM, hR⟩ _ => by
      have h1 : c.data.regs rONE = 1 :=
        (hR rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hpre.one
      have hw' : c.data.regs rWR = w :=
        (hR rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hpre.wr
      have hC : c.data.regs rC = c0.data.regs rC :=
        hR rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hM1, hT1, hSB1, hR1⟩ := rdBit_data c h1 hw'
      have hbit : (c.data.mem (c.data.regs rC + c.data.regs rSB / w)).testBit
          (c.data.regs rSB % w) = n.testBit (k - (j + 1)) := by
        rw [hM, hC, hSB]
        have := hpre.bits (k - (j + 1)) (by rw [fixBits_length]; omega)
        simpa [fixBits] using this
      have hk1 : k - j = k - (j + 1) + 1 := by omega
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, fun i i1 i2 i3 i4 i5 i6 => ?_⟩
      · simp [execs_append, exec, RAMBinOp.eval, hR1 rI (by decide) (by decide) (by decide),
          hR1 rONE (by decide) (by decide) (by decide), hI, h1, hk1]
      · simp [execs_append, exec, hR1 rD (by decide) (by decide) (by decide), hD]
      · rw [execs_append]
        simp only [execs, exec, set_regs, RAMBinOp.eval, Function.update_apply,
          show (rI = rT) = False by decide, show (rN = rT) = False by decide,
          ite_true, ite_false, hT1, hbit, hR1 rI (by decide) (by decide) (by decide),
          hR1 rN (by decide) (by decide) (by decide), hI, hN, Nat.shiftLeft_eq]
        rw [hk1, Computational.Proofs.WordRAM.Native.BitsRdAux.mod_two_pow_succ']
        cases n.testBit (k - (j + 1)) <;> simp
      · simp [execs_append, exec, hSB1, hSB, hk1]; omega
      · simp [execs_append, exec, hM1, hM]
      · rw [execs_append]
        simp only [execs, exec, set_regs, Function.update_apply, i3, i5, i2, ite_false]
        rw [hR1 i i1 i2 i6, hR i i1 i2 i3 i4 i5 i6]) (fun _ _ _ => le_rfl) le_rfl).len_eq rfl
  obtain ⟨_, hL⟩ := detBT_loop (spec := spec) (w := w) (M := M) (p := p) (.eq rI rD)
    (Computational.Proofs.WordRAM.Native.BitsRdAux.FixInv k n c0.data) hbr hj
    (fun _ _ _ h => h)
    (fun _ _ ⟨_, hI, hD, _, _, _, _⟩ => by simp [condHolds, hI, hD])
    (fun j _ _ ⟨hj', hI, hD, _, _, _, _⟩ => by
      have hne : k - (j + 1) ≠ k := by omega
      simp [condHolds, hI, hD, hne]) hB k
  have hAL := (detBT_seq hA hL
    (fun c _ hc _ => by
      subst hc
      exact ⟨le_rfl, by simp [exec], by simp [exec], by simp [exec, Nat.mod_one], by simp [exec],
        by simp [exec], fun i _ _ i3 i4 i5 _ => by simp [exec, i3, i4, i5]⟩)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)).len_eq (l' := 16) (by simp)
  have hT := hAL.toBlockTouched
  refine ⟨g0, h0'.mono' (Pre' := fun c => c = c0)
    (Q' := fun c c' => RdPost (fixBits k n) n c c' ∧
      TouchedBelow (c.data.regs rC + (c.data.regs rSB + k) / w + 1) c c')
    (fun c hc => hc ▸ hpre) (fun c hpc hc hq => ⟨hq, ?_⟩) le_rfl⟩
  have hmem : some (g0 c) ∈ support (runIn (spec := spec) w M p o (o + 16)
      (c.time + (16 * k + 8)) c) := by
    rw [h0'.run c ⟨hpc, hc ▸ hpre⟩ _ le_rfl]; simp
  exact hc ▸ hT _ c (g0 c) ⟨hpc, hc⟩ hmem

private theorem allNoMem_natIte (q : Nat) :
    allNoMem (iteC (.lt rI rWR) q
      (fun o' => iteC (.eq rT rZ) o' (fun _ => [.copy rN rD]) (fun _ => []))
      (fun _ => [.bin .shiftLeft rT rT rI, .bin .add rN rN rT])) = true := rfl

/-- **`rdNat` under `DetBT`**: reads `BitCodec.encode n` and touches strictly
`< rC + (rSB + |BitCodec.encode n|) / w + 1`. -/
theorem rdNat_detBT (n o : Nat) (hb : BlockAt p o (rdNat o)) :
    ∃ g, DetBT (spec := spec) w M p o 48 (RdPre w (BitCodec.encode n)) g
      (RdPost (BitCodec.encode n) (min n (2 ^ w - 1))) (rdNatT n)
      (fun c => c.data.regs rC + (c.data.regs rSB + (BitCodec.encode n).length) / w + 1) := by
  have henc : (BitCodec.encode n : List Bool) = encR (natToBits n) := rfl
  have hencL : (BitCodec.encode n).length = 2 * (natToBits n).length + 2 := by rw [henc, encR_length]
  have hb' : BlockAt p o ((maxCode ++ [RAMInstr.const rN 0, .const rI 0] ++ rdBit rC rSB) ++
      (loopC (.eq rT rZ) (o + 14) rdNatBody ++ rdBit rC rSB)) := by
    simpa [rdNat, maxCode, rdBit] using hb
  have hpreLen : (maxCode ++ [RAMInstr.const rN 0, .const rI 0] ++ rdBit rC rSB).length = 14 := rfl
  obtain ⟨hbr, hj, hbody⟩ := Computational.Proofs.WordRAM.Native.BitsRdAux.loopC_parts hb'.right.left
  rw [hpreLen] at hbr hj hbody
  have hF : BlockAt p (o + 40) (rdBit rC rSB) := by
    have := hb'.right.right; simpa [loopC, rdNatBody_length, maxCode, rdBit] using this
  obtain ⟨g0, h0⟩ := rdNat_det (spec := spec) (w := w) (M := M) (p := p) n o hb
  have h0' : DetB (spec := spec) w M p o 48 (RdPre w (BitCodec.encode n)) g0
      (RdPost (BitCodec.encode n) (min n (2 ^ w - 1))) (rdNatT n) := rdNat_length o ▸ h0
  refine detBT_point _ _ _ (fun c0 _ hpre => ?_)
  set B₀ := c0.data.regs rC + (c0.data.regs rSB + (BitCodec.encode n).length) / w + 1
  have hbits : BitsAt w c0.data.mem (c0.data.regs rC) (c0.data.regs rSB) (encR (natToBits n)) :=
    henc ▸ hpre.bits
  have hfit : c0.data.regs rC + c0.data.regs rSB + (2 * (natToBits n).length + 2) < 2 ^ w := by
    have := hpre.fit; rw [hencL] at this; exact this
  obtain ⟨hPsafe, hM0, hD0, hN0, hI0, hR0⟩ := pre_data c0 hpre.wpos hpre.one hpre.wr
  have h1' : (execs (maxCode ++ [RAMInstr.const rN 0, .const rI 0]) c0).data.regs rONE = 1 :=
    (hR0 rONE (by decide) (by decide) (by decide)).trans hpre.one
  have hw' : (execs (maxCode ++ [RAMInstr.const rN 0, .const rI 0]) c0).data.regs rWR = w :=
    (hR0 rWR (by decide) (by decide) (by decide)).trans hpre.wr
  obtain ⟨hM1, hT1, hSB1, hR1⟩ := rdBit_data _ h1' hw'
  have hA := detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    (maxCode ++ [RAMInstr.const rN 0, .const rI 0] ++ rdBit rC rSB) o hb'.left
    (fun c => c = c0) (fun _ => B₀)
    (fun c hc => hc ▸ by
      rw [safeAll_append]
      exact ⟨hPsafe, rdBit_safe _ hpre.wpos h1' hw' (by
        rw [hR0 rC (by decide) (by decide) (by decide), hR0 rSB (by decide) (by decide) (by decide)]
        unfold Fits; omega)⟩)
    (fun c _ hc => hc ▸ by
      rw [instrsTouchedBelow_append]
      have hdiv : c0.data.regs rSB / w ≤ (c0.data.regs rSB + (BitCodec.encode n).length) / w :=
        Nat.div_le_div_right (by omega)
      exact ⟨instrsTouchedBelow_of_noMem B₀ _ (by decide) _,
        rdBit_touched_rC hw' (by
          rw [hR0 rC (by decide) (by decide) (by decide), hR0 rSB (by decide) (by decide) (by decide)]
          omega)⟩)
  let q := o + 15
  have hbBody : BlockAt p q (rdBit rC rSB ++ (iteC (.lt rI rWR) (q + 8)
      (fun o' => iteC (.eq rT rZ) o' (fun _ => [.copy rN rD]) (fun _ => []))
      (fun _ => [.bin .shiftLeft rT rT rI, .bin .add rN rN rT]) ++
      (.bin .add rI rI rONE :: rdBit rC rSB))) := by simpa [q, rdNatBody] using hbody
  obtain ⟨_, hIdet⟩ := natIte_det (spec := spec) (w := w) (M := M) (q + 8) hbBody.right.left
  have hIBT := detBT_noMem_block hbBody.right.left (allNoMem_natIte (q + 8)) hIdet (fun _ => B₀)
  have hB : ∀ k, ∃ gB, DetBT (spec := spec) w M p q 24
      (Computational.Proofs.WordRAM.Native.BitsRdAux.NatInv w (natToBits n) c0.data (k + 1)) gB
      (fun _ c' => Computational.Proofs.WordRAM.Native.BitsRdAux.NatInv w (natToBits n) c0.data k c')
      24 (fun _ => B₀) := by
    intro k
    obtain ⟨gBk, hBk⟩ := Computational.Proofs.WordRAM.Native.BitsRdAux.natBody_det
      (spec := spec) (w := w) (M := M) (p := p) (natToBits n) c0.data q k
      (by simpa [q] using hbody) hpre.wpos hbits hfit hpre.one hpre.zero hpre.wr
    have hBk' : DetB (spec := spec) w M p q 24
        (Computational.Proofs.WordRAM.Native.BitsRdAux.NatInv w (natToBits n) c0.data (k + 1)) gBk
        (fun _ c' => Computational.Proofs.WordRAM.Native.BitsRdAux.NatInv w (natToBits n) c0.data k c')
        24 := (rdNatBody_length q ▸ hBk).mono' (fun _ h => h) (fun _ _ _ hq => hq) (by decide)
    refine detBT_point _ _ _ (fun d0 _ hc0' => ?_)
    have ⟨hj', hI0', hSB0', _, hN0', _, hM0', hR0'⟩ := hc0'
    have h1d : d0.data.regs rONE = 1 :=
      (hR0' rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hpre.one
    have hwd : d0.data.regs rWR = w :=
      (hR0' rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hpre.wr
    have hzd : d0.data.regs rZ = 0 :=
      (hR0' rZ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hpre.zero
    have hCd : d0.data.regs rC = c0.data.regs rC :=
      hR0' rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨_, hT1d, hSB1d, hR1d⟩ := rdBit_data d0 h1d hwd
    have hbit : (d0.data.mem (d0.data.regs rC + d0.data.regs rSB / w)).testBit
        (d0.data.regs rSB % w) = (natToBits n)[(natToBits n).length - (k + 1)] := by
      rw [hM0', hCd, hSB0', Nat.add_assoc (c0.data.regs rSB)]
      exact bitsAt_get hbits (encR_odd (natToBits n) _ (by omega))
    have hRd1 := detBT_straight (spec := spec) (w := w) (M := M) (p := p) (rdBit rC rSB) q
      hbBody.left (fun c => c = d0) (fun _ => B₀)
      (fun c hc => hc ▸ rdBit_safe d0 hpre.wpos h1d hwd (by rw [hCd, hSB0']; unfold Fits; omega))
      (fun c _ hc => hc ▸ rdBit_touched_rC hwd (by
        have hdiv : d0.data.regs rSB / w ≤ (c0.data.regs rSB + (BitCodec.encode n).length) / w := by
          rw [hSB0', hencL]; exact Nat.div_le_div_right (by omega)
        rw [hCd]; omega))
    have hAI := detBT_seq hRd1 (hIBT.len_eq (l' := 7) (by simp [iteC]))
      (fun c _ hc _ => by
        subst hc
        refine ⟨by rw [hR1d rZ (by decide) (by decide) (by decide), hzd],
          by rw [hR1d rWR (by decide) (by decide) (by decide), hwd], fun hlt => ?_⟩
        rw [hR1d rI (by decide) (by decide) (by decide), hI0'] at hlt ⊢
        rw [hR1d rN (by decide) (by decide) (by decide), hN0', hT1d, hbit]
        have hval := Computational.Proofs.MainSecurity.BitCodecProofs.bitsToNat_lt_two_pow
          ((natToBits n).take ((natToBits n).length - (k + 1)))
        rw [List.length_take, Nat.min_eq_left (by omega)] at hval
        have h2 : 2 ^ ((natToBits n).length - (k + 1) + 1) ≤ 2 ^ w :=
          Nat.pow_le_pow_right (by omega) (by omega)
        rw [pow_succ] at h2
        have hbp : (if (natToBits n)[(natToBits n).length - (k + 1)] then 1 else 0) *
            2 ^ ((natToBits n).length - (k + 1)) ≤ 2 ^ ((natToBits n).length - (k + 1)) := by
          split <;> simp
        omega)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    have hTail := detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      (.bin .add rI rI rONE :: rdBit rC rSB) (q + 15)
      (by simpa [iteC] using hbBody.right.right)
      (fun c => c.data.regs rONE = 1 ∧ c.data.regs rWR = w ∧ c.data.regs rC = c0.data.regs rC ∧
        c.data.regs rI = (natToBits n).length - (k + 1) ∧
        c.data.regs rSB = c0.data.regs rSB + 2 * ((natToBits n).length - (k + 1)) + 2)
      (fun _ => B₀)
      (fun c ⟨e1, e2, e3, e4, e5⟩ => by
        refine ⟨by simp [Safe, RAMBinOp.eval, Fits, e1, e4]; omega, ?_⟩
        exact rdBit_safe _ hpre.wpos (by simp [exec, e1]) (by simp [exec, e2])
          (by simp [exec, e3, e5, Fits]; omega))
      (fun c _ ⟨_, e2, e3, _, e5⟩ => by
        have hdiv : c.data.regs rSB / w ≤ (c0.data.regs rSB + (BitCodec.encode n).length) / w := by
          rw [e5, hencL]; exact Nat.div_le_div_right (by omega)
        refine ⟨trivial, rdBit_touched_rC (w := w) (by simp [exec, e2]) ?_⟩
        simp only [exec, set_regs, Function.update_apply, show (rC = rI) = False by decide,
          show (rSB = rI) = False by decide, ite_false, e3]
        omega)
    have hAllB := (detBT_seq hAI hTail
      (fun c _ hc ⟨_, _, hq2, _⟩ => by
        subst hc
        exact ⟨by rw [hq2 rONE (by decide) (by decide), hR1d rONE (by decide) (by decide) (by decide), h1d],
          by rw [hq2 rWR (by decide) (by decide), hR1d rWR (by decide) (by decide) (by decide), hwd],
          by rw [hq2 rC (by decide) (by decide), hR1d rC (by decide) (by decide) (by decide), hCd],
          by rw [hq2 rI (by decide) (by decide), hR1d rI (by decide) (by decide) (by decide), hI0'],
          by rw [hq2 rSB (by decide) (by decide), hSB1d, hSB0']⟩)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)).len_eq (l' := 24) (by decide)
    have hT := hAllB.toBlockTouched
    refine ⟨gBk, hBk'.mono' (Pre' := fun c => c = d0)
      (Q' := fun c c' => Computational.Proofs.WordRAM.Native.BitsRdAux.NatInv w (natToBits n) c0.data k c' ∧
        TouchedBelow B₀ c c')
      (fun c hc => hc ▸ hc0') (fun c hpc hc hq => ⟨hq, ?_⟩) le_rfl⟩
    have hmem : some (gBk c) ∈ support (runIn (spec := spec) w M p q (q + 24) (c.time + 24) c) := by
      rw [hBk'.run c ⟨hpc, hc ▸ hc0'⟩ _ le_rfl]; simp
    exact hT _ c (gBk c) ⟨hpc, hc⟩ hmem
  obtain ⟨_, hL⟩ := detBT_loopK (spec := spec) (w := w) (M := M) (p := p) (fun _ => 24) (.eq rT rZ)
    (Computational.Proofs.WordRAM.Native.BitsRdAux.NatInv w (natToBits n) c0.data)
    (fun c => (natToBits n).length - c.data.regs rI) hbr hj (fun _ _ _ h => h)
    (fun _ _ ⟨_, _, _, hT, _, _, _, hR⟩ => by
      simp [condHolds, hT, hR rZ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hpre.zero])
    (fun _ _ _ ⟨_, _, _, hT, _, _, _, hR⟩ => by
      simp [condHolds, hT, hR rZ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hpre.zero])
    (fun k _ ⟨hj', hI, _⟩ => by rw [hI]; omega) hB (natToBits n).length
  have hFin := detBT_straight (spec := spec) (w := w) (M := M) (p := p) (rdBit rC rSB) (o + 40) hF
    (Computational.Proofs.WordRAM.Native.BitsRdAux.NatInv w (natToBits n) c0.data 0) (fun _ => B₀)
    (fun d ⟨_, _, hSB, _, _, _, _, hR⟩ => by
      have h1d := (hR rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hpre.one
      have hwd := (hR rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hpre.wr
      have hCd := hR rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      exact rdBit_safe d hpre.wpos h1d hwd (by rw [hCd, hSB]; unfold Fits; omega))
    (fun d _ ⟨_, _, hSB, _, _, _, _, hR⟩ => by
      have hwd := (hR rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hpre.wr
      have hCd := hR rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hdiv : d.data.regs rSB / w ≤ (c0.data.regs rSB + (BitCodec.encode n).length) / w := by
        rw [hSB, hencL]; exact Nat.div_le_div_right (by omega)
      exact rdBit_touched_rC hwd (by rw [hCd]; omega))
  have hAL := (detBT_seq (hA.len_eq hpreLen) (hL.len_eq (l' := 26) (by simp [rdNatBody_length]))
    (fun c _ hc _ => by
      subst hc
      rw [execs_append]
      refine ⟨le_rfl, by rw [hR1 rI (by decide) (by decide) (by decide), hI0]; simp,
        by rw [hSB1, hR0 rSB (by decide) (by decide) (by decide)]; simp, ?_,
        by rw [hR1 rN (by decide) (by decide) (by decide), hN0]; simp [bitsToNat],
        by rw [hR1 rD (by decide) (by decide) (by decide), hD0], by rw [hM1, hM0],
        fun i a b d e f g => by rw [hR1 i a b g, hR0 i e f d]⟩
      rw [hT1, hM0, hR0 rC (by decide) (by decide) (by decide), hR0 rSB (by decide) (by decide) (by decide)]
      rcases Nat.eq_zero_or_pos (natToBits n).length with hm | hm
      · have := bitsAt_get hbits (encR_end (natToBits n)).1; rw [hm] at this; simp at this; simp [this, hm]
      · have := bitsAt_get hbits (encR_even (natToBits n) 0 hm); simp at this; simp [this]
        exact List.ne_nil_of_length_pos hm)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)).len_eq (l' := 40) (by decide)
  have hAll := (detBT_seq hAL (hFin.len_eq (l' := 8) (by decide)) (fun _ _ _ h => h.2)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)).len_eq (l' := 48) (by decide)
  have hT := hAll.toBlockTouched
  refine ⟨g0, h0'.mono' (Pre' := fun c => c = c0)
    (Q' := fun c c' => RdPost (BitCodec.encode n) (min n (2 ^ w - 1)) c c' ∧
      TouchedBelow (c.data.regs rC + (c.data.regs rSB + (BitCodec.encode n).length) / w + 1) c c')
    (fun c hc => hc ▸ hpre) (fun c hpc hc hq => ⟨hq, ?_⟩) le_rfl⟩
  have hmem : some (g0 c) ∈ support (runIn (spec := spec) w M p o (o + 48)
      (c.time + rdNatT n) c) := by
    rw [h0'.run c ⟨hpc, hc ▸ hpre⟩ _ le_rfl]; simp
  exact hc ▸ hT _ c (g0 c) ⟨hpc, hc⟩ hmem

/-! ### 2.3 Base-frame reader (`rdBase fr`) under `DetBT` -/

private theorem step_detBT {T : List Bool} {d : RAMData numRegs} (hE : Env w T d) (f : Bool)
    (n : Nat) (x : Bool) (hx : T[n]? = some x) (o o2 : Nat)
    (ho2 : o2 = o + 8 + (if f then 1 else 0))
    (hb : BlockAt p o (rdBit rC rSB ++ (midL f ++ putD o2))) :
    ∃ g, DetBT (spec := spec) w M p o (rdBit rC rSB ++ (midL f ++ putD o2)).length
      (CpSt w T d n) g
      (fun c c' => CpSt w T d (n + 1) c' ∧
        c'.data.regs rN = if f then (if x then 1 else 0) else c.data.regs rN)
      (8 + (if f then 1 else 0) + 12) (fun _ => d.regs regHp + 1 + wordsFor w T.length) := by
  subst ho2
  have hlt : n < T.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hx; simp at hx
  have hlen : (rdBit rC rSB ++ midL f).length = 8 + (if f then 1 else 0) := by
    cases f <;> rfl
  have hb2 : BlockAt p o ((rdBit rC rSB ++ midL f) ++ putD (o + 8 + if f then 1 else 0)) := by
    rw [List.append_assoc]; exact hb
  have hP0 : BlockAt p (o + 8 + if f then 1 else 0) (putD (o + 8 + if f then 1 else 0)) := by
    have := hb2.right; rwa [hlen, ← Nat.add_assoc] at this
  have hr : PBRegs regHp rI := ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨_, hP⟩ := putBit_detBT (spec := spec) (w := w) (M := M) (p := p) regHp rI true hr _ hP0
  have hP' := hP.len_eq (l' := 12) (by simp [putBit_length])
  have e : o + 8 + (if f then 1 else 0) = o + (rdBit rC rSB ++ midL f).length := by rw [hlen]; omega
  rw [e] at hP'
  have h12 := detBT_straight (spec := spec) (w := w) (M := M) (p := p) (rdBit rC rSB ++ midL f) o
    hb2.left (CpSt w T d n) (fun _ => d.regs regHp + 1 + wordsFor w T.length)
    (fun c hc => (rd_mid hE f hx hc).1)
    (fun c _ hc => by
      obtain ⟨_, _, hwr', hC', _⟩ := cp_regs hE hc
      rw [instrsTouchedBelow_append]
      have hdiv : (d.regs rSB + n) / w ≤ (d.regs rSB + T.length) / w := Nat.div_le_div_right (by omega)
      refine ⟨rdBit_touched_rC hwr' (by rw [hC', hc.2.2.1]; have := hE.below; omega), ?_⟩
      cases f <;> simp [midL, InstrsTouchedBelow, InstrTouchedBelow])
  have hAll := (detBT_seq h12 hP'
    (fun c _ hc _ => ⟨T.take n, x, pb_pre hE f hx hc⟩)
    (fun _ _ _ => le_rfl)
    (fun c _ hc _ => by
      have hp := pb_pre hE f hx hc
      obtain ⟨_, _, _, _, hHp'⟩ := cp_regs hE hc
      have hhp1 : (execs (rdBit rC rSB ++ midL f) c).data.regs regHp = d.regs regHp := by
        rw [execs_append, ← hHp']
        obtain ⟨h1', _, hwr', _, _⟩ := cp_regs hE hc
        have hr1 := (rdBit_data c h1' hwr').2.2.2 regHp (by decide) (by decide) (by decide)
        cases f <;> simp [midL, exec, hr1, show regHp ≠ rN by decide]
      have hlenN : (execs (rdBit rC rSB ++ midL f) c).data.regs rI = n := by
        have := hp.len; rw [List.length_take, Nat.min_eq_left (by omega)] at this; exact this
      rw [hhp1, hlenN]; simp only [ite_true]
      exact Nat.add_le_add_left (wordsFor_mono (by omega)) _)).len_eq
    (l' := (rdBit rC rSB ++ (midL f ++ putD (o + 8 + if f then 1 else 0))).length)
    (by simp [List.length_append, putD, putBit_length]; omega)
  obtain ⟨g0, h0⟩ := step_det (spec := spec) (w := w) (M := M) (p := p) hE f n x hx o _ rfl hb
  have hT := hAll.toBlockTouched
  refine ⟨g0, h0.mono' (fun _ h => h) (fun c hpc hc hq => ⟨hq, ?_⟩) le_rfl⟩
  have hmem : some (g0 c) ∈ support (runIn (spec := spec) w M p o
      (o + (rdBit rC rSB ++ (midL f ++ putD (o + 8 + if f then 1 else 0))).length)
      (c.time + (8 + (if f then 1 else 0) + 12)) c) := by
    rw [h0.run c ⟨hpc, hc⟩ _ le_rfl]; simp
  exact hT _ c (g0 c) ⟨hpc, hc⟩ hmem

private theorem cpN_detBT {T : List Bool} {d : RAMData numRegs} (hE : Env w T d) (n k : Nat)
    (hk : n + k ≤ T.length) (o : Nat) (hb : BlockAt p o (cpN o)) :
    ∃ g, DetBT (spec := spec) w M p o (cpN o).length
      (fun c => CpSt w T d n c ∧ c.data.regs rN = k) g
      (fun _ c' => CpSt w T d (n + k) c') (k * 23 + 1)
      (fun _ => d.regs regHp + 1 + wordsFor w T.length) := by
  have hb' : BlockAt p o (loopC (.eq rN rZ) o
      (fun o' => cpBit o' ++ [RAMInstr.bin .sub rN rN rONE])) := hb
  obtain ⟨hbr, hj, hbody⟩ := Computational.Proofs.WordRAM.Native.BitsRdAux.loopC_parts hb'
  have hfit := hE.fit
  have hB : ∀ j, ∃ gB, DetBT (spec := spec) w M p (o + 1)
      (cpBit (o + 1) ++ [RAMInstr.bin .sub rN rN rONE]).length
      (fun c => j + 1 ≤ k ∧ CpSt w T d (n + k - (j + 1)) c ∧ c.data.regs rN = j + 1) gB
      (fun _ c' => j ≤ k ∧ CpSt w T d (n + k - j) c' ∧ c'.data.regs rN = j) 21
      (fun _ => d.regs regHp + 1 + wordsFor w T.length) := by
    intro j
    by_cases hjk : j + 1 ≤ k
    swap
    · exact ⟨id, (detBT_vac (o + 1) _ 21 id (fun _ _ => False) _).mono
        (fun _ h => hjk h.1) (fun _ _ h _ => (hjk h.1).elim) (fun _ _ _ => le_rfl) le_rfl⟩
    · have hidx : n + k - (j + 1) < T.length := by omega
      have hst : BlockAt p (o + 1) (rdBit rC rSB ++ (midL false ++ putD (o + 1 + 8 + 0))) := by
        simpa [cpBit, midL] using hbody.left
      obtain ⟨_, hS⟩ := step_detBT (spec := spec) (w := w) (M := M) (p := p) hE false
        (n + k - (j + 1)) T[n + k - (j + 1)] (List.getElem?_eq_getElem hidx) (o + 1) _ rfl hst
      have hSub := detBT_straight (spec := spec) (w := w) (M := M) (p := p)
        [RAMInstr.bin .sub rN rN rONE] (o + 1 + (cpBit (o + 1)).length) hbody.right
        (fun c => CpSt w T d (n + k - (j + 1) + 1) c ∧ c.data.regs rN = j + 1)
        (fun _ => d.regs regHp + 1 + wordsFor w T.length)
        (fun c ⟨hcp, hN⟩ => by
          have h1 := (cp_regs hE hcp).1
          simp only [SafeAll, Safe, RAMBinOp.eval, h1, hN, Nat.add_sub_cancel, and_true]
          exact fits_mono hE.bfit (by omega))
        (fun _ _ _ => ⟨trivial, trivial⟩)
      have hS' := (hS.len_eq (l' := (cpBit (o + 1)).length)
          (by simp [cpBit_length, midL, putBit_length])).mono
        (Pre' := fun c => j + 1 ≤ k ∧ CpSt w T d (n + k - (j + 1)) c ∧ c.data.regs rN = j + 1)
        (Q' := fun _ c' => CpSt w T d (n + k - (j + 1) + 1) c' ∧ c'.data.regs rN = j + 1)
        (B' := fun _ => d.regs regHp + 1 + wordsFor w T.length)
        (fun _ h => h.2.1) (fun _ _ h hq => ⟨hq.1, hq.2.trans h.2.2⟩) (fun _ _ _ => le_rfl) le_rfl
      have h12 := (detBT_seq hS' hSub (fun _ _ _ hq => hq)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)).len_eq
        (l' := (cpBit (o + 1) ++ [RAMInstr.bin .sub rN rN rONE]).length) (by simp [cpBit_length])
      refine ⟨_, h12.mono (fun _ h => h) (fun _ _ _ ⟨hq1, _⟩ => ?_) (fun _ _ _ => le_rfl) le_rfl⟩
      have h1 := (cp_regs hE hq1.1).1
      have heq : n + k - (j + 1) + 1 = n + k - j := by omega
      refine ⟨by omega, heq ▸ cp_congr hq1.1 (by simp [exec]) (fun i hi => by simp [exec, hi]), ?_⟩
      simp [exec, RAMBinOp.eval, h1, hq1.2]
  obtain ⟨_, hL⟩ := detBT_loopK (spec := spec) (w := w) (M := M) (p := p) (fun _ => 21)
    (.eq rN rZ) (fun j c => j ≤ k ∧ CpSt w T d (n + k - j) c ∧ c.data.regs rN = j)
    (fun c => c.data.regs rN) hbr hj (fun _ _ _ h => h)
    (fun _ _ ⟨_, hcp, hN⟩ => by simp [condHolds, hN, (cp_regs hE hcp).2.1])
    (fun _ _ _ ⟨_, hcp, hN⟩ => by simp [condHolds, hN, (cp_regs hE hcp).2.1])
    (fun _ _ h => h.2.2) hB k
  have ht : loopT (fun _ => 21) k = k * 23 + 1 := by
    rw [Computational.Proofs.WordRAM.Native.BitsRdAux.loopT_const]
  refine ⟨_, (hL.mono (fun _ h => ⟨le_rfl, by simpa using h.1, h.2⟩)
    (fun _ _ _ h => by simpa using h.2.1) (fun _ _ _ => le_rfl) (le_of_eq ht)).len_eq
    (by simp [cpN, loopC_length])⟩

private theorem cpFrame_detBT {T : List Bool} {d : RAMData numRegs} (hE : Env w T d) :
    ∀ (fr : Frame) (o n : Nat) (b S : List Bool),
      n ≤ T.length → fr.OK b → T.drop n = b ++ S → BlockAt p o (cpFrame fr o) →
      ∃ g, DetBT (spec := spec) w M p o (cpFrame fr o).length (CpSt w T d n) g
        (fun _ c' => CpSt w T d (n + b.length) c')
        (64 * (b.length + Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size fr))
        (fun _ => d.regs regHp + 1 + wordsFor w T.length)
  | .fixed k, o, n, b, S, hn, hok, hT, hb => by
      have hk : b.length = k := hok
      have hlen : n + k ≤ T.length := by have := congrArg List.length hT; simp at this; omega
      have hfit := hE.fit
      have hb' : BlockAt p o ([RAMInstr.const rN k] ++ cpN (o + 1)) := hb
      obtain ⟨_, hN⟩ := cpN_detBT (spec := spec) (w := w) (M := M) (p := p) hE n k hlen (o + 1)
        hb'.right
      have hA := detBT_straight (spec := spec) (w := w) (M := M) (p := p) [RAMInstr.const rN k] o
        hb'.left (CpSt w T d n) (fun _ => d.regs regHp + 1 + wordsFor w T.length)
        (fun _ _ => by simp only [SafeAll, Safe, Fits, and_true]; omega)
        (fun _ _ _ => ⟨trivial, trivial⟩)
      refine ⟨_, ((detBT_seq hA hN (fun _ _ hc _ => ⟨cp_congr hc (by simp [exec])
          (fun i hi => by simp [exec, hi]), by simp [exec]⟩)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)).mono (fun _ h => h)
        (fun _ _ _ hq => by rw [hk]; exact hq.2) (fun _ _ _ => le_rfl)
        (by simp [Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size]; omega)).len_eq
        (by simp [cpFrame]; omega)⟩
  | .listFixed k, o, n, b, S, hn, hok, hT, hb => by
      obtain ⟨cs, hcs, rfl⟩ := hok
      have hfit := hE.fit
      have hencl := encList_length k cs hcs
      have hTl : n + (encList id cs).length + S.length = T.length := by
        have := congrArg List.length hT; simp at this; omega
      have hb' : BlockAt p o ((rdBit rC rSB ++ (midL true ++ putD (o + 9))) ++
          loopC (.eq rN rZ) (o + 21) (fun o' =>
            ([RAMInstr.const rN k] ++ cpN (o' + 1)) ++
              (rdBit rC rSB ++ (midL true ++ putD (o' + 1 + 23 + 9))))) := by
        simpa [cpFrame, midL, cpN_length, putBit_length] using hb
      have hfl0 : (rdBit rC rSB ++ (midL true ++ putD (o + 9))).length = 21 := by
        simp [midL, putBit_length]
      have hsp0 := encList_split cs
      have hT0 : T.drop n = (!cs.isEmpty) :: (tailEnc cs ++ S) := by
        rw [hT, hsp0, List.cons_append]
      obtain ⟨hT0x, _⟩ := drop_cons_step hT0
      obtain ⟨_, hF0⟩ := step_detBT (spec := spec) (w := w) (M := M) (p := p) hE true n
        (!cs.isEmpty) hT0x o (o + 9) rfl hb'.left
      obtain ⟨hbr, hj, hbody⟩ := Computational.Proofs.WordRAM.Native.BitsRdAux.loopC_parts hb'.right
      rw [hfl0] at hbr hj hbody
      let Inv : Nat → RAMCfg numRegs → Prop := fun j c =>
        j ≤ cs.length ∧
        CpSt w T d (n + 1 + (cs.length - j) * (k + 1)) c ∧
        c.data.regs rN = if j = 0 then 0 else 1
      have hB : ∀ j, ∃ gB, DetBT (spec := spec) w M p (o + 22)
          (([RAMInstr.const rN k] ++ cpN (o + 23)) ++
            (rdBit rC rSB ++ (midL true ++ putD (o + 22 + 1 + 23 + 9)))).length
          (Inv (j + 1)) gB (fun _ c' => Inv j c') (23 * k + 23)
          (fun _ => d.regs regHp + 1 + wordsFor w T.length) := by
        intro j
        by_cases hjl : j + 1 ≤ cs.length
        swap
        · exact ⟨id, (detBT_vac (o + 22) _ (23 * k + 23) id (fun _ _ => False) _).mono
            (fun _ h => hjl h.1) (fun _ _ h _ => (hjl h.1).elim) (fun _ _ _ => le_rfl) le_rfl⟩
        · let idx := cs.length - (j + 1)
          have hidx : idx < cs.length := by omega
          have hpreL : (encList id (cs.take idx)).length = idx * (k + 1) + 1 := by
            rw [encList_length k _ (fun u hu => hcs u (List.mem_of_mem_take hu)),
              List.length_take, Nat.min_eq_left (by omega)]
          have hcs_eq : cs = cs.take idx ++ cs[idx] :: cs.drop (idx + 1) := by
            conv_lhs => rw [← List.take_append_drop idx cs, List.drop_eq_getElem_cons hidx]
          have henc_split : encList id cs =
              ((cs.take idx).flatMap fun c => true :: c) ++
                (true :: (cs[idx] ++ encList id (cs.drop (idx + 1)))) := by
            have hflat : ∀ (l₁ l₂ : List (List Bool)),
                encList id (l₁ ++ l₂) = (l₁.flatMap fun c => true :: c) ++ encList id l₂ := by
              intro l₁ l₂; induction l₁ with
              | nil => rfl
              | cons u tl ih => simp [encList, ih, List.append_assoc]
            conv_lhs => rw [hcs_eq, hflat]
            rfl
          have hflL : ((cs.take idx).flatMap fun c => true :: c).length = idx * (k + 1) := by
            have : ∀ l : List (List Bool), (∀ u ∈ l, u.length = k) →
                (l.flatMap fun c => true :: c).length = l.length * (k + 1) := by
              intro l hl; induction l with
              | nil => simp
              | cons u tl ih =>
                  have hu := hl u List.mem_cons_self
                  have htl := ih (fun x hx => hl x (List.mem_cons_of_mem u hx))
                  simp [List.flatMap_cons, hu, htl]; ring
            rw [this _ (fun u hu => hcs u (List.mem_of_mem_take hu)), List.length_take,
              Nat.min_eq_left (by omega)]
          have hdrop1 : T.drop (n + 1 + idx * (k + 1)) =
              cs[idx] ++ encList id (cs.drop (idx + 1)) ++ S := by
            have hd := congrArg (List.drop (idx * (k + 1) + 1)) hT
            rw [List.drop_drop, show n + (idx * (k + 1) + 1) = n + 1 + idx * (k + 1) by omega,
              henc_split, List.append_assoc] at hd
            have h1 : (((cs.take idx).flatMap fun c => true :: c) ++ [true]).length =
                idx * (k + 1) + 1 := by simp [hflL]
            have h2 : ((cs.take idx).flatMap fun c => true :: c) ++
                (true :: (cs[idx] ++ encList id (cs.drop (idx + 1))) ++ S) =
                (((cs.take idx).flatMap fun c => true :: c) ++ [true]) ++
                  (cs[idx] ++ encList id (cs.drop (idx + 1)) ++ S) := by simp [List.append_assoc]
            rw [h2, ← h1, List.drop_left] at hd
            exact hd
          have hck : cs[idx].length = k := hcs _ (List.getElem_mem hidx)
          have hdrop2 : T.drop (n + 1 + idx * (k + 1) + k) =
              (!(cs.drop (idx + 1)).isEmpty) :: (tailEnc (cs.drop (idx + 1)) ++ S) := by
            have hd := congrArg (List.drop cs[idx].length) hdrop1
            rw [List.drop_drop, List.append_assoc, List.drop_left, hck, encList_split,
              List.cons_append] at hd
            exact hd
          obtain ⟨hTnext, _⟩ := drop_cons_step hdrop2
          have hnk : n + 1 + idx * (k + 1) + k ≤ T.length := by
            have hmul : (idx + 1) * (k + 1) ≤ cs.length * (k + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.succ_mul] at hmul; omega
          have hA := detBT_straight (spec := spec) (w := w) (M := M) (p := p)
            [RAMInstr.const rN k] (o + 22) hbody.left.left (Inv (j + 1))
            (fun _ => d.regs regHp + 1 + wordsFor w T.length)
            (fun _ _ => by simp only [SafeAll, Safe, Fits, and_true]; omega)
            (fun _ _ _ => ⟨trivial, trivial⟩)
          obtain ⟨_, hN⟩ := cpN_detBT (spec := spec) (w := w) (M := M) (p := p) hE
            (n + 1 + idx * (k + 1)) k hnk (o + 23) hbody.left.right
          obtain ⟨_, hFl⟩ := step_detBT (spec := spec) (w := w) (M := M) (p := p) hE true
            (n + 1 + idx * (k + 1) + k) (!(cs.drop (idx + 1)).isEmpty) hTnext (o + 22 + 1 + 23)
            _ rfl (by simpa [cpN_length, Nat.add_assoc] using hbody.right)
          have h12 := detBT_seq hA hN (fun _ _ ⟨_, hcp, _⟩ _ =>
            ⟨cp_congr hcp (by simp [exec]) (fun i hi => by simp [exec, hi]), by simp [exec]⟩)
            (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
          have h123 := (detBT_seq (h12.len_eq (l' := 24) (by simp [cpN_length]))
            (show DetBT (spec := spec) w M p (o + 22 + 24) _ _ _ _ _ _ from by
              rw [show o + 22 + 24 = o + 22 + 1 + 23 by omega]; exact hFl)
            (fun _ _ _ hq => hq.2) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)).len_eq
            (l' := (([RAMInstr.const rN k] ++ cpN (o + 23)) ++
              (rdBit rC rSB ++ (midL true ++ putD (o + 22 + 1 + 23 + 9)))).length)
            (by simp [cpN_length, midL, putBit_length])
          refine ⟨_, h123.mono (fun _ h => h) (fun _ _ _ ⟨_, hcp', hN'⟩ => ?_)
            (fun _ _ _ => le_rfl) (by simp; omega)⟩
          have hstep : n + 1 + idx * (k + 1) + k + 1 = n + 1 + (cs.length - j) * (k + 1) := by
            have : cs.length - j = idx + 1 := by omega
            rw [this, Nat.succ_mul]; omega
          have hbool : (if (!(cs.drop (idx + 1)).isEmpty) = true then 1 else 0) =
              if j = 0 then 0 else 1 := by
            cases hj0 : j with
            | zero =>
                have : cs.drop (idx + 1) = [] := List.drop_eq_nil_of_le (by omega)
                simp [this]
            | succ j' =>
                have hne : (cs.drop (idx + 1)).isEmpty = false := by
                  rw [List.isEmpty_eq_false_iff_exists_mem]
                  exact ⟨cs[idx + 1]'(by omega), by
                    have := List.drop_eq_getElem_cons (l := cs) (i := idx + 1) (by omega)
                    rw [this]; exact List.mem_cons_self⟩
                simp [hne]
          exact ⟨by omega, hstep ▸ hcp', hN'.trans hbool⟩
      obtain ⟨_, hL'⟩ := detBT_loopK (spec := spec) (w := w) (M := M) (p := p)
        (fun _ => 23 * k + 23) (.eq rN rZ) Inv
        (fun c => cs.length - (c.data.regs rI - (n + 1)) / (k + 1))
        hbr hj (fun _ _ _ h => h)
        (fun _ _ ⟨_, hcp, hN⟩ => by simp [condHolds, hN, (cp_regs hE hcp).2.1])
        (fun _ _ _ ⟨_, hcp, hN⟩ => by simp [condHolds, hN, (cp_regs hE hcp).2.1])
        (fun j _ ⟨hjl, hcp, _⟩ => by
          have hI : _ = n + 1 + (cs.length - (j + 1)) * (k + 1) := hcp.2.1
          rw [hI, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (Nat.succ_pos k)]
          omega) hB cs.length
      have hAll := (detBT_seq (hF0.len_eq hfl0) hL'
        (fun _ _ _ ⟨hcp, hN⟩ => by
          refine ⟨le_rfl, by simpa using hcp, ?_⟩
          cases hcs0 : cs with
          | nil => simp [hcs0] at hN ⊢; exact hN
          | cons _ _ => simp [hcs0] at hN ⊢; exact hN)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)).len_eq
        (l' := (cpFrame (.listFixed k) o).length)
        (by simp [cpFrame, midL, cpN_length, putBit_length, loopC_length])
      have htime : 8 + 1 + 12 + loopT (fun _ => 23 * k + 23) cs.length ≤
          64 * ((encList id cs).length +
            Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size (.listFixed k)) := by
        rw [Computational.Proofs.WordRAM.Native.BitsRdAux.loopT_const, hencl,
          Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size]
        have : cs.length * (23 * k + 23 + 2) ≤ 64 * (cs.length * (k + 1)) := by
          have hmul : 23 * k + 23 + 2 ≤ 64 * (k + 1) := by omega
          calc cs.length * (23 * k + 23 + 2) ≤ cs.length * (64 * (k + 1)) :=
                Nat.mul_le_mul_left _ hmul
            _ = 64 * (cs.length * (k + 1)) := by ring
        omega
      refine ⟨_, hAll.mono (fun _ h => h) (fun _ _ _ ⟨_, _, hcp, _⟩ => by
        rw [hencl]; simpa [Nat.add_assoc, Nat.add_comm 1] using hcp) (fun _ _ _ => le_rfl) htime⟩
  | .seq f g, o, n, b, S, hn, hok, hT, hb => by
      obtain ⟨b₁, b₂, rfl, h1, h2⟩ := hok
      have hT1 : T.drop n = b₁ ++ (b₂ ++ S) := by simpa [List.append_assoc] using hT
      have hT2 : T.drop (n + b₁.length) = b₂ ++ S := by
        have := congrArg (List.drop b₁.length) hT1
        rwa [List.drop_drop, List.drop_left] at this
      have hn1 : n + b₁.length ≤ T.length := by
        have := congrArg List.length hT1; simp at this; omega
      obtain ⟨hb1, hb2⟩ := blockAt_app hb rfl
      obtain ⟨_, hF⟩ := cpFrame_detBT hE f o n b₁ (b₂ ++ S) hn h1 hT1 hb1
      obtain ⟨_, hG⟩ := cpFrame_detBT hE g (o + (cpFrame f o).length) (n + b₁.length) b₂ S hn1 h2
        hT2 hb2
      have hFG := (detBT_seq hF hG (fun _ _ _ h => h) (fun _ _ _ => le_rfl)
        (fun _ _ _ _ => le_rfl)).len_eq (l' := (cpFrame (f.seq g) o).length) (by simp [cpFrame])
      refine ⟨_, hFG.mono (fun _ h => h) (fun _ _ _ h => by
        simpa [List.length_append, Nat.add_assoc] using h.2) (fun _ _ _ => le_rfl)
        (by simp [Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size, List.length_append]; omega)⟩

/-- **`rdBase fr` under `DetBT`**: copies a `fr`-shaped payload `bs` to a fresh blob at `regHp`
and touches strictly `< regHp + 1 + wordsFor w bs.length`. -/
theorem rdBase_detBT (fr : Frame) (bs : List Bool) (o : Nat) (hok : fr.OK bs)
    (hb : BlockAt p o (rdBase fr o)) :
    ∃ g, DetBT (spec := spec) w M p o (rdBase fr o).length
      (fun c => RdPre w bs c ∧ BasePre w bs c) g (BasePost w bs)
      (64 * (bs.length + Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size fr) + 16)
      (fun c => c.data.regs regHp + 1 + wordsFor w bs.length) := by
  have hb' : BlockAt p o ([RAMInstr.const rI 0] ++ (cpFrame fr (o + 1) ++ baseFin)) := hb
  obtain ⟨hbF, hbFin⟩ := blockAt_app hb'.right rfl
  obtain ⟨g0, h0⟩ := rdBase_det (spec := spec) (w := w) (M := M) (p := p) fr bs o hok hb
  refine detBT_point _ _ _ (fun c0 _ ⟨hR, hB⟩ => ?_)
  set B₀ := c0.data.regs regHp + 1 + wordsFor w bs.length
  have hE : Env w bs c0.data :=
    ⟨hR.wpos, hR.one, hR.zero, hR.wr, hR.bits, hR.fit, hB.below, hB.fit⟩
  have hA := detBT_straight (spec := spec) (w := w) (M := M) (p := p) [RAMInstr.const rI 0] o
    hb'.left (fun c => c = c0) (fun _ => B₀)
    (fun c hc => hc ▸ by simp [SafeAll, Safe, Fits])
    (fun _ _ _ => ⟨trivial, trivial⟩)
  obtain ⟨_, hF⟩ := cpFrame_detBT (spec := spec) (w := w) (M := M) (p := p) hE fr (o + 1) 0 bs []
    (Nat.zero_le _) hok (by simp) hbF
  have hFin := detBT_straight (spec := spec) (w := w) (M := M) (p := p) baseFin
    (o + (1 + (cpFrame fr (o + 1)).length)) (by simpa [Nat.add_assoc] using hbFin)
    (CpSt w bs c0.data bs.length) (fun _ => B₀)
    (fun c hc => by
      obtain ⟨h1', _, hwr', _, hHp'⟩ := cp_regs hE hc
      have hI' : c.data.regs rI = bs.length := hc.2.1
      have hfit := fin_fit (n := bs.length) (hp := c0.data.regs regHp) hE.wpos
        (by have := hE.below; have := Nat.div_le_div_right (c := w) (Nat.le_add_left bs.length (c0.data.regs rSB)); omega)
        hE.bfit
      exact (baseFin_data c hE.wpos h1' hwr' (by rw [hI']; exact hfit)
        (by rw [hI', hHp']; exact hE.bfit)).1)
    (fun c _ hc => by
      obtain ⟨_, _, _, _, hHp'⟩ := cp_regs hE hc
      refine ⟨by simp [InstrTouchedBelow, hHp', B₀]; omega, ?_⟩
      exact instrsTouchedBelow_of_noMem B₀ _ (by decide) _)
  have hAF := detBT_seq hA hF (fun c _ hc _ => by
    subst hc
    exact ⟨Nat.zero_le _, by simp [exec], by simp [exec],
      by simp [exec, Computational.Proofs.WordRAM.Native.BitsRdBase.packBits_nil,
        Computational.Proofs.WordRAM.Native.BitsRdBase.writeWords_nil],
      fun i _ _ i3 _ _ _ => by simp [exec, i3]⟩)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  have hAll := (detBT_seq hAF hFin (fun _ _ _ hq => by simpa using hq.2)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)).len_eq
    (l' := (rdBase fr o).length) (by simp [rdBase, Nat.add_assoc]; omega)
  have hT := hAll.toBlockTouched
  refine ⟨g0, h0.mono' (Pre' := fun c => c = c0)
    (Q' := fun c c' => BasePost w bs c c' ∧
      TouchedBelow (c.data.regs regHp + 1 + wordsFor w bs.length) c c')
    (fun c hc => hc ▸ ⟨hR, hB⟩) (fun c hpc hc hq => ⟨hq, ?_⟩) le_rfl⟩
  have hmem : some (g0 c) ∈ support (runIn (spec := spec) w M p o (o + (rdBase fr o).length)
      (c.time + (64 * (bs.length + Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size fr) + 16)) c) := by
    rw [h0.run c ⟨hpc, hc ▸ ⟨hR, hB⟩⟩ _ le_rfl]; simp
  exact hc ▸ hT _ c (g0 c) ⟨hpc, hc⟩ hmem

end LeafDetBT

/-- Upgrade ANY deterministic block `DetB` to `DetBT` given `BlockExitsTouched`. -/
theorem detB_with_blockExitsTouched {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {r w : Nat} {M : RAMMacros} {p : RAMProgram r}
    {o len t : Nat} {Pre : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Q : RAMCfg r → RAMCfg r → Prop} {B : RAMCfg r → Nat}
    (hD : DetB (spec := spec) w M p o len Pre g Q t)
    (hT : BlockExitsTouched (spec := spec) w M p o len Pre B) :
    DetBT (spec := spec) w M p o len Pre g Q t B :=
  hD.mono' (fun _ h => h) (fun c hpc hpre hq => by
    have hmem : some (g c) ∈ support (runIn (spec := spec) w M p o (o + len) (c.time + t) c) := by
      rw [hD.run c ⟨hpc, hpre⟩ (c.time + t) le_rfl]; simp
    exact ⟨hq, (hT (c.time + t) c (g c) hpc hpre hmem).2⟩) le_rfl

/-- Split `BlockAt p o (i :: is)` without unfolding `is`. -/
theorem blockAt_cons {r : Nat} {p : RAMProgram r} {o : Nat} {i : RAMInstr r}
    {is : List (RAMInstr r)} (h : BlockAt p o (i :: is)) :
    BlockAt p o [i] ∧ BlockAt p (o + 1) is := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · simp only [List.length_singleton, Nat.lt_one_iff] at hk
    subst hk; simpa using h 0 (by simp)
  · have h' := h (k + 1) (by simp; omega)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h'

end Computational.Proofs.WordRAM.Compile.CodecSchema.Leaves
