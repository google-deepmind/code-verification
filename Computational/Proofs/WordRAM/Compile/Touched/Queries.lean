/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.MacroWord  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Native  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqQueryTight  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.PqTagCap  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqQuerySer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.DesSlope  -- proof-setup: allow-public-import ndesSlopeTD appears in statements
public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore

/-!
# Touched-address sidecar for Word-RAM query compilers, guards, and native query serializers

Untrusted, strictly additive sidecar (`Compile/Touched/Queries.lean`). Proves answer-restricted
halt-aware touched bounds (`AGuardTagHT`, `PrimOKCOnHT`, `QueryCodeOKArgOnHT`, `NSerIT`,
`DesFOKNT`) across the Word-RAM query compilation path:

* §1 **Answer-guard contracts (`AGuardTagHT`)**:
  - `isControlOrHalt`, `ramStep_next_touched_of_controlOrHalt`, and `controlOrHalt_blockTouched`.
  - `AGuardTagHT.mono_P`, `AGuardTagHT.iff_tag`, `aGuardTagHT_of_controlOrHalt`, and
    `lenGuardTagOK_HT` (covering `LenGuard.lenGuardBlk`).
* §2 **Core query compilers (`QueryGN`)**:
  - `PrimOKCOnHT`, `PrimOKCOnHT.mono_time`, `PrimOKCHT.toOn`, `QueryCodeOKArgOnHT`, and
    `QueryCodeOKOnHT.toArgOn`.
  - `mem_supportWhere_query_inr`, `queryCfg_touchedBelow`, `queryTailN_exitsHT`,
    `queryAfterHead_exitsHT`, and `codeQueryN_haltTouched_at[_suf]`.
* §4 **Native query serializers & bridges (`PqQuerySer`, `PqAnsBridge`, `SessQuerySer`, `SessLayPt`)**:
  - `PqQuerySer`: `pqFlatSer_t`, `effSalt32Ser_t`, `ptagDomSer_t`, `fmTagDomSer_t`,
    `authPTagDomSer_t`, `sigDdhChalSer_t`, `PqIfaceQuerySerT` + PQXDH instances
    (`pqAuthPrimQuerySer_t`, `pqAuthSigDdhQuerySer_t`, `pqPrfMkQuerySer_t`,
    `pqPrfHmacQuerySer_t`), `pqBridge_desFOKNT_of_fits`, `pqQuerySer_serFOKT`, and
    `pqBridge_lenGuard_aGuardTagHT`.
  - `SessQuerySer` + `SessLayPt`: `sessFlatSer_t`, `prefixedFlatSer_t`, `sessDomSer_t` (+ all 7
    per-family aliases), all 9 Session challenger `*_t` lemmas, and `sLayPt_desFOKNT_of_fits`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.Queries

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMStep RAMInstr RAMBinOp
  RAMCond Fits wordsFor packBits wordBits writeWords ramStep ramInstrPreCost ramStepWithin)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface SigCodec wordSigmaCodec wordAnsCodec
  AtomicSort pqAtomicSig PTag pqPrimIface pqSigAndDdhIface atomicSig AtomicSymOp AtomicGroupOp
  AtomicSpqrKemOp AtomicCurveCheckOp PK PtT BV256 CKATag PRNGTag OTCCATag FSAEADTag SMTag SMTagDF
  ckaTargetIface prngTargetIface fsaeadHeaderIface fig8SmIface fig8SmIfaceDF saltPrfTargetIface
  slotOtccaTargetIface fsaeadPubTargetIface extractPtPrfIface)
open _root_.SignalPqxdh (Bytes effectiveHkdfSaltBytes)
open _root_.SignalPqxdh.Costed (FirstMsgPTag AuthPTag sigAndDdhOracle pqAuthPrimIface
  pqAuthSigAndDdhIface pqPrfMkIface pqPrfHmacIface)
open _root_.SessionPrim (SessOp)
open Computational.Proofs.WordRAM.RamLib.Run (obind runIn runInK InR runIn_eq_ite
  mem_support_ramStep_of_ramStepWithin)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds queryCfg queryOK queryIn
  ramStep_query)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots Repr ValFitsW
  BlobAt wireSpec AnsPred)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll straight_spec loadSlot
  storeSlot)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono det_seq)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (AGuardOK AnsBits CompOKGAt)
open Computational.Proofs.WordRAM.Compile.Codec (SerFPre SerFPost)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen blockAt_cast)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (det_of)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB
  fits_mono set_regs)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc serCode serSz serCode_length
  serLen serTime iteC iteC_parts)
open Computational.Proofs.WordRAM.Compile.MacroWord.Des (desCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComp (desSz desCode_length)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (SerIPre SerI)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.QueryCodec (NoNatTbl ValFlat SerKeep DesKeep
  serWrapTagPro serWrapEpi serWrapTagCode serWrapTagCode_length serWrapTagPro_exec
  SerWrapTagOut desWrapCode desWrapCode_length DesValFlatIn desValFlat)
open Computational.Proofs.WordRAM.Compile.QueryG (regD regQ qSeg1 qSeg3 qSeg1_length qSeg1_exec
  qSeg1_safe qSeg3_exec qSeg3_safe qSeg4_safe codeQuery codeQuery_length TailPre qEnc aEnc envHead
  envHead_cons framePre_head unpackWords_writeWords_take wordsAt_writeWords writeWords_below
  queryCfg_regs_ne queryCfg_regs_outLen)
open Computational.Proofs.WordRAM.Compile.QueryGN (qSeg3N codeQueryN codeQueryN_length qSeg3N_exec
  qSeg3N_safe queryPrimOKN_loose queryPrimOKN)
open Computational.Proofs.WordRAM.Compile.QueryTight (AGuardTagOK AGuardOK.atTag SerFHPre SerFHOK
  serWrapTagHeadroom serWrapTagStepTime desValFlatTDW monotone_desValFlatTDW
  packBits_length_le_div_add_one QueryTagCodeTight QueryCode.ofTagCodeTight QueryTagOKTight
  QueryTagOKTightV valFlatQueryTagCodeTight valFlatQueryTagCodeTightX queryPrimOK_loose_tightV)
open Computational.Proofs.WordRAM.Compile.ValFlatQuery (QueryTagOKLoose valFlatQueryTagCode
  valFlatQueryTagOKLoose)
open Computational.Proofs.WordRAM.Compile.LenGuard (lenGuardBlk lenGuardOK)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (capTag capTag_le capTag_of_le pqGuardD
  pqGuardK pqLenGuardBlk pqLenGuardBlk_length pqQueryTagCode pqLenGuardOK_gen pqLenGuardOK
  fsWordA_valFits wordCap_lt_two_pow TagSmall)
open Computational.Proofs.WordRAM.Compile.PqQueryTight (pqQueryTagCodeT)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (fsWordA)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryTagCode QueryCode)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere implWhere
  supportWhere_eq_support_simulateQ supportWhere_subset_support supportWhere_mono
  mem_supportWhere_bind)
open Computational.Proofs.WordRAM.Form1.PqTagCap (fsWordAg)
open Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds (faultLenGuardBlk faultLenGuardOK)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.DesCost (ndesTD ndesTD_mono)
open Computational.Proofs.WordRAM.Native.DesSlope (ndes_slope_cost ndesSlopeTD ndesSlopeTD_mono)
open Computational.Proofs.WordRAM.Native.BitsRdBase (wordsFor_mono)
open Computational.Proofs.WordRAM.Native.SerI (NSerI SerKeepN serKeepN_regFp_regQ nwSerCode
  nwSerCode_length wrConstSeq)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge nwRegs_regC_regQ
  regX_ne_regHp keep_regFp noListLay_of_layNoNat)
open Computational.Proofs.WordRAM.Native.PqQuerySer (PqIfaceQuerySer regQ_ge_13)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay sLay_layOK sLay_layW)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow InstrTouchedBelow
  InstrsTouchedBelow BlockTouched BlockExitsTouched simple_blockTouched simple_blockExitsTouched
  blockExitsTouched_seq_of_left runIn_some_mono_T)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (HaltOrExit outCfg runInOrHalt
  runInOrHaltK runInOrHalt_out runInOrHalt_deadline runInOrHalt_step runInOrHalt_eq_ite
  runInOrHalt_sub mem_runInOrHalt_inl_iff mem_supportWhere_obind BlockHaltTouchedWhere
  BlockExitsHaltTouchedWhere blockExitsHaltTouchedWhere_of_det simple_blockExitsHaltTouchedWhere
  blockExitsHaltTouchedWhere_seq CompHaltTouchedWhere CompOKGHT PrimOKCHT QueryCodeOKOnHT)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (DetBT DetBT.of_detB_blockTouched
  detBT_straight detBT_seq detBT_ite_true detBT_ite_false detBT_loop detBT_param detBT_point
  SerIT DesIPT SerFOKT DesFOKT serFlat_BT desValFlat_BT)
open Computational.Proofs.WordRAM.Compile.Touched.Native (NSerIT DesFOKNT nserPrefixed_t
  nserUnit_t nserBool_t nserNat_t nserBase_t nserProd_t nserOpt_t nserSum_t nwSer_serFOKT_of
  nwSer_serFOKT ndes_desFOKNT ndes_desFOKNT' wrBit_detBT wrConstSeq_detBT)

/-! ## 1. Answer-guard contracts (`AGuardTagHT`, `AGuardOKHT`) -/

section Guards

/-- Instructions that never touch memory and never execute `.halt` (`.const`, `.copy`, `.bin`,
`.jump`, `.branch`, `.rand`). -/
@[expose] def isControlOnly {r : Nat} : RAMInstr r → Bool
  | .const _ _ | .copy _ _ | .bin _ _ _ _ | .jump _ | .branch _ _ | .rand _ _ => true
  | _ => false

/-- Instructions that never touch memory on `.next` transitions (`isControlOnly` or `.halt`, since
`runIn` maps `.halt` to `pure none`). -/
@[expose] def isControlOrHalt {r : Nat} : RAMInstr r → Bool
  | .halt _ _ => true
  | i => isControlOnly i

section ControlLemmas

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}

theorem ramStep_next_touched_of_controlOrHalt {w : Nat} {M : RAMMacros} {p : RAMProgram r}
    {c c₁ : RAMCfg r} {instr : RAMInstr r} (hp : p[c.pc]? = some instr)
    (hctrl : isControlOrHalt instr = true)
    (hs : RAMStep.next c₁ ∈ support (ramStep (spec := spec) w M p c)) :
    c₁.touched = c.touched := by
  cases instr with
  | const d v =>
    simp only [ramStep, hp] at hs
    split_ifs at hs <;> simp at hs
    cases hs; rfl
  | copy d s =>
    simp only [ramStep, hp, support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hs
    subst hs; rfl
  | bin f d i j =>
    simp only [ramStep, hp] at hs
    split_ifs at hs <;> simp at hs
    cases hs; rfl
  | jump t =>
    simp only [ramStep, hp, support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hs
    subst hs; rfl
  | branch cnd t =>
    simp only [ramStep, hp, support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hs
    subst hs; rfl
  | rand d s =>
    simp only [ramStep, hp] at hs
    obtain ⟨v, -, hv⟩ := (mem_support_bind_iff _ _ _).1 hs
    split_ifs at hv <;> simp at hv
    cases hv; rfl
  | halt ptr len =>
    simp only [ramStep, hp] at hs
    split_ifs at hs <;> simp at hs
  | load _ _ | store _ _ | query _ _ _ _ | «macro» _ _ _ _ _ =>
    simp [isControlOrHalt, isControlOnly] at hctrl

/-- Any region `[o, o + blk.length)` consisting solely of `isControlOrHalt` instructions leaves
`c.touched` unchanged along every `some c'` outcome of `runIn` (`BlockTouched` with ceiling `0`). -/
theorem controlOrHalt_blockTouched {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o : Nat}
    (blk : List (RAMInstr r)) (hblk : BlockAt p o blk) (hctrl : blk.all isControlOrHalt = true) :
    BlockTouched (spec := spec) w M p o blk.length (fun _ => True) (fun _ => 0) := by
  suffices h : ∀ (Td : Nat) (c c' : RAMCfg r),
      some c' ∈ support (runIn (spec := spec) w M p o (o + blk.length) Td c) →
      c'.touched = c.touched by
    intro Td c c' _ hc' a ha
    rw [h Td c c' hc'] at ha
    simp at ha
  intro Td c
  induction hn : Td - c.time using Nat.strong_induction_on generalizing c with
  | _ _ ih =>
    intro c' hc'
    rw [runIn_eq_ite] at hc'
    split_ifs at hc' with hR hT
    · obtain ⟨s, hs, hk⟩ := (mem_support_bind_iff _ _ _).1 hc'
      cases s with
      | next c₁ =>
        simp only [runInK] at hk
        split_ifs at hk with ht
        · obtain ⟨hst, -⟩ := mem_support_ramStep_of_ramStepWithin w M Td p c c₁ hs
          have hidx : c.pc - o < blk.length := by simp only [InR] at hR; omega
          have hp : p[c.pc]? = some blk[c.pc - o] := by
            have hb := hblk (c.pc - o) hidx
            rw [show o + (c.pc - o) = c.pc by simp only [InR] at hR; omega] at hb
            simpa [List.getElem?_eq_getElem hidx] using hb
          have hci : isControlOrHalt blk[c.pc - o] = true :=
            List.all_eq_true.1 hctrl blk[c.pc - o] (List.getElem_mem hidx)
          have htc₁ := ramStep_next_touched_of_controlOrHalt hp hci hst
          exact (ih (Td - c₁.time) (by omega) c₁ rfl c' hk).trans htc₁
        · simp at hk
      | halt _ _ => simp [runInK] at hk
      | fault => simp [runInK] at hk
    · simp at hc'
    · simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'
      subst hc'; rfl

end ControlLemmas

/-- **Per-tag halt-aware answer-guard contract (`AGuardTagHT`)**: bundles `AGuardTagOK` with:
* zero new touched cells (`ceiling 0`) on accepted answers (`A g x y`) along `supportWhere P`, and
* no `some res` outcome (`neither .inl` nor `.inr`) on rejected answers (`¬ A g x y`) along
  `supportWhere P`. -/
@[expose] def AGuardTagHT {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w : Nat) (M : RAMMacros) (A : AnsPred I)
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (g : I.Tag) (p : RAMProgram numRegs) (o len : Nat) (qlen out outLen : Fin numRegs)
    (tG : Nat → Nat) : Prop :=
  AGuardTagOK w M A g p o len qlen out outLen tG ∧
  ∀ (x : (I.dom g).denote) (y : (I.cod g).denote), P ⟨g, x⟩ y →
    (A g x y → BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p o len
      (fun c => AnsBits w out outLen c (aEnc I g x y) ∧
        c.data.regs qlen = (qEnc I g x).length) (fun _ => 0)) ∧
    (¬ A g x y → ∀ (Td : Nat) (c : RAMCfg numRegs),
      c.pc = o → AnsBits w out outLen c (aEnc I g x y) →
      c.data.regs qlen = (qEnc I g x).length →
      ∀ res, some res ∉ supportWhere P (runInOrHalt (spec := wireSpec I) w M p o (o + len) Td c))

theorem AGuardTagHT.mono_P {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    {P P' : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    (hPP : ∀ q a, P' q a → P q a)
    {w : Nat} {M : RAMMacros} {A : AnsPred I}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {g : I.Tag} {p : RAMProgram numRegs} {o len : Nat} {qlen out outLen : Fin numRegs}
    {tG : Nat → Nat} (h : AGuardTagHT P w M A g p o len qlen out outLen tG) :
    AGuardTagHT P' w M A g p o len qlen out outLen tG :=
  ⟨h.1, fun x y hP' =>
    ⟨fun hA => ((h.2 x y (hPP _ _ hP')).1 hA).mono_P hPP,
     fun hnA Td c hpc hAns hq res hres =>
      (h.2 x y (hPP _ _ hP')).2 hnA Td c hpc hAns hq res (supportWhere_mono hPP _ hres)⟩⟩

open Classical in
/-- **`AGuardTagHT` depends on `A` only at tag `g`** (transfers tag-local guards to global `A`). -/
theorem AGuardTagHT.iff_tag {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : Nat} {M : RAMMacros} {A_g A : AnsPred I}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {g : I.Tag} {p : RAMProgram numRegs} {o len : Nat} {qlen out outLen : Fin numRegs}
    {tG : Nat → Nat} (hAg : ∀ x y, A_g g x y ↔ A g x y)
    (h : AGuardTagHT P w M A_g g p o len qlen out outLen tG) :
    AGuardTagHT P w M A g p o len qlen out outLen tG := by
  refine ⟨fun x y {ι spec} _ _ => ?_, fun x y hP => ?_⟩
  · obtain ⟨gG, hGB⟩ := h.1 x y (spec := spec)
    exact ⟨gG, hGB.congr_f (fun c _ => by simp [hAg x y])⟩
  · exact ⟨fun hA => (h.2 x y hP).1 ((hAg x y).2 hA),
      fun hnA => (h.2 x y hP).2 (mt (hAg x y).1 hnA)⟩

open Classical in
/-- Any `AGuardTagOK` block built from `isControlOrHalt` instructions (e.g. `lenGuardBlk`)
satisfies `AGuardTagHT P` whenever `P` implies `A` at tag `g`. -/
theorem aGuardTagHT_of_controlOrHalt {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : Nat} {M : RAMMacros} {A : AnsPred I}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {g : I.Tag} {p : RAMProgram numRegs} {o : Nat} (blk : List (RAMInstr numRegs))
    {qlen out outLen : Fin numRegs} {tG : Nat → Nat}
    (hOK : AGuardTagOK w M A g p o blk.length qlen out outLen tG)
    (hblk : BlockAt p o blk) (hctrl : blk.all isControlOrHalt = true)
    (hPA : ∀ x y, P ⟨g, x⟩ y → A g x y) :
    AGuardTagHT P w M A g p o blk.length qlen out outLen tG := by
  refine ⟨hOK, fun x y hP => ⟨fun hAy => ?_, fun hnA => absurd (hPA x y hP) hnA⟩⟩
  obtain ⟨gG, hGB⟩ := hOK x y (spec := wireSpec I)
  exact blockExitsHaltTouchedWhere_of_det
    (hGB.congr_f (f' := fun c => pure (some (gG c))) (fun _ _ => by simp [hAy]))
    ((controlOrHalt_blockTouched (spec := wireSpec I) blk hblk hctrl).mono
      (fun _ _ _ => trivial) (fun _ _ _ => le_rfl))
    (fun _ _ hc => hc)

theorem lenGuardBlk_controlOrHalt (o B : Nat) (qlen outLen d k : Fin numRegs) :
    (lenGuardBlk o B qlen outLen d k).all isControlOrHalt = true := rfl

/-- **`lenGuardBlk` satisfies `AGuardTagHT P`** at tag `g` whenever `P ⟨g, x⟩ y → A g x y`. -/
theorem lenGuardTagOK_HT {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : Nat} {M : RAMMacros} {A : AnsPred I}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {g : I.Tag} {p : RAMProgram numRegs} {o B : Nat} {qlen out outLen d k : Fin numRegs}
    (ansLen : ∀ g' : I.Tag, (I.dom g').denote → (I.cod g').denote → Nat)
    (hA : ∀ g' x y, A g' x y ↔ ansLen g' x y ≤ B)
    (hsplit : ∀ g' x y, (aEnc I g' x y).length = (qEnc I g' x).length + ansLen g' x y)
    (hB : Fits w B) (hblk : BlockAt p o (lenGuardBlk o B qlen outLen d k))
    (hdk : d ≠ k) (hfp : regFp ≠ d ∧ regFp ≠ k) (hhp : regHp ≠ d ∧ regHp ≠ k)
    (hout : out ≠ d ∧ out ≠ k) (hol : outLen ≠ d ∧ outLen ≠ k) (hql : qlen ≠ d ∧ qlen ≠ k)
    (hPA : ∀ x y, P ⟨g, x⟩ y → A g x y) :
    AGuardTagHT P w M A g p o 5 qlen out outLen (fun _ => 4) :=
  aGuardTagHT_of_controlOrHalt P (lenGuardBlk o B qlen outLen d k)
    (AGuardOK.atTag (lenGuardOK ansLen hA hsplit hB hblk hdk hfp hhp hout hol hql) g)
    hblk (lenGuardBlk_controlOrHalt o B qlen outLen d k) hPA

end Guards

/-! ## 2. Core query compilers (`QueryG`, `QueryGN`, `QueryTight`) -/

section CoreCompilers

/-- **Argument-relativized halt-aware primitive block contract (`PrimOKCOnHT`)**: requires
`CompOKGAt` and `BlockHaltTouchedWhere P` only on head arguments `x` satisfying `Qx x`. -/
@[expose] def PrimOKCOnHT {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {d u : Ty S} (Qx : d.denote → Prop) (w : Nat) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I) (g : Gen) (len req : Nat)
    (cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u) (Y : d.denote → Nat) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧
  ∀ Δ : List (Ty S), ∃ time : Env (d :: Δ) → Nat, (∀ x ρ, time (.cons x ρ) ≤ Y x) ∧
    ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o : Nat), req ≤ room →
      BlockAt p o (g offs dst o) → ∀ (x : d.denote), Qx x → ∀ (ρ : Env Δ) (hb : Nat),
        (∃ F, CompOKGAt w M enc A p o len (cmP Δ) offs dst room time (.cons x ρ) hb F) ∧
        BlockHaltTouchedWhere (spec := wireSpec I) P w M p o len
          (fun c => FramePre w enc (.cons x ρ) offs hb dst room (time (.cons x ρ)) c ∧
            compFitsW w enc A (cmP Δ) (.cons x ρ))
          (fun c => c.data.regs regHp + time (.cons x ρ))

theorem PrimOKCOnHT.mono_time {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {d u : Ty S} {Qx : d.denote → Prop} {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {g : Gen} {len req : Nat}
    {cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u} {Y Y' : d.denote → Nat}
    (h : PrimOKCOnHT P Qx w M enc A g len req cmP Y) (hY : ∀ x, Y x ≤ Y' x) :
    PrimOKCOnHT P Qx w M enc A g len req cmP Y' :=
  ⟨h.1, fun Δ =>
    let ⟨time, hb, ok⟩ := h.2 Δ
    ⟨time, fun x ρ => (hb x ρ).trans (hY x), ok⟩⟩

theorem PrimOKCHT.toOn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {d u : Ty S} {Qx : d.denote → Prop} {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {g : Gen} {len req : Nat}
    {cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u} {Y : d.denote → Nat}
    (h : PrimOKCHT P w M enc A g len req cmP Y) :
    PrimOKCOnHT P Qx w M enc A g len req cmP Y := by
  refine ⟨h.1, fun Δ => ?_⟩
  obtain ⟨time, hb, ok⟩ := h.2 Δ
  refine ⟨time, hb, fun p offs dst room o hr hblk x _ ρ hb0 => ?_⟩
  have hok := ok p offs dst room o hr hblk
  exact ⟨hok.1 (.cons x ρ) hb0, hok.2 (.cons x ρ) hb0⟩

/-- Argument-relativized halt-aware `QueryCode` hypothesis (`QueryCodeOKArgOn` + `PrimOKCOnHT P`). -/
@[expose] def QueryCodeOKArgOnHT {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (B : Nat) (U : (g : I.Tag) → (I.dom g).denote → Prop)
    (qc : QueryCode I) : Prop :=
  ∀ g, PrimOKCOnHT (O := O) P (U g) w M enc A (qc.gQ g) (qc.lQ g) (qc.rQ g)
    (fun _ => Comp.query g (.var .zero)) (fun x => B * I.qCost g + qc.XQ g x)

theorem QueryCodeOKOnHT.toArgOn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {B : Nat} {U : I.Tag → Prop} {qc : QueryCode I}
    (hlen : ∀ g offs dst o, (qc.gQ g offs dst o).length = qc.lQ g)
    (h : QueryCodeOKOnHT (O := O) P w M enc A B U qc) :
    QueryCodeOKArgOnHT (O := O) P w M enc A B (fun g _ => U g) qc := by
  intro g
  by_cases hg : U g
  · exact PrimOKCHT.toOn (h g hg)
  · exact ⟨hlen g, fun _ =>
      ⟨fun _ => 0, fun _ _ => Nat.zero_le _,
       fun _ _ _ _ _ _ _ _ hx => absurd hx hg⟩⟩

theorem mem_supportWhere_query_inr {ι : Type} {spec : OracleSpec ι}
    (P : ∀ q : spec.Domain, spec.Range q → Prop) (q : spec.Domain) (a : spec.Range q) :
    a ∈ supportWhere P
      (query (spec := unifSpec + spec) (.inr q) : OracleComp (unifSpec + spec) (spec.Range q)) ↔
      P q a := by
  change (a ∈ ⋃ (y : spec.Range q) (_ : P q y),
    supportWhere P (pure y : OracleComp (unifSpec + spec) (spec.Range q))) ↔ P q a
  simp

theorem queryCfg_touchedBelow {ι : Type} {spec : OracleSpec ι}
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {r w B : Nat}
    {c : RAMCfg r} {ptr len out outLen : Fin r} {q : spec.Domain} {a : spec.Range q}
    (h1 : c.data.regs ptr + wordsFor w (c.data.regs len) ≤ B)
    (h2 : c.data.regs out +
      (packBits w (BitCodec.encode (⟨q, a⟩ : Σ q' : spec.Domain, spec.Range q'))).length ≤ B) :
    TouchedBelow B c (queryCfg w c ptr len out outLen q a) := by
  intro x hx
  simp only [queryCfg, Finset.mem_sdiff, Finset.mem_union, Finset.mem_Ico] at hx
  rcases hx with ⟨(hcx | hx1) | hx2, hnc⟩
  · exact absurd hcx hnc
  · omega
  · omega

section TailAndHead

variable {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

theorem queryTailN_exitsHT
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {p : RAMProgram numRegs} {oG lG lD hb dst : Nat} {tG tD : Nat → Nat}
    (hw : 0 < w) (g : I.Tag) (x : (I.dom g).denote) (a : (I.cod g).denote)
    (hP : P ⟨g, x⟩ a) (hA : A g x a)
    (hG : AGuardTagHT P w M A g p oG lG regQ regC regT tG)
    (hS3 : BlockAt p (oG + lG) qSeg3N)
    {Keep : Fin numRegs → Prop} (hKfp : Keep regFp) {In : List Bool → (I.cod g).denote → Prop}
    (hD : DesFOKNT (spec := wireSpec I) w M enc p (oG + (lG + 4)) lD hb regC regQ regT regX Keep
      (I.cod g) tD In)
    (hS4 : BlockAt p (oG + (lG + 4 + lD)) (storeSlot regX regD dst))
    (bs : List Bool) (hIn : In bs a)
    (hsplit : aEnc I g x a = qEnc I g x ++ bs) :
    BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p oG (lG + 4 + lD + 3)
      (TailPre w (aEnc I g x a) (qEnc I g x) hb dst (tD bs.length))
      (fun qc => qc.data.regs regC + (aEnc I g x a).length + tD bs.length) := by
  have hlen : (aEnc I g x a).length = (qEnc I g x).length + bs.length := by
    rw [hsplit, List.length_append]
  have hPk : (packBits w (aEnc I g x a)).length ≤ (aEnc I g x a).length :=
    DslWordCodecProofs.packBits_length_le hw _
  obtain ⟨gG, hGB⟩ := hG.1 x a (spec := wireSpec I)
  have hGS := block_mono (hGB.congr_f (f' := fun c => pure (some (gG c)))
      (fun _ _ => by simp [hA]))
    (Pre' := TailPre w (aEnc I g x a) (qEnc I g x) hb dst (tD bs.length))
    (Post' := fun c c' => (c' = gG c ∧ c'.data.mem = c.data.mem ∧
      c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
      c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
      c'.data.regs regQ = c.data.regs regQ) ∧
      TailPre w (aEnc I g x a) (qEnc I g x) hb dst (tD bs.length) c)
    (fun c _ hc => ⟨hc.1, hc.2.1⟩) (fun _ _ _ hc _ h => ⟨⟨h.1, h.2.2⟩, hc⟩) le_rfl
  have hGT : BlockHaltTouchedWhere (spec := wireSpec I) P w M p oG lG
      (TailPre w (aEnc I g x a) (qEnc I g x) hb dst (tD bs.length)) (fun _ => 0) :=
    (((hG.2 x a hP).1 hA).mono (fun _ _ hc => ⟨hc.1, hc.2.1⟩)
      (fun _ _ _ => le_rfl)).toBlockHaltTouchedWhere
  have hS3_spec := straight_spec (spec := wireSpec I) w M p qSeg3N (oG + lG) hS3
  have hS3_tch := simple_blockExitsHaltTouchedWhere (spec := wireSpec I) (P := P) (w := w) (M := M)
    (p := p) qSeg3N (Pre := fun _ => True) (B := fun _ => 0) hS3 rfl
    (fun _ _ _ => by simp [qSeg3N, InstrsTouchedBelow, InstrTouchedBelow])
  have h12_spec := det_seq hGS hS3_spec (fun _ _ _ _ h => by
    obtain ⟨⟨-, _, _, hhp, hC, hT, _⟩, ⟨hTl, _, _⟩, _, hC0, _, _, _, hFit⟩ := h
    exact qSeg3N_safe _ (by omega) (Phase.fits_mono (by omega) hFit))
  have h12_tch := blockExitsHaltTouchedWhere_seq hGS hGT hS3_tch
    (fun _ _ h => h) (fun _ _ _ => le_rfl)
    (fun _ _ _ _ _ _ _ => ⟨trivial, le_rfl⟩)
  obtain ⟨gD, hDB⟩ := hD.1 (qEnc I g x) bs a hIn
  have hDT := blockExitsHaltTouchedWhere_of_det (P := P) hDB (hD.2 (qEnc I g x) bs a hIn)
    (fun _ _ hc => hc)
  have h123_spec := det_seq h12_spec hDB (fun c _ _ _ h => by
    obtain ⟨⟨⟨-, hm, _, hhp, hC, hT, hQ⟩, ⟨hTl, hW, _⟩, hQ0, _, hb0, _, _, hFit⟩, -, -⟩ := h
    obtain ⟨hHp3, hC3, hT3, hQ3, -, hM3⟩ := qSeg3N_exec (gG c)
    refine ⟨by rw [hQ3, hQ, hQ0], by rw [hT3, hT, hQ, hQ0, hTl]; omega,
      by rw [hM3, hC3, hm, hC, ← hsplit]; exact hW,
      by rw [hC3, hHp3, hC, hT, hTl, ← hsplit]; omega, hb0,
      by rw [hHp3, hC, hT]; omega, by rw [hHp3, hC, hT, hTl]; exact hFit⟩)
  have h123_tch := blockExitsHaltTouchedWhere_seq h12_spec h12_tch.toBlockHaltTouchedWhere hDT
    (fun _ _ h => h) (fun _ _ _ => Nat.zero_le _)
    (fun c c₂ _ _ _ _ h => by
      obtain ⟨⟨⟨-, hm, _, hhp, hC, hT, hQ⟩, ⟨hTl, hW, _⟩, hQ0, _, hb0, _, _, hFit⟩, rfl, -⟩ := h
      obtain ⟨hHp3, hC3, hT3, hQ3, -, hM3⟩ := qSeg3N_exec (gG c)
      exact ⟨⟨by rw [hQ3, hQ, hQ0], by rw [hT3, hT, hQ, hQ0, hTl]; omega,
        by rw [hM3, hC3, hm, hC, ← hsplit]; exact hW,
        by rw [hC3, hHp3, hC, hT, hTl, ← hsplit]; omega, hb0,
        by rw [hHp3, hC, hT]; omega, by rw [hHp3, hC, hT, hTl]; exact hFit⟩,
        by rw [hHp3, hC, hT, hTl]⟩)
  have hS4_tch := simple_blockExitsHaltTouchedWhere (spec := wireSpec I) (P := P) (w := w) (M := M)
    (p := p) (storeSlot regX regD dst)
    (Pre := fun c₃ => c₃.data.regs regFp + dst < c₃.data.regs regHp)
    (B := fun c₃ => c₃.data.regs regHp) hS4 rfl
    (fun _ _ hlt => by
      simp [storeSlot, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set, RAMBinOp.eval,
        Function.update, regD, regFp, regHp] at hlt ⊢; omega)
  have h1234 := blockExitsHaltTouchedWhere_seq h123_spec h123_tch.toBlockHaltTouchedWhere hS4_tch
    (fun _ _ h => h) (fun _ _ _ => le_rfl)
    (fun c c₃ _ _ _ _ h => by
      obtain ⟨⟨⟨⟨-, _, hfp, _, hC, hT, _⟩, ⟨hTl, _, _⟩, _, _, _, hbhp, hfd, _⟩, _, -⟩,
        rfl, _, hle, hle', _, _, hK⟩ := h
      obtain ⟨hHp3, -, -, -, hFp3, -⟩ := qSeg3N_exec (gG c)
      have hfp3 : (gD (execs qSeg3N (gG c))).data.regs regFp = c.data.regs regFp := by
        rw [hK _ hKfp, hFp3, hfp]
      exact ⟨by rw [hfp3]; rw [hHp3, hC, hT] at hle; omega,
        by rw [hHp3, hC, hT, hTl] at hle'; exact hle'⟩)
  simpa [qSeg3N, storeSlot, Nat.add_assoc] using h1234

/-- **Unified `.query` + tail `BlockExitsHaltTouchedWhere` splitter** on `[oQ, oQ + (1 + lK))`:
given `p[oQ]? = some (.query regHp regQ regC regT)` decoding to `⟨g, x⟩`, an `AGuardTagHT P` guard
on `[oQ + 1, oQ + 1 + lG)` (`lG ≤ lK`) rejecting `¬ A g x a` along `supportWhere P`, and a tail
`BlockExitsHaltTouchedWhere P` on `[oQ + 1, oQ + 1 + lK)` for good answers (`A g x a`), every
`some res ∈ supportWhere P (runInOrHalt ...)` satisfies `TouchedBelow (B c) c (outCfg res)`. -/
theorem queryAfterHead_exitsHT
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : Nat} {M : RAMMacros} {A : AnsPred I} {p : RAMProgram numRegs}
    {oQ lG lK : Nat} {tG : Nat → Nat} {PreQ : RAMCfg numRegs → Prop}
    {g : I.Tag}
    {PreK : (I.cod g).denote → RAMCfg numRegs → Prop}
    {BK : (I.cod g).denote → RAMCfg numRegs → Nat}
    {B : RAMCfg numRegs → Nat}
    (x : (I.dom g).denote)
    (hlGK : lG ≤ lK)
    (hIQ : p[oQ]? = some (.query regHp regQ regC regT))
    (hfit : ∀ c, PreQ c → Fits w (c.data.regs regHp + wordsFor w (c.data.regs regQ)))
    (hin : ∀ c, PreQ c → ∃ rest, queryIn (spec := wireSpec I) w c regHp regQ = some (⟨g, x⟩, rest))
    (hqlen : ∀ c, PreQ c → c.data.regs regQ = (qEnc I g x).length)
    (hG : AGuardTagHT P w M A g p (oQ + 1) lG regQ regC regT tG)
    (hK : ∀ a, P ⟨g, x⟩ a → A g x a →
      BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (oQ + 1) lK (PreK a) (BK a))
    (hqTch : ∀ c a, c.pc = oQ → PreQ c → P ⟨g, x⟩ a → A g x a →
      c.data.regs regHp + wordsFor w (c.data.regs regQ) ≤ B c ∧
      c.data.regs regC + (packBits w (aEnc I g x a)).length ≤ B c)
    (hpreK : ∀ c a, c.pc = oQ → PreQ c → P ⟨g, x⟩ a → A g x a →
      let qc := queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a
      PreK a qc ∧ BK a qc ≤ B c) :
    BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p oQ (1 + lK) PreQ B := by
  intro Td c res hpc hc hres
  have hR : InR oQ (oQ + (1 + lK)) c.pc := by simp only [InR]; omega
  by_cases hTd : c.time < Td
  · rw [runInOrHalt_step w M p oQ (oQ + (1 + lK)) Td c hR hTd] at hres
    unfold ramStepWithin at hres
    rw [show p[c.pc]? = some (.query regHp regQ regC regT) from hpc ▸ hIQ] at hres
    dsimp only at hres
    split_ifs at hres with hpreT
    · obtain ⟨rest, hq⟩ := hin c hc
      rw [ramStep_query w M c regHp regQ regC regT p (hpc ▸ hIQ),
        ite_eq_left (hfit c hc), hq] at hres
      simp only [bind_assoc] at hres
      obtain ⟨a, haQ, hk⟩ := (mem_supportWhere_bind P).1 hres
      have hPa : P ⟨g, x⟩ a := (mem_supportWhere_query_inr P ⟨g, x⟩ a).1 haQ
      split_ifs at hk with hok'
      · rw [pure_bind] at hk
        dsimp only at hk
        set qc := queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a
        split_ifs at hk with hqcT
        · rw [pure_bind] at hk
          simp only [runInOrHaltK] at hk
          split_ifs at hk with htt
          · have hpc1 : qc.pc = oQ + 1 := by simp [qc, queryCfg, hpc]
            by_cases ha : A g x a
            · obtain ⟨htch1, htch2⟩ := hqTch c a hpc hc hPa ha
              have tQ : TouchedBelow (B c) c qc := queryCfg_touchedBelow htch1 htch2
              obtain ⟨hPK, hBK⟩ := hpreK c a hpc hc hPa ha
              rw [runInOrHalt_sub (spec := wireSpec I) w M p
                (a := oQ + 1) (b := oQ + 1 + lK) Td ⟨by omega, by omega⟩ qc] at hk
              obtain ⟨r₁, hr₁, hcont⟩ := (mem_supportWhere_obind P).1 hk
              obtain ⟨hex₁, tK⟩ := hK a hPa ha Td qc r₁ hpc1 hPK hr₁
              cases r₁ with
              | inr oc =>
                simp only [Form1.RestrictSupport.supportWhere_pure, Set.mem_singleton_iff,
                  Option.some.injEq] at hcont
                cases hcont
                exact ⟨fun _ h => (by cases h), tQ.trans (tK.mono hBK)⟩
              | inl c₃ =>
                dsimp only at hcont tK
                have hpc₃ := hex₁ c₃ rfl
                rw [runInOrHalt_out w M p oQ (oQ + (1 + lK)) Td c₃
                  (by simp only [InR]; omega)] at hcont
                simp only [Form1.RestrictSupport.supportWhere_pure, Set.mem_singleton_iff,
                  Option.some.injEq] at hcont
                cases hcont
                exact ⟨fun _ h => by cases h; omega, tQ.trans (tK.mono hBK)⟩
            · exfalso
              rw [runInOrHalt_sub (spec := wireSpec I) w M p
                (a := oQ + 1) (b := oQ + 1 + lG) Td ⟨by omega, by omega⟩ qc] at hk
              obtain ⟨r₁, hr₁, -⟩ := (mem_supportWhere_obind P).1 hk
              have hne : ∀ i : Fin numRegs, i ≠ regT → qc.data.regs i = c.data.regs i :=
                fun _ hi => queryCfg_regs_ne hi
              have hAns : AnsBits w regC regT qc (aEnc I g x a) :=
                ⟨queryCfg_regs_outLen,
                 by rw [hne regC (by decide)]; exact wordsAt_writeWords _ _ _,
                 by rw [hne regC (by decide)]; exact hok'.2⟩
              have hql : qc.data.regs regQ = (qEnc I g x).length := by
                rw [hne regQ (by decide)]; exact hqlen c hc
              exact (hG.2 x a hPa).2 ha Td qc hpc1 hAns hql r₁ hr₁
          · simp at hk
        · simp [runInOrHaltK] at hk
      · rw [pure_bind] at hk; simp [runInOrHaltK] at hk
    · simp [runInOrHaltK] at hres
  · rw [runInOrHalt_deadline w M p oQ (oQ + (1 + lK)) Td c hR hTd] at hres
    simp at hres

open Classical in
/-- **Suffix-tight single-argument halt-aware touched bound for `QueryGN.codeQueryN`**. -/
theorem codeQueryN_haltTouched_at_suf
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} (hw : 0 < w) (g : I.Tag)
    {serC guardC desC : Nat → List (RAMInstr numRegs)} {lS lG lD : Nat}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {tS L Lsuf : (I.dom g).denote → Nat} {tG tD : Nat → Nat}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : Nat → List Nat → (I.dom g).denote → Prop}
    {p : RAMProgram numRegs} {offs : Slots} {dst room o hb : Nat} (hroom : 1 ≤ room)
    (hblk : BlockAt p o (codeQueryN serC guardC desC lS lG offs dst o))
    {Δ : List (Ty S)} (x : (I.dom g).denote) (ρ' : Env Δ) (Y : Nat)
    (hSer : SerFOKT (spec := wireSpec I) w M enc p (o + 4) lS hb regX regC regQ KeepS
      (I.dom g) tS OutS)
    (hOutX : ∀ n ws, OutS n ws x →
      ws.length = (packBits w (qEnc I g x)).length ∧
      n = (qEnc I g x).length ∧
      ∃ rest, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
        ((ws.flatMap (wordBits w)).take n) = some (⟨g, x⟩, rest))
    (hG : AGuardTagHT P w M A g p (o + (4 + lS) + 1) lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : DesFOKNT (spec := wireSpec I) w M enc p (o + (4 + lS) + 1 + (lG + 4)) lD hb
      regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ y, A g x y → ∃ bs, In bs y ∧ bs.length ≤ Lsuf x ∧ aEnc I g x y = qEnc I g x ++ bs)
    (hL : ∀ y, A g x y → (aEnc I g x y).length ≤ L x)
    (hmD : Monotone tD)
    (hY : 2 * tS x + L x + tG (L x) + tD (Lsuf x) + 12 ≤ Y) :
    BlockHaltTouchedWhere (spec := wireSpec I) P w M p o (lS + lG + lD + 12)
      (fun c => FramePre w enc (.cons x ρ') offs hb dst room Y c ∧
        compFitsW w enc A (Comp.query g (.var .zero) : Comp O I (_ :: _) _) (.cons x ρ'))
      (fun c => c.data.regs regHp + Y) := by
  have hoG : o + 4 + lS + 1 = o + (4 + lS) + 1 := by omega
  simp only [codeQueryN] at hblk
  rw [hoG] at hblk
  have hB1 : BlockAt p o (qSeg1 (offs.headD 0)) := hblk.left.left.left.left.left.left
  have hBQ : BlockAt p (o + (4 + lS)) [.query regHp regQ regC regT] := blockAt_cast _
    hblk.left.left.left.left.right (by simp [qSeg1, loadSlot, hlS]; omega)
  have hB3 : BlockAt p (o + (4 + lS) + 1 + lG) qSeg3N := blockAt_cast _
    hblk.left.left.right (by simp [qSeg1, loadSlot, hlS, hlG]; omega)
  have hB4 : BlockAt p (o + (4 + lS) + 1 + (lG + 4 + lD)) (storeSlot regX regD dst) :=
    blockAt_cast _ hblk.right (by simp [qSeg1, qSeg3N, loadSlot, hlS, hlG, hlD]; omega)
  have hIQ : p[o + (4 + lS)]? = some (.query regHp regQ regC regT) := by
    simpa using hBQ 0 (by simp)
  have key : ∀ a : (I.cod g).denote, ∃ bs : List Bool, A g x a → In bs a ∧ bs.length ≤ Lsuf x ∧
      aEnc I g x a = qEnc I g x ++ bs := fun a =>
    if ha : A g x a then let ⟨bs, h⟩ := hsplitN a ha; ⟨bs, fun _ => h⟩
    else ⟨[], fun h => absurd h ha⟩
  choose bsf hbsf using key
  have hbsL : ∀ a, A g x a → (bsf a).length ≤ Lsuf x := fun a ha => (hbsf a ha).2.1
  have hH1 := straight_spec (spec := wireSpec I) w M p (qSeg1 (offs.headD 0)) o hB1
  rw [qSeg1_length] at hH1
  obtain ⟨gS, hSB⟩ := hSer.1 x
  have hH_spec := det_seq (block_mono hH1
      (Pre' := FramePre w enc (.cons x ρ') offs hb dst room Y)
      (Post' := fun c c' => c' = execs (qSeg1 (offs.headD 0)) c ∧
        FramePre w enc (.cons x ρ') offs hb dst room Y c)
      (fun c _ hc => by
        obtain ⟨-, hk⟩ := framePre_head hc
        obtain ⟨-, -, -, hwin, hbhp, hfit, -⟩ := hc
        exact qSeg1_safe _ c (Phase.fits_mono (by omega) hfit))
      (fun _ _ _ hc _ h => ⟨h, hc⟩) le_rfl) hSB
    (fun c _ hc _ _ => by
      obtain ⟨hR, -⟩ := framePre_head hc
      obtain ⟨-, -, -, -, -, hfit, -⟩ := hc
      obtain ⟨hX, hC, hHp, -, hM⟩ := qSeg1_exec (offs.headD 0) c
      exact ⟨by rw [hX, hHp, hM]; exact hR, by rw [hC, hHp],
        by rw [hC]; exact Phase.fits_mono (by omega) hfit⟩)
  have hB1_tch := simple_blockExitsHaltTouchedWhere (spec := wireSpec I) (P := P) (w := w) (M := M)
    (p := p) (qSeg1 (offs.headD 0))
    (Pre := FramePre w enc (.cons x ρ') offs hb dst room Y)
    (B := fun c => c.data.regs regHp + Y) hB1 rfl
    (fun c _ hc => by
      obtain ⟨-, hk⟩ := framePre_head hc
      obtain ⟨-, -, _, hwin, hbhp, _, -⟩ := hc
      dsimp only [List.headD] at hk ⊢
      simp [qSeg1, loadSlot, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set,
        RAMBinOp.eval, Function.update, regD, regFp, regHp] at hk hwin hbhp ⊢; omega)
  have hBS_tch := blockExitsHaltTouchedWhere_of_det (P := P) hSB (hSer.2 x) (fun _ _ h => h)
  have hH_tch := blockExitsHaltTouchedWhere_seq
    (block_mono hH1
      (Pre' := FramePre w enc (.cons x ρ') offs hb dst room Y)
      (Post' := fun c c' => c' = execs (qSeg1 (offs.headD 0)) c ∧
        FramePre w enc (.cons x ρ') offs hb dst room Y c)
      (fun c _ hc => by
        obtain ⟨-, hk⟩ := framePre_head hc
        obtain ⟨-, -, -, hwin, hbhp, hfit, -⟩ := hc
        exact qSeg1_safe _ c (Phase.fits_mono (by omega) hfit))
      (fun _ _ _ hc _ h => ⟨h, hc⟩) le_rfl)
    hB1_tch.toBlockHaltTouchedWhere hBS_tch
    (fun _ _ h => h) (fun _ _ _ => le_rfl)
    (fun c c₁ _ hc _ _ ⟨e1, _⟩ => by
      subst c₁
      obtain ⟨hR, -⟩ := framePre_head hc
      obtain ⟨-, -, -, -, -, hfit, -⟩ := hc
      obtain ⟨hX, hC, hHp, -, hM⟩ := qSeg1_exec (offs.headD 0) c
      exact ⟨⟨by rw [hX, hHp, hM]; exact hR, by rw [hC, hHp],
        by rw [hC]; exact Phase.fits_mono (by omega) hfit⟩, by rw [hC]; omega⟩)
  let PreQ : RAMCfg numRegs → Prop := fun c =>
    (∃ mem0 ws, OutS (c.data.regs regQ) ws x ∧
      c.data.mem = writeWords mem0 (c.data.regs regHp) ws) ∧
    c.data.regs regQ = (qEnc I g x).length ∧
    c.data.regs regC = c.data.regs regHp + (packBits w (qEnc I g x)).length ∧
    (packBits w (qEnc I g x)).length ≤ tS x ∧
    0 < hb ∧ hb ≤ c.data.regs regHp ∧
    c.data.regs regFp + dst < hb ∧ Fits w (c.data.regs regHp + Y)
  have hTail : ∀ a, P ⟨g, x⟩ a → A g x a →
      BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (o + (4 + lS) + 1)
        (lG + 4 + lD + 3)
        (TailPre w (aEnc I g x a) (qEnc I g x) hb dst (tD (bsf a).length))
        (fun qc => qc.data.regs regC + (aEnc I g x a).length + tD (bsf a).length) :=
    fun a hPa ha => queryTailN_exitsHT hw g x a hPa ha hG hB3 hKD hD hB4 (bsf a)
      (hbsf a ha).1 (hbsf a ha).2.2
  have hne : ∀ (c : RAMCfg numRegs) (a : (I.cod g).denote) (i : Fin numRegs), i ≠ regT →
      (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a).data.regs i =
        c.data.regs i := fun _ _ _ hi => queryCfg_regs_ne hi
  have hQH := queryAfterHead_exitsHT (PreQ := PreQ) (B := fun c => c.data.regs regHp + Y) x
    (by omega) hIQ
    (fun c ⟨_, hQ, _, hle, _, _, _, hF⟩ => by
      rw [hQ, ← DslWordCodecProofs.packBits_length hw]
      exact Phase.fits_mono (by omega) hF)
    (fun c ⟨⟨_, ws, hO, hm⟩, hQ, _⟩ => by
      obtain ⟨hwsl, _, rest, hdec⟩ := hOutX _ _ hO
      have hwf : wordsFor w (c.data.regs regQ) = ws.length := by
        rw [hQ, ← DslWordCodecProofs.packBits_length hw, hwsl]
      refine ⟨rest, ?_⟩
      unfold queryIn; rw [hm, unpackWords_writeWords_take _ _ _ hwf]; exact hdec)
    (fun _ hc => hc.2.1)
    hG hTail
    (fun c a _ ⟨_, hQ, hC, hle, _⟩ _ ha => by
      have h1 := hL a ha
      have h2 := DslWordCodecProofs.packBits_length_le hw (aEnc I g x a)
      rw [hQ, ← DslWordCodecProofs.packBits_length hw, hC]
      exact ⟨by omega, by omega⟩)
    (fun c a _ ⟨_, hQ, hC, hle, h0, hbhp, hfd, hF⟩ _ ha => by
      have h1 := hL a ha
      have h2 := DslWordCodecProofs.packBits_length_le hw (aEnc I g x a)
      have h3 := hmD (hbsL a ha)
      refine ⟨⟨⟨queryCfg_regs_outLen, ?_, ?_⟩, ?_, ?_, h0, ?_, ?_, ?_⟩, ?_⟩
      · rw [hne c a regC (by decide)]; exact wordsAt_writeWords _ _ _
      · rw [hne c a regC (by decide)]
        exact Phase.fits_mono
          (show c.data.regs regC + (packBits w (aEnc I g x a)).length ≤ _ by omega) hF
      · rw [hne c a regQ (by decide)]; exact hQ
      · rw [hne c a regC (by decide), hne c a regHp (by decide)]; exact hC
      · rw [hne c a regHp (by decide)]; exact hbhp
      · rw [hne c a regFp (by decide)]; exact hfd
      · rw [hne c a regC (by decide)]
        exact Phase.fits_mono
          (show c.data.regs regC + (aEnc I g x a).length + tD (bsf a).length ≤ _ by omega) hF
      · rw [hne c a regC (by decide)]; omega)
  let PreAll : RAMCfg numRegs → Prop := fun c =>
    FramePre w enc (.cons x ρ') offs hb dst room Y c ∧
      compFitsW w enc A (Comp.query g (.var .zero) : Comp O I (_ :: _) _) (.cons x ρ')
  have hAll := blockExitsHaltTouchedWhere_seq
    (PreA := PreAll)
    hH_spec
    (hH_tch.toBlockHaltTouchedWhere.mono (fun _ _ hc => hc.1) (fun _ _ _ => le_rfl))
    hQH
    (fun _ _ hc => hc.1) (fun _ _ _ => le_rfl)
    (fun c c₂ _ ⟨hFP, _⟩ _ _ ⟨⟨_, _⟩, e2, ws, hO, hwsl, hm, hcur, hhp, _, hKp⟩ => by
      subst c₂
      obtain ⟨-, hk⟩ := framePre_head hFP
      obtain ⟨-, -, h0, hwin, hbhp, hfit, -⟩ := hFP
      obtain ⟨_, hC1, hHp1, hFp1, hM1⟩ := qSeg1_exec (offs.headD 0) c
      obtain ⟨hwslen, hn, -⟩ := hOutX _ _ hO
      have hfp : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regFp = c.data.regs regFp := by
        rw [hKp _ hKS2, hFp1]
      have hhp' : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regHp = c.data.regs regHp := by
        rw [hhp, hHp1]
      exact ⟨⟨⟨c.data.mem, ws, hO, by rw [hm, hC1, hM1, hhp']⟩, hn,
        by rw [hcur, hC1, hhp', hwslen], by rw [← hwslen]; exact hwsl, h0,
        by rw [hhp']; exact hbhp, by rw [hfp]; omega, by rw [hhp']; exact hfit⟩,
        by rw [hhp']⟩)
  rw [show lS + lG + lD + 12 = (4 + lS) + (1 + (lG + 4 + lD + 3)) by omega]
  exact hAll.toBlockHaltTouchedWhere

/-- **Single-argument halt-aware touched bound for `QueryGN.codeQueryN`**. -/
theorem codeQueryN_haltTouched_at
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} (hw : 0 < w) (g : I.Tag)
    {serC guardC desC : Nat → List (RAMInstr numRegs)} {lS lG lD : Nat}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {tS L : (I.dom g).denote → Nat} {tG tD : Nat → Nat}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : Nat → List Nat → (I.dom g).denote → Prop}
    {p : RAMProgram numRegs} {offs : Slots} {dst room o hb : Nat} (hroom : 1 ≤ room)
    (hblk : BlockAt p o (codeQueryN serC guardC desC lS lG offs dst o))
    {Δ : List (Ty S)} (x : (I.dom g).denote) (ρ' : Env Δ) (Y : Nat)
    (hSer : SerFOKT (spec := wireSpec I) w M enc p (o + 4) lS hb regX regC regQ KeepS
      (I.dom g) tS OutS)
    (hOutX : ∀ n ws, OutS n ws x →
      ws.length = (packBits w (qEnc I g x)).length ∧
      n = (qEnc I g x).length ∧
      ∃ rest, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
        ((ws.flatMap (wordBits w)).take n) = some (⟨g, x⟩, rest))
    (hG : AGuardTagHT P w M A g p (o + (4 + lS) + 1) lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : DesFOKNT (spec := wireSpec I) w M enc p (o + (4 + lS) + 1 + (lG + 4)) lD hb
      regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ y, A g x y → ∃ bs, In bs y ∧ aEnc I g x y = qEnc I g x ++ bs)
    (hL : ∀ y, A g x y → (aEnc I g x y).length ≤ L x)
    (hmD : Monotone tD)
    (hY : 2 * tS x + L x + tG (L x) + tD (L x) + 12 ≤ Y) :
    BlockHaltTouchedWhere (spec := wireSpec I) P w M p o (lS + lG + lD + 12)
      (fun c => FramePre w enc (.cons x ρ') offs hb dst room Y c ∧
        compFitsW w enc A (Comp.query g (.var .zero) : Comp O I (_ :: _) _) (.cons x ρ'))
      (fun c => c.data.regs regHp + Y) :=
  codeQueryN_haltTouched_at_suf P hw g hlS hlG hlD (Lsuf := L) hKS2 hKD hroom hblk x ρ' Y
    hSer hOutX hG hD
    (fun y hy => by
      obtain ⟨bs, hin, heq⟩ := hsplitN y hy
      have h1 := congrArg List.length heq
      have h2 := hL y hy
      simp only [List.length_append] at h1
      exact ⟨bs, hin, by omega, heq⟩)
    hL hmD hY

end TailAndHead

end CoreCompilers

/-! ## 4. Native query serializers & bridges (`PqQuerySer`, `PqAnsBridge`, `SessQuerySer`, `SessLayPt`) -/

section NativeQueries


/-! ### 4.1 `Native.PqQuerySer.flatSer` & `effSalt32Ser` (`NSerIT`) -/

theorem pqFlatSer_t {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : DslBitCodecProofs.tyFlat t) (π : List Bool),
      NSerIT (Native.PqQuerySer.flatSer (w := w) h13 t h π)
  | .base b, _, π => nserBase_t h13 b π
  | .unit, _, π => nserUnit_t π
  | .bool, _, π => nserBool_t h13 π
  | .nat, _, π => nserNat_t h13 π
  | .opt t, h, π => nserOpt_t h13 (pqFlatSer_t h13 t h (π ++ [false]))
  | .prod t u, h, π =>
      nserProd_t h13 (pqFlatSer_t h13 t h.1 (π ++ [false])) (pqFlatSer_t h13 u h.2 (π ++ [true]))
  | .sum t u, h, π =>
      nserSum_t h13 (pqFlatSer_t h13 t h.1 (π ++ [true])) (pqFlatSer_t h13 u h.2 (π ++ [true]))
  | .list _, h, _ => h.elim
  | .tbl _, h, _ => h.elim

section EffSaltTouched

open Computational.Proofs.WordRAM.Native.PqQuerySer (cpOutBit cpOutBit_length cpOutK cpOutK_length
  wrZeroK wrZeroK_length saltCheckNext saltCheckNext_length effSaltInit effSaltInit_length
  effSaltBody effSaltBody_length effSaltCode effPrefixBits_length effPrefixBits_32_eq
  bytes_encode_flag bytes_encode_byte_slice)
open Computational.Proofs.WordRAM.Native.Code (rdBit putBit wrConst putBit_length wrConst_length)
open Computational.Proofs.WordRAM.Native.BitsWr (lenR_ne loopC_parts rdBitN_data wordsFor_lt)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rD)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore (BlockPostTouched
  simple_blockPostTouched)

private theorem putBitF_bpt {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    {o H C B₀ : Nat} (hHC : H ≤ C) (hc : BlockAt p o (putBit rC lenR false o)) :
    BlockPostTouched (spec := spec) w M p o 11
      (fun c => c.data.regs rC = C ∧ c.data.regs rWR = w ∧ c.data.regs rONE = 1 ∧
        c.data.regs rZ = 0 ∧ C + c.data.regs lenR / w < B₀)
      (fun c c' => c'.data.regs lenR = c.data.regs lenR + 1 ∧
        (∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i) ∧
        (∀ a < H, c'.data.mem a = c.data.mem a)) (fun _ => B₀) := by
  have h1 : BlockAt p o ([RAMInstr.bin .div rD lenR rWR, .bin .add rD rD rC, .bin .mod rX lenR rWR] ++
      (iteC (.eq rX rZ) (o + 3) (fun _ => []) (fun _ => [.store rD rZ]) ++
       [.bin .shiftLeft rT rT rX, .load rX rD, .bin .or rX rX rT, .store rD rX,
        .bin .add lenR lenR rONE])) := by simpa [putBit] using hc
  obtain ⟨hPre, hRest⟩ := blockAt_app h1 rfl
  obtain ⟨hIte, hPost⟩ := blockAt_app hRest (by simp [iteC] : (iteC (.eq rX rZ) (o + 3) _ _).length = 3)
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hIte
  have hne : ∀ i : Fin numRegs, i.val < 13 → lenR ≠ i := fun i hi => lenR_ne h13 hi
  have sPre := simple_blockPostTouched (spec := spec) (w := w) (M := M) _ hPre rfl
    (Pre := fun c => c.data.regs rC = C ∧ c.data.regs rWR = w ∧ c.data.regs rONE = 1 ∧
      c.data.regs rZ = 0 ∧ C + c.data.regs lenR / w < B₀)
    (Post := fun c c' => c'.data.mem = c.data.mem ∧ c'.data.regs rD = C + c.data.regs lenR / w ∧
      c'.data.regs rD < B₀ ∧ (∀ i, i ≠ rD → i ≠ rX → c'.data.regs i = c.data.regs i)) (B := fun _ => B₀)
    (fun c _ ⟨hC, hw, _, _, hlt⟩ _ => by
      refine ⟨⟨rfl, ?_, ?_, fun i hi1 hi2 => by
        simp [execs, exec, set_regs, Function.update_of_ne hi1, Function.update_of_ne hi2]⟩,
        by simp [InstrsTouchedBelow, InstrTouchedBelow]⟩
      · simp +decide [execs, exec, set_regs, RAMBinOp.eval, hC, hw, hne rD (by decide), Nat.add_comm]
      · simp +decide [execs, exec, set_regs, RAMBinOp.eval, hC, hw, hne rD (by decide)]; omega)
  have sIte : BlockPostTouched (spec := spec) w M p (o + 3) 3
      (fun c => C ≤ c.data.regs rD ∧ c.data.regs rD < B₀)
      (fun c c' => (∀ i, c'.data.regs i = c.data.regs i) ∧ (∀ a < H, c'.data.mem a = c.data.mem a))
      (fun _ => B₀) := by
    have sE := simple_blockPostTouched (spec := spec) (w := w) (M := M) [] hE rfl
      (Pre := fun _ => True) (Post := fun c c' => (∀ i, c'.data.regs i = c.data.regs i) ∧
        (∀ a < H, c'.data.mem a = c.data.mem a)) (B := fun _ => B₀)
      (fun _ _ _ _ => ⟨⟨fun _ => rfl, fun _ _ => rfl⟩, trivial⟩)
    have sT := simple_blockPostTouched (spec := spec) (w := w) (M := M) [.store rD rZ] hT rfl
      (Pre := fun c => C ≤ c.data.regs rD ∧ c.data.regs rD < B₀)
      (Post := fun c c' => (∀ i, c'.data.regs i = c.data.regs i) ∧ (∀ a < H, c'.data.mem a = c.data.mem a))
      (B := fun _ => B₀) (fun c _ ⟨hCD, hDB⟩ _ =>
        ⟨⟨fun _ => rfl, fun a ha => by simp [execs, exec, Function.update_of_ne (by omega : a ≠ c.data.regs rD)]⟩,
         by simp [InstrsTouchedBelow, InstrTouchedBelow, hDB]⟩)
    exact (BlockPostTouched.ite (.eq rX rZ) hbr hj sT sE
      (fun _ _ h _ => ⟨h, le_rfl, fun _ h' => h'⟩)
      (fun _ _ _ _ => ⟨trivial, le_rfl, fun _ h' => h'⟩)).len_eq rfl
  have sPost := simple_blockPostTouched (spec := spec) (w := w) (M := M) _ hPost rfl
    (Pre := fun c => C ≤ c.data.regs rD ∧ c.data.regs rD < B₀ ∧ c.data.regs rONE = 1)
    (Post := fun c c' => c'.data.regs lenR = c.data.regs lenR + 1 ∧
      (∀ i, i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i) ∧
      (∀ a < H, c'.data.mem a = c.data.mem a)) (B := fun _ => B₀)
    (fun c _ ⟨hCD, hDB, h1⟩ _ => by
      have hL1 : lenR ≠ rONE := hne rONE (by decide)
      have hLT : lenR ≠ rT := hne rT (by decide)
      have hLX : lenR ≠ rX := hne rX (by decide)
      refine ⟨⟨?_, fun i hi1 hi2 hi3 => by
        simp [execs, exec, set_regs, Function.update_of_ne hi1, Function.update_of_ne hi2,
          Function.update_of_ne hi3],
        fun a ha => by
          simp +decide [execs, exec, set_regs, Function.update_of_ne (by omega : a ≠ c.data.regs rD)]⟩,
        by simp +decide [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, hDB]⟩
      simp +decide [execs, exec, set_regs, RAMBinOp.eval, h1, hLT, hLX])
  have s12 := sPre.seqC sIte
    (Post := fun c c₂ => c₂.data.regs lenR = c.data.regs lenR ∧ c₂.data.regs rD = C + c.data.regs lenR / w ∧
      c₂.data.regs rD < B₀ ∧ (∀ i, i ≠ rD → i ≠ rX → c₂.data.regs i = c.data.regs i) ∧
      (∀ a < H, c₂.data.mem a = c.data.mem a))
    (fun c _ _ _ ⟨_, hD, hlt, _⟩ => ⟨by have := Nat.zero_le (c.data.regs lenR / w); omega, hlt⟩)
    (fun c c₁ c₂ _ _ ⟨hm1, hD, hlt, hr1⟩ ⟨hr2, hm2⟩ =>
      ⟨(hr2 lenR).trans (hr1 lenR (hne rD (by decide)) (hne rX (by decide))),
       (hr2 rD).trans hD, by rw [hr2 rD]; exact hlt,
       fun i h1 h2 => (hr2 i).trans (hr1 i h1 h2),
       fun a ha => by rw [hm2 a ha, hm1]⟩)
  exact ((s12.mono
    (Post' := fun c c₂ => (c₂.data.regs lenR = c.data.regs lenR ∧ c₂.data.regs rD = C + c.data.regs lenR / w ∧
      c₂.data.regs rD < B₀ ∧ (∀ i, i ≠ rD → i ≠ rX → c₂.data.regs i = c.data.regs i) ∧
      (∀ a < H, c₂.data.mem a = c.data.mem a)) ∧ c.data.regs rONE = 1)
    (fun _ _ h => h) (fun _ _ _ ⟨_, _, h1, _, _⟩ _ h => ⟨h, h1⟩) (fun _ _ _ => le_rfl)).seqC sPost
    (fun c _ _ _ ⟨⟨_, hD, hlt, hr, _⟩, h1⟩ =>
      ⟨by have := Nat.zero_le (c.data.regs lenR / w); omega, hlt, by rw [hr rONE (by decide) (by decide), h1]⟩)
    (fun _ _ _ _ _ ⟨⟨hL, _, _, hr1, hm1⟩, _⟩ ⟨hL2, hr2, hm2⟩ =>
      ⟨by rw [hL2, hL], fun i h1 h2 h3 h4 => (hr2 i h2 h3 h4).trans (hr1 i h1 h2),
       fun a ha => (hm2 a ha).trans (hm1 a ha)⟩)).len_eq rfl

private theorem rdBitBlob_bpt {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} {o hb H ptr pos B₀ : Nat} {m0 : Nat → Nat} {bs : List Bool}
    (hw : 0 < w) (hBl : BlobAt w m0 hb H ptr bs) (hpos : pos < bs.length) (hHB : H ≤ B₀)
    (hc : BlockAt p o (rdBit rN rSB)) :
    BlockPostTouched (spec := spec) w M p o 8
      (fun c => c.data.regs rWR = w ∧ c.data.regs rONE = 1 ∧ c.data.regs rN = ptr + 1 ∧
        c.data.regs rSB = pos ∧ ∀ a < H, c.data.mem a = m0 a)
      (fun c c' => c'.data.mem = c.data.mem ∧ c'.data.regs rT = (if bs.getD pos false then 1 else 0) ∧
        c'.data.regs rSB = pos + 1 ∧ ∀ i, i ≠ rX → i ≠ rT → i ≠ rSB → c'.data.regs i = c.data.regs i)
      (fun _ => B₀) :=
  (simple_blockPostTouched (spec := spec) (w := w) (M := M) (rdBit rN rSB) hc rfl
    (fun c _ ⟨hW, h1, hN, hSB, hm⟩ _ => by
      obtain ⟨hM, hT, hSB', hR⟩ := rdBitN_data c h1 hW
      have hlt : ptr + 1 + pos / w < H := by have := wordsFor_lt hw hpos; have := hBl.2.2.1; omega
      have e1 := ((Native.Bits.bitsAt_zero_iff hw m0 (ptr + 1) bs).mpr hBl.2.2.2) pos hpos
      simp only [Nat.zero_add] at e1
      have e2 : (c.data.mem (c.data.regs rN + c.data.regs rSB / w)).testBit (c.data.regs rSB % w) =
          bs.getD pos false := by
        rw [hN, hSB, hm _ hlt, e1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos]; rfl
      exact ⟨⟨hM, by rw [hT, e2], by rw [hSB', hSB], hR⟩,
        by simp [rdBit, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, hW, hN, hSB]; omega⟩)).len_eq rfl

private theorem saltCheckNext_bpt {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} {o hb H ptr k B₀ : Nat} {m0 : Nat → Nat} {bytes : Bytes}
    (hw : 0 < w) (hBl : BlobAt w m0 hb H ptr (BitCodec.encode bytes)) (hk : k ≤ bytes.length)
    (hHB : H ≤ B₀) (hc : BlockAt p o (saltCheckNext o)) :
    BlockPostTouched (spec := spec) w M p o 11
      (fun c => c.data.regs rWR = w ∧ c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧
        c.data.regs rN = ptr + 1 ∧ c.data.regs rSB = 9 * k ∧ ∀ a < H, c.data.mem a = m0 a)
      (fun c c' => c'.data.mem = c.data.mem ∧
        (∀ i, i ≠ rX → i ≠ rT → i ≠ rSB → i ≠ rN → c'.data.regs i = c.data.regs i) ∧
        (if k < bytes.length then c'.data.regs rN = ptr + 1 ∧ c'.data.regs rSB = 9 * k + 1
         else c'.data.regs rN = 0)) (fun _ => B₀) := by
  obtain ⟨hc1, hc2⟩ := blockAt_app hc (rfl : (rdBit rN rSB).length = 8)
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hc2
  obtain ⟨hfl_lt, hfl_val⟩ := bytes_encode_flag bytes hk
  have s1 := rdBitBlob_bpt (spec := spec) (M := M) hw hBl hfl_lt hHB hc1
  have sIte : BlockPostTouched (spec := spec) w M p (o + 8) 3
      (fun c => c.data.regs rZ = 0 ∧ c.data.regs rN = ptr + 1 ∧ c.data.regs rSB = 9 * k + 1 ∧
        c.data.regs rT = (if k < bytes.length then 1 else 0))
      (fun c c' => c'.data.mem = c.data.mem ∧ (∀ i, i ≠ rN → c'.data.regs i = c.data.regs i) ∧
        (if k < bytes.length then c'.data.regs rN = ptr + 1 ∧ c'.data.regs rSB = 9 * k + 1
         else c'.data.regs rN = 0)) (fun _ => B₀) := by
    have sE := simple_blockPostTouched (spec := spec) (w := w) (M := M) [] hE rfl
      (Pre := fun c => k < bytes.length ∧ c.data.regs rN = ptr + 1 ∧ c.data.regs rSB = 9 * k + 1)
      (Post := fun c c' => c'.data.mem = c.data.mem ∧ (∀ i, i ≠ rN → c'.data.regs i = c.data.regs i) ∧
        (if k < bytes.length then c'.data.regs rN = ptr + 1 ∧ c'.data.regs rSB = 9 * k + 1
         else c'.data.regs rN = 0)) (B := fun _ => B₀)
      (fun _ _ ⟨hlt, hN, hSB⟩ _ => ⟨⟨rfl, fun _ _ => rfl, by simp [hlt, hN, hSB]⟩, trivial⟩)
    have sT := simple_blockPostTouched (spec := spec) (w := w) (M := M) [.const rN 0] hT rfl
      (Pre := fun _ => ¬ k < bytes.length)
      (Post := fun c c' => c'.data.mem = c.data.mem ∧ (∀ i, i ≠ rN → c'.data.regs i = c.data.regs i) ∧
        (if k < bytes.length then c'.data.regs rN = ptr + 1 ∧ c'.data.regs rSB = 9 * k + 1
         else c'.data.regs rN = 0)) (B := fun _ => B₀)
      (fun _ _ hnot _ => ⟨⟨rfl, fun i hi => by simp [execs, exec, set_regs, Function.update_of_ne hi],
        by simp [hnot, execs, exec, set_regs]⟩, by simp [InstrsTouchedBelow, InstrTouchedBelow]⟩)
    exact (BlockPostTouched.ite (.eq rT rZ) hbr hj sT sE
      (fun _ _ ⟨hZ, _, _, hT'⟩ hq => ⟨by simp [condHolds, hZ, hT'] at hq; omega, le_rfl, fun _ h => h⟩)
      (fun _ _ ⟨hZ, hN, hSB, hT'⟩ hq => ⟨⟨by simp [condHolds, hZ, hT'] at hq; omega, hN, hSB⟩,
        le_rfl, fun _ h => h⟩)).len_eq rfl
  exact (s1.mono
    (Pre' := fun c => c.data.regs rWR = w ∧ c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧
      c.data.regs rN = ptr + 1 ∧ c.data.regs rSB = 9 * k ∧ ∀ a < H, c.data.mem a = m0 a)
    (Post' := fun c c' => c'.data.mem = c.data.mem ∧ c'.data.regs rT = (if (BitCodec.encode bytes).getD (9 * k) false then 1 else 0) ∧
      c'.data.regs rSB = 9 * k + 1 ∧ (∀ i, i ≠ rX → i ≠ rT → i ≠ rSB → c'.data.regs i = c.data.regs i) ∧
      c'.data.regs rZ = 0 ∧ c'.data.regs rN = ptr + 1)
    (fun _ _ ⟨hW, h1, _, hN, hSB, hm⟩ => ⟨hW, h1, hN, hSB, hm⟩)
    (fun _ _ _ ⟨_, _, hZ, hN, _, _⟩ _ ⟨hm, hT', hSB', hr⟩ =>
      ⟨hm, hT', hSB', hr, by rw [hr rZ (by decide) (by decide) (by decide), hZ],
       by rw [hr rN (by decide) (by decide) (by decide), hN]⟩) (fun _ _ _ => le_rfl)).seqC sIte
    (fun _ _ _ _ ⟨_, hT', hSB', _, hZ, hN⟩ => ⟨hZ, hN, hSB', by rw [hT', hfl_val]; simp⟩)
    (fun _ _ _ _ _ ⟨hm1, _, _, hr1, _, _⟩ ⟨hm2, hr2, hres⟩ =>
      ⟨hm2.trans hm1, fun i h1 h2 h3 h4 => (hr2 i h4).trans (hr1 i h1 h2 h3), hres⟩) |>.len_eq rfl

private theorem cpOutK_bpt {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    {hb H C ptr B₀ : Nat} {m0 : Nat → Nat} {bs : List Bool}
    (hw : 0 < w) (hBl : BlobAt w m0 hb H ptr bs) (hHC : H ≤ C) (hCB : C ≤ B₀) :
    ∀ (m pos o : Nat), pos + m ≤ bs.length → BlockAt p o (cpOutK lenR m o) →
      BlockPostTouched (spec := spec) w M p o (19 * m)
        (fun c => c.data.regs rC = C ∧ c.data.regs rWR = w ∧ c.data.regs rONE = 1 ∧
          c.data.regs rZ = 0 ∧ c.data.regs rN = ptr + 1 ∧ c.data.regs rSB = pos ∧
          (∀ a < H, c.data.mem a = m0 a) ∧ C + wordsFor w (c.data.regs lenR + m) ≤ B₀)
        (fun c c' => c'.data.regs lenR = c.data.regs lenR + m ∧ c'.data.regs rSB = pos + m ∧
          (∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ rSB → i ≠ lenR → c'.data.regs i = c.data.regs i) ∧
          (∀ a < H, c'.data.mem a = m0 a)) (fun _ => B₀)
  | 0, pos, o, _, _ => (BlockPostTouched.nil o _ _).mono (fun _ _ h => h)
      (fun _ _ _ ⟨_, _, _, _, _, hSB, hm, _⟩ _ ⟨e, _⟩ => by subst e; exact ⟨rfl, hSB, fun _ _ _ _ _ _ => rfl, hm⟩)
      (fun _ _ _ => le_rfl) |>.len_eq rfl
  | m + 1, pos, o, hpm, hc => by
      obtain ⟨hc1, hc2⟩ := blockAt_app hc (cpOutBit_length lenR o)
      obtain ⟨hRd, hPut⟩ := blockAt_app hc1 (rfl : (rdBit rN rSB).length = 8)
      have hne : ∀ i : Fin numRegs, i.val < 13 → lenR ≠ i := fun i hi => lenR_ne h13 hi
      have hHB : H ≤ B₀ := le_trans hHC hCB
      have s1 := (rdBitBlob_bpt (spec := spec) (M := M) hw hBl (by omega) hHB hRd).mono
        (Pre' := fun c => c.data.regs rC = C ∧ c.data.regs rWR = w ∧ c.data.regs rONE = 1 ∧
          c.data.regs rZ = 0 ∧ c.data.regs rN = ptr + 1 ∧ c.data.regs rSB = pos ∧
          (∀ a < H, c.data.mem a = m0 a) ∧ C + wordsFor w (c.data.regs lenR + (m + 1)) ≤ B₀)
        (Post' := fun c c' => c'.data.regs rC = C ∧ c'.data.regs rWR = w ∧ c'.data.regs rONE = 1 ∧
          c'.data.regs rZ = 0 ∧ c'.data.regs rN = ptr + 1 ∧ c'.data.regs rSB = pos + 1 ∧
          c'.data.regs lenR = c.data.regs lenR ∧ (∀ a < H, c'.data.mem a = m0 a) ∧
          (∀ i, i ≠ rX → i ≠ rT → i ≠ rSB → c'.data.regs i = c.data.regs i))
        (fun _ _ ⟨_, hW, h1, _, hN, hSB, hm, _⟩ => ⟨hW, h1, hN, hSB, hm⟩)
        (fun _ _ _ ⟨hC, hW, h1, hZ, hN, _, hm, _⟩ _ ⟨hm', _, hSB', hr⟩ =>
          ⟨by rw [hr rC (by decide) (by decide) (by decide), hC],
           by rw [hr rWR (by decide) (by decide) (by decide), hW],
           by rw [hr rONE (by decide) (by decide) (by decide), h1],
           by rw [hr rZ (by decide) (by decide) (by decide), hZ],
           by rw [hr rN (by decide) (by decide) (by decide), hN],
           hSB', hr lenR (hne rX (by decide)) (hne rT (by decide)) (hne rSB (by decide)),
           fun a ha => by rw [hm']; exact hm a ha, hr⟩) (fun _ _ _ => le_rfl)
      have s12 := s1.seqC (putBitF_bpt (spec := spec) lenR h13 hHC hPut)
        (Post := fun c c₂ => c₂.data.regs rC = C ∧ c₂.data.regs rWR = w ∧ c₂.data.regs rONE = 1 ∧
          c₂.data.regs rZ = 0 ∧ c₂.data.regs rN = ptr + 1 ∧ c₂.data.regs rSB = pos + 1 ∧
          (∀ a < H, c₂.data.mem a = m0 a) ∧ C + wordsFor w (c₂.data.regs lenR + m) ≤ B₀ ∧
          c₂.data.regs lenR = c.data.regs lenR + 1 ∧
          ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ rSB → i ≠ lenR → c₂.data.regs i = c.data.regs i)
        (fun c _ _ ⟨_, _, _, _, _, _, _, hB⟩ ⟨hC, hW, h1, hZ, _, _, hL, _, _⟩ =>
          ⟨hC, hW, h1, hZ, by rw [hL]; have := wordsFor_lt hw (by omega : c.data.regs lenR < c.data.regs lenR + (m + 1)); omega⟩)
        (fun c c₁ c₂ _ ⟨_, _, _, _, _, _, _, hB⟩ ⟨hC, hW, h1, hZ, hN, hSB, hL, hm1, hr1⟩ ⟨hL2, hr2, hm2⟩ =>
          ⟨by rw [hr2 rC (by decide) (by decide) (by decide) (hne rC (by decide)).symm, hC],
           by rw [hr2 rWR (by decide) (by decide) (by decide) (hne rWR (by decide)).symm, hW],
           by rw [hr2 rONE (by decide) (by decide) (by decide) (hne rONE (by decide)).symm, h1],
           by rw [hr2 rZ (by decide) (by decide) (by decide) (hne rZ (by decide)).symm, hZ],
           by rw [hr2 rN (by decide) (by decide) (by decide) (hne rN (by decide)).symm, hN],
           by rw [hr2 rSB (by decide) (by decide) (by decide) (hne rSB (by decide)).symm, hSB],
           fun a ha => (hm2 a ha).trans (hm1 a ha),
           by rw [hL2, hL]; exact le_trans (Nat.add_le_add_left (wordsFor_mono (by omega)) _) hB,
           by rw [hL2, hL], fun i h1 h2 h3 h4 h5 => (hr2 i h1 h2 h3 h5).trans (hr1 i h2 h3 h4)⟩) |>.len_eq rfl
      have sRest := cpOutK_bpt (spec := spec) (M := M) lenR h13 hw hBl hHC hCB m (pos + 1) (o + 19) (by omega) hc2
      exact (s12.seqC sRest (fun _ _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, _⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩)
        (fun _ _ _ _ _ ⟨_, _, _, _, _, _, _, _, hL1, hr1⟩ ⟨hL2, hSB2, hr2, hm2⟩ =>
          ⟨by omega, by omega, fun i h1 h2 h3 h4 h5 => (hr2 i h1 h2 h3 h4 h5).trans (hr1 i h1 h2 h3 h4 h5), hm2⟩)).len_eq (by omega)

private theorem wrZeroK_bpt {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val)
    {H C B₀ : Nat} (hw : 0 < w) (hHC : H ≤ C) :
    ∀ (m o : Nat), BlockAt p o (wrZeroK lenR m o) →
      BlockPostTouched (spec := spec) w M p o (12 * m)
        (fun c => c.data.regs rC = C ∧ c.data.regs rWR = w ∧ c.data.regs rONE = 1 ∧
          c.data.regs rZ = 0 ∧ C + wordsFor w (c.data.regs lenR + m) ≤ B₀)
        (fun c c' => c'.data.regs lenR = c.data.regs lenR + m ∧
          (∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i) ∧
          (∀ a < H, c'.data.mem a = c.data.mem a)) (fun _ => B₀)
  | 0, o, _ => (BlockPostTouched.nil o _ _).mono (fun _ _ h => h)
      (fun _ _ _ _ _ ⟨e, _⟩ => by subst e; exact ⟨rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl⟩)
      (fun _ _ _ => le_rfl) |>.len_eq rfl
  | m + 1, o, hc => by
      obtain ⟨hc1, hc2⟩ := blockAt_app hc (wrConst_length lenR false o)
      obtain ⟨hCp, hPut⟩ := blockAt_app (show BlockAt p o ([RAMInstr.copy rT rZ] ++ putBit rC lenR false (o + 1)) from hc1) rfl
      have hne : ∀ i : Fin numRegs, i.val < 13 → lenR ≠ i := fun i hi => lenR_ne h13 hi
      have s1 := simple_blockPostTouched (spec := spec) (w := w) (M := M) [RAMInstr.copy rT rZ] hCp rfl
        (Pre := fun c => c.data.regs rC = C ∧ c.data.regs rWR = w ∧ c.data.regs rONE = 1 ∧
          c.data.regs rZ = 0 ∧ C + wordsFor w (c.data.regs lenR + (m + 1)) ≤ B₀)
        (Post := fun c c' => c'.data.mem = c.data.mem ∧
          ∀ i, i ≠ rT → c'.data.regs i = c.data.regs i) (B := fun _ => B₀)
        (fun _ _ _ _ => ⟨⟨rfl, fun i hi => by simp [execs, exec, set_regs, Function.update_of_ne hi]⟩,
          by simp [InstrsTouchedBelow, InstrTouchedBelow]⟩) |>.len_eq rfl
      have s12 := s1.seqC (putBitF_bpt (spec := spec) lenR h13 hHC hPut)
        (Post := fun c c₂ => c₂.data.regs rC = C ∧ c₂.data.regs rWR = w ∧ c₂.data.regs rONE = 1 ∧
          c₂.data.regs rZ = 0 ∧ C + wordsFor w (c₂.data.regs lenR + m) ≤ B₀ ∧
          c₂.data.regs lenR = c.data.regs lenR + 1 ∧
          (∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c₂.data.regs i = c.data.regs i) ∧
          (∀ a < H, c₂.data.mem a = c.data.mem a))
        (fun c _ _ ⟨hC, hW, h1, hZ, hB⟩ ⟨_, hr⟩ =>
          ⟨by rw [hr rC (by decide), hC], by rw [hr rWR (by decide), hW],
           by rw [hr rONE (by decide), h1], by rw [hr rZ (by decide), hZ],
           by rw [hr lenR (hne rT (by decide))]; have := wordsFor_lt hw (by omega : c.data.regs lenR < c.data.regs lenR + (m + 1)); omega⟩)
        (fun c _ c₂ _ ⟨hC, hW, h1, hZ, hB⟩ ⟨hm1, hr1⟩ ⟨hL2, hr2, hm2⟩ =>
          ⟨by rw [hr2 rC (by decide) (by decide) (by decide) (hne rC (by decide)).symm, hr1 rC (by decide), hC],
           by rw [hr2 rWR (by decide) (by decide) (by decide) (hne rWR (by decide)).symm, hr1 rWR (by decide), hW],
           by rw [hr2 rONE (by decide) (by decide) (by decide) (hne rONE (by decide)).symm, hr1 rONE (by decide), h1],
           by rw [hr2 rZ (by decide) (by decide) (by decide) (hne rZ (by decide)).symm, hr1 rZ (by decide), hZ],
           by rw [hL2, hr1 lenR (hne rT (by decide))]; exact le_trans (Nat.add_le_add_left (wordsFor_mono (by omega)) _) hB,
           by rw [hL2, hr1 lenR (hne rT (by decide))],
           fun i h1 h2 h3 h4 => (hr2 i h1 h2 h3 h4).trans (hr1 i h3),
           fun a ha => by rw [hm2 a ha, hm1]⟩) |>.len_eq rfl
      exact (s12.seqC (wrZeroK_bpt (spec := spec) lenR h13 hw hHC m (o + 12) hc2)
        (fun _ _ _ _ ⟨h1, h2, h3, h4, h5, _, _, _⟩ => ⟨h1, h2, h3, h4, h5⟩)
        (fun _ _ _ _ _ ⟨_, _, _, _, _, hL1, hr1, hm1⟩ ⟨hL2, hr2, hm2⟩ =>
          ⟨by omega, fun i h1 h2 h3 h4 => (hr2 i h1 h2 h3 h4).trans (hr1 i h1 h2 h3 h4),
           fun a ha => (hm2 a ha).trans (hm1 a ha)⟩)).len_eq (by simp; omega)

/-- **`effSalt32Ser` satisfies `NSerIT`.** -/
theorem effSalt32Ser_t {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (hw6 : 6 ≤ w)
    (s : ℕ+) :
    NSerIT (Native.PqQuerySer.effSalt32Ser (w := w) h13 hw6 s) := by
  intro ι spec _ _ M p o hb H R salt? acc hc
  have hlen256 : ((effectiveHkdfSaltBytes salt?).toList.flatMap BitCodec.encode).length = 256 := by
    rw [← effPrefixBits_32_eq salt?, effPrefixBits_length]
  change BlockTouched (spec := spec) w M p o 285
    (Native.SerI.NSerPre (S := pqAtomicSig) w sEnc lenR hb H R
      (.opt (.base (AtomicSort.pbytes s))) salt? [] acc
      ((effectiveHkdfSaltBytes salt?).toList.flatMap BitCodec.encode).length)
    (fun c => c.data.regs rC +
      wordsFor w (acc.length + ((effectiveHkdfSaltBytes salt?).toList.flatMap BitCodec.encode).length))
  rw [hlen256]
  have hw : 0 < w := by omega
  have hne : ∀ i : Fin numRegs, i.val < 13 → lenR ≠ i := fun i hi => lenR_ne h13 hi
  obtain ⟨hInit, hLoop⟩ := blockAt_app hc (effSaltInit_length o)
  obtain ⟨hbrL, hjL, hBody⟩ := loopC_parts hLoop
  refine (BlockPostTouched.param (fun c => c) (fun c₀ => by
    set m0 := c₀.data.mem; set C := c₀.data.regs rC; set B₀ := C + wordsFor w (acc.length + 256)
    let SaltW (c : RAMCfg numRegs) : Prop :=
      c.data.regs rC = C ∧ c.data.regs rWR = w ∧ c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧
      H ≤ C ∧ (∀ a < H, c.data.mem a = m0 a) ∧
      c.data.regs lenR + 8 * c.data.regs rI = acc.length + 256 ∧
      (c.data.regs rN = 0 ∨
        ∃ bytes, salt? = some bytes ∧ BlobAt w m0 hb H (m0 R) (BitCodec.encode bytes) ∧
          c.data.regs rN = m0 R + 1 ∧ ∃ k < bytes.length, c.data.regs rSB = 9 * k + 1)
    have hInitB : BlockPostTouched (spec := spec) w M p o 21
        (fun c => c = c₀ ∧ Native.SerI.NSerPre (S := pqAtomicSig) w sEnc lenR hb H R
          (.opt (.base (AtomicSort.pbytes s))) salt? [] acc 256 c)
        (fun _ c' => SaltW c') (fun _ => B₀) := by
      obtain ⟨hCopy, hIR⟩ := blockAt_app
        (show BlockAt p o ([RAMInstr.copy rX rR] ++
          (iteC (.eq rX rZ) (o + 1)
            (fun o' => [RAMInstr.load rN rX, .bin .add rN rN rONE, .const rSB 0] ++ saltCheckNext (o' + 3))
            (fun _ => [RAMInstr.const rN 0]) ++
          [RAMInstr.const rI 8, .bin .add rI rI rI, .bin .add rI rI rI])) from hInit) rfl
      obtain ⟨hII, hS32⟩ := blockAt_app (n := 17) hIR (by simp [iteC, saltCheckNext_length])
      obtain ⟨hbrI, hjI, hEI, hTI⟩ := iteC_parts hII
      have sCp := simple_blockPostTouched (spec := spec) (w := w) (M := M) [RAMInstr.copy rX rR] hCopy rfl
        (Pre := fun c => c = c₀ ∧ Native.SerI.NSerPre (S := pqAtomicSig) w sEnc lenR hb H R
          (.opt (.base (AtomicSort.pbytes s))) salt? [] acc 256 c)
        (Post := fun _ c' => c'.data.regs rC = C ∧ c'.data.regs rWR = w ∧ c'.data.regs rONE = 1 ∧
          c'.data.regs rZ = 0 ∧ c'.data.regs lenR = acc.length ∧ c'.data.regs rX = R ∧
          H ≤ C ∧ (∀ a < H, c'.data.mem a = m0 a) ∧
          Repr (S := pqAtomicSig) w sEnc hb H m0 (.opt (.base (AtomicSort.pbytes s))) salt? R)
        (B := fun _ => B₀) (fun c _ ⟨e, hP⟩ _ => by
          subst e
          exact ⟨⟨by simp [execs, exec, set_regs, C], by simp [execs, exec, set_regs, hP.wrPre.wr],
            by simp [execs, exec, set_regs, hP.wrPre.one], by simp [execs, exec, set_regs, hP.wrPre.zero],
            by simp [execs, exec, set_regs, Function.update_of_ne (hne rX (by decide)), hP.wrPre.len],
            by simp [execs, exec, set_regs, hP.root], hP.hpLeC, fun _ _ => rfl, hP.repr⟩,
            by simp [InstrsTouchedBelow, InstrTouchedBelow]⟩) |>.len_eq rfl
      have sMid : BlockPostTouched (spec := spec) w M p (o + 1) 17
          (fun c => c.data.regs rC = C ∧ c.data.regs rWR = w ∧ c.data.regs rONE = 1 ∧
            c.data.regs rZ = 0 ∧ c.data.regs lenR = acc.length ∧ c.data.regs rX = R ∧
            H ≤ C ∧ (∀ a < H, c.data.mem a = m0 a) ∧
            Repr (S := pqAtomicSig) w sEnc hb H m0 (.opt (.base (AtomicSort.pbytes s))) salt? R)
          (fun _ c' => c'.data.regs rC = C ∧ c'.data.regs rWR = w ∧ c'.data.regs rONE = 1 ∧
            c'.data.regs rZ = 0 ∧ c'.data.regs lenR = acc.length ∧ H ≤ C ∧
            (∀ a < H, c'.data.mem a = m0 a) ∧
            (c'.data.regs rN = 0 ∨
              ∃ bytes, salt? = some bytes ∧ BlobAt w m0 hb H (m0 R) (BitCodec.encode bytes) ∧
                c'.data.regs rN = m0 R + 1 ∧ ∃ k < bytes.length, c'.data.regs rSB = 9 * k + 1))
          (fun _ => B₀) := by
        cases salt? with
        | none =>
            have sT := simple_blockPostTouched (spec := spec) (w := w) (M := M) [RAMInstr.const rN 0] hTI rfl
              (Pre := fun c => c.data.regs rC = C ∧ c.data.regs rWR = w ∧ c.data.regs rONE = 1 ∧
                c.data.regs rZ = 0 ∧ c.data.regs lenR = acc.length ∧ H ≤ C ∧ ∀ a < H, c.data.mem a = m0 a)
              (Post := fun _ c' => c'.data.regs rC = C ∧ c'.data.regs rWR = w ∧ c'.data.regs rONE = 1 ∧
                c'.data.regs rZ = 0 ∧ c'.data.regs lenR = acc.length ∧ H ≤ C ∧
                (∀ a < H, c'.data.mem a = m0 a) ∧ c'.data.regs rN = 0) (B := fun _ => B₀)
              (fun _ _ ⟨hC, hW, h1, hZ, hL, hHC, hm⟩ _ =>
                ⟨⟨by simp [execs, exec, set_regs, hC], by simp [execs, exec, set_regs, hW],
                  by simp [execs, exec, set_regs, h1], by simp [execs, exec, set_regs, hZ],
                  by simp [execs, exec, set_regs, Function.update_of_ne (hne rN (by decide)), hL],
                  hHC, hm, by simp [execs, exec, set_regs]⟩, by simp [InstrsTouchedBelow, InstrTouchedBelow]⟩)
            exact (BlockPostTouched.ite (.eq rX rZ) hbrI hjI sT
              (BlockPostTouched.vacuous (Pre := fun _ => False) (Post := fun _ _ => True) (B := fun _ => 0) (fun _ _ h => h))
              (fun _ _ ⟨hC, hW, h1, hZ, hL, _, hHC, hm, _⟩ _ =>
                ⟨⟨hC, hW, h1, hZ, hL, hHC, hm⟩, le_rfl, fun _ ⟨a, b, c, d, e, f, g, hN⟩ => ⟨a, b, c, d, e, f, g, Or.inl hN⟩⟩)
              (fun _ _ ⟨_, _, _, hZ, _, hX, _, _, hrep⟩ hf => by
                have hR0 : R = 0 := hrep; simp [condHolds, hX, hR0, hZ] at hf)).len_eq (by simp [saltCheckNext_length])
        | some bytes =>
            refine BlockPostTouched.of_exists (α := PLift (0 < R ∧ R < H ∧ BlobAt w m0 hb H (m0 R) (BitCodec.encode bytes) ∧ H ≤ C))
              (Pre := fun _ c => c.data.regs rC = C ∧ c.data.regs rWR = w ∧ c.data.regs rONE = 1 ∧
                c.data.regs rZ = 0 ∧ c.data.regs lenR = acc.length ∧ c.data.regs rX = R ∧
                ∀ a < H, c.data.mem a = m0 a)
              (fun ⟨⟨hRpos, hRlt, hBl, hHC⟩⟩ => by
                obtain ⟨hEP, hEC⟩ := blockAt_app hEI (rfl : ([RAMInstr.load rN rX, .bin .add rN rN rONE, .const rSB 0]).length = 3)
                have sLd := simple_blockPostTouched (spec := spec) (w := w) (M := M)
                  [RAMInstr.load rN rX, .bin .add rN rN rONE, .const rSB 0] hEP rfl
                  (Pre := fun c => c.data.regs rC = C ∧ c.data.regs rWR = w ∧ c.data.regs rONE = 1 ∧
                    c.data.regs rZ = 0 ∧ c.data.regs lenR = acc.length ∧ c.data.regs rX = R ∧
                    ∀ a < H, c.data.mem a = m0 a)
                  (Post := fun _ c' => c'.data.regs rC = C ∧ c'.data.regs rWR = w ∧ c'.data.regs rONE = 1 ∧
                    c'.data.regs rZ = 0 ∧ c'.data.regs lenR = acc.length ∧ c'.data.regs rN = m0 R + 1 ∧
                    c'.data.regs rSB = 0 ∧ ∀ a < H, c'.data.mem a = m0 a) (B := fun _ => B₀)
                  (fun _ _ ⟨hC, hW, h1, hZ, hL, hX, hm⟩ _ =>
                    ⟨⟨by simp [execs, exec, set_regs, hC], by simp [execs, exec, set_regs, hW],
                      by simp [execs, exec, set_regs, h1], by simp [execs, exec, set_regs, hZ],
                      by simp [execs, exec, set_regs, Function.update_of_ne (hne rN (by decide)),
                          Function.update_of_ne (hne rSB (by decide)), hL],
                      by simp [execs, exec, set_regs, RAMBinOp.eval, hX, hm R hRlt, h1],
                      by simp [execs, exec, set_regs], hm⟩,
                     by simp [InstrsTouchedBelow, InstrTouchedBelow, hX, B₀]; omega⟩) |>.len_eq rfl
                have sChk := saltCheckNext_bpt (spec := spec) (M := M) (B₀ := B₀) (k := 0) hw hBl (Nat.zero_le _)
                  (le_trans hHC (Nat.le_add_right _ _)) hEC
                have sE := (sLd.seqC sChk
                  (Post := fun _ c' => c'.data.regs rC = C ∧ c'.data.regs rWR = w ∧ c'.data.regs rONE = 1 ∧
                    c'.data.regs rZ = 0 ∧ c'.data.regs lenR = acc.length ∧ H ≤ C ∧
                    (∀ a < H, c'.data.mem a = m0 a) ∧
                    (c'.data.regs rN = 0 ∨
                      ∃ bytes_1, some bytes = some bytes_1 ∧ BlobAt w m0 hb H (m0 R) (BitCodec.encode bytes_1) ∧
                        c'.data.regs rN = m0 R + 1 ∧ ∃ k < bytes_1.length, c'.data.regs rSB = 9 * k + 1))
                  (fun _ _ _ _ ⟨_, hW, h1, hZ, _, hN, hSB, hm⟩ => ⟨hW, h1, hZ, hN, hSB, hm⟩)
                  (fun _ _ _ _ _ ⟨hC, hW, h1, hZ, hL, _, _, hm⟩ ⟨hm', hr, hres⟩ =>
                    ⟨by rw [hr rC (by decide) (by decide) (by decide) (by decide), hC],
                     by rw [hr rWR (by decide) (by decide) (by decide) (by decide), hW],
                     by rw [hr rONE (by decide) (by decide) (by decide) (by decide), h1],
                     by rw [hr rZ (by decide) (by decide) (by decide) (by decide), hZ],
                     by rw [hr lenR (hne rX (by decide)) (hne rT (by decide)) (hne rSB (by decide)) (hne rN (by decide)), hL],
                     hHC, fun a ha => by rw [hm']; exact hm a ha,
                     by split_ifs at hres with h0
                        · exact Or.inr ⟨bytes, rfl, hBl, hres.1, 0, h0, hres.2⟩
                        · exact Or.inl hres⟩)).len_eq (len' := 14) (by decide)
                exact (BlockPostTouched.ite (.eq rX rZ) hbrI hjI
                  (BlockPostTouched.vacuous (Pre := fun _ => False) (Post := fun _ _ => True) (B := fun _ => 0) (fun _ _ h => h))
                  sE (fun _ _ ⟨_, _, _, hZ, _, hX, _⟩ ht => by
                    simp only [goto] at hX hZ; simp only [condHolds, decide_eq_true_eq, hX, hZ] at ht; omega)
                  (fun _ _ h _ => ⟨h, le_rfl, fun _ h' => h'⟩)).len_eq (by simp [saltCheckNext_length])) |>.mono
              (fun _ _ ⟨hC, hW, h1, hZ, hL, hX, hHC, hm, hrep⟩ => by
                obtain ⟨hRp, _, hRle, _, _, hBl⟩ := hrep
                exact ⟨⟨⟨hRp, by omega, hBl, hHC⟩⟩, hC, hW, h1, hZ, hL, hX, hm⟩)
              (fun _ _ _ _ _ h => h) (fun _ _ _ => le_rfl)
      have s32 := simple_blockPostTouched (spec := spec) (w := w) (M := M)
        [RAMInstr.const rI 8, .bin .add rI rI rI, .bin .add rI rI rI] hS32 rfl
        (Pre := fun c => c.data.regs rC = C ∧ c.data.regs rWR = w ∧ c.data.regs rONE = 1 ∧
          c.data.regs rZ = 0 ∧ c.data.regs lenR = acc.length ∧ H ≤ C ∧ (∀ a < H, c.data.mem a = m0 a) ∧
          (c.data.regs rN = 0 ∨
            ∃ bytes, salt? = some bytes ∧ BlobAt w m0 hb H (m0 R) (BitCodec.encode bytes) ∧
              c.data.regs rN = m0 R + 1 ∧ ∃ k < bytes.length, c.data.regs rSB = 9 * k + 1))
        (Post := fun _ c' => SaltW c') (B := fun _ => B₀)
        (fun _ _ ⟨hC, hW, h1, hZ, hL, hHC, hm, hN⟩ _ =>
          ⟨⟨by simp [execs, exec, set_regs, hC], by simp [execs, exec, set_regs, hW],
            by simp [execs, exec, set_regs, h1], by simp [execs, exec, set_regs, hZ], hHC, hm,
            by simp [execs, exec, set_regs, RAMBinOp.eval, Function.update_of_ne (hne rI (by decide)), hL],
            by simp [execs, exec, set_regs]; exact hN⟩,
           by simp [InstrsTouchedBelow, InstrTouchedBelow]⟩) |>.len_eq rfl
      exact ((sCp.seqC sMid (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)).seqC s32
        (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)).len_eq (by decide)
    have hBodyB : BlockPostTouched (spec := spec) w M p (o + 21 + 1) (effSaltBody lenR (o + 21 + 1)).length
        (fun c => SaltW c ∧ condHolds c (.eq rI rZ) = false) (fun _ c' => SaltW c') (fun _ => B₀) := by
      obtain ⟨hBI, hDec⟩ := blockAt_app hBody
        (by simp [iteC, cpOutK_length, saltCheckNext_length, wrZeroK_length] : (iteC (.eq rN rZ) (o + 21 + 1) _ _).length = 261)
      obtain ⟨hbrB, hjB, hEB, hTB⟩ := iteC_parts hBI
      have sIteB : BlockPostTouched (spec := spec) w M p (o + 21 + 1) 261
          (fun c => SaltW c ∧ condHolds c (.eq rI rZ) = false)
          (fun _ c' => c'.data.regs rC = C ∧ c'.data.regs rWR = w ∧ c'.data.regs rONE = 1 ∧
            c'.data.regs rZ = 0 ∧ H ≤ C ∧ (∀ a < H, c'.data.mem a = m0 a) ∧
            1 ≤ c'.data.regs rI ∧ c'.data.regs lenR + 8 * (c'.data.regs rI - 1) = acc.length + 256 ∧
            (c'.data.regs rN = 0 ∨
              ∃ bytes, salt? = some bytes ∧ BlobAt w m0 hb H (m0 R) (BitCodec.encode bytes) ∧
                c'.data.regs rN = m0 R + 1 ∧ ∃ k < bytes.length, c'.data.regs rSB = 9 * k + 1))
          (fun _ => B₀) := by
        refine BlockPostTouched.of_exists (α := PLift (H ≤ C))
          (Pre := fun _ c => SaltW c ∧ condHolds c (.eq rI rZ) = false)
          (fun ⟨hHC⟩ => by
            have sTB := (wrZeroK_bpt (spec := spec) (M := M) (B₀ := B₀) lenR h13 hw hHC 8 _ hTB).mono
              (Pre' := fun c => SaltW c ∧ condHolds c (.eq rI rZ) = false ∧ c.data.regs rN = 0)
              (Post' := fun _ c' => c'.data.regs rC = C ∧ c'.data.regs rWR = w ∧ c'.data.regs rONE = 1 ∧
                c'.data.regs rZ = 0 ∧ H ≤ C ∧ (∀ a < H, c'.data.mem a = m0 a) ∧
                1 ≤ c'.data.regs rI ∧ c'.data.regs lenR + 8 * (c'.data.regs rI - 1) = acc.length + 256 ∧
                (c'.data.regs rN = 0 ∨
                  ∃ bytes, salt? = some bytes ∧ BlobAt w m0 hb H (m0 R) (BitCodec.encode bytes) ∧
                    c'.data.regs rN = m0 R + 1 ∧ ∃ k < bytes.length, c'.data.regs rSB = 9 * k + 1))
              (fun c _ ⟨⟨hC, hW, h1, hZ, _, _, hLI, _⟩, hq, _⟩ => by
                have hIpos : 1 ≤ c.data.regs rI := by simp [condHolds, hZ] at hq; omega
                exact ⟨hC, hW, h1, hZ, Nat.add_le_add_left (wordsFor_mono (by omega)) C⟩)
              (fun c _ _ ⟨⟨hC, hW, h1, hZ, hHC, hm, hLI, _⟩, hq, hN⟩ _ ⟨hL', hr, hm'⟩ => by
                have hIpos : 1 ≤ c.data.regs rI := by simp [condHolds, hZ] at hq; omega
                have hIeq := hr rI (by decide) (by decide) (by decide) (hne rI (by decide)).symm
                exact ⟨by rw [hr rC (by decide) (by decide) (by decide) (hne rC (by decide)).symm, hC],
                  by rw [hr rWR (by decide) (by decide) (by decide) (hne rWR (by decide)).symm, hW],
                  by rw [hr rONE (by decide) (by decide) (by decide) (hne rONE (by decide)).symm, h1],
                  by rw [hr rZ (by decide) (by decide) (by decide) (hne rZ (by decide)).symm, hZ],
                  hHC, fun a ha => (hm' a ha).trans (hm a ha), by omega, by omega,
                  Or.inl (by rw [hr rN (by decide) (by decide) (by decide) (hne rN (by decide)).symm, hN])⟩)
              (fun _ _ _ => le_rfl)
            have sEB : BlockPostTouched (spec := spec) w M p (o + 21 + 1 + 1)
                (cpOutK lenR 8 (o + 21 + 1 + 1) ++ saltCheckNext (o + 21 + 1 + 1 + 152)).length
                (fun c => SaltW c ∧ condHolds c (.eq rI rZ) = false ∧ c.data.regs rN ≠ 0)
                (fun _ c' => c'.data.regs rC = C ∧ c'.data.regs rWR = w ∧ c'.data.regs rONE = 1 ∧
                  c'.data.regs rZ = 0 ∧ H ≤ C ∧ (∀ a < H, c'.data.mem a = m0 a) ∧
                  1 ≤ c'.data.regs rI ∧ c'.data.regs lenR + 8 * (c'.data.regs rI - 1) = acc.length + 256 ∧
                  (c'.data.regs rN = 0 ∨
                    ∃ bytes, salt? = some bytes ∧ BlobAt w m0 hb H (m0 R) (BitCodec.encode bytes) ∧
                      c'.data.regs rN = m0 R + 1 ∧ ∃ k < bytes.length, c'.data.regs rSB = 9 * k + 1))
                (fun _ => B₀) := by
              obtain ⟨hE1, hE2⟩ := blockAt_app hEB (cpOutK_length lenR 8 _)
              refine BlockPostTouched.of_exists
                (α := Σ bytes : Bytes, Σ k : Nat, PLift (salt? = some bytes ∧
                  BlobAt w m0 hb H (m0 R) (BitCodec.encode bytes) ∧ k < bytes.length))
                (Pre := fun ⟨bytes, k, _⟩ c => SaltW c ∧ condHolds c (.eq rI rZ) = false ∧
                  c.data.regs rN = m0 R + 1 ∧ c.data.regs rSB = 9 * k + 1)
                (Post := fun _ c' => c'.data.regs rC = C ∧ c'.data.regs rWR = w ∧ c'.data.regs rONE = 1 ∧
                  c'.data.regs rZ = 0 ∧ H ≤ C ∧ (∀ a < H, c'.data.mem a = m0 a) ∧
                  1 ≤ c'.data.regs rI ∧ c'.data.regs lenR + 8 * (c'.data.regs rI - 1) = acc.length + 256 ∧
                  (c'.data.regs rN = 0 ∨
                    ∃ bytes, salt? = some bytes ∧ BlobAt w m0 hb H (m0 R) (BitCodec.encode bytes) ∧
                      c'.data.regs rN = m0 R + 1 ∧ ∃ k < bytes.length, c'.data.regs rSB = 9 * k + 1))
                (fun ⟨bytes, k, ⟨hEq, hBl, hk⟩⟩ => by
                  have hlenB := (bytes_encode_byte_slice bytes hk).1
                  have sC := cpOutK_bpt (spec := spec) (M := M) (B₀ := B₀) lenR h13 hw hBl hHC (Nat.le_add_right _ _) 8 (9 * k + 1) _ hlenB hE1
                  have sN := saltCheckNext_bpt (spec := spec) (M := M) (B₀ := B₀) (k := k + 1) hw hBl (by omega)
                    (le_trans hHC (Nat.le_add_right _ _)) hE2
                  exact ((sC.mono (Pre' := fun c => SaltW c ∧ condHolds c (.eq rI rZ) = false ∧
                      c.data.regs rN = m0 R + 1 ∧ c.data.regs rSB = 9 * k + 1)
                    (Post' := fun c c' => c'.data.regs rC = C ∧ c'.data.regs rWR = w ∧
                      c'.data.regs rONE = 1 ∧ c'.data.regs rZ = 0 ∧ c'.data.regs rN = m0 R + 1 ∧
                      c'.data.regs rSB = 9 * (k + 1) ∧ 1 ≤ c'.data.regs rI ∧
                      c'.data.regs lenR + 8 * (c'.data.regs rI - 1) = acc.length + 256 ∧
                      ∀ a < H, c'.data.mem a = m0 a)
                    (fun c _ ⟨⟨hC, hW, h1, hZ, _, hm, hLI, _⟩, hq, hN, hSB⟩ => by
                      have hIp : 1 ≤ c.data.regs rI := by simp [condHolds, hZ] at hq; omega
                      exact ⟨hC, hW, h1, hZ, hN, hSB, hm, le_trans (Nat.add_le_add_left (wordsFor_mono (by omega)) _) le_rfl⟩)
                    (fun c _ _ ⟨⟨hC, hW, h1, hZ, _, _, hLI, _⟩, hq, hN, _⟩ _ ⟨hL', hSB', hr, hm'⟩ => by
                      have hIp : 1 ≤ c.data.regs rI := by simp [condHolds, hZ] at hq; omega
                      have hIeq := hr rI (by decide) (by decide) (by decide) (by decide) (hne rI (by decide)).symm
                      exact ⟨by rw [hr rC (by decide) (by decide) (by decide) (by decide) (hne rC (by decide)).symm, hC],
                        by rw [hr rWR (by decide) (by decide) (by decide) (by decide) (hne rWR (by decide)).symm, hW],
                        by rw [hr rONE (by decide) (by decide) (by decide) (by decide) (hne rONE (by decide)).symm, h1],
                        by rw [hr rZ (by decide) (by decide) (by decide) (by decide) (hne rZ (by decide)).symm, hZ],
                        by rw [hr rN (by decide) (by decide) (by decide) (by decide) (hne rN (by decide)).symm, hN],
                        by omega, by omega, by omega, hm'⟩) (fun _ _ _ => le_rfl)).seqC sN
                    (fun _ _ _ _ ⟨_, hW, h1, hZ, hN, hSB, _, _, hm⟩ => ⟨hW, h1, hZ, hN, hSB, hm⟩)
                    (fun _ _ _ _ _ ⟨hC, hW, h1, hZ, _, _, hIp, hLI, hm⟩ ⟨hm', hr, hres⟩ =>
                      ⟨by rw [hr rC (by decide) (by decide) (by decide) (by decide), hC],
                       by rw [hr rWR (by decide) (by decide) (by decide) (by decide), hW],
                       by rw [hr rONE (by decide) (by decide) (by decide) (by decide), h1],
                       by rw [hr rZ (by decide) (by decide) (by decide) (by decide), hZ],
                       hHC, fun a ha => by rw [hm']; exact hm a ha,
                       by rw [hr rI (by decide) (by decide) (by decide) (by decide)]; exact hIp,
                       by rw [hr lenR (hne rX (by decide)) (hne rT (by decide)) (hne rSB (by decide)) (hne rN (by decide)),
                            hr rI (by decide) (by decide) (by decide) (by decide)]; exact hLI,
                       by split_ifs at hres with hk1
                          · exact Or.inr ⟨bytes, hEq, hBl, hres.1, k + 1, hk1, hres.2⟩
                          · exact Or.inl hres⟩)).len_eq (by simp [cpOutK_length, saltCheckNext_length])) |>.mono
                (fun _ _ ⟨hS, hq, hN⟩ => by
                  rcases hS.2.2.2.2.2.2.2 with h0 | ⟨bytes, hEq, hBl, hNr, k, hk, hSB⟩
                  · exact absurd h0 hN
                  · exact ⟨⟨bytes, k, ⟨hEq, hBl, hk⟩⟩, hS, hq, hNr, hSB⟩)
                (fun _ _ _ _ _ h => h) (fun _ _ _ => le_rfl)
            exact (BlockPostTouched.ite (.eq rN rZ) hbrB hjB sTB sEB
              (fun _ _ ⟨hS, hq⟩ hqt => ⟨⟨hS, hq, by simp [condHolds, hS.2.2.2.1] at hqt; exact hqt⟩, le_rfl, fun _ h => h⟩)
              (fun _ _ ⟨hS, hq⟩ hqf => ⟨⟨hS, hq, by simp [condHolds, hS.2.2.2.1] at hqf; exact hqf⟩, le_rfl, fun _ h => h⟩)).len_eq
              (by simp [cpOutK_length, saltCheckNext_length, wrZeroK_length])) |>.mono
          (fun _ _ ⟨hS, hq⟩ => ⟨⟨hS.2.2.2.2.1⟩, hS, hq⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ => le_rfl)
      have sDec := simple_blockPostTouched (spec := spec) (w := w) (M := M) [RAMInstr.bin .sub rI rI rONE] hDec rfl
        (Pre := fun c => c.data.regs rC = C ∧ c.data.regs rWR = w ∧ c.data.regs rONE = 1 ∧
          c.data.regs rZ = 0 ∧ H ≤ C ∧ (∀ a < H, c.data.mem a = m0 a) ∧
          1 ≤ c.data.regs rI ∧ c.data.regs lenR + 8 * (c.data.regs rI - 1) = acc.length + 256 ∧
          (c.data.regs rN = 0 ∨
            ∃ bytes, salt? = some bytes ∧ BlobAt w m0 hb H (m0 R) (BitCodec.encode bytes) ∧
              c.data.regs rN = m0 R + 1 ∧ ∃ k < bytes.length, c.data.regs rSB = 9 * k + 1))
        (Post := fun _ c' => SaltW c') (B := fun _ => B₀)
        (fun _ _ ⟨hC, hW, h1, hZ, hHC, hm, hIp, hLI, hN⟩ _ =>
          ⟨⟨by simp [execs, exec, set_regs, hC], by simp [execs, exec, set_regs, hW],
            by simp [execs, exec, set_regs, h1], by simp [execs, exec, set_regs, hZ], hHC, hm,
            by simp [execs, exec, set_regs, RAMBinOp.eval, Function.update_of_ne (hne rI (by decide)), h1, hLI],
            by simp [execs, exec, set_regs]; exact hN⟩, by simp [InstrsTouchedBelow, InstrTouchedBelow]⟩) |>.len_eq rfl
      exact (sIteB.seqC sDec (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)).len_eq (effSaltBody_length lenR _).symm
    have hLoopB := (BlockPostTouched.loop (.eq rI rZ) SaltW hbrL hjL (fun _ _ h => h) hBodyB).len_eq
      (len' := 264) (by simp [effSaltBody_length])
    exact ((hInitB.seqC hLoopB (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ => trivial)).len_eq rfl).mono
      (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) (fun _ _ ⟨e, _⟩ => by subst e; exact le_rfl))).toBlockTouched

end EffSaltTouched

/-! ### 4.2 All 19 `PrimQuery` tags, `PqIfaceQuerySerT` (all 6 PQXDH interfaces), and `PqAnsBridge` -/

theorem ptagDomSer_t {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (t : PTag) :
    NSerIT (Native.PqQuerySer.ptagDomSer (w := w) h13 t) :=
  nserPrefixed_t h13 _ (pqFlatSer_t h13 _ _ [])

theorem fmTagDomSer_t {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (t : FirstMsgPTag) :
    NSerIT (Native.PqQuerySer.fmTagDomSer (w := w) h13 t) :=
  nserPrefixed_t h13 _ (pqFlatSer_t h13 _ _ [])

theorem authPTagDomSer_t {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ t : AuthPTag, NSerIT (Native.PqQuerySer.authPTagDomSer (w := w) h13 t)
  | .inl t => ptagDomSer_t h13 t
  | .inr t => fmTagDomSer_t h13 t

theorem sigDdhChalSer_t {w : Nat} :
    ∀ c : ℕ+ ⊕ Unit, NSerIT (Native.PqQuerySer.sigDdhChalSer (w := w) c)
  | .inl m =>
      nserPrefixed_t regQ_ge_13 [true, false]
        (nserBase_t (S := pqAtomicSig) (w := w) regQ_ge_13 (AtomicSort.pbytes m) [])
  | .inr () => nserPrefixed_t regQ_ge_13 [true, true]
      (pqFlatSer_t regQ_ge_13 (sigAndDdhOracle.dom (.inr ())) ⟨trivial, trivial, trivial⟩ [])

/-- Every tag serializer in `S : PqIfaceQuerySer B w` satisfies `NSerIT`. -/
@[expose] def PqIfaceQuerySerT {ιT ιW : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {w : Nat} (S : PqIfaceQuerySer B w) : Prop :=
  ∀ g : I.Tag, NSerIT (S.ser g)

theorem pqAuthPrimQuerySer_t {w : Nat} (hw : 0 < w) :
    PqIfaceQuerySerT (Native.PqQuerySer.pqAuthPrimQuerySer hw) :=
  fun t => authPTagDomSer_t regQ_ge_13 t

theorem pqAuthSigDdhQuerySer_t {w : Nat} (hw : 0 < w) :
    PqIfaceQuerySerT (Native.PqQuerySer.pqAuthSigDdhQuerySer hw)
  | .inl t => nserPrefixed_t regQ_ge_13 [false] (authPTagDomSer_t regQ_ge_13 t)
  | .inr c => sigDdhChalSer_t c

theorem pqPrfMkQuerySer_t {w : Nat} (hw6 : 6 ≤ w) :
    PqIfaceQuerySerT (Native.PqQuerySer.pqPrfMkQuerySer hw6)
  | .inl t => nserPrefixed_t regQ_ge_13 [false] (authPTagDomSer_t regQ_ge_13 t)
  | .inr s => nserPrefixed_t regQ_ge_13 [true] (effSalt32Ser_t regQ_ge_13 hw6 s)

theorem pqPrfHmacQuerySer_t {w : Nat} (hw : 0 < w) :
    PqIfaceQuerySerT (Native.PqQuerySer.pqPrfHmacQuerySer hw)
  | .inl t => nserPrefixed_t regQ_ge_13 [false] (authPTagDomSer_t regQ_ge_13 t)
  | .inr m =>
      nserPrefixed_t regQ_ge_13 [true]
        (nserBase_t (S := pqAtomicSig) (w := w) regQ_ge_13 (AtomicSort.pbytes m) [])

/-- **Closed `DesFOKNT` instance** for `B.desCode w hw g` (`Fits w bs.length` input relation). -/
theorem pqBridge_desFOKNT_of_fits {ιT ιW : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (B : PqIfaceAnsBridge I W) {w : Nat} (hw : 0 < w) (g : I.Tag)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (hc : BlockAt p o (B.desCode w hw g o)) :
    DesFOKNT (spec := spec) w M sEnc p o (B.desLen w hw g) hb regC regQ regT regX (· = regFp)
      (I.cod g) (ndesSlopeTD (B.codLay g) w)
      (fun bs v => bs = layEnc sEnc (B.codLay g) v ∧ Fits w bs.length) := by
  refine ndes_desFOKNT (B.codLay g) (B.layW w g) hw M p o hb regC regQ regT regX (· = regFp) _
    _ nwRegs_regC_regQ regX_ne_regHp keep_regFp (fun bs v ⟨hbs, hf⟩ => ?_) hc
  have hvf := Native.PqAnsBridge.valFitsW_of_layNoNat (B.codLay g) (B.noNat g) v (hbs ▸ hf)
  subst hbs
  have hcst := ndes_slope_cost (enc := sEnc) hw (B.codLay g) (B.layW w g)
    (noListLay_of_layNoNat (B.codLay g) (B.noNat g)) v
  refine ⟨rfl, B.layOK_all g v, hvf, ?_⟩
  unfold ndesSlopeTD
  nlinarith [hcst]

/-- **Polymorphic `SerFOKT`** for `S.serCode g` whenever `PqIfaceQuerySerT S` holds. -/
theorem pqQuerySer_serFOKT {ιT ιW : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {w : Nat} (S : PqIfaceQuerySer B w) (hS : PqIfaceQuerySerT S)
    (hw : 0 < w) (g : I.Tag)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (hc : BlockAt p o (S.serCode g o)) :
    SerFOKT (spec := spec) w M sEnc p o (S.serLen g) hb regX regC regQ (SerKeepN regQ)
      (I.dom g) (S.serTime g)
      (fun n ws x => ws = packBits w (BitCodec.encode (B.toQ g x)) ∧
        n = (BitCodec.encode (B.toQ g x)).length) :=
  nwSer_serFOKT_of hw regQ_ge_13 (S.ser g) (hS g) M p o hb regX
    (fun _ h => h)
    (fun x => by have := S.time_bits_le g x; unfold PqIfaceQuerySer.serTime; omega)
    (fun x => by rw [S.bits_eq g x]; exact ⟨rfl, rfl⟩)
    hc

/-- **`pqLenGuardBlk cap` satisfies `AGuardTagHT P`** for `B.nativeAnsA cap` at tag `g`. -/
theorem pqBridge_lenGuard_aGuardTagHT {ιT ιW : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (B : PqIfaceAnsBridge I W)
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w cap : Nat} {M : RAMMacros} {g : I.Tag}
    [BitCodec (Σ g' : I.Tag, (I.dom g').denote)]
    [BitCodec (Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)]
    (hsplit : ∀ g' x y, aEnc I g' x y = qEnc I g' x ++ layEnc sEnc (B.codLay g') y)
    (hcap : Fits w cap) {p : RAMProgram numRegs} {o : Nat}
    (hblk : BlockAt p o (pqLenGuardBlk cap o))
    (hPA : ∀ x y, P ⟨g, x⟩ y → B.nativeAnsA cap g x y) :
    AGuardTagHT P w M (B.nativeAnsA cap) g p o 5 regQ regC regT (fun _ => 4) :=
  aGuardTagHT_of_controlOrHalt P (pqLenGuardBlk cap o)
    (AGuardOK.atTag (B.lenGuard_aGuardOK hsplit hcap hblk) g)
    hblk (lenGuardBlk_controlOrHalt o cap regQ regT pqGuardD pqGuardK) hPA

/-! ### 4.3 `SessQuerySer` & `SessLayPt` (`NSerIT`, `DesFOKNT`, `nativeQueryPrimOKN[Pt]_HT`) -/

theorem sessFlatSer_t {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : Native.SessQuerySer.tyFlat t = true) (π : List Bool),
      NSerIT (Native.SessQuerySer.flatSer (w := w) h13 t h π)
  | .base b, _, π => nserBase_t h13 b π
  | .unit, _, π => nserUnit_t π
  | .bool, _, π => nserBool_t h13 π
  | .nat, _, π => nserNat_t h13 π
  | .opt t, h, π => nserOpt_t h13 (sessFlatSer_t h13 t h (π ++ [false]))
  | .prod t u, h, π =>
      nserProd_t h13 (sessFlatSer_t h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [false]))
        (sessFlatSer_t h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]))
  | .sum t u, h, π =>
      nserSum_t h13 (sessFlatSer_t h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [true]))
        (sessFlatSer_t h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]))
  | .list _, h, _ | .tbl _, h, _ => Bool.noConfusion h

theorem prefixedFlatSer_t {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (t : Ty S) (h : Native.SessQuerySer.tyFlat t = true) :
    NSerIT (Native.SessQuerySer.prefixedFlatSer (w := w) h13 pre t h) :=
  nserPrefixed_t h13 pre (sessFlatSer_t h13 t h [])

section SessSerializers

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

theorem sessDomSer_t (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (o : SessOp) (ho : Native.SessQuerySer.sessOpFlat o = true) :
    NSerIT (Native.SessQuerySer.sessDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o ho) :=
  prefixedFlatSer_t h13 _ _ _

theorem symOpDomSer_t (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (o : AtomicSymOp) :
    NSerIT (Native.SessQuerySer.symOpDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o) :=
  sessDomSer_t w h13 pre (.sym o) rfl

theorem grpOpDomSer_t (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (o : AtomicGroupOp) :
    NSerIT (Native.SessQuerySer.grpOpDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o) :=
  sessDomSer_t w h13 pre (.grp o) rfl

theorem spqrFlatOpDomSer_t (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (o : AtomicSpqrKemOp) (ho : Native.SessQuerySer.spqrOpFlat o = true) :
    NSerIT (Native.SessQuerySer.spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o ho) :=
  sessDomSer_t w h13 pre (.spqr o) ho

theorem ptEncDomSer_t (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) :
    NSerIT (Native.SessQuerySer.ptEncDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre) :=
  sessDomSer_t w h13 pre .ptEnc rfl

theorem ptDecDomSer_t (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) :
    NSerIT (Native.SessQuerySer.ptDecDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre) :=
  sessDomSer_t w h13 pre .ptDec rfl

theorem curveOpDomSer_t (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (o : AtomicCurveCheckOp) :
    NSerIT (Native.SessQuerySer.curveOpDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o) :=
  sessDomSer_t w h13 pre (.curve o) rfl

theorem samplePtDomSer_t (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) :
    NSerIT (Native.SessQuerySer.samplePtDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre) :=
  sessDomSer_t w h13 pre .samplePt rfl

theorem ckaChalSer_t [SampleableType Pt] (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (g : CKATag) :
    NSerIT (Native.SessQuerySer.ckaChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g) :=
  prefixedFlatSer_t h13 _ _ _

theorem prngChalSer_t [SampleableType Pt] (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (g : PRNGTag) :
    NSerIT (Native.SessQuerySer.prngChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g) :=
  prefixedFlatSer_t h13 _ _ _

theorem fsaeadHeaderChalSer_t [SampleableType Pt] (w : Nat) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (g : FSAEADTag) :
    NSerIT (Native.SessQuerySer.fsaeadHeaderChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g) :=
  prefixedFlatSer_t h13 _ _ _

theorem fig8SmChalSer_t [SampleableType Pt] (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (g : SMTag) :
    NSerIT (Native.SessQuerySer.fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g) :=
  prefixedFlatSer_t h13 _ _ _

theorem fig8SmDFChalSer_t [SampleableType Pt] (w : Nat) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (g : SMTagDF) :
    NSerIT (Native.SessQuerySer.fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g) :=
  prefixedFlatSer_t h13 _ _ _

theorem extractPtPrfChalSer_t (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) :
    NSerIT (Native.SessQuerySer.extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre) :=
  prefixedFlatSer_t h13 _ _ _

theorem saltPrfChalSer_t (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) :
    NSerIT (Native.SessQuerySer.saltPrfChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre) :=
  prefixedFlatSer_t h13 _ _ _

theorem slotOtccaChalSer_t (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (g : OTCCATag) :
    NSerIT (Native.SessQuerySer.slotOtccaChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g) :=
  prefixedFlatSer_t h13 _ _ _

theorem fsaeadPubChalSer_t (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (g : FSAEADTag) :
    NSerIT (Native.SessQuerySer.fsaeadPubChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g) :=
  prefixedFlatSer_t h13 _ _ _

theorem sLayPt_desFOKNT_of_fits [Zero Pt] {w : Nat} (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = Native.SessLayPt.ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true)
    (hno : Native.SessQuerySer.layNoNatTag (Native.SessLayPt.sLayPt ℓ Pt t (adm_noTbl t ha)) = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (hc : BlockAt p o (Native.SessLayPt.sLayPtDesCode w hw t (adm_noTbl t ha) o)) :
    DesFOKNT (spec := spec) w M (Native.PqLay.aEnc ℓ Pt) p o
      (Native.SessLayPt.sLayPtDesLen w hw t (adm_noTbl t ha)) hb
      regC regQ regT regX (· = regFp) t (ndesTD (Native.SessLayPt.sLayPt ℓ Pt t (adm_noTbl t ha)) w)
      (fun bs v => bs = layEnc (Native.PqLay.aEnc ℓ Pt) (Native.SessLayPt.sLayPt ℓ Pt t (adm_noTbl t ha)) v ∧
        Fits w bs.length) :=
  ndes_desFOKNT' (Native.SessLayPt.sLayPt ℓ Pt t (adm_noTbl t ha))
    (Native.SessLayPt.sLayPt_layW w t (adm_noTbl t ha)) hw M p o hb regC regQ regT regX (· = regFp) _
    nwRegs_regC_regQ regX_ne_regHp keep_regFp
    (fun _ v ⟨hbs, hf⟩ =>
      ⟨hbs, Native.SessLayPt.sLayPt_layOK hPt t (adm_noTbl t ha) ha v,
       Native.SessQuerySer.valFitsW_of_layNoNatTag (Native.SessLayPt.sLayPt ℓ Pt t (adm_noTbl t ha)) hno v
         (hbs ▸ hf)⟩) hc

end SessSerializers

end NativeQueries

end Computational.Proofs.WordRAM.Compile.Touched.Queries



