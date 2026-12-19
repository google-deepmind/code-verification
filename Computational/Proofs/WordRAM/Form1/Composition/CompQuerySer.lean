/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.PqQuerySer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqPhaseLaySer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.SessQuerySer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Queries  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.SmReachInv  -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Session.KemFailTrackEpochClamp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodecSchema.Schema  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodecSchema.SerSound  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.CodecSchema.Bridges
meta import Lean

/-!
# Native Query/Answer Compiler Codecs for `compKindIface` and `prefixLiftIface` (`CompQuerySer`)

Untrusted, proofs only. Discharges `QueryCodeOKOn` / `QueryCodeOKOnHT` (`B = 35`), `QueryW N`, `QueryL C`, `QueryR 7`,
linear `XQ` bounds, and honest answer-validity obligations on `RAMMacros.none` for:
* `Inst1.compKindIface S ℓ Pt MP w hw` (`e2eActiveTag`), and
* `Inst2.prefixLiftIface ℓ Pt MP w hw0` (`e2eActiveTag`).
-/

public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer

private meta def isNatLikeType (ty : Lean.Expr) : Bool :=
  let h := ty.cleanupAnnotations.getAppFn
  h.isConstOf ``Nat || h.isConstOf ``Int || h.isConstOf ``Fin

private meta partial def isArithProp (ty : Lean.Expr) : Bool :=
  let ty := ty.cleanupAnnotations
  let h := ty.getAppFn
  if h.isConstOf ``Eq || h.isConstOf ``Ne || h.isConstOf ``LE.le ||
     h.isConstOf ``LT.lt || h.isConstOf ``GE.ge || h.isConstOf ``GT.gt then
    let args := ty.getAppArgs
    args.size >= 1 && isNatLikeType args[0]!
  else if h.isConstOf ``Not then
    let args := ty.getAppArgs
    args.size == 1 && isArithProp args[0]!
  else if h.isConstOf ``And || h.isConstOf ``Or then
    let args := ty.getAppArgs
    args.size == 2 && (isArithProp args[0]! || isArithProp args[1]!)
  else false

private meta def hasRamAccess (e : Lean.Expr) : Bool :=
  (e.find? fun t => match t with
    | .const n _ => let s := n.getString!; s == "mem" || s == "regs" || s == "update"
    | _ => false).isSome

private meta def fvarsOverlap (a b : Lean.FVarIdSet) : Bool :=
  a.any fun fv => b.contains fv

private meta def pmOmegaCore (g : Lean.MVarId) : Lean.MetaM Unit := do
  if (← Lean.Meta.withReducibleAndInstances do
      let saved ← Lean.saveState
      try g.assumption; return true
      catch _ => Lean.restoreState saved; return false) then
    return
  if (← Lean.Meta.withReducible do
      let saved ← Lean.saveState
      try g.refl; return true
      catch _ => Lean.restoreState saved; return false) then
    return
  let isFalseGoal := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations.isConstOf ``False
  let g ← if isFalseGoal then pure g else do
    let some g' ← g.falseOrByContra | return
    pure g'
  g.withContext do
    let type ← g.getType
    let lctx ← Lean.getLCtx
    let tryFacts (facts : List Lean.Expr) : Lean.MetaM Bool := do
      let saved ← Lean.saveState
      try
        let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar type
        Lean.Elab.Tactic.Omega.omega facts g'.mvarId! {}
        let prf ← Lean.instantiateMVars g'
        g.assign prf
        return true
      catch _ =>
        Lean.restoreState saved
        return false
    let mut negFVar? : Option Lean.FVarId := none
    if !isFalseGoal then
      for decl in lctx do
        if decl.isImplementationDetail then continue
        negFVar? := some decl.fvarId
    let mut cands : Array (Lean.Expr × Lean.FVarIdSet × Bool × Bool) := #[]
    for decl in lctx do
      if decl.isImplementationDetail then continue
      if some decl.fvarId == negFVar? then continue
      let ty ← Lean.instantiateMVars decl.type
      if !(← Lean.Meta.isProp ty) then continue
      if !isArithProp ty then continue
      let fvs := (Lean.collectFVars {} ty).fvarSet
      let isAnd := ty.cleanupAnnotations.getAppFn.isConstOf ``And
      let isRam := hasRamAccess ty
      cands := cands.push (decl.toExpr, fvs, !isAnd, !isRam)
    if let some negFVar := negFVar? then
      let negExpr := Lean.mkFVar negFVar
      let negTy ← Lean.instantiateMVars (← Lean.Meta.inferType negExpr)
      if (← tryFacts [negExpr]) then return
      let goalRam := hasRamAccess negTy
      let seed0 := (Lean.collectFVars {} negTy).fvarSet
      let mut t1a : Array Lean.Expr := #[negExpr]
      let mut t1b : Array Lean.Expr := #[negExpr]
      let mut fvs1 := seed0
      for (e, fvs, nonAnd, nonRam) in cands do
        if (nonRam || goalRam) && fvarsOverlap fvs seed0 then
          t1b := t1b.push e
          if nonAnd then t1a := t1a.push e
          fvs1 := fvs.foldl (init := fvs1) fun acc fv => acc.insert fv
      if t1a.size > 1 && (← tryFacts t1a.toList) then return
      if t1b.size > t1a.size && (← tryFacts t1b.toList) then return
      let mut t2 : Array Lean.Expr := #[negExpr]
      for (e, fvs, _, nonRam) in cands do
        if (nonRam || goalRam) && fvarsOverlap fvs fvs1 then
          t2 := t2.push e
      if t2.size > t1b.size && (← tryFacts t2.toList) then return
      let mut t3 : Array Lean.Expr := #[negExpr]
      for (e, _, _, nonRam) in cands do
        if nonRam then t3 := t3.push e
      if t3.size > t2.size && (← tryFacts t3.toList) then return
      let mut t4 : Array Lean.Expr := #[negExpr]
      for (e, _, _, _) in cands do
        t4 := t4.push e
      if (← tryFacts t4.toList) then return
    else
      let mut t3 : Array Lean.Expr := #[]
      for (e, _, _, nonRam) in cands do
        if nonRam then t3 := t3.push e
      if t3.size > 0 && (← tryFacts t3.toList) then return
      let mut t4 : Array Lean.Expr := #[]
      for (e, _, _, _) in cands do
        t4 := t4.push e
      if t4.size > 0 && (← tryFacts t4.toList) then return
    let allHyps := (← Lean.getLocalHyps).toList
    let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar type
    Lean.Elab.Tactic.Omega.omega allHyps g'.mvarId! {}
    let prf ← Lean.instantiateMVars g'
    g.assign prf

local syntax (name := pmOmegaTac) "pm_omega" : tactic

@[local tactic pmOmegaTac]
private meta def elabPmOmega : Lean.Elab.Tactic.Tactic
  | `(tactic| pm_omega) => Lean.Elab.Tactic.liftMetaFinishingTactic pmOmegaCore
  | _ => Lean.Elab.throwUnsupportedSyntax


open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr
  RAMBinOp Fits wordsFor packBits writeWords natToBits ShortAnsAt ansBudgetSum RAMStep ramStep
  ramStepWithin wordBits)
open _root_.ReductionDsl (Sig Ty Ops Comp Iface SigCodec AtomicSort AtomicSymOp AtomicGroupOp
  AtomicSpqrKemOp AtomicPqxdhOp atomicSig PK PtT B PB PU32 U8 U32 U64 BV128 BV256 BV512 PlainT FinT
  bundleT bundleOfV hdrT hdrOfV drKeyT drKeyOfV dhSecretsT sidT sidOfV keyIndQT keyIndQdec keyIndRT
  keyIndRdec recvResultT E2EKeyIndTag E2ESessionTag atomicE2EOps recvResultDec e2eSessionTargetIface
  spqrChainT spqrEpochLinkT spqrDirT spqrPrevEntryT spqrParamsT spqrVnT signalHdrT)
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (GhostState)
open CryptoVerification.E2E (Bytes bhModelSmDefault)
open CryptoVerification.E2E.RAM (MPrimG SessG ModelPrimArgs modelDflt primDflt)
open CryptoVerification.E2E.Abstract (mprimAnsBudget sessPrimAnsBudget sessionGameAnsBound sessionIOBound)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndQuery KeyIndResponse Primitives Setup
  keyIndSpec primSpec)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded keyIndAnsBudget primAnsBudget)
open SessionPrim (SessOp SessPrimQuery sessPrimSpec sessPrimImpl instInhabitedSessCod instInhabitedSessPrimRange)
open MainSecurity.BitCodecProofs (encode_bitVec_length)
open ReductionDsl.OpQuery (WireBij liftIface liftToQ liftAnsFwd withOpQ)
open ReductionDsl.OpQuery.Iface (addRest)
open ReductionDsl.OpQuerySess (symIn spqrIn symOut spqrOut symOutInv spqrOutInv symOutInv_symOut spqrOutInv_spqrOut)
open ReductionDsl.OpQueryE2E (pqxdhQ primImpl_eq_pure_primAns)
open ReductionDsl.OpQueryE2EBij (pqxdhRawEnc pqxdhRawEnc_dec pqxdhRawEntry e2eRawTbl modelRawTbl
  e2eIface e2ePrimBij e2eToP e2eAnsFwd e2eWireBij)
open RamLib.Spec (BlockAt BlockSpec CodeSpec)
open RamLib.Instr (adv goto goto_data condHolds adv_pc goto_pc ramStep_bin ramStep_const
  ramStep_branch ramStep_jump queryCfg queryIn ramStep_query)
open RamLib.Run (InR runIn runIn_out obind mem_support_ramStep_of_ramStepWithin)
open DslWordCodecProofs (packBits_length packBits_length_le)
open Compile.Interface (numRegs regHp regFp Repr ValFitsW wireSpec AnsPred cellPtr Slots)
open Compile.Spec (FramePre compFitsW)
open Compile.SpecG (AnsBits WordsAt JSpec)
open Compile.Phase (regX regC regT regOut regSt)
open Compile.QueryG (regD regQ writeWords_below TailPre TailPost envHead envHead_cons qEnc
  framePre_head qSeg4_exec qSeg4_safe guardRun_queryThen mem_gsupp_query unpackWords_writeWords_take
  runIn_none_of_block queryCfg_regs_ne queryCfg_regs_outLen PrimOKC.mono_time)
open Compile.QueryGN (DesFPreN DesFOKN qSeg3N qSeg3N_exec qSeg3N_safe)
open Compile.Prims (exec execs SafeAll Safe safeAll_append unpackWords_congr Repr_stable loadSlot
  storeSlot straight_spec Repr_update)
open Compile.ExprCompile (Gen blockAt_cast)
open Compile.CompGen (PrimOKC)
open Compile.CompCompileOn (QueryCodeOKOn)
open Compile.ExtAssembleC (QueryCode QueryW QueryL QueryR)
open Compile.Templates.Common (block_mono)
open Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Compile.CodeSizeCompHoles (PrimW sp_storeSlot_regX headD_zero_le)
open Compile.LenGuard (runIn_next runIn_bin_fault runIn_halt)
open Compile.MacroExtDet (DetB det_straight det_seq QFree QFree.cons QFree.append noQ_of_block
  DetB.queries det_of)
open Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB rD fits_mono set_regs navFrom NavIn
  navFrom_append navIn_append nav_stable navCode navCode_data navCode_safe navCode_length_le)
open Compile.MacroWord.Ser (sEnc iteC iteC_parts DetB.len_eq det_param)
open Compile.MacroWord.OpIface (qfree_lit qfree_iteC)
open Compile.MacroWord.SerComb (blockAt_app)
open Compile.MacroWord.SerList (cellPtr_succ)
open Compile.MacroWord.LoopV (loopT)
open Compile.CodecSchema.Schema (WireSchema TagSchema serListPre serListB1 serListB2 serListPostR
  compileSerCode compileSerCode_length qfree_compileSerCode sp_compileSerCode)
open Compile.CodecSchema.Leaves (wrConst_detBT allNoMem instrsTouchedBelow_of_noMem)
open Compile.CodecSchema.SerSound (compileSerCode_detBT detBT_after_navSerS wrPost_toWrPostS)
open Compile.CodecSchema.Sound (nw_desFOKNT ndes_touched)
open Compile.CodecSchema.Bridges (desFOKNT_toTouchedNative)
open Compile.RamSymExec.DetBT4 (smallP_of_maxFields_le)
open Compile.RamSymExec.SymExec (symExecStraight symExecInstr SymState SymRegs SymExpr SymMem
  mkBin SafeAllObls TouchAllObls sym_ite_neg sym_ite_pos execs_onlyWrites symExecStraight_init_sound)
open Native.Layout (Lay TagLay Frame layEnc layEncList tagPay LayOK LayOKList TagOK encList encList_cons)
open Native.LeafSpec (Frame.size RdPre rdNatT WrPre WrPost)
open Native.Code (BitsAt loopC rdBit rdNat rdFix cpN cpFrame cpFrameLen baseFin rdBase wrConst
  rdNat_length cpN_length wrConst_length)
open Native.Bits (bitsAt_append bitsAt_of_packBits_append bitsAt_zero_iff)
open Native.BitsRdAux (rdBit_data rdBit_safe)
open Native.BitsRdBase (Env CpSt cp_regs baseFin_data packBits_nil writeWords_nil writeWords_lt
  packBits_len wordsFor_le_self)
open Native.BitsRd (rdNatOK)
open Native.BitsWrAux (wordsAt_writeWords)
open Native.BitsWr (lenR_ne loopC_parts)
open Native.DesI (NDesI qfree_cpFrame qfree_rdNat nscr_ne)
open Native.DesTag (tagPay_one tagPay_inl tagPay_inr idx_inl idx_inr layEnc_tag)
open Native.Des (LayW TagW ndes ntag)
open Native.DesFOKN (nwP nwP_length nwP_facts nwP_safe nwCode nwCode_length div_split
  div_le_wordsFor bitsAt_norm)
open Native.DesCost (layWB layK tagK layW_of_le ndesTD ndesTD_mono)
open Native.SerI (wrPre_mono wrPre_goto wrConstSeq wrConstSeq_length qfree_wrConstSeq NSerPre NSerI
  nserUnit nserBool nserNat nserBase nwSerPre nwSerPost nwSerPre_length nwSerPre_safe nwSerPre_facts
  nwSerPost_safe nwSerPost_facts SerKeepN nserPrefixed nserProd nserOpt nserSum serKeepN_regFp_regQ)
open Native.PqLay (aEnc pbLay uint8_encode_length)
open Native.PqAnsBridge (nwRegs_regC_regQ regX_ne_regHp keep_regFp)
open Native.PqQuerySer (sp_iteC sp_loopC sp_rdBit sp_putBit sp_navCode sp_wrConst sp_wrConstSeq
  sp_wrBlob sp_wrNat sp_qSeg3N)
open Native.PqPhaseLaySer (nserBranch nserBranchBits nserBranch_len nserBranch_bits_inl
  nserBranch_bits_inr nserBranch_time_inl nserBranch_time_inr sp_nserBranch sp_nserPrefixed sp_nserSum)
open Native.SessLay (aFrame sLay adm list_frameOK vector_bv8_length sLay_layEnc)
open Native.SessAnsBridge (adm_noTbl sessCod_adm sessCodLay_layEnc)
open Native.SessQuerySer (layNoNatTag valFitsW_of_layNoNatTag regQ_ge13 tyFlat flatSer flatSer_bits
  flatTimeConst flatSer_time_le prefixedFlatSer prefixedFlatSer_bits prefixedFlatSer_time_le
  sessOpTagBits sessOpFlat sessDomTy sessDomIn sessDom_noTbl sessDom_bitCodec sessDomSer
  sessDomSer_bits encode_boolToParty sessCod_noNatTag lawful_wireBij_domCodec)
open Compile.Touched.Basic (TouchedBelow InstrTouchedBelow InstrsTouchedBelow
  instrsTouchedBelow_append loadSlot_instrsTouchedBelow BlockTouched runIn_some_mono_T)
open Compile.Touched.MacroWord (DetBT DetBT.of_detB_blockTouched detBT_vac detBT_straight detBT_seq
  detBT_ite_true detBT_ite_false detBT_point detBT_param detBT_loop detBT_loopK
  navCode_instrsTouchedBelow)
open Compile.Touched.Native (NSerIT DesFOKNT rdBit_instrsTouchedBelow_rC wrConstSeq_detBT
  nserPrefixed_t rdNat_blockTouched cpN_detBT ndes_desFOKNT')
open Compile.Touched.Queries (isControlOrHalt controlOrHalt_blockTouched mem_supportWhere_query_inr
  queryCfg_touchedBelow sessFlatSer_t prefixedFlatSer_t sessDomSer_t)
open Compile.Touched.RunOrHalt (HaltOrExit outCfg runInOrHalt runInOrHaltK runInOrHalt_out
  runInOrHalt_deadline runInOrHalt_step runInOrHalt_eq_ite runInOrHalt_sub mem_runInOrHalt_inl_iff
  mem_supportWhere_obind BlockExitsHaltTouchedWhere blockExitsHaltTouchedWhere_of_det
  simple_blockExitsHaltTouchedWhere blockExitsHaltTouchedWhere_seq PrimOKCHT PrimOKCHT.of_primOKC
  PrimOKCHT.toPrimOKC QueryCodeOKOnHT)
open Abstract.ShortAnsWitness (encode_bitvec_len encode_prod_len encode_publicKey_len
  primTightAnsBudget sessPrimTightAnsBudget mprimTightBudget primImpl_tightShortAnsAt
  sessPrimImpl_tightShortAnsAt answersFitAt_sum shortAnsAt_sum_inl_iff)
open Form1.RestrictSupport (supportWhere supportWhere_subset_support mem_supportWhere_bind
  supportWhere_pure)
open Form1.CompositionCodecsLawful (lawful_kindWire_domain lawful_prefixWire_domain)
open Form1.Composition.WireBij (e2eSessionToQ)
open Form1.Composition.Inst1 (compKindIface compKindBij)
open Form1.Composition.Inst2 (isNonHmacE2EOp e2eActiveTag prefixLiftIface prefixWireBij
  instBitCodecPrefixLiftDom stageOneModelImpl)

private theorem fne_of {a b : Fin numRegs} (h : Nat.beq a.val b.val = false) : a ≠ b :=
  fun e => by subst e; rw [Nat.beq_refl] at h; exact Bool.noConfusion h

private theorem lne_of {lenR i : Fin numRegs} (h13 : 13 ≤ lenR.val) (h : Nat.blt i.val 13 = true) : lenR ≠ i :=
  Native.BitsWr.lenR_ne h13 (by rw [Nat.blt_eq] at h; exact h)

private theorem nmem_of {x : Fin numRegs} {l : List (Fin numRegs)}
    (h : l.any (fun y => Nat.beq x.val y.val) = false) : x ∉ l := by
  intro hm; induction l with
  | nil => exact nomatch hm
  | cons y ys ih =>
      simp only [List.any_cons, Bool.or_eq_false_iff] at h
      rcases List.mem_cons.1 hm with rfl | hm'
      · rw [Nat.beq_refl] at h; exact Bool.noConfusion h.1
      · exact ih h.2 hm'

local notation "fne" => fne_of rfl
local notation:max "lne " h:arg => lne_of h rfl
local notation "nle" => Nat.le_of_ble_eq_true rfl
local notation "nmem" => nmem_of rfl
local notation "sp0" => smallP_of_maxFields_le (Nat.zero_le _)
local notation "RIs" => List (RAMInstr numRegs)
local notation "RCfg" => RAMCfg numRegs
local notation "RProg" => RAMProgram numRegs
local notation "bEnc" => BitCodec.encode
local notation "bDec" => BitCodec.decode
set_option quotPrecheck false in
local notation:max "EncFn " S:arg => (b : Sig.Base S) → Sig.den S b → List Bool
local notation:max "WDom " I:arg =>
  Σ g : _root_.ReductionDsl.Iface.Tag I, _root_.ReductionDsl.Ty.denote (_root_.ReductionDsl.Iface.dom I g)
local notation:max "WPair " I:arg =>
  Σ q : (Σ g : _root_.ReductionDsl.Iface.Tag I, _root_.ReductionDsl.Ty.denote (_root_.ReductionDsl.Iface.dom I g)),
    OracleSpec.Range (wireSpec I) q
set_option quotPrecheck false in
local notation:max "PPred " I:arg =>
  ∀ q : (Σ g : _root_.ReductionDsl.Iface.Tag I, _root_.ReductionDsl.Ty.denote (_root_.ReductionDsl.Iface.dom I g)),
    OracleSpec.Range (wireSpec I) q → Prop
local notation:max "E2EOp " ℓ:arg Pt:arg MP:arg =>
  _root_.ReductionDsl.Ops.Op (atomicE2EOps ℓ (Pt := Pt)
    (CryptoVerification.E2E.RAM.ModelPrimArgs.P MP)
    (CryptoVerification.E2E.RAM.SessPrimArgs.C (CryptoVerification.E2E.RAM.ModelPrimArgs.sp MP))
    (CryptoVerification.E2E.RAM.SessPrimArgs.K (CryptoVerification.E2E.RAM.ModelPrimArgs.sp MP))
    (CryptoVerification.E2E.RAM.SessPrimArgs.decT (CryptoVerification.E2E.RAM.ModelPrimArgs.sp MP))
    (CryptoVerification.E2E.RAM.SessPrimArgs.encT (CryptoVerification.E2E.RAM.ModelPrimArgs.sp MP)))
local notation:max "CKI " S:arg ℓ:arg Pt:arg MP:arg w:arg hw:arg => compKindIface S ℓ Pt MP w hw
local notation:max "PLI " ℓ:arg Pt:arg MP:arg w:arg hw0:arg => prefixLiftIface ℓ Pt MP w hw0
local notation:max "KIJ " S:arg ℓ:arg Pt:arg w:arg hw:arg => Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw
local notation:max "KIB " S:arg ℓ:arg Pt:arg w:arg hw:arg => Inst1.e2eKeyIndWireBijR S ℓ Pt w hw
local notation:max "SJ " ℓ:arg Pt:arg w:arg hw0:arg => Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0
local notation:max "SB " ℓ:arg Pt:arg w:arg hw0:arg => Inst2.e2eSessionWireBijR ℓ Pt w hw0
local notation:max "RR " M:arg => CryptoGames.SM.RecvResult M

local macro "ram_fast" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [execs, exec, adv, goto_data, set_regs, RAMData.set, RAMBinOp.eval, SafeAll, Safe,
    InstrsTouchedBelow, InstrTouchedBelow, List.cons_append, List.nil_append, Function.update_self,
    Function.update_of_ne, ne_eq, Fin.mk.injEq, Nat.reduceEqDiff, not_false_eq_true, and_self, and_true,
    true_and, rONE, rZ, rWR, rC, rD, rN, rX, rT, rI, rSB, rR, regHp, regFp, regQ, regOut, regSt, regX,
    regC, regT, regD, $ts,*])

local macro "ram_h" "[" hs:ident,* "]" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => do
  let hsArr : Array (Lean.TSyntax [`term, `Lean.Parser.Tactic.locationType]) := hs.getElems.map fun h => ⟨h.raw⟩
  let hsSimp : Array (Lean.TSyntax `Lean.Parser.Tactic.simpLemma) :=
    hs.getElems.map fun h => ⟨Lean.mkNode `Lean.Parser.Tactic.simpLemma #[Lean.mkNullNode, Lean.mkNullNode, h.raw]⟩
  `(tactic| ((try simp only [rONE, rZ, rWR, rC, rD, rN, rX, rT, rI, rSB, rR, regHp, regFp, regQ,
    regOut, regSt, regX, regC, regT, regD] at $hsArr*); ram_fast [$hsSimp,*, $ts,*]))

local macro "sym_run" h:ident "[" ts:Lean.Parser.Tactic.simpLemma,* "]" blk:term : tactic =>
  `(tactic| (
    obtain ⟨-, -, -, $h⟩ := symExecStraight_init_sound (is := $blk) (st := _) (by
      simp +decide only [symExecStraight, symExecInstr, SymState.init, SymRegs.set, SymRegs.get,
        mkBin, RAMBinOp.eval, ite_true, ite_false, sym_ite_neg, sym_ite_pos,
        Bool.false_eq_true, Bool.true_eq_false, beq_self_eq_true,
        List.cons_append, List.nil_append, List.append_assoc, $ts,*]
      rfl)))

local macro "sym_ev" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp +decide only [SafeAllObls, TouchAllObls, SymRegs.eval, SymRegs.get, SymExpr.eval,
    SymMem.eval, RAMBinOp.eval, ite_true, ite_false, $ts,*])

local macro "dsimp_e2e_sim" : tactic =>
  `(tactic| dsimp only [e2eWireBij, e2eAnsFwd, liftToQ, liftAnsFwd, e2ePrimBij, e2eToP,
    ReductionDsl.OpQuery.WireBij.lift, e2eIface, liftIface, addRest, withOpQ,
    Sum.elim, Option.get, modelRawTbl, e2eRawTbl, pqxdhRawEntry,
    ReductionDsl.OpQueryModelSim.modelPE, ReductionDsl.OpQueryModelSim.modelPP,
    CryptoVerification.E2E.RAM.ModelPrimArgs.sim, CryptoVerification.E2E.RAM.SessPrimArgs.impl,
    sessPrimImpl])

local macro "dsimp_e2e_pure" : tactic =>
  `(tactic| dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get,
    modelRawTbl, e2eRawTbl, pqxdhRawEntry, ReductionDsl.OpQueryModelSim.modelPE,
    ReductionDsl.OpQueryModelSim.modelPP, CryptoVerification.E2E.RAM.ModelPrimArgs.sim,
    CryptoVerification.E2E.RAM.SessPrimArgs.impl, sessPrimImpl])

local macro "dsimp_e2e_dflt" : tactic =>
  `(tactic| dsimp only [prefixWireBij, e2eWireBij, e2eAnsFwd, liftToQ, liftAnsFwd, e2ePrimBij, e2eToP,
    ReductionDsl.OpQuery.WireBij.lift, prefixLiftIface, e2eIface, liftIface, addRest, withOpQ,
    Sum.elim, Option.get, modelRawTbl, e2eRawTbl, pqxdhRawEntry, modelDflt])

private theorem len_le_app {α : Type} (a b : List α) : a.length ≤ (a ++ b).length := by
  rw [List.length_append]; exact Nat.le_add_right _ _

private theorem blockAt_get0 {p : RProg} {o : ℕ} {is : RIs} (hb : BlockAt p o is)
    {e : RAMInstr numRegs} (hk : 0 < is.length := by exact nle) (he : is[0] = e := by rfl) : p[o]? = some e := by
  rw [← he]; simpa only [Nat.add_zero, List.getElem?_eq_getElem hk] using hb 0 hk

private theorem blockAt_get {p : RProg} {o : ℕ} {is : RIs} (hb : BlockAt p o is) (k : ℕ)
    {e : RAMInstr numRegs} (hk : k < is.length := by exact nle) (he : is[k] = e := by rfl) : p[o + k]? = some e := by
  rw [← he]; simpa only [List.getElem?_eq_getElem hk] using hb k hk

private abbrev GuardKeep (c c' : RCfg) : Prop :=
  c'.data.mem = c.data.mem ∧ c'.data.regs regFp = c.data.regs regFp ∧
  c'.data.regs regHp = c.data.regs regHp ∧ c'.data.regs regC = c.data.regs regC ∧
  c'.data.regs regT = c.data.regs regT ∧ c'.data.regs regQ = c.data.regs regQ

private theorem guardKeep_trans {c₁ c₂ c₃ : RCfg} (h₁ : GuardKeep c₁ c₂) (h₂ : GuardKeep c₂ c₃) :
    GuardKeep c₁ c₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1,
   h₂.2.2.2.1.trans h₁.2.2.2.1, h₂.2.2.2.2.1.trans h₁.2.2.2.2.1, h₂.2.2.2.2.2.trans h₁.2.2.2.2.2⟩

private abbrev Keep8 (lenR : Fin numRegs) (c d : RCfg) : Prop :=
  ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ rR → i ≠ lenR → d.data.regs i = c.data.regs i

private theorem not_mem_sw_none {ι : Type} {spec : OracleSpec ι} {α : Type}
    (P : ∀ q : spec.Domain, spec.Range q → Prop) {x : α} (h : some x ∈ supportWhere P (pure (none : Option α))) : False := by
  simp only [supportWhere_pure, Set.mem_singleton_iff, reduceCtorEq] at h

private abbrev DesPostEq {S : Sig} (w hb tD : ℕ) (enc : (b : S.Base) → S.den b → List Bool)
    (t : Ty S) (v : t.denote) (c e : RCfg) : Prop :=
  Repr w enc hb (e.data.regs regHp) e.data.mem t v (e.data.regs regX) ∧
  c.data.regs regHp ≤ e.data.regs regHp ∧ e.data.regs regHp ≤ c.data.regs regHp + tD ∧
  (∀ a < c.data.regs regHp, e.data.mem a = c.data.mem a) ∧ e.data.regs regFp = c.data.regs regFp

/-! ## 0. Public `BitCodec` instances and hoisted `NSerS` structure -/

instance instBitCodecCompKindDom (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) : BitCodec (WDom (CKI S ℓ Pt MP w hw)) :=
  (Inst1.compKindBij S ℓ Pt MP w hw).domCodec

instance instBitCodecCompKindPair (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) : BitCodec (WPair (CKI S ℓ Pt MP w hw)) :=
  (Inst1.compKindBij S ℓ Pt MP w hw).pairCodec

abbrev WrPostS := @Compile.CodecSchema.SerSound.WrPostS
abbrev NSerPreS := @Compile.CodecSchema.SerSound.NSerPreS
abbrev wrPostS_data := @Compile.CodecSchema.SerSound.wrPostS_data
abbrev wrPostS_after_nav := @Compile.CodecSchema.SerSound.wrPostS_after_nav
abbrev wrPre_after_postS := @Compile.CodecSchema.SerSound.wrPre_after_postS
abbrev nserPreS_after_nav := @Compile.CodecSchema.SerSound.nserPreS_after_nav

/-- **Path-based stack-buffered native bit-stream serializer** of `t` at path `π`. -/
structure NSerS {S : Sig} (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool)
    (lenR : Fin numRegs) (stk : ℕ) (t : Ty S) (π : List Bool) where
  code : ℕ → List (RAMInstr numRegs)
  len : ℕ
  code_length : ∀ o, (code o).length = len
  qfree : ∀ o, QFree (code o)
  bits : t.denote → List Bool
  time : t.denote → ℕ
  bits_le_time : ∀ v, (bits v).length ≤ time v
  ok : ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RProg)
    (o hb H R : ℕ) (v : t.denote) (acc : List Bool),
    BlockAt p o (code o) →
    ∃ g, DetB (spec := spec) w M p o len
      (NSerPreS w enc lenR stk hb H R t v π acc (bits v).length) g
      (WrPostS w lenR stk acc (bits v)) (time v)

/-- Touched-address sidecar predicate for `S0 : NSerS`. -/
@[expose] def NSerST {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {t : Ty S₀} {π : List Bool}
    (S0 : NSerS w enc lenR stk t π) : Prop :=
  ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RProg)
    (o hb H R : ℕ) (v : t.denote) (acc : List Bool),
    BlockAt p o (S0.code o) →
    BlockTouched (spec := spec) w M p o S0.len
      (NSerPreS w enc lenR stk hb H R t v π acc (S0.bits v).length)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (S0.bits v).length))

/-! ## 1. Point-width-polymorphic `sLayK`, `keyIndRespLay`, and `SmallP N` for `ndes` / `ntag` -/

/-- Canonical bit width of `Pt` read off `default : Pt`. -/
@[expose] def ptWidth (Pt : Type) [BitCodec Pt] [Inhabited Pt] : ℕ :=
  (bEnc (default : Pt)).length

/-- Payload frame of an atomic sort parameterized by point bit width `kPt`. -/
@[expose] def aFrameK (ℓ kPt : ℕ) : AtomicSort → Option Frame
  | .pbytes _ | .bytes _ => some (.listFixed 8)
  | .pu32 | .u32 => some (.fixed 32)
  | .u8 => some (.fixed 8) | .u64 => some (.fixed 64) | .bv128 => some (.fixed 128)
  | .bv256 | .pk | .idKey => some (.fixed 256) | .bv512 => some (.fixed 512)
  | .plain => some (.fixed (8 * ℓ)) | .pt => some (.fixed kPt)
  | .fin _ | .ghostSt | .binSt => none

private def tyNoPt {ℓ : ℕ} {Pt : Type} : Ty (atomicSig ℓ Pt) → Bool
  | .base .pt | .tbl _ => false | .base _ | .unit | .bool | .nat => true
  | .opt t | .list t => tyNoPt t | .prod t u | .sum t u => tyNoPt t && tyNoPt u

private theorem aFrameK_ok {ℓ kPt : ℕ} {Pt : Type} [BitCodec Pt]
    (b : AtomicSort) (fr : Frame) (hfr : aFrameK ℓ kPt b = some fr)
    (hPt : b = .pt → ∀ p : Pt, (bEnc p).length = kPt) (v : (atomicSig ℓ Pt).den b) :
    fr.OK (aEnc ℓ Pt b v) := by
  cases b <;> simp only [aFrameK, reduceCtorEq, Option.some.injEq] at hfr <;> subst hfr
  all_goals first
    | exact encode_bitVec_length _ | exact list_frameOK (α := UInt8) 8 uint8_encode_length v
    | exact list_frameOK (α := BitVec 8) 8 encode_bitVec_length v | exact vector_bv8_length _ | exact hPt rfl v

/-- Point-width-polymorphic structural layout of a table-free `atomicSig ℓ Pt` type. -/
@[expose] def sLayK (ℓ kPt : ℕ) (Pt : Type) : (t : Ty (atomicSig ℓ Pt)) → t.NoTbl → Lay t
  | .base b, _ => .base b ((aFrameK ℓ kPt b).getD (.fixed 0))
  | .unit, _ => .unit | .bool, _ => .bool | .nat, _ => .nat
  | .opt t, h => .opt (sLayK ℓ kPt Pt t h) | .list t, h => .list (sLayK ℓ kPt Pt t h)
  | .prod t u, h => .prod (sLayK ℓ kPt Pt t h.1) (sLayK ℓ kPt Pt u h.2)
  | .sum t u, h => .sum (sLayK ℓ kPt Pt t h.1) (sLayK ℓ kPt Pt u h.2)
  | .tbl _, h => h.elim

section SLayKProps
variable {ℓ kPt : ℕ} {Pt : Type}

private theorem sLayK_layEnc_eq [BitCodec Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (v : t.denote),
      layEnc (aEnc ℓ Pt) (sLayK ℓ kPt Pt t h) v = layEnc (aEnc ℓ Pt) (sLay ℓ Pt t h) v
  | .base _, _, _ | .unit, _, _ | .bool, _, _ | .nat, _, _ | .opt _, _, none => by simp only [sLayK, sLay, layEnc]
  | .opt t, h, some a => by simp only [sLayK, sLay, layEnc, sLayK_layEnc_eq t h a]
  | .prod t u, h, v => by simp only [sLayK, sLay, layEnc, sLayK_layEnc_eq t h.1 v.1, sLayK_layEnc_eq u h.2 v.2]
  | .sum t _, h, .inl a => by simp only [sLayK, sLay, layEnc, sLayK_layEnc_eq t h.1 a]
  | .sum _ u, h, .inr b => by simp only [sLayK, sLay, layEnc, sLayK_layEnc_eq u h.2 b]
  | .list t, h, l => by
      simp only [sLayK, sLay, layEnc]
      induction l with | nil => simp only [layEncList] | cons a _ ih => simp only [layEncList, sLayK_layEnc_eq t h a, ih]
  | .tbl _, h, _ => h.elim

private theorem sLayK_meta :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl),
      layK (sLayK ℓ kPt Pt t h) = layK (sLay ℓ Pt t h) ∧ layWB (sLayK ℓ kPt Pt t h) = 0
  | .base b, _ => ⟨by cases b <;> rfl, rfl⟩
  | .unit, _ | .bool, _ | .nat, _ => ⟨rfl, rfl⟩
  | .opt t, h | .list t, h => let ⟨hk, hw⟩ := sLayK_meta t h; ⟨by simp only [sLayK, sLay, layK, hk], hw⟩
  | .prod t u, h | .sum t u, h =>
      let ⟨hk1, hw1⟩ := sLayK_meta t h.1; let ⟨hk2, hw2⟩ := sLayK_meta u h.2
      ⟨by simp only [sLayK, sLay, layK, hk1, hk2], by change max _ _ = 0; rw [hw1, hw2]; rfl⟩
  | .tbl _, h => h.elim

private theorem sLay_eq_sLayK_noPt :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl), tyNoPt t = true → sLay ℓ Pt t h = sLayK ℓ 0 Pt t h
  | .base b, _, hnp => by cases b <;> first | exact Bool.noConfusion hnp | rfl
  | .unit, _, _ | .bool, _, _ | .nat, _, _ => rfl
  | .opt t, h, hnp => congrArg Lay.opt (sLay_eq_sLayK_noPt t h hnp)
  | .list t, h, hnp => congrArg Lay.list (sLay_eq_sLayK_noPt t h hnp)
  | .prod t u, h, hnp =>
      let ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hnp
      congrArg₂ Lay.prod (sLay_eq_sLayK_noPt t h.1 h1) (sLay_eq_sLayK_noPt u h.2 h2)
  | .sum t u, h, hnp =>
      let ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hnp
      congrArg₂ Lay.sum (sLay_eq_sLayK_noPt t h.1 h1) (sLay_eq_sLayK_noPt u h.2 h2)
  | .tbl _, h, _ => h.elim

private theorem sLayK_layOK_gen [BitCodec Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl), adm ℓ Pt t = true →
      (tyNoPt t = false → ∀ p : Pt, (bEnc p).length = kPt) → ∀ v : t.denote, LayOK (aEnc ℓ Pt) (sLayK ℓ kPt Pt t h) v
  | .base b, _, ha, hPt, v => by
      have his : (aFrameK ℓ kPt b).isSome = (aFrame ℓ b).isSome := by cases b <;> rfl
      simp only [adm, ← his] at ha; obtain ⟨fr, hfr⟩ := Option.isSome_iff_exists.1 ha
      simp only [sLayK, LayOK, hfr, Option.getD_some]
      exact aFrameK_ok b fr hfr (fun hb => hPt (by subst hb; rfl)) v
  | .unit, _, _, _, _ | .bool, _, _, _, _ | .nat, _, _, _, _ | .opt _, _, _, _, none => by simp only [sLayK, LayOK]
  | .opt t, h, ha, hPt, some a => by simpa only [sLayK, LayOK] using sLayK_layOK_gen t h ha hPt a
  | .prod t u, h, ha, hPt, v => by
      let ⟨ha1, ha2⟩ := Bool.and_eq_true_iff.1 ha
      simp only [sLayK, LayOK]
      exact ⟨sLayK_layOK_gen t h.1 ha1 (fun ht => hPt (by simp only [tyNoPt, ht, Bool.false_and])) v.1,
        sLayK_layOK_gen u h.2 ha2 (fun hu => hPt (by simp only [tyNoPt, hu, Bool.and_false])) v.2⟩
  | .sum t _, h, ha, hPt, .inl a => by
      simpa only [sLayK, LayOK] using sLayK_layOK_gen t h.1 (Bool.and_eq_true_iff.1 ha).1
        (fun ht => hPt (by simp only [tyNoPt, ht, Bool.false_and])) a
  | .sum _ u, h, ha, hPt, .inr b => by
      simpa only [sLayK, LayOK] using sLayK_layOK_gen u h.2 (Bool.and_eq_true_iff.1 ha).2
        (fun hu => hPt (by simp only [tyNoPt, hu, Bool.and_false])) b
  | .list t, h, ha, hPt, l => by
      simp only [sLayK, LayOK]
      induction l with
      | nil => simp only [LayOKList]
      | cons a _ ih => simp only [LayOKList]; exact ⟨sLayK_layOK_gen t h ha hPt a, ih⟩
  | .tbl _, h, _, _, _ => h.elim

end SLayKProps

private theorem nw_ndes_desFOKNT {S : Sig} {w : ℕ} (hw : 0 < w)
    {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S} (L : Lay t) (hL : LayW w L)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RProg) (o hb : ℕ) {In : List Bool → t.denote → Prop}
    (hIn : ∀ bs v, In bs v → bs = layEnc enc L v ∧ LayOK enc L v ∧ ValFitsW w enc t v)
    (hc : BlockAt p o (nwCode (ndes w enc hw L hL) regC regQ regX o)) :
    DesFOKNT (spec := spec) w M enc p o (8 + (ndes w enc hw L hL).len + 1) hb
      regC regQ regT regX (· = regFp) t (ndesTD L w) In :=
  desFOKNT_toTouchedNative (nw_desFOKNT _ (ndes_touched hw L hL) hw M p o hb
    regC regQ regT regX (· = regFp) _ _ nwRegs_regC_regQ regX_ne_regHp keep_regFp
    (fun bs v hv => by
      obtain ⟨henc, hok, hvf⟩ := hIn bs v hv
      have hc0 := Native.DesCost.ndes_cost (enc := enc) hw L hL v; rw [← henc] at hc0
      exact ⟨henc, hok, hvf, by unfold ndesTD; rw [Nat.add_mul, Nat.one_mul]; pm_omega⟩) hc)

theorem sLayK_layW (ℓ kPt w : ℕ) (Pt : Type) (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) :
    LayW w (sLayK ℓ kPt Pt t h) :=
  layW_of_le (sLayK ℓ kPt Pt t h) (by rw [(sLayK_meta (kPt := kPt) t h).2]; exact Nat.zero_le w)

@[expose] def sLayKDesCode (ℓ kPt w : ℕ) (Pt : Type) [BitCodec Pt] (hw : 0 < w)
    (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : ℕ) : RIs :=
  nwCode (ndes w (aEnc ℓ Pt) hw (sLayK ℓ kPt Pt t h) (sLayK_layW ℓ kPt w Pt t h)) regC regQ regX o

@[expose] def sLayKDesLen (ℓ kPt w : ℕ) (Pt : Type) [BitCodec Pt] (hw : 0 < w)
    (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) : ℕ :=
  8 + (ndes w (aEnc ℓ Pt) hw (sLayK ℓ kPt Pt t h) (sLayK_layW ℓ kPt w Pt t h)).len + 1

theorem sLayKDesCode_length (ℓ kPt w : ℕ) (Pt : Type) [BitCodec Pt] (hw : 0 < w)
    (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : ℕ) :
    (sLayKDesCode ℓ kPt w Pt hw t h o).length = sLayKDesLen ℓ kPt w Pt hw t h := nwCode_length _ _ _ _ _

section SLayKDesSec
variable {ℓ kPt w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 0 < w)
  (hPt : ∀ p : Pt, (bEnc p).length = kPt) (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true)
include hPt

theorem sLayK_desFOKNT {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RProg) (o hb : ℕ)
    (hc : BlockAt p o (sLayKDesCode ℓ kPt w Pt hw t (adm_noTbl t ha) o)) :
    DesFOKNT (spec := spec) w M (aEnc ℓ Pt) p o (sLayKDesLen ℓ kPt w Pt hw t (adm_noTbl t ha)) hb
      regC regQ regT regX (· = regFp) t (ndesTD (sLay ℓ Pt t (adm_noTbl t ha)) w)
      (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLay ℓ Pt t (adm_noTbl t ha)) v ∧ ValFitsW w (aEnc ℓ Pt) t v) := by
  have hTD : ndesTD (sLayK ℓ kPt Pt t (adm_noTbl t ha)) w = ndesTD (sLay ℓ Pt t (adm_noTbl t ha)) w := by
    unfold ndesTD; rw [(sLayK_meta (kPt := kPt) t _).1]
  rw [← hTD]
  exact nw_ndes_desFOKNT hw _ _ M p o hb (fun _ v ⟨hbs, hvf⟩ =>
    ⟨hbs.trans (sLayK_layEnc_eq t (adm_noTbl t ha) v).symm, sLayK_layOK_gen t _ ha (fun _ => hPt) v, hvf⟩) hc

theorem sLayK_desFOKN {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RProg) (o hb : ℕ)
    (hc : BlockAt p o (sLayKDesCode ℓ kPt w Pt hw t (adm_noTbl t ha) o)) :
    DesFOKN (spec := spec) w M (aEnc ℓ Pt) p o (sLayKDesLen ℓ kPt w Pt hw t (adm_noTbl t ha)) hb
      regC regQ regT regX (· = regFp) t (ndesTD (sLay ℓ Pt t (adm_noTbl t ha)) w)
      (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLay ℓ Pt t (adm_noTbl t ha)) v ∧ ValFitsW w (aEnc ℓ Pt) t v) :=
  (sLayK_desFOKNT hw hPt t ha M p o hb hc).1

theorem sLayK_desFOKNT_of_fits (hno : layNoNatTag (sLay ℓ Pt t (adm_noTbl t ha)) = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RProg) (o hb : ℕ)
    (hc : BlockAt p o (sLayKDesCode ℓ kPt w Pt hw t (adm_noTbl t ha) o)) :
    DesFOKNT (spec := spec) w M (aEnc ℓ Pt) p o (sLayKDesLen ℓ kPt w Pt hw t (adm_noTbl t ha)) hb
      regC regQ regT regX (· = regFp) t (ndesTD (sLay ℓ Pt t (adm_noTbl t ha)) w)
      (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLay ℓ Pt t (adm_noTbl t ha)) v ∧ Fits w bs.length) :=
  let hS := sLayK_desFOKNT (spec := spec) hw hPt t ha M p o hb hc
  ⟨fun pre bs v ⟨hbs, hf⟩ => hS.1 pre bs v ⟨hbs, valFitsW_of_layNoNatTag _ hno v (hbs ▸ hf)⟩,
   fun pre bs v ⟨hbs, hf⟩ => hS.2 pre bs v ⟨hbs, valFitsW_of_layNoNatTag _ hno v (hbs ▸ hf)⟩⟩

theorem sLayK_desFOKN_of_fits (hno : layNoNatTag (sLay ℓ Pt t (adm_noTbl t ha)) = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RProg) (o hb : ℕ)
    (hc : BlockAt p o (sLayKDesCode ℓ kPt w Pt hw t (adm_noTbl t ha) o)) :
    DesFOKN (spec := spec) w M (aEnc ℓ Pt) p o (sLayKDesLen ℓ kPt w Pt hw t (adm_noTbl t ha)) hb
      regC regQ regT regX (· = regFp) t (ndesTD (sLay ℓ Pt t (adm_noTbl t ha)) w)
      (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLay ℓ Pt t (adm_noTbl t ha)) v ∧ Fits w bs.length) :=
  (sLayK_desFOKNT_of_fits hw hPt t ha hno M p o hb hc).1

end SLayKDesSec

/-! ### 1.2 `keyIndRespLay` (`Lay keyIndRT`) -/

@[expose] def keyIndRespChain (ℓ : ℕ) (Pt : Type) : TagLay (keyIndRT (ℓ := ℓ) (Pt := Pt)) :=
  let pb32 := pbLay (ℓ := ℓ) (Pt := Pt) 32
  let bL := sLay ℓ Pt bundleT (adm_noTbl (ℓ := ℓ) (Pt := Pt) bundleT rfl)
  let hL := sLay ℓ Pt hdrT (adm_noTbl (ℓ := ℓ) (Pt := Pt) hdrT rfl)
  let dL := sLay ℓ Pt drKeyT (adm_noTbl (ℓ := ℓ) (Pt := Pt) drKeyT rfl)
  let sL := sLay ℓ Pt dhSecretsT (adm_noTbl (ℓ := ℓ) (Pt := Pt) dhSecretsT rfl)
  .cons .unit (.cons (.prod pb32 pb32) (.cons pb32 (.cons (.prod pb32 pb32)
    (.cons bL (.cons hL (.cons (.prod dL hL) (.cons .unit (.cons dL (.cons sL (.one pb32))))))))))

@[expose] def keyIndRespLay (ℓ : ℕ) (Pt : Type) : Lay (keyIndRT (ℓ := ℓ) (Pt := Pt)) :=
  .tag (keyIndRespChain ℓ Pt)

theorem keyIndRespLay_layW (ℓ w : ℕ) (Pt : Type) (hw4 : 4 ≤ w) : LayW w (keyIndRespLay ℓ Pt) :=
  ⟨by change (10 : ℕ) < 2 ^ w; have : 16 ≤ 2 ^ w := Nat.pow_le_pow_right (n := 2) nle hw4; pm_omega,
   by simp only [keyIndRespChain, TagW, LayW, pbLay, sLay, bundleT, hdrT, drKeyT, dhSecretsT, PB, PU32, and_self]⟩

theorem keyIndRespLay_layOK (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (v : (keyIndRT (ℓ := ℓ) (Pt := Pt)).denote) : LayOK (aEnc ℓ Pt) (keyIndRespLay ℓ Pt) v := by
  have hB : ∀ {k : ℕ+} (x : (PB (ℓ := ℓ) (Pt := Pt) k).denote), (Frame.listFixed 8).OK (aEnc ℓ Pt (.pbytes k) x) :=
    fun x => list_frameOK (α := UInt8) 8 uint8_encode_length x
  have hNP : ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl), adm ℓ Pt t = true → tyNoPt t = true →
      ∀ x : t.denote, LayOK (aEnc ℓ Pt) (sLay ℓ Pt t h) x := fun t h ha hnp x => by
    rw [sLay_eq_sLayK_noPt t h hnp]; exact sLayK_layOK_gen t h ha (fun hc => by rw [hnp] at hc; exact Bool.noConfusion hc) x
  rw [keyIndRespLay, LayOK]; dsimp only [keyIndRespChain]
  rcases v with ⟨⟩ | ⟨_, _⟩ | _ | ⟨_, _⟩ | _ | _ | ⟨_, _⟩ | ⟨⟩ | _ | _ | _
  all_goals (repeat rw [TagOK])
  all_goals (try simp only [LayOK, pbLay])
  all_goals first
    | exact hNP _ _ rfl rfl _ | exact ⟨hNP _ _ rfl rfl _, hNP _ _ rfl rfl _⟩
    | exact hB _ | exact ⟨hB _, hB _⟩

private theorem bundle_bits_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (v : (bundleT (ℓ := ℓ) (Pt := Pt)).denote) :
    (bundleT.bitCodec (adm_noTbl _ rfl)).encode v = bEnc (bundleOfV v) := by
  rcases v with ⟨_, _, _, _, _ | ⟨_, _⟩, _, _, _⟩ <;>
    (delta SignalPqxdh.NativeCodecs.instBitCodecPreKeyBundleInput
     dsimp only [bundleOfV, SignalPqxdh.NativeCodecs.enc, BitCodec.encode]; simp only [List.append_assoc])

private theorem hdr_bits_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (v : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) :
    (hdrT.bitCodec (adm_noTbl _ rfl)).encode v = bEnc (hdrOfV v) := by
  rcases v with ⟨_, _, _, _ | _, _, _⟩ <;>
    (delta SignalPqxdh.NativeCodecs.instBitCodecHandshakeHdr
     dsimp only [hdrOfV, SignalPqxdh.NativeCodecs.enc, BitCodec.encode]; simp only [List.append_assoc])

private theorem sLay_drKey_layEnc (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (h : (drKeyT (ℓ := ℓ) (Pt := Pt)).NoTbl) (v : (drKeyT (ℓ := ℓ) (Pt := Pt)).denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt drKeyT h) v = bEnc (drKeyOfV v) := by
  rw [sLay_layEnc drKeyT h v]; exact (List.append_assoc _ _ _).symm

theorem keyIndRespLay_layEnc (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (v : (keyIndRT (ℓ := ℓ) (Pt := Pt)).denote) :
    layEnc (aEnc ℓ Pt) (keyIndRespLay ℓ Pt) v = bEnc (keyIndRdec v) := by
  have hBnd : ∀ x, layEnc (aEnc ℓ Pt) (sLay ℓ Pt bundleT (adm_noTbl _ rfl)) x = bEnc (bundleOfV x) :=
    fun x => (sLay_layEnc bundleT _ x).trans (bundle_bits_eq x)
  have hHdr : ∀ x, layEnc (aEnc ℓ Pt) (sLay ℓ Pt hdrT (adm_noTbl _ rfl)) x = bEnc (hdrOfV x) :=
    fun x => (sLay_layEnc hdrT _ x).trans (hdr_bits_eq x)
  rw [keyIndRespLay, layEnc_tag]; dsimp only [keyIndRespChain]
  rcases v with ⟨⟩ | ⟨_, _⟩ | _ | ⟨_, _⟩ | _ | _ | ⟨_, _⟩ | ⟨⟩ | _ | ⟨_, _, _, _⟩ | _
  all_goals (repeat rw [idx_inr, tagPay_inr])
  all_goals ((try rw [idx_inl, tagPay_inl]); (try rw [tagPay_one]))
  all_goals (try first
    | (rw [hBnd]; rfl) | (rw [hHdr]; rfl) | (rw [sLay_drKey_layEnc]; rfl)
    | (simp only [layEnc, sLay_drKey_layEnc, hHdr, keyIndRdec]; exact (List.append_assoc _ _ _).symm)
    | (simp only [layEnc, pbLay, TagLay.idx, List.append_nil]; rfl)
    | (delta SignalPqxdh.NativeCodecs.instBitCodecKeyIndResponse
       simp only [layEnc, pbLay, aEnc, keyIndRdec, BitCodec.encode, SignalPqxdh.NativeCodecs.enc, List.append_assoc]; done))
  have hL : ∀ l : List (List UInt8), layEncList (aEnc ℓ Pt)
      (Lay.base (S := atomicSig ℓ Pt) (.pbytes 32) ((aFrame ℓ (.pbytes 32)).getD (.fixed 0))) l = bEnc l :=
    fun l => by simpa only [sLay, layEnc] using sLay_layEnc (ℓ := ℓ) (Pt := Pt) (.list (PB 32)) (adm_noTbl _ rfl) l
  delta SignalPqxdh.NativeCodecs.instBitCodecKeyIndResponse
  simp only [dhSecretsT, sLay, layEnc, hL, TagLay.idx, keyIndRdec, BitCodec.encode,
    SignalPqxdh.NativeCodecs.enc, List.append_assoc]

private def tagNoNatTag {S : Sig} : {t : Ty S} → TagLay t → Bool
  | _, .one L => layNoNatTag L | _, .cons L T => layNoNatTag L && tagNoNatTag T

private theorem valFitsW_of_tagNoNat {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} :
    ∀ {t : Ty S} (T : TagLay t), tagNoNatTag T = true → ∀ (v : t.denote), Fits w (tagPay enc T v).length → ValFitsW w enc t v
  | _, .one L, h, v, hf => valFitsW_of_layNoNatTag L h v (by rwa [tagPay_one] at hf)
  | _, .cons L T, h, .inl a, hf => valFitsW_of_layNoNatTag L (Bool.and_eq_true_iff.1 h).1 a (by rwa [tagPay_inl L T a] at hf)
  | _, .cons L T, h, .inr b, hf => valFitsW_of_tagNoNat T (Bool.and_eq_true_iff.1 h).2 b (by rwa [tagPay_inr L T b] at hf)

theorem keyIndRespLay_valFitsW (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (v : (keyIndRT (ℓ := ℓ) (Pt := Pt)).denote) (hf : Fits w (layEnc (aEnc ℓ Pt) (keyIndRespLay ℓ Pt) v).length) :
    ValFitsW w (aEnc ℓ Pt) keyIndRT v :=
  valFitsW_of_tagNoNat (keyIndRespChain ℓ Pt) rfl v
    (fits_mono hf (by simp only [keyIndRespLay, layEnc_tag, List.length_append, Nat.le_add_left]))

@[expose] def keyIndRespDesCode (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w) (o : ℕ) : RIs :=
  nwCode (ndes w (aEnc ℓ Pt) (by pm_omega) (keyIndRespLay ℓ Pt) (keyIndRespLay_layW ℓ w Pt hw4)) regC regQ regX o

@[expose] def keyIndRespDesLen (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w) : ℕ :=
  8 + (ndes w (aEnc ℓ Pt) (by pm_omega) (keyIndRespLay ℓ Pt) (keyIndRespLay_layW ℓ w Pt hw4)).len + 1

theorem keyIndRespDesCode_length (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w) (o : ℕ) :
    (keyIndRespDesCode ℓ w Pt hw4 o).length = keyIndRespDesLen ℓ w Pt hw4 := nwCode_length _ _ _ _ _

theorem keyIndResp_desFOKNT {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw4 : 4 ≤ w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RProg) (o hb : ℕ) (hc : BlockAt p o (keyIndRespDesCode ℓ w Pt hw4 o)) :
    DesFOKNT (spec := spec) w M (aEnc ℓ Pt) p o (keyIndRespDesLen ℓ w Pt hw4) hb
      regC regQ regT regX (· = regFp) keyIndRT (ndesTD (keyIndRespLay ℓ Pt) w)
      (fun bs v => bs = bEnc (keyIndRdec v) ∧ Fits w bs.length) :=
  nw_ndes_desFOKNT (by pm_omega) (keyIndRespLay ℓ Pt) (keyIndRespLay_layW ℓ w Pt hw4) M p o hb
    (fun _ v ⟨hbs, hf⟩ =>
      let henc := hbs.trans (keyIndRespLay_layEnc ℓ Pt v).symm
      ⟨henc, keyIndRespLay_layOK ℓ Pt v, keyIndRespLay_valFitsW ℓ w Pt v (henc ▸ hf)⟩) hc

theorem keyIndResp_desFOKN {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw4 : 4 ≤ w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RProg) (o hb : ℕ) (hc : BlockAt p o (keyIndRespDesCode ℓ w Pt hw4 o)) :
    DesFOKN (spec := spec) w M (aEnc ℓ Pt) p o (keyIndRespDesLen ℓ w Pt hw4) hb
      regC regQ regT regX (· = regFp) keyIndRT (ndesTD (keyIndRespLay ℓ Pt) w)
      (fun bs v => bs = bEnc (keyIndRdec v) ∧ Fits w bs.length) :=
  (keyIndResp_desFOKNT hw4 M p o hb hc).1

/-! ### 1.3 `SmallP N` and static code-length bounds for arbitrary `ndes` / `ntag` -/

/-- Largest literal constant appearing inside `cpFrame fr`. -/
@[expose] def frameMax : Frame → ℕ
  | .fixed k | .listFixed k => k | .seq f g => max (frameMax f) (frameMax g)

mutual
@[expose] def layFrameMax {S : Sig} : {t : Ty S} → Lay t → ℕ
  | _, .unit => 0 | _, .nat => 0 | _, .bool => 1 | _, .natFix k => max 1 k | _, .base _ fr => frameMax fr
  | _, .opt L => max 1 (layFrameMax L) | _, .list L => max 1 (layFrameMax L)
  | _, .prod L M => max (layFrameMax L) (layFrameMax M)
  | _, .sum L M => max 1 (max (layFrameMax L) (layFrameMax M)) | _, .tag T => max 1 (tagFrameMax T)

@[expose] def tagFrameMax {S : Sig} : {t : Ty S} → TagLay t → ℕ
  | _, .one L => layFrameMax L | _, .cons L T => max (layFrameMax L) (tagFrameMax T)
end

mutual
@[expose] def ndesStaticLen {S : Sig} : {t : Ty S} → Lay t → ℕ
  | _, .unit => 1 | _, .bool => 17 | _, .nat => 49 | _, .natFix _ => 17 | _, .base _ fr => (cpFrameLen fr + 8) + 1
  | _, .opt L => 16 + ((5 + (ndesStaticLen L + 2)) + 2 + 1)
  | _, .prod L M => 6 + (ndesStaticLen L + (1 + (ndesStaticLen M + 2)))
  | _, .sum L M => 16 + ((7 + (ndesStaticLen M + 2)) + 2 + (7 + (ndesStaticLen L + 2)))
  | _, .list L => 9 + (16 + ((15 + (ndesStaticLen L + (3 + 16)) + 2) + 3))
  | _, .tag T => 48 + 1 + ntagStaticLen T

@[expose] def ntagStaticLen {S : Sig} : {t : Ty S} → TagLay t → ℕ
  | _, .one L => ndesStaticLen L | _, .cons L T => (8 + (ntagStaticLen T + 2)) + 2 + (7 + (ndesStaticLen L + 2))
end

private theorem frameMaxK_eq : ∀ fr : Frame, Compile.CodecSchema.Schema.frameMaxK fr = frameMax fr
  | .fixed _ | .listFixed _ => rfl
  | .seq f g => congrArg₂ max (frameMaxK_eq f) (frameMaxK_eq g)

section LaySchema
variable {S : Sig}

mutual
private def layToSchema : {t : Ty S} → Lay t → WireSchema S t
  | _, .unit => .unit | _, .bool => .bool | _, .nat => .nat | _, .natFix k => .fixed k
  | _, .base b fr => .blob b fr | _, .opt L => .opt (layToSchema L)
  | _, .prod L M => .prod (layToSchema L) (layToSchema M) | _, .sum L M => .sum (layToSchema L) (layToSchema M)
  | _, .list L => .list (layToSchema L) | _, .tag T => .tagged (tagToSchema T)

private def tagToSchema : {t : Ty S} → TagLay t → TagSchema S t
  | _, .one L => .one (layToSchema L) | _, .cons L T => .cons (layToSchema L) (tagToSchema T)
end

mutual
private theorem layToSchema_props : ∀ {t : Ty S} (L : Lay t),
    (layToSchema L).toLay = L ∧ (layToSchema L).desMaxK ≤ layFrameMax L ∧ (layToSchema L).desLen = ndesStaticLen L
  | _, .unit => ⟨rfl, le_rfl, rfl⟩ | _, .bool => ⟨rfl, le_rfl, rfl⟩ | _, .nat => ⟨rfl, le_rfl, rfl⟩
  | _, .natFix _ => ⟨rfl, Nat.le_max_right _ _, rfl⟩ | _, .base _ fr => ⟨rfl, le_of_eq (frameMaxK_eq fr), rfl⟩
  | _, .opt L => let ⟨h1, h2, h3⟩ := layToSchema_props L
      ⟨congrArg Lay.opt h1, max_le_max le_rfl h2, by simp only [layToSchema, WireSchema.desLen, ndesStaticLen, h3]⟩
  | _, .list L => let ⟨h1, h2, h3⟩ := layToSchema_props L
      ⟨congrArg Lay.list h1, max_le_max le_rfl h2, by simp only [layToSchema, WireSchema.desLen, ndesStaticLen, h3]⟩
  | _, .prod L M => let ⟨h1, h2, h3⟩ := layToSchema_props L; let ⟨k1, k2, k3⟩ := layToSchema_props M
      ⟨congrArg₂ Lay.prod h1 k1, max_le_max h2 k2, by simp only [layToSchema, WireSchema.desLen, ndesStaticLen, h3, k3]⟩
  | _, .sum L M => let ⟨h1, h2, h3⟩ := layToSchema_props L; let ⟨k1, k2, k3⟩ := layToSchema_props M
      ⟨congrArg₂ Lay.sum h1 k1, max_le_max le_rfl (max_le_max h2 k2), by simp only [layToSchema, WireSchema.desLen, ndesStaticLen, h3, k3]⟩
  | _, .tag T => let ⟨h1, h2, h3⟩ := tagToSchema_props T
      ⟨congrArg Lay.tag h1, le_trans h2 (Nat.le_max_right _ _), by simp only [layToSchema, WireSchema.desLen, ndesStaticLen, h3]⟩

private theorem tagToSchema_props : ∀ {t : Ty S} (T : TagLay t),
    (tagToSchema T).toLay = T ∧ (tagToSchema T).desMaxK ≤ tagFrameMax T ∧ (tagToSchema T).desLen = ntagStaticLen T
  | _, .one L => let ⟨h1, h2, h3⟩ := layToSchema_props L; ⟨congrArg TagLay.one h1, h2, h3⟩
  | _, .cons L T => let ⟨h1, h2, h3⟩ := layToSchema_props L; let ⟨k1, k2, k3⟩ := tagToSchema_props T
      ⟨congrArg₂ TagLay.cons h1 k1, max_le_max h2 k2, by simp only [tagToSchema, TagSchema.desLen, ntagStaticLen, h3, k3]⟩
end

end LaySchema

theorem ndes_len_eq_static {S : Sig} {w : ℕ} (enc : (b : S.Base) → S.den b → List Bool)
    (hw : 0 < w) {t : Ty S} (L : Lay t) (hL : LayW w L) : (ndes w enc hw L hL).len = ndesStaticLen L := by
  have hAux : ∀ (L' : Lay t) (hL' : LayW w L'), (layToSchema L).toLay = L' → (ndes w enc hw L' hL').len = (layToSchema L).desLen := by
    rintro _ hL' rfl; exact Compile.CodecSchema.Schema.compileDesNode_len w enc hw (layToSchema L) (((layToSchema L).wf_iff_layW w).2 hL')
  rw [← (layToSchema_props L).2.2]; exact hAux L hL (layToSchema_props L).1

theorem ntag_len_eq_static {S : Sig} {w : ℕ} (enc : (b : S.Base) → S.den b → List Bool)
    (hw : 0 < w) {t : Ty S} (T : TagLay t) (hT : TagW w T) : (ntag w enc hw T hT).len = ntagStaticLen T := by
  have hAux : ∀ (T' : TagLay t) (hT' : TagW w T'), (tagToSchema T).toLay = T' → (ntag w enc hw T' hT').len = (tagToSchema T).desLen := by
    rintro _ hT' rfl; exact Compile.CodecSchema.Schema.compileTagDesNode_len w enc hw (tagToSchema T) (((tagToSchema T).wf_iff_tagW w).2 hT')
  rw [← (tagToSchema_props T).2.2]; exact hAux T hT (tagToSchema_props T).1

theorem sp_cpN {N o : ℕ} (ho : o + 23 ≤ N) : SmallP N (cpN o) := Compile.CodecSchema.Schema.sp_cpN ho
theorem sp_cpFrame {N : ℕ} (fr : Frame) (o : ℕ) (hk : frameMax fr ≤ N) (ho : o + cpFrameLen fr ≤ N) :
    SmallP N (cpFrame fr o) := Compile.CodecSchema.Schema.sp_cpFrame fr o (by rwa [frameMaxK_eq]) ho
theorem sp_rdBase {N o : ℕ} (fr : Frame) (hfr : frameMax fr ≤ N) (ho : o + ((cpFrameLen fr + 8) + 1) ≤ N) :
    SmallP N (rdBase fr o) := Compile.CodecSchema.Schema.sp_rdBase fr o (by rwa [frameMaxK_eq]) (by pm_omega)
theorem sp_rdFix {N k o : ℕ} (hk : k ≤ N) (ho : o + 16 ≤ N) : SmallP N (rdFix k o) := Compile.CodecSchema.Schema.sp_rdFix hk ho
theorem sp_rdNat {N o : ℕ} (ho : o + 48 ≤ N) : SmallP N (rdNat o) := Compile.CodecSchema.Schema.sp_rdNat ho

theorem sp_ndes_all {S : Sig} {w N : ℕ} (enc : (b : S.Base) → S.den b → List Bool)
    (hw : 0 < w) {t : Ty S} (L : Lay t) (hL : LayW w L) (o : ℕ) (hf : layFrameMax L ≤ N)
    (ho : o + (ndes w enc hw L hL).len ≤ N) : SmallP N ((ndes w enc hw L hL).code o) := by
  have hAux : ∀ (L' : Lay t) (hL' : LayW w L'), (layToSchema L).toLay = L' → SmallP N ((ndes w enc hw L' hL').code o) := by
    rintro _ hL' rfl
    exact Compile.CodecSchema.Schema.sp_compileDesNode enc hw (layToSchema L) (((layToSchema L).wf_iff_layW w).2 hL')
      (le_trans (layToSchema_props L).2.1 hf) o (by rw [(layToSchema_props L).2.2, ← ndes_len_eq_static enc hw L hL]; exact ho)
  exact hAux L hL (layToSchema_props L).1

theorem sp_ntag_all {S : Sig} {w N : ℕ} (enc : (b : S.Base) → S.den b → List Bool)
    (hw : 0 < w) {t : Ty S} (T : TagLay t) (hT : TagW w T) (o : ℕ) (hf : tagFrameMax T ≤ N)
    (ho : o + (ntag w enc hw T hT).len ≤ N) : SmallP N ((ntag w enc hw T hT).code o) := by
  have hAux : ∀ (T' : TagLay t) (hT' : TagW w T'), (tagToSchema T).toLay = T' → SmallP N ((ntag w enc hw T' hT').code o) := by
    rintro _ hT' rfl
    exact Compile.CodecSchema.Schema.sp_compileTagDesNode enc hw (tagToSchema T) (((tagToSchema T).wf_iff_tagW w).2 hT')
      (le_trans (tagToSchema_props T).2.1 hf) o (by rw [(tagToSchema_props T).2.2, ← ntag_len_eq_static enc hw T hT]; exact ho)
  exact hAux T hT (tagToSchema_props T).1

theorem sp_nwCode {S : Sig} {w N : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} {L : Lay t} (D : NDesI w enc L) (inp off dstR : Fin numRegs) (o : ℕ)
    (h1 : 1 ≤ N) (hw : w ≤ N) (_ho : o + (8 + D.len + 1) ≤ N) (hD : SmallP N (D.code (o + 8))) :
    SmallP N (nwCode D inp off dstR o) := by
  unfold nwCode; simp only [smallP_append]
  exact ⟨by simp only [nwP, SmallP, SmallF, true_and, and_true]; pm_omega, hD, ⟨trivial, trivial⟩⟩

/-! ## 2. Custom `.cr` tail deserializer (`optBaseTailDesCode`), `.dl`/`.ij` guard, and `NSerS` -/

/-! ### 2.1 Tail-copy native deserializer for `.opt (.base .ghostSt)` (`.cr` on `prefixLiftIface`) -/

@[expose] def optBasePre (w : ℕ) : RIs :=
  .copy rD regT :: (nwP w regC regQ ++ rdBit rC rSB)

@[expose] def optBaseSomeTail : RIs :=
  [.store regHp rN, .copy regX regHp, .bin .add regHp regHp rONE]

@[expose] def optBaseSomeArm (o : ℕ) : RIs :=
  ([.bin .sub rN rD rONE, .const rI 0] : RIs) ++ (cpN (o + 2) ++ (baseFin ++ optBaseSomeTail))

@[expose] def optBaseTailDesCode (w o : ℕ) : RIs :=
  optBasePre w ++ iteC (.eq rT rZ) (o + 17) optBaseSomeArm (fun _ => ([.const regX 0] : RIs))

@[expose] def optBaseTailDesLen : ℕ := 55
@[expose] def optBaseTailTD (w m : ℕ) : ℕ := 32 * m + 2 * w + 64

theorem optBaseTailTD_mono (w : ℕ) : Monotone (optBaseTailTD w) := fun _ _ h => by unfold optBaseTailTD; pm_omega
private theorem optBaseSomeArm_length (o : ℕ) : (optBaseSomeArm o).length = 35 := by
  simp only [optBaseSomeArm, List.length_append, List.length_cons, List.length_nil, cpN_length, baseFin, optBaseSomeTail]
theorem optBaseTailDesCode_length (w o : ℕ) : (optBaseTailDesCode w o).length = optBaseTailDesLen := by
  simp only [optBaseTailDesCode, optBasePre, List.length_append, List.length_cons, List.length_nil,
    nwP_length, rdBit, iteC, optBaseSomeArm_length, optBaseTailDesLen]

private theorem qfree_optBaseTailDesCode (w o : ℕ) : QFree (optBaseTailDesCode w o) := by
  unfold optBaseTailDesCode optBasePre optBaseSomeArm
  exact (QFree.cons rfl ((qfree_lit rfl).append (qfree_lit rfl))).append
    (qfree_iteC _ _ _ _ (fun o' => (qfree_lit rfl).append (QFree.append (fun i hi =>
      qfree_cpFrame (.fixed 0) (o' + 1) i (List.mem_cons_of_mem _ hi)) (qfree_lit rfl))) (fun _ => qfree_lit rfl))

theorem sp_optBaseTailDesCode {w N o : ℕ} (h1 : 1 ≤ N) (hw : w ≤ N) (ho : o + 55 ≤ N) :
    SmallP N (optBaseTailDesCode w o) := by
  unfold optBaseTailDesCode optBasePre
  refine smallP_append.2 ⟨⟨trivial, smallP_append.2 ⟨by simp only [nwP, SmallP, SmallF, true_and, and_true]; pm_omega, sp_rdBit N rC rSB⟩⟩,
    sp_iteC (optBaseSomeArm_length _) rfl (by pm_omega) ?_ ⟨Nat.zero_le N, trivial⟩⟩
  unfold optBaseSomeArm
  exact smallP_append.2 ⟨⟨trivial, Nat.zero_le N, trivial⟩,
    smallP_append.2 ⟨sp_cpN (by pm_omega), smallP_append.2 ⟨sp0, sp0⟩⟩⟩

private theorem div_lt_wordsFor_of_pos {w a m : ℕ} (hw : 0 < w) (hm : 0 < m) : a / w < wordsFor w (a + m) := by
  have h1 : w * (a / w + 1) ≤ a + m + w - 1 := by have := Nat.div_add_mod a w; rw [Nat.mul_add, Nat.mul_one]; pm_omega
  have h2 := Nat.div_le_div_right (c := w) h1; rw [Nat.mul_div_right _ hw] at h2
  unfold wordsFor; simp only [show w ≠ 0 by pm_omega, ↓reduceIte]; pm_omega

private theorem optBaseSomeTail_facts {w B : ℕ} (d : RCfg)
    (h1 : d.data.regs rONE = 1) (hF : Fits w (d.data.regs regHp + 1)) (hB : d.data.regs regHp < B) :
    SafeAll w optBaseSomeTail d ∧ InstrsTouchedBelow B optBaseSomeTail d ∧
    (execs optBaseSomeTail d).data.regs regHp = d.data.regs regHp + 1 ∧
    (execs optBaseSomeTail d).data.regs regX = d.data.regs regHp ∧
    (execs optBaseSomeTail d).data.regs regFp = d.data.regs regFp ∧
    (execs optBaseSomeTail d).data.mem = Function.update d.data.mem (d.data.regs regHp) (d.data.regs rN) := by
  sym_run hsem [optBaseSomeTail] optBaseSomeTail; obtain ⟨hr, hm, hs, ht⟩ := hsem d
  exact ⟨hs w ⟨by simpa only [SafeAllObls, SymExpr.eval, RAMBinOp.eval, h1] using hF, trivial⟩,
    ht B ⟨hB, trivial⟩, by rw [congrFun hr regHp]; sym_ev [h1],
    congrFun hr regX, congrFun hr regFp, hm⟩

private theorem optBasePre_all {w B : ℕ} (hw : 0 < w) (c0 : RCfg)
    (hf1 : Fits w (c0.data.regs regC + c0.data.regs regQ / w + c0.data.regs regQ % w + 1))
    (hf2 : Fits w (c0.data.regs regHp + 2)) (hB : c0.data.regs regC + c0.data.regs regQ / w < B) :
    let d := execs (optBasePre w) c0
    SafeAll w (optBasePre w) c0 ∧ InstrsTouchedBelow B (optBasePre w) c0 ∧
    d.data.mem = c0.data.mem ∧ d.data.regs rZ = 0 ∧ d.data.regs rONE = 1 ∧ d.data.regs rWR = w ∧
    d.data.regs rD = c0.data.regs regT ∧ d.data.regs regHp = c0.data.regs regHp + 2 ∧
    d.data.regs regFp = c0.data.regs regFp ∧ d.data.regs rC = c0.data.regs regC + c0.data.regs regQ / w ∧
    d.data.regs rSB = c0.data.regs regQ % w + 1 ∧
    d.data.regs rT = (if (c0.data.mem (c0.data.regs regC + c0.data.regs regQ / w + c0.data.regs regQ % w / w)).testBit
      (c0.data.regs regQ % w % w) then 1 else 0) := by
  let c1 := exec (.copy rD regT) c0; let c2 := execs (nwP w regC regQ) c1
  obtain ⟨m2, rWR2, rONE2, rZ2, rC2, rSB2, _, rHp2, r2o⟩ := nwP_facts (w := w) nwRegs_regC_regQ c1
  obtain ⟨m3, hT3, rSB3, r3o⟩ := rdBit_data c2 rONE2 rWR2
  have hc1 : c1.data.regs rD = c0.data.regs regT ∧ c1.data.regs regFp = c0.data.regs regFp ∧
      c1.data.regs regHp = c0.data.regs regHp ∧ c1.data.regs regC = c0.data.regs regC ∧
      c1.data.regs regQ = c0.data.regs regQ := by ram_fast [c1]
  have hmod := Nat.mod_lt (c0.data.regs regQ) hw
  refine ⟨by unfold optBasePre; change Safe w _ c0 ∧ SafeAll w (nwP w regC regQ ++ rdBit rC rSB) c1; rw [safeAll_append]
             exact ⟨trivial, nwP_safe hw nwRegs_regC_regQ c1 (by rw [hc1.2.2.2.1, hc1.2.2.2.2]; exact fits_mono hf1 (by pm_omega)) (by rw [hc1.2.2.1]; exact hf2),
               rdBit_safe c2 hw rONE2 rWR2 (by rw [rC2, rSB2, hc1.2.2.2.1, hc1.2.2.2.2]; exact hf1)⟩,
    by unfold optBasePre; change InstrTouchedBelow B _ c0 ∧ InstrsTouchedBelow B (nwP w regC regQ ++ rdBit rC rSB) c1; rw [instrsTouchedBelow_append]
       exact ⟨trivial, instrsTouchedBelow_of_noMem B (nwP w regC regQ) rfl c1,
         rdBit_instrsTouchedBelow_rC rWR2 (by rw [rC2, rSB2, hc1.2.2.2.1, hc1.2.2.2.2, Nat.div_eq_of_lt hmod]; pm_omega)⟩,
    by change (execs (rdBit rC rSB) c2).data.mem = _; rw [m3, m2]; rfl,
    (r3o rZ fne fne fne).trans rZ2, (r3o rONE fne fne fne).trans rONE2, (r3o rWR fne fne fne).trans rWR2,
    ((r3o rD fne fne fne).trans (r2o rD fne fne fne fne fne fne fne fne)).trans hc1.1,
    ((r3o regHp fne fne fne).trans rHp2).trans (congrArg (· + 2) hc1.2.2.1),
    ((r3o regFp fne fne fne).trans (r2o regFp fne fne fne fne fne fne fne fne)).trans hc1.2.1,
    ((r3o rC fne fne fne).trans rC2).trans (by rw [hc1.2.2.2.1, hc1.2.2.2.2]),
    (rSB3.trans (congrArg (· + 1) rSB2)).trans (by rw [hc1.2.2.2.2]),
    by change (execs (rdBit rC rSB) c2).data.regs rT = _; rw [hT3, show c2.data.mem = c0.data.mem from m2, rC2, rSB2, hc1.2.2.2.1, hc1.2.2.2.2]⟩

section DetBTHelpers
variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : ℕ} {M : RAMMacros} {p : RProg}

private theorem detBT_str_c {o B₀ : ℕ} (is : RIs) (hb : BlockAt p o is)
    {Pre : RCfg → Prop} (hs : ∀ c, Pre c → SafeAll w is c) (ht : ∀ c, Pre c → InstrsTouchedBelow B₀ is c) :
    DetBT (spec := spec) w M p o is.length Pre (execs is) (fun _ _ => True) is.length (fun _ => B₀) :=
  detBT_straight is o hb hs ht

private theorem detBT_str_eq {o B₀ : ℕ} (is : RIs) (hb : BlockAt p o is) {c0 : RCfg}
    (hs : SafeAll w is c0) (ht : InstrsTouchedBelow B₀ is c0) :
    DetBT (spec := spec) w M p o is.length (· = c0) (execs is) (fun _ _ => True) is.length (fun _ => B₀) :=
  detBT_str_c is hb (fun _ e => e ▸ hs) (fun _ e => e ▸ ht)

private theorem detBT_const_c {o B₀ : ℕ} (r : Fin numRegs) (k : ℕ)
    (hb : BlockAt p o ([.const r k] : RIs)) (hk : Fits w k) :
    DetBT (spec := spec) w M p o 1 (fun _ => True) (execs ([.const r k] : RIs)) (fun _ _ => True) 1 (fun _ => B₀) :=
  detBT_str_c ([.const r k] : RIs) hb (fun _ _ => ⟨hk, trivial⟩) (fun _ _ => ⟨trivial, trivial⟩)

private theorem detBT_seq_c {o l1 l2 t1 t2 B₀ : ℕ} {Pre1 Pre2 : RCfg → Prop}
    {g1 g2 : RCfg → RCfg} {Q1 Q2 : RCfg → RCfg → Prop}
    (h1 : DetBT (spec := spec) w M p o l1 Pre1 g1 Q1 t1 (fun _ => B₀))
    (h2 : DetBT (spec := spec) w M p (o + l1) l2 Pre2 g2 Q2 t2 (fun _ => B₀))
    (hlink : ∀ c, c.pc = o → Pre1 c → Q1 c (g1 c) → Pre2 (g1 c)) :
    DetBT (spec := spec) w M p o (l1 + l2) Pre1 (fun c => g2 (g1 c))
      (fun c c' => Q1 c (g1 c) ∧ Q2 (g1 c) c') (t1 + t2) (fun _ => B₀) :=
  detBT_seq h1 h2 hlink (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)

private theorem detBT_ite_t_c {o lE lT tT B₀ : ℕ} (cnd : MainSecurity.RAMCond numRegs)
    {Pre PreT : RCfg → Prop} {gT : RCfg → RCfg} {QT : RCfg → RCfg → Prop}
    (hbr : p[o]? = some (.branch cnd (o + lE + 2))) (hj : p[o + 1 + lE]? = some (.jump (o + (lE + 2 + lT))))
    (hT : DetBT (spec := spec) w M p (o + lE + 2) lT PreT gT QT tT (fun _ => B₀))
    (hcnd : ∀ c, c.pc = o → Pre c → condHolds c cnd = true) (hpre : ∀ c, c.pc = o → Pre c → PreT (goto c (o + lE + 2))) :
    DetBT (spec := spec) w M p o (lE + 2 + lT) Pre (fun c => gT (goto c (o + lE + 2)))
      (fun c c' => QT (goto c (o + lE + 2)) c') (tT + 2) (fun _ => B₀) :=
  detBT_ite_true cnd hbr hj hT hcnd hpre (fun _ _ _ => le_rfl)

private theorem detBT_mono_q {o len t : ℕ} {Pre : RCfg → Prop} {g : RCfg → RCfg}
    {Q Q' : RCfg → RCfg → Prop} {B : RCfg → ℕ} (h : DetBT (spec := spec) w M p o len Pre g Q t B)
    (hQ : ∀ c, c.pc = o → Pre c → Q c (g c) → Q' c (g c)) :
    DetBT (spec := spec) w M p o len Pre g Q' t B :=
  h.mono (fun _ h => h) hQ (fun _ _ _ => le_rfl) le_rfl

private theorem detBT_mono_qt {o len t t' : ℕ} {Pre : RCfg → Prop} {g : RCfg → RCfg}
    {Q Q' : RCfg → RCfg → Prop} {B : RCfg → ℕ} (h : DetBT (spec := spec) w M p o len Pre g Q t B)
    (hQ : ∀ c, c.pc = o → Pre c → Q c (g c) → Q' c (g c)) (ht : t ≤ t') :
    DetBT (spec := spec) w M p o len Pre g Q' t' B :=
  h.mono (fun _ h => h) hQ (fun _ _ _ => le_rfl) ht

private theorem detBT_ite_f_c {o lE lT tE B₀ : ℕ} (cnd : MainSecurity.RAMCond numRegs)
    {Pre PreE : RCfg → Prop} {gE : RCfg → RCfg} {QE : RCfg → RCfg → Prop}
    (hbr : p[o]? = some (.branch cnd (o + lE + 2))) (hj : p[o + 1 + lE]? = some (.jump (o + (lE + 2 + lT))))
    (hE : DetBT (spec := spec) w M p (o + 1) lE PreE gE QE tE (fun _ => B₀))
    (hcnd : ∀ c, c.pc = o → Pre c → condHolds c cnd = false) (hpre : ∀ c, c.pc = o → Pre c → PreE (goto c (o + 1))) :
    DetBT (spec := spec) w M p o (lE + 2 + lT) Pre (fun c => goto (gE (goto c (o + 1))) (o + (lE + 2 + lT)))
      (fun c _ => QE (goto c (o + 1)) (gE (goto c (o + 1)))) (tE + 2) (fun _ => B₀) :=
  detBT_ite_false cnd hbr hj hE hcnd hpre (fun _ _ _ => le_rfl)

private theorem desFOKNT_of_detBT {S : Sig} {len hb o : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} {tD : ℕ → ℕ} {In : List Bool → t.denote → Prop} (hNQ : Compile.MacroExtDet.NoQ p o (o + len))
    (hdet : ∀ pre bs v, In bs v → ∃ g, DetBT (spec := spec) w M p o len
      (DesFPreN w hb regC regQ regT (tD bs.length) pre bs) g (DesPostEq w hb (tD bs.length) enc t v)
      (tD bs.length) (fun c => c.data.regs regHp + tD bs.length)) :
    DesFOKNT (spec := spec) w M enc p o len hb regC regQ regT regX (· = regFp) t tD In :=
  ⟨fun pre bs v hv => let ⟨g, hg⟩ := hdet pre bs v hv
    ⟨g, hg.toDetB.mono (fun _ h => h) (fun c c' ⟨hpc, hpre⟩ ⟨hpc', hc'eq, hpost⟩ => by
      subst hc'eq; exact ⟨hpc', hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1,
        DetB.queries hg.toDetB hNQ hpc hpre, fun _ hi => hi ▸ hpost.2.2.2.2⟩) le_rfl⟩,
   fun pre bs v hv => (hdet pre bs v hv).choose_spec.toBlockTouched⟩

private theorem optBaseTail_detBT {S : Sig} (hw : 0 < w)
    (enc : (b : S.Base) → S.den b → List Bool) (b : S.Base)
    (o hb : ℕ) (hc : BlockAt p o (optBaseTailDesCode w o))
    (pre bs : List Bool) (v : (Ty.opt (Ty.base b)).denote)
    (hbs : bs = match v with | none => [false] | some a => true :: enc b a) :
    ∃ g, DetBT (spec := spec) w M p o optBaseTailDesLen
      (DesFPreN w hb regC regQ regT (optBaseTailTD w bs.length) pre bs) g
      (DesPostEq w hb (optBaseTailTD w bs.length) enc (.opt (.base b)) v)
      (optBaseTailTD w bs.length) (fun c => c.data.regs regHp + optBaseTailTD w bs.length) := by
  subst hbs; set bsV : List Bool := match v with | none => [false] | some a => true :: enc b a
  have hbsPos : 0 < bsV.length := by cases v <;> simp only [bsV, List.length_cons, Nat.succ_pos]
  have hPreLen : (optBasePre w).length = 17 := by
    simp only [optBasePre, List.length_cons, List.length_append, nwP_length, rdBit, List.length_nil]
  obtain ⟨hbPre, hbIte⟩ := blockAt_app hc hPreLen
  obtain ⟨hbr, hj, hbSome, hbNone⟩ := iteC_parts (cnd := .eq rT rZ) (o := o + 17)
    (E := optBaseSomeArm) (T := fun _ => ([.const regX 0] : RIs)) hbIte
  rw [optBaseSomeArm_length] at hbr hj hbNone
  refine detBT_point _ _ _ (fun c0 _ ⟨hoff, hinL, hW, hin, _, _, hfit⟩ => ?_)
  rw [packBits_length hw, List.length_append] at hin
  have htD : optBaseTailTD w bsV.length = 32 * bsV.length + 2 * w + 64 := rfl
  let hp0 := c0.data.regs regHp; let B₀ := hp0 + optBaseTailTD w bsV.length
  have hdiv := div_le_wordsFor (w := w) (pre.length + bsV.length)
  have hsp := div_split hw pre.length bsV.length; have hmod := Nat.mod_lt pre.length hw
  have hdivLt := div_lt_wordsFor_of_pos (a := pre.length) hw hbsPos
  obtain ⟨hPreS, hPreT, hd0M, hd0Z, hd01, hd0W, hd0D, hd0Hp, hd0Fp, hd0C, hd0SB, hd0T⟩ :=
    optBasePre_all (B := B₀) hw c0 (by rw [hoff]; exact fits_mono hfit (by pm_omega))
      (fits_mono hfit (by pm_omega)) (by rw [hoff]; pm_omega)
  set dPre := execs (optBasePre w) c0 with hdPre
  rw [hinL] at hd0D; rw [hoff] at hd0C hd0SB hd0T
  have hPreBT := hPreLen ▸ detBT_str_eq (spec := spec) (w := w) (M := M) (B₀ := B₀) (optBasePre w) hbPre hPreS hPreT
  have hbitsFull : BitsAt w c0.data.mem (c0.data.regs regC + pre.length / w) (pre.length % w) bsV :=
    bitsAt_norm hw (bitsAt_of_packBits_append hw hW)
  have hTval : dPre.data.regs rT = if bsV[0]'hbsPos then 1 else 0 := by
    have hb0 := hbitsFull 0 hbsPos; simp only [Nat.add_zero] at hb0; rw [hd0T, hb0]
  cases v with
  | none =>
      have hAll := detBT_seq_c hPreBT (detBT_ite_t_c (.eq rT rZ) (Pre := (· = dPre)) hbr hj
        (detBT_const_c regX 0 hbNone (Nat.two_pow_pos w))
        (fun _ _ hd => hd ▸ by simp only [condHolds, hTval, hd0Z, bsV, List.getElem_cons_zero, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq])
        (fun _ _ _ => trivial)) (fun _ _ ec _ => ec ▸ rfl)
      refine ⟨_, detBT_mono_qt hAll (fun c _ hc _ => ?_) (by simp only [bsV, List.length_singleton] at htD ⊢; pm_omega)⟩
      subst c; intro _; rw [← hdPre]
      exact ⟨by ram_fast [Compile.Interface.Repr], by ram_h [hd0Hp] []; pm_omega, by ram_h [hd0Hp] []; pm_omega,
        fun _ _ => by ram_fast []; exact congrFun hd0M _, by ram_h [hd0Fp] []⟩
  | some val =>
      let eB := enc b val; have hbsLen : bsV.length = eB.length + 1 := by simp only [bsV, List.length_cons, eB]
      have hwfLe := wordsFor_le_self hw eB.length; let initIs : RIs := [.bin .sub rN rD rONE, .const rI 0]
      obtain ⟨hbInit, hbRest1⟩ := blockAt_app (b₁ := initIs) hbSome rfl
      rw [show initIs.length = 2 from rfl] at hbRest1
      obtain ⟨hbCpN, hbRest2⟩ := blockAt_app hbRest1 (cpN_length (o + 17 + 1 + 2))
      obtain ⟨hbFin, hbTail⟩ := blockAt_app (b₁ := baseFin) hbRest2 (by rfl : baseFin.length = 7)
      set d0 := goto dPre (o + 17 + 1) with hd0; set d1 := execs initIs d0 with hd1
      have hd1R : ∀ i, i ∉ [rN, rI] → d1.data.regs i = dPre.data.regs i :=
        fun i hi => execs_onlyWrites [rN, rI] initIs d0 rfl i hi
      have hd1Hp : d1.data.regs regHp = hp0 + 2 := (hd1R regHp nmem).trans hd0Hp
      have hEnv : Env w eB d1.data :=
        ⟨hw, (hd1R rONE nmem).trans hd01, (hd1R rZ nmem).trans hd0Z, (hd1R rWR nmem).trans hd0W,
         by rw [show d1.data.mem = c0.data.mem from hd0M, hd1R rC nmem, hd1R rSB nmem, hd0C, hd0SB]
            exact (bitsAt_append.1 (show BitsAt w c0.data.mem _ _ ([true] ++ eB) from hbitsFull)).2,
         by rw [hd1R rC nmem, hd1R rSB nmem, hd0C, hd0SB]
            have := Nat.div_le_div_right (c := w) (Nat.le_add_right pre.length bsV.length); exact fits_mono hfit (by pm_omega),
         by rw [hd1R rC nmem, hd1R rSB nmem, hd1Hp, hd0C, hd0SB]
            rw [show pre.length % w + 1 + eB.length = pre.length % w + bsV.length by pm_omega] at *; pm_omega,
         by rw [hd1Hp]; exact fits_mono hfit (by pm_omega)⟩
      have hABT := detBT_str_eq (spec := spec) (w := w) (M := M) (B₀ := B₀) initIs hbInit (c0 := d0)
        ⟨by dsimp only [d0, Safe, goto_data, RAMBinOp.eval]; rw [hd0D, hd01]; exact fits_mono hfit (by pm_omega), Nat.two_pow_pos w, trivial⟩
        ⟨trivial, trivial, trivial⟩
      obtain ⟨gCp, hCp0⟩ := cpN_detBT (spec := spec) (M := M) (p := p) hEnv 0 eB.length (by pm_omega) (o + 17 + 1 + 2) hbCpN
      have hCpBT := DetBT.len_eq (hCp0.mono (Pre' := (· = d1)) (Q' := fun _ c' => CpSt w eB d1.data (0 + eB.length) c') (B' := fun _ => B₀)
        (by rintro _ rfl; refine ⟨⟨Nat.zero_le _, by ram_fast [d1, initIs], (Nat.add_zero _).symm,
              by simp only [List.take_zero, packBits_nil, writeWords_nil], fun _ _ _ _ _ _ _ => rfl⟩, ?_⟩
            ram_h [hd0D, hd01] [d1, d0, initIs]; pm_omega)
        (fun _ _ _ hq => hq) (fun _ _ _ => by rw [hd1Hp]; pm_omega) le_rfl) (cpN_length _)
      have hBF : ∀ d, CpSt w eB d1.data eB.length d → _ := fun d hcp =>
        let ⟨h1', _, hw', _, hH⟩ := cp_regs hEnv hcp
        baseFin_data d hw h1' hw' (by rw [hcp.2.1]; exact fits_mono hfit (by pm_omega)) (by rw [hcp.2.1, hH, hd1Hp]; exact fits_mono hfit (by pm_omega))
      have hFinBT := detBT_str_c (spec := spec) (w := w) (M := M) (B₀ := B₀) baseFin hbFin (Pre := CpSt w eB d1.data (0 + eB.length))
        (fun d hcp => (hBF d (by rwa [Nat.zero_add] at hcp)).1)
        (fun d hcp => by rw [Nat.zero_add] at hcp; simp only [baseFin, InstrsTouchedBelow, InstrTouchedBelow, and_true]; rw [(cp_regs hEnv hcp).2.2.2.2, hd1Hp]; pm_omega)
      set hpCell := hp0 + 2 + 1 + wordsFor w eB.length
      have hTailF : ∀ d : RCfg, d.data.regs rONE = 1 → d.data.regs regHp = hpCell → _ := fun d h1'' hHp'' =>
        optBaseSomeTail_facts (B := B₀) d h1'' (by rw [hHp'']; exact fits_mono hfit (by pm_omega)) (by rw [hHp'']; pm_omega)
      have hTailBT := detBT_str_c (spec := spec) (w := w) (M := M) (B₀ := B₀) optBaseSomeTail hbTail (Pre := fun d => d.data.regs rONE = 1 ∧ d.data.regs regHp = hpCell)
        (fun d h => (hTailF d h.1 h.2).1) (fun d h => (hTailF d h.1 h.2).2.1)
      have hSomeBT := detBT_seq_c (detBT_seq_c (detBT_seq_c hABT hCpBT (fun _ _ hd _ => hd ▸ rfl)) hFinBT (fun _ _ _ h => h.2)) hTailBT
        (fun c _ hc ⟨⟨_, hcp⟩, _⟩ => by
          subst hc; rw [Nat.zero_add] at hcp; obtain ⟨h1', _, _, _, hH⟩ := cp_regs hEnv hcp; obtain ⟨_, _, _, hHpFin, hRFin⟩ := hBF (gCp d1) hcp
          exact ⟨(hRFin rONE fne fne fne).trans h1', by rw [hHpFin, hH, hd1Hp, hcp.2.1]⟩)
      have hAll := detBT_seq_c hPreBT (detBT_ite_f_c (.eq rT rZ) (Pre := (· = dPre)) hbr hj hSomeBT
        (fun _ _ hd => hd ▸ by simp only [condHolds, hTval, hd0Z, bsV, List.getElem_cons_zero, ↓reduceIte, decide_eq_false_iff_not]; pm_omega)
        (fun _ _ hd => hd ▸ rfl)) (fun _ _ ec _ => ec ▸ rfl)
      refine ⟨_, detBT_mono_qt hAll (fun c _ hc ⟨_, ⟨⟨⟨_, hcp⟩, _⟩, _⟩⟩ => ?_)
        (by simp only [initIs, baseFin, optBaseSomeTail, List.length_cons, List.length_nil]; pm_omega)⟩
      subst c; intro _; rw [← hdPre, ← hd0, ← hd1] at hcp ⊢; rw [Nat.zero_add] at hcp
      obtain ⟨h1', _, _, _, hH⟩ := cp_regs hEnv hcp; obtain ⟨_, hMFin, hNFin, hHpFin, hRFin⟩ := hBF (gCp d1) hcp
      obtain ⟨_, hI, _, hMcp, hRcp⟩ := hcp; rw [List.take_length] at hMcp
      have hcCpHp : (gCp d1).data.regs regHp = hp0 + 2 := hH.trans hd1Hp
      have hcFinHp : (execs baseFin (gCp d1)).data.regs regHp = hpCell := by rw [hHpFin, hcCpHp, hI]
      obtain ⟨_, _, heHp', heX', heFp', heMem'⟩ := hTailF (execs baseFin (gCp d1)) ((hRFin rONE fne fne fne).trans h1') hcFinHp
      rw [hcFinHp] at heHp' heX' heMem'; rw [hNFin, hcCpHp] at heMem'
      rw [(hRFin regFp fne fne fne).trans ((hRcp regFp fne fne fne fne fne fne).trans ((hd1R regFp nmem).trans hd0Fp))] at heFp'
      have hMemEq : ∀ a, a ≠ hpCell → a ≠ hp0 + 2 → (execs optBaseSomeTail (execs baseFin (gCp d1))).data.mem a =
          writeWords c0.data.mem (hp0 + 2 + 1) (packBits w eB) a := fun a h1 h2 => by
        rw [heMem', Function.update_of_ne h1, hMFin, hcCpHp, Function.update_of_ne h2, hMcp, hd1Hp, show d1.data.mem = c0.data.mem from hd0M]
      refine ⟨?_, by simp only [goto_data, heHp']; pm_omega, by simp only [goto_data, heHp']; pm_omega,
        fun a ha => by rw [goto_data, hMemEq a (by pm_omega) (by pm_omega), writeWords_lt _ (by pm_omega)], by simp only [goto_data, heFp']⟩
      simp only [Compile.Interface.Repr, goto_data, heHp', heX', heMem', Function.update_self]
      dsimp only [hpCell, eB] at hI hbsLen hwfLe ⊢
      refine ⟨by pm_omega, by pm_omega, by pm_omega, by pm_omega, fits_mono hfit (by pm_omega),
        by rw [Function.update_of_ne (by pm_omega), hMFin, hcCpHp, Function.update_self, hI], by pm_omega, by pm_omega, ?_⟩
      rw [unpackWords_congr (w := w) (mem := writeWords c0.data.mem (hp0 + 2 + 1) (packBits w eB))]
      · exact Compile.QueryG.unpackWords_writeWords_packBits hw _ _ eB
      · intro j hj; have := packBits_len (w := w) (bs := eB) hw; dsimp only [eB] at this
        rw [← heMem']; exact hMemEq _ (by dsimp only [hpCell, eB]; pm_omega) (by pm_omega)

end DetBTHelpers

theorem optBaseTail_desFOKNT {S₀ : Sig} {w : ℕ} (hw : 0 < w)
    (enc : (b : S₀.Base) → S₀.den b → List Bool) (b : S₀.Base)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RProg) (o hb : ℕ) (hc : BlockAt p o (optBaseTailDesCode w o)) :
    DesFOKNT (spec := spec) w M enc p o optBaseTailDesLen hb regC regQ regT regX (· = regFp)
      (.opt (.base b)) (optBaseTailTD w) (fun bs v => bs = match v with | none => [false] | some a => true :: enc b a) :=
  desFOKNT_of_detBT (by have h := noQ_of_block hc (qfree_optBaseTailDesCode w o); rwa [optBaseTailDesCode_length] at h)
    (optBaseTail_detBT (spec := spec) (M := M) (p := p) hw enc b o hb hc)

theorem optBaseTail_desFOKN {S : Sig} {w : ℕ} (hw : 0 < w)
    (enc : (b : S.Base) → S.den b → List Bool) (b : S.Base)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RProg) (o hb : ℕ) (hc : BlockAt p o (optBaseTailDesCode w o)) :
    DesFOKN (spec := spec) w M enc p o optBaseTailDesLen hb regC regQ regT regX (· = regFp)
      (.opt (.base b)) (optBaseTailTD w) (fun bs v => bs = match v with | none => [false] | some a => true :: enc b a) :=
  (optBaseTail_desFOKNT hw enc b M p o hb hc).1

/-! ### 2.1b Word-slice native deserializer `wordBaseDesCode` for `.base b` (`.pow8` on `e2eIface`) -/

private structure WBCore (c0 : RCfg) (src hp0 lenB K k : ℕ) (d : RCfg) : Prop where
  hkK : k ≤ K
  r1 : d.data.regs rONE = 1
  rZ : d.data.regs rZ = 0
  rN : d.data.regs rN = k
  rC : d.data.regs rC = src + (K - k)
  rD : d.data.regs rD = hp0 + 1 + (K - k)
  rHp : d.data.regs regHp = hp0
  rFp : d.data.regs regFp = c0.data.regs regFp
  mLt : ∀ a < hp0, d.data.mem a = c0.data.mem a
  mHp : d.data.mem hp0 = lenB

private theorem WBCore.goto_pc {c0 d : RCfg} {src hp0 lenB K k pc' : ℕ}
    (h : WBCore c0 src hp0 lenB K k d) : WBCore c0 src hp0 lenB K k (goto d pc') :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10⟩

private theorem wbCore_step {c0 d e : RCfg} {src hp0 lenB K k v : ℕ} {S : List (Fin numRegs)}
    (h : WBCore c0 src hp0 lenB K (k + 1) d) (hS1 : rONE ∉ S) (hSZ : rZ ∉ S) (hSHp : regHp ∉ S) (hSFp : regFp ∉ S)
    (hCe : e.data.regs rC = d.data.regs rC + 1) (hDe : e.data.regs rD = d.data.regs rD + 1)
    (hNe : e.data.regs rN = d.data.regs rN - 1) (hMe : e.data.mem = Function.update d.data.mem (d.data.regs rD) v)
    (hRe : ∀ i, i ∉ S → e.data.regs i = d.data.regs i) : WBCore c0 src hp0 lenB K k e :=
  ⟨by have := h.hkK; pm_omega, (hRe rONE hS1).trans h.r1, (hRe rZ hSZ).trans h.rZ, by rw [hNe, h.rN]; pm_omega,
   by rw [hCe, h.rC]; have := h.hkK; pm_omega, by rw [hDe, h.rD]; have := h.hkK; pm_omega,
   (hRe regHp hSHp).trans h.rHp, (hRe regFp hSFp).trans h.rFp,
   fun a ha => by rw [hMe, h.rD, Function.update_of_ne (by pm_omega)]; exact h.mLt a ha,
   by rw [hMe, h.rD, Function.update_of_ne (by pm_omega)]; exact h.mHp⟩

section WordBaseDes

private def wbShiftWord (w sh lo hi : ℕ) : ℕ :=
  (lo >>> sh) ||| ((hi &&& ((1 <<< sh) - 1)) <<< (w - sh))

private theorem wbShiftWord_parts {w sh lo hi : ℕ} (hsh : sh < w) (hlo : lo < 2 ^ w) :
    1 <<< sh < 2 ^ w ∧ lo >>> sh < 2 ^ w ∧ hi &&& ((1 <<< sh) - 1) < 2 ^ w ∧
    ((hi &&& ((1 <<< sh) - 1)) <<< (w - sh)) < 2 ^ w ∧ wbShiftWord w sh lo hi < 2 ^ w := by
  have h1sh : 1 <<< sh = 2 ^ sh := by simp only [Nat.shiftLeft_eq, Nat.one_mul]
  have h2sh : 2 ^ sh < 2 ^ w := Nat.pow_lt_pow_right (Nat.lt_succ_self 1) hsh
  have hshr : lo >>> sh < 2 ^ w := by rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self lo _) hlo
  have hand : hi &&& ((1 <<< sh) - 1) < 2 ^ sh := by rw [h1sh, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt hi (Nat.two_pow_pos sh)
  have hshl : (hi &&& ((1 <<< sh) - 1)) <<< (w - sh) < 2 ^ w := by
    rw [Nat.shiftLeft_eq, show (2 ^ w : ℕ) = 2 ^ sh * 2 ^ (w - sh) by rw [← Nat.pow_add, show sh + (w - sh) = w by pm_omega]]
    exact Nat.mul_lt_mul_of_pos_right hand (Nat.two_pow_pos _)
  exact ⟨h1sh.symm ▸ h2sh, hshr, lt_trans hand h2sh, hshl, Nat.or_lt_two_pow hshr hshl⟩

private theorem wbShiftWord_testBit {w sh lo hi b : ℕ} (hsh : sh < w) (hlo : lo < 2 ^ w) (hb : b < w) :
    (wbShiftWord w sh lo hi).testBit b = if sh + b < w then lo.testBit (sh + b) else hi.testBit (sh + b - w) := by
  have h1sh : 1 <<< sh = 2 ^ sh := by simp only [Nat.shiftLeft_eq, Nat.one_mul]
  unfold wbShiftWord
  rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_and, h1sh, Nat.testBit_two_pow_sub_one]
  by_cases hlt : sh + b < w
  · simp only [hlt, ↓reduceIte, show ¬ (b ≥ w - sh) by pm_omega, decide_false, Bool.false_and, Bool.or_false]
  · have hlo_f : lo.testBit (sh + b) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlo (Nat.pow_le_pow_right nle (by pm_omega)))
    simp only [hlt, ↓reduceIte, show b ≥ w - sh by pm_omega, decide_true, Bool.true_and, hlo_f, Bool.false_or,
      show b - (w - sh) = sh + b - w by pm_omega, Bool.and_eq_left_iff_imp, decide_eq_true_eq]
    intro _; pm_omega

private theorem wordsFor_props {w m : ℕ} (hw : 0 < w) :
    (∀ j < wordsFor w m, j * w < m) ∧ (0 < m → (m - 1) / w < wordsFor w m) ∧ wordsFor w m ≤ m / w + 1 := by
  have hw0 : w ≠ 0 := by pm_omega
  refine ⟨fun j hj => by
    unfold wordsFor at hj; simp only [hw0, ↓reduceIte] at hj; by_contra hge
    have h2 := Nat.div_le_div_right (c := w) (show m + w - 1 ≤ j * w + (w - 1) by pm_omega)
    rw [Nat.mul_comm j w, Nat.mul_add_div hw, Nat.div_eq_of_lt (show w - 1 < w by pm_omega)] at h2; pm_omega,
   fun hm => by unfold wordsFor; simp only [hw0, ↓reduceIte]; rw [show m + w - 1 = (m - 1) + w by pm_omega, Nat.add_div_right _ hw]; pm_omega,
   by unfold wordsFor; simp only [hw0, ↓reduceIte]; exact (Nat.div_le_div_right (show m + w - 1 ≤ m + w by pm_omega)).trans (by rw [Nat.add_div_right m hw])⟩

@[expose] def wbInit (w : ℕ) : RIs :=
  [.const rONE 1, .const rZ 0, .const rWR w, .store regHp regT,
   .bin .add rD regHp rONE, .bin .div rX regQ rWR, .bin .add rC regC rX, .bin .mod rSB regQ rWR]

@[expose] def wbWordsForPos : RIs :=
  [.bin .sub rN regT rONE, .bin .div rN rN rWR, .bin .add rN rN rONE]

@[expose] def wbPre (w o : ℕ) : RIs :=
  wbInit w ++ iteC (.eq regT rZ) (o + 8) (fun _ => wbWordsForPos) (fun _ => ([.const rN 0] : RIs))

@[expose] def wbAlignStep : RIs :=
  [.load rX rC, .store rD rX, .bin .add rC rC rONE, .bin .add rD rD rONE, .bin .sub rN rN rONE]

@[expose] def wbAlignArm (o : ℕ) : RIs := loopC (.eq rN rZ) o (fun _ => wbAlignStep)

@[expose] def wbShiftSetup : RIs :=
  [.bin .sub rR rWR rSB, .bin .shiftLeft rI rONE rSB, .bin .sub rI rI rONE]

@[expose] def wbShiftStep : RIs :=
  [.load rX rC, .bin .shiftRight rX rX rSB, .bin .add rC rC rONE, .load rT rC,
   .bin .and rT rT rI, .bin .shiftLeft rT rT rR, .bin .or rX rX rT, .store rD rX,
   .bin .add rD rD rONE, .bin .sub rN rN rONE]

@[expose] def wbShiftArm (o : ℕ) : RIs := wbShiftSetup ++ loopC (.eq rN rZ) (o + 3) (fun _ => wbShiftStep)
@[expose] def wbPost : RIs := [.copy regX regHp, .copy regHp rD]
@[expose] def wordBaseDesCode (w o : ℕ) : RIs := wbPre w o ++ (iteC (.eq rSB rZ) (o + 14) wbShiftArm wbAlignArm ++ wbPost)
@[expose] def wordBaseDesLen : ℕ := 40
@[expose] def wordBaseTD (w m : ℕ) : ℕ := 12 * (m / w) + (if w < 18 then m else 0) + 64

theorem wordBaseTD_mono (w : ℕ) : Monotone (wordBaseTD w) := fun _ _ hab => by
  unfold wordBaseTD; have := Nat.div_le_div_right (c := w) hab; split_ifs <;> pm_omega

theorem wordBaseTD_pow17_le_all (w : ℕ) : wordBaseTD w (2 ^ 17) ≤ 12 * (2 ^ 17 / w) + 2 ^ 17 + 64 := by
  unfold wordBaseTD; split_ifs <;> pm_omega

private theorem wordBaseTD_pow17_le {w : ℕ} (hw18 : 18 ≤ w) (hw2048 : w ≤ 2048) :
    wordBaseTD w (2 ^ 17) ≤ 13 * (2 ^ 17 / w) := by
  unfold wordBaseTD; have h64 : 64 ≤ 2 ^ 17 / w := (Nat.le_div_iff_mul_le (by pm_omega)).2 (by pm_omega)
  simp only [show ¬ w < 18 by pm_omega, ↓reduceIte, Nat.add_zero]; pm_omega

theorem wordBaseDesCode_length (w o : ℕ) : (wordBaseDesCode w o).length = wordBaseDesLen := rfl

private theorem qfree_wordBaseDesCode (w o : ℕ) : QFree (wordBaseDesCode w o) := by
  have hL : ∀ {cnd o' body}, QFree body → QFree (loopC cnd o' (fun _ => body)) := fun h =>
    QFree.cons rfl (h.append (QFree.cons rfl (fun _ hi => nomatch hi)))
  unfold wordBaseDesCode wbPre wbShiftArm wbAlignArm
  exact ((qfree_lit rfl).append (qfree_iteC _ _ _ _ (fun _ => qfree_lit rfl) (fun _ => qfree_lit rfl))).append
    ((qfree_iteC _ _ _ _ (fun _ => (qfree_lit rfl).append (hL (qfree_lit rfl))) (fun _ => hL (qfree_lit rfl))).append (qfree_lit rfl))

theorem sp_wordBaseDesCode {w N o : ℕ} (h1 : 1 ≤ N) (hw : w ≤ N) (ho : o + 40 ≤ N) :
    SmallP N (wordBaseDesCode w o) := by
  unfold wordBaseDesCode wbPre wbShiftArm wbAlignArm; simp only [smallP_append]
  refine ⟨⟨by simp only [wbInit, SmallP, SmallF, true_and, and_true]; pm_omega,
      sp_iteC (lE := 3) (lT := 1) rfl rfl (by pm_omega) sp0 ⟨Nat.zero_le N, trivial⟩⟩,
    sp_iteC (lE := 15) (lT := 7) rfl rfl (by pm_omega)
      (smallP_append.2 ⟨sp0, sp_loopC (lB := 10) rfl (by pm_omega) sp0⟩)
      (sp_loopC (lB := 5) rfl (by pm_omega) sp0), sp0⟩

private theorem wbInit_facts {w B : ℕ} (hw : 0 < w) (c : RCfg)
    (hhp : Fits w (c.data.regs regHp + 1)) (hdiv : Fits w (c.data.regs regQ / w))
    (hadd : Fits w (c.data.regs regC + c.data.regs regQ / w)) (hB : c.data.regs regHp < B) :
    SafeAll w (wbInit w) c ∧ InstrsTouchedBelow B (wbInit w) c ∧
    let d := execs (wbInit w) c
    d.data.regs rONE = 1 ∧ d.data.regs rZ = 0 ∧ d.data.regs rWR = w ∧ d.data.regs rD = c.data.regs regHp + 1 ∧
    d.data.regs rC = c.data.regs regC + c.data.regs regQ / w ∧ d.data.regs rSB = c.data.regs regQ % w ∧
    d.data.regs regT = c.data.regs regT ∧ d.data.regs regHp = c.data.regs regHp ∧ d.data.regs regFp = c.data.regs regFp ∧
    d.data.mem = Function.update c.data.mem (c.data.regs regHp) (c.data.regs regT) := by
  obtain ⟨-, -, -, hsem⟩ := symExecStraight_init_sound (is := wbInit w) rfl
  obtain ⟨hr, hm, hs, ht⟩ := hsem c
  have h1 : Fits w 1 := Nat.one_lt_two_pow (by pm_omega); have h0 : Fits w 0 := Nat.two_pow_pos w
  have hwF : Fits w w := Nat.lt_two_pow_self; have hmod : Fits w (c.data.regs regQ % w) := lt_trans (Nat.mod_lt _ hw) Nat.lt_two_pow_self
  exact ⟨hs w ⟨hmod, hadd, hdiv, hhp, hwF, h0, h1, trivial⟩, ht B ⟨hB, trivial⟩,
    congrFun hr rONE, congrFun hr rZ, congrFun hr rWR, congrFun hr rD, congrFun hr rC, congrFun hr rSB,
    congrFun hr regT, congrFun hr regHp, congrFun hr regFp, hm⟩

private theorem wbWordsForPos_facts {w : ℕ} (d : RCfg) (h1 : d.data.regs rONE = 1) (hWR : d.data.regs rWR = w)
    (hf1 : Fits w (d.data.regs regT - 1)) (hf2 : Fits w ((d.data.regs regT - 1) / w))
    (hf3 : Fits w ((d.data.regs regT - 1) / w + 1)) :
    SafeAll w wbWordsForPos d ∧ (execs wbWordsForPos d).data.regs rN = (d.data.regs regT - 1) / w + 1 ∧
    (execs wbWordsForPos d).data.mem = d.data.mem ∧
    ∀ i, i ≠ rN → (execs wbWordsForPos d).data.regs i = d.data.regs i := by
  sym_run hsem [wbWordsForPos] wbWordsForPos; obtain ⟨hr, hm, hs, -⟩ := hsem d
  refine ⟨hs w ?_, by rw [congrFun hr rN]; sym_ev [h1, hWR], hm,
    fun i hi => execs_onlyWrites [rN] wbWordsForPos d rfl i (by simpa only [List.mem_singleton] using hi)⟩
  sym_ev [h1, hWR]; exact ⟨hf3, hf2, hf1, trivial⟩

private theorem wbAlignStep_facts {w B : ℕ} (d : RCfg) (h1 : d.data.regs rONE = 1)
    (hCF : Fits w (d.data.regs rC + 1)) (hDF : Fits w (d.data.regs rD + 1)) (hNF : Fits w (d.data.regs rN - 1))
    (hCB : d.data.regs rC < B) (hDB : d.data.regs rD < B) :
    (SafeAll w wbAlignStep d ∧ InstrsTouchedBelow B wbAlignStep d ∧
      (execs wbAlignStep d).data.regs rC = d.data.regs rC + 1 ∧ (execs wbAlignStep d).data.regs rD = d.data.regs rD + 1 ∧
      (execs wbAlignStep d).data.regs rN = d.data.regs rN - 1 ∧
      (execs wbAlignStep d).data.mem = Function.update d.data.mem (d.data.regs rD) (d.data.mem (d.data.regs rC))) ∧
    ∀ i, i ∉ [rX, rC, rD, rN] → (execs wbAlignStep d).data.regs i = d.data.regs i := by
  sym_run hsem [wbAlignStep] wbAlignStep; obtain ⟨hr, hm, hs, ht⟩ := hsem d
  refine ⟨⟨hs w ?_, ht B ⟨hDB, hCB, trivial⟩, ?_, ?_, ?_, hm⟩, execs_onlyWrites [rX, rC, rD, rN] wbAlignStep d rfl⟩
  · sym_ev [h1]; exact ⟨hNF, hDF, hCF, trivial⟩
  · rw [congrFun hr rC]; sym_ev [h1]
  · rw [congrFun hr rD]; sym_ev [h1]
  · rw [congrFun hr rN]; sym_ev [h1]

private theorem wbShiftSetup_facts {w : ℕ} (d : RCfg) (h1 : d.data.regs rONE = 1)
    (hWR : d.data.regs rWR = w) (hsh : d.data.regs rSB < w) :
    (SafeAll w wbShiftSetup d ∧ (execs wbShiftSetup d).data.regs rR = w - d.data.regs rSB ∧
      (execs wbShiftSetup d).data.regs rI = (1 <<< d.data.regs rSB) - 1 ∧ (execs wbShiftSetup d).data.mem = d.data.mem) ∧
    ∀ i, i ∉ [rR, rI] → (execs wbShiftSetup d).data.regs i = d.data.regs i := by
  sym_run hsem [wbShiftSetup] wbShiftSetup; obtain ⟨hr, hm, hs, -⟩ := hsem d
  have h1sh : Fits w (1 <<< d.data.regs rSB) := (wbShiftWord_parts (hi := 0) hsh (Nat.two_pow_pos w)).1
  have hsub : Fits w (w - d.data.regs rSB) := lt_of_le_of_lt (Nat.sub_le w _) Nat.lt_two_pow_self
  have hsubI : Fits w ((1 <<< d.data.regs rSB) - 1) := fits_mono h1sh (Nat.sub_le _ _)
  refine ⟨⟨hs w ?_, ?_, ?_, hm⟩, execs_onlyWrites [rR, rI] wbShiftSetup d rfl⟩
  · sym_ev [h1, hWR]; exact ⟨hsubI, h1sh, hsub, trivial⟩
  · rw [congrFun hr rR]; sym_ev [hWR]
  · rw [congrFun hr rI]; sym_ev [h1]

private theorem wbShiftStep_facts {w B : ℕ} (d : RCfg) (h1 : d.data.regs rONE = 1)
    (hsh : d.data.regs rSB < w) (hR : d.data.regs rR = w - d.data.regs rSB)
    (hI : d.data.regs rI = (1 <<< d.data.regs rSB) - 1) (hlo : d.data.mem (d.data.regs rC) < 2 ^ w)
    (hCF : Fits w (d.data.regs rC + 1)) (hDF : Fits w (d.data.regs rD + 1)) (hNF : Fits w (d.data.regs rN - 1))
    (hCB : d.data.regs rC + 1 < B) (hDB : d.data.regs rD < B) :
    (SafeAll w wbShiftStep d ∧ InstrsTouchedBelow B wbShiftStep d ∧
      (execs wbShiftStep d).data.regs rC = d.data.regs rC + 1 ∧ (execs wbShiftStep d).data.regs rD = d.data.regs rD + 1 ∧
      (execs wbShiftStep d).data.regs rN = d.data.regs rN - 1 ∧
      (execs wbShiftStep d).data.mem = Function.update d.data.mem (d.data.regs rD)
        (wbShiftWord w (d.data.regs rSB) (d.data.mem (d.data.regs rC)) (d.data.mem (d.data.regs rC + 1)))) ∧
    ∀ i, i ∉ [rX, rT, rC, rD, rN] → (execs wbShiftStep d).data.regs i = d.data.regs i := by
  sym_run hsem [wbShiftStep] wbShiftStep; obtain ⟨hr, hm, hs, ht⟩ := hsem d
  obtain ⟨_, hshr, hand, hshl, hor⟩ := wbShiftWord_parts (hi := d.data.mem (d.data.regs rC + 1)) hsh hlo
  have hCB0 : d.data.regs rC < B := by pm_omega
  refine ⟨⟨hs w ?_, ht B ?_, ?_, ?_, ?_, ?_⟩, execs_onlyWrites [rX, rT, rC, rD, rN] wbShiftStep d rfl⟩
  · sym_ev [h1, hR, hI]; exact ⟨hNF, hDF, hor, hshl, hand, hCF, hshr, trivial⟩
  · sym_ev [h1]; exact ⟨hDB, hCB, hCB0, trivial⟩
  · rw [congrFun hr rC]; sym_ev [h1]
  · rw [congrFun hr rD]; sym_ev [h1]
  · rw [congrFun hr rN]; sym_ev [h1]
  · rw [hm]; sym_ev [h1, hR, hI, wbShiftWord]

private theorem wordBase_detBT {S₀ : Sig} {w : ℕ} (hw : 0 < w)
    (enc : (b : S₀.Base) → S₀.den b → List Bool) (b : S₀.Base)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RProg) (o hb : ℕ) (hc : BlockAt p o (wordBaseDesCode w o))
    (pre bs : List Bool) (val : S₀.den b) (hbs : bs = enc b val) (hfBs : Fits w bs.length) :
    let tD0 := wordBaseTD w bs.length
    ∃ g, DetBT (spec := spec) w M p o wordBaseDesLen (DesFPreN w hb regC regQ regT tD0 pre bs) g
      (DesPostEq w hb tD0 enc (.base b) val) tD0 (fun c => c.data.regs regHp + tD0) := by
  subst hbs
  have hplen : ∀ xs : List Bool, (packBits w xs).length = wordsFor w xs.length := fun xs => packBits_length hw xs
  obtain ⟨hbPre, hbRest⟩ := blockAt_app hc (rfl : (wbPre w o).length = 14)
  obtain ⟨hbInit, hbWF⟩ := blockAt_app hbPre (rfl : (wbInit w).length = 8)
  obtain ⟨hbrWF, hjWF, hbWFE, hbWFT⟩ := iteC_parts hbWF
  simp only [wbWordsForPos, List.length_cons, List.length_nil] at hbrWF hjWF hbWFT
  obtain ⟨hbCopy, hbPost⟩ := blockAt_app hbRest (rfl : (iteC (.eq rSB rZ) (o + 14) wbShiftArm wbAlignArm).length = 24)
  rw [show (wbPre w o).length = 14 from rfl] at hbCopy hbPost
  obtain ⟨hbrC, hjC, hbShift, hbAlign⟩ := iteC_parts hbCopy
  rw [show (wbShiftArm (o + 14 + 1)).length = 15 from rfl] at hbrC hjC hbAlign
  refine detBT_point _ _ _ (fun c0 _ ⟨hoff, hinL, hW, hin, _, hbhp, hfit⟩ => ?_)
  set bsV := enc b val; rw [hplen, List.length_append] at hin
  have htD : wordBaseTD w bsV.length = 12 * (bsV.length / w) + (if w < 18 then bsV.length else 0) + 64 := rfl
  set hp0 := c0.data.regs regHp; set base := c0.data.regs regC; set sh := pre.length % w
  set src := base + pre.length / w; set K := wordsFor w bsV.length; set B₀ := hp0 + wordBaseTD w bsV.length
  have hK_le : K ≤ bsV.length / w + 1 := (wordsFor_props hw).2.2
  have hK_fit : Fits w K := fits_mono hfBs (wordsFor_le_self hw bsV.length); have hsh_lt : sh < w := Nat.mod_lt _ hw
  have hbitsBs : BitsAt w c0.data.mem src sh bsV := bitsAt_norm hw (bitsAt_of_packBits_append hw hW)
  have hj_src : ∀ j < K, pre.length / w + j < wordsFor w (pre.length + bsV.length) := fun j hj => by
    have hjm := (wordsFor_props hw).1 j hj; have := Nat.div_mul_le_self pre.length w
    have h1 : (pre.length / w + j) * w < pre.length + bsV.length := by rw [Nat.add_mul]; pm_omega
    rw [← Nat.mul_div_cancel (pre.length / w + j) hw]
    exact lt_of_le_of_lt (Nat.div_le_div_right (by pm_omega)) ((wordsFor_props hw).2.1 (by pm_omega))
  have hj_lo_lt : ∀ j < K, c0.data.mem (src + j) < 2 ^ w := fun j hj => by
    have hidx : pre.length / w + j < (packBits w (pre ++ bsV)).length := by rw [hplen, List.length_append]; exact hj_src j hj
    have hw_eq := hW (pre.length / w + j) hidx; rw [← Nat.add_assoc] at hw_eq
    exact hw_eq ▸ DslWordCodecProofs.packBits_lt w (pre ++ bsV) _ (List.getElem_mem hidx)
  have hpre_div : pre.length / w ≤ wordsFor w (pre.length + bsV.length) :=
    le_trans (Nat.div_le_div_right (Nat.le_add_right _ _)) (div_le_wordsFor (w := w) _)
  obtain ⟨hInitS, hInitT, hcI1, hcIZ, hcIW, hcID, hcIC, hcISB, hcIT, hcIHp, hcIFp, hcIM⟩ := wbInit_facts (B := B₀) hw c0
    (fits_mono hfit (by pm_omega)) (fits_mono hfit (by rw [hoff]; pm_omega)) (fits_mono hfit (by rw [hoff]; pm_omega)) (by pm_omega)
  set cI := execs (wbInit w) c0; rw [hoff] at hcIC hcISB; rw [hinL] at hcIT hcIM
  have hInitBT := detBT_str_eq (spec := spec) (w := w) (M := M) (B₀ := B₀) (wbInit w) hbInit hInitS hInitT
  let Core := WBCore c0 src hp0 bsV.length K
  let PreMid : RCfg → Prop := fun d => Core K d ∧ d.data.regs rWR = w ∧ d.data.regs rSB = sh
  have hWF : ∃ gWF, DetBT (spec := spec) w M p (o + 8) 6 (· = cI) gWF (fun _ d' => PreMid d') 5 (fun _ => B₀) := by
    have mkPM : ∀ d : RCfg, d.data.regs rN = K → d.data.mem = cI.data.mem →
        (∀ i, i ≠ rN → d.data.regs i = cI.data.regs i) → PreMid d := fun _ hN hM hR =>
      ⟨⟨le_rfl, (hR rONE fne).trans hcI1, (hR rZ fne).trans hcIZ, hN,
        by rw [hR rC fne, hcIC, Nat.sub_self, Nat.add_zero], by rw [hR rD fne, hcID, Nat.sub_self, Nat.add_zero],
        (hR regHp fne).trans hcIHp, (hR regFp fne).trans hcIFp,
        fun a ha => by rw [hM, hcIM, Function.update_of_ne (by pm_omega)], by rw [hM, hcIM, Function.update_self]⟩,
       (hR rWR fne).trans hcIW, (hR rSB fne).trans hcISB⟩
    by_cases hbs0 : bsV.length = 0
    · have hK0 : K = 0 := by simp only [K, hbs0, wordsFor, show w ≠ 0 by pm_omega, ↓reduceIte, Nat.zero_add, Nat.div_eq_of_lt (show w - 1 < w by pm_omega)]
      exact ⟨_, detBT_mono_qt (detBT_ite_t_c (.eq regT rZ) (Pre := (· = cI)) hbrWF hjWF (detBT_const_c rN 0 hbWFT (Nat.two_pow_pos w))
        (fun _ _ hd => hd ▸ by simp only [condHolds, hcIT, hcIZ, hbs0, decide_eq_true_eq]) (fun _ _ _ => trivial))
        (fun _ _ hd _ => hd ▸ mkPM _ (by simp only [execs, exec, set_regs, Function.update_self, hK0]) rfl
          (fun i hi => by simp only [execs, exec, set_regs, goto_data, Function.update_of_ne hi])) nle⟩
    · have hK_eq : (bsV.length - 1) / w + 1 = K := by
        unfold K wordsFor; simp only [show w ≠ 0 by pm_omega, ↓reduceIte]; rw [show bsV.length + w - 1 = (bsV.length - 1) + w by pm_omega, Nat.add_div_right _ hw]
      have hf1 := fits_mono hfBs (by pm_omega : bsV.length - 1 ≤ bsV.length)
      obtain ⟨hWS, hWN, hWM, hWR⟩ := wbWordsForPos_facts (goto cI (o + 8 + 1)) hcI1 hcIW (hcIT.symm ▸ hf1)
        (hcIT.symm ▸ fits_mono hf1 (Nat.div_le_self _ w)) (hcIT.symm ▸ hK_eq.symm ▸ hK_fit)
      have hE := detBT_str_eq (spec := spec) (w := w) (M := M) (B₀ := B₀) wbWordsForPos hbWFE hWS (instrsTouchedBelow_of_noMem B₀ wbWordsForPos rfl _)
      exact ⟨_, detBT_mono_q (detBT_ite_f_c (.eq regT rZ) (Pre := (· = cI)) hbrWF hjWF hE
        (fun _ _ hd => hd ▸ by simp only [condHolds, hcIT, hcIZ, decide_eq_false_iff_not]; exact hbs0) (fun _ _ hd => hd ▸ rfl))
        (fun _ _ hd _ => hd ▸ mkPM _ (hWN.trans (by rw [show (goto cI (o + 8 + 1)).data.regs regT = bsV.length from hcIT, hK_eq])) hWM hWR)⟩
  obtain ⟨gWF, hWFBT⟩ := hWF; have hPreBT := detBT_seq_c hInitBT hWFBT (fun _ _ ec _ => ec ▸ rfl)
  let PostCopy : RCfg → Prop := fun d => Core 0 d ∧ BitsAt w d.data.mem (hp0 + 1) 0 bsV
  have hRunLoop : ∀ {oL lb : ℕ} {Inv : ℕ → RCfg → Prop} {body : RIs},
      (∀ k d, Inv k d → Core k d) → (∀ k d pc', Inv k d → Inv k (goto d pc')) →
      p[oL]? = some (.branch (.eq rN rZ) (oL + lb + 2)) → p[oL + 1 + lb]? = some (.jump oL) →
      (∀ k, DetBT (spec := spec) w M p (oL + 1) lb (Inv (k + 1)) (execs body) (fun _ d' => Inv k d') lb (fun _ => B₀)) →
      ∃ gL, DetBT (spec := spec) w M p oL (lb + 2) (Inv K) gL (fun _ d' => Inv 0 d') (K * (lb + 2) + 1) (fun _ => B₀) :=
    fun hC hGo hbrL hjL hSt => detBT_loop (.eq rN rZ) _ B₀ hbrL hjL hGo
      (fun _ _ hd => by have h := hC _ _ hd; simp only [condHolds, h.rN, h.rZ, decide_eq_true_eq])
      (fun _ _ _ hd => by have h := hC _ _ hd; simp only [condHolds, h.rN, h.rZ, decide_eq_false_iff_not]; pm_omega) hSt K
  have hDivK : ∀ i < bsV.length, i / w < K := fun i hi => lt_of_le_of_lt (Nat.div_le_div_right (by pm_omega)) ((wordsFor_props hw).2.1 (by pm_omega))
  have hCopy : ∃ gCp, DetBT (spec := spec) w M p (o + 14) 24 PreMid gCp (fun _ d' => PostCopy d') (12 * K + 6) (fun _ => B₀) := by
    by_cases hsh0 : sh = 0
    · obtain ⟨hbrL, hjL, hbBody⟩ := Native.BitsRdAux.loopC_parts (show BlockAt p (o + 14 + 15 + 2) (loopC (.eq rN rZ) _ (fun _ => wbAlignStep)) from hbAlign)
      simp only [wbAlignStep, List.length_cons, List.length_nil] at hbrL hjL
      let AInv : ℕ → RCfg → Prop := fun k d => Core k d ∧ ∀ u < K - k, d.data.mem (hp0 + 1 + u) = c0.data.mem (src + u)
      obtain ⟨_, hLBT⟩ := hRunLoop (Inv := AInv) (body := wbAlignStep) (fun _ _ h => h.1) (fun _ _ _ h => ⟨h.1.goto_pc, h.2⟩) hbrL hjL fun k => by
        have hF := fun d (hd : AInv (k + 1) d) =>
          have := hd.1.hkK; have := hj_src (K - (k + 1)) (by pm_omega)
          wbAlignStep_facts (B := B₀) d hd.1.r1 (by rw [hd.1.rC]; exact fits_mono hfit (by pm_omega))
            (by rw [hd.1.rD]; exact fits_mono hfit (by pm_omega)) (by rw [hd.1.rN]; exact fits_mono hK_fit (by pm_omega))
            (by rw [hd.1.rC]; pm_omega) (by rw [hd.1.rD]; pm_omega)
        refine detBT_mono_q (detBT_str_c (spec := spec) (w := w) (M := M) (B₀ := B₀) wbAlignStep hbBody (Pre := AInv (k + 1)) (fun d hd => (hF d hd).1.1) (fun d hd => (hF d hd).1.2.1))
          (fun d _ hd _ => ?_)
        obtain ⟨⟨_, _, hCe, hDe, hNe, hMe⟩, hRe⟩ := hF d hd; have := hd.1.hkK; have := hj_src (K - (k + 1)) (by pm_omega)
        refine ⟨wbCore_step hd.1 nmem nmem nmem nmem hCe hDe hNe hMe hRe, fun u hu => ?_⟩
        rw [hMe, hd.1.rD, hd.1.rC]; by_cases huEq : u = K - (k + 1)
        · subst huEq; rw [Function.update_self]; exact hd.1.mLt _ (by pm_omega)
        · rw [Function.update_of_ne (by pm_omega)]; exact hd.2 u (by pm_omega)
      have hIte := detBT_ite_t_c (.eq rSB rZ) (Pre := PreMid) hbrC hjC (DetBT.len_eq hLBT (rfl : 5 + 2 = 7))
        (fun _ _ hd => by simp only [condHolds, hd.2.2, hd.1.rZ, hsh0, decide_eq_true_eq])
        (fun _ _ hd => ⟨hd.1.goto_pc, fun _ hu => by pm_omega⟩)
      exact ⟨_, detBT_mono_qt hIte (fun _ _ _ ⟨hC0, hMcp⟩ => ⟨hC0, fun i hi => by
        rw [Nat.zero_add, hMcp (i / w) (by rw [Nat.sub_zero]; exact hDivK i hi)]; have hb := hbitsBs i hi; rwa [hsh0, Nat.zero_add] at hb⟩) (by pm_omega)⟩
    · obtain ⟨hbSS, hbSL⟩ := blockAt_app (show BlockAt p (o + 14 + 1) (wbShiftArm _) from hbShift) (rfl : wbShiftSetup.length = 3)
      obtain ⟨hbrL, hjL, hbBody⟩ := Native.BitsRdAux.loopC_parts hbSL; simp only [wbShiftStep, List.length_cons, List.length_nil] at hbrL hjL
      let SInv : ℕ → RCfg → Prop := fun k d =>
        Core k d ∧ d.data.regs rSB = sh ∧ d.data.regs rR = w - sh ∧ d.data.regs rI = (1 <<< sh) - 1 ∧
        (∀ u < K - k, ∃ hi, d.data.mem (hp0 + 1 + u) = wbShiftWord w sh (c0.data.mem (src + u)) hi ∧
          (src + u + 1 < hp0 → hi = c0.data.mem (src + u + 1)))
      have hSSBT := detBT_mono_q (detBT_str_c (spec := spec) (w := w) (M := M) (B₀ := B₀) wbShiftSetup hbSS (Pre := PreMid)
        (fun d ⟨hC, hWR, hSB⟩ => (wbShiftSetup_facts d hC.r1 hWR (hSB ▸ hsh_lt)).1.1)
        (fun _ _ => instrsTouchedBelow_of_noMem B₀ wbShiftSetup rfl _)) (Q' := fun _ d' => SInv K d')
        (fun d _ ⟨hC, hWR, hSB⟩ _ => by
          obtain ⟨⟨_, hRe, hIe, hMe⟩, hRo⟩ := wbShiftSetup_facts d hC.r1 hWR (hSB ▸ hsh_lt)
          exact ⟨⟨le_rfl, (hRo rONE nmem).trans hC.r1, (hRo rZ nmem).trans hC.rZ, (hRo rN nmem).trans hC.rN,
            (hRo rC nmem).trans hC.rC, (hRo rD nmem).trans hC.rD, (hRo regHp nmem).trans hC.rHp, (hRo regFp nmem).trans hC.rFp,
            fun a ha => by rw [hMe]; exact hC.mLt a ha, by rw [hMe]; exact hC.mHp⟩,
            (hRo rSB nmem).trans hSB, hRe.trans (by rw [hSB]), hIe.trans (by rw [hSB]), fun _ hu => by pm_omega⟩)
      obtain ⟨_, hLBT⟩ := hRunLoop (Inv := SInv) (body := wbShiftStep) (fun _ _ h => h.1) (fun _ _ _ h => ⟨h.1.goto_pc, h.2⟩) hbrL hjL fun k => by
        have hF := fun d (hd : SInv (k + 1) d) =>
          have := hd.1.hkK; have := hj_src (K - (k + 1)) (by pm_omega)
          wbShiftStep_facts (B := B₀) d hd.1.r1 (hd.2.1 ▸ hsh_lt) (hd.2.1 ▸ hd.2.2.1) (hd.2.1 ▸ hd.2.2.2.1)
            (by rw [hd.1.rC, hd.1.mLt _ (by pm_omega)]; exact hj_lo_lt _ (by pm_omega))
            (by rw [hd.1.rC]; exact fits_mono hfit (by pm_omega)) (by rw [hd.1.rD]; exact fits_mono hfit (by pm_omega))
            (by rw [hd.1.rN]; exact fits_mono hK_fit (by pm_omega)) (by rw [hd.1.rC]; pm_omega) (by rw [hd.1.rD]; pm_omega)
        refine detBT_mono_q (detBT_str_c (spec := spec) (w := w) (M := M) (B₀ := B₀) wbShiftStep hbBody (Pre := SInv (k + 1)) (fun d hd => (hF d hd).1.1) (fun d hd => (hF d hd).1.2.1))
          (fun d _ hd _ => ?_)
        obtain ⟨⟨_, _, hCe, hDe, hNe, hMe⟩, hRe⟩ := hF d hd; obtain ⟨hCore, hSB, hR, hI, hMcp⟩ := hd
        have := hCore.hkK; have := hj_src (K - (k + 1)) (by pm_omega)
        refine ⟨wbCore_step hCore nmem nmem nmem nmem hCe hDe hNe hMe hRe,
          (hRe rSB nmem).trans hSB, (hRe rR nmem).trans hR, (hRe rI nmem).trans hI, fun u hu => ?_⟩
        rw [hMe, hCore.rD, hCore.rC, hSB]; by_cases huEq : u = K - (k + 1)
        · subst huEq; rw [Function.update_self, hCore.mLt _ (by pm_omega)]; exact ⟨_, rfl, fun hlt1 => hCore.mLt _ hlt1⟩
        · rw [Function.update_of_ne (by pm_omega)]; exact hMcp u (by pm_omega)
      have hIte := detBT_ite_f_c (.eq rSB rZ) (Pre := PreMid) hbrC hjC
        (detBT_seq_c hSSBT (DetBT.len_eq hLBT (rfl : 10 + 2 = 12)) (fun _ _ _ h => h))
        (fun _ _ hd => by simp only [condHolds, hd.2.2, hd.1.rZ, decide_eq_false_iff_not]; exact hsh0) (fun _ _ hd => ⟨hd.1.goto_pc, hd.2⟩)
      refine ⟨_, detBT_mono_qt hIte (fun _ _ _ hd' => ?_) (by simp only [wbShiftSetup, List.length_cons, List.length_nil]; pm_omega)⟩
      obtain ⟨hC0, _, _, _, hMcp⟩ := hd'.2
      refine ⟨hC0.goto_pc, fun i hi => ?_⟩
      have huK := hDivK i hi; obtain ⟨hi_val, hmem_u, hhi_eq⟩ := hMcp (i / w) (by rwa [Nat.sub_zero])
      rw [Nat.zero_add, goto_data, hmem_u, wbShiftWord_testBit hsh_lt (hj_lo_lt (i / w) huK) (Nat.mod_lt i hw)]
      have hb := hbitsBs i hi; have hdm := Nat.div_add_mod i w
      by_cases hlt : sh + i % w < w
      · simp only [hlt, ↓reduceIte]; have hd : sh + i = w * (i / w) + (sh + i % w) := by pm_omega
        rwa [show (sh + i) / w = i / w by rw [hd, Nat.mul_add_div hw, Nat.div_eq_of_lt hlt, Nat.add_zero],
          show (sh + i) % w = sh + i % w by rw [hd, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]] at hb
      · simp only [hlt, ↓reduceIte]; have hlt2 : sh + i % w - w < w := by have := Nat.mod_lt i hw; pm_omega
        have hd : sh + i = w * (i / w + 1) + (sh + i % w - w) := by rw [Nat.mul_add, Nat.mul_one]; pm_omega
        have hhi_in : src + (i / w) + 1 < hp0 := by
          have hmul : (pre.length / w + i / w + 1) * w ≤ pre.length + i := by
            have := Nat.div_add_mod' pre.length w; have := Nat.div_add_mod' i w; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; pm_omega
          have hwf : pre.length / w + i / w + 1 < wordsFor w (pre.length + bsV.length) := by
            rw [← Nat.mul_div_cancel (pre.length / w + i / w + 1) hw]
            exact lt_of_le_of_lt (Nat.div_le_div_right (by pm_omega)) ((wordsFor_props hw).2.1 (by pm_omega))
          pm_omega
        rw [hhi_eq hhi_in]
        rwa [show (sh + i) / w = i / w + 1 by rw [hd, Nat.mul_add_div hw, Nat.div_eq_of_lt hlt2, Nat.add_zero],
          show (sh + i) % w = sh + i % w - w by rw [hd, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2], ← Nat.add_assoc] at hb
  obtain ⟨gCp, hCopyBT⟩ := hCopy
  have hPostBT := detBT_str_c (spec := spec) (w := w) (M := M) (B₀ := B₀) wbPost hbPost (Pre := PostCopy)
    (fun _ _ => ⟨trivial, trivial, trivial⟩) (fun _ _ => instrsTouchedBelow_of_noMem B₀ wbPost rfl _)
  have hAllBT := detBT_seq_c hPreBT (detBT_seq_c hCopyBT hPostBT (fun _ _ _ h => h)) (fun _ _ _ h => h.2)
  refine ⟨_, detBT_mono_qt hAllBT (fun c _ hc ⟨_, ⟨hC0, hBits0⟩, _⟩ => ?_)
    (by simp only [wbInit, wbPost, List.length_cons, List.length_nil]; pm_omega)⟩
  subst c; intro _
  change Core 0 (gCp (gWF cI)) at hC0; change BitsAt w (gCp (gWF cI)).data.mem (hp0 + 1) 0 bsV at hBits0
  have hD0 : (gCp (gWF cI)).data.regs rD = hp0 + 1 + K := by simpa only [Nat.sub_zero] using hC0.rD
  have hPf : (execs wbPost (gCp (gWF cI))).data.regs regX = hp0 ∧ (execs wbPost (gCp (gWF cI))).data.regs regHp = hp0 + 1 + K ∧
      (execs wbPost (gCp (gWF cI))).data.regs regFp = c0.data.regs regFp ∧
      (execs wbPost (gCp (gWF cI))).data.mem = (gCp (gWF cI)).data.mem := by
    ram_h [hD0] [wbPost]; exact ⟨hC0.rHp, hC0.rFp⟩
  refine ⟨?_, by rw [hPf.2.1]; pm_omega, by rw [hPf.2.1]; pm_omega, fun a ha => by rw [hPf.2.2.2]; exact hC0.mLt a ha, hPf.2.2.1⟩
  rw [hPf.1, hPf.2.1, hPf.2.2.2]; exact ⟨by pm_omega, hfBs, ⟨hC0.mHp, hbhp, le_rfl, (bitsAt_zero_iff hw _ _ _).1 hBits0⟩⟩

theorem wordBase_desFOKNT_cap17 {S₀ : Sig} {w : ℕ} (hw : 0 < w)
    (enc : (b : S₀.Base) → S₀.den b → List Bool) (b : S₀.Base)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RProg) (o hb : ℕ) (hc : BlockAt p o (wordBaseDesCode w o)) :
    DesFOKNT (spec := spec) w M enc p o wordBaseDesLen hb regC regQ regT regX (· = regFp)
      (.base b) (wordBaseTD w) (fun bs v => bs = enc b v ∧ bs.length ≤ 2 ^ 17) :=
  desFOKNT_of_detBT (by have h := noQ_of_block hc (qfree_wordBaseDesCode w o); rwa [wordBaseDesCode_length] at h)
    fun pre bs v ⟨hbs, h17⟩ => by
      by_cases hf : Fits w bs.length
      · exact wordBase_detBT (spec := spec) hw enc b M p o hb hc pre bs v hbs hf
      · have hw18 : w < 18 := by by_contra hge; exact hf (lt_of_le_of_lt h17 (lt_of_lt_of_le (by pm_omega : 2 ^ 17 < 2 ^ 18) (Nat.pow_le_pow_right nle (by pm_omega))))
        have hvac : bs.length ≤ wordBaseTD w bs.length := by unfold wordBaseTD; simp only [hw18, ↓reduceIte]; pm_omega
        exact ⟨id, (detBT_vac o wordBaseDesLen _ id (fun _ _ => False) _).mono
          (fun _ hc' => absurd (fits_mono hc'.2.2.2.2.2.2 (le_trans hvac (Nat.le_add_left _ _))) hf)
          (fun _ _ _ h => h.elim) (fun _ _ _ => le_rfl) le_rfl⟩

theorem wordBase_desFOKN_cap17 {S₀ : Sig} {w : ℕ} (hw : 0 < w)
    (enc : (b : S₀.Base) → S₀.den b → List Bool) (b : S₀.Base)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RProg) (o hb : ℕ) (hc : BlockAt p o (wordBaseDesCode w o)) :
    DesFOKN (spec := spec) w M enc p o wordBaseDesLen hb regC regQ regT regX (· = regFp)
      (.base b) (wordBaseTD w) (fun bs v => bs = enc b v ∧ bs.length ≤ 2 ^ 17) :=
  (wordBase_desFOKNT_cap17 hw enc b M p o hb hc).1

end WordBaseDes

/-! ### 2.2 Single-tag `AGuardOKAt` and `.dl` / `.ij` `RecvResult` guard (`rrGuardBlk`) -/

section GuardAt

open Classical in
@[expose] def AGuardOKAt {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    (w : ℕ) (M : RAMMacros) (ext : ℕ) (A : AnsPred I) (g : I.Tag)
    [BitCodec (WDom I)] [BitCodec (WPair I)]
    (p : RProg) (o len : ℕ) (qlen out outLen : Fin numRegs) (tG : ℕ → ℕ) : Prop :=
  ∀ (x : (I.dom g).denote) (y : (I.cod g).denote) {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)],
  ∃ gG : RCfg → RCfg,
    BlockSpec (spec := spec) w M p o len
      (fun c => AnsBits w out outLen c (bEnc (⟨⟨g, x⟩, y⟩ : WPair I)) ∧
        c.data.regs qlen = (bEnc (⟨g, x⟩ : WDom I)).length ∧
        Fits w (c.data.regs out + c.data.regs qlen + ext))
      (fun c c' => c' = gG c ∧ c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.regs out = c.data.regs out ∧ c'.data.regs outLen = c.data.regs outLen ∧ c'.data.regs qlen = c.data.regs qlen)
      (tG (bEnc (⟨⟨g, x⟩, y⟩ : WPair I)).length)
      (fun c => pure (if A g x y then some (gG c) else none))

@[expose] def zeroLenGuardBlk (cap o : ℕ) : RIs :=
  [.bin .sub rD regT regQ, .const rX cap, .branch (.lt rX rD) (o + 4), .jump (o + 6), .const rD 0, .halt rD rD]

theorem zeroLenGuardBlk_length (cap o : ℕ) : (zeroLenGuardBlk cap o).length = 6 := rfl

theorem sp_zeroLenGuardBlk {N cap o : ℕ} (hcap : cap ≤ N) (ho : o + 6 ≤ N) :
    (zeroLenGuardBlk cap o).length = 6 ∧ SmallP N (zeroLenGuardBlk cap o) :=
  ⟨rfl, by simp only [zeroLenGuardBlk, SmallP, SmallF, true_and, and_true]; pm_omega⟩

private def zeroLenGuardExit (cap o : ℕ) (c : RCfg) : RCfg :=
  let c₁ := adv c (c.data.set rD (c.data.regs regT - c.data.regs regQ)) c.touched
  let c₂ := adv c₁ (c₁.data.set rX cap) c₁.touched
  goto (goto c₂ (o + 3)) (o + 6)

private theorem lenGuardTail_run {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w o k Tm : ℕ} {M : RAMMacros} {p : RProg}
    (c : RCfg) (P : Prop) [Decidable P] (hP : P ↔ c.data.regs rD ≤ c.data.regs rX)
    (hpc : c.pc = o + k) (hT : c.time + 3 ≤ Tm)
    (hbr : p[o + k]? = some (.branch (.lt rX rD) (o + k + 2)))
    (hj : p[o + k + 1]? = some (.jump (o + k + 4)))
    (hc0 : p[o + k + 2]? = some (.const rD 0)) (hh : p[o + k + 3]? = some (.halt rD rD)) :
    runIn (spec := spec) w M p o (o + (k + 4)) Tm c =
      pure (if P then some (goto (goto c (o + k + 1)) (o + k + 4)) else none) := by
  rw [runIn_next (by simp only [InR]; pm_omega) (by pm_omega) (ramStep_branch w M p c (.lt rX rD) (o + k + 2) (hpc ▸ hbr)) (by split_ifs <;> simp only [goto])]
  by_cases hAy : P
  · have hF : condHolds c (.lt rX rD) = false := by have := hP.1 hAy; simp only [condHolds, decide_eq_false_iff_not]; pm_omega
    simp only [hF, Bool.false_eq_true, ite_false, hAy, ite_true, hpc]
    rw [runIn_next (by simp only [InR, goto_pc]; pm_omega) (by simp only [goto]; pm_omega) (ramStep_jump w M p _ (o + k + 4) (by simpa only [goto_pc] using hj)) (by simp only [goto]),
      runIn_out w M p _ _ _ _ (by simp only [InR, goto_pc]; pm_omega)]
  · have hT' : condHolds c (.lt rX rD) = true := by have := mt hP.2 hAy; simp only [condHolds, decide_eq_true_eq]; pm_omega
    simp only [hT', ite_true, hAy, ite_false]
    rw [runIn_next (by simp only [InR, goto_pc]; pm_omega) (by simp only [goto]; pm_omega)
      (ramStep_const w M p _ rD 0 (by simpa only [goto_pc] using hc0) (Nat.two_pow_pos w)) (by simp only [adv, goto])]
    exact runIn_halt (by simp only [InR, adv_pc, goto_pc]; pm_omega) (by simp only [adv, goto]; pm_omega) (by simpa only [adv_pc, goto_pc] using hh)

open Classical in
private theorem lenGuardOKAt_of {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (WDom I)] [BitCodec (WPair I)]
    {w ext o k : ℕ} {M : RAMMacros} {A : AnsPred I} (g : I.Tag) {p : RProg} (exitFn : RCfg → RCfg)
    (hRun : ∀ x y {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
      c Tm, c.pc = o → AnsBits w regC regT c (bEnc (⟨⟨g, x⟩, y⟩ : WPair I)) →
      c.data.regs regQ = (bEnc (⟨g, x⟩ : WDom I)).length →
      Fits w (c.data.regs regC + c.data.regs regQ + ext) → c.time + (k + 3) ≤ Tm →
      runIn (spec := spec) w M p o (o + (k + 4)) Tm c = pure (if A g x y then some (exitFn c) else none))
    (hExit : ∀ c, (exitFn c).pc = o + (k + 4) ∧ (exitFn c).queries = c.queries ∧ (exitFn c).data.mem = c.data.mem ∧
      ((exitFn c).data.regs regFp = c.data.regs regFp ∧ (exitFn c).data.regs regHp = c.data.regs regHp ∧
      (exitFn c).data.regs regC = c.data.regs regC ∧ (exitFn c).data.regs regT = c.data.regs regT ∧
      (exitFn c).data.regs regQ = c.data.regs regQ) ∧ (exitFn c).time ≤ c.time + (k + 3)) :
    AGuardOKAt w M ext A g p o (k + 4) regQ regC regT (fun _ => k + 3) := by
  intro x y ι spec _ _; refine ⟨exitFn, ⟨fun c ⟨hpc, hA, hq, hF⟩ Tm hTm => hRun x y c Tm hpc hA hq hF hTm, ?_⟩⟩
  rintro c - c' hc'; by_cases hAy : A g x y
  · simp only [hAy, ite_true, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'; subst hc'
    obtain ⟨h1, h2, h3, hR, h9⟩ := hExit c; exact ⟨⟨h1, rfl, h2, h3, hR⟩, h9⟩
  · simp only [hAy, ite_false, support_pure, Set.mem_singleton_iff, reduceCtorEq] at hc'

open Classical in
theorem zeroLenGuardOKAt {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (WDom I)] [BitCodec (WPair I)] {w cap ext : ℕ} {M : RAMMacros} {A : AnsPred I} (g : I.Tag)
    (ansLen : (I.dom g).denote → (I.cod g).denote → ℕ) (hA : ∀ x y, A g x y ↔ ansLen x y ≤ cap)
    (hsplit : ∀ x y, (bEnc (⟨⟨g, x⟩, y⟩ : WPair I)).length = (bEnc (⟨g, x⟩ : WDom I)).length + ansLen x y)
    (hext : cap ≤ ext) {p : RProg} {o : ℕ} (hblk : BlockAt p o (zeroLenGuardBlk cap o)) :
    AGuardOKAt w M ext A g p o 6 regQ regC regT (fun _ => 5) :=
  lenGuardOKAt_of (k := 2) g (zeroLenGuardExit cap o) (fun x y {_ _ _ _} c Tm hpc ⟨hlen, _, _⟩ hq hFext hTm => by
    have hd0 : c.data.regs regT - c.data.regs regQ = ansLen x y := by have := hsplit x y; rw [hlen, hq]; pm_omega
    have hcap : Fits w cap := fits_mono hFext (by pm_omega)
    have hi0 : p[o]? = some (.bin .sub rD regT regQ) := blockAt_get0 hblk
    by_cases hfit : Fits w (RAMBinOp.sub.eval (c.data.regs regT) (c.data.regs regQ))
    · set c₁ := adv c (c.data.set rD (RAMBinOp.sub.eval (c.data.regs regT) (c.data.regs regQ))) c.touched
      set c₂ := adv c₁ (c₁.data.set rX cap) c₁.touched
      rw [runIn_next (by simp only [InR]; pm_omega) (by pm_omega) (ramStep_bin w M p c .sub rD regT regQ (hpc ▸ hi0) hfit) (by simp only [adv]),
        runIn_next (by simp only [InR, c₁, adv_pc]; pm_omega) (by simp only [c₁, adv]; pm_omega)
          (ramStep_const w M p c₁ rX cap (by simp only [c₁, adv_pc, hpc]; exact blockAt_get hblk 1) hcap) (by simp only [adv])]
      exact lenGuardTail_run (k := 2) c₂ (A g x y) (by rw [hA x y]; ram_h [hd0] [c₂, c₁]) (by simp only [c₂, c₁, adv_pc, hpc]) (by simp only [c₂, c₁, adv]; pm_omega)
        (blockAt_get hblk 2) (blockAt_get hblk 3) (blockAt_get hblk 4) (blockAt_get hblk 5)
    · have hAy : ¬ A g x y := fun h => hfit (by simp only [RAMBinOp.eval, hd0]; exact fits_mono hcap ((hA x y).1 h))
      simp only [hAy, ite_false]; exact runIn_bin_fault (by simp only [InR]; pm_omega) (by pm_omega) (hpc ▸ hi0) hfit)
    (fun c => ⟨by simp only [zeroLenGuardExit, goto_pc], by simp only [zeroLenGuardExit, goto, adv], rfl,
      (by ram_fast [zeroLenGuardExit]), by simp only [zeroLenGuardExit, goto, adv]; pm_omega⟩)

private theorem flatMap_pair_length : ∀ bs : List Bool, (bs.flatMap fun b => [true, b]).length = 2 * bs.length
  | [] => rfl
  | _ :: bs => by simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, flatMap_pair_length bs]; pm_omega

theorem encode_nat_length (n : ℕ) : (bEnc n).length = 2 * (natToBits n).length + 2 := by
  change (((natToBits n).flatMap fun b => [true, b]) ++ [false, false]).length = _
  rw [List.length_append, flatMap_pair_length]; rfl

theorem natToBits_length_le_iff : ∀ (k n : ℕ), (natToBits n).length ≤ k ↔ n < 2 ^ k
  | 0, 0 => by simp only [natToBits, List.length_nil, Nat.le_refl, Nat.pow_zero, Nat.zero_lt_one]
  | 0, _ + 1 => by simp only [natToBits, List.length_cons, Nat.pow_zero]; pm_omega
  | k + 1, 0 => by simp only [natToBits, List.length_nil, Nat.zero_le, Nat.two_pow_pos]
  | k + 1, n + 1 => by rw [natToBits]; simp only [List.length_cons, Nat.add_le_add_iff_right, natToBits_length_le_iff k, Nat.pow_succ]; pm_omega

theorem fits_iff_encode_nat_le (w n : ℕ) : Fits w n ↔ (bEnc n).length ≤ 2 * w + 2 := by
  unfold Fits; rw [encode_nat_length, ← natToBits_length_le_iff]; pm_omega

private theorem two_mul_add_two_lt_two_pow : ∀ {w : ℕ}, 4 ≤ w → 2 * w + 2 < 2 ^ w
  | 4, _ => nle
  | w + 5, _ => by have := two_mul_add_two_lt_two_pow (w := w + 4) (by pm_omega); rw [Nat.pow_succ]; pm_omega

@[expose] def rrFitsW {M : Type} (w : ℕ) : Option (RR M) → Prop
  | none | some .rejected => True
  | some (.accepted t i _) => Fits w t ∧ Fits w i

def rrInit (w : ℕ) : RIs :=
  [.copy regOut regC, .copy regSt regT, .const rWR w, .const rONE 1, .const rZ 0,
   .bin .div rX regQ rWR, .bin .add rC regC rX, .bin .mod rSB regQ rWR]

def rrChkNat (o : ℕ) : RIs :=
  ((([RAMInstr.copy rR rSB] : RIs) ++ rdNat (o + 1) : RIs) ++
    ([RAMInstr.bin .sub rD rSB rR, .bin .add rX rWR rWR, .bin .add rX rX rONE, .bin .add rX rX rONE] : RIs))

def rrInnerIte (o : ℕ) : RIs :=
  iteC (.lt rX rD) o (fun _ => ([RAMInstr.const rN 1] : RIs)) (fun _ => ([RAMInstr.const rN 0] : RIs))

def rrAcceptedArm (o : ℕ) : RIs :=
  rrChkNat o ++ iteC (.lt rX rD) (o + 53) (fun o2 => rrChkNat o2 ++ rrInnerIte (o2 + 53))
    (fun _ => ([RAMInstr.const rN 0] : RIs))

def rrSomeArm (o : ℕ) : RIs :=
  rdBit rC rSB ++ iteC (.eq rT rZ) (o + 8) rrAcceptedArm (fun _ => ([RAMInstr.const rN 1] : RIs))

def rrCheckBody (w o : ℕ) : RIs :=
  (((rrInit w ++ rdBit rC rSB : RIs) ++
    iteC (.eq rT rZ) (o + 16) rrSomeArm (fun _ => ([RAMInstr.const rN 1] : RIs)) : RIs) ++
    ([RAMInstr.copy regC regOut, .copy regT regSt] : RIs))

def rrExit (o : ℕ) : RIs := [.branch (.eq rN rZ) (o + 2), .jump (o + 3), .halt rZ rZ]

@[expose] def rrGuardBlk (w cap o : ℕ) : RIs :=
  zeroLenGuardBlk cap o ++ (rrCheckBody w (o + 6) ++ rrExit (o + 151))

@[expose] def rrGuardLen : ℕ := 154
@[expose] def rrGuardTime (n : ℕ) : ℕ := 32 * n + 200

private theorem rrChkNat_length (o : ℕ) : (rrChkNat o).length = 53 := by
  simp only [rrChkNat, List.length_append, List.length_cons, List.length_nil, rdNat_length]
private theorem rrInnerIte_length (o : ℕ) : (rrInnerIte o).length = 4 := rfl
private theorem rrAcceptedArm_length (o : ℕ) : (rrAcceptedArm o).length = 113 := by
  simp only [rrAcceptedArm, iteC, List.length_append, List.length_cons, List.length_nil, rrChkNat_length, rrInnerIte_length]
private theorem rrSomeArm_length (o : ℕ) : (rrSomeArm o).length = 124 := by
  simp only [rrSomeArm, iteC, rdBit, List.length_append, List.length_cons, List.length_nil, rrAcceptedArm_length]
private theorem rrCheckBody_length (w o : ℕ) : (rrCheckBody w o).length = 145 := by
  simp only [rrCheckBody, rrInit, rdBit, iteC, List.length_append, List.length_cons, List.length_nil, rrSomeArm_length]
theorem rrGuardBlk_length (w cap o : ℕ) : (rrGuardBlk w cap o).length = rrGuardLen := by
  simp only [rrGuardBlk, List.length_append, zeroLenGuardBlk_length, rrCheckBody_length, rrExit, List.length_cons, List.length_nil, rrGuardLen]

theorem sp_rrGuardBlk {N w cap o : ℕ} (h1 : 1 ≤ N) (hw : w ≤ N) (hcap : cap ≤ N) (ho : o + rrGuardLen ≤ N) :
    (rrGuardBlk w cap o).length = rrGuardLen ∧ SmallP N (rrGuardBlk w cap o) := by
  unfold rrGuardLen at ho
  have hC1 : SmallP N [.const rN 1] := ⟨h1, trivial⟩; have hC0 : SmallP N [.const rN 0] := ⟨Nat.zero_le N, trivial⟩
  have hRB : SmallP N (rdBit rC rSB) := sp0
  have hChk : ∀ o', o' + 53 ≤ N → SmallP N (rrChkNat o') := fun o' h => by
    simp only [rrChkNat, smallP_append]; exact ⟨⟨⟨trivial, trivial⟩, sp_rdNat (by pm_omega)⟩, sp0⟩
  have hAcc : ∀ o', o' + 113 ≤ N → SmallP N (rrAcceptedArm o') := fun o' h => by
    simp only [rrAcceptedArm, smallP_append]
    exact ⟨hChk o' (by pm_omega), sp_iteC (by simp only [List.length_append, rrChkNat_length, rrInnerIte_length] : _ = 57) rfl (by pm_omega)
      (smallP_append.2 ⟨hChk _ (by pm_omega), sp_iteC (lE := 1) (lT := 1) rfl rfl (by pm_omega) hC1 hC0⟩) hC0⟩
  refine ⟨rrGuardBlk_length w cap o, ?_⟩
  simp only [rrGuardBlk, rrCheckBody, smallP_append]
  exact ⟨(sp_zeroLenGuardBlk hcap (by pm_omega)).2,
    ⟨⟨⟨by simp only [rrInit, SmallP, SmallF, true_and, and_true]; pm_omega, hRB⟩,
      sp_iteC (lT := 1) (rrSomeArm_length _) rfl (by pm_omega)
        (smallP_append.2 ⟨hRB, sp_iteC (lT := 1) (rrAcceptedArm_length _) rfl (by pm_omega) (hAcc _ (by pm_omega)) hC1⟩) hC1⟩, sp0⟩,
    by simp only [rrExit, SmallP, SmallF, true_and, and_true]; pm_omega⟩

private theorem qfree_rrCheckBody (w o : ℕ) : QFree (rrCheckBody w o) := by
  have hChk : ∀ o', QFree (rrChkNat o') := fun _ => ((qfree_lit rfl).append (qfree_rdNat _)).append (qfree_lit rfl)
  unfold rrCheckBody rrSomeArm rrAcceptedArm rrInnerIte
  exact (((qfree_lit rfl).append (qfree_lit rfl)).append
    (qfree_iteC _ _ _ _ (fun _ => (qfree_lit rfl).append (qfree_iteC _ _ _ _
      (fun _ => (hChk _).append (qfree_iteC _ _ _ _ (fun _ => (hChk _).append (qfree_iteC _ _ _ _ (fun _ => qfree_lit rfl) (fun _ => qfree_lit rfl))) (fun _ => qfree_lit rfl)))
      (fun _ => qfree_lit rfl))) (fun _ => qfree_lit rfl))).append (qfree_lit rfl)

theorem qfree_rrGuardBlk (w cap o : ℕ) : QFree (rrGuardBlk w cap o) :=
  (qfree_lit rfl).append ((qfree_rrCheckBody w (o + 6)).append (qfree_lit rfl))

private def rrPostI : RIs :=
  [.bin .sub rD rSB rR, .bin .add rX rWR rWR, .bin .add rX rX rONE, .bin .add rX rX rONE]

private theorem rrPost_facts {w : ℕ} (hw4 : 4 ≤ w) (c : RCfg)
    (hWR : c.data.regs rWR = w) (h1 : c.data.regs rONE = 1) (hDF : Fits w (c.data.regs rSB - c.data.regs rR)) :
    (SafeAll w rrPostI c ∧ (execs rrPostI c).data.regs rD = c.data.regs rSB - c.data.regs rR ∧
      (execs rrPostI c).data.regs rX = w + w + 1 + 1 ∧ (execs rrPostI c).data.mem = c.data.mem) ∧
    ∀ i, i ≠ rD → i ≠ rX → (execs rrPostI c).data.regs i = c.data.regs i := by
  sym_run hsem [rrPostI] rrPostI; obtain ⟨hr, hm, hs, -⟩ := hsem c; have h2w2 := two_mul_add_two_lt_two_pow hw4
  have hf1 : Fits w (w + w) := by unfold Fits; pm_omega
  have hf2 : Fits w (w + w + 1) := by unfold Fits; pm_omega
  have hf3 : Fits w (w + w + 1 + 1) := by unfold Fits; pm_omega
  refine ⟨⟨hs w ?_, congrFun hr rD, by rw [congrFun hr rX]; sym_ev [hWR, h1], hm⟩,
    fun i hD hX => execs_onlyWrites [rD, rX] rrPostI c rfl i (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hD, hX⟩)⟩
  sym_ev [hWR, h1]; exact ⟨hf3, hf2, hf1, hDF, trivial⟩

private def RRChkPost (w n : ℕ) (c c' : RCfg) : Prop :=
  c'.data.regs rD = (bEnc n).length ∧ c'.data.regs rX = 2 * w + 2 ∧
  c'.data.regs rSB = c.data.regs rSB + (bEnc n).length ∧ c'.data.mem = c.data.mem ∧
  ∀ i, i ∉ [rX, rT, rI, rD, rN, rSB, rR] → c'.data.regs i = c.data.regs i

private structure RRKeep (c0 d : RCfg) : Prop where
  rZ : d.data.regs rZ = 0
  mem : d.data.mem = c0.data.mem
  rFp : d.data.regs regFp = c0.data.regs regFp
  rHp : d.data.regs regHp = c0.data.regs regHp
  rOut : d.data.regs regOut = c0.data.regs regC
  rSt : d.data.regs regSt = c0.data.regs regT
  rQ : d.data.regs regQ = c0.data.regs regQ

private theorem RRKeep.goto_pc {c0 d : RCfg} {pc' : ℕ} (h : RRKeep c0 d) : RRKeep c0 (goto d pc') :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩

private structure RROk (w src sh : ℕ) (c0 : RCfg) (k : ℕ) (d : RCfg) : Prop where
  keep : RRKeep c0 d
  r1 : d.data.regs rONE = 1
  rW : d.data.regs rWR = w
  rC : d.data.regs rC = src
  rSB : d.data.regs rSB = sh + k

private theorem RROk.goto_pc {w src sh k pc' : ℕ} {c0 d : RCfg} (h : RROk w src sh c0 k d) : RROk w src sh c0 k (goto d pc') :=
  ⟨h.1.goto_pc, h.2, h.3, h.4, h.5⟩

private theorem rrKeep_step {c0 c d : RCfg} (h : RRKeep c0 c) (hm : d.data.mem = c.data.mem)
    (hr : ∀ i, i ∉ [rX, rT, rI, rD, rN, rSB, rR] → d.data.regs i = c.data.regs i) : RRKeep c0 d :=
  ⟨(hr rZ nmem).trans h.rZ, hm.trans h.mem, (hr regFp nmem).trans h.rFp, (hr regHp nmem).trans h.rHp,
   (hr regOut nmem).trans h.rOut, (hr regSt nmem).trans h.rSt, (hr regQ nmem).trans h.rQ⟩

private theorem rrKeep_constN {c0 d : RCfg} {k : ℕ} (h : RRKeep c0 d) :
    (execs ([.const rN k] : RIs) d).data.regs rN = k ∧ RRKeep c0 (execs ([.const rN k] : RIs) d) :=
  ⟨by ram_fast [], rrKeep_step h rfl fun i hi => execs_onlyWrites [rN] [.const rN k] d rfl i (fun e => hi (by rw [List.mem_singleton.1 e]; simp only [List.mem_cons, true_or, or_true]))⟩

private theorem rrInit_facts {w : ℕ} (hw : 0 < w) (c : RCfg)
    (hdiv : Fits w (c.data.regs regQ / w)) (hadd : Fits w (c.data.regs regC + c.data.regs regQ / w)) :
    SafeAll w (rrInit w) c ∧ let d := execs (rrInit w) c
    RRKeep c d ∧ d.data.regs rWR = w ∧ d.data.regs rONE = 1 ∧
    d.data.regs rC = c.data.regs regC + c.data.regs regQ / w ∧ d.data.regs rSB = c.data.regs regQ % w := by
  obtain ⟨-, -, -, hsem⟩ := symExecStraight_init_sound (is := rrInit w) rfl
  obtain ⟨hr, hm, hs, -⟩ := hsem c
  have h1 : Fits w 1 := Nat.one_lt_two_pow (by pm_omega); have h0 : Fits w 0 := Nat.two_pow_pos w
  have hwF : Fits w w := Nat.lt_two_pow_self; have hmod : Fits w (c.data.regs regQ % w) := lt_trans (Nat.mod_lt _ hw) Nat.lt_two_pow_self
  exact ⟨hs w ⟨hmod, hadd, hdiv, h0, h1, hwF, trivial⟩,
    ⟨congrFun hr rZ, hm, congrFun hr regFp, congrFun hr regHp, congrFun hr regOut, congrFun hr regSt, congrFun hr regQ⟩,
    congrFun hr rWR, congrFun hr rONE, congrFun hr rC, congrFun hr rSB⟩

private theorem rrRestore_facts {c0 d : RCfg} (hK : RRKeep c0 d) :
    let e := execs ([.copy regC regOut, .copy regT regSt] : RIs) d
    e.data.regs rN = d.data.regs rN ∧ e.data.regs rZ = 0 ∧ GuardKeep c0 e := by
  obtain ⟨-, -, -, hsem⟩ := symExecStraight_init_sound (is := ([.copy regC regOut, .copy regT regSt] : RIs)) rfl
  obtain ⟨hr, hm, -, -⟩ := hsem d
  exact ⟨congrFun hr rN, (congrFun hr rZ).trans hK.rZ, hm.trans hK.mem, (congrFun hr regFp).trans hK.rFp,
    (congrFun hr regHp).trans hK.rHp, (congrFun hr regC).trans hK.rOut, (congrFun hr regT).trans hK.rSt, (congrFun hr regQ).trans hK.rQ⟩

section RRProofSec
variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : ℕ} {M : RAMMacros} {p : RProg}

private theorem rrChkNat_detBT (hw4 : 4 ≤ w) (n : ℕ) (rest : List Bool) (o : ℕ) (hb : BlockAt p o (rrChkNat o)) :
    ∃ g, DetBT (spec := spec) w M p o 53 (fun c => RdPre w (bEnc n ++ rest) c) g (RRChkPost w n)
      (1 + rdNatT n + 4) (fun c => c.data.regs rC + (c.data.regs rSB + (bEnc n).length) / w + 1) := by
  let cpR : RIs := [.copy rR rSB]; let en := (bEnc n).length
  obtain ⟨hb0, hbRest⟩ := blockAt_app (b₁ := cpR) (b₂ := rdNat (o + 1) ++ rrPostI) hb rfl
  obtain ⟨hbNat, hbPost⟩ := blockAt_app hbRest (rdNat_length (o + 1))
  rw [show o + cpR.length + 48 = o + (1 + 48) by rfl] at hbPost
  let Bfn : RCfg → ℕ := fun c => c.data.regs rC + (c.data.regs rSB + en) / w + 1
  have hcpR : ∀ (c : RCfg) (i : Fin numRegs), i ≠ rR → (execs cpR c).data.regs i = c.data.regs i :=
    fun _ _ hi => by simp only [cpR, execs, exec, set_regs, Function.update_of_ne hi]
  have h0 := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p) cpR o hb0
    (Pre := fun c => RdPre w (bEnc n ++ rest) c) (B := Bfn) (fun _ _ => ⟨trivial, trivial⟩) (fun _ _ => ⟨trivial, trivial⟩)) (rfl : _ = 1)
  obtain ⟨gNat, hNat0⟩ := rdNatOK (spec := spec) (w := w) (M := M) (p := p) (o + 1) n hbNat
  have h01 := detBT_seq h0 (DetBT.len_eq (DetBT.of_detB_blockTouched hNat0 (rdNat_blockTouched n (o + 1) hbNat)) (rdNat_length (o + 1)))
    (fun c _ hpre _ => ⟨hpre.wpos, (hcpR c rONE fne).trans hpre.one, (hcpR c rZ fne).trans hpre.zero, (hcpR c rWR fne).trans hpre.wr,
      by rw [show (execs cpR c).data.mem = c.data.mem from rfl, hcpR c rC fne, hcpR c rSB fne]; exact (bitsAt_append.1 hpre.bits).1,
      by rw [hcpR c rC fne, hcpR c rSB fne]; exact fits_mono hpre.fit (by simp only [List.length_append]; pm_omega)⟩)
    (fun _ _ _ => le_rfl) (fun c _ _ _ => by simp only [Bfn, hcpR c rC fne, hcpR c rSB fne]; exact le_rfl)
  have hLink : ∀ c, RdPre w (bEnc n ++ rest) c → ∀ {c1 : RCfg},
      c1.data.regs rSB = (execs cpR c).data.regs rSB + en →
      (∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → c1.data.regs i = (execs cpR c).data.regs i) →
      c1.data.regs rR = c.data.regs rSB ∧ c1.data.regs rSB = c.data.regs rSB + en ∧
      c1.data.regs rWR = w ∧ c1.data.regs rONE = 1 := fun c hpre {_} hSB hR =>
    ⟨(hR rR fne fne fne fne fne fne).trans (by ram_fast [cpR]),
     hSB.trans (congrArg (· + _) (hcpR c rSB fne)), (hR rWR fne fne fne fne fne fne).trans ((hcpR c rWR fne).trans hpre.wr),
     (hR rONE fne fne fne fne fne fne).trans ((hcpR c rONE fne).trans hpre.one)⟩
  have hPost := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p) rrPostI (o + (1 + 48)) hbPost
    (Pre := fun c1 => ∃ c, RdPre w (bEnc n ++ rest) c ∧ c1.data.regs rR = c.data.regs rSB ∧
      c1.data.regs rSB = c.data.regs rSB + en ∧ c1.data.regs rWR = w ∧ c1.data.regs rONE = 1) (B := fun _ => 0)
    (fun c1 ⟨_, hpre, hR_v, hSB_v, hWR_v, h1_v⟩ =>
      (rrPost_facts hw4 c1 hWR_v h1_v (by rw [hSB_v, hR_v, Nat.add_sub_cancel_left]; exact fits_mono hpre.fit (by simp only [List.length_append]; pm_omega))).1.1)
    (fun _ _ => instrsTouchedBelow_of_noMem 0 rrPostI rfl _)) (rfl : _ = 4)
  have h012 := DetBT.len_eq (detBT_seq h01 hPost (fun c _ hpre ⟨_, _, hSB, _, hR⟩ => ⟨c, hpre, hLink c hpre hSB hR⟩)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => Nat.zero_le _)) (rfl : (1 + 48) + 4 = 53)
  refine ⟨_, detBT_mono_q h012 (fun c _ hpre ⟨⟨_, _, hSB, hM, hR⟩, _⟩ => ?_)⟩
  obtain ⟨hR_v, hSB_v, hWR_v, h1_v⟩ := hLink c hpre hSB hR
  obtain ⟨⟨_, hDe, hXe, hMe⟩, hRe⟩ := rrPost_facts hw4 (gNat (execs cpR c)) hWR_v h1_v
    (by rw [hSB_v, hR_v, Nat.add_sub_cancel_left]; exact fits_mono hpre.fit (by simp only [List.length_append]; pm_omega))
  exact ⟨by rw [hDe, hSB_v, hR_v]; pm_omega, by rw [hXe]; pm_omega, (hRe rSB fne fne).trans hSB_v, hMe.trans hM, fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hi; exact (hRe i h4 h1).trans ((hR i h1 h2 h3 h4 h5 h6).trans (hcpR c i h7))⟩

private theorem rrInnerIte_detBT (hw : 0 < w) (b : Bool) (o : ℕ) (hb : BlockAt p o (rrInnerIte o)) :
    ∃ g, DetBT (spec := spec) w M p o 4 (fun c => decide (c.data.regs rX < c.data.regs rD) = !b) g
      (fun c c' => c'.data.regs rN = (if b then 1 else 0) ∧ c'.data.mem = c.data.mem ∧ ∀ i, i ≠ rN → c'.data.regs i = c.data.regs i)
      3 (fun _ => 0) := by
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hb; simp only [List.length_singleton] at hbr hj hT
  have mkC : ∀ k o', Fits w k → BlockAt p o' ([.const rN k] : RIs) →
      DetBT (spec := spec) w M p o' 1 (fun _ => True) (execs [.const rN k])
        (fun c c' => c'.data.regs rN = k ∧ c'.data.mem = c.data.mem ∧ ∀ i, i ≠ rN → c'.data.regs i = c.data.regs i) 1 (fun _ => 0) :=
    fun k o' hk hbk => detBT_mono_q (detBT_const_c (spec := spec) (w := w) (M := M) (B₀ := 0) rN k hbk hk)
      (fun _ _ _ _ => ⟨by ram_fast [], rfl, fun i hi => by simp only [execs, exec, set_regs, Function.update_of_ne hi]⟩)
  cases b
  · exact ⟨_, DetBT.len_eq (detBT_ite_t_c (.lt rX rD) hbr hj (mkC 0 _ (Nat.two_pow_pos w) hT) (fun _ _ hc => hc) (fun _ _ _ => trivial)) rfl⟩
  · exact ⟨_, detBT_mono_q (DetBT.len_eq (detBT_ite_f_c (.lt rX rD) hbr hj (mkC 1 _ (Nat.one_lt_two_pow (Nat.ne_of_gt hw)) hE) (fun _ _ hc => hc) (fun _ _ _ => trivial)) rfl)
      (fun _ _ _ ⟨hN, hM, hR⟩ => ⟨hN, hM, hR⟩)⟩

open Classical in
private theorem rrCheckBody_detBT {Msg : Type} [BitCodec Msg] {cap o : ℕ} (hw4 : 4 ≤ w)
    (eQ : List Bool) (rr : Option (RR Msg)) (hbsCap : (bEnc rr).length ≤ cap)
    (hbChk : BlockAt p (o + 6) (rrCheckBody w (o + 6))) :
    let bs := bEnc rr; let eP := eQ ++ bs
    ∃ gChk, DetBT (spec := spec) w M p (o + 6) 145
      (fun c => AnsBits w regC regT c eP ∧ c.data.regs regQ = eQ.length ∧ Fits w (c.data.regs regC + c.data.regs regQ + (2 * w + cap + 4))) gChk
      (fun c c' => c'.data.regs rN = (if decide (rrFitsW w rr) then 1 else 0) ∧ c'.data.regs rZ = 0 ∧ GuardKeep c c')
      (32 * bs.length + 180) (fun c => c.data.regs regC + eP.length) := by
  dsimp only; have hw0 : 0 < w := by pm_omega
  let bs := bEnc rr; change bs.length ≤ cap at hbsCap; let eP := eQ ++ bs
  obtain ⟨hbPre, hbRestor⟩ := blockAt_app hbChk (by simp only [rrInit, rdBit, iteC, rrSomeArm_length, List.length_append, List.length_cons, List.length_nil] : _ = 143)
  obtain ⟨hbInitRd, hbOuter⟩ := blockAt_app hbPre (rfl : (rrInit w ++ rdBit rC rSB).length = 16)
  obtain ⟨hbInit, hbRd1⟩ := blockAt_app hbInitRd (rfl : (rrInit w).length = 8)
  obtain ⟨hbrOut, hjOut, hbSome, hbNone⟩ := iteC_parts (p := p) hbOuter
  simp only [rrSomeArm_length, List.length_singleton] at hbrOut hjOut hbNone
  refine detBT_point _ _ _ (fun c0 _ ⟨⟨_, hW, _⟩, hQ0, hFit0⟩ => ?_)
  set B₀ := c0.data.regs regC + eP.length; let src := c0.data.regs regC + eQ.length / w; let sh := eQ.length % w
  have hbsPos : 1 ≤ bs.length := by cases rr <;> (simp only [bs, BitCodec.encode, List.length_cons]; pm_omega)
  have hePLen : eP.length = eQ.length + bs.length := List.length_append
  have hbitsBs : BitsAt w c0.data.mem src sh bs := bitsAt_norm hw0 (bitsAt_of_packBits_append hw0 hW)
  have hdivMod : eQ.length / w + sh ≤ eQ.length := by
    have := Nat.div_add_mod eQ.length w; have := Nat.mul_le_mul_right (eQ.length / w) hw0; pm_omega
  obtain ⟨hInitS, hcIK, hcIW, hcI1, hcIC, hcISB⟩ := rrInit_facts hw0 c0
    (fits_mono hFit0 (le_trans (Nat.div_le_self _ _) (by pm_omega))) (fits_mono hFit0 (by have := Nat.div_le_self (c0.data.regs regQ) w; pm_omega))
  set cI := execs (rrInit w) c0; rw [hQ0] at hcIC hcISB
  have hcIOk : RROk w src sh c0 0 cI := ⟨hcIK, hcI1, hcIW, hcIC, by rw [hcISB, Nat.add_zero]⟩
  have mkRdBit : ∀ {o' k} (d : RCfg) (hk : k < bs.length), BlockAt p o' (rdBit rC rSB) → RROk w src sh c0 k d →
      DetBT (spec := spec) w M p o' 8 (· = d) (execs (rdBit rC rSB)) (fun _ _ => True) 8 (fun _ => B₀) ∧
      RROk w src sh c0 (k + 1) (execs (rdBit rC rSB) d) ∧ (execs (rdBit rC rSB) d).data.regs rT = if bs[k]'hk then 1 else 0 :=
    fun {o' k} d hk hbR hd => by
      obtain ⟨mR, hTR, hSBR, hRR⟩ := rdBit_data d hd.r1 hd.rW
      exact ⟨detBT_str_eq (spec := spec) (w := w) (M := M) (B₀ := B₀) (rdBit rC rSB) hbR
          (rdBit_safe d hw0 hd.r1 hd.rW (by rw [hd.rC, hd.rSB]; exact fits_mono hFit0 (by rw [hQ0]; pm_omega)))
          (rdBit_instrsTouchedBelow_rC hd.rW (by rw [hd.rC, hd.rSB]; have := Nat.div_le_self (sh + k) w; pm_omega)),
        ⟨rrKeep_step hd.keep mR fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi; exact hRR i hi.1 hi.2.1 hi.2.2.2.2.2.1,
         (hRR rONE fne fne fne).trans hd.r1, (hRR rWR fne fne fne).trans hd.rW, (hRR rC fne fne fne).trans hd.rC,
         hSBR.trans (by rw [hd.rSB]; pm_omega)⟩, by rw [hTR, hd.keep.mem, hd.rC, hd.rSB, hbitsBs k hk]⟩
  have hInitBT := detBT_str_eq (spec := spec) (w := w) (M := M) (B₀ := B₀) (rrInit w) hbInit hInitS (instrsTouchedBelow_of_noMem B₀ (rrInit w) rfl c0)
  obtain ⟨hRd1BT, hOkR1, hTR1⟩ := mkRdBit (k := 0) cI hbsPos hbRd1 hcIOk; set cR1 := execs (rdBit rC rSB) cI
  have hSeq1 := detBT_seq_c hInitBT hRd1BT (fun _ _ ec _ => ec ▸ rfl)
  have mkIteConst : ∀ {o' lE k : ℕ} {cnd : MainSecurity.RAMCond numRegs} {d : RCfg},
      p[o']? = some (.branch cnd (o' + lE + 2)) → p[o' + 1 + lE]? = some (.jump (o' + (lE + 2 + 1))) →
      BlockAt p (o' + lE + 2) ([.const rN k] : RIs) → Fits w k → condHolds d cnd = true → RRKeep c0 d →
      ∃ g, DetBT (spec := spec) w M p o' (lE + 2 + 1) (· = d) g (fun _ e => e.data.regs rN = k ∧ RRKeep c0 e) 3 (fun _ => B₀) :=
    fun hbr hj hbC hk hcnd hKd =>
      ⟨_, detBT_mono_q (detBT_ite_t_c _ (Pre := (· = _)) hbr hj (detBT_const_c (spec := spec) (w := w) (M := M) (B₀ := B₀) rN _ hbC hk) (fun _ _ hc => hc ▸ hcnd) (fun _ _ _ => trivial))
        (fun _ _ hc _ => hc ▸ rrKeep_constN hKd.goto_pc)⟩
  have hClose : ∀ {gO tO} (hOuter : DetBT (spec := spec) w M p (o + 6 + 16) 127 (· = cR1) gO
      (fun _ d => d.data.regs rN = (if decide (rrFitsW w rr) then 1 else 0) ∧ RRKeep c0 d) tO (fun _ => B₀)),
      16 + tO + 2 ≤ 32 * bs.length + 180 →
      ∃ g, DetBT (spec := spec) w M p (o + 6) 145 (· = c0) g
        (fun c c' => c = c0 → c'.data.regs rN = (if decide (rrFitsW w rr) then 1 else 0) ∧ c'.data.regs rZ = 0 ∧ GuardKeep c c')
        (32 * bs.length + 180) (fun _ => B₀) := fun hOuter htO => by
    have hRestor := detBT_str_c (spec := spec) (w := w) (M := M) (B₀ := B₀) ([.copy regC regOut, .copy regT regSt] : RIs) hbRestor (Pre := fun _ => True)
      (fun _ _ => ⟨trivial, trivial, trivial⟩) (fun _ _ => ⟨trivial, trivial, trivial⟩)
    exact ⟨_, detBT_mono_qt (detBT_seq_c (detBT_seq_c hSeq1 hOuter (fun _ _ hc _ => hc ▸ rfl)) hRestor (fun _ _ _ _ => trivial))
      (fun c _ hc ⟨⟨_, hN, hK⟩, _⟩ _ => by subst hc; obtain ⟨eN, eZ, eGK⟩ := rrRestore_facts hK; exact ⟨eN.trans hN, eZ, eGK⟩)
      (by simp only [rrInit, List.length_cons, List.length_nil]; pm_omega)⟩
  cases rr with
  | none =>
      obtain ⟨_, hN⟩ := mkIteConst hbrOut hjOut hbNone (Nat.one_lt_two_pow (Nat.ne_of_gt hw0))
        (by simp only [condHolds, show cR1.data.regs rT = 0 from hTR1, hOkR1.keep.rZ, decide_eq_true_eq]) hOkR1.keep
      exact hClose (tO := 3) (detBT_mono_q (DetBT.len_eq hN (rfl : 124 + 2 + 1 = 127))
        (fun _ _ _ h => ⟨by rw [h.1, decide_eq_true (by trivial : rrFitsW w (none : Option (RR Msg)))]; rfl, h.2⟩)) (by pm_omega)
  | some msg =>
      obtain ⟨hbRd2, hbMid⟩ := blockAt_app hbSome (rfl : (rdBit rC rSB).length = 8)
      obtain ⟨hbrMid, hjMid, hbAcc, hbRej⟩ := iteC_parts (p := p) hbMid
      simp only [rrAcceptedArm_length, List.length_singleton] at hbrMid hjMid hbRej
      set cS0 := goto cR1 (o + 6 + 16 + 1)
      have hbsGe2 : 1 < bs.length := by cases msg <;> simp only [bs, BitCodec.encode, MainSecurity.instBitCodecSMRecvResult, List.length_cons, List.length_nil, Nat.lt_add_left_iff_pos, Nat.zero_lt_succ]
      obtain ⟨hRd2BT, hOkR2, hTR2⟩ := mkRdBit (k := 1) cS0 hbsGe2 hbRd2 hOkR1.goto_pc; set cR2 := execs (rdBit rC rSB) cS0
      have hTR1_1 : cR1.data.regs rT = 1 := by simp only [hTR1, bs, BitCodec.encode, List.getElem_cons_zero, ↓reduceIte]
      have hCloseSome : ∀ {gM tM} (hMid : DetBT (spec := spec) w M p (o + 6 + 16 + 1 + 8) 116 (· = cR2) gM
          (fun _ d => d.data.regs rN = (if decide (rrFitsW w (some msg)) then 1 else 0) ∧ RRKeep c0 d) tM (fun _ => B₀)),
          16 + (8 + tM + 2) + 2 ≤ 32 * bs.length + 180 → _ := fun hMid htM =>
        hClose (detBT_mono_q (detBT_ite_f_c (.eq rT rZ) (Pre := (· = cR1)) hbrOut hjOut (detBT_seq_c hRd2BT hMid (fun _ _ hc _ => hc ▸ rfl))
          (fun _ _ hc => hc ▸ by simp only [condHolds, hTR1_1, hOkR1.keep.rZ, decide_eq_false_iff_not]; exact Nat.one_ne_zero) (fun _ _ hc => hc ▸ rfl))
          (fun _ _ _ ⟨_, h⟩ => ⟨h.1, h.2.goto_pc⟩)) (by pm_omega)
      cases msg with
      | rejected =>
          have hTR2_0 : cR2.data.regs rT = 0 := by simp only [hTR2, bs, BitCodec.encode, MainSecurity.instBitCodecSMRecvResult, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨_, hN⟩ := mkIteConst hbrMid hjMid hbRej (Nat.one_lt_two_pow (Nat.ne_of_gt hw0))
            (by simp only [condHolds, hTR2_0, hOkR2.keep.rZ, decide_eq_true_eq]) hOkR2.keep
          exact hCloseSome (tM := 3) (detBT_mono_q (DetBT.len_eq hN (rfl : 113 + 2 + 1 = 116))
            (fun _ _ _ h => ⟨by rw [h.1, decide_eq_true (by trivial : rrFitsW w (some (.rejected : RR Msg)))]; rfl, h.2⟩)) (by pm_omega)
      | accepted t i m? =>
          have hbs_eq : bs = [true, true] ++ (bEnc t ++ (bEnc i ++ bEnc m?)) := rfl
          have hbs_full : bs.length = 2 + (bEnc t).length + (bEnc i).length + (bEnc m?).length := by
            rw [hbs_eq]; simp only [List.length_append, List.length_cons, List.length_nil]; pm_omega
          have hTR2_1 : cR2.data.regs rT = 1 := by simp only [hTR2, bs, BitCodec.encode, MainSecurity.instBitCodecSMRecvResult, List.getElem_cons_succ, List.getElem_cons_zero, ↓reduceIte]
          have hbitsPay : BitsAt w c0.data.mem src (sh + 2) (bEnc t ++ (bEnc i ++ bEnc m?)) := by rw [hbs_eq] at hbitsBs; exact (bitsAt_append.1 hbitsBs).2
          obtain ⟨hbChkT, hbIteT⟩ := blockAt_app hbAcc (rrChkNat_length _)
          obtain ⟨hbrT, hjT, hbChkI_arm, hbBadT⟩ := iteC_parts (p := p) hbIteT
          have hChkI_len : (rrChkNat (o + 6 + 16 + 1 + 8 + 1 + 53 + 1) ++ rrInnerIte (o + 6 + 16 + 1 + 8 + 1 + 53 + 1 + 53)).length = 57 := by
            simp only [List.length_append, rrChkNat_length, rrInnerIte_length]
          simp only [hChkI_len, List.length_singleton] at hbrT hjT hbBadT
          obtain ⟨hbChkI, hbInI⟩ := blockAt_app hbChkI_arm (rrChkNat_length _)
          obtain ⟨_, hChkT0⟩ := rrChkNat_detBT (spec := spec) (M := M) hw4 t (bEnc i ++ bEnc m?) _ hbChkT
          set cA0 := goto cR2 (o + 6 + 16 + 1 + 8 + 1); have hOkA0 : RROk w src sh c0 2 cA0 := hOkR2.goto_pc
          have hdivB : ∀ k, 2 ≤ k → eQ.length / w + (sh + k) / w + 1 ≤ eQ.length + k := fun k hk => by
            have := Nat.div_add_mod eQ.length w; have := Nat.mul_div_le (sh + k) w
            have h3 := Nat.mul_le_mul_right (eQ.length / w + (sh + k) / w) hw4; rw [Nat.mul_add, Nat.mul_add] at h3; pm_omega
          have hRdPre : ∀ {k} {tail : List Bool} {d : RCfg}, RROk w src sh c0 k d → BitsAt w c0.data.mem src (sh + k) tail →
              k + tail.length ≤ bs.length → RdPre w tail d := fun hd hbits hlen =>
            ⟨hw0, hd.r1, hd.keep.rZ, hd.rW, by rw [hd.keep.mem, hd.rC, hd.rSB]; exact hbits, by rw [hd.rC, hd.rSB]; exact fits_mono hFit0 (by pm_omega)⟩
          have hChkTBT := hChkT0.mono (Pre' := (· = cA0)) (Q' := RRChkPost w t) (B' := fun _ => B₀)
            (fun _ ec => ec ▸ hRdPre hOkA0 hbitsPay (by simp only [List.length_append]; pm_omega)) (fun _ _ _ h => h)
            (fun _ _ ec => ec ▸ by rw [hOkA0.rC, hOkA0.rSB]; have := hdivB (2 + (bEnc t).length) (Nat.le_add_right _ _); simp only [Nat.add_assoc] at this ⊢; pm_omega) le_rfl
          have htT : rdNatT t ≤ 32 * (bEnc t).length + 7 := by unfold rdNatT; rw [encode_nat_length]; pm_omega
          have hCloseAcc : ∀ {gA tA} (hAcc : DetBT (spec := spec) w M p (o + 6 + 16 + 1 + 8 + 1) 113 (· = cA0) gA
              (fun _ d => d.data.regs rN = (if decide (rrFitsW w (some (.accepted t i m?))) then 1 else 0) ∧ RRKeep c0 d) tA (fun _ => B₀)),
              16 + (8 + (tA + 2) + 2) + 2 ≤ 32 * bs.length + 180 → _ := fun hAcc htA =>
            hCloseSome (detBT_mono_q (detBT_ite_f_c (.eq rT rZ) (Pre := (· = cR2)) hbrMid hjMid hAcc
              (fun _ _ hc => hc ▸ by simp only [condHolds, hTR2_1, hOkR2.keep.rZ, decide_eq_false_iff_not]; exact Nat.one_ne_zero) (fun _ _ hc => hc ▸ rfl))
              (fun _ _ _ h => ⟨h.1, h.2.goto_pc⟩)) htA
          by_cases htFit : Fits w t
          · obtain ⟨_, hChkI0⟩ := rrChkNat_detBT (spec := spec) (M := M) hw4 i (bEnc m?) _ hbChkI
            obtain ⟨_, hInI0⟩ := rrInnerIte_detBT (spec := spec) (M := M) hw0 (decide (Fits w i)) _ hbInI
            have hChkIBT := hChkI0.mono (Pre' := RROk w src sh c0 (2 + (bEnc t).length)) (Q' := RRChkPost w i) (B' := fun _ => B₀)
              (fun _ h => hRdPre h (by rw [← Nat.add_assoc]; exact (bitsAt_append.1 hbitsPay).2) (by simp only [List.length_append]; pm_omega))
              (fun _ _ _ h => h) (fun _ _ h => by rw [h.rC, h.rSB]; have := hdivB (2 + (bEnc t).length + (bEnc i).length) (by pm_omega); simp only [Nat.add_assoc] at this ⊢; pm_omega) le_rfl
            have hBothI := detBT_seq_c hChkIBT (hInI0.mono (B' := fun _ => B₀)
              (Q' := fun c c' => c'.data.regs rN = (if decide (Fits w i) then 1 else 0) ∧ c'.data.mem = c.data.mem ∧ ∀ j, j ≠ rN → c'.data.regs j = c.data.regs j)
              (fun _ h => h) (fun _ _ _ h => h) (fun _ _ _ => Nat.zero_le B₀) le_rfl)
              (fun _ _ _ hq => by
                rw [hq.1, hq.2.1]; by_cases hiFit : Fits w i
                · have := (fits_iff_encode_nat_le w i).1 hiFit; simp only [hiFit, decide_true, Bool.not_true, decide_eq_false_iff_not]; pm_omega
                · have := mt (fits_iff_encode_nat_le w i).2 hiFit; simp only [hiFit, decide_false, Bool.not_false, decide_eq_true_eq]; pm_omega)
            have hIteT := detBT_ite_f_c (.lt rX rD)
              (Pre := fun d => d.data.regs rD = (bEnc t).length ∧ d.data.regs rX = 2 * w + 2 ∧ RROk w src sh c0 (2 + (bEnc t).length) d)
              hbrT hjT hBothI (fun _ _ ⟨hD, hX, _⟩ => by have := (fits_iff_encode_nat_le w t).1 htFit; simp only [condHolds, hD, hX, decide_eq_false_iff_not]; pm_omega)
              (fun _ _ ⟨_, _, hOk⟩ => hOk.goto_pc)
            have hAccBT := detBT_seq_c hChkTBT hIteT (fun c _ ec ⟨hDT, hXT, hSBT, hMT, hRT⟩ => by
              subst c; exact ⟨hDT, hXT, rrKeep_step hOkA0.keep hMT hRT, (hRT rONE nmem).trans hOkA0.r1, (hRT rWR nmem).trans hOkA0.rW,
                (hRT rC nmem).trans hOkA0.rC, by rw [hSBT, hOkA0.rSB, Nat.add_assoc]⟩)
            have hiT : rdNatT i ≤ 32 * (bEnc i).length + 7 := by unfold rdNatT; rw [encode_nat_length]; pm_omega
            refine hCloseAcc (detBT_mono_q hAccBT (fun _ _ hc ⟨hqT, hqI, hNI, hMIn, hRIn⟩ => ?_)) (by pm_omega)
            subst hc; have hKI := rrKeep_step (rrKeep_step hOkA0.keep hqT.2.2.2.1 hqT.2.2.2.2) hqI.2.2.2.1 hqI.2.2.2.2
            rw [show decide (rrFitsW w (some (CryptoGames.SM.RecvResult.accepted t i m?))) = decide (Fits w i) by simp only [rrFitsW, htFit, true_and]]
            exact ⟨hNI, rrKeep_step hKI hMIn fun j hj => hRIn j (fun e => hj (by subst e; simp only [List.mem_cons, true_or, or_true]))⟩
          · have hIteT := detBT_ite_t_c (.lt rX rD) (Pre := fun d => d.data.regs rD = (bEnc t).length ∧ d.data.regs rX = 2 * w + 2)
              hbrT hjT (detBT_const_c (spec := spec) (w := w) (M := M) (B₀ := B₀) rN 0 hbBadT (Nat.two_pow_pos w))
              (fun _ _ ⟨hD, hX⟩ => by have := mt (fits_iff_encode_nat_le w t).2 htFit; simp only [condHolds, hD, hX, decide_eq_true_eq]; pm_omega) (fun _ _ _ => trivial)
            have hAccBT := detBT_seq_c hChkTBT hIteT (fun _ _ _ hq => ⟨hq.1, hq.2.1⟩)
            refine hCloseAcc (detBT_mono_q hAccBT (fun _ _ hc ⟨hqT, _⟩ => ?_)) (by pm_omega)
            subst hc; rw [show decide (rrFitsW w (some (CryptoGames.SM.RecvResult.accepted t i m?))) = false by simp only [rrFitsW, htFit, false_and, decide_false]]
            exact rrKeep_constN (rrKeep_step hOkA0.keep hqT.2.2.2.1 hqT.2.2.2.2).goto_pc

end RRProofSec

private theorem zeroLenGuardBlk_controlOrHalt (cap o : ℕ) : (zeroLenGuardBlk cap o).all isControlOrHalt = true := rfl
private theorem rrExit_controlOrHalt (o : ℕ) : (rrExit o).all isControlOrHalt = true := rfl

section RROKSec
variable {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T} {Msg : Type}
  [BitCodec Msg] [BitCodec (WDom I)] [BitCodec (WPair I)]
  {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w cap o : ℕ} {M : RAMMacros} {p : RProg}

open Classical in
private theorem rrLenGuardOK (g : I.Tag) (toRR : (I.dom g).denote → (I.cod g).denote → Option (RR Msg))
    (hsplit : ∀ x y, bEnc (⟨⟨g, x⟩, y⟩ : WPair I) = bEnc (⟨g, x⟩ : WDom I) ++ bEnc (toRR x y))
    (hbLen : BlockAt p o (zeroLenGuardBlk cap o)) (x : (I.dom g).denote) (y : (I.cod g).denote) :
    ∃ gL : RCfg → RCfg, BlockSpec (spec := spec) w M p o 6
      (fun c => AnsBits w regC regT c (bEnc (⟨⟨g, x⟩, y⟩ : WPair I)) ∧
        c.data.regs regQ = (bEnc (⟨g, x⟩ : WDom I)).length ∧
        Fits w (c.data.regs regC + c.data.regs regQ + (2 * w + cap + 4)))
      (fun c c' => c' = gL c ∧ c'.queries = c.queries ∧ GuardKeep c c') 5
      (fun c => pure (if (bEnc (toRR x y)).length ≤ cap then some (gL c) else none)) := by
  have h := zeroLenGuardOKAt (w := w) (M := M) (ext := 2 * w + cap + 4)
    (A := fun g' x' y' => if h : g' = g then (bEnc (toRR (h ▸ x') (h ▸ y'))).length ≤ cap else True)
    g (fun x' y' => (bEnc (toRR x' y')).length) (fun _ _ => by simp only [dite_true])
    (fun x' y' => by rw [hsplit x' y', List.length_append]) (by pm_omega) hbLen x y (spec := spec)
  simpa only [dite_true] using h

open Classical in
private theorem rrPref_detBT (hw4 : 4 ≤ w) (g : I.Tag) (toRR : (I.dom g).denote → (I.cod g).denote → Option (RR Msg))
    (hsplit : ∀ x y, bEnc (⟨⟨g, x⟩, y⟩ : WPair I) = bEnc (⟨g, x⟩ : WDom I) ++ bEnc (toRR x y))
    (x : (I.dom g).denote) (y : (I.cod g).denote) (hbsCap : (bEnc (toRR x y)).length ≤ cap)
    (hbLen : BlockAt p o (zeroLenGuardBlk cap o)) (hbChk : BlockAt p (o + 6) (rrCheckBody w (o + 6))) :
    let eQ := bEnc (⟨g, x⟩ : WDom I); let rr := toRR x y; let eP := bEnc (⟨⟨g, x⟩, y⟩ : WPair I)
    ∃ gP, DetBT (spec := spec) w M p o (6 + 145)
      (fun c => AnsBits w regC regT c eP ∧ c.data.regs regQ = eQ.length ∧ Fits w (c.data.regs regC + c.data.regs regQ + (2 * w + cap + 4))) gP
      (fun c c' => c'.queries = c.queries ∧ c'.data.regs rN = (if decide (rrFitsW w rr) then 1 else 0) ∧ c'.data.regs rZ = 0 ∧ GuardKeep c c')
      (5 + (32 * (bEnc rr).length + 180)) (fun c => c.data.regs regC + eP.length) := by
  dsimp only; let eQ := bEnc (⟨g, x⟩ : WDom I); let rr := toRR x y; let eP := bEnc (⟨⟨g, x⟩, y⟩ : WPair I)
  have heP_eq : eP = eQ ++ bEnc rr := hsplit x y
  let PreG : RCfg → Prop := fun c => AnsBits w regC regT c eP ∧ c.data.regs regQ = eQ.length ∧ Fits w (c.data.regs regC + c.data.regs regQ + (2 * w + cap + 4))
  obtain ⟨gL, hLB⟩ := rrLenGuardOK (spec := spec) (w := w) (M := M) g toRR hsplit hbLen x y
  have hLBT := DetBT.of_detB_blockTouched
    (det_of ((hLB.congr_f (f' := fun c => pure (some (gL c))) (fun _ _ => by simp only [hbsCap, ↓reduceIte])).mono
      (fun _ h => h) (fun _ _ _ ⟨hpc', _, hpost⟩ => ⟨hpc', hpost⟩) le_rfl))
    ((controlOrHalt_blockTouched (spec := spec) (zeroLenGuardBlk cap o) hbLen (zeroLenGuardBlk_controlOrHalt cap o)).mono
      (B' := fun c => c.data.regs regC + eP.length) (fun _ _ _ => trivial) (fun _ _ _ => Nat.zero_le _))
  have hNQChk := noQ_of_block hbChk (qfree_rrCheckBody w (o + 6)); rw [rrCheckBody_length] at hNQChk
  obtain ⟨gChk, hChk0⟩ := rrCheckBody_detBT (spec := spec) (M := M) (p := p) (cap := cap) hw4 eQ rr hbsCap hbChk
  have hChkBT : DetBT (spec := spec) w M p (o + 6) 145 PreG gChk
      (fun c c' => c'.queries = c.queries ∧ c'.data.regs rN = (if decide (rrFitsW w rr) then 1 else 0) ∧ c'.data.regs rZ = 0 ∧ GuardKeep c c')
      (32 * (bEnc rr).length + 180) (fun c => c.data.regs regC + eP.length) :=
    DetBT.of_detB_blockTouched
      (hChk0.toDetB.mono (Pre' := fun c => c.pc = o + 6 ∧ PreG c)
        (fun _ ⟨hpc, hA', hQ', hF'⟩ => ⟨hpc, heP_eq ▸ hA', hQ', hF'⟩)
        (fun c c' ⟨hpc, hc⟩ ⟨hpc', hc', hq⟩ => by subst hc'; exact ⟨hpc', rfl, DetB.queries hChk0.toDetB hNQChk hpc ⟨heP_eq ▸ hc.1, hc.2.1, hc.2.2⟩, hq⟩) le_rfl)
      (hChk0.toBlockTouched.mono (Pre' := PreG) (B' := fun c => c.data.regs regC + eP.length)
        (fun _ _ ⟨hA', hQ', hF'⟩ => ⟨heP_eq ▸ hA', hQ', hF'⟩) (fun _ _ _ => by rw [heP_eq]))
  have hP := detBT_seq hLBT hChkBT
    (fun _ _ ⟨hAns, hQ, hF⟩ ⟨_, hM, _, _, hC, hT, hQ'⟩ =>
      ⟨⟨by rw [hT]; exact hAns.1, by rw [hM, hC]; exact hAns.2.1, by rw [hC]; exact hAns.2.2⟩, hQ'.trans hQ, by rw [hC, hQ']; exact hF⟩)
    (fun _ _ _ => le_rfl) (fun _ _ _ ⟨_, _, _, _, hC, _, _⟩ => by rw [hC])
  exact ⟨_, detBT_mono_q hP (fun _ _ _ ⟨⟨hq1, hGK1⟩, ⟨hq2, hN2, hZ2, hGK2⟩⟩ =>
    ⟨hq2.trans hq1, hN2, hZ2, guardKeep_trans hGK1 hGK2⟩)⟩

open Classical in
private theorem rrExit_spec (P : Prop) (hbEx : BlockAt p (o + 151) (rrExit (o + 151))) :
    BlockSpec (spec := spec) w M p (o + (6 + 145)) 3
      (fun d => d.data.regs rN = (if decide P then 1 else 0) ∧ d.data.regs rZ = 0)
      (fun d d' => d' = goto (goto d (o + 151 + 1)) (o + 151 + 3)) 2
      (fun d => pure (if P then some (goto (goto d (o + 151 + 1)) (o + 151 + 3)) else none)) := by
  have hEx0 : p[o + 151]? = some (.branch (.eq rN rZ) (o + 151 + 2)) := blockAt_get0 hbEx
  have hEx1 : p[o + 151 + 1]? = some (.jump (o + 151 + 3)) := blockAt_get hbEx 1
  have hEx2 : p[o + 151 + 2]? = some (.halt rZ rZ) := blockAt_get hbEx 2
  refine ⟨fun d ⟨hpc, hN, hZ⟩ Tm hTm => ?_, fun d _ d' hd' => ?_⟩
  · have hpc' : d.pc = o + 151 := by pm_omega
    rw [runIn_next (by simp only [InR]; pm_omega) (by pm_omega) (ramStep_branch w M p d (.eq rN rZ) (o + 151 + 2) (hpc' ▸ hEx0)) (by split_ifs <;> simp only [goto])]
    by_cases hF : P
    · simp only [show condHolds d (.eq rN rZ) = false by simp only [condHolds, hN, hZ, hF, decide_true, ↓reduceIte, decide_eq_false_iff_not]; pm_omega, Bool.false_eq_true, ite_false, hF, ite_true]
      rw [runIn_next (by simp only [InR, goto_pc]; pm_omega) (by simp only [goto]; pm_omega) (ramStep_jump w M p _ (o + 151 + 3) (by simpa only [goto_pc, hpc'] using hEx1)) (by simp only [goto]),
        runIn_out w M p _ _ _ _ (by simp only [InR, goto_pc]; pm_omega), hpc']
    · simp only [show condHolds d (.eq rN rZ) = true by simp only [condHolds, hN, hZ, hF, decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq], ite_true, hF, ite_false]
      exact runIn_halt (by simp only [InR, goto_pc]; pm_omega) (by simp only [goto]; pm_omega) (by simpa only [goto_pc] using hEx2)
  · by_cases hF : P
    · simp only [hF, ite_true, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hd'; subst hd'
      exact ⟨⟨by simp only [goto_pc], rfl⟩, by simp only [goto]; pm_omega⟩
    · simp only [hF, ite_false, support_pure, Set.mem_singleton_iff, reduceCtorEq] at hd'

end RROKSec

open Classical in
theorem rrGuardOKAt {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T} {Msg : Type}
    [BitCodec Msg] [BitCodec (WDom I)] [BitCodec (WPair I)]
    {w cap : ℕ} {M : RAMMacros} {A : AnsPred I} (hw4 : 4 ≤ w)
    (g : I.Tag) (toRR : (I.dom g).denote → (I.cod g).denote → Option (RR Msg))
    (hA : ∀ x y, A g x y ↔ (bEnc (toRR x y)).length ≤ cap ∧ rrFitsW w (toRR x y))
    (hsplit : ∀ x y, bEnc (⟨⟨g, x⟩, y⟩ : WPair I) = bEnc (⟨g, x⟩ : WDom I) ++ bEnc (toRR x y))
    (_hsplitAll : ∀ (g' : I.Tag) (x' : (I.dom g').denote) (y' : (I.cod g').denote),
      (bEnc (⟨g', x'⟩ : WDom I)).length ≤ (bEnc (⟨⟨g', x'⟩, y'⟩ : WPair I)).length)
    {p : RProg} {o : ℕ} (hblk : BlockAt p o (rrGuardBlk w cap o)) :
    AGuardOKAt w M (2 * w + cap + 4) A g p o rrGuardLen regQ regC regT (fun _ => rrGuardTime cap) := by
  intro x y ι spec _ _
  let eQ := bEnc (⟨g, x⟩ : WDom I); let rr := toRR x y; let bs := bEnc rr
  let eP := bEnc (⟨⟨g, x⟩, y⟩ : WPair I)
  obtain ⟨hbLen, hbRest⟩ := blockAt_app hblk (zeroLenGuardBlk_length cap o)
  obtain ⟨hbChk, hbEx⟩ := blockAt_app hbRest (rrCheckBody_length w (o + 6))
  by_cases hbsCap : bs.length ≤ cap
  swap
  · obtain ⟨_, hLB⟩ := rrLenGuardOK (spec := spec) (w := w) (M := M) g toRR hsplit hbLen x y
    have hNotA : ¬ A g x y := fun h => hbsCap ((hA x y).1 h).1
    have hNone6 : BlockSpec (spec := spec) w M p o 6
        (fun c => AnsBits w regC regT c eP ∧ c.data.regs regQ = eQ.length ∧ Fits w (c.data.regs regC + c.data.regs regQ + (2 * w + cap + 4)))
        (fun _ _ => False) 5 (fun _ => pure none) :=
      ⟨fun c hc T hT => (hLB.run c hc T hT).trans (by simp only [hbsCap, bs, rr, ↓reduceIte]),
       fun _ _ _ hc' => by simp only [support_pure, Set.mem_singleton_iff, reduceCtorEq] at hc'⟩
    exact ⟨id, ((CodeSpec.widen (lo := o) (hi := o + rrGuardLen) ⟨le_rfl, by unfold rrGuardLen; pm_omega⟩ hNone6 (fun _ _ _ h => h.2.elim)).mono
      (fun _ h => h) (fun _ _ _ h => h.2.elim) (by unfold rrGuardTime; pm_omega : 5 ≤ rrGuardTime cap)).congr_f (fun _ _ => by simp only [hNotA, ↓reduceIte])⟩
  obtain ⟨gP, hPBT⟩ := rrPref_detBT (spec := spec) (M := M) hw4 g toRR hsplit x y hbsCap hbLen hbChk
  have hFull := BlockSpec.seq hPBT.toDetB (rrExit_spec (spec := spec) (M := M) (rrFitsW w rr) hbEx) (fun _ _ _ _ _ ⟨_, _, hN, hZ, _⟩ => ⟨hN, hZ⟩)
  have hA_iff : A g x y ↔ rrFitsW w rr := by rw [hA x y]; exact ⟨fun h => h.2, fun h => ⟨hbsCap, h⟩⟩
  refine ⟨fun c => goto (goto (gP c) (o + 151 + 1)) (o + 151 + 3),
    (hFull.congr_f (fun c _ => by by_cases hF : rrFitsW w rr <;> simp only [obind, pure_bind, hF, hA_iff, ↓reduceIte])).mono (fun _ h => h)
      (fun _ _ _ ⟨hpc', d1, ⟨hd1, hqP⟩, hc'⟩ => ?_) (by unfold rrGuardTime; dsimp only [bs, rr] at hbsCap ⊢; pm_omega)⟩
  subst hd1; subst hc'; obtain ⟨hq, _, _, hM, hFp, hHp, hC, hT, hQ⟩ := hqP
  exact ⟨by unfold rrGuardLen; pm_omega, rfl, hq, by simp only [goto_data, hM], by simp only [goto_data, hFp],
    by simp only [goto_data, hHp], by simp only [goto_data, hC], by simp only [goto_data, hT], by simp only [goto_data, hQ]⟩

end GuardAt

/-! ## 2.3. Stack-buffered native serializer `NSerS`, `noTblSer`, and `queryPrimOKN_stk` -/

section StackSer

theorem mem_eq_writeWords_self {m : ℕ → ℕ} {base : ℕ} {ws : List ℕ} (h : WordsAt m base ws) :
    m = writeWords m base ws := by
  funext a; unfold writeWords
  by_cases ha : base ≤ a ∧ a < base + ws.length
  · simp only [ha, and_self, ↓reduceIte]
    have hk : a - base < ws.length := by pm_omega
    have h1 := h (a - base) hk; rw [show base + (a - base) = a by pm_omega] at h1
    rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  · simp only [ha, ↓reduceIte]

private theorem keep8_r {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) {c d : RCfg} (h : Keep8 lenR c d) :
    d.data.regs rONE = c.data.regs rONE ∧ d.data.regs rZ = c.data.regs rZ ∧
    d.data.regs rWR = c.data.regs rWR ∧ d.data.regs rC = c.data.regs rC :=
  ⟨h _ fne fne fne fne fne fne fne (lne h13).symm, h _ fne fne fne fne fne fne fne (lne h13).symm,
   h _ fne fne fne fne fne fne fne (lne h13).symm, h _ fne fne fne fne fne fne fne (lne h13).symm⟩

private theorem wrPostS_r {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) {c c' : RCfg}
    (hr : ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ lenR → c'.data.regs i = c.data.regs i) :
    c'.data.regs rONE = c.data.regs rONE ∧ c'.data.regs rZ = c.data.regs rZ ∧
    c'.data.regs rWR = c.data.regs rWR ∧ c'.data.regs rC = c.data.regs rC ∧
    c'.data.regs rR = c.data.regs rR ∧ c'.data.regs regHp = c.data.regs regHp :=
  ⟨hr _ fne fne fne fne fne fne (lne h13).symm, hr _ fne fne fne fne fne fne (lne h13).symm,
   hr _ fne fne fne fne fne fne (lne h13).symm, hr _ fne fne fne fne fne fne (lne h13).symm,
   hr _ fne fne fne fne fne fne (lne h13).symm, hr _ fne fne fne fne fne fne (lne h13).symm⟩

theorem wrPostS_of_wrPost {w stk : ℕ} {lenR : Fin numRegs} {acc new : List Bool} {c c' : RCfg}
    (hp : WrPost w lenR acc new c c') : WrPostS w lenR stk acc new c c' :=
  Compile.CodecSchema.SerSound.wrPost_toWrPostS stk hp

theorem wrPostS_mono_stk {w stk stk' : ℕ} {lenR : Fin numRegs} {acc new : List Bool} {c c' : RCfg}
    (hs : stk ≤ stk') (hp : WrPostS w lenR stk acc new c c') : WrPostS w lenR stk' acc new c c' :=
  hp.mono_stk hs

theorem wrPostS_trans {w : ℕ} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) {stk₁ stk₂ stk : ℕ}
    (hs1 : stk₁ ≤ stk) (hs2 : stk₂ ≤ stk) (hw : 0 < w) {acc bs₁ bs₂ : List Bool} {c c₁ c₂ : RCfg}
    (hp₁ : WrPostS w lenR stk₁ acc bs₁ c c₁) (hp₂ : WrPostS w lenR stk₂ (acc ++ bs₁) bs₂ c₁ c₂) :
    WrPostS w lenR stk acc (bs₁ ++ bs₂) c c₂ :=
  Compile.CodecSchema.SerSound.wrPostS_trans h13 hw (hp₁.mono_stk hs1) (hp₂.mono_stk hs2)

theorem nserPreS_after_postS {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) {stk₁ stk₂ stk hb H R : ℕ} (hs1 : stk₁ ≤ stk) (hs2 : stk₂ ≤ stk)
    {t : Ty S} {v : t.denote} {π acc bs₁ : List Bool} {m₂ : ℕ} {c c₁ : RCfg}
    (hpre : WrPre w lenR acc (bs₁.length + m₂) c) (hR : c.data.regs rR = R)
    (hHC : H + stk ≤ c.data.regs rC) (hnav : NavIn c.data.mem H R π)
    (hrep : Repr w enc hb H c.data.mem t v (navFrom c.data.mem R π))
    (hp₁ : WrPostS w lenR stk₁ acc bs₁ c c₁) :
    NSerPreS w enc lenR stk₂ hb H R t v π (acc ++ bs₁) m₂ c₁ :=
  (Compile.CodecSchema.SerSound.nserPreS_after_postS h13 hpre hR hHC hnav hrep (hp₁.mono_stk hs1)).mono_stk hs2

theorem nserPreS_toNSerPre {S : Sig} {w stk hb H R m : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs} {t : Ty S} {v : t.denote}
    {π acc : List Bool} {c : RCfg} (h : NSerPreS w enc lenR stk hb H R t v π acc m c) :
    NSerPre w enc lenR hb H R t v π acc m c :=
  ⟨h.wrPre, h.root, by have := h.hpLeC; pm_omega, h.navIn, h.repr⟩

private theorem wordsFor_mono {w a b : ℕ} (h : a ≤ b) : wordsFor w a ≤ wordsFor w b := by
  unfold wordsFor; split; exact le_rfl; exact Nat.div_le_div_right (by pm_omega)

section DetBGSec
variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : ℕ} {M : RAMMacros} {p : RProg}

private def DetBG (tMode : Bool) (w : ℕ) (M : RAMMacros) (p : RProg) (o len : ℕ)
    (Pre : RCfg → Prop) (g : RCfg → RCfg) (Q : RCfg → RCfg → Prop) (t : ℕ) (B : RCfg → ℕ) : Prop :=
  if tMode then DetBT (spec := spec) w M p o len Pre g Q t B else DetB (spec := spec) w M p o len Pre g Q t

private theorem DetBG.ofDetBT {o len t : ℕ} {Pre : RCfg → Prop} {g : RCfg → RCfg}
    {Q : RCfg → RCfg → Prop} {B : RCfg → ℕ} (tMode : Bool) (h : DetBT (spec := spec) w M p o len Pre g Q t B) :
    DetBG (spec := spec) tMode w M p o len Pre g Q t B := by cases tMode; exact h.toDetB; exact h

private theorem DetBG.len_eq {tMode : Bool} {o len len' t : ℕ} {Pre : RCfg → Prop}
    {g : RCfg → RCfg} {Q : RCfg → RCfg → Prop} {B : RCfg → ℕ}
    (h : DetBG (spec := spec) tMode w M p o len Pre g Q t B) (hl : len = len') :
    DetBG (spec := spec) tMode w M p o len' Pre g Q t B := hl ▸ h

private theorem DetBG.mono {tMode : Bool} {o len t t' : ℕ} {Pre Pre' : RCfg → Prop}
    {g : RCfg → RCfg} {Q Q' : RCfg → RCfg → Prop} {B B' : RCfg → ℕ}
    (h : DetBG (spec := spec) tMode w M p o len Pre g Q t B) (hP : ∀ c, Pre' c → Pre c)
    (hQ : ∀ c c', Pre' c → Q c c' → Q' c c') (hB : tMode = true → ∀ c, c.pc = o → Pre' c → B c ≤ B' c) (ht : t ≤ t') :
    DetBG (spec := spec) tMode w M p o len Pre' g Q' t' B' := by
  cases tMode
  · exact h.mono' hP (fun c _ hc hq => hQ c (g c) hc hq) ht
  · exact DetBT.mono h hP (fun c _ hc hq => hQ c (g c) hc hq) (hB rfl) ht

private theorem detBG_straight {tMode : Bool} (is : RIs) (o : ℕ)
    {Pre : RCfg → Prop} {B : RCfg → ℕ} (hb : BlockAt p o is)
    (hs : ∀ c, Pre c → SafeAll w is c) (ht : tMode = true → ∀ c, Pre c → InstrsTouchedBelow (B c) is c) :
    DetBG (spec := spec) tMode w M p o is.length Pre (execs is) (fun _ _ => True) is.length B := by
  cases tMode
  · exact (det_straight (spec := spec) (w := w) (M := M) (p := p) is o hb).mono' hs (fun _ _ _ _ => trivial) le_rfl
  · exact detBT_straight (spec := spec) (w := w) (M := M) (p := p) is o hb hs (ht rfl)

private theorem detBG_seq {tMode : Bool} {o l1 l2 t1 t2 : ℕ} {Pre1 Pre2 : RCfg → Prop}
    {g1 g2 : RCfg → RCfg} {Q1 Q2 : RCfg → RCfg → Prop} {B1 B2 B : RCfg → ℕ}
    (h1 : DetBG (spec := spec) tMode w M p o l1 Pre1 g1 Q1 t1 B1)
    (h2 : DetBG (spec := spec) tMode w M p (o + l1) l2 Pre2 g2 Q2 t2 B2)
    (hlink : ∀ c, c.pc = o → Pre1 c → Q1 c (g1 c) → Pre2 (g1 c))
    (hB1 : tMode = true → ∀ c, c.pc = o → Pre1 c → B1 c ≤ B c)
    (hB2 : tMode = true → ∀ c, c.pc = o → Pre1 c → Q1 c (g1 c) → B2 (g1 c) ≤ B c) :
    DetBG (spec := spec) tMode w M p o (l1 + l2) Pre1 (fun c => g2 (g1 c))
      (fun c c' => Q1 c (g1 c) ∧ Q2 (g1 c) c') (t1 + t2) B := by
  cases tMode; exact det_seq h1 h2 hlink; exact detBT_seq h1 h2 hlink (hB1 rfl) (hB2 rfl)

private theorem detBG_param {α : Type} {tMode : Bool} {o len t : ℕ} (Pre : RCfg → Prop)
    (key : RCfg → α) (Pk : α → RCfg → Prop) (Q : RCfg → RCfg → Prop)
    (B : RCfg → ℕ) (hP : ∀ c, Pre c → Pk (key c) c)
    (hk : ∀ k, ∃ gk, DetBG (spec := spec) tMode w M p o len (Pk k) gk Q t B) :
    ∃ g, DetBG (spec := spec) tMode w M p o len Pre g Q t B := by
  cases tMode
  · exact det_param Pre key Pk Q hP fun k => let ⟨gk, hg⟩ := hk k; ⟨gk, hg.mono' (fun _ h => h) (fun _ _ _ hq _ => hq) le_rfl⟩
  · exact detBT_param Pre key Pk Q B hP fun k => let ⟨gk, hg⟩ := hk k; ⟨gk, DetBT.mono hg (fun _ h => h) (fun _ _ _ hq _ => hq) (fun _ _ _ => le_rfl) le_rfl⟩

end DetBGSec

section NSerSComb
variable {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}

theorem NSerST.detBT {stk : ℕ} {t : Ty S} {π : List Bool} {S0 : NSerS w enc lenR stk t π}
    (hT : NSerST S0) {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RProg)
    (o hb H R : ℕ) (v : t.denote) (acc : List Bool) (hc : BlockAt p o (S0.code o)) :
    ∃ g, DetBT (spec := spec) w M p o S0.len
      (NSerPreS w enc lenR stk hb H R t v π acc (S0.bits v).length) g
      (WrPostS w lenR stk acc (S0.bits v)) (S0.time v)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (S0.bits v).length)) :=
  let ⟨g, hg⟩ := S0.ok (spec := spec) M p o hb H R v acc hc
  ⟨g, DetBT.of_detB_blockTouched hg (hT M p o hb H R v acc hc)⟩

private theorem NSerS.okG {stk : ℕ} {t : Ty S} {π : List Bool} {S0 : NSerS w enc lenR stk t π}
    (tMode : Bool) (hT : tMode = true → NSerST S0) {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RProg) (o hb H R : ℕ) (v : t.denote) (acc : List Bool)
    (hc : BlockAt p o (S0.code o)) :
    ∃ g, DetBG (spec := spec) tMode w M p o S0.len
      (NSerPreS w enc lenR stk hb H R t v π acc (S0.bits v).length) g
      (WrPostS w lenR stk acc (S0.bits v)) (S0.time v)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (S0.bits v).length)) := by
  cases tMode; exact S0.ok (spec := spec) M p o hb H R v acc hc
  exact NSerST.detBT (hT rfl) (spec := spec) M p o hb H R v acc hc

@[expose] def NSerS.ofNSerI {t : Ty S} {π : List Bool} (A : NSerI w enc lenR t π) :
    NSerS w enc lenR 0 t π where
  code := A.code; len := A.len; code_length := A.code_length; qfree := A.qfree
  bits := A.bits; time := A.time; bits_le_time := A.bits_le_time
  ok {_ι spec _ _} M p o hb H R v acc hc :=
    let ⟨g, hg⟩ := A.ok (spec := spec) M p o hb H R v acc hc
    ⟨g, hg.mono' (fun _ h => nserPreS_toNSerPre h) (fun _ _ _ hq => wrPostS_of_wrPost hq) le_rfl⟩

theorem NSerS.ofNSerI_t {t : Ty S} {π : List Bool} {A : NSerI w enc lenR t π} (hA : NSerIT A) :
    NSerST (NSerS.ofNSerI A) :=
  fun M p o hb H R v acc hc => (hA M p o hb H R v acc hc).mono (fun _ _ h => nserPreS_toNSerPre h) (fun _ _ _ => le_rfl)

private theorem nsersPrefixed_okG {stk : ℕ} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) {A : NSerS w enc lenR stk t π} (tMode : Bool) (hA : tMode = true → NSerST A)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RProg)
    (o hb H R : ℕ) (v : t.denote) (acc : List Bool)
    (hc : BlockAt p o (wrConstSeq lenR pre o ++ A.code (o + 12 * pre.length))) :
    ∃ g, DetBG (spec := spec) tMode w M p o (12 * pre.length + A.len)
      (NSerPreS w enc lenR stk hb H R t v π acc (pre ++ A.bits v).length) g
      (WrPostS w lenR stk acc (pre ++ A.bits v)) (16 * pre.length + A.time v)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (pre ++ A.bits v).length)) := by
  obtain ⟨hb1, hb2⟩ := blockAt_app hc (wrConstSeq_length lenR pre o)
  obtain ⟨_, h1BT⟩ := wrConstSeq_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 pre acc o hb1
  obtain ⟨_, h2⟩ := A.okG tMode hA (spec := spec) M p (o + 12 * pre.length) hb H R v (acc ++ pre) hb2
  have h1' := (DetBG.ofDetBT tMode h1BT).mono
    (Pre' := NSerPreS w enc lenR stk hb H R t v π acc (pre ++ A.bits v).length) (Q' := WrPostS w lenR 0 acc pre)
    (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (pre ++ A.bits v).length))
    (fun _ hc' => wrPre_mono hc'.wrPre (by simp only [List.length_append]; pm_omega)) (fun _ _ _ hq => wrPostS_of_wrPost hq)
    (fun _ _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp only [List.length_append]; pm_omega)) _) le_rfl
  exact ⟨_, (detBG_seq h1' h2
    (fun _ _ hc' hq1 => nserPreS_after_postS h13 (Nat.zero_le stk) le_rfl (List.length_append ▸ hc'.wrPre) hc'.root hc'.hpLeC hc'.navIn hc'.repr hq1)
    (fun _ _ _ _ => le_rfl) (fun _ _ _ _ hq1 => by rw [(wrPostS_r h13 hq1.2.2.2).2.2.2.1]; exact Nat.add_le_add_left (wordsFor_mono (by simp only [List.length_append]; pm_omega)) _)).mono
    (fun _ h => h) (fun _ _ hc' ⟨hq1, hq2⟩ => wrPostS_trans h13 (Nat.zero_le stk) le_rfl hc'.wrPre.wpos hq1 hq2) (fun _ _ _ _ => le_rfl) le_rfl⟩

@[expose] def nsersPrefixed {stk : ℕ} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (A : NSerS w enc lenR stk t π) : NSerS w enc lenR stk t π where
  code o := wrConstSeq lenR pre o ++ A.code (o + 12 * pre.length); len := 12 * pre.length + A.len
  code_length o := by simp only [List.length_append, wrConstSeq_length, A.code_length]
  qfree o := (qfree_wrConstSeq lenR pre o).append (A.qfree _)
  bits v := pre ++ A.bits v; time v := 16 * pre.length + A.time v
  bits_le_time v := by have := A.bits_le_time v; simp only [List.length_append]; pm_omega
  ok M p o hb H R v acc hc := by exact nsersPrefixed_okG h13 pre false (fun h => Bool.noConfusion h) M p o hb H R v acc hc

theorem nsersPrefixed_t {stk : ℕ} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) {A : NSerS w enc lenR stk t π} (hA : NSerST A) : NSerST (nsersPrefixed h13 pre A) :=
  fun M p o hb H R v acc hc => (nsersPrefixed_okG h13 pre true (fun _ => hA) M p o hb H R v acc hc).choose_spec.toBlockTouched

private theorem nsersProd_okG {stkA stkB : ℕ} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerS w enc lenR stkA t (π ++ [false])} {B : NSerS w enc lenR stkB u (π ++ [true])}
    (tMode : Bool) (hA : tMode = true → NSerST A) (hB : tMode = true → NSerST B)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RProg)
    (o hb H R : ℕ) (v : (Ty.prod t u).denote) (acc : List Bool)
    (hc : BlockAt p o (A.code o ++ B.code (o + A.len))) :
    ∃ g, DetBG (spec := spec) tMode w M p o (A.len + B.len)
      (NSerPreS w enc lenR (max stkA stkB) hb H R (.prod t u) v π acc (A.bits v.1 ++ B.bits v.2).length) g
      (WrPostS w lenR (max stkA stkB) acc (A.bits v.1 ++ B.bits v.2)) (A.time v.1 + B.time v.2)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits v.1 ++ B.bits v.2).length)) := by
  obtain ⟨hb1, hb2⟩ := blockAt_app hc (A.code_length o)
  obtain ⟨_, h1⟩ := A.okG tMode hA (spec := spec) M p o hb H R v.1 acc hb1
  obtain ⟨_, h2⟩ := B.okG tMode hB (spec := spec) M p (o + A.len) hb H R v.2 (acc ++ A.bits v.1) hb2
  have h1' := h1.mono
    (Pre' := NSerPreS w enc lenR (max stkA stkB) hb H R (.prod t u) v π acc (A.bits v.1 ++ B.bits v.2).length)
    (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits v.1 ++ B.bits v.2).length))
    (fun _ hc' => ⟨wrPre_mono hc'.wrPre (by simp only [List.length_append]; pm_omega), hc'.root, by have := hc'.hpLeC; pm_omega,
      navIn_append _ _ _ _ false hc'.navIn (by have := hc'.repr.2.2.1; simp only [Bool.false_eq_true, ↓reduceIte]; pm_omega),
      by simpa only [navFrom_append, navFrom, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using hc'.repr.2.2.2.1⟩)
    (fun _ _ _ hq => hq) (fun _ _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp only [List.length_append]; pm_omega)) _) le_rfl
  exact ⟨_, (detBG_seq h1' h2
    (fun _ _ hc' hq1 => nserPreS_after_postS h13 (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      (List.length_append ▸ hc'.wrPre) hc'.root hc'.hpLeC
      (navIn_append _ _ _ _ true hc'.navIn (by have := hc'.repr.2.2.1; simp only [↓reduceIte]; pm_omega))
      (by simpa only [navFrom_append, navFrom, ↓reduceIte] using hc'.repr.2.2.2.2) hq1)
    (fun _ _ _ _ => le_rfl) (fun _ _ _ _ hq1 => by rw [(wrPostS_r h13 hq1.2.2.2).2.2.2.1]; exact Nat.add_le_add_left (wordsFor_mono (by simp only [List.length_append]; pm_omega)) _)).mono
    (fun _ h => h) (fun _ _ hc' ⟨hq1, hq2⟩ => wrPostS_trans h13 (Nat.le_max_left _ _) (Nat.le_max_right _ _) hc'.wrPre.wpos hq1 hq2) (fun _ _ _ _ => le_rfl) le_rfl⟩

@[expose] def nsersProd {stkA stkB : ℕ} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerS w enc lenR stkA t (π ++ [false])) (B : NSerS w enc lenR stkB u (π ++ [true])) :
    NSerS w enc lenR (max stkA stkB) (.prod t u) π where
  code o := A.code o ++ B.code (o + A.len); len := A.len + B.len
  code_length o := by simp only [List.length_append, A.code_length, B.code_length]
  qfree o := (A.qfree o).append (B.qfree _)
  bits v := A.bits v.1 ++ B.bits v.2; time v := A.time v.1 + B.time v.2
  bits_le_time v := by have := A.bits_le_time v.1; have := B.bits_le_time v.2; simp only [List.length_append]; pm_omega
  ok M p o hb H R v acc hc := by exact nsersProd_okG h13 false (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) M p o hb H R v acc hc

theorem nsersProd_t {stkA stkB : ℕ} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerS w enc lenR stkA t (π ++ [false])} {B : NSerS w enc lenR stkB u (π ++ [true])}
    (hA : NSerST A) (hB : NSerST B) : NSerST (nsersProd h13 A B) :=
  fun M p o hb H R v acc hc => (nsersProd_okG h13 true (fun _ => hA) (fun _ => hB) M p o hb H R v acc hc).choose_spec.toBlockTouched

end NSerSComb

/-! ### Generic `noTblSer` via `compileSerCode` -/

/-- Scratch-stack word budget of `noTblSer` on `t` (`0` on `tyFlat` types, `+ 3` per nested `.list`). -/
@[expose] def noTblStk {S : Sig} : Ty S → ℕ
  | .base _ | .unit | .bool | .nat | .tbl _ => 0
  | .opt t => noTblStk t
  | .prod t u | .sum t u => max (noTblStk t) (noTblStk u)
  | .list t => noTblStk t + 3

/-- Static instruction count of `noTblSer` on `t` at path `π` (independent of `w`). -/
@[expose] def noTblLen {S : Sig} : Ty S → List Bool → ℕ
  | .unit, _ | .tbl _, _ => 0
  | .bool, π => (navCode π).length + 12
  | .nat, π => (navCode π).length + 52
  | .base _, π => (navCode π).length + 28
  | .opt t, π => (navCode π).length + ((12 + noTblLen t (π ++ [false])) + 2 + 12)
  | .prod t u, π => noTblLen t (π ++ [false]) + noTblLen u (π ++ [true])
  | .sum t u, π => (navCode π).length + (1 + ((12 + noTblLen u (π ++ [true])) + 2 + (12 + noTblLen t (π ++ [true]))))
  | .list t, π => (navCode π).length + (6 + ((noTblLen t [] + 26 + 2) + (3 + 12)))

/-- Static additive step overhead of `noTblSer.time` at path `π`. -/
@[expose] def noTblConst {S : Sig} : Ty S → List Bool → ℕ
  | .unit, _ | .tbl _, _ => 0
  | .bool, π => (navCode π).length + 12
  | .nat, π => (navCode π).length + 41
  | .base _, π => (navCode π).length + 17
  | .opt t, π => (navCode π).length + 18 + noTblConst t (π ++ [false])
  | .prod t u, π => noTblConst t (π ++ [false]) + noTblConst u (π ++ [true])
  | .sum t u, π => (navCode π).length + 19 + max (noTblConst t (π ++ [true])) (noTblConst u (π ++ [true]))
  | .list _, π => (navCode π).length + 26

/-- Bit-linear slope of `noTblSer.time`, defined directly over `noTblConst`. -/
@[expose] def noTblBitSlope {S : Sig} : Ty S → ℕ
  | .unit | .bool | .nat | .base _ | .tbl _ => 48
  | .opt t => noTblBitSlope t
  | .prod t u | .sum t u => max (noTblBitSlope t) (noTblBitSlope u)
  | .list t => max (noTblBitSlope t) (noTblConst t [] + 32)

/-- Structural `WireSchema` embedding for any `t.NoTbl` (emits identical code to `noTblSer`). -/
@[expose] def noTblSchema {S : Sig} : (t : Ty S) → t.NoTbl → WireSchema S t
  | .base b, _ => .bytes b
  | .unit, _ => .unit
  | .bool, _ => .bool
  | .nat, _ => .nat
  | .opt t, h => .opt (noTblSchema t h)
  | .prod t u, h => .prod (noTblSchema t h.1) (noTblSchema u h.2)
  | .sum t u, h => .sum (noTblSchema t h.1) (noTblSchema u h.2)
  | .list t, h => .list (noTblSchema t h)
  | .tbl _, h => h.elim

private theorem noTblSchema_serStk {S : Sig} : ∀ (t : Ty S) (h : t.NoTbl), (noTblSchema t h).serStk = noTblStk t
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ => rfl
  | .opt t, h => noTblSchema_serStk t h
  | .prod t u, h | .sum t u, h => congrArg₂ max (noTblSchema_serStk t h.1) (noTblSchema_serStk u h.2)
  | .list t, h => congrArg (· + 3) (noTblSchema_serStk t h)
  | .tbl _, h => h.elim

private theorem noTblSchema_serLen {S : Sig} : ∀ (t : Ty S) (h : t.NoTbl) (π : List Bool), (noTblSchema t h).serLen π = noTblLen t π
  | .base _, _, _ | .unit, _, _ | .bool, _, _ | .nat, _, _ => rfl
  | .opt t, h, π | .list t, h, π => by simp only [noTblSchema, WireSchema.serLen, noTblLen, noTblSchema_serLen t h]
  | .prod t u, h, π | .sum t u, h, π => by simp only [noTblSchema, WireSchema.serLen, noTblLen, noTblSchema_serLen t h.1, noTblSchema_serLen u h.2]
  | .tbl _, h, _ => h.elim

private theorem noTblSchema_serMaxK {S : Sig} : ∀ (t : Ty S) (h : t.NoTbl), (noTblSchema t h).serMaxK ≤ noTblStk t
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ => le_rfl
  | .opt t, h => noTblSchema_serMaxK t h
  | .prod t u, h | .sum t u, h => max_le_max (noTblSchema_serMaxK t h.1) (noTblSchema_serMaxK u h.2)
  | .list t, h => by simp only [noTblSchema, WireSchema.serMaxK, noTblStk, noTblSchema_serStk t h]; exact max_le le_rfl (le_trans (noTblSchema_serMaxK t h) (by pm_omega))
  | .tbl _, h => h.elim

private theorem noTblSchema_serConst {S : Sig} : ∀ (t : Ty S) (h : t.NoTbl) (π : List Bool), (noTblSchema t h).serConst π = noTblConst t π
  | .base _, _, _ | .unit, _, _ | .bool, _, _ | .nat, _, _ | .list _, _, _ => rfl
  | .opt t, h, π => by simp only [noTblSchema, WireSchema.serConst, noTblConst, noTblSchema_serConst t h]
  | .prod t u, h, π | .sum t u, h, π => by simp only [noTblSchema, WireSchema.serConst, noTblConst, noTblSchema_serConst t h.1, noTblSchema_serConst u h.2]
  | .tbl _, h, _ => h.elim

private theorem noTblBitSlope_pos {S : Sig} : ∀ t : Ty S, 1 ≤ noTblBitSlope t
  | .base _ | .unit | .bool | .nat | .tbl _ => nle
  | .opt t => noTblBitSlope_pos t
  | .prod t _ | .sum t _ | .list t => le_trans (noTblBitSlope_pos t) (Nat.le_max_left _ _)

private theorem noTblSchema_serSlope {S : Sig} : ∀ (t : Ty S) (h : t.NoTbl), (noTblSchema t h).serSlope ≤ noTblBitSlope t
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ => nle
  | .opt t, h => max_le (noTblBitSlope_pos t) (noTblSchema_serSlope t h)
  | .prod t u, h => max_le_max (noTblSchema_serSlope t h.1) (noTblSchema_serSlope u h.2)
  | .sum t u, h => max_le (le_trans (noTblBitSlope_pos t) (Nat.le_max_left _ _)) (max_le_max (noTblSchema_serSlope t h.1) (noTblSchema_serSlope u h.2))
  | .list t, h => by simp only [noTblSchema, WireSchema.serSlope, noTblBitSlope, noTblSchema_serConst t h]; exact max_le_max (noTblSchema_serSlope t h) le_rfl
  | .tbl _, h => h.elim

private theorem noTblSchema_encode {S : Sig} [SigCodec S] :
    ∀ (t : Ty S) (h : t.NoTbl) (v : t.denote), (noTblSchema t h).encode sEnc v = (t.bitCodec h).encode v
  | .base _, _, _ | .unit, _, _ | .bool, _, _ | .nat, _, _ | .opt _, _, none => rfl
  | .opt t, h, some a => congrArg (true :: ·) (noTblSchema_encode t h a)
  | .prod t u, h, v => congrArg₂ (· ++ ·) (noTblSchema_encode t h.1 v.1) (noTblSchema_encode u h.2 v.2)
  | .sum t _, h, .inl a => congrArg (false :: ·) (noTblSchema_encode t h.1 a)
  | .sum _ u, h, .inr b => congrArg (true :: ·) (noTblSchema_encode u h.2 b)
  | .list t, h, l => by
      induction l with | nil => rfl | cons a l ih =>
        change true :: ((noTblSchema t h).encode sEnc a ++ (noTblSchema (.list t) h).encode sEnc l) = _
        rw [noTblSchema_encode t h a, ih]; rfl
  | .tbl _, h, _ => h.elim

private theorem wrConst_detBT_S {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : ℕ} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    {M : RAMMacros} {p : RProg} (b : Bool) (acc : List Bool) (o : ℕ) (hb : BlockAt p o (wrConst lenR b o)) :
    ∃ g, DetBT (spec := spec) w M p o 12 (WrPre w lenR acc 1) g
      (WrPost w lenR acc [b]) 16 (fun c => c.data.regs rC + wordsFor w (acc.length + 1)) :=
  let ⟨g, hg⟩ := wrConst_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 b o hb
  ⟨g, hg.mono (fun _ h => ⟨acc, h⟩) (fun _ _ h hq => hq acc h) (fun _ _ h => by rw [h.len]) le_rfl⟩

private theorem serPrefix_detBT_S {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {S : Sig} {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    {M : RAMMacros} {p : RProg} {tA tB : Ty S} {stk stkB hb H R o l2 t2 : ℕ}
    {vA : tA.denote} {vB : tB.denote} {πA πB acc outB : List Bool} {b : Bool}
    {g2 : RCfg → RCfg} (hstk : stkB ≤ stk) (hb1 : BlockAt p o (wrConst lenR b o))
    (h2 : DetBT (spec := spec) w M p (o + 12) l2
      (NSerPreS w enc lenR stkB hb H R tB vB πB (acc ++ [b]) outB.length) g2
      (WrPostS w lenR stkB (acc ++ [b]) outB) t2
      (fun c => c.data.regs rC + wordsFor w ((acc ++ [b]).length + outB.length)))
    (hstep : ∀ c, NSerPreS w enc lenR stk hb H R tA vA πA acc ([b] ++ outB).length c →
      NavIn c.data.mem H R πB ∧ Repr w enc hb H c.data.mem tB vB (navFrom c.data.mem R πB)) :
    ∃ g, DetBT (spec := spec) w M p o (12 + l2)
      (NSerPreS w enc lenR stk hb H R tA vA πA acc ([b] ++ outB).length) g
      (WrPostS w lenR stk acc ([b] ++ outB)) (16 + t2)
      (fun c => c.data.regs rC + wordsFor w (acc.length + ([b] ++ outB).length)) := by
  obtain ⟨_, h1⟩ := wrConst_detBT_S (spec := spec) (w := w) (M := M) (p := p) h13 b acc o hb1
  have h1' := h1.mono (Pre' := NSerPreS w enc lenR stk hb H R tA vA πA acc ([b] ++ outB).length)
    (Q' := WrPostS w lenR 0 acc [b]) (B' := fun c => c.data.regs rC + wordsFor w (acc.length + ([b] ++ outB).length))
    (fun _ hc' => wrPre_mono hc'.wrPre (by simp only [List.length_append, List.length_singleton]; pm_omega)) (fun _ _ _ hq => wrPostS_of_wrPost hq)
    (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp only [List.length_append, List.length_singleton]; pm_omega)) _) le_rfl
  exact ⟨_, (detBT_seq h1' h2 (fun c _ hc' hq1 => let ⟨hnavB, hrepB⟩ := hstep c hc'
      nserPreS_after_postS h13 (Nat.zero_le stk) hstk (List.length_append ▸ hc'.wrPre) hc'.root hc'.hpLeC hnavB hrepB hq1)
    (fun _ _ _ => le_rfl) (fun _ _ _ hq1 => by
      rw [(wrPostS_r h13 hq1.2.2.2).2.2.2.1]; simp only [List.length_append, Nat.add_assoc]; exact le_rfl)).mono
    (fun _ h => h) (fun _ _ hc' ⟨hq1, hq2⟩ => wrPostS_trans h13 (Nat.zero_le stk) hstk hc'.wrPre.wpos hq1 hq2) (fun _ _ _ => le_rfl) le_rfl⟩

private def serEncPre {α : Type} (f : α → List Bool) (xs : List α) : List Bool := (xs.map fun a => true :: f a).flatten

private theorem serEncPre_take_succ {α : Type} (f : α → List Bool) (l : List α) (j : ℕ) (hj : j < l.length) :
    serEncPre f (l.take (j + 1)) = serEncPre f (l.take j) ++ (true :: f l[j]) := by
  unfold serEncPre
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.map_append, List.flatten_append]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]

private theorem serEncPre_full {α : Type} (f : α → List Bool) (l : List α) :
    serEncPre f l ++ [false] = encList f l := by
  induction l with | nil => rfl | cons a tl ih => simp only [serEncPre, List.map_cons, List.flatten_cons, encList, List.cons_append, List.append_assoc] at ih ⊢; rw [ih]

private theorem serEncPre_step_le {α : Type} (f : α → List Bool) (l : List α) (j : ℕ) (hj : j < l.length) :
    (serEncPre f (l.take j)).length + 1 + (f l[j]).length + 1 ≤ (encList f l).length := by
  have h1 := serEncPre_take_succ f l j hj; have h2 := congrArg List.length (serEncPre_full f l)
  have happ : ∀ xs ys : List α, serEncPre f (xs ++ ys) = serEncPre f xs ++ serEncPre f ys := fun xs ys => by
    simp only [serEncPre, List.map_append, List.flatten_append]
  conv_lhs at h2 => rw [← List.take_append_drop (j + 1) l, happ]
  rw [h1] at h2; simp only [List.length_append, List.length_cons, List.length_singleton] at h2; pm_omega

private def serListT {α : Type} (tA : α → ℕ) (l : List α) (k : ℕ) : ℕ :=
  7 + (16 + ((l.reverse[k]?.map tA).getD 0 + 7))

private theorem loopT_serListT {α : Type} (tA : α → ℕ) (l : List α) :
    loopT (serListT tA l) l.length = (l.map fun a => tA a + 32).sum + 1 := by
  unfold loopT serListT; congr 1
  rw [← List.sum_reverse (l.map _), ← List.map_reverse]; congr 1
  apply List.ext_getElem (by simp only [List.length_map, List.length_range, List.length_reverse])
  intro i h1 _; simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, List.getElem?_eq_getElem (by rw [List.length_reverse]; exact h1),
    Option.map_some, Option.getD_some]; pm_omega

private theorem serListPre_all {w B : ℕ} (stkA : ℕ) (c : RCfg) (h1 : c.data.regs rONE = 1)
    (hX1 : c.data.regs rX + 1 < c.data.regs rC - (stkA + 3)) (hs : Fits w (stkA + 3))
    (hC : Fits w (c.data.regs rC)) (hFX1 : Fits w (c.data.regs rX + 1))
    (hB1 : c.data.regs rC - (stkA + 3) < B) (hB2 : c.data.regs rX + 1 < B) :
    (SafeAll w (serListPre stkA) c ∧ InstrsTouchedBelow B (serListPre stkA) c ∧
      (execs (serListPre stkA) c).data.mem = Function.update c.data.mem (c.data.regs rC - (stkA + 3)) (c.data.regs rR) ∧
      (execs (serListPre stkA) c).data.regs rN = c.data.mem (c.data.regs rX) ∧
      (execs (serListPre stkA) c).data.regs rT = c.data.mem (c.data.regs rX + 1)) ∧
    ∀ i, i ∉ [rD, rN, rT] → (execs (serListPre stkA) c).data.regs i = c.data.regs i := by
  sym_run hsem [serListPre] (serListPre stkA); obtain ⟨hr, hm, hsf, ht⟩ := hsem c
  have hsub := fits_mono hC (Nat.sub_le _ (stkA + 3))
  have hne0 : c.data.regs rX ≠ c.data.regs rC - (stkA + 3) := by pm_omega
  have hne1 : c.data.regs rX + 1 ≠ c.data.regs rC - (stkA + 3) := by pm_omega
  have hB0 : c.data.regs rX < B := by pm_omega
  refine ⟨⟨hsf w ?_, ht B ?_, hm, ?_, ?_⟩, execs_onlyWrites [rD, rN, rT] _ c rfl⟩
  · sym_ev [h1]; exact ⟨hFX1, hsub, hs, trivial⟩
  · sym_ev [h1]; exact ⟨hB2, hB0, hB1, trivial⟩
  · rw [congrFun hr rN]; sym_ev [Function.update_of_ne hne0]
  · rw [congrFun hr rT]; sym_ev [h1, Function.update_of_ne hne1]

private theorem serListB1_all {w B : ℕ} (stkA : ℕ) (c : RCfg) (h1 : c.data.regs rONE = 1)
    (hC : stkA + 3 ≤ c.data.regs rC) (hT : c.data.regs rT < c.data.regs rC - (stkA + 3))
    (hs : Fits w (stkA + 2)) (hFC : Fits w (c.data.regs rC)) (hFN : Fits w (c.data.regs rN))
    (hB1 : c.data.regs rC ≤ B) (hB2 : c.data.regs rT < B) :
    (SafeAll w (serListB1 stkA) c ∧ InstrsTouchedBelow B (serListB1 stkA) c ∧
      (execs (serListB1 stkA) c).data.mem = Function.update (Function.update c.data.mem (c.data.regs rC - (stkA + 2)) (c.data.regs rT))
        (c.data.regs rC - (stkA + 1)) (c.data.regs rN - 1) ∧
      (execs (serListB1 stkA) c).data.regs rR = c.data.mem (c.data.regs rT)) ∧
    ∀ i, i ∉ [rD, rN, rR] → (execs (serListB1 stkA) c).data.regs i = c.data.regs i := by
  sym_run hsem [serListB1] (serListB1 stkA); obtain ⟨hr, hm, hsf, ht⟩ := hsem c
  have hsub : c.data.regs rC - (stkA + 2) + 1 = c.data.regs rC - (stkA + 1) := by pm_omega
  have hne1 : c.data.regs rT ≠ c.data.regs rC - (stkA + 2) := by pm_omega
  have hne2 : c.data.regs rT ≠ c.data.regs rC - (stkA + 1) := by pm_omega
  have h1' := fits_mono hFC (by pm_omega : c.data.regs rC - (stkA + 2) ≤ c.data.regs rC)
  have h2' := fits_mono hFC (by pm_omega : c.data.regs rC - (stkA + 1) ≤ c.data.regs rC)
  have h3' := fits_mono hFN (Nat.sub_le _ 1)
  have hB1a : c.data.regs rC - (stkA + 2) < B := by pm_omega
  have hB1b : c.data.regs rC - (stkA + 1) < B := by pm_omega
  refine ⟨⟨hsf w ?_, ht B ?_, ?_, ?_⟩, execs_onlyWrites [rD, rN, rR] _ c rfl⟩
  · sym_ev [h1, hsub]; exact ⟨h3', h2', h1', hs, trivial⟩
  · sym_ev [h1, hsub]; exact ⟨hB2, hB1b, hB1a, trivial⟩
  · rw [hm]; sym_ev [h1, hsub]
  · rw [congrFun hr rR]; sym_ev [h1, hsub, Function.update_of_ne hne2, Function.update_of_ne hne1]

private theorem serListB2_all {w B : ℕ} (stkA : ℕ) (c : RCfg) (h1 : c.data.regs rONE = 1)
    (hC : stkA + 3 ≤ c.data.regs rC) (hs : Fits w (stkA + 2)) (hFC : Fits w (c.data.regs rC))
    (hFT : Fits w (c.data.mem (c.data.regs rC - (stkA + 2)) + 1))
    (hB1 : c.data.regs rC ≤ B) (hB2 : c.data.mem (c.data.regs rC - (stkA + 2)) + 1 < B) :
    (SafeAll w (serListB2 stkA) c ∧ InstrsTouchedBelow B (serListB2 stkA) c ∧
      (execs (serListB2 stkA) c).data.mem = c.data.mem ∧
      (execs (serListB2 stkA) c).data.regs rT = c.data.mem (c.data.mem (c.data.regs rC - (stkA + 2)) + 1) ∧
      (execs (serListB2 stkA) c).data.regs rN = c.data.mem (c.data.regs rC - (stkA + 1))) ∧
    ∀ i, i ∉ [rD, rT, rN] → (execs (serListB2 stkA) c).data.regs i = c.data.regs i := by
  sym_run hsem [serListB2] (serListB2 stkA); obtain ⟨hr, hm, hsf, ht⟩ := hsem c
  have hsub : c.data.regs rC - (stkA + 2) + 1 = c.data.regs rC - (stkA + 1) := by pm_omega
  have h1' := fits_mono hFC (by pm_omega : c.data.regs rC - (stkA + 2) ≤ c.data.regs rC)
  have h2' := fits_mono hFC (by pm_omega : c.data.regs rC - (stkA + 1) ≤ c.data.regs rC)
  have hB1a : c.data.regs rC - (stkA + 2) < B := by pm_omega
  have hB1b : c.data.regs rC - (stkA + 1) < B := by pm_omega
  refine ⟨⟨hsf w ?_, ht B ?_, hm, ?_, ?_⟩, execs_onlyWrites [rD, rT, rN] _ c rfl⟩
  · sym_ev [h1, hsub]; exact ⟨hFT, h2', h1', hs, trivial⟩
  · sym_ev [h1, hsub]; exact ⟨hB2, hB1b, hB1a, trivial⟩
  · rw [congrFun hr rT]; sym_ev [h1]
  · rw [congrFun hr rN]; sym_ev [h1, hsub]

private theorem serListPostR_all {w B : ℕ} (stkA : ℕ) (c : RCfg)
    (hs : Fits w (stkA + 3)) (hFC : Fits w (c.data.regs rC)) (hB1 : c.data.regs rC - (stkA + 3) < B) :
    (SafeAll w (serListPostR stkA) c ∧ InstrsTouchedBelow B (serListPostR stkA) c ∧
      (execs (serListPostR stkA) c).data.mem = c.data.mem ∧
      (execs (serListPostR stkA) c).data.regs rR = c.data.mem (c.data.regs rC - (stkA + 3))) ∧
    ∀ i, i ∉ [rD, rR] → (execs (serListPostR stkA) c).data.regs i = c.data.regs i := by
  obtain ⟨-, -, -, hsem⟩ := symExecStraight_init_sound (is := serListPostR stkA) rfl
  obtain ⟨hr, hm, hsf, ht⟩ := hsem c
  have h1' := fits_mono hFC (Nat.sub_le _ (stkA + 3))
  exact ⟨⟨hsf w ⟨h1', hs, trivial⟩, ht B ⟨hB1, trivial⟩, hm, congrFun hr rR⟩, execs_onlyWrites [rD, rR] _ c rfl⟩

private theorem writeWords_step_eq {w : ℕ} {mem0 mem1 : ℕ → ℕ} {base a : ℕ} {bs1 bs2 : List Bool}
    (hle : (packBits w bs1).length ≤ (packBits w bs2).length) (h1 : mem1 a = writeWords mem0 base (packBits w bs1) a) :
    writeWords mem1 base (packBits w bs2) a = writeWords mem0 base (packBits w bs2) a := by
  simp only [writeWords]; split_ifs with h2
  · rfl
  · rw [h1]; simp only [writeWords]; split_ifs with h3; pm_omega; rfl

private theorem lne_nmem {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) {l : List (Fin numRegs)}
    (hl : l.all (fun y => Nat.blt y.val 13) = true) : lenR ∉ l := by
  intro hm; induction l with
  | nil => exact nomatch hm
  | cons y ys ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hl
      rcases List.mem_cons.1 hm with rfl | hm'
      · exact lne_of h13 hl.1 rfl
      · exact ih hl.2 hm'

private structure ListInv {α : Type} (w : ℕ) (lenR : Fin numRegs) (sA R rC0 x0 : ℕ)
    (eA : α → List Bool) (acc : List Bool) (l : List α) (c0 : RCfg) (k : ℕ) (c : RCfg) : Prop where
  hk : k ≤ l.length
  rN : c.data.regs rN = k
  rT : 0 < k → c.data.regs rT = cellPtr c0.data.mem (c0.data.mem (x0 + 1)) (l.length - k)
  savR : c.data.mem (rC0 - (sA + 3)) = R
  rL : c.data.regs lenR = (acc ++ serEncPre eA (l.take (l.length - k))).length
  mLo : ∀ a, a < rC0 - (sA + 3) → c.data.mem a = c0.data.mem a
  mHi : ∀ a, rC0 ≤ a → c.data.mem a = writeWords c0.data.mem rC0 (packBits w (acc ++ serEncPre eA (l.take (l.length - k)))) a
  reg : Keep8 lenR c0 c

private theorem ListInv.goto_pc {α : Type} {w sA R rC0 x0 k pc' : ℕ} {lenR : Fin numRegs}
    {eA : α → List Bool} {acc : List Bool} {l : List α} {c0 c : RCfg}
    (h : ListInv w lenR sA R rC0 x0 eA acc l c0 k c) : ListInv w lenR sA R rC0 x0 eA acc l c0 k (goto c pc') :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩

private structure ListB1Out {α : Type} (w : ℕ) (lenR : Fin numRegs) (sA R rC0 cur k : ℕ)
    (eA : α → List Bool) (acc : List Bool) (l : List α) (idx mElem : ℕ) (c0 c1 : RCfg) : Prop where
  wr : WrPre w lenR (acc ++ serEncPre eA (l.take idx)) (1 + mElem) c1
  rC : c1.data.regs rC = rC0
  rR : c1.data.regs rR = c0.data.mem cur
  savR : c1.data.mem (rC0 - (sA + 3)) = R
  savT : c1.data.mem (rC0 - (sA + 2)) = cur
  savN : c1.data.mem (rC0 - (sA + 1)) = k
  mLo : ∀ a, a < rC0 - (sA + 3) → c1.data.mem a = c0.data.mem a
  mHi : ∀ a, rC0 ≤ a → c1.data.mem a = writeWords c0.data.mem rC0 (packBits w (acc ++ serEncPre eA (l.take idx))) a
  reg : Keep8 lenR c0 c1

section NoTblDetBTSec
variable {S : Sig} [SigCodec S] {w : ℕ} {lenR : Fin numRegs}
  {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RProg}

private theorem noTbl_listBody_detBT (h13 : 13 ≤ lenR.val) {t : Ty S} (h : t.NoTbl)
    {oL hb H R x0 k : ℕ} {l : List t.denote} {acc : List Bool} {c0 : RCfg}
    (hWr0 : WrPre w lenR acc (encList ((noTblSchema t h).encode sEnc) l).length c0)
    (hCstk : H + ((noTblSchema t h).serStk + 3) ≤ c0.data.regs rC)
    (hcells0 : ∀ j (hj : j < l.length),
      let cur := cellPtr c0.data.mem (c0.data.mem (x0 + 1)) j
      hb ≤ cur ∧ cur + 2 ≤ H ∧ Repr w sEnc hb H c0.data.mem t l[j] (c0.data.mem cur))
    (hfitL : Fits w l.length)
    (hbBody : BlockAt p (oL + 1)
      (serListB1 (noTblSchema t h).serStk ++ (wrConst lenR true (oL + 1 + 7) ++
        (compileSerCode lenR (noTblSchema t h) [] (oL + 1 + 19) ++ serListB2 (noTblSchema t h).serStk))))
    (hIH : ∀ (R' : ℕ) (a : t.denote) (acc' : List Bool),
      BlockAt p (oL + 1 + 19) (compileSerCode lenR (noTblSchema t h) [] (oL + 1 + 19)) →
      ∃ g, DetBT (spec := spec) w M p (oL + 1 + 19) ((noTblSchema t h).serLen [])
        (NSerPreS w sEnc lenR (noTblSchema t h).serStk hb H R' t a [] acc' ((noTblSchema t h).encode sEnc a).length) g
        (WrPostS w lenR (noTblSchema t h).serStk acc' ((noTblSchema t h).encode sEnc a))
        ((noTblSchema t h).serTime sEnc [] a)
        (fun c => c.data.regs rC + wordsFor w (acc'.length + ((noTblSchema t h).encode sEnc a).length))) :
    let A := noTblSchema t h; let eA := A.encode sEnc; let sA := A.serStk; let lA := A.serLen []; let tA := A.serTime sEnc []
    let rC0 := c0.data.regs rC; let B₀ := rC0 + wordsFor w (acc.length + (encList eA l).length)
    ∃ gB, DetBT (spec := spec) w M p (oL + 1) (lA + 26)
      (ListInv w lenR sA R rC0 x0 eA acc l c0 (k + 1)) gB
      (fun _ c' => ListInv w lenR sA R rC0 x0 eA acc l c0 k c') (serListT tA l k) (fun _ => B₀) := by
  dsimp only
  set A := noTblSchema t h; let eA := A.encode sEnc; let sA := A.serStk; let lA := A.serLen []; let tA := A.serTime sEnc []
  let rC0 := c0.data.regs rC; let preJ := fun j => acc ++ serEncPre eA (l.take j)
  let B₀ := rC0 + wordsFor w (acc.length + (encList eA l).length)
  let Inv := ListInv w lenR sA R rC0 x0 eA acc l c0
  have hFC0 : Fits w rC0 := fits_mono hWr0.fit (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hstkFit : Fits w (sA + 3) := fits_mono hFC0 (le_trans (Nat.le_add_left _ _) hCstk)
  have hInvR : ∀ {j c}, Inv j c → c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧ c.data.regs rWR = w ∧ c.data.regs rC = rC0 := fun hc =>
    let ⟨h1, hZ, hW, hC⟩ := keep8_r h13 hc.reg; ⟨h1.trans hWr0.one, hZ.trans hWr0.zero, hW.trans hWr0.wr, hC⟩
  by_cases hk : k + 1 ≤ l.length
  swap; · exact ⟨id, (detBT_vac (oL + 1) (lA + 26) _ id (fun _ _ => False) _).mono (fun _ h => hk h.hk) (fun _ _ h _ => (hk h.hk).elim) (fun _ _ _ => le_rfl) le_rfl⟩
  set idx := l.length - (k + 1); have hidx : idx < l.length := by pm_omega
  have hrev : (l.reverse[k]?.map tA).getD 0 = tA l[idx] := by
    rw [List.getElem?_eq_getElem (by simp only [List.length_reverse]; pm_omega), List.getElem_reverse]
    simp only [Option.map_some, Option.getD_some]; congr 2; pm_omega
  obtain ⟨hB1, hBrest⟩ := blockAt_app hbBody (rfl : (serListB1 sA).length = 7)
  obtain ⟨hWrT, hBrest2⟩ := blockAt_app hBrest (wrConst_length lenR true _)
  obtain ⟨hAE, hB2⟩ := blockAt_app hBrest2 (compileSerCode_length lenR A [] _)
  obtain ⟨_, hcellHi, hcellRep⟩ := hcells0 idx hidx; set cur := cellPtr c0.data.mem (c0.data.mem (x0 + 1)) idx
  have hstepLe := serEncPre_step_le eA l idx hidx
  have hB1All : ∀ c, Inv (k + 1) c → _ := fun c hc => by
    obtain ⟨h1, _, _, hC⟩ := hInvR hc; have hTv : c.data.regs rT = cur := hc.rT (Nat.succ_pos k)
    exact serListB1_all (B := B₀) sA c h1 (by pm_omega) (by rw [hTv, hC]; pm_omega) (fits_mono hstkFit (by pm_omega))
      (hC ▸ hFC0) (fits_mono hfitL (by rw [hc.rN]; exact hk)) (by pm_omega) (by rw [hTv]; dsimp only [B₀]; pm_omega)
  have hB1D := detBT_str_c (spec := spec) (w := w) (M := M) (B₀ := B₀) (serListB1 sA) hB1 (Pre := Inv (k + 1))
    (fun c hc => (hB1All c hc).1.1) (fun c hc => (hB1All c hc).1.2.1)
  obtain ⟨gWr, hWrTD⟩ := wrConst_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 true (oL + 1 + 7) hWrT
  obtain ⟨gA, hAD⟩ := hIH (c0.data.mem cur) l[idx] (preJ idx ++ [true]) (by rwa [show oL + 1 + 19 = oL + 1 + 7 + 12 by pm_omega])
  let PreB2 : RCfg → Prop := fun c => c.data.regs rONE = 1 ∧ c.data.regs rC = rC0 ∧ c.data.mem (rC0 - (sA + 2)) = cur ∧ c.data.mem (rC0 - (sA + 1)) = k
  have hB2All : ∀ c, PreB2 c → _ := fun c ⟨h1, hC, hcur, _⟩ =>
    serListB2_all (B := B₀) sA c h1 (by pm_omega) (fits_mono hstkFit (by pm_omega)) (hC ▸ hFC0)
      (by rw [hC, hcur]; exact fits_mono hWr0.fit (by pm_omega)) (by pm_omega) (by rw [hC, hcur]; pm_omega)
  have hB2D := detBT_str_c (spec := spec) (w := w) (M := M) (B₀ := B₀) (serListB2 sA)
    (by rwa [show oL + 1 + 19 + lA = oL + 1 + 7 + 12 + lA by pm_omega] : BlockAt p (oL + 1 + 19 + lA) _)
    (Pre := PreB2) (fun c hc => (hB2All c hc).1.1) (fun c hc => (hB2All c hc).1.2.1)
  have hPreC : ∀ c, Inv (k + 1) c → ListB1Out w lenR sA R rC0 cur k eA acc l idx (eA l[idx]).length c0 (execs (serListB1 sA) c) := fun c hc => by
    obtain ⟨h1, hZ, hWr, hC⟩ := hInvR hc; obtain ⟨⟨_, _, hm1, hrR1⟩, hro1⟩ := hB1All c hc
    have hTv := hc.rT (Nat.succ_pos k); have hC1 := (hro1 rC nmem).trans hC; dsimp only [eA] at hstepLe
    exact ⟨⟨hWr0.wpos, (hro1 rONE nmem).trans h1, (hro1 rZ nmem).trans hZ, (hro1 rWR nmem).trans hWr,
      fun j hj' => by rw [hC1, hm1, hC, Function.update_of_ne (by pm_omega), Function.update_of_ne (by pm_omega), hc.mHi _ (Nat.le_add_right _ _)]; exact wordsAt_writeWords _ _ _ j hj',
      (hro1 lenR (lne_nmem h13 rfl)).trans hc.rL, by rw [hC1, List.length_append]; dsimp only [eA]; exact fits_mono hWr0.fit (by pm_omega)⟩,
      hC1, by rw [hrR1, hTv, hc.mLo cur (by pm_omega)], by rw [hm1, hC, Function.update_of_ne (by pm_omega), Function.update_of_ne (by pm_omega), hc.savR],
      by rw [hm1, hC, Function.update_of_ne (by pm_omega), Function.update_self, hTv], by rw [hm1, hC, Function.update_self, hc.rN]; rfl,
      fun a ha => by rw [hm1, hC, Function.update_of_ne (by pm_omega), Function.update_of_ne (by pm_omega), hc.mLo a ha],
      fun a ha => by rw [hm1, hC, Function.update_of_ne (by pm_omega), Function.update_of_ne (by pm_omega), hc.mHi a ha],
      fun i i1 i2 i3 i4 i5 i6 i7 i8 => (hro1 i (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨i4, i5, i7⟩)).trans (hc.reg i i1 i2 i3 i4 i5 i6 i7 i8)⟩
  have h12 := detBT_seq hB1D hWrTD (fun c _ hc _ => ⟨_, wrPre_mono (hPreC c hc).wr (Nat.le_add_right _ _)⟩) (fun _ _ _ => le_rfl)
    (fun c _ hc _ => by have hp := hPreC c hc; rw [hp.rC, hp.wr.len, List.length_append]; exact Nat.add_le_add_left (wordsFor_mono (by pm_omega)) _)
  have h123 := detBT_seq h12 (show DetBT (spec := spec) w M p (oL + 1 + (7 + 12)) _ _ _ _ _ _ from by rw [show oL + 1 + (7 + 12) = oL + 1 + 19 by pm_omega]; exact hAD)
    (fun c _ hc ⟨_, hqT⟩ => by
      have hp := hPreC c hc; have hwp := hqT _ (wrPre_mono hp.wr (Nat.le_add_right _ _)); obtain ⟨_, _, _, hC2, hR2, _⟩ := wrPostS_r h13 hwp.2.2
      exact ⟨wrPre_after_postS h13 (stk := 0) (by simpa only [List.length_singleton] using hp.wr) (wrPost_toWrPostS 0 hwp), hR2.trans hp.rR,
        by rw [hC2, hp.rC]; exact le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) hCstk, trivial,
        Repr_stable (w := w) (enc := sEnc) (fun a _ ha => by rw [hwp.2.1, writeWords_below _ _ _ (by rw [hp.rC]; pm_omega), hp.mLo a (by pm_omega)]) _ l[idx] (c0.data.mem cur) hcellRep⟩)
    (fun _ _ _ => le_rfl) (fun c _ hc ⟨_, hqT⟩ => by
      have hp := hPreC c hc; have hwp := hqT _ (wrPre_mono hp.wr (Nat.le_add_right _ _)); rw [(wrPostS_r h13 hwp.2.2).2.2.2.1, hp.rC]
      dsimp only [B₀, preJ, eA, A] at hstepLe ⊢; simp only [List.length_append, List.length_singleton]
      exact Nat.add_le_add_left (wordsFor_mono (by pm_omega)) _)
  have hPreB2 : ∀ c (_ : Inv (k + 1) c), let c1 := execs (serListB1 sA) c
      (∀ a', WrPre w lenR a' 1 c1 → WrPost w lenR a' [true] c1 (gWr c1)) →
      WrPostS w lenR sA (preJ idx ++ [true]) (eA l[idx]) (gWr c1) (gA (gWr c1)) →
      PreB2 (gA (gWr c1)) ∧ (∀ a, a < rC0 - sA → (gA (gWr c1)).data.mem a = c1.data.mem a) := fun c hc hqT hqA => by
    have hp := hPreC c hc; have hwp := hqT _ (wrPre_mono hp.wr (Nat.le_add_right _ _))
    obtain ⟨h1_2, _, _, hC2, _, _⟩ := wrPostS_r h13 hwp.2.2; obtain ⟨h1_3, _, _, hC3, _, _⟩ := wrPostS_r h13 hqA.2.2.2
    have hMem3 : ∀ a, a < rC0 - sA → (gA _).data.mem a = (execs (serListB1 sA) c).data.mem a :=
      fun a ha => by rw [hqA.2.1 a (by rw [hC2, hp.rC]; exact ha), hwp.2.1, writeWords_below _ _ _ (by rw [hp.rC]; pm_omega)]
    exact ⟨⟨h1_3.trans (h1_2.trans hp.wr.one), hC3.trans (hC2.trans hp.rC), (hMem3 _ (by pm_omega)).trans hp.savT, (hMem3 _ (by pm_omega)).trans hp.savN⟩, hMem3⟩
  have hAllB := (detBT_seq_c h123 (show DetBT (spec := spec) w M p (oL + 1 + (7 + 12 + lA)) _ _ _ _ _ _ from by rw [show oL + 1 + (7 + 12 + lA) = oL + 1 + 19 + lA by pm_omega]; exact hB2D)
    (fun c _ hc ⟨⟨_, hqT⟩, hqA⟩ => (hPreB2 c hc hqT hqA).1)).len_eq (len' := lA + 26)
    (by dsimp only [lA, A]; simp only [serListB1, serListB2, List.length_cons, List.length_nil]; pm_omega)
  refine ⟨_, detBT_mono_qt hAllB (fun c _ hc ⟨⟨⟨_, hqT⟩, hqA⟩, _⟩ => ?_)
    (by dsimp only [tA, A] at hrev; simp only [serListT, serListB1, serListB2, List.length_cons, List.length_nil, hrev, Option.map_some, Option.getD_some]; dsimp only [tA, A]; pm_omega)⟩
  have hp := hPreC c hc; have hwp := hqT _ (wrPre_mono hp.wr (Nat.le_add_right _ _))
  obtain ⟨hPB2, hMem3⟩ := hPreB2 c hc hqT hqA; obtain ⟨⟨_, _, hm4, hrT4, hrN4⟩, hro4⟩ := hB2All _ hPB2
  have hC2' := (wrPostS_r h13 hwp.2.2).2.2.2.1.trans hp.rC; have htake : l.length - k = idx + 1 := by pm_omega
  have hencEq : preJ idx ++ [true] ++ eA l[idx] = preJ (l.length - k) := by
    dsimp only [preJ]; rw [htake, serEncPre_take_succ eA l idx hidx]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine ⟨Nat.le_of_succ_le hk, by rw [hrN4, hPB2.2.1, hPB2.2.2.2], fun _ => by rw [hrT4, hPB2.2.1, hPB2.2.2.1, hMem3 (cur + 1) (by pm_omega), hp.mLo _ (by pm_omega), htake, cellPtr_succ],
    by rw [hm4, hMem3 _ (by pm_omega), hp.savR], by rw [hro4 lenR (lne_nmem h13 rfl), hqA.1, hencEq],
    fun a ha => by rw [hm4, hMem3 a (by pm_omega), hp.mLo a ha], fun a ha => by
      rw [hm4, hqA.2.2.1 a (by rw [hC2']; exact ha), hC2', hencEq]
      exact writeWords_step_eq (bs1 := preJ idx ++ [true]) (Native.BitsWr.packBits_length_mono hWr0.wpos (hencEq ▸ len_le_app (preJ idx ++ [true]) _))
        (by rw [hwp.2.1, hp.rC]; exact writeWords_step_eq (bs1 := preJ idx) (Native.BitsWr.packBits_length_mono hWr0.wpos (len_le_app (preJ idx) _)) (hp.mHi a ha)),
    fun i i1 i2 i3 i4 i5 i6 i7 i8 => by rw [hro4 i (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨i4, i2, i5⟩), hqA.2.2.2 i i1 i2 i3 i4 i5 i6 i8, hwp.2.2 i i1 i2 i3 i4 i5 i6 i8, hp.reg i i1 i2 i3 i4 i5 i6 i7 i8]⟩

private theorem noTbl_list_detBT (h13 : 13 ≤ lenR.val) {t : Ty S} (h : t.NoTbl)
    (π : List Bool) (o hb H R : ℕ) (l : List t.denote) (acc : List Bool)
    (hc : BlockAt p o (compileSerCode lenR (noTblSchema (.list t) h) π o))
    (hIH : ∀ (o' R' : ℕ) (a : t.denote) (acc' : List Bool),
      BlockAt p o' (compileSerCode lenR (noTblSchema t h) [] o') →
      ∃ g, DetBT (spec := spec) w M p o' ((noTblSchema t h).serLen [])
        (NSerPreS w sEnc lenR (noTblSchema t h).serStk hb H R' t a [] acc' ((noTblSchema t h).encode sEnc a).length) g
        (WrPostS w lenR (noTblSchema t h).serStk acc' ((noTblSchema t h).encode sEnc a))
        ((noTblSchema t h).serTime sEnc [] a)
        (fun c => c.data.regs rC + wordsFor w (acc'.length + ((noTblSchema t h).encode sEnc a).length))) :
    ∃ g, DetBT (spec := spec) w M p o ((noTblSchema (.list t) h).serLen π)
      (NSerPreS w sEnc lenR (noTblSchema (.list t) h).serStk hb H R (.list t) l π acc ((noTblSchema (.list t) h).encode sEnc l).length) g
      (WrPostS w lenR (noTblSchema (.list t) h).serStk acc ((noTblSchema (.list t) h).encode sEnc l))
      ((noTblSchema (.list t) h).serTime sEnc π l)
      (fun c => c.data.regs rC + wordsFor w (acc.length + ((noTblSchema (.list t) h).encode sEnc l).length)) := by
  set A := noTblSchema t h; let eA := A.encode sEnc; let sA := A.serStk; let lA := A.serLen []; let tA := A.serTime sEnc []
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
  set o1 := o + (navCode π).length; set oL := o1 + 6; set oP := oL + (lA + 26 + 2)
  obtain ⟨hPreB, hrest2⟩ := blockAt_app hrest (rfl : (serListPre sA).length = 6)
  rw [show o1 + (serListPre sA).length = oL from rfl] at hrest2
  have hBLen : (serListB1 sA ++ (wrConst lenR true (oL + 1 + 7) ++ (compileSerCode lenR A [] (oL + 1 + 19) ++ serListB2 sA))).length = lA + 26 := by
    simp only [List.length_append, wrConst_length, compileSerCode_length, serListB1, serListB2, List.length_cons, List.length_nil, lA]; pm_omega
  obtain ⟨hLoopB, hPostB⟩ := blockAt_app hrest2 (n := lA + 26 + 2) (by rw [Native.Code.loopC_length, hBLen])
  obtain ⟨hbr, hj, hBodyB⟩ := loopC_parts hLoopB; rw [hBLen] at hbr hj
  obtain ⟨hPRB, hFB⟩ := blockAt_app hPostB (rfl : (serListPostR sA).length = 3)
  have hCore : ∃ g, DetBT (spec := spec) w M p o1 (6 + ((lA + 26 + 2) + (3 + 12)))
      (fun c => NSerPreS w sEnc lenR (sA + 3) hb H R (.list t) l π acc (encList eA l).length c ∧ c.data.regs rX = navFrom c.data.mem R π) g
      (WrPostS w lenR (sA + 3) acc (encList eA l)) (26 + (l.map fun a => tA a + 32).sum)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (encList eA l).length)) := by
    refine detBT_point _ _ _ (fun c0 _ ⟨hc0, hX0⟩ => ?_)
    let rC0 := c0.data.regs rC; let preJ := fun k => acc ++ serEncPre eA (l.take k)
    set B₀ := rC0 + wordsFor w (acc.length + (encList eA l).length); set x0 := navFrom c0.data.mem R π
    obtain ⟨_, _, hx0Hi, hlen0, hfitL, hcells0⟩ := hc0.repr; have hCstk : H + (sA + 3) ≤ rC0 := hc0.hpLeC
    have hFC0 : Fits w rC0 := fits_mono hc0.wrPre.fit (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have hstkFit : Fits w (sA + 3) := fits_mono hFC0 (le_trans (Nat.le_add_left _ _) hCstk)
    have hPreAll := serListPre_all (B := B₀) sA c0 hc0.wrPre.one (by rw [hX0]; pm_omega) hstkFit hFC0 (fits_mono hc0.wrPre.fit (by rw [hX0]; pm_omega)) (by pm_omega) (by rw [hX0]; pm_omega)
    have hPreD := detBT_str_eq (spec := spec) (w := w) (M := M) (B₀ := B₀) (serListPre sA) hPreB hPreAll.1.1 hPreAll.1.2.1
    let Inv := ListInv w lenR sA R rC0 x0 eA acc l c0
    have hInvR : ∀ {k c}, Inv k c → c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧ c.data.regs rWR = w ∧ c.data.regs rC = rC0 := fun hc =>
      let ⟨h1, hZ, hW, hC⟩ := keep8_r h13 hc.reg; ⟨h1.trans hc0.wrPre.one, hZ.trans hc0.wrPre.zero, hW.trans hc0.wrPre.wr, hC⟩
    have hB : ∀ k, ∃ gB, DetBT (spec := spec) w M p (oL + 1) (lA + 26) (Inv (k + 1)) gB (fun _ c' => Inv k c') (serListT tA l k) (fun _ => B₀) := fun k =>
      noTbl_listBody_detBT (spec := spec) (M := M) (p := p) h13 h (oL := oL) (hb := hb) (H := H) (R := R) (x0 := x0) (k := k)
        (c0 := c0) hc0.wrPre hc0.hpLeC hcells0 hfitL hBodyB (fun R' a acc' hblk => hIH _ R' a acc' hblk)
    obtain ⟨gLoop, hLoopD⟩ := Compile.CodecSchema.Leaves.detBT_loopK (spec := spec) (w := w) (M := M) (p := p)
      (serListT tA l) (.eq rN rZ) Inv (fun c => c.data.regs rN) hbr hj (fun _ _ _ h => h.goto_pc)
      (fun _ _ hc => by simp only [condHolds, hc.rN, (hInvR hc).2.1, decide_eq_true_eq])
      (fun _ _ _ hc => by simp only [condHolds, hc.rN, (hInvR hc).2.1, decide_eq_false_iff_not]; exact Nat.succ_ne_zero _) (fun _ _ h => h.rN) hB l.length
    have hPostRAll : ∀ c, Inv 0 c → _ := fun c hc => serListPostR_all (B := B₀) sA c hstkFit ((hInvR hc).2.2.2 ▸ hFC0) (by rw [(hInvR hc).2.2.2]; pm_omega)
    have hPostRD := detBT_str_c (spec := spec) (w := w) (M := M) (B₀ := B₀) (serListPostR sA) hPRB (Pre := Inv 0) (fun c hc => (hPostRAll c hc).1.1) (fun c hc => (hPostRAll c hc).1.2.1)
    obtain ⟨_, hFD⟩ := wrConst_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 false (oP + 3) hFB
    have hfull := congrArg List.length (serEncPre_full eA l); simp only [List.length_append, List.length_singleton] at hfull
    have hPreF : ∀ c, Inv 0 c → WrPre w lenR (acc ++ serEncPre eA l) 1 (execs (serListPostR sA) c) := fun c hc => by
      obtain ⟨h1, hZ, hWr, hC⟩ := hInvR hc; obtain ⟨⟨_, _, hm, _⟩, hro⟩ := hPostRAll c hc; have hCF := (hro rC nmem).trans hC
      exact ⟨hc0.wrPre.wpos, (hro rONE nmem).trans h1, (hro rZ nmem).trans hZ, (hro rWR nmem).trans hWr,
        fun j hj' => by rw [hCF, hm, hc.mHi _ (Nat.le_add_right _ _)]; simpa only [preJ, Nat.sub_zero, List.take_length] using wordsAt_writeWords c0.data.mem rC0 (packBits w (acc ++ serEncPre eA l)) j hj',
        by rw [hro lenR (lne_nmem h13 rfl), hc.rL]; simp only [preJ, Nat.sub_zero, List.take_length], by rw [hCF, List.length_append]; exact fits_mono hc0.wrPre.fit (by pm_omega)⟩
    have hPost12 := detBT_seq hPostRD hFD (fun c _ hc _ => ⟨_, hPreF c hc⟩) (fun _ _ _ => le_rfl)
      (fun c _ hc _ => by obtain ⟨_, hro⟩ := hPostRAll c hc; rw [(hro rC nmem).trans (hInvR hc).2.2.2, hro lenR (lne_nmem h13 rfl), hc.rL]; simp only [preJ, Nat.sub_zero, List.take_length, List.length_append]; exact Nat.add_le_add_left (wordsFor_mono (by pm_omega)) _)
    have hAll := detBT_seq_c hPreD (detBT_seq_c hLoopD hPost12 (fun _ _ _ h => h))
      (fun c _ hc _ => by
        subst hc; obtain ⟨⟨_, _, hm1, hrN1, hrT1⟩, hro1⟩ := hPreAll
        exact ⟨le_rfl, by rw [hrN1, hX0, hlen0], fun _ => by rw [hrT1, hX0, Nat.sub_self]; rfl, by rw [hm1, Function.update_self, hc0.root],
          by rw [hro1 lenR (lne_nmem h13 rfl), hc0.wrPre.len]; simp only [preJ, Nat.sub_self, List.take_zero, serEncPre, List.map_nil, List.flatten_nil, List.append_nil],
          fun a ha => by rw [hm1, Function.update_of_ne (Nat.ne_of_lt ha)],
          fun a ha => by rw [hm1, Function.update_of_ne (by pm_omega)]; simp only [preJ, Nat.sub_self, List.take_zero, serEncPre, List.map_nil, List.flatten_nil, List.append_nil]; exact congrFun (mem_eq_writeWords_self hc0.wrPre.words) a,
          fun i _ i2 _ i4 i5 _ _ _ => hro1 i (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨i4, i5, i2⟩)⟩)
    refine ⟨_, detBT_mono_qt hAll (fun c _ hc ⟨_, hInv0, _, hqF⟩ _ => ?_)
      (le_of_eq (by simp only [serListPre, serListPostR, List.length_cons, List.length_nil]; rw [loopT_serListT]; pm_omega))⟩
    subst hc; have hC := (hInvR hInv0).2.2.2; have hwp := hqF _ (hPreF _ hInv0)
    obtain ⟨⟨_, _, hm, hrR⟩, hro⟩ := hPostRAll (gLoop (execs (serListPre sA) c)) hInv0
    have hCF := (hro rC nmem).trans hC; have hfullEq : acc ++ serEncPre eA l ++ [false] = acc ++ encList eA l := by rw [List.append_assoc, serEncPre_full]
    have hplen := Native.BitsWr.packBits_length_mono (w := w) (a := acc ++ serEncPre eA l) (b := acc ++ encList eA l) hc0.wrPre.wpos (hfullEq ▸ len_le_app (acc ++ serEncPre eA l) _)
    refine ⟨by rw [hwp.1, hfullEq], fun a ha => by rw [hwp.2.1, writeWords_below _ _ _ (by rw [hCF]; pm_omega), hm, hInv0.mLo a ha],
      fun a ha => by rw [hwp.2.1, hCF, hfullEq]; exact writeWords_step_eq hplen (by rw [hm, hInv0.mHi a ha]; simp only [preJ, Nat.sub_zero, List.take_length]),
      fun i i1 i2 i3 i4 i5 i6 i7 => ?_⟩
    by_cases hRi : i = rR
    · subst hRi; rw [(wrPostS_r h13 hwp.2.2).2.2.2.2.1, hrR, hC, hInv0.savR, hc0.root]
    · rw [hwp.2.2 i i1 i2 i3 i4 i5 i6 i7, hro i (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨i4, hRi⟩), hInv0.reg i i1 i2 i3 i4 i5 i6 hRi i7]
  obtain ⟨_, hC⟩ := hCore
  exact ⟨_, detBT_mono_qt (detBT_after_navSerS h13 hnav hC) (fun _ _ _ hq => hq) (by simp only [noTblSchema, WireSchema.serTime, A, tA]; pm_omega)⟩

private theorem noTblSer_detBT (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : t.NoTbl) (π : List Bool) (o hb H R : ℕ) (v : t.denote) (acc : List Bool),
      BlockAt p o (compileSerCode lenR (noTblSchema t h) π o) →
      ∃ g, DetBT (spec := spec) w M p o ((noTblSchema t h).serLen π)
        (NSerPreS w sEnc lenR (noTblSchema t h).serStk hb H R t v π acc ((noTblSchema t h).encode sEnc v).length) g
        (WrPostS w lenR (noTblSchema t h).serStk acc ((noTblSchema t h).encode sEnc v))
        ((noTblSchema t h).serTime sEnc π v)
        (fun c => c.data.regs rC + wordsFor w (acc.length + ((noTblSchema t h).encode sEnc v).length))
  | .unit, _, π, o, hb, H, R, v, acc, hc =>
      compileSerCode_detBT (spec := spec) (w := w) (M := M) (p := p) (enc := sEnc) h13 .unit π o hb H R v acc trivial trivial hc
  | .bool, _, π, o, hb, H, R, v, acc, hc =>
      compileSerCode_detBT (spec := spec) (w := w) (M := M) (p := p) (enc := sEnc) h13 .bool π o hb H R v acc trivial trivial hc
  | .nat, _, π, o, hb, H, R, v, acc, hc =>
      compileSerCode_detBT (spec := spec) (w := w) (M := M) (p := p) (enc := sEnc) h13 .nat π o hb H R v acc trivial trivial hc
  | .base b, _, π, o, hb, H, R, v, acc, hc =>
      compileSerCode_detBT (spec := spec) (w := w) (M := M) (p := p) (enc := sEnc) h13 (.blob b (.fixed (sEnc b v).length)) π o hb H R v acc trivial rfl hc
  | .prod t u, h, π, o, hb, H, R, v, acc, hc => by
      set A := noTblSchema t h.1; set B := noTblSchema u h.2; let eA := A.encode sEnc v.1; let eB := B.encode sEnc v.2
      obtain ⟨hb1, hb2⟩ := blockAt_app hc (compileSerCode_length lenR A _ o)
      obtain ⟨_, hA⟩ := noTblSer_detBT h13 t h.1 (π ++ [false]) o hb H R v.1 acc hb1
      obtain ⟨_, hB⟩ := noTblSer_detBT h13 u h.2 (π ++ [true]) _ hb H R v.2 (acc ++ eA) hb2
      have hA' := hA.mono
        (Pre' := NSerPreS w sEnc lenR (max A.serStk B.serStk) hb H R (.prod t u) v π acc (eA ++ eB).length)
        (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (eA ++ eB).length))
        (fun _ hc' => ⟨wrPre_mono hc'.wrPre (by rw [List.length_append]; exact Nat.le_add_right _ _), hc'.root,
          le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) _) hc'.hpLeC,
          navIn_append _ _ _ _ false hc'.navIn (by have := hc'.repr.2.2.1; simp only [Bool.false_eq_true, ↓reduceIte]; pm_omega),
          by simpa only [navFrom_append, navFrom, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using hc'.repr.2.2.2.1⟩)
        (fun _ _ _ hq => hq) (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by rw [List.length_append]; exact Nat.add_le_add_left (Nat.le_add_right _ _) _)) _) le_rfl
      have h12 := detBT_seq hA' hB (fun _ _ hc' hq1 =>
          nserPreS_after_postS h13 (le_max_left _ _) (le_max_right _ _) (List.length_append ▸ hc'.wrPre) hc'.root hc'.hpLeC
            (navIn_append _ _ _ _ true hc'.navIn (by have := hc'.repr.2.2.1; simp only [↓reduceIte]; pm_omega))
            (by simpa only [navFrom_append, navFrom, ↓reduceIte] using hc'.repr.2.2.2.2) hq1)
        (fun _ _ _ => le_rfl) (fun _ _ _ hq1 => by rw [(wrPostS_r h13 hq1.2.2.2).2.2.2.1]; simp only [List.length_append, Nat.add_assoc]; exact le_rfl)
      exact ⟨_, detBT_mono_q h12 (fun _ _ hc' ⟨hq1, hq2⟩ => wrPostS_trans h13 (le_max_left _ _) (le_max_right _ _) hc'.wrPre.wpos hq1 hq2)⟩
  | .opt t, h, π, o, hb, H, R, v, acc, hc => by
      set A := noTblSchema t h; obtain ⟨hnav, hite⟩ := blockAt_app (b₁ := navCode π) hc rfl
      obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite; simp only [List.length_append, wrConst_length, compileSerCode_length] at hbr hj hT
      cases v with
      | none =>
          obtain ⟨_, hF⟩ := wrConst_detBT_S (spec := spec) (w := w) (M := M) (p := p) h13 false acc _ hT
          have hF' := hF.mono (Pre' := NSerPreS w sEnc lenR A.serStk hb H R (.opt t) none π acc 1)
            (Q' := WrPostS w lenR A.serStk acc [false]) (fun _ hc' => hc'.wrPre) (fun _ _ _ hq => wrPost_toWrPostS _ hq) (fun _ _ _ => le_rfl) le_rfl
          exact ⟨_, detBT_after_navSerS h13 hnav (detBT_mono_q (detBT_ite_true (.eq rX rZ)
            (Pre := fun c => NSerPreS w sEnc lenR A.serStk hb H R (.opt t) none π acc 1 c ∧ c.data.regs rX = navFrom c.data.mem R π)
            hbr hj hF' (fun _ _ ⟨hc', hX⟩ => by have hz : navFrom _ R π = 0 := hc'.repr; simp only [condHolds, hX, hz, hc'.wrPre.zero, decide_eq_true_eq])
            (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _) (fun _ _ _ => le_rfl)) (fun _ _ _ hq => wrPostS_data (goto_data _ _).symm rfl hq))⟩
      | some a =>
          obtain ⟨hb1, hb2⟩ := blockAt_app hE (wrConst_length lenR true _)
          obtain ⟨_, hA⟩ := noTblSer_detBT h13 t h (π ++ [false]) _ hb H R a (acc ++ [true]) hb2
          obtain ⟨_, h12⟩ := serPrefix_detBT_S h13 (tA := .opt t) (vA := some a) (πA := π) le_rfl hb1 hA
            (fun _ hc' => ⟨navIn_append _ _ _ _ false hc'.navIn (by have := hc'.repr.2.2.1; simp only [Bool.false_eq_true, ↓reduceIte]; pm_omega),
              by simpa only [navFrom_append, navFrom, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using hc'.repr.2.2.2⟩)
          have hI := detBT_mono_q (detBT_ite_false (.eq rX rZ)
            (Pre := fun c => NSerPreS w sEnc lenR A.serStk hb H R (.opt t) (some a) π acc ([true] ++ A.encode sEnc a).length c ∧ c.data.regs rX = navFrom c.data.mem R π)
            hbr hj h12 (fun c _ ⟨hc', hX⟩ => by have hnz : navFrom c.data.mem R π ≠ 0 := Nat.ne_of_gt hc'.repr.1; simp only [condHolds, hX, hc'.wrPre.zero, decide_eq_false_iff_not]; exact hnz)
            (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _) (fun _ _ _ => le_rfl))
            (fun _ _ _ hq => wrPostS_data (goto_data _ _).symm (goto_data _ _) hq)
          exact ⟨_, detBT_mono_qt (detBT_after_navSerS h13 hnav hI) (fun _ _ _ hq => hq) (by simp only [noTblSchema, WireSchema.serTime, A]; pm_omega)⟩
  | .sum t u, h, π, o, hb, H, R, v, acc, hc => by
      set A := noTblSchema t h.1; set B := noTblSchema u h.2; let stk := max A.serStk B.serStk
      obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl; obtain ⟨hc1, hite⟩ := blockAt_app (b₁ := ([RAMInstr.load rT rX] : RIs)) hrest rfl
      rw [List.length_singleton] at hite
      obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) (o := o + (navCode π).length + 1) (cnd := .eq rT rZ)
        (E := fun o' => wrConst lenR true o' ++ compileSerCode lenR B (π ++ [true]) (o' + 12))
        (T := fun o' => wrConst lenR false o' ++ compileSerCode lenR A (π ++ [true]) (o' + 12)) hite
      simp only [List.length_append, wrConst_length, compileSerCode_length] at hbr hj hT
      have hwrap : ∀ {outB : List Bool} {tI : ℕ} {gI},
          DetBT (spec := spec) w M p (o + (navCode π).length + 1) ((12 + B.serLen (π ++ [true])) + 2 + (12 + A.serLen (π ++ [true])))
            (fun c => NSerPreS w sEnc lenR stk hb H R (.sum t u) v π acc outB.length c ∧ c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
            gI (WrPostS w lenR stk acc outB) tI (fun c => c.data.regs rC + wordsFor w (acc.length + outB.length)) →
          ∃ g, DetBT (spec := spec) w M p o ((navCode π).length + (1 + ((12 + B.serLen (π ++ [true])) + 2 + (12 + A.serLen (π ++ [true])))))
            (NSerPreS w sEnc lenR stk hb H R (.sum t u) v π acc outB.length) g
            (WrPostS w lenR stk acc outB) ((navCode π).length + (1 + tI))
            (fun c => c.data.regs rC + wordsFor w (acc.length + outB.length)) := fun {outB tI _} hI => by
        have hLd := detBT_straight (spec := spec) (w := w) (M := M) (p := p) ([RAMInstr.load rT rX] : RIs) (o + (navCode π).length) hc1
          (Pre := fun c => NSerPreS w sEnc lenR stk hb H R (.sum t u) v π acc outB.length c ∧ c.data.regs rX = navFrom c.data.mem R π)
          (B := fun c => c.data.regs rC + wordsFor w (acc.length + outB.length)) (fun _ _ => ⟨trivial, trivial⟩)
          (fun c ⟨hc', hX⟩ => ⟨by have hxH : navFrom c.data.mem R π + 2 ≤ H := by cases v <;> exact hc'.repr.2.2.1
                                  have := hc'.hpLeC; simp only [InstrTouchedBelow, hX]; pm_omega, trivial⟩)
        exact ⟨_, detBT_after_navSerS h13 hnav (detBT_mono_q (detBT_seq hLd hI
          (fun _ _ ⟨hc', hX⟩ _ => ⟨⟨⟨hc'.wrPre.wpos, by ram_fast [hc'.wrPre.one], by ram_fast [hc'.wrPre.zero], by ram_fast [hc'.wrPre.wr],
            hc'.wrPre.words, by simp only [execs, exec, RAMData.set, Function.update_of_ne (lne_of (i := rT) h13 rfl), hc'.wrPre.len],
            hc'.wrPre.fit⟩, by ram_fast [hc'.root], hc'.hpLeC, hc'.navIn, hc'.repr⟩, by ram_fast [hX]⟩)
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
          (fun _ _ _ ⟨_, hq2⟩ => ⟨hq2.1, hq2.2.1, hq2.2.2.1,
            fun i i1 i2 i3 i4 i5 i6 i7 => (hq2.2.2.2 i i1 i2 i3 i4 i5 i6 i7).trans (by simp only [execs, exec, RAMData.set, Function.update_of_ne i2])⟩))⟩
      cases v with
      | inl a =>
          obtain ⟨hb1, hb2⟩ := blockAt_app hT (wrConst_length lenR false _)
          obtain ⟨_, hA⟩ := noTblSer_detBT h13 t h.1 (π ++ [true]) _ hb H R a (acc ++ [false]) hb2
          obtain ⟨_, h12⟩ := serPrefix_detBT_S h13 (tA := .sum t u) (vA := .inl a) (πA := π) (le_max_left _ _) hb1 hA
            (fun _ hc' => ⟨navIn_append _ _ _ _ true hc'.navIn (by have := hc'.repr.2.2.1; simp only [↓reduceIte]; pm_omega),
              by simpa only [navFrom_append, navFrom, ↓reduceIte] using hc'.repr.2.2.2.2⟩)
          obtain ⟨g, hg⟩ := hwrap (detBT_mono_q (detBT_ite_true (.eq rT rZ)
            (Pre := fun c => NSerPreS w sEnc lenR stk hb H R (.sum t u) (.inl a) π acc ([false] ++ A.encode sEnc a).length c ∧ c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
            hbr hj h12 (fun _ _ ⟨hc', hT0⟩ => by have htag : _ = 0 := hc'.repr.2.2.2.1; simp only [condHolds, hT0, htag, hc'.wrPre.zero, decide_eq_true_eq])
            (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _) (fun _ _ _ => le_rfl)) (fun _ _ _ hq => wrPostS_data (goto_data _ _).symm rfl hq))
          exact ⟨g, detBT_mono_qt hg (fun _ _ _ hq => hq) (by simp only [noTblSchema, WireSchema.serTime, A]; pm_omega)⟩
      | inr b =>
          obtain ⟨hb1, hb2⟩ := blockAt_app hE (wrConst_length lenR true _)
          obtain ⟨_, hB⟩ := noTblSer_detBT h13 u h.2 (π ++ [true]) _ hb H R b (acc ++ [true]) hb2
          obtain ⟨_, h12⟩ := serPrefix_detBT_S h13 (tA := .sum t u) (vA := .inr b) (πA := π) (le_max_right _ _) hb1 hB
            (fun _ hc' => ⟨navIn_append _ _ _ _ true hc'.navIn (by have := hc'.repr.2.2.1; simp only [↓reduceIte]; pm_omega),
              by simpa only [navFrom_append, navFrom, ↓reduceIte] using hc'.repr.2.2.2.2⟩)
          obtain ⟨g, hg⟩ := hwrap (detBT_mono_q (detBT_ite_false (.eq rT rZ)
            (Pre := fun c => NSerPreS w sEnc lenR stk hb H R (.sum t u) (.inr b) π acc ([true] ++ B.encode sEnc b).length c ∧ c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
            hbr hj h12 (fun _ _ ⟨hc', hT0⟩ => by have htag : _ = 1 := hc'.repr.2.2.2.1; simp only [condHolds, hT0, htag, hc'.wrPre.zero, decide_eq_false_iff_not]; pm_omega)
            (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _) (fun _ _ _ => le_rfl)) (fun _ _ _ hq => wrPostS_data (goto_data _ _).symm (goto_data _ _) hq))
          exact ⟨g, detBT_mono_qt hg (fun _ _ _ hq => hq) (by simp only [noTblSchema, WireSchema.serTime, B]; pm_omega)⟩
  | .list t, h, π, o, hb, H, R, l, acc, hc =>
      noTbl_list_detBT (t := t) h13 h π o hb H R l acc hc fun o' R' a acc' hblk =>
        noTblSer_detBT h13 t h [] o' hb H R' a acc' hblk
  | .tbl _, h, _, _, _, _, _, _, _, _ => h.elim

end NoTblDetBTSec

/-- Recursive code mirror of `compileSerCode lenR (noTblSchema t h)` carrying `{w}` so
structural inductions over `(noTblSer (w := w) h13 t h π).code o` infer `w` automatically. -/
@[expose] def noTblSerCode {S : Sig} {w : ℕ} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) : (t : Ty S) → (h : t.NoTbl) → List Bool → ℕ → RIs
  | .unit, _, _, _ => []
  | .base b, h, π, o => compileSerCode lenR (noTblSchema (.base b) h) π o
  | .bool, h, π, o => compileSerCode lenR (noTblSchema .bool h) π o
  | .nat, h, π, o => compileSerCode lenR (noTblSchema .nat h) π o
  | .opt t, h, π, o =>
      navCode π ++ iteC (.eq rX rZ) (o + (navCode π).length)
        (fun o' => wrConst lenR true o' ++ noTblSerCode (w := w) h13 t h (π ++ [false]) (o' + 12))
        (fun o' => wrConst lenR false o')
  | .prod t u, h, π, o =>
      noTblSerCode (w := w) h13 t h.1 (π ++ [false]) o ++
        noTblSerCode (w := w) h13 u h.2 (π ++ [true]) (o + noTblLen t (π ++ [false]))
  | .sum t u, h, π, o =>
      navCode π ++ (.load rT rX :: iteC (.eq rT rZ) (o + (navCode π).length + 1)
        (fun o' => wrConst lenR true o' ++ noTblSerCode (w := w) h13 u h.2 (π ++ [true]) (o' + 12))
        (fun o' => wrConst lenR false o' ++ noTblSerCode (w := w) h13 t h.1 (π ++ [true]) (o' + 12)))
  | .list t, h, π, o =>
      let o1 := o + (navCode π).length; let oL := o1 + 6; let oP := oL + (noTblLen t [] + 26 + 2)
      navCode π ++ (serListPre (noTblStk t) ++
        (loopC (.eq rN rZ) oL (fun o' =>
          serListB1 (noTblStk t) ++ (wrConst lenR true (o' + 7) ++
            (noTblSerCode (w := w) h13 t h [] (o' + 19) ++ serListB2 (noTblStk t)))) ++
        (serListPostR (noTblStk t) ++ wrConst lenR false (oP + 3))))
  | .tbl _, h, _, _ => h.elim

private theorem noTblSerCode_eq {S : Sig} {w : ℕ} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : t.NoTbl) (π : List Bool) (o : ℕ),
      noTblSerCode (w := w) h13 t h π o = compileSerCode lenR (noTblSchema t h) π o
  | .unit, _, _, _ | .base _, _, _, _ | .bool, _, _, _ | .nat, _, _, _ => rfl
  | .opt t, h, π, o => by
      simp only [noTblSerCode, noTblSchema, compileSerCode, iteC, noTblSerCode_eq h13 t h]
  | .prod t u, h, π, o => by
      simp only [noTblSerCode, noTblSchema, compileSerCode, noTblSerCode_eq h13 t h.1,
        noTblSerCode_eq h13 u h.2, noTblSchema_serLen]
  | .sum t u, h, π, o => by
      simp only [noTblSerCode, noTblSchema, compileSerCode, iteC, noTblSerCode_eq h13 t h.1,
        noTblSerCode_eq h13 u h.2]
  | .list t, h, π, o => by
      have hlen := noTblSchema_serLen t h []; have hstk := noTblSchema_serStk t h
      simp only [noTblSerCode, noTblSchema, compileSerCode, loopC, noTblSerCode_eq h13 t h, hlen, hstk]
  | .tbl _, h, _, _ => h.elim

/-- Structural stack-buffered native bit-stream serializer for any `t.NoTbl`. -/
@[expose] def noTblSer {S : Sig} [SigCodec S] {w : ℕ} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (t : Ty S) (h : t.NoTbl) (π : List Bool) : NSerS w sEnc lenR (noTblStk t) t π where
  code o := noTblSerCode (w := w) h13 t h π o
  len := noTblLen t π
  code_length o := by rw [noTblSerCode_eq, compileSerCode_length, noTblSchema_serLen]
  qfree o := by rw [noTblSerCode_eq]; exact qfree_compileSerCode lenR (noTblSchema t h) π o
  bits v := (noTblSchema t h).encode sEnc v
  time v := (noTblSchema t h).serTime sEnc π v
  bits_le_time v := (noTblSchema t h).encode_length_le_serTime sEnc π v
  ok {ι spec _ _} M p o hb H R v acc hc := by
    rw [noTblSerCode_eq] at hc
    obtain ⟨g, hg⟩ := noTblSer_detBT (spec := spec) (w := w) (M := M) (p := p) h13 t h π o hb H R v acc hc
    rw [noTblSchema_serLen, noTblSchema_serStk] at hg; exact ⟨g, hg.toDetB⟩

theorem noTblSer_len {S : Sig} [SigCodec S] {w : ℕ} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (t : Ty S) (h : t.NoTbl) (π : List Bool) : (noTblSer (w := w) h13 t h π).len = noTblLen t π := rfl

/-- **`noTblSer` emits the exact `Ty.bitCodec` bit string for every `t.NoTbl`.** -/
theorem noTblSer_bits {S : Sig} [SigCodec S] {w : ℕ} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (t : Ty S) (h : t.NoTbl) (π : List Bool) (v : t.denote) :
    (noTblSer (w := w) h13 t h π).bits v = (t.bitCodec h).encode v := noTblSchema_encode t h v

/-- **`noTblSer` runs in time purely linear in `(bits v).length` for every `t.NoTbl`!** -/
theorem noTblSer_time_le {S : Sig} [SigCodec S] {w : ℕ} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (t : Ty S) (h : t.NoTbl) (π : List Bool) (v : t.denote) :
    (noTblSer (w := w) h13 t h π).time v ≤
      noTblBitSlope t * ((noTblSer (w := w) h13 t h π).bits v).length + noTblConst t π :=
  le_trans ((noTblSchema t h).serTime_le sEnc π v)
    (by rw [noTblSchema_serConst t h π]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (noTblSchema_serSlope t h)) _)

private def minSerBits {S : Sig} : Ty S → ℕ
  | .unit | .nat | .base _ | .tbl _ => 0
  | .bool | .opt _ | .sum _ _ | .list _ => 1
  | .prod t u => minSerBits t + minSerBits u

private theorem minSerBits_le_noTblSer_bits {S : Sig} [SigCodec S] {w : ℕ} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : t.NoTbl) (π : List Bool) (v : t.denote), minSerBits t ≤ ((noTblSer (w := w) h13 t h π).bits v).length
  | .unit, _, _, _ | .nat, _, _, _ | .base _, _, _, _ => Nat.zero_le _
  | .bool, _, _, _ | .opt _, _, _, none | .opt _, _, _, some _ | .sum _ _, _, _, .inl _
  | .sum _ _, _, _, .inr _ | .list _, _, _, [] | .list _, _, _, _ :: _ => by
      simp only [noTblSer, noTblSchema, WireSchema.encode, encList, minSerBits, List.length_cons, Nat.succ_le_succ_iff, Nat.zero_le]
  | .prod t u, h, π, v => by
      have h1 := minSerBits_le_noTblSer_bits (w := w) h13 t h.1 (π ++ [false]) v.1
      have h2 := minSerBits_le_noTblSer_bits (w := w) h13 u h.2 (π ++ [true]) v.2
      simp only [noTblSer, noTblSchema, WireSchema.encode, minSerBits, List.length_append] at h1 h2 ⊢; pm_omega
  | .tbl _, h, _, _ => h.elim

private def noTblTightSlope {S : Sig} : Ty S → ℕ
  | .unit | .bool | .nat | .base _ | .tbl _ => 48
  | .opt t => noTblTightSlope t
  | .prod t u | .sum t u => max (noTblTightSlope t) (noTblTightSlope u)
  | .list t => let S0 := noTblTightSlope t; let C0 := noTblConst t [] + 32; let m := minSerBits t
      max S0 ((S0 * m + C0 + m) / (m + 1))

private theorem noTblSer_time_le_tight {S : Sig} [SigCodec S] {w : ℕ} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : t.NoTbl) (π : List Bool) (v : t.denote),
      (noTblSer (w := w) h13 t h π).time v ≤ noTblTightSlope t * ((noTblSer (w := w) h13 t h π).bits v).length + noTblConst t π
  | .unit, _, _, _ | .bool, _, _, _ | .nat, _, _, _ | .base _, _, _, _ | .opt _, _, _, none => by
      simp only [noTblSer, noTblSchema, WireSchema.serTime, WireSchema.encode, noTblTightSlope, noTblConst,
        List.length_nil, List.length_singleton]; pm_omega
  | .opt t, h, π, some a => by
      have ih := noTblSer_time_le_tight (w := w) h13 t h (π ++ [false]) a
      simp only [noTblSer, noTblSchema, WireSchema.serTime, WireSchema.encode, noTblTightSlope, noTblConst, List.length_cons, Nat.mul_succ] at ih ⊢; pm_omega
  | .prod t u, h, π, v => by
      have ih1 := noTblSer_time_le_tight (w := w) h13 t h.1 (π ++ [false]) v.1
      have ih2 := noTblSer_time_le_tight (w := w) h13 u h.2 (π ++ [true]) v.2
      simp only [noTblSer, noTblSchema, WireSchema.serTime, WireSchema.encode, noTblTightSlope, noTblConst, List.length_append, Nat.mul_add] at ih1 ih2 ⊢
      have := Nat.mul_le_mul_right ((noTblSchema t h.1).encode sEnc v.1).length (Nat.le_max_left (noTblTightSlope t) (noTblTightSlope u))
      have := Nat.mul_le_mul_right ((noTblSchema u h.2).encode sEnc v.2).length (Nat.le_max_right (noTblTightSlope t) (noTblTightSlope u)); pm_omega
  | .sum t u, h, π, .inl a => by
      have ih := noTblSer_time_le_tight (w := w) h13 t h.1 (π ++ [true]) a
      simp only [noTblSer, noTblSchema, WireSchema.serTime, WireSchema.encode, noTblTightSlope, noTblConst, List.length_cons, Nat.mul_succ] at ih ⊢
      have := Nat.mul_le_mul_right ((noTblSchema t h.1).encode sEnc a).length (Nat.le_max_left (noTblTightSlope t) (noTblTightSlope u))
      have := Nat.le_max_left (noTblConst t (π ++ [true])) (noTblConst u (π ++ [true])); pm_omega
  | .sum t u, h, π, .inr b => by
      have ih := noTblSer_time_le_tight (w := w) h13 u h.2 (π ++ [true]) b
      simp only [noTblSer, noTblSchema, WireSchema.serTime, WireSchema.encode, noTblTightSlope, noTblConst, List.length_cons, Nat.mul_succ] at ih ⊢
      have := Nat.mul_le_mul_right ((noTblSchema u h.2).encode sEnc b).length (Nat.le_max_right (noTblTightSlope t) (noTblTightSlope u))
      have := Nat.le_max_right (noTblConst t (π ++ [true])) (noTblConst u (π ++ [true])); pm_omega
  | .list t, h, π, l => by
      set S0 := noTblTightSlope t; set C0 := noTblConst t [] + 32; set m := minSerBits t; set M := max S0 ((S0 * m + C0 + m) / (m + 1))
      have hM1 : S0 ≤ M := Nat.le_max_left _ _; have hM2 : (S0 * m + C0 + m) / (m + 1) ≤ M := Nat.le_max_right _ _
      have hbase : S0 * m + C0 ≤ M * (m + 1) := by
        have := Nat.div_add_mod (S0 * m + C0 + m) (m + 1); have := Nat.mod_lt (S0 * m + C0 + m) (show 0 < m + 1 by pm_omega)
        have hmul := Nat.mul_le_mul_left (m + 1) hM2; rw [Nat.mul_comm (m + 1) M] at hmul; pm_omega
      have hList : (l.map fun a => (noTblSchema t h).serTime sEnc [] a + 32).sum ≤ M * (encList ((noTblSchema t h).encode sEnc) l).length := by
        induction l with
        | nil => simp only [List.map_nil, List.sum_nil, Nat.zero_le]
        | cons a tl ihl =>
            have iha := noTblSer_time_le_tight (w := w) h13 t h [] a; have hb := minSerBits_le_noTblSer_bits (w := w) h13 t h [] a
            simp only [noTblSer, noTblSchema, List.map_cons, List.sum_cons, encList_cons, List.length_cons, List.length_append] at iha hb ⊢
            set L := ((noTblSchema t h).encode sEnc a).length
            have h1 : S0 * L + C0 ≤ M * (L + 1) := by
              rw [show L = (L - m) + m by pm_omega, Nat.mul_add, Nat.add_assoc, show (L - m) + m + 1 = (L - m) + (m + 1) by pm_omega, Nat.mul_add]
              exact Nat.add_le_add (Nat.mul_le_mul_right (L - m) hM1) hbase
            rw [Nat.mul_succ] at h1; rw [Nat.mul_succ, Nat.mul_add]; dsimp only [S0, C0] at h1; pm_omega
      simp only [noTblSer, noTblSchema, WireSchema.serTime, WireSchema.encode, noTblTightSlope, noTblConst]; dsimp only [M, S0, C0, m] at hList; pm_omega
  | .tbl _, h, _, _ => h.elim

/-- `SmallP N` for `noTblSer` whenever `noTblStk t ≤ N` and `o + noTblLen t π ≤ N`. -/
theorem sp_noTblSer {S : Sig} [SigCodec S] {w N : ℕ} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (t : Ty S) (h : t.NoTbl) (π : List Bool) (o : ℕ) (hstk : noTblStk t ≤ N) (ho : o + noTblLen t π ≤ N) :
    SmallP N ((noTblSer (w := w) h13 t h π).code o) := by
  dsimp only [noTblSer]; rw [noTblSerCode_eq]
  exact sp_compileSerCode lenR (noTblSchema t h) π o
    (le_trans (noTblSchema_serMaxK t h) hstk) (by rwa [noTblSchema_serLen])

/-! ### `nwSerCodeS` wrapper and `queryPrimOKN_stk` -/

@[expose] def nwSerCodeS {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {t : Ty S} (S0 : NSerS w enc lenR stk t []) (src : Fin numRegs)
    (o : ℕ) : RIs :=
  nwSerPre w src lenR ++ (S0.code (o + 5) ++ nwSerPost lenR)

theorem nwSerCodeS_length {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {t : Ty S} (S0 : NSerS w enc lenR stk t []) (src : Fin numRegs)
    (o : ℕ) : (nwSerCodeS S0 src o).length = 5 + S0.len + 5 := by
  simp only [nwSerCodeS, nwSerPre, nwSerPost, List.length_append, List.length_cons, List.length_nil, S0.code_length]; pm_omega

theorem qfree_nwSerCodeS {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {t : Ty S} (S0 : NSerS w enc lenR stk t []) (src : Fin numRegs)
    (o : ℕ) : QFree (nwSerCodeS S0 src o) :=
  (qfree_lit rfl).append ((S0.qfree (o + 5)).append (qfree_lit rfl))

theorem sp_nwSerCodeS {S : Sig} {w N : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {t : Ty S} (S0 : NSerS w enc lenR stk t []) (src : Fin numRegs)
    (o : ℕ) (h1 : 1 ≤ N) (hw : w ≤ N) (hS : SmallP N (S0.code (o + 5))) : SmallP N (nwSerCodeS S0 src o) := by
  unfold nwSerCodeS; simp only [smallP_append]
  exact ⟨by simp only [nwSerPre, SmallP, SmallF, true_and, and_true]; pm_omega, hS, sp0⟩

@[expose] def SerFSPre {S : Sig} (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool)
    (stk hb H : ℕ) (src : Fin numRegs) (tS : ℕ) (t : Ty S) (v : t.denote) (c : RCfg) : Prop :=
  Repr w enc hb H c.data.mem t v (c.data.regs src) ∧ H + stk ≤ c.data.regs regC ∧ Fits w (c.data.regs regC + tS)

@[expose] def SerFSPost {S : Sig} (lenR : Fin numRegs) (stk : ℕ) (Keep : Fin numRegs → Prop)
    (tS : ℕ) {t : Ty S} (Out : ℕ → List ℕ → t.denote → Prop) (v : t.denote) (c c' : RCfg) : Prop :=
  ∃ ws : List ℕ, Out (c'.data.regs lenR) ws v ∧ ws.length ≤ tS ∧ WordsAt c'.data.mem (c.data.regs regC) ws ∧
    (∀ a, a + stk < c.data.regs regC → c'.data.mem a = c.data.mem a) ∧
    c'.data.regs regC = c.data.regs regC + ws.length ∧ c'.data.regs regHp = c.data.regs regHp ∧
    c'.queries = c.queries ∧ ∀ i, Keep i → c'.data.regs i = c.data.regs i

@[expose] def SerFSOK {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (w : ℕ) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RProg) (o len stk hb H : ℕ) (src lenR : Fin numRegs)
    (Keep : Fin numRegs → Prop) (t : Ty S) (tS : t.denote → ℕ) (Out : ℕ → List ℕ → t.denote → Prop) : Prop :=
  ∀ v : t.denote, ∃ g : RCfg → RCfg,
    BlockSpec (spec := spec) w M p o len (SerFSPre w enc stk hb H src (tS v) t v)
      (SerFSPost lenR stk Keep (tS v) Out v) (tS v) (fun c => pure (some (g c)))

private theorem nwSerCodeS_okG {S : Sig} {w : ℕ} (hw : 0 < w)
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    {stk : ℕ} {t : Ty S} (S0 : NSerS w enc lenR stk t []) (tMode : Bool) (hS0 : tMode = true → NSerST S0)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RProg) (o hb H : ℕ) (src : Fin numRegs) {tS : t.denote → ℕ}
    (htS : ∀ v, 5 + S0.time v + 5 ≤ tS v) (hc : BlockAt p o (nwSerCodeS S0 src o)) (v : t.denote) :
    ∃ gMid : RCfg → RCfg,
      DetBG (spec := spec) tMode w M p o (5 + S0.len + 5) (SerFSPre w enc stk hb H src (tS v) t v)
        (fun c => execs (nwSerPost lenR) (gMid (execs (nwSerPre w src lenR) c)))
        (fun c _ => WrPostS w lenR stk [] (S0.bits v) (execs (nwSerPre w src lenR) c) (gMid (execs (nwSerPre w src lenR) c)))
        (tS v) (fun c => c.data.regs regC + wordsFor w (S0.bits v).length) := by
  obtain ⟨hbP, hrest⟩ := blockAt_app hc (nwSerPre_length w src lenR)
  obtain ⟨hbS, hbE⟩ := blockAt_app hrest (S0.code_length (o + 5))
  rw [show o + 5 + S0.len = o + (5 + S0.len) by pm_omega] at hbE
  have hP := DetBG.len_eq (detBG_straight (spec := spec) (tMode := tMode) (w := w) (M := M) (p := p)
    (nwSerPre w src lenR) o (Pre := SerFSPre w enc stk hb H src (tS v) t v)
    (B := fun c => c.data.regs regC + wordsFor w (S0.bits v).length) hbP
    (fun c _ => nwSerPre_safe hw src lenR c) (fun _ c _ => instrsTouchedBelow_of_noMem _ (nwSerPre w src lenR) rfl c)) (nwSerPre_length w src lenR)
  obtain ⟨gMid, hMid⟩ := detBG_param (spec := spec) (tMode := tMode) (w := w) (M := M) (p := p)
    (o := o + 5) (len := S0.len) (t := S0.time v)
    (fun d => NSerPreS w enc lenR stk hb H (d.data.regs rR) t v [] [] (S0.bits v).length d) (fun d => d.data.regs rR)
    (fun R' d => NSerPreS w enc lenR stk hb H R' t v [] [] (S0.bits v).length d ∧ d.data.regs rR = R')
    (WrPostS w lenR stk [] (S0.bits v)) (fun d => d.data.regs rC + wordsFor w (S0.bits v).length) (fun _ h => ⟨h, rfl⟩)
    (fun R' => let ⟨g, hg⟩ := S0.okG tMode hS0 (spec := spec) M p (o + 5) hb H R' v [] hbS
      ⟨g, hg.mono (fun _ h => h.1) (fun _ _ _ hq => hq) (fun _ _ _ _ => by rw [List.length_nil, Nat.zero_add]) le_rfl⟩)
  have h1 := detBG_seq hP hMid
    (fun c _ hpre _ => by
      obtain ⟨m1, rR1, rONE1, rZ1, rWR1, rL1, ro1⟩ := nwSerPre_facts w src lenR h13 c
      have rC1 : (execs (nwSerPre w src lenR) c).data.regs rC = c.data.regs regC := ro1 rC fne fne fne fne (lne h13).symm
      have := S0.bits_le_time v; have := htS v
      exact ⟨⟨hw, rONE1, rZ1, rWR1, fun _ hk => by simp only [packBits_nil, List.length_nil] at hk; pm_omega, rL1,
        by rw [rC1]; exact fits_mono hpre.2.2 (by simp only [List.length_nil]; pm_omega)⟩, rfl, by rw [rC1]; exact hpre.2.1, trivial, by rw [m1, rR1]; exact hpre.1⟩)
    (fun _ _ _ _ => le_rfl) (fun _ c _ _ _ => by obtain ⟨_, _, _, _, _, _, ro1⟩ := nwSerPre_facts w src lenR h13 c; rw [ro1 rC fne fne fne fne (lne h13).symm]; exact le_rfl)
  have hE := DetBG.len_eq (detBG_straight (spec := spec) (tMode := tMode) (w := w) (M := M) (p := p)
    (nwSerPost lenR) _ (Pre := fun e => e.data.regs rWR = w ∧ Fits w (e.data.regs rC + e.data.regs lenR)) (B := fun _ => 0) hbE
    (fun e ⟨hwr, hfit⟩ => nwSerPost_safe hw lenR h13 e hwr hfit)
    (fun _ c _ => instrsTouchedBelow_of_noMem _ (nwSerPost lenR) rfl c)) (rfl : (nwSerPost lenR).length = 5)
  exact ⟨gMid, (detBG_seq h1 hE (fun c _ hpre ⟨_, hq1⟩ => by
      obtain ⟨_, _, _, _, rWR1, _, ro1⟩ := nwSerPre_facts w src lenR h13 c
      have rC1 : (execs (nwSerPre w src lenR) c).data.regs rC = c.data.regs regC := ro1 rC fne fne fne fne (lne h13).symm
      obtain ⟨_, _, hWR2, hC2, _, _⟩ := wrPostS_r h13 hq1.2.2.2; have := S0.bits_le_time v; have := htS v
      exact ⟨hWR2.trans rWR1, by rw [hC2.trans rC1, hq1.1]; exact fits_mono hpre.2.2 (by simp only [List.nil_append]; pm_omega)⟩)
    (fun _ _ _ _ => le_rfl) (fun _ _ _ _ _ => Nat.zero_le _)).mono
    (fun _ h => h) (fun _ _ _ ⟨⟨_, hq1⟩, _⟩ => hq1) (fun _ _ _ _ => le_rfl) (htS v)⟩

theorem nwSer_serFSOK_of {S : Sig} {w : ℕ} (hw : 0 < w)
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    {stk : ℕ} {t : Ty S} (S0 : NSerS w enc lenR stk t [])
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RProg) (o hb H : ℕ) (src : Fin numRegs)
    {Keep : Fin numRegs → Prop} (hKeep : ∀ i, Keep i → SerKeepN lenR i)
    {tS : t.denote → ℕ} (htS : ∀ v, 5 + S0.time v + 5 ≤ tS v)
    {Out : ℕ → List ℕ → t.denote → Prop} (hOut : ∀ v, Out (S0.bits v).length (packBits w (S0.bits v)) v)
    (hc : BlockAt p o (nwSerCodeS S0 src o)) :
    SerFSOK (spec := spec) w M enc p o (5 + S0.len + 5) stk hb H src lenR Keep t tS Out := by
  intro v
  obtain ⟨gMid, h2⟩ := nwSerCodeS_okG hw h13 S0 false (fun h => Bool.noConfusion h) (spec := spec) M p o hb H src htS hc v
  have hNQ := noQ_of_block hc (qfree_nwSerCodeS S0 src o); rw [nwSerCodeS_length] at hNQ
  have h2' : DetB (spec := spec) w M p o (5 + S0.len + 5) (SerFSPre w enc stk hb H src (tS v) t v)
      (fun c => execs (nwSerPost lenR) (gMid (execs (nwSerPre w src lenR) c)))
      (fun c _ => WrPostS w lenR stk [] (S0.bits v) (execs (nwSerPre w src lenR) c) (gMid (execs (nwSerPre w src lenR) c))) (tS v) := h2
  refine ⟨_, h2'.mono (fun _ h => h) (fun c c' ⟨hpc, hpre⟩ ⟨hpc', hc', hq1⟩ => ?_) le_rfl⟩
  subst hc'; refine ⟨hpc', ?_⟩
  have hq := DetB.queries h2 hNQ hpc hpre
  set d := execs (nwSerPre w src lenR) c; set e := gMid d
  obtain ⟨m1, _, _, _, rWR1, _, ro1⟩ := nwSerPre_facts w src lenR h13 c
  have rC1 : d.data.regs rC = c.data.regs regC := ro1 rC fne fne fne fne (lne h13).symm
  obtain ⟨_, _, hWR2, hC2, _, hHp2⟩ := wrPostS_r h13 hq1.2.2.2
  obtain ⟨m3, rC3, ro3⟩ := nwSerPost_facts hw lenR h13 e (hWR2.trans rWR1)
  have rL3 : (execs (nwSerPost lenR) e).data.regs lenR = (S0.bits v).length := by rw [ro3 lenR (lne h13) (lne h13) (lne h13), hq1.1, List.nil_append]
  have hpLen := packBits_length hw (S0.bits v); have := wordsFor_le_self hw (S0.bits v).length; have := S0.bits_le_time v; have := htS v
  exact ⟨packBits w (S0.bits v), by rw [rL3]; exact hOut v, by rw [hpLen]; pm_omega,
    fun k hk => by rw [m3, hq1.2.2.1 _ (by rw [rC1]; pm_omega), rC1, m1, List.nil_append]; exact wordsAt_writeWords _ _ _ k hk,
    fun a ha => by rw [m3, hq1.2.1 a (by rw [rC1]; pm_omega), m1],
    by change (execs (nwSerPost lenR) e).data.regs rC = c.data.regs regC + (packBits w (S0.bits v)).length; rw [rC3, hC2.trans rC1, hq1.1, List.nil_append, hpLen],
    by rw [ro3 regHp fne fne fne, hHp2, ro1 regHp fne fne fne fne (lne h13).symm],
    hq, fun i hi => by
      obtain ⟨hs, hR, hC, h1, hZ, hW, hL⟩ := hKeep i hi; obtain ⟨hx, ht, hi', hd, hn, hsb⟩ := nscr_ne hs
      rw [ro3 i hi' ht hC, hq1.2.2.2 i hx ht hi' hd hn hsb hL, ro1 i hR h1 hZ hW hL]⟩

theorem nwSerCodeS_touched {S₀ : Sig} {w : ℕ} (hw : 0 < w)
    {enc : (b : S₀.Base) → S₀.den b → List Bool} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    {stk : ℕ} {t : Ty S₀} (S0 : NSerS w enc lenR stk t []) (hS0 : NSerST S0)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RProg) (o hb H : ℕ) (src : Fin numRegs) {tS : t.denote → ℕ}
    (htS : ∀ v, 5 + S0.time v + 5 ≤ tS v) (hc : BlockAt p o (nwSerCodeS S0 src o)) (v : t.denote) :
    BlockTouched (spec := spec) w M p o (5 + S0.len + 5) (SerFSPre w enc stk hb H src (tS v) t v)
      (fun c => c.data.regs regC + wordsFor w (S0.bits v).length) :=
  (nwSerCodeS_okG hw h13 S0 true (fun _ => hS0) (spec := spec) M p o hb H src htS hc v).choose_spec.toBlockTouched

/-- Segment 1 of `codeQueryNS`: loads arg from `slot`, reserves `stk` scratch words above `regHp`, sets `regC := regHp`. -/
@[expose] def qSeg1S (stk slot : ℕ) : RIs :=
  loadSlot regX regD slot ++ ([RAMInstr.const regD stk, .bin .add regHp regHp regD, .copy regC regHp] : RIs)

theorem qSeg1S_length (stk slot : ℕ) : (qSeg1S stk slot).length = 6 := rfl

theorem qSeg1S_exec (stk slot : ℕ) (c : RCfg) :
    (execs (qSeg1S stk slot) c).data.regs regX = c.data.mem (c.data.regs regFp + slot) ∧
    (execs (qSeg1S stk slot) c).data.regs regC = c.data.regs regHp + stk ∧
    (execs (qSeg1S stk slot) c).data.regs regHp = c.data.regs regHp + stk ∧
    (execs (qSeg1S stk slot) c).data.regs regFp = c.data.regs regFp ∧
    (execs (qSeg1S stk slot) c).data.mem = c.data.mem := by
  ram_fast [qSeg1S, loadSlot]

theorem qSeg1S_safe {w : ℕ} (stk slot : ℕ) (c : RCfg)
    (hfp : Fits w (c.data.regs regFp + slot)) (hhp : Fits w (c.data.regs regHp + stk)) :
    SafeAll w (qSeg1S stk slot) c := by
  have hslot : Fits w slot := fits_mono hfp (by pm_omega); have hstk : Fits w stk := fits_mono hhp (by pm_omega)
  ram_h [hfp, hhp] [qSeg1S, loadSlot, hslot, hstk]

theorem sp_qSeg1S {N stk : ℕ} {offs : Slots} (hstk : stk ≤ N) (ho : ∀ k ∈ offs, k ≤ N) :
    SmallP N (qSeg1S stk (offs.headD 0)) := by
  have hk := headD_zero_le ho
  simp only [qSeg1S, loadSlot, List.cons_append, List.nil_append, SmallP, SmallF, and_true, true_and]; exact ⟨hk, hstk⟩

theorem qSeg1S_instrsTouchedBelow {B : ℕ} (stk slot : ℕ) {c : RCfg} (hslot : c.data.regs regFp + slot < B) :
    InstrsTouchedBelow B (qSeg1S stk slot) c := by
  unfold qSeg1S; rw [instrsTouchedBelow_append]
  exact ⟨loadSlot_instrsTouchedBelow regX regD slot fne hslot, ⟨trivial, trivial, trivial, trivial⟩⟩

/-- **Stack-buffered native `query` template (`lS + lG + lD + 14` instructions).** -/
@[expose] def codeQueryNS (stk : ℕ) (serC guardC desC : ℕ → RIs) (lS lG : ℕ) : Gen :=
  fun offs dst o =>
    ((((((qSeg1S stk (offs.headD 0) ++ serC (o + 6) : RIs) ++
      ([RAMInstr.query regHp regQ regC regT] : RIs) : RIs) ++
      guardC (o + 6 + lS + 1) : RIs) ++
      qSeg3N : RIs) ++
      desC (o + 6 + lS + 1 + lG + 4) : RIs) ++
      storeSlot regX regD dst)

theorem codeQueryNS_length {stk : ℕ} {serC guardC desC : ℕ → RIs} {lS lG lD : ℕ}
    (hS : ∀ o, (serC o).length = lS) (hG : ∀ o, (guardC o).length = lG) (hD : ∀ o, (desC o).length = lD)
    (offs : Slots) (dst o : ℕ) : (codeQueryNS stk serC guardC desC lS lG offs dst o).length = lS + lG + lD + 14 := by
  simp only [codeQueryNS, qSeg1S_length, qSeg3N, storeSlot, List.length_append, List.length_cons, List.length_nil, hS, hG, hD]; pm_omega

theorem primW_codeQueryNS {N stk lS lG lD : ℕ} {serC guardC desC : ℕ → RIs}
    (hstk : stk ≤ N) (hS : ∀ o, o + lS ≤ N → (serC o).length = lS ∧ SmallP N (serC o))
    (hG : ∀ o, o + lG ≤ N → (guardC o).length = lG ∧ SmallP N (guardC o))
    (hD : ∀ o, o + lD ≤ N → (desC o).length = lD ∧ SmallP N (desC o)) :
    PrimW N (codeQueryNS stk serC guardC desC lS lG) (lS + lG + lD + 14) 1 := by
  intro offs dst o ho hd hl
  obtain ⟨hlS, hsS⟩ := hS (o + 6) (by pm_omega); obtain ⟨hlG, hsG⟩ := hG (o + 6 + lS + 1) (by pm_omega)
  obtain ⟨hlD, hsD⟩ := hD (o + 6 + lS + 1 + lG + 4) (by pm_omega)
  exact ⟨by simp only [codeQueryNS, qSeg1S_length, qSeg3N, storeSlot, List.length_append, List.length_cons, List.length_nil, hlS, hlG, hlD]; pm_omega,
    by simp only [codeQueryNS, smallP_append]; exact ⟨⟨⟨⟨⟨⟨sp_qSeg1S hstk ho, hsS⟩, ⟨trivial, trivial⟩⟩, hsG⟩, sp_qSeg3N⟩, hsD⟩, sp_storeSlot_regX (by pm_omega)⟩⟩

theorem codeQueryNS_parts {p : RProg} {stk lS lG lD dst o : ℕ} {offs : Slots} {serC guardC desC : ℕ → RIs}
    (hlS : ∀ o', (serC o').length = lS) (hlG : ∀ o', (guardC o').length = lG) (hlD : ∀ o', (desC o').length = lD)
    (hblk : BlockAt p o (codeQueryNS stk serC guardC desC lS lG offs dst o)) :
    BlockAt p o (qSeg1S stk (offs.headD 0)) ∧ BlockAt p (o + 6) (serC (o + 6)) ∧
    p[o + (6 + lS)]? = some (.query regHp regQ regC regT) ∧
    BlockAt p (o + (6 + lS) + 1) (guardC (o + (6 + lS) + 1)) ∧
    BlockAt p (o + (6 + lS) + 1 + lG) qSeg3N ∧
    BlockAt p (o + (6 + lS) + 1 + (lG + 4)) (desC (o + (6 + lS) + 1 + (lG + 4))) ∧
    BlockAt p (o + (6 + lS) + 1 + (lG + 4 + lD)) (storeSlot regX regD dst) := by
  simp only [codeQueryNS, show o + 6 + lS + 1 = o + (6 + lS) + 1 by pm_omega] at hblk
  have hL : (qSeg1S stk (offs.headD 0)).length = 6 ∧ qSeg3N.length = 4 := ⟨rfl, rfl⟩
  have hBQ : BlockAt p (o + (6 + lS)) [.query regHp regQ regC regT] :=
    blockAt_cast _ hblk.left.left.left.left.right (by simp only [List.length_append, hL.1, hlS])
  have hBD : BlockAt p (o + (6 + lS) + 1 + (lG + 4)) (desC (o + (6 + lS) + 1 + lG + 4)) :=
    blockAt_cast _ hblk.left.right (by simp only [List.length_append, List.length_singleton, hL.1, hL.2, hlS, hlG]; pm_omega)
  rw [show o + (6 + lS) + 1 + lG + 4 = o + (6 + lS) + 1 + (lG + 4) by pm_omega] at hBD
  exact ⟨hblk.left.left.left.left.left.left, blockAt_cast _ hblk.left.left.left.left.left.right (by rw [hL.1]),
    by simpa only [Nat.add_zero, List.getElem?_cons_zero] using hBQ 0 Nat.zero_lt_one,
    blockAt_cast _ hblk.left.left.left.right (by simp only [List.length_append, List.length_singleton, hL.1, hlS]; pm_omega),
    blockAt_cast _ hblk.left.left.right (by simp only [List.length_append, List.length_singleton, hL.1, hlS, hlG]; pm_omega),
    hBD, blockAt_cast _ hblk.right (by simp only [List.length_append, List.length_singleton, hL.1, hL.2, hlS, hlG, hlD]; pm_omega)⟩

private theorem queryHeadS_detG {S : Sig} {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w stk hb dst room o Y1 : ℕ} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {p : RProg} {t : Ty S} {Δ : List (Ty S)}
    {offs : Slots} (hw : 0 < w) (S0 : NSerS w enc regQ stk t []) (tMode : Bool) (hS0 : tMode = true → NSerST S0)
    (x : t.denote) (ρ' : _root_.ReductionDsl.Env Δ) (htY : 5 + S0.time x + 5 ≤ Y1)
    (hB1 : BlockAt p o (qSeg1S stk (offs.headD 0))) (hBS : BlockAt p (o + 6) (nwSerCodeS S0 regX (o + 6))) :
    let tS := fun v => 5 + S0.time v + 5
    let OutS : ℕ → List ℕ → t.denote → Prop := fun n ws v => ws = packBits w (S0.bits v) ∧ n = (S0.bits v).length
    ∃ gHead : RCfg → RCfg,
      DetBG (spec := spec) tMode w M p o (6 + (5 + S0.len + 5))
        (FramePre w enc (.cons x ρ') offs hb dst room (stk + Y1)) gHead
        (fun c c' => FramePre w enc (.cons x ρ') offs hb dst room (stk + Y1) c ∧
          SerFSPost regQ stk (SerKeepN regQ) (tS x) OutS x (execs (qSeg1S stk (offs.headD 0)) c) c')
        (6 + tS x) (fun c => c.data.regs regHp + (stk + Y1)) := by
  dsimp only; let tS := fun v => 5 + S0.time v + 5
  let OutS : ℕ → List ℕ → t.denote → Prop := fun n ws v => ws = packBits w (S0.bits v) ∧ n = (S0.bits v).length
  have h13Q : 13 ≤ regQ.val := nle
  have hH1 := DetBG.len_eq (detBG_straight (spec := spec) (tMode := tMode) (w := w) (M := M) (p := p)
    (qSeg1S stk (offs.headD 0)) o (Pre := FramePre w enc (.cons x ρ') offs hb dst room (stk + Y1))
    (B := fun c => c.data.regs regHp + (stk + Y1)) hB1
    (fun c hc => by obtain ⟨-, hk⟩ := framePre_head hc; obtain ⟨-, -, -, _, _, hfit, -⟩ := hc
                    exact qSeg1S_safe stk _ c (fits_mono hfit (by pm_omega)) (fits_mono hfit (by pm_omega)))
    (fun _ c hc => by obtain ⟨-, hk⟩ := framePre_head hc; obtain ⟨-, -, _, hwin, hbhp, _, -⟩ := hc
                      refine qSeg1S_instrsTouchedBelow stk (offs.headD 0) ?_; cases offs <;> (simp only [List.headD] at hk hwin hbhp ⊢; pm_omega)))
    (qSeg1S_length _ _)
  obtain ⟨_, hSd⟩ := detBG_param (spec := spec) (tMode := tMode) (w := w) (M := M) (p := p)
    (o := o + 6) (len := 5 + S0.len + 5) (t := tS x)
    (fun d => ∃ H0, d.data.regs regHp = H0 + stk ∧ SerFSPre w enc stk hb H0 regX (tS x) t x d) (fun d => d.data.regs regHp - stk)
    (fun H0 d => d.data.regs regHp = H0 + stk ∧ SerFSPre w enc stk hb H0 regX (tS x) t x d)
    (SerFSPost regQ stk (SerKeepN regQ) (tS x) OutS x) (fun d => d.data.regs regC + wordsFor w (S0.bits x).length)
    (fun _ ⟨H0, h1, h2⟩ => ⟨by pm_omega, by rw [show _ - stk = H0 by pm_omega]; exact h2⟩)
    (fun H0 => by
      obtain ⟨g, hg⟩ := nwSer_serFSOK_of (spec := spec) hw h13Q S0 M p (o + 6) hb H0 regX
        (Keep := SerKeepN regQ) (tS := tS) (Out := OutS) (fun _ h => h) (fun _ => le_rfl) (fun _ => ⟨rfl, rfl⟩) hBS x
      cases tMode
      · exact ⟨g, (Compile.MacroExtDet.det_of hg).mono' (fun _ h => h.2) (fun _ _ _ hq => hq) le_rfl⟩
      · exact ⟨g, (DetBT.of_detB_blockTouched (Compile.MacroExtDet.det_of hg)
          (nwSerCodeS_touched (spec := spec) hw h13Q S0 (hS0 rfl) M p (o + 6) hb H0 regX (tS := tS) (fun _ => le_rfl) hBS x)).mono
          (fun _ h => h.2) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) le_rfl⟩)
  exact ⟨_, (detBG_seq hH1 hSd
    (fun c _ hc _ => by
      obtain ⟨hR, _⟩ := framePre_head hc; obtain ⟨_, _, _, _, _, hfit, _⟩ := hc
      obtain ⟨hX, hC, hHp, _, hM⟩ := qSeg1S_exec stk (offs.headD 0) c
      exact ⟨c.data.regs regHp, hHp, by rw [hX, hM]; exact hR, hC.ge, by rw [hC]; exact fits_mono hfit (by dsimp only [tS]; pm_omega)⟩)
    (fun _ _ _ _ => le_rfl)
    (fun _ c _ hc _ => by
      obtain ⟨_, hC, _, _, _⟩ := qSeg1S_exec stk (offs.headD 0) c
      have := S0.bits_le_time x; have := wordsFor_le_self hw (S0.bits x).length; rw [hC]; pm_omega)).mono
    (fun _ h => h) (fun _ _ hc ⟨_, hq⟩ => ⟨hc, hq⟩) (fun _ _ _ _ => le_rfl) le_rfl⟩

theorem queryHeadS_det {S : Sig} {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w stk hb dst room o Y1 : ℕ} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {p : RProg} {t : Ty S} {Δ : List (Ty S)}
    {offs : Slots} (hw : 0 < w) (S0 : NSerS w enc regQ stk t []) (x : t.denote) (ρ' : _root_.ReductionDsl.Env Δ)
    (htY : 5 + S0.time x + 5 ≤ Y1)
    (hB1 : BlockAt p o (qSeg1S stk (offs.headD 0))) (hBS : BlockAt p (o + 6) (nwSerCodeS S0 regX (o + 6))) :
    let tS := fun v => 5 + S0.time v + 5
    let OutS : ℕ → List ℕ → t.denote → Prop := fun n ws v => ws = packBits w (S0.bits v) ∧ n = (S0.bits v).length
    ∃ gHead : RCfg → RCfg,
      DetB (spec := spec) w M p o (6 + (5 + S0.len + 5))
        (FramePre w enc (.cons x ρ') offs hb dst room (stk + Y1)) gHead
        (fun c c' => FramePre w enc (.cons x ρ') offs hb dst room (stk + Y1) c ∧
          SerFSPost regQ stk (SerKeepN regQ) (tS x) OutS x (execs (qSeg1S stk (offs.headD 0)) c) c')
        (6 + tS x) :=
  queryHeadS_detG hw S0 false (fun h => Bool.noConfusion h) x ρ' htY hB1 hBS

private theorem qSeg3N_desPre {w hb dst tD : ℕ} {eP eQ bs : List Bool} {c d : RCfg}
    (hw : 0 < w) (hsp : eP = eQ ++ bs) (hTl : eP.length = eQ.length + bs.length)
    (hd : d.data.mem = c.data.mem ∧ d.data.regs regHp = c.data.regs regHp ∧ d.data.regs regC = c.data.regs regC ∧ d.data.regs regT = c.data.regs regT ∧ d.data.regs regQ = c.data.regs regQ)
    (hT : TailPre w eP eQ hb dst tD c) :
    Compile.QueryGN.DesFPreN w hb regC regQ regT tD eQ bs (execs qSeg3N d) := by
  have hPk := packBits_length_le hw eP; obtain ⟨⟨hTr, hW, _⟩, hQ0, _, hb0, _, _, hFit⟩ := hT
  obtain ⟨hm, hhp, hC, hT0, hQ⟩ := hd; obtain ⟨hHp3, hC3, hT3, hQ3, -, hM3⟩ := qSeg3N_exec d
  exact ⟨by rw [hQ3, hQ, hQ0], by rw [hT3, hT0, hQ, hTr, hQ0, hTl]; pm_omega, by rw [hM3, hm, hC3, hC, ← hsp]; exact hW,
    by rw [hC3, hC, hHp3, hT0, hTr, ← hsp]; pm_omega, hb0, by rw [hHp3, hC, hT0]; pm_omega, by rw [hHp3, hC, hT0, hTr]; exact hFit⟩

theorem queryTailN_at {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (WDom I)] [BitCodec (WPair I)]
    {w ext : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {p : RProg} {oG lG lD hb dst : ℕ} {tG tD : ℕ → ℕ}
    (hw : 0 < w) (g : I.Tag) (x : (I.dom g).denote) (a : (I.cod g).denote) (hA : A g x a)
    (hG : AGuardOKAt w M ext A g p oG lG regQ regC regT tG) (hS3 : BlockAt p (oG + lG) qSeg3N)
    {Keep : Fin numRegs → Prop} (hKfp : Keep regFp) {In : List Bool → (I.cod g).denote → Prop}
    (hD : DesFOKN (spec := wireSpec I) w M enc p (oG + (lG + 4)) lD hb regC regQ regT regX Keep (I.cod g) tD In)
    (hS4 : BlockAt p (oG + (lG + 4 + lD)) (storeSlot regX regD dst))
    (eP eQ bs : List Bool) (hIn : In bs a)
    (heP : eP = bEnc (⟨⟨g, x⟩, a⟩ : WPair I)) (heQ : eQ = bEnc (⟨g, x⟩ : WDom I)) (hsplit : eP = eQ ++ bs) :
    ∃ gK : RCfg → RCfg,
      BlockSpec (spec := wireSpec I) w M p oG (lG + 4 + lD + 3)
        (fun c => TailPre w eP eQ hb dst (tD bs.length) c ∧ Fits w (c.data.regs regC + eQ.length + ext))
        (fun c c' => c' = gK c ∧ TailPost w enc (I.cod g) a eP hb dst (tD bs.length) c c')
        (tG eP.length + 4 + tD bs.length + 3) (fun c => pure (some (gK c))) := by
  have hlen : eP.length = eQ.length + bs.length := by rw [hsplit, List.length_append]
  have hPk := packBits_length_le hw eP; obtain ⟨gG, hGB⟩ := hG x a (spec := wireSpec I); rw [← heP, ← heQ] at hGB
  have hG1 := block_mono (hGB.congr_f (f' := fun c => pure (some (gG c))) (fun _ _ => by simp only [hA, ↓reduceIte]))
    (Pre' := fun c => TailPre w eP eQ hb dst (tD bs.length) c ∧ Fits w (c.data.regs regC + eQ.length + ext))
    (Post' := fun c c' => (c' = gG c ∧ GuardKeep c c') ∧ TailPre w eP eQ hb dst (tD bs.length) c)
    (fun _ _ ⟨hc, hFext⟩ => ⟨hc.1, hc.2.1, hc.2.1 ▸ hFext⟩) (fun _ _ _ ⟨hc, _⟩ _ h => ⟨⟨h.1, h.2.2⟩, hc⟩) le_rfl
  have h12 := Compile.Templates.Common.det_seq hG1 (straight_spec (spec := wireSpec I) w M p qSeg3N (oG + lG) hS3)
    (fun _ _ _ _ ⟨⟨_, _, _, hhp, hC, hT, _⟩, ⟨hTl, _, _⟩, _, hC0, _, _, _, hFit⟩ => qSeg3N_safe _ (by pm_omega) (fits_mono hFit (by pm_omega)))
  obtain ⟨gD, hDB⟩ := hD eQ bs a hIn
  have h123 := Compile.Templates.Common.det_seq h12 hDB (fun c _ _ _ ⟨⟨⟨_, hm, _, hhp, hC, hT, hQ⟩, hTp⟩, _⟩ =>
    qSeg3N_desPre hw hsplit hlen ⟨hm, hhp, hC, hT, hQ⟩ hTp)
  have h1234 := Compile.Templates.Common.det_seq h123 (straight_spec (spec := wireSpec I) w M p (storeSlot regX regD dst) _ hS4)
    (fun c _ _ _ ⟨⟨⟨⟨_, _, hfp, _, _, _, _⟩, _, _, _, _, _, hfd, hFit⟩, _, _⟩, _, _, _, _, _, _, hK⟩ => by
      obtain ⟨-, -, -, -, hFp3, -⟩ := qSeg3N_exec (gG c); exact qSeg4_safe dst _ (by rw [hK _ hKfp, hFp3, hfp]; exact fits_mono hFit (by pm_omega)))
  refine ⟨_, block_mono h1234 (fun _ _ h => h) ?_ (by simp only [qSeg3N, storeSlot, List.length_cons, List.length_nil]; exact le_rfl)⟩
  rintro c c' - ⟨⟨⟨hTl, _, _⟩, _, _, _, hbhp, hfd, _⟩, _⟩ - ⟨⟨⟨⟨⟨-, hm, hfp, _, hC, hT, _⟩, -⟩, -, -⟩, -, hR, hle, hle', hbelow, -, hK⟩, rfl, -⟩
  obtain ⟨hHp3, hC3, hT3, -, hFp3, hM3⟩ := qSeg3N_exec (gG c); obtain ⟨hFp4, hHp4, hM4⟩ := qSeg4_exec dst (gD (execs qSeg3N (gG c)))
  have hfp3 : (gD (execs qSeg3N (gG c))).data.regs regFp = c.data.regs regFp := by rw [hK _ hKfp, hFp3, hfp]
  exact ⟨rfl, by rw [hFp4, hfp3], by rw [hHp4]; rw [hHp3, hC, hT] at hle; pm_omega, by rw [hHp4]; rw [hHp3, hC, hT, hTl] at hle'; pm_omega,
    by rw [hHp4, hM4, hfp3, Function.update_self]; exact Repr_update w enc (Or.inl (by pm_omega)) _ _ _ hR,
    fun i hi hne => by rw [hM4, hfp3, Function.update_of_ne hne, hbelow i (by rw [hHp3, hC, hT]; pm_omega), hM3, hm]⟩

private def QPreQ {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} (I : Iface S T)
    [BitCodec (WDom I)] (w stk hb dst tSx Y1 : ℕ) (g : I.Tag) (x : (I.dom g).denote) (c : RCfg) : Prop :=
  (∃ mem0, c.data.mem = writeWords mem0 (c.data.regs regHp) (packBits w (qEnc I g x))) ∧
  c.data.regs regQ = (qEnc I g x).length ∧ c.data.regs regC = c.data.regs regHp + (packBits w (qEnc I g x)).length ∧
  (qEnc I g x).length ≤ tSx ∧ (packBits w (qEnc I g x)).length ≤ tSx ∧
  0 < hb ∧ hb + stk ≤ c.data.regs regHp ∧ c.data.regs regFp + dst < hb ∧ Fits w (c.data.regs regHp + Y1)

private theorem qHead_to_preQ {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (WDom I)] {w stk hb dst room Y1 : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {g : I.Tag} {Δ : List (Ty S)} {offs : Slots} (S0 : NSerS w enc regQ stk (I.dom g) [])
    (x : (I.dom g).denote) (ρ' : _root_.ReductionDsl.Env Δ) (hroom : 0 < room) (hbits : S0.bits x = qEnc I g x)
    {c c₁ : RCfg} (hFP : FramePre w enc (.cons x ρ') offs hb dst room (stk + Y1) c)
    (hSP : SerFSPost regQ stk (SerKeepN regQ) (5 + S0.time x + 5) (fun n ws v => ws = packBits w (S0.bits v) ∧ n = (S0.bits v).length)
      x (execs (qSeg1S stk (offs.headD 0)) c) c₁) :
    QPreQ I w stk hb dst (5 + S0.time x + 5) Y1 g x c₁ ∧ c₁.data.regs regHp = c.data.regs regHp + stk := by
  obtain ⟨-, -, h0, hwin, hbhp, hfit, -⟩ := hFP; obtain ⟨ws, ⟨hws, hn⟩, hwsl, hW1, _, hcur, hhp, _, hKp⟩ := hSP
  obtain ⟨_, hC1, hHp1, hFp1, _⟩ := qSeg1S_exec stk (offs.headD 0) c; have hhp' : c₁.data.regs regHp = c.data.regs regHp + stk := hhp.trans hHp1
  rw [hbits] at hws hn; have hb_le := S0.bits_le_time x; rw [hbits] at hb_le
  exact ⟨⟨⟨c₁.data.mem, by rw [hhp', ← hC1, ← hws]; exact mem_eq_writeWords_self hW1⟩, hn, by rw [hcur, hC1, hhp', hws],
    by pm_omega, hws ▸ hwsl, h0, by rw [hhp']; pm_omega, by rw [hKp _ serKeepN_regFp_regQ, hFp1]; pm_omega,
    by rw [hhp', Nat.add_assoc]; exact hfit⟩, hhp'⟩

private theorem qQueryIn_eq {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (WDom I)] [BitCodec (WPair I)] {w stk hb dst tSx Y1 : ℕ} (hw : 0 < w)
    {g : I.Tag} {x : (I.dom g).denote}
    (hdec : BitCodec.decode (α := WDom I) (qEnc I g x) = some (⟨g, x⟩, []))
    {c : RCfg} (hQ : QPreQ I w stk hb dst tSx Y1 g x c) :
    queryIn (spec := wireSpec I) w c regHp regQ = some (⟨g, x⟩, []) := by
  obtain ⟨⟨_, hm⟩, hregQ, _⟩ := hQ
  unfold queryIn; rw [hm, unpackWords_writeWords_take _ _ _ (by rw [hregQ, ← packBits_length hw]), hregQ]
  obtain ⟨_, -, he⟩ := DslWordCodecProofs.packBits_spec hw (qEnc I g x)
  rw [he, List.take_left]; exact hdec

private theorem qCfg_tailPre {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (WDom I)] [BitCodec (WPair I)] {w stk hb dst tSx Y1 Lx ext tDa : ℕ}
    (hw : 0 < w) {g : I.Tag} {x : (I.dom g).denote} (a : (I.cod g).denote)
    {c : RCfg} (hQ : QPreQ I w stk hb dst tSx Y1 g x c)
    (hLa : (bEnc (⟨⟨g, x⟩, a⟩ : WPair I)).length ≤ Lx) (hY : 2 * tSx + Lx + ext + tDa ≤ Y1) :
    let qc := queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a
    TailPre w (bEnc (⟨⟨g, x⟩, a⟩ : WPair I)) (qEnc I g x) hb dst tDa qc ∧
    Fits w (qc.data.regs regC + (qEnc I g x).length + ext) := by
  obtain ⟨_, hregQ, hC, hqle, hle, h0, hbhp, hfd, hF⟩ := hQ
  have hPa := packBits_length_le hw (bEnc (⟨⟨g, x⟩, a⟩ : WPair I))
  have hne : ∀ i : Fin numRegs, i ≠ regT →
      (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a).data.regs i = c.data.regs i :=
    fun _ hi => queryCfg_regs_ne hi
  exact ⟨⟨⟨queryCfg_regs_outLen, by rw [hne regC fne]; exact wordsAt_writeWords _ _ _,
    by rw [hne regC fne]; exact fits_mono hF (by pm_omega)⟩,
    by rw [hne regQ fne]; exact hregQ, by rw [hne regC fne, hne regHp fne]; exact hC,
    h0, by rw [hne regHp fne]; pm_omega, by rw [hne regFp fne]; exact hfd,
    by rw [hne regC fne]; exact fits_mono hF (by pm_omega)⟩,
    by rw [hne regC fne]; exact fits_mono hF (by pm_omega)⟩

open Classical in
theorem queryPrimOKN_stk {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (WDom I)] [BitCodec (WPair I)]
    {w stk ext : ℕ} {M : RAMMacros} {enc : EncFn S}
    {A : AnsPred I} (hw : 0 < w) (g : I.Tag) (S0 : NSerS w enc regQ stk (I.dom g) [])
    {guardC desC : ℕ → RIs} {lG lD : ℕ} (hlG : ∀ o, (guardC o).length = lG) (hlD : ∀ o, (desC o).length = lD)
    {L LAns : (I.dom g).denote → ℕ} {tG tD : ℕ → ℕ} {KeepD : Fin numRegs → Prop} (hKD : KeepD regFp)
    (hbits : ∀ x, S0.bits x = bEnc (⟨g, x⟩ : WDom I))
    (hdec : ∀ x, BitCodec.decode (α := WDom I) (bEnc (⟨g, x⟩ : WDom I)) = some (⟨g, x⟩, []))
    (hG : ∀ (p : RProg) (o : ℕ), BlockAt p o (guardC o) → AGuardOKAt w M ext A g p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RProg) (o hb : ℕ), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w M enc p o lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ x y, A g x y → ∃ bs, In bs y ∧ bs.length ≤ LAns x ∧
      bEnc (⟨⟨g, x⟩, y⟩ : WPair I) = bEnc (⟨g, x⟩ : WDom I) ++ bs)
    (hL : ∀ x y, A g x y → (bEnc (⟨⟨g, x⟩, y⟩ : WPair I)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    let lS := 5 + S0.len + 5; let tS := fun x => 5 + S0.time x + 5
    PrimOKC (O := O) w M enc A (codeQueryNS stk (nwSerCodeS S0 regX) guardC desC lS lG)
      (lS + lG + lD + 14) 1 (fun _ => Comp.query g (.var .zero))
      (fun x => stk + 2 * tS x + L x + ext + tG (L x) + tD (LAns x) + 14) := by
  dsimp only; let lS := 5 + S0.len + 5; let tS : (I.dom g).denote → ℕ := fun x => 5 + S0.time x + 5
  let aEncI := @Compile.QueryG.aEnc S ι₀ T
  refine ⟨codeQueryNS_length (nwSerCodeS_length S0 regX) hlG hlD,
    fun Δ => ⟨fun ρ => stk + 2 * tS (envHead ρ) + L (envHead ρ) + ext + tG (L (envHead ρ)) + tD (LAns (envHead ρ)) + 14, fun _ _ => le_rfl, ?_⟩⟩
  intro p offs dst room o hroom hblk ρ hb; cases ρ with | cons x ρ' =>
  simp only [envHead_cons]
  obtain ⟨hB1, hBS, hIQ, hBG, hB3, hBD, hB4⟩ := codeQueryNS_parts (nwSerCodeS_length S0 regX) hlG hlD hblk
  let Y1 := 2 * tS x + L x + ext + tG (L x) + tD (LAns x) + 14; let Y := stk + Y1
  rw [show stk + 2 * tS x + L x + ext + tG (L x) + tD (LAns x) + 14 = Y by dsimp only [Y, Y1]; pm_omega]
  have key : ∀ a : (I.cod g).denote, ∃ bs : List Bool, A g x a → In bs a ∧ bs.length ≤ LAns x ∧ aEncI I g x a = qEnc I g x ++ bs :=
    fun a => if ha : A g x a then let ⟨bs, h⟩ := hsplitN x a ha; ⟨bs, fun _ => h⟩ else ⟨[], fun h => absurd h ha⟩
  choose bsf hbsf using key
  have keyK : ∀ a : (I.cod g).denote, ∃ gK : RCfg → RCfg, A g x a →
      BlockSpec (spec := wireSpec I) w M p (o + (6 + lS) + 1) (lG + 4 + lD + 3)
        (fun c => TailPre w (aEncI I g x a) (qEnc I g x) hb dst (tD (bsf a).length) c ∧ Fits w (c.data.regs regC + (qEnc I g x).length + ext))
        (fun c c' => c' = gK c ∧ TailPost w enc (I.cod g) a (aEncI I g x a) hb dst (tD (bsf a).length) c c')
        (tG (aEncI I g x a).length + 4 + tD (bsf a).length + 3) (fun c => pure (some (gK c))) := fun a =>
    if ha : A g x a then let ⟨hIn, _, hsp⟩ := hbsf a ha
      let ⟨gK, h⟩ := queryTailN_at hw g x a ha (hG p _ hBG) hB3 hKD (hD p _ hb hBD) hB4 _ _ _ hIn rfl rfl hsp; ⟨gK, fun _ => h⟩
    else ⟨id, fun h => absurd h ha⟩
  choose gK hgK using keyK
  obtain ⟨gHead, hHeadB⟩ := queryHeadS_det (spec := wireSpec I) (M := M) (hb := hb) (dst := dst)
    (room := room) (Y1 := Y1) hw S0 x ρ' (by dsimp only [Y1, tS]; pm_omega) hB1 hBS
  have hne : ∀ (c : RCfg) (a : (I.cod g).denote) (i : Fin numRegs), i ≠ regT →
      (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a).data.regs i = c.data.regs i := fun _ _ _ hi => queryCfg_regs_ne hi
  have hQT := Compile.QueryG.JSpec.queryThen (spec := wireSpec I) (o := o + (6 + lS)) (lK := lG + 4 + lD + 3)
    (t := 1 + tS x + L x + (tG (L x) + 4 + tD (LAns x) + 3)) (Pre := QPreQ I w stk hb dst (tS x) Y1 g x) (⟨g, x⟩ : (wireSpec I).Domain) regHp regQ regC regT hIQ
    (fun c ⟨_, hQ, _, _, hle, _, _, _, hF⟩ => by rw [hQ, ← packBits_length hw]; exact fits_mono hF (by dsimp only [Y1]; pm_omega))
    (fun c hQ => ⟨[], qQueryIn_eq hw (hdec x) hQ⟩)
    (fun a => A g x a)
    (fun c a ⟨_, _, hC, _, hle, _, _, _, hF⟩ ha => by
      have hLa := hL x a ha; have hPa := packBits_length_le hw (bEnc (⟨⟨g, x⟩, a⟩ : WPair I))
      have hWa := wordsFor_le_self hw (bEnc (⟨⟨g, x⟩, a⟩ : WPair I)).length
      exact ⟨fits_mono hF (by dsimp only [Y1]; pm_omega), fits_mono hF (by dsimp only [Y1]; pm_omega)⟩)
    (fun a ha => (JSpec.ofDet a (gK a) (hgK a ha)).mono (t' := tG (L x) + 4 + tD (LAns x) + 3) (fun _ h => h) (fun _ _ _ _ h => h)
      (by have h1 : tG (aEncI I g x a).length ≤ tG (L x) := hmG (hL x a ha); have h2 := hmD (hbsf a ha).2.1; pm_omega))
    (fun c a _ hQP ha => qCfg_tailPre hw a hQP (hL x a ha) (by have := hmD (hbsf a ha).2.1; dsimp only [Y1]; pm_omega))
    (fun c a hpc ⟨_, hQ, hC, hqle, hle, _, _, _, hF⟩ ha hok' Tm => by
      obtain ⟨gG, hGB⟩ := hG p _ hBG x a (spec := wireSpec I)
      exact runIn_none_of_block (hGB.congr_f (f' := fun _ => pure none) (fun _ _ => by simp only [ha, ↓reduceIte])) (by pm_omega) _
        (by simp only [queryCfg, hpc, lS]) ⟨⟨queryCfg_regs_outLen, by rw [hne c a regC fne]; exact wordsAt_writeWords _ _ _,
          by rw [hne c a regC fne]; exact hok'.2⟩, by rw [hne c a regQ fne]; exact hQ,
          by rw [hne c a regC fne, hne c a regQ fne, hQ]; exact fits_mono hF (by dsimp only [Y1]; pm_omega)⟩ Tm)
    (fun c ⟨_, hQ, _, _, hle, _⟩ => by rw [hQ, ← packBits_length hw]; pm_omega)
    (fun c a ⟨_, hQ, _, _, hle, _⟩ ha => by
      rw [hQ, ← packBits_length hw]; have hPa := packBits_length_le hw (bEnc (⟨⟨g, x⟩, a⟩ : WPair I)); have hLa := hL x a ha; pm_omega)
  have hAll := JSpec.bind (JSpec.ofDet x gHead hHeadB) (fun _ => hQT) (fun c _ _ _ _ _ ⟨_, hc₁, hFP, hSP⟩ =>
    hc₁ ▸ (qHead_to_preQ S0 x ρ' hroom (hbits x) hFP hSP).1)
  rw [show lS + lG + lD + 14 = (6 + lS) + (1 + (lG + 4 + lD + 3)) by pm_omega]
  refine ⟨_, fun c => by simp only [RamLib.Run.obind_pure_some]; exact guardRun_queryThen A g x (fun a => gK a (queryCfg (spec := wireSpec I) w (gHead c) regHp regQ regC regT ⟨g, x⟩ a)),
    hAll.mono (fun _ h => h.1) ?_ (by dsimp only [Y, Y1, tS]; pm_omega)⟩
  rintro c v c₂ _ ⟨_, _, -, ⟨-, hc₁, _, ws, ⟨hws, _⟩, hwsl, -, hBelow, hcur, hhp, -, hKp⟩, -, a, ha, -, hva, hc₂, hTfp, hTle, hTle', hTR, hTbelow⟩
  subst v; subst hc₁; obtain ⟨_, hC1, hHp1, hFp1, hM1⟩ := qSeg1S_exec stk (offs.headD 0) c; rw [hbits x] at hws
  have hfp : (gHead c).data.regs regFp = c.data.regs regFp := by rw [hKp _ serKeepN_regFp_regQ, hFp1]
  have hhp' : (gHead c).data.regs regHp = c.data.regs regHp + stk := hhp.trans hHp1
  have hcC : (gHead c).data.regs regC = c.data.regs regHp + stk + (packBits w (qEnc I g x)).length := by rw [hcur, hC1, hws]
  have hqfp := hne (gHead c) a regFp fne; have hqhp := hne (gHead c) a regHp fne; have hqC := hne (gHead c) a regC fne
  have := hL x a ha; have := hmD (hbsf a ha).2.1; have : (packBits w (qEnc I g x)).length ≤ tS x := hws ▸ hwsl
  dsimp only [aEncI, Compile.QueryG.aEnc] at hTle'
  exact ⟨⟨by rw [hTfp, hqfp, hfp], by rw [hqhp, hhp'] at hTle; pm_omega, by rw [hqC, hcC] at hTle'; dsimp only [Y, Y1]; pm_omega,
    by rwa [hqfp, hfp] at hTR, fun i hi hne' => by
      rw [hTbelow i (by rw [hqC, hcC]; pm_omega) (by rw [hqfp, hfp]; pm_omega)]
      show writeWords _ _ _ i = _; rw [writeWords_below _ _ _ (by rw [hcC]; pm_omega), hBelow i (by rw [hC1]; pm_omega), hM1]⟩,
    mem_gsupp_query A g x a ha⟩

end StackSer

section ActiveAndHonest

/-! ## 3. Active-tag query serializers (`AtomicPqxdhOp`, `SessOp`, `E2EKeyIndTag`, `E2ESessionTag`) -/

section ActiveQuerySer

/-- Depth-indexed upper bound on `noTblLen t π` and `(flatSer h13 t ht π).len`. -/
@[expose] def noTblLenB {S : Sig} : Ty S → Nat → Nat
  | .unit, _ => 0
  | .bool, d => 2 * d + 13
  | .nat, d => 2 * d + 53
  | .base _, d => 2 * d + 29
  | .opt t, d => 2 * d + 27 + noTblLenB t (d + 1)
  | .prod t u, d => noTblLenB t (d + 1) + noTblLenB u (d + 1)
  | .sum t u, d => 2 * d + 28 + noTblLenB t (d + 1) + noTblLenB u (d + 1)
  | .list t, d => 2 * d + 50 + noTblLenB t 0
  | .tbl _, _ => 0

private theorem noTblLen_le_B {S : Sig} : ∀ (t : Ty S) (π : List Bool), noTblLen t π ≤ noTblLenB t π.length
  | .unit, _ | .tbl _, _ => le_rfl
  | .bool, π | .nat, π | .base _, π => by have := navCode_length_le π; simp only [noTblLen, noTblLenB]; pm_omega
  | .opt t, π => by have := navCode_length_le π; have ih := noTblLen_le_B t (π ++ [false]); simp only [List.length_append, List.length_singleton] at ih; simp only [noTblLen, noTblLenB]; pm_omega
  | .prod t u, π => by have i1 := noTblLen_le_B t (π ++ [false]); have i2 := noTblLen_le_B u (π ++ [true]); simp only [List.length_append, List.length_singleton] at i1 i2; simp only [noTblLen, noTblLenB]; pm_omega
  | .sum t u, π => by have := navCode_length_le π; have i1 := noTblLen_le_B t (π ++ [true]); have i2 := noTblLen_le_B u (π ++ [true]); simp only [List.length_append, List.length_singleton] at i1 i2; simp only [noTblLen, noTblLenB]; pm_omega
  | .list t, π => by have := navCode_length_le π; have ih := noTblLen_le_B t []; simp only [List.length_nil] at ih; simp only [noTblLen, noTblLenB]; pm_omega

theorem sessFlatSer_len_le_B {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (ht : tyFlat t = true) (π : List Bool), (flatSer (w := w) h13 t ht π).len ≤ noTblLenB t π.length
  | .unit, _, _ => le_rfl
  | .bool, _, π => by have := navCode_length_le π; simp only [flatSer, nserBool, noTblLenB]; pm_omega
  | .nat, _, π => by have := navCode_length_le π; simp only [flatSer, nserNat, noTblLenB]; pm_omega
  | .base _, _, π => by have := navCode_length_le π; simp only [flatSer, nserBase, noTblLenB]; pm_omega
  | .opt t, ht, π => by have := navCode_length_le π; have ih := sessFlatSer_len_le_B (w := w) h13 t ht (π ++ [false]); simp only [List.length_append, List.length_singleton] at ih; simp only [flatSer, nserOpt, noTblLenB]; pm_omega
  | .prod t u, ht, π => by obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 ht; have i1 := sessFlatSer_len_le_B (w := w) h13 t h1 (π ++ [false]); have i2 := sessFlatSer_len_le_B (w := w) h13 u h2 (π ++ [true]); simp only [List.length_append, List.length_singleton] at i1 i2; simp only [flatSer, nserProd, noTblLenB]; pm_omega
  | .sum t u, ht, π => by obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 ht; have := navCode_length_le π; have i1 := sessFlatSer_len_le_B (w := w) h13 t h1 (π ++ [true]); have i2 := sessFlatSer_len_le_B (w := w) h13 u h2 (π ++ [true]); simp only [List.length_append, List.length_singleton] at i1 i2; simp only [flatSer, nserSum, noTblLenB]; pm_omega
  | .list _, ht, _ | .tbl _, ht, _ => Bool.noConfusion ht

/-- Depth-indexed upper bound on `noTblConst t π` and `flatTimeConst t π`. -/
@[expose] def noTblConstB {S : Sig} : Ty S → Nat → Nat
  | .unit, _ | .tbl _, _ => 0 | .bool, d => 2 * d + 13 | .nat, d => 2 * d + 42 | .base _, d => 2 * d + 18
  | .opt t, d => 2 * d + 19 + noTblConstB t (d + 1) | .prod t u, d => noTblConstB t (d + 1) + noTblConstB u (d + 1)
  | .sum t u, d => 2 * d + 20 + max (noTblConstB t (d + 1)) (noTblConstB u (d + 1)) | .list _, d => 2 * d + 27

theorem noTblConst_le_B {S : Sig} : ∀ (t : Ty S) (π : List Bool), noTblConst t π ≤ noTblConstB t π.length
  | .unit, _ | .tbl _, _ => le_rfl
  | .bool, π | .nat, π | .base _, π | .list _, π => by have := navCode_length_le π; simp only [noTblConst, noTblConstB]; pm_omega
  | .opt t, π => by have := navCode_length_le π; have ih := noTblConst_le_B t (π ++ [false]); simp only [List.length_append, List.length_singleton] at ih; simp only [noTblConst, noTblConstB]; pm_omega
  | .prod t u, π => by have i1 := noTblConst_le_B t (π ++ [false]); have i2 := noTblConst_le_B u (π ++ [true]); simp only [List.length_append, List.length_singleton] at i1 i2; simp only [noTblConst, noTblConstB]; pm_omega
  | .sum t u, π => by have := navCode_length_le π; have i1 := noTblConst_le_B t (π ++ [true]); have i2 := noTblConst_le_B u (π ++ [true]); simp only [List.length_append, List.length_singleton] at i1 i2; simp only [noTblConst, noTblConstB]; pm_omega

theorem flatTimeConst_le_B {S : Sig} : ∀ (t : Ty S) (π : List Bool), flatTimeConst t π ≤ noTblConstB t π.length
  | .unit, _ | .tbl _, _ => le_rfl | .list _, _ => Nat.zero_le _
  | .bool, π | .nat, π | .base _, π => by have := navCode_length_le π; simp only [flatTimeConst, noTblConstB]; pm_omega
  | .opt t, π => by have := navCode_length_le π; have ih := flatTimeConst_le_B t (π ++ [false]); simp only [List.length_append, List.length_singleton] at ih; simp only [flatTimeConst, noTblConstB]; pm_omega
  | .prod t u, π => by have i1 := flatTimeConst_le_B t (π ++ [false]); have i2 := flatTimeConst_le_B u (π ++ [true]); simp only [List.length_append, List.length_singleton] at i1 i2; simp only [flatTimeConst, noTblConstB]; pm_omega
  | .sum t u, π => by have := navCode_length_le π; have i1 := flatTimeConst_le_B t (π ++ [true]); have i2 := flatTimeConst_le_B u (π ++ [true]); simp only [List.length_append, List.length_singleton] at i1 i2; simp only [flatTimeConst, noTblConstB]; pm_omega

private theorem encode_nat_lt16_len {n : Nat} (hn : n < 16) : (bEnc n).length ≤ 10 := by
  rw [encode_nat_length]; have := (natToBits_length_le_iff 4 n).2 (by pm_omega); pm_omega

private theorem nserBranch_len_le {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerI w enc lenR t (π ++ [true])) (B : NSerI w enc lenR u (π ++ [true]))
    {la lb : Nat} (ha : A.len ≤ la) (hb : B.len ≤ lb) :
    (nserBranch h13 A B).len ≤ 2 * π.length + 4 + la + lb := by
  have := navCode_length_le π; rw [nserBranch_len]; pm_omega

private theorem nserBranch_time_le {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerI w enc lenR t (π ++ [true])) (B : NSerI w enc lenR u (π ++ [true]))
    {ca cb : Nat} (ha : ∀ a, A.time a ≤ 48 * (A.bits a).length + ca)
    (hb : ∀ b, B.time b ≤ 48 * (B.bits b).length + cb) (v : (Ty.sum t u).denote) :
    (nserBranch h13 A B).time v ≤
      48 * ((nserBranch h13 A B).bits v).length + (2 * π.length + 4 + max ca cb) := by
  have := navCode_length_le π
  cases v with
  | inl a => have := ha a; simp only [nserBranch_time_inl, nserBranch_bits_inl]; pm_omega
  | inr b => have := hb b; simp only [nserBranch_time_inr, nserBranch_bits_inr]; pm_omega

/-- `SmallP N` for `SessQuerySer.flatSer` (which includes `.nat` via `nserNat`). -/
theorem sp_sessFlatSer {S : Sig} [SigCodec S] {w N : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : tyFlat t = true) (π : List Bool) (o : Nat),
      o + (flatSer (w := w) h13 t h π).len ≤ N → SmallP N ((flatSer (w := w) h13 t h π).code o)
  | .base _, _, π, o, ho => by simp only [flatSer, nserBase, smallP_append] at ho ⊢; exact ⟨sp_navCode N π, trivial, sp_wrBlob lenR (by pm_omega)⟩
  | .unit, _, _, _, _ => trivial
  | .bool, _, π, o, ho => by simp only [flatSer, nserBool, smallP_append] at ho ⊢; exact ⟨sp_navCode N π, trivial, sp_putBit rC lenR false (by simp only [Bool.false_eq_true, ↓reduceIte]; pm_omega)⟩
  | .nat, _, π, o, ho => by simp only [flatSer, nserNat, smallP_append] at ho ⊢; exact ⟨sp_navCode N π, trivial, sp_wrNat lenR (by pm_omega)⟩
  | .opt t, h, π, o, ho => by
      simp only [flatSer, nserOpt, smallP_append] at ho ⊢
      refine ⟨sp_navCode N π, sp_iteC (lE := 12 + (flatSer (w := w) h13 t h (π ++ [false])).len) (lT := 12)
        (by rw [List.length_append, wrConst_length, (flatSer (w := w) h13 t h (π ++ [false])).code_length])
        (wrConst_length _ _ _) (by pm_omega) ?_ (sp_wrConst lenR false (by pm_omega))⟩
      rw [smallP_append]; exact ⟨sp_wrConst lenR true (by pm_omega), sp_sessFlatSer h13 t h (π ++ [false]) _ (by pm_omega)⟩
  | .prod t u, h, π, o, ho => by
      obtain ⟨ht, hu⟩ := Bool.and_eq_true_iff.1 h; simp only [flatSer, nserProd, smallP_append] at ho ⊢
      exact ⟨sp_sessFlatSer h13 t ht (π ++ [false]) o (by pm_omega), sp_sessFlatSer h13 u hu (π ++ [true]) _ (by pm_omega)⟩
  | .sum t u, h, π, o, ho => by
      obtain ⟨ht, hu⟩ := Bool.and_eq_true_iff.1 h
      exact sp_nserSum h13 (flatSer (w := w) h13 t ht (π ++ [true])) (flatSer (w := w) h13 u hu (π ++ [true]))
        (sp_sessFlatSer h13 t ht (π ++ [true])) (sp_sessFlatSer h13 u hu (π ++ [true])) o ho
  | .list _, h, _, _, _ | .tbl _, h, _, _, _ => Bool.noConfusion h

private theorem sp_sessPrefixedFlatSer {S : Sig} [SigCodec S] {w N : Nat} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (t : Ty S) (h : tyFlat t = true) (o : Nat)
    (ho : o + (prefixedFlatSer (w := w) h13 pre t h).len ≤ N) :
    SmallP N ((prefixedFlatSer (w := w) h13 pre t h).code o) := by
  simp only [prefixedFlatSer] at ho ⊢
  exact sp_nserPrefixed h13 pre (flatSer h13 t h []) o ho
    (sp_sessFlatSer h13 t h [] _ (by dsimp only [nserPrefixed] at ho; pm_omega))

/-! ### 3.1 `AtomicPqxdhOp` query serializers (11 handshake ops, wire prefix `[false, false]`) -/

/-- Constructor index (`0..10`) of `AtomicPqxdhOp` in `SignalPqxdh.PrimQuery`. -/
@[expose] def opToPTagIdx : AtomicPqxdhOp → Nat
  | .x25519 => 0 | .x25519Base => 1 | .isCanonical => 2 | .pow8 => 3
  | .sigPkGen => 4 | .sigSign => 5 | .sigVerify => 6 | .kemKeyGen => 7
  | .kemEncaps => 8 | .kemDecaps => 9 | .hkdfDerive96 => 10

theorem pqxdhOpDom_tyFlat {ℓ : ℕ} {Pt : Type} (o : AtomicPqxdhOp) :
    tyFlat (AtomicPqxdhOp.dom ℓ Pt o) = true := by cases o <;> rfl

section ActiveAtomicSer
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

/-- Native query serializer for `AtomicPqxdhOp` preceded by prefix `pre`. -/
@[expose] def pqxdhOpDomSer (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (o : AtomicPqxdhOp) :
    NSerI w (aEnc ℓ Pt) lenR (AtomicPqxdhOp.dom ℓ Pt o) [] :=
  prefixedFlatSer h13 (pre ++ bEnc (opToPTagIdx o)) (AtomicPqxdhOp.dom ℓ Pt o) (pqxdhOpDom_tyFlat o)

private theorem pqxdhOpDomSer_bits (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (o : AtomicPqxdhOp)
    (x : (AtomicPqxdhOp.dom ℓ Pt o).denote) :
    (pqxdhOpDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o).bits x = pre ++ bEnc (pqxdhQ ℓ Pt o x) := by
  rw [pqxdhOpDomSer, prefixedFlatSer_bits, List.append_assoc]; congr 1
  cases o with
  | x25519Base | isCanonical | pow8 | sigPkGen | kemKeyGen | hkdfDerive96 => rfl
  | x25519 | kemEncaps | kemDecaps => exact (List.append_assoc _ _ _).symm
  | sigSign | sigVerify =>
      show bEnc _ ++ (bEnc x.1 ++ (bEnc x.2.1 ++ bEnc x.2.2)) =
        ((bEnc _ ++ bEnc x.1) ++ bEnc x.2.1) ++ bEnc x.2.2
      simp only [opToPTagIdx, List.append_assoc]

private theorem sp_pqxdhOpDomSer {w N : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (o : AtomicPqxdhOp)
    (off : Nat) (ho : off + (pqxdhOpDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o).len ≤ N) :
    SmallP N ((pqxdhOpDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o).code off) :=
  sp_sessPrefixedFlatSer h13 _ _ _ off ho

theorem pqxdhOpDomSer_len_le (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (o : AtomicPqxdhOp) :
    (pqxdhOpDomSer (ℓ := ℓ) (Pt := Pt) w h13 [false, false] o).len ≤ 300 := by
  have hi : (bEnc (opToPTagIdx o)).length ≤ 10 := encode_nat_lt16_len (by cases o <;> exact nle)
  have hf := sessFlatSer_len_le_B (w := w) (S := atomicSig ℓ Pt) h13 (AtomicPqxdhOp.dom ℓ Pt o) (pqxdhOpDom_tyFlat o) []
  have hb : noTblLenB (AtomicPqxdhOp.dom ℓ Pt o) 0 ≤ 150 := by
    cases o <;> (dsimp only [AtomicPqxdhOp.dom, PB, B, PK, PtT, PU32, U32, U64, BV128, BV256, BV512, noTblLenB]; pm_omega)
  simp only [pqxdhOpDomSer, prefixedFlatSer, nserPrefixed, List.length_append, List.length_cons, List.length_nil] at hf ⊢; pm_omega

theorem pqxdhOpDomSer_time_le (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (o : AtomicPqxdhOp)
    (x : (AtomicPqxdhOp.dom ℓ Pt o).denote) :
    (pqxdhOpDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o).time x ≤
      48 * ((pqxdhOpDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o).bits x).length + 200 := by
  have ht := prefixedFlatSer_time_le (w := w) h13 (pre ++ bEnc (opToPTagIdx o)) (AtomicPqxdhOp.dom ℓ Pt o) (pqxdhOpDom_tyFlat o) x
  have hc1 := flatTimeConst_le_B (AtomicPqxdhOp.dom ℓ Pt o) []
  have hc2 : noTblConstB (AtomicPqxdhOp.dom ℓ Pt o) 0 ≤ 200 := by
    cases o <;> (dsimp only [AtomicPqxdhOp.dom, PB, B, PK, PtT, PU32, U32, U64, BV128, BV256, BV512, noTblConstB]; pm_omega)
  exact le_trans ht (by rw [pqxdhOpDomSer]; simp only [List.length_nil] at hc1; pm_omega)

end ActiveAtomicSer

/-! ### 3.2 Non-HMAC `SessOp` query serializers (25 flat + `.spqrChainAddEpoch` via `noTblSer`) -/

/-- Predicate excluding parametric `.sym (.hmacSha256Op _)`. -/
@[expose] def isNonHmacSessOp : SessOp → Bool
  | .sym (.hmacSha256Op _) => false | _ => true

theorem sessOpTagBits_len_le (o : SessOp) (ho : isNonHmacSessOp o = true) : (sessOpTagBits o).length ≤ 20 := by
  have hlt : ∀ a b, a < 16 → b < 16 → (bEnc a ++ bEnc b).length ≤ 20 := fun a b ha hb => by
    have := encode_nat_lt16_len ha; have := encode_nat_lt16_len hb; rw [List.length_append]; pm_omega
  rcases o with os | og | osp | _ | _ | oc | _
  · cases os <;> first | exact Bool.noConfusion ho | exact hlt 0 _ nle nle
  · exact hlt 1 _ nle (by cases og <;> exact nle)
  · exact hlt 2 _ nle (by cases osp <;> exact nle)
  · exact le_trans (encode_nat_lt16_len (n := 3) nle) nle
  · exact le_trans (encode_nat_lt16_len (n := 4) nle) nle
  · exact hlt 5 _ nle (by cases oc <;> exact nle)
  · exact le_trans (encode_nat_lt16_len (n := 6) nle) nle

private theorem sessDom_tyB (ℓ : ℕ) (Pt : Type) (o : SessOp) (ho : sessOpFlat o = true) (hnh : isNonHmacSessOp o = true) :
    noTblLenB (sessDomTy ℓ Pt o) 0 ≤ 1200 ∧ noTblConstB (sessDomTy ℓ Pt o) 0 ≤ 900 := by
  rcases o with os | og | osp | _ | _ | oc | _ <;> dsimp only [sessDomTy]
  · cases os <;> first | exact Bool.noConfusion hnh |
      (dsimp only [AtomicSymOp.dom, PB, B, PK, PU32, U8, U32, BV128, BV256,
        PlainT, signalHdrT, noTblLenB, noTblConstB]; exact ⟨nle, nle⟩)
  · cases og <;> (dsimp only [AtomicGroupOp.dom, PK, PtT, BV256, BV512, noTblLenB, noTblConstB]; exact ⟨nle, nle⟩)
  · cases osp <;> first | exact Bool.noConfusion ho |
      (dsimp only [AtomicSpqrKemOp.dom, B, U32, U64, BV256, spqrParamsT,
        spqrVnT, spqrDirT, spqrPrevEntryT,
        spqrEpochLinkT, spqrChainT, noTblLenB, noTblConstB]; exact ⟨nle, nle⟩)
  · dsimp only [PtT, noTblLenB, noTblConstB]; exact ⟨nle, nle⟩
  · dsimp only [PK, noTblLenB, noTblConstB]; exact ⟨nle, nle⟩
  · cases oc <;> (dsimp only [PK, noTblLenB, noTblConstB]; exact ⟨nle, nle⟩)
  · dsimp only [noTblLenB, noTblConstB]; exact ⟨nle, nle⟩

section ActiveSessAndChal
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

theorem sessDomSer_len_le (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (o : SessOp)
    (ho : sessOpFlat o = true) (hnh : isNonHmacSessOp o = true) :
    (sessDomSer (ℓ := ℓ) (Pt := Pt) w h13 [false, true] o ho).len ≤ 1500 := by
  have htag := sessOpTagBits_len_le o hnh; have hb := (sessDom_tyB ℓ Pt o ho hnh).1
  have hf := sessFlatSer_len_le_B (w := w) (S := atomicSig ℓ Pt) h13 (sessDomTy ℓ Pt o) (Native.SessQuerySer.sessDom_tyFlat o ho) []
  simp only [sessDomSer, prefixedFlatSer, nserPrefixed, List.length_append, List.length_cons, List.length_nil] at hf ⊢; pm_omega

theorem sessDomSer_time_le (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (o : SessOp)
    (ho : sessOpFlat o = true) (hnh : isNonHmacSessOp o = true) (x : (sessDomTy ℓ Pt o).denote) :
    (sessDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o ho).time x ≤
      48 * ((sessDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o ho).bits x).length + 900 := by
  have ht := prefixedFlatSer_time_le (w := w) h13 (pre ++ sessOpTagBits o) (sessDomTy ℓ Pt o) (Native.SessQuerySer.sessDom_tyFlat o ho) x
  have hc1 := flatTimeConst_le_B (sessDomTy ℓ Pt o) []; have hc2 := (sessDom_tyB ℓ Pt o ho hnh).2
  exact le_trans ht (by rw [sessDomSer]; simp only [List.length_nil] at hc1; pm_omega)

/-- Stack-allocated `NSerS` serializer (`stk = 6`) for `.spqr .spqrChainAddEpoch`. -/
@[expose] def spqrAddEpochSer (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) :
    NSerS w (aEnc ℓ Pt) lenR (noTblStk (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch))) (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)) [] :=
  nsersPrefixed h13 (pre ++ sessOpTagBits (.spqr .spqrChainAddEpoch))
    (noTblSer h13 (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)) (sessDom_noTbl (.spqr .spqrChainAddEpoch)) [])

private theorem spqrAddEpochSer_bits (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (x : (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)).denote) :
    (spqrAddEpochSer (ℓ := ℓ) (Pt := Pt) w h13 pre).bits x =
      pre ++ bEnc (⟨.spqr .spqrChainAddEpoch, sessDomIn ℓ Pt (.spqr .spqrChainAddEpoch) x⟩ : SessPrimQuery ℓ Pt) := by
  dsimp only [spqrAddEpochSer, nsersPrefixed]; rw [noTblSer_bits, sessDom_bitCodec, sessOpTagBits, List.append_assoc]; rfl

private theorem sp_spqrAddEpochSer {w N : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (off : Nat)
    (h16 : 16 ≤ N) (hoff : off + (spqrAddEpochSer (ℓ := ℓ) (Pt := Pt) w h13 pre).len ≤ N) :
    SmallP N ((spqrAddEpochSer (ℓ := ℓ) (Pt := Pt) w h13 pre).code off) := by
  have hstk : noTblStk (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)) ≤ N := by
    dsimp only [sessDomTy, AtomicSpqrKemOp.dom, spqrChainT, spqrEpochLinkT,
      spqrDirT, spqrPrevEntryT, spqrParamsT, U32, U64, B, BV256, noTblStk]; pm_omega
  dsimp only [spqrAddEpochSer, nsersPrefixed] at hoff ⊢; rw [noTblSer_len (w := w) h13] at hoff; rw [smallP_append]
  exact ⟨sp_wrConstSeq lenR _ off (by pm_omega), sp_noTblSer h13 _ (sessDom_noTbl (.spqr .spqrChainAddEpoch)) [] _ hstk (by pm_omega)⟩

theorem spqrAddEpochSer_len_le (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    (spqrAddEpochSer (ℓ := ℓ) (Pt := Pt) w h13 [false, true]).len ≤ 1800 := by
  have htag := sessOpTagBits_len_le (.spqr .spqrChainAddEpoch) rfl
  have h1 := noTblLen_le_B (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)) []
  have h2 : noTblLenB (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)) 0 ≤ 1500 := by
    dsimp only [sessDomTy, AtomicSpqrKemOp.dom, spqrChainT, spqrEpochLinkT,
      spqrDirT, spqrPrevEntryT, spqrParamsT, U32, U64, B, BV256, noTblLenB]; pm_omega
  dsimp only [spqrAddEpochSer, nsersPrefixed]; rw [noTblSer_len (w := w) h13, List.length_append]
  simp only [List.length_cons, List.length_nil] at h1 ⊢; pm_omega

private theorem noTblTightSlope_list_le {S : Sig} (t : Ty S) {s c : ℕ} (hs : noTblTightSlope t ≤ s) (hc : noTblConst t [] ≤ c) :
    noTblTightSlope (.list t) ≤ max s ((s * minSerBits t + (c + 32) + minSerBits t) / (minSerBits t + 1)) :=
  max_le (le_trans hs (Nat.le_max_left _ _))
    (le_trans (Nat.div_le_div_right (by have := Nat.mul_le_mul_right (minSerBits t) hs; pm_omega)) (Nat.le_max_right _ _))

private theorem spqrAddEpochSer_time_le (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (x : (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)).denote) :
    (spqrAddEpochSer (ℓ := ℓ) (Pt := Pt) w h13 pre).time x ≤
      160 * ((spqrAddEpochSer (ℓ := ℓ) (Pt := Pt) w h13 pre).bits x).length + 2500 := by
  have ht := noTblSer_time_le_tight (w := w) h13 (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)) (sessDom_noTbl _) [] x
  have hcB : ∀ (t : Ty (atomicSig ℓ Pt)), noTblConst t [] ≤ noTblConstB t 0 := fun t => noTblConst_le_B t []
  have hP : ∀ (t u : Ty (atomicSig ℓ Pt)), noTblTightSlope (.prod t u) = max (noTblTightSlope t) (noTblTightSlope u) := fun _ _ => rfl
  have hO : ∀ (t : Ty (atomicSig ℓ Pt)), noTblTightSlope (.opt t) = noTblTightSlope t := fun _ => rfl
  have hBs : ∀ (b : (atomicSig ℓ Pt).Base), noTblTightSlope (.base b) = 48 := fun _ => rfl
  have cLink : noTblConst (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)) [] ≤ 275 :=
    le_trans (hcB _) (by dsimp only [spqrEpochLinkT, spqrDirT, spqrPrevEntryT, U32, B, BV256, noTblConstB]; exact nle)
  have cPrev : noTblConst (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)) [] ≤ 50 :=
    le_trans (hcB _) (by dsimp only [spqrPrevEntryT, U32, B, BV256, noTblConstB]; exact nle)
  have sPrevList : noTblTightSlope (.list (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt))) ≤ 82 :=
    le_trans (noTblTightSlope_list_le (s := 48) _ (by unfold spqrPrevEntryT U32 BV256; simp only [hP, hBs]; exact nle) cPrev)
      (by dsimp only [spqrPrevEntryT, U32, BV256, minSerBits]; exact nle)
  have sDir : noTblTightSlope (spqrDirT (ℓ := ℓ) (Pt := Pt)) ≤ 82 := by unfold spqrDirT U32 B; simp only [hP, hBs]; pm_omega
  have sLinkList : noTblTightSlope (.list (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))) ≤ 160 :=
    le_trans (noTblTightSlope_list_le (s := 82) _ (by unfold spqrEpochLinkT; simp only [hP, hO]; exact max_le sDir sDir) cLink)
      (by dsimp only [spqrEpochLinkT, spqrDirT, U32, B, minSerBits]; exact nle)
  have sParams : noTblTightSlope (spqrParamsT (ℓ := ℓ) (Pt := Pt)) ≤ 48 := by unfold spqrParamsT U32; simp only [hP, hBs]; exact nle
  have sChain : noTblTightSlope (spqrChainT (ℓ := ℓ) (Pt := Pt)) ≤ 160 := by unfold spqrChainT U32 U64 B; simp only [hP, hO, hBs]; pm_omega
  have hc1 : noTblTightSlope (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)) ≤ 160 := by unfold sessDomTy AtomicSpqrKemOp.dom U32; simp only [hP, hO, hBs]; pm_omega
  have hc2 : noTblConst (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)) [] ≤ 2500 :=
    le_trans (hcB _) (by dsimp only [sessDomTy, AtomicSpqrKemOp.dom, spqrChainT, spqrEpochLinkT,
      spqrDirT, spqrPrevEntryT, spqrParamsT, U32, U64, B, BV256, noTblConstB]; exact nle)
  dsimp only [spqrAddEpochSer, nsersPrefixed]; simp only [List.length_append]
  have hmul := Nat.mul_le_mul_right (((noTblSer (w := w) h13 (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)) (sessDom_noTbl _) []).bits x).length) hc1
  pm_omega

/-! ### 3.3 `KeyIndQuery S` challenger serializer (`E2EKeyIndTag.keyInd`, `stk = 0`) -/

/-- Prefixed flat arm serializer over `atomicSig ℓ Pt`. -/
@[expose] def compIdxFlatArm (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (idx : Nat)
    (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t = true) {π : List Bool} : NSerI w (aEnc ℓ Pt) lenR t π :=
  nserPrefixed h13 (pre ++ bEnc idx) (flatSer h13 t ht π)

private theorem sp_compIdxFlatArm {w N : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (idx : Nat)
    (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t = true) {π : List Bool} (o : Nat)
    (ho : o + (compIdxFlatArm (ℓ := ℓ) (Pt := Pt) w h13 pre idx t ht (π := π)).len ≤ N) :
    SmallP N ((compIdxFlatArm (ℓ := ℓ) (Pt := Pt) w h13 pre idx t ht (π := π)).code o) := by
  simp only [compIdxFlatArm] at ho ⊢
  exact sp_nserPrefixed h13 _ _ o ho (sp_sessFlatSer h13 t ht π _ (by dsimp only [nserPrefixed] at ho; pm_omega))

theorem compIdxFlatArm_len_le (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) {idx : Nat}
    (hidx : idx < 16) (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t = true) (π : List Bool) :
    (compIdxFlatArm (ℓ := ℓ) (Pt := Pt) w h13 pre idx t ht (π := π)).len ≤ 12 * pre.length + 120 + noTblLenB t π.length := by
  have := encode_nat_lt16_len hidx; have := sessFlatSer_len_le_B (w := w) h13 t ht π
  simp only [compIdxFlatArm, nserPrefixed, List.length_append]; pm_omega

private theorem compIdxFlatArm_time_le (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (idx : Nat)
    (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t = true) (π : List Bool) (v : t.denote) :
    (compIdxFlatArm (ℓ := ℓ) (Pt := Pt) w h13 pre idx t ht (π := π)).time v ≤
      48 * ((compIdxFlatArm (ℓ := ℓ) (Pt := Pt) w h13 pre idx t ht (π := π)).bits v).length + noTblConstB t π.length := by
  have := flatSer_time_le (w := w) h13 t ht π v; have := flatTimeConst_le_B t π
  simp only [compIdxFlatArm, nserPrefixed, List.length_append]; pm_omega

/-- Native exact-bit serializer for `sidT S` (`SessionId S`) at path `π` with prefix `pre`. -/
@[expose] def sidChalSer (S : SignalPqxdh.Setup) (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (π : List Bool) : NSerI w (aEnc ℓ Pt) lenR (sidT (ℓ := ℓ) (Pt := Pt) S) π :=
  nserBranch h13 (compIdxFlatArm w h13 pre 0 (.prod (FinT S.N_id) (FinT S.N_send_opk)) rfl)
    (nserBranch h13 (compIdxFlatArm w h13 pre 1 (.prod (FinT S.N_id) (FinT S.N_send_no_opk)) rfl)
      (nserBranch h13 (compIdxFlatArm w h13 pre 2 (.prod (FinT S.N_id) (.prod (FinT S.N_recv) (FinT S.N_opk))) rfl)
        (compIdxFlatArm w h13 pre 3 (.prod (FinT S.N_id) (.prod (FinT S.N_recv) (FinT S.N_no_opk))) rfl)))

theorem sidChalSer_bits (S : SignalPqxdh.Setup) (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (π : List Bool) (v : (sidT (ℓ := ℓ) (Pt := Pt) S).denote) :
    (sidChalSer (ℓ := ℓ) (Pt := Pt) S w h13 pre π).bits v = pre ++ bEnc (sidOfV (ℓ := ℓ) (Pt := Pt) v) := by
  rcases v with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
    (delta SignalPqxdh.NativeCodecs.instBitCodecSessionId
     dsimp only [sidChalSer, nserBranch, nserBranchBits, compIdxFlatArm, nserPrefixed, sidOfV, flatSer,
       nserProd, nserNat, SignalPqxdh.NativeCodecs.enc]; simp only [List.append_assoc]; rfl)

theorem sp_sidChalSer (S : SignalPqxdh.Setup) {w N : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (π : List Bool) (o : Nat) (ho : o + (sidChalSer (ℓ := ℓ) (Pt := Pt) S w h13 pre π).len ≤ N) :
    SmallP N ((sidChalSer (ℓ := ℓ) (Pt := Pt) S w h13 pre π).code o) := by
  unfold sidChalSer at ho ⊢; revert o ho
  repeat (refine sp_nserBranch h13 _ _ (sp_compIdxFlatArm h13 pre _ _ rfl) ?_)
  exact sp_compIdxFlatArm h13 pre 3 _ rfl

theorem sidChalSer_len_le (S : SignalPqxdh.Setup) (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) {π : List Bool} (hπ : π.length ≤ 14) :
    (sidChalSer (ℓ := ℓ) (Pt := Pt) S w h13 pre π).len ≤ 48 * pre.length + 1600 := by
  unfold sidChalSer
  have a := fun (idx : Nat) (hi : idx < 16) t ht π' => compIdxFlatArm_len_le (ℓ := ℓ) (Pt := Pt) w h13 pre hi t ht π'
  refine le_trans (nserBranch_len_le h13 _ _ (a 0 nle _ rfl _) (nserBranch_len_le h13 _ _ (a 1 nle _ rfl _)
    (nserBranch_len_le h13 _ _ (a 2 nle _ rfl _) (a 3 nle _ rfl _)))) ?_
  simp only [List.length_append, List.length_singleton, FinT, noTblLenB]; pm_omega

theorem sidChalSer_time_le (S : SignalPqxdh.Setup) (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) {π : List Bool} (hπ : π.length ≤ 14) (v : (sidT (ℓ := ℓ) (Pt := Pt) S).denote) :
    (sidChalSer (ℓ := ℓ) (Pt := Pt) S w h13 pre π).time v ≤
      48 * ((sidChalSer (ℓ := ℓ) (Pt := Pt) S w h13 pre π).bits v).length + 400 := by
  unfold sidChalSer
  have a := fun (idx : Nat) t ht π' => compIdxFlatArm_time_le (ℓ := ℓ) (Pt := Pt) w h13 pre idx t ht π'
  refine le_trans (nserBranch_time_le h13 _ _ (a 0 _ rfl _) (nserBranch_time_le h13 _ _ (a 1 _ rfl _)
    (nserBranch_time_le h13 _ _ (a 2 _ rfl _) (a 3 _ rfl _))) v) ?_
  simp only [List.length_append, List.length_singleton, FinT, noTblConstB]; pm_omega

/-- Native exact-bit serializer for `keyIndQT S` (`KeyIndQuery S`) at root `[]` with prefix `pre`. -/
@[expose] def keyIndChalSer (S : SignalPqxdh.Setup) (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) : NSerI w (aEnc ℓ Pt) lenR (keyIndQT (ℓ := ℓ) (Pt := Pt) S) [] :=
  nserBranch h13 (compIdxFlatArm w h13 pre 0 (FinT S.N_id) rfl)
    (nserBranch h13 (compIdxFlatArm w h13 pre 1 (FinT S.N_id) rfl)
      (nserBranch h13 (compIdxFlatArm w h13 pre 2 (.prod (FinT S.N_id) (FinT S.N_recv)) rfl)
        (nserBranch h13 (compIdxFlatArm w h13 pre 3 (.prod (FinT S.N_id) (.prod (FinT S.N_recv) (FinT S.N_opk))) rfl)
          (nserBranch h13 (compIdxFlatArm w h13 pre 4 (.prod (FinT S.N_id) (.prod (FinT S.N_send_opk) bundleT)) rfl)
            (nserBranch h13 (compIdxFlatArm w h13 pre 5 (.prod (FinT S.N_id) (.prod (FinT S.N_send_no_opk) bundleT)) rfl)
              (nserBranch h13 (compIdxFlatArm w h13 pre 6 (.prod (FinT S.N_id) (.prod (FinT S.N_recv) (.prod (FinT S.N_opk) hdrT))) rfl)
                (nserBranch h13 (compIdxFlatArm w h13 pre 7 (.prod (FinT S.N_id) (.prod (FinT S.N_recv) (.prod (FinT S.N_no_opk) hdrT))) rfl)
                  (nserBranch h13 (sidChalSer S w h13 (pre ++ bEnc (8 : Nat)) _)
                    (nserBranch h13 (compIdxFlatArm w h13 pre 9 (PB 192) rfl)
                      (nserBranch h13 (compIdxFlatArm w h13 pre 10 .unit rfl)
                        (nserBranch h13 (sidChalSer S w h13 (pre ++ bEnc (11 : Nat)) _)
                          (nserBranch h13 (compIdxFlatArm w h13 pre 12 (PB 32) rfl)
                            (compIdxFlatArm w h13 pre 13 (.prod (FinT S.N_id) (FinT S.N_recv)) rfl)))))))))))))

theorem keyIndChalSer_bits (S : SignalPqxdh.Setup) (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (v : (keyIndQT (ℓ := ℓ) (Pt := Pt) S).denote) :
    (keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w h13 pre).bits v = pre ++ bEnc (keyIndQdec (ℓ := ℓ) (Pt := Pt) v) := by
  have hBnd : ∀ π b, (flatSer (w := w) h13 (bundleT (ℓ := ℓ) (Pt := Pt)) rfl π).bits b = bEnc (bundleOfV (ℓ := ℓ) (Pt := Pt) b) :=
    fun _ b => (flatSer_bits _ _ _ _ b).trans (bundle_bits_eq b)
  have hHdr : ∀ π h, (flatSer (w := w) h13 (hdrT (ℓ := ℓ) (Pt := Pt)) rfl π).bits h = bEnc (hdrOfV (ℓ := ℓ) (Pt := Pt) h) :=
    fun _ h => (flatSer_bits _ _ _ _ h).trans (hdr_bits_eq h)
  rcases v with _ | _ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | _ | _ | ⟨⟩ | _ | _ | ⟨_, _⟩
  all_goals (delta SignalPqxdh.NativeCodecs.instBitCodecKeyIndQuery; dsimp only [keyIndChalSer, nserBranch, nserBranchBits, compIdxFlatArm, nserPrefixed, keyIndQdec, SignalPqxdh.NativeCodecs.enc])
  any_goals (rw [sidChalSer_bits, List.append_assoc])
  any_goals (dsimp only [flatSer, FinT, PB, nserProd, nserNat, nserBase, nserUnit]; simp only [List.append_assoc, List.append_nil]; rfl)
  · exact (by change (pre ++ bEnc (4 : Nat)) ++ (_ ++ (_ ++ (flatSer h13 _ rfl _).bits _)) = _; rw [hBnd]; simp only [List.append_assoc]; rfl)
  · exact (by change (pre ++ bEnc (5 : Nat)) ++ (_ ++ (_ ++ (flatSer h13 _ rfl _).bits _)) = _; rw [hBnd]; simp only [List.append_assoc]; rfl)
  · exact (by change (pre ++ bEnc (6 : Nat)) ++ (_ ++ (_ ++ (_ ++ (flatSer h13 _ rfl _).bits _))) = _; rw [hHdr]; simp only [List.append_assoc]; rfl)
  · exact (by change (pre ++ bEnc (7 : Nat)) ++ (_ ++ (_ ++ (_ ++ (flatSer h13 _ rfl _).bits _))) = _; rw [hHdr]; simp only [List.append_assoc]; rfl)
  · exact List.append_nil _

theorem sp_keyIndChalSer (S : SignalPqxdh.Setup) {w N : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (o : Nat) (ho : o + (keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w h13 pre).len ≤ N) :
    SmallP N ((keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w h13 pre).code o) := by
  unfold keyIndChalSer at ho ⊢; revert o ho
  repeat (refine sp_nserBranch h13 _ _ ?_ ?_; first | exact sp_compIdxFlatArm h13 pre _ _ rfl | exact sp_sidChalSer S h13 _ _)
  exact sp_compIdxFlatArm h13 pre 13 _ rfl

theorem keyIndChalSer_len_le (S : SignalPqxdh.Setup) (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    (keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w h13 [true]).len ≤ 12000 := by
  unfold keyIndChalSer
  have a := fun (idx : Nat) (hi : idx < 16) t ht π' => compIdxFlatArm_len_le (ℓ := ℓ) (Pt := Pt) w h13 [true] hi t ht π'
  have sB := fun (n : Nat) (hn : n < 16) (π' : List Bool) (hπ : π'.length ≤ 14) =>
    le_trans (sidChalSer_len_le (ℓ := ℓ) (Pt := Pt) S w h13 ([true] ++ bEnc n) hπ)
      (by have := encode_nat_lt16_len hn; simp only [List.length_append, List.length_cons, List.length_nil]; pm_omega : _ ≤ 2128)
  apply le_trans
  · repeat' (apply nserBranch_len_le h13; first | exact a _ nle _ rfl _ | exact sB _ nle _ nle)
    exact a 13 nle _ rfl _
  · dsimp only [List.length_append, List.length_cons, List.length_nil, FinT, bundleT, hdrT, PB, PK, PU32, B, noTblLenB]; exact nle

theorem keyIndChalSer_time_le (S : SignalPqxdh.Setup) (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (v : (keyIndQT (ℓ := ℓ) (Pt := Pt) S).denote) :
    (keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w h13 pre).time v ≤
      48 * ((keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w h13 pre).bits v).length + 1200 := by
  unfold keyIndChalSer
  have a := fun (idx : Nat) t ht π' => compIdxFlatArm_time_le (ℓ := ℓ) (Pt := Pt) w h13 pre idx t ht π'
  apply le_trans
  · revert v
    repeat' (apply nserBranch_time_le h13; first | exact a _ _ rfl _ | exact sidChalSer_time_le S w h13 _ nle)
    exact a 13 _ rfl _
  · simp only [List.length_append, List.length_cons, List.length_nil]
    dsimp only [FinT, bundleT, hdrT, PB, PK, PU32, B, noTblConstB]; exact Nat.add_le_add_left nle _

end ActiveSessAndChal

/-! ### 3.4 `SessG ℓ` challenger serializer (`E2ESessionTag`, `stk = 0`) -/

@[expose] def e2eSessChalPrefix : E2ESessionTag → List Bool
  | .tr => [false, false, false, false] | .ch => [false, false, false, true]
  | .dl => [false, false, true] | .ij => [false, true] | .cr => [true]

theorem e2eSessDom_tyFlat {ℓ : ℕ} {Pt : Type} (g : E2ESessionTag) :
    tyFlat ((e2eSessionTargetIface ℓ Pt).dom g) = true := by cases g <;> rfl

section ActiveE2ESessChal
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

@[expose] def e2eSessChalSer (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (g : E2ESessionTag) :
    NSerI w (aEnc ℓ Pt) lenR ((e2eSessionTargetIface ℓ Pt).dom g) [] :=
  prefixedFlatSer h13 (pre ++ e2eSessChalPrefix g) ((e2eSessionTargetIface ℓ Pt).dom g) (e2eSessDom_tyFlat g)

theorem e2eSessChalSer_bits (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (g : E2ESessionTag)
    (x : ((e2eSessionTargetIface ℓ Pt).dom g).denote) :
    (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g).bits x = pre ++ bEnc (e2eSessionToQ ℓ Pt g x : (SessG ℓ).Domain) := by
  rw [e2eSessChalSer, prefixedFlatSer_bits, List.append_assoc]; congr 1
  cases g
  · rcases x with ⟨p, _, _⟩; exact congrArg (_ ++ ·) (congrArg (· ++ _) (encode_boolToParty p).symm)
  · rcases x with ⟨p, _, _, _⟩; exact congrArg (_ ++ ·) (congrArg (· ++ _) (encode_boolToParty p).symm)
  · rcases x with ⟨p, _⟩; exact congrArg (_ ++ ·) (congrArg (· ++ _) (encode_boolToParty p).symm)
  · rcases x with ⟨p, _⟩; exact congrArg (_ ++ ·) (congrArg (· ++ _) (encode_boolToParty p).symm)
  · exact congrArg (e2eSessChalPrefix .cr ++ ·) (encode_boolToParty x).symm

theorem sp_e2eSessChalSer {w N : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (g : E2ESessionTag)
    (o : Nat) (ho : o + (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g).len ≤ N) :
    SmallP N ((e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g).code o) := sp_sessPrefixedFlatSer h13 _ _ _ o ho

theorem e2eSessChalSer_len_le (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (g : E2ESessionTag) :
    (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w h13 [true] g).len ≤ 300 := by
  have hf := sessFlatSer_len_le_B (w := w) (S := atomicSig ℓ Pt) h13 ((e2eSessionTargetIface ℓ Pt).dom g) (e2eSessDom_tyFlat g) []
  cases g <;> (simp only [e2eSessChalSer, prefixedFlatSer, nserPrefixed, e2eSessChalPrefix,
    e2eSessionTargetIface, PlainT, BV512, B, List.length_append, List.length_cons, List.length_nil, noTblLenB] at hf ⊢; pm_omega)

theorem e2eSessChalSer_time_le (w : Nat) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (g : E2ESessionTag)
    (x : ((e2eSessionTargetIface ℓ Pt).dom g).denote) :
    (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g).time x ≤
      48 * ((e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g).bits x).length + 200 := by
  have ht := prefixedFlatSer_time_le (w := w) h13 (pre ++ e2eSessChalPrefix g) ((e2eSessionTargetIface ℓ Pt).dom g) (e2eSessDom_tyFlat g) x
  have hc1 := flatTimeConst_le_B ((e2eSessionTargetIface ℓ Pt).dom g) []
  cases g <;> (rw [e2eSessChalSer]; dsimp only [e2eSessionTargetIface, PlainT, BV512, B, List.length_nil, noTblConstB] at hc1 ht ⊢; pm_omega)

end ActiveE2ESessChal

end ActiveQuerySer

/-! ## 4. Dynamic Zero-Touch Answer Guard & Assembled `QueryCode`s (`compKindIface`, `prefixLiftIface`) -/

section QueryAssembly

/-- **7-instruction zero-touching query-dynamic answer-length guard (`|bs| ≤ |encode q| + cap`):**
checks `outLen - qlen ≤ qlen + cap` and halts with `rD := 0; .halt rD rD` on over-budget answers. -/
@[expose] def dynLenGuardBlk (cap o : ℕ) : RIs :=
  [.bin .sub rD regT regQ, .const rX cap, .bin .add rX rX regQ,
   .branch (.lt rX rD) (o + 5), .jump (o + 7), .const rD 0, .halt rD rD]

theorem dynLenGuardBlk_length (cap o : ℕ) : (dynLenGuardBlk cap o).length = 7 := rfl

private def dynLenGuardExit (cap o : ℕ) (c : RCfg) : RCfg :=
  let c₁ := adv c (c.data.set rD (c.data.regs regT - c.data.regs regQ)) c.touched
  let c₂ := adv c₁ (c₁.data.set rX cap) c₁.touched
  let c₃ := adv c₂ (c₂.data.set rX (cap + c.data.regs regQ)) c₂.touched
  goto (goto c₃ (o + 4)) (o + 7)

open Classical in
theorem dynLenGuardOKAt {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (WDom I)] [BitCodec (WPair I)] {w cap : ℕ} {M : RAMMacros} {A : AnsPred I} (_hw : 0 < w)
    (g : I.Tag) (ansLen : (I.dom g).denote → (I.cod g).denote → ℕ)
    (hA : ∀ x y, A g x y ↔ ansLen x y ≤ (bEnc (⟨g, x⟩ : WDom I)).length + cap)
    (hsplit : ∀ x y, (bEnc (⟨⟨g, x⟩, y⟩ : WPair I)).length = (bEnc (⟨g, x⟩ : WDom I)).length + ansLen x y)
    {p : RProg} {o : ℕ} (hblk : BlockAt p o (dynLenGuardBlk cap o)) :
    AGuardOKAt w M cap A g p o 7 regQ regC regT (fun _ => 6) :=
  lenGuardOKAt_of (k := 3) g (dynLenGuardExit cap o) (fun x y {_ _ _ _} c Tm hpc ⟨hlen, _, _⟩ hq hFext hTm => by
    have hd0 : c.data.regs regT - c.data.regs regQ = ansLen x y := by have := hsplit x y; rw [hlen, hq]; pm_omega
    have hi0 : p[o]? = some (.bin .sub rD regT regQ) := blockAt_get0 hblk
    by_cases hfit : Fits w (RAMBinOp.sub.eval (c.data.regs regT) (c.data.regs regQ))
    · set c₁ := adv c (c.data.set rD (RAMBinOp.sub.eval (c.data.regs regT) (c.data.regs regQ))) c.touched
      set c₂ := adv c₁ (c₁.data.set rX cap) c₁.touched
      have hc₂ : c₂.data.regs rX = cap ∧ c₂.data.regs regQ = c.data.regs regQ := by ram_fast [c₂, c₁]
      have hfitAdd : Fits w (RAMBinOp.add.eval (c₂.data.regs rX) (c₂.data.regs regQ)) := by
        rw [RAMBinOp.eval, hc₂.1, hc₂.2]; exact fits_mono hFext (by pm_omega)
      set c₃ := adv c₂ (c₂.data.set rX (RAMBinOp.add.eval (c₂.data.regs rX) (c₂.data.regs regQ))) c₂.touched
      rw [runIn_next (by simp only [InR]; pm_omega) (by pm_omega) (ramStep_bin w M p c .sub rD regT regQ (hpc ▸ hi0) hfit) (by simp only [adv]),
        runIn_next (by simp only [InR, c₁, adv_pc]; pm_omega) (by simp only [c₁, adv]; pm_omega)
          (ramStep_const w M p c₁ rX cap (by simp only [c₁, adv_pc, hpc]; exact blockAt_get hblk 1) (fits_mono hFext (by pm_omega))) (by simp only [adv]),
        runIn_next (by simp only [InR, c₂, c₁, adv_pc]; pm_omega) (by simp only [c₂, c₁, adv]; pm_omega)
          (ramStep_bin w M p c₂ .add rX rX regQ (by simp only [c₂, c₁, adv_pc, hpc, Nat.add_assoc]; exact blockAt_get hblk 2) hfitAdd) (by simp only [adv])]
      have h3 : goto (goto c₃ (o + 3 + 1)) (o + 3 + 4) = dynLenGuardExit cap o c := by
        simp only [dynLenGuardExit, c₃, RAMBinOp.eval, hc₂.1, hc₂.2]; rfl
      rw [← h3]
      exact lenGuardTail_run (k := 3) c₃ (A g x y) (by rw [hA x y]; ram_h [hd0, hq] [c₃, c₂, c₁]; pm_omega)
        (by simp only [c₃, c₂, c₁, adv_pc, hpc]) (by simp only [c₃, c₂, c₁, adv]; pm_omega)
        (blockAt_get hblk 3) (blockAt_get hblk 4) (blockAt_get hblk 5) (blockAt_get hblk 6)
    · have hAy : ¬ A g x y := fun hAy => hfit (by
        have := (hA x y).1 hAy; rw [← hq] at this; simp only [RAMBinOp.eval, hd0]; exact fits_mono hFext (by pm_omega))
      simp only [hAy, ite_false]; exact runIn_bin_fault (by simp only [InR]; pm_omega) (by pm_omega) (hpc ▸ hi0) hfit)
    (fun c => ⟨by simp only [dynLenGuardExit, goto_pc], by simp only [dynLenGuardExit, goto, adv], rfl,
      (by ram_fast [dynLenGuardExit]), by simp only [dynLenGuardExit, goto, adv]; pm_omega⟩)

/-! ### 4.1 Exact sigma-split & answer-layout bridges on `MPrimG ℓ Pt + W` -/

/-- Answer-bit suffix of `MPrimG ℓ Pt = primSpec + sessPrimSpec ℓ Pt`. -/
@[expose] def mprimAnsEnc (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    (q : (MPrimG ℓ Pt).Domain) → (MPrimG ℓ Pt).Range q → List Bool
  | .inl pq, a => BitCodec.encode (α := primSpec pq) a
  | .inr sq, a => BitCodec.encode (α := SessOp.Cod ℓ Pt sq.1) a

/-- Answer-bit suffix on `MPrimG ℓ Pt + keyIndSpec S`. -/
@[expose] def kindWireAnsEnc (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    (q : (MPrimG ℓ Pt + keyIndSpec S).Domain) → (MPrimG ℓ Pt + keyIndSpec S).Range q → List Bool
  | .inl mq, a => mprimAnsEnc ℓ Pt mq a
  | .inr _, a => BitCodec.encode (α := KeyIndResponse) a

private theorem kindWireSigma_split (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (q : (MPrimG ℓ Pt + keyIndSpec S).Domain) (a : (MPrimG ℓ Pt + keyIndSpec S).Range q) :
    bEnc (⟨q, a⟩ : Σ q' : (MPrimG ℓ Pt + keyIndSpec S).Domain,
        (MPrimG ℓ Pt + keyIndSpec S).Range q') =
      bEnc q ++ kindWireAnsEnc S ℓ Pt q a := by
  rcases q with (_ | _) | _ <;> rfl

/-- Answer-bit suffix on `SessG ℓ`. -/
@[expose] def sessGAnsEnc (ℓ : ℕ) : (q : (SessG ℓ).Domain) → (SessG ℓ).Range q → List Bool
  | .inl (.inl (.inl (.inl _))), a | .inl (.inl (.inl (.inr _))), a => BitCodec.encode (α := Option Bytes) a
  | .inl (.inl (.inr _)), a | .inl (.inr _), a => BitCodec.encode (α := Option (RR (Plain ℓ))) a
  | .inr _, a => BitCodec.encode (α := Option (GhostState Bytes)) a

/-- Answer-bit suffix on `MPrimG ℓ Pt + SessG ℓ`. -/
@[expose] def prefixWireAnsEnc (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    (q : (MPrimG ℓ Pt + SessG ℓ).Domain) → (MPrimG ℓ Pt + SessG ℓ).Range q → List Bool
  | .inl mq, a => mprimAnsEnc ℓ Pt mq a
  | .inr sq, a => sessGAnsEnc ℓ sq a

private theorem prefixWireSigma_split (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (q : (MPrimG ℓ Pt + SessG ℓ).Domain) (a : (MPrimG ℓ Pt + SessG ℓ).Range q) :
    bEnc (⟨q, a⟩ : Σ q' : (MPrimG ℓ Pt + SessG ℓ).Domain,
        (MPrimG ℓ Pt + SessG ℓ).Range q') =
      bEnc q ++ prefixWireAnsEnc ℓ Pt q a := by
  rcases q with (_ | _) | ((((_ | _) | _) | _) | _) <;> rfl

theorem compKindBij_sigma_split (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    (g : (CKI S ℓ Pt MP w hw).Tag) (x : ((CKI S ℓ Pt MP w hw).dom g).denote)
    (y : ((CKI S ℓ Pt MP w hw).cod g).denote) :
    let B := compKindBij S ℓ Pt MP w hw
    bEnc (⟨⟨g, x⟩, y⟩ : WPair (CKI S ℓ Pt MP w hw)) =
      bEnc (⟨g, x⟩ : WDom (CKI S ℓ Pt MP w hw)) ++
        kindWireAnsEnc S ℓ Pt (B.toQ g x) (B.ansFwd g x y) :=
  kindWireSigma_split S ℓ Pt _ _

theorem prefixWireBij_sigma_split (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (g : (PLI ℓ Pt MP w hw0).Tag) (x : ((PLI ℓ Pt MP w hw0).dom g).denote)
    (y : ((PLI ℓ Pt MP w hw0).cod g).denote) :
    let B := prefixWireBij ℓ Pt MP w hw0
    bEnc (⟨⟨g, x⟩, y⟩ : WPair (PLI ℓ Pt MP w hw0)) =
      bEnc (⟨g, x⟩ : WDom (PLI ℓ Pt MP w hw0)) ++
        prefixWireAnsEnc ℓ Pt (B.toQ g x) (B.ansFwd g x y) :=
  prefixWireSigma_split ℓ Pt _ _

theorem shortAnsAt_kindWire_iff (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (b : (MPrimG ℓ Pt + keyIndSpec S).Domain → ℕ)
    (q : (MPrimG ℓ Pt + keyIndSpec S).Domain) (a : (MPrimG ℓ Pt + keyIndSpec S).Range q) :
    ShortAnsAt (MPrimG ℓ Pt + keyIndSpec S) b q a ↔ (kindWireAnsEnc S ℓ Pt q a).length ≤ b q := by
  unfold ShortAnsAt; rw [kindWireSigma_split, List.length_append]; pm_omega

theorem shortAnsAt_prefixWire_iff (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (b : (MPrimG ℓ Pt + SessG ℓ).Domain → ℕ)
    (q : (MPrimG ℓ Pt + SessG ℓ).Domain) (a : (MPrimG ℓ Pt + SessG ℓ).Range q) :
    ShortAnsAt (MPrimG ℓ Pt + SessG ℓ) b q a ↔ (prefixWireAnsEnc ℓ Pt q a).length ≤ b q := by
  unfold ShortAnsAt; rw [prefixWireSigma_split, List.length_append]; pm_omega

theorem pqxdhOp_adm (ℓ : ℕ) (Pt : Type) (o : AtomicPqxdhOp) :
    adm ℓ Pt (AtomicPqxdhOp.cod ℓ Pt o) = true := by cases o <;> rfl

private theorem pqxdhOp_noNatTag (ℓ : ℕ) (Pt : Type) (o : AtomicPqxdhOp) :
    layNoNatTag (sLay ℓ Pt (AtomicPqxdhOp.cod ℓ Pt o) (adm_noTbl _ (pqxdhOp_adm ℓ Pt o))) = true := by
  cases o <;> rfl

theorem pqxdhOp_layEnc (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (o : AtomicPqxdhOp)
    (x : (AtomicPqxdhOp.dom ℓ Pt o).denote) (y : (AtomicPqxdhOp.cod ℓ Pt o).denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt (AtomicPqxdhOp.cod ℓ Pt o) (adm_noTbl _ (pqxdhOp_adm ℓ Pt o))) y =
      BitCodec.encode (α := primSpec (pqxdhQ ℓ Pt o x)) (pqxdhRawEnc ℓ Pt o x y) := by
  cases o with
  | hkdfDerive96 => exact sLay_drKey_layEnc ℓ Pt _ y
  | _ => rw [sLay_layEnc]; rfl

theorem optRecvResult_layEnc (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (y : (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))).denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) (adm_noTbl _ rfl)) y =
      bEnc (y.map (recvResultDec (ℓ := ℓ) (Pt := Pt))) := by
  rw [sLay_layEnc]; rcases y with _ | (_ | ⟨_, _, _⟩) <;> rfl

theorem optRecvResult_valFitsW {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (y : (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))).denote)
    (hrr : rrFitsW w (y.map (recvResultDec (ℓ := ℓ) (Pt := Pt))))
    (hf : Fits w (bEnc (y.map (recvResultDec (ℓ := ℓ) (Pt := Pt)))).length) :
    ValFitsW w (aEnc ℓ Pt) (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) y := by
  rcases y with _ | (_ | ⟨t, i, _ | m⟩)
  · trivial
  · trivial
  · exact ⟨hrr.1, hrr.2, trivial⟩
  · refine ⟨hrr.1, hrr.2, ?_⟩
    have hm : (aEnc ℓ Pt .plain m).length = 8 * ℓ := vector_bv8_length m
    have hm2 : (bEnc m).length = 8 * ℓ := vector_bv8_length m
    have hbs : (bEnc (some (CryptoGames.SM.RecvResult.accepted t i (some m)))).length =
        2 + ((bEnc t).length + ((bEnc i).length + (1 + 8 * ℓ))) := by
      change (true :: true :: (bEnc t ++ (bEnc i ++ (true :: bEnc m)))).length = _
      simp only [List.length_cons, List.length_append, hm2]; pm_omega
    exact fits_mono hf (by dsimp only [Option.map, recvResultDec]; rw [hm, hbs]; pm_omega)

/-! ### 4.2 Static `layFrameMax`, `ndesStaticLen`, `layK`, and `wordEnc` bounds -/

theorem sLayK_frameMax_le (ℓ kPt : ℕ) (Pt : Type) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl),
      layFrameMax (sLayK ℓ kPt Pt t h) ≤ max 512 (max kPt (8 * ℓ))
  | .unit, _ | .nat, _ => Nat.zero_le _
  | .bool, _ => le_trans (b := 512) nle (Nat.le_max_left _ _)
  | .base b, _ => by
      cases b <;> simp only [sLayK, aFrameK, Option.getD, layFrameMax, frameMax]
      all_goals first
        | exact le_trans (b := 512) nle (Nat.le_max_left _ _)
        | exact le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        | exact le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  | .opt t, h | .list t, h => by
      simp only [sLayK, layFrameMax]
      exact max_le (le_trans (b := 512) nle (Nat.le_max_left _ _)) (sLayK_frameMax_le ℓ kPt Pt t h)
  | .prod t u, h => by
      simp only [sLayK, layFrameMax]
      exact max_le (sLayK_frameMax_le ℓ kPt Pt t h.1) (sLayK_frameMax_le ℓ kPt Pt u h.2)
  | .sum t u, h => by
      simp only [sLayK, layFrameMax]
      exact max_le (le_trans (b := 512) nle (Nat.le_max_left _ _))
        (max_le (sLayK_frameMax_le ℓ kPt Pt t h.1) (sLayK_frameMax_le ℓ kPt Pt u h.2))
  | .tbl _, h => h.elim

theorem keyIndRespLay_frameMax_le (ℓ : ℕ) (Pt : Type) :
    layFrameMax (keyIndRespLay ℓ Pt) ≤ 32 := by
  dsimp only [keyIndRespLay, keyIndRespChain, pbLay, bundleT, hdrT, drKeyT, dhSecretsT, PB, PU32,
    sLay, aFrame, Option.getD, layFrameMax, tagFrameMax, frameMax]
  exact nle

@[expose] def ndesStaticLenB {S : Sig} : Ty S → ℕ
  | .unit => 1 | .bool => 17 | .nat => 49 | .base _ => 80
  | .opt t => 26 + ndesStaticLenB t | .prod t u => 9 + ndesStaticLenB t + ndesStaticLenB u
  | .sum t u => 36 + ndesStaticLenB t + ndesStaticLenB u | .list t => 64 + ndesStaticLenB t | .tbl _ => 0

theorem ndesStaticLen_sLayK_le (ℓ kPt : ℕ) (Pt : Type) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl), ndesStaticLen (sLayK ℓ kPt Pt t h) ≤ ndesStaticLenB t
  | .unit, _ | .bool, _ | .nat, _ => le_rfl
  | .base b, _ => by cases b <;> (dsimp only [sLayK, aFrameK, Option.getD, ndesStaticLen, cpFrameLen, ndesStaticLenB]; exact nle)
  | .opt t, h | .list t, h => by have := ndesStaticLen_sLayK_le ℓ kPt Pt t h; dsimp only [sLayK, ndesStaticLen, ndesStaticLenB]; pm_omega
  | .prod t u, h | .sum t u, h => by
      have := ndesStaticLen_sLayK_le ℓ kPt Pt t h.1; have := ndesStaticLen_sLayK_le ℓ kPt Pt u h.2
      dsimp only [sLayK, ndesStaticLen, ndesStaticLenB]; pm_omega
  | .tbl _, h => h.elim

theorem keyIndRespDesLen_le (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w) :
    keyIndRespDesLen ℓ w Pt hw4 ≤ 3600 := by
  unfold keyIndRespDesLen; rw [ndes_len_eq_static]
  dsimp only [keyIndRespLay, keyIndRespChain, pbLay, bundleT, hdrT, drKeyT, dhSecretsT, PB, PU32,
    sLay, aFrame, Option.getD, ndesStaticLen, ntagStaticLen, cpFrameLen]; exact nle

@[expose] def layKB {S : Sig} : Ty S → ℕ
  | .unit | .tbl _ => 1 | .bool => 25 | .nat => 33 | .base _ => 147
  | .opt t => layKB t + 35 | .list t => layKB t + 47
  | .prod t u => layKB t + layKB u + 12 | .sum t u => layKB t + layKB u + 38

theorem layK_sLay_le (ℓ : ℕ) (Pt : Type) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl), layK (sLay ℓ Pt t h) ≤ layKB t
  | .unit, _ | .bool, _ | .nat, _ => le_rfl
  | .base b, _ => by cases b <;> (dsimp only [sLay, aFrame, Option.getD, layK, Frame.size, layKB]; exact nle)
  | .opt t, h | .list t, h => by have := layK_sLay_le ℓ Pt t h; dsimp only [sLay, layK, layKB]; pm_omega
  | .prod t u, h | .sum t u, h => by
      have := layK_sLay_le ℓ Pt t h.1; have := layK_sLay_le ℓ Pt u h.2
      dsimp only [sLay, layK, layKB]; pm_omega
  | .tbl _, h => h.elim

theorem keyIndRespLay_layK_le (ℓ : ℕ) (Pt : Type) : layK (keyIndRespLay ℓ Pt) ≤ 10000 := by
  dsimp only [keyIndRespLay, keyIndRespChain, pbLay, bundleT, hdrT, drKeyT, dhSecretsT, PB, PU32,
    sLay, aFrame, Option.getD, layK, tagK, Frame.size]; exact nle

/-! ### 4.3 Shared 37-op `MPrimG` primitive query helper + `compKindQueryCode` & `prefixLiftQueryCode` -/

section E2EOpMeta
variable {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : CryptoGames.LibsignalSession.Crypto}
  {K : CryptoVerification.LibsignalSpqrV1.MlKem}
  {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
  {encT : Pt → CryptoGames.LibsignalSession.PublicKey}

/-- True on the 3 symmetric ops (`aes256CbcEnc`, `aes256CbcDec`, `signalMsgEncode`). -/
@[expose] def isDynAnsE2EOp : (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op → Bool
  | .inr (.inr (.inl s)) => match s with | .aes256CbcEnc | .aes256CbcDec | .signalMsgEncode => true | _ => false
  | _ => false

/-- True on `AtomicPqxdhOp.pow8` (`codT = PB 32`), which uses `wordBaseDesCode` at `2 ^ 17`. -/
@[expose] def isPow8E2EOp : (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op → Bool
  | .inr (.inr (.inr (.inr p))) => match p with | .pow8 => true | _ => false
  | _ => false

theorem isPow8E2EOp_eq_iff (o : (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op) :
    isPow8E2EOp o = true ↔ o = .inr (.inr (.inr (.inr .pow8))) := by
  rcases o with _ | _ | _ | _ | op <;> try (constructor <;> rintro ⟨⟩)
  cases op <;> (constructor <;> rintro ⟨⟩ <;> rfl)

end E2EOpMeta

section E2EOpCaps
variable (ℓ : ℕ) {Pt : Type} {P : Primitives} {C : CryptoGames.LibsignalSession.Crypto}
  {K : CryptoVerification.LibsignalSpqrV1.MlKem}
  {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
  {encT : Pt → CryptoGames.LibsignalSession.PublicKey}

/-- Tight per-op `zeroLenGuardBlk` answer-bit cap on `atomicE2EOps`, matching `mprimTightBudget ℓ`. -/
@[expose] def e2eOpGuardCap : (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op → ℕ
  | .inl _ | .inr (.inl _) => 1024
  | .inr (.inr (.inl s)) => match s with | .aes256CbcEnc | .aes256CbcDec => 9 * ℓ + 1024 | .signalMsgEncode => 18 * ℓ + 8192 | _ => 1024
  | .inr (.inr (.inr (.inl k))) => match k with
      | .spqrNegotiateInit | .spqrBraidSend | .spqrBraidRecv => 2 ^ 20 | .spqrChainFromVn => 2048 | .spqrChainAddEpoch => 6000000
      | .spqrV1InitOp | .kem768FromSeed | .kem768Encaps1 | .kem768Encaps2 => 2 ^ 16 | _ => 1024
  | .inr (.inr (.inr (.inr p))) => match p with | .pow8 => 2 ^ 17 | .kemKeyGen | .kemEncaps => 2 ^ 16 | _ => 1024

/-- Raw `.query` write-buffer headroom (`ext`) on `atomicE2EOps`. -/
@[expose] def e2eOpRawExt (o : (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op) (qlen : ℕ) : ℕ :=
  match o with
  | .inr (.inr (.inl .aes256CbcEnc))
  | .inr (.inr (.inl .aes256CbcDec))
  | .inr (.inr (.inl .signalMsgEncode)) => qlen + 18 * ℓ + 2 ^ 18
  | .inr (.inr (.inr (.inl .spqrNegotiateInit)))
  | .inr (.inr (.inr (.inl .spqrBraidSend)))
  | .inr (.inr (.inr (.inl .spqrBraidRecv))) => 2 ^ 20
  | .inr (.inr (.inr (.inl .spqrChainFromVn)))
  | .inr (.inr (.inr (.inl .spqrChainAddEpoch))) => 2 ^ 23
  | _ => 2 ^ 17

private theorem e2eOpGuardCap_bounds (o : (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op) (qlen : ℕ) :
    1024 ≤ e2eOpGuardCap ℓ o ∧ e2eOpGuardCap ℓ o ≤ e2eOpRawExt ℓ o qlen ∧ e2eOpGuardCap ℓ o ≤ 18 * ℓ + 2 ^ 23 := by
  rcases o with _ | (_ | os | (osp | op))
  · dsimp only [e2eOpGuardCap, e2eOpRawExt]; pm_omega
  · dsimp only [e2eOpGuardCap, e2eOpRawExt]; pm_omega
  · cases os <;> (dsimp only [e2eOpGuardCap, e2eOpRawExt]; pm_omega)
  · cases osp <;> (dsimp only [e2eOpGuardCap, e2eOpRawExt]; pm_omega)
  · cases op <;> (dsimp only [e2eOpGuardCap, e2eOpRawExt]; pm_omega)

theorem e2eOpGuardCap_le_rawExt (o : (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op) (qlen : ℕ) :
    e2eOpGuardCap ℓ o ≤ e2eOpRawExt ℓ o qlen := (e2eOpGuardCap_bounds ℓ o qlen).2.1
theorem one_zero_two_four_le_e2eOpGuardCap (o : (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op) :
    1024 ≤ e2eOpGuardCap ℓ o := (e2eOpGuardCap_bounds ℓ o 0).1
theorem e2eOpGuardCap_le_18ell_23 (o : (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op) :
    e2eOpGuardCap ℓ o ≤ 18 * ℓ + 2 ^ 23 := (e2eOpGuardCap_bounds ℓ o 0).2.2

end E2EOpCaps

@[expose] def compKindAnsPred (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) (cap : ℕ) : AnsPred (CKI S ℓ Pt MP w hw) :=
  let B := compKindBij S ℓ Pt MP w hw
  fun g x y => match g, x, y with
    | .inl (.inl ⟨o, ho⟩), x, y => isNonHmacE2EOp o = true → ShortAnsAt (MPrimG ℓ Pt + keyIndSpec S) (fun _ => e2eOpGuardCap ℓ o) (B.toQ (.inl (.inl ⟨o, ho⟩)) x) (B.ansFwd (.inl (.inl ⟨o, ho⟩)) x y)
    | .inl (.inr (.inl s)), _, _ => nomatch s
    | .inl (.inr (.inr .keyInd)), x, y => ShortAnsAt (MPrimG ℓ Pt + keyIndSpec S) (fun _ => cap) (B.toQ (.inl (.inr (.inr .keyInd))) x) (B.ansFwd (.inl (.inr (.inr .keyInd))) x y)
    | .inr _, _, _ => True

@[expose] def prefixLiftAnsPred (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) (_capM capS : ℕ) : AnsPred (PLI ℓ Pt MP w hw0) :=
  let B := prefixWireBij ℓ Pt MP w hw0
  fun g x y => match g, x, y with
    | .inl (.inl ⟨o, ho⟩), x, y => isNonHmacE2EOp o = true → ShortAnsAt (MPrimG ℓ Pt + SessG ℓ) (fun _ => e2eOpGuardCap ℓ o) (B.toQ (.inl (.inl ⟨o, ho⟩)) x) (B.ansFwd (.inl (.inl ⟨o, ho⟩)) x y)
    | .inl (.inr (.inl s)), _, _ => nomatch s
    | .inl (.inr (.inr gS)), x, y =>
        let hs := ShortAnsAt (MPrimG ℓ Pt + SessG ℓ) (fun _ => capS) (B.toQ (.inl (.inr (.inr gS))) x) (B.ansFwd (.inl (.inr (.inr gS))) x y)
        match gS, y with
        | .dl, y | .ij, y => hs ∧ rrFitsW w (y.map (recvResultDec (ℓ := ℓ) (Pt := Pt)))
        | .tr, _ | .ch, _ | .cr, _ => hs
    | .inr _, _, _ => True

/-- Per-tag `(stk, S0)` serializer bundle for an active `MPrimG` op `.inl (.inl ⟨o, ho⟩)`. -/
@[expose] def e2eOpSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ)
    (o : E2EOp ℓ Pt MP) (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (_hnh : isNonHmacE2EOp o = true) :
    Σ stk : ℕ, NSerS w (aEnc ℓ Pt) regQ stk ((e2eIface ℓ Pt W MP J).dom (.inl (.inl ⟨o, ho⟩))) [] :=
  let mkS (so : SessOp) (hf : sessOpFlat so = true) :
      Σ stk : ℕ, NSerS w (aEnc ℓ Pt) regQ stk (sessDomTy ℓ Pt so) [] :=
    ⟨0, NSerS.ofNSerI (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true] so hf)⟩
  match o, ho with
  | .inl (.inl _), ho => Bool.noConfusion ho
  | .inl (.inr .decEncCheck), _ => mkS (.curve .decEncCheck) rfl
  | .inl (.inr .checkRatchetKeyOnCurve), _ => mkS (.curve .checkRatchetKeyOnCurve) rfl
  | .inr (.inl (.inl .ptEncPk)), _ => mkS .ptEnc rfl
  | .inr (.inl (.inr .ptDecPk)), _ => mkS .ptDec rfl
  | .inr (.inr (.inl os)), _ => mkS (.sym os) rfl
  | .inr (.inr (.inr (.inl .spqrV1InitOp))), _ => mkS (.spqr .spqrV1InitOp) rfl
  | .inr (.inr (.inr (.inl .spqrNegotiateInit))), _ => mkS (.spqr .spqrNegotiateInit) rfl
  | .inr (.inr (.inr (.inl .spqrBraidSend))), _ => mkS (.spqr .spqrBraidSend) rfl
  | .inr (.inr (.inr (.inl .spqrBraidRecv))), _ => mkS (.spqr .spqrBraidRecv) rfl
  | .inr (.inr (.inr (.inl .spqrChainFromVn))), _ => mkS (.spqr .spqrChainFromVn) rfl
  | .inr (.inr (.inr (.inl .spqrChainAddEpoch))), _ => ⟨_, spqrAddEpochSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true]⟩
  | .inr (.inr (.inr (.inl .spqrChainNextKey))), _ => mkS (.spqr .spqrChainNextKey) rfl
  | .inr (.inr (.inr (.inl .kem768FromSeed))), _ => mkS (.spqr .kem768FromSeed) rfl
  | .inr (.inr (.inr (.inl .kem768Encaps1))), _ => mkS (.spqr .kem768Encaps1) rfl
  | .inr (.inr (.inr (.inl .kem768Encaps2))), _ => mkS (.spqr .kem768Encaps2) rfl
  | .inr (.inr (.inr (.inl .kem768Decaps))), _ => mkS (.spqr .kem768Decaps) rfl
  | .inr (.inr (.inr (.inl .kem768ValidPk))), _ => mkS (.spqr .kem768ValidPk) rfl
  | .inr (.inr (.inr (.inr op))), _ => ⟨0, NSerS.ofNSerI (pqxdhOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, false] op)⟩

section E2EOpCodSec
variable {ℓ : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW}
  (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W))

theorem e2eOpCod_adm (o : E2EOp ℓ Pt MP) (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) :
    adm ℓ Pt ((e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩))) = true := by
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op)) <;>
    first | exact Bool.noConfusion ho | rfl | exact sessCod_adm (.sym _) | exact sessCod_adm (.spqr _) | exact pqxdhOp_adm ℓ Pt _

theorem e2eOpCod_noNatTag (o : E2EOp ℓ Pt MP) (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) :
    layNoNatTag (sLay ℓ Pt ((e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩)))
      (adm_noTbl _ (e2eOpCod_adm MP J o ho))) = true := by
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op)) <;>
    first | exact Bool.noConfusion ho | rfl | exact sessCod_noNatTag (.sym _) | exact sessCod_noNatTag (.spqr _) | exact pqxdhOp_noNatTag ℓ Pt _

private theorem e2eOpCod_bounds (o : E2EOp ℓ Pt MP) (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) :
    ndesStaticLenB ((e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩))) + 15 ≤ 4000 ∧
      layKB ((e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩))) ≤ 10000 := by
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact Bool.noConfusion ho
  all_goals
    dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get, atomicE2EOps,
      _root_.ReductionDsl.Ops.sum, _root_.ReductionDsl.atomicAdapterOps,
      _root_.ReductionDsl.atomicCurveCheckOps, _root_.ReductionDsl.atomicPtEncOps,
      _root_.ReductionDsl.atomicPtDecOps, modelRawTbl, e2eRawTbl, pqxdhRawEntry]
  · exact ⟨nle, nle⟩
  · exact ⟨nle, nle⟩
  · dsimp only [PK, ndesStaticLenB, layKB]; exact ⟨nle, nle⟩
  · dsimp only [PtT, ndesStaticLenB, layKB]; exact ⟨nle, nle⟩
  · cases os <;> (dsimp only [AtomicSymOp.cod, PB, B, PK, PU32, U8, U32,
      BV128, BV256, PlainT, signalHdrT, ndesStaticLenB, layKB]; exact ⟨nle, nle⟩)
  · cases osp <;> (dsimp only [AtomicSpqrKemOp.cod, B, U32, U64, BV256, spqrParamsT,
      spqrVnT, spqrDirT, spqrPrevEntryT,
      spqrEpochLinkT, spqrChainT, ndesStaticLenB, layKB]; exact ⟨nle, nle⟩)
  · cases op <;> (dsimp only [AtomicPqxdhOp.cod, drKeyT, PB, B, PK, PtT, PU32, U32, BV256, ndesStaticLenB, layKB]; exact ⟨nle, nle⟩)

theorem e2eOpCod_layK_le (o : E2EOp ℓ Pt MP) (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) :
    layK (sLay ℓ Pt ((e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩)))
      (adm_noTbl _ (e2eOpCod_adm MP J o ho))) ≤ 10000 :=
  le_trans (layK_sLay_le ℓ Pt _ _) (e2eOpCod_bounds MP J o ho).2

theorem e2eOpCod_dyn_layK_le (o : E2EOp ℓ Pt MP) (ho : (modelRawTbl ℓ Pt W MP o).isSome = true)
    (hdyn : isDynAnsE2EOp o = true) :
    layK (sLay ℓ Pt ((e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩)))
      (adm_noTbl _ (e2eOpCod_adm MP J o ho))) ≤ 185 := by
  refine le_trans (layK_sLay_le ℓ Pt _ _) ?_
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op)) <;>
    try first | exact Bool.noConfusion ho | exact Bool.noConfusion hdyn
  cases os <;> first | exact Bool.noConfusion hdyn |
    (dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get,
      modelRawTbl, e2eRawTbl, AtomicSymOp.cod, B, PlainT, layKB]; pm_omega)

end E2EOpCodSec

private theorem isNonHmacSessOp_sym {ℓ : ℕ} {Pt : Type} {P : Primitives}
    {C : CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey} (os : AtomicSymOp)
    (h : isNonHmacE2EOp (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (.inr (.inr (.inl os))) = true) : isNonHmacSessOp (.sym os) = true := by
  cases os <;> cases h <;> rfl

section E2EOpSerSec
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ιW : Type} {W : OracleSpec ιW}

private theorem e2eOpSer_spqr_flat (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ)
    (osp : AtomicSpqrKemOp) (ho : (modelRawTbl ℓ Pt W MP (.inr (.inr (.inr (.inl osp))))).isSome = true)
    (hnh : isNonHmacE2EOp (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) (.inr (.inr (.inr (.inl osp)))) = true)
    (hf : sessOpFlat (.spqr osp) = true) :
    e2eOpSer MP J w (.inr (.inr (.inr (.inl osp)))) ho hnh =
      ⟨0, NSerS.ofNSerI (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true] (.spqr osp) hf)⟩ := by
  cases osp <;> first | exact Bool.noConfusion hf | rfl

theorem e2eOpSer_bits [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (BJ : WireBij W J) (w : ℕ)
    (o : E2EOp ℓ Pt MP) (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (hnh : isNonHmacE2EOp o = true)
    (x : ((e2eIface ℓ Pt W MP J).dom (.inl (.inl ⟨o, ho⟩))).denote) :
    (e2eOpSer MP J w o ho hnh).2.bits x =
      bEnc ((e2eWireBij ℓ Pt W MP J BJ).toQ (.inl (.inl ⟨o, ho⟩)) x) := by
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact Bool.noConfusion ho
  · exact sessDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true] (.curve .decEncCheck) rfl x
  · exact sessDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true] (.curve .checkRatchetKeyOnCurve) rfl x
  · exact sessDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true] .ptEnc rfl x
  · exact sessDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true] .ptDec rfl x
  · exact sessDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true] (.sym os) rfl x
  · by_cases h : osp = .spqrChainAddEpoch
    · subst h; exact spqrAddEpochSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true] x
    · have hf : sessOpFlat (.spqr osp) = true := by cases osp <;> first | exact absurd rfl h | rfl
      rw [e2eOpSer_spqr_flat MP J w osp ho hnh hf]
      exact sessDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true] (.spqr osp) hf x
  · exact pqxdhOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, false] op x

theorem e2eOpCod_layEnc [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (BJ : WireBij W J)
    (o : E2EOp ℓ Pt MP) (ho : (modelRawTbl ℓ Pt W MP o).isSome = true)
    (x : ((e2eIface ℓ Pt W MP J).dom (.inl (.inl ⟨o, ho⟩))).denote)
    (y : ((e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩))).denote) :
    let B := e2eWireBij ℓ Pt W MP J BJ
    let g : (e2eIface ℓ Pt W MP J).Tag := .inl (.inl ⟨o, ho⟩)
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt ((e2eIface ℓ Pt W MP J).cod g)
        (adm_noTbl _ (e2eOpCod_adm MP J o ho))) y =
      match B.toQ g x, B.ansFwd g x y with
      | .inl mq, a => mprimAnsEnc ℓ Pt mq a
      | .inr _, _ => [] := by
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact Bool.noConfusion ho
  · exact sessCodLay_layEnc (.curve .decEncCheck) y
  · exact sessCodLay_layEnc (.curve .checkRatchetKeyOnCurve) y
  · exact sessCodLay_layEnc .ptEnc y
  · exact sessCodLay_layEnc .ptDec y
  · exact sessCodLay_layEnc (.sym os) y
  · exact sessCodLay_layEnc (.spqr osp) y
  · exact pqxdhOp_layEnc ℓ Pt op x y

private theorem e2eOpSer_elim (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ)
    (P : ∀ {t : Ty (atomicSig ℓ Pt)}, (Σ stk : ℕ, NSerS w (aEnc ℓ Pt) regQ stk t []) → Prop)
    (hSess : ∀ (so : SessOp) (hf : sessOpFlat so = true), isNonHmacSessOp so = true →
      P ⟨0, NSerS.ofNSerI (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true] so hf)⟩)
    (hAdd : P ⟨_, spqrAddEpochSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true]⟩)
    (hPq : ∀ op : AtomicPqxdhOp, P ⟨0, NSerS.ofNSerI (pqxdhOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, false] op)⟩)
    (o : E2EOp ℓ Pt MP) (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (hnh : isNonHmacE2EOp o = true) :
    P (e2eOpSer MP J w o ho hnh) := by
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact Bool.noConfusion ho
  · exact hSess (.curve .decEncCheck) rfl rfl
  · exact hSess (.curve .checkRatchetKeyOnCurve) rfl rfl
  · exact hSess .ptEnc rfl rfl
  · exact hSess .ptDec rfl rfl
  · exact hSess (.sym os) rfl (isNonHmacSessOp_sym os hnh)
  · by_cases h : osp = .spqrChainAddEpoch
    · subst h; exact hAdd
    · have hf : sessOpFlat (.spqr osp) = true := by cases osp <;> first | exact absurd rfl h | rfl
      rw [e2eOpSer_spqr_flat MP J w osp ho hnh hf]; exact hSess (.spqr osp) hf rfl
  · exact hPq op

theorem e2eOpSer_stk_le (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ)
    (o : E2EOp ℓ Pt MP) (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (hnh : isNonHmacE2EOp o = true) :
    (e2eOpSer MP J w o ho hnh).1 ≤ 6 :=
  e2eOpSer_elim MP J w (fun S => S.1 ≤ 6) (fun _ _ _ => Nat.zero_le 6)
    (by dsimp only [sessDomTy, AtomicSpqrKemOp.dom, spqrChainT,
      spqrEpochLinkT, spqrDirT,
      spqrPrevEntryT, spqrParamsT, U32, U64, B, BV256, noTblStk]; exact nle)
    (fun _ => Nat.zero_le 6) o ho hnh

theorem e2eOpSer_len_le (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ)
    (o : E2EOp ℓ Pt MP) (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (hnh : isNonHmacE2EOp o = true) :
    (e2eOpSer MP J w o ho hnh).2.len ≤ 1800 :=
  e2eOpSer_elim MP J w (fun S => S.2.len ≤ 1800)
    (fun so hf hns => le_trans (sessDomSer_len_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 so hf hns) nle)
    (spqrAddEpochSer_len_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13)
    (fun op => le_trans (pqxdhOpDomSer_len_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 op) nle) o ho hnh

theorem sp_e2eOpSer (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) {w N : ℕ} (h16 : 16 ≤ N)
    (o : E2EOp ℓ Pt MP) (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (hnh : isNonHmacE2EOp o = true)
    (off : ℕ) (hoff : off + (e2eOpSer MP J w o ho hnh).2.len ≤ N) :
    SmallP N ((e2eOpSer MP J w o ho hnh).2.code off) :=
  e2eOpSer_elim MP J w (fun S => ∀ off, off + S.2.len ≤ N → SmallP N (S.2.code off))
    (fun _ _ _ off hoff => sp_sessPrefixedFlatSer regQ_ge13 _ _ _ off hoff)
    (fun off hoff => sp_spqrAddEpochSer regQ_ge13 [false, true] off h16 hoff)
    (fun op off hoff => sp_pqxdhOpDomSer regQ_ge13 [false, false] op off hoff) o ho hnh off hoff

theorem e2eOpSer_time_le (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ)
    (o : E2EOp ℓ Pt MP) (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (hnh : isNonHmacE2EOp o = true)
    (x : ((e2eIface ℓ Pt W MP J).dom (.inl (.inl ⟨o, ho⟩))).denote) :
    (e2eOpSer MP J w o ho hnh).2.time x ≤
      160 * ((e2eOpSer MP J w o ho hnh).2.bits x).length + 2500 :=
  e2eOpSer_elim MP J w (fun S => ∀ x, S.2.time x ≤ 160 * (S.2.bits x).length + 2500)
    (fun so hf hns v => by have := sessDomSer_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true] so hf hns v; dsimp only [NSerS.ofNSerI]; pm_omega)
    (spqrAddEpochSer_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true])
    (fun op v => by have := pqxdhOpDomSer_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, false] op v; dsimp only [NSerS.ofNSerI]; pm_omega)
    o ho hnh x

private theorem e2eOpSer_dyn_time_le (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ)
    (o : E2EOp ℓ Pt MP) (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (hnh : isNonHmacE2EOp o = true)
    (hdyn : isDynAnsE2EOp o = true) (x : ((e2eIface ℓ Pt W MP J).dom (.inl (.inl ⟨o, ho⟩))).denote) :
    (e2eOpSer MP J w o ho hnh).2.time x ≤
      48 * ((e2eOpSer MP J w o ho hnh).2.bits x).length + 900 := by
  rcases o with (_ | (_ | _)) | ((_ | _) | os | (_ | _)) <;> try exact Bool.noConfusion hdyn
  exact sessDomSer_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true] (.sym os) rfl
    (isNonHmacSessOp_sym os hnh) x

end E2EOpSerSec

private theorem e2eOpCod_desLen_le {ℓ kPt w : ℕ} {Pt : Type} [BitCodec Pt] {ιW : Type} {W : OracleSpec ιW}
    (hw : 0 < w) (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (o : E2EOp ℓ Pt MP) (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) :
    sLayKDesLen ℓ kPt w Pt hw ((e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩)))
      (adm_noTbl _ (e2eOpCod_adm MP J o ho)) ≤ 4000 := by
  unfold sLayKDesLen; rw [ndes_len_eq_static]
  have := ndesStaticLen_sLayK_le ℓ kPt Pt _ (adm_noTbl _ (e2eOpCod_adm MP J o ho))
  have := (e2eOpCod_bounds MP J o ho).1; pm_omega

/-- Shared `gQ` generator for an active non-HMAC `MPrimG` op `.inl (.inl ⟨o, ho⟩)`. -/
@[expose] def e2eOpGQ {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ) (hw : 0 < w)
    (o : E2EOp ℓ Pt MP) (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (hnh : isNonHmacE2EOp o = true) : Gen :=
  let codT := (e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩))
  let S0 := e2eOpSer MP J w o ho hnh; let gCap := e2eOpGuardCap ℓ o
  if isPow8E2EOp o then codeQueryNS S0.1 (nwSerCodeS S0.2 regX) (zeroLenGuardBlk gCap) (wordBaseDesCode w) (5 + S0.2.len + 5) 6
  else codeQueryNS S0.1 (nwSerCodeS S0.2 regX) (zeroLenGuardBlk gCap)
    (sLayKDesCode ℓ (ptWidth Pt) w Pt hw codT (adm_noTbl codT (e2eOpCod_adm MP J o ho))) (5 + S0.2.len + 5) 6

/-- Shared `lQ` instruction count for an active non-HMAC `MPrimG` op `.inl (.inl ⟨o, ho⟩)`. -/
@[expose] def e2eOpLQ {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ) (hw : 0 < w)
    (o : E2EOp ℓ Pt MP) (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (hnh : isNonHmacE2EOp o = true) : ℕ :=
  let codT := (e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩))
  let S0 := e2eOpSer MP J w o ho hnh
  if isPow8E2EOp o then (5 + S0.2.len + 5) + 6 + wordBaseDesLen + 14
  else (5 + S0.2.len + 5) + 6 + sLayKDesLen ℓ (ptWidth Pt) w Pt hw codT (adm_noTbl codT (e2eOpCod_adm MP J o ho)) + 14

/-- Shared `XQ` overhead for an active non-HMAC `MPrimG` op `.inl (.inl ⟨o, ho⟩)`. -/
@[expose] def e2eOpXQ {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ)
    (o : E2EOp ℓ Pt MP) (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (hnh : isNonHmacE2EOp o = true)
    (qlen : ℕ) (x : ((e2eIface ℓ Pt W MP J).dom (.inl (.inl ⟨o, ho⟩))).denote) : ℕ :=
  let codT := (e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩))
  let S0 := e2eOpSer MP J w o ho hnh; let tSx := 5 + S0.2.time x + 5
  let gCap := e2eOpGuardCap ℓ o; let rExt := e2eOpRawExt ℓ o qlen
  if isPow8E2EOp o then S0.1 + 2 * tSx + (qlen + rExt) + rExt + 5 + wordBaseTD w gCap + 14
  else S0.1 + 2 * tSx + (qlen + rExt) + rExt + 5 +
    ndesTD (sLay ℓ Pt codT (adm_noTbl codT (e2eOpCod_adm MP J o ho))) w gCap + 14

/-- Assembled `QueryCode` on `compKindIface S ℓ Pt MP w hw` (`4 ≤ w`). -/
@[expose] def compKindQueryCode (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) (hw4 : 4 ≤ w) (cap : ℕ) :
    QueryCode (CKI S ℓ Pt MP w hw) where
  gQ g :=
    match g with
    | .inl (.inl ⟨o, ho⟩) =>
        if hnh : isNonHmacE2EOp o = true then
          let J := KIJ S ℓ Pt w hw
          let codT := (e2eIface ℓ Pt (keyIndSpec S) MP J).cod (.inl (.inl ⟨o, ho⟩))
          let S0 := e2eOpSer MP J w o ho hnh; let gCap := e2eOpGuardCap ℓ o
          if isPow8E2EOp o then codeQueryNS S0.1 (nwSerCodeS S0.2 regX) (zeroLenGuardBlk gCap) (wordBaseDesCode w) (5 + S0.2.len + 5) 6
          else codeQueryNS S0.1 (nwSerCodeS S0.2 regX) (zeroLenGuardBlk gCap)
            (sLayKDesCode ℓ (ptWidth Pt) w Pt hw codT (adm_noTbl codT (e2eOpCod_adm MP J o ho))) (5 + S0.2.len + 5) 6
        else fun _ dst _ => storeSlot regX regD dst
    | .inl (.inr (.inl s)) => nomatch s
    | .inl (.inr (.inr .keyInd)) =>
        let S0 := NSerS.ofNSerI (keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [true])
        codeQueryNS 0 (nwSerCodeS S0 regX) (zeroLenGuardBlk cap) (keyIndRespDesCode ℓ w Pt hw4) (5 + S0.len + 5) 6
    | .inr _ => fun _ dst _ => storeSlot regX regD dst
  lQ g :=
    match g with
    | .inl (.inl ⟨o, ho⟩) =>
        if hnh : isNonHmacE2EOp o = true then
          let J := KIJ S ℓ Pt w hw
          let codT := (e2eIface ℓ Pt (keyIndSpec S) MP J).cod (.inl (.inl ⟨o, ho⟩))
          let S0 := e2eOpSer MP J w o ho hnh
          if isPow8E2EOp o then (5 + S0.2.len + 5) + 6 + wordBaseDesLen + 14
          else (5 + S0.2.len + 5) + 6 + sLayKDesLen ℓ (ptWidth Pt) w Pt hw codT (adm_noTbl codT (e2eOpCod_adm MP J o ho)) + 14
        else 3
    | .inl (.inr (.inl s)) => nomatch s
    | .inl (.inr (.inr .keyInd)) =>
        let S0 := NSerS.ofNSerI (keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [true])
        (5 + S0.len + 5) + 6 + keyIndRespDesLen ℓ w Pt hw4 + 14
    | .inr _ => 3
  rQ _ := 1
  XQ g x :=
    let B := compKindBij S ℓ Pt MP w hw; let qlen := (bEnc (B.toQ g x)).length
    match g with
    | .inl (.inl ⟨o, ho⟩) =>
        if hnh : isNonHmacE2EOp o = true then
          let J := KIJ S ℓ Pt w hw
          let codT := (e2eIface ℓ Pt (keyIndSpec S) MP J).cod (.inl (.inl ⟨o, ho⟩))
          let S0 := e2eOpSer MP J w o ho hnh; let tSx := 5 + S0.2.time x + 5
          let gCap := e2eOpGuardCap ℓ o; let rExt := e2eOpRawExt ℓ o qlen
          if isPow8E2EOp o then S0.1 + 2 * tSx + (qlen + rExt) + rExt + 5 + wordBaseTD w gCap + 14
          else S0.1 + 2 * tSx + (qlen + rExt) + rExt + 5 +
            ndesTD (sLay ℓ Pt codT (adm_noTbl codT (e2eOpCod_adm MP J o ho))) w gCap + 14
        else 0
    | .inl (.inr (.inl s)) => nomatch s
    | .inl (.inr (.inr .keyInd)) =>
        let S0 := NSerS.ofNSerI (keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [true])
        0 + 2 * (5 + S0.time x + 5) + (qlen + cap) + cap + 5 + ndesTD (keyIndRespLay ℓ Pt) w cap + 14
    | .inr _ => 0

/-- Assembled `QueryCode` on `prefixLiftIface ℓ Pt MP w hw0` (`4 ≤ w`). -/
@[expose] def prefixLiftQueryCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) (_hw4 : 4 ≤ w) (capM capS : ℕ) :
    QueryCode (PLI ℓ Pt MP w hw0) where
  gQ g :=
    let _ := capM
    match g with
    | .inl (.inl ⟨o, ho⟩) =>
        if hnh : isNonHmacE2EOp o = true then
          let J := SJ ℓ Pt w hw0
          let codT := (e2eIface ℓ Pt (SessG ℓ) MP J).cod (.inl (.inl ⟨o, ho⟩))
          let S0 := e2eOpSer MP J w o ho hnh; let gCap := e2eOpGuardCap ℓ o
          if isPow8E2EOp o then codeQueryNS S0.1 (nwSerCodeS S0.2 regX) (zeroLenGuardBlk gCap) (wordBaseDesCode w) (5 + S0.2.len + 5) 6
          else codeQueryNS S0.1 (nwSerCodeS S0.2 regX) (zeroLenGuardBlk gCap)
            (sLayKDesCode ℓ (ptWidth Pt) w Pt hw0 codT (adm_noTbl codT (e2eOpCod_adm MP J o ho))) (5 + S0.2.len + 5) 6
        else fun _ dst _ => storeSlot regX regD dst
    | .inl (.inr (.inl s)) => nomatch s
    | .inl (.inr (.inr gS)) =>
        let S0 := NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] gS)
        match gS with
        | .tr | .ch => codeQueryNS 0 (nwSerCodeS S0 regX) (zeroLenGuardBlk capS)
            (sLayKDesCode ℓ (ptWidth Pt) w Pt hw0 (.opt (B 32)) (adm_noTbl _ rfl)) (5 + S0.len + 5) 6
        | .dl | .ij => codeQueryNS 0 (nwSerCodeS S0 regX) (rrGuardBlk w capS)
            (sLayKDesCode ℓ (ptWidth Pt) w Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl)) (5 + S0.len + 5) rrGuardLen
        | .cr => codeQueryNS 0 (nwSerCodeS S0 regX) (zeroLenGuardBlk capS) (optBaseTailDesCode w) (5 + S0.len + 5) 6
    | .inr _ => fun _ dst _ => storeSlot regX regD dst
  lQ g :=
    match g with
    | .inl (.inl ⟨o, ho⟩) =>
        if hnh : isNonHmacE2EOp o = true then
          let J := SJ ℓ Pt w hw0
          let codT := (e2eIface ℓ Pt (SessG ℓ) MP J).cod (.inl (.inl ⟨o, ho⟩))
          let S0 := e2eOpSer MP J w o ho hnh
          if isPow8E2EOp o then (5 + S0.2.len + 5) + 6 + wordBaseDesLen + 14
          else (5 + S0.2.len + 5) + 6 + sLayKDesLen ℓ (ptWidth Pt) w Pt hw0 codT (adm_noTbl codT (e2eOpCod_adm MP J o ho)) + 14
        else 3
    | .inl (.inr (.inl s)) => nomatch s
    | .inl (.inr (.inr gS)) =>
        let S0 := NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] gS)
        match gS with
        | .tr | .ch => (5 + S0.len + 5) + 6 + sLayKDesLen ℓ (ptWidth Pt) w Pt hw0 (.opt (B 32)) (adm_noTbl _ rfl) + 14
        | .dl | .ij => (5 + S0.len + 5) + rrGuardLen + sLayKDesLen ℓ (ptWidth Pt) w Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl) + 14
        | .cr => (5 + S0.len + 5) + 6 + optBaseTailDesLen + 14
    | .inr _ => 3
  rQ _ := 1
  XQ g x :=
    let B := prefixWireBij ℓ Pt MP w hw0; let qlen := (bEnc (B.toQ g x)).length
    match g with
    | .inl (.inl ⟨o, ho⟩) =>
        if hnh : isNonHmacE2EOp o = true then
          let J := SJ ℓ Pt w hw0
          let codT := (e2eIface ℓ Pt (SessG ℓ) MP J).cod (.inl (.inl ⟨o, ho⟩))
          let S0 := e2eOpSer MP J w o ho hnh; let tSx := 5 + S0.2.time x + 5
          let gCap := e2eOpGuardCap ℓ o; let rExt := e2eOpRawExt ℓ o qlen
          if isPow8E2EOp o then S0.1 + 2 * tSx + (qlen + rExt) + rExt + 5 + wordBaseTD w gCap + 14
          else S0.1 + 2 * tSx + (qlen + rExt) + rExt + 5 +
            ndesTD (sLay ℓ Pt codT (adm_noTbl codT (e2eOpCod_adm MP J o ho))) w gCap + 14
        else 0
    | .inl (.inr (.inl s)) => nomatch s
    | .inl (.inr (.inr gS)) =>
        let tSx := 5 + (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] gS).time x + 5
        match gS with
        | .tr | .ch => 0 + 2 * tSx + (qlen + capS) + capS + 5 + ndesTD (sLay ℓ Pt (.opt (ReductionDsl.B 32)) (adm_noTbl _ rfl)) w capS + 14
        | .dl | .ij => 0 + 2 * tSx + (qlen + capS) + (2 * w + capS + 4) + rrGuardTime capS + ndesTD (sLay ℓ Pt (.opt recvResultT) (adm_noTbl _ rfl)) w capS + 14
        | .cr => 0 + 2 * tSx + (qlen + capS) + capS + 5 + optBaseTailTD w capS + 14
    | .inr _ => 0

/-! ### 4.4 `QueryCodeOKOn`, `QueryW`, `QueryL`, `QueryR`, and linear `XQ` bounds -/

/-- Whenever `m ≤ tD m`, `DesFPreN` implies `Fits w bs.length`, so it can be dropped from `In`. -/
theorem desFOKN_drop_fits {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w lD hb : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RProg} {o : ℕ} {Keep : Fin numRegs → Prop} {t : Ty S}
    {tD : ℕ → ℕ} {In : List Bool → t.denote → Prop} (htD : ∀ m, m ≤ tD m)
    (h : DesFOKN (spec := spec) w M enc p o lD hb regC regQ regT regX Keep t tD
      (fun bs v => In bs v ∧ Fits w bs.length)) :
    DesFOKN (spec := spec) w M enc p o lD hb regC regQ regT regX Keep t tD In := by
  intro pre bs v hIn
  by_cases hf : Fits w bs.length
  · exact h pre bs v ⟨hIn, hf⟩
  · refine ⟨id, ⟨fun c ⟨_, hc⟩ _ _ => ?_, fun c ⟨_, hc⟩ _ _ => ?_⟩⟩ <;>
      exact absurd (fits_mono hc.2.2.2.2.2.2 (le_trans (htD bs.length) (Nat.le_add_left _ _))) hf

private theorem self_le_ndesTD {S : Sig} {t : Ty S} (L : Lay t) (w m : ℕ) : m ≤ ndesTD L w m := by
  unfold ndesTD; have h1 : 1 * (m + 1) ≤ (layK L + 1) * (m + 1) := Nat.mul_le_mul_right (m + 1) (Nat.succ_pos _); pm_omega

private theorem primW_storeSlot_dummy {N : ℕ} : PrimW N (fun _ dst _ => storeSlot regX regD dst) 3 1 :=
  fun _ _ _ _ hd _ => ⟨rfl, sp_storeSlot_regX (by pm_omega)⟩

private theorem sp_sLayKDesCode {ℓ kPt w N : ℕ} {Pt : Type} [BitCodec Pt]
    (hw : 0 < w) (h512 : 512 ≤ N) (hwN : w ≤ N) (hkPt : kPt ≤ N) (h8ℓ : 8 * ℓ ≤ N)
    (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (off : ℕ) (hoff : off + sLayKDesLen ℓ kPt w Pt hw t h ≤ N) :
    (sLayKDesCode ℓ kPt w Pt hw t h off).length = sLayKDesLen ℓ kPt w Pt hw t h ∧
      SmallP N (sLayKDesCode ℓ kPt w Pt hw t h off) :=
  ⟨sLayKDesCode_length ℓ kPt w Pt hw t h off, sp_nwCode _ regC regQ regX off (by pm_omega) hwN hoff
    (sp_ndes_all (aEnc ℓ Pt) hw _ _ (off + 8)
      (le_trans (sLayK_frameMax_le ℓ kPt Pt t h) (max_le h512 (max_le hkPt h8ℓ)))
      (by unfold sLayKDesLen at hoff; pm_omega))⟩

private theorem sp_keyIndRespDesCode {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    (hw4 : 4 ≤ w) (h32 : 32 ≤ N) (hwN : w ≤ N) (off : ℕ) (hoff : off + keyIndRespDesLen ℓ w Pt hw4 ≤ N) :
    (keyIndRespDesCode ℓ w Pt hw4 off).length = keyIndRespDesLen ℓ w Pt hw4 ∧
      SmallP N (keyIndRespDesCode ℓ w Pt hw4 off) :=
  ⟨keyIndRespDesCode_length ℓ w Pt hw4 off, sp_nwCode _ regC regQ regX off (by pm_omega) hwN hoff
    (sp_ndes_all (aEnc ℓ Pt) (by pm_omega) _ _ (off + 8) (le_trans (keyIndRespLay_frameMax_le ℓ Pt) h32)
      (by unfold keyIndRespDesLen at hoff; pm_omega))⟩

private theorem e2eOp_primW {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {ιW : Type} {W : OracleSpec ιW} (MP : ModelPrimArgs ℓ Pt)
    (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw : 0 < w)
    (h512 : 512 ≤ N) (hwN : w ≤ N) (hGuardN : 18 * ℓ + 2 ^ 23 ≤ N) (hPtN : ptWidth Pt ≤ N) (h8ℓ : 8 * ℓ ≤ N)
    (o : E2EOp ℓ Pt MP) (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (hnh : isNonHmacE2EOp o = true) :
    PrimW N (e2eOpGQ MP J w hw o ho hnh) (e2eOpLQ MP J w hw o ho hnh) 1 := by
  dsimp only [e2eOpGQ, e2eOpLQ]; let S0 := e2eOpSer MP J w o ho hnh
  have hgN : e2eOpGuardCap ℓ o ≤ N := (e2eOpGuardCap_le_18ell_23 ℓ o).trans hGuardN
  have hS : ∀ off, off + (5 + S0.2.len + 5) ≤ N →
      (nwSerCodeS S0.2 regX off).length = 5 + S0.2.len + 5 ∧ SmallP N (nwSerCodeS S0.2 regX off) :=
    fun off hoff => ⟨nwSerCodeS_length S0.2 regX off, sp_nwSerCodeS S0.2 regX off (by pm_omega) hwN
      (sp_e2eOpSer MP J (by pm_omega) o ho hnh (off + 5) (by dsimp only [S0] at hoff; pm_omega))⟩
  cases hpow : isPow8E2EOp o <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact primW_codeQueryNS (le_trans (e2eOpSer_stk_le MP J w o ho hnh) (by pm_omega)) hS
      (fun _ hoff => sp_zeroLenGuardBlk hgN hoff) (fun off hoff => sp_sLayKDesCode hw h512 hwN hPtN h8ℓ _ _ off hoff)
  · exact primW_codeQueryNS (le_trans (e2eOpSer_stk_le MP J w o ho hnh) (by pm_omega)) hS
      (fun _ hoff => sp_zeroLenGuardBlk hgN hoff)
      (fun off hoff => ⟨wordBaseDesCode_length w off, sp_wordBaseDesCode (by pm_omega) hwN (by unfold wordBaseDesLen at hoff; pm_omega)⟩)

private theorem e2eOpLQ_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {ιW : Type} {W : OracleSpec ιW} (MP : ModelPrimArgs ℓ Pt)
    (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw : 0 < w)
    (o : E2EOp ℓ Pt MP) (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (hnh : isNonHmacE2EOp o = true) :
    e2eOpLQ MP J w hw o ho hnh ≤ 5900 := by
  have hs := e2eOpSer_len_le MP J w o ho hnh
  have hd := e2eOpCod_desLen_le (kPt := ptWidth Pt) hw MP J o ho
  cases hpow : isPow8E2EOp o <;>
    (dsimp only [e2eOpLQ]; simp only [hpow, Bool.false_eq_true, ↓reduceIte, wordBaseDesLen]; pm_omega)

/-- **`QueryW N` (`ExtWC`)** for `compKindQueryCode`. -/
theorem compKindQueryCode_queryW {S : Setup} {ℓ w cap N : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (hw4 : 4 ≤ w)
    (h512 : 512 ≤ N) (hwN : w ≤ N) (hcap : cap ≤ N) (hGuardN : 18 * ℓ + 2 ^ 23 ≤ N)
    (hPtN : ptWidth Pt ≤ N) (h8ℓ : 8 * ℓ ≤ N) :
    QueryW N (compKindQueryCode S ℓ Pt MP w hw hw4 cap) where
  primW g := by
    rcases g with (⟨o, ho⟩ | (s | ⟨⟩)) | _
    · by_cases hnh : isNonHmacE2EOp o = true
      · simpa only [compKindQueryCode, e2eOpGQ, e2eOpLQ, hnh, ↓reduceDIte] using
          e2eOp_primW MP (KIJ S ℓ Pt w hw) hw h512 hwN hGuardN hPtN h8ℓ o ho hnh
      · dsimp only [compKindQueryCode]; simp only [hnh, ↓reduceDIte]; exact primW_storeSlot_dummy
    · nomatch s
    · dsimp only [compKindQueryCode]
      let S0 := NSerS.ofNSerI (keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [true])
      exact primW_codeQueryNS (Nat.zero_le N)
        (fun off hoff => ⟨nwSerCodeS_length S0 regX off, sp_nwSerCodeS S0 regX off (by pm_omega) hwN
          (sp_keyIndChalSer S regQ_ge13 [true] (off + 5) (by dsimp only [NSerS.ofNSerI] at hoff; pm_omega))⟩)
        (fun _ hoff => sp_zeroLenGuardBlk hcap hoff) (fun off hoff => sp_keyIndRespDesCode hw4 (by pm_omega) hwN off hoff)
    · exact primW_storeSlot_dummy

/-- **`QueryW N` (`ExtWC`)** for `prefixLiftQueryCode`. -/
theorem prefixLiftQueryCode_queryW {ℓ w capM capS N : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    (h512 : 512 ≤ N) (hwN : w ≤ N) (_hcapM : capM ≤ N) (hcapS : capS ≤ N)
    (hGuardN : 18 * ℓ + 2 ^ 23 ≤ N) (hPtN : ptWidth Pt ≤ N) (h8ℓ : 8 * ℓ ≤ N) :
    QueryW N (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS) where
  primW g := by
    rcases g with (⟨o, ho⟩ | (s | gS)) | _
    · by_cases hnh : isNonHmacE2EOp o = true
      · simpa only [prefixLiftQueryCode, e2eOpGQ, e2eOpLQ, hnh, ↓reduceDIte] using
          e2eOp_primW MP (SJ ℓ Pt w hw0) hw0 h512 hwN hGuardN hPtN h8ℓ o ho hnh
      · dsimp only [prefixLiftQueryCode]; simp only [hnh, ↓reduceDIte]; exact primW_storeSlot_dummy
    · nomatch s
    · have hS : ∀ (gS : E2ESessionTag) (off : ℕ),
          let S0 := NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] gS)
          off + (5 + S0.len + 5) ≤ N → (nwSerCodeS S0 regX off).length = 5 + S0.len + 5 ∧ SmallP N (nwSerCodeS S0 regX off) :=
        fun gS off hoff => ⟨nwSerCodeS_length _ regX off, sp_nwSerCodeS _ regX off (by pm_omega) hwN
          (sp_e2eSessChalSer regQ_ge13 [true] gS (off + 5) (by dsimp only [NSerS.ofNSerI] at hoff; pm_omega))⟩
      cases gS with
      | tr | ch =>
        dsimp only [prefixLiftQueryCode]
        exact primW_codeQueryNS (Nat.zero_le N) (hS _) (fun _ hoff => sp_zeroLenGuardBlk hcapS hoff)
          (fun off hoff => sp_sLayKDesCode hw0 h512 hwN hPtN h8ℓ _ _ off hoff)
      | dl | ij =>
        dsimp only [prefixLiftQueryCode]
        exact primW_codeQueryNS (Nat.zero_le N) (hS _) (fun _ hoff => sp_rrGuardBlk (by pm_omega) hwN hcapS hoff)
          (fun off hoff => sp_sLayKDesCode hw0 h512 hwN hPtN h8ℓ _ _ off hoff)
      | cr =>
        dsimp only [prefixLiftQueryCode]
        exact primW_codeQueryNS (Nat.zero_le N) (hS _) (fun _ hoff => sp_zeroLenGuardBlk hcapS hoff)
          (fun off hoff => ⟨optBaseTailDesCode_length w off, sp_optBaseTailDesCode (by pm_omega) hwN (by unfold optBaseTailDesLen at hoff; pm_omega)⟩)
    · exact primW_storeSlot_dummy

/-- **`QueryL 16000` (`ExtLC`)** for `compKindQueryCode`. -/
theorem compKindQueryCode_queryL (S : Setup) (ℓ w cap : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (hw4 : 4 ≤ w) :
    QueryL 16000 (compKindQueryCode S ℓ Pt MP w hw hw4 cap) where
  len_le g := by
    rcases g with (⟨o, ho⟩ | (s | gK)) | _
    · by_cases hnh : isNonHmacE2EOp o = true
      · simp only [compKindQueryCode, hnh, ↓reduceDIte]
        have := e2eOpLQ_le MP (KIJ S ℓ Pt w hw) hw o ho hnh; dsimp only [e2eOpLQ] at this; pm_omega
      · simp only [compKindQueryCode, hnh, ↓reduceDIte]; exact nle
    · nomatch s
    · cases gK; dsimp only [compKindQueryCode, NSerS.ofNSerI]
      have := keyIndChalSer_len_le (ℓ := ℓ) (Pt := Pt) S w regQ_ge13; have := keyIndRespDesLen_le ℓ w Pt hw4; pm_omega
    · exact nle

/-- **`QueryL 6000` (`ExtLC`)** for `prefixLiftQueryCode`. -/
theorem prefixLiftQueryCode_queryL (ℓ w capM capS : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w) :
    QueryL 6000 (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS) where
  len_le g := by
    rcases g with (⟨o, ho⟩ | (s | gS)) | _
    · by_cases hnh : isNonHmacE2EOp o = true
      · simp only [prefixLiftQueryCode, hnh, ↓reduceDIte]
        have := e2eOpLQ_le MP (SJ ℓ Pt w hw0) hw0 o ho hnh; dsimp only [e2eOpLQ] at this; pm_omega
      · simp only [prefixLiftQueryCode, hnh, ↓reduceDIte]; exact nle
    · nomatch s
    · have hB32 : sLayKDesLen ℓ (ptWidth Pt) w Pt hw0 (.opt (ReductionDsl.B 32)) (adm_noTbl _ rfl) ≤ 500 := by
        unfold sLayKDesLen; rw [ndes_len_eq_static]
        have := ndesStaticLen_sLayK_le ℓ (ptWidth Pt) Pt (.opt (ReductionDsl.B 32)) (adm_noTbl _ rfl)
        dsimp only [ReductionDsl.B, ndesStaticLenB] at this; dsimp only [ReductionDsl.B]; pm_omega
      have hRR : sLayKDesLen ℓ (ptWidth Pt) w Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl) ≤ 600 := by
        unfold sLayKDesLen; rw [ndes_len_eq_static]
        have := ndesStaticLen_sLayK_le ℓ (ptWidth Pt) Pt (.opt recvResultT) (adm_noTbl _ rfl)
        dsimp only [recvResultT, PlainT, ndesStaticLenB] at this; dsimp only [recvResultT, PlainT]; pm_omega
      have hs := e2eSessChalSer_len_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 gS
      rcases gS with _ | _ | _ | _ | _ <;>
        (dsimp only [prefixLiftQueryCode, NSerS.ofNSerI, rrGuardLen, optBaseTailDesLen]; pm_omega)
    · exact nle

/-- **`QueryR C` (`ExtRC`, `3 ≤ C`)** for `compKindQueryCode`. -/
theorem compKindQueryCode_queryR {C : ℕ} (hC : 3 ≤ C) (S : Setup) (ℓ w cap : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (hw4 : 4 ≤ w) :
    QueryR C (compKindQueryCode S ℓ Pt MP w hw hw4 cap) where
  req_le _ := hC

/-- **`QueryR C` (`ExtRC`, `3 ≤ C`)** for `prefixLiftQueryCode`. -/
theorem prefixLiftQueryCode_queryR {C : ℕ} (hC : 3 ≤ C) (ℓ w capM capS : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w) :
    QueryR C (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS) where
  req_le _ := hC

private theorem e2eOp_XQ_pow8_core {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (BJ : WireBij W J)
    (ho : (modelRawTbl ℓ Pt W MP (.inr (.inr (.inr (.inr .pow8))))).isSome = true)
    (x : ((e2eIface ℓ Pt W MP J).dom (.inl (.inl ⟨.inr (.inr (.inr (.inr .pow8))), ho⟩))).denote) :
    let o0 : E2EOp ℓ Pt MP := .inr (.inr (.inr (.inr .pow8)))
    let qlen := (bEnc ((e2eWireBij ℓ Pt W MP J BJ).toQ (.inl (.inl ⟨o0, ho⟩)) x)).length
    0 + 2 * (5 + (pqxdhOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, false] .pow8).time x + 5) +
        (qlen + 2 ^ 17) + 2 ^ 17 + 5 + wordBaseTD w (2 ^ 17) + 14 ≤
      97 * qlen + wordBaseTD w (2 ^ 17) + 2 * 2 ^ 17 + 439 := by
  have hb := congrArg List.length (e2eOpSer_bits MP J BJ w (.inr (.inr (.inr (.inr .pow8)))) ho rfl x)
  have ht := pqxdhOpDomSer_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, false] .pow8 x
  dsimp only [e2eOpSer, NSerS.ofNSerI] at hb; rw [hb] at ht; pm_omega

/-- Tight `.pow8` `XQ` bound under `18 ≤ w ≤ 2048`. -/
theorem compKindQueryCode_XQ_pow8_le (S : Setup) (ℓ w cap : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (hw4 : 4 ≤ w)
    (hw18 : 18 ≤ w) (hw2048 : w ≤ 2048)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP (.inr (.inr (.inr (.inr .pow8))))).isSome = true)
    (x : ((CKI S ℓ Pt MP w hw).dom (.inl (.inl ⟨.inr (.inr (.inr (.inr .pow8))), ho⟩))).denote) :
    let g0 : (CKI S ℓ Pt MP w hw).Tag := .inl (.inl ⟨.inr (.inr (.inr (.inr .pow8))), ho⟩)
    (compKindQueryCode S ℓ Pt MP w hw hw4 cap).XQ g0 x ≤
      97 * (bEnc (⟨g0, x⟩ : WDom (CKI S ℓ Pt MP w hw))).length +
        13 * (2 ^ 17 / w) + 2 * 2 ^ 17 + 439 := by
  have h1 : (compKindQueryCode S ℓ Pt MP w hw hw4 cap).XQ (.inl (.inl ⟨.inr (.inr (.inr (.inr .pow8))), ho⟩)) x ≤
      97 * (bEnc (⟨.inl (.inl ⟨.inr (.inr (.inr (.inr .pow8))), ho⟩), x⟩ : WDom (CKI S ℓ Pt MP w hw))).length +
        wordBaseTD w (2 ^ 17) + 2 * 2 ^ 17 + 439 :=
    e2eOp_XQ_pow8_core (w := w) MP (KIJ S ℓ Pt w hw) (KIB S ℓ Pt w hw) ho x
  have h2 := wordBaseTD_pow17_le hw18 hw2048
  pm_omega

/-- Tight `.pow8` `XQ` bound on `prefixLiftQueryCode`, valid for all `w > 0` (`4 ≤ w`). -/
theorem prefixLiftQueryCode_XQ_pow8_all (ℓ w capM capS : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    (ho : (modelRawTbl ℓ Pt (SessG ℓ) MP (.inr (.inr (.inr (.inr .pow8))))).isSome = true)
    (x : ((PLI ℓ Pt MP w hw0).dom (.inl (.inl ⟨.inr (.inr (.inr (.inr .pow8))), ho⟩))).denote) :
    let g0 : (PLI ℓ Pt MP w hw0).Tag := .inl (.inl ⟨.inr (.inr (.inr (.inr .pow8))), ho⟩)
    (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).XQ g0 x ≤
      97 * (bEnc (⟨g0, x⟩ : WDom (PLI ℓ Pt MP w hw0))).length +
        wordBaseTD w (2 ^ 17) + 2 * 2 ^ 17 + 439 :=
  e2eOp_XQ_pow8_core MP (SJ ℓ Pt w hw0) (SB ℓ Pt w hw0) ho x

private theorem e2eOpRawExt_of_dyn {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    (o : E2EOp ℓ Pt MP) (hdyn : isDynAnsE2EOp o = true) (n : ℕ) : e2eOpRawExt ℓ o n = n + 18 * ℓ + 2 ^ 18 := by
  rcases o with (_ | (_ | _)) | ((_ | _) | os | (_ | _)) <;> try exact Bool.noConfusion hdyn
  cases os <;> first | exact Bool.noConfusion hdyn | rfl

private theorem e2eOpRawExt_of_not_dyn {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    (o : E2EOp ℓ Pt MP) (hdynF : isDynAnsE2EOp o = false) (n : ℕ) : e2eOpRawExt ℓ o n = e2eOpRawExt ℓ o 0 := by
  rcases o with (_ | (_ | _)) | ((_ | _) | os | (osp | _)) <;> try rfl
  · cases os <;> first | exact Bool.noConfusion hdynF | rfl
  · cases osp <;> rfl

private theorem e2eOpGuardCap_le_dyn {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    (o : E2EOp ℓ Pt MP) (hdyn : isDynAnsE2EOp o = true) : e2eOpGuardCap ℓ o ≤ 18 * ℓ + 8192 := by
  rcases o with (_ | (_ | _)) | ((_ | _) | os | (_ | _)) <;> try exact Bool.noConfusion hdyn
  cases os <;> first | exact Bool.noConfusion hdyn | (dsimp only [e2eOpGuardCap]; pm_omega)

/-- Tight dynamic-op `XQ` bound (`qlen` slope `= 99 ≤ 241`) for `compKindQueryCode`. -/
theorem compKindQueryCode_XQ_dyn_le (S : Setup) (ℓ w cap : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (hw4 : 4 ≤ w)
    (o : E2EOp ℓ Pt MP) (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true) (hdyn : isDynAnsE2EOp o = true)
    (x : ((CKI S ℓ Pt MP w hw).dom (.inl (.inl ⟨o, ho⟩))).denote) :
    (compKindQueryCode S ℓ Pt MP w hw hw4 cap).XQ (.inl (.inl ⟨o, ho⟩)) x ≤
      99 * (bEnc (⟨.inl (.inl ⟨o, ho⟩), x⟩ : WDom (CKI S ℓ Pt MP w hw))).length +
        3400 * ℓ + 10 * w + 2100000 := by
  let Bij := compKindBij S ℓ Pt MP w hw
  have hnh : isNonHmacE2EOp o = true := by
    rcases o with (_ | (_ | _)) | ((_ | _) | os | (_ | _)) <;> try exact Bool.noConfusion hdyn
    cases os <;> first | exact Bool.noConfusion hdyn | rfl
  have hpowF : isPow8E2EOp o = false := by
    rcases o with (_ | (_ | _)) | ((_ | _) | _ | (_ | _)) <;> first | exact Bool.noConfusion hdyn | rfl
  have hst := e2eOpSer_stk_le MP (KIJ S ℓ Pt w hw) w o ho hnh
  have hb := congrArg List.length (e2eOpSer_bits MP (KIJ S ℓ Pt w hw) (KIB S ℓ Pt w hw) w o ho hnh x)
  have ht := e2eOpSer_dyn_time_le MP (KIJ S ℓ Pt w hw) w o ho hnh hdyn x
  rw [hb] at ht
  have hk := e2eOpCod_dyn_layK_le MP (KIJ S ℓ Pt w hw) o ho hdyn
  have hcap_le := e2eOpGuardCap_le_dyn (MP := MP) o hdyn
  have hraw_eq := e2eOpRawExt_of_dyn (MP := MP) o hdyn
  have hmul : (layK (sLay ℓ Pt ((e2eIface ℓ Pt (keyIndSpec S) MP (KIJ S ℓ Pt w hw)).cod (.inl (.inl ⟨o, ho⟩)))
        (adm_noTbl _ (e2eOpCod_adm MP _ o ho))) + 1) * (e2eOpGuardCap ℓ o + 1) ≤ 186 * (18 * ℓ + 8193) :=
    Nat.mul_le_mul (Nat.add_le_add_right hk 1) (Nat.add_le_add_right hcap_le 1)
  change (compKindQueryCode S ℓ Pt MP w hw hw4 cap).XQ (.inl (.inl ⟨o, ho⟩)) x ≤
    99 * (bEnc (Bij.toQ (.inl (.inl ⟨o, ho⟩)) x)).length + 3400 * ℓ + 10 * w + 2100000
  dsimp only [compKindQueryCode, e2eOpXQ]; simp only [hnh, ↓reduceDIte, hpowF, Bool.false_eq_true, ↓reduceIte, hraw_eq]
  unfold ndesTD; dsimp only [Bij, compKindBij] at ht hmul ⊢; pm_omega

/-- Tight per-op `XQ` bound on every static non-`.pow8` `MPrimG` op of `compKindQueryCode`. -/
theorem compKindQueryCode_XQ_static_le (S : Setup) (ℓ w cap : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (hw4 : 4 ≤ w)
    (o : E2EOp ℓ Pt MP) (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hdynF : isDynAnsE2EOp o = false) (hpowF : isPow8E2EOp o = false)
    (x : ((CKI S ℓ Pt MP w hw).dom (.inl (.inl ⟨o, ho⟩))).denote) :
    let J := KIJ S ℓ Pt w hw
    let codT := (e2eIface ℓ Pt (keyIndSpec S) MP J).cod (.inl (.inl ⟨o, ho⟩))
    (compKindQueryCode S ℓ Pt MP w hw hw4 cap).XQ (.inl (.inl ⟨o, ho⟩)) x ≤
      321 * (bEnc (⟨.inl (.inl ⟨o, ho⟩), x⟩ : WDom (CKI S ℓ Pt MP w hw))).length +
        2 * e2eOpRawExt ℓ o 0 +
        (layK (sLay ℓ Pt codT (adm_noTbl codT (e2eOpCod_adm MP J o ho))) + 1) * (e2eOpGuardCap ℓ o + 1) +
        10 * w + 5500 := by
  dsimp only; let Bij := compKindBij S ℓ Pt MP w hw
  by_cases hnh : isNonHmacE2EOp o = true
  · have hst := e2eOpSer_stk_le MP (KIJ S ℓ Pt w hw) w o ho hnh
    have hb := congrArg List.length (e2eOpSer_bits MP (KIJ S ℓ Pt w hw) (KIB S ℓ Pt w hw) w o ho hnh x)
    have ht := e2eOpSer_time_le MP (KIJ S ℓ Pt w hw) w o ho hnh x
    rw [hb] at ht; have hRawStat := e2eOpRawExt_of_not_dyn (MP := MP) o hdynF
    change (compKindQueryCode S ℓ Pt MP w hw hw4 cap).XQ (.inl (.inl ⟨o, ho⟩)) x ≤
      321 * (bEnc (Bij.toQ (.inl (.inl ⟨o, ho⟩)) x)).length + _ + _ + 10 * w + 5500
    dsimp only [compKindQueryCode, e2eOpXQ]; simp only [hnh, ↓reduceDIte, hpowF, Bool.false_eq_true, ↓reduceIte, hRawStat]
    unfold ndesTD; dsimp only [Bij, compKindBij] at ht ⊢; pm_omega
  · dsimp only [compKindQueryCode]; rw [dite_eq_right (fun h => absurd h hnh)]; exact Nat.zero_le _

end QueryAssembly

/-! ## 5. Honest Answer-Validity Bridges (`compKindAnsPred` & `prefixLiftAnsPred`) -/

section HonestAns

theorem sessionGameAnsBound_le_sessionIOBound (ℓ qep n : ℕ) :
    sessionGameAnsBound ℓ qep n ≤ sessionIOBound ℓ qep n := by unfold sessionIOBound; pm_omega

theorem shortAnsAt_mono {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {b₁ b₂ : spec.Domain → ℕ} {q : spec.Domain} {a : spec.Range q}
    (h : ShortAnsAt spec b₁ q a) (hle : b₁ q ≤ b₂ q) : ShortAnsAt spec b₂ q a := by
  unfold ShortAnsAt at h ⊢; pm_omega

section MPrimBudgetSec
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]

private theorem mprimBudget_le_e2eOp (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (BJ : WireBij W J)
    (o : E2EOp ℓ Pt MP) (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (x : ((e2eIface ℓ Pt W MP J).dom (.inl (.inl ⟨o, ho⟩))).denote)
    {bW : W.Domain → ℕ} :
    let q := (e2eWireBij ℓ Pt W MP J BJ).toQ (.inl (.inl ⟨o, ho⟩)) x
    ansBudgetSum (mprimTightBudget ℓ) bW q ≤ e2eOpGuardCap ℓ o ∧
      ansBudgetSum (mprimAnsBudget ℓ) bW q ≤ e2eOpRawExt ℓ o (bEnc q).length := by
  dsimp only
  have hsub : ∀ sq : SessPrimQuery ℓ Pt, (bEnc sq).length ≤
      (bEnc (Sum.inl (Sum.inr sq) : (MPrimG ℓ Pt + W).Domain)).length := fun sq => by
    change (BitCodec.encode sq).length ≤ (false :: true :: BitCodec.encode sq).length; simp only [List.length_cons]; pm_omega
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact Bool.noConfusion ho
  all_goals
    dsimp only [e2eWireBij, liftToQ, e2ePrimBij, e2eToP, modelRawTbl, e2eRawTbl, pqxdhRawEntry,
      Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPE,
      Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPP,
      Computational.Proofs.ReductionDsl.OpQuery.WireBij.lift, Option.get, Sum.elim]
  any_goals (dsimp only [ansBudgetSum, mprimTightBudget, sessPrimTightAnsBudget, e2eOpGuardCap, mprimAnsBudget, sessPrimAnsBudget, e2eOpRawExt]; pm_omega)
  · cases os <;> (
      dsimp only [ansBudgetSum, mprimTightBudget, sessPrimTightAnsBudget, e2eOpGuardCap, mprimAnsBudget, sessPrimAnsBudget, e2eOpRawExt]
      constructor <;> first | exact le_rfl | pm_omega | (refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_right (hsub _) _) _); pm_omega))
  · cases osp <;> (dsimp only [ansBudgetSum, mprimTightBudget, sessPrimTightAnsBudget, e2eOpGuardCap, mprimAnsBudget, sessPrimAnsBudget, e2eOpRawExt]; pm_omega)
  · cases op <;> (try rcases x with ⟨_, _, _⟩) <;>
      (dsimp only [pqxdhQ, ansBudgetSum, mprimTightBudget, primTightAnsBudget, e2eOpGuardCap, mprimAnsBudget, primAnsBudget, e2eOpRawExt]; pm_omega)

/-- Exact op-for-op equality between `mprimTightBudget ℓ` and `e2eOpGuardCap ℓ o`. -/
theorem mprimTightBudget_le_e2eOpGuardCap [BitCodec (Σ q : W.Domain, W.Range q)]
    (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (BJ : WireBij W J)
    (o : E2EOp ℓ Pt MP) (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (x : ((e2eIface ℓ Pt W MP J).dom (.inl (.inl ⟨o, ho⟩))).denote)
    {bW : W.Domain → ℕ} :
    ansBudgetSum (mprimTightBudget ℓ) bW ((e2eWireBij ℓ Pt W MP J BJ).toQ (.inl (.inl ⟨o, ho⟩)) x) ≤ e2eOpGuardCap ℓ o :=
  (mprimBudget_le_e2eOp MP J BJ o ho x).1

/-- Every `mprimAnsBudget ℓ` fits inside `e2eOpRawExt ℓ o |encode q|`. -/
theorem mprimAnsBudget_le_e2eOpRawExt [BitCodec (Σ q : W.Domain, W.Range q)]
    (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (BJ : WireBij W J)
    (o : E2EOp ℓ Pt MP) (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (x : ((e2eIface ℓ Pt W MP J).dom (.inl (.inl ⟨o, ho⟩))).denote)
    {bW : W.Domain → ℕ} :
    let q := (e2eWireBij ℓ Pt W MP J BJ).toQ (.inl (.inl ⟨o, ho⟩)) x
    ansBudgetSum (mprimAnsBudget ℓ) bW q ≤ e2eOpRawExt ℓ o (bEnc q).length :=
  (mprimBudget_le_e2eOp MP J BJ o ho x).2

end MPrimBudgetSec

/-- Direct bridge from `ansBudgetSum (mprimTightBudget ℓ) (keyIndAnsBudget S)` to `compKindAnsPred`. -/
theorem compKindAnsPred_of_shortAnsAt {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (hcap : 9 * ℓ + 2 ^ 23 ≤ cap)
    (g : (CKI S ℓ Pt MP w hw).Tag) (x : ((CKI S ℓ Pt MP w hw).dom g).denote)
    (y : ((CKI S ℓ Pt MP w hw).cod g).denote)
    (hShort : ShortAnsAt (MPrimG ℓ Pt + keyIndSpec S) (ansBudgetSum (mprimTightBudget ℓ) (keyIndAnsBudget S))
      ((compKindBij S ℓ Pt MP w hw).toQ g x) ((compKindBij S ℓ Pt MP w hw).ansFwd g x y)) :
    compKindAnsPred S ℓ Pt MP w hw cap g x y := by
  rcases g with (⟨o, ho⟩ | (s | gK)) | _
  · exact fun _ => shortAnsAt_mono hShort (mprimTightBudget_le_e2eOpGuardCap MP _ (KIB S ℓ Pt w hw) o ho x)
  · nomatch s
  · cases (gK : E2EKeyIndTag); dsimp only [compKindAnsPred]
    exact shortAnsAt_mono hShort (by change keyIndAnsBudget S (keyIndQdec x) ≤ cap; dsimp only [keyIndAnsBudget]; pm_omega)
  · trivial

/-- `prefixLiftAnsPred` from `ShortAnsAt` plus `rrFitsW w` on `.dl`/`.ij`. -/
theorem prefixLiftAnsPred_of_shortAnsAt {ℓ w capM capS bSess : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (_hcapM : 9 * ℓ + 2 ^ 23 ≤ capM) (hcapS : bSess ≤ capS)
    (g : (PLI ℓ Pt MP w hw0).Tag) (x : ((PLI ℓ Pt MP w hw0).dom g).denote)
    (y : ((PLI ℓ Pt MP w hw0).cod g).denote)
    (hShort : ShortAnsAt (MPrimG ℓ Pt + SessG ℓ) (ansBudgetSum (mprimTightBudget ℓ) (fun _ => bSess))
      ((prefixWireBij ℓ Pt MP w hw0).toQ g x) ((prefixWireBij ℓ Pt MP w hw0).ansFwd g x y))
    (hRR : match g with
      | .inl (.inr (.inr .dl)) | .inl (.inr (.inr .ij)) => rrFitsW w (y.map (recvResultDec (ℓ := ℓ) (Pt := Pt)))
      | _ => True) :
    prefixLiftAnsPred ℓ Pt MP w hw0 capM capS g x y := by
  rcases g with (⟨o, ho⟩ | (s | gS)) | _
  · exact fun _ => shortAnsAt_mono hShort (mprimTightBudget_le_e2eOpGuardCap MP _ (SB ℓ Pt w hw0) o ho x)
  · nomatch s
  · rcases gS with _ | _ | _ | _ | _ <;>
      (dsimp only [prefixLiftAnsPred]; first | exact shortAnsAt_mono hShort hcapS | exact ⟨shortAnsAt_mono hShort hcapS, hRR⟩)
  · trivial

/-- Helper converting counter bounds `t < 2 ^ 32 ∧ i < 2 ^ 33` (`33 ≤ w`) into `rrFitsW w`. -/
theorem rrFitsW_of_lt_33 {M : Type} {w : ℕ} (hw33 : 33 ≤ w) (r : Option (RR M))
    (h : ∀ t i m, r = some (.accepted t i m) → t < 2 ^ 32 ∧ i < 2 ^ 33) : rrFitsW w r := by
  rcases r with _ | (_ | ⟨t, i, m⟩)
  · trivial
  · trivial
  · obtain ⟨ht, hi⟩ := h t i m rfl
    have := Nat.pow_le_pow_right (n := 2) nle (show 32 ≤ w by pm_omega)
    have := Nat.pow_le_pow_right (n := 2) nle hw33
    exact ⟨by unfold Fits; pm_omega, by unfold Fits; pm_omega⟩

private theorem mprimAnsEnc_dflt_len_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (hPt : ptWidth Pt ≤ 512) (mq : (MPrimG ℓ Pt).Domain) :
    (mprimAnsEnc ℓ Pt mq
      (match mq with | .inl p => primDflt p | .inr q => @Inhabited.default _ (instInhabitedSessPrimRange ℓ Pt q))).length ≤ 1024 := by
  rcases mq with pq | ⟨op, args⟩
  · cases pq <;> exact nle
  · rcases op with os | og | osp | _ | _ | oc | _
    · cases os <;> first
        | (dsimp only [mprimAnsEnc, sessPrimSpec]; rw [encode_prod_len, encode_publicKey_len, encode_bitvec_len]; exact nle)
        | (dsimp only [mprimAnsEnc, sessPrimSpec]; rw [encode_prod_len, encode_prod_len, encode_prod_len]; simp only [encode_bitvec_len]; exact nle)
        | (dsimp only [mprimAnsEnc, sessPrimSpec]; rw [encode_bitvec_len]; exact nle)
        | exact nle
    · cases og <;> first
        | (dsimp only [mprimAnsEnc, sessPrimSpec]; rw [encode_prod_len]; simp only [encode_bitvec_len]; exact nle)
        | (dsimp only [mprimAnsEnc, sessPrimSpec]; rw [encode_bitvec_len]; exact nle)
        | (dsimp only [mprimAnsEnc, sessPrimSpec, instInhabitedSessPrimRange, instInhabitedSessCod]; change ptWidth Pt ≤ 1024; pm_omega)
        | exact nle
    · cases osp <;> exact nle
    · dsimp only [mprimAnsEnc, sessPrimSpec]; rw [encode_publicKey_len]; exact nle
    · exact nle
    · cases oc <;> exact nle
    · dsimp only [mprimAnsEnc, sessPrimSpec, instInhabitedSessPrimRange, instInhabitedSessCod]; change ptWidth Pt ≤ 1024; pm_omega

/-- `modelDflt` fallback validity (`hd`) for `prefixLiftAnsPred`. -/
theorem prefixLiftAnsPred_dflt {ℓ w capM capS : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (hPt : ptWidth Pt ≤ 512) (_hcapM : 8 * ℓ + 1024 ≤ capM) (hcapS : 1 ≤ capS)
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    (g : (PLI ℓ Pt MP w hw0).Tag) (x : ((PLI ℓ Pt MP w hw0).dom g).denote) :
    prefixLiftAnsPred ℓ Pt MP w hw0 capM capS g x
      ((PLI ℓ Pt MP w hw0).dec g x
        (modelDflt ℓ Pt (SessG ℓ) bhModelSmDefault ((PLI ℓ Pt MP w hw0).enc g x))) := by
  rcases g with (⟨o, ho⟩ | (s | gS)) | _
  · intro _; have h1 := mprimAnsEnc_dflt_len_le (ℓ := ℓ) hPt; have hg := one_zero_two_four_le_e2eOpGuardCap ℓ o
    rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
    · exact Bool.noConfusion ho
    all_goals (dsimp only [prefixLiftAnsPred]; rw [shortAnsAt_prefixWire_iff]; dsimp_e2e_dflt)
    · exact le_trans (h1 (.inr ⟨.curve .decEncCheck, x⟩)) hg
    · exact le_trans (h1 (.inr ⟨.curve .checkRatchetKeyOnCurve, x⟩)) hg
    · exact le_trans (h1 (.inr ⟨.ptEnc, x⟩)) hg
    · exact le_trans (h1 (.inr ⟨.ptDec, x⟩)) hg
    · let d0 := @Inhabited.default _ (instInhabitedSessPrimRange ℓ Pt ⟨.sym os, symIn ℓ Pt os x⟩)
      change (mprimAnsEnc ℓ Pt (.inr ⟨.sym os, symIn ℓ Pt os x⟩) (symOutInv ℓ Pt os (symOut ℓ Pt os d0))).length ≤ _
      rw [symOutInv_symOut]; exact le_trans (h1 (.inr ⟨.sym os, symIn ℓ Pt os x⟩)) hg
    · let d0 := @Inhabited.default _ (instInhabitedSessPrimRange ℓ Pt ⟨.spqr osp, spqrIn ℓ Pt osp x⟩)
      change (mprimAnsEnc ℓ Pt (.inr ⟨.spqr osp, spqrIn ℓ Pt osp x⟩) (spqrOutInv ℓ Pt osp (spqrOut ℓ Pt osp d0))).length ≤ _
      rw [spqrOutInv_spqrOut]; exact le_trans (h1 (.inr ⟨.spqr osp, spqrIn ℓ Pt osp x⟩)) hg
    · rw [pqxdhRawEnc_dec ℓ Pt op x]; exact le_trans (h1 (.inl (pqxdhQ ℓ Pt op x))) hg
  · nomatch s
  · rcases gS with _ | _ | _ | _ | _ <;>
      (dsimp only [prefixLiftAnsPred]; rw [shortAnsAt_prefixWire_iff]; first | exact hcapS | exact ⟨hcapS, trivial⟩)
  · trivial

private theorem e2eOp_sim_shortAnsAt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (hPt : ∀ p : Pt, (bEnc p).length ≤ 512)
    (MP : ModelPrimArgs ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (BJ : WireBij W J)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt W MP o).isSome = true)
    (x : ((e2eIface ℓ Pt W MP J).dom (.inl (.inl ⟨o, ho⟩))).denote)
    (u : (unifSpec + (MPrimG ℓ Pt + W)).Range ((e2eIface ℓ Pt W MP J).enc (.inl (.inl ⟨o, ho⟩)) x))
    (hu : u ∈ support (MP.sim W ((e2eIface ℓ Pt W MP J).enc (.inl (.inl ⟨o, ho⟩)) x))) :
    ShortAnsAt (MPrimG ℓ Pt + W) (ansBudgetSum (mprimTightBudget ℓ) (fun _ => 0))
      ((e2eWireBij ℓ Pt W MP J BJ).toQ (.inl (.inl ⟨o, ho⟩)) x)
      ((e2eWireBij ℓ Pt W MP J BJ).ansFwd (.inl (.inl ⟨o, ho⟩)) x
        ((e2eIface ℓ Pt W MP J).dec (.inl (.inl ⟨o, ho⟩)) x u)) := by
  have hMP := answersFitAt_sum (primImpl_tightShortAnsAt hP hSpqr)
    (sessPrimImpl_tightShortAnsAt ℓ Pt hPt MP.sp.C MP.sp.K MP.sp.Dh MP.sp.encPt MP.sp.encT MP.sp.decT MP.sp.lam)
  have hS : ∀ (sq : SessPrimQuery ℓ Pt) (ans : (sessPrimSpec ℓ Pt).Range sq),
      sessPrimImpl ℓ Pt MP.sp.C MP.sp.K MP.sp.Dh MP.sp.encPt MP.sp.encT MP.sp.decT MP.sp.lam sq = pure ans →
      ShortAnsAt (MPrimG ℓ Pt + W) (ansBudgetSum (mprimTightBudget ℓ) (fun _ => 0)) (.inl (.inr sq)) ans :=
    fun sq ans h => (shortAnsAt_sum_inl_iff (MPrimG ℓ Pt) W (mprimTightBudget ℓ) (fun _ => 0) _ _).2
      (hMP (.inr sq) ans (by change ans ∈ support (sessPrimImpl ℓ Pt MP.sp.C MP.sp.K MP.sp.Dh MP.sp.encPt MP.sp.encT MP.sp.decT MP.sp.lam sq); rw [h, support_pure]; exact Set.mem_singleton _))
  revert u hu
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact Bool.noConfusion ho
  all_goals
    (dsimp_e2e_sim; intro u hu; try rw [primImpl_eq_pure_primAns] at hu
     rw [liftM_pure, support_pure] at hu; rw [Set.mem_singleton_iff.1 hu])
  · exact hS ⟨.curve .decEncCheck, x⟩ _ rfl
  · exact hS ⟨.curve .checkRatchetKeyOnCurve, x⟩ _ rfl
  · exact hS ⟨.ptEnc, x⟩ _ rfl
  · exact hS ⟨.ptDec, x⟩ _ rfl
  · rw [symOutInv_symOut]; exact hS ⟨.sym os, symIn ℓ Pt os x⟩ _ rfl
  · rw [spqrOutInv_spqrOut]; exact hS ⟨.spqr osp, spqrIn ℓ Pt osp x⟩ _ rfl
  · rw [pqxdhRawEnc_dec ℓ Pt op x]
    exact (shortAnsAt_sum_inl_iff (MPrimG ℓ Pt) W (mprimTightBudget ℓ) (fun _ => 0) _ _).2
      (hMP (.inl (pqxdhQ ℓ Pt op x)) _ (by rw [QueryImpl.add_apply_inl, primImpl_eq_pure_primAns, support_pure]; exact Set.mem_singleton _))

private theorem e2eOp_sim_is_pure {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt W MP o).isSome = true)
    (x : ((e2eIface ℓ Pt W MP J).dom (.inl (.inl ⟨o, ho⟩))).denote) :
    ∃ a, MP.sim W ((e2eIface ℓ Pt W MP J).enc (.inl (.inl ⟨o, ho⟩)) x) = pure a := by
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact Bool.noConfusion ho
  all_goals (dsimp_e2e_pure; (try rw [primImpl_eq_pure_primAns]); exact ⟨_, liftM_pure _⟩)

/-- Stage-1 `stageOneModelImpl` answer validity on `prefixLiftIface`. -/
theorem prefixLiftAnsPred_stageOneModelImpl {ℓ w capM capS : ℕ}
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (bEnc p).length ≤ 512)
    (MP : ModelPrimArgs ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hw0 : 0 < w) (hcapM : 9 * ℓ + 2 ^ 23 ≤ capM) (hcapS : 1 ≤ capS)
    (g : (PLI ℓ Pt MP w hw0).Tag) (x : ((PLI ℓ Pt MP w hw0).dom g).denote)
    (u : (unifSpec + (MPrimG ℓ Pt + SessG ℓ)).Range ((PLI ℓ Pt MP w hw0).enc g x))
    (hu : u ∈ support (stageOneModelImpl MP ((PLI ℓ Pt MP w hw0).enc g x))) :
    prefixLiftAnsPred ℓ Pt MP w hw0 capM capS g x ((PLI ℓ Pt MP w hw0).dec g x u) := by
  have hPtW : ptWidth Pt ≤ 512 := hPt default
  rcases g with (⟨o, ho⟩ | (s | gS)) | _
  · refine prefixLiftAnsPred_of_shortAnsAt MP hw0 hcapM (Nat.zero_le capS) (.inl (.inl ⟨o, ho⟩)) x _
      (e2eOp_sim_shortAnsAt hPt MP hP hSpqr _ (SB ℓ Pt w hw0) o ho x u ?_) trivial
    obtain ⟨a, ha⟩ := e2eOp_sim_is_pure MP (SJ ℓ Pt w hw0) o ho x
    change u ∈ support (simulateQ _ (MP.sim (SessG ℓ) ((e2eIface ℓ Pt (SessG ℓ) MP _).enc (.inl (.inl ⟨o, ho⟩)) x))) at hu
    rw [ha, simulateQ_pure] at hu; rwa [ha]
  · nomatch s
  · have hq : ∀ s : (SessG ℓ).Domain, stageOneModelImpl MP (.inr (.inr s)) = pure (bhModelSmDefault s) := fun s => by
      change simulateQ (QueryImpl.ofLift unifSpec ProbComp + fun q => pure (bhModelSmDefault q))
        (liftM (OracleSpec.query (spec := unifSpec + SessG ℓ) (.inr s))) = pure (bhModelSmDefault s)
      rw [simulateQ_query]; rfl
    have hfin : ∀ (s : (SessG ℓ).Domain) (u : (unifSpec + (MPrimG ℓ Pt + SessG ℓ)).Range (.inr (.inr s))),
        u ∈ support (stageOneModelImpl MP (.inr (.inr s))) → u = bhModelSmDefault s :=
      fun s u hu' => by rw [hq, support_pure] at hu'; exact Set.mem_singleton_iff.1 hu'
    have hu_eq : u = modelDflt ℓ Pt (SessG ℓ) bhModelSmDefault ((PLI ℓ Pt MP w hw0).enc (.inl (.inr (.inr gS))) x) := by
      cases gS
      · rcases x with ⟨_, _, _⟩; exact hfin _ u hu
      · rcases x with ⟨_, _, _, _⟩; exact hfin _ u hu
      · rcases x with ⟨_, _⟩; exact hfin _ u hu
      · rcases x with ⟨_, _⟩; exact hfin _ u hu
      · exact hfin _ u hu
    exact @Eq.substr _ (fun v => prefixLiftAnsPred ℓ Pt MP w hw0 capM capS (.inl (.inr (.inr gS))) x
      ((PLI ℓ Pt MP w hw0).dec (.inl (.inr (.inr gS))) x v)) _ _ hu_eq
      (prefixLiftAnsPred_dflt (capM := capM) (capS := capS) hPtW (by pm_omega) hcapS MP hw0 (.inl (.inr (.inr gS))) x)
  · trivial

end HonestAns

end ActiveAndHonest

/-! ## 5. Halt-aware touched query-codec contracts (`QueryCodeOKOnHT`) -/

section QueryTouched

/-! ### 5.1 `noTblSer_t`, `nserBranch_t`, and query serializer `*_t` lemmas -/

theorem noTblSer_t {S₀ : Sig} [SigCodec S₀] {w : ℕ} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (t : Ty S₀) (ht : t.NoTbl) (π : List Bool) : NSerST (noTblSer (w := w) h13 t ht π) := by
  intro ι spec _ _ M p o hb H R v acc hc
  dsimp only [noTblSer] at hc; rw [noTblSerCode_eq] at hc
  obtain ⟨_, hg⟩ := noTblSer_detBT (spec := spec) (w := w) (M := M) (p := p) h13 t ht π o hb H R v acc hc
  rw [noTblSchema_serLen, noTblSchema_serStk] at hg; exact hg.toBlockTouched

theorem nserBranch_t {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S₀} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerI w enc lenR t (π ++ [true])} {B : NSerI w enc lenR u (π ++ [true])}
    (hA : NSerIT A) (hB : NSerIT B) : NSerIT (nserBranch h13 A B) :=
  Compile.Touched.NativePhase.nserBranch_t h13 hA hB

theorem sidChalSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (S : Setup) (w : ℕ)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (π : List Bool) :
    NSerIT (sidChalSer (ℓ := ℓ) (Pt := Pt) S w h13 pre π) := by
  unfold sidChalSer
  repeat (refine nserBranch_t h13 (nserPrefixed_t h13 _ (sessFlatSer_t h13 _ rfl _)) ?_)
  exact nserPrefixed_t h13 _ (sessFlatSer_t h13 _ rfl _)

theorem keyIndChalSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (S : Setup) (w : ℕ)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) :
    NSerIT (keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w h13 pre) := by
  unfold keyIndChalSer
  repeat (refine nserBranch_t h13 ?_ ?_; first | exact nserPrefixed_t h13 _ (sessFlatSer_t h13 _ rfl _) | exact sidChalSer_t S w h13 _ _)
  exact nserPrefixed_t h13 _ (sessFlatSer_t h13 _ rfl _)

theorem e2eSessChalSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (g : E2ESessionTag) :
    NSerIT (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g) := prefixedFlatSer_t h13 _ _ _

theorem e2eOpSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ)
    (o : (ReductionDsl.atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (hnh : isNonHmacE2EOp o = true) :
    NSerST (e2eOpSer MP J w o ho hnh).2 :=
  e2eOpSer_elim MP J w (fun S => NSerST S.2)
    (fun so hf _ => NSerS.ofNSerI_t (sessDomSer_t w regQ_ge13 [false, true] so hf))
    (nsersPrefixed_t regQ_ge13 _ (noTblSer_t regQ_ge13 _ _ []))
    (fun _ => NSerS.ofNSerI_t (prefixedFlatSer_t regQ_ge13 _ _ _)) o ho hnh

/-! ### 5.2 Deserializer `DesFOKNT` helpers (`desFOKNT_drop_fits`, `optRecvResult`) -/

theorem desFOKNT_drop_fits {S₀ : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w lD hb : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {p : RProg} {o : ℕ} {Keep : Fin numRegs → Prop} {t : Ty S₀}
    {tD : ℕ → ℕ} {In : List Bool → t.denote → Prop} (htD : ∀ m, m ≤ tD m)
    (h : DesFOKNT (spec := spec) w M enc p o lD hb regC regQ regT regX Keep t tD
      (fun bs v => In bs v ∧ Fits w bs.length)) :
    DesFOKNT (spec := spec) w M enc p o lD hb regC regQ regT regX Keep t tD In := by
  refine ⟨desFOKN_drop_fits htD h.1, fun pre bs v hIn => ?_⟩
  by_cases hf : Fits w bs.length
  · exact h.2 pre bs v ⟨hIn, hf⟩
  · intro _ _ _ hc _; exact absurd (fits_mono hc.2.2.2.2.2.2.2 (le_trans (htD bs.length) (Nat.le_add_left _ _))) hf

private theorem optRecvResult_desFOKNT {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (hw : 0 < w)
    (hPt : ∀ p : Pt, (bEnc p).length = ptWidth Pt)
    (M : RAMMacros) (p : RProg) (off hb : ℕ)
    (hblk : BlockAt p off (sLayKDesCode ℓ (ptWidth Pt) w Pt hw (.opt recvResultT) (adm_noTbl _ rfl) off)) :
    DesFOKNT (spec := spec) w M (aEnc ℓ Pt) p off
      (sLayKDesLen ℓ (ptWidth Pt) w Pt hw (.opt recvResultT) (adm_noTbl _ rfl))
      hb regC regQ regT regX (· = regFp) (.opt recvResultT)
      (ndesTD (sLay ℓ Pt (.opt recvResultT) (adm_noTbl _ rfl)) w)
      (fun bs y => bEnc (y.map (recvResultDec (ℓ := ℓ) (Pt := Pt))) = bs ∧
        rrFitsW w (y.map (recvResultDec (ℓ := ℓ) (Pt := Pt)))) := by
  have hS := sLayK_desFOKNT (spec := spec) hw hPt (.opt recvResultT) rfl M p off hb hblk
  exact desFOKNT_drop_fits (self_le_ndesTD _ w)
    ⟨fun pre bs y ⟨⟨hbs, hrr⟩, hf⟩ => hS.1 pre bs y ⟨((optRecvResult_layEnc ℓ Pt y).trans hbs).symm, optRecvResult_valFitsW y hrr (hbs.symm ▸ hf)⟩,
     fun pre bs y ⟨⟨hbs, hrr⟩, hf⟩ => hS.2 pre bs y ⟨((optRecvResult_layEnc ℓ Pt y).trans hbs).symm, optRecvResult_valFitsW y hrr (hbs.symm ▸ hf)⟩⟩

/-! ### 5.3 Single-tag halt-aware answer guard `AGuardAtHT` and `queryPrimOKN_stk_HT` -/

/-- Single-tag halt-aware answer-guard contract with `ext` fit headroom. -/
@[expose] def AGuardAtHT {S₀ : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S₀ T}
    [BitCodec (WDom I)] [BitCodec (WPair I)] (P : ∀ q : WDom I, (wireSpec I).Range q → Prop)
    (w ext : ℕ) (M : RAMMacros) (A : AnsPred I) (g : I.Tag) (p : RProg) (o len : ℕ)
    (qlen out outLen : Fin numRegs) (tG : ℕ → ℕ) : Prop :=
  let aEncI := @Compile.QueryG.aEnc S₀ ι₀ T
  AGuardOKAt w M ext A g p o len qlen out outLen tG ∧
  ∀ (x : (I.dom g).denote) (y : (I.cod g).denote), P ⟨g, x⟩ y →
    (A g x y → BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p o len
      (fun c => AnsBits w out outLen c (aEncI I g x y) ∧ c.data.regs qlen = (qEnc I g x).length ∧
        Fits w (c.data.regs out + c.data.regs qlen + ext))
      (fun c => c.data.regs out + (aEncI I g x y).length)) ∧
    (¬ A g x y → ∀ (Td : ℕ) (c : RCfg) (res : HaltOrExit numRegs),
      c.pc = o → AnsBits w out outLen c (aEncI I g x y) → c.data.regs qlen = (qEnc I g x).length →
      Fits w (c.data.regs out + c.data.regs qlen + ext) →
      some res ∈ supportWhere P (runInOrHalt (spec := wireSpec I) w M p o (o + len) Td c) →
      (∀ c', res ≠ .inl c') ∧ TouchedBelow (c.data.regs out + (aEncI I g x y).length) c (outCfg res))

open Classical in
private theorem zeroLenGuard_good_touched {S₀ : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S₀ T}
    [BitCodec (WDom I)] [BitCodec (WPair I)] {P : ∀ q : WDom I, (wireSpec I).Range q → Prop}
    {w cap ext o : ℕ} {M : RAMMacros} {A : AnsPred I} {g : I.Tag} {p : RProg}
    (hOK : AGuardOKAt w M ext A g p o 6 regQ regC regT (fun _ => 5))
    (hblk : BlockAt p o (zeroLenGuardBlk cap o)) {x : (I.dom g).denote} {y : (I.cod g).denote} (hAy : A g x y) :
    BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p o 6
      (fun c => AnsBits w regC regT c (Compile.QueryG.aEnc I g x y) ∧ c.data.regs regQ = (qEnc I g x).length ∧
        Fits w (c.data.regs regC + c.data.regs regQ + ext))
      (fun c => c.data.regs regC + (Compile.QueryG.aEnc I g x y).length) := by
  obtain ⟨gG, hGB⟩ := hOK x y (spec := wireSpec I)
  exact blockExitsHaltTouchedWhere_of_det (hGB.congr_f (f' := fun c => pure (some (gG c))) (fun _ _ => by simp only [hAy, ↓reduceIte]))
    ((controlOrHalt_blockTouched (spec := wireSpec I) (zeroLenGuardBlk cap o) hblk (zeroLenGuardBlk_controlOrHalt cap o)).mono
      (fun _ _ _ => trivial) (fun _ _ _ => Nat.zero_le _)) (fun _ _ hc => hc)

open Classical in
theorem zeroLenGuardAtHT {S₀ : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S₀ T}
    [BitCodec (WDom I)] [BitCodec (WPair I)] (P : ∀ q : WDom I, (wireSpec I).Range q → Prop)
    {w cap ext : ℕ} {M : RAMMacros} {A : AnsPred I} (g : I.Tag)
    (ansLen : (I.dom g).denote → (I.cod g).denote → ℕ) (hA : ∀ x y, A g x y ↔ ansLen x y ≤ cap)
    (hsplit : ∀ x y, (bEnc (⟨⟨g, x⟩, y⟩ : WPair I)).length = (bEnc (⟨g, x⟩ : WDom I)).length + ansLen x y)
    (hext : cap ≤ ext) {p : RProg} {o : ℕ} (hblk : BlockAt p o (zeroLenGuardBlk cap o))
    (hPA : ∀ x y, P ⟨g, x⟩ y → A g x y) :
    AGuardAtHT P w ext M A g p o 6 regQ regC regT (fun _ => 5) :=
  let hOK := zeroLenGuardOKAt (w := w) (M := M) g ansLen hA hsplit hext hblk
  ⟨hOK, fun x y hP => ⟨fun hAy => zeroLenGuard_good_touched hOK hblk hAy, fun hnA => absurd (hPA x y hP) hnA⟩⟩

private theorem zeroHalt_ctrl_touched {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w a b : ℕ} (hw : 0 < w) (M : RAMMacros) (p : RProg) (Inv : RCfg → Prop)
    (hStep : ∀ d, InR a b d.pc → Inv d → ∃ instr, p[d.pc]? = some instr ∧
      match instr with
      | .const r v => Inv (adv d (d.data.set r v) d.touched)
      | .bin op r r1 r2 => Inv (adv d (d.data.set r (op.eval (d.data.regs r1) (d.data.regs r2))) d.touched)
      | .jump tgt => Inv (goto d tgt)
      | .branch cnd tgt => Inv (goto d (if condHolds d cnd then tgt else d.pc + 1))
      | .halt _ r2 => d.data.regs r2 = 0
      | _ => False)
    (Td : ℕ) (c : RCfg) (res : HaltOrExit numRegs) (hInv : Inv c)
    (hres : some res ∈ support (runInOrHalt (spec := spec) w M p a b Td c)) :
    (outCfg res).touched = c.touched := by
  have hwf0 : wordsFor w 0 = 0 := by simp only [wordsFor, show w ≠ 0 by pm_omega, ↓reduceIte, Nat.zero_add, Nat.div_eq_of_lt (show w - 1 < w by pm_omega)]
  induction hn : Td - c.time using Nat.strong_induction_on generalizing c with
  | _ _ ih =>
    rw [runInOrHalt_eq_ite] at hres; split_ifs at hres with hR hT
    · obtain ⟨s, hs, hk⟩ := (mem_support_bind_iff _ _ _).1 hres; obtain ⟨instr, hp, hI⟩ := hStep c hR hInv
      cases s with
      | fault => simp only [runInOrHaltK, support_pure, Set.mem_singleton_iff, reduceCtorEq] at hk
      | next c₁ =>
          simp only [runInOrHaltK] at hk; split_ifs at hk with ht
          · obtain ⟨hst, -⟩ := mem_support_ramStep_of_ramStepWithin w M Td p c c₁ hs
            have hNext : c₁.touched = c.touched ∧ c₁.time = c.time + 1 ∧ Inv c₁ := by
              cases instr <;> first | exact hI.elim | (simp only [ramStep, hp] at hst; dsimp only at hI; try split_ifs at hst hI)
              all_goals rw [support_pure, Set.mem_singleton_iff] at hst
              all_goals first | contradiction | (obtain rfl := RAMStep.next.inj hst; exact ⟨rfl, rfl, hI⟩)
            exact (ih (Td - c₁.time) (by rw [hNext.2.1]; pm_omega) c₁ hNext.2.2 hk rfl).trans hNext.1
          · simp only [support_pure, Set.mem_singleton_iff, reduceCtorEq] at hk
      | halt out c₁ =>
          have hst : RAMStep.halt out c₁ ∈ support (ramStep (spec := spec) w M p c) := by
            unfold ramStepWithin at hs; simp only [hp] at hs; split_ifs at hs
            · obtain ⟨s0, hs0, hs1⟩ := (mem_support_bind_iff _ _ _).1 hs
              cases s0 <;> (dsimp only at hs1; try split_ifs at hs1) <;>
                simp only [support_pure, Set.mem_singleton_iff, reduceCtorEq, RAMStep.halt.injEq] at hs1
              obtain ⟨rfl, rfl⟩ := hs1; exact hs0
            · simp only [support_pure, Set.mem_singleton_iff, reduceCtorEq] at hs
          simp only [runInOrHaltK, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hk; cases hk
          cases instr <;> first | exact hI.elim | (simp only [ramStep, hp] at hst; try simp only [hI, hwf0, Nat.add_zero] at hst; try split_ifs at hst)
          all_goals (rw [support_pure, Set.mem_singleton_iff] at hst; try split_ifs at hst)
          all_goals first | contradiction | (obtain ⟨_, rfl⟩ := RAMStep.halt.inj hst; simp only [outCfg, Finset.Ico_self, Finset.union_empty])
    · simp only [support_pure, Set.mem_singleton_iff, reduceCtorEq] at hres
    · simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hres; subst hres; rfl

private theorem no_inl_of_blockNone {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w o len t Td : ℕ} {M : RAMMacros} {p : RProg} {Pre : RCfg → Prop}
    {Post : RCfg → RCfg → Prop} {f : RCfg → OracleComp (unifSpec + spec) (Option RCfg)}
    (P : ∀ q : spec.Domain, spec.Range q → Prop) (hB : BlockSpec (spec := spec) w M p o len Pre Post t f)
    {c : RCfg} {res : HaltOrExit numRegs} (hc : c.pc = o ∧ Pre c) (hf : f c = pure none)
    (hres : some res ∈ supportWhere P (runInOrHalt (spec := spec) w M p o (o + len) Td c)) :
    ∀ c', res ≠ .inl c' := fun c' hEq => by
  subst hEq
  have hc'' := runIn_some_mono_T w M p o (o + len) (le_max_left Td (c.time + t)) c c'
    ((mem_runInOrHalt_inl_iff w M p o (o + len) Td c c').1 (supportWhere_subset_support P _ hres))
  rw [hB.run c hc _ (le_max_right _ _), hf] at hc''; simp only [support_pure, Set.mem_singleton_iff, reduceCtorEq] at hc''

open Classical in
/-- `zeroLenGuardBlk cap` satisfies `AGuardAtHT P` for ANY `P` (`0 < w`, NO `hPA` required). -/
theorem zeroLenGuardAtHT_any {S₀ : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S₀ T}
    [BitCodec (WDom I)] [BitCodec (WPair I)] (P : ∀ q : WDom I, (wireSpec I).Range q → Prop)
    {w cap ext : ℕ} {M : RAMMacros} {A : AnsPred I} (hw : 0 < w) (g : I.Tag)
    (ansLen : (I.dom g).denote → (I.cod g).denote → ℕ) (hA : ∀ x y, A g x y ↔ ansLen x y ≤ cap)
    (hsplit : ∀ x y, (bEnc (⟨⟨g, x⟩, y⟩ : WPair I)).length = (bEnc (⟨g, x⟩ : WDom I)).length + ansLen x y)
    (hext : cap ≤ ext) {p : RProg} {o : ℕ} (hblk : BlockAt p o (zeroLenGuardBlk cap o)) :
    AGuardAtHT P w ext M A g p o 6 regQ regC regT (fun _ => 5) := by
  have hOK := zeroLenGuardOKAt (w := w) (M := M) g ansLen hA hsplit hext hblk
  refine ⟨hOK, fun x y _ => ⟨fun hAy => zeroLenGuard_good_touched hOK hblk hAy, fun hnA Td c res hpc hAns hq hFext hres => ?_⟩⟩
  obtain ⟨_, hGB⟩ := hOK x y (spec := wireSpec I)
  refine ⟨no_inl_of_blockNone P hGB ⟨hpc, hAns, hq, hFext⟩ (by simp only [hnA, ↓reduceIte]) hres,
    TouchedBelow.of_eq (zeroHalt_ctrl_touched (spec := wireSpec I) hw M p (fun d => d.pc = o + 5 → d.data.regs rD = 0)
      (fun d hR hInv => by
        have hk : d.pc - o < 6 := by simp only [InR] at hR; pm_omega
        have hp := hblk (d.pc - o) hk; rw [show o + (d.pc - o) = d.pc by simp only [InR] at hR; pm_omega] at hp
        match hm : d.pc - o with
        | 0 | 1 | 3 => rw [hm] at hp; exact ⟨_, hp, fun h5 => by simp only [adv, goto] at h5; pm_omega⟩
        | 2 => rw [hm] at hp; exact ⟨_, hp, fun h5 => by simp only [goto] at h5; split_ifs at h5 <;> pm_omega⟩
        | 4 => rw [hm] at hp; exact ⟨_, hp, fun _ => by simp only [adv, RAMData.set, Function.update_self]⟩
        | 5 => rw [hm] at hp; exact ⟨_, hp, hInv (by pm_omega)⟩
        | _ + 6 => pm_omega)
      Td c res (by pm_omega) (supportWhere_subset_support P _ hres))⟩

open Classical in
/-- `rrGuardBlk w cap` satisfies `AGuardAtHT P` under length-only `P` (`|bs| ≤ cap`). -/
theorem rrGuardAtHT {S₀ : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S₀ T} {Msg : Type}
    [BitCodec Msg] [BitCodec (WDom I)] [BitCodec (WPair I)]
    (P : ∀ q : WDom I, (wireSpec I).Range q → Prop)
    {w cap : ℕ} {M : RAMMacros} {A : AnsPred I} (hw4 : 4 ≤ w)
    (g : I.Tag) (toRR : (I.dom g).denote → (I.cod g).denote → Option (RR Msg))
    (hA : ∀ x y, A g x y ↔ (bEnc (toRR x y)).length ≤ cap ∧ rrFitsW w (toRR x y))
    (hsplit : ∀ x y, bEnc (⟨⟨g, x⟩, y⟩ : WPair I) =
      bEnc (⟨g, x⟩ : WDom I) ++ bEnc (toRR x y))
    (hsplitAll : ∀ (g' : I.Tag) (x' : (I.dom g').denote) (y' : (I.cod g').denote),
      (bEnc (⟨g', x'⟩ : WDom I)).length ≤ (bEnc (⟨⟨g', x'⟩, y'⟩ : WPair I)).length)
    {p : RProg} {o : ℕ} (hblk : BlockAt p o (rrGuardBlk w cap o))
    (hPLen : ∀ x y, P ⟨g, x⟩ y → (bEnc (toRR x y)).length ≤ cap) :
    AGuardAtHT P w (2 * w + cap + 4) M A g p o rrGuardLen regQ regC regT (fun _ => rrGuardTime cap) := by
  have hOK := rrGuardOKAt (M := M) hw4 g toRR hA hsplit hsplitAll hblk
  refine ⟨hOK, fun x y hP => ?_⟩
  obtain ⟨hbLen, hbRest⟩ := blockAt_app hblk (zeroLenGuardBlk_length cap o)
  obtain ⟨hbChk, hbEx⟩ := blockAt_app hbRest (rrCheckBody_length w (o + 6))
  obtain ⟨gP, hPBT⟩ := rrPref_detBT (spec := wireSpec I) (M := M) (p := p) hw4 g toRR hsplit x y (hPLen x y hP) hbLen hbChk
  have hPrefTch := blockExitsHaltTouchedWhere_of_det (P := P) hPBT.toDetB hPBT.toBlockTouched (fun _ _ hc => hc)
  refine ⟨fun hAy => ?_, fun hnA Td c res hpc hAns hq hFext hres => ?_⟩
  · have hExDet := (rrExit_spec (spec := wireSpec I) (w := w) (M := M) (p := p) (rrFitsW w (toRR x y)) hbEx).congr_f
      (f' := fun d => pure (some (goto (goto d (o + 151 + 1)) (o + 151 + 3)))) (fun _ _ => by simp only [((hA x y).1 hAy).2, ↓reduceIte])
    exact blockExitsHaltTouchedWhere_seq hPBT.toDetB hPrefTch.toBlockHaltTouchedWhere
      (blockExitsHaltTouchedWhere_of_det (P := P) hExDet
        ((controlOrHalt_blockTouched (spec := wireSpec I) (rrExit (o + 151)) hbEx (rrExit_controlOrHalt (o + 151))).mono
          (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)) (fun _ _ hc => hc))
      (fun _ _ h => h) (fun _ _ _ => le_rfl) (fun _ _ _ _ _ _ ⟨_, _, hN, hZ, _⟩ => ⟨⟨hN, hZ⟩, Nat.zero_le _⟩)
  · obtain ⟨_, hGB⟩ := hOK x y (spec := wireSpec I)
    refine ⟨no_inl_of_blockNone P hGB ⟨hpc, hAns, hq, hFext⟩ (by simp only [hnA, ↓reduceIte]) hres, ?_⟩
    rw [runInOrHalt_sub (spec := wireSpec I) w M p (a := o) (b := o + (6 + 145)) Td ⟨le_rfl, by unfold rrGuardLen; pm_omega⟩ c] at hres
    obtain ⟨r₁, hr₁, hcont⟩ := (mem_supportWhere_obind P).1 hres
    obtain ⟨_, t₁⟩ := hPrefTch Td c r₁ hpc ⟨hAns, hq, hFext⟩ hr₁
    cases r₁ with
    | inr oc => simp only [supportWhere_pure, Set.mem_singleton_iff, Option.some.injEq] at hcont; cases hcont; exact t₁
    | inl d =>
        dsimp only at hcont t₁
        have hd_f := runIn_some_mono_T w M p o (o + (6 + 145))
          (le_max_left Td (c.time + (5 + (32 * (bEnc (toRR x y)).length + 180)))) c d
          ((mem_runInOrHalt_inl_iff w M p o (o + (6 + 145)) Td c d).1 (supportWhere_subset_support P _ hr₁))
        rw [hPBT.toDetB.run c ⟨hpc, hAns, hq, hFext⟩ _ (le_max_right _ _)] at hd_f
        simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hd_f; subst hd_f
        obtain ⟨hpcd, ⟨_, _, hZd, _⟩, _⟩ := hPBT.toDetB.facts hpc ⟨hAns, hq, hFext⟩
        exact t₁.trans (TouchedBelow.of_eq (zeroHalt_ctrl_touched (spec := wireSpec I) (by pm_omega) M p
          (fun d => o + 151 ≤ d.pc ∧ d.data.regs rZ = 0)
          (fun d hR ⟨hge, hZ⟩ => by
            have hk : d.pc - (o + 151) < 3 := by simp only [InR, rrGuardLen] at hR; pm_omega
            have hp := hbEx (d.pc - (o + 151)) hk
            rw [show o + 151 + (d.pc - (o + 151)) = d.pc by pm_omega] at hp
            match hm : d.pc - (o + 151) with
            | 0 => rw [hm] at hp; refine ⟨_, hp, by split_ifs <;> (simp only [goto_pc]; pm_omega), hZ⟩
            | 1 => rw [hm] at hp; refine ⟨_, hp, by simp only [goto_pc]; pm_omega, hZ⟩
            | 2 => rw [hm] at hp; exact ⟨_, hp, hZ⟩
            | _ + 3 => pm_omega)
          Td (gP c) res ⟨by pm_omega, hZd⟩ (supportWhere_subset_support P _ hcont)))

open Classical in
/-- **`PrimOKCHT P` upgrade of `queryPrimOKN_stk`**. -/
theorem queryPrimOKN_stk_HT {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T} [BitCodec (WDom I)] [BitCodec (WPair I)]
    (P : ∀ q : WDom I, (wireSpec I).Range q → Prop) {w stk ext : ℕ} {M : RAMMacros}
    {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I} (hw : 0 < w) (g : I.Tag)
    (S0 : NSerS w enc regQ stk (I.dom g) []) (hS0 : NSerST S0) {guardC desC : ℕ → RIs}
    {lG lD : ℕ} (hlG : ∀ o, (guardC o).length = lG) (hlD : ∀ o, (desC o).length = lD)
    {L LAns : (I.dom g).denote → ℕ} {tG tD : ℕ → ℕ} {KeepD : Fin numRegs → Prop} (hKD : KeepD regFp)
    (hbits : ∀ x, S0.bits x = bEnc (⟨g, x⟩ : WDom I))
    (hdec : ∀ x, BitCodec.decode (α := WDom I) (bEnc (⟨g, x⟩ : WDom I)) = some (⟨g, x⟩, []))
    (hG : ∀ (p : RProg) (o : ℕ), BlockAt p o (guardC o) → AGuardAtHT P w ext M A g p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RProg) (o hb : ℕ), BlockAt p o (desC o) →
      DesFOKNT (spec := wireSpec I) w M enc p o lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ x y, A g x y → ∃ bs, In bs y ∧ bs.length ≤ LAns x ∧
      bEnc (⟨⟨g, x⟩, y⟩ : WPair I) = bEnc (⟨g, x⟩ : WDom I) ++ bs)
    (hL : ∀ x y, A g x y → (bEnc (⟨⟨g, x⟩, y⟩ : WPair I)).length ≤ L x)
    (hLP : ∀ x y, P ⟨g, x⟩ y → (bEnc (⟨⟨g, x⟩, y⟩ : WPair I)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    let lS := 5 + S0.len + 5; let tS := fun x => 5 + S0.time x + 5
    PrimOKCHT (O := O) P w M enc A (codeQueryNS stk (nwSerCodeS S0 regX) guardC desC lS lG)
      (lS + lG + lD + 14) 1 (fun _ => Comp.query g (.var .zero))
      (fun x => stk + 2 * tS x + L x + ext + tG (L x) + tD (LAns x) + 14) := by
  dsimp only; let lS := 5 + S0.len + 5; let tS : (I.dom g).denote → ℕ := fun x => 5 + S0.time x + 5
  let aEncI := @Compile.QueryG.aEnc S₀ ι₀ T
  refine PrimOKCHT.of_primOKC
    (queryPrimOKN_stk hw g S0 hlG hlD hKD hbits hdec (fun p o hg => (hG p o hg).1) (fun p o hb hd => (hD p o hb hd).1) hsplitN hL hmG hmD)
    (fun Δ => ⟨fun ρ => stk + 2 * tS (envHead ρ) + L (envHead ρ) + ext + tG (L (envHead ρ)) + tD (LAns (envHead ρ)) + 14, fun _ _ => le_rfl, ?_⟩)
  intro p offs dst room o hroom hblk ρ hb; cases ρ with | cons x ρ' =>
  simp only [envHead_cons]
  obtain ⟨hB1, hBS, hIQ, hBG, hB3, hBD, hB4⟩ := codeQueryNS_parts (nwSerCodeS_length S0 regX) hlG hlD hblk
  let Y1 := 2 * tS x + L x + ext + tG (L x) + tD (LAns x) + 14; let Y := stk + Y1
  rw [show stk + 2 * tS x + L x + ext + tG (L x) + tD (LAns x) + 14 = Y by dsimp only [Y, Y1]; pm_omega]
  have key : ∀ a : (I.cod g).denote, ∃ bs : List Bool, A g x a → In bs a ∧ bs.length ≤ LAns x ∧ aEncI I g x a = qEnc I g x ++ bs :=
    fun a => if ha : A g x a then let ⟨bs, h⟩ := hsplitN x a ha; ⟨bs, fun _ => h⟩ else ⟨[], fun h => absurd h ha⟩
  choose bsf hbsf using key
  obtain ⟨gHead, hHeadBT⟩ := queryHeadS_detG (spec := wireSpec I) (M := M) (Y1 := Y1) hw S0 true (fun _ => hS0) x ρ' (by dsimp only [Y1, tS]; pm_omega) hB1 hBS
  have hHead_tch := blockExitsHaltTouchedWhere_of_det (P := P) hHeadBT.toDetB hHeadBT.toBlockTouched (fun _ _ h => h)
  let oQ := o + (6 + lS); let lK := lG + 4 + lD + 3
  have hGuard := hG p (oQ + 1) hBG; have hDes := hD p (oQ + 1 + (lG + 4)) hb hBD
  have hTailGood : ∀ a, P ⟨g, x⟩ a → A g x a →
      BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (oQ + 1) lK
        (fun qc => TailPre w (aEncI I g x a) (qEnc I g x) hb dst (tD (bsf a).length) qc ∧ Fits w (qc.data.regs regC + (qEnc I g x).length + ext))
        (fun qc => qc.data.regs regC + (aEncI I g x a).length + tD (bsf a).length) := by
    intro a hPa ha; obtain ⟨hIn, _, hsp⟩ := hbsf a ha
    have hlen : (aEncI I g x a).length = (qEnc I g x).length + (bsf a).length := by rw [hsp, List.length_append]
    have hPk := packBits_length_le hw (aEncI I g x a); obtain ⟨gG, hGB⟩ := hGuard.1 x a (spec := wireSpec I)
    let PreT : RCfg → Prop := fun qc => TailPre w (aEncI I g x a) (qEnc I g x) hb dst (tD (bsf a).length) qc ∧ Fits w (qc.data.regs regC + (qEnc I g x).length + ext)
    have hGS := block_mono (hGB.congr_f (f' := fun c => pure (some (gG c))) (fun _ _ => by simp only [ha, ↓reduceIte])) (Pre' := PreT)
      (Post' := fun c c' => (c' = gG c ∧ GuardKeep c c') ∧ PreT c)
      (fun _ _ ⟨hc, hFext⟩ => ⟨hc.1, hc.2.1, hc.2.1 ▸ hFext⟩) (fun _ _ _ hc _ h => ⟨⟨h.1, h.2.2⟩, hc⟩) le_rfl
    have h12_spec := Compile.Templates.Common.det_seq hGS (straight_spec (spec := wireSpec I) w M p qSeg3N _ hB3)
      (fun _ _ _ _ ⟨⟨_, _, _, hhp, hC, hT, _⟩, ⟨⟨hTl, _, _⟩, _, hC0, _, _, _, hFit⟩, _⟩ => qSeg3N_safe _ (by pm_omega) (fits_mono hFit (by pm_omega)))
    have h12_tch := blockExitsHaltTouchedWhere_seq hGS
      ((((hGuard.2 x a hPa).1 ha).mono (B₂ := fun qc => qc.data.regs regC + (aEncI I g x a).length + tD (bsf a).length)
        (fun _ _ ⟨hc, hFext⟩ => ⟨hc.1, hc.2.1, hc.2.1 ▸ hFext⟩) (fun _ _ _ => Nat.le_add_right _ _)).toBlockHaltTouchedWhere)
      (simple_blockExitsHaltTouchedWhere (spec := wireSpec I) (P := P) (w := w) (M := M) (p := p) qSeg3N (Pre := fun _ => True) (B := fun _ => 0) hB3 rfl (fun _ _ _ => instrsTouchedBelow_of_noMem 0 qSeg3N rfl _))
      (fun _ _ h => h) (fun _ _ _ => le_rfl) (fun _ _ _ _ _ _ _ => ⟨trivial, Nat.zero_le _⟩)
    obtain ⟨gD, hDB⟩ := hDes.1 (qEnc I g x) (bsf a) a hIn
    have hPreD := fun c (⟨⟨_, hm, _, hhp, hC, hT, hQ⟩, hTp, _⟩ : (gG c = gG c ∧ GuardKeep c (gG c)) ∧ PreT c) =>
      qSeg3N_desPre hw hsp hlen ⟨hm, hhp, hC, hT, hQ⟩ hTp
    have h123_spec := Compile.Templates.Common.det_seq h12_spec hDB (fun c _ _ _ ⟨h, _⟩ => hPreD c h)
    have h123_tch := blockExitsHaltTouchedWhere_seq h12_spec h12_tch.toBlockHaltTouchedWhere
      (blockExitsHaltTouchedWhere_of_det (P := P) hDB (hDes.2 (qEnc I g x) (bsf a) a hIn) (fun _ _ hc => hc))
      (fun _ _ h => h) (fun _ _ _ => le_rfl)
      (fun c _ _ _ _ _ ⟨h, hEq, _⟩ => by subst hEq; exact ⟨hPreD c h, by obtain ⟨hHp3, -, -, -, -, -⟩ := qSeg3N_exec (gG c); rw [hHp3, h.1.2.2.2.2.1, h.1.2.2.2.2.2.1, h.2.1.1.1]⟩)
    have hS4_tch := simple_blockExitsHaltTouchedWhere (spec := wireSpec I) (P := P) (w := w) (M := M) (p := p)
      (storeSlot regX regD dst) (Pre := fun c₃ => c₃.data.regs regFp + dst < c₃.data.regs regHp) (B := fun c₃ => c₃.data.regs regHp) hB4 rfl
      (fun _ _ hlt => by ram_h [hlt] [storeSlot])
    exact blockExitsHaltTouchedWhere_seq h123_spec h123_tch.toBlockHaltTouchedWhere hS4_tch (fun _ _ h => h) (fun _ _ _ => le_rfl)
      (fun c _ _ _ _ _ ⟨⟨⟨⟨_, _, hfp, _, hC, hT, _⟩, ⟨⟨hTl, _, _⟩, _, _, _, hbhp, hfd, _⟩, _⟩, _⟩, rfl, _, hle, hle', _, _, hK⟩ => by
        obtain ⟨hHp3, -, -, -, hFp3, -⟩ := qSeg3N_exec (gG c); rw [hHp3, hC, hT] at hle; rw [hHp3, hC, hT, hTl] at hle'
        exact ⟨by rw [hK _ hKD, hFp3, hfp]; pm_omega, hle'⟩)
  have hne : ∀ (c : RCfg) (a : (I.cod g).denote) (i : Fin numRegs), i ≠ regT →
      (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a).data.regs i = c.data.regs i := fun _ _ _ hi => queryCfg_regs_ne hi
  have hQH : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p oQ (1 + lK) (QPreQ I w stk hb dst (tS x) Y1 g x) (fun c => c.data.regs regHp + Y1) := by
    intro Td c res hpc hQP hres
    have ⟨_, hQ, hC, hqle, hle, h0, hbhp, hfd, hF⟩ := hQP
    have hR : InR oQ (oQ + (1 + lK)) c.pc := by simp only [InR]; pm_omega
    by_cases hTd : c.time < Td
    · rw [runInOrHalt_step w M p oQ (oQ + (1 + lK)) Td c hR hTd] at hres
      unfold ramStepWithin at hres; rw [show p[c.pc]? = some (.query regHp regQ regC regT) from hpc ▸ hIQ] at hres
      dsimp only at hres; split_ifs at hres with hpreT
      · have hfitQ : Fits w (c.data.regs regHp + wordsFor w (c.data.regs regQ)) := by rw [hQ, ← packBits_length hw]; exact fits_mono hF (by dsimp only [Y1]; pm_omega)
        rw [ramStep_query w M c regHp regQ regC regT p (hpc ▸ hIQ), ite_eq_left hfitQ, qQueryIn_eq hw (hdec x) hQP] at hres
        simp only [bind_assoc] at hres
        obtain ⟨a, haQ, hk⟩ := (mem_supportWhere_bind P).1 hres
        have hPa : P ⟨g, x⟩ a := (mem_supportWhere_query_inr P ⟨g, x⟩ a).1 haQ
        have hLaP : (aEncI I g x a).length ≤ L x := hLP x a hPa; have hPkA := packBits_length_le hw (aEncI I g x a)
        split_ifs at hk with hok'
        · rw [pure_bind] at hk; dsimp only at hk; set qc := queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a
          split_ifs at hk with hqcT
          · rw [pure_bind] at hk; simp only [runInOrHaltK] at hk; split_ifs at hk with htt
            · have hpc1 : qc.pc = oQ + 1 := by simp only [qc, queryCfg, hpc, oQ]
              have tQ : TouchedBelow (c.data.regs regHp + Y1) c qc :=
                queryCfg_touchedBelow (by rw [hQ, ← packBits_length hw]; dsimp only [Y1]; pm_omega)
                  (by change c.data.regs regC + (packBits w (aEncI I g x a)).length ≤ c.data.regs regHp + Y1; rw [hC]; dsimp only [Y1]; pm_omega)
              have hAns : AnsBits w regC regT qc (aEncI I g x a) :=
                ⟨queryCfg_regs_outLen, by rw [hne c a regC fne]; exact wordsAt_writeWords _ _ _, by rw [hne c a regC fne]; exact hok'.2⟩
              have hql : qc.data.regs regQ = (qEnc I g x).length := by rw [hne c a regQ fne]; exact hQ
              have hFext : Fits w (qc.data.regs regC + qc.data.regs regQ + ext) := by
                rw [hne c a regC fne, hne c a regQ fne, hC, hQ]; exact fits_mono hF (by dsimp only [Y1]; pm_omega)
              by_cases ha : A g x a
              · have hPK := qCfg_tailPre (Lx := L x) (ext := ext) (tDa := tD (bsf a).length) hw a hQP hLaP
                  (by have := hmD (hbsf a ha).2.1; dsimp only [Y1]; pm_omega)
                have hBK : qc.data.regs regC + (aEncI I g x a).length + tD (bsf a).length ≤ c.data.regs regHp + Y1 := by
                  have := hmD (hbsf a ha).2.1; rw [hne c a regC fne, hC]; dsimp only [Y1]; pm_omega
                rw [runInOrHalt_sub (spec := wireSpec I) w M p (a := oQ + 1) (b := oQ + 1 + lK) Td ⟨by pm_omega, by pm_omega⟩ qc] at hk
                obtain ⟨r₁, hr₁, hcont⟩ := (mem_supportWhere_obind P).1 hk
                obtain ⟨hex₁, tK⟩ := hTailGood a hPa ha Td qc r₁ hpc1 hPK hr₁
                cases r₁ with
                | inr oc => simp only [supportWhere_pure, Set.mem_singleton_iff, Option.some.injEq] at hcont; cases hcont; exact ⟨(fun _ h => nomatch h), tQ.trans (tK.mono hBK)⟩
                | inl c₃ =>
                    dsimp only at hcont tK; have hpc₃ := hex₁ c₃ rfl
                    rw [runInOrHalt_out w M p oQ (oQ + (1 + lK)) Td c₃ (by simp only [InR]; pm_omega)] at hcont
                    simp only [supportWhere_pure, Set.mem_singleton_iff, Option.some.injEq] at hcont
                    cases hcont; exact ⟨fun _ h => by cases h; pm_omega, tQ.trans (tK.mono hBK)⟩
              · rw [runInOrHalt_sub (spec := wireSpec I) w M p (a := oQ + 1) (b := oQ + 1 + lG) Td ⟨by pm_omega, by dsimp only [lK]; pm_omega⟩ qc] at hk
                obtain ⟨r₁, hr₁, hcont⟩ := (mem_supportWhere_obind P).1 hk
                obtain ⟨hNoInl, tG₁⟩ := (hGuard.2 x a hPa).2 ha Td qc r₁ hpc1 hAns hql hFext hr₁
                cases r₁ with
                | inl c₁ => exact absurd rfl (hNoInl c₁)
                | inr oc =>
                    simp only [supportWhere_pure, Set.mem_singleton_iff, Option.some.injEq] at hcont; cases hcont
                    exact ⟨(fun _ h => nomatch h), tQ.trans (tG₁.mono (by rw [hne c a regC fne, hC]; dsimp only [aEncI] at hLaP; dsimp only [Y1]; pm_omega))⟩
            · exact (not_mem_sw_none P hk).elim
          · exact (not_mem_sw_none P (by rwa [pure_bind] at hk)).elim
        · exact (not_mem_sw_none P (by rwa [pure_bind] at hk)).elim
      · exact (not_mem_sw_none P (by rwa [pure_bind] at hres)).elim
    · rw [runInOrHalt_deadline w M p oQ (oQ + (1 + lK)) Td c hR hTd] at hres; exact (not_mem_sw_none P hres).elim
  have hAll := blockExitsHaltTouchedWhere_seq
    (PreA := fun c => FramePre w enc (.cons x ρ') offs hb dst room Y c ∧ compFitsW w enc A (Comp.query g (.var .zero) : Comp O I (_ :: _) _) (.cons x ρ'))
    (B := fun c => c.data.regs regHp + Y)
    hHeadBT.toDetB (hHead_tch.toBlockHaltTouchedWhere.mono (fun _ _ hc => hc.1) (fun _ _ _ => le_rfl))
    hQH (fun _ _ hc => hc.1) (fun _ _ _ => le_rfl)
    (fun c _ _ ⟨hFP, _⟩ _ _ ⟨hEq, _, hSP⟩ => by
      subst hEq; obtain ⟨hQP, hhp'⟩ := qHead_to_preQ S0 x ρ' hroom (hbits x) hFP hSP
      exact ⟨hQP, by rw [hhp']; dsimp only [Y]; pm_omega⟩)
  rw [show lS + lG + lD + 14 = (6 + lS) + (1 + lK) by dsimp only [lK]; pm_omega]
  exact hAll.toBlockHaltTouchedWhere

/-! ### 5.4 Top-level `compKindQueryCode_okOnHT` and `prefixLiftQueryCode_okOnHT` -/

/-- Raw `.query`-buffer `ShortAnsAt` predicate for `compKindIface`. -/
@[expose] def compKindRawShortAns (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) (cap : ℕ) :
    AnsPred (CKI S ℓ Pt MP w hw) :=
  let B := compKindBij S ℓ Pt MP w hw
  fun g x y =>
    match g, x, y with
    | .inl (.inl ⟨o, ho⟩), x, y =>
        isNonHmacE2EOp o = true →
          ShortAnsAt (MPrimG ℓ Pt + keyIndSpec S) (fun q => e2eOpRawExt ℓ o (bEnc q).length)
            (B.toQ (.inl (.inl ⟨o, ho⟩)) x) (B.ansFwd (.inl (.inl ⟨o, ho⟩)) x y)
    | .inl (.inr (.inl s)), _, _ => nomatch s
    | .inl (.inr (.inr .keyInd)), x, y =>
        ShortAnsAt (MPrimG ℓ Pt + keyIndSpec S) (fun _ => cap)
          (B.toQ (.inl (.inr (.inr .keyInd))) x) (B.ansFwd (.inl (.inr (.inr .keyInd))) x y)
    | .inr _, _, _ => True

theorem compKindRawShortAns_of_ansPred {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w)
    (g : (CKI S ℓ Pt MP w hw).Tag) (x : ((CKI S ℓ Pt MP w hw).dom g).denote)
    (y : ((CKI S ℓ Pt MP w hw).cod g).denote) (h : compKindAnsPred S ℓ Pt MP w hw cap g x y) :
    compKindRawShortAns S ℓ Pt MP w hw cap g x y := by
  rcases g with (⟨o, ho⟩ | (s | ⟨⟩)) | _
  · exact fun hnh => shortAnsAt_mono (h hnh) (e2eOpGuardCap_le_rawExt ℓ o _)
  · nomatch s
  · exact h
  · trivial

/-- Direct bridge from `ansBudgetSum (mprimAnsBudget ℓ) (keyIndAnsBudget S)` to `compKindRawShortAns`. -/
theorem compKindRawShortAns_of_shortAnsAt {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (hcap : 9 * ℓ + 2 ^ 23 ≤ cap)
    (g : (CKI S ℓ Pt MP w hw).Tag) (x : ((CKI S ℓ Pt MP w hw).dom g).denote)
    (y : ((CKI S ℓ Pt MP w hw).cod g).denote)
    (hShort : ShortAnsAt (MPrimG ℓ Pt + keyIndSpec S) (ansBudgetSum (mprimAnsBudget ℓ) (keyIndAnsBudget S))
      ((compKindBij S ℓ Pt MP w hw).toQ g x) ((compKindBij S ℓ Pt MP w hw).ansFwd g x y)) :
    compKindRawShortAns S ℓ Pt MP w hw cap g x y := by
  rcases g with (⟨o, ho⟩ | (s | ⟨⟩)) | _
  · exact fun _ => shortAnsAt_mono hShort (mprimAnsBudget_le_e2eOpRawExt MP _ (KIB S ℓ Pt w hw) o ho x)
  · nomatch s
  · dsimp only [compKindRawShortAns]
    exact shortAnsAt_mono hShort (by change keyIndAnsBudget S (keyIndQdec x) ≤ cap; dsimp only [keyIndAnsBudget]; pm_omega)
  · trivial

/-- Pure raw-buffer `ShortAnsAt` predicate for `prefixLiftIface`. -/
@[expose] def prefixLiftShortAns (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) (_capM capS : ℕ) :
    AnsPred (PLI ℓ Pt MP w hw0) :=
  let B := prefixWireBij ℓ Pt MP w hw0
  fun g x y =>
    match g, x, y with
    | .inl (.inl ⟨o, ho⟩), x, y =>
        isNonHmacE2EOp o = true →
          ShortAnsAt (MPrimG ℓ Pt + SessG ℓ) (fun q => e2eOpRawExt ℓ o (bEnc q).length)
            (B.toQ (.inl (.inl ⟨o, ho⟩)) x) (B.ansFwd (.inl (.inl ⟨o, ho⟩)) x y)
    | .inl (.inr (.inl s)), _, _ => nomatch s
    | .inl (.inr (.inr gS)), x, y =>
        ShortAnsAt (MPrimG ℓ Pt + SessG ℓ) (fun _ => capS) (B.toQ (.inl (.inr (.inr gS))) x) (B.ansFwd (.inl (.inr (.inr gS))) x y)
    | .inr _, _, _ => True

theorem prefixLiftShortAns_of_ansPred {ℓ w capM capS : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    (g : (PLI ℓ Pt MP w hw0).Tag) (x : ((PLI ℓ Pt MP w hw0).dom g).denote)
    (y : ((PLI ℓ Pt MP w hw0).cod g).denote) (h : prefixLiftAnsPred ℓ Pt MP w hw0 capM capS g x y) :
    prefixLiftShortAns ℓ Pt MP w hw0 capM capS g x y := by
  rcases g with (⟨o, ho⟩ | (s | gS)) | _
  · exact fun hnh => shortAnsAt_mono (h hnh) (e2eOpGuardCap_le_rawExt ℓ o _)
  · nomatch s
  · rcases gS with _ | _ | _ | _ | _ <;> first | exact h | exact h.1
  · trivial

/-- Direct bridge from `ShortAnsAt` to `prefixLiftShortAns`. -/
theorem prefixLiftShortAns_of_shortAnsAt {ℓ w capM capS bSess : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (_hcapM : 9 * ℓ + 2 ^ 23 ≤ capM) (hcapS : bSess ≤ capS)
    (g : (PLI ℓ Pt MP w hw0).Tag) (x : ((PLI ℓ Pt MP w hw0).dom g).denote)
    (y : ((PLI ℓ Pt MP w hw0).cod g).denote)
    (hShort : ShortAnsAt (MPrimG ℓ Pt + SessG ℓ) (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => bSess))
      ((prefixWireBij ℓ Pt MP w hw0).toQ g x) ((prefixWireBij ℓ Pt MP w hw0).ansFwd g x y)) :
    prefixLiftShortAns ℓ Pt MP w hw0 capM capS g x y := by
  rcases g with (⟨o, ho⟩ | (s | gS)) | _
  · exact fun _ => shortAnsAt_mono hShort (mprimAnsBudget_le_e2eOpRawExt MP _ (SB ℓ Pt w hw0) o ho x)
  · nomatch s
  · rcases gS with _ | _ | _ | _ | _ <;> (dsimp only [prefixLiftShortAns]; exact shortAnsAt_mono hShort hcapS)
  · trivial

private theorem zeroLenPrimOKN_stk_HT {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T} [BitCodec (WDom I)] [BitCodec (WPair I)]
    (P : ∀ q : WDom I, (wireSpec I).Range q → Prop) {w stk ext gCap lD : ℕ} {M : RAMMacros}
    {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I} (hw : 0 < w) (g : I.Tag)
    (S0 : NSerS w enc regQ stk (I.dom g) []) (hS0 : NSerST S0) {desC : ℕ → RIs}
    (hlD : ∀ o, (desC o).length = lD) (hCapLe : gCap ≤ ext) {L : (I.dom g).denote → ℕ} {tD : ℕ → ℕ}
    (hbits : ∀ x, S0.bits x = bEnc (⟨g, x⟩ : WDom I))
    (hdec : ∀ x, BitCodec.decode (α := WDom I) (bEnc (⟨g, x⟩ : WDom I)) = some (⟨g, x⟩, []))
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ p o hb, BlockAt p o (desC o) →
      DesFOKNT (spec := wireSpec I) w M enc p o lD hb regC regQ regT regX (· = regFp) (I.cod g) tD In)
    (ansEnc : (I.dom g).denote → (I.cod g).denote → List Bool)
    (hAiff : ∀ x y, A g x y ↔ (ansEnc x y).length ≤ gCap)
    (hSplit : ∀ x y, bEnc (⟨⟨g, x⟩, y⟩ : WPair I) = bEnc (⟨g, x⟩ : WDom I) ++ ansEnc x y)
    (hIn : ∀ x y, A g x y → In (ansEnc x y) y)
    (hL : ∀ x y, A g x y → (bEnc (⟨⟨g, x⟩, y⟩ : WPair I)).length ≤ L x)
    (hLP : ∀ x y, P ⟨g, x⟩ y → (bEnc (⟨⟨g, x⟩, y⟩ : WPair I)).length ≤ L x)
    (hmD : Monotone tD) :
    let lS := 5 + S0.len + 5; let tS := fun x => 5 + S0.time x + 5
    PrimOKCHT (O := O) P w M enc A (codeQueryNS stk (nwSerCodeS S0 regX) (zeroLenGuardBlk gCap) desC lS 6)
      (lS + 6 + lD + 14) 1 (fun _ => Comp.query g (.var .zero))
      (fun x => stk + 2 * tS x + L x + ext + 5 + tD gCap + 14) :=
  queryPrimOKN_stk_HT (O := O) P (ext := ext) (KeepD := (· = regFp)) hw g S0 hS0
    (zeroLenGuardBlk_length gCap) hlD (L := L) (LAns := fun _ => gCap) (tG := fun _ => 5) (tD := tD)
    rfl hbits hdec
    (fun _ _ hblk => zeroLenGuardAtHT_any P hw g (fun x y => (ansEnc x y).length) hAiff
      (fun x y => by rw [hSplit x y, List.length_append]) hCapLe hblk)
    hD (fun x y hA => ⟨ansEnc x y, hIn x y hA, (hAiff x y).1 hA, hSplit x y⟩)
    hL hLP (fun _ _ _ => le_rfl) hmD

private theorem e2eOp_primOKCHT {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {O : Ops (atomicSig ℓ Pt)} {M : RAMMacros} {MP : ModelPrimArgs ℓ Pt}
    (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (BJ : WireBij W J)
    [BitCodec (WDom (e2eIface ℓ Pt W MP J))] [BitCodec (WPair (e2eIface ℓ Pt W MP J))]
    (P : ∀ q : WDom (e2eIface ℓ Pt W MP J), (wireSpec (e2eIface ℓ Pt W MP J)).Range q → Prop)
    (A : AnsPred (e2eIface ℓ Pt W MP J)) (hw : 0 < w)
    (hPt : ∀ p : Pt, (bEnc p).length = ptWidth Pt)
    (o : E2EOp ℓ Pt MP) (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (hnh : isNonHmacE2EOp o = true)
    (ansEnc : ((e2eIface ℓ Pt W MP J).dom (.inl (.inl ⟨o, ho⟩))).denote →
      ((e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩))).denote → List Bool)
    (hDomEnc : ∀ x, bEnc (⟨.inl (.inl ⟨o, ho⟩), x⟩ : WDom (e2eIface ℓ Pt W MP J)) =
        bEnc ((e2eWireBij ℓ Pt W MP J BJ).toQ (.inl (.inl ⟨o, ho⟩)) x))
    (hDomDec : ∀ x, BitCodec.decode (α := WDom (e2eIface ℓ Pt W MP J))
        (bEnc (⟨.inl (.inl ⟨o, ho⟩), x⟩ : WDom (e2eIface ℓ Pt W MP J))) = some (⟨.inl (.inl ⟨o, ho⟩), x⟩, []))
    (hSplit : ∀ x y, bEnc (⟨⟨.inl (.inl ⟨o, ho⟩), x⟩, y⟩ : WPair (e2eIface ℓ Pt W MP J)) =
      bEnc (⟨.inl (.inl ⟨o, ho⟩), x⟩ : WDom (e2eIface ℓ Pt W MP J)) ++ ansEnc x y)
    (hLay : ∀ x y, layEnc (aEnc ℓ Pt) (sLay ℓ Pt ((e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩)))
        (adm_noTbl _ (e2eOpCod_adm MP J o ho))) y = ansEnc x y)
    (hA_iff : ∀ x y, A (.inl (.inl ⟨o, ho⟩)) x y ↔ (ansEnc x y).length ≤ e2eOpGuardCap ℓ o)
    (hP_raw : ∀ x y, P ⟨.inl (.inl ⟨o, ho⟩), x⟩ y →
      (ansEnc x y).length ≤ e2eOpRawExt ℓ o (bEnc ((e2eWireBij ℓ Pt W MP J BJ).toQ (.inl (.inl ⟨o, ho⟩)) x)).length) :
    let I := e2eIface ℓ Pt W MP J; let Bij := e2eWireBij ℓ Pt W MP J BJ; let g0 : I.Tag := .inl (.inl ⟨o, ho⟩)
    PrimOKCHT (O := O) P w M (aEnc ℓ Pt) A
      (e2eOpGQ MP J w hw o ho hnh) (e2eOpLQ MP J w hw o ho hnh) 1 (fun _ => Comp.query g0 (.var .zero))
      (fun x => e2eOpXQ MP J w o ho hnh (bEnc (Bij.toQ g0 x)).length x) := by
  dsimp only [e2eOpGQ, e2eOpLQ, e2eOpXQ]
  let I := e2eIface ℓ Pt W MP J; let Bij := e2eWireBij ℓ Pt W MP J BJ
  let g0 : I.Tag := .inl (.inl ⟨o, ho⟩); let S0 := e2eOpSer MP J w o ho hnh; let gCap := e2eOpGuardCap ℓ o
  have hbits : ∀ x, S0.2.bits x = bEnc (⟨g0, x⟩ : WDom I) :=
    fun x => (e2eOpSer_bits MP J BJ w o ho hnh x).trans (hDomEnc x).symm
  have hL_of_raw : ∀ x y, (ansEnc x y).length ≤ e2eOpRawExt ℓ o (bEnc (Bij.toQ g0 x)).length →
      (bEnc (⟨⟨g0, x⟩, y⟩ : WPair I)).length ≤
        (bEnc (Bij.toQ g0 x)).length + e2eOpRawExt ℓ o (bEnc (Bij.toQ g0 x)).length := fun x y h => by
    rw [hSplit x y, List.length_append, hDomEnc x]; dsimp only [Bij, g0] at h ⊢; pm_omega
  have hLA := fun x y hA => hL_of_raw x y (le_trans ((hA_iff x y).1 hA) (e2eOpGuardCap_le_rawExt ℓ o _))
  by_cases hpow : isPow8E2EOp o = true
  · obtain rfl := (isPow8E2EOp_eq_iff o).1 hpow
    have hpowT : isPow8E2EOp (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (.inr (.inr (.inr (.inr .pow8)))) = true := rfl
    simp only [hpowT, ↓reduceIte, e2eOpRawExt, e2eOpGuardCap]
    exact zeroLenPrimOKN_stk_HT (O := O) P (ext := 2 ^ 17) (gCap := 2 ^ 17) hw g0 S0.2 (e2eOpSer_t MP J w _ ho hnh)
      (wordBaseDesCode_length w) le_rfl (L := fun x => (bEnc (Bij.toQ g0 x)).length + 2 ^ 17)
      hbits hDomDec (fun p off hb hblk => wordBase_desFOKNT_cap17 hw (aEnc ℓ Pt) (.pbytes 32) M p off hb hblk)
      ansEnc hA_iff hSplit (fun x y hA => ⟨(hLay x y).symm.trans (sLay_layEnc _ _ y), (hA_iff x y).1 hA⟩)
      hLA (fun x y hP => hL_of_raw x y (hP_raw x y hP)) (wordBaseTD_mono w)
  · simp only [Bool.eq_false_iff.2 hpow, Bool.false_eq_true, ↓reduceIte]
    let extC := if isDynAnsE2EOp o then 18 * ℓ + 2 ^ 18 else e2eOpRawExt ℓ o 0
    have hCapLe : gCap ≤ extC := by
      have h0 := e2eOpGuardCap_le_rawExt ℓ o 0
      by_cases hdyn : isDynAnsE2EOp o = true
      · simp only [extC, hdyn, ↓reduceIte]; have := e2eOpRawExt_of_dyn (MP := MP) o hdyn 0; dsimp only [gCap]; pm_omega
      · simp only [extC, Bool.eq_false_iff.2 hdyn, Bool.false_eq_true, ↓reduceIte]; exact h0
    refine PrimOKCHT.mono_time
      (zeroLenPrimOKN_stk_HT (O := O) P (ext := extC) (gCap := gCap) hw g0 S0.2 (e2eOpSer_t MP J w o ho hnh)
        (sLayKDesCode_length ℓ (ptWidth Pt) w Pt hw _ _) hCapLe
        (L := fun x => (bEnc (Bij.toQ g0 x)).length + e2eOpRawExt ℓ o (bEnc (Bij.toQ g0 x)).length)
        hbits hDomDec (fun p off hb hblk => desFOKNT_drop_fits (self_le_ndesTD _ w)
          (sLayK_desFOKNT_of_fits hw hPt (I.cod g0) (e2eOpCod_adm MP J o ho) (e2eOpCod_noNatTag MP J o ho) M p off hb hblk))
        ansEnc hA_iff hSplit (fun x y _ => (hLay x y).symm)
        hLA (fun x y hP => hL_of_raw x y (hP_raw x y hP)) (ndesTD_mono _ w))
      (fun x => by
        by_cases hdyn : isDynAnsE2EOp o = true
        · have := e2eOpRawExt_of_dyn (MP := MP) o hdyn (bEnc (Bij.toQ g0 x)).length
          simp only [extC, hdyn, ↓reduceIte, I, Bij, g0, gCap, S0] at this ⊢; pm_omega
        · have hdynF := Bool.eq_false_iff.2 hdyn
          have := e2eOpRawExt_of_not_dyn (MP := MP) o hdynF (bEnc (Bij.toQ g0 x)).length
          simp only [extC, hdynF, Bool.false_eq_true, ↓reduceIte, I, Bij, g0, gCap, S0] at this ⊢; pm_omega)

/-- **`QueryCodeOKOnHT P` for `compKindQueryCode` under raw-buffer `compKindRawShortAns`**. -/
theorem compKindQueryCode_okOnHT_raw {S : Setup} {ℓ w cap B : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] {O : Ops (atomicSig ℓ Pt)} {M : RAMMacros}
    {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}
    (P : ∀ q : WDom (CKI S ℓ Pt MP w hw), (wireSpec (CKI S ℓ Pt MP w hw)).Range q → Prop)
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (bEnc p).length = ptWidth Pt) (hw4 : 4 ≤ w)
    (hPA : ∀ g x y, e2eActiveTag g → P ⟨g, x⟩ y → compKindRawShortAns S ℓ Pt MP w hw cap g x y) :
    QueryCodeOKOnHT (O := O) P w M (aEnc ℓ Pt) (compKindAnsPred S ℓ Pt MP w hw cap) B e2eActiveTag
      (compKindQueryCode S ℓ Pt MP w hw hw4 cap) := by
  let Bij := compKindBij S ℓ Pt MP w hw
  have hDomLaw : @LawfulBitCodec (WDom (CKI S ℓ Pt MP w hw))
      (instBitCodecCompKindDom S ℓ Pt MP w hw) := lawful_wireBij_domCodec Bij (lawful_kindWire_domain S ℓ Pt hLaw)
  intro g hg
  refine PrimOKCHT.mono_time ?_ (fun _ => Nat.le_add_left _ (B * (CKI S ℓ Pt MP w hw).qCost g))
  rcases g with (⟨o, ho⟩ | (s | ⟨⟩)) | _
  · have hnh : isNonHmacE2EOp o = true := hg; dsimp only [compKindQueryCode]; simp only [hnh, ↓reduceDIte]
    exact e2eOp_primOKCHT (O := O) (M := M) (MP := MP) (KIJ S ℓ Pt w hw)
      (KIB S ℓ Pt w hw) P (compKindAnsPred S ℓ Pt MP w hw cap) hw hPt o ho hnh
      (fun x y => kindWireAnsEnc S ℓ Pt (Bij.toQ (.inl (.inl ⟨o, ho⟩)) x) (Bij.ansFwd (.inl (.inl ⟨o, ho⟩)) x y))
      (fun _ => rfl) (fun x => by simpa only [List.append_nil] using hDomLaw ⟨.inl (.inl ⟨o, ho⟩), x⟩ [])
      (compKindBij_sigma_split S ℓ Pt MP w hw (.inl (.inl ⟨o, ho⟩)))
      (e2eOpCod_layEnc MP _ (KIB S ℓ Pt w hw) o ho)
      (fun x y => by dsimp only [compKindAnsPred]; rw [shortAnsAt_kindWire_iff]; exact ⟨fun h => h hnh, fun h _ => h⟩)
      (fun x y hP => (shortAnsAt_kindWire_iff S ℓ Pt _ _ _).1 (hPA (.inl (.inl ⟨o, ho⟩)) x y hg hP hnh))
  · nomatch s
  · dsimp only [compKindQueryCode]
    let g0 : (CKI S ℓ Pt MP w hw).Tag := .inl (.inr (.inr .keyInd))
    have hL_fn : ∀ x y, compKindRawShortAns S ℓ Pt MP w hw cap g0 x y →
        (bEnc (⟨⟨g0, x⟩, y⟩ : WPair (CKI S ℓ Pt MP w hw))).length ≤
        (bEnc (Bij.toQ g0 x)).length + cap := fun x y hA => by
      dsimp only [compKindRawShortAns, g0] at hA; rw [compKindBij_sigma_split S ℓ Pt MP w hw g0 x y, List.length_append]
      exact Nat.add_le_add_left ((shortAnsAt_kindWire_iff S ℓ Pt _ _ _).1 hA) _
    exact zeroLenPrimOKN_stk_HT (O := O) P (ext := cap) (gCap := cap) hw g0
      (NSerS.ofNSerI (keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [true]))
      (NSerS.ofNSerI_t (keyIndChalSer_t S w regQ_ge13 [true])) (keyIndRespDesCode_length ℓ w Pt hw4) le_rfl
      (L := fun x => (bEnc (Bij.toQ g0 x)).length + cap)
      (keyIndChalSer_bits (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [true]) (fun x => by simpa only [List.append_nil] using hDomLaw ⟨g0, x⟩ [])
      (fun p off hb hblk => desFOKNT_drop_fits (self_le_ndesTD _ w) (keyIndResp_desFOKNT hw4 M p off hb hblk))
      (fun x y => kindWireAnsEnc S ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y))
      (fun x y => by dsimp only [compKindAnsPred, g0]; rw [shortAnsAt_kindWire_iff])
      (compKindBij_sigma_split S ℓ Pt MP w hw g0) (fun _ _ _ => rfl)
      hL_fn (fun x y hP => hL_fn x y (hPA g0 x y hg hP)) (ndesTD_mono _ w)
  · exact hg.elim

/-- **`QueryCodeOKOnHT P` for `prefixLiftQueryCode`**. -/
theorem prefixLiftQueryCode_okOnHT {ℓ w capM capS B : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] {O : Ops (atomicSig ℓ Pt)} {M : RAMMacros}
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    (P : ∀ q : WDom (PLI ℓ Pt MP w hw0), (wireSpec (PLI ℓ Pt MP w hw0)).Range q → Prop)
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (bEnc p).length = ptWidth Pt) (hw4 : 4 ≤ w)
    (hPA : ∀ g x y, e2eActiveTag g → P ⟨g, x⟩ y → prefixLiftShortAns ℓ Pt MP w hw0 capM capS g x y) :
    QueryCodeOKOnHT (O := O) P w M (aEnc ℓ Pt) (prefixLiftAnsPred ℓ Pt MP w hw0 capM capS) B
      e2eActiveTag (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS) := by
  let I := PLI ℓ Pt MP w hw0; let Bij := prefixWireBij ℓ Pt MP w hw0
  have hDomLaw : @LawfulBitCodec (WDom I) (instBitCodecPrefixLiftDom ℓ Pt MP w hw0) :=
    lawful_wireBij_domCodec Bij (lawful_prefixWire_domain ℓ Pt hLaw)
  intro g hg; refine PrimOKCHT.mono_time ?_ (fun _ => Nat.le_add_left _ (B * I.qCost g))
  rcases g with (⟨o, ho⟩ | (s | gS)) | _
  · have hnh : isNonHmacE2EOp o = true := hg; dsimp only [prefixLiftQueryCode]; simp only [hnh, ↓reduceDIte]
    exact e2eOp_primOKCHT (O := O) (M := M) (MP := MP) (SJ ℓ Pt w hw0)
      (SB ℓ Pt w hw0) P (prefixLiftAnsPred ℓ Pt MP w hw0 capM capS) hw0 hPt o ho hnh
      (fun x y => prefixWireAnsEnc ℓ Pt (Bij.toQ (.inl (.inl ⟨o, ho⟩)) x) (Bij.ansFwd (.inl (.inl ⟨o, ho⟩)) x y))
      (fun _ => rfl) (fun x => by simpa only [List.append_nil] using hDomLaw ⟨.inl (.inl ⟨o, ho⟩), x⟩ [])
      (prefixWireBij_sigma_split ℓ Pt MP w hw0 (.inl (.inl ⟨o, ho⟩)))
      (e2eOpCod_layEnc MP _ (SB ℓ Pt w hw0) o ho)
      (fun x y => by dsimp only [prefixLiftAnsPred]; rw [shortAnsAt_prefixWire_iff]; exact ⟨fun h => h hnh, fun h _ => h⟩)
      (fun x y hP => (shortAnsAt_prefixWire_iff ℓ Pt _ _ _).1 (hPA (.inl (.inl ⟨o, ho⟩)) x y hg hP hnh))
  · nomatch s
  · have hL_sess : ∀ (gS' : E2ESessionTag) (x : (I.dom (.inl (.inr (.inr gS')))).denote) (y : (I.cod (.inl (.inr (.inr gS')))).denote),
        prefixLiftShortAns ℓ Pt MP w hw0 capM capS (.inl (.inr (.inr gS'))) x y →
        (bEnc (⟨⟨.inl (.inr (.inr gS')), x⟩, y⟩ : WPair I)).length ≤
        (bEnc (Bij.toQ (.inl (.inr (.inr gS'))) x)).length + capS := fun gS' x y hS => by
      have h : (prefixWireAnsEnc ℓ Pt (Bij.toQ (.inl (.inr (.inr gS'))) x) (Bij.ansFwd (.inl (.inr (.inr gS'))) x y)).length ≤ capS := by
        cases gS' <;> (dsimp only [prefixLiftShortAns] at hS; exact (shortAnsAt_prefixWire_iff ℓ Pt _ _ _).1 hS)
      rw [prefixWireBij_sigma_split ℓ Pt MP w hw0 (.inl (.inr (.inr gS'))) x y, List.length_append]; exact Nat.add_le_add_left h _
    let mkZero : ∀ (gS' : E2ESessionTag) {lD : ℕ} {desC : ℕ → RIs} {tD : ℕ → ℕ}
        {In : List Bool → (I.cod (.inl (.inr (.inr gS')))).denote → Prop},
        let g0 : I.Tag := .inl (.inr (.inr gS'))
        (∀ o, (desC o).length = lD) → Monotone tD →
        (∀ x y, prefixLiftAnsPred ℓ Pt MP w hw0 capM capS g0 x y ↔ (prefixWireAnsEnc ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y)).length ≤ capS) →
        (∀ p off hb, BlockAt p off (desC off) → DesFOKNT (spec := wireSpec I) w M (aEnc ℓ Pt) p off lD hb regC regQ regT regX (· = regFp) (I.cod g0) tD In) →
        (∀ x y, prefixLiftAnsPred ℓ Pt MP w hw0 capM capS g0 x y → In (prefixWireAnsEnc ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y)) y) →
        let S0 := NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] gS')
        PrimOKCHT (O := O) P w M (aEnc ℓ Pt) (prefixLiftAnsPred ℓ Pt MP w hw0 capM capS)
          (codeQueryNS 0 (nwSerCodeS S0 regX) (zeroLenGuardBlk capS) desC (5 + S0.len + 5) 6)
          ((5 + S0.len + 5) + 6 + lD + 14) 1 (fun _ => Comp.query g0 (.var .zero))
          (fun x => 0 + 2 * (5 + S0.time x + 5) + ((bEnc (Bij.toQ g0 x)).length + capS) + capS + 5 + tD capS + 14) :=
      fun gS' {_ _ _ _} hlD hmD hAiff hDes hIn =>
        let g0 : I.Tag := .inl (.inr (.inr gS'))
        zeroLenPrimOKN_stk_HT (O := O) P (ext := capS) (gCap := capS) hw0 g0
          (NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] gS'))
          (NSerS.ofNSerI_t (e2eSessChalSer_t w regQ_ge13 [true] gS')) hlD le_rfl
          (L := fun x => (bEnc (Bij.toQ g0 x)).length + capS)
          (e2eSessChalSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] gS')
          (fun x => by simpa only [List.append_nil] using hDomLaw ⟨g0, x⟩ []) hDes
          (fun x y => prefixWireAnsEnc ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y)) hAiff
          (prefixWireBij_sigma_split ℓ Pt MP w hw0 g0) hIn
          (fun x y hA => hL_sess gS' x y (prefixLiftShortAns_of_ansPred MP hw0 g0 x y hA))
          (fun x y hP => hL_sess gS' x y (hPA g0 x y trivial hP)) hmD
    let mkRR : ∀ (gS' : E2ESessionTag) (toRR : (I.cod (.inl (.inr (.inr gS')))).denote → Option (RR (CryptoGames.CBC.Plain ℓ))),
        let g0 : I.Tag := .inl (.inr (.inr gS'))
        (∀ x y, prefixLiftAnsPred ℓ Pt MP w hw0 capM capS g0 x y ↔ (bEnc (toRR y)).length ≤ capS ∧ rrFitsW w (toRR y)) →
        (∀ x y, bEnc (⟨⟨g0, x⟩, y⟩ : WPair I) = qEnc I g0 x ++ bEnc (toRR y)) →
        (∀ p off hb, BlockAt p off (sLayKDesCode ℓ (ptWidth Pt) w Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl) off) →
          DesFOKNT (spec := wireSpec I) w M (aEnc ℓ Pt) p off (sLayKDesLen ℓ (ptWidth Pt) w Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl)) hb
            regC regQ regT regX (· = regFp) (I.cod g0) (ndesTD (sLay ℓ Pt (.opt recvResultT) (adm_noTbl _ rfl)) w)
            (fun bs y => bEnc (toRR y) = bs ∧ rrFitsW w (toRR y))) →
        let S0 := NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] gS')
        PrimOKCHT (O := O) P w M (aEnc ℓ Pt) (prefixLiftAnsPred ℓ Pt MP w hw0 capM capS)
          (codeQueryNS 0 (nwSerCodeS S0 regX) (rrGuardBlk w capS) (sLayKDesCode ℓ (ptWidth Pt) w Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl)) (5 + S0.len + 5) rrGuardLen)
          ((5 + S0.len + 5) + rrGuardLen + sLayKDesLen ℓ (ptWidth Pt) w Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl) + 14) 1 (fun _ => Comp.query g0 (.var .zero))
          (fun x => 0 + 2 * (5 + S0.time x + 5) + ((bEnc (Bij.toQ g0 x)).length + capS) + (2 * w + capS + 4) +
            rrGuardTime capS + ndesTD (sLay ℓ Pt (.opt recvResultT) (adm_noTbl _ rfl)) w capS + 14) :=
      fun gS' toRR hAiff hSplit hDes =>
        let g0 : I.Tag := .inl (.inr (.inr gS'))
        queryPrimOKN_stk_HT (O := O) P (ext := 2 * w + capS + 4) (KeepD := (· = regFp)) hw0 g0
          (NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] gS'))
          (NSerS.ofNSerI_t (e2eSessChalSer_t w regQ_ge13 [true] gS')) (rrGuardBlk_length w capS)
          (sLayKDesCode_length ℓ (ptWidth Pt) w Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl))
          (L := fun x => (bEnc (Bij.toQ g0 x)).length + capS) (LAns := fun _ => capS)
          (tG := fun _ => rrGuardTime capS) (tD := ndesTD (sLay ℓ Pt (.opt recvResultT) (adm_noTbl _ rfl)) w)
          (In := fun bs y => bEnc (toRR y) = bs ∧ rrFitsW w (toRR y))
          rfl (e2eSessChalSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] gS')
          (fun x => by simpa only [List.append_nil] using hDomLaw ⟨g0, x⟩ [])
          (fun _ _ hblk => rrGuardAtHT P hw4 g0 (fun _ y => toRR y) hAiff hSplit
            (fun g' x' y' => by rw [prefixWireBij_sigma_split, List.length_append]; pm_omega) hblk
            (fun x y hP => by have h := hL_sess gS' x y (hPA g0 x y trivial hP); rw [hSplit x y, List.length_append] at h; exact Nat.le_of_add_le_add_left h))
          hDes (fun x y hA => let ⟨h1, h2⟩ := (hAiff x y).1 hA; ⟨_, ⟨rfl, h2⟩, h1, hSplit x y⟩)
          (fun x y hA => hL_sess gS' x y (prefixLiftShortAns_of_ansPred MP hw0 g0 x y hA))
          (fun x y hP => hL_sess gS' x y (hPA g0 x y trivial hP)) (fun _ _ _ => le_rfl) (ndesTD_mono _ w)
    cases gS with
    | tr =>
      exact mkZero .tr (sLayKDesCode_length ℓ (ptWidth Pt) w Pt hw0 (.opt (ReductionDsl.B 32)) (adm_noTbl _ rfl)) (ndesTD_mono _ w)
        (fun x y => by dsimp only [prefixLiftAnsPred]; rw [shortAnsAt_prefixWire_iff])
        (fun p off hb hblk => desFOKNT_drop_fits (self_le_ndesTD _ w) (sLayK_desFOKNT_of_fits hw0 hPt (.opt (ReductionDsl.B 32)) rfl rfl M p off hb hblk))
        (fun _ y _ => by erw [sLay_layEnc]; rcases y with _ | _ <;> rfl)
    | ch =>
      exact mkZero .ch (sLayKDesCode_length ℓ (ptWidth Pt) w Pt hw0 (.opt (ReductionDsl.B 32)) (adm_noTbl _ rfl)) (ndesTD_mono _ w)
        (fun x y => by dsimp only [prefixLiftAnsPred]; rw [shortAnsAt_prefixWire_iff])
        (fun p off hb hblk => desFOKNT_drop_fits (self_le_ndesTD _ w) (sLayK_desFOKNT_of_fits hw0 hPt (.opt (ReductionDsl.B 32)) rfl rfl M p off hb hblk))
        (fun _ y _ => by erw [sLay_layEnc]; rcases y with _ | _ <;> rfl)
    | dl =>
      exact mkRR .dl (Option.map (recvResultDec (ℓ := ℓ) (Pt := Pt)))
        (fun x y => by dsimp only [prefixLiftAnsPred]; rw [shortAnsAt_prefixWire_iff]; rfl)
        (prefixWireBij_sigma_split ℓ Pt MP w hw0 (.inl (.inr (.inr .dl))))
        (fun p off hb hblk => optRecvResult_desFOKNT hw0 hPt M p off hb hblk)
    | ij =>
      exact mkRR .ij (Option.map (recvResultDec (ℓ := ℓ) (Pt := Pt)))
        (fun x y => by dsimp only [prefixLiftAnsPred]; rw [shortAnsAt_prefixWire_iff]; rfl)
        (prefixWireBij_sigma_split ℓ Pt MP w hw0 (.inl (.inr (.inr .ij))))
        (fun p off hb hblk => optRecvResult_desFOKNT hw0 hPt M p off hb hblk)
    | cr =>
      exact mkZero .cr (optBaseTailDesCode_length w) (optBaseTailTD_mono w)
        (fun x y => by dsimp only [prefixLiftAnsPred]; rw [shortAnsAt_prefixWire_iff])
        (fun p off hb hblk => optBaseTail_desFOKNT hw0 (aEnc ℓ Pt) .ghostSt M p off hb hblk)
        (fun _ y _ => by rcases y with _ | _ <;> rfl)
  · exact hg.elim

/-- **`QueryCodeOKOn e2eActiveTag`** for `compKindQueryCode`. -/
theorem compKindQueryCode_okOn {S : Setup} {ℓ w cap B : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] {O : Ops (atomicSig ℓ Pt)} {M : RAMMacros}
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (bEnc p).length = ptWidth Pt)
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (hw4 : 4 ≤ w) :
    QueryCodeOKOn (O := O) w M (aEnc ℓ Pt) (compKindAnsPred S ℓ Pt MP w hw cap) B e2eActiveTag
      (compKindQueryCode S ℓ Pt MP w hw hw4 cap) :=
  fun g hg => (compKindQueryCode_okOnHT_raw (O := O) (M := M) (MP := MP) (hw := hw)
    (fun _ _ => False) hLaw hPt hw4 (fun _ _ _ _ h => h.elim) g hg).toPrimOKC

/-- **`QueryCodeOKOn e2eActiveTag`** for `prefixLiftQueryCode`. -/
theorem prefixLiftQueryCode_okOn {ℓ w capM capS B : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] {O : Ops (atomicSig ℓ Pt)} {M : RAMMacros}
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (bEnc p).length = ptWidth Pt)
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w) :
    QueryCodeOKOn (O := O) w M (aEnc ℓ Pt) (prefixLiftAnsPred ℓ Pt MP w hw0 capM capS) B
      e2eActiveTag (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS) :=
  fun g hg => (prefixLiftQueryCode_okOnHT (O := O) (M := M) (MP := MP) (hw0 := hw0)
    (fun _ _ => False) hLaw hPt hw4 (fun _ _ _ _ h => h.elim) g hg).toPrimOKC

open Classical in
/-- Public export of `rrCheckBody_detBT.toDetB` for halt-aware `BlockHaltNil` guards. -/
theorem rrCheckBody_det_export {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {Msg : Type} [BitCodec Msg] {w cap o : ℕ} (hw4 : 4 ≤ w)
    (M : RAMMacros) (p : RProg) (eQ : List Bool) (rr : Option (RR Msg))
    (hbsCap : (bEnc rr).length ≤ cap) (hbChk : BlockAt p (o + 6) (rrCheckBody w (o + 6))) :
    let bs := bEnc rr; let eP := eQ ++ bs
    ∃ gChk, DetB (spec := spec) w M p (o + 6) 145
      (fun c => AnsBits w regC regT c eP ∧ c.data.regs regQ = eQ.length ∧
        Fits w (c.data.regs regC + c.data.regs regQ + (2 * w + cap + 4))) gChk
      (fun c c' => c'.data.regs rN = (if decide (rrFitsW w rr) then 1 else 0) ∧ c'.data.regs rZ = 0 ∧
        c'.data.mem = c.data.mem ∧ c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧ c'.data.regs regQ = c.data.regs regQ)
      (32 * bs.length + 180) :=
  let ⟨g, hg⟩ := rrCheckBody_detBT (spec := spec) (M := M) (p := p) hw4 eQ rr hbsCap hbChk; ⟨g, hg.toDetB⟩

/-- Length export of `rrCheckBody` (`145` instructions). -/
theorem rrCheckBody_len_export (w o : ℕ) : (rrCheckBody w o).length = 145 := rrCheckBody_length w o

/-- Instruction-level unpack of `BlockAt p off (rrExit off)` (`3` instructions). -/
theorem rrExit_instrs {p : RProg} {off : ℕ} (hbEx : BlockAt p off (rrExit off)) :
    p[off]? = some (.branch (.eq rN rZ) (off + 2)) ∧
    p[off + 1]? = some (.jump (off + 3)) ∧ p[off + 2]? = some (.halt rZ rZ) :=
  ⟨blockAt_get0 hbEx, blockAt_get hbEx 1, blockAt_get hbEx 2⟩

end QueryTouched

end Form1.Composition.CompQuerySer
