/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Composition.HeadlineRAM
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqPhaseCodec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqPhaseLaySer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Basic  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.MacroWord  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Native  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Native.BitsRd
import Computational.Proofs.WordRAM.Native.BitsWr
import Computational.Proofs.WordRAM.Form1.KindFuelSim2
import Computational.Proofs.WordRAM.Compile.Touched.Phase
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.CodecSchema.Sound
import Computational.Proofs.WordRAM.Compile.CodecSchema.Bridges
import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec
import Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4
meta import Lean

/-! # Native `BhG` Game Deserializer, Response Serializer, and Phase Assembly (`CompGameDesSer`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer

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
  if (← Lean.Meta.withConfig (fun c => { c with zetaDelta := false }) <| Lean.Meta.withReducible do
      let saved ← Lean.saveState
      try g.assumption; return true
      catch _ => Lean.restoreState saved; return false) then
    return
  if (← Lean.Meta.withConfig (fun c => { c with zetaDelta := false }) <| Lean.Meta.withReducible do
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
      let ty ← if decl.type.hasExprMVar then Lean.instantiateMVars decl.type else pure decl.type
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
  RAMBinOp RAMCond RAMSnapshot RAMWordWindow Fits wordsFor packBits writeWords unpackWords
  natToBits nativeWire TransducerWireSpec TwoStageWireSpec RAMTransducerMid
  ramLoad ramRunPhase WireCodec GameWireCodec ShortAnsAt supportAnsAt)
open _root_.SignalPqxdh (Setup SetupFits32 PreKeyBundleInput HandshakeHdr SessionId KeyIndQuery
  KeyIndResponse)
open _root_.SignalPqxdh.NativeCodecs (instBitCodecUInt32 instBitCodecDRKey
  instBitCodecPreKeyBundleInput instBitCodecHandshakeHdr instBitCodecSessionId
  instBitCodecKeyIndQuery instBitCodecKeyIndResponse)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec CostedReduction
  TwoStageCostedReduction Mid AtomicSort atomicSig PK B PB PU32 U32 U64 BV128 BV256 BV512 PlainT
  GhostStT FinT bundleT bundleV bundleOfV hdrT hdrV hdrOfV drKeyT drKeyOfV dhSecretsT sidT sidV
  sidOfV keyIndQT keyIndQenc keyIndQdec keyIndRT keyIndRdec recvResultT recvResultDec smQT smQenc
  smRT smRdec prefixCtxT partyToBool e2eGameCodec SigCodec)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.LibsignalSession (GhostState IdentityKey PublicKey)
open _root_.CryptoVerification.E2E (Bytes BHDRCtlQuery bhDrCtlSpec bhCtlUnStart e2eTargetGameCodec)
open _root_.CryptoVerification.E2E.RAM (BhG bhGame PrefixCtx kindWire kindWireN prefixWire)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length
  lawfulBitCodec_addOracleSigma lawfulBitCodec_bitVec lawfulBitCodec_bool lawfulBitCodec_fin
  lawfulBitCodec_list lawfulBitCodec_nat lawfulBitCodec_option lawfulBitCodec_prod
  lawfulBitCodec_singleOracleSigma lawfulBitCodec_sum lawfulBitCodec_uint8 lawfulBitCodec_unit
  lawfulBitCodec_vector)
open Form1.SessionCodecsLawful (lawful_via lawful_listIdx lawful_party lawful_publicKey
  lawful_identityKey)
open RamLib.Spec (BlockAt BlockSpec blockAt_append)
open RamLib.Instr (goto goto_data condHolds)
open Compile.Interface (numRegs regHp regFp Repr ValFitsW FrameRepr FrameDiscipline EnvFitsW
  wireSpec AnsPred gsupp wireEval)
open Compile.Compose (FramePre.mono_head)
open Compile.Spec (FramePre compFitsW)
open Compile.PhaseSim (haltOut haltSnap ramLoad_pc)
open Compile.Phase (regX regC regT regSt regOut regLen DesOK DesPre DesPost SerHaltPost
  serPreCode stStoreCode stStoreCode_safe desStore_facts pairLoadCode pairLoadCode_exec
  pairLoadCode_safe finLoadCode finLoadCode_exec finLoadCode_safe Repr_valFitsW blockSpec_choose
  det_post InvN Hmax WidthOK LayoutOK InOK loadCfg ramLoad_eq writeWords_input_lt
  writeWords_input_ge)
open Compile.Prims (exec execs SafeAll Safe straight_spec AgreeOn Repr_transfer Repr_stable)
open Compile.Templates.Common (block_mono det_seq)
open Compile.DescBits (natToBits_length_le_iff)
open Compile.CodeSize (fmax wideBits wideSum wideSum_append wideSum_cons)
open Compile.CodeSizeCompile (SmallF SmallP smallP_append wideSum_of_smallP)
open Compile.CodeSizePhase (sp_pairLoad)
open Compile.CodeSizeAssemble (PCCaps)
open Compile.ExprCompile (ExtCode)
open Compile.CompCompile (ExtCodeC compReq compLen)
open Compile.CompileRed (PhaseCode RedCode phaseProg compilePhase DesSerOK)
open Compile.CompileRed2 (RedCode2)
open Compile.TwoStage (PreRel)
open Compile.CompileCodec (frameDiscipline_mono blockAt_cons_right blockAt_whole)
open Compile.CompileSim (DesSerOKG)
open Compile.CompileCodec2 (DesSerOKV desSerOK_of_V desSerOKG_of_V cdLoadCode cdLoadCode_exec
  cdLoadCode_safe resGlue resGlue_exec resGlue_safe finGlue finGlue_exec finGlue_safe
  upd2_apply upd3_apply splitCode store3Code Inv1N Inv2N InvPN)
open Compile.MacroExtDet (DetB det_straight det_seq det_ite_true det_ite_false QFree
  QFree.append noQ_of_block DetB.queries)
open Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB rD fits_mono set_regs set_mem
  NavIn navFrom navFrom_append navIn_append navCode navCode_length_le)
open Compile.MacroWord.Ser (sEnc DetB.len_eq iteC iteC_parts)
open Compile.MacroWord.OpIface (qfree_lit qfree_navCode qfree_iteC)
open Compile.MacroWord.SerComb (det_point blockAt_app)
open Compile.MacroWord.DesComb (Repr_lower_all desProdP1 desProdP2 desRestoreR desSumArmP
  desSumArmP_facts)
open Compile.QueryGN (DesFPreN DesFOKN)
open Compile.Touched.Basic (TouchedBelow InstrTouchedBelow InstrsTouchedBelow isSimple
  isSimpleAll isSimpleAll_cons isSimpleAll_append exec_touchedBelow execs_touchedBelow RunTouched
  BlockTouched BlockExitsTouched simple_blockExitsTouched simple_blockTouched
  blockExitsTouched_of_det blockTouched_of_det touchedBelow_of_det blockExitsTouched_seq_of_left
  blockTouched_seq loopG_touchedBelow)
open Compile.Touched.RunOrHalt (BlockHaltTouchedWhere CompOKGHT GenOKCFHT)
open Compile.Touched.MacroWord (DetBT DetBT.of_detB_blockTouched detBT_straight detBT_seq
  detBT_ite_true detBT_ite_false detBT_point navCode_instrsTouchedBelow)
open Compile.Touched.Native (rdNat_blockTouched leaf_blockTouched arm_coreQ_BT tag_read_BT
  ndes_t DesFOKNT NSerIT nserPrefixed_t nserUnit_t nserBool_t nserNat_t nserBase_t nserProd_t
  nserOpt_t nserSum_t nwSer_serFOKT_of)
open Compile.RamSymExec.DetBT4 (smallP_of_maxFields_le)
open Compile.RamSymExec.SymExec (symExecStraight symExecInstr SymState SymRegs SymExpr SymMem
  mkBin sym_ite_neg sym_ite_pos SafeAllObls TouchAllObls symExecStraight_init_sound
  execs_onlyWrites)
open Native.Layout (Lay TagLay Frame layEnc tagPay LayOK TagOK)
open Native.LeafSpec (rdNatT Frame.size)
open Native.Code (rdNat rdFix rdNat_length rdFix_length cpFrame cpFrameLen cpN cpN_length)
open Native.DesI (NScratch nscr_ne NDesPre NDesPost NDesI leaf_ok leafQ_of_rd rdPre_of
  qfree_rdNat qfree_rdFix)
open Native.DesComb (prod_core arm_coreQ tag_read)
open Native.DesTag (layEnc_tag tagPay_one tagPay_inl tagPay_inr)
open Native.Des (LayW TagW rdAll ndes ntag)
open Native.DesFOKN (nwP nwP_length qfree_nwP nwP_facts nwP_safe load_facts div_split
  div_le_wordsFor bitsAt_norm)
open Native.DesCost (layWB layW_of_le)
open Native.DesSlope (NoListLay NoListTag laySlope tagSlope layConst tagConst ndes_slope_cost
  ndesSlopeTD desPrologueN desPrologueN_length nwRegs_regC_rZ regX_ne_regHp keep_regSt
  DesFOKN.toDesOK frameMaxK layMaxK tagMaxK layDesLenN tagDesLenN layPhaseDesLen sp_ndes_noList
  finLayGen pu32LayGen nat_encode_frameOK ndesPhaseCode ndesPhaseCode_len_eq ndesPhase_desOK
  sp_ndesPhaseCode)
open Native.BitsRdBase (wordsFor_le_self)
open Native.BitsWr (lenR_ne)
open Native.SerI (NSerI nserPrefixed nwSerCode SerKeepN nwSer_serFOK)
open Native.PqLay (aEnc pbLay uint8_encode_length)
open Native.PqPhaseLaySer (NoNatListLay NoNatListTag valFitsW_of_noNatList regLen_ge13 nserConst
  sp_nserConst sp_nserPrefixed flatSer_time_bits_le nativeWire_decodeOut_encode flatSerLenB
  flatSer_len_le_B)
open Native.PqQuerySer (sp_iteC sp_loopC sp_rdBit sp_putBit sp_navCode sp_wrConst sp_wrConstSeq
  flatSer flatSer_bits sp_flatSer)
open Native.PqPhaseCodec (NatWidthOK natWidthOK_of_widthOK unpackWords_writeWords_packBits
  NatSerHaltPre natSerSuf natSerSuf_length natDesLen ndesPhaseCode_len_natDesLen natDesLen_eq
  natInitPC natFinishPC natCdPC natFin2PC natDesSerOK_init natDesSerOKG_fin natDesSerOKG_cd
  natDesSerOKG_fin2 natInitPC_size_wide natFinishPC_size_wide natCdPC_size_wide
  natFin2PC_size_wide pcCaps_of_init_wide pcCaps_of_step_wide)
open Native.SessLay (sLay sLay_layEnc list_frameOK vector_bv8_length)
open Native.SessAnsBridge (adm_noTbl)
open DslBitCodecProofs (tyFlat tyNodes)
open DslWordCodecProofs (packBits_length)
open Session.Fig8ChallCodecs (encode_nat_length_eq)
open Form1.RestrictSupport (supportWhere)
open Form1.Composition.CompQuerySer (WrPostS wrPostS_of_wrPost wrPostS_mono_stk wrPostS_data
  NSerPreS nserPreS_after_postS NSerS nsersPrefixed nsersProd noTblStk noTblLen noTblConst
  noTblBitSlope noTblSer noTblSer_len noTblSer_bits noTblSer_time_le sp_noTblSer nwSerCodeS
  nwSerCodeS_length sp_nwSerCodeS SerFSPre SerFSPost SerFSOK nwSer_serFSOK_of NSerST
  nsersPrefixed_t noTblSer_t nwSerCodeS_touched)

private theorem fne_of {a b : Fin numRegs} (h : Nat.beq a.val b.val = false) : a ≠ b :=
  fun e => by subst e; rw [Nat.beq_refl] at h; exact Bool.noConfusion h
private theorem nlt_of {a b : ℕ} (h : Nat.blt a b = true) : a < b := by rw [Nat.blt_eq] at h; exact h
private theorem nns_of {i : Fin numRegs}
    (h : [3, 5, 6, 10, 11, 12].any (fun y => Nat.beq i.val y) = false) : ¬ Native.DesI.NScratch i := by
  intro hm; simp only [Native.DesI.NScratch, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h' | h' | h' | h' | h' | h' <;> (rw [h'] at h; exact Bool.noConfusion h)
local notation "fne" => fne_of rfl
local notation "nle" => Nat.le_of_ble_eq_true rfl
local notation "nlt" => nlt_of rfl
local notation "nns" => nns_of rfl
local notation "sp0" => smallP_of_maxFields_le (Nat.zero_le _)
local notation:max "sp15 " h:arg => smallP_of_maxFields_le (le_trans nle h)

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

local macro "ram_fast" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [execs, exec, goto_data, set_regs, set_mem, RAMData.set, RAMBinOp.eval,
    SafeAll, Safe, InstrsTouchedBelow, InstrTouchedBelow, List.cons_append, List.nil_append,
    Function.update_self, Function.update_of_ne, ne_eq, Fin.mk.injEq, Nat.reduceEqDiff,
    not_false_eq_true, and_self, and_true, true_and, rONE, rZ, rWR, rC, rD, rN, rX, rT, rI,
    rSB, rR, regHp, regFp, regOut, regSt, regX, regC, regT, regLen, $ts,*])

local syntax "unfold_regs" ident,* : tactic
local macro_rules
  | `(tactic| unfold_regs) => `(tactic| skip)
  | `(tactic| unfold_regs $h:ident) =>
      `(tactic| dsimp only [rONE, rZ, rWR, rC, rD, rN, rX, rT, rI, rSB, rR,
        regHp, regFp, regOut, regSt, regX, regC, regT, regLen] at $h:ident)
  | `(tactic| unfold_regs $h:ident, $hs:ident,*) =>
      `(tactic| (unfold_regs $h; unfold_regs $hs,*))
local macro "ram_h" "[" hs:ident,* "]" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (unfold_regs $hs,*; ram_fast [$ts,*]))

local notation "RIs" => List (RAMInstr numRegs)
local notation "RCfg" => RAMCfg numRegs
local notation "RProg" => RAMProgram numRegs
local notation "RSnap" => RAMSnapshot numRegs
set_option quotPrecheck false in
local notation "WDom" I:arg => Σ g : Iface.Tag I, Ty.denote (Iface.dom I g)
set_option quotPrecheck false in
local notation "WPair" I:arg => Σ q : (Σ g : Iface.Tag I, Ty.denote (Iface.dom I g)), OracleSpec.Range (wireSpec I) q
set_option quotPrecheck false in
local notation "bhEnc" S:arg ℓ:arg t:arg r:arg => @BitCodec.encode (OracleSpec.Range (BhG S ℓ) t) (_root_.MainSecurity.OracleRangeCodec.codec t) r
local notation "bEnc" => BitCodec.encode
set_option quotPrecheck false in
local notation "EncFn" S₀:arg => (b : Sig.Base S₀) → Sig.den S₀ b → List Bool

structure DesNode {S₀ : Sig} (w : ℕ) (t : Ty S₀) where
  code : ℕ → RIs
  len : ℕ
  code_length : ∀ o, (code o).length = len
  qfree : ∀ o, QFree (code o)
  alloc : t.denote → ℕ
  time : t.denote → ℕ

structure DepAnd (P : Prop) (Q : P → Prop) : Prop where
  fst : P
  snd : Q fst

structure SubNav {S₀ : Sig} (w : ℕ) (enc : EncFn S₀)
    (T : Ty S₀) (π : List Bool) (P : T.denote → Prop) (subT : Ty S₀) where
  πs : List Bool
  proj : (v : T.denote) → P v → subT.denote
  valid : ∀ hb H (mem : ℕ → ℕ) R (v : T.denote) (hv : P v),
    NavIn mem H R π → Repr w enc hb H mem T v (navFrom mem R π) →
    NavIn mem H R πs ∧ Repr w enc hb H mem subT (proj v hv) (navFrom mem R πs)

structure NSerSP {S₀ : Sig} (w : ℕ) (enc : EncFn S₀)
    (lenR : Fin numRegs) (stk : ℕ) (T : Ty S₀) (π : List Bool) (P : T.denote → Prop) where
  code : ℕ → RIs
  len : ℕ
  code_length : ∀ o, (code o).length = len
  qfree : ∀ o, QFree (code o)
  bits : (v : T.denote) → P v → List Bool
  time : (v : T.denote) → P v → ℕ
  bits_le_time : ∀ v hv, (bits v hv).length ≤ time v hv
  ok : ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RProg)
    (o hb H R : ℕ) (v : T.denote) (hv : P v) (acc : List Bool),
    BlockAt p o (code o) →
    ∃ g, DetB (spec := spec) w M p o len (NSerPreS w enc lenR stk hb H R T v π acc (bits v hv).length) g
      (WrPostS w lenR stk acc (bits v hv)) (time v hv)

/-! ## 1. Saturating Game Codec `e2eTargetGameCodecSat` & Reduction Re-typing -/

@[expose, reducible] def e2eTargetGameCodecSat (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type := Empty)
    (w : ℕ) : GameCodec (atomicSig ℓ Pt) (BhG S ℓ) :=
  { e2eTargetGameCodec S ℓ Pt with
    qenc
      | .inl q => (e2eTargetGameCodec S ℓ Pt).qenc (.inl q)
      | .inr ⟨i, sq⟩ => (e2eTargetGameCodec S ℓ Pt).qenc (.inr ⟨min i (2 ^ (w - 2)), sq⟩) }

local notation "Sat" S:arg ℓ:arg Pt:arg w:arg => e2eTargetGameCodecSat S ℓ Pt w

section SatCodecSimp
variable (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) (w : ℕ)
@[simp] theorem e2eTargetGameCodecSat_Q : (e2eTargetGameCodecSat S ℓ Pt w).Q = (e2eTargetGameCodec S ℓ Pt).Q := rfl
@[simp] theorem e2eTargetGameCodecSat_R : (e2eTargetGameCodecSat S ℓ Pt w).R = (e2eTargetGameCodec S ℓ Pt).R := rfl
@[simp] theorem e2eTargetGameCodecSat_rdec : (e2eTargetGameCodecSat S ℓ Pt w).rdec = (e2eTargetGameCodec S ℓ Pt).rdec := rfl
@[simp] theorem e2eTargetGameCodecSat_codecCost : (e2eTargetGameCodecSat S ℓ Pt w).codecCost = (e2eTargetGameCodec S ℓ Pt).codecCost := rfl
@[simp] theorem e2eTargetGameCodecSat_qenc_inl (q : (SignalPqxdh.keyIndSpec S + bhDrCtlSpec S).Domain) :
    (Sat S ℓ Pt w).qenc (.inl q) = (e2eTargetGameCodec S ℓ Pt).qenc (.inl q) := rfl
@[simp] theorem e2eTargetGameCodecSat_qenc_inr (i : ℕ)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    (Sat S ℓ Pt w).qenc (.inr ⟨i, sq⟩) =
      Sum.inr (min i (2 ^ (w - 2)), smQenc (ℓ := ℓ) (Pt := Pt) sq) := rfl
end SatCodecSimp

section WithCodecSatSec
variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} {ι : Type}
  {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}

@[expose, reducible] def withCodecSat {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} (w : ℕ)
    (R : CostedReduction O I (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt) rIn aIn aOut out) :
    CostedReduction O I (BhG S ℓ) (Sat S ℓ Pt w) rIn aIn aOut out where
  σ := R.σ; init := R.init; handle := R.handle; finish := R.finish

@[expose, reducible] def withCodec2Sat {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)} (w : ℕ)
    (R : TwoStageCostedReduction O I (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt) rIn aIn aOut ch rIn2 out) :
    TwoStageCostedReduction O I (BhG S ℓ) (Sat S ℓ Pt w) rIn aIn aOut ch rIn2 out where
  σ := R.σ; π := R.π; init := R.init; handlePre := R.handlePre
  chDone := R.chDone; resume := R.resume; handlePost := R.handlePost; finish := R.finish

@[simp] theorem withCodecSat_totalCost {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} (w : ℕ)
    (R : CostedReduction O I (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt) rIn aIn aOut out) (q : ℕ) :
    (withCodecSat w R).totalCost q = R.totalCost q := rfl
@[simp] theorem withCodecSat_size {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} (w : ℕ)
    (R : CostedReduction O I (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt) rIn aIn aOut out) :
    (withCodecSat w R).size = R.size := rfl
@[simp] theorem withCodec2Sat_totalCost {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)} (w : ℕ)
    (R : TwoStageCostedReduction O I (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt) rIn aIn aOut ch rIn2 out) (q : ℕ) :
    (withCodec2Sat w R).totalCost q = R.totalCost q := rfl
@[simp] theorem withCodec2Sat_size {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)} (w : ℕ)
    (R : TwoStageCostedReduction O I (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt) rIn aIn aOut ch rIn2 out) :
    (withCodec2Sat w R).size = R.size := rfl

end WithCodecSatSec

/-! ## 2. Boundary Input Layouts & Native `BhG S ℓ` Query Deserializer -/

section AtomicLaySec
variable {ℓ : ℕ} {Pt : Type}

@[expose] def unitLayA : Lay (S := atomicSig ℓ Pt) .unit := .unit
@[expose] def boolLayA : Lay (S := atomicSig ℓ Pt) .bool := .bool
@[expose] def boolPairLayA : Lay (S := atomicSig ℓ Pt) (.prod .bool .bool) := .prod .bool .bool

@[simp] theorem unitLayA_noList : NoListLay (unitLayA (ℓ := ℓ) (Pt := Pt)) = true := rfl
@[simp] theorem boolLayA_noList : NoListLay (boolLayA (ℓ := ℓ) (Pt := Pt)) = true := rfl
@[simp] theorem boolPairLayA_noList : NoListLay (boolPairLayA (ℓ := ℓ) (Pt := Pt)) = true := rfl
@[simp] theorem unitLayA_layMaxK : layMaxK (unitLayA (ℓ := ℓ) (Pt := Pt)) = 0 := rfl
@[simp] theorem boolLayA_layMaxK : layMaxK (boolLayA (ℓ := ℓ) (Pt := Pt)) = 1 := rfl
@[simp] theorem boolPairLayA_layMaxK : layMaxK (boolPairLayA (ℓ := ℓ) (Pt := Pt)) = 1 := rfl
@[simp] theorem unitLayA_phaseDesLen : layPhaseDesLen (unitLayA (ℓ := ℓ) (Pt := Pt)) = 14 := rfl
@[simp] theorem boolLayA_phaseDesLen : layPhaseDesLen (boolLayA (ℓ := ℓ) (Pt := Pt)) = 30 := rfl
@[simp] theorem boolPairLayA_phaseDesLen : layPhaseDesLen (boolPairLayA (ℓ := ℓ) (Pt := Pt)) = 56 := rfl

@[expose] def bundleLayA : Lay (S := atomicSig ℓ Pt) (bundleT (ℓ := ℓ) (Pt := Pt)) :=
  let pb (k : ℕ+) := pbLay (ℓ := ℓ) (Pt := Pt) k; let pu := pu32LayGen (ℓ := ℓ) (Pt := Pt)
  .prod (pb 32) (.prod pu (.prod (pb 32) (.prod (pb 64)
    (.prod (.opt (.prod pu (pb 32))) (.prod pu (.prod (pb 1568) (pb 64)))))))

@[expose] def hdrLayA : Lay (S := atomicSig ℓ Pt) (hdrT (ℓ := ℓ) (Pt := Pt)) :=
  let pb (k : ℕ+) := pbLay (ℓ := ℓ) (Pt := Pt) k; let pu := pu32LayGen (ℓ := ℓ) (Pt := Pt)
  .prod (pb 32) (.prod (pb 32) (.prod pu (.prod (.opt pu) (.prod pu (pb 1568)))))

@[expose] def sidLayA (S : Setup) : Lay (S := atomicSig ℓ Pt) (sidT (ℓ := ℓ) (Pt := Pt) S) :=
  let fl (m : ℕ) := finLayGen (ℓ := ℓ) (Pt := Pt) m
  .tag (.cons (.prod (fl S.N_id) (fl S.N_send_opk)) (.cons (.prod (fl S.N_id) (fl S.N_send_no_opk))
    (.cons (.prod (fl S.N_id) (.prod (fl S.N_recv) (fl S.N_opk)))
      (.one (.prod (fl S.N_id) (.prod (fl S.N_recv) (fl S.N_no_opk)))))))

@[expose] def keyIndQLayA (S : Setup) : Lay (S := atomicSig ℓ Pt) (keyIndQT (ℓ := ℓ) (Pt := Pt) S) :=
  let fl (m : ℕ) := finLayGen (ℓ := ℓ) (Pt := Pt) m; let pb (k : ℕ+) := pbLay (ℓ := ℓ) (Pt := Pt) k
  .tag (.cons (fl S.N_id) (.cons (fl S.N_id) (.cons (.prod (fl S.N_id) (fl S.N_recv))
    (.cons (.prod (fl S.N_id) (.prod (fl S.N_recv) (fl S.N_opk)))
    (.cons (.prod (fl S.N_id) (.prod (fl S.N_send_opk) bundleLayA))
    (.cons (.prod (fl S.N_id) (.prod (fl S.N_send_no_opk) bundleLayA))
    (.cons (.prod (fl S.N_id) (.prod (fl S.N_recv) (.prod (fl S.N_opk) hdrLayA)))
    (.cons (.prod (fl S.N_id) (.prod (fl S.N_recv) (.prod (fl S.N_no_opk) hdrLayA)))
    (.cons (sidLayA S) (.cons (pb 192) (.cons unitLayA (.cons (sidLayA S) (.cons (pb 32)
      (.one (.prod (fl S.N_id) (fl S.N_recv))))))))))))))))

@[expose] def kiOrCtlLayA (S : Setup) :
    Lay (S := atomicSig ℓ Pt) (.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S)) :=
  .sum (keyIndQLayA S) (sidLayA S)

theorem kiOrCtlLayA_noList (S : Setup) : NoListLay (kiOrCtlLayA (ℓ := ℓ) (Pt := Pt) S) = true := by
  simp only [kiOrCtlLayA, keyIndQLayA, sidLayA, bundleLayA, hdrLayA, pbLay, finLayGen, pu32LayGen, unitLayA, NoListLay, NoListTag, Bool.and_self]
theorem kiOrCtlLayA_noNatList (S : Setup) : NoNatListLay (kiOrCtlLayA (ℓ := ℓ) (Pt := Pt) S) = true := by
  simp only [kiOrCtlLayA, keyIndQLayA, sidLayA, bundleLayA, hdrLayA, pbLay, finLayGen, pu32LayGen, unitLayA, NoNatListLay, NoNatListTag, Bool.and_self]
private theorem kiOrCtlLayA_laySlope (S : Setup) : laySlope (kiOrCtlLayA (ℓ := ℓ) (Pt := Pt) S) = 65 := by
  dsimp only [kiOrCtlLayA, keyIndQLayA, sidLayA, bundleLayA, hdrLayA, pbLay, finLayGen, pu32LayGen, unitLayA]; simp only [laySlope, tagSlope]; rfl
theorem kiOrCtlLayA_layConst (S : Setup) : layConst (kiOrCtlLayA (ℓ := ℓ) (Pt := Pt) S) = 2061 := by
  dsimp only [kiOrCtlLayA, keyIndQLayA, sidLayA, bundleLayA, hdrLayA, pbLay, finLayGen, pu32LayGen, unitLayA]; simp only [layConst, tagConst, Frame.size]; rfl
private theorem kiOrCtlLayA_layMaxK (S : Setup) : layMaxK (kiOrCtlLayA (ℓ := ℓ) (Pt := Pt) S) = 32 := by
  dsimp only [kiOrCtlLayA, keyIndQLayA, sidLayA, bundleLayA, hdrLayA, pbLay, finLayGen, pu32LayGen, unitLayA]; simp only [layMaxK, tagMaxK, frameMaxK]; rfl
theorem kiOrCtlLayA_desLenN (S : Setup) : layDesLenN (kiOrCtlLayA (ℓ := ℓ) (Pt := Pt) S) = 8206 := by
  have hs : layDesLenN (sidLayA (ℓ := ℓ) (Pt := Pt) S) = 1176 := by simp only [sidLayA, finLayGen, layDesLenN, tagDesLenN, cpFrameLen]
  have hb : layDesLenN (bundleLayA (ℓ := ℓ) (Pt := Pt)) = 659 := by simp only [bundleLayA, pbLay, pu32LayGen, layDesLenN, cpFrameLen]
  have hh : layDesLenN (hdrLayA (ℓ := ℓ) (Pt := Pt)) = 401 := by simp only [hdrLayA, pbLay, pu32LayGen, layDesLenN, cpFrameLen]
  simp only [kiOrCtlLayA, keyIndQLayA, hs, hb, hh, pbLay, finLayGen, unitLayA, layDesLenN, tagDesLenN, cpFrameLen]

section AtomicLayCodec
variable [BitCodec Pt]

theorem unitLayA_layEnc (v : Unit) : layEnc (aEnc ℓ Pt) (unitLayA (ℓ := ℓ) (Pt := Pt)) v = bEnc v := by simp only [unitLayA, layEnc]; rfl
theorem boolLayA_layEnc (b : Bool) : layEnc (aEnc ℓ Pt) (boolLayA (ℓ := ℓ) (Pt := Pt)) b = bEnc b := by simp only [boolLayA, layEnc]; cases b <;> rfl
theorem boolPairLayA_layEnc (b y : Bool) : layEnc (aEnc ℓ Pt) (boolPairLayA (ℓ := ℓ) (Pt := Pt)) (b, y) = bEnc b ++ bEnc y := by
  simp only [boolPairLayA, layEnc]; cases b <;> cases y <;> rfl
theorem unitLayA_layOK (v : Unit) : LayOK (aEnc ℓ Pt) (unitLayA (ℓ := ℓ) (Pt := Pt)) v := by simp only [unitLayA, LayOK]
theorem boolLayA_layOK (b : Bool) : LayOK (aEnc ℓ Pt) (boolLayA (ℓ := ℓ) (Pt := Pt)) b := by simp only [boolLayA, LayOK]
theorem boolPairLayA_layOK (p : Bool × Bool) : LayOK (aEnc ℓ Pt) (boolPairLayA (ℓ := ℓ) (Pt := Pt)) p := by simp only [boolPairLayA, LayOK, and_self]

private theorem pbA_layOK (k : ℕ+) (x : (PB (ℓ := ℓ) (Pt := Pt) k).denote) : LayOK (aEnc ℓ Pt) (pbLay (ℓ := ℓ) (Pt := Pt) k) x := by
  simp only [pbLay, LayOK]; exact list_frameOK (α := UInt8) 8 uint8_encode_length x
private theorem pbA_layEnc (k : ℕ+) (x : (PB (ℓ := ℓ) (Pt := Pt) k).denote) : layEnc (aEnc ℓ Pt) (pbLay (ℓ := ℓ) (Pt := Pt) k) x = bEnc x := by
  simp only [pbLay, layEnc]; rfl
private theorem pu32A_layOK (x : UInt32) : LayOK (aEnc ℓ Pt) (pu32LayGen (ℓ := ℓ) (Pt := Pt)) x := by
  simp only [pu32LayGen, LayOK]; exact encode_bitVec_length x.toBitVec
private theorem pu32A_layEnc (x : UInt32) : layEnc (aEnc ℓ Pt) (pu32LayGen (ℓ := ℓ) (Pt := Pt)) x = @BitCodec.encode UInt32 instBitCodecUInt32 x := by
  simp only [pu32LayGen, layEnc]; rfl
private theorem finA_layOK (m : ℕ) (i : Fin m) : LayOK (aEnc ℓ Pt) (finLayGen (ℓ := ℓ) (Pt := Pt) m) i := by
  simp only [finLayGen, LayOK]; exact nat_encode_frameOK i.val
private theorem finA_layEnc (m : ℕ) (i : Fin m) : layEnc (aEnc ℓ Pt) (finLayGen (ℓ := ℓ) (Pt := Pt) m) i = bEnc i := by
  simp only [finLayGen, layEnc]; rfl

private theorem layOK_opt_allA {S₀ : Sig} {enc : EncFn S₀} {t : Ty S₀}
    (L : Lay t) (h : ∀ x : t.denote, LayOK enc L x) : ∀ v : (Ty.opt t).denote, LayOK enc (.opt L) v
  | none => by simp only [LayOK]
  | some a => by simp only [LayOK]; exact h a

private theorem bundleLayA_layOK (v : (bundleT (ℓ := ℓ) (Pt := Pt)).denote) : LayOK (aEnc ℓ Pt) bundleLayA v := by
  simp only [bundleLayA, LayOK]
  exact ⟨pbA_layOK 32 _, pu32A_layOK _, pbA_layOK 32 _, pbA_layOK 64 _,
    layOK_opt_allA _ (fun p => by simp only [LayOK]; exact ⟨pu32A_layOK p.1, pbA_layOK 32 p.2⟩) _,
    pu32A_layOK _, pbA_layOK 1568 _, pbA_layOK 64 _⟩
private theorem bundleLayA_layEnc (b : PreKeyBundleInput) : layEnc (aEnc ℓ Pt) bundleLayA (bundleV (ℓ := ℓ) (Pt := Pt) b) = bEnc b := by
  rcases b with ⟨_, _, _, _, _, _, _, _⟩; delta instBitCodecPreKeyBundleInput
  simp only [bundleLayA, bundleV, layEnc, pu32A_layEnc, pbA_layEnc, List.append_assoc]
  rw [Native.PqLay.layEnc_opt_codec (aEnc ℓ Pt) (.prod pu32LayGen (pbLay 32)) inferInstance (fun _ => by simp only [layEnc, pu32A_layEnc, pbA_layEnc]; rfl)]
private theorem hdrLayA_layOK (v : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) : LayOK (aEnc ℓ Pt) hdrLayA v := by
  simp only [hdrLayA, LayOK]
  exact ⟨pbA_layOK 32 _, pbA_layOK 32 _, pu32A_layOK _, layOK_opt_allA _ pu32A_layOK _, pu32A_layOK _, pbA_layOK 1568 _⟩
private theorem hdrLayA_layEnc (h : HandshakeHdr) : layEnc (aEnc ℓ Pt) hdrLayA (hdrV (ℓ := ℓ) (Pt := Pt) h) = bEnc h := by
  rcases h with ⟨_, _, _, _, _, _⟩; delta instBitCodecHandshakeHdr
  simp only [hdrLayA, hdrV, layEnc, pu32A_layEnc, pbA_layEnc, List.append_assoc]
  rw [Native.PqLay.layEnc_opt_codec (aEnc ℓ Pt) pu32LayGen inferInstance pu32A_layEnc]

theorem sidLayA_layOK (S : Setup) (v : (sidT (ℓ := ℓ) (Pt := Pt) S).denote) : LayOK (aEnc ℓ Pt) (sidLayA S) v := by
  simp only [sidLayA, LayOK]
  rcases v with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> (
    repeat rw [TagOK]
    simp only [LayOK]
    first | exact ⟨finA_layOK _ _, finA_layOK _ _⟩ | exact ⟨finA_layOK _ _, finA_layOK _ _, finA_layOK _ _⟩)
theorem sidLayA_layEnc (S : Setup) (sid : SessionId S) : layEnc (aEnc ℓ Pt) (sidLayA S) (sidV (ℓ := ℓ) (Pt := Pt) sid) = bEnc sid := by
  cases sid <;> (
    delta instBitCodecSessionId; dsimp only [sidLayA, sidV]; rw [layEnc_tag]
    repeat first | rw [tagPay_inr] | rw [tagPay_inl] | rw [tagPay_one]
    simp only [TagLay.idx, layEnc, finA_layEnc, List.append_assoc])
theorem keyIndQLayA_layOK (S : Setup) (kq : KeyIndQuery S) : LayOK (aEnc ℓ Pt) (keyIndQLayA S) (keyIndQenc (ℓ := ℓ) (Pt := Pt) kq) := by
  simp only [keyIndQLayA, LayOK]
  cases kq <;> (
    dsimp only [keyIndQenc]; repeat rw [TagOK]
    simp only [LayOK, finA_layOK, bundleLayA_layOK, hdrLayA_layOK, sidLayA_layOK, pbA_layOK, unitLayA_layOK, and_self])
theorem keyIndQLayA_layEnc (S : Setup) (kq : KeyIndQuery S) : layEnc (aEnc ℓ Pt) (keyIndQLayA S) (keyIndQenc (ℓ := ℓ) (Pt := Pt) kq) = bEnc kq := by
  have heu : bEnc () = [] := rfl
  cases kq <;> (
    delta instBitCodecKeyIndQuery; dsimp only [keyIndQenc, keyIndQLayA]; rw [layEnc_tag]
    repeat first | rw [tagPay_inr] | rw [tagPay_inl] | rw [tagPay_one]
    simp only [TagLay.idx, layEnc, finA_layEnc, bundleLayA_layEnc, hdrLayA_layEnc,
      sidLayA_layEnc, pbA_layEnc, unitLayA_layEnc, heu, List.append_nil, List.append_assoc])

end AtomicLayCodec
end AtomicLaySec

theorem kiOrCtlLayA_layW {ℓ w : ℕ} {Pt : Type} (S : Setup) (hw4 : 4 ≤ w) :
    LayW w (kiOrCtlLayA (ℓ := ℓ) (Pt := Pt) S) := by
  have h13 : 13 < 2 ^ w := lt_of_lt_of_le (nlt : 13 < 2 ^ 4) (Nat.pow_le_pow_right nle hw4)
  have h3 : 3 < 2 ^ w := by pm_omega
  dsimp only [kiOrCtlLayA, keyIndQLayA, sidLayA, bundleLayA, hdrLayA, pbLay, finLayGen, pu32LayGen, unitLayA]
  simp only [LayW, TagW, Native.DesTag.TagLay.depth, h13, h3, and_self]

/-! ### 2.3 Shift-Clamped `.nat`, `wrapInlCap` / `wrapInrCap` / `branchBitCap`, and `bhQueryDesCode` -/

@[expose] def clampShiftRegCode (k : ℕ) : RIs :=
  [.const rD k, .bin .shiftLeft rD rONE rD, .bin .sub rX rD rN, .bin .sub rN rD rX]

private theorem clampShiftRegCode_safe {w k : ℕ} (hk : k < w) (c : RCfg)
    (h1 : c.data.regs rONE = 1) : SafeAll w (clampShiftRegCode k) c := by
  have hshl : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hf2k : Fits w (2 ^ k) := Nat.pow_lt_pow_right nlt hk
  have hfk : Fits w k := lt_trans hk Nat.lt_two_pow_self
  have hfs1 : Fits w (2 ^ k - c.data.regs rN) := fits_mono hf2k (Nat.sub_le _ _)
  have hfs2 : Fits w (2 ^ k - (2 ^ k - c.data.regs rN)) := fits_mono hf2k (Nat.sub_le _ _)
  ram_fast [clampShiftRegCode, h1, hshl, hfk, hf2k, hfs1, hfs2]

private theorem clampShiftRegCode_facts (k : ℕ) (c : RCfg) (h1 : c.data.regs rONE = 1) :
    (execs (clampShiftRegCode k) c).data.regs rN = min (c.data.regs rN) (2 ^ k) ∧
    (execs (clampShiftRegCode k) c).data.mem = c.data.mem ∧
    (∀ i, i ≠ rD → i ≠ rX → i ≠ rN → (execs (clampShiftRegCode k) c).data.regs i = c.data.regs i) := by
  have hshl : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  refine ⟨?_, rfl, fun i h1 h2 h3 =>
    Compile.RamSymExec.SymExec.execs_onlyWrites [rD, rX, rN] (clampShiftRegCode k) c rfl i
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h1, h2, h3⟩)⟩
  have hmin : 2 ^ k - (2 ^ k - c.data.regs rN) = min (c.data.regs rN) (2 ^ k) := by
    generalize 2 ^ k = m; rw [Nat.min_def]; split_ifs <;> pm_omega
  ram_fast [clampShiftRegCode, h1, hshl, hmin]

@[expose] def DesNode.ofNDesI {S₀ : Sig} {w : ℕ} {enc : EncFn S₀}
    {t : Ty S₀} {L : Lay t} (D : NDesI w enc L) : DesNode w t :=
  ⟨D.code, D.len, D.code_length, D.qfree, D.alloc, D.time⟩

@[expose] def desProdNode {S₀ : Sig} {w : ℕ} {t u : Ty S₀}
    (A : DesNode w t) (B : DesNode w u) : DesNode w (.prod t u) where
  code o := desProdP1 ++ (A.code (o + 6) ++ (desProdP2 ++ (B.code (o + 6 + A.len + 1) ++ desRestoreR)))
  len := 6 + (A.len + (1 + (B.len + 2)))
  code_length o := by simp only [desProdP1, desProdP2, desRestoreR, List.length_append, List.length_cons, List.length_nil, A.code_length, B.code_length]
  qfree o := (qfree_lit rfl).append ((A.qfree _).append ((qfree_lit rfl).append ((B.qfree _).append (qfree_lit rfl))))
  alloc v := 3 + A.alloc v.1 + B.alloc v.2
  time v := 6 + (A.time v.1 + (1 + (B.time v.2 + 2)))

@[expose] def ndesNatShift {S₀ : Sig} (w k : ℕ) : DesNode (S₀ := S₀) w .nat where
  code o := (rdNat o ++ clampShiftRegCode k) ++ ([RAMInstr.store rR rN] : RIs)
  len := 53
  code_length o := by simp only [List.length_append, List.length_cons, List.length_nil, rdNat_length, clampShiftRegCode]
  qfree o := ((qfree_rdNat o).append (qfree_lit rfl)).append (qfree_lit rfl)
  alloc _ := 0
  time v := rdNatT v + 5

@[expose] def wrapInlCap {S₀ : Sig} {w : ℕ} {t : Ty S₀} (u : Ty S₀) (A : DesNode w t) : DesNode w (.sum t u) where
  code o := desSumArmP rZ ++ (A.code (o + 7) ++ desRestoreR)
  len := 7 + (A.len + 2)
  code_length o := by simp only [desSumArmP, desRestoreR, List.length_append, List.length_cons, List.length_nil, A.code_length]
  qfree o := (qfree_lit rfl).append ((A.qfree _).append (qfree_lit rfl))
  alloc | .inl a => 3 + A.alloc a | .inr _ => 3
  time | .inl a => 7 + (A.time a + 2) | .inr _ => 9

@[expose] def wrapInrCap {S₀ : Sig} {w : ℕ} (t : Ty S₀) {u : Ty S₀} (B : DesNode w u) : DesNode w (.sum t u) where
  code o := desSumArmP rONE ++ (B.code (o + 7) ++ desRestoreR)
  len := 7 + (B.len + 2)
  code_length o := by simp only [desSumArmP, desRestoreR, List.length_append, List.length_cons, List.length_nil, B.code_length]
  qfree o := (qfree_lit rfl).append ((B.qfree _).append (qfree_lit rfl))
  alloc | .inl _ => 3 | .inr b => 3 + B.alloc b
  time | .inl _ => 9 | .inr b => 7 + (B.time b + 2)

@[expose] def branchBitCap {S₀ : Sig} {w : ℕ} {t : Ty S₀} (onFalse onTrue : DesNode w t) : DesNode w t where
  code o := rdFix 1 o ++ iteC (.eq rN rZ) (o + 16) (fun o' => onTrue.code o') (fun o' => onFalse.code o')
  len := 16 + (onTrue.len + 2 + onFalse.len)
  code_length o := by simp only [iteC, List.length_append, List.length_cons, rdFix_length, onTrue.code_length, onFalse.code_length]; pm_omega
  qfree o := (qfree_rdFix 1 o).append (qfree_iteC _ _ _ _ (fun _ => onTrue.qfree _) (fun _ => onFalse.qfree _))
  alloc v := max (onFalse.alloc v) (onTrue.alloc v)
  time v := (16 * 1 + 8) + (max (onFalse.time v) (onTrue.time v) + 2)

section DesNodeBTSec
variable {S₀ : Sig} {w : ℕ} {enc : EncFn S₀}
  {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)]

private def DesNodeBT {M : RAMMacros} {t : Ty S₀} (D : DesNode w t)
    (p : RProg) (o n t0 : ℕ) (bs : List Bool) (v : t.denote) : Prop :=
  BlockAt p o (D.code o) →
    ∃ g, DetBT (spec := spec) w M p o D.len (NDesPre w bs n) g
      (NDesPost w enc t v bs n) t0 (fun c => c.data.regs regHp + n)

private theorem ndesNatShift_bt {k : ℕ} (hk : k < w) (M : RAMMacros) (p : RProg) (o v : ℕ) :
    DesNodeBT (spec := spec) (M := M) (enc := enc) (ndesNatShift (S₀ := S₀) w k) p o 0
      (rdNatT v + 5) (bEnc v) (min v (2 ^ k)) := by
  intro hc; simp only [ndesNatShift] at hc ⊢
  have hb52 : (rdNat o ++ clampShiftRegCode k).length = 52 := by simp only [List.length_append, rdNat_length, clampShiftRegCode, List.length_cons, List.length_nil]
  obtain ⟨hbR, hbC⟩ := blockAt_app (blockAt_app hc hb52).1 (rdNat_length o)
  obtain ⟨gR, hgR⟩ := Compile.CodecSchema.Leaves.rdNat_detBT (spec := spec) (w := w) (M := M) (p := p) v o hbR
  have hRBT := hgR.mono (Pre' := NDesPre w (bEnc v) 0) (B' := fun c => c.data.regs regHp + 0)
    (fun _ h => rdPre_of h) (fun _ _ _ h => h) (fun _ _ h => by have := h.sR; have := h.Rhp; pm_omega) le_rfl
  have hC := detBT_straight (spec := spec) (w := w) (M := M) (p := p) (clampShiftRegCode k) (o + 48)
    (Pre := fun c => c.data.regs rONE = 1) (B := fun c => c.data.regs regHp + 0) hbC
    (fun c h1 => clampShiftRegCode_safe hk c h1) (fun _ _ => ⟨trivial, trivial, trivial, trivial, trivial⟩)
  have hf2k : Fits w (2 ^ k) := Nat.pow_lt_pow_right nlt hk
  have hRC := ((detBT_seq hRBT hC (fun _ _ hp hq => (hq.2.2.2 rONE fne fne fne fne fne fne).trans hp.one)
    (fun _ _ _ => le_rfl) (fun _ _ _ hq => by rw [hq.2.2.2 regHp fne fne fne fne fne fne])).mono
    (Q' := Native.DesI.LeafQ w enc .nat (min v (2 ^ k)) (bEnc v) 0 rN) (t' := rdNatT v + 4)
    (fun _ h => h) (fun c _ hp ⟨⟨hN, hSB, hM, hRg⟩, _⟩ => by
      obtain ⟨hNc, hMc, hRgc⟩ := clampShiftRegCode_facts k (gR c) ((hRg rONE fne fne fne fne fne fne).trans hp.one)
      exact leafQ_of_rd (w := w) (enc := enc) (t := .nat) (min v (2 ^ k)) _ _
        (fun _ _ _ => ⟨rfl, fits_mono hf2k (Nat.min_le_right v (2 ^ k))⟩) c _
        ⟨by rw [hNc, hN, Nat.min_assoc, Nat.min_eq_right (Nat.le_sub_one_of_lt hf2k)],
         by rw [hRgc rSB fne fne fne, hSB], by rw [hMc, hM],
         fun i d1 d2 d3 d4 d5 d6 => by rw [hRgc i d4 d1 d5, hRg i d1 d2 d3 d4 d5 d6]⟩)
    (fun _ _ _ => le_rfl) le_rfl).len_eq (rfl : 48 + (clampShiftRegCode k).length = 52)
  obtain ⟨g, hg⟩ := leaf_ok (spec := spec) (enc := enc) (t := .nat) (min v (2 ^ k)) _ 0 (rdNatT v + 4) 52 rN _ hb52 o _ hRC.toDetB hc
  exact ⟨g, DetBT.of_detB_blockTouched hg (leaf_blockTouched (t := .nat) (min v (2 ^ k)) _ 0 (rdNatT v + 4) 52 rN _ hb52 o hRC hc)⟩

private theorem wrapSumArm_bt {t t' : Ty S₀} (rTag : Fin numRegs) (hrTag : rTag = rZ ∨ rTag = rONE) (A : DesNode w t)
    (M : RAMMacros) (p : RProg) (o nA tA : ℕ) (bs : List Bool) (a : t.denote) (v' : t'.denote)
    (hrep : ∀ c0 mem hb', NDesPre w bs (3 + nA) c0 → mem (c0.data.regs regHp) = c0.data.regs rTag →
      Repr w enc (c0.data.regs regHp + 3) (c0.data.regs regHp + (3 + nA)) mem t a (mem (c0.data.regs regHp + 1)) →
      hb' ≤ c0.data.regs regHp → Repr w enc hb' (c0.data.regs regHp + (3 + nA)) mem t' v' (c0.data.regs regHp))
    (hc : BlockAt p o (desSumArmP rTag ++ (A.code (o + 7) ++ desRestoreR)))
    (hA : DesNodeBT (spec := spec) (M := M) (enc := enc) A p (o + 7) nA tA bs a) :
    ∃ g, DetBT (spec := spec) w M p o (7 + (A.len + 2)) (NDesPre w bs (3 + nA)) g
      (NDesPost w enc t' v' bs (3 + nA)) (7 + (tA + 2)) (fun c => c.data.regs regHp + (3 + nA)) := by
  obtain ⟨hPb, hrest⟩ := blockAt_app hc (by rfl : (desSumArmP rTag).length = 7)
  obtain ⟨hAc, hRb⟩ := blockAt_app hrest (A.code_length _); obtain ⟨gA, hgA⟩ := hA hAc
  refine detBT_point _ _ _ (fun c0 _ hpre => ?_)
  have hRhp := hpre.Rhp; have hfitH := hpre.fitH; have h1 := hpre.one
  obtain ⟨mP, rPR, rPHp, rPo⟩ := desSumArmP_facts rTag hrTag c0 h1
  have hsafeP : SafeAll w (desSumArmP rTag) c0 := by
    have hf1 := fits_mono hfitH (show c0.data.regs regHp + 1 ≤ _ by pm_omega)
    have hf2 := fits_mono hfitH (show c0.data.regs regHp + 1 + 1 ≤ _ by pm_omega)
    have hf3 := fits_mono hfitH (show c0.data.regs regHp + 1 + 1 + 1 ≤ _ by pm_omega)
    rcases hrTag with rfl | rfl <;> ram_h [h1, hf1, hf2, hf3] [desSumArmP, h1, hf1, hf2, hf3]
  have htchP : InstrsTouchedBelow (c0.data.regs regHp + (1 + 2 + nA)) (desSumArmP rTag) c0 := by
    rcases hrTag with rfl | rfl <;> (ram_h [h1, hRhp] [desSumArmP, h1]; pm_omega)
  have hmemP : ∀ x, x ≠ c0.data.regs rR → (x < c0.data.regs regHp ∨ c0.data.regs regHp + (1 + 2) ≤ x) →
      (execs (desSumArmP rTag) c0).data.mem x = c0.data.mem x := fun x hx hout => by
    rw [mP, Function.update_of_ne (by rcases hout with h' | h' <;> pm_omega),
      Function.update_of_ne (by rcases hout with h' | h' <;> pm_omega), Function.update_of_ne hx]
  have hrSB : (execs (desSumArmP rTag) c0).data.regs rSB = c0.data.regs rSB + ([] : List Bool).length := rPo rSB fne fne fne fne
  have hro : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp → (execs (desSumArmP rTag) c0).data.regs i = c0.data.regs i :=
    fun i hi hR' hh => rPo i hR' (nscr_ne hi).2.1 (nscr_ne hi).2.2.2.2.1 hh
  obtain ⟨gE, hE⟩ := arm_coreQ (spec := spec) (M := M) (p := p) (enc := enc) a v' [] bs nA A.len tA gA
    (desSumArmP rTag) 7 1 o c0 c0 (Q := fun _ => True) rfl hPb
    (hgA.toDetB.mono' (fun _ h => h.1) (fun _ _ _ h => h) le_rfl) hRb hpre hsafeP (by rw [rPR]) (by rw [rPHp])
    hrSB hro (by rw [mP, Function.update_of_ne (by pm_omega), Function.update_of_ne (by pm_omega), Function.update_self])
    (by rw [mP, Function.update_self]) hmemP (fun mem hlow hr hb' hle =>
      hrep c0 mem hb' hpre (by rw [hlow _ (by pm_omega) (by pm_omega), mP, Function.update_of_ne (by pm_omega), Function.update_self]) hr hle) trivial
  obtain ⟨_, hET⟩ := arm_coreQ_BT (spec := spec) (M := M) (p := p) (enc := enc) a [] bs nA A.len tA gA
    (desSumArmP rTag) 7 1 o c0 c0 (Q := fun _ => True) rfl hPb
    (hgA.mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ _ => le_rfl) le_rfl) hRb hpre hsafeP htchP
    (by rw [rPR]) (by rw [rPHp]) hrSB hro hmemP trivial
  exact ⟨gE, DetBT.of_detB_blockTouched
    (hE.mono' (fun _ h => h) (fun _ _ e hq _ => by subst e; exact hq rfl) le_rfl)
    (hET.toBlockTouched.mono (fun _ _ h => h) (fun _ _ e => by subst e; pm_omega))⟩

private theorem wrapInlCap_bt {t u : Ty S₀} (A : DesNode w t) (M : RAMMacros) (p : RProg)
    (o nA tA : ℕ) (bs : List Bool) (a : t.denote) (hA : DesNodeBT (spec := spec) (M := M) (enc := enc) A p (o + 7) nA tA bs a) :
    DesNodeBT (spec := spec) (M := M) (enc := enc) (wrapInlCap u A) p o (3 + nA) (7 + (tA + 2)) bs (.inl a) := fun hc =>
  wrapSumArm_bt (t' := .sum t u) rZ (Or.inl rfl) A M p o nA tA bs a (.inl a)
    (fun c0 _ _ hpre hm hr hle => ⟨by have := hpre.Rhp; pm_omega, hle, by pm_omega, hm.trans hpre.zero, Repr_lower_all (by pm_omega) t a _ hr⟩) hc hA

private theorem wrapInrCap_bt {t u : Ty S₀} (B : DesNode w u) (M : RAMMacros) (p : RProg)
    (o nB tB : ℕ) (bs : List Bool) (bv : u.denote) (hB : DesNodeBT (spec := spec) (M := M) (enc := enc) B p (o + 7) nB tB bs bv) :
    DesNodeBT (spec := spec) (M := M) (enc := enc) (wrapInrCap t B) p o (3 + nB) (7 + (tB + 2)) bs (.inr bv) := fun hc =>
  wrapSumArm_bt (t' := .sum t u) rONE (Or.inr rfl) B M p o nB tB bs bv (.inr bv)
    (fun c0 _ _ hpre hm hr hle => ⟨by have := hpre.Rhp; pm_omega, hle, by pm_omega, hm.trans hpre.one, Repr_lower_all (by pm_omega) u bv _ hr⟩) hc hB

private theorem branchBitCap_bt {t : Ty S₀} (onFalse onTrue : DesNode w t) (b : Bool)
    (M : RAMMacros) (p : RProg) (o nB tB : ℕ) (bs : List Bool) (v : t.denote)
    (hArm : if b then DesNodeBT (spec := spec) (M := M) (enc := enc) onTrue p (o + 16 + 1) nB tB bs v
            else DesNodeBT (spec := spec) (M := M) (enc := enc) onFalse p (o + 16 + onTrue.len + 2) nB tB bs v) :
    DesNodeBT (spec := spec) (M := M) (enc := enc) (branchBitCap onFalse onTrue) p o nB
      ((16 * 1 + 8) + (tB + 2)) (b :: bs) v := by
  intro hc; simp only [branchBitCap] at hc ⊢
  obtain ⟨hRd, hI⟩ := blockAt_app hc (rdFix_length 1 o)
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hI
  simp only [onTrue.code_length, onFalse.code_length] at hbr hj hT
  refine detBT_point _ _ _ (fun c0 hpc hpre => ?_)
  obtain ⟨g0, hD0, _, r1N, r1SB, m1, r1o⟩ := tag_read_BT (spec := spec) (M := M) (p := p) b bs nB o c0 hpc hpre hRd
  obtain ⟨c1, hc1⟩ : ∃ d, g0 c0 = d := ⟨_, rfl⟩; rw [hc1] at r1N r1SB m1 r1o
  have h1Z : c1.data.regs rZ = 0 := (r1o rZ nns).trans hpre.zero
  have hpreB : ∀ pc, NDesPre w bs nB (goto c1 pc) := fun pc =>
    ⟨hpre.wpos, (r1o rONE nns).trans hpre.one, h1Z, (r1o rWR nns).trans hpre.wr,
      by simp only [goto_data, m1, r1o rC nns, r1SB]; exact (Native.Bits.bitsAt_append (xs := [b]) (ys := bs)).mp hpre.bits |>.2,
      by simp only [goto_data, r1o rC nns, r1SB, r1o rR nns]; have := hpre.sR; simp only [List.length_cons] at this
         rw [show c0.data.regs rSB + 1 + bs.length = c0.data.regs rSB + (bs.length + 1) by pm_omega]; exact this,
      by simp only [goto_data, r1o rR nns, r1o regHp nns]; exact hpre.Rhp,
      by simp only [goto_data, r1o rC nns, r1SB]; exact fits_mono hpre.fitS (by simp only [List.length_cons]; pm_omega),
      by simp only [goto_data, r1o regHp nns]; exact fits_mono hpre.fitH (by simp only [List.length_cons]; pm_omega)⟩
  have hfin : ∀ {gI pcI}, DetBT (spec := spec) w M p (o + 16) (onTrue.len + 2 + onFalse.len) (· = c1) gI
      (fun c c' => NDesPost w enc t v bs nB (goto c pcI) c') (tB + 2) (fun _ => c0.data.regs regHp + nB) →
      ∃ g, DetBT (spec := spec) w M p o (16 + (onTrue.len + 2 + onFalse.len)) (· = c0) g
        (fun c c' => c = c0 → NDesPost w enc t v (b :: bs) nB c c') ((16 * 1 + 8) + (tB + 2))
        (fun _ => c0.data.regs regHp + nB) := fun hI2 =>
    ⟨_, (detBT_seq hD0 hI2 (fun _ _ e _ => e ▸ hc1) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)).mono
      (fun _ h => h) (fun c _ e ⟨_, hpB, sbB, repB, memB, regsB⟩ _ => by
        subst c; rw [hc1] at hpB sbB repB memB regsB ⊢
        simp only [goto_data, r1o regHp nns, r1SB, m1, r1o rR nns] at hpB sbB repB memB
        exact ⟨hpB, by simp only [List.length_cons]; pm_omega, repB, memB,
          fun i hi hh => by simpa only [goto_data] using (regsB i hi hh).trans (r1o i hi)⟩) (fun _ _ _ => le_rfl) le_rfl⟩
  have hle0 : ∀ c, c.pc = o + 16 → c = c1 → (goto c (if b then o + 16 + 1 else o + 16 + onTrue.len + 2)).data.regs regHp + nB ≤ c0.data.regs regHp + nB :=
    fun _ _ e => e ▸ by simp only [goto_data, r1o regHp nns]; exact le_rfl
  cases b
  · exact hfin (detBT_ite_true (.eq rN rZ) (Pre := (· = c1)) (B := fun _ => c0.data.regs regHp + nB) hbr hj (hArm hT).choose_spec
      (fun _ _ e => e ▸ by simp only [condHolds, r1N, h1Z, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq])
      (fun _ _ e => e ▸ hpreB _) hle0)
  · exact hfin (pcI := o + 16 + 1) ((detBT_ite_false (.eq rN rZ) (Pre := (· = c1)) (B := fun _ => c0.data.regs regHp + nB) hbr hj (hArm hE).choose_spec
      (fun _ _ e => e ▸ by simp only [condHolds, r1N, h1Z, ↓reduceIte, decide_eq_false_iff_not, Nat.one_ne_zero, not_false_eq_true])
      (fun _ _ e => e ▸ hpreB _) hle0).mono (Q' := fun c c' => NDesPost w enc t v bs nB (goto c (o + 16 + 1)) c')
      (fun _ h => h) (fun _ _ _ hq => by simpa only [NDesPost, goto_data] using hq) (fun _ _ _ => le_rfl) le_rfl)

end DesNodeBTSec

@[expose] def smTrPayLay (ℓ : ℕ) (Pt : Type) : Lay (S := atomicSig ℓ Pt) (.prod .bool (.prod PlainT (.opt BV512))) :=
  sLay ℓ Pt (.prod .bool (.prod PlainT (.opt BV512))) (adm_noTbl _ rfl)
@[expose] def smChPayLay (ℓ : ℕ) (Pt : Type) :
    Lay (S := atomicSig ℓ Pt) (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512)))) :=
  sLay ℓ Pt (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512)))) (adm_noTbl _ rfl)
@[expose] def smDlPayLay (ℓ : ℕ) (Pt : Type) : Lay (S := atomicSig ℓ Pt) (.prod .bool (B 32)) :=
  sLay ℓ Pt (.prod .bool (B 32)) (adm_noTbl _ rfl)

theorem smTrPayLay_layW {ℓ w : ℕ} {Pt : Type} : LayW w (smTrPayLay ℓ Pt) := ⟨trivial, trivial, trivial⟩
theorem smChPayLay_layW {ℓ w : ℕ} {Pt : Type} : LayW w (smChPayLay ℓ Pt) := ⟨trivial, trivial, trivial, trivial⟩
theorem smDlPayLay_layW {ℓ w : ℕ} {Pt : Type} : LayW w (smDlPayLay ℓ Pt) := ⟨trivial, trivial⟩

@[expose] def smQDes (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw : 0 < w) :
    DesNode (S₀ := atomicSig ℓ Pt) w (smQT (ℓ := ℓ) (Pt := Pt)) :=
  let tTr : Ty (atomicSig ℓ Pt) := .prod .bool (.prod PlainT (.opt BV512))
  let tCh : Ty (atomicSig ℓ Pt) := .prod .bool (.prod PlainT (.prod PlainT (.opt BV512)))
  let tDl : Ty (atomicSig ℓ Pt) := .prod .bool (B 32)
  let r3 : Ty (atomicSig ℓ Pt) := .sum tDl .bool
  let r2 : Ty (atomicSig ℓ Pt) := .sum tDl r3
  let r1 : Ty (atomicSig ℓ Pt) := .sum tCh r2
  let dTr := wrapInlCap r1 (.ofNDesI (ndes w (aEnc ℓ Pt) hw (smTrPayLay ℓ Pt) smTrPayLay_layW))
  let dCh := wrapInrCap tTr (wrapInlCap r2 (.ofNDesI (ndes w (aEnc ℓ Pt) hw (smChPayLay ℓ Pt) smChPayLay_layW)))
  let dDl := wrapInrCap tTr (wrapInrCap tCh (wrapInlCap r3 (.ofNDesI (ndes w (aEnc ℓ Pt) hw (smDlPayLay ℓ Pt) smDlPayLay_layW))))
  let dIj := wrapInrCap tTr (wrapInrCap tCh (wrapInrCap tDl (wrapInlCap .bool
    (.ofNDesI (ndes w (aEnc ℓ Pt) hw (smDlPayLay ℓ Pt) smDlPayLay_layW)))))
  let dCr := wrapInrCap tTr (wrapInrCap tCh (wrapInrCap tDl (wrapInrCap tDl
    (.ofNDesI (ndes w (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial)))))
  branchBitCap (branchBitCap (branchBitCap (branchBitCap dTr dCh) dDl) dIj) dCr

@[expose] def bhQueryNode (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w) :
    DesNode (S₀ := atomicSig ℓ Pt) w (Sat S ℓ Pt w).Q :=
  let hw : 0 < w := by pm_omega
  let tL := Ty.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S)
  let tR := Ty.prod .nat (smQT (ℓ := ℓ) (Pt := Pt))
  branchBitCap
    (wrapInlCap tR (.ofNDesI (ndes w (aEnc ℓ Pt) hw (kiOrCtlLayA S) (kiOrCtlLayA_layW S hw4))))
    (wrapInrCap tL (desProdNode (ndesNatShift w (w - 2)) (smQDes ℓ w Pt hw)))

@[expose] def bhQueryDesCode (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w) (o : ℕ) :
    RIs :=
  desPrologueN ++ (nwP w regC rZ ++ ((bhQueryNode S ℓ w Pt hw4).code (o + 4 + 8) ++ ([RAMInstr.load regX rR] : RIs)))

@[expose] def bhQueryDesLen : ℕ := 9034

private theorem smPay_len {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 0 < w) :
    (ndes w (aEnc ℓ Pt) hw (smTrPayLay ℓ Pt) smTrPayLay_layW).len = 127 ∧
    (ndes w (aEnc ℓ Pt) hw (smChPayLay ℓ Pt) smChPayLay_layW).len = 169 ∧
    (ndes w (aEnc ℓ Pt) hw (smDlPayLay ℓ Pt) smDlPayLay_layW).len = 103 ∧
    (ndes w (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial).len = 17 :=
  ⟨by rw [Native.DesSlope.ndes_len_eq_layDesLenN _ hw _ _ rfl]; rfl,
   by rw [Native.DesSlope.ndes_len_eq_layDesLenN _ hw _ _ rfl]; rfl,
   by rw [Native.DesSlope.ndes_len_eq_layDesLenN _ hw _ _ rfl]; rfl, rfl⟩

private theorem smQDes_len (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw : 0 < w) : (smQDes ℓ w Pt hw).len = 717 := by
  obtain ⟨h1, h2, h3, h4⟩ := smPay_len (ℓ := ℓ) (Pt := Pt) hw
  simp only [smQDes, branchBitCap, wrapInlCap, wrapInrCap, DesNode.ofNDesI, h1, h2, h3, h4]

private theorem bhQueryNode_len (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w) :
    (bhQueryNode S ℓ w Pt hw4).len = 9021 := by
  have hw0 : 0 < w := by pm_omega
  have hkiL : (ndes w (aEnc ℓ Pt) hw0 (kiOrCtlLayA (ℓ := ℓ) (Pt := Pt) S) (kiOrCtlLayA_layW S hw4)).len = 8206 := by
    rw [Native.DesSlope.ndes_len_eq_layDesLenN _ hw0 _ _ (kiOrCtlLayA_noList S), kiOrCtlLayA_desLenN]
  simp only [bhQueryNode, branchBitCap, wrapInlCap, wrapInrCap, desProdNode, ndesNatShift,
    DesNode.ofNDesI, hkiL, smQDes_len ℓ w Pt hw0]

theorem bhQueryDesCode_length (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w) (o : ℕ) :
    (bhQueryDesCode S ℓ w Pt hw4 o).length = bhQueryDesLen := by
  simp only [bhQueryDesCode, desPrologueN, nwP, List.length_append, List.length_cons, List.length_nil,
    (bhQueryNode S ℓ w Pt hw4).code_length, bhQueryNode_len, bhQueryDesLen]

/-! ### 2.4 `Phase.DesOK`, Linear `tD`, `QFree`, and `wideSum` for `bhQueryDesCode` -/

private theorem ndesPre_step {w n : ℕ} {bs : List Bool} {c0 c : RCfg}
    (hw : 0 < w) (h1 : c0.data.regs rONE = 1) (h0 : c0.data.regs rZ = 0) (hwr : c0.data.regs rWR = w)
    (hregs : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp → c.data.regs i = c0.data.regs i)
    (hbits : Native.Code.BitsAt w c.data.mem (c0.data.regs rC) (c.data.regs rSB) bs)
    (hsR : c0.data.regs rC + (c.data.regs rSB + bs.length) / w < c.data.regs rR)
    (hRhp : c.data.regs rR < c.data.regs regHp)
    (hfitS : Fits w (c0.data.regs rC + c.data.regs rSB + bs.length))
    (hfitH : Fits w (c.data.regs regHp + n + bs.length + 2)) : NDesPre w bs n c :=
  have rC' := hregs rC nns fne fne
  ⟨hw, (hregs rONE nns fne fne).trans h1, (hregs rZ nns fne fne).trans h0, (hregs rWR nns fne fne).trans hwr,
   rC'.symm ▸ hbits, rC'.symm ▸ hsR, hRhp, rC'.symm ▸ hfitS, hfitH⟩

private theorem detBT_seq_c {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w o l1 l2 t1 t2 B₀ : ℕ} {M : RAMMacros}
    {p : RProg} {Pre1 Pre2 : RCfg → Prop} {g1 g2 : RCfg → RCfg}
    {Q1 Q2 : RCfg → RCfg → Prop}
    (h1 : DetBT (spec := spec) w M p o l1 Pre1 g1 Q1 t1 (fun _ => B₀))
    (h2 : DetBT (spec := spec) w M p (o + l1) l2 Pre2 g2 Q2 t2 (fun _ => B₀))
    (hlink : ∀ c, c.pc = o → Pre1 c → Q1 c (g1 c) → Pre2 (g1 c)) :
    DetBT (spec := spec) w M p o (l1 + l2) Pre1 (fun c => g2 (g1 c))
      (fun c c' => Q1 c (g1 c) ∧ Q2 (g1 c) c') (t1 + t2) (fun _ => B₀) :=
  detBT_seq h1 h2 hlink (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)

private theorem desProdNode_bt {S₀ : Sig} {w : ℕ} {enc : EncFn S₀}
    {t u : Ty S₀} (A : DesNode w t) (B : DesNode w u)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RProg)
    (o n1 n2 t1 t2 : ℕ) (bs1 bs2 : List Bool) (v1 : t.denote) (v2 : u.denote)
    (hA : DesNodeBT (spec := spec) (M := M) (enc := enc) A p (o + 6) n1 t1 bs1 v1)
    (hB : DesNodeBT (spec := spec) (M := M) (enc := enc) B p (o + 6 + A.len + 1) n2 t2 bs2 v2) :
    DesNodeBT (spec := spec) (M := M) (enc := enc) (desProdNode A B) p o (3 + n1 + n2)
      (6 + (t1 + (1 + (t2 + 2)))) (bs1 ++ bs2) (v1, v2) := by
  intro hc; simp only [desProdNode] at hc ⊢
  obtain ⟨hP1, hrest⟩ := blockAt_app hc (by rfl : desProdP1.length = 6)
  obtain ⟨hAc, hrest⟩ := blockAt_app hrest (A.code_length _)
  obtain ⟨hP2, hrest⟩ := blockAt_app hrest (by rfl : desProdP2.length = 1)
  obtain ⟨hBc, hP3⟩ := blockAt_app hrest (B.code_length _)
  obtain ⟨gA, hAd⟩ := hA hAc; obtain ⟨gB, hBd⟩ := hB hBc
  obtain ⟨g, hDet⟩ := prod_core (spec := spec) v1 v2 bs1 bs2 n1 n2 A.len B.len t1 t2 o gA gB hAd.toDetB hBd.toDetB hP1 hP2 hP3
  have hT : ∃ gT, DetBT (spec := spec) w M p o (6 + (A.len + (1 + (B.len + 2))))
      (NDesPre w (bs1 ++ bs2) (3 + n1 + n2)) gT (fun _ _ => True)
      (6 + (t1 + (1 + (t2 + 2)))) (fun c => c.data.regs regHp + (3 + n1 + n2)) := by
    refine detBT_point _ _ _ (fun c0 hpc ⟨hw, h1, h0, hwr, hbits, hsR, hRhp, hfitS, hfitH⟩ => ?_)
    set B₀ := c0.data.regs regHp + (3 + n1 + n2); obtain ⟨hb1, hb2⟩ := Native.Bits.bitsAt_append.mp hbits
    simp only [List.length_append] at hsR hfitS hfitH
    have hdiv1 : (c0.data.regs rSB + bs1.length) / w ≤ (c0.data.regs rSB + (bs1.length + bs2.length)) / w := Nat.div_le_div_right (by pm_omega)
    obtain ⟨c1, hc1⟩ : ∃ d, execs desProdP1 c0 = d := ⟨_, rfl⟩
    obtain ⟨m1, r1R, r1Hp, r1o⟩ := Compile.MacroWord.DesComb.desProdP1_facts c0 h1
    rw [hc1] at m1 r1R r1Hp r1o
    have r1o' : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp → c1.data.regs i = c0.data.regs i := fun i hi hR hh => r1o i hR (nscr_ne hi).2.1 hh
    have r1SB : c1.data.regs rSB = c0.data.regs rSB := r1o rSB fne fne fne
    have hm1 : ∀ x, x ≠ c0.data.regs rR → x ≠ c0.data.regs regHp + 1 + 1 → c1.data.mem x = c0.data.mem x :=
      fun x hx1 hx2 => by rw [m1, Function.update_of_ne hx2, Function.update_of_ne hx1]
    have hpreA : NDesPre w bs1 n1 c1 := ndesPre_step hw h1 h0 hwr r1o'
      (by rw [r1SB]; exact Native.DesI.bitsAt_frame hw (fun x hx => hm1 x (by pm_omega) (by pm_omega)) hb1)
      (by rw [r1SB, r1R]; pm_omega) (by rw [r1R, r1Hp]; pm_omega) (by rw [r1SB]; exact fits_mono hfitS (by pm_omega)) (by rw [r1Hp]; exact fits_mono hfitH (by pm_omega))
    obtain ⟨c2, hc2⟩ : ∃ d, gA c1 = d := ⟨_, rfl⟩
    obtain ⟨hpc2, ⟨⟨hpA, sbA, _, memA, regsA⟩, _⟩, -⟩ := hAd.facts (by rw [← hc1, Compile.Prims.execs_pc, hpc]; rfl) hpreA
    rw [hc2] at hpc2 hpA sbA memA regsA
    rw [r1Hp] at hpA memA; rw [r1R] at memA; rw [r1SB] at sbA
    have r2o : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp → c2.data.regs i = c0.data.regs i := fun i hi hR hh => (regsA i hi hh).trans (r1o' i hi hR hh)
    have r2R : c2.data.regs rR = c0.data.regs regHp := (regsA rR nns fne).trans r1R
    have c2ONE : c2.data.regs rONE = 1 := (r2o rONE nns fne fne).trans h1
    obtain ⟨c3, hc3⟩ : ∃ d, execs desProdP2 c2 = d := ⟨_, rfl⟩
    obtain ⟨m3, r3R, r3o⟩ := Compile.MacroWord.DesComb.desProdP2_facts c2
    rw [hc3] at m3 r3R r3o; rw [r2R, c2ONE] at r3R
    have r3o' : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp → c3.data.regs i = c0.data.regs i := fun i hi hR hh => (r3o i hR).trans (r2o i hi hR hh)
    have r3Hp : c3.data.regs regHp = c0.data.regs regHp + 1 + 1 + 1 + n1 := (r3o regHp fne).trans hpA
    have r3SB : c3.data.regs rSB = c0.data.regs rSB + bs1.length := (r3o rSB fne).trans sbA
    have hpreB : NDesPre w bs2 n2 c3 := ndesPre_step hw h1 h0 hwr r3o'
      (by rw [r3SB]; exact Native.DesI.bitsAt_frame hw (fun x hx => by rw [Nat.add_assoc] at hx; rw [m3, memA x (by pm_omega) (Or.inl (by pm_omega)), hm1 x (by pm_omega) (by pm_omega)]) hb2)
      (by rw [r3SB, r3R, Nat.add_assoc]; pm_omega) (by rw [r3R, r3Hp]; pm_omega) (by rw [r3SB]; exact fits_mono hfitS (by pm_omega)) (by rw [r3Hp]; exact fits_mono hfitH (by pm_omega))
    obtain ⟨c4, hc4⟩ : ∃ d, gB c3 = d := ⟨_, rfl⟩
    obtain ⟨_, ⟨⟨_, _, _, _, regsB⟩, _⟩, -⟩ := hBd.facts (by rw [← hc3, Compile.Prims.execs_pc, hpc2]; rfl) hpreB
    rw [hc4] at regsB
    have r4R : c4.data.regs rR = c0.data.regs regHp + 1 := (regsB rR nns fne).trans r3R
    have c4ONE : c4.data.regs rONE = 1 := ((regsB rONE nns fne).trans (r3o' rONE nns fne fne)).trans h1
    have hD1 := detBT_straight (spec := spec) (w := w) (M := M) (p := p) desProdP1 o (Pre := (· = c0)) (B := fun _ => B₀) hP1
      (fun _ ec => ec ▸ Compile.MacroWord.DesComb.desProdP1_safe c0 h1 (fits_mono hfitH (by pm_omega)))
      (fun _ ec => by subst ec; ram_h [h1, hRhp] [desProdP1, B₀, h1]; exact ⟨lt_of_lt_of_le hRhp (by pm_omega), by pm_omega⟩)
    have hA1 := hAd.mono (Pre' := (· = c1)) (B' := fun _ => B₀) (fun _ ec => ec ▸ hpreA) (fun _ _ _ hq => hq) (fun _ _ ec => by subst ec; rw [r1Hp]; pm_omega) le_rfl
    have hD2 := detBT_straight (spec := spec) (w := w) (M := M) (p := p) desProdP2 (o + 6 + A.len) (Pre := (· = c2)) (B := fun _ => B₀) hP2
      (fun _ ec => ec ▸ Compile.MacroWord.DesComb.desProdP2_safe c2 c2ONE (by rw [r2R]; exact fits_mono hfitH (by pm_omega)))
      (fun _ _ => ⟨trivial, trivial⟩)
    have hB3 := hBd.mono (Pre' := (· = c3)) (B' := fun _ => B₀) (fun _ ec => ec ▸ hpreB) (fun _ _ _ hq => hq) (fun _ _ ec => by subst ec; rw [r3Hp]; pm_omega) le_rfl
    have hD3 := detBT_straight (spec := spec) (w := w) (M := M) (p := p) desRestoreR _ (Pre := (· = c4)) (B := fun _ => B₀) hP3
      (fun _ ec => ec ▸ Compile.MacroWord.DesComb.desRestoreR_safe c4 c4ONE (by rw [r4R]; exact fits_mono hfitH (by pm_omega)))
      (fun _ ec => by subst ec; ram_fast [desRestoreR, r4R, c4ONE, B₀]; pm_omega)
    exact ⟨_, (detBT_seq_c hD1 (detBT_seq_c hA1 (detBT_seq_c hD2 (detBT_seq_c hB3 hD3
      (fun _ _ ec _ => ec ▸ hc4)) (fun _ _ ec _ => ec ▸ hc3)) (fun _ _ ec _ => ec ▸ hc2)) (fun _ _ ec _ => ec ▸ hc1)).mono
      (fun _ h => h) (fun _ _ _ _ _ => trivial) (fun _ _ _ => le_rfl) le_rfl⟩
  exact ⟨g, DetBT.of_detB_blockTouched hDet hT.choose_spec.toBlockTouched⟩

private theorem desNode_desFOKNT {S₀ : Sig} {w : ℕ} {enc : EncFn S₀}
    {t : Ty S₀} (D : DesNode w t) (hw : 0 < w) {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RProg)
    (o hb : ℕ) (inp off inLen dstR : Fin numRegs) (Keep : Fin numRegs → Prop) (tD : ℕ → ℕ)
    (In : List Bool → t.denote → Prop) (hr : Native.DesFOKN.NwRegs inp off) (hdH : dstR ≠ regHp)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧ i ≠ rR ∧ i ≠ dstR)
    (hIn : ∀ bs v, In bs v → ∃ n t0, n + t0 + bs.length + w + 16 ≤ tD bs.length ∧
      DesNodeBT (spec := spec) (M := M) (enc := enc) D p (o + 8) n t0 bs v)
    (hc : BlockAt p o (nwP w inp off ++ (D.code (o + 8) ++ ([RAMInstr.load dstR rR] : RIs)))) :
    DesFOKNT (spec := spec) w M enc p o (8 + D.len + 1) hb inp off inLen dstR Keep t tD In := by
  have hMain : ∀ pre bs v, In bs v →
      ∃ g, DetBT (spec := spec) w M p o (8 + D.len + 1) (DesFPreN w hb inp off inLen (tD bs.length) pre bs) g
        (fun c c' => Compile.Codec.DesFPost w enc hb dstR Keep (tD bs.length) t v c c' ∧
          (∀ a, a < c.data.regs regHp → c'.data.mem a = c.data.mem a))
        (tD bs.length) (fun c => c.data.regs regHp + tD bs.length) := by
    intro pre bs v hv; obtain ⟨n, t0, hbd, hDok⟩ := hIn bs v hv
    obtain ⟨hbP, hrest⟩ := blockAt_app hc (nwP_length w inp off)
    obtain ⟨hbD, hbL⟩ := blockAt_app hrest (D.code_length (o + 8))
    rw [show o + 8 + D.len = o + (8 + D.len) by pm_omega] at hbL
    obtain ⟨gD, hD⟩ := hDok hbD
    have hplen : ∀ xs : List Bool, (packBits w xs).length = wordsFor w xs.length := DslWordCodecProofs.packBits_length hw
    have hP := detBT_straight (spec := spec) (w := w) (M := M) (p := p) (nwP w inp off) o
      (Pre := DesFPreN w hb inp off inLen (tD bs.length) pre bs) (B := fun c => c.data.regs regHp + tD bs.length) hbP
      (fun c ⟨hoff, _, _, hin, _, _, hfit⟩ => by
        rw [hplen, List.length_append] at hin
        have := div_le_wordsFor (w := w) (pre.length + bs.length)
        have := Nat.div_le_div_right (c := w) (Nat.le_add_right pre.length bs.length)
        exact nwP_safe hw hr c (fits_mono hfit (by rw [hoff]; pm_omega)) (fits_mono hfit (by pm_omega)))
      (fun _ _ => by simp only [nwP, InstrsTouchedBelow, InstrTouchedBelow, and_self])
    have hL := detBT_straight (spec := spec) (w := w) (M := M) (p := p) [.load dstR rR] _
      (Pre := fun d => d.data.regs rR < d.data.regs regHp) (B := fun d => d.data.regs regHp) hbL
      (fun _ _ => ⟨trivial, trivial⟩) (fun _ hlt => ⟨hlt, trivial⟩)
    have h1 := detBT_seq hP hD (fun c _ ⟨hoff, _, hW, hin, _, _, hfit⟩ _ => by
        obtain ⟨m1, rWR1, rONE1, rZ1, rC1, rSB1, rR1, rHp1, -⟩ := nwP_facts (w := w) hr c
        rw [hplen, List.length_append] at hin; rw [hoff] at rC1 rSB1
        have := div_le_wordsFor (w := w) (pre.length + bs.length); have := div_split hw pre.length bs.length
        have := Nat.mod_lt pre.length hw; have := Nat.div_le_div_right (c := w) (Nat.le_add_right pre.length bs.length)
        exact ⟨hw, rONE1, rZ1, rWR1, by rw [m1, rC1, rSB1]; exact bitsAt_norm hw (Native.Bits.bitsAt_of_packBits_append hw hW),
          by rw [rC1, rSB1, rR1]; pm_omega, by rw [rR1, rHp1]; pm_omega,
          by rw [rC1, rSB1]; exact fits_mono hfit (by pm_omega), by rw [rHp1]; exact fits_mono hfit (by pm_omega)⟩)
      (fun _ _ _ => le_rfl) (fun c _ _ _ => by obtain ⟨-, -, -, -, -, -, -, rHp1, -⟩ := nwP_facts (w := w) hr c; rw [rHp1]; pm_omega)
    have h2 := detBT_seq h1 hL (fun c _ _ ⟨_, hHp, _, _, _, hRegs⟩ => by
        obtain ⟨-, -, -, -, -, -, rR1, rHp1, -⟩ := nwP_facts (w := w) hr c; rw [hRegs rR nns fne, rR1, hHp, rHp1]; pm_omega)
      (fun _ _ _ => le_rfl) (fun c _ _ ⟨_, hHp, _, _, _, _⟩ => by obtain ⟨-, -, -, -, -, -, -, rHp1, -⟩ := nwP_facts (w := w) hr c; rw [hHp, rHp1]; pm_omega)
    have hNQ := noQ_of_block hc ((qfree_nwP w inp off).append ((D.qfree (o + 8)).append (qfree_lit rfl)))
    rw [show (nwP w inp off ++ (D.code (o + 8) ++ ([RAMInstr.load dstR rR] : RIs))).length = 8 + D.len + 1 by simp only [List.length_append, List.length_singleton, nwP_length, D.code_length]; pm_omega] at hNQ
    refine ⟨_, h2.mono (fun _ h => h) (fun c hpc hpre ⟨⟨_, hHp, _, hRep, hMem, hRegs⟩, _⟩ => ?_) (fun _ _ _ => le_rfl)
      (by simp only [nwP_length, List.length_singleton]; pm_omega)⟩
    obtain ⟨m1, -, -, -, -, -, rR1, rHp1, r1o⟩ := nwP_facts (w := w) hr c
    obtain ⟨mL, rLd, rLo⟩ := load_facts dstR (gD (execs (nwP w inp off) c))
    have hRR : (gD (execs (nwP w inp off) c)).data.regs rR = c.data.regs regHp + 1 := by rw [hRegs rR nns fne, rR1]
    have hHp' : (execs [.load dstR rR] (gD (execs (nwP w inp off) c))).data.regs regHp = c.data.regs regHp + 2 + n := by
      rw [rLo regHp (Ne.symm hdH), hHp, rHp1]
    have hmb : ∀ a, a < c.data.regs regHp → (execs [.load dstR rR] (gD (execs (nwP w inp off) c))).data.mem a = c.data.mem a :=
      fun a ha => by rw [mL, hMem a (by rw [rR1]; pm_omega) (Or.inl (by rw [rHp1]; pm_omega)), m1]
    refine ⟨⟨?_, by rw [hHp']; pm_omega, by rw [hHp']; pm_omega, hmb, DetB.queries h2.toDetB hNQ hpc hpre, fun i hi => ?_⟩, hmb⟩
    · rw [hHp', mL, rLd, hRR]; have := hRep hb (by rw [rHp1]; have := hpre.2.2.2.2.2.1; pm_omega); rwa [rHp1, rR1] at this
    · obtain ⟨hs, hh, h1', hz, hwr, hcc, hrr, hd⟩ := hKeep i hi; obtain ⟨-, ht, -, -, -, hsb⟩ := nscr_ne hs
      rw [rLo i hd, hRegs i hs hh, r1o i hwr ht hcc hsb h1' hz hrr hh]
  exact ⟨fun pre bs v hv => let ⟨g, hg⟩ := hMain pre bs v hv;
      ⟨g, Compile.Templates.Common.block_mono hg.toDetB (fun _ _ h => h) (fun _ _ _ _ _ h => h.2.1) le_rfl⟩,
    fun pre bs v hv => (hMain pre bs v hv).choose_spec.toBlockTouched⟩

private theorem encode_party_eq (pt : Party) : bEnc pt = bEnc (partyToBool pt) := by cases pt <;> rfl

private theorem smPay_bt {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 0 < w) {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RProg)
    {t : Ty (atomicSig ℓ Pt)} (L : Lay t) (hL : LayW w L) (hn : NoListLay L = true) (hnn : NoNatListLay L = true)
    (v0 : t.denote) (hOK : LayOK (aEnc ℓ Pt) L v0) (hf : Fits w (layEnc (aEnc ℓ Pt) L v0).length)
    (hs : laySlope L ≤ 65) {C : ℕ} (hc : layConst L ≤ C) :
    let D := ndes w (aEnc ℓ Pt) hw L hL
    D.alloc v0 + D.time v0 ≤ 65 * (layEnc (aEnc ℓ Pt) L v0).length + C ∧
    ∀ o, DesNodeBT (spec := spec) (M := M) (enc := aEnc ℓ Pt) (.ofNDesI D) p o
      (D.alloc v0) (D.time v0) (layEnc (aEnc ℓ Pt) L v0) v0 := by
  have := ndes_slope_cost (enc := aEnc ℓ Pt) hw L hL hn v0
  have := Nat.mul_le_mul_right (layEnc (aEnc ℓ Pt) L v0).length hs
  exact ⟨by pm_omega, fun o hc' => Compile.CodecSchema.Sound.ndes_touched (enc := aEnc ℓ Pt) hw L hL (spec := spec) M p o v0 hOK
    (valFitsW_of_noNatList (aEnc ℓ Pt) L hnn v0 hf) hc'⟩

private theorem smQDes_bt {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 0 < w) {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RProg)
    (sq : (CryptoVerification.E2E.RAM.SessG ℓ).Domain) (hf : Fits w (bEnc sq).length) :
    ∃ n t0, n + t0 ≤ 147 * (bEnc sq).length + 700 ∧
      ∀ o, DesNodeBT (spec := spec) (M := M) (enc := aEnc ℓ Pt) (smQDes ℓ w Pt hw) p o n t0
        (bEnc sq) (smQenc sq) := by
  have hOK_opt : ∀ r? : (Ty.opt (S := atomicSig ℓ Pt) (.base AtomicSort.bv512)).denote,
      LayOK (aEnc ℓ Pt) (.opt (.base AtomicSort.bv512 (.fixed 512))) r?
    | none => by rw [LayOK]; trivial | some r => by rw [LayOK, LayOK]; exact encode_bitVec_length (w := 512) r
  have hDlOK : ∀ c : List (BitVec 8), (Frame.listFixed 8).OK (aEnc ℓ Pt (AtomicSort.bytes 32) c) :=
    list_frameOK (α := BitVec 8) 8 encode_bitVec_length
  have mkArm : ∀ {t0 : Ty (atomicSig ℓ Pt)} (L : Lay t0) (hL : LayW w L) (hn : NoListLay L = true) (hnn : NoNatListLay L = true)
      (v0 : t0.denote) (hOK : LayOK (aEnc ℓ Pt) L v0) (pre : List Bool) (hbs : bEnc sq = pre ++ layEnc (aEnc ℓ Pt) L v0)
      (hs : laySlope L ≤ 65) (C : ℕ) (hc : layConst L ≤ C)
      (hwrap : ∀ {nA tA}, nA + tA ≤ 65 * (layEnc (aEnc ℓ Pt) L v0).length + C →
        (∀ o', DesNodeBT (spec := spec) (M := M) (enc := aEnc ℓ Pt) (.ofNDesI (ndes w (aEnc ℓ Pt) hw L hL)) p o' nA tA (layEnc (aEnc ℓ Pt) L v0) v0) →
        ∃ n t0, n + t0 ≤ 147 * (pre.length + (layEnc (aEnc ℓ Pt) L v0).length) + 700 ∧
          ∀ o, DesNodeBT (spec := spec) (M := M) (enc := aEnc ℓ Pt) (smQDes ℓ w Pt hw) p o n t0 (pre ++ layEnc (aEnc ℓ Pt) L v0) (smQenc sq)),
      ∃ n t0, n + t0 ≤ 147 * (bEnc sq).length + 700 ∧
        ∀ o, DesNodeBT (spec := spec) (M := M) (enc := aEnc ℓ Pt) (smQDes ℓ w Pt hw) p o n t0 (bEnc sq) (smQenc sq) :=
    fun L hL hn hnn v0 hOK pre hbs hs C hc hwrap => by
      obtain ⟨hsc, hbt⟩ := smPay_bt (spec := spec) hw M p L hL hn hnn v0 hOK
        (fits_mono (hbs ▸ hf) (by simp only [List.length_append]; pm_omega)) hs hc
      obtain ⟨n, t0, hbd, hres⟩ := hwrap hsc hbt
      exact ⟨n, t0, by rw [hbs, List.length_append]; exact hbd, fun o => hbs ▸ hres o⟩
  rcases sq with (((⟨pt, m, r?⟩ | ⟨pt, m0, m1, r?⟩) | ⟨pt, c⟩) | ⟨pt, c⟩) | pt
  · exact mkArm (smTrPayLay ℓ Pt) smTrPayLay_layW rfl rfl (partyToBool pt, (m, r?))
      (by simp only [smTrPayLay, sLay, LayOK]; exact ⟨trivial, vector_bv8_length m, hOK_opt r?⟩)
      [false, false, false, false] (by rw [smTrPayLay, sLay_layEnc]; cases pt <;> rfl)
      nle 400 (by simp only [smTrPayLay, sLay, Native.SessLay.aFrame, Option.getD_some, layConst, Frame.size]; pm_omega)
      fun h hbt => by
        refine ⟨_, _, ?_, fun o => by dsimp only [smQDes]; exact branchBitCap_bt _ _ false M p o _ _ _ _ (branchBitCap_bt _ _ false M p _ _ _ _ _
          (branchBitCap_bt _ _ false M p _ _ _ _ _ (branchBitCap_bt _ _ false M p _ _ _ _ _ (wrapInlCap_bt _ M p _ _ _ _ _ (hbt _)))))⟩
        simp only [List.length_cons, List.length_nil]; pm_omega
  · exact mkArm (smChPayLay ℓ Pt) smChPayLay_layW rfl rfl (partyToBool pt, (m0, (m1, r?)))
      (by simp only [smChPayLay, sLay, LayOK]; exact ⟨trivial, vector_bv8_length m0, vector_bv8_length m1, hOK_opt r?⟩)
      [false, false, false, true] (by rw [smChPayLay, sLay_layEnc]; cases pt <;> rfl)
      nle 550 (by simp only [smChPayLay, sLay, Native.SessLay.aFrame, Option.getD_some, layConst, Frame.size]; pm_omega)
      fun h hbt => by
        refine ⟨_, _, ?_, fun o => by dsimp only [smQDes]; exact branchBitCap_bt _ _ false M p o _ _ _ _ (branchBitCap_bt _ _ false M p _ _ _ _ _
          (branchBitCap_bt _ _ false M p _ _ _ _ _ (branchBitCap_bt _ _ true M p _ _ _ _ _ (wrapInrCap_bt _ M p _ _ _ _ _ (wrapInlCap_bt _ M p _ _ _ _ _ (hbt _))))))⟩
        simp only [List.length_cons, List.length_nil]; pm_omega
  · exact mkArm (smDlPayLay ℓ Pt) smDlPayLay_layW rfl rfl (partyToBool pt, c)
      (by simp only [smDlPayLay, sLay, LayOK]; exact ⟨trivial, hDlOK c⟩)
      [false, false, true] (by rw [smDlPayLay, sLay_layEnc]; cases pt <;> rfl)
      nle 250 (by simp only [smDlPayLay, sLay, Native.SessLay.aFrame, Option.getD_some, layConst, Frame.size]; pm_omega)
      fun h hbt => by
        refine ⟨_, _, ?_, fun o => by dsimp only [smQDes]; exact branchBitCap_bt _ _ false M p o _ _ _ _ (branchBitCap_bt _ _ false M p _ _ _ _ _
          (branchBitCap_bt _ _ true M p _ _ _ _ _ (wrapInrCap_bt _ M p _ _ _ _ _ (wrapInrCap_bt _ M p _ _ _ _ _ (wrapInlCap_bt _ M p _ _ _ _ _ (hbt _))))))⟩
        simp only [List.length_cons, List.length_nil]; pm_omega
  · exact mkArm (smDlPayLay ℓ Pt) smDlPayLay_layW rfl rfl (partyToBool pt, c)
      (by simp only [smDlPayLay, sLay, LayOK]; exact ⟨trivial, hDlOK c⟩)
      [false, true] (by rw [smDlPayLay, sLay_layEnc]; cases pt <;> rfl)
      nle 250 (by simp only [smDlPayLay, sLay, Native.SessLay.aFrame, Option.getD_some, layConst, Frame.size]; pm_omega)
      fun h hbt => by
        refine ⟨_, _, ?_, fun o => by dsimp only [smQDes]; exact branchBitCap_bt _ _ false M p o _ _ _ _ (branchBitCap_bt _ _ true M p _ _ _ _ _
          (wrapInrCap_bt _ M p _ _ _ _ _ (wrapInrCap_bt _ M p _ _ _ _ _ (wrapInrCap_bt _ M p _ _ _ _ _ (wrapInlCap_bt _ M p _ _ _ _ _ (hbt _))))))⟩
        simp only [List.length_cons, List.length_nil]; pm_omega
  · exact mkArm (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl rfl (partyToBool pt) (boolLayA_layOK _)
      [true] (by rw [boolLayA_layEnc]; cases pt <;> rfl) nle 25 nle
      fun h hbt => by
        refine ⟨_, _, ?_, fun o => by dsimp only [smQDes]; exact branchBitCap_bt _ _ true M p o _ _ _ _ (wrapInrCap_bt _ M p _ _ _ _ _
          (wrapInrCap_bt _ M p _ _ _ _ _ (wrapInrCap_bt _ M p _ _ _ _ _ (wrapInrCap_bt _ M p _ _ _ _ _ (hbt _)))))⟩
        simp only [List.length_cons, List.length_nil]; pm_omega

private theorem bhQueryNode_bt {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw4 : 4 ≤ w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RProg) (t : (BhG S ℓ).Domain) (hf : Fits w ((bhGame S ℓ).encQ t).length) :
    ∃ n t0, n + t0 ≤ 211 * ((bhGame S ℓ).encQ t).length + 2099 ∧
      ∀ o, DesNodeBT (spec := spec) (M := M) (enc := aEnc ℓ Pt) (bhQueryNode S ℓ w Pt hw4) p o n t0
        ((bhGame S ℓ).encQ t) ((Sat S ℓ Pt w).qenc t) := by
  have hw0 : 0 < w := by pm_omega
  have hKi : ∀ (v0 : (Ty.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S)).denote),
      LayOK (aEnc ℓ Pt) (kiOrCtlLayA S) v0 → Fits w (false :: layEnc (aEnc ℓ Pt) (kiOrCtlLayA S) v0).length →
      ∃ n t0, n + t0 ≤ 211 * (false :: layEnc (aEnc ℓ Pt) (kiOrCtlLayA S) v0).length + 2099 ∧
        ∀ o, DesNodeBT (spec := spec) (M := M) (enc := aEnc ℓ Pt) (bhQueryNode S ℓ w Pt hw4) p o n t0
          (false :: layEnc (aEnc ℓ Pt) (kiOrCtlLayA S) v0) (.inl v0) := fun v0 hOK hfv => by
    obtain ⟨hsc, hbt⟩ := smPay_bt (spec := spec) hw0 M p (kiOrCtlLayA S) (kiOrCtlLayA_layW S hw4)
      (kiOrCtlLayA_noList S) (kiOrCtlLayA_noNatList S) v0 hOK (fits_mono hfv (by simp only [List.length_cons]; pm_omega))
      (by rw [kiOrCtlLayA_laySlope]) (C := 2061) (by rw [kiOrCtlLayA_layConst])
    refine ⟨_, _, ?_, fun o => by
      dsimp only [bhQueryNode]; exact branchBitCap_bt _ _ false M p o _ _ _ _ (wrapInlCap_bt _ M p _ _ _ _ _ (hbt _))⟩
    simp only [List.length_cons]; pm_omega
  rcases t with (kq | ⟨sid⟩) | ⟨i, sq⟩
  · have hbs : (bhGame S ℓ).encQ (.inl (.inl kq)) = false :: layEnc (aEnc ℓ Pt) (kiOrCtlLayA S) (.inl (keyIndQenc kq)) := by
      rw [kiOrCtlLayA, Native.DesComb.layEnc_sum_inl, keyIndQLayA_layEnc]; rfl
    rw [hbs] at hf ⊢; exact hKi _ (by rw [kiOrCtlLayA, LayOK]; exact keyIndQLayA_layOK S kq) hf
  · rcases sid with ⟨sid⟩
    have hbs : (bhGame S ℓ).encQ (.inl (.inr (.startDR sid))) = false :: layEnc (aEnc ℓ Pt) (kiOrCtlLayA S) (.inr (sidV sid)) := by
      rw [kiOrCtlLayA, Native.DesComb.layEnc_sum_inr, sidLayA_layEnc]; rfl
    rw [hbs] at hf ⊢; exact hKi _ (by rw [kiOrCtlLayA, LayOK]; exact sidLayA_layOK S (sidV sid)) hf
  · have hbs : (bhGame S ℓ).encQ (.inr ⟨i, sq⟩) = true :: (bEnc i ++ bEnc sq) := rfl
    obtain ⟨n2, t2, hsc2, hok2⟩ := smQDes_bt (Pt := Pt) hw0 (spec := spec) M p sq
      (fits_mono (hbs ▸ hf) (by simp only [List.length_cons, List.length_append]; pm_omega))
    refine ⟨_, _, ?_, fun o => by
      rw [hbs]; dsimp only [bhQueryNode]
      exact branchBitCap_bt _ _ true M p o _ _ _ _ (wrapInrCap_bt _ M p _ _ _ _ _
        (desProdNode_bt (ndesNatShift w (w - 2)) (smQDes ℓ w Pt hw0) M p (o + 16 + 1 + 7) 0 n2 (rdNatT i + 5) t2
          (bEnc i) (bEnc sq) (min i (2 ^ (w - 2))) (smQenc sq)
          (ndesNatShift_bt (w := w) (k := w - 2) (by pm_omega) M p _ i) (hok2 _)))⟩
    rw [hbs]; simp only [rdNatT, List.length_cons, List.length_append]; pm_omega

@[expose] def bhQueryTD (w n : ℕ) : ℕ := 215 * n + w + 2200

theorem bhQueryTD_mono {w n m : ℕ} (h : n ≤ m) : bhQueryTD w n ≤ bhQueryTD w m := by unfold bhQueryTD; pm_omega

theorem bhQueryDes_desOKT {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw4 : 4 ≤ w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RProg) (o HB T : ℕ)
    (In : List Bool → (Sat S ℓ Pt w).Q.denote → Prop)
    (hIn : ∀ bs q, In bs q → ∃ t : (BhG S ℓ).Domain,
      bs = (bhGame S ℓ).encQ t ∧ q = (Sat S ℓ Pt w).qenc t ∧
      Fits w bs.length ∧ bhQueryTD w bs.length ≤ T)
    (hc : BlockAt p o (bhQueryDesCode S ℓ w Pt hw4 o)) :
    Compile.Touched.MacroWord.DesOKT (spec := spec) w M (aEnc ℓ Pt) p o bhQueryDesLen HB T
      (Sat S ℓ Pt w).Q In := by
  have hw0 : 0 < w := by pm_omega
  obtain ⟨hpro, hnw⟩ := blockAt_app hc desPrologueN_length
  have hinner := desNode_desFOKNT (bhQueryNode S ℓ w Pt hw4) hw0 (spec := spec) M p (o + 4) HB
    regC rZ regT regX (· = regSt) (fun n => 212 * n + w + 2115) In nwRegs_regC_rZ regX_ne_regHp keep_regSt
    (fun bs q hq => by
      obtain ⟨t, rfl, rfl, hf, -⟩ := hIn bs q hq
      obtain ⟨n, t0, hbd, hok⟩ := bhQueryNode_bt (Pt := Pt) hw4 (spec := spec) M p t hf
      exact ⟨n, t0, by pm_omega, hok (o + 4 + 8)⟩) hnw
  have hd := Compile.Touched.NativePhase.DesFOKNT.toDesOKT (T := T) hpro hinner rfl
    (fun bs q hq => by obtain ⟨_, _, _, _, hT⟩ := hIn bs q hq; exact le_trans (by change 4 + (212 * bs.length + w + 2115) ≤ 215 * bs.length + w + 2200; pm_omega) hT)
  exact (show 4 + (8 + (bhQueryNode S ℓ w Pt hw4).len + 1) = bhQueryDesLen by rw [bhQueryNode_len, bhQueryDesLen]) ▸ hd

theorem bhQueryDes_desOK {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw4 : 4 ≤ w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RProg) (o HB T : ℕ)
    (In : List Bool → (Sat S ℓ Pt w).Q.denote → Prop)
    (hIn : ∀ bs q, In bs q → ∃ t : (BhG S ℓ).Domain,
      bs = (bhGame S ℓ).encQ t ∧ q = (Sat S ℓ Pt w).qenc t ∧
      Fits w bs.length ∧ bhQueryTD w bs.length ≤ T)
    (hc : BlockAt p o (bhQueryDesCode S ℓ w Pt hw4 o)) :
    DesOK (spec := spec) w M (aEnc ℓ Pt) p o bhQueryDesLen HB T (Sat S ℓ Pt w).Q In :=
  (bhQueryDes_desOKT (spec := spec) hw4 M p o HB T In hIn hc).1

private theorem bhQueryDesCode_qfree (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w) (o : ℕ) :
    QFree (bhQueryDesCode S ℓ w Pt hw4 o) :=
  (qfree_lit rfl).append ((qfree_nwP w regC rZ).append (((bhQueryNode S ℓ w Pt hw4).qfree (o + 4 + 8)).append (qfree_lit rfl)))

section WsSec
variable {S₀ : Sig} {w N o : ℕ}
private theorem ws_sp0 (h15 : 15 ≤ N) (c : RIs) (h : SmallP N c) : wideSum N c = 0 := wideSum_of_smallP h15 h
private theorem ws_wrapSum (rTag : Fin numRegs) (hrTag : rTag = rZ ∨ rTag = rONE) (c : RIs) (h16 : 16 ≤ N) :
    wideSum N (desSumArmP rTag ++ (c ++ desRestoreR)) = wideSum N c := by
  have h15 : 15 ≤ N := by pm_omega
  have hArm : SmallP N (desSumArmP rTag) := by rcases hrTag with rfl | rfl <;> exact sp0
  simp only [wideSum_append, ws_sp0 h15 _ hArm, ws_sp0 h15 desRestoreR sp0, zero_add, Nat.add_zero]
private theorem ws_desProdNode {t u : Ty S₀} (A : DesNode w t) (B : DesNode w u) (h16 : 16 ≤ N) :
    wideSum N ((desProdNode A B).code o) = wideSum N (A.code (o + 6)) + wideSum N (B.code (o + 6 + A.len + 1)) := by
  have h15 : 15 ≤ N := by pm_omega
  simp only [desProdNode, wideSum_append, ws_sp0 h15 desProdP1 sp0, ws_sp0 h15 desProdP2 sp0, ws_sp0 h15 desRestoreR sp0, zero_add, Nat.add_zero]
private theorem ws_branchBitCap {t : Ty S₀} (onFalse onTrue : DesNode w t)
    (h16 : 16 ≤ N) (ho : o + (branchBitCap onFalse onTrue).len ≤ N) :
    wideSum N ((branchBitCap onFalse onTrue).code o) =
      wideSum N (onTrue.code (o + 16 + 1)) + wideSum N (onFalse.code (o + 16 + onTrue.len + 2)) := by
  have h15 : 15 ≤ N := by pm_omega
  simp only [branchBitCap] at ho ⊢; rw [wideSum_append]
  have hrd := ws_sp0 h15 (rdFix 1 o) (Compile.CodecSchema.Schema.sp_rdFix (by pm_omega) (by pm_omega))
  change wideSum N (rdFix 1 o) + wideSum N (.branch (.eq rN rZ) (o + 16 + (onTrue.code _).length + 2) ::
    (onTrue.code _ ++ .jump (o + 16 + ((onTrue.code _).length + 2 + (onFalse.code _).length)) :: onFalse.code _)) = _
  simp only [onTrue.code_length, onFalse.code_length, wideSum_cons, wideSum_append, hrd,
    Compile.CodeSize.wideBits_eq_zero (Compile.CodeSizeCompile.instrFieldsLe_of_smallF h15
      (by simp only [SmallF]; pm_omega : SmallF N (.branch (.eq rN rZ) (o + 16 + onTrue.len + 2)))),
    Compile.CodeSize.wideBits_eq_zero (Compile.CodeSizeCompile.instrFieldsLe_of_smallF h15
      (by simp only [SmallF]; pm_omega : SmallF N (.jump (o + 16 + (onTrue.len + 2 + onFalse.len))))), zero_add]
private theorem ws_ndes_prod {enc : EncFn S₀} (hw : 0 < w)
    {t u : Ty S₀} (L1 : Lay t) (L2 : Lay u) (hL : LayW w (.prod L1 L2)) (h16 : 16 ≤ N) :
    wideSum N ((ndes w enc hw (.prod L1 L2) hL).code o) =
      wideSum N ((ndes w enc hw L1 hL.1).code (o + 6)) + wideSum N ((ndes w enc hw L2 hL.2).code (o + 6 + (ndes w enc hw L1 hL.1).len + 1)) :=
  ws_desProdNode (.ofNDesI (ndes w enc hw L1 hL.1)) (.ofNDesI (ndes w enc hw L2 hL.2)) h16
private theorem ws_ndes_sp {enc : EncFn S₀}
    (hw : 0 < w) (h15 : 15 ≤ N) {t : Ty S₀} (L : Lay t) (hL : LayW w L) (hn : NoListLay L = true)
    (hk : layMaxK L ≤ N) (ho : o + layDesLenN L ≤ N) : wideSum N ((ndes w enc hw L hL).code o) = 0 :=
  ws_sp0 h15 _ (sp_ndes_noList enc hw (by pm_omega) L hL hn hk o (by rw [Native.DesSlope.ndes_len_eq_layDesLenN enc hw L hL hn]; exact ho))
end WsSec
private theorem ws_plainBase {ℓ w N o : ℕ} {Pt : Type} [BitCodec Pt] (hw : 0 < w) (h16 : 16 ≤ N) (ho : o + 33 ≤ N) :
    wideSum N ((ndes w (aEnc ℓ Pt) hw (Lay.base (S := atomicSig ℓ Pt) AtomicSort.plain (.fixed (8 * ℓ))) (by simp only [LayW])).code o) =
      wideBits N (.const rN (8 * ℓ)) := by
  have h15 : 15 ≤ N := by pm_omega
  have hcode : (ndes w (aEnc ℓ Pt) hw (Lay.base (S := atomicSig ℓ Pt) AtomicSort.plain (.fixed (8 * ℓ))) (by simp only [LayW])).code o =
      .const rI 0 :: .const rN (8 * ℓ) :: (cpN (o + 1 + 1) ++ (Native.Code.baseFin ++ ([RAMInstr.store rR rN] : RIs))) := by
    simp only [ndes, Native.DesI.ndesBase, Native.Code.rdBase, cpFrame, List.cons_append, List.append_assoc]
  rw [hcode, wideSum_cons, wideSum_cons, wideSum_append, wideSum_append,
    ws_sp0 h15 _ (Compile.CodecSchema.Schema.sp_cpN (by pm_omega)),
    Compile.CodeSize.wideBits_eq_zero (Compile.CodeSizeCompile.instrFieldsLe_of_smallF h15 (Nat.zero_le _)),
    ws_sp0 h15 Native.Code.baseFin sp0, ws_sp0 h15 ([RAMInstr.store rR rN] : RIs) sp0]; pm_omega

private theorem bhQueryDesCode_wideSum {S : Setup} {ℓ w N₀ o : ℕ} {Pt : Type} [BitCodec Pt]
    (hw4 : 4 ≤ w) (h512 : 512 ≤ N₀) (hwN : w ≤ N₀) (ho : o + bhQueryDesLen ≤ N₀) :
    wideSum N₀ (bhQueryDesCode S ℓ w Pt hw4 o) = 3 * wideBits N₀ (.const rN (8 * ℓ)) := by
  have hw0 : 0 < w := by pm_omega
  have h16 : 16 ≤ N₀ := by pm_omega
  have h15 : 15 ≤ N₀ := by pm_omega
  rw [bhQueryDesLen] at ho; simp only [bhQueryDesCode, wideSum_append]
  rw [ws_sp0 h15 desPrologueN (sp15 h15), ws_sp0 h15 (nwP w regC rZ) (by simp only [nwP, SmallP, SmallF, true_and, and_true]; pm_omega),
    ws_sp0 h15 ([.load regX rR] : RIs) sp0]
  obtain ⟨h1L, h2L, h3L, h4L⟩ := smPay_len (ℓ := ℓ) (Pt := Pt) hw0
  let Lp := Lay.base (S := atomicSig ℓ Pt) AtomicSort.plain (.fixed (8 * ℓ))
  let Lopt := Lay.opt (Lay.base (S := atomicSig ℓ Pt) AtomicSort.bv512 (.fixed 512))
  have hLpL : (ndes w (aEnc ℓ Pt) hw0 Lp trivial).len = 33 := by rw [Native.DesSlope.ndes_len_eq_layDesLenN _ hw0 Lp trivial rfl]; rfl
  have hBool : ∀ o', o' + 17 ≤ N₀ → wideSum N₀ ((ndes w (aEnc ℓ Pt) hw0 (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial).code o') = 0 :=
    fun o' ho' => ws_ndes_sp hw0 h15 (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl (by change 1 ≤ N₀; pm_omega) ho'
  have hPL : ∀ o', o' + 103 ≤ N₀ → wideSum N₀ ((ndes w (aEnc ℓ Pt) hw0 (.prod Lp Lopt) ⟨trivial, trivial⟩).code o') = wideBits N₀ (.const rN (8 * ℓ)) := fun o' ho' => by
    rw [ws_ndes_prod hw0 Lp Lopt ⟨trivial, trivial⟩ h16, hLpL, ws_plainBase hw0 h16 (by pm_omega),
      ws_ndes_sp hw0 h15 Lopt trivial rfl (by change 512 ≤ N₀; pm_omega) (by change _ + 61 ≤ N₀; pm_omega)]; pm_omega
  have hsmW : ∀ o', o' + 717 ≤ N₀ → wideSum N₀ ((smQDes ℓ w Pt hw0).code o') = 3 * wideBits N₀ (.const rN (8 * ℓ)) := fun o' ho' => by
    unfold smQDes; dsimp only
    repeat rw [ws_branchBitCap _ _ h16 (by simp only [branchBitCap, wrapInlCap, wrapInrCap, DesNode.ofNDesI, h1L, h2L, h3L, h4L]; pm_omega)]
    simp only [wrapInlCap, wrapInrCap, DesNode.ofNDesI]
    repeat first | rw [ws_wrapSum rONE (Or.inr rfl) _ h16] | rw [ws_wrapSum rZ (Or.inl rfl) _ h16]
    have hDl : ∀ o1, o1 + 103 ≤ N₀ → wideSum N₀ ((ndes w (aEnc ℓ Pt) hw0 (smDlPayLay ℓ Pt) smDlPayLay_layW).code o1) = 0 :=
      fun o1 ho1 => ws_ndes_sp hw0 h15 (smDlPayLay ℓ Pt) smDlPayLay_layW rfl (by change max 1 8 ≤ N₀; pm_omega) (by change _ + 103 ≤ N₀; pm_omega)
    have hTrW : ∀ o1, o1 + 127 ≤ N₀ → wideSum N₀ ((ndes w (aEnc ℓ Pt) hw0 (smTrPayLay ℓ Pt) smTrPayLay_layW).code o1) = wideBits N₀ (.const rN (8 * ℓ)) := fun o1 ho1 => by
      change wideSum N₀ ((ndes w (aEnc ℓ Pt) hw0 (.prod (boolLayA (ℓ := ℓ) (Pt := Pt)) (.prod Lp Lopt)) ⟨trivial, trivial, trivial⟩).code o1) = _
      rw [ws_ndes_prod hw0 (boolLayA (ℓ := ℓ) (Pt := Pt)) (.prod Lp Lopt) ⟨trivial, trivial, trivial⟩ h16, hBool _ (by pm_omega), hPL _ (by rw [h4L]; pm_omega)]; pm_omega
    have hChW : ∀ o1, o1 + 169 ≤ N₀ → wideSum N₀ ((ndes w (aEnc ℓ Pt) hw0 (smChPayLay ℓ Pt) smChPayLay_layW).code o1) = 2 * wideBits N₀ (.const rN (8 * ℓ)) := fun o1 ho1 => by
      change wideSum N₀ ((ndes w (aEnc ℓ Pt) hw0 (.prod (boolLayA (ℓ := ℓ) (Pt := Pt)) (.prod Lp (.prod Lp Lopt))) ⟨trivial, trivial, trivial, trivial⟩).code o1) = _
      rw [ws_ndes_prod hw0 (boolLayA (ℓ := ℓ) (Pt := Pt)) (.prod Lp (.prod Lp Lopt)) ⟨trivial, trivial, trivial, trivial⟩ h16, hBool _ (by pm_omega),
        ws_ndes_prod hw0 Lp (.prod Lp Lopt) ⟨trivial, trivial, trivial⟩ h16, h4L, hLpL, ws_plainBase hw0 h16 (by pm_omega), hPL _ (by pm_omega)]; pm_omega
    rw [hBool _ (by pm_omega), hDl _ (by simp only [h4L]; pm_omega), hDl _ (by simp only [h3L, h4L]; pm_omega),
      hChW _ (by simp only [h3L, h4L]; pm_omega), hTrW _ (by simp only [h2L, h3L, h4L]; pm_omega)]; pm_omega
  have hbnL := bhQueryNode_len S ℓ w Pt hw4; have hbnB : o + 4 + 8 + (bhQueryNode S ℓ w Pt hw4).len ≤ N₀ := by pm_omega
  have hnodeW : wideSum N₀ ((bhQueryNode S ℓ w Pt hw4).code (o + 4 + 8)) = 3 * wideBits N₀ (.const rN (8 * ℓ)) := by
    unfold bhQueryNode at hbnB ⊢; dsimp only at hbnB ⊢
    rw [ws_branchBitCap _ _ h16 hbnB]; simp only [wrapInrCap, wrapInlCap, DesNode.ofNDesI]
    rw [ws_wrapSum rONE (Or.inr rfl) _ h16, ws_desProdNode _ _ h16, ws_wrapSum rZ (Or.inl rfl) _ h16]
    have hnatW : wideSum N₀ ((ndesNatShift (S₀ := atomicSig ℓ Pt) w (w - 2)).code (o + 4 + 8 + 16 + 1 + 7 + 6)) = 0 := by
      dsimp only [ndesNatShift]; rw [wideSum_append, wideSum_append,
        ws_sp0 h15 _ (Compile.CodecSchema.Schema.sp_rdNat (o := o + 4 + 8 + 16 + 1 + 7 + 6) (by pm_omega)),
        ws_sp0 h15 _ (by simp only [clampShiftRegCode, SmallP, SmallF, and_true]; pm_omega : SmallP N₀ (clampShiftRegCode (w - 2))),
        ws_sp0 h15 ([.store rR rN] : RIs) sp0]
    rw [hnatW, hsmW _ (by simp only [ndesNatShift]; pm_omega),
      ws_ndes_sp hw0 h15 (kiOrCtlLayA S) (kiOrCtlLayA_layW S hw4) (kiOrCtlLayA_noList S)
        (by rw [kiOrCtlLayA_layMaxK]; pm_omega) (by rw [kiOrCtlLayA_desLenN]; simp only [desProdNode, ndesNatShift, smQDes_len]; pm_omega)]; pm_omega
  pm_omega

/-! ## 3. Boundary Output Serializers & Native `BhG S ℓ` Response Serializer -/

/-! ### 3.1 Boundary Output Serializers (`Unit`, `Bool`, `PrefixCtx`) over `atomicSig ℓ Pt` -/

section BoundarySerSec
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
@[expose] def unitSerA (w : ℕ) (π : List Bool := []) : NSerI w (aEnc ℓ Pt) regLen .unit π := flatSer regLen_ge13 .unit trivial π
@[expose] def boolSerA (w : ℕ) (π : List Bool := []) : NSerI w (aEnc ℓ Pt) regLen .bool π := flatSer regLen_ge13 .bool trivial π
@[expose] def prefixCtxSerA (w : ℕ) (π : List Bool := []) : NSerI w (aEnc ℓ Pt) regLen (prefixCtxT (ℓ := ℓ) (Pt := Pt)) π :=
  flatSer regLen_ge13 (prefixCtxT (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial, trivial⟩ π
@[simp] theorem unitSerA_bits (w : ℕ) (π : List Bool) (u : Unit) : (unitSerA (ℓ := ℓ) (Pt := Pt) w π).bits u = bEnc u := rfl
@[simp] theorem boolSerA_bits (w : ℕ) (π : List Bool) (b : Bool) : (boolSerA (ℓ := ℓ) (Pt := Pt) w π).bits b = bEnc b := rfl
@[simp] theorem prefixCtxSerA_bits (w : ℕ) (π : List Bool) (ctx : PrefixCtx) : (prefixCtxSerA (ℓ := ℓ) (Pt := Pt) w π).bits ctx = bEnc ctx := rfl
private theorem prefixCtx_encode_len (ctx : PrefixCtx) : (bEnc ctx).length = 768 := by
  change (bEnc ctx.1.publicKey.bytes ++ (bEnc ctx.2.1.publicKey.bytes ++ bEnc ctx.2.2)).length = 768
  simp only [List.length_append, vector_bv8_length, encode_bitVec_length]
theorem prefixCtxSerA_bits_ne_nil (w : ℕ) (π : List Bool) (ctx : PrefixCtx) : (prefixCtxSerA (ℓ := ℓ) (Pt := Pt) w π).bits ctx ≠ [] := fun h => by
  have := prefixCtx_encode_len ctx; rw [prefixCtxSerA_bits] at h; rw [h] at this; cases this
theorem unitSerA_time (w : ℕ) (π : List Bool) (u : Unit) : (unitSerA (ℓ := ℓ) (Pt := Pt) w π).time u = 0 := rfl
theorem boolSerA_time (w : ℕ) (b : Bool) : (boolSerA (ℓ := ℓ) (Pt := Pt) w []).time b = 13 := rfl
theorem prefixCtxSerA_time_le (w : ℕ) (π : List Bool) (ctx : PrefixCtx) (hπ : π.length ≤ 2) :
    (prefixCtxSerA (ℓ := ℓ) (Pt := Pt) w π).time ctx ≤ 37200 := by
  have ht := flatSer_time_bits_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (prefixCtxT (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial, trivial⟩ π ctx
  have hb : ((prefixCtxSerA (ℓ := ℓ) (Pt := Pt) w π).bits ctx).length = 768 := prefixCtx_encode_len ctx
  change _ ≤ _ at ht; rw [prefixCtxSerA] at hb; rw [hb] at ht
  exact le_trans ht (by change 48 * 768 + 5 * (2 * (π.length + 5) + 42) ≤ 37200; pm_omega)
end BoundarySerSec

theorem sp_unitSerA {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] (π : List Bool) (o : ℕ) : SmallP N ((unitSerA (ℓ := ℓ) (Pt := Pt) w π).code o) := trivial
theorem sp_boolSerA {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] (π : List Bool) (o : ℕ) (ho : o + (boolSerA (ℓ := ℓ) (Pt := Pt) w π).len ≤ N) :
    SmallP N ((boolSerA (ℓ := ℓ) (Pt := Pt) w π).code o) := sp_flatSer regLen_ge13 .bool trivial π o ho
theorem sp_prefixCtxSerA {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] (π : List Bool) (o : ℕ) (ho : o + (prefixCtxSerA (ℓ := ℓ) (Pt := Pt) w π).len ≤ N) :
    SmallP N ((prefixCtxSerA (ℓ := ℓ) (Pt := Pt) w π).code o) := sp_flatSer regLen_ge13 (prefixCtxT (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial, trivial⟩ π o ho
theorem lawful_prefixCtx : LawfulBitCodec PrefixCtx :=
  lawfulBitCodec_prod lawful_identityKey (lawfulBitCodec_prod lawful_identityKey (lawfulBitCodec_bitVec 256))

/-! ### 3.2 Stack-Buffered Combinators (`nsersRaiseStk`, `nsersConst`, `nsersBranch`, `NSerSP`) -/

@[expose] def nsersRaiseStk {S₀ : Sig} {w : ℕ} {enc : EncFn S₀}
    {lenR : Fin numRegs} {stk stk' : ℕ} {t : Ty S₀} {π : List Bool} (hs : stk ≤ stk')
    (A : NSerS w enc lenR stk t π) : NSerS w enc lenR stk' t π where
  code := A.code; len := A.len; code_length := A.code_length; qfree := A.qfree
  bits := A.bits; time := A.time; bits_le_time := A.bits_le_time
  ok {_ spec _ _} M p o hb H R v acc hc :=
    let ⟨g, hg⟩ := A.ok (spec := spec) M p o hb H R v acc hc
    ⟨g, hg.mono' (fun _ h => h.mono_stk hs) (fun _ _ _ hq => wrPostS_mono_stk hs hq) le_rfl⟩

@[expose] def nsersConst {S₀ : Sig} {w : ℕ} {enc : EncFn S₀}
    {lenR : Fin numRegs} (stk : ℕ) (h13 : 13 ≤ lenR.val) (t : Ty S₀) (bs : List Bool) (π : List Bool) :
    NSerS w enc lenR stk t π :=
  nsersRaiseStk (Nat.zero_le stk) (NSerS.ofNSerI (nserConst h13 t bs π))

private theorem nserPreS_after_loadT {S₀ : Sig} {w stk hb H R m : ℕ} {enc : EncFn S₀}
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) {T : Ty S₀} {v : T.denote} {π πs acc : List Bool} {c : RCfg}
    (hc' : NSerPreS w enc lenR stk hb H R T v π acc m c) (hX : c.data.regs rX = navFrom c.data.mem R πs) :
    NSerPreS w enc lenR stk hb H R T v π acc m (execs [.load rT rX] c) ∧
      (execs [.load rT rX] c).data.regs rT = (execs [.load rT rX] c).data.mem (navFrom (execs [.load rT rX] c).data.mem R πs) := by
  have hneL : lenR ≠ rT := lenR_ne h13 (show rT.val < 13 from nlt)
  exact ⟨⟨⟨hc'.wrPre.wpos, by ram_fast [hc'.wrPre.one], by ram_fast [hc'.wrPre.zero], by ram_fast [hc'.wrPre.wr],
    by ram_fast []; exact hc'.wrPre.words, by simp only [execs, exec, RAMData.set, Function.update_of_ne hneL, hc'.wrPre.len],
    by ram_fast []; exact hc'.wrPre.fit⟩,
    by ram_fast [hc'.root], by ram_fast []; exact hc'.hpLeC, hc'.navIn, hc'.repr⟩, by ram_fast [hX]⟩

private theorem nserPreS_after_navS {S₀ : Sig} {w stk hb H R m : ℕ} {enc : EncFn S₀}
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) {T : Ty S₀} {v : T.denote} {π πs acc : List Bool} {c : RCfg}
    (hc' : NSerPreS w enc lenR stk hb H R T v π acc m c) :
    NSerPreS w enc lenR stk hb H R T v π acc m (execs (navCode πs) c) ∧
      (execs (navCode πs) c).data.regs rX = navFrom (execs (navCode πs) c).data.mem R πs := by
  have hd := Compile.MacroWord.Nav.navCode_data πs c hc'.wrPre.one; have hneL : lenR ≠ rX := lenR_ne h13 (show rX.val < 13 from nlt)
  exact ⟨⟨⟨hc'.wrPre.wpos, by simp only [hd, RAMData.set, Function.update_of_ne (fne : rONE ≠ rX), hc'.wrPre.one],
    by simp only [hd, RAMData.set, Function.update_of_ne (fne : rZ ≠ rX), hc'.wrPre.zero],
    by simp only [hd, RAMData.set, Function.update_of_ne (fne : rWR ≠ rX), hc'.wrPre.wr],
    by simp only [hd, RAMData.set, Function.update_of_ne (fne : rC ≠ rX)]; exact hc'.wrPre.words,
    by simp only [hd, RAMData.set, Function.update_of_ne hneL, hc'.wrPre.len],
    by simp only [hd, RAMData.set, Function.update_of_ne (fne : rC ≠ rX)]; exact hc'.wrPre.fit⟩,
    by simp only [hd, RAMData.set, Function.update_of_ne (fne : rR ≠ rX), hc'.root],
    by simp only [hd, RAMData.set, Function.update_of_ne (fne : rC ≠ rX)]; exact hc'.hpLeC,
    by simp only [hd, RAMData.set]; exact hc'.navIn, by simp only [hd, RAMData.set]; exact hc'.repr⟩,
    by simp only [hd, RAMData.set, Function.update_self, hc'.root]⟩

private abbrev DetBG' {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (tMode : Bool) (w : ℕ) (M : RAMMacros)
    (p : RProg) (o len : ℕ) (Pre : RCfg → Prop)
    (g : RCfg → RCfg) (Q : RCfg → RCfg → Prop) (t : ℕ)
    (B : RCfg → ℕ) : Prop :=
  if tMode then DetBT (spec := spec) w M p o len Pre g Q t B else DetB (spec := spec) w M p o len Pre g Q t

private theorem navLoadIte_detBG {S₀ : Sig} {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w stk : ℕ} {enc : EncFn S₀}
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) {M : RAMMacros} {p : RProg} {o hb H R : ℕ}
    {T : Ty S₀} {v : T.denote} {π πs acc bits : List Bool} (tMode isR : Bool)
    (codeR codeL : ℕ → RIs) {lenR' lenL' tArm : ℕ}
    (hLR : ∀ o', (codeR o').length = lenR') (hLL : ∀ o', (codeL o').length = lenL')
    (hc : BlockAt p o (navCode πs ++ (.load rT rX :: iteC (.eq rT rZ) (o + (navCode πs).length + 1) codeR codeL)))
    (hnav : ∀ c, NSerPreS w enc lenR stk hb H R T v π acc bits.length c →
      NavIn c.data.mem H R πs ∧ navFrom c.data.mem R πs + 2 ≤ H ∧
      c.data.mem (navFrom c.data.mem R πs) = if isR then 1 else 0)
    (harm : ∀ oA, BlockAt p oA (if isR then codeR oA else codeL oA) →
      ∃ g, DetBG' (spec := spec) tMode w M p oA (if isR then lenR' else lenL')
        (NSerPreS w enc lenR stk hb H R T v π acc bits.length) g (WrPostS w lenR stk acc bits) tArm
        (fun c => c.data.regs rC + wordsFor w (acc.length + bits.length))) :
    ∃ g, DetBG' (spec := spec) tMode w M p o ((navCode πs).length + (1 + (lenR' + 2 + lenL')))
      (NSerPreS w enc lenR stk hb H R T v π acc bits.length) g (WrPostS w lenR stk acc bits)
      ((navCode πs).length + 3 + tArm) (fun c => c.data.regs rC + wordsFor w (acc.length + bits.length)) := by
  obtain ⟨hnavB, hrest⟩ := blockAt_app hc rfl
  obtain ⟨hL, hite⟩ := blockAt_app (show BlockAt p (o + (navCode πs).length)
    (([.load rT rX] : RIs) ++ iteC (.eq rT rZ) (o + (navCode πs).length + 1) codeR codeL) from hrest) rfl
  rw [Nat.add_assoc] at hite; obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  set Pre := NSerPreS w enc lenR stk hb H R T v π acc bits.length
  set PreT := fun c => Pre c ∧ c.data.regs rT = c.data.mem (navFrom c.data.mem R πs)
  set Bnd := fun c : RCfg => c.data.regs rC + wordsFor w (acc.length + bits.length)
  have hNavBT := detBT_straight (spec := spec) (w := w) (M := M) (p := p) (navCode πs) o hnavB (Pre := Pre) (B := Bnd)
    (fun c hc' => Compile.MacroWord.Nav.navCode_safe w H hc'.fitsH πs c hc'.wrPre.one (hc'.root ▸ (hnav c hc').1))
    (fun c hc' => navCode_instrsTouchedBelow πs hc'.wrPre.one (hc'.root ▸ (hnav c hc').1) (by simp only [Bnd]; have := hc'.hpLeC; pm_omega))
  have hLoadBT := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p) [.load rT rX] _ hL
    (Pre := fun c => Pre c ∧ c.data.regs rX = navFrom c.data.mem R πs) (B := Bnd) (fun _ _ => ⟨trivial, trivial⟩)
    (fun c ⟨hc', hX⟩ => by have := (hnav c hc').2.1; have := hc'.hpLeC; exact ⟨by simp only [InstrTouchedBelow, hX, Bnd]; pm_omega, trivial⟩))
    (rfl : _ = 1)
  have hPostLd : ∀ c c', WrPostS w lenR stk acc bits (exec (.load rT rX) c) c' → WrPostS w lenR stk acc bits c c' :=
    fun _ _ ⟨hl, hlo, hhi, hr⟩ => ⟨hl, fun a ha => hlo a (by ram_fast []; exact ha),
      fun a ha => by simpa only [exec, RAMData.set, Function.update_of_ne (fne : rC ≠ rT)] using hhi a (by ram_fast []; exact ha),
      fun i i1 i2 i3 i4 i5 i6 i7 => by rw [hr i i1 i2 i3 i4 i5 i6 i7]; simp only [exec, RAMData.set, Function.update_of_ne i2]⟩
  have hCnd : ∀ c, PreT c → condHolds c (.eq rT rZ) = !isR := fun c ⟨hc', hT0⟩ => by
    cases isR <;> simp only [condHolds, hT0, (hnav c hc').2.2, hc'.wrPre.zero, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not, Nat.one_ne_zero, not_false_eq_true]
  have hGo : ∀ c (pc' : ℕ), PreT c → PreT (goto c pc') := fun _ _ ⟨hc', hT0⟩ => ⟨hc'.goto_pc _, hT0⟩
  have hStep : ∀ {gI}, DetBG' (spec := spec) tMode w M p (o + ((navCode πs).length + 1)) (lenR' + 2 + lenL')
      PreT gI (WrPostS w lenR stk acc bits) (tArm + 2) Bnd →
      ∃ g, DetBG' (spec := spec) tMode w M p o ((navCode πs).length + (1 + (lenR' + 2 + lenL')))
        Pre g (WrPostS w lenR stk acc bits) ((navCode πs).length + 3 + tArm) Bnd := fun hI => by
    cases tMode
    · have hLI := DetB.len_eq ((det_seq hLoadBT.toDetB hI (fun _ _ ⟨hc', hX⟩ _ => nserPreS_after_loadT h13 hc' hX)).mono'
        (Q' := WrPostS w lenR stk acc bits) (t' := 3 + tArm) (fun _ h => h) (fun c _ _ h => hPostLd c _ h.2) (by simp only [List.length_singleton]; pm_omega)) rfl
      exact ⟨_, (det_seq hNavBT.toDetB hLI (fun _ _ hc' _ => nserPreS_after_navS h13 hc')).mono' (Q' := WrPostS w lenR stk acc bits)
        (t' := (navCode πs).length + 3 + tArm) (fun _ h => h) (fun _ _ hc' hq => CompQuerySer.wrPostS_after_nav hc'.wrPre.one hq.2) (by pm_omega)⟩
    · have hLI := DetBT.len_eq ((detBT_seq hLoadBT hI (fun _ _ ⟨hc', hX⟩ _ => nserPreS_after_loadT h13 hc' hX)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => by ram_fast [Bnd]; exact le_rfl)).mono
        (Q' := WrPostS w lenR stk acc bits) (t' := 3 + tArm) (fun _ h => h) (fun c _ _ h => hPostLd c _ h.2)
        (fun _ _ _ => le_rfl) (by simp only [List.length_singleton]; pm_omega)) rfl
      exact ⟨_, (detBT_seq hNavBT hLI (fun _ _ hc' _ => nserPreS_after_navS h13 hc') (fun _ _ _ => le_rfl)
        (fun c _ hc' _ => by simp only [Compile.MacroWord.Nav.navCode_data πs c hc'.wrPre.one, RAMData.set, Function.update_of_ne (fne : rC ≠ rX), Bnd]; exact le_rfl)).mono
        (Q' := WrPostS w lenR stk acc bits) (t' := (navCode πs).length + 3 + tArm) (fun _ h => h)
        (fun _ _ hc' hq => CompQuerySer.wrPostS_after_nav hc'.wrPre.one hq.2) (fun _ _ _ => le_rfl) (by pm_omega)⟩
  cases tMode <;> cases isR
  · obtain ⟨_, h2⟩ := harm _ hT
    exact hStep (DetB.len_eq ((det_ite_true (.eq rT rZ) (Pre := PreT) hbr hj ((DetB.len_eq h2 (hLL _).symm).mono' (fun _ h => h.1) (fun _ _ _ hq => hq) le_rfl)
      (fun c _ h => hCnd c h) (fun c _ h => hGo c _ h)).mono' (fun _ h => h) (fun _ _ _ hq => wrPostS_data (goto_data _ _).symm rfl hq) le_rfl) (by rw [hLR, hLL]))
  · obtain ⟨_, h2⟩ := harm _ hE
    exact hStep (DetB.len_eq ((det_ite_false (.eq rT rZ) (Pre := PreT) hbr hj ((DetB.len_eq h2 (hLR _).symm).mono' (fun _ h => h.1) (fun _ _ _ hq => hq) le_rfl)
      (fun c _ h => hCnd c h) (fun c _ h => hGo c _ h)).mono' (fun _ h => h) (fun _ _ _ hq => wrPostS_data (goto_data _ _).symm (goto_data _ _) hq) le_rfl) (by rw [hLR, hLL]))
  · obtain ⟨_, h2⟩ := harm _ hT
    exact hStep (DetBT.len_eq ((detBT_ite_true (.eq rT rZ) (Pre := PreT) (B := Bnd) hbr hj ((DetBT.len_eq h2 (hLL _).symm).mono (fun _ h => h.1) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) le_rfl)
      (fun c _ h => hCnd c h) (fun c _ h => hGo c _ h) (fun _ _ _ => le_rfl)).mono (fun _ h => h) (fun _ _ _ hq => wrPostS_data (goto_data _ _).symm rfl hq) (fun _ _ _ => le_rfl) le_rfl) (by rw [hLR, hLL]))
  · obtain ⟨_, h2⟩ := harm _ hE
    exact hStep (DetBT.len_eq ((detBT_ite_false (.eq rT rZ) (Pre := PreT) (B := Bnd) hbr hj ((DetBT.len_eq h2 (hLR _).symm).mono (fun _ h => h.1) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) le_rfl)
      (fun c _ h => hCnd c h) (fun c _ h => hGo c _ h) (fun _ _ _ => le_rfl)).mono (fun _ h => h) (fun _ _ _ hq => wrPostS_data (goto_data _ _).symm (goto_data _ _) hq) (fun _ _ _ => le_rfl) le_rfl) (by rw [hLR, hLL]))

private theorem nserPreS_sum {S₀ : Sig} {w stk hb H R m : ℕ} {enc : EncFn S₀}
    {lenR : Fin numRegs} {t u : Ty S₀} {π acc : List Bool} {v : (Ty.sum t u).denote} {c : RCfg}
    (hc' : NSerPreS w enc lenR stk hb H R (.sum t u) v π acc m c) :
    match v with
    | .inl a => NSerPreS w enc lenR stk hb H R t a (π ++ [true]) acc m c
    | .inr b => NSerPreS w enc lenR stk hb H R u b (π ++ [true]) acc m c := by
  cases v with
  | inl a | inr b =>
      let ⟨_, _, hxH, _, hr⟩ := hc'.repr
      exact ⟨hc'.wrPre, hc'.root, hc'.hpLeC, navIn_append _ _ _ _ true hc'.navIn (by simp only [↓reduceIte]; pm_omega),
        by rw [navFrom_append]; simpa only [navFrom, ↓reduceIte] using hr⟩

@[expose] def nsersBranch {S₀ : Sig} {w : ℕ} {enc : EncFn S₀}
    {lenR : Fin numRegs} {stk : ℕ} {t u : Ty S₀} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerS w enc lenR stk t (π ++ [true])) (B : NSerS w enc lenR stk u (π ++ [true])) :
    NSerS w enc lenR stk (.sum t u) π where
  code o := navCode π ++ (.load rT rX :: iteC (.eq rT rZ) (o + (navCode π).length + 1) (fun o' => B.code o') (fun o' => A.code o'))
  len := (navCode π).length + (1 + (B.len + 2 + A.len))
  code_length _ := by simp only [iteC, List.length_append, List.length_cons, A.code_length, B.code_length]; pm_omega
  qfree _ := (qfree_navCode π).append (QFree.cons rfl (qfree_iteC _ _ _ _ (fun _ => B.qfree _) (fun _ => A.qfree _)))
  bits | .inl a => A.bits a | .inr b => B.bits b
  time | .inl a => (navCode π).length + 3 + A.time a | .inr b => (navCode π).length + 3 + B.time b
  bits_le_time
    | .inl a => by have := A.bits_le_time a; dsimp only; pm_omega
    | .inr b => by have := B.bits_le_time b; dsimp only; pm_omega
  ok {_ spec _ _} M p o hb H R v acc hc := by
    cases v with
    | inl a =>
        exact navLoadIte_detBG (spec := spec) h13 false false B.code A.code B.code_length A.code_length hc
          (fun _ hc' => ⟨hc'.navIn, hc'.repr.2.2.1, hc'.repr.2.2.2.1⟩) (fun oA hT =>
            let ⟨g2, h2⟩ := A.ok (spec := spec) M p oA hb H R a acc hT
            ⟨g2, h2.mono' (fun _ hc' => nserPreS_sum hc') (fun _ _ _ hq => hq) le_rfl⟩)
    | inr b =>
        exact navLoadIte_detBG (spec := spec) h13 false true B.code A.code B.code_length A.code_length hc
          (fun _ hc' => ⟨hc'.navIn, hc'.repr.2.2.1, hc'.repr.2.2.2.1⟩) (fun oA hE =>
            let ⟨g2, h2⟩ := B.ok (spec := spec) M p oA hb H R b acc hE
            ⟨g2, h2.mono' (fun _ hc' => nserPreS_sum hc') (fun _ _ _ hq => hq) le_rfl⟩)

theorem sp_nsersBranch {S₀ : Sig} {w N : ℕ} {enc : EncFn S₀}
    {lenR : Fin numRegs} {stk : ℕ} {t u : Ty S₀} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerS w enc lenR stk t (π ++ [true])) (B : NSerS w enc lenR stk u (π ++ [true]))
    (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o)) (hB : ∀ o, o + B.len ≤ N → SmallP N (B.code o))
    (o : ℕ) (ho : o + (nsersBranch h13 A B).len ≤ N) : SmallP N ((nsersBranch h13 A B).code o) := by
  simp only [nsersBranch] at ho ⊢; rw [smallP_append]
  exact ⟨sp_navCode N π, trivial, sp_iteC (lE := B.len) (lT := A.len) (B.code_length _) (A.code_length _) (by pm_omega) (hB _ (by pm_omega)) (hA _ (by pm_omega))⟩

@[expose] def IsInl {α β : Type} : α ⊕ β → Prop | .inl _ => True | .inr _ => False
@[expose] def getInl {α β : Type} : (s : α ⊕ β) → IsInl s → α | .inl a, _ => a | .inr _, h => False.elim h
@[expose] def IsInr {α β : Type} : α ⊕ β → Prop | .inl _ => False | .inr _ => True
@[expose] def getInr {α β : Type} : (s : α ⊕ β) → IsInr s → β | .inl _, h => False.elim h | .inr b, _ => b
@[expose] def sumDispatch {α β γ : Type} (s : α ⊕ β) (fL : IsInl s → γ) (fR : IsInr s → γ) : γ :=
  match s with | .inl _ => fL trivial | .inr _ => fR trivial

theorem sumDispatch_inl {α β γ : Type} {s : α ⊕ β} {a : α} (hs : s = .inl a) (fL : IsInl s → γ) (fR : IsInr s → γ) :
    sumDispatch s fL fR = fL (hs ▸ trivial) := by cases hs; rfl
theorem sumDispatch_inr {α β γ : Type} {s : α ⊕ β} {b : β} (hs : s = .inr b) (fL : IsInl s → γ) (fR : IsInr s → γ) :
    sumDispatch s fL fR = fR (hs ▸ trivial) := by cases hs; rfl

section SubNavSec
variable {S₀ : Sig} {w : ℕ} {enc : EncFn S₀}

@[expose] def SubNav.root (T : Ty S₀) (π : List Bool) (P : T.denote → Prop) : SubNav w enc T π P T :=
  ⟨π, fun v _ => v, fun _ _ _ _ _ _ hn hr => ⟨hn, hr⟩⟩
@[expose] def SubNav.weaken {T : Ty S₀} {π : List Bool} {P P' : T.denote → Prop} {subT : Ty S₀}
    (imp : ∀ v, P' v → P v) (F : SubNav w enc T π P subT) : SubNav w enc T π P' subT :=
  ⟨F.πs, fun v hv => F.proj v (imp v hv), fun hb H mem R v hv hn hr => F.valid hb H mem R v (imp v hv) hn hr⟩
@[expose] def SubNav.fst {T : Ty S₀} {π : List Bool} {P : T.denote → Prop} {A B : Ty S₀} (F : SubNav w enc T π P (.prod A B)) :
    SubNav w enc T π P A :=
  ⟨F.πs ++ [false], fun v hv => (F.proj v hv).1, fun hb H mem R v hv hn hr =>
    let ⟨hn', _, _, hxH, hr1, _⟩ := F.valid hb H mem R v hv hn hr
    ⟨navIn_append _ _ _ _ false hn' (by simp only [Bool.false_eq_true, ↓reduceIte]; pm_omega), by rw [navFrom_append]; simpa only [navFrom, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using hr1⟩⟩
@[expose] def SubNav.snd {T : Ty S₀} {π : List Bool} {P : T.denote → Prop} {A B : Ty S₀} (F : SubNav w enc T π P (.prod A B)) :
    SubNav w enc T π P B :=
  ⟨F.πs ++ [true], fun v hv => (F.proj v hv).2, fun hb H mem R v hv hn hr =>
    let ⟨hn', _, _, hxH, _, hr2⟩ := F.valid hb H mem R v hv hn hr
    ⟨navIn_append _ _ _ _ true hn' (by simp only [↓reduceIte]; pm_omega), by rw [navFrom_append]; simpa only [navFrom, ↓reduceIte] using hr2⟩⟩
@[expose] def SubNav.asInl {T : Ty S₀} {π : List Bool} {P : T.denote → Prop} {A B : Ty S₀} (F : SubNav w enc T π P (.sum A B)) :
    SubNav w enc T π (fun v => DepAnd (P v) (fun hv => IsInl (F.proj v hv))) A :=
  ⟨F.πs ++ [true], fun v hv => getInl (F.proj v hv.fst) hv.snd, fun hb H mem R v ⟨h1, h2⟩ hn hr =>
    let ⟨hn', hsum⟩ := F.valid hb H mem R v h1 hn hr
    let rec aux : ∀ s (h : IsInl s), Repr w enc hb H mem (.sum A B) s (navFrom mem R F.πs) →
        NavIn mem H R (F.πs ++ [true]) ∧ Repr w enc hb H mem A (getInl s h) (navFrom mem R (F.πs ++ [true]))
      | .inl a, _, ⟨_, _, hxH, _, hr1⟩ => ⟨navIn_append _ _ _ _ true hn' (by simp only [↓reduceIte]; pm_omega), by rw [navFrom_append]; simpa only [navFrom, ↓reduceIte, getInl] using hr1⟩
      | .inr _, h, _ => h.elim
    aux (F.proj v h1) h2 hsum⟩
@[expose] def SubNav.asInr {T : Ty S₀} {π : List Bool} {P : T.denote → Prop} {A B : Ty S₀} (F : SubNav w enc T π P (.sum A B)) :
    SubNav w enc T π (fun v => DepAnd (P v) (fun hv => IsInr (F.proj v hv))) B :=
  ⟨F.πs ++ [true], fun v hv => getInr (F.proj v hv.fst) hv.snd, fun hb H mem R v ⟨h1, h2⟩ hn hr =>
    let ⟨hn', hsum⟩ := F.valid hb H mem R v h1 hn hr
    let rec aux : ∀ s (h : IsInr s), Repr w enc hb H mem (.sum A B) s (navFrom mem R F.πs) →
        NavIn mem H R (F.πs ++ [true]) ∧ Repr w enc hb H mem B (getInr s h) (navFrom mem R (F.πs ++ [true]))
      | .inl _, h, _ => h.elim
      | .inr b, _, ⟨_, _, hxH, _, hr2⟩ => ⟨navIn_append _ _ _ _ true hn' (by simp only [↓reduceIte]; pm_omega), by rw [navFrom_append]; simpa only [navFrom, ↓reduceIte, getInr] using hr2⟩
    aux (F.proj v h1) h2 hsum⟩

end SubNavSec

section NSerSPSec
variable {S₀ : Sig} {w : ℕ} {enc : EncFn S₀} {lenR : Fin numRegs}

@[expose] def NSerSP.toNSerS {stk : ℕ} {T : Ty S₀} {π : List Bool}
    (A : NSerSP w enc lenR stk T π (fun _ => True)) : NSerS w enc lenR stk T π :=
  ⟨A.code, A.len, A.code_length, A.qfree, fun v => A.bits v trivial, fun v => A.time v trivial,
   fun v => A.bits_le_time v trivial, fun M p o hb H R v acc hc => A.ok M p o hb H R v trivial acc hc⟩

@[expose] def nsersSub {stk : ℕ} {T subT : Ty S₀} {π : List Bool} {P : T.denote → Prop}
    (F : SubNav w enc T π P subT) (A : NSerS w enc lenR stk subT F.πs) : NSerSP w enc lenR stk T π P :=
  ⟨A.code, A.len, A.code_length, A.qfree, fun v hv => A.bits (F.proj v hv), fun v hv => A.time (F.proj v hv),
   fun v hv => A.bits_le_time (F.proj v hv), fun {_ spec _ _} M p o hb H R v hv acc hc =>
    let ⟨g, hg⟩ := A.ok (spec := spec) M p o hb H R (F.proj v hv) acc hc
    ⟨g, hg.mono' (fun c hc' => let ⟨hn', hr'⟩ := F.valid hb H c.data.mem R v hv hc'.navIn hc'.repr
      ⟨hc'.wrPre, hc'.root, hc'.hpLeC, hn', hr'⟩) (fun _ _ _ hq => hq) le_rfl⟩⟩

@[expose] def nsersCaseSub {stk : ℕ} {T A B : Ty S₀} {π : List Bool} {P : T.denote → Prop}
    (h13 : 13 ≤ lenR.val) (F : SubNav w enc T π P (.sum A B))
    (onInl : NSerSP w enc lenR stk T π (fun v => DepAnd (P v) (fun hv => IsInl (F.proj v hv))))
    (onInr : NSerSP w enc lenR stk T π (fun v => DepAnd (P v) (fun hv => IsInr (F.proj v hv)))) :
    NSerSP w enc lenR stk T π P where
  code o := navCode F.πs ++ (.load rT rX :: iteC (.eq rT rZ) (o + (navCode F.πs).length + 1) (fun o' => onInr.code o') (fun o' => onInl.code o'))
  len := (navCode F.πs).length + (1 + (onInr.len + 2 + onInl.len))
  code_length _ := by simp only [iteC, List.length_append, List.length_cons, onInl.code_length, onInr.code_length]; pm_omega
  qfree _ := (qfree_navCode F.πs).append (QFree.cons rfl (qfree_iteC _ _ _ _ (fun _ => onInr.qfree _) (fun _ => onInl.qfree _)))
  bits v hv := sumDispatch (F.proj v hv) (fun hL => onInl.bits v ⟨hv, hL⟩) (fun hR => onInr.bits v ⟨hv, hR⟩)
  time v hv := (navCode F.πs).length + 3 + sumDispatch (F.proj v hv) (fun hL => onInl.time v ⟨hv, hL⟩) (fun hR => onInr.time v ⟨hv, hR⟩)
  bits_le_time v hv := by
    rcases (by cases F.proj v hv with | inl a => exact Or.inl ⟨a, rfl⟩ | inr b => exact Or.inr ⟨b, rfl⟩ :
        (∃ a, F.proj v hv = .inl a) ∨ (∃ b, F.proj v hv = .inr b)) with ⟨_, hfv⟩ | ⟨_, hfv⟩
    · rw [sumDispatch_inl hfv, sumDispatch_inl hfv]; have := onInl.bits_le_time v ⟨hv, hfv ▸ trivial⟩; pm_omega
    · rw [sumDispatch_inr hfv, sumDispatch_inr hfv]; have := onInr.bits_le_time v ⟨hv, hfv ▸ trivial⟩; pm_omega
  ok {_ spec _ _} M p o hb H R v hv acc hc := by
    rcases (by cases F.proj v hv with | inl a => exact Or.inl ⟨a, rfl⟩ | inr b => exact Or.inr ⟨b, rfl⟩ :
        (∃ a, F.proj v hv = .inl a) ∨ (∃ b, F.proj v hv = .inr b)) with ⟨_, hfv⟩ | ⟨_, hfv⟩
    · rw [sumDispatch_inl hfv, sumDispatch_inl hfv]
      exact navLoadIte_detBG (spec := spec) h13 false false onInr.code onInl.code onInr.code_length onInl.code_length hc
        (fun c hc' => by obtain ⟨hn', hr'⟩ := F.valid hb H c.data.mem R v hv hc'.navIn hc'.repr; rw [hfv] at hr'; exact ⟨hn', hr'.2.2.1, hr'.2.2.2.1⟩)
        (fun oA hT => onInl.ok (spec := spec) M p oA hb H R v ⟨hv, hfv ▸ trivial⟩ acc hT)
    · rw [sumDispatch_inr hfv, sumDispatch_inr hfv]
      exact navLoadIte_detBG (spec := spec) h13 false true onInr.code onInl.code onInr.code_length onInl.code_length hc
        (fun c hc' => by obtain ⟨hn', hr'⟩ := F.valid hb H c.data.mem R v hv hc'.navIn hc'.repr; rw [hfv] at hr'; exact ⟨hn', hr'.2.2.1, hr'.2.2.2.1⟩)
        (fun oA hE => onInr.ok (spec := spec) M p oA hb H R v ⟨hv, hfv ▸ trivial⟩ acc hE)

end NSerSPSec

theorem sp_nsersCaseSub {S₀ : Sig} {w N : ℕ} {enc : EncFn S₀}
    {lenR : Fin numRegs} {stk : ℕ} {T A B : Ty S₀} {π : List Bool} {P : T.denote → Prop}
    (h13 : 13 ≤ lenR.val) (F : SubNav w enc T π P (.sum A B))
    (onInl : NSerSP w enc lenR stk T π (fun v => DepAnd (P v) (fun hv => IsInl (F.proj v hv))))
    (onInr : NSerSP w enc lenR stk T π (fun v => DepAnd (P v) (fun hv => IsInr (F.proj v hv))))
    (hL : ∀ o, o + onInl.len ≤ N → SmallP N (onInl.code o)) (hR : ∀ o, o + onInr.len ≤ N → SmallP N (onInr.code o))
    (o : ℕ) (ho : o + (nsersCaseSub h13 F onInl onInr).len ≤ N) : SmallP N ((nsersCaseSub h13 F onInl onInr).code o) := by
  simp only [nsersCaseSub] at ho ⊢; rw [smallP_append]
  exact ⟨sp_navCode N F.πs, trivial, sp_iteC (lE := onInr.len) (lT := onInl.len) (onInr.code_length _) (onInl.code_length _) (by pm_omega) (hR _ (by pm_omega)) (hL _ (by pm_omega))⟩

/-! ### 3.3 Full 11-Constructor `KeyIndResponse` Serializer (`keyIndRSerFull`, `stk = 3`) -/

theorem tyFlat_pb2A {ℓ : ℕ} {Pt : Type} : tyFlat (S := atomicSig ℓ Pt) (.prod (PB 32) (PB 32)) := ⟨trivial, trivial⟩
theorem tyFlat_bundleA {ℓ : ℕ} {Pt : Type} : tyFlat (bundleT (ℓ := ℓ) (Pt := Pt)) :=
  ⟨trivial, trivial, trivial, trivial, ⟨trivial, trivial⟩, trivial, trivial, trivial⟩
theorem tyFlat_hdrA {ℓ : ℕ} {Pt : Type} : tyFlat (hdrT (ℓ := ℓ) (Pt := Pt)) := ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
theorem tyFlat_drKeyA {ℓ : ℕ} {Pt : Type} : tyFlat (drKeyT (ℓ := ℓ) (Pt := Pt)) := ⟨trivial, trivial, trivial⟩

@[expose] def idxFlatArmS {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w idx : ℕ)
    (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t) {π : List Bool} : NSerS w (aEnc ℓ Pt) regLen 3 t π :=
  nsersRaiseStk (Nat.zero_le 3) (NSerS.ofNSerI (nserPrefixed regLen_ge13 (bEnc idx) (flatSer regLen_ge13 t ht π)))

theorem sp_idxFlatArmS {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] (idx : ℕ) (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t)
    {π : List Bool} (o : ℕ) (ho : o + (idxFlatArmS (ℓ := ℓ) (Pt := Pt) w idx t ht (π := π)).len ≤ N) :
    SmallP N ((idxFlatArmS (ℓ := ℓ) (Pt := Pt) w idx t ht (π := π)).code o) := by
  simp only [idxFlatArmS, nsersRaiseStk, NSerS.ofNSerI, nserPrefixed] at ho
  exact sp_nserPrefixed regLen_ge13 (bEnc idx) (flatSer regLen_ge13 t ht π) o ho (sp_flatSer regLen_ge13 t ht π _ (by pm_omega))

@[expose] def dhSecretsArmS {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) {π : List Bool} :
    NSerS w (aEnc ℓ Pt) regLen 3 (dhSecretsT (ℓ := ℓ) (Pt := Pt)) π :=
  nsersPrefixed regLen_ge13 (bEnc (9 : ℕ))
    (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (dhSecretsT (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial, trivial, trivial⟩ π)

private theorem sp_noTblSer_of_len {S₀ : Sig} [ReductionDsl.SigCodec S₀] {w N : ℕ} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (t : Ty S₀) (ht : t.NoTbl) (π : List Bool) (o : ℕ) (hstk : noTblStk t ≤ N)
    (ho : o + (noTblSer (w := w) h13 t ht π).len ≤ N) : SmallP N ((noTblSer (w := w) h13 t ht π).code o) :=
  sp_noTblSer h13 t ht π o hstk (noTblSer_len (w := w) h13 t ht π ▸ ho)

theorem sp_dhSecretsArmS {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] {π : List Bool} (h3 : 3 ≤ N) (o : ℕ)
    (ho : o + (dhSecretsArmS (ℓ := ℓ) (Pt := Pt) w (π := π)).len ≤ N) :
    SmallP N ((dhSecretsArmS (ℓ := ℓ) (Pt := Pt) w (π := π)).code o) := by
  simp only [dhSecretsArmS, nsersPrefixed] at ho; simp only [dhSecretsArmS, nsersPrefixed, smallP_append]
  exact ⟨sp_wrConstSeq regLen (bEnc (9 : ℕ)) o (by pm_omega),
    sp_noTblSer_of_len regLen_ge13 (dhSecretsT (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial, trivial, trivial⟩ π _ (by dsimp only [dhSecretsT, PB, noTblStk]; pm_omega) (by pm_omega)⟩

private theorem bundleA_flat_bits {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool)
    (ht : tyFlat (bundleT (ℓ := ℓ) (Pt := Pt))) (v : (bundleT (ℓ := ℓ) (Pt := Pt)).denote) :
    (flatSer (w := w) (lenR := regLen) regLen_ge13 (bundleT (ℓ := ℓ) (Pt := Pt)) ht π).bits v = bEnc (bundleOfV (ℓ := ℓ) (Pt := Pt) v) := by
  rw [flatSer_bits]; rcases v with ⟨_, _, _, _, _ | ⟨_, _⟩, _, _, _⟩ <;> (delta instBitCodecPreKeyBundleInput; simp only [bundleOfV, BitCodec.encode, List.append_assoc, List.cons_append, List.nil_append]; rfl)
private theorem hdrA_flat_bits {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool)
    (ht : tyFlat (hdrT (ℓ := ℓ) (Pt := Pt))) (v : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) :
    (flatSer (w := w) (lenR := regLen) regLen_ge13 (hdrT (ℓ := ℓ) (Pt := Pt)) ht π).bits v = bEnc (hdrOfV (ℓ := ℓ) (Pt := Pt) v) := by
  rw [flatSer_bits]; rcases v with ⟨_, _, _, _ | _, _, _⟩ <;> (delta instBitCodecHandshakeHdr; simp only [hdrOfV, BitCodec.encode, List.append_assoc, List.cons_append, List.nil_append]; rfl)
private theorem drKeyA_flat_bits {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool)
    (ht : tyFlat (drKeyT (ℓ := ℓ) (Pt := Pt))) (v : (drKeyT (ℓ := ℓ) (Pt := Pt)).denote) :
    (flatSer (w := w) (lenR := regLen) regLen_ge13 (drKeyT (ℓ := ℓ) (Pt := Pt)) ht π).bits v = bEnc (drKeyOfV (ℓ := ℓ) (Pt := Pt) v) := by
  rw [flatSer_bits]; rcases v with ⟨_, _, _⟩; delta instBitCodecDRKey; simp only [drKeyOfV, BitCodec.encode, List.append_assoc]; rfl

@[expose] def keyIndRSerFull {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool := []) :
    NSerS w (aEnc ℓ Pt) regLen 3 (keyIndRT (ℓ := ℓ) (Pt := Pt)) π :=
  nsersBranch regLen_ge13 (idxFlatArmS w 0 .unit trivial)
    (nsersBranch regLen_ge13 (idxFlatArmS w 1 (.prod (PB 32) (PB 32)) tyFlat_pb2A)
    (nsersBranch regLen_ge13 (idxFlatArmS w 2 (PB 32) trivial)
    (nsersBranch regLen_ge13 (idxFlatArmS w 3 (.prod (PB 32) (PB 32)) tyFlat_pb2A)
    (nsersBranch regLen_ge13 (idxFlatArmS w 4 (bundleT (ℓ := ℓ) (Pt := Pt)) tyFlat_bundleA)
    (nsersBranch regLen_ge13 (idxFlatArmS w 5 (hdrT (ℓ := ℓ) (Pt := Pt)) tyFlat_hdrA)
    (nsersBranch regLen_ge13 (idxFlatArmS w 6 (.prod (drKeyT (ℓ := ℓ) (Pt := Pt)) (hdrT (ℓ := ℓ) (Pt := Pt))) ⟨tyFlat_drKeyA, tyFlat_hdrA⟩)
    (nsersBranch regLen_ge13 (idxFlatArmS w 7 .unit trivial)
    (nsersBranch regLen_ge13 (idxFlatArmS w 8 (drKeyT (ℓ := ℓ) (Pt := Pt)) tyFlat_drKeyA)
    (nsersBranch regLen_ge13 (dhSecretsArmS w) (idxFlatArmS w 10 (PB 32) trivial))))))))))

theorem keyIndRSerFull_bits {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool)
    (v : (keyIndRT (ℓ := ℓ) (Pt := Pt)).denote) :
    (keyIndRSerFull (ℓ := ℓ) (Pt := Pt) w π).bits v = bEnc (keyIndRdec (ℓ := ℓ) (Pt := Pt) v) := by
  rcases v with ⟨⟩ | ⟨_, _⟩ | _ | ⟨_, _⟩ | _ | _ | ⟨dk, hdr⟩ | ⟨⟩ | _ | ⟨l1, l2, l3, l4⟩ | _
  all_goals
    delta instBitCodecKeyIndResponse
    dsimp only [keyIndRdec, keyIndRSerFull, nsersBranch, idxFlatArmS, dhSecretsArmS,
      nsersRaiseStk, NSerS.ofNSerI, nserPrefixed, nsersPrefixed]
  · simp only [flatSer, Native.SerI.nserUnit, List.append_nil]
  · simp only [flatSer, Native.SerI.nserProd, Native.SerI.nserBase, sEnc, List.append_assoc]
  · rfl
  · simp only [flatSer, Native.SerI.nserProd, Native.SerI.nserBase, sEnc, List.append_assoc]
  · exact congrArg (_ ++ ·) (bundleA_flat_bits w _ _ _)
  · exact congrArg (_ ++ ·) (hdrA_flat_bits w _ _ _)
  · change _ ++ ((flatSer regLen_ge13 (drKeyT (ℓ := ℓ) (Pt := Pt)) tyFlat_drKeyA _).bits dk ++
      (flatSer regLen_ge13 (hdrT (ℓ := ℓ) (Pt := Pt)) tyFlat_hdrA _).bits hdr) = _
    rw [drKeyA_flat_bits, hdrA_flat_bits, List.append_assoc]
  · simp only [flatSer, Native.SerI.nserUnit, List.append_nil]
  · exact congrArg (_ ++ ·) (drKeyA_flat_bits w _ _ _)
  · rw [noTblSer_bits (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (dhSecretsT (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial, trivial, trivial⟩ _ (l1, (l2, (l3, l4)))]
    change _ ++ (bEnc l1 ++ (bEnc l2 ++ (bEnc l3 ++ bEnc l4))) = _
    simp only [List.append_assoc]
  · rfl

private theorem nav_app_leA (π s : List Bool) : (navCode (π ++ s)).length ≤ 2 * π.length + 2 * s.length + 1 := by
  simpa only [List.length_append, Nat.mul_add, Nat.add_assoc] using navCode_length_le (π ++ s)

private theorem nsersBranch_time_le_of {S₀ : Sig} {w stk : ℕ} {enc : EncFn S₀}
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) {t u : Ty S₀} {π : List Bool}
    (A : NSerS w enc lenR stk t (π ++ [true])) (B : NSerS w enc lenR stk u (π ++ [true])) {C : ℕ}
    (hA : ∀ a, A.time a ≤ 64 * (A.bits a).length + (C - (2 * π.length + 4)))
    (hB : ∀ b, B.time b ≤ 64 * (B.bits b).length + (C - (2 * π.length + 4))) (hC : 2 * π.length + 4 ≤ C) :
    ∀ v, (nsersBranch h13 A B).time v ≤ 64 * ((nsersBranch h13 A B).bits v).length + C := fun v => by
  have := navCode_length_le π
  cases v with
  | inl a => have := hA a; dsimp only [nsersBranch]; pm_omega
  | inr b => have := hB b; dsimp only [nsersBranch]; pm_omega

theorem keyIndRSerFull_time_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) {π : List Bool} (hπ : π.length ≤ 4)
    (v : (keyIndRT (ℓ := ℓ) (Pt := Pt)).denote) :
    (keyIndRSerFull (ℓ := ℓ) (Pt := Pt) w π).time v ≤ 64 * (bEnc (keyIndRdec (ℓ := ℓ) (Pt := Pt) v)).length + 4500 := by
  have hIdx : ∀ (idx : ℕ) (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t) (πs : List Bool) (C : ℕ),
      tyNodes t * (2 * (πs.length + tyNodes t) + 42) ≤ C →
      ∀ x, (idxFlatArmS (ℓ := ℓ) (Pt := Pt) w idx t ht (π := πs)).time x ≤
        64 * ((idxFlatArmS (ℓ := ℓ) (Pt := Pt) w idx t ht (π := πs)).bits x).length + C := fun idx t ht πs C hC x => by
    have h := flatSer_time_bits_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t ht πs x
    simp only [idxFlatArmS, nsersRaiseStk, NSerS.ofNSerI, nserPrefixed, List.length_append]; pm_omega
  rw [← keyIndRSerFull_bits w π v]; revert v; unfold keyIndRSerFull
  repeat' (apply nsersBranch_time_le_of regLen_ge13 _ _ ?_ ?_ (by (try simp only [List.length_append, List.length_singleton]); pm_omega))
  all_goals first
    | (apply hIdx; try dsimp only [bundleT, hdrT, drKeyT, PB, PK, PU32, B]
       simp only [tyNodes, List.length_append, List.length_singleton]; pm_omega)
    | (intro v9
       let π9 := π ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true]
       have ha := noTblSer_time_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (dhSecretsT (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial, trivial, trivial⟩ π9 v9
       have hc1 := navCode_length_le (π9 ++ [false])
       have hc2 := navCode_length_le (π9 ++ [true] ++ [false])
       have hc3 := navCode_length_le (π9 ++ [true] ++ [true] ++ [false])
       have hc4 := navCode_length_le (π9 ++ [true] ++ [true] ++ [true])
       have he9 : (bEnc (9 : ℕ)).length ≤ 20 := by rw [encode_nat_length_eq]; have := (natToBits_length_le_iff 9 4).2 (by pm_omega); pm_omega
       change _ ≤ 50 * _ + _ at ha; dsimp only [dhSecretsArmS, nsersPrefixed]
       simp only [noTblConst, List.length_append, List.length_singleton, π9] at ha hc1 hc2 hc3 hc4 ⊢; pm_omega)

private theorem sp_keyIndRSerFull {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] (π : List Bool) (h3 : 3 ≤ N) (o : ℕ)
    (ho : o + (keyIndRSerFull (ℓ := ℓ) (Pt := Pt) w π).len ≤ N) : SmallP N ((keyIndRSerFull (ℓ := ℓ) (Pt := Pt) w π).code o) := by
  unfold keyIndRSerFull at ho ⊢
  repeat (refine sp_nsersBranch regLen_ge13 _ _ (fun _ ho' => ?_) (fun _ ho' => ?_) _ (by pm_omega)
          · first | exact sp_idxFlatArmS _ _ _ _ ho' | exact sp_dhSecretsArmS h3 _ ho')
  exact sp_idxFlatArmS _ _ _ _ ho'

/-! ### 3.4 Query-Dispatched `BhG S ℓ` Response Serializer (`bhRespPairSer`, `stk = 3`) -/

@[expose] def bhRespPairSer (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (π : List Bool := []) :
    NSerS w (aEnc ℓ Pt) regLen 3 (.prod (Sat S ℓ Pt w).Q (Sat S ℓ Pt w).R) π :=
  let PairT := Ty.prod (Sat S ℓ Pt w).Q (Sat S ℓ Pt w).R
  let root := SubNav.root (w := w) (enc := aEnc ℓ Pt) PairT π (fun _ => True)
  let qNav := root.fst; let rNav := root.snd
  let noneKi := fun {P : PairT.denote → Prop} => nsersSub (SubNav.root (w := w) (enc := aEnc ℓ Pt) PairT π P) (nsersConst 3 regLen_ge13 PairT (bEnc (0 : ℕ)) π)
  let noneOpt := fun {P : PairT.denote → Prop} => nsersSub (SubNav.root (w := w) (enc := aEnc ℓ Pt) PairT π P) (nsersConst 3 regLen_ge13 PairT [false] π)
  let qL := qNav.asInl; let rAtKi := rNav.weaken (fun _ h => h.fst.fst); let rL_ki := rAtKi.asInl
  let armKi := nsersCaseSub regLen_ge13 rAtKi (nsersCaseSub regLen_ge13 rL_ki (nsersSub rL_ki.asInl (keyIndRSerFull w rL_ki.asInl.πs)) noneKi) noneKi
  let rAtCtl := rNav.weaken (fun _ h => h.fst.fst); let rL_ctl := rAtCtl.asInl
  let optNatSer := fun (πs : List Bool) => nsersRaiseStk (show noTblStk (Ty.opt (S := atomicSig ℓ Pt) .nat) ≤ 3 from nle)
    (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt .nat) trivial πs)
  let armCtl := nsersCaseSub regLen_ge13 rAtCtl (nsersCaseSub regLen_ge13 rL_ctl noneOpt (nsersSub rL_ctl.asInr (optNatSer rL_ctl.asInr.πs))) noneOpt
  let armLeft := nsersCaseSub regLen_ge13 qL armKi armCtl
  let qR := qNav.asInr; let rAtSm := rNav.weaken (fun _ h => h.fst); let rR_sm := rAtSm.asInr
  let sqAtSm := (qR.weaken (fun _ h => h.fst)).snd
  let optB32Ser := fun (πs : List Bool) => nsersRaiseStk (show noTblStk (Ty.opt (S := atomicSig ℓ Pt) (B 32)) ≤ 3 from nle)
    (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (B 32)) trivial πs)
  let optRrSer := fun (πs : List Bool) => nsersRaiseStk (show noTblStk (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ≤ 3 from nle)
    (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ⟨trivial, trivial, trivial, trivial⟩ πs)
  let optGstSer := fun (πs : List Bool) => nsersRaiseStk (show noTblStk (Ty.opt (S := atomicSig ℓ Pt) GhostStT) ≤ 3 from nle)
    (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt GhostStT) trivial πs)
  let wNav := fun {P : PairT.denote → Prop} (imp : ∀ v, P v → DepAnd (DepAnd True (fun hv => IsInr (qNav.proj v hv))) (fun hv => IsInr (rAtSm.proj v hv))) => (rR_sm.weaken imp).fst
  let rrNav := fun {P : PairT.denote → Prop} (imp : ∀ v, P v → DepAnd (DepAnd True (fun hv => IsInr (qNav.proj v hv))) (fun hv => IsInr (rAtSm.proj v hv))) => ((rR_sm.weaken imp).snd).fst
  let stNav := fun {P : PairT.denote → Prop} (imp : ∀ v, P v → DepAnd (DepAnd True (fun hv => IsInr (qNav.proj v hv))) (fun hv => IsInr (rAtSm.proj v hv))) => ((rR_sm.weaken imp).snd).snd
  let sq1 := sqAtSm.asInr; let sq2 := sq1.asInr; let sq3 := sq2.asInr
  let armSmOk := nsersCaseSub regLen_ge13 sqAtSm (nsersSub (wNav (fun _ h => h.fst)) (optB32Ser (wNav (fun _ h => h.fst)).πs))
    (nsersCaseSub regLen_ge13 sq1 (nsersSub (wNav (fun _ h => h.fst.fst)) (optB32Ser (wNav (fun _ h => h.fst.fst)).πs))
      (nsersCaseSub regLen_ge13 sq2 (nsersSub (rrNav (fun _ h => h.fst.fst.fst)) (optRrSer (rrNav (fun _ h => h.fst.fst.fst)).πs))
        (nsersCaseSub regLen_ge13 sq3 (nsersSub (rrNav (fun _ h => h.fst.fst.fst.fst)) (optRrSer (rrNav (fun _ h => h.fst.fst.fst.fst)).πs))
          (nsersSub (stNav (fun _ h => h.fst.fst.fst.fst)) (optGstSer (stNav (fun _ h => h.fst.fst.fst.fst)).πs)))))
  (nsersCaseSub regLen_ge13 qNav armLeft (nsersCaseSub regLen_ge13 rAtSm noneOpt armSmOk)).toNSerS

private theorem optRecvResult_bits {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (π : List Bool)
    (rr? : Option (recvResultT (ℓ := ℓ) (Pt := Pt)).denote) :
    (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ⟨trivial, trivial, trivial, trivial⟩ π).bits rr? =
      bEnc (rr?.map recvResultDec) := by
  rw [noTblSer_bits (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ⟨trivial, trivial, trivial, trivial⟩ π rr?]
  rcases rr? with _ | (⟨⟩ | ⟨_, _, _ | _⟩) <;> rfl

theorem bhRespPairSer_bits (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (π : List Bool)
    (t : (BhG S ℓ).Domain) (r : (Sat S ℓ Pt w).R.denote) :
    (bhRespPairSer S ℓ w Pt π).bits ((Sat S ℓ Pt w).qenc t, r) =
      bhEnc S ℓ t ((Sat S ℓ Pt w).rdec t r) := by
  rcases t with (kq | ⟨sid⟩) | ⟨i, sq⟩
  · rcases r with (kr | _) | _
    · exact keyIndRSerFull_bits w _ kr
    · rfl
    · rfl
  · rcases r with (_ | optIdx) | _
    · rfl
    · exact noTblSer_bits (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt .nat) trivial (π ++ [true] ++ [true] ++ [true]) optIdx
    · rfl
  · rcases r with _ | ⟨w?, rr?, st?⟩
    · rcases sq with (((_ | _) | _) | _) | _ <;> rfl
    · rcases sq with (((_ | _) | _) | _) | _
      · exact noTblSer_bits (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (B 32)) trivial (π ++ [true] ++ [true] ++ [false]) w?
      · exact noTblSer_bits (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (B 32)) trivial (π ++ [true] ++ [true] ++ [false]) w?
      · exact optRecvResult_bits (w := w) (π ++ [true] ++ [true] ++ [true] ++ [false]) rr?
      · exact optRecvResult_bits (w := w) (π ++ [true] ++ [true] ++ [true] ++ [false]) rr?
      · dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, smQenc, smRdec, bhRespPairSer,
          NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk, SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr, getInl, getInr]
        rw [Option.map_id]; exact noTblSer_bits (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt GhostStT) trivial (π ++ [true] ++ [true] ++ [true] ++ [true]) st?

theorem bhRespPairSer_bits_ne_nil (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (π : List Bool)
    (t : (BhG S ℓ).Domain) (r : (Sat S ℓ Pt w).R.denote) :
    (bhRespPairSer S ℓ w Pt π).bits ((Sat S ℓ Pt w).qenc t, r) ≠ [] := by
  rw [bhRespPairSer_bits]
  rcases t with (kq | ctlq) | ⟨i, (((trq | chq) | dlq) | ijq) | crq⟩
  · change @BitCodec.encode KeyIndResponse instBitCodecKeyIndResponse ((Sat S ℓ Pt w).rdec (.inl (.inl kq)) r) ≠ []
    cases (Sat S ℓ Pt w).rdec (.inl (.inl kq)) r <;>
      { delta instBitCodecKeyIndResponse; intro h; have hlen := congrArg List.length h
        simp only [List.length_append, encode_nat_length_eq, List.length_nil] at hlen; pm_omega }
  all_goals (cases (Sat S ℓ Pt w).rdec _ r <;> exact List.cons_ne_nil _ _)

private theorem lawful_bhRange (S : Setup) (ℓ : ℕ) (t : (BhG S ℓ).Domain) :
    @LawfulBitCodec ((BhG S ℓ).Range t) (_root_.MainSecurity.OracleRangeCodec.codec t) := by
  rcases t with (kq | ⟨_⟩) | ⟨_, (((_ | _) | _) | _) | _⟩
  · exact Computational.Proofs.WordRAM.Form1.NativeCodecsLawful.lawful_keyIndResponse
  · lawful_codec
  · lawful_codec
  · lawful_codec
  · lawful_codec
  · lawful_codec
  · have := lawful_party; have := lawful_publicKey; have := lawful_identityKey; lawful_codec

theorem bhGame_decR_bhRespPairSer (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (π : List Bool)
    (t : (BhG S ℓ).Domain) (r : (Sat S ℓ Pt w).R.denote) :
    (bhGame S ℓ).decR t ((bhRespPairSer S ℓ w Pt π).bits ((Sat S ℓ Pt w).qenc t, r)) =
      (Sat S ℓ Pt w).rdec t r := by
  rw [bhRespPairSer_bits]
  exact @nativeWire_decodeOut_encode ((BhG S ℓ).Range t) (_root_.MainSecurity.OracleRangeCodec.codec t) (lawful_bhRange S ℓ t) _ _

private theorem noTblOpt_time_64 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (t : Ty (atomicSig ℓ Pt))
    (ht : t.NoTbl) (hsl : noTblBitSlope (.opt t) ≤ 64) {πs : List Bool} {C : ℕ} (hco : noTblConst (.opt t) πs ≤ C)
    (v : (Ty.opt t).denote) :
    (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt t) ht πs).time v ≤
      64 * ((noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt t) ht πs).bits v).length + C := by
  have ha := noTblSer_time_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt t) ht πs v
  have := Nat.mul_le_mul_right ((noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt t) ht πs).bits v).length hsl; pm_omega

private theorem nsersCaseSub_time_le_of {S₀ : Sig} {w stk : ℕ} {enc : EncFn S₀}
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) {T A B : Ty S₀} {π : List Bool} {P : T.denote → Prop}
    (F : SubNav w enc T π P (.sum A B))
    (onInl : NSerSP w enc lenR stk T π (fun v => DepAnd (P v) (fun hv => IsInl (F.proj v hv))))
    (onInr : NSerSP w enc lenR stk T π (fun v => DepAnd (P v) (fun hv => IsInr (F.proj v hv)))) {C : ℕ}
    (hL : ∀ v hv, onInl.time v hv ≤ 64 * (onInl.bits v hv).length + (C - 24))
    (hR : ∀ v hv, onInr.time v hv ≤ 64 * (onInr.bits v hv).length + (C - 24))
    (hK : 2 * F.πs.length + 4 ≤ 24) (hC : 24 ≤ C) :
    ∀ v hv, (nsersCaseSub h13 F onInl onInr).time v hv ≤ 64 * ((nsersCaseSub h13 F onInl onInr).bits v hv).length + C := fun v hv => by
  have := navCode_length_le F.πs
  rcases (by cases F.proj v hv with | inl a => exact Or.inl ⟨a, rfl⟩ | inr b => exact Or.inr ⟨b, rfl⟩ :
      (∃ a, F.proj v hv = .inl a) ∨ (∃ b, F.proj v hv = .inr b)) with ⟨_, hfv⟩ | ⟨_, hfv⟩
  · have := hL v ⟨hv, hfv ▸ trivial⟩; dsimp only [nsersCaseSub]; rw [sumDispatch_inl hfv, sumDispatch_inl hfv]; pm_omega
  · have := hR v ⟨hv, hfv ▸ trivial⟩; dsimp only [nsersCaseSub]; rw [sumDispatch_inr hfv, sumDispatch_inr hfv]; pm_omega

private theorem bhRespPairSer_time_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] {π : List Bool}
    (hπ : π.length ≤ 1) (t : (BhG S ℓ).Domain) (r : (Sat S ℓ Pt w).R.denote) :
    (bhRespPairSer S ℓ w Pt π).time ((Sat S ℓ Pt w).qenc t, r) ≤
      64 * (bhEnc S ℓ t
        ((Sat S ℓ Pt w).rdec t r)).length + 4800 := by
  rw [← bhRespPairSer_bits S ℓ w Pt π t r]
  have hConst : ∀ {T : Ty (atomicSig ℓ Pt)} {P : T.denote → Prop} (bs : List Bool) {C : ℕ} v (hv : P v),
      (nsersSub (SubNav.root (w := w) (enc := aEnc ℓ Pt) T π P) (nsersConst 3 regLen_ge13 T bs π)).time v hv ≤
        64 * ((nsersSub (SubNav.root (w := w) (enc := aEnc ℓ Pt) T π P) (nsersConst 3 regLen_ge13 T bs π)).bits v hv).length + C :=
    fun _ _ _ => by dsimp only [nsersSub, nsersRaiseStk, nsersConst, NSerS.ofNSerI, nserConst]; pm_omega
  have hki : ∀ {T : Ty (atomicSig ℓ Pt)} {P : T.denote → Prop} (F : SubNav w (aEnc ℓ Pt) T π P (keyIndRT (ℓ := ℓ) (Pt := Pt)))
      (hF : F.πs.length ≤ 4) {C : ℕ} (hC : 4500 ≤ C) v (hv : P v),
      (nsersSub F (keyIndRSerFull w F.πs)).time v hv ≤ 64 * ((nsersSub F (keyIndRSerFull w F.πs)).bits v hv).length + C :=
    fun F hF _ hC v hv => by have hk := keyIndRSerFull_time_le (ℓ := ℓ) (Pt := Pt) w (π := F.πs) hF (F.proj v hv); rw [← keyIndRSerFull_bits w F.πs _] at hk; dsimp only [nsersSub]; pm_omega
  have hOptC : ∀ {T t' : Ty (atomicSig ℓ Pt)} {P : T.denote → Prop} (F : SubNav w (aEnc ℓ Pt) T π P (.opt t'))
      (ht' : t'.NoTbl) (hs : noTblStk (.opt t') ≤ 3) (hsl : noTblBitSlope (.opt t') ≤ 64) {C : ℕ}
      (hco : noTblConst (.opt t') F.πs ≤ C) v (hv : P v),
      (nsersSub F (nsersRaiseStk hs (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt t') ht' F.πs))).time v hv ≤
        64 * ((nsersSub F (nsersRaiseStk hs (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt t') ht' F.πs))).bits v hv).length + C :=
    fun {_ t'} {_} F ht' hs hsl _ hco v hv => noTblOpt_time_64 (w := w) t' ht' hsl hco (F.proj v hv)
  have hTo : ∀ {T : Ty (atomicSig ℓ Pt)} (F : NSerSP w (aEnc ℓ Pt) regLen 3 T π (fun _ => True)) (v : T.denote),
      (∀ x hx, F.time x hx ≤ 64 * (F.bits x hx).length + 4800) → F.toNSerS.time v ≤ 64 * (F.toNSerS.bits v).length + 4800 :=
    fun _ v h => h v trivial
  have hOptLe : ∀ (t' : Ty (atomicSig ℓ Pt)) (p0 : List Bool), p0.length ≤ 6 →
      (t' = .nat ∨ t' = B 32 ∨ t' = GhostStT) → noTblConst (.opt t') p0 ≤ 4000 := by
    rintro t' p0 hp (rfl | rfl | rfl) <;>
      (dsimp only [noTblConst, B, GhostStT]; have h1 := navCode_length_le p0; have h2 := navCode_length_le (p0 ++ [false]); simp only [List.length_append, List.length_singleton] at h2; pm_omega)
  have hRR : ∀ (p0 : List Bool), p0.length ≤ 6 → noTblConst (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) p0 ≤ 4000 := fun p0 hp => by
    dsimp only [noTblConst, recvResultT, PlainT]
    have h1 := navCode_length_le p0; have h2 := navCode_length_le (p0 ++ [false]); have h3 := navCode_length_le (p0 ++ [false] ++ [true] ++ [false])
    have h4 := navCode_length_le (p0 ++ [false] ++ [true] ++ [true] ++ [false]); have h5 := navCode_length_le (p0 ++ [false] ++ [true] ++ [true] ++ [true])
    have h6 := navCode_length_le (p0 ++ [false] ++ [true] ++ [true] ++ [true] ++ [false])
    simp only [List.length_append, List.length_singleton] at h2 h3 h4 h5 h6; pm_omega
  unfold bhRespPairSer; dsimp +zeta only; apply hTo
  repeat' (first
    | refine nsersCaseSub_time_le_of regLen_ge13 _ _ _ ?_ ?_ (by simp only [SubNav.asInl, SubNav.asInr, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.root, List.length_append, List.length_singleton]; pm_omega) (by pm_omega)
    | exact hConst _
    | exact hki _ (by simp only [SubNav.asInl, SubNav.weaken, SubNav.snd, SubNav.root, List.length_append, List.length_singleton]; pm_omega) (by pm_omega)
    | exact hOptC _ _ _ (by dsimp only [noTblBitSlope, B, GhostStT, recvResultT, PlainT]; pm_omega)
        (le_trans (by first
          | exact hOptLe _ _ (by simp only [SubNav.asInl, SubNav.asInr, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.root, List.length_append, List.length_singleton]; pm_omega) (Or.inl rfl)
          | exact hOptLe _ _ (by simp only [SubNav.asInr, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.root, List.length_append, List.length_singleton]; pm_omega) (Or.inr (Or.inl rfl))
          | exact hOptLe _ _ (by simp only [SubNav.asInr, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.root, List.length_append, List.length_singleton]; pm_omega) (Or.inr (Or.inr rfl))
          | exact hRR _ (by simp only [SubNav.asInr, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.root, List.length_append, List.length_singleton]; pm_omega)) (by pm_omega)))

private theorem sp_bhRespPairSer (S : Setup) (ℓ w : ℕ) {N : ℕ} (Pt : Type) [BitCodec Pt] (π : List Bool)
    (h3 : 3 ≤ N) (o : ℕ) (ho : o + (bhRespPairSer S ℓ w Pt π).len ≤ N) :
    SmallP N ((bhRespPairSer S ℓ w Pt π).code o) := by
  have hC : ∀ {T : Ty (atomicSig ℓ Pt)} {P : T.denote → Prop} (bs : List Bool) (o' : ℕ),
      o' + (nsersSub (SubNav.root (w := w) (enc := aEnc ℓ Pt) T π P) (nsersConst 3 regLen_ge13 T bs π)).len ≤ N →
      SmallP N ((nsersSub (SubNav.root (w := w) (enc := aEnc ℓ Pt) T π P) (nsersConst 3 regLen_ge13 T bs π)).code o') :=
    fun {T} {_} bs o' h => sp_nserConst (S := atomicSig ℓ Pt) (w := w) (enc := aEnc ℓ Pt) regLen_ge13 T bs π o' h
  have hO : ∀ {T t' : Ty (atomicSig ℓ Pt)} {P : T.denote → Prop} (F : SubNav w (aEnc ℓ Pt) T π P (.opt t'))
      (ht' : t'.NoTbl) (hs : noTblStk (.opt t') ≤ 3) (o' : ℕ),
      o' + (nsersSub F (nsersRaiseStk hs (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt t') ht' F.πs))).len ≤ N →
      SmallP N ((nsersSub F (nsersRaiseStk hs (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt t') ht' F.πs))).code o') :=
    fun {_ t'} {_} F ht' hs o' h => sp_noTblSer_of_len (S₀ := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt t') ht' F.πs o' (le_trans hs h3) h
  unfold bhRespPairSer at ho ⊢; dsimp only [NSerSP.toNSerS] at ho ⊢
  exact sp_nsersCaseSub regLen_ge13 _ _ _
    (sp_nsersCaseSub regLen_ge13 _ _ _
      (sp_nsersCaseSub regLen_ge13 _ _ _ (sp_nsersCaseSub regLen_ge13 _ _ _ (fun _ h => sp_keyIndRSerFull _ h3 _ h) (hC _)) (hC _))
      (sp_nsersCaseSub regLen_ge13 _ _ _ (sp_nsersCaseSub regLen_ge13 _ _ _ (hC _) (hO _ _ _)) (hC _)))
    (sp_nsersCaseSub regLen_ge13 _ _ _ (hC _)
      (sp_nsersCaseSub regLen_ge13 _ _ _ (hO _ _ _) (sp_nsersCaseSub regLen_ge13 _ _ _ (hO _ _ _)
        (sp_nsersCaseSub regLen_ge13 _ _ _ (hO _ _ _) (sp_nsersCaseSub regLen_ge13 _ _ _ (hO _ _ _) (hO _ _ _)))))) o ho

/-! ## 4. 1-Stage (`compNatRC`) & 2-Stage (`compNatRC2`, Zero `shift1Code`) Phase Assembly -/

section PhaseAssembly

@[simp] theorem aEnc_eq_sEnc (ℓ : ℕ) (Pt : Type) [BitCodec Pt] : aEnc ℓ Pt = @sEnc (atomicSig ℓ Pt) _ := rfl

/-! ### 4.1 Stack-Buffered Exact-Bit Serialize-and-Halt (`natSerSufS`, `natDesSerOK_haltVS`) -/

@[expose] def serPreOffCode (off : ℕ) : RIs :=
  [.const rD off, .bin .add regOut regHp rD, .copy regC regOut]

@[simp] theorem serPreOffCode_length (off : ℕ) : (serPreOffCode off).length = 3 := rfl

theorem serPreOffCode_exec (off : ℕ) (c : RCfg) :
    (execs (serPreOffCode off) c).data.regs regOut = c.data.regs regHp + off ∧
    (execs (serPreOffCode off) c).data.regs regC = c.data.regs regHp + off ∧
    (execs (serPreOffCode off) c).data.regs regHp = c.data.regs regHp ∧
    (execs (serPreOffCode off) c).data.regs regFp = c.data.regs regFp ∧
    (execs (serPreOffCode off) c).data.regs regSt = c.data.regs regSt ∧
    (execs (serPreOffCode off) c).data.regs regX = c.data.regs regX ∧
    (execs (serPreOffCode off) c).data.mem = c.data.mem := by
  ram_fast [serPreOffCode]

theorem serPreOffCode_safe (w off : ℕ) (c : RCfg)
    (h1 : Fits w off) (h2 : Fits w (c.data.regs regHp + off)) : SafeAll w (serPreOffCode off) c := by
  ram_h [h2] [serPreOffCode, h1, h2]

@[expose] def natSerSufS {S₀ : Sig} {w : ℕ} {enc : EncFn S₀}
    {stk : ℕ} {t : Ty S₀} (extra : ℕ) (S0 : NSerS w enc regLen stk t []) (o : ℕ) : RIs :=
  serPreOffCode (extra + stk) ++ nwSerCodeS S0 regX (o + 3)

@[simp] theorem natSerSufS_length {S₀ : Sig} {w : ℕ} {enc : EncFn S₀}
    {stk : ℕ} {t : Ty S₀} (extra : ℕ) (S0 : NSerS w enc regLen stk t []) (o : ℕ) :
    (natSerSufS extra S0 o).length = 13 + S0.len := by
  simp only [natSerSufS, serPreOffCode, List.length_append, List.length_cons, List.length_nil, nwSerCodeS_length]; pm_omega

theorem qfree_natSerSufS {S₀ : Sig} {w : ℕ} {enc : EncFn S₀}
    {stk : ℕ} {t : Ty S₀} (extra : ℕ) (S0 : NSerS w enc regLen stk t []) (o : ℕ) :
    QFree (natSerSufS extra S0 o) :=
  (qfree_lit rfl).append (CompQuerySer.qfree_nwSerCodeS S0 regX (o + 3))

theorem sp_natSerSufS {S₀ : Sig} {w N : ℕ} {enc : EncFn S₀}
    {stk : ℕ} {t : Ty S₀} (extra : ℕ) (S0 : NSerS w enc regLen stk t []) (o : ℕ)
    (h15 : 15 ≤ N) (hwN : w ≤ N) (ho : extra + stk ≤ N) (hS : SmallP N (S0.code (o + 8))) :
    SmallP N (natSerSufS extra S0 o) := by
  unfold natSerSufS; rw [smallP_append]
  exact ⟨by simp only [serPreOffCode, SmallP, SmallF, and_true]; pm_omega,
    CompQuerySer.sp_nwSerCodeS S0 regX (o + 3) (by pm_omega) hwN (by simpa only [Nat.add_assoc] using hS)⟩

@[expose] def NatSerHaltPreS {S₀ : Sig} (w : ℕ) (enc : EncFn S₀)
    (extra HB Hm tS : ℕ) (t : Ty S₀) (v : t.denote) (c : RCfg) : Prop :=
  Repr w enc HB (c.data.regs regHp + extra) c.data.mem t v (c.data.regs regX) ∧
  HB ≤ c.data.regs regHp ∧ c.data.regs regHp ≤ Hm ∧ Fits w (Hm + tS)

private theorem serKeepN_regFp' : SerKeepN regLen regFp := ⟨nns, fne, fne, fne, fne, fne, fne⟩
private theorem serKeepN_regOut' : SerKeepN regLen regOut := ⟨nns, fne, fne, fne, fne, fne, fne⟩
private theorem serKeepN_regSt' : SerKeepN regLen regSt := ⟨nns, fne, fne, fne, fne, fne, fne⟩

private theorem serHaltPost_mk {S₀ : Sig} {w Hm tS off : ℕ} {St : Ty S₀} {Out : List Bool → St.denote → Prop} {v : St.denote}
    {bs : List Bool} {c c1 c'' : RCfg} (hw : 0 < w)
    (hH : c.data.regs regHp ≤ Hm) (hF : Fits w (Hm + tS)) (hOut : Out bs v)
    (eOut : c1.data.regs regOut = c.data.regs regHp + off) (eC : c1.data.regs regC = c.data.regs regHp + off)
    (eHp : c1.data.regs regHp = c.data.regs regHp) (eFp : c1.data.regs regFp = c.data.regs regFp)
    (eSt : c1.data.regs regSt = c.data.regs regSt)
    (hlenR : c''.data.regs regLen = bs.length) (hHp : c''.data.regs regHp = c1.data.regs regHp)
    (hKeep : ∀ i, SerKeepN regLen i → c''.data.regs i = c1.data.regs i)
    (hW : c''.data.mem = writeWords c''.data.mem (c1.data.regs regC) (packBits w bs))
    (hBel : ∀ a, a < c.data.regs regHp → c''.data.mem a = c.data.mem a)
    (hBnd : off + wordsFor w bs.length ≤ tS) :
    SerHaltPost w tS Out v c c'' ∧
      c''.data.regs regOut + wordsFor w (c''.data.regs regLen) ≤ c.data.regs regHp + tS := by
  have hOutR := hKeep regOut serKeepN_regOut'
  have hwf : wordsFor w bs.length = (packBits w bs).length := (packBits_length hw bs).symm
  refine ⟨⟨?_, by rw [hOutR, eOut, hlenR]; exact fits_mono hF (by pm_omega), hHp.trans eHp,
    (hKeep regFp serKeepN_regFp').trans eFp, (hKeep regSt serKeepN_regSt').trans eSt, hBel,
    by rw [hlenR]; pm_omega⟩, by rw [hOutR, eOut, hlenR]; pm_omega⟩
  simp only [haltOut]; rw [hlenR, hOutR, eOut, ← eC, hW, unpackWords_writeWords_packBits hw]; exact hOut

theorem natSerHaltS_spec_regOut {S₀ : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : EncFn S₀)
    (p : RProg) (o extra stk HB Hm tS : ℕ) {St : Ty S₀}
    (S0 : NSerS w enc regLen stk St []) (Pser : St.denote → Prop) (Out : List Bool → St.denote → Prop)
    (htS : ∀ v, Pser v → extra + stk + (5 + S0.time v + 5) ≤ tS) (hOut : ∀ v, Pser v → Out (S0.bits v) v)
    (hblk : BlockAt p o (natSerSufS extra S0 o)) :
    ∃ (tSH' hw' : ℕ) (gH : RCfg → RCfg),
      tSH' + hw' ≤ 3 + 2 * tS ∧
      BlockSpec (spec := spec) w M p o (natSerSufS extra S0 o).length
        (fun c => ∃ v, Pser v ∧ NatSerHaltPreS w enc extra HB Hm tS St v c)
        (fun c c' => ∀ v, Pser v → NatSerHaltPreS w enc extra HB Hm tS St v c →
          SerHaltPost w hw' Out v c c' ∧
          c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ c.data.regs regHp + tS) tSH'
        (fun c => pure (some (gH c))) := by
  have hserB : BlockAt p (o + 3) (nwSerCodeS S0 regX (o + 3)) := blockAt_cons_right hblk rfl
  obtain ⟨g, hg⟩ : ∃ g : RCfg → RCfg,
      BlockSpec (spec := spec) w M p o (3 + (5 + S0.len + 5))
        (fun c => ∃ hpv : ℕ × { v : St.denote // Pser v }, c.data.regs regHp = hpv.1 ∧ NatSerHaltPreS w enc extra HB Hm tS St hpv.2.1 c)
        (fun c c' => ∀ hpv : ℕ × { v : St.denote // Pser v },
          (c.data.regs regHp = hpv.1 ∧ NatSerHaltPreS w enc extra HB Hm tS St hpv.2.1 c) →
          SerHaltPost w tS Out hpv.2.1 c c' ∧ c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ c.data.regs regHp + tS)
        (3 + tS) (fun c => pure (some (g c))) := by
    refine blockSpec_choose (spec := spec) (V := ℕ × { v : St.denote // Pser v }) (fun ⟨hp0, ⟨v, hvP⟩⟩ => ?_)
    have htv := htS v hvP
    obtain ⟨gS, hS⟩ := nwSer_serFSOK_of (spec := spec) hw regLen_ge13 S0 M p (o + 3) HB (hp0 + extra) regX
      (Keep := SerKeepN regLen) (tS := fun u => 5 + S0.time u + 5)
      (Out := fun n ws u => ws = packBits w (S0.bits u) ∧ n = (S0.bits u).length)
      (fun _ h => h) (fun _ => le_rfl) (fun _ => ⟨rfl, rfl⟩) hserB v
    have h1' : BlockSpec (spec := spec) w M p o 3 (fun c => c.data.regs regHp = hp0 ∧ NatSerHaltPreS w enc extra HB Hm tS St v c)
        (fun c c' => c' = execs (serPreOffCode (extra + stk)) c) 3 (fun c => pure (some (execs (serPreOffCode (extra + stk)) c))) :=
      block_mono (straight_spec (spec := spec) w M p (serPreOffCode (extra + stk)) o hblk.left)
        (fun c _ ⟨_, _, _, hH, hF⟩ => serPreOffCode_safe w (extra + stk) c (fits_mono hF (by pm_omega)) (fits_mono hF (by pm_omega)))
        (fun _ _ _ _ _ h => h) le_rfl
    have h12 := Compile.Templates.Common.det_seq h1' (block_mono hS (fun _ _ h => h) (fun _ _ _ _ _ h => h) (show 5 + S0.time v + 5 ≤ tS by pm_omega)) (by
      rintro c - ⟨hhp0, hr, -, hH, hF⟩ - -; obtain ⟨-, e2, -, -, -, e6, e7⟩ := serPreOffCode_exec (extra + stk) c
      exact ⟨by rw [e6, e7, ← hhp0]; exact hr, by rw [e2, hhp0]; pm_omega, by dsimp only; rw [e2]; exact fits_mono hF (by pm_omega)⟩)
    refine ⟨_, block_mono h12 (fun _ _ h => h) ?_ le_rfl⟩
    rintro c c'' - ⟨_, -, -, hH, hF⟩ - ⟨-, -, ws, ⟨rfl, hlenR⟩, _, hW1, hBelow, -, hHp, -, hKeep⟩
    obtain ⟨e1, e2, e3, e4, e5, -, e7⟩ := serPreOffCode_exec (extra + stk) c
    have := wordsFor_le_self hw (S0.bits v).length; have := S0.bits_le_time v
    exact serHaltPost_mk hw hH hF (hOut v hvP) e1 e2 e3 e4 e5 hlenR hHp hKeep
      (CompQuerySer.mem_eq_writeWords_self hW1) (fun a ha => by rw [hBelow a (by rw [e2]; pm_omega), e7]) (by pm_omega)
  refine ⟨3 + tS, tS, g, by pm_omega, ?_⟩
  rw [natSerSufS_length, show 13 + S0.len = 3 + (5 + S0.len + 5) by pm_omega]
  exact block_mono hg (fun c _ ⟨v, hvP, hSH⟩ => ⟨(c.data.regs regHp, ⟨v, hvP⟩), rfl, hSH⟩)
    (fun c _ _ _ _ hp v hvP hSH => hp (c.data.regs regHp, ⟨v, hvP⟩) ⟨rfl, hSH⟩) le_rfl

private theorem phaseProg_des_blockAt (pc : PhaseCode) (body des glueS : RIs)
    (hpre : pc.pre = des ++ glueS) : BlockAt (phaseProg pc body) 0 des :=
  (show BlockAt (phaseProg pc body) 0 (des ++ (glueS ++ (body ++ (pc.suf ++ ([RAMInstr.halt pc.ptr pc.len] : RIs))))) by
    simp only [phaseProg, hpre, List.append_assoc]; exact blockAt_whole _).left

private theorem phaseProg_serSuf_blockAt (pc : PhaseCode) (body : RProg) {lD lB : ℕ}
    (des glueS glueL serSuf : RIs) (hlD : des.length = lD) (hlB : body.length = lB)
    (hpre : pc.pre = des ++ glueS) (hsuf : pc.suf = glueL ++ serSuf) :
    BlockAt (phaseProg pc body) (lD + glueS.length + lB + glueL.length) serSuf := by
  have h0 : BlockAt (phaseProg pc body) 0 (des ++ (glueS ++ (body ++ (glueL ++ (serSuf ++ ([RAMInstr.halt pc.ptr pc.len] : RIs)))))) := by
    simp only [phaseProg, hpre, hsuf, List.append_assoc]; exact blockAt_whole _
  exact (blockAt_cons_right (blockAt_cons_right (blockAt_cons_right (blockAt_cons_right h0
    (o' := lD) (by pm_omega)) (o' := lD + glueS.length) rfl)
    (o' := lD + glueS.length + lB) (by pm_omega)) (o' := lD + glueS.length + lB + glueL.length) rfl).left

theorem natSerHaltS_spec {S₀ : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : EncFn S₀)
    (p : RProg) (o extra stk HB Hm tS : ℕ) {St : Ty S₀}
    (S0 : NSerS w enc regLen stk St []) (Pser : St.denote → Prop) (Out : List Bool → St.denote → Prop)
    (htS : ∀ v, Pser v → extra + stk + (5 + S0.time v + 5) ≤ tS) (hOut : ∀ v, Pser v → Out (S0.bits v) v)
    (hblk : BlockAt p o (natSerSufS extra S0 o)) :
    ∃ (tSH' hw' : ℕ) (gH : RCfg → RCfg),
      tSH' + hw' ≤ 3 + 2 * tS ∧
      BlockSpec (spec := spec) w M p o (natSerSufS extra S0 o).length
        (fun c => ∃ v, Pser v ∧ NatSerHaltPreS w enc extra HB Hm tS St v c)
        (fun c c' => ∀ v, Pser v → NatSerHaltPreS w enc extra HB Hm tS St v c → SerHaltPost w hw' Out v c c') tSH'
        (fun c => pure (some (gH c))) :=
  let ⟨tSH', hw', gH, hle, hsp⟩ := natSerHaltS_spec_regOut (spec := spec) hw M enc p o extra stk HB Hm tS S0 Pser Out htS hOut hblk
  ⟨tSH', hw', gH, hle, block_mono hsp (fun _ _ h => h) (fun _ _ _ _ _ hp v hv hSH => (hp v hv hSH).1) le_rfl⟩

theorem natDesSerOK_haltVS {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    [BitCodec (WDom I)]
    [BitCodec (WPair I)]
    {w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : EncFn S₀)
    (pc : PhaseCode) (body : RProg) (lB tB lD extra stk HB Hm tD tS : ℕ)
    {Qt St : Ty S₀} (des : RProg) (S0 : NSerS w enc regLen stk St [])
    (glueS glueL : RIs) (hb : ℕ) (hlD : des.length = lD) (hlB : body.length = lB)
    (hpre : pc.pre = des ++ glueS) (hsuf : pc.suf = glueL ++ natSerSufS extra S0 (lD + glueS.length + lB + glueL.length))
    (hptr : pc.ptr = regOut) (hlen : pc.len = regLen)
    (htP : tD + glueS.length ≤ pc.tPre) (htS_suf : glueL.length + (3 + 2 * tS) ≤ pc.tSuf)
    (InD : List Bool → Qt.denote → Prop)
    (hDes : DesOK (spec := wireSpec I) w M enc (phaseProg pc body) 0 lD HB tD Qt InD)
    (Pser : St.denote → Prop) (Out : List Bool → St.denote → Prop)
    (htS : ∀ u, Pser u → extra + stk + (5 + S0.time u + 5) ≤ tS) (hOut : ∀ u, Pser u → Out (S0.bits u) u)
    (snap : RSnap) (bs : List Bool) (c0 : RCfg)
    (hload : ramLoad w snap bs = some c0) (q : Qt.denote) (hq : InD bs q) (hDpre : DesPre w HB tD bs c0)
    {Γ : List (Ty S₀)} (ρ : Env Γ) {t : Ty S₀} {β : Type} (m : t.denote → β)
    (Rel : List Bool × RSnap → β → Prop) (G : t.denote → Prop)
    (hmid : ∀ cD, DesPost w enc HB tD Qt q c0 cD →
      SafeAll w glueS cD ∧ FramePre w enc ρ pc.offs hb pc.dst pc.room tB (execs glueS cD) ∧
      ∀ v c', FrameDiscipline w enc t hb pc.dst pc.room tB (execs glueS cD) v c' → G v →
        SafeAll w glueL c' ∧ ∃ u, Pser u ∧ NatSerHaltPreS w enc extra HB Hm tS St u (execs glueL c') ∧
          ∀ c'', Out (haltOut w regOut regLen c'') u →
            c''.data.regs regHp = (execs glueL c').data.regs regHp →
            c''.data.regs regFp = (execs glueL c').data.regs regFp →
            c''.data.regs regSt = (execs glueL c').data.regs regSt →
            (∀ a, a < (execs glueL c').data.regs regHp → c''.data.mem a = (execs glueL c').data.mem a) →
            Rel (haltOut w regOut regLen c'', haltSnap w regOut regLen c'') (m v)) :
    DesSerOKV I w M enc pc (phaseProg pc body) lB tB snap bs t ρ m Rel G := by
  set P := phaseProg pc body; set oS := lD + glueS.length + lB + glueL.length
  have h0 : BlockAt P 0 (des ++ (glueS ++ (body ++ (glueL ++ (natSerSufS extra S0 oS ++ ([RAMInstr.halt pc.ptr pc.len] : RIs)))))) := by
    simp only [P, phaseProg, hpre, hsuf, oS, List.append_assoc]; exact blockAt_whole _
  have h1 := blockAt_cons_right h0 (o' := lD) (by pm_omega)
  have h3 := blockAt_cons_right (blockAt_cons_right h1 (o' := lD + glueS.length) rfl) (o' := lD + glueS.length + lB) (by pm_omega)
  have h4 := blockAt_cons_right h3 (o' := oS) rfl
  have hpl : pc.pre.length = lD + glueS.length := by rw [hpre, List.length_append, hlD]
  have hsl : pc.suf.length = glueL.length + (natSerSufS extra S0 oS).length := by rw [hsuf, List.length_append]
  obtain ⟨gD, hD⟩ := hDes bs q hq
  have hPre := Compile.Templates.Common.det_seq (o := 0)
    (block_mono hD (Pre' := fun c => c = c0) (fun c _ h => h ▸ hDpre) (fun _ _ _ _ _ h => h) le_rfl)
    (by simpa only [Nat.zero_add] using straight_spec (spec := wireSpec I) w M P glueS lD h1.left) (by rintro c - rfl - hp; exact (hmid _ hp).1)
  obtain ⟨-, hPpost, -⟩ := det_post hPre (ramLoad_pc hload) rfl; obtain ⟨-, hFP, hFD⟩ := hmid _ hPpost
  obtain ⟨tSH', hw', gH, hSH_le, hH⟩ := natSerHaltS_spec (spec := wireSpec I) hw M enc P oS extra stk HB Hm tS S0 Pser Out htS hOut h4.left
  let FD : t.denote → RCfg → Prop := fun v c' => FrameDiscipline w enc t hb pc.dst pc.room tB (execs glueS (gD c0)) v c' ∧ G v
  have hSfx := Compile.Templates.Common.det_seq
    (block_mono (straight_spec (spec := wireSpec I) w M P glueL _ h3.left) (Pre' := fun c => ∃ v, FD v c)
      (fun c _ h => (hFD h.choose c h.choose_spec.1 h.choose_spec.2).1) (fun _ _ _ _ _ h => h) le_rfl) hH
    (by rintro c - ⟨v, hv, hg⟩ - -; obtain ⟨u, hPu, hu, -⟩ := (hFD v c hv hg).2; exact ⟨u, hPu, hu⟩)
  refine ⟨c0, tD + glueS.length, glueL.length + tSH', hw', fun c => execs glueS (gD c), fun c => gH (execs glueL c),
    hb, fun c => ∃ v, FD v c, hload, htP, by pm_omega,
    by rw [hpl]; exact block_mono hPre (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl, hFP,
    by rw [hpl, hsl]; exact block_mono hSfx (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl, ?_⟩
  intro tm htm v c' hpc hv hg; rw [hpl] at hpc
  have hv' := frameDiscipline_mono hv htm
  obtain ⟨-, u, hPu, hSH, hR⟩ := hFD v c' hv' hg
  obtain ⟨-, -, hHpost⟩ := (det_post hSfx (c := c') hpc ⟨v, hv', hg⟩).2
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hHpost u hPu hSH
  exact ⟨⟨v, hv', hg⟩, by rw [hptr, hlen]; exact o2, by rw [hlen]; exact o7, by rw [hptr, hlen]; exact hR _ o1 o3 o4 o5 o6⟩

/-! ### 4.2 Phase Glue, `compPreSumSer`, and `RedCode` / `RedCode2` Bundles -/

@[expose] def pairQLoadCode (dst qSlot : ℕ) : RIs :=
  [.const rD qSlot, .bin .add rD regFp rD, .load rI rD, .const rD dst, .bin .add rD regFp rD, .load regC rD,
   .load rN regC, .const regT 1, .bin .add regC regC regT, .load regSt regC, .store regHp rI,
   .bin .add rD regHp regT, .store rD rN, .copy regX regHp]

@[simp] theorem pairQLoadCode_length (dst qSlot : ℕ) : (pairQLoadCode dst qSlot).length = 14 := rfl

private theorem sp_pairQLoadCode {N dst qSlot : ℕ} (h15 : 15 ≤ N) (hdst : dst ≤ N) (hq : qSlot ≤ N) :
    SmallP N (pairQLoadCode dst qSlot) := by simp only [pairQLoadCode, SmallP, SmallF, true_and, and_true]; pm_omega

private theorem pairQLoadCode_sym (dst qSlot : ℕ) (c : RCfg) :
    let fp := c.data.regs regFp; let hp := c.data.regs regHp; let p := c.data.mem (fp + dst)
    ((execs (pairQLoadCode dst qSlot) c).data.regs regX = hp ∧
      (execs (pairQLoadCode dst qSlot) c).data.regs regSt = c.data.mem (p + 1) ∧
      (execs (pairQLoadCode dst qSlot) c).data.regs regHp = hp ∧
      (execs (pairQLoadCode dst qSlot) c).data.regs regFp = fp ∧
      (execs (pairQLoadCode dst qSlot) c).data.mem =
        Function.update (Function.update c.data.mem hp (c.data.mem (fp + qSlot))) (hp + 1) (c.data.mem p)) ∧
    (∀ w, Fits w (fp + qSlot) → Fits w (fp + dst) → Fits w dst → Fits w qSlot →
      Fits w (p + 1) → Fits w (hp + 1) → SafeAll w (pairQLoadCode dst qSlot) c) ∧
    (∀ B, fp + qSlot < B → fp + dst < B → p + 1 < B → hp + 1 < B →
      InstrsTouchedBelow B (pairQLoadCode dst qSlot) c) := by
  sym_run hsem [pairQLoadCode] (pairQLoadCode dst qSlot); obtain ⟨hr, hm, hs, ht⟩ := hsem c
  exact ⟨⟨by rw [congrFun hr regX]; sym_ev [], by rw [congrFun hr regSt]; sym_ev [],
      by rw [congrFun hr regHp]; sym_ev [], by rw [congrFun hr regFp]; sym_ev [], by rw [hm]; sym_ev []⟩,
    fun w h1 h2 h3 h4 h5 h6 => hs w (by sym_ev []; exact ⟨h6, h5, fits_mono h6 (by pm_omega), h2, h3, h1, h4, trivial⟩),
    fun B h1 h2 h3 h4 => ht B (by sym_ev []; exact ⟨h4, by pm_omega, h3, by pm_omega, h2, h1, trivial⟩)⟩

theorem pairQLoadCode_exec (dst qSlot : ℕ) (c : RCfg) :
    let fp := c.data.regs regFp; let hp := c.data.regs regHp; let p := c.data.mem (fp + dst)
    (execs (pairQLoadCode dst qSlot) c).data.regs regX = hp ∧
    (execs (pairQLoadCode dst qSlot) c).data.regs regSt = c.data.mem (p + 1) ∧
    (execs (pairQLoadCode dst qSlot) c).data.regs regHp = hp ∧
    (execs (pairQLoadCode dst qSlot) c).data.regs regFp = fp ∧
    (execs (pairQLoadCode dst qSlot) c).data.mem =
      Function.update (Function.update c.data.mem hp (c.data.mem (fp + qSlot))) (hp + 1) (c.data.mem p) :=
  (pairQLoadCode_sym dst qSlot c).1

theorem pairQLoadCode_safe (w dst qSlot : ℕ) (c : RCfg)
    (hfpQ : Fits w (c.data.regs regFp + qSlot)) (hfpD : Fits w (c.data.regs regFp + dst))
    (hdst : Fits w dst) (hq : Fits w qSlot) (hp1 : Fits w (c.data.mem (c.data.regs regFp + dst) + 1))
    (hhp1 : Fits w (c.data.regs regHp + 1)) : SafeAll w (pairQLoadCode dst qSlot) c :=
  (pairQLoadCode_sym dst qSlot c).2.1 w hfpQ hfpD hdst hq hp1 hhp1

private theorem upd4_apply (m : ℕ → ℕ) (a b c d hp : ℕ) :
    let m' := Function.update (Function.update (Function.update (Function.update m hp a) (hp + 1) b) (hp + 2) c) (hp + 3) d
    m' hp = a ∧ m' (hp + 1) = b ∧ m' (hp + 2) = c ∧ m' (hp + 3) = d ∧ ∀ z, z < hp → m' z = m z :=
  ⟨by simp only [Function.update_of_ne (by pm_omega : hp ≠ hp + 3), Function.update_of_ne (by pm_omega : hp ≠ hp + 2), Function.update_of_ne (by pm_omega : hp ≠ hp + 1), Function.update_self],
   by simp only [Function.update_of_ne (by pm_omega : hp + 1 ≠ hp + 3), Function.update_of_ne (by pm_omega : hp + 1 ≠ hp + 2), Function.update_self],
   by simp only [Function.update_of_ne (by pm_omega : hp + 2 ≠ hp + 3), Function.update_self], Function.update_self ..,
   fun z hz => by simp only [Function.update_of_ne (by pm_omega : z ≠ hp + 3), Function.update_of_ne (by pm_omega : z ≠ hp + 2), Function.update_of_ne (by pm_omega : z ≠ hp + 1), Function.update_of_ne (by pm_omega : z ≠ hp)]⟩

@[expose] def preQLoadCode (dst : ℕ) : RIs :=
  [.const regT 1, .bin .add rD regFp regT, .load rI rD, .const rD dst, .bin .add rD regFp rD, .load regC rD,
   .load rSB regC, .bin .add regC regC regT, .load regC regC, .load rN regC, .bin .add regC regC regT, .load regSt regC,
   .store regHp rI, .bin .add rD regHp regT, .store rD rN, .bin .add rD rD regT, .store rD rSB, .copy regX rD,
   .bin .add rD rD regT, .store rD regHp]

@[simp] theorem preQLoadCode_length (dst : ℕ) : (preQLoadCode dst).length = 20 := rfl

private theorem preQLoadCode_sym (dst : ℕ) (c : RCfg) :
    let fp := c.data.regs regFp; let hp := c.data.regs regHp; let p := c.data.mem (fp + dst); let q := c.data.mem (p + 1)
    ((execs (preQLoadCode dst) c).data.regs regX = hp + 2 ∧ (execs (preQLoadCode dst) c).data.regs regSt = c.data.mem (q + 1) ∧
      (execs (preQLoadCode dst) c).data.regs regHp = hp ∧ (execs (preQLoadCode dst) c).data.regs regFp = fp ∧
      (execs (preQLoadCode dst) c).data.mem =
        Function.update (Function.update (Function.update (Function.update c.data.mem hp (c.data.mem (fp + 1))) (hp + 1) (c.data.mem q))
          (hp + 2) (c.data.mem p)) (hp + 3) hp) ∧
    (∀ w, Fits w dst → Fits w (fp + 1) → Fits w (fp + dst) → Fits w (p + 1) → Fits w (q + 1) → Fits w (hp + 3) →
      SafeAll w (preQLoadCode dst) c) ∧
    (∀ B, fp + 1 < B → fp + dst < B → p + 1 < B → q + 1 < B → hp + 3 < B →
      InstrsTouchedBelow B (preQLoadCode dst) c) := by
  sym_run hsem [preQLoadCode] (preQLoadCode dst); obtain ⟨hr, hm, hs, ht⟩ := hsem c
  exact ⟨⟨by rw [congrFun hr regX]; sym_ev [Nat.add_assoc], by rw [congrFun hr regSt]; sym_ev [],
      by rw [congrFun hr regHp]; sym_ev [], by rw [congrFun hr regFp]; sym_ev [], by rw [hm]; sym_ev [Nat.add_assoc]⟩,
    fun w hdst hfp1 hfpD hp1 hq1 hhp3 => hs w (by
      sym_ev [Nat.add_assoc]
      exact ⟨hhp3, fits_mono hhp3 (by pm_omega), fits_mono hhp3 (by pm_omega), hq1, hp1, hfpD, hdst, hfp1, fits_mono hhp3 (by pm_omega), trivial⟩),
    fun B hfp1 hfpD hp1 hq1 hhp3 => ht B (by
      sym_ev [Nat.add_assoc]
      exact ⟨hhp3, by pm_omega, by pm_omega, by pm_omega, hq1, by pm_omega, hp1, by pm_omega, hfpD, hfp1, trivial⟩)⟩

@[expose] def sndPrefixCtxSer (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (π : List Bool) :
    NSerS w (aEnc ℓ Pt) regLen 3 (.prod (Sat S ℓ Pt w).Q (prefixCtxT (ℓ := ℓ) (Pt := Pt))) π :=
  (nsersSub (SubNav.root (.prod (Sat S ℓ Pt w).Q (prefixCtxT (ℓ := ℓ) (Pt := Pt))) π (fun _ => True)).snd
    (nsersRaiseStk (Nat.zero_le 3) (NSerS.ofNSerI (prefixCtxSerA (ℓ := ℓ) (Pt := Pt) w (π ++ [true]))))).toNSerS

@[expose] def compPreSumSer (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] :
    NSerS w (aEnc ℓ Pt) regLen 3
      (.sum (.prod (Sat S ℓ Pt w).Q (Sat S ℓ Pt w).R)
            (.prod (Sat S ℓ Pt w).Q (prefixCtxT (ℓ := ℓ) (Pt := Pt)))) [] :=
  nsersBranch regLen_ge13 (nsersPrefixed regLen_ge13 [false] (bhRespPairSer S ℓ w Pt [true]))
    (nsersPrefixed regLen_ge13 [true] (sndPrefixCtxSer S ℓ w Pt [true]))

private theorem sp_compPreSumSer (S : Setup) (ℓ w : ℕ) {N : ℕ} (Pt : Type) [BitCodec Pt]
    (h3 : 3 ≤ N) (o : ℕ) (ho : o + (compPreSumSer S ℓ w Pt).len ≤ N) : SmallP N ((compPreSumSer S ℓ w Pt).code o) := by
  unfold compPreSumSer at ho ⊢
  refine sp_nsersBranch regLen_ge13 _ _ (fun _ hoL => ?_) (fun _ hoR => ?_) o ho
  · simp only [nsersPrefixed] at hoL; simp only [nsersPrefixed, smallP_append]
    exact ⟨sp_wrConstSeq regLen [false] _ (by pm_omega), sp_bhRespPairSer S ℓ w Pt [true] h3 _ (by pm_omega)⟩
  · simp only [nsersPrefixed] at hoR; simp only [nsersPrefixed, smallP_append]
    exact ⟨sp_wrConstSeq regLen [true] _ (by pm_omega), sp_prefixCtxSerA ([true] ++ [true]) _ (by
      dsimp only [sndPrefixCtxSer, NSerSP.toNSerS, nsersSub, nsersRaiseStk, NSerS.ofNSerI, SubNav.root, SubNav.snd] at hoR; pm_omega)⟩

@[expose] def compInitPC (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw : 0 < w)
    (FB HB room xMax lB tD tS : ℕ) (dst : ℕ := 3) : PhaseCode :=
  natInitPC hw FB HB room xMax lB tD tS (unitLayA (ℓ := ℓ) (Pt := Pt)) trivial (unitSerA (ℓ := ℓ) (Pt := Pt) w []) dst

@[expose] def compHandlePC (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w)
    (FB room xMax lB tD tS : ℕ) (dst : ℕ := 3) : PhaseCode where
  pre := bhQueryDesCode S ℓ w Pt hw4 0 ++ stStoreCode FB
  suf := pairQLoadCode dst 1 ++ natSerSufS 2 (bhRespPairSer S ℓ w Pt []) (bhQueryDesLen + 5 + lB + 14)
  ptr := regOut; len := regLen; offs := [0, 1]; dst := dst; room := room; tPre := tD + 5; tSuf := 14 + (3 + 2 * tS); xMax := xMax

@[expose] def compFinishPC (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw : 0 < w)
    (FB room xMax lB tD tS : ℕ) (dst : ℕ := 3) : PhaseCode :=
  natFinishPC hw FB room xMax lB tD tS (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial (boolSerA (ℓ := ℓ) (Pt := Pt) w []) dst

@[expose] def compCdPC (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw : 0 < w)
    (FB room xMax lB tD tS : ℕ) (dst : ℕ := 3) : PhaseCode :=
  natCdPC hw FB room xMax lB tD tS (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial (prefixCtxSerA (ℓ := ℓ) (Pt := Pt) w []) dst

@[expose] def compFin2PC (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw : 0 < w)
    (FB room xMax lB tD tS : ℕ) (dst : ℕ := 3) : PhaseCode :=
  natFin2PC hw FB room xMax lB tD tS (boolPairLayA (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial⟩ (boolSerA (ℓ := ℓ) (Pt := Pt) w []) dst

@[expose] def preQLoadSaveCode (dst : ℕ) : RIs :=
  ([.const regT 1, .bin .add rD regFp regT, .load rI rD, .bin .add rD rD regT, .store rD rI] : RIs) ++ preQLoadCode dst

@[simp] theorem preQLoadSaveCode_length (dst : ℕ) : (preQLoadSaveCode dst).length = 25 := rfl

@[expose] def resQGlue (FB : ℕ) : RIs :=
  (([.const regFp FB, .const regLen 2, .bin .add rD regFp regLen, .load rI rD] : RIs) ++ resGlue FB : RIs) ++
    [.const regLen 3, .bin .add rD regFp regLen, .store rD rI]

@[simp] theorem resQGlue_length (FB : ℕ) : (resQGlue FB).length = 18 := rfl

@[expose] def compPreSaveQPC (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w)
    (FB room xMax lB tD tS : ℕ) (dst : ℕ := 3) : PhaseCode where
  pre := bhQueryDesCode S ℓ w Pt hw4 0 ++ stStoreCode FB
  suf := preQLoadSaveCode dst ++ natSerSufS 4 (compPreSumSer S ℓ w Pt) (bhQueryDesLen + 5 + lB + 25)
  ptr := regOut; len := regLen; offs := [0, 1]; dst := dst; room := room; tPre := tD + 5; tSuf := 25 + (3 + 2 * tS); xMax := xMax

@[expose] def compResPairPC (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw : 0 < w)
    (FB room xMax lB tD tS : ℕ) (dst : ℕ := 4) : PhaseCode where
  pre := ndesPhaseCode w (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial 0 ++ resQGlue FB
  suf := pairQLoadCode dst 3 ++ natSerSufS 2 (bhRespPairSer S ℓ w Pt [])
    (natDesLen (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial + 18 + lB + 14)
  ptr := regOut; len := regLen; offs := [0, 1, 2]; dst := dst; room := room; tPre := tD + 18; tSuf := 14 + (3 + 2 * tS); xMax := xMax

@[expose] def compNatRC {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (hw4 : 4 ≤ w) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I (BhG S ℓ) (Sat S ℓ Pt w) .unit .unit .bool .bool)
    (FB HB xI xS xF tDI tSI tDS tSS tDF tSF : ℕ) (dst : ℕ := 3) : RedCode where
  init := compInitPC ℓ w Pt (by pm_omega) FB HB (compReq E EC R.init) xI (compLen E EC R.init) tDI tSI dst
  step := compHandlePC S ℓ w Pt hw4 FB (compReq E EC R.handle) xS (compLen E EC R.handle) tDS tSS dst
  fin := compFinishPC ℓ w Pt (by pm_omega) FB (compReq E EC R.finish) xF (compLen E EC R.finish) tDF tSF dst

@[expose] def compNatRC2SaveQ {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (hw4 : 4 ≤ w) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I (BhG S ℓ) (Sat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (FB HB xI xP xC xR xO xF tDI tSI tDP tSP tDC tSC tDR tSR tDO tSO tDF tSF : ℕ) : RedCode2 where
  init := compInitPC ℓ w Pt (by pm_omega) FB HB (compReq E EC R.init) xI (compLen E EC R.init) tDI tSI
  pre := compPreSaveQPC S ℓ w Pt hw4 FB (compReq E EC R.handlePre) xP (compLen E EC R.handlePre) tDP tSP
  cd := compCdPC ℓ w Pt (by pm_omega) FB (compReq E EC R.chDone) xC (compLen E EC R.chDone) tDC tSC
  res := compResPairPC S ℓ w Pt (by pm_omega) FB (compReq E EC R.resume) xR (compLen E EC R.resume) tDR tSR
  post := compHandlePC S ℓ w Pt hw4 FB (compReq E EC R.handlePost) xO (compLen E EC R.handlePost) tDO tSO
  fin := compFin2PC ℓ w Pt (by pm_omega) FB (compReq E EC R.finish) xF (compLen E EC R.finish) tDF tSF

/-! ### 4.3 Linear Step Budgets & `InvPQT` / Glue Lemmas -/

theorem bhRespPairSer_tS_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (t : (BhG S ℓ).Domain) (r : (Sat S ℓ Pt w).R.denote) {n : ℕ}
    (hn : (bhEnc S ℓ t
      ((Sat S ℓ Pt w).rdec t r)).length ≤ n) :
    2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time ((Sat S ℓ Pt w).qenc t, r) + 5) ≤ 64 * n + 4820 := by
  have := bhRespPairSer_time_le S ℓ w Pt (π := []) nle t r; pm_omega

theorem compPreSumSer_inl_tS_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (t : (BhG S ℓ).Domain) (r : (Sat S ℓ Pt w).R.denote) {n : ℕ}
    (hn : (bhEnc S ℓ t
      ((Sat S ℓ Pt w).rdec t r)).length ≤ n) :
    4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time (.inl ((Sat S ℓ Pt w).qenc t, r)) + 5) ≤ 64 * n + 4840 := by
  have := bhRespPairSer_time_le S ℓ w Pt (π := [true]) nle t r
  generalize (Sat S ℓ Pt w).qenc t = qt at this ⊢
  dsimp only [compPreSumSer, nsersBranch, nsersPrefixed, List.length_singleton]
  rw [show (navCode ([] : List Bool)).length = 1 from rfl]; pm_omega

theorem compPreSumSer_inr_tS_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (q : (Sat S ℓ Pt w).Q.denote) (ctx : PrefixCtx) :
    4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time (.inr (q, ctx)) + 5) ≤ 37250 := by
  have := prefixCtxSerA_time_le (ℓ := ℓ) (Pt := Pt) w ([true] ++ [true]) ctx nle
  dsimp only [compPreSumSer, sndPrefixCtxSer, NSerSP.toNSerS, nsersBranch, nsersPrefixed,
    nsersSub, nsersRaiseStk, NSerS.ofNSerI, SubNav.root, SubNav.snd, List.length_singleton]
  rw [show (navCode ([] : List Bool)).length = 1 from rfl]; pm_omega

@[expose] def InvPQT (S : Setup) (ℓ w FB HB Δ q₁ q₂ : ℕ) (Pt : Type) [BitCodec Pt]
    (π σ : Ty (atomicSig ℓ Pt)) (t : (BhG S ℓ).Domain) (snap : RSnap)
    (pv : π.denote) (s : σ.denote) : Prop :=
  InvPN w (aEnc ℓ Pt) HB Δ q₁ q₂ π σ snap pv s ∧
  Repr w (aEnc ℓ Pt) HB (snap.data.regs regHp) snap.data.mem
    (Sat S ℓ Pt w).Q ((Sat S ℓ Pt w).qenc t) (snap.data.mem (FB + 2))

private theorem preQSavePfx_facts (_dst : ℕ) (c : RCfg) :
    let Pfx : RIs := [.const regT 1, .bin .add rD regFp regT, .load rI rD, .bin .add rD rD regT, .store rD rI]
    let cS := execs Pfx c
    cS.data.regs regFp = c.data.regs regFp ∧ cS.data.regs regHp = c.data.regs regHp ∧
    cS.data.mem = Function.update c.data.mem (c.data.regs regFp + 2) (c.data.mem (c.data.regs regFp + 1)) :=
  ⟨rfl, rfl, by ram_fast [Nat.add_assoc]⟩

theorem preQLoadSaveCode_exec (dst : ℕ) (c : RCfg) :
    let fp := c.data.regs regFp; let hp := c.data.regs regHp
    let m1 := Function.update c.data.mem (fp + 2) (c.data.mem (fp + 1))
    let p := m1 (fp + dst); let q := m1 (p + 1)
    (execs (preQLoadSaveCode dst) c).data.regs regX = hp + 2 ∧
    (execs (preQLoadSaveCode dst) c).data.regs regSt = m1 (q + 1) ∧
    (execs (preQLoadSaveCode dst) c).data.regs regHp = hp ∧ (execs (preQLoadSaveCode dst) c).data.regs regFp = fp ∧
    (execs (preQLoadSaveCode dst) c).data.mem =
      Function.update (Function.update (Function.update (Function.update m1 hp (m1 (fp + 1))) (hp + 1) (m1 q)) (hp + 2) (m1 p)) (hp + 3) hp := by
  unfold preQLoadSaveCode; rw [Compile.Prims.execs_append]
  obtain ⟨cS, hcS⟩ : ∃ d, execs [.const regT 1, .bin .add rD regFp regT, .load rI rD, .bin .add rD rD regT, .store rD rI] c = d := ⟨_, rfl⟩
  rw [hcS]; obtain ⟨hfp, hhp, hm⟩ := preQSavePfx_facts dst c; rw [hcS] at hfp hhp hm
  have h := (preQLoadCode_sym dst cS).1; dsimp only at h ⊢; rw [hfp, hhp, hm] at h; exact h

theorem preQLoadSaveCode_safe (w dst : ℕ) (c : RCfg)
    (hdst : Fits w dst) (hdst3 : 3 ≤ dst) (hfp2 : Fits w (c.data.regs regFp + 2))
    (hfpD : Fits w (c.data.regs regFp + dst)) (hHB : c.data.regs regFp + dst ≤ c.data.mem (c.data.regs regFp + dst))
    (hp1 : Fits w (c.data.mem (c.data.regs regFp + dst) + 1))
    (hq1 : Fits w (c.data.mem (c.data.mem (c.data.regs regFp + dst) + 1) + 1))
    (hhp3 : Fits w (c.data.regs regHp + 3)) : SafeAll w (preQLoadSaveCode dst) c := by
  obtain ⟨cS, hcS⟩ : ∃ d, execs [.const regT 1, .bin .add rD regFp regT, .load rI rD, .bin .add rD rD regT, .store rD rI] c = d := ⟨_, rfl⟩
  obtain ⟨hfp, hhp, hm⟩ := preQSavePfx_facts dst c; rw [hcS] at hfp hhp hm
  have hp_eq : cS.data.mem (c.data.regs regFp + dst) = c.data.mem (c.data.regs regFp + dst) := by rw [hm, Function.update_of_ne (by pm_omega)]
  have hq_eq : cS.data.mem (c.data.mem (c.data.regs regFp + dst) + 1) = c.data.mem (c.data.mem (c.data.regs regFp + dst) + 1) := by rw [hm, Function.update_of_ne (by pm_omega)]
  have hfp1 : Fits w (c.data.regs regFp + 1) := fits_mono hfp2 (by pm_omega)
  have hfp2' : Fits w (c.data.regs regFp + 1 + 1) := by simpa only [Nat.add_assoc] using hfp2
  have h1 : Fits w 1 := fits_mono hhp3 (by pm_omega)
  unfold preQLoadSaveCode; rw [Compile.Prims.safeAll_append, hcS]
  exact ⟨by ram_h [hfp1, hfp2'] [h1, hfp1, hfp2'],
    (preQLoadCode_sym dst cS).2.1 w hdst (by rw [hfp]; exact hfp1) (by rw [hfp]; exact hfpD)
      (by rw [hfp, hp_eq]; exact hp1) (by rw [hfp, hp_eq, hq_eq]; exact hq1) (by rw [hhp]; exact hhp3)⟩

private theorem resQGlue_sym (FB : ℕ) (c : RCfg) :
    ((execs (resQGlue FB) c).data.regs regFp = FB ∧ (execs (resQGlue FB) c).data.regs regHp = c.data.regs regHp ∧
      (execs (resQGlue FB) c).data.mem =
        Function.update (Function.update (Function.update (Function.update c.data.mem FB
          (c.data.mem (c.data.regs regSt + 1))) (FB + 1) (c.data.mem (c.data.regs regSt))) (FB + 2)
          (c.data.regs regX)) (FB + 3) (c.data.mem (FB + 2))) ∧
    (∀ w, Fits w (FB + 3) → Fits w (c.data.regs regSt + 1) → SafeAll w (resQGlue FB) c) ∧
    (∀ B, c.data.regs regSt + 1 < B → FB + 3 < B → InstrsTouchedBelow B (resQGlue FB) c) := by
  sym_run hsem [resQGlue, resGlue, splitCode, store3Code] (resQGlue FB); obtain ⟨hr, hm, hs, ht⟩ := hsem c
  exact ⟨⟨by rw [congrFun hr regFp]; sym_ev [], by rw [congrFun hr regHp]; sym_ev [], by rw [hm]; sym_ev [Nat.add_assoc]⟩,
    fun w hFB3 hSt1 => hs w (by
      sym_ev [Nat.add_assoc]
      let f := fun {n} (h : n ≤ FB + 3) => fits_mono hFB3 h
      exact ⟨hFB3, f (by pm_omega), f (by pm_omega), f (by pm_omega), f (by pm_omega), f (by pm_omega), hSt1, f (by pm_omega), f (by pm_omega), f (by pm_omega), f (by pm_omega), trivial⟩),
    fun B hSt1 hFB3 => ht B (by sym_ev [Nat.add_assoc]; exact ⟨hFB3, by pm_omega, by pm_omega, by pm_omega, by pm_omega, hSt1, by pm_omega, trivial⟩)⟩

theorem resQGlue_exec (FB : ℕ) (c : RCfg) :
    (execs (resQGlue FB) c).data.regs regFp = FB ∧ (execs (resQGlue FB) c).data.regs regHp = c.data.regs regHp ∧
    (execs (resQGlue FB) c).data.mem =
      Function.update (Function.update (Function.update (Function.update c.data.mem FB
        (c.data.mem (c.data.regs regSt + 1))) (FB + 1) (c.data.mem (c.data.regs regSt))) (FB + 2)
        (c.data.regs regX)) (FB + 3) (c.data.mem (FB + 2)) :=
  (resQGlue_sym FB c).1

theorem resQGlue_safe (w FB : ℕ) (c : RCfg)
    (hFB3 : Fits w (FB + 3)) (hSt1 : Fits w (c.data.regs regSt + 1)) : SafeAll w (resQGlue FB) c :=
  (resQGlue_sym FB c).2.1 w hFB3 hSt1

/-! ### 4.4 `NoHalt`, `QFree`, Static Code Lengths (`≤ 14000`), `wideSum N₀`, and `PCCaps` -/

private theorem nsersBranch_len_le {S₀ : Sig} {w stk : ℕ} {enc : EncFn S₀}
    {t u : Ty S₀} {π : List Bool} (A : NSerS w enc regLen stk t (π ++ [true])) (B : NSerS w enc regLen stk u (π ++ [true]))
    {la lb : ℕ} (ha : A.len ≤ la) (hb : B.len ≤ lb) : (nsersBranch regLen_ge13 A B).len ≤ 2 * π.length + 4 + la + lb := by
  have := navCode_length_le π; simp only [nsersBranch]; pm_omega

private theorem encode_nat_le10_len {n : ℕ} (hn : n ≤ 10) : (bEnc n).length ≤ 10 := by
  rw [encode_nat_length_eq]; have := (natToBits_length_le_iff n 4).2 (by pm_omega); pm_omega

private theorem idxFlatArmS_len_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (idx : ℕ) (hidx : idx ≤ 10) (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t) (π : List Bool) :
    (idxFlatArmS (ℓ := ℓ) (Pt := Pt) w idx t ht (π := π)).len ≤ 120 + flatSerLenB t π.length := by
  have := flatSer_len_le_B (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t ht π; have := encode_nat_le10_len hidx
  simp only [idxFlatArmS, nsersRaiseStk, NSerS.ofNSerI, nserPrefixed]; pm_omega

private theorem keyIndRSerFull_len_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {π : List Bool} (hπ : π.length ≤ 5) :
    (keyIndRSerFull (ℓ := ℓ) (Pt := Pt) w π).len ≤ 4300 := by
  let π9 := π ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true]
  have hd9 : (dhSecretsArmS (ℓ := ℓ) (Pt := Pt) w (π := π9)).len ≤ 650 := by
    have := encode_nat_le10_len (n := 9) nle
    have hnt := noTblSer_len (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (dhSecretsT (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial, trivial, trivial⟩ π9
    have c1 := nav_app_leA π9 [false]; have c2 := nav_app_leA (π9 ++ [true]) [false]
    have c3 := nav_app_leA (π9 ++ [true] ++ [true]) [false]; have c4 := nav_app_leA (π9 ++ [true] ++ [true]) [true]
    have hπ9 : π9.length = π.length + 10 := by simp only [π9, List.length_append, List.length_singleton]
    simp only [List.length_append, List.length_cons, List.length_nil, hπ9] at c1 c2 c3 c4
    simp only [dhSecretsArmS, nsersPrefixed]; rw [hnt]
    simp only [noTblLen, show (navCode ([] : List Bool)).length = 1 from rfl]; pm_omega
  unfold keyIndRSerFull
  refine le_trans (nsersBranch_len_le _ _ (idxFlatArmS_len_le 0 nle _ _ _)
    (nsersBranch_len_le _ _ (idxFlatArmS_len_le 1 nle _ _ _)
    (nsersBranch_len_le _ _ (idxFlatArmS_len_le 2 nle _ _ _)
    (nsersBranch_len_le _ _ (idxFlatArmS_len_le 3 nle _ _ _)
    (nsersBranch_len_le _ _ (idxFlatArmS_len_le 4 nle _ _ _)
    (nsersBranch_len_le _ _ (idxFlatArmS_len_le 5 nle _ _ _)
    (nsersBranch_len_le _ _ (idxFlatArmS_len_le 6 nle _ _ _)
    (nsersBranch_len_le _ _ (idxFlatArmS_len_le 7 nle _ _ _)
    (nsersBranch_len_le _ _ (idxFlatArmS_len_le 8 nle _ _ _)
    (nsersBranch_len_le _ _ hd9 (idxFlatArmS_len_le 10 nle _ _ _))))))))))) ?_
  simp only [List.length_append, List.length_singleton, flatSerLenB]; pm_omega

theorem bhRespPairSer_len_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] {π : List Bool} (hπ : π.length ≤ 1) :
    (bhRespPairSer S ℓ w Pt π).len ≤ 6200 := by
  have he0 := encode_nat_le10_len (n := 0) nle
  have hO : ∀ (t : Ty (atomicSig ℓ Pt)) (ht : t.NoTbl) (p0 : List Bool) (C : ℕ),
      noTblLen (.opt t) p0 ≤ C → (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt t) ht p0).len ≤ C :=
    fun t ht p0 _ hC => (noTblSer_len (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt t) ht p0).symm ▸ hC
  have hO1 : ∀ (t : Ty (atomicSig ℓ Pt)) (ht : t.NoTbl) (p0 : List Bool), p0.length ≤ 5 →
      (t = .nat ∨ t = B 32 ∨ t = GhostStT) → (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt t) ht p0).len ≤ 130 := by
    rintro t ht p0 hp (rfl | rfl | rfl) <;>
      exact hO _ ht p0 130 (by have c1 := navCode_length_le p0; have c2 := nav_app_leA p0 [false]; simp only [noTblLen, List.length_singleton] at c2 ⊢; pm_omega)
  unfold bhRespPairSer
  dsimp +zeta only [NSerSP.toNSerS, nsersCaseSub, nsersSub, nsersRaiseStk, nsersConst, NSerS.ofNSerI, nserConst,
    SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr]
  have hn : ∀ s : List Bool, (navCode (π ++ s)).length ≤ 2 * π.length + 2 * s.length + 1 := fun s => nav_app_leA π s
  have h01 := hn [false]; have h02 := hn [false, true]; have h03 := hn [true]; have h04 := hn [true, true]
  have h05 := hn [false, true, true]; have h06 := hn [false, true, true, true]
  have h07 := hn [false, true, true, true, true]; have h08 := hn [false, true, true, true, true, true]
  have hki := keyIndRSerFull_len_le (ℓ := ℓ) (w := w) (Pt := Pt) (π := π ++ [true] ++ [true] ++ [true]) (by simp only [List.length_append, List.length_singleton]; pm_omega)
  have hnat := hO1 .nat trivial (π ++ [true] ++ [true] ++ [true]) (by simp only [List.length_append, List.length_singleton]; pm_omega) (Or.inl rfl)
  have hb32 := hO1 (B 32) trivial (π ++ [true] ++ [true] ++ [false]) (by simp only [List.length_append, List.length_singleton]; pm_omega) (Or.inr (Or.inl rfl))
  have hgst := hO1 GhostStT trivial (π ++ [true] ++ [true] ++ [true] ++ [true]) (by simp only [List.length_append, List.length_singleton]; pm_omega) (Or.inr (Or.inr rfl))
  have hrr := hO (recvResultT (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial, trivial, trivial⟩ (π ++ [true] ++ [true] ++ [true] ++ [false]) 470 (by
    let p0 := π ++ [true] ++ [true] ++ [true] ++ [false]
    have c0 := navCode_length_le p0; have c1 := nav_app_leA p0 [false]; have c6 := nav_app_leA p0 [false, true, false]
    have c7 := nav_app_leA p0 [false, true, true, false]; have c8 := nav_app_leA p0 [false, true, true, true]
    have c9 := nav_app_leA p0 [false, true, true, true, false]
    simp only [p0, noTblLen, List.append_assoc, List.cons_append, List.nil_append, List.length_append, List.length_cons, List.length_nil] at c0 c1 c6 c7 c8 c9 ⊢; pm_omega)
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_cons, List.length_nil] at h01 h02 h03 h04 h05 h06 h07 h08 hki hnat hb32 hrr hgst ⊢; pm_omega

theorem prefixCtxSerA_len_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {π : List Bool} (hπ : π.length ≤ 2) :
    (prefixCtxSerA (ℓ := ℓ) (Pt := Pt) w π).len ≤ 150 := by
  have := flatSer_len_le_B (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (prefixCtxT (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial, trivial⟩ π
  simp only [prefixCtxSerA, prefixCtxT, BV256, flatSerLenB] at this ⊢; pm_omega

theorem compPreSumSer_len_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] : (compPreSumSer S ℓ w Pt).len ≤ 6400 := by
  have h1 := bhRespPairSer_len_le S ℓ w Pt (π := [true]) nle
  have h2 := prefixCtxSerA_len_le (ℓ := ℓ) (Pt := Pt) (w := w) (π := [true] ++ [true]) nle
  exact le_trans (nsersBranch_len_le _ _
    (show (nsersPrefixed regLen_ge13 [false] (bhRespPairSer S ℓ w Pt [true])).len ≤ 6212 by simp only [nsersPrefixed, List.length_singleton]; pm_omega)
    (show (nsersPrefixed regLen_ge13 [true] (sndPrefixCtxSer S ℓ w Pt [true])).len ≤ 162 by
      simp only [nsersPrefixed, sndPrefixCtxSer, NSerSP.toNSerS, nsersSub, nsersRaiseStk, NSerS.ofNSerI, SubNav.root, SubNav.snd, List.length_singleton]; pm_omega)) nle

private theorem wideBits_const_zero {N₀ : ℕ} {r : Fin numRegs} {v : ℕ} (h15 : 15 ≤ N₀) (hv : v ≤ N₀) :
    wideBits N₀ (.const r v) = 0 :=
  Compile.CodeSize.wideBits_eq_zero (Compile.CodeSizeCompile.instrFieldsLe_of_smallF h15 (by simp only [SmallF]; pm_omega))

private theorem wideSum_stStore' {N₀ FB : ℕ} (hN : 15 ≤ N₀) : wideSum N₀ (stStoreCode FB) = wideBits N₀ (.const regFp FB) := by
  change wideSum N₀ (.const regFp FB :: [.store regFp regSt, .const regT 1, .bin .add regT regFp regT, .store regT regX]) = _
  rw [wideSum_cons, ws_sp0 hN _ (sp15 hN), Nat.add_zero]

private theorem wideSum_resQGlue' {N₀ FB : ℕ} (hN : 15 ≤ N₀) : wideSum N₀ (resQGlue FB) = 2 * wideBits N₀ (.const regFp FB) := by
  unfold resQGlue resGlue store3Code
  rw [wideSum_append, wideSum_append, wideSum_append,
    show ([.const regFp FB, .const regLen 2, .bin .add rD regFp regLen, .load rI rD] : RIs) =
      .const regFp FB :: [.const regLen 2, .bin .add rD regFp regLen, .load rI rD] from rfl,
    wideSum_cons, ws_sp0 hN _ (sp15 hN), Nat.add_zero, ws_sp0 hN (splitCode regSt) (sp15 hN), zero_add,
    wideSum_cons, ws_sp0 hN _ (sp15 hN), Nat.add_zero, ws_sp0 hN _ (sp15 hN), Nat.add_zero]; pm_omega

private theorem bhPhasePC_size_wide {S : Setup} {ℓ w N₀ FB : ℕ} {Pt : Type} [BitCodec Pt]
    (hw4 : 4 ≤ w) (h512 : 512 ≤ N₀) (hwN : w ≤ N₀) {pc : PhaseCode}
    (hpre : pc.pre = bhQueryDesCode S ℓ w Pt hw4 0 ++ stStoreCode FB)
    (hlen : pc.pre.length + pc.suf.length ≤ 16000) (hsuf : SmallP N₀ pc.suf)
    (ho : bhQueryDesLen ≤ N₀) (hoffs : ∀ k ∈ pc.offs, k ≤ 2) (hqfS : QFree pc.suf) :
    pc.pre.length + pc.suf.length ≤ 16000 ∧
    wideSum N₀ pc.pre + wideSum N₀ pc.suf = 3 * wideBits N₀ (.const rN (8 * ℓ)) + wideBits N₀ (.const regFp FB) ∧
    (∀ k ∈ pc.offs, k ≤ 2) ∧ QFree pc.pre ∧ QFree pc.suf :=
  ⟨hlen, by rw [wideSum_of_smallP (by pm_omega) hsuf, Nat.add_zero, hpre, wideSum_append,
      bhQueryDesCode_wideSum hw4 h512 hwN (by pm_omega), wideSum_stStore' (by pm_omega)],
   hoffs, hpre ▸ (bhQueryDesCode_qfree S ℓ w Pt hw4 0).append (qfree_lit rfl), hqfS⟩

theorem compHandlePC_size_wide (S : Setup) (ℓ w N₀ : ℕ) (Pt : Type) [BitCodec Pt]
    (hw4 : 4 ≤ w) (h512 : 512 ≤ N₀) (hwN : w ≤ N₀) (FB room xMax lB tD tS : ℕ) {dst : ℕ} (hdst : dst ≤ N₀)
    (hend : bhQueryDesLen + 5 + lB + 14 + (13 + (bhRespPairSer S ℓ w Pt []).len) ≤ N₀) :
    let pc := compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst
    pc.pre.length + pc.suf.length ≤ 16000 ∧
    wideSum N₀ pc.pre + wideSum N₀ pc.suf = 3 * wideBits N₀ (.const rN (8 * ℓ)) + wideBits N₀ (.const regFp FB) ∧
    (∀ k ∈ pc.offs, k ≤ 2) ∧ QFree pc.pre ∧ QFree pc.suf := by
  have hsL := bhRespPairSer_len_le S ℓ w Pt (π := []) nle
  exact bhPhasePC_size_wide hw4 h512 hwN rfl
    (by simp only [compHandlePC, List.length_append, bhQueryDesCode_length, stStoreCode, pairQLoadCode_length, natSerSufS_length, List.length_cons, List.length_nil]; unfold bhQueryDesLen; pm_omega)
    (by unfold compHandlePC; rw [smallP_append]; exact ⟨sp_pairQLoadCode (by pm_omega) hdst (by pm_omega),
          sp_natSerSufS 2 (bhRespPairSer S ℓ w Pt []) _ (by pm_omega) hwN (by pm_omega) (sp_bhRespPairSer S ℓ w Pt [] (by pm_omega) _ (by pm_omega))⟩)
    (by pm_omega) (fun k hk => by simp only [compHandlePC, List.mem_cons, List.not_mem_nil, or_false] at hk; pm_omega) ((qfree_lit rfl).append (qfree_natSerSufS 2 (bhRespPairSer S ℓ w Pt []) _))

theorem pcCaps_of_bhPhase_wide {N₀ cP ℓ FB : ℕ} {pc : PhaseCode} (h15 : 15 ≤ N₀) (hFB : FB ≤ N₀) (hℓ : 8 * ℓ ≤ N₀)
    (hlen : pc.pre.length + pc.suf.length ≤ cP)
    (hw : wideSum N₀ pc.pre + wideSum N₀ pc.suf = 3 * wideBits N₀ (.const rN (8 * ℓ)) + wideBits N₀ (.const regFp FB))
    (hoffs : ∀ k ∈ pc.offs, k ≤ 2) : PCCaps N₀ cP pc :=
  ⟨hlen, by rw [hw, wideBits_const_zero h15 hℓ, wideBits_const_zero h15 hFB], fun k hk => le_trans (hoffs k hk) (by pm_omega)⟩

theorem compPreSaveQPC_size_wide (S : Setup) (ℓ w N₀ : ℕ) (Pt : Type) [BitCodec Pt]
    (hw4 : 4 ≤ w) (h512 : 512 ≤ N₀) (hwN : w ≤ N₀) (FB room xMax lB tD tS : ℕ) {dst : ℕ} (hdst : dst ≤ N₀)
    (hend : bhQueryDesLen + 5 + lB + 25 + (13 + (compPreSumSer S ℓ w Pt).len) ≤ N₀) :
    let pc := compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst
    pc.pre.length + pc.suf.length ≤ 16000 ∧
    wideSum N₀ pc.pre + wideSum N₀ pc.suf = 3 * wideBits N₀ (.const rN (8 * ℓ)) + wideBits N₀ (.const regFp FB) ∧
    (∀ k ∈ pc.offs, k ≤ 2) ∧ QFree pc.pre ∧ QFree pc.suf := by
  have hsL := compPreSumSer_len_le S ℓ w Pt
  exact bhPhasePC_size_wide hw4 h512 hwN rfl
    (by simp only [compPreSaveQPC, List.length_append, bhQueryDesCode_length, stStoreCode, preQLoadSaveCode, preQLoadCode, natSerSufS_length, List.length_cons, List.length_nil]; unfold bhQueryDesLen; pm_omega)
    (by unfold compPreSaveQPC; rw [smallP_append]
        exact ⟨by simp only [preQLoadSaveCode, preQLoadCode, smallP_append, SmallP, SmallF, true_and, and_true]; pm_omega,
          sp_natSerSufS 4 (compPreSumSer S ℓ w Pt) _ (by pm_omega) hwN (by pm_omega) (sp_compPreSumSer S ℓ w Pt (by pm_omega) _ (by pm_omega))⟩)
    (by pm_omega) (fun k hk => by simp only [compPreSaveQPC, List.mem_cons, List.not_mem_nil, or_false] at hk; pm_omega) ((qfree_lit rfl).append (qfree_natSerSufS 4 (compPreSumSer S ℓ w Pt) _))

theorem compResPairPC_size_wide (S : Setup) (ℓ w N₀ : ℕ) (Pt : Type) [BitCodec Pt]
    (hw : 0 < w) (h15 : 15 ≤ N₀) (hwN : w ≤ N₀) (FB room xMax lB tD tS : ℕ) {dst : ℕ} (hdst : dst ≤ N₀)
    (hend : 30 + 18 + lB + 14 + (13 + (bhRespPairSer S ℓ w Pt []).len) ≤ N₀) :
    let pc := compResPairPC S ℓ w Pt hw FB room xMax lB tD tS dst
    pc.pre.length + pc.suf.length ≤ 14000 ∧ wideSum N₀ pc.pre + wideSum N₀ pc.suf = 2 * wideBits N₀ (.const regFp FB) ∧
    (∀ k ∈ pc.offs, k ≤ 2) ∧ QFree pc.pre ∧ QFree pc.suf := by
  have hdEq : natDesLen (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial = 30 := by
    rw [natDesLen_eq (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl]; rfl
  have hdes : SmallP N₀ (ndesPhaseCode w (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial 0) :=
    sp_ndesPhaseCode (aEnc ℓ Pt) hw hwN (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl
      (by change 1 ≤ N₀; pm_omega) 0 (by change 0 + 30 ≤ N₀; pm_omega)
  have hsL := bhRespPairSer_len_le S ℓ w Pt (π := []) nle
  have hsuf : SmallP N₀ (compResPairPC S ℓ w Pt hw FB room xMax lB tD tS dst).suf := by
    unfold compResPairPC; rw [smallP_append, hdEq]
    exact ⟨sp_pairQLoadCode h15 hdst (by pm_omega), sp_natSerSufS 2 (bhRespPairSer S ℓ w Pt []) _ h15 hwN (by pm_omega)
      (sp_bhRespPairSer S ℓ w Pt [] (by pm_omega) _ (by pm_omega))⟩
  have hqf_des : QFree (ndesPhaseCode w (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial 0) :=
    (qfree_lit rfl).append ((qfree_nwP w _ _).append (((ndes w (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial).qfree _).append (qfree_lit rfl)))
  refine ⟨by simp only [compResPairPC, List.length_append, ndesPhaseCode_len_eq (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl,
      resQGlue, resGlue, splitCode, store3Code, pairQLoadCode_length, natSerSufS_length, boolLayA_phaseDesLen, List.length_cons, List.length_nil]; pm_omega,
    by rw [wideSum_of_smallP h15 hsuf, Nat.add_zero]; unfold compResPairPC; dsimp only
       rw [wideSum_append, wideSum_of_smallP h15 hdes, zero_add, wideSum_resQGlue' h15],
    fun k hk => by simp only [compResPairPC, List.mem_cons, List.not_mem_nil, or_false] at hk; pm_omega, hqf_des.append (qfree_lit rfl),
    (qfree_lit rfl).append (qfree_natSerSufS 2 (bhRespPairSer S ℓ w Pt []) _)⟩

theorem pcCaps_of_resPair_wide {N₀ cP FB : ℕ} {pc : PhaseCode} (h15 : 15 ≤ N₀) (hFB : FB ≤ N₀)
    (hlen : pc.pre.length + pc.suf.length ≤ cP)
    (hw : wideSum N₀ pc.pre + wideSum N₀ pc.suf = 2 * wideBits N₀ (.const regFp FB))
    (hoffs : ∀ k ∈ pc.offs, k ≤ 2) : PCCaps N₀ cP pc :=
  ⟨hlen, by rw [hw, wideBits_const_zero h15 hFB], fun k hk => le_trans (hoffs k hk) (by pm_omega)⟩

/-! ## 4.5 `BlockTouched`, `DesSerOKT`/`DesSerOKGT`, `phaseProg_touched_where`, and `_strong` Phase Theorems -/

/-! ### 1. `nserConst_t`, `NSerST`, `NSerSPT`, and Concrete `*_t` Instances -/

theorem nserConst_t {S₀ : Sig} {w : ℕ} {enc : EncFn S₀}
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (t : Ty S₀) (bs π : List Bool) :
    NSerIT (nserConst (w := w) (enc := enc) h13 t bs π) :=
  Compile.Touched.NativePhase.nserConst_t h13 t bs π

private theorem flatSer_t {S₀ : Sig} [SigCodec S₀] {w : ℕ} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S₀) (ht : tyFlat t) (π : List Bool), NSerIT (flatSer (w := w) h13 t ht π)
  | .base b, _, π => nserBase_t h13 b π | .unit, _, π => nserUnit_t π
  | .bool, _, π => nserBool_t h13 π | .nat, _, π => nserNat_t h13 π
  | .opt t, ht, π => nserOpt_t h13 (flatSer_t h13 t ht (π ++ [false]))
  | .prod t u, ht, π => nserProd_t h13 (flatSer_t h13 t ht.1 (π ++ [false])) (flatSer_t h13 u ht.2 (π ++ [true]))
  | .sum t u, ht, π => nserSum_t h13 (flatSer_t h13 t ht.1 (π ++ [true])) (flatSer_t h13 u ht.2 (π ++ [true]))
  | .list _, ht, _ | .tbl _, ht, _ => ht.elim

section NSerSTSec
variable {S₀ : Sig} {w : ℕ} {enc : EncFn S₀} {lenR : Fin numRegs}

theorem nsersRaiseStk_t {stk stk' : ℕ} {t : Ty S₀} {π : List Bool} (hs : stk ≤ stk')
    {A : NSerS w enc lenR stk t π} (hA : NSerST A) : NSerST (nsersRaiseStk hs A) :=
  fun M p o hb H R v acc hc => (hA M p o hb H R v acc hc).mono (fun _ _ h => h.mono_stk hs) (fun _ _ _ => le_rfl)

theorem nsersConst_t (stk : ℕ) (h13 : 13 ≤ lenR.val) (t : Ty S₀) (bs π : List Bool) :
    NSerST (nsersConst (w := w) (enc := enc) stk h13 t bs π) :=
  nsersRaiseStk_t (Nat.zero_le stk) (CompQuerySer.NSerS.ofNSerI_t (nserConst_t h13 t bs π))

private theorem nsersBranch_t {stk : ℕ} {t u : Ty S₀} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerS w enc lenR stk t (π ++ [true])} {B : NSerS w enc lenR stk u (π ++ [true])}
    (hA : NSerST A) (hB : NSerST B) : NSerST (nsersBranch h13 A B) := by
  intro ι spec _ _ M p o hb H R v acc hc
  cases v with
  | inl a => exact (navLoadIte_detBG (spec := spec) (T := .sum t u) (v := .inl a) h13 true false B.code A.code B.code_length A.code_length hc
      (fun _ hc' => ⟨hc'.navIn, hc'.repr.2.2.1, hc'.repr.2.2.2.1⟩) (fun oA hArm =>
        let ⟨g, h2⟩ := hA.detBT (spec := spec) M p oA hb H R a acc hArm
        ⟨g, h2.mono (fun _ hc' => nserPreS_sum hc') (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) le_rfl⟩)).choose_spec.toBlockTouched
  | inr b => exact (navLoadIte_detBG (spec := spec) (T := .sum t u) (v := .inr b) h13 true true B.code A.code B.code_length A.code_length hc
      (fun _ hc' => ⟨hc'.navIn, hc'.repr.2.2.1, hc'.repr.2.2.2.1⟩) (fun oA hArm =>
        let ⟨g, h2⟩ := hB.detBT (spec := spec) M p oA hb H R b acc hArm
        ⟨g, h2.mono (fun _ hc' => nserPreS_sum hc') (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) le_rfl⟩)).choose_spec.toBlockTouched

@[expose] def NSerSPT {stk : ℕ} {T : Ty S₀} {π : List Bool} {P : T.denote → Prop} (A : NSerSP w enc lenR stk T π P) : Prop :=
  ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RProg)
    (o hb H R : ℕ) (v : T.denote) (hv : P v) (acc : List Bool),
    BlockAt p o (A.code o) →
    BlockTouched (spec := spec) w M p o A.len (NSerPreS w enc lenR stk hb H R T v π acc (A.bits v hv).length)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits v hv).length))

theorem NSerSP.toNSerS_t {stk : ℕ} {T : Ty S₀} {π : List Bool} {A : NSerSP w enc lenR stk T π (fun _ => True)} (hA : NSerSPT A) :
    NSerST A.toNSerS := fun M p o hb H R v acc hc => hA M p o hb H R v trivial acc hc

theorem nsersSub_t {stk : ℕ} {T subT : Ty S₀} {π : List Bool} {P : T.denote → Prop}
    (F : SubNav w enc T π P subT) {A : NSerS w enc lenR stk subT F.πs} (hA : NSerST A) :
    NSerSPT (nsersSub F A) := fun M p o hb H R v hv acc hc =>
  (hA M p o hb H R (F.proj v hv) acc hc).mono (fun c _ hc' =>
    let ⟨hn', hr'⟩ := F.valid hb H c.data.mem R v hv hc'.navIn hc'.repr
    ⟨hc'.wrPre, hc'.root, hc'.hpLeC, hn', hr'⟩) (fun _ _ _ => le_rfl)

theorem nsersCaseSub_t {stk : ℕ} {T A B : Ty S₀} {π : List Bool} {P : T.denote → Prop}
    (h13 : 13 ≤ lenR.val) (F : SubNav w enc T π P (.sum A B))
    {onInl : NSerSP w enc lenR stk T π (fun v => DepAnd (P v) (fun hv => IsInl (F.proj v hv)))}
    {onInr : NSerSP w enc lenR stk T π (fun v => DepAnd (P v) (fun hv => IsInr (F.proj v hv)))}
    (hInl : NSerSPT onInl) (hInr : NSerSPT onInr) : NSerSPT (nsersCaseSub h13 F onInl onInr) := by
  intro ι spec _ _ M p o hb H R v hv acc hc
  have arm : ∀ {isR : Bool} {P' : T.denote → Prop} (S' : NSerSP w enc lenR stk T π P') (hS' : NSerSPT S')
      (hv' : P' v) (hbits : (nsersCaseSub h13 F onInl onInr).bits v hv = S'.bits v hv')
      (hnav : ∀ c, NSerPreS w enc lenR stk hb H R T v π acc ((nsersCaseSub h13 F onInl onInr).bits v hv).length c →
        NavIn c.data.mem H R F.πs ∧ navFrom c.data.mem R F.πs + 2 ≤ H ∧
        c.data.mem (navFrom c.data.mem R F.πs) = if isR then 1 else 0)
      (hArmEq : ∀ oA, BlockAt p oA (if isR then onInr.code oA else onInl.code oA) → BlockAt p oA (S'.code oA))
      (hLenEq : S'.len = if isR then onInr.len else onInl.len),
      BlockTouched (spec := spec) w M p o (nsersCaseSub h13 F onInl onInr).len
        (NSerPreS w enc lenR stk hb H R T v π acc ((nsersCaseSub h13 F onInl onInr).bits v hv).length)
        (fun c => c.data.regs rC + wordsFor w (acc.length + ((nsersCaseSub h13 F onInl onInr).bits v hv).length)) :=
    fun S' hS' hv' hbits hnav hArmEq hLenEq =>
      (navLoadIte_detBG (spec := spec) h13 true _ onInr.code onInl.code onInr.code_length onInl.code_length hc hnav
        (fun oA hArm => by
          obtain ⟨g, hd⟩ := S'.ok (spec := spec) M p oA hb H R v hv' acc (hArmEq oA hArm)
          exact ⟨g, (DetBT.len_eq (DetBT.of_detB_blockTouched hd (hS' (spec := spec) M p oA hb H R v hv' acc (hArmEq oA hArm))) hLenEq).mono
            (fun _ hc' => hbits ▸ hc') (fun _ _ _ hq => hbits ▸ hq) (fun _ _ _ => by rw [hbits]) le_rfl⟩)).choose_spec.toBlockTouched
  rcases (by cases F.proj v hv with | inl a => exact Or.inl ⟨a, rfl⟩ | inr b => exact Or.inr ⟨b, rfl⟩ :
      (∃ a, F.proj v hv = .inl a) ∨ (∃ b, F.proj v hv = .inr b)) with ⟨_, hfv⟩ | ⟨_, hfv⟩
  · exact arm (isR := false) onInl hInl ⟨hv, hfv ▸ trivial⟩ (sumDispatch_inl hfv _ _)
      (fun c hc' => by obtain ⟨hn', hr'⟩ := F.valid hb H c.data.mem R v hv hc'.navIn hc'.repr; rw [hfv] at hr'; exact ⟨hn', hr'.2.2.1, hr'.2.2.2.1⟩)
      (fun _ h => h) rfl
  · exact arm (isR := true) onInr hInr ⟨hv, hfv ▸ trivial⟩ (sumDispatch_inr hfv _ _)
      (fun c hc' => by obtain ⟨hn', hr'⟩ := F.valid hb H c.data.mem R v hv hc'.navIn hc'.repr; rw [hfv] at hr'; exact ⟨hn', hr'.2.2.1, hr'.2.2.2.1⟩)
      (fun _ h => h) rfl

end NSerSTSec

theorem idxFlatArmS_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w idx : ℕ) (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t) {π : List Bool} :
    NSerST (idxFlatArmS (ℓ := ℓ) (Pt := Pt) w idx t ht (π := π)) :=
  nsersRaiseStk_t (Nat.zero_le 3) (CompQuerySer.NSerS.ofNSerI_t (nserPrefixed_t regLen_ge13 (bEnc idx) (flatSer_t regLen_ge13 t ht π)))

theorem dhSecretsArmS_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) {π : List Bool} :
    NSerST (dhSecretsArmS (ℓ := ℓ) (Pt := Pt) w (π := π)) :=
  nsersPrefixed_t regLen_ge13 (bEnc (9 : ℕ))
    (noTblSer_t regLen_ge13 (dhSecretsT (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial, trivial, trivial⟩ π)

theorem keyIndRSerFull_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool := []) :
    NSerST (keyIndRSerFull (ℓ := ℓ) (Pt := Pt) w π) := by
  unfold keyIndRSerFull
  repeat (refine nsersBranch_t regLen_ge13 ?_ ?_; · first | exact idxFlatArmS_t _ _ _ _ | exact dhSecretsArmS_t _)
  exact idxFlatArmS_t _ _ _ _

private theorem bhRespPairSer_t (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (π : List Bool := []) :
    NSerST (bhRespPairSer S ℓ w Pt π) := by
  unfold bhRespPairSer; dsimp +zeta only; refine NSerSP.toNSerS_t ?_
  repeat' (
    first
    | apply nsersCaseSub_t regLen_ge13
    | apply nsersSub_t
    | exact nsersConst_t 3 regLen_ge13 _ _ _
    | apply nsersRaiseStk_t
    | exact keyIndRSerFull_t w _
    | exact noTblSer_t regLen_ge13 _ _ _)

private theorem compPreSumSer_t (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] : NSerST (compPreSumSer S ℓ w Pt) :=
  nsersBranch_t regLen_ge13 (nsersPrefixed_t regLen_ge13 [false] (bhRespPairSer_t S ℓ w Pt [true]))
    (nsersPrefixed_t regLen_ge13 [true] (NSerSP.toNSerS_t (nsersSub_t _ (nsersRaiseStk_t (Nat.zero_le 3)
      (CompQuerySer.NSerS.ofNSerI_t (flatSer_t regLen_ge13 (prefixCtxT (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial, trivial⟩ _))))))

theorem unitSerA_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool := []) :
    NSerIT (unitSerA (ℓ := ℓ) (Pt := Pt) w π) := fun _ _ o hb H R v acc hc =>
  (Compile.CodecSchema.SerSound.compileSerCode_blockTouched regLen_ge13
    (Compile.CodecSchema.Schema.WireSchema.unit (S := atomicSig ℓ Pt)) π o hb H R v acc trivial trivial hc).mono
    (fun _ _ h => Compile.CodecSchema.SerSound.NSerPreS.ofNSerPre h) (fun _ _ _ => le_rfl)
theorem boolSerA_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool := []) :
    NSerIT (boolSerA (ℓ := ℓ) (Pt := Pt) w π) := fun _ _ o hb H R v acc hc =>
  (Compile.CodecSchema.SerSound.compileSerCode_blockTouched regLen_ge13
    (Compile.CodecSchema.Schema.WireSchema.bool (S := atomicSig ℓ Pt)) π o hb H R v acc trivial trivial hc).mono
    (fun _ _ h => Compile.CodecSchema.SerSound.NSerPreS.ofNSerPre h) (fun _ _ _ => le_rfl)
theorem prefixCtxSerA_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool := []) :
    NSerIT (prefixCtxSerA (ℓ := ℓ) (Pt := Pt) w π) := fun _ _ o hb H R v acc hc => by
  let s : Compile.CodecSchema.Schema.WireSchema (atomicSig ℓ Pt) (prefixCtxT (ℓ := ℓ) (Pt := Pt)) :=
    .prod (.blob (S := atomicSig ℓ Pt) AtomicSort.idKey (.fixed 256))
      (.prod (.blob (S := atomicSig ℓ Pt) AtomicSort.idKey (.fixed 256))
             (.blob (S := atomicSig ℓ Pt) AtomicSort.bv256 (.fixed 256)))
  have hW : s.WF w := ⟨trivial, trivial, trivial⟩
  have hV : s.Valid (aEnc ℓ Pt) v := ⟨vector_bv8_length v.1.publicKey.bytes, vector_bv8_length v.2.1.publicKey.bytes, encode_bitVec_length v.2.2⟩
  exact (Compile.CodecSchema.SerSound.compileSerCode_blockTouched regLen_ge13 s π o hb H R v acc hW hV hc).mono
    (fun _ _ h => Compile.CodecSchema.SerSound.NSerPreS.ofNSerPre h) (fun _ _ _ => le_rfl)

/-! ### 2. `natSerSuf_touched`, `natSerSufS_touched`, and `ndesPhaseCode_touched` -/

private theorem blockExitsTouched_of_det_mono {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w o len t : ℕ} {M : RAMMacros} {p : RProg}
    {Pre : RCfg → Prop} {Post : RCfg → RCfg → Prop} {g : RCfg → RCfg}
    {B₁ B₂ : RCfg → ℕ}
    (hSpec : BlockSpec (spec := spec) w M p o len Pre Post t (fun c => pure (some (g c))))
    (hTch : BlockTouched (spec := spec) w M p o len Pre B₁)
    {Td : ℕ} {d d' : RCfg} (hpc : d.pc = o) (hp : Pre d)
    (hd' : some d' ∈ support (RamLib.Run.runIn (spec := spec) w M p o (o + len) Td d)) (hB : B₁ d ≤ B₂ d) :
    d'.pc = o + len ∧ TouchedBelow (B₂ d) d d' := by
  have hd'_f := Compile.Touched.Basic.runIn_some_mono_T w M p o (o + len) (le_max_left Td (d.time + t)) d d' hd'
  rw [hSpec.run d ⟨hpc, hp⟩ _ (le_max_right _ _)] at hd'_f
  simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hd'_f
  have hpc' := (hSpec.post d ⟨hpc, hp⟩ d' (by rw [← hd'_f, support_pure]; exact Set.mem_singleton _)).1.1
  exact ⟨hpc', (hTch Td d d' ⟨hpc, hp⟩ hd').mono hB⟩

private theorem serSuf_touched_core {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w o lP lS tS : ℕ} {M : RAMMacros} {p : RProg}
    {Pre Mid : RCfg → Prop} (pre : RIs) (hlP : pre.length = lP)
    (hsP : isSimpleAll pre = true) (hblkP : BlockAt p o pre)
    (hSafeP : ∀ c, Pre c → SafeAll w pre c) (hTchP : ∀ c, Pre c → InstrsTouchedBelow (c.data.regs regHp + tS) pre c)
    (hT2 : BlockExitsTouched (spec := spec) w M p (o + lP) lS Mid (fun d => d.data.regs regHp + tS))
    (hLink : ∀ c, Pre c → Mid (execs pre c) ∧ (execs pre c).data.regs regHp = c.data.regs regHp) :
    BlockTouched (spec := spec) w M p o (lP + lS) Pre (fun c => c.data.regs regHp + tS) :=
  hlP ▸ (blockExitsTouched_seq_of_left
    (block_mono (straight_spec (spec := spec) w M p pre o hblkP) (fun c _ hc => hSafeP c hc) (fun _ _ _ _ _ h => h) le_rfl)
    (simple_blockTouched pre hblkP hsP (fun c _ hc => hTchP c hc)) (hlP.symm ▸ hT2) (fun _ _ _ => le_rfl)
    (fun c d _ hc _ hd => by subst hd; obtain ⟨hm, hhp⟩ := hLink c hc; exact ⟨hm, by rw [hhp]⟩)).toBlockTouched

private theorem natSerSuf_touched {S₀ : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : EncFn S₀)
    (p : RProg) (o HB Hm tS : ℕ) {St : Ty S₀}
    (S0 : NSerI w enc regLen St []) (hS0 : NSerIT S0) (Pser : St.denote → Prop)
    (htS : ∀ v, Pser v → 5 + S0.time v + 5 ≤ tS) (hblk : BlockAt p o (natSerSuf S0 o)) :
    BlockTouched (spec := spec) w M p o (natSerSuf S0 o).length
      (fun c => ∃ v, Pser v ∧ NatSerHaltPre w enc HB Hm tS St v c) (fun c => c.data.regs regHp + tS) := by
  rw [natSerSuf_length, show 12 + S0.len = 2 + (5 + S0.len + 5) by pm_omega]
  exact serSuf_touched_core (Mid := fun d => ∃ v, Pser v ∧ Compile.Codec.SerFPre w enc HB regX regC (5 + S0.time v + 5) St v d ∧ d.data.regs regC = d.data.regs regHp)
    serPreCode rfl rfl hblk.left (fun _ _ => ⟨trivial, trivial, trivial⟩) (fun _ _ => ⟨trivial, trivial, trivial⟩)
    (fun _ d _ hpc ⟨v, hvP, hfp, hCeq⟩ hd' => by
      have hFOKT := nwSer_serFOKT_of (spec := spec) hw regLen_ge13 S0 hS0 M p (o + 2) HB regX (Keep := SerKeepN regLen)
        (tS := fun u => 5 + S0.time u + 5) (Out := fun n ws u => ws = packBits w (S0.bits u) ∧ n = (S0.bits u).length)
        (fun _ h => h) (fun _ => le_rfl) (fun _ => ⟨rfl, rfl⟩) (blockAt_cons_right hblk rfl)
      exact blockExitsTouched_of_det_mono (B₂ := fun d => d.data.regs regHp + tS) (hFOKT.1 v).choose_spec (hFOKT.2 v) hpc hfp hd'
        (by dsimp only; rw [hCeq]; have := htS v hvP; pm_omega))
    (fun c ⟨v, hvP, hr, _, hHm, hF⟩ => by
      have := htS v hvP; obtain ⟨_, eC, eHp, _, _, eX, eM⟩ := Compile.Phase.serPreCode_exec c
      exact ⟨⟨v, hvP, ⟨by rw [eHp, eM, eX]; exact hr, by rw [eHp, eC], by rw [eC]; exact fits_mono hF (by pm_omega)⟩, by rw [eC, eHp]⟩, eHp⟩)

theorem natSerSufS_touched {S₀ : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : EncFn S₀)
    (p : RProg) (o extra stk HB Hm tS : ℕ) {St : Ty S₀}
    (S0 : NSerS w enc regLen stk St []) (hS0 : NSerST S0) (Pser : St.denote → Prop)
    (htS : ∀ v, Pser v → extra + stk + (5 + S0.time v + 5) ≤ tS) (hblk : BlockAt p o (natSerSufS extra S0 o)) :
    BlockTouched (spec := spec) w M p o (natSerSufS extra S0 o).length
      (fun c => ∃ v, Pser v ∧ NatSerHaltPreS w enc extra HB Hm tS St v c) (fun c => c.data.regs regHp + tS) := by
  have hserB : BlockAt p (o + 3) (nwSerCodeS S0 regX (o + 3)) := blockAt_cons_right hblk rfl
  rw [natSerSufS_length, show 13 + S0.len = 3 + (5 + S0.len + 5) by pm_omega]
  exact serSuf_touched_core (Mid := fun d => ∃ v, Pser v ∧ SerFSPre w enc stk HB (d.data.regs regHp + extra) regX (5 + S0.time v + 5) St v d ∧ d.data.regs regC = d.data.regs regHp + (extra + stk))
    (serPreOffCode (extra + stk)) rfl rfl hblk.left
    (fun c ⟨v, hvP, _, _, hHm, hF⟩ => by have := htS v hvP; exact serPreOffCode_safe w (extra + stk) c (fits_mono hF (by pm_omega)) (fits_mono hF (by pm_omega)))
    (fun _ _ => ⟨trivial, trivial, trivial, trivial⟩)
    (fun _ d _ hpc ⟨v, hvP, hfp, hCeq⟩ hd' => by
      obtain ⟨_, hSpec⟩ := CompQuerySer.nwSer_serFSOK_of (spec := spec) hw regLen_ge13 S0 M p (o + 3) HB (d.data.regs regHp + extra) regX
        (Keep := SerKeepN regLen) (tS := fun u => 5 + S0.time u + 5)
        (Out := fun n ws u => ws = packBits w (S0.bits u) ∧ n = (S0.bits u).length) (fun _ h => h) (fun _ => le_rfl) (fun _ => ⟨rfl, rfl⟩) hserB v
      have hTch := nwSerCodeS_touched (spec := spec) hw regLen_ge13 S0 hS0 M p (o + 3) HB (d.data.regs regHp + extra) regX (tS := fun u => 5 + S0.time u + 5) (fun _ => le_rfl) hserB v
      have := wordsFor_le_self hw (S0.bits v).length; have := S0.bits_le_time v; have := htS v hvP
      exact blockExitsTouched_of_det_mono (B₂ := fun d => d.data.regs regHp + tS) hSpec hTch hpc hfp hd' (by rw [hCeq]; pm_omega))
    (fun c ⟨v, hvP, hr, _, hHm, hF⟩ => by
      obtain ⟨_, eC, eHp, _, _, eX, eM⟩ := serPreOffCode_exec (extra + stk) c; have := htS v hvP
      exact ⟨⟨v, hvP, ⟨by rw [eHp, eM, eX]; exact hr, by rw [eHp, eC]; pm_omega, by rw [eC]; exact fits_mono hF (by pm_omega)⟩, by rw [eC, eHp]⟩, eHp⟩)

theorem ndesPhaseCode_touched {S₀ : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} {enc : EncFn S₀} (hw : 0 < w)
    {M : RAMMacros} {p : RProg} {t : Ty S₀} (L : Lay t) (hL : LayW w L) (hn : NoListLay L = true)
    (o HB T : ℕ) (bs : List Bool) (v : t.denote) (hbs : bs = layEnc enc L v) (hl : LayOK enc L v)
    (hv : ValFitsW w enc t v) (hT : ndesSlopeTD L w bs.length ≤ T) (hc : BlockAt p o (ndesPhaseCode w enc hw L hL o)) :
    BlockTouched (spec := spec) w M p o (natDesLen enc hw L hL) (DesPre w HB T bs) (fun c => c.data.regs regHp + T) :=
  (Compile.Touched.NativePhase.ndesPhase_desOKT (spec := spec) L hL hn hw M p o HB T (fun bs' v' => bs' = bs ∧ v' = v)
    (fun _ _ ⟨hb, hq⟩ => ⟨hb ▸ hq ▸ hbs, hq ▸ hl, hq ▸ hv, hb ▸ hT⟩) hc).2 bs v ⟨rfl, rfl⟩

/-! ### 3. Phase Touched Infrastructure (`Touched.Phase`/`NativePhase` Aliases & `DesSerOKVT`) -/

theorem supportAnsAt_eq_supportWhere {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansW : spec.Domain → ℕ) {α : Type} (oa : OracleComp (unifSpec + spec) α) :
    supportAnsAt (spec := spec) ansW oa = supportWhere (ShortAnsAt spec ansW) oa :=
  Compile.Touched.Phase.supportAnsAt_eq_supportWhere ansW oa

theorem emptySnap_touched_lt (r B : ℕ) : ∀ a ∈ (RAMSnapshot.empty r).touched, a < B :=
  Compile.Touched.Phase.emptySnap_touched_lt r B

theorem ramLoad_touched_lt {r w B : ℕ} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (hload : ramLoad w snap bs = some c₀) (hsnap : ∀ a ∈ snap.touched, a < B)
    (hin : (packBits w bs).length + 1 ≤ B) : ∀ a ∈ c₀.touched, a < B :=
  Compile.Touched.Phase.ramLoad_touched_lt hload hsnap hin

section DesSerOKTSec
variable {S₀ : Sig} {ι : Type} {T : OracleSpec ι}

@[expose] def DesSerOKVT (I : Iface S₀ T)
    [BitCodec (WDom I)] [BitCodec (WPair I)]
    (w : ℕ) (M : RAMMacros) (enc : EncFn S₀) (pc : PhaseCode)
    (p : RProg) (lB tB : ℕ) (snap : RSnap) (bs : List Bool)
    {Γ : List (Ty S₀)} (t : Ty S₀) (ρ : Env Γ) {β : Type} (m : t.denote → β)
    (Rel : List Bool × RSnap → β → Prop) (G : t.denote → Prop) (B : ℕ) : Prop :=
  ∃ (c0 : RCfg) (tP tS hw : ℕ) (gP gS : RCfg → RCfg) (hb : ℕ) (PreS : RCfg → Prop),
    ramLoad w snap bs = some c0 ∧ tP ≤ pc.tPre ∧ tS + hw ≤ pc.tSuf ∧
    BlockSpec (spec := wireSpec I) w M p 0 pc.pre.length (fun c => c = c0) (fun _ _ => True) tP (fun c => pure (some (gP c))) ∧
    BlockTouched (spec := wireSpec I) w M p 0 pc.pre.length (fun c => c = c0) (fun _ => B) ∧
    FramePre w enc ρ pc.offs hb pc.dst pc.room tB (gP c0) ∧ (gP c0).data.regs regHp + tB ≤ B ∧
    BlockSpec (spec := wireSpec I) w M p (pc.pre.length + lB) pc.suf.length PreS (fun _ _ => True) tS (fun c => pure (some (gS c))) ∧
    BlockTouched (spec := wireSpec I) w M p (pc.pre.length + lB) pc.suf.length PreS (fun _ => B) ∧
    ∀ tm, tm ≤ tB → ∀ v c', c'.pc = pc.pre.length + lB → FrameDiscipline w enc t hb pc.dst pc.room tm (gP c0) v c' → G v →
      PreS c' ∧ Fits w ((gS c').data.regs pc.ptr + wordsFor w ((gS c').data.regs pc.len)) ∧
      wordsFor w ((gS c').data.regs pc.len) ≤ hw ∧ (gS c').data.regs pc.ptr + wordsFor w ((gS c').data.regs pc.len) ≤ B ∧
      Rel (haltOut w pc.ptr pc.len (gS c'), haltSnap w pc.ptr pc.len (gS c')) (m v)

@[expose] def DesSerOKT (I : Iface S₀ T)
    [BitCodec (WDom I)] [BitCodec (WPair I)]
    (w : ℕ) (M : RAMMacros) (enc : EncFn S₀) (pc : PhaseCode)
    (p : RProg) (lB tB : ℕ) (snap : RSnap) (bs : List Bool)
    {Γ : List (Ty S₀)} (t : Ty S₀) (ρ : Env Γ) {β : Type} (m : t.denote → β)
    (Rel : List Bool × RSnap → β → Prop) (B : ℕ) : Prop :=
  DesSerOKVT I w M enc pc p lB tB snap bs t ρ m Rel (fun _ => True) B

section DesSerOKVTProj
variable {I : Iface S₀ T} [BitCodec (WDom I)]
  [BitCodec (WPair I)]
  {w : ℕ} {M : RAMMacros} {enc : EncFn S₀} {pc : PhaseCode}
  {p : RProg} {lB tB : ℕ} {snap : RSnap} {bs : List Bool}
  {Γ : List (Ty S₀)} {t : Ty S₀} {ρ : Env Γ} {β : Type} {m : t.denote → β}

theorem DesSerOKVT.toDesSerOKV {Rel : List Bool × RSnap → β → Prop} {G : t.denote → Prop} {B : ℕ}
    (h : DesSerOKVT I w M enc pc p lB tB snap bs t ρ m Rel G B) : DesSerOKV I w M enc pc p lB tB snap bs t ρ m Rel G :=
  let ⟨c0, tP, tS, hw, gP, gS, hb, PreS, i1, i2, i3, i4, _, i6, _, i8, _, i10⟩ := h
  ⟨c0, tP, tS, hw, gP, gS, hb, PreS, i1, i2, i3, i4, i6, i8, fun tm htm v c' hpc hD hG =>
    let ⟨s1, s2, s3, _, s5⟩ := i10 tm htm v c' hpc hD hG; ⟨s1, s2, s3, s5⟩⟩

theorem DesSerOKT.toDesSerOK {Rel : List Bool × RSnap → β → Prop} {B : ℕ}
    (h : DesSerOKT I w M enc pc p lB tB snap bs t ρ m Rel B) : DesSerOK I w M enc pc p lB tB snap bs t ρ m Rel :=
  desSerOK_of_V h.toDesSerOKV

theorem DesSerOKVT.mono_G_Rel_B {Rel₁ Rel₂ : List Bool × RSnap → β → Prop}
    {G₁ G₂ : t.denote → Prop} {B₁ B₂ : ℕ}
    (h : DesSerOKVT I w M enc pc p lB tB snap bs t ρ m Rel₁ G₁ B₁)
    (hG : ∀ v, G₂ v → G₁ v) (hRel : ∀ out v, G₂ v → Rel₁ out (m v) → Rel₂ out (m v)) (hB : B₁ ≤ B₂) :
    DesSerOKVT I w M enc pc p lB tB snap bs t ρ m Rel₂ G₂ B₂ :=
  let ⟨c0, tP, tS, hw, gP, gS, hb, PreS, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := h
  ⟨c0, tP, tS, hw, gP, gS, hb, PreS, i1, i2, i3, i4, i5.mono (fun _ _ e => e) (fun _ _ _ => hB), i6, i7.trans hB, i8,
    i9.mono (fun _ _ e => e) (fun _ _ _ => hB), fun tm htm v c' hpc hD hG₂ =>
      let ⟨s1, s2, s3, s4, s5⟩ := i10 tm htm v c' hpc hD (hG v hG₂); ⟨s1, s2, s3, s4.trans hB, hRel _ v hG₂ s5⟩⟩

end DesSerOKVTProj
end DesSerOKTSec

section DesSerOKGTSec
variable {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}

@[expose] def DesSerOKGT (I : Iface S₀ T)
    [BitCodec (WDom I)] [BitCodec (WPair I)]
    (w : ℕ) (M : RAMMacros) (enc : EncFn S₀) (A : AnsPred I)
    (pc : PhaseCode) (p : RProg) (lB tB : ℕ) (snap : RSnap) (bs : List Bool)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type} (m : t.denote → β)
    (Rel : List Bool × RSnap → β → Prop) (B : ℕ) : Prop :=
  DesSerOKVT I w M enc pc p lB tB snap bs t ρ m Rel (fun v => v ∈ gsupp I A (wireEval cm ρ)) B

section DesSerOKGTProj
variable {I : Iface S₀ T} [BitCodec (WDom I)]
  [BitCodec (WPair I)]

theorem DesSerOKGT.toDesSerOKG {w : ℕ} {M : RAMMacros} {enc : EncFn S₀} {A : AnsPred I}
    {pc : PhaseCode} {p : RProg} {lB tB : ℕ} {snap : RSnap}
    {bs : List Bool} {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {ρ : Env Γ}
    {β : Type} {m : t.denote → β} {Rel : List Bool × RSnap → β → Prop} {B : ℕ}
    (h : DesSerOKGT I w M enc A pc p lB tB snap bs cm ρ m Rel B) : DesSerOKG I w M enc A pc p lB tB snap bs cm ρ m Rel :=
  desSerOKG_of_V h.toDesSerOKV

theorem DesSerOKT.toDesSerOKGT {w : ℕ} {M : RAMMacros} {enc : EncFn S₀} (A : AnsPred I)
    {pc : PhaseCode} {p : RProg} {lB tB : ℕ} {snap : RSnap}
    {bs : List Bool} {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) {ρ : Env Γ}
    {β : Type} {m : t.denote → β} {Rel : List Bool × RSnap → β → Prop} {B : ℕ}
    (h : DesSerOKT I w M enc pc p lB tB snap bs t ρ m Rel B) : DesSerOKGT I w M enc A pc p lB tB snap bs cm ρ m Rel B :=
  h.mono_G_Rel_B (fun _ _ => trivial) (fun _ _ _ hr => hr) le_rfl

theorem DesSerOKGT.mono_rel {w : ℕ} {M : RAMMacros} {enc : EncFn S₀} {A : AnsPred I}
    {pc : PhaseCode} {p : RProg} {lB tB : ℕ} {snap : RSnap}
    {bs : List Bool} {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {ρ : Env Γ}
    {β : Type} {m : t.denote → β} {Rel₁ Rel₂ : List Bool × RSnap → β → Prop} {B : ℕ}
    (h : DesSerOKGT I w M enc A pc p lB tB snap bs cm ρ m Rel₁ B)
    (hRel : ∀ out v, v ∈ gsupp I A (wireEval cm ρ) → Rel₁ out (m v) → Rel₂ out (m v)) :
    DesSerOKGT I w M enc A pc p lB tB snap bs cm ρ m Rel₂ B :=
  h.mono_G_Rel_B (fun _ hv => hv) hRel le_rfl

theorem DesSerOKGT.phaseProg_touched_where_comp (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : ℕ} {M : RAMMacros} {enc : EncFn S₀} {Ans : AnsPred I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {pc : PhaseCode} {body : RProg}
    {lB tB : ℕ} (hlB : body.length = lB) {time : Env Γ → ℕ} {fuel B : ℕ} {snap : RSnap}
    {bs : List Bool} {ρ : Env Γ} {β : Type} {m : t.denote → β} {Rel : List Bool × RSnap → β → Prop}
    (htime : time ρ ≤ tB) (hfits : compFitsW w enc Ans cm ρ)
    (hok : CompOKGHT P w M enc Ans (phaseProg pc body) pc.pre.length lB cm pc.offs pc.dst pc.room time)
    (hsnap : ∀ a ∈ snap.touched, a < B) (hin : (packBits w bs).length + 1 ≤ B)
    (hDS : DesSerOKGT I w M enc Ans pc (phaseProg pc body) lB tB snap bs cm ρ m Rel B) :
    ∀ {out : List Bool} {c_end : RCfg},
      some (out, c_end) ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M (phaseProg pc body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  obtain ⟨c₀, tP, tS, _, gP, gS, hb, PreS, hload, _, _, hP, hPT, hpre, hhpB, hS, hST, hsuf⟩ := hDS
  have hhalt : (phaseProg pc body)[pc.pre.length + lB + pc.suf.length]? = some (.halt pc.ptr pc.len) := by
    simp only [phaseProg, List.append_assoc]
    rw [List.getElem?_append_right (by pm_omega), List.getElem?_append_right (by pm_omega), List.getElem?_append_right (by pm_omega)]
    simp only [hlB, show pc.pre.length + lB + pc.suf.length - pc.pre.length - lB - pc.suf.length = 0 by pm_omega, List.getElem?_cons_zero]
  obtain ⟨FJ, _, hJ⟩ := hok.1 ρ hb; have hpre_t := FramePre.mono_head hpre htime
  have hB1 : BlockSpec (spec := wireSpec I) w M (phaseProg pc body) pc.pre.length lB (fun c => c = gP c₀)
      (fun _ c₂ => ∃ v, FrameDiscipline w enc t hb pc.dst pc.room (time ρ) (gP c₀) v c₂ ∧ v ∈ gsupp I Ans (wireEval cm ρ))
      (time ρ) (fun _ => Option.map Prod.snd <$> FJ (gP c₀)) :=
    (hJ.toBlockSpec.mono (fun c hc => ⟨hc.1, by rw [hc.2]; exact ⟨hpre_t, hfits⟩⟩)
      (fun c c₂ ⟨_, hc⟩ ⟨hpc₂, v, _, hd, hgs⟩ => by subst hc; exact ⟨hpc₂, v, hd, hgs⟩) le_rfl).congr_f (fun c hc => by rw [hc.2])
  intro out c_end hm
  exact Compile.Touched.Phase.phase3_touched_where P w M (phaseProg pc body) fuel B snap bs hload
    (ramLoad_touched_lt hload hsnap hin) (PreB := fun c => c = gP c₀) (PreS := PreS) hP hPT rfl hB1
    ((hok.2 ρ hb).mono (fun _ _ h => by subst h; exact ⟨hpre_t, hfits⟩) (fun _ _ h => by subst h; pm_omega))
    (fun c₂ hpc₂ _ ⟨v, hd, hv⟩ => (hsuf (time ρ) htime v c₂ hpc₂ hd hv).1)
    hS hST hhalt (fun c₂ hpc₂ _ ⟨v, hd, hv⟩ => (hsuf (time ρ) htime v c₂ hpc₂ hd hv).2.2.2.1) hm

theorem DesSerOKGT.phaseProg_touched_where (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : ℕ} {M : RAMMacros} {enc : EncFn S₀} {Ans : AnsPred I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {g : Compile.ExprCompile.Gen}
    {lB req : ℕ} {F : Env Γ → ℕ} (hg : GenOKCFHT P w M enc Ans g lB req F cm)
    {pc : PhaseCode} (hreq : req ≤ pc.room) (fuel : ℕ) {B : ℕ} {snap : RSnap}
    {bs : List Bool} {ρ : Env Γ} {β : Type} {m : t.denote → β} {Rel : List Bool × RSnap → β → Prop}
    (hfits : compFitsW w enc Ans cm ρ) (hsnap : ∀ a ∈ snap.touched, a < B) (hin : (packBits w bs).length + 1 ≤ B)
    (hDS : DesSerOKGT I w M enc Ans pc (phaseProg pc (g pc.offs pc.dst pc.pre.length)) lB (F ρ) snap bs cm ρ m Rel B) :
    ∀ {out : List Bool} {c_end : RCfg},
      some (out, c_end) ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M (phaseProg pc (g pc.offs pc.dst pc.pre.length)) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B :=
  let ⟨hl, _, htb, ok⟩ := hg
  hDS.phaseProg_touched_where_comp P (hl _ _ _) (htb ρ) hfits (ok _ _ _ _ _ hreq (blockAt_append _ _ _)) hsnap hin

theorem DesSerOKT.phaseProg_touched_where (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : ℕ} {M : RAMMacros} {enc : EncFn S₀} {Ans : AnsPred I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {g : Compile.ExprCompile.Gen}
    {lB req : ℕ} {F : Env Γ → ℕ} (hg : GenOKCFHT P w M enc Ans g lB req F cm)
    {pc : PhaseCode} (hreq : req ≤ pc.room) (fuel : ℕ) {B : ℕ} {snap : RSnap}
    {bs : List Bool} {ρ : Env Γ} {β : Type} {m : t.denote → β} {Rel : List Bool × RSnap → β → Prop}
    (hfits : compFitsW w enc Ans cm ρ) (hsnap : ∀ a ∈ snap.touched, a < B) (hin : (packBits w bs).length + 1 ≤ B)
    (hDS : DesSerOKT I w M enc pc (phaseProg pc (g pc.offs pc.dst pc.pre.length)) lB (F ρ) snap bs t ρ m Rel B) :
    ∀ {out : List Bool} {c_end : RCfg},
      some (out, c_end) ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M (phaseProg pc (g pc.offs pc.dst pc.pre.length)) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B :=
  (hDS.toDesSerOKGT Ans cm).phaseProg_touched_where P hg hreq fuel hfits hsnap hin

end DesSerOKGTProj
end DesSerOKGTSec

/-! ### 4. Glue `InstrsTouchedBelow` & Unified `natDesSerOK_haltVT` / `natDesSerOK_haltVST` -/

theorem stStoreCode_instrsTouchedBelow (FB B : ℕ) (c : RCfg) (hFB : FB + 1 < B) :
    InstrsTouchedBelow B (stStoreCode FB) c := Compile.Touched.Phase.stStoreCode_instrsTouchedBelow FB B c hFB
theorem resGlue_instrsTouchedBelow (FB B : ℕ) (c : RCfg) (hSt : c.data.regs regSt + 1 < B) (hFB : FB + 2 < B) :
    InstrsTouchedBelow B (resGlue FB) c := Compile.Touched.NativePhase.resGlue_instrsTouchedBelow FB B c hSt hFB
theorem finGlue_instrsTouchedBelow (FB B : ℕ) (c : RCfg) (hX : c.data.regs regX + 1 < B) (hFB : FB + 2 < B) :
    InstrsTouchedBelow B (finGlue FB) c := Compile.Touched.NativePhase.finGlue_instrsTouchedBelow FB B c hX hFB
theorem pairLoadCode_instrsTouchedBelow (dst B : ℕ) (c : RCfg)
    (hd : c.data.regs regFp + dst < B) (hp : c.data.mem (c.data.regs regFp + dst) + 1 < B) :
    InstrsTouchedBelow B (pairLoadCode dst) c := Compile.Touched.Phase.pairLoadCode_instrsTouchedBelow dst B c hd hp
theorem finLoadCode_instrsTouchedBelow (dst B : ℕ) (c : RCfg) (hd : c.data.regs regFp + dst < B) :
    InstrsTouchedBelow B (finLoadCode dst) c := Compile.Touched.Phase.finLoadCode_instrsTouchedBelow dst B c hd
theorem cdLoadCode_instrsTouchedBelow (dst B : ℕ) (c : RCfg)
    (hfp : c.data.regs regFp < B) (hd : c.data.regs regFp + dst < B) :
    InstrsTouchedBelow B (cdLoadCode dst) c := Compile.Touched.NativePhase.cdLoadCode_instrsTouchedBelow dst B c hfp hd

private theorem resQGlue_instrsTouchedBelow (FB B : ℕ) (c : RCfg)
    (hSt : c.data.regs regSt + 1 < B) (hFB : FB + 3 < B) : InstrsTouchedBelow B (resQGlue FB) c :=
  (resQGlue_sym FB c).2.2 B hSt hFB

theorem pairQLoadCode_instrsTouchedBelow (dst qSlot B : ℕ) (c : RCfg)
    (hq : c.data.regs regFp + qSlot < B) (hd : c.data.regs regFp + dst < B)
    (hp : c.data.mem (c.data.regs regFp + dst) + 1 < B) (hhp : c.data.regs regHp + 1 < B) :
    InstrsTouchedBelow B (pairQLoadCode dst qSlot) c :=
  (pairQLoadCode_sym dst qSlot c).2.2 B hq hd hp hhp

private theorem preQLoadSaveCode_instrsTouchedBelow (dst B : ℕ) (c : RCfg)
    (hdst3 : 3 ≤ dst) (h2 : c.data.regs regFp + 2 < B) (hd : c.data.regs regFp + dst < B)
    (hHB : c.data.regs regFp + dst ≤ c.data.mem (c.data.regs regFp + dst))
    (hp : c.data.mem (c.data.regs regFp + dst) + 1 < B)
    (hq : c.data.mem (c.data.mem (c.data.regs regFp + dst) + 1) + 1 < B) (hhp : c.data.regs regHp + 3 < B) :
    InstrsTouchedBelow B (preQLoadSaveCode dst) c := by
  obtain ⟨cS, hcS⟩ : ∃ d, execs [.const regT 1, .bin .add rD regFp regT, .load rI rD, .bin .add rD rD regT, .store rD rI] c = d := ⟨_, rfl⟩
  obtain ⟨hfp, hhp', hcS_mem⟩ := preQSavePfx_facts dst c; rw [hcS] at hfp hhp' hcS_mem
  have hp_eq : cS.data.mem (c.data.regs regFp + dst) = c.data.mem (c.data.regs regFp + dst) := by rw [hcS_mem, Function.update_of_ne (by pm_omega)]
  have hq_eq : cS.data.mem (c.data.mem (c.data.regs regFp + dst) + 1) = c.data.mem (c.data.mem (c.data.regs regFp + dst) + 1) := by
    rw [hcS_mem, Function.update_of_ne (by pm_omega)]
  unfold preQLoadSaveCode; rw [Compile.Touched.Basic.instrsTouchedBelow_append, hcS]
  exact ⟨by ram_h [h2] []; pm_omega,
    (preQLoadCode_sym dst cS).2.2 B (by rw [hfp]; pm_omega) (by rw [hfp]; exact hd) (by rw [hfp, hp_eq]; exact hp)
      (by rw [hfp, hp_eq, hq_eq]; exact hq) (by rw [hhp']; exact hhp)⟩

private theorem natSerHalt_spec_regOut {S₀ : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : EncFn S₀)
    (p : RProg) (o HB Hm tS : ℕ) {St : Ty S₀} (S0 : NSerI w enc regLen St [])
    (Pser : St.denote → Prop) (Out : List Bool → St.denote → Prop)
    (htS : ∀ v, Pser v → 5 + S0.time v + 5 ≤ tS) (hOut : ∀ v, Pser v → Out (S0.bits v) v)
    (hblk : BlockAt p o (natSerSuf S0 o)) :
    ∃ (tSH' hw' : ℕ) (gH : RCfg → RCfg),
      tSH' + hw' ≤ 2 + 2 * tS ∧
      BlockSpec (spec := spec) w M p o (natSerSuf S0 o).length
        (fun c => ∃ v, Pser v ∧ NatSerHaltPre w enc HB Hm tS St v c)
        (fun c c' => ∀ v, Pser v → NatSerHaltPre w enc HB Hm tS St v c →
          SerHaltPost w hw' Out v c c' ∧ c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ c.data.regs regHp + tS)
        tSH' (fun c => pure (some (gH c))) := by
  have hFOK := nwSer_serFOK (spec := spec) hw regLen_ge13 S0 M p (o + 2) HB regX (blockAt_cons_right hblk rfl)
  obtain ⟨g, hg⟩ : ∃ g : RCfg → RCfg,
      BlockSpec (spec := spec) w M p o (2 + (5 + S0.len + 5))
        (fun c => ∃ vp : { v : St.denote // Pser v }, NatSerHaltPre w enc HB Hm tS St vp.1 c)
        (fun c c' => ∀ vp : { v : St.denote // Pser v }, NatSerHaltPre w enc HB Hm tS St vp.1 c →
          SerHaltPost w tS Out vp.1 c c' ∧ c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ c.data.regs regHp + tS)
        (2 + tS) (fun c => pure (some (g c))) := by
    refine blockSpec_choose (spec := spec) (V := { v : St.denote // Pser v }) (fun ⟨v, hvP⟩ => ?_)
    obtain ⟨gS, hS⟩ := hFOK v; have htv := htS v hvP
    have h1' : BlockSpec (spec := spec) w M p o 2 (NatSerHaltPre w enc HB Hm tS St v)
        (fun c c' => c' = execs serPreCode c) 2 (fun c => pure (some (execs serPreCode c))) :=
      block_mono (straight_spec (spec := spec) w M p serPreCode o hblk.left)
        (fun c _ _ => Compile.Phase.serPreCode_safe w c) (fun _ _ _ _ _ h => h) le_rfl
    have h12 := det_seq h1' (block_mono hS (fun _ _ h => h) (fun _ _ _ _ _ h => h) htv) (by
      rintro c - ⟨hr, -, hH, hF⟩ - -; obtain ⟨_, eC, eHp, _, _, eX, eM⟩ := Compile.Phase.serPreCode_exec c
      exact ⟨by rw [eHp, eM, eX]; exact hr, by rw [eHp, eC], by dsimp only; rw [eC]; exact fits_mono hF (by pm_omega)⟩)
    refine ⟨_, block_mono h12 (fun _ _ h => h) ?_ le_rfl⟩
    rintro c c'' - ⟨-, -, hH, hF⟩ - ⟨-, rfl, ws, ⟨rfl, hlenR⟩, hwsL, hm, -, hHp, -, hKeep⟩
    dsimp only at hwsL; obtain ⟨e1, e2, e3, e4, e5, -, e7⟩ := Compile.Phase.serPreCode_exec c
    have := wordsFor_le_self hw (S0.bits v).length; have := S0.bits_le_time v
    exact serHaltPost_mk (off := 0) hw hH hF (hOut v hvP) e1 e2 e3 e4 e5 hlenR hHp hKeep
      (CompQuerySer.mem_eq_writeWords_self (fun a ha => by rw [hm]; exact Compile.MacroWord.Words.writeWords_in _ _ _ _ ha))
      (fun a ha => by rw [hm, e2, e7]; exact Compile.MacroWord.Words.writeWords_out _ _ _ _ (Or.inl ha)) (by pm_omega)
  refine ⟨2 + tS, tS, g, by pm_omega, ?_⟩
  rw [natSerSuf_length, show 12 + S0.len = 2 + (5 + S0.len + 5) by pm_omega]
  exact block_mono hg (fun _ _ ⟨v, hvP, hSH⟩ => ⟨⟨v, hvP⟩, hSH⟩) (fun _ _ _ _ _ hp v hvP hSH => hp ⟨v, hvP⟩ hSH) le_rfl

private abbrev HaltSufStep {S₀ : Sig} (w : ℕ) (enc : EncFn S₀)
    (pc : PhaseCode) (tB B hb : ℕ) {St t : Ty S₀} {β : Type} (glueL : RIs)
    (c1 : RCfg) (m : t.denote → β) (Rel : List Bool × RSnap → β → Prop)
    (G : t.denote → Prop) (Pser : St.denote → Prop) (PreSer : St.denote → RCfg → Prop)
    (Out : List Bool → St.denote → Prop) : Prop :=
  ∀ v c', FrameDiscipline w enc t hb pc.dst pc.room tB c1 v c' → G v →
    SafeAll w glueL c' ∧ InstrsTouchedBelow B glueL c' ∧
    ∃ u, Pser u ∧ PreSer u (execs glueL c') ∧
      ∀ c'', Out (haltOut w regOut regLen c'') u →
        c''.data.regs regHp = (execs glueL c').data.regs regHp →
        c''.data.regs regFp = (execs glueL c').data.regs regFp →
        c''.data.regs regSt = (execs glueL c').data.regs regSt →
        (∀ a, a < (execs glueL c').data.regs regHp → c''.data.mem a = (execs glueL c').data.mem a) →
        Rel (haltOut w regOut regLen c'', haltSnap w regOut regLen c'') (m v)

section HaltCoreSec
variable {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
  [BitCodec (WDom I)] [BitCodec (WPair I)]

private theorem natDesSerOK_suf_core {w : ℕ} (M : RAMMacros) (enc : EncFn S₀)
    (pc : PhaseCode) (body : RProg) (lB tB tP tSH' hw' B : ℕ)
    {St : Ty S₀} (glueL serSuf : RIs) (hb : ℕ)
    (hsuf : pc.suf = glueL ++ serSuf) (hptr : pc.ptr = regOut) (hlen : pc.len = regLen)
    (htP : tP ≤ pc.tPre) (htS_suf : glueL.length + tSH' + hw' ≤ pc.tSuf)
    (hgL_s : isSimpleAll glueL = true) (hgL : BlockAt (phaseProg pc body) (pc.pre.length + lB) glueL)
    (snap : RSnap) (bs : List Bool) (c0 : RCfg) (hload : ramLoad w snap bs = some c0)
    (gP gH : RCfg → RCfg)
    (hPre : BlockSpec (spec := wireSpec I) w M (phaseProg pc body) 0 pc.pre.length (fun c => c = c0) (fun _ _ => True) tP (fun c => pure (some (gP c))))
    (hPreT : BlockTouched (spec := wireSpec I) w M (phaseProg pc body) 0 pc.pre.length (fun c => c = c0) (fun _ => B))
    {Γ : List (Ty S₀)} (ρ : Env Γ) {t : Ty S₀} {β : Type} (m : t.denote → β)
    (Rel : List Bool × RSnap → β → Prop) (G : t.denote → Prop)
    (hFP : FramePre w enc ρ pc.offs hb pc.dst pc.room tB (gP c0)) (hhpB : (gP c0).data.regs regHp + tB ≤ B)
    (Pser : St.denote → Prop) (PreSer : St.denote → RCfg → Prop) (Out : List Bool → St.denote → Prop)
    (hH : BlockSpec (spec := wireSpec I) w M (phaseProg pc body) (pc.pre.length + lB + glueL.length) serSuf.length
      (fun c => ∃ u, Pser u ∧ PreSer u c)
      (fun c c' => ∀ u, Pser u → PreSer u c → SerHaltPost w hw' Out u c c' ∧ c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ B)
      tSH' (fun c => pure (some (gH c))))
    (hHT_raw : BlockTouched (spec := wireSpec I) w M (phaseProg pc body) (pc.pre.length + lB + glueL.length) serSuf.length
      (fun c => ∃ u, Pser u ∧ PreSer u c) (fun _ => B))
    (hFD : HaltSufStep w enc pc tB B hb glueL (gP c0) m Rel G Pser PreSer Out) :
    DesSerOKVT I w M enc pc (phaseProg pc body) lB tB snap bs t ρ m Rel G B := by
  set P := phaseProg pc body; have hsl : pc.suf.length = glueL.length + serSuf.length := by rw [hsuf, List.length_append]
  let FD : t.denote → RCfg → Prop := fun v c' => FrameDiscipline w enc t hb pc.dst pc.room tB (gP c0) v c' ∧ G v
  have hL_spec := block_mono (straight_spec (spec := wireSpec I) w M P glueL _ hgL) (Pre' := fun c => ∃ v, FD v c)
    (fun c _ h => (hFD h.choose c h.choose_spec.1 h.choose_spec.2).1) (fun _ _ _ _ _ h => h) le_rfl
  have hSfx := det_seq hL_spec hH (by rintro c - ⟨v, hv, hg⟩ - -; obtain ⟨u, hPu, hu, -⟩ := (hFD v c hv hg).2.2; exact ⟨u, hPu, hu⟩)
  have hSfxT := (blockExitsTouched_seq_of_left hL_spec
    (simple_blockTouched glueL hgL hgL_s (fun c _ h => (hFD h.choose c h.choose_spec.1 h.choose_spec.2).2.1))
    (blockExitsTouched_of_det hH (fun _ hpc hc => touchedBelow_of_det hH hHT_raw hpc hc)) (fun _ _ _ => le_rfl)
    (fun c d _ ⟨v, hv, hg⟩ _ hd => by subst hd; obtain ⟨u, hPu, hu, -⟩ := (hFD v c hv hg).2.2; exact ⟨⟨u, hPu, hu⟩, le_rfl⟩)).toBlockTouched
  refine ⟨c0, tP, glueL.length + tSH', hw', gP, fun c => gH (execs glueL c), hb, fun c => ∃ v, FD v c, hload, htP, htS_suf,
    hPre, hPreT, hFP, hhpB, by rw [hsl]; exact block_mono hSfx (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl,
    by rwa [hsl], ?_⟩
  intro tm htm v c' hpc hv hg; have hv' := frameDiscipline_mono hv htm
  obtain ⟨-, -, u, hPu, hSH, hR⟩ := hFD v c' hv' hg
  obtain ⟨-, -, hHpost⟩ := (det_post hSfx (c := c') hpc ⟨v, hv', hg⟩).2
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7⟩, o8⟩ := hHpost u hPu hSH
  exact ⟨⟨v, hv', hg⟩, by rw [hptr, hlen]; exact o2, by rw [hlen]; exact o7, by rw [hptr, hlen]; exact o8,
    by rw [hptr, hlen]; exact hR _ o1 o3 o4 o5 o6⟩

private theorem natDesSerOK_haltT_core {w : ℕ} (M : RAMMacros) (enc : EncFn S₀)
    (pc : PhaseCode) (body : RProg) (lB tB lD HB tD tSH' hw' B : ℕ)
    {Qt St : Ty S₀} (des glueS glueL serSuf : RIs) (hb : ℕ)
    (hlD : des.length = lD) (hlB : body.length = lB) (hpre : pc.pre = des ++ glueS) (hsuf : pc.suf = glueL ++ serSuf)
    (hptr : pc.ptr = regOut) (hlen : pc.len = regLen) (htP : tD + glueS.length ≤ pc.tPre)
    (htS_suf : glueL.length + tSH' + hw' ≤ pc.tSuf) (hgS_s : isSimpleAll glueS = true) (hgL_s : isSimpleAll glueL = true)
    {snap : RSnap} {bs : List Bool} (InD : List Bool → Qt.denote → Prop)
    (hDes : DesOK (spec := wireSpec I) w M enc (phaseProg pc body) 0 lD HB tD Qt InD)
    (hDesT : BlockTouched (spec := wireSpec I) w M (phaseProg pc body) 0 lD (DesPre w HB tD bs) (fun c => c.data.regs regHp + tD))
    (Pser : St.denote → Prop) (PreSer : St.denote → RCfg → Prop) (Out : List Bool → St.denote → Prop)
    (gH : RCfg → RCfg)
    (hH : BlockSpec (spec := wireSpec I) w M (phaseProg pc body) (lD + glueS.length + lB + glueL.length) serSuf.length
      (fun c => ∃ u, Pser u ∧ PreSer u c)
      (fun c c' => ∀ u, Pser u → PreSer u c → SerHaltPost w hw' Out u c c' ∧ c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ B)
      tSH' (fun c => pure (some (gH c))))
    (hHT : BlockTouched (spec := wireSpec I) w M (phaseProg pc body) (lD + glueS.length + lB + glueL.length) serSuf.length
      (fun c => ∃ u, Pser u ∧ PreSer u c) (fun _ => B))
    (c0 : RCfg) (hload : ramLoad w snap bs = some c0) (q : Qt.denote) (hq : InD bs q)
    (hDpre : DesPre w HB tD bs c0) (hc0_hp : c0.data.regs regHp + tD ≤ B)
    {Γ : List (Ty S₀)} (ρ : Env Γ) {t : Ty S₀} {β : Type} (m : t.denote → β)
    (Rel : List Bool × RSnap → β → Prop) (G : t.denote → Prop)
    (hmid : ∀ cD, DesPost w enc HB tD Qt q c0 cD →
      SafeAll w glueS cD ∧ InstrsTouchedBelow B glueS cD ∧ FramePre w enc ρ pc.offs hb pc.dst pc.room tB (execs glueS cD) ∧
      (execs glueS cD).data.regs regHp + tB ≤ B ∧ HaltSufStep w enc pc tB B hb glueL (execs glueS cD) m Rel G Pser PreSer Out) :
    DesSerOKVT I w M enc pc (phaseProg pc body) lB tB snap bs t ρ m Rel G B := by
  set P := phaseProg pc body
  have h0 : BlockAt P 0 (des ++ (glueS ++ (body ++ (glueL ++ (serSuf ++ ([RAMInstr.halt pc.ptr pc.len] : RIs)))))) := by
    simp only [P, phaseProg, hpre, hsuf, List.append_assoc]; exact blockAt_whole _
  have h1 := blockAt_cons_right h0 (o' := lD) (by pm_omega)
  have h3 := blockAt_cons_right (blockAt_cons_right h1 (o' := lD + glueS.length) rfl) (o' := lD + glueS.length + lB) (by pm_omega)
  have hpl : pc.pre.length = lD + glueS.length := by rw [hpre, List.length_append, hlD]
  obtain ⟨gD, hD⟩ := hDes bs q hq
  have hD' : BlockSpec (spec := wireSpec I) w M P 0 lD (fun c => c = c0) (DesPost w enc HB tD Qt q) tD (fun c => pure (some (gD c))) :=
    block_mono hD (fun c _ h => h ▸ hDpre) (fun _ _ _ _ _ h => h) le_rfl
  have hPre := det_seq (o := 0) hD' (by simpa only [Nat.zero_add] using straight_spec (spec := wireSpec I) w M P glueS lD h1.left)
    (by rintro c - rfl - hp; exact (hmid _ hp).1)
  obtain ⟨-, hPpost, -⟩ := det_post hPre (ramLoad_pc hload) rfl; obtain ⟨-, -, hFP, hhpB, hFD⟩ := hmid _ hPpost
  have hPreT := (blockExitsTouched_seq_of_left hD'
    (hDesT.mono (fun _ _ hc => hc ▸ hDpre) (fun _ _ hc => hc ▸ hc0_hp))
    (simple_blockExitsTouched (spec := wireSpec I) (w := w) (M := M) (p := P) (o := 0 + lD) (B := fun _ => B) glueS
      (by simpa only [Nat.zero_add] using h1.left) hgS_s (Pre := fun d => DesPost w enc HB tD Qt q c0 d) (fun d _ hd => (hmid d hd).2.1))
    (fun _ _ _ => le_rfl) (fun _ _ _ hc _ hp => ⟨hc ▸ hp, le_rfl⟩)).toBlockTouched
  exact natDesSerOK_suf_core M enc pc body lB tB (tD + glueS.length) tSH' hw' B glueL serSuf hb hsuf hptr hlen htP htS_suf hgL_s
    (by rw [hpl]; exact h3.left) snap bs c0 hload (fun c => execs glueS (gD c)) gH
    (by rw [hpl]; exact block_mono hPre (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl)
    (by rwa [hpl]) ρ m Rel G hFP hhpB Pser PreSer Out (by rw [hpl]; exact hH) (by rw [hpl]; exact hHT) hFD

theorem natDesSerOK_haltVT {w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : EncFn S₀)
    (pc : PhaseCode) (body : RProg) (lB tB lD HB Hm tD tS B : ℕ) {Qt St : Ty S₀}
    (des : RProg) (S0 : NSerI w enc regLen St []) (hS0 : NSerIT S0)
    (glueS glueL : RIs) (hb : ℕ) (hlD : des.length = lD) (hlB : body.length = lB)
    (hpre : pc.pre = des ++ glueS) (hsuf : pc.suf = glueL ++ natSerSuf S0 (lD + glueS.length + lB + glueL.length))
    (hptr : pc.ptr = regOut) (hlen : pc.len = regLen) (htP : tD + glueS.length ≤ pc.tPre)
    (htS_suf : glueL.length + (2 + 2 * tS) ≤ pc.tSuf) (hgS_s : isSimpleAll glueS = true) (hgL_s : isSimpleAll glueL = true)
    (hHmB : Hm + tS ≤ B) {snap : RSnap} {bs : List Bool} (InD : List Bool → Qt.denote → Prop)
    (hDes : DesOK (spec := wireSpec I) w M enc (phaseProg pc body) 0 lD HB tD Qt InD)
    (hDesT : BlockTouched (spec := wireSpec I) w M (phaseProg pc body) 0 lD (DesPre w HB tD bs) (fun c => c.data.regs regHp + tD))
    (Pser : St.denote → Prop) (Out : List Bool → St.denote → Prop)
    (htS : ∀ u, Pser u → 5 + S0.time u + 5 ≤ tS) (hOut : ∀ u, Pser u → Out (S0.bits u) u)
    (c0 : RCfg) (hload : ramLoad w snap bs = some c0) (q : Qt.denote) (hq : InD bs q)
    (hDpre : DesPre w HB tD bs c0) (hc0_hp : c0.data.regs regHp + tD ≤ B)
    {Γ : List (Ty S₀)} (ρ : Env Γ) {t : Ty S₀} {β : Type} (m : t.denote → β)
    (Rel : List Bool × RSnap → β → Prop) (G : t.denote → Prop)
    (hmid : ∀ cD, DesPost w enc HB tD Qt q c0 cD →
      SafeAll w glueS cD ∧ InstrsTouchedBelow B glueS cD ∧ FramePre w enc ρ pc.offs hb pc.dst pc.room tB (execs glueS cD) ∧
      (execs glueS cD).data.regs regHp + tB ≤ B ∧
      ∀ v c', FrameDiscipline w enc t hb pc.dst pc.room tB (execs glueS cD) v c' → G v →
        SafeAll w glueL c' ∧ InstrsTouchedBelow B glueL c' ∧
        ∃ u, Pser u ∧ NatSerHaltPre w enc HB Hm tS St u (execs glueL c') ∧
          ∀ c'', Out (haltOut w regOut regLen c'') u →
            c''.data.regs regHp = (execs glueL c').data.regs regHp →
            c''.data.regs regFp = (execs glueL c').data.regs regFp →
            c''.data.regs regSt = (execs glueL c').data.regs regSt →
            (∀ a, a < (execs glueL c').data.regs regHp → c''.data.mem a = (execs glueL c').data.mem a) →
            Rel (haltOut w regOut regLen c'', haltSnap w regOut regLen c'') (m v)) :
    DesSerOKVT I w M enc pc (phaseProg pc body) lB tB snap bs t ρ m Rel G B := by
  have hblk := phaseProg_serSuf_blockAt pc body des glueS glueL _ hlD hlB hpre hsuf
  obtain ⟨tSH', hw', gH, hle, hH⟩ := natSerHalt_spec_regOut (spec := wireSpec I) hw M enc (phaseProg pc body) _ HB Hm tS S0 Pser Out htS hOut hblk
  exact natDesSerOK_haltT_core M enc pc body lB tB lD HB tD tSH' hw' B des glueS glueL _ hb hlD hlB hpre hsuf hptr hlen htP
    (by pm_omega) hgS_s hgL_s InD hDes hDesT Pser (NatSerHaltPre w enc HB Hm tS St) Out gH
    (block_mono hH (fun _ _ h => h) (fun c _ _ _ _ hp u hu hSH => let ⟨h1, h2⟩ := hp u hu hSH; ⟨h1, by have := hSH.2.2.1; pm_omega⟩) le_rfl)
    ((natSerSuf_touched (spec := wireSpec I) hw M enc (phaseProg pc body) _ HB Hm tS S0 hS0 Pser htS hblk).mono
      (fun _ _ h => h) (fun _ _ ⟨_, _, _, _, hHm, _⟩ => by pm_omega)) c0 hload q hq hDpre hc0_hp ρ m Rel G hmid

private theorem natDesSerOK_haltVST {w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : EncFn S₀)
    (pc : PhaseCode) (body : RProg) (lB tB lD extra stk HB Hm tD tS B : ℕ) {Qt St : Ty S₀}
    (des : RProg) (S0 : NSerS w enc regLen stk St []) (hS0 : NSerST S0)
    (glueS glueL : RIs) (hb : ℕ) (hlD : des.length = lD) (hlB : body.length = lB)
    (hpre : pc.pre = des ++ glueS) (hsuf : pc.suf = glueL ++ natSerSufS extra S0 (lD + glueS.length + lB + glueL.length))
    (hptr : pc.ptr = regOut) (hlen : pc.len = regLen) (htP : tD + glueS.length ≤ pc.tPre)
    (htS_suf : glueL.length + (3 + 2 * tS) ≤ pc.tSuf) (hgS_s : isSimpleAll glueS = true) (hgL_s : isSimpleAll glueL = true)
    (hHmB : Hm + tS ≤ B) {snap : RSnap} {bs : List Bool} (InD : List Bool → Qt.denote → Prop)
    (hDes : DesOK (spec := wireSpec I) w M enc (phaseProg pc body) 0 lD HB tD Qt InD)
    (hDesT : BlockTouched (spec := wireSpec I) w M (phaseProg pc body) 0 lD (DesPre w HB tD bs) (fun c => c.data.regs regHp + tD))
    (Pser : St.denote → Prop) (Out : List Bool → St.denote → Prop)
    (htS : ∀ u, Pser u → extra + stk + (5 + S0.time u + 5) ≤ tS) (hOut : ∀ u, Pser u → Out (S0.bits u) u)
    (c0 : RCfg) (hload : ramLoad w snap bs = some c0) (q : Qt.denote) (hq : InD bs q)
    (hDpre : DesPre w HB tD bs c0) (hc0_hp : c0.data.regs regHp + tD ≤ B)
    {Γ : List (Ty S₀)} (ρ : Env Γ) {t : Ty S₀} {β : Type} (m : t.denote → β)
    (Rel : List Bool × RSnap → β → Prop) (G : t.denote → Prop)
    (hmid : ∀ cD, DesPost w enc HB tD Qt q c0 cD →
      SafeAll w glueS cD ∧ InstrsTouchedBelow B glueS cD ∧ FramePre w enc ρ pc.offs hb pc.dst pc.room tB (execs glueS cD) ∧
      (execs glueS cD).data.regs regHp + tB ≤ B ∧ HaltSufStep w enc pc tB B hb glueL (execs glueS cD) m Rel G Pser (NatSerHaltPreS w enc extra HB Hm tS St) Out) :
    DesSerOKVT I w M enc pc (phaseProg pc body) lB tB snap bs t ρ m Rel G B := by
  have hblk := phaseProg_serSuf_blockAt pc body des glueS glueL _ hlD hlB hpre hsuf
  obtain ⟨tSH', hw', gH, hle, hH⟩ := natSerHaltS_spec_regOut (spec := wireSpec I) hw M enc (phaseProg pc body) _ extra stk HB Hm tS S0 Pser Out htS hOut hblk
  exact natDesSerOK_haltT_core M enc pc body lB tB lD HB tD tSH' hw' B des glueS glueL _ hb hlD hlB hpre hsuf hptr hlen htP
    (by pm_omega) hgS_s hgL_s InD hDes hDesT Pser (NatSerHaltPreS w enc extra HB Hm tS St) Out gH
    (block_mono hH (fun _ _ h => h) (fun c _ _ _ _ hp u hu hSH => let ⟨h1, h2⟩ := hp u hu hSH; ⟨h1, by have := hSH.2.2.1; pm_omega⟩) le_rfl)
    ((natSerSufS_touched (spec := wireSpec I) hw M enc (phaseProg pc body) _ extra stk HB Hm tS S0 hS0 Pser htS hblk).mono
      (fun _ _ h => h) (fun _ _ ⟨_, _, _, _, hHm, _⟩ => by pm_omega)) c0 hload q hq hDpre hc0_hp ρ m Rel G hmid

end HaltCoreSec

/-! ### 5. Concrete Phase `DesSerOKT`/`DesSerOKGT` Theorems & `_strong` Corollaries -/

private theorem desStore_frame2 {S₀ : Sig} {w : ℕ} {enc : EncFn S₀}
    {FB HB dst room tD tB Hm B : ℕ} {σ Qt : Ty S₀} {snap : RSnap}
    {bs : List Bool} {s : σ.denote} {q : Qt.denote} {cD : RCfg}
    (hL : LayoutOK FB HB dst room) (hFm : Fits w Hm) (hHmB : Hm + 0 ≤ B) (hinv1 : HB ≤ snap.data.regs regHp)
    (hinv3 : Repr w enc HB (snap.data.regs regHp) snap.data.mem σ s (snap.data.regs regSt))
    (hin : InOK w HB bs) (hhpB : snap.data.regs regHp + tD + tB ≤ Hm) (hD : DesPost w enc HB tD Qt q (loadCfg w snap bs) cD) :
    let c1 := execs (stStoreCode FB) cD
    c1.data.regs regFp = FB ∧ c1.data.regs regHp = cD.data.regs regHp ∧
    snap.data.regs regHp ≤ cD.data.regs regHp ∧ cD.data.regs regHp ≤ snap.data.regs regHp + tD ∧
    SafeAll w (stStoreCode FB) cD ∧ InstrsTouchedBelow B (stStoreCode FB) cD ∧
    Repr w enc HB (cD.data.regs regHp) c1.data.mem σ s (c1.data.mem FB) ∧
    Repr w enc HB (cD.data.regs regHp) c1.data.mem Qt q (c1.data.mem (FB + 1)) ∧
    FramePre w enc (.cons s (.cons q .nil) : Env [σ, Qt]) [0, 1] HB dst room tB c1 ∧ c1.data.regs regHp + tB ≤ B := by
  obtain ⟨hdst, hHB0, hFB⟩ := hL
  obtain ⟨f1, f2, f3, f4, _, f6, f7, f8⟩ := desStore_facts w enc FB HB tD Qt q (loadCfg w snap bs) hD (by pm_omega)
  change snap.data.regs regHp ≤ _ at f3; change _ ≤ snap.data.regs regHp + tD at f4; change _ = snap.data.regs regSt at f6
  obtain ⟨c1, hc1⟩ : ∃ d, execs (stStoreCode FB) cD = d := ⟨_, rfl⟩
  rw [hc1] at f1 f2 f6 f7 f8 ⊢
  have hs : Repr w enc HB (cD.data.regs regHp) c1.data.mem σ s (c1.data.mem FB) := by
    rw [f6]; exact Repr_transfer w enc (fun a ha1 ha2 => by
      rw [f8 a (by change a < snap.data.regs regHp; exact ha2) (by pm_omega) (by pm_omega)]
      exact writeWords_input_ge _ bs w a (by have := hin.2; pm_omega)) (by pm_omega) σ s _ hinv3
  refine ⟨f1, f2, f3, f4, stStoreCode_safe w FB cD (fits_mono hFm (by pm_omega)), stStoreCode_instrsTouchedBelow FB B cD (by pm_omega),
    hs, f7, ?_, by rw [f2]; pm_omega⟩
  show FrameRepr _ _ _ _ _ _ _ _ ∧ (∀ o ∈ [0, 1], o < dst) ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  rw [f1, f2]
  exact ⟨⟨hs, f7, trivial⟩, fun o ho => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; pm_omega, hHB0, by pm_omega, by pm_omega, fits_mono hFm (by pm_omega),
    ⟨Repr_valFitsW w enc _ _ _ σ s _ hs, Repr_valFitsW w enc _ _ _ Qt q _ f7, trivial⟩⟩

private theorem inv_step_bounds {w HB Δ Q tD tB tS k k' hp : ℕ} (hk : k' < k) (hkQ : k ≤ Q)
    (hΔ : tD + tB ≤ Δ) (hhp : hp ≤ HB + (Q - k + 1) * Δ) (hWH : Fits w (Hmax HB Δ Q + tS)) :
    hp + tD + tB ≤ HB + (Q - k' + 1) * Δ ∧ HB + (Q - k' + 1) * Δ ≤ Hmax HB Δ Q ∧ Fits w (Hmax HB Δ Q) := by
  have h1 : (Q - k + 1) * Δ + Δ ≤ (Q - k' + 1) * Δ := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by pm_omega)
  have h2 : (Q - k' + 1) * Δ ≤ (Q + 2) * Δ := Nat.mul_le_mul_right _ (by pm_omega)
  have : Hmax HB Δ Q = HB + (Q + 2) * Δ := rfl
  exact ⟨by pm_omega, by pm_omega, fits_mono hWH (by pm_omega)⟩

private theorem desPre_of_inOK {w HB Hm tD tS : ℕ} {snap : RSnap} {bs : List Bool}
    (hWH : Fits w (Hm + tS)) (hHB0 : 0 < HB) (hHp : HB ≤ snap.data.regs regHp) (hin : InOK w HB bs)
    (hΔ : snap.data.regs regHp + tD ≤ Hm) : DesPre w HB tD bs (loadCfg w snap bs) :=
  ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, hHp,
    fits_mono hWH (by show snap.data.regs regHp + tD ≤ Hm + tS; pm_omega)⟩

private theorem framePre3 {S₀ : Sig} {w FB HB dst room tB Hm : ℕ} {enc : EncFn S₀}
    {A B C : Ty S₀} {a : A.denote} {b : B.denote} {c : C.denote} {c1 : RCfg}
    (hL : LayoutOK FB HB dst room) (hdst : 2 < dst) (hFm : Fits w Hm) (hfp : c1.data.regs regFp = FB)
    (hH1 : HB ≤ c1.data.regs regHp) (hH2 : c1.data.regs regHp + tB ≤ Hm)
    (hA : Repr w enc HB (c1.data.regs regHp) c1.data.mem A a (c1.data.mem FB))
    (hB : Repr w enc HB (c1.data.regs regHp) c1.data.mem B b (c1.data.mem (FB + 1)))
    (hC : Repr w enc HB (c1.data.regs regHp) c1.data.mem C c (c1.data.mem (FB + 2))) :
    FramePre w enc (.cons a (.cons b (.cons c .nil)) : Env [A, B, C]) [0, 1, 2] HB dst room tB c1 := by
  obtain ⟨_, hHB0, hFB⟩ := hL
  show FrameRepr _ _ _ _ _ _ _ _ ∧ (∀ o ∈ [0, 1, 2], o < dst) ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  rw [hfp]
  exact ⟨⟨hA, hB, hC, trivial⟩, fun o ho => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; pm_omega, hHB0, by pm_omega, hH1, fits_mono hFm (by pm_omega),
    ⟨Repr_valFitsW w enc _ _ _ A a _ hA, Repr_valFitsW w enc _ _ _ B b _ hB, Repr_valFitsW w enc _ _ _ C c _ hC, trivial⟩⟩

private theorem repr_upd_transfer {S₀ : Sig} {w HB H1 H2 : ℕ} {enc : EncFn S₀}
    {m0 m1 : ℕ → ℕ} {t : Ty S₀} {v : t.denote} {p1 p2 : ℕ}
    (hag : AgreeOn HB H1 m0 m1) (hle : H1 ≤ H2) (hr : Repr w enc HB H1 m0 t v p1) (hp : p2 = p1) :
    Repr w enc HB H2 m1 t v p2 := hp ▸ Repr_transfer w enc hag hle t v p1 hr

private theorem pairQLoad_suf_step {S : Setup} {ℓ w FB HB dst room Hm tB tS B qSlot : ℕ}
    {Pt : Type} [BitCodec Pt] {σ : Ty (atomicSig ℓ Pt)} {t : (BhG S ℓ).Domain}
    {c1 c' : RCfg} {v : (Ty.prod (Sat S ℓ Pt w).R σ).denote}
    (hL : LayoutOK FB HB dst room) (hqSlot : qSlot < dst) (hFm : Fits w Hm) (hWH : Fits w (Hm + tS)) (hB : Hm + tS ≤ B)
    (hfp : c1.data.regs regFp = FB) (hH1 : HB ≤ c1.data.regs regHp) (hH2 : c1.data.regs regHp + tB ≤ Hm)
    (hqA : Repr w (aEnc ℓ Pt) HB (c1.data.regs regHp) c1.data.mem (Sat S ℓ Pt w).Q
      ((Sat S ℓ Pt w).qenc t) (c1.data.mem (FB + qSlot)))
    (hFD : FrameDiscipline w (aEnc ℓ Pt) (.prod (Sat S ℓ Pt w).R σ) HB dst room tB c1 v c')
    (htSv : 2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time ((Sat S ℓ Pt w).qenc t, v.1) + 5) ≤ tS) :
    SafeAll w (pairQLoadCode dst qSlot) c' ∧ InstrsTouchedBelow B (pairQLoadCode dst qSlot) c' ∧
    NatSerHaltPreS w (aEnc ℓ Pt) 2 HB Hm tS (.prod (Sat S ℓ Pt w).Q (Sat S ℓ Pt w).R)
      ((Sat S ℓ Pt w).qenc t, v.1) (execs (pairQLoadCode dst qSlot) c') ∧
    ∀ c'' : RCfg, c''.data.regs regHp = (execs (pairQLoadCode dst qSlot) c').data.regs regHp →
      c''.data.regs regSt = (execs (pairQLoadCode dst qSlot) c').data.regs regSt →
      (∀ a, a < (execs (pairQLoadCode dst qSlot) c').data.regs regHp → c''.data.mem a = (execs (pairQLoadCode dst qSlot) c').data.mem a) →
      c''.data.regs regHp = c'.data.regs regHp ∧ Repr w (aEnc ℓ Pt) HB (c''.data.regs regHp) c''.data.mem σ v.2 (c''.data.regs regSt) := by
  obtain ⟨_, hHB0, hFB⟩ := hL; obtain ⟨d1, d2, d3, ⟨-, xp1, x2, x3, x4⟩, d5⟩ := hFD
  rw [hfp] at d1 xp1 x2 x3 x4 d5; obtain ⟨g1, g2, g3, -, g5⟩ := pairQLoadCode_exec dst qSlot c'; rw [d1] at g2 g5
  obtain ⟨w0, w1, w2⟩ := upd2_apply c'.data.mem (c'.data.mem (FB + qSlot)) (c'.data.mem (c'.data.mem (FB + dst))) (c'.data.regs regHp)
  have hqR' : Repr w (aEnc ℓ Pt) HB (c'.data.regs regHp) c'.data.mem (Sat S ℓ Pt w).Q
      ((Sat S ℓ Pt w).qenc t) (c'.data.mem (FB + qSlot)) := by
    rw [d5 (FB + qSlot) (by pm_omega) (Or.inl (by pm_omega))]
    exact Repr_transfer w (aEnc ℓ Pt) (fun a _ ha2 => d5 a ha2 (Or.inr (by pm_omega))) d2 _ _ _ hqA
  have hagL : AgreeOn HB (c'.data.regs regHp) c'.data.mem (execs (pairQLoadCode dst qSlot) c').data.mem := fun a _ ha => by rw [g5]; exact w2 a ha
  let fm := fun {n} (h : n ≤ Hm) => fits_mono hFm h
  refine ⟨pairQLoadCode_safe w dst qSlot c' (by rw [d1]; exact fm (by pm_omega)) (by rw [d1]; exact fm (by pm_omega))
      (fm (by pm_omega)) (fm (by pm_omega)) (by rw [d1]; exact fm (by pm_omega)) (fits_mono hWH (by pm_omega)),
    pairQLoadCode_instrsTouchedBelow dst qSlot B c' (by rw [d1]; pm_omega) (by rw [d1]; pm_omega) (by rw [d1]; pm_omega) (by pm_omega),
    ⟨by rw [g1, g3]; exact ⟨by pm_omega, by pm_omega, le_rfl,
      repr_upd_transfer hagL (by pm_omega) hqR' (by rw [g5, w0]), repr_upd_transfer hagL (by pm_omega) x3 (by rw [g5, w1])⟩,
      by rw [g3]; pm_omega, by rw [g3]; pm_omega, hWH⟩,
    fun c'' o3 o5 o6 => ⟨by rw [o3, g3], by
      rw [o3, g3, o5, g2]
      exact Repr_stable w (aEnc ℓ Pt) (fun a _ ha => by rw [o6 a (by rw [g3]; exact ha)]; exact hagL a (by pm_omega) ha) σ v.2 _ x4⟩⟩

private theorem boolLayA_desOKT {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} [BitCodec (WDom I)]
    [BitCodec (WPair I)]
    (hw : 0 < w) (M : RAMMacros) (P : RProg) (HB tD : ℕ) (b : Bool) (htD : w + 50 ≤ tD)
    (hblk : BlockAt P 0 (ndesPhaseCode w (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial 0)) :
    let bs := (nativeWire false).encode b
    DesOK (spec := wireSpec I) w M (aEnc ℓ Pt) P 0 (natDesLen (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial) HB tD .bool
      (fun bs' q' => bs' = bs ∧ q' = b) ∧
    BlockTouched (spec := wireSpec I) w M P 0 (natDesLen (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial)
      (DesPre w HB tD bs) (fun c => c.data.regs regHp + tD) := by
  have htdB : ndesSlopeTD (boolLayA (ℓ := ℓ) (Pt := Pt)) w ((nativeWire false).encode b).length ≤ tD := by
    rw [show ((nativeWire false).encode b).length = 1 by cases b <;> rfl]; dsimp only [boolLayA, ndesSlopeTD, laySlope, layConst]; pm_omega
  have h := Compile.Touched.NativePhase.ndesPhase_desOKT (spec := wireSpec I) (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl hw M P 0 HB tD
    (fun bs' q' => bs' = (nativeWire false).encode b ∧ q' = b)
    (fun _ _ ⟨hb, hq⟩ => ⟨hb ▸ hq ▸ (boolLayA_layEnc b).symm, hq ▸ boolLayA_layOK b, trivial, hb ▸ htdB⟩) hblk
  exact ⟨h.1, h.2 _ _ ⟨rfl, rfl⟩⟩

private theorem bool_out_ok (v : Bool) {p1 : List Bool} (o1 : p1 = bEnc v) :
    p1 = bEnc v ∧ p1 ≠ [] ∧ (nativeWire false).decode p1 = some (v, []) ∧ (nativeWire false).decodeOut p1 = v := by
  subst o1
  exact ⟨rfl, by cases v <;> exact List.cons_ne_nil _ _, by simpa only [nativeWire, List.append_nil, id_eq] using lawfulBitCodec_bool v [],
    nativeWire_decodeOut_encode lawfulBitCodec_bool _ v⟩

private theorem prefixCtx_out_ok {S : Setup} {ℓ : ℕ} {Pt : Type} [Inhabited Pt] [BitCodec Pt] (v : PrefixCtx) {p1 : List Bool}
    (o1 : p1 = bEnc v) :
    p1 = bEnc v ∧ p1 ≠ [] ∧ (prefixWire S ℓ Pt).cCh.decode p1 = some (v, []) ∧ (prefixWire S ℓ Pt).cCh.decodeOut p1 = v := by
  subst o1
  exact ⟨rfl, by simpa only [prefixCtxSerA_bits] using prefixCtxSerA_bits_ne_nil (ℓ := ℓ) (Pt := Pt) 0 [] v,
    by simpa only [prefixWire, nativeWire, List.append_nil, id_eq] using lawful_prefixCtx v [],
    nativeWire_decodeOut_encode lawful_prefixCtx _ v⟩

private theorem bhResp_out_ok {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (π : List Bool) (t : (BhG S ℓ).Domain)
    (r : (Sat S ℓ Pt w).R.denote) {p1 : List Bool}
    (o1 : p1 = (bhRespPairSer S ℓ w Pt π).bits ((Sat S ℓ Pt w).qenc t, r)) :
    p1 = bhEnc S ℓ t ((Sat S ℓ Pt w).rdec t r) ∧
    p1 ≠ [] ∧ (bhGame S ℓ).decR t p1 = (Sat S ℓ Pt w).rdec t r :=
  o1 ▸ ⟨bhRespPairSer_bits S ℓ w Pt π t r, bhRespPairSer_bits_ne_nil S ℓ w Pt π t r, bhGame_decR_bhRespPairSer S ℓ w Pt π t r⟩

private theorem invN_haltSnap {S₀ : Sig} {w HB Δ Q n hp' st' : ℕ} {enc : EncFn S₀}
    {σ : Ty S₀} {s : σ.denote} {m0 : ℕ → ℕ} {c'' : RCfg}
    (h1 : HB ≤ hp') (h2 : hp' ≤ HB + (Q - n + 1) * Δ) (hHp : c''.data.regs regHp = hp') (hSt : c''.data.regs regSt = st')
    (hag : AgreeOn HB hp' m0 c''.data.mem) (hr : Repr w enc HB hp' m0 σ s st') :
    InvN w enc HB Δ Q σ n (haltSnap w regOut regLen c'') s := by
  simp only [InvN, haltSnap]; rw [hHp, hSt]; exact ⟨h1, h2, Repr_stable w enc hag σ s st' hr⟩

section PhaseNoSetup
variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]

section PhaseInitSec
variable {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
  [BitCodec (WDom I)] [BitCodec (WPair I)]

theorem compInit_dsInit_touched (hw : 0 < w) (M : RAMMacros) (FB HB dst room Δ Q xMax lB tB tD tS B : ℕ)
    {σ : Ty (atomicSig ℓ Pt)} (body : RProg) (hlB : body.length = lB)
    (cIn cAIn : WireCodec Unit) (hcIn : cIn = nativeWire ()) (hcAIn : cAIn = nativeWire ())
    (hW : NatWidthOK w HB Δ Q tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (htD : w + 25 ≤ tD) (htS : 10 ≤ tS) (hB : Hmax HB Δ Q + tS ≤ B) :
    DesSerOKT I w M (aEnc ℓ Pt) (compInitPC ℓ w Pt hw FB HB room xMax lB tD tS dst)
      (phaseProg (compInitPC ℓ w Pt hw FB HB room xMax lB tD tS dst) body) lB tB
      (RAMSnapshot.empty numRegs) (cIn.encode ()) (.prod .unit σ) (.cons () .nil : Env [.unit]) id
      (fun (p : List Bool × RSnap) (z : Unit × σ.denote) =>
        (p.1 = bEnc z.1 ∧ cAIn.decode p.1 = some (z.1, []) ∧ cAIn.decodeOut p.1 = z.1) ∧
        InvN w (aEnc ℓ Pt) HB Δ Q σ Q p.2 z.2) B := by
  subst hcIn; subst hcAIn
  set pc := compInitPC ℓ w Pt hw FB HB room xMax lB tD tS dst with hpcDef
  set P := phaseProg pc body; set bs := (nativeWire ()).encode ()
  set lD := natDesLen (aEnc ℓ Pt) hw (unitLayA (ℓ := ℓ) (Pt := Pt)) trivial with hlD
  obtain ⟨-, hWH⟩ := hW; obtain ⟨hdst, hHB0, hFB⟩ := hL; set Hm := Hmax HB Δ Q
  have hk3 : Δ ≤ (Q + 2) * Δ := Nat.le_mul_of_pos_left _ (by pm_omega); have : Hm = HB + (Q + 2) * Δ := rfl
  have hFm : Fits w Hm := fits_mono hWH (by pm_omega); have hHBf : Fits w HB := fits_mono hFm (by pm_omega)
  have hin : InOK w HB bs := ⟨fits_mono hWH (by change 0 ≤ _; pm_omega), by
    change (packBits w ([] : List Bool)).length + 1 ≤ HB; rw [packBits_length hw]
    simp only [List.length_nil, wordsFor, show w ≠ 0 by pm_omega, ↓reduceIte, Nat.zero_add, Nat.div_eq_of_lt (show w - 1 < w by pm_omega)]; pm_omega⟩
  have hload := ramLoad_eq w HB (RAMSnapshot.empty numRegs) bs hin hHBf
  set c0 := loadCfg w (RAMSnapshot.empty numRegs) bs
  have h0 : BlockAt P 0 (([RAMInstr.const regHp HB] : RIs) ++ (ndesPhaseCode w (aEnc ℓ Pt) hw (unitLayA (ℓ := ℓ) (Pt := Pt)) trivial 1 ++
      (stStoreCode FB ++ (body ++ (pairLoadCode dst ++ (natSerSuf (unitSerA (ℓ := ℓ) (Pt := Pt) w []) (1 + lD + 5 + lB + 7) ++ ([RAMInstr.halt regOut regLen] : RIs))))))) := by
    simp only [P, hpcDef, compInitPC, phaseProg, natInitPC, hlD, List.append_assoc]; exact blockAt_whole _
  have h0' := blockAt_cons_right h0 (o' := 1) rfl
  have h1 := blockAt_cons_right h0' (o' := 1 + lD) (by rw [hlD, ndesPhaseCode_len_natDesLen _ hw (unitLayA (ℓ := ℓ) (Pt := Pt)) trivial 1])
  have h3 := blockAt_cons_right (blockAt_cons_right h1 (o' := 1 + lD + 5) rfl) (o' := 1 + lD + 5 + lB) (by pm_omega)
  have h4 := blockAt_cons_right h3 (o' := 1 + lD + 5 + lB + 7) rfl
  have htdU : ndesSlopeTD (unitLayA (ℓ := ℓ) (Pt := Pt)) w bs.length ≤ tD := by
    have : bs.length = 0 := rfl; rw [this]; simp only [unitLayA, ndesSlopeTD, laySlope, layConst]; pm_omega
  have hDesOKT := Compile.Touched.NativePhase.ndesPhase_desOKT (spec := wireSpec I) (unitLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl hw M P 1 HB tD
    (fun bs' q' => bs' = bs ∧ q' = ()) (fun _ _ ⟨hb, hq⟩ => ⟨hb ▸ hq ▸ (unitLayA_layEnc ()).symm, hq ▸ unitLayA_layOK (), trivial, hb ▸ htdU⟩) h0'.left
  obtain ⟨gD, hD⟩ := hDesOKT.1 bs () ⟨rfl, rfl⟩
  obtain ⟨cA, hcA⟩ : ∃ d, execs [RAMInstr.const regHp HB] c0 = d := ⟨_, rfl⟩
  have hA1 : cA.data.regs regHp = HB := by rw [← hcA]; ram_fast []
  have hA_m : cA.data.mem = c0.data.mem := by rw [← hcA]; rfl
  have hDpre : DesPre w HB tD bs cA := ⟨fun i hi => by rw [hA_m]; exact writeWords_input_lt _ bs w i hi, hin.2, hHB0, by pm_omega, by rw [hA1]; exact fits_mono hWH (by pm_omega)⟩
  have hP0 := det_seq (o := 0) (la := 1)
    (block_mono (straight_spec (spec := wireSpec I) w M P [.const regHp HB] 0 h0.left) (Pre' := fun c => c = c0)
      (fun _ _ _ => ⟨hHBf, trivial⟩) (fun _ _ _ _ _ h => h) le_rfl)
    (Compile.Phase.desStore_spec w M (aEnc ℓ Pt) P 1 lD FB HB tD .unit bs () hD h1.left (fits_mono hFm (by pm_omega)))
    (by rintro c - rfl - -; rw [hcA]; exact hDpre)
  rw [show 1 + (lD + 5) = 1 + lD + 5 by pm_omega] at hP0
  obtain ⟨-, -, -, hPpost, -⟩ := det_post hP0 (c := c0) rfl rfl
  rw [hcA] at hPpost
  obtain ⟨f1, f2, f3, f4, -, -, f7, -⟩ := desStore_facts w (aEnc ℓ Pt) FB HB tD .unit () cA hPpost (by pm_omega)
  rw [hA1] at f3 f4
  have hpl : pc.pre.length = 1 + lD + 5 := by
    simp only [hpcDef, compInitPC, natInitPC, List.length_append, List.length_cons, List.length_nil, stStoreCode]
    rw [ndesPhaseCode_len_natDesLen (aEnc ℓ Pt) hw (unitLayA (ℓ := ℓ) (Pt := Pt)) trivial 1, ← hlD]; pm_omega
  obtain ⟨tSH', hw', gH, hSH_le, hH⟩ := natSerHalt_spec_regOut (spec := wireSpec I) hw M (aEnc ℓ Pt) P
    (1 + lD + 5 + lB + 7) HB Hm tS (unitSerA (ℓ := ℓ) (Pt := Pt) w []) (fun _ => True)
    (fun bs' a => bs' = (unitSerA (ℓ := ℓ) (Pt := Pt) w []).bits a) (fun _ _ => by rw [unitSerA_time]; pm_omega) (fun _ _ => rfl) h4.left
  refine natDesSerOK_suf_core M (aEnc ℓ Pt) pc body lB tB (1 + (tD + 5)) tSH' hw' B (pairLoadCode dst)
    (natSerSuf (unitSerA (ℓ := ℓ) (Pt := Pt) w []) (1 + lD + 5 + lB + 7)) HB rfl rfl rfl
    (by simp only [hpcDef, compInitPC, natInitPC]; pm_omega) (by simp only [hpcDef, compInitPC, natInitPC, pairLoadCode, List.length_cons, List.length_nil]; pm_omega)
    rfl (by rw [hpl]; exact h3.left) (RAMSnapshot.empty numRegs) bs c0 hload
    (fun c => execs (stStoreCode FB) (gD (execs [.const regHp HB] c))) gH
    (by rw [hpl]; exact block_mono hP0 (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl)
    (by rw [hpl]; exact (show 1 + (lD + 5) = 1 + lD + 5 by pm_omega) ▸
      (Compile.Touched.Phase.initDesStore_blockTouched (o := 0) h0.left hHBf (hlD ▸ hDesOKT) h1.left (by pm_omega)
        (⟨rfl, rfl⟩ : bs = bs ∧ () = ())).mono (fun _ _ h => h ▸ by change DesPre w HB tD bs (execs [RAMInstr.const regHp HB] c0); rw [hcA]; exact hDpre) (fun _ _ _ => by pm_omega))
    (.cons () .nil : Env [.unit]) id _ (fun _ => True)
    (by show FrameRepr _ _ _ _ _ _ _ _ ∧ (∀ o ∈ [1], o < pc.dst) ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
        simp only [hpcDef, compInitPC, natInitPC]; rw [hcA, f1, f2]
        exact ⟨⟨f7, trivial⟩, fun o ho => by simp only [List.mem_singleton] at ho; pm_omega, hHB0, by pm_omega, by pm_omega, fits_mono hFm (by pm_omega),
          ⟨Repr_valFitsW w (aEnc ℓ Pt) _ _ _ .unit () _ f7, trivial⟩⟩)
    (by change _ + tB ≤ B; rw [hcA, f2]; pm_omega) (fun _ => True) (fun u => NatSerHaltPre w (aEnc ℓ Pt) HB Hm tS .unit u)
    (fun bs' a => bs' = (unitSerA (ℓ := ℓ) (Pt := Pt) w []).bits a)
    (by rw [hpl]; exact block_mono hH (fun _ _ h => h) (fun c _ _ _ _ hp u hu hSH => let ⟨h1, h2⟩ := hp u hu hSH; ⟨h1, by have := hSH.2.2.1; pm_omega⟩) le_rfl)
    (by rw [hpl]; change BlockTouched _ _ _ (1 + lD + 5 + lB + 7) _ _ _
        refine (natSerSuf_touched (spec := wireSpec I) hw M (aEnc ℓ Pt) P (1 + lD + 5 + lB + 7) HB Hm tS
          (unitSerA (ℓ := ℓ) (Pt := Pt) w []) (unitSerA_t w []) (fun _ => True)
          (fun _ _ => by rw [unitSerA_time]; pm_omega) h4.left).mono (fun _ _ h => h) (fun _ _ ⟨_, _, _, _, hHm, _⟩ => by pm_omega)) ?_
  rintro v c' ⟨d1, d2, d3, ⟨-, xp1, x2, x3, x4⟩, -⟩ _
  simp only [hcA, f1, f2, hpcDef, compInitPC, natInitPC] at d1 d2 d3 xp1 x2 x3 x4
  obtain ⟨e1, e2, e3, -, e5⟩ := pairLoadCode_exec dst c'
  refine ⟨pairLoadCode_safe w dst c' (fits_mono hFm (by pm_omega)) (by rw [d1]; exact fits_mono hFm (by pm_omega))
      (by rw [d1]; exact fits_mono hFm (by pm_omega)),
    pairLoadCode_instrsTouchedBelow dst B c' (by rw [d1]; pm_omega) (by rw [d1]; pm_omega),
    v.1, trivial, ⟨by rw [e1, e3, e5, d1]; exact x3, by rw [e3]; pm_omega, by rw [e3]; pm_omega, hWH⟩,
    fun c'' o1 o3 _ o5 o6 => ⟨by rw [o1, unitSerA_bits]; cases v.1; exact ⟨rfl, rfl, rfl⟩,
      invN_haltSnap (by pm_omega) (by rw [Nat.sub_self, zero_add, one_mul]; pm_omega) (o3.trans e3) (o5.trans (e2.trans (d1 ▸ rfl)))
        (fun a _ ha => by rw [o6 a (by rw [e3]; exact ha), e5]) x4⟩⟩

theorem compInit_dsInit (hw : 0 < w) (M : RAMMacros) (FB HB dst room Δ Q xMax lB tB tD tS : ℕ)
    {σ : Ty (atomicSig ℓ Pt)} (body : RProg) (hlB : body.length = lB)
    (cIn cAIn : WireCodec Unit) (hcIn : cIn = nativeWire ()) (hcAIn : cAIn = nativeWire ())
    (hW : NatWidthOK w HB Δ Q tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ) (htD : w + 25 ≤ tD) (htS : 10 ≤ tS) :
    DesSerOK I w M (aEnc ℓ Pt) (compInitPC ℓ w Pt hw FB HB room xMax lB tD tS dst)
      (phaseProg (compInitPC ℓ w Pt hw FB HB room xMax lB tD tS dst) body) lB tB
      (RAMSnapshot.empty numRegs) (cIn.encode ()) (.prod .unit σ) (.cons () .nil : Env [.unit]) id
      (fun (p : List Bool × RSnap) (z : Unit × σ.denote) => cAIn.decodeOut p.1 = z.1 ∧ InvN w (aEnc ℓ Pt) HB Δ Q σ Q p.2 z.2) :=
  DesSerOKT.toDesSerOK (DesSerOKVT.mono_G_Rel_B (compInit_dsInit_touched hw M FB HB dst room Δ Q xMax lB tB tD tS
    (Hmax HB Δ Q + tS) body hlB cIn cAIn hcIn hcAIn hW hL hΔ htD htS le_rfl) (fun _ _ => trivial) (fun _ _ _ h => ⟨h.1.2.2, h.2⟩) le_rfl)

end PhaseInitSec

section PhaseFinSec
variable {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
  [BitCodec (WDom I)] [BitCodec (WPair I)]

theorem compFin2_dsFin_touched (hw : 0 < w) (M : RAMMacros) (A : AnsPred I) (FB HB dst room Δ q₁ q₂ xMax lB tB tD tS B : ℕ)
    {σ : Ty (atomicSig ℓ Pt)} (body : RProg) (hlB : body.length = lB)
    (cm : Comp O I [σ, .bool, .bool] .bool) (cAOut cIn₂ cOut : WireCodec Bool)
    (hcAOut : cAOut = nativeWire false) (hcIn₂ : cIn₂ = nativeWire false) (hcOut : cOut = nativeWire false)
    {s : σ.denote} {b y : Bool} {n : ℕ} (hn : n ≤ q₂) {snap : RSnap}
    (hW : NatWidthOK w HB Δ (q₁ + q₂ + 1) tS) (hL : LayoutOK FB HB dst room) (hdst : 2 < dst)
    (hΔ : tD + tB ≤ Δ) (htD : w + 90 ≤ tD) (htS : 23 ≤ tS) (hinv : Inv2N w (aEnc ℓ Pt) HB Δ q₁ q₂ σ n snap s)
    (hin : InOK w HB (cAOut.encode b ++ cIn₂.encode y)) (hB : Hmax HB Δ (q₁ + q₂ + 1) + tS ≤ B) :
    DesSerOKGT I w M (aEnc ℓ Pt) A (compFin2PC ℓ w Pt hw FB room xMax lB tD tS dst)
      (phaseProg (compFin2PC ℓ w Pt hw FB room xMax lB tD tS dst) body) lB tB snap (cAOut.encode b ++ cIn₂.encode y) cm
      (.cons s (.cons b (.cons y .nil)) : Env [σ, .bool, .bool]) id
      (fun (p : List Bool × RSnap) (o : Bool) =>
        p.1 = bEnc o ∧ p.1 ≠ [] ∧ cOut.decode p.1 = some (o, []) ∧ cOut.decodeOut p.1 = o) B := by
  subst hcAOut; subst hcIn₂; subst hcOut
  let _ := hn
  set pc := compFin2PC ℓ w Pt hw FB room xMax lB tD tS dst with hpcDef
  set P := phaseProg pc body; set bs := (nativeWire false).encode b ++ (nativeWire false).encode y
  set lD := natDesLen (aEnc ℓ Pt) hw (boolPairLayA (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial⟩ with hlD
  obtain ⟨-, hWH⟩ := hW; have hHB0 := hL.2.1; have hFB := hL.2.2; obtain ⟨hinv1, hinv2, hinv3⟩ := hinv
  set Hm := Hmax HB Δ (q₁ + q₂ + 1)
  have hk1 : (q₁ + q₂ + 1 - n + 1) * Δ + Δ ≤ (q₁ + q₂ + 1 + 2) * Δ := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by pm_omega)
  have : Hm = HB + (q₁ + q₂ + 1 + 2) * Δ := rfl; have hFm : Fits w Hm := fits_mono hWH (by pm_omega)
  have hload := ramLoad_eq w HB snap bs hin (fits_mono hFm (by pm_omega))
  have hDesB := phaseProg_des_blockAt pc body _ (finGlue FB) rfl
  have htdBY : ndesSlopeTD (boolPairLayA (ℓ := ℓ) (Pt := Pt)) w bs.length ≤ tD := by
    rw [show bs.length = 2 by cases b <;> cases y <;> rfl]; dsimp only [boolPairLayA, ndesSlopeTD, laySlope, layConst]; pm_omega
  have hDesOKT := Compile.Touched.NativePhase.ndesPhase_desOKT (spec := wireSpec I) (boolPairLayA (ℓ := ℓ) (Pt := Pt))
    ⟨trivial, trivial⟩ rfl hw M P 0 HB tD (fun bs' q' => bs' = bs ∧ q' = (b, y))
    (fun _ _ ⟨hb, hq⟩ => ⟨hb ▸ hq ▸ (boolPairLayA_layEnc b y).symm, hq ▸ boolPairLayA_layOK (b, y), ⟨trivial, trivial⟩, hb ▸ htdBY⟩) hDesB
  refine natDesSerOK_haltVT hw M (aEnc ℓ Pt) pc body lB tB lD HB Hm tD tS B
    (ndesPhaseCode w (aEnc ℓ Pt) hw (boolPairLayA (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial⟩ 0)
    (boolSerA (ℓ := ℓ) (Pt := Pt) w []) (boolSerA_t w []) (finGlue FB) (finLoadCode dst) HB
    (by rw [hlD]; exact ndesPhaseCode_len_natDesLen _ hw (boolPairLayA (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial⟩ 0) hlB rfl rfl rfl rfl
    (by simp only [hpcDef, compFin2PC, natFin2PC, finGlue, splitCode, store3Code, List.length_append, List.length_cons, List.length_nil]; pm_omega)
    (by simp only [hpcDef, compFin2PC, natFin2PC, finLoadCode, List.length_cons, List.length_nil]; pm_omega)
    rfl rfl hB _ hDesOKT.1 (hDesOKT.2 bs (b, y) ⟨rfl, rfl⟩) (fun _ => True)
    (fun bs' o => bs' = (boolSerA (ℓ := ℓ) (Pt := Pt) w []).bits o) (fun o _ => by rw [boolSerA_time]; pm_omega) (fun _ _ => rfl)
    _ hload (b, y) ⟨rfl, rfl⟩ (desPre_of_inOK hWH hHB0 hinv1 hin (by pm_omega)) (by change snap.data.regs regHp + tD ≤ B; pm_omega) _
    (t := .bool) id _ _ ?_
  rintro cD ⟨⟨xp0, xp1, xp2, xpB, xpY⟩, hD1, hD2, hDm, hDst⟩
  change snap.data.regs regHp ≤ _ at hD1; change _ ≤ snap.data.regs regHp + tD at hD2; change cD.data.regs regSt = snap.data.regs regSt at hDst
  obtain ⟨e1, e2, -, e3⟩ := finGlue_exec FB cD
  obtain ⟨c1, hc1⟩ : ∃ d, execs (finGlue FB) cD = d := ⟨_, rfl⟩; rw [hc1] at e1 e2 e3 ⊢
  obtain ⟨u0, u1, u2, u3⟩ := upd3_apply cD.data.mem (cD.data.regs regSt) (cD.data.mem (cD.data.regs regX)) (cD.data.mem (cD.data.regs regX + 1)) FB
  have hag : AgreeOn HB (cD.data.regs regHp) cD.data.mem c1.data.mem := fun a ha1 _ => by rw [e3]; exact u3 a (Or.inr (by pm_omega))
  have hag0 : AgreeOn HB (snap.data.regs regHp) snap.data.mem c1.data.mem := fun a ha1 ha2 => by
    rw [e3, u3 a (Or.inr (by pm_omega)), hDm a (by dsimp only [loadCfg]; pm_omega)]; exact writeWords_input_ge _ bs w a (by have := hin.2; pm_omega)
  refine ⟨finGlue_safe w FB cD (fits_mono hFm (by pm_omega)) (fits_mono hFm (by pm_omega)),
    finGlue_instrsTouchedBelow FB B cD (by pm_omega) (by pm_omega),
    framePre3 hL hdst hFm e1 (by rw [e2]; pm_omega) (by rw [e2]; pm_omega)
      (by rw [e2]; exact repr_upd_transfer hag0 hD1 hinv3 (by rw [e3, u0, hDst]))
      (by rw [e2]; exact repr_upd_transfer hag le_rfl xpB (by rw [e3, u1]))
      (by rw [e2]; exact repr_upd_transfer hag le_rfl xpY (by rw [e3, u2])),
    by rw [e2]; pm_omega, ?_⟩
  rintro v c' ⟨d1, d2, d3, d4, -⟩ _
  simp only [e1, e2, hpcDef, compFin2PC, natFin2PC] at d1 d2 d3 d4
  obtain ⟨g1, -, g2, -, g4⟩ := finLoadCode_exec dst c'
  refine ⟨finLoadCode_safe w dst c' (fits_mono hFm (by pm_omega)) (by rw [d1]; exact fits_mono hFm (by pm_omega)),
    finLoadCode_instrsTouchedBelow dst B c' (by rw [d1]; pm_omega),
    v, trivial, ⟨by rw [g1, g2, g4, d1]; exact d4, by rw [g2]; pm_omega, by rw [g2]; pm_omega, hWH⟩,
    fun c'' o1 _ _ _ _ => bool_out_ok v (o1.trans (boolSerA_bits w [] v))⟩

theorem compFinish_dsFin (hw : 0 < w) (M : RAMMacros) (A : AnsPred I) (FB HB dst room Δ qFuel xMax lB tB tD tS : ℕ)
    {σ : Ty (atomicSig ℓ Pt)} (body : RProg) (hlB : body.length = lB)
    (cm : Comp O I [σ, .bool] .bool) (cAOut cOut : WireCodec Bool)
    (hcAOut : cAOut = nativeWire false) (hcOut : cOut = nativeWire false)
    {s : σ.denote} {b : Bool} {n : ℕ} (hn : n ≤ qFuel) {snap : RSnap}
    (hW : NatWidthOK w HB Δ qFuel tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ) (htD : w + 50 ≤ tD) (htS : 23 ≤ tS)
    (hinv : InvN w (aEnc ℓ Pt) HB Δ qFuel σ n snap s) (hin : InOK w HB (cAOut.encode b)) :
    DesSerOKG I w M (aEnc ℓ Pt) A (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst)
      (phaseProg (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst) body) lB tB snap (cAOut.encode b) cm
      (.cons s (.cons b .nil) : Env [σ, .bool]) id (fun (p : List Bool × RSnap) (o : Bool) => cOut.decodeOut p.1 = o) := by
  subst hcAOut; subst hcOut
  exact natDesSerOKG_fin hw M (aEnc ℓ Pt) A FB HB dst room Δ qFuel xMax lB tB tD tS
    (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl (boolSerA (ℓ := ℓ) (Pt := Pt) w []) body hlB cm
    (nativeWire false).decodeOut (fun _ => True) (fun _ _ => trivial) hW hL hΔ
    (fun o _ => by rw [boolSerA_time]; pm_omega) (fun o _ => by rw [boolSerA_bits]; exact nativeWire_decodeOut_encode lawfulBitCodec_bool _ o)
    hn hinv hin (boolLayA_layEnc b).symm (boolLayA_layOK b) trivial
    (by rw [show ((nativeWire false).encode b).length = 1 by cases b <;> rfl]; dsimp only [boolLayA, ndesSlopeTD, laySlope, layConst]; pm_omega)

theorem compFin2_dsFin (hw : 0 < w) (M : RAMMacros) (A : AnsPred I) (FB HB dst room Δ q₁ q₂ xMax lB tB tD tS : ℕ)
    {σ : Ty (atomicSig ℓ Pt)} (body : RProg) (hlB : body.length = lB)
    (cm : Comp O I [σ, .bool, .bool] .bool) (cAOut cIn₂ cOut : WireCodec Bool)
    (hcAOut : cAOut = nativeWire false) (hcIn₂ : cIn₂ = nativeWire false) (hcOut : cOut = nativeWire false)
    {s : σ.denote} {b y : Bool} {n : ℕ} (hn : n ≤ q₂) {snap : RSnap}
    (hW : NatWidthOK w HB Δ (q₁ + q₂ + 1) tS) (hL : LayoutOK FB HB dst room) (hdst : 2 < dst)
    (hΔ : tD + tB ≤ Δ) (htD : w + 90 ≤ tD) (htS : 23 ≤ tS) (hinv : Inv2N w (aEnc ℓ Pt) HB Δ q₁ q₂ σ n snap s)
    (hin : InOK w HB (cAOut.encode b ++ cIn₂.encode y)) :
    DesSerOKG I w M (aEnc ℓ Pt) A (compFin2PC ℓ w Pt hw FB room xMax lB tD tS dst)
      (phaseProg (compFin2PC ℓ w Pt hw FB room xMax lB tD tS dst) body) lB tB snap (cAOut.encode b ++ cIn₂.encode y) cm
      (.cons s (.cons b (.cons y .nil)) : Env [σ, .bool, .bool]) id (fun (p : List Bool × RSnap) (o : Bool) => cOut.decodeOut p.1 = o) :=
  DesSerOKGT.toDesSerOKG (DesSerOKGT.mono_rel (compFin2_dsFin_touched hw M A FB HB dst room Δ q₁ q₂ xMax lB tB tD tS
    (Hmax HB Δ (q₁ + q₂ + 1) + tS) body hlB cm cAOut cIn₂ cOut hcAOut hcIn₂ hcOut hn hW hL hdst hΔ htD htS hinv hin le_rfl) (fun _ _ _ h => h.2.2.2))

end PhaseFinSec
end PhaseNoSetup

section PhaseSetup
variable {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]

private theorem bhQuery_haltVST {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (WDom I)] [BitCodec (WPair I)]
    (hw4 : 4 ≤ w) (M : RAMMacros) (FB HB dst room Δ Q lB tB tD tS B extra stk : ℕ)
    {σ St : Ty (atomicSig ℓ Pt)} (pc : PhaseCode) (body glueL : RProg)
    (S0 : NSerS w (aEnc ℓ Pt) regLen stk St []) (hS0 : NSerST S0) (t : (BhG S ℓ).Domain)
    {k k' : ℕ} (hk : k' < k) (hkQ : k ≤ Q) (snap : RSnap) (s : σ.denote)
    (hlB : body.length = lB) (hpre : pc.pre = bhQueryDesCode S ℓ w Pt hw4 0 ++ stStoreCode FB)
    (hsuf : pc.suf = glueL ++ natSerSufS extra S0 (bhQueryDesLen + 5 + lB + glueL.length))
    (hptr : pc.ptr = regOut) (hlen : pc.len = regLen) (hoffs : pc.offs = [0, 1]) (hdstP : pc.dst = dst) (hroomP : pc.room = room)
    (htP : tD + 5 ≤ pc.tPre) (htS_suf : glueL.length + (3 + 2 * tS) ≤ pc.tSuf) (hgL_s : isSimpleAll glueL = true)
    (Pser : St.denote → Prop) (htS : ∀ u, Pser u → extra + stk + (5 + S0.time u + 5) ≤ tS)
    (hW : NatWidthOK w HB Δ Q tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (hinv : InvN w (aEnc ℓ Pt) HB Δ Q σ k snap s) (hin : InOK w HB ((bhGame S ℓ).encQ t))
    (htD : bhQueryTD w ((bhGame S ℓ).encQ t).length ≤ tD) (hB : Hmax HB Δ Q + tS ≤ B)
    {ty : Ty (atomicSig ℓ Pt)} {β : Type} (m : ty.denote → β)
    (Rel : List Bool × RSnap → β → Prop) (G : ty.denote → Prop)
    (hsufStep : ∀ cD, let c1 := execs (stStoreCode FB) cD
      c1.data.regs regFp = FB → c1.data.regs regHp = cD.data.regs regHp →
      snap.data.regs regHp ≤ cD.data.regs regHp → cD.data.regs regHp ≤ snap.data.regs regHp + tD →
      Repr w (aEnc ℓ Pt) HB (cD.data.regs regHp) c1.data.mem σ s (c1.data.mem FB) →
      Repr w (aEnc ℓ Pt) HB (cD.data.regs regHp) c1.data.mem (Sat S ℓ Pt w).Q
        ((Sat S ℓ Pt w).qenc t) (c1.data.mem (FB + 1)) →
      Fits w (Hmax HB Δ Q) → snap.data.regs regHp + tD + tB ≤ HB + (Q - k' + 1) * Δ → HB + (Q - k' + 1) * Δ ≤ Hmax HB Δ Q →
      HaltSufStep w (aEnc ℓ Pt) pc tB B HB glueL c1 m Rel G Pser
        (NatSerHaltPreS w (aEnc ℓ Pt) extra HB (Hmax HB Δ Q) tS St) (fun bs' u => bs' = S0.bits u)) :
    DesSerOKVT I w M (aEnc ℓ Pt) pc (phaseProg pc body) lB tB snap ((bhGame S ℓ).encQ t) ty
      (.cons s (.cons ((Sat S ℓ Pt w).qenc t) .nil) : Env [σ, (Sat S ℓ Pt w).Q]) m Rel G B := by
  have hw0 : 0 < w := by pm_omega
  set P := phaseProg pc body; set bs := (bhGame S ℓ).encQ t; set Hm := Hmax HB Δ Q
  obtain ⟨-, hWH⟩ := hW; obtain ⟨hdst, hHB0, hFB⟩ := hL; obtain ⟨hinv1, hinv2, hinv3⟩ := hinv
  obtain ⟨hk1, hk2, hFm⟩ := inv_step_bounds hk hkQ hΔ hinv2 hWH
  have hload := ramLoad_eq w HB snap bs hin (fits_mono hFm (by pm_omega))
  have hDesOKT := bhQueryDes_desOKT (S := S) (ℓ := ℓ) (Pt := Pt) hw4 (spec := wireSpec I) M P 0 HB tD
    (fun bs' q' => bs' = bs ∧ q' = (Sat S ℓ Pt w).qenc t) (fun _ _ ⟨hb, hq⟩ => ⟨t, hb, hq, hb ▸ hin.1, hb ▸ htD⟩)
    (phaseProg_des_blockAt pc body _ (stStoreCode FB) hpre)
  refine natDesSerOK_haltVST hw0 M (aEnc ℓ Pt) pc body lB tB bhQueryDesLen extra stk HB Hm tD tS B
    (bhQueryDesCode S ℓ w Pt hw4 0) S0 hS0 (stStoreCode FB) glueL HB (bhQueryDesCode_length S ℓ w Pt hw4 0) hlB
    hpre hsuf hptr hlen htP htS_suf rfl hgL_s hB _ hDesOKT.1 (hDesOKT.2 bs _ ⟨rfl, rfl⟩)
    Pser (fun bs' u => bs' = S0.bits u) htS (fun _ _ => rfl) _ hload _ ⟨rfl, rfl⟩
    (desPre_of_inOK hWH hHB0 hinv1 hin (by pm_omega)) (by change snap.data.regs regHp + tD ≤ B; pm_omega) _ (t := ty) m Rel G ?_
  intro cD hD
  obtain ⟨e1, e2, f3, f4, hsafeS, htchS, hs, f7, hFP, hhpB⟩ :=
    desStore_frame2 (tB := tB) (B := B) ⟨hdst, hHB0, hFB⟩ hFm (by pm_omega) hinv1 hinv3 hin (by pm_omega) hD
  exact ⟨hsafeS, htchS, by rw [hoffs, hdstP, hroomP]; exact hFP, hhpB, hsufStep cD e1 e2 f3 f4 hs f7 hFm hk1 hk2⟩

theorem compHandle_desSerOKVT {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (WDom I)] [BitCodec (WPair I)]
    (hw4 : 4 ≤ w) (M : RAMMacros) (FB HB dst room Δ Q xMax lB tB tD tS B : ℕ)
    {σ : Ty (atomicSig ℓ Pt)} (body : RProg) (hlB : body.length = lB) (t : (BhG S ℓ).Domain)
    (RelO : List Bool → (Sat S ℓ Pt w).R.denote → Prop)
    (Pser : (Sat S ℓ Pt w).R.denote → Prop)
    (G : (Ty.prod (Sat S ℓ Pt w).R σ).denote → Prop)
    (hPG : ∀ v, G v → Pser v.1) (hW : NatWidthOK w HB Δ Q tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (htS : ∀ r, Pser r → 2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time ((Sat S ℓ Pt w).qenc t, r) + 5) ≤ tS)
    (hOut : ∀ v, G v → RelO ((bhRespPairSer S ℓ w Pt []).bits ((Sat S ℓ Pt w).qenc t, v.1)) v.1)
    (k k' : ℕ) (hk : k' < k) (hkQ : k ≤ Q) (snap : RSnap) (s : σ.denote)
    (hinv : InvN w (aEnc ℓ Pt) HB Δ Q σ k snap s) (hin : InOK w HB ((bhGame S ℓ).encQ t))
    (htD : bhQueryTD w ((bhGame S ℓ).encQ t).length ≤ tD) (hB : Hmax HB Δ Q + tS ≤ B) :
    DesSerOKVT I w M (aEnc ℓ Pt) (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst)
      (phaseProg (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body) lB tB
      snap ((bhGame S ℓ).encQ t) (.prod (Sat S ℓ Pt w).R σ)
      (.cons s (.cons ((Sat S ℓ Pt w).qenc t) .nil) : Env [σ, (Sat S ℓ Pt w).Q]) id
      (fun (p : List Bool × RSnap) (v : (Sat S ℓ Pt w).R.denote × σ.denote) =>
        RelO p.1 v.1 ∧ InvN w (aEnc ℓ Pt) HB Δ Q σ k' p.2 v.2) G B :=
  bhQuery_haltVST hw4 M FB HB dst room Δ Q lB tB tD tS B 2 3 _ body (pairQLoadCode dst 1)
    (bhRespPairSer S ℓ w Pt []) (bhRespPairSer_t S ℓ w Pt []) t hk hkQ snap s hlB rfl rfl rfl rfl rfl rfl rfl
    le_rfl le_rfl rfl (fun qr => qr.1 = (Sat S ℓ Pt w).qenc t ∧ Pser qr.2)
    (fun ⟨_, r⟩ ⟨hq, hr⟩ => by dsimp only at hq; subst hq; exact htS r hr) hW hL hΔ hinv hin htD hB id _ G
    fun _ e1 e2 f3 f4 _ f7 hFm hk1 hk2 v c' hFD hG => by
      obtain ⟨hs, ht, hpre, hpost⟩ := pairQLoad_suf_step (t := t) (tB := tB) (qSlot := 1) hL hL.1 hFm hW.2 hB e1
        (by rw [e2]; have := hinv.1; pm_omega) (by rw [e2]; pm_omega) (by rw [e2]; exact f7) hFD (htS v.1 (hPG v hG))
      exact ⟨hs, ht, ((Sat S ℓ Pt w).qenc t, v.1), ⟨rfl, hPG v hG⟩, hpre, fun c'' o1 o3 _ o5 o6 =>
        let ⟨hpEq, hrS⟩ := hpost c'' o3 o5 o6
        ⟨by rw [o1]; exact hOut v hG, by have := hinv.1; have := hFD.2.1; have := hFD.2.2.1; rw [e2] at this; simp only [InvN, haltSnap]; exact ⟨by pm_omega, by pm_omega, hrS⟩⟩⟩

section PhaseSetupO
variable {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
  [BitCodec (WDom I)] [BitCodec (WPair I)]

theorem compHandle_dsStep_touched (hw4 : 4 ≤ w) (M : RAMMacros) (A : AnsPred I) (FB HB dst room Δ qFuel xMax lB tB tD tS B : ℕ)
    {σ : Ty (atomicSig ℓ Pt)} (body : RProg) (hlB : body.length = lB)
    (cm : Comp O I [σ, (Sat S ℓ Pt w).Q] (.prod (Sat S ℓ Pt w).R σ))
    {n : ℕ} (hn : n < qFuel) {snap : RSnap} {s : σ.denote} {t : (BhG S ℓ).Domain}
    (hResp : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons ((Sat S ℓ Pt w).qenc t) .nil))),
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time ((Sat S ℓ Pt w).qenc t, v.1) + 5) ≤ tS)
    (hW : NatWidthOK w HB Δ qFuel tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (hinv : InvN w (aEnc ℓ Pt) HB Δ qFuel σ (n + 1) snap s) (hin : InOK w HB ((bhGame S ℓ).encQ t))
    (htD : bhQueryTD w ((bhGame S ℓ).encQ t).length ≤ tD) (hB : Hmax HB Δ qFuel + tS ≤ B) :
    DesSerOKGT I w M (aEnc ℓ Pt) A (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst)
      (phaseProg (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body) lB tB snap ((bhGame S ℓ).encQ t) cm
      (.cons s (.cons ((Sat S ℓ Pt w).qenc t) .nil) : Env [σ, (Sat S ℓ Pt w).Q]) id
      (fun (p : List Bool × RSnap) (v : (Sat S ℓ Pt w).R.denote × σ.denote) =>
        (p.1 = bhEnc S ℓ t ((Sat S ℓ Pt w).rdec t v.1) ∧
          p.1 ≠ [] ∧ (bhGame S ℓ).decR t p.1 = (Sat S ℓ Pt w).rdec t v.1) ∧
        InvN w (aEnc ℓ Pt) HB Δ qFuel σ n p.2 v.2) B :=
  compHandle_desSerOKVT (I := I) hw4 M FB HB dst room Δ qFuel xMax lB tB tD tS B body hlB t
    (fun p1 v1 => p1 = bhEnc S ℓ t ((Sat S ℓ Pt w).rdec t v1) ∧
      p1 ≠ [] ∧ (bhGame S ℓ).decR t p1 = (Sat S ℓ Pt w).rdec t v1)
    (fun r => 2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time ((Sat S ℓ Pt w).qenc t, r) + 5) ≤ tS) _
    hResp hW hL hΔ (fun _ hr => hr)
    (fun v _ => ⟨bhRespPairSer_bits S ℓ w Pt [] t v.1, bhRespPairSer_bits_ne_nil S ℓ w Pt [] t v.1, bhGame_decR_bhRespPairSer S ℓ w Pt [] t v.1⟩)
    (n + 1) n (Nat.lt_succ_self n) (by pm_omega) snap s hinv hin htD hB

theorem compHandle_dsPost_touched (hw4 : 4 ≤ w) (M : RAMMacros) (A : AnsPred I) (FB HB dst room Δ q₁ q₂ xMax lB tB tD tS B : ℕ)
    {σ : Ty (atomicSig ℓ Pt)} (body : RProg) (hlB : body.length = lB)
    (cm : Comp O I [σ, (Sat S ℓ Pt w).Q] (.prod (Sat S ℓ Pt w).R σ))
    {n : ℕ} (hn : n < q₂) {snap : RSnap} {s : σ.denote} {t : (BhG S ℓ).Domain}
    (hResp : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons ((Sat S ℓ Pt w).qenc t) .nil))),
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time ((Sat S ℓ Pt w).qenc t, v.1) + 5) ≤ tS)
    (hW : NatWidthOK w HB Δ (q₁ + q₂ + 1) tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (hinv : Inv2N w (aEnc ℓ Pt) HB Δ q₁ q₂ σ (n + 1) snap s) (hin : InOK w HB ((bhGame S ℓ).encQ t))
    (htD : bhQueryTD w ((bhGame S ℓ).encQ t).length ≤ tD) (hB : Hmax HB Δ (q₁ + q₂ + 1) + tS ≤ B) :
    DesSerOKGT I w M (aEnc ℓ Pt) A (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst)
      (phaseProg (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body) lB tB snap ((bhGame S ℓ).encQ t) cm
      (.cons s (.cons ((Sat S ℓ Pt w).qenc t) .nil) : Env [σ, (Sat S ℓ Pt w).Q])
      (fun p => ((Sat S ℓ Pt w).rdec t p.1, p.2))
      (fun (p : List Bool × RSnap) (q : (BhG S ℓ).Range t × σ.denote) =>
        (p.1 = bhEnc S ℓ t q.1 ∧
          p.1 ≠ [] ∧ (bhGame S ℓ).decR t p.1 = q.1) ∧ Inv2N w (aEnc ℓ Pt) HB Δ q₁ q₂ σ n p.2 q.2) B :=
  compHandle_dsStep_touched (I := I) hw4 M A FB HB dst room Δ (q₁ + q₂ + 1) xMax lB tB tD tS B body hlB cm (by pm_omega) hResp hW hL hΔ hinv hin htD hB

theorem compResPair_dsRes_touched (hw : 0 < w) (M : RAMMacros) (A : AnsPred I) (FB HB dst room Δ q₁ q₂ xMax lB tB tD tS B : ℕ)
    {σ π : Ty (atomicSig ℓ Pt)} (body : RProg) (hlB : body.length = lB)
    (cm : Comp O I [σ, π, .bool] (.prod (Sat S ℓ Pt w).R σ)) (cIn₂ : WireCodec Bool)
    (hcIn₂ : cIn₂ = nativeWire false) {t : (BhG S ℓ).Domain} {pv : π.denote} {s : σ.denote} {y : Bool}
    {snap : RSnap}
    (hResp : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons pv (.cons y .nil)))),
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time ((Sat S ℓ Pt w).qenc t, v.1) + 5) ≤ tS)
    (hW : NatWidthOK w HB Δ (q₁ + q₂ + 1) tS) (hL : LayoutOK FB HB dst room) (hdst : 3 < dst)
    (hΔ : tD + tB ≤ Δ) (htD : w + 50 ≤ tD) (hinv : InvPQT S ℓ w FB HB Δ q₁ q₂ Pt π σ t snap pv s)
    (hin : InOK w HB (cIn₂.encode y)) (hB : Hmax HB Δ (q₁ + q₂ + 1) + tS ≤ B) :
    DesSerOKGT I w M (aEnc ℓ Pt) A (compResPairPC S ℓ w Pt hw FB room xMax lB tD tS dst)
      (phaseProg (compResPairPC S ℓ w Pt hw FB room xMax lB tD tS dst) body) lB tB snap (cIn₂.encode y) cm
      (.cons s (.cons pv (.cons y .nil)) : Env [σ, π, .bool]) (fun p => ((Sat S ℓ Pt w).rdec t p.1, p.2))
      (fun (p : List Bool × RSnap) (z : (BhG S ℓ).Range t × σ.denote) =>
        (p.1 = bhEnc S ℓ t z.1 ∧
          p.1 ≠ [] ∧ (bhGame S ℓ).decR t p.1 = z.1) ∧ Inv2N w (aEnc ℓ Pt) HB Δ q₁ q₂ σ q₂ p.2 z.2) B := by
  subst hcIn₂
  set pc := compResPairPC S ℓ w Pt hw FB room xMax lB tD tS dst with hpcDef
  set P := phaseProg pc body; set bs := (nativeWire false).encode y; set Hm := Hmax HB Δ (q₁ + q₂ + 1)
  set lD := natDesLen (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial with hlD
  obtain ⟨-, hWH⟩ := hW; have hHB0 := hL.2.1; have hFB := hL.2.2; obtain ⟨⟨hinv1, hinv2, hinv3⟩, hqSnap⟩ := hinv
  obtain ⟨hk1, hk2, hFm⟩ := inv_step_bounds (k := q₂ + 1) (k' := q₂) (Nat.lt_succ_self q₂) (by pm_omega) hΔ hinv2 hWH
  have hload := ramLoad_eq w HB snap bs hin (fits_mono hFm (by pm_omega))
  obtain ⟨hDes1, hDes2⟩ := boolLayA_desOKT (I := I) hw M P HB tD y htD (phaseProg_des_blockAt pc body _ (resQGlue FB) rfl)
  refine natDesSerOK_haltVST hw M (aEnc ℓ Pt) pc body lB tB lD 2 3 HB Hm tD tS B
    (ndesPhaseCode w (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial 0)
    (bhRespPairSer S ℓ w Pt []) (bhRespPairSer_t S ℓ w Pt []) (resQGlue FB) (pairQLoadCode dst 3) HB
    (by rw [hlD]; exact ndesPhaseCode_len_natDesLen _ hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial 0) hlB rfl rfl rfl rfl
    (by simp only [hpcDef, compResPairPC, resQGlue, resGlue, splitCode, store3Code, List.length_append, List.length_cons, List.length_nil]; pm_omega)
    (by simp only [hpcDef, compResPairPC, pairQLoadCode_length]; pm_omega)
    rfl rfl hB _ hDes1 hDes2
    (fun qr => qr.1 = (Sat S ℓ Pt w).qenc t ∧ 2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time qr + 5) ≤ tS)
    (fun bs' qr => bs' = (bhRespPairSer S ℓ w Pt []).bits qr) (fun _ h => h.2) (fun _ _ => rfl) _
    hload y ⟨rfl, rfl⟩ (desPre_of_inOK hWH hHB0 hinv1 hin (by pm_omega)) (by change snap.data.regs regHp + tD ≤ B; pm_omega) _
    (t := .prod (Sat S ℓ Pt w).R σ) (fun p => ((Sat S ℓ Pt w).rdec t p.1, p.2)) _ _ ?_
  rintro cD ⟨hr, hD1, hD2, hDm, hDst⟩
  change snap.data.regs regHp ≤ _ at hD1; change _ ≤ snap.data.regs regHp + tD at hD2; change cD.data.regs regSt = snap.data.regs regSt at hDst
  obtain ⟨xp0, xp1, xp2, xpA, xpB⟩ := hinv3
  have hmD : ∀ a, HB ≤ a → a < snap.data.regs regHp → cD.data.mem a = snap.data.mem a :=
    fun a ha0 ha => by rw [hDm a ha]; exact writeWords_input_ge _ bs w a (by have := hin.2; pm_omega)
  have hpb : (packBits w bs).length = 1 := by
    rw [packBits_length hw]; cases y <;> simp only [bs, nativeWire, BitCodec.encode, List.length_singleton, wordsFor, show w ≠ 0 by pm_omega, ↓reduceIte, show 1 + w - 1 = w by pm_omega, Nat.div_self hw]
  have hmFB2 : cD.data.mem (FB + 2) = snap.data.mem (FB + 2) := by
    rw [hDm (FB + 2) (by dsimp only [loadCfg]; pm_omega)]; exact writeWords_input_ge _ bs w (FB + 2) (by pm_omega)
  obtain ⟨e1, e2, e3⟩ := resQGlue_exec FB cD
  rw [hDst, hmFB2, hmD _ (by pm_omega) (by pm_omega), hmD _ (by pm_omega) (by pm_omega)] at e3
  obtain ⟨c1, hc1⟩ : ∃ d, execs (resQGlue FB) cD = d := ⟨_, rfl⟩; rw [hc1] at e1 e2 e3 ⊢
  obtain ⟨u0, u1, u2, u3, _⟩ := upd4_apply cD.data.mem (snap.data.mem (snap.data.regs regSt + 1))
    (snap.data.mem (snap.data.regs regSt)) (cD.data.regs regX) (snap.data.mem (FB + 2)) FB
  have hag : AgreeOn HB (cD.data.regs regHp) cD.data.mem c1.data.mem := fun a ha1 _ => by
    rw [e3, Function.update_of_ne (by pm_omega), Function.update_of_ne (by pm_omega), Function.update_of_ne (by pm_omega), Function.update_of_ne (by pm_omega)]
  have hag0 : AgreeOn HB (snap.data.regs regHp) snap.data.mem c1.data.mem := fun a ha1 ha2 => (hag a ha1 (by pm_omega)).trans (hmD a ha1 ha2)
  have hqA : Repr w (aEnc ℓ Pt) HB (c1.data.regs regHp) c1.data.mem (Sat S ℓ Pt w).Q
      ((Sat S ℓ Pt w).qenc t) (c1.data.mem (FB + 3)) :=
    e2 ▸ repr_upd_transfer hag0 hD1 hqSnap (by rw [e3, u3])
  refine ⟨resQGlue_safe w FB cD (fits_mono hFm (by pm_omega)) (by rw [hDst]; exact fits_mono hFm (by pm_omega)),
    resQGlue_instrsTouchedBelow FB B cD (by rw [hDst]; pm_omega) (by pm_omega),
    framePre3 (dst := dst) hL (by pm_omega) hFm e1 (by rw [e2]; pm_omega) (by rw [e2]; pm_omega)
      (e2 ▸ repr_upd_transfer hag0 hD1 xpB (by rw [e3, u0]))
      (e2 ▸ repr_upd_transfer hag0 hD1 xpA (by rw [e3, u1]))
      (e2 ▸ repr_upd_transfer hag le_rfl hr (by rw [e3, u2])),
    by rw [e2]; pm_omega, fun v c' hFD hG => ?_⟩
  dsimp only [hpcDef, compResPairPC] at hFD
  obtain ⟨hs, ht, hpre, hpost⟩ := pairQLoad_suf_step (t := t) (tB := tB) (qSlot := 3) hL hdst hFm hWH hB e1
    (by rw [e2]; pm_omega) (by rw [e2]; pm_omega) hqA hFD (hResp v hG)
  exact ⟨hs, ht, ((Sat S ℓ Pt w).qenc t, v.1), ⟨rfl, hResp v hG⟩, hpre, fun c'' o1 o3 _ o5 o6 =>
    let ⟨hpEq, hrS⟩ := hpost c'' o3 o5 o6
    ⟨bhResp_out_ok [] t v.1 o1, by have := hFD.2.1; have := hFD.2.2.1; rw [e2] at this; simp only [Inv2N, InvN, haltSnap]; exact ⟨by pm_omega, by pm_omega, hrS⟩⟩⟩

theorem compResPair_dsRes_strong (hw : 0 < w) (M : RAMMacros) (A : AnsPred I) (FB HB dst room Δ q₁ q₂ xMax lB tB tD tS : ℕ)
    {σ π : Ty (atomicSig ℓ Pt)} (body : RProg) (hlB : body.length = lB)
    (cm : Comp O I [σ, π, .bool] (.prod (Sat S ℓ Pt w).R σ)) (cIn₂ : WireCodec Bool)
    (hcIn₂ : cIn₂ = nativeWire false) {t : (BhG S ℓ).Domain} {pv : π.denote} {s : σ.denote} {y : Bool}
    {snap : RSnap}
    (hResp : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons pv (.cons y .nil)))),
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time ((Sat S ℓ Pt w).qenc t, v.1) + 5) ≤ tS)
    (hW : NatWidthOK w HB Δ (q₁ + q₂ + 1) tS) (hL : LayoutOK FB HB dst room) (hdst : 3 < dst)
    (hΔ : tD + tB ≤ Δ) (htD : w + 50 ≤ tD) (hinv : InvPQT S ℓ w FB HB Δ q₁ q₂ Pt π σ t snap pv s)
    (hin : InOK w HB (cIn₂.encode y)) :
    DesSerOKG I w M (aEnc ℓ Pt) A (compResPairPC S ℓ w Pt hw FB room xMax lB tD tS dst)
      (phaseProg (compResPairPC S ℓ w Pt hw FB room xMax lB tD tS dst) body) lB tB snap (cIn₂.encode y) cm
      (.cons s (.cons pv (.cons y .nil)) : Env [σ, π, .bool]) (fun p => ((Sat S ℓ Pt w).rdec t p.1, p.2))
      (fun (p : List Bool × RSnap) (z : (BhG S ℓ).Range t × σ.denote) =>
        (p.1 = bhEnc S ℓ t z.1 ∧
          p.1 ≠ [] ∧ (bhGame S ℓ).decR t p.1 = z.1) ∧ Inv2N w (aEnc ℓ Pt) HB Δ q₁ q₂ σ q₂ p.2 z.2) :=
  DesSerOKGT.toDesSerOKG (compResPair_dsRes_touched hw M A FB HB dst room Δ q₁ q₂ xMax lB tB tD tS
    (Hmax HB Δ (q₁ + q₂ + 1) + tS) body hlB cm cIn₂ hcIn₂ hResp hW hL hdst hΔ htD hinv hin le_rfl)

theorem compHandle_dsStep_strong (hw4 : 4 ≤ w) (M : RAMMacros) (A : AnsPred I) (FB HB dst room Δ qFuel xMax lB tB tD tS : ℕ)
    {σ : Ty (atomicSig ℓ Pt)} (body : RProg) (hlB : body.length = lB)
    (cm : Comp O I [σ, (Sat S ℓ Pt w).Q] (.prod (Sat S ℓ Pt w).R σ))
    {n : ℕ} (hn : n < qFuel) {snap : RSnap} {s : σ.denote} {t : (BhG S ℓ).Domain}
    (hResp : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons ((Sat S ℓ Pt w).qenc t) .nil))),
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time ((Sat S ℓ Pt w).qenc t, v.1) + 5) ≤ tS)
    (hW : NatWidthOK w HB Δ qFuel tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (hinv : InvN w (aEnc ℓ Pt) HB Δ qFuel σ (n + 1) snap s) (hin : InOK w HB ((bhGame S ℓ).encQ t))
    (htD : bhQueryTD w ((bhGame S ℓ).encQ t).length ≤ tD) :
    DesSerOKG I w M (aEnc ℓ Pt) A (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst)
      (phaseProg (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body) lB tB snap ((bhGame S ℓ).encQ t) cm
      (.cons s (.cons ((Sat S ℓ Pt w).qenc t) .nil) : Env [σ, (Sat S ℓ Pt w).Q]) id
      (fun (p : List Bool × RSnap) (v : (Sat S ℓ Pt w).R.denote × σ.denote) =>
        (p.1 = bhEnc S ℓ t ((Sat S ℓ Pt w).rdec t v.1) ∧
          p.1 ≠ [] ∧ (bhGame S ℓ).decR t p.1 = (Sat S ℓ Pt w).rdec t v.1) ∧
        InvN w (aEnc ℓ Pt) HB Δ qFuel σ n p.2 v.2) :=
  DesSerOKGT.toDesSerOKG (compHandle_dsStep_touched hw4 M A FB HB dst room Δ qFuel xMax lB tB tD tS
    (Hmax HB Δ qFuel + tS) body hlB cm hn hResp hW hL hΔ hinv hin htD le_rfl)

theorem compHandle_dsPost_strong (hw4 : 4 ≤ w) (M : RAMMacros) (A : AnsPred I) (FB HB dst room Δ q₁ q₂ xMax lB tB tD tS : ℕ)
    {σ : Ty (atomicSig ℓ Pt)} (body : RProg) (hlB : body.length = lB)
    (cm : Comp O I [σ, (Sat S ℓ Pt w).Q] (.prod (Sat S ℓ Pt w).R σ))
    {n : ℕ} (hn : n < q₂) {snap : RSnap} {s : σ.denote} {t : (BhG S ℓ).Domain}
    (hResp : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons ((Sat S ℓ Pt w).qenc t) .nil))),
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time ((Sat S ℓ Pt w).qenc t, v.1) + 5) ≤ tS)
    (hW : NatWidthOK w HB Δ (q₁ + q₂ + 1) tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (hinv : Inv2N w (aEnc ℓ Pt) HB Δ q₁ q₂ σ (n + 1) snap s) (hin : InOK w HB ((bhGame S ℓ).encQ t))
    (htD : bhQueryTD w ((bhGame S ℓ).encQ t).length ≤ tD) :
    DesSerOKG I w M (aEnc ℓ Pt) A (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst)
      (phaseProg (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body) lB tB snap ((bhGame S ℓ).encQ t) cm
      (.cons s (.cons ((Sat S ℓ Pt w).qenc t) .nil) : Env [σ, (Sat S ℓ Pt w).Q])
      (fun p => ((Sat S ℓ Pt w).rdec t p.1, p.2))
      (fun (p : List Bool × RSnap) (q : (BhG S ℓ).Range t × σ.denote) =>
        (p.1 = bhEnc S ℓ t q.1 ∧
          p.1 ≠ [] ∧ (bhGame S ℓ).decR t p.1 = q.1) ∧ Inv2N w (aEnc ℓ Pt) HB Δ q₁ q₂ σ n p.2 q.2) :=
  DesSerOKGT.toDesSerOKG (compHandle_dsPost_touched hw4 M A FB HB dst room Δ q₁ q₂ xMax lB tB tD tS
    (Hmax HB Δ (q₁ + q₂ + 1) + tS) body hlB cm hn hResp hW hL hΔ hinv hin htD le_rfl)

end PhaseSetupO

section PhaseSetupInh
set_option linter.unusedSectionVars false
variable [Inhabited Pt] {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
  [BitCodec (WDom I)] [BitCodec (WPair I)]

theorem compPreSaveQ_dsPre_touched (hw4 : 4 ≤ w) (M : RAMMacros) (A : AnsPred I)
    (R : TwoStageCostedReduction O I (BhG S ℓ) (Sat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (cCh : WireCodec PrefixCtx) (hcCh : cCh = (prefixWire S ℓ Pt).cCh)
    (FB HB dst room Δ q₁ q₂ xMax lB tB tD tS B : ℕ) (body : RProg) (hlB : body.length = lB)
    {t : (BhG S ℓ).Domain} {n : ℕ} (hn : n < q₁) {snap : RSnap} {s : R.σ.denote}
    (hResp : ∀ r s', .inl (r, s') ∈ gsupp I A (wireEval R.handlePre (.cons s (.cons ((Sat S ℓ Pt w).qenc t) .nil))) →
      4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time (.inl ((Sat S ℓ Pt w).qenc t, r)) + 5) ≤ tS)
    (htSR : 37250 ≤ tS) (hW : NatWidthOK w HB Δ (q₁ + q₂ + 1) tS) (hL : LayoutOK FB HB dst room)
    (hdst3 : 3 ≤ dst) (hΔ : tD + tB ≤ Δ) (hinv : Inv1N w (aEnc ℓ Pt) HB Δ q₁ q₂ R.σ (n + 1) snap s)
    (hin : InOK w HB ((bhGame S ℓ).encQ t)) (htD : bhQueryTD w ((bhGame S ℓ).encQ t).length ≤ tD)
    (hB : Hmax HB Δ (q₁ + q₂ + 1) + tS ≤ B) :
    DesSerOKGT I w M (aEnc ℓ Pt) A (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst)
      (phaseProg (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body) lB tB snap ((bhGame S ℓ).encQ t) R.handlePre
      (.cons s (.cons ((Sat S ℓ Pt w).qenc t) .nil) : Env [R.σ, (Sat S ℓ Pt w).Q]) id
      (fun (p : List Bool × RSnap) (o : ((Sat S ℓ Pt w).R.denote × R.σ.denote) ⊕ (PrefixCtx × R.π.denote × R.σ.denote)) =>
        match o with
        | .inl (v, s') => ∃ resp, p.1 = false :: resp ∧
            resp = bhEnc S ℓ t ((Sat S ℓ Pt w).rdec t v) ∧
            resp ≠ [] ∧ (bhGame S ℓ).decR t resp = (Sat S ℓ Pt w).rdec t v ∧ Inv1N w (aEnc ℓ Pt) HB Δ q₁ q₂ R.σ n p.2 s'
        | .inr (c, pv, s') => ∃ chBits, p.1 = true :: chBits ∧ chBits = bEnc c ∧ chBits ≠ [] ∧
            cCh.decode chBits = some (c, []) ∧ cCh.decodeOut chBits = c ∧ InvPQT S ℓ w FB HB Δ q₁ q₂ Pt R.π R.σ t p.2 pv s') B := by
  subst hcCh; obtain ⟨hdst, hHB0, hFB⟩ := hL; have hWH := hW.2
  let SumT := Ty.sum (.prod (Sat S ℓ Pt w).Q (Sat S ℓ Pt w).R)
    (.prod (Sat S ℓ Pt w).Q (prefixCtxT (ℓ := ℓ) (Pt := Pt)))
  let PserS : SumT.denote → Prop
    | .inl (q, r) => q = (Sat S ℓ Pt w).qenc t ∧ 4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time (.inl (q, r)) + 5) ≤ tS
    | .inr _ => True
  refine bhQuery_haltVST hw4 M FB HB dst room Δ (q₁ + q₂ + 1) lB tB tD tS B 4 3 _ body (preQLoadSaveCode dst)
    (compPreSumSer S ℓ w Pt) (compPreSumSer_t S ℓ w Pt) t (k := n + 1 + q₂ + 1) (k' := n + q₂ + 1) (by pm_omega) (by pm_omega) snap s
    hlB rfl rfl rfl rfl rfl rfl rfl le_rfl (by simp only [compPreSaveQPC, preQLoadSaveCode, preQLoadCode, List.length_append, List.length_cons, List.length_nil]; pm_omega) rfl
    PserS (by rintro (⟨_, _⟩ | ⟨q, ctx⟩) hu; exact hu.2; exact le_trans (compPreSumSer_inr_tS_le S ℓ w Pt q ctx) htSR)
    hW ⟨hdst, hHB0, hFB⟩ hΔ hinv hin htD hB id _ _ fun cD e1 e2 f3 f4 _ f7 hFm hk1a hk1b v c' ⟨d1, d2, d3, d4, d5⟩ hG => ?_
  have hinv1 := hinv.1; have hinv2 := hinv.2.1
  obtain ⟨hk2a, hk2b, -⟩ := inv_step_bounds (k := n + 1 + q₂ + 1) (k' := q₂ + 1) (by pm_omega) (by pm_omega) hΔ hinv2 hWH
  simp only [e1, e2, compPreSaveQPC] at d1 d2 d3 d4 d5
  obtain ⟨g1, g2, g3, -, g5⟩ := preQLoadSaveCode_exec dst c'; rw [d1] at g2 g5
  set m1 := Function.update c'.data.mem (FB + 2) (c'.data.mem (FB + 1))
  have hm1_ge : ∀ a, HB ≤ a → m1 a = c'.data.mem a := fun a _ => Function.update_of_ne (by pm_omega) ..
  have hm1_dst : m1 (FB + dst) = c'.data.mem (FB + dst) := Function.update_of_ne (by pm_omega) ..
  have hm1_1 : m1 (FB + 1) = c'.data.mem (FB + 1) := Function.update_of_ne (by pm_omega) ..
  obtain ⟨u0, u1, u2, u3, u4⟩ := upd4_apply m1 (m1 (FB + 1)) (m1 (m1 (m1 (FB + dst) + 1))) (m1 (m1 (FB + dst))) (c'.data.regs regHp) (c'.data.regs regHp)
  have hqR' : Repr w (aEnc ℓ Pt) HB (c'.data.regs regHp) c'.data.mem (Sat S ℓ Pt w).Q
      ((Sat S ℓ Pt w).qenc t) (c'.data.mem (FB + 1)) := by
    rw [d5 (FB + 1) (by pm_omega) (Or.inl (by pm_omega))]
    exact Repr_transfer w (aEnc ℓ Pt) (fun a _ ha2 => d5 a ha2 (Or.inr (by pm_omega))) d2 _ _ _ f7
  have hagL : AgreeOn HB (c'.data.regs regHp) c'.data.mem (execs (preQLoadSaveCode dst) c').data.mem :=
    fun a ha1 ha2 => by rw [g5, u4 a ha2, hm1_ge a ha1]
  have hmL2_slot : (execs (preQLoadSaveCode dst) c').data.mem (FB + 2) = c'.data.mem (FB + 1) := by
    rw [g5, u4 (FB + 2) (by pm_omega)]; exact Function.update_self ..
  rcases v with ⟨r, s'⟩ | ⟨ctx, pv, s'⟩ <;>
  · obtain ⟨p0, p1, p2, ptag, q0, q1, q2, hPayR, hStR⟩ := d4
    have hq_m1 : m1 (m1 (FB + dst) + 1) = c'.data.mem (c'.data.mem (FB + dst) + 1) := by rw [hm1_dst, hm1_ge _ (by pm_omega)]
    have hpay_m1 : m1 (m1 (m1 (FB + dst) + 1)) = c'.data.mem (c'.data.mem (c'.data.mem (FB + dst) + 1)) := by rw [hq_m1, hm1_ge _ (by pm_omega)]
    have htag_m1 : m1 (m1 (FB + dst)) = c'.data.mem (c'.data.mem (FB + dst)) := by rw [hm1_dst, hm1_ge _ (by pm_omega)]
    have hst_m1 : m1 (m1 (m1 (FB + dst) + 1) + 1) = c'.data.mem (c'.data.mem (c'.data.mem (FB + dst) + 1) + 1) := by rw [hq_m1, hm1_ge _ (by pm_omega)]
    let fm := fun {n} (h : n ≤ Hmax HB Δ (q₁ + q₂ + 1)) => fits_mono hFm h
    refine ⟨preQLoadSaveCode_safe w dst c' (fm (by pm_omega)) hdst3 (by rw [d1]; exact fm (by pm_omega)) (by rw [d1]; exact fm (by pm_omega))
        (by rw [d1]; pm_omega) (by rw [d1]; exact fm (by pm_omega)) (by rw [d1]; exact fm (by pm_omega)) (fits_mono hWH (by pm_omega)),
      preQLoadSaveCode_instrsTouchedBelow dst B c' hdst3 (by rw [d1]; pm_omega) (by rw [d1]; pm_omega)
        (by rw [d1]; pm_omega) (by rw [d1]; pm_omega) (by rw [d1]; pm_omega) (by pm_omega),
      ?_, ?_, ⟨?_, by rw [g3]; pm_omega, by rw [g3]; pm_omega, hWH⟩, ?_⟩
    · first | exact .inl ((Sat S ℓ Pt w).qenc t, r) | exact .inr ((Sat S ℓ Pt w).qenc t, ctx)
    · first | exact ⟨rfl, hResp r s' hG⟩ | exact trivial
    · rw [g1, g3]; refine ⟨by pm_omega, by pm_omega, le_rfl, by rw [g5, u2, htag_m1, ptag], ?_⟩
      rw [show c'.data.regs regHp + 2 + 1 = c'.data.regs regHp + 3 by pm_omega, g5, u3]
      exact ⟨by pm_omega, by pm_omega, by pm_omega,
        repr_upd_transfer (g5 ▸ hagL) (by pm_omega) hqR' (by rw [u0, hm1_1]),
        repr_upd_transfer (g5 ▸ hagL) (by pm_omega) hPayR (by rw [u1, hpay_m1])⟩
    · intro c'' o1 o3 _ o5 o6
      have hag'' : AgreeOn HB (c'.data.regs regHp) c'.data.mem c''.data.mem :=
        fun a _ ha => by rw [o6 a (by rw [g3]; exact ha)]; exact hagL a (by pm_omega) ha
      first
      | exact ⟨(bhRespPairSer S ℓ w Pt [true]).bits ((Sat S ℓ Pt w).qenc t, r),
          by simpa only [compPreSumSer, nsersBranch, nsersPrefixed, List.singleton_append] using o1,
          (bhResp_out_ok [true] t r rfl).1, (bhResp_out_ok [true] t r rfl).2.1, (bhResp_out_ok [true] t r rfl).2.2,
          invN_haltSnap (by pm_omega) (by pm_omega) (o3.trans g3) (o5.trans (g2.trans hst_m1)) hag'' hStR⟩
      | exact ⟨bEnc ctx,
          by simpa only [compPreSumSer, sndPrefixCtxSer, nsersBranch, nsersPrefixed, nsersSub, nsersRaiseStk,
               NSerSP.toNSerS, NSerS.ofNSerI, SubNav.root, SubNav.snd, prefixCtxSerA_bits, List.singleton_append] using o1,
          rfl, (prefixCtx_out_ok (S := S) (ℓ := ℓ) (Pt := Pt) ctx rfl).2.1,
          (prefixCtx_out_ok (S := S) (ℓ := ℓ) (Pt := Pt) ctx rfl).2.2.1, (prefixCtx_out_ok (S := S) (ℓ := ℓ) (Pt := Pt) ctx rfl).2.2.2,
          ⟨invN_haltSnap (by pm_omega) (by pm_omega) (o3.trans g3) (o5.trans (g2.trans hst_m1)) hag'' hStR,
           by simp only [haltSnap]; rw [o3, g3, o6 (FB + 2) (by rw [g3]; pm_omega), hmL2_slot]; exact Repr_stable w (aEnc ℓ Pt) hag'' _ _ _ hqR'⟩⟩

theorem compPreSaveQ_dsPre_strong (hw4 : 4 ≤ w) (M : RAMMacros) (A : AnsPred I)
    (R : TwoStageCostedReduction O I (BhG S ℓ) (Sat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (cCh : WireCodec PrefixCtx) (hcCh : cCh = (prefixWire S ℓ Pt).cCh)
    (FB HB dst room Δ q₁ q₂ xMax lB tB tD tS : ℕ) (body : RProg) (hlB : body.length = lB)
    {t : (BhG S ℓ).Domain} {n : ℕ} (hn : n < q₁) {snap : RSnap} {s : R.σ.denote}
    (hResp : ∀ r s', .inl (r, s') ∈ gsupp I A (wireEval R.handlePre (.cons s (.cons ((Sat S ℓ Pt w).qenc t) .nil))) →
      4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time (.inl ((Sat S ℓ Pt w).qenc t, r)) + 5) ≤ tS)
    (htSR : 37250 ≤ tS) (hW : NatWidthOK w HB Δ (q₁ + q₂ + 1) tS) (hL : LayoutOK FB HB dst room)
    (hdst3 : 3 ≤ dst) (hΔ : tD + tB ≤ Δ) (hinv : Inv1N w (aEnc ℓ Pt) HB Δ q₁ q₂ R.σ (n + 1) snap s)
    (hin : InOK w HB ((bhGame S ℓ).encQ t)) (htD : bhQueryTD w ((bhGame S ℓ).encQ t).length ≤ tD) :
    DesSerOKG I w M (aEnc ℓ Pt) A (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst)
      (phaseProg (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body) lB tB snap ((bhGame S ℓ).encQ t) R.handlePre
      (.cons s (.cons ((Sat S ℓ Pt w).qenc t) .nil) : Env [R.σ, (Sat S ℓ Pt w).Q]) id
      (fun (p : List Bool × RSnap) (o : ((Sat S ℓ Pt w).R.denote × R.σ.denote) ⊕ (PrefixCtx × R.π.denote × R.σ.denote)) =>
        match o with
        | .inl (v, s') => ∃ resp, p.1 = false :: resp ∧
            resp = bhEnc S ℓ t ((Sat S ℓ Pt w).rdec t v) ∧
            resp ≠ [] ∧ (bhGame S ℓ).decR t resp = (Sat S ℓ Pt w).rdec t v ∧ Inv1N w (aEnc ℓ Pt) HB Δ q₁ q₂ R.σ n p.2 s'
        | .inr (c, pv, s') => ∃ chBits, p.1 = true :: chBits ∧ chBits = bEnc c ∧ chBits ≠ [] ∧
            cCh.decode chBits = some (c, []) ∧ cCh.decodeOut chBits = c ∧ InvPQT S ℓ w FB HB Δ q₁ q₂ Pt R.π R.σ t p.2 pv s') :=
  (compPreSaveQ_dsPre_touched hw4 M A R cCh hcCh FB HB dst room Δ q₁ q₂ xMax lB tB tD tS
    (Hmax HB Δ (q₁ + q₂ + 1) + tS) body hlB hn hResp htSR hW hL hdst3 hΔ hinv hin htD le_rfl).toDesSerOKG

theorem compCd_dsCD_touched (hw : 0 < w) (M : RAMMacros) (A : AnsPred I) (FB HB dst room Δ q₁ q₂ xMax lB tB tD tS B : ℕ)
    {σ : Ty (atomicSig ℓ Pt)} (body : RProg) (hlB : body.length = lB)
    (cm : Comp O I [σ, .bool] (prefixCtxT (ℓ := ℓ) (Pt := Pt))) (cAOut : WireCodec Bool) (cCh : WireCodec PrefixCtx)
    (hcAOut : cAOut = nativeWire false) (hcCh : cCh = (prefixWire S ℓ Pt).cCh)
    {s : σ.denote} {b : Bool} {n : ℕ} (hn : n ≤ q₁) {snap : RSnap}
    (hW : NatWidthOK w HB Δ (q₁ + q₂ + 1) tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (htD : w + 50 ≤ tD) (htS : 37210 ≤ tS) (hinv : Inv1N w (aEnc ℓ Pt) HB Δ q₁ q₂ σ n snap s)
    (hin : InOK w HB (cAOut.encode b)) (hB : Hmax HB Δ (q₁ + q₂ + 1) + tS ≤ B) :
    DesSerOKGT I w M (aEnc ℓ Pt) A (compCdPC ℓ w Pt hw FB room xMax lB tD tS dst)
      (phaseProg (compCdPC ℓ w Pt hw FB room xMax lB tD tS dst) body) lB tB snap (cAOut.encode b) cm
      (.cons s (.cons b .nil) : Env [σ, .bool]) id
      (fun (p : List Bool × RSnap) (c : PrefixCtx) =>
        (p.1 = bEnc c ∧ p.1 ≠ [] ∧ cCh.decode p.1 = some (c, []) ∧ cCh.decodeOut p.1 = c) ∧
        Inv2N w (aEnc ℓ Pt) HB Δ q₁ q₂ σ q₂ p.2 s) B := by
  subst hcAOut; subst hcCh
  set pc := compCdPC ℓ w Pt hw FB room xMax lB tD tS dst with hpcDef
  set P := phaseProg pc body; set bs := (nativeWire false).encode b; set Hm := Hmax HB Δ (q₁ + q₂ + 1)
  set lD := natDesLen (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial with hlD
  obtain ⟨-, hWH⟩ := hW; obtain ⟨hdst, hHB0, hFB⟩ := hL; obtain ⟨hinv1, hinv2, hinv3⟩ := hinv
  obtain ⟨hk1, hk2, hFm⟩ := inv_step_bounds (k := n + q₂ + 1) (k' := q₂) (by pm_omega) (by pm_omega) hΔ hinv2 hWH
  have hload := ramLoad_eq w HB snap bs hin (fits_mono hFm (by pm_omega))
  obtain ⟨hDes1, hDes2⟩ := boolLayA_desOKT (I := I) hw M P HB tD b htD (phaseProg_des_blockAt pc body _ (stStoreCode FB) rfl)
  refine natDesSerOK_haltVT hw M (aEnc ℓ Pt) pc body lB tB lD HB Hm tD tS B
    (ndesPhaseCode w (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial 0)
    (prefixCtxSerA (ℓ := ℓ) (Pt := Pt) w []) (prefixCtxSerA_t w []) (stStoreCode FB) (cdLoadCode dst) HB
    (by rw [hlD]; exact ndesPhaseCode_len_natDesLen _ hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial 0) hlB rfl rfl rfl rfl
    (by simp only [hpcDef, compCdPC, natCdPC, stStoreCode, List.length_cons, List.length_nil]; pm_omega)
    (by simp only [hpcDef, compCdPC, natCdPC, cdLoadCode, finLoadCode, List.length_append, List.length_cons, List.length_nil]; pm_omega)
    rfl rfl hB _ hDes1 hDes2 (fun _ => True)
    (fun bs' c => bs' = (prefixCtxSerA (ℓ := ℓ) (Pt := Pt) w []).bits c)
    (fun ctx _ => by have := prefixCtxSerA_time_le (ℓ := ℓ) (Pt := Pt) w [] ctx nle; pm_omega) (fun _ _ => rfl)
    _ hload b ⟨rfl, rfl⟩ (desPre_of_inOK hWH hHB0 hinv1 hin (by pm_omega)) (by change snap.data.regs regHp + tD ≤ B; pm_omega) _
    (t := prefixCtxT (ℓ := ℓ) (Pt := Pt)) id _ _ ?_
  intro cD hD
  obtain ⟨e1, e2, f3, f4, hsafeS, htchS, hs, _, hFP, hhpB⟩ :=
    desStore_frame2 (tB := tB) (B := B) ⟨hdst, hHB0, hFB⟩ hFm (by pm_omega) hinv1 hinv3 hin (by pm_omega) hD
  refine ⟨hsafeS, htchS, hFP, hhpB, ?_⟩
  rintro v c' ⟨d1, d2, d3, d4, d5⟩ _
  simp only [e1, e2, hpcDef, compCdPC, natCdPC] at d1 d2 d3 d4 d5
  obtain ⟨g1, g2, g3, -, g5⟩ := cdLoadCode_exec dst c'
  refine ⟨cdLoadCode_safe w dst c' (fits_mono hFm (by pm_omega)) (by rw [d1]; exact fits_mono hFm (by pm_omega)),
    cdLoadCode_instrsTouchedBelow dst B c' (by rw [d1]; pm_omega) (by rw [d1]; pm_omega),
    v, trivial, ⟨by rw [g1, g3, g5, d1]; exact d4, by rw [g3]; pm_omega, by rw [g3]; pm_omega, hWH⟩, fun c'' o1 o3 _ o5 o6 =>
    ⟨prefixCtx_out_ok (S := S) (ℓ := ℓ) (Pt := Pt) v (o1.trans (prefixCtxSerA_bits w [] v)),
      invN_haltSnap (by pm_omega) (by pm_omega) (o3.trans g3) (by rw [o5, g2, d1, d5 FB (by pm_omega) (Or.inl (by pm_omega))])
        (fun a _ ha2 => by rw [o6 a (by rw [g3]; exact ha2), g5])
        (Repr_transfer w (aEnc ℓ Pt) (fun a _ ha2 => d5 a ha2 (Or.inr (by pm_omega))) d2 σ s _ hs)⟩⟩

end PhaseSetupInh
end PhaseSetup

end PhaseAssembly

end Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
