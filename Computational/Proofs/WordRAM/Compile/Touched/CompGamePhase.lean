/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.NativePhase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.MacroWord.SerList
import Computational.Proofs.WordRAM.Native.Bits
import Computational.Proofs.WordRAM.Native.BitsRd
import Computational.Proofs.WordRAM.Native.BitsRdAux
import Computational.Proofs.WordRAM.Native.BitsWr

/-!
# Touched-address sidecar: stack-buffered `NSerST`, `bhQueryDesCode`, and `CompGameDesSer` phase wrappers (`CompGamePhase`)

Untrusted, strictly additive sidecar (`Compile/Touched/CompGamePhase.lean`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.CompGamePhase

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMSnapshot RAMInstr RAMBinOp
  Fits wordsFor wordBits packBits unpackWords writeWords ramLoad ramRunPhase WireCodec nativeWire)
open _root_.ReductionDsl (Sig SigCodec Ty Env Ops Comp Iface TwoStageCostedReduction AtomicSort
  atomicSig B PB PlainT BV512 GhostStT bundleT hdrT drKeyT dhSecretsT sidT sidV keyIndQT keyIndQenc
  keyIndRT recvResultT smQT smQenc smRT prefixCtxT partyToBool)
open _root_.SignalPqxdh (Setup Bytes)
open _root_.CryptoGames (Party)
open _root_.CryptoVerification.E2E.RAM (BhG SessG bhGame PrefixCtx prefixWire)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_data condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots Repr cellPtr
  FrameDiscipline ValFitsW wireSpec wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerList (cellPtr_succ)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs execs_pc execs_append SafeAll Safe
  straight_spec AgreeOn Repr_transfer Repr_stable)
open Computational.Proofs.WordRAM.Compile.Templates.Common (det_seq block_mono)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (WordsAt)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT regOut regLen regSt DesPre DesPost
  SerHaltPost stStoreCode stStoreCode_safe desStore_spec desStore_facts pairLoadCode
  pairLoadCode_exec pairLoadCode_safe finLoadCode blockSpec_choose det_post InvN Hmax LayoutOK InOK
  loadCfg ramLoad_eq writeWords_input_lt writeWords_input_ge)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode phaseProg DesSerOK)
open Computational.Proofs.WordRAM.Compile.CompileCodec (blockAt_cons_right blockAt_whole)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (DesSerOKV resGlue resGlue_exec resGlue_safe
  splitCode store3Code Inv1N Inv2N InvPN)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_of)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB rD
  fits_mono set_regs NavIn navFrom navFrom_append navIn_append navCode navCode_safe navCode_data)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc DetB.len_eq iteC iteC_parts)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (Repr_lower_all desProdP1 desProdP2
  desRestoreR desSumArmP desSumArmP_facts desProdP1_facts desProdP1_safe desProdP2_facts
  desProdP2_safe desRestoreR_safe)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFPreN)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length packBits_spec)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Native.Bits (bitsAt_append bitsAt_of_packBits_append)
open Computational.Proofs.WordRAM.Native.BitsRd (rdNatOK)
open Computational.Proofs.WordRAM.Native.BitsRdBase (wordsFor_mono wordsFor_le_self)
open Computational.Proofs.WordRAM.Native.BitsRdAux (loopC_parts)
open Computational.Proofs.WordRAM.Native.BitsWr (lenR_ne wrConstOK)
open Computational.Proofs.WordRAM.Native.LeafSpec (WrPre rdNatT Frame.size)
open Computational.Proofs.WordRAM.Native.Code (BitsAt loopC wrConst wrConst_length rdNat rdFix
  rdNat_length rdFix_length)
open Computational.Proofs.WordRAM.Native.Layout (Lay LayOK layEnc encList encList_cons)
open Computational.Proofs.WordRAM.Native.DesI (NScratch nscr_ne NDesPre NDesPost NDesI
  bitsAt_frame rdPre_of)
open Computational.Proofs.WordRAM.Native.Des (LayW ndes)
open Computational.Proofs.WordRAM.Native.DesFOKN (nwP nwP_length nwP_facts nwP_safe div_split
  div_le_wordsFor bitsAt_norm)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListLay laySlope layConst ndes_slope_cost
  ndesSlopeTD desPrologueN desPrologueN_length ndesPhaseCode nwRegs_regC_rZ)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (valFitsW_of_noNatList regLen_ge13 nserConst
  nativeWire_decodeOut_encode)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (NatWidthOK natDesLen
  ndesPhaseCode_len_natDesLen natInitPC natFinishPC natCdPC natFin2PC)
open Computational.Proofs.WordRAM.Native.PqQuerySer (flatSer)
open Computational.Proofs.WordRAM.Native.SessLay (aFrame sLay sLay_layEnc list_frameOK
  vector_bv8_length)
open Computational.Proofs.WordRAM.Native.SerI (NSerI SerKeepN nserPrefixed nserBase nserUnit
  nserBool nserNat wrConstSeq wrConstSeq_length wrPre_mono wrPre_goto nwSerPre nwSerPre_length
  nwSerPre_safe nwSerPre_facts nwSerPost nwSerPost_safe)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (WrPostS wrPostS_of_wrPost
  wrPostS_trans NSerPreS nserPreS_after_postS nserPreS_after_nav NSerS nsersPrefixed nsersProd
  nsersOpt nsersSum nslPre nslB1 nslB2 nslPostR nslBody nslBody_length flatten_true_append_false
  wordsAt_update_below flatten_drop_succ nsersList noTblSer
  nwSerCodeS nwSerCodeS_length SerFSPre SerFSPost SerFSOK nwSer_serFSOK_of)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (e2eTargetGameCodecSat
  unitLayA boolLayA boolPairLayA prefixCtxLayA unitLayA_layEnc boolLayA_layEnc boolPairLayA_layEnc
  prefixCtxLayA_layEnc unitLayA_layOK boolLayA_layOK boolPairLayA_layOK prefixCtxLayA_layOK
  prefixCtxLayA_valFitsW sidLayA sidLayA_layOK sidLayA_layEnc keyIndQLayA keyIndQLayA_layOK
  keyIndQLayA_layEnc kiOrCtlLayA kiOrCtlLayA_noList kiOrCtlLayA_noNatList kiOrCtlLayA_layW
  kiOrCtlLayA_laySlope kiOrCtlLayA_layConst kiOrCtlLayA_desLenN clampShiftRegCode DesNode
  desProdNode ndesNatShift wrapInlCap wrapInrCap branchBitCap smTrPayLay smChPayLay smDlPayLay
  smTrPayLay_layW smChPayLay_layW smDlPayLay_layW smQDes bhQueryNode bhQueryDesCode bhQueryDesLen
  bhQueryDesCode_length bhQueryTD bhQueryTD_mono InBhQ bhQueryDes_desOK unitSerA boolSerA
  prefixCtxSerA unitSerA_time boolSerA_time prefixCtxSerA_time_le nsersRaiseStk nsersConst
  nsersBranch DepAnd IsInl IsInr sumDispatch sumDispatch_inl sumDispatch_inr SubNav NSerSP nsersSub
  nsersCaseSub idxFlatArmS dhSecretsArmS keyIndRSerFull bhRespPairSer bhRespDirectSer serPreOffCode
  serPreOffCode_exec serPreOffCode_safe natSerSufS natSerSufS_length NatSerHaltPreS pairQLoadCode
  pairQLoadCode_exec pairQLoadCode_safe preQLoadCode preQLoadCode_exec preQLoadCode_safe
  sndPrefixCtxSer compPreSumSer compInitPC compHandlePC compFinishPC compCdPC
  compFin2PC preQLoadSaveCode preQLoadSaveCode_exec preQLoadSaveCode_safe resQGlue
  resQGlue_exec resQGlue_safe compPreSaveQPC compResPairPC InvPQT compPreSumSer_inr_tS_le
  lawful_prefixCtx compHandle_desSerOKV compPreSaveQ_dsPre compResPair_dsRes)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (isSimpleAll InstrTouchedBelow
  InstrsTouchedBelow BlockTouched BlockExitsTouched blockExitsTouched_of_blockSpec
  blockExitsTouched_of_det touchedBelow_of_blockSpec simple_blockTouched simple_blockExitsTouched
  blockExitsTouched_seq_of_left repr_prod_bounds)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (CompOKGHT)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (DesOKT DetBT DetBT.of_detB_blockTouched
  detBT_straight detBT_seq detBT_ite_true detBT_ite_false detBT_loopK detBT_point detBT_vac
  navCode_isSimpleAll navCode_instrsTouchedBelow)
open Computational.Proofs.WordRAM.Compile.Touched.Native (NSerIT wrConst_blockTouched
  wrConstSeq_detBT nserPrefixed_t nserUnit_t nserBool_t nserNat_t nserBase_t rdNat_blockTouched
  tag_read_BT ndes_t)
open Computational.Proofs.WordRAM.Compile.Touched.Queries (pqFlatSer_t)
open Computational.Proofs.WordRAM.Compile.Touched.Phase (emptySnap_touched_lt ramLoad_touched_lt
  pairLoadCode_isSimpleAll pairLoadCode_instrsTouchedBelow)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (nserConst_t resGlue_isSimpleAll
  resGlue_instrsTouchedBelow desPrologueN_isSimpleAll desPrologueN_instrsTouchedBelow
  ndesPhase_desOKT desStore_prefix_spec_touched desResGlue_prefix_spec_touched glue_suf_spec_touched
  desSerOKV_touched_where desSerOKG_touched_where natInitPC_touched_where natFinishPC_touched_where
  natCdPC_touched_where natFin2PC_touched_where)

/-! ## 1. Stack-Buffered Native Bit-Stream Serializers (`NSerST`, `NSerSPT`, `natSerHaltST_spec`) -/

section StackSerializers

@[expose] def NSerST {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stk : Nat} {t : Ty S} {π : List Bool}
    (S0 : NSerS w enc lenR stk t π) : Prop :=
  ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : Nat) (v : t.denote) (acc : List Bool),
    BlockAt p o (S0.code o) →
    BlockTouched (spec := spec) w M p o S0.len
      (NSerPreS w enc lenR stk hb H R t v π acc (S0.bits v).length)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (S0.bits v).length))

theorem NSerST.detBT {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stk : Nat} {t : Ty S} {π : List Bool} {S0 : NSerS w enc lenR stk t π}
    (hT : NSerST S0)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : Nat) (v : t.denote) (acc : List Bool) (hc : BlockAt p o (S0.code o)) :
    ∃ g, DetBT (spec := spec) w M p o S0.len
      (NSerPreS w enc lenR stk hb H R t v π acc (S0.bits v).length) g
      (WrPostS w lenR stk acc (S0.bits v)) (S0.time v)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (S0.bits v).length)) := by
  obtain ⟨g, hg⟩ := S0.ok (spec := spec) M p o hb H R v acc hc
  exact ⟨g, DetBT.of_detB_blockTouched hg (hT M p o hb H R v acc hc)⟩

theorem blockTouched_after_navSerS {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}
    {M : RAMMacros} {p : RAMProgram numRegs}
    (h13 : 13 ≤ lenR.val) {stk hb H R : Nat} {t : Ty S} {v : t.denote} {π acc : List Bool}
    {m o L : Nat} (hnav : BlockAt p o (navCode π))
    (hrest : BlockExitsTouched (spec := spec) w M p (o + (navCode π).length) L
      (fun c => NSerPreS w enc lenR stk hb H R t v π acc m c ∧
        c.data.regs rX = navFrom c.data.mem R π)
      (fun c => c.data.regs rC + wordsFor w (acc.length + m))) :
    BlockTouched (spec := spec) w M p o ((navCode π).length + L)
      (NSerPreS w enc lenR stk hb H R t v π acc m)
      (fun c => c.data.regs rC + wordsFor w (acc.length + m)) := by
  have hSA := (det_straight (spec := spec) (w := w) (M := M) (p := p) (navCode π) o hnav).mono'
    (Pre' := NSerPreS w enc lenR stk hb H R t v π acc m) (Q' := fun _ _ => True)
    (fun _ hc => navCode_safe w H hc.fitsH π _ hc.wrPre.one (hc.root ▸ hc.navIn))
    (fun _ _ _ q => q) le_rfl
  have hTA := simple_blockTouched (spec := spec) (w := w) (M := M) (p := p) (navCode π)
    (Pre := NSerPreS w enc lenR stk hb H R t v π acc m)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + m)) hnav (navCode_isSimpleAll π)
    (fun _ _ hc => navCode_instrsTouchedBelow π hc.wrPre.one (hc.root ▸ hc.navIn)
      (by have := hc.hpStkLeC; omega))
  exact (blockExitsTouched_seq_of_left hSA hTA hrest (fun _ _ _ => le_rfl)
    (fun c _ _ hc _ ⟨e1, _⟩ => by
      subst e1; exact ⟨nserPreS_after_nav h13 hc, by simp [navCode_data π c hc.wrPre.one, set_regs]⟩)).toBlockTouched

theorem nserS_ofNSerI_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} {A : NSerI w enc lenR t π}
    (hA : NSerIT A) : NSerST (NSerS.ofNSerI A) := fun M p o hb H R v acc hc =>
  (hA M p o hb H R v acc hc).mono (fun _ _ h => h.toNSerPre) (fun _ _ _ => le_rfl)

theorem nsersRaiseStk_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stk stk' : Nat} {t : Ty S} {π : List Bool} (hs : stk ≤ stk')
    {A : NSerS w enc lenR stk t π} (hA : NSerST A) : NSerST (nsersRaiseStk hs A) := fun M p o hb H R v acc hc =>
  (hA M p o hb H R v acc hc).mono (fun _ _ h => h.mono_stk hs) (fun _ _ _ => le_rfl)

private theorem wrPostS_rC {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    {stk : Nat} {acc bits : List Bool} {c c' : RAMCfg numRegs}
    (hq : WrPostS w lenR stk acc bits c c') : c'.data.regs rC = c.data.regs rC :=
  hq.2.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (lenR_ne h13 (by decide)).symm

private theorem wrPostS_rONE {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    {stk : Nat} {acc bits : List Bool} {c c' : RAMCfg numRegs}
    (hq : WrPostS w lenR stk acc bits c c') : c'.data.regs rONE = c.data.regs rONE :=
  hq.2.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (lenR_ne h13 (by decide)).symm

/-- Shared helper: `wrConst lenR b ++ A.code` after projecting `NSerPreS` for `t` to `A`'s sub-node. -/
private theorem wrConst_seq_nsers {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}
    {M : RAMMacros} {p : RAMProgram numRegs} (h13 : 13 ≤ lenR.val)
    {stk stkA hb H R o : Nat} {t tA : Ty S} {v : t.denote} {a : tA.denote}
    {π πA acc : List Bool} (b : Bool) (hstk : stkA ≤ stk)
    {A : NSerS w enc lenR stkA tA πA} (hA : NSerST A)
    (hc : BlockAt p o (wrConst lenR b o ++ A.code (o + 12)))
    (hproj : ∀ c, NSerPreS w enc lenR stk hb H R t v π acc (1 + (A.bits a).length) c →
      NavIn c.data.mem H R πA ∧ Repr w enc hb H c.data.mem tA a (navFrom c.data.mem R πA)) :
    ∃ g, DetBT (spec := spec) w M p o (12 + A.len)
      (NSerPreS w enc lenR stk hb H R t v π acc (1 + (A.bits a).length)) g
      (fun _ _ => True) (16 + A.time a)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (1 + (A.bits a).length))) := by
  obtain ⟨h1, h2⟩ := blockAt_app hc (wrConst_length lenR b _)
  obtain ⟨_, h10⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) lenR b acc o h13 h1
  have h1' := (DetBT.len_eq (DetBT.of_detB_blockTouched h10
    (wrConst_blockTouched lenR h13 b acc o h1)) (wrConst_length _ _ _)).mono
    (Pre' := NSerPreS w enc lenR stk hb H R t v π acc (1 + (A.bits a).length))
    (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (1 + (A.bits a).length)))
    (fun _ hc' => wrPre_mono hc'.wrPre (by omega))
    (fun _ _ _ hq => wrPostS_of_wrPost (stk := 0) hq)
    (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by omega)) _) le_rfl
  obtain ⟨_, h2'⟩ := hA.detBT (spec := spec) M p (o + 12) hb H R a (acc ++ [b]) h2
  exact ⟨_, (detBT_seq h1' h2'
    (fun c _ hc' hq1 => by
      obtain ⟨hn, hr⟩ := hproj c hc'
      exact nserPreS_after_postS h13 (Nat.zero_le stk) hstk
        (show WrPre w lenR acc ([b].length + (A.bits a).length) c from hc'.wrPre)
        hc'.root hc'.hpStkLeC hn hr hq1)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ hq1 => by
      rw [wrPostS_rC h13 hq1]; exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)).mono
    (fun _ h => h) (fun _ _ _ _ => trivial) (fun _ _ _ => le_rfl) le_rfl⟩

/-- Unified `navCode πS ++ [load rT rX] ++ iteC (.eq rT rZ) ... codeR codeL` `BlockTouched` combinator,
shared by `nsersSum_t`, `nsersBranch_t`, and `nsersCaseSub_t`. -/
private theorem blockTouched_navLoadIte {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}
    {M : RAMMacros} {p : RAMProgram numRegs} (h13 : 13 ≤ lenR.val)
    {stk hb H R o lE lT mBits : Nat} {T : Ty S} {v : T.denote} {π πS acc : List Bool}
    (isR : Bool) (codeR codeL : Nat → RAMProgram numRegs)
    (hlR : ∀ o', (codeR o').length = lE) (hlL : ∀ o', (codeL o').length = lT)
    (hc : BlockAt p o (navCode πS ++ ([RAMInstr.load rT rX] ++
      iteC (.eq rT rZ) (o + (navCode πS).length + 1) codeR codeL)))
    (hSub : ∀ c, NSerPreS w enc lenR stk hb H R T v π acc mBits c →
      NavIn c.data.mem H R πS ∧ navFrom c.data.mem R πS + 2 ≤ H ∧
      c.data.mem (navFrom c.data.mem R πS) = if isR then 1 else 0)
    (hArm : ∀ oA,
      (if isR then oA = o + (navCode πS).length + 1 + 1
       else oA = o + (navCode πS).length + 1 + lE + 2) →
      BlockAt p oA (if isR then codeR oA else codeL oA) →
      ∃ g Q tb, DetBT (spec := spec) w M p oA (if isR then lE else lT)
        (NSerPreS w enc lenR stk hb H R T v π acc mBits) g Q tb
        (fun c => c.data.regs rC + wordsFor w (acc.length + mBits))) :
    BlockTouched (spec := spec) w M p o ((navCode πS).length + (1 + (lE + 2 + lT)))
      (NSerPreS w enc lenR stk hb H R T v π acc mBits)
      (fun c => c.data.regs rC + wordsFor w (acc.length + mBits)) := by
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
  obtain ⟨hL, hite⟩ := blockAt_app hrest rfl
  rw [Nat.add_assoc] at hite
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  set oI := o + ((navCode πS).length + [RAMInstr.load rT rX].length)
  have hoI : oI = o + (navCode πS).length + 1 := by simp [oI, Nat.add_assoc]
  have hlenR : (codeR (oI + 1)).length = lE := hlR _
  have hlenL : (codeL (oI + (codeR (oI + 1)).length + 2)).length = lT := hlL _
  have hNavS := detBT_straight (spec := spec) (w := w) (M := M) (p := p) (navCode πS) o
    (Pre := NSerPreS w enc lenR stk hb H R T v π acc mBits)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + mBits)) hnav
    (fun c hc' => navCode_safe w H hc'.fitsH πS c hc'.wrPre.one (hc'.root ▸ (hSub c hc').1))
    (fun c hc' => navCode_instrsTouchedBelow πS hc'.wrPre.one (hc'.root ▸ (hSub c hc').1)
      (by have := hc'.hpStkLeC; omega))
  have hNavPost : ∀ c, NSerPreS w enc lenR stk hb H R T v π acc mBits c →
      NSerPreS w enc lenR stk hb H R T v π acc mBits (execs (navCode πS) c) ∧
      (execs (navCode πS) c).data.regs rX = navFrom (execs (navCode πS) c).data.mem R πS := by
    intro c hc'
    have hd := navCode_data πS c hc'.wrPre.one
    have hneL : lenR ≠ rX := lenR_ne h13 (by decide)
    exact ⟨⟨⟨hc'.wrPre.wpos, by simp [hd, hc'.wrPre.one], by simp [hd, hc'.wrPre.zero],
      by simp [hd, hc'.wrPre.wr], by simp [hd]; exact hc'.wrPre.words,
      by simp [hd, hneL, hc'.wrPre.len], by simp [hd]; exact hc'.wrPre.fit⟩,
      by simp [hd, hc'.root], by simp [hd]; exact hc'.hpStkLeC,
      by simp [hd]; exact hc'.navIn, by simp [hd]; exact hc'.repr⟩, by simp [hd, hc'.root]⟩
  have hLoad := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.load rT rX] (o + (navCode πS).length)
    (Pre := fun c => NSerPreS w enc lenR stk hb H R T v π acc mBits c ∧
      c.data.regs rX = navFrom c.data.mem R πS)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + mBits)) hL
    (fun _ _ => by simp [SafeAll, Safe])
    (fun c ⟨hc', hX⟩ => by
      have hxH := (hSub c hc').2.1; have hHC := hc'.hpStkLeC
      simp [InstrsTouchedBelow, InstrTouchedBelow, hX]; omega)) (rfl : _ = 1)
  have hLoadPre : ∀ c, NSerPreS w enc lenR stk hb H R T v π acc mBits c →
      c.data.regs rX = navFrom c.data.mem R πS →
      NSerPreS w enc lenR stk hb H R T v π acc mBits (execs [RAMInstr.load rT rX] c) ∧
      (execs [RAMInstr.load rT rX] c).data.regs rT = c.data.mem (navFrom c.data.mem R πS) := by
    intro c hc' hX
    have hneL : lenR ≠ rT := lenR_ne h13 (by decide)
    exact ⟨⟨⟨hc'.wrPre.wpos, by simp [exec, hc'.wrPre.one], by simp [exec, hc'.wrPre.zero],
      by simp [exec, hc'.wrPre.wr], by simpa [exec] using hc'.wrPre.words,
      by simp [exec, hneL, hc'.wrPre.len], by simpa [exec] using hc'.wrPre.fit⟩,
      by simp [exec, hc'.root], by simpa [exec] using hc'.hpStkLeC,
      by simpa [exec] using hc'.navIn, by simpa [exec] using hc'.repr⟩, by simp [exec, hX]⟩
  cases isR
  · simp only [Bool.false_eq_true, ↓reduceIte] at hSub hArm
    obtain ⟨gA, QA, tbA, h2⟩ := hArm (oI + (codeR (oI + 1)).length + 2) (by rw [hlenR, hoI]) hT
    have hI := detBT_ite_true (.eq rT rZ)
      (Pre := fun c => NSerPreS w enc lenR stk hb H R T v π acc mBits c ∧
        c.data.regs rT = c.data.mem (navFrom c.data.mem R πS))
      (B := fun c => c.data.regs rC + wordsFor w (acc.length + mBits)) hbr hj (DetBT.len_eq h2 hlenL.symm)
      (fun c _ ⟨hc', hT0⟩ => by simp [condHolds, hT0, (hSub c hc').2.2, hc'.wrPre.zero])
      (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _) (fun _ _ _ => le_rfl)
    have hLI := DetBT.len_eq (detBT_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => by simp [exec])) (len' := 1 + (lE + 2 + lT)) (by rw [hlenL, hlenR])
    exact (detBT_seq hNavS hLI (fun c _ hc' _ => hNavPost c hc') (fun _ _ _ => le_rfl)
      (fun c _ hc' _ => by simp [navCode_data πS c hc'.wrPre.one])).toBlockTouched
  · simp only [↓reduceIte] at hSub hArm
    obtain ⟨gA, QA, tbA, h2⟩ := hArm (oI + 1) (by rw [hoI]) hE
    have hI := detBT_ite_false (.eq rT rZ)
      (Pre := fun c => NSerPreS w enc lenR stk hb H R T v π acc mBits c ∧
        c.data.regs rT = c.data.mem (navFrom c.data.mem R πS))
      (B := fun c => c.data.regs rC + wordsFor w (acc.length + mBits)) hbr hj (DetBT.len_eq h2 hlenR.symm)
      (fun c _ ⟨hc', hT0⟩ => by simp [condHolds, hT0, (hSub c hc').2.2, hc'.wrPre.zero])
      (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _) (fun _ _ _ => le_rfl)
    have hLI := DetBT.len_eq (detBT_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => by simp [exec])) (len' := 1 + (lE + 2 + lT)) (by rw [hlenL, hlenR])
    exact (detBT_seq hNavS hLI (fun c _ hc' _ => hNavPost c hc') (fun _ _ _ => le_rfl)
      (fun c _ hc' _ => by simp [navCode_data πS c hc'.wrPre.one])).toBlockTouched

theorem nsersPrefixed_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stk : Nat} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) {A : NSerS w enc lenR stk t π} (hA : NSerST A) :
    NSerST (nsersPrefixed h13 pre A) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hb1, hb2⟩ := blockAt_app hc (wrConstSeq_length lenR pre o)
  obtain ⟨_, h1⟩ := wrConstSeq_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 pre acc o hb1
  have h1' := h1.mono
    (Pre' := NSerPreS w enc lenR stk hb H R t v π acc (pre ++ A.bits v).length)
    (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (pre ++ A.bits v).length))
    (fun _ hc' => wrPre_mono hc'.wrPre (by simp)) (fun _ _ _ hq => wrPostS_of_wrPost (stk := 0) hq)
    (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp)) _) le_rfl
  obtain ⟨_, h2⟩ := hA.detBT (spec := spec) M p (o + 12 * pre.length) hb H R v (acc ++ pre) hb2
  exact (detBT_seq h1' h2
    (fun _ _ hc' hq1 => nserPreS_after_postS h13 (Nat.zero_le stk) le_rfl
      ((List.length_append : (pre ++ A.bits v).length = _) ▸ hc'.wrPre) hc'.root hc'.hpStkLeC hc'.navIn hc'.repr hq1)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ hq1 => by rw [wrPostS_rC h13 hq1]; exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)).toBlockTouched

theorem nsersProd_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stkA stkB : Nat} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerS w enc lenR stkA t (π ++ [false])} {B : NSerS w enc lenR stkB u (π ++ [true])}
    (hA : NSerST A) (hB : NSerST B) :
    NSerST (nsersProd h13 A B) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hb1, hb2⟩ := blockAt_app hc (A.code_length o)
  obtain ⟨_, h1⟩ := hA.detBT (spec := spec) M p o hb H R v.1 acc hb1
  have h1' := h1.mono
    (Pre' := NSerPreS w enc lenR (max stkA stkB) hb H R (.prod t u) v π acc (A.bits v.1 ++ B.bits v.2).length)
    (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits v.1 ++ B.bits v.2).length))
    (fun _ hc' => by
      obtain ⟨_, _, hxH, hr1, _⟩ := hc'.repr
      exact ⟨wrPre_mono hc'.wrPre (by simp), hc'.root, by have := hc'.hpStkLeC; omega,
        navIn_append _ _ _ _ false hc'.navIn (by simp; omega), by rw [navFrom_append]; simpa using hr1⟩)
    (fun _ _ _ hq => hq) (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp)) _) le_rfl
  obtain ⟨_, h2⟩ := hB.detBT (spec := spec) M p (o + A.len) hb H R v.2 (acc ++ A.bits v.1) hb2
  exact (detBT_seq h1' h2
    (fun _ _ hc' hq1 => by
      obtain ⟨_, _, hxH, _, hr2⟩ := hc'.repr
      exact nserPreS_after_postS h13 (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        ((List.length_append : (A.bits v.1 ++ B.bits v.2).length = _) ▸ hc'.wrPre) hc'.root hc'.hpStkLeC
        (navIn_append _ _ _ _ true hc'.navIn (by simp; omega)) (by rw [navFrom_append]; simpa using hr2) hq1)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ hq1 => by rw [wrPostS_rC h13 hq1]; exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)).toBlockTouched

theorem nsersOpt_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stk : Nat} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerS w enc lenR stk t (π ++ [false])} (hA : NSerST A) :
    NSerST (nsersOpt h13 A) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hnav, hite⟩ := blockAt_app hc rfl
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  cases v with
  | none =>
    obtain ⟨_, h00⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) lenR false acc _ h13 hT
    have hI := detBT_ite_true (.eq rX rZ)
      (Pre := fun c => NSerPreS w enc lenR stk hb H R (.opt t) none π acc 1 c ∧ c.data.regs rX = navFrom c.data.mem R π)
      (B := fun c => c.data.regs rC + wordsFor w (acc.length + 1)) hbr hj
      (DetBT.of_detB_blockTouched h00 (wrConst_blockTouched lenR h13 false acc _ hT))
      (fun c _ ⟨hc', hX⟩ => by simp [condHolds, hX, show navFrom c.data.mem R π = 0 from hc'.repr, hc'.wrPre.zero])
      (fun _ _ ⟨hc', _⟩ => wrPre_goto _ hc'.wrPre) (fun _ _ _ => le_rfl)
    exact blockTouched_after_navSerS h13 hnav
      (DetBT.len_eq hI (by simp [wrConst_length, A.code_length])).toBlockExitsTouched
  | some a =>
    obtain ⟨_, h12⟩ := wrConst_seq_nsers (spec := spec) (M := M) (t := .opt t) (v := some a) (π := π) (stk := stk)
      (hb := hb) (H := H) (R := R) (acc := acc) h13 true le_rfl hA hE (fun _ hc' => by
      obtain ⟨_, _, hxH, hr⟩ := hc'.repr
      exact ⟨navIn_append _ _ _ _ false hc'.navIn (by simp; omega), by rw [navFrom_append]; simpa using hr⟩)
    have hI := detBT_ite_false (.eq rX rZ)
      (Pre := fun c => NSerPreS w enc lenR stk hb H R (.opt t) (some a) π acc (1 + (A.bits a).length) c ∧
        c.data.regs rX = navFrom c.data.mem R π)
      (B := fun c => c.data.regs rC + wordsFor w (acc.length + (1 + (A.bits a).length))) hbr hj
      (DetBT.len_eq h12 (by simp [wrConst_length, A.code_length]))
      (fun c _ ⟨hc', hX⟩ => by
        have hpos : 0 < navFrom c.data.mem R π := hc'.repr.1
        simp only [condHolds, decide_eq_false_iff_not, hX, hc'.wrPre.zero]; omega)
      (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _) (fun _ _ _ => le_rfl)
    exact blockTouched_after_navSerS h13 hnav (by
      simpa [nsersOpt, Nat.add_comm 1] using
        (DetBT.len_eq hI (len' := 12 + A.len + 2 + 12) (by simp [wrConst_length, A.code_length])).toBlockExitsTouched)

theorem nsersSum_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stkA stkB : Nat} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerS w enc lenR stkA t (π ++ [true])} {B : NSerS w enc lenR stkB u (π ++ [true])}
    (hA : NSerST A) (hB : NSerST B) :
    NSerST (nsersSum h13 A B) := by
  intro ι spec _ _ M p o hb H R v acc hc
  cases v with
  | inl a =>
    simpa [nsersSum, Nat.add_comm 1] using blockTouched_navLoadIte (spec := spec) (T := .sum t u) (v := .inl a) (π := π) (stk := max stkA stkB) (mBits := 1 + (A.bits a).length) h13 false
      (fun o' => wrConst lenR true o' ++ B.code (o' + 12)) (fun o' => wrConst lenR false o' ++ A.code (o' + 12))
      (fun _ => by simp [wrConst_length, B.code_length]) (fun _ => by simp [wrConst_length, A.code_length]) hc
      (fun _ hc' => ⟨hc'.navIn, hc'.repr.2.2.1, hc'.repr.2.2.2.1⟩)
      (fun _ _ hT => let ⟨g, h⟩ := wrConst_seq_nsers (t := .sum t u) (v := .inl a) (π := π) (stk := max stkA stkB) h13 false (Nat.le_max_left _ _) hA hT (fun _ hc' => by
        obtain ⟨_, _, hxH, _, hr⟩ := hc'.repr
        exact ⟨navIn_append _ _ _ _ true hc'.navIn (by simp; omega), by rw [navFrom_append]; simpa using hr⟩); ⟨g, _, _, h⟩)
  | inr b =>
    simpa [nsersSum, Nat.add_comm 1] using blockTouched_navLoadIte (spec := spec) (T := .sum t u) (v := .inr b) (π := π) (stk := max stkA stkB) (mBits := 1 + (B.bits b).length) h13 true
      (fun o' => wrConst lenR true o' ++ B.code (o' + 12)) (fun o' => wrConst lenR false o' ++ A.code (o' + 12))
      (fun _ => by simp [wrConst_length, B.code_length]) (fun _ => by simp [wrConst_length, A.code_length]) hc
      (fun _ hc' => ⟨hc'.navIn, hc'.repr.2.2.1, hc'.repr.2.2.2.1⟩)
      (fun _ _ hE => let ⟨g, h⟩ := wrConst_seq_nsers (t := .sum t u) (v := .inr b) (π := π) (stk := max stkA stkB) h13 true (Nat.le_max_right _ _) hB hE (fun _ hc' => by
        obtain ⟨_, _, hxH, _, hr⟩ := hc'.repr
        exact ⟨navIn_append _ _ _ _ true hc'.navIn (by simp; omega), by rw [navFrom_append]; simpa using hr⟩); ⟨g, _, _, h⟩)

private def nslTB' {α : Type} (f : α → Nat) (l : List α) (k : Nat) : Nat :=
  (l.reverse[k]?.map f).getD 0 + 30

private theorem loopT_nslTB' {α : Type} (f : α → Nat) (l : List α) :
    loopT (nslTB' f l) l.length = (l.map fun a => f a + 32).sum + 1 := by
  unfold loopT nslTB'; congr 1
  rw [← List.sum_reverse (l.map _), ← List.map_reverse]; congr 1
  apply List.ext_getElem (by simp); intro i h1 _
  simp only [List.length_map, List.length_range] at h1
  simp [List.getElem?_eq_getElem (by simpa using h1 : i < l.reverse.length)]

private def nslInv' {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stkA : Nat} {t : Ty S} (A : NSerS w enc lenR stkA t [])
    (l : List t.denote) (acc : List Bool) (H R : Nat) (c0 : RAMCfg numRegs) (k : Nat)
    (c : RAMCfg numRegs) : Prop :=
  let pref := ((l.take (l.length - k)).map fun a => true :: A.bits a).flatten
  let rem := ((l.drop (l.length - k)).map fun a => true :: A.bits a).flatten ++ [false]
  k ≤ l.length ∧ c.data.regs rN = k ∧
  c.data.regs rT = cellPtr c0.data.mem (c0.data.mem (c0.data.regs rX + 1)) (l.length - k) ∧
  WrPre w lenR (acc ++ pref) rem.length c ∧ c.data.regs rC = c0.data.regs rC ∧
  c.data.mem (c0.data.regs rC - (stkA + 3)) = R ∧
  (∀ b, b < H → c.data.mem b = c0.data.mem b) ∧
  (∀ b, b + (stkA + 3) < c0.data.regs rC → c.data.mem b = c0.data.mem b) ∧
  ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ rR → i ≠ lenR →
    c.data.regs i = c0.data.regs i

private theorem wrPre_of_keep {w : Nat} {lenR : Fin numRegs} {acc : List Bool} {m : Nat}
    {c c' : RAMCfg numRegs} (h : WrPre w lenR acc m c)
    (h1 : c'.data.regs rONE = c.data.regs rONE) (h0 : c'.data.regs rZ = c.data.regs rZ)
    (hwr : c'.data.regs rWR = c.data.regs rWR) (hC : c'.data.regs rC = c.data.regs rC)
    (hL : c'.data.regs lenR = c.data.regs lenR) (hW : WordsAt c'.data.mem (c.data.regs rC) (packBits w acc)) :
    WrPre w lenR acc m c' :=
  ⟨h.wpos, h1.trans h.one, h0.trans h.zero, hwr.trans h.wr, hC ▸ hW, hL.trans h.len, hC ▸ h.fit⟩

theorem nsersList_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stkA : Nat} {t : Ty S} (h13 : 13 ≤ lenR.val)
    {A : NSerS w enc lenR stkA t []} (hA : NSerST A) (π : List Bool) :
    NSerST (nsersList h13 A π) := by
  intro ι spec _ _ M p o hb H R l acc hc
  let o1 := o + (navCode π).length; let oL := o1 + 6; let oP := oL + (A.len + 26 + 2)
  obtain ⟨hnav, hr1⟩ := blockAt_app hc rfl
  obtain ⟨hbPre, hr2⟩ := blockAt_app hr1 (by rfl : (nslPre stkA).length = 6)
  obtain ⟨hbLoop, hr3⟩ := blockAt_app hr2 (by simp [loopC, nslBody_length] : (loopC (.eq rN rZ) oL (nslBody A)).length = A.len + 26 + 2)
  obtain ⟨hbPostR, hbPostF⟩ := blockAt_app hr3 (by rfl : (nslPostR stkA).length = 3)
  obtain ⟨hbrL, hjL, hbBody⟩ := loopC_parts hbLoop; rw [nslBody_length] at hbrL hjL
  obtain ⟨hbB1, hrB1⟩ := blockAt_app hbBody (by rfl : (nslB1 stkA).length = 7)
  obtain ⟨hbTrue, hrB2⟩ := blockAt_app hrB1 (wrConst_length lenR true (oL + 1 + 7))
  obtain ⟨hbA, hbB2⟩ := blockAt_app hrB2 (A.code_length (oL + 1 + 19))
  have hneLD := lenR_ne h13 (by decide : rD.val < 13); have hneLN := lenR_ne h13 (by decide : rN.val < 13)
  have hneLT := lenR_ne h13 (by decide : rT.val < 13); have hneLR := lenR_ne h13 (by decide : rR.val < 13)
  have hBitsEq : encList A.bits l = (l.map fun a => true :: A.bits a).flatten ++ [false] :=
    (flatten_true_append_false A.bits l).symm
  have hAfterNav : ∃ gRest, DetBT (spec := spec) w M p o1 (6 + ((A.len + 26 + 2) + (3 + 12)))
      (fun c0 => NSerPreS w enc lenR (stkA + 3) hb H R (.list t) l π acc (encList A.bits l).length c0 ∧
        c0.data.regs rX = navFrom c0.data.mem R π) gRest (fun _ _ => True)
      (26 + (l.map fun a => A.time a + 32).sum)
      (fun c0 => c0.data.regs rC + wordsFor w (acc.length + (encList A.bits l).length)) := by
    refine detBT_point _ _ _ (fun c0 _ ⟨hc0, hX0⟩ => ?_)
    have hRepr0 : Repr w enc hb H c0.data.mem (.list t) l (c0.data.regs rX) := by rw [hX0]; exact hc0.repr
    simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr] at hRepr0
    obtain ⟨hx0, hbx, hxH, hlen0, hfn0, hcells⟩ := hRepr0
    have hHC0 := hc0.hpStkLeC; have hFitC0 : Fits w (c0.data.regs rC) := fits_mono hc0.wrPre.fit (by omega)
    have hFitH := hc0.fitsH; set B₀ := c0.data.regs rC + wordsFor w (acc.length + (encList A.bits l).length) with hB₀
    have hPreBT : DetBT (spec := spec) w M p o1 6 (fun c => c = c0) (execs (nslPre stkA))
        (fun _ c1 => nslInv' A l acc H R c0 l.length c1) 6 (fun _ => B₀) := by
      refine DetBT.len_eq ((detBT_straight (spec := spec) (w := w) (M := M) (p := p) (nslPre stkA) o1
        (Pre := fun c => c = c0) (B := fun _ => B₀) hbPre
        (fun c hc' => by
          subst c
          have hS3 : Fits w (stkA + 3) := fits_mono hFitC0 (by omega)
          have hSub : Fits w (c0.data.regs rC - (stkA + 3)) := fits_mono hFitC0 (by omega)
          have hXp1 : Fits w (c0.data.regs rX + 1) := fits_mono hFitH (by omega)
          dsimp only [nslPre, SafeAll, Safe, exec]
          exact ⟨hS3, by simp +decide [set_regs, RAMBinOp.eval, hSub],
            trivial, trivial, by simp +decide [set_regs, RAMBinOp.eval, hc0.wrPre.one, hXp1], trivial, trivial⟩)
        (fun c hc' => by
          subst c; simp +decide [nslPre, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, hc0.wrPre.one, hB₀]; omega)).mono
        (Q' := fun _ c1 => nslInv' A l acc H R c0 l.length c1) (fun _ h => h) (fun c _ hc' _ => ?_) (fun _ _ _ => le_rfl) le_rfl) rfl
      cases hc'.symm; set c1 := execs (nslPre stkA) c0 with hc1
      have hc1M : c1.data.mem = Function.update c0.data.mem (c0.data.regs rC - (stkA + 3)) R := by
        rw [hc1]; simp +decide [nslPre, exec, set_regs, RAMBinOp.eval, hc0.root]
      have hc1Keep : ∀ i, i ≠ rD → i ≠ rN → i ≠ rT → c1.data.regs i = c0.data.regs i := fun i h1 h2 h3 => by
        rw [hc1]; simp +decide [nslPre, exec, set_regs, h1, h2, h3]
      refine ⟨le_rfl, by rw [hc1]; simp +decide [nslPre, exec, set_regs, RAMBinOp.eval, Function.update_of_ne (by omega : c0.data.regs rX ≠ c0.data.regs rC - (stkA + 3)), hlen0],
        by simp [cellPtr, hc1]; simp +decide [nslPre, exec, set_regs, RAMBinOp.eval, hc0.wrPre.one, Function.update_of_ne (by omega : c0.data.regs rX + 1 ≠ c0.data.regs rC - (stkA + 3))],
        ?_, hc1Keep rC (by decide) (by decide) (by decide), by rw [hc1M, Function.update_self],
        fun b hb' => by rw [hc1M, Function.update_of_ne (by omega)],
        fun b hb' => by rw [hc1M, Function.update_of_ne (by omega)], fun i _ h2 _ h4 h5 _ _ _ => hc1Keep i h4 h5 h2⟩
      simp only [Nat.sub_self, List.take_zero, List.map_nil, List.flatten_nil, List.append_nil, List.drop_zero]
      exact wrPre_of_keep (hBitsEq ▸ hc0.wrPre) (hc1Keep rONE (by decide) (by decide) (by decide))
        (hc1Keep rZ (by decide) (by decide) (by decide)) (hc1Keep rWR (by decide) (by decide) (by decide))
        (hc1Keep rC (by decide) (by decide) (by decide)) (hc1Keep lenR hneLD hneLN hneLT)
        (by rw [hc1M]; exact wordsAt_update_below (by omega) hc0.wrPre.words)
    have hBodyK : ∀ k, ∃ gB, DetBT (spec := spec) w M p (oL + 1) (A.len + 26)
        (nslInv' A l acc H R c0 (k + 1)) gB (fun _ c' => nslInv' A l acc H R c0 k c') (nslTB' A.time l k) (fun _ => B₀) := by
      intro k
      by_cases hk : k + 1 ≤ l.length
      swap
      · exact ⟨id, (detBT_vac (spec := spec) (w := w) (M := M) (p := p) (oL + 1) _ _ id
          (fun _ c' => nslInv' A l acc H R c0 k c') (fun _ => B₀)).mono
          (fun _ h => hk h.1) (fun _ _ h _ => (hk h.1).elim) (fun _ _ h => (hk h.1).elim) le_rfl⟩
      have hjIdx : l.length - (k + 1) < l.length := by omega
      let j := l.length - (k + 1); have hj1 : l.length - k = j + 1 := by omega
      let elem := l[j]
      have hTB_eq : nslTB' A.time l k = A.time elem + 30 := by
        unfold nslTB'
        rw [show l.reverse[k]? = some elem by rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_reverse]; simp [elem, j, show j = l.length - 1 - k by omega]]; rfl
      set cur := cellPtr c0.data.mem (c0.data.mem (c0.data.regs rX + 1)) j with hcur
      obtain ⟨hbcur, hcurH, hreprElem⟩ := hcells j hjIdx; rw [← hcur] at hbcur hcurH hreprElem
      refine detBT_point _ _ _ (fun c _ ⟨_, rNc, rTc, wrPrec, rCc, ms0c, mHc, mLowc, regc⟩ => ?_)
      rw [← hcur] at rTc
      let prefJ := ((l.take j).map fun a => true :: A.bits a).flatten
      let remJ := ((l.drop j).map fun a => true :: A.bits a).flatten ++ [false]
      change WrPre w lenR (acc ++ prefJ) remJ.length c at wrPrec
      have hremJ_eq : remJ = true :: (A.bits elem ++ (((l.drop (j + 1)).map fun a => true :: A.bits a).flatten ++ [false])) := by
        simp only [remJ, flatten_drop_succ _ l j hjIdx, elem, List.cons_append, List.append_assoc]
      have hprefJ1 : ((l.take (j + 1)).map fun a => true :: A.bits a).flatten = prefJ ++ (true :: A.bits elem) := by
        simp only [prefJ, List.take_add_one, List.getElem?_eq_getElem (show j < l.length from hjIdx),
          Option.toList, List.map_append, List.flatten_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, elem]
      have hTotLen : prefJ.length + 1 + (A.bits elem).length ≤ (encList A.bits l).length := by
        have hfl := congrArg List.length (show (l.map fun a => true :: A.bits a).flatten =
          prefJ ++ ((l.drop j).map fun a => true :: A.bits a).flatten by conv_lhs => rw [← List.take_append_drop j l]; rw [List.map_append, List.flatten_append])
        have hdropL := congrArg List.length (flatten_drop_succ (fun a => true :: A.bits a) l j hjIdx)
        rw [hBitsEq]; simp only [List.length_append, List.length_cons, elem] at hdropL hfl ⊢; omega
      have c1Val := wrPrec.one
      have hB1BT : DetBT (spec := spec) w M p (oL + 1) 7 (fun d => d = c) (execs (nslB1 stkA)) (fun _ _ => True) 7 (fun _ => B₀) :=
        DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p) (nslB1 stkA) (oL + 1)
          (Pre := fun d => d = c) (B := fun _ => B₀) hbB1
          (fun d hd => by
            subst d
            have hS2 : Fits w (stkA + 2) := fits_mono hFitC0 (by omega)
            have hs1F : Fits w (c0.data.regs rC - (stkA + 2)) := fits_mono hFitC0 (by omega)
            have hs2F : Fits w (c0.data.regs rC - (stkA + 2) + 1) := fits_mono hFitC0 (by omega)
            have hkF : Fits w k := fits_mono hfn0 (by omega)
            dsimp only [nslB1, SafeAll, Safe, exec]
            exact ⟨hS2, by simp +decide [set_regs, RAMBinOp.eval, rCc, hs1F],
              trivial, by simp +decide [set_regs, RAMBinOp.eval, rCc, c1Val, hs2F],
              by simp +decide [set_regs, RAMBinOp.eval, rNc, c1Val, hkF], trivial, trivial, trivial⟩)
          (fun d hd => by subst d; simp +decide [nslB1, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, rCc, rTc, c1Val, hB₀]; omega)) rfl
      set c1 := execs (nslB1 stkA) c with hc1
      let s0 := c0.data.regs rC - (stkA + 3); let s1 := c0.data.regs rC - (stkA + 2); let s2 := c0.data.regs rC - (stkA + 2) + 1
      have hsOrder : H ≤ s0 ∧ s0 < s1 ∧ s1 < s2 ∧ s2 < c0.data.regs rC := by dsimp only [s0, s1, s2]; omega
      have hc1M : c1.data.mem = Function.update (Function.update c.data.mem s1 cur) s2 k := by
        rw [hc1]; simp +decide [nslB1, exec, set_regs, RAMBinOp.eval, rCc, rTc, rNc, c1Val, s1, s2]
      have hc1R : c1.data.regs rR = c0.data.mem cur := by
        rw [hc1]; simp +decide [nslB1, exec, set_regs, RAMBinOp.eval, rCc, rTc, rNc, c1Val,
          Function.update_of_ne (by omega : cur ≠ c0.data.regs rC - (stkA + 2) + 1),
          Function.update_of_ne (by omega : cur ≠ c0.data.regs rC - (stkA + 2)), mHc cur (by omega)]
      have hc1Keep : ∀ i, i ≠ rD → i ≠ rN → i ≠ rR → c1.data.regs i = c.data.regs i := fun i a b d => by
        rw [hc1]; simp +decide [nslB1, exec, set_regs, a, b, d]
      have hc1C : c1.data.regs rC = c0.data.regs rC := (hc1Keep rC (by decide) (by decide) (by decide)).trans rCc
      have hWrC1 : WrPre w lenR (acc ++ prefJ) remJ.length c1 :=
        wrPre_of_keep wrPrec (hc1Keep rONE (by decide) (by decide) (by decide)) (hc1Keep rZ (by decide) (by decide) (by decide))
          (hc1Keep rWR (by decide) (by decide) (by decide)) (hc1Keep rC (by decide) (by decide) (by decide)) (hc1Keep lenR hneLD hneLN hneLR)
          (by rw [rCc, hc1M]; exact wordsAt_update_below hsOrder.2.2.2 (wordsAt_update_below (by omega) (rCc ▸ wrPrec.words)))
      obtain ⟨gTrue, hTrue0⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) lenR true (acc ++ prefJ) (oL + 1 + 7) h13 hbTrue
      have hTrueBT : DetBT (spec := spec) w M p (oL + 1 + 7) 12 (fun d => d = c1) gTrue (WrPostS w lenR 0 (acc ++ prefJ) [true]) 16 (fun _ => B₀) :=
        (DetBT.len_eq (DetBT.of_detB_blockTouched hTrue0 (wrConst_blockTouched lenR h13 true (acc ++ prefJ) (oL + 1 + 7) hbTrue)) (wrConst_length _ _ _)).mono
          (Pre' := fun d => d = c1) (Q' := WrPostS w lenR 0 (acc ++ prefJ) [true]) (B' := fun _ => B₀)
          (fun d hd => hd ▸ wrPre_mono hWrC1 (by rw [hremJ_eq]; simp)) (fun _ _ _ hq => wrPostS_of_wrPost (stk := 0) hq)
          (fun d _ hd => by subst d; rw [hc1C, hB₀]; exact Nat.add_le_add_left (wordsFor_mono (by simp [List.length_append]; omega)) _) le_rfl
      obtain ⟨gA, hA0⟩ := hA.detBT (spec := spec) M p (oL + 1 + 19) hb H (c0.data.mem cur) elem ((acc ++ prefJ) ++ [true]) hbA
      have hStep123 := detBT_seq (DetBT.len_eq (detBT_seq hB1BT hTrueBT (fun d _ hd _ => by subst hd; rfl) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (rfl : 7 + 12 = 19)) hA0
        (fun d _ hd ⟨_, hqT⟩ => by
          subst hd
          have hag1 : AgreeOn hb H c0.data.mem c1.data.mem := fun b _ hb' => by
            rw [hc1M, Function.update_of_ne (by omega), Function.update_of_ne (by omega), mHc b hb']
          exact nserPreS_after_postS h13 (Nat.zero_le stkA) le_rfl (wrPre_mono hWrC1 (by rw [hremJ_eq]; simp [List.length_append]; omega))
            hc1R (by rw [hc1C]; omega) trivial (by simpa [navFrom] using Repr_stable (w := w) (enc := enc) hag1 t elem _ hreprElem) hqT)
        (fun _ _ _ => le_rfl)
        (fun d _ hd ⟨_, hqT⟩ => by subst hd; rw [wrPostS_rC h13 hqT, hc1C, hB₀]; exact Nat.add_le_add_left (wordsFor_mono (by simp [List.length_append]; omega)) _)
      rw [show oL + 1 + 7 + 12 + A.len = oL + 1 + (19 + A.len) by omega] at hbB2
      let PreB2 : RAMCfg numRegs → Prop := fun d => d.data.regs rONE = 1 ∧ d.data.regs rC = c0.data.regs rC ∧ d.data.mem s1 = cur
      have hB2BT : DetBT (spec := spec) w M p (oL + 1 + (19 + A.len)) 7 PreB2 (execs (nslB2 stkA)) (fun _ _ => True) 7 (fun _ => B₀) :=
        DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p) (nslB2 stkA) _ (Pre := PreB2) (B := fun _ => B₀) hbB2
          (fun d ⟨h1d, hCd, hm1d⟩ => by
            have hS2 : Fits w (stkA + 2) := fits_mono hFitC0 (by omega)
            have hs1F : Fits w (c0.data.regs rC - (stkA + 2)) := fits_mono hFitC0 (by omega)
            have hs2F : Fits w (c0.data.regs rC - (stkA + 2) + 1) := fits_mono hFitC0 (by omega)
            have hcur1F : Fits w (cur + 1) := fits_mono hFitH (by omega)
            dsimp only [nslB2, SafeAll, Safe, exec]
            exact ⟨hS2, by simp +decide [set_regs, RAMBinOp.eval, hCd, hs1F],
              trivial, by simp +decide [set_regs, RAMBinOp.eval, hCd, h1d, hs2F], trivial,
              by simp +decide [set_regs, RAMBinOp.eval, hCd, h1d, s1, hm1d, hcur1F], trivial, trivial⟩)
          (fun d ⟨h1d, hCd, hm1d⟩ => by simp +decide [nslB2, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, hCd, h1d, s1, hm1d, hB₀]; omega)) rfl
      have hAllB := DetBT.len_eq (detBT_seq hStep123 hB2BT
        (fun d _ hd ⟨⟨_, hqT⟩, hqA⟩ => by
          subst hd; have hComb := wrPostS_trans h13 (Nat.zero_le stkA) le_rfl hqT hqA
          exact ⟨(wrPostS_rONE h13 hComb).trans ((hc1Keep rONE (by decide) (by decide) (by decide)).trans c1Val),
            (wrPostS_rC h13 hComb).trans hc1C, by rw [hComb.2.2.1 s1 (by rw [hc1C]; omega), hc1M, Function.update_of_ne (by omega : s1 ≠ s2), Function.update_self]⟩)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by omega : 19 + A.len + 7 = A.len + 26)
      refine ⟨_, hAllB.mono (fun _ h => h) (fun d _ hd ⟨⟨⟨_, hqT⟩, hqA⟩, _⟩ _ => ?_) (fun _ _ _ => le_rfl) (by rw [hTB_eq]; omega)⟩
      cases hd.symm
      have hComb : WrPostS w lenR stkA (acc ++ prefJ) (true :: A.bits elem) c1 (gA (gTrue c1)) :=
        wrPostS_trans h13 (Nat.zero_le stkA) le_rfl hqT hqA
      set c2 := gA (gTrue c1) with hc2; set c3 := execs (nslB2 stkA) c2 with hc3
      have hc2C : c2.data.regs rC = c0.data.regs rC := (wrPostS_rC h13 hComb).trans hc1C
      have hc21 : c2.data.regs rONE = 1 := (wrPostS_rONE h13 hComb).trans ((hc1Keep rONE (by decide) (by decide) (by decide)).trans c1Val)
      have hm2s1 : c2.data.mem s1 = cur := by rw [hComb.2.2.1 s1 (by rw [hc1C]; omega), hc1M, Function.update_of_ne (by omega : s1 ≠ s2), Function.update_self]
      have hm2s2 : c2.data.mem s2 = k := by rw [hComb.2.2.1 s2 (by rw [hc1C]; omega), hc1M, Function.update_self]
      have hm2cur1 : c2.data.mem (cur + 1) = c0.data.mem (cur + 1) := by
        rw [hComb.2.2.1 (cur + 1) (by rw [hc1C]; omega), hc1M, Function.update_of_ne (by omega), Function.update_of_ne (by omega), mHc (cur + 1) (by omega)]
      have hc3M : c3.data.mem = c2.data.mem := by rw [hc3]; simp +decide [nslB2, exec, set_regs]
      have hc3Keep : ∀ i, i ≠ rD → i ≠ rT → i ≠ rN → c3.data.regs i = c2.data.regs i := fun i a b d => by
        rw [hc3]; simp +decide [nslB2, exec, set_regs, a, b, d]
      have hWr2 : WrPre w lenR ((acc ++ prefJ) ++ (true :: A.bits elem))
          (((l.drop (j + 1)).map fun a => true :: A.bits a).flatten ++ [false]).length c2 :=
        Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.wrPre_after_postS h13
          (by rw [hremJ_eq] at hWrC1; exact wrPre_mono hWrC1 (by simp [List.length_append]; omega)) hComb
      refine ⟨by omega, by rw [hc3]; simp +decide [nslB2, exec, set_regs, RAMBinOp.eval, hc2C, hc21, s2, hm2s2],
        by rw [hj1, cellPtr_succ, ← hcur, hc3]; simp +decide [nslB2, exec, set_regs, RAMBinOp.eval, hc2C, hc21, s1, hm2s1, hm2cur1],
        ?_, (hc3Keep rC (by decide) (by decide) (by decide)).trans hc2C,
        by rw [hc3M, hComb.2.2.1 s0 (by rw [hc1C]; omega), hc1M, Function.update_of_ne (by omega), Function.update_of_ne (by omega), ms0c],
        fun b hb' => by rw [hc3M, hComb.2.2.1 b (by rw [hc1C]; omega), hc1M, Function.update_of_ne (by omega), Function.update_of_ne (by omega), mHc b hb'],
        fun b hb' => by rw [hc3M, hComb.2.2.1 b (by rw [hc1C]; omega), hc1M, Function.update_of_ne (by omega), Function.update_of_ne (by omega), mLowc b hb'],
        fun i i1 i2 i3 i4 i5 i6 i7 i8 => by rw [hc3Keep i i4 i2 i5, hComb.2.2.2 i i1 i2 i3 i4 i5 i6 i8, hc1Keep i i4 i5 i7, regc i i1 i2 i3 i4 i5 i6 i7 i8]⟩
      simp only [hj1, hprefJ1, ← List.append_assoc] at hWr2 ⊢
      exact wrPre_of_keep hWr2 (hc3Keep rONE (by decide) (by decide) (by decide)) (hc3Keep rZ (by decide) (by decide) (by decide))
        (hc3Keep rWR (by decide) (by decide) (by decide)) (hc3Keep rC (by decide) (by decide) (by decide))
        (hc3Keep lenR hneLD hneLT hneLN) (by rw [hc3M]; exact hWr2.words)
    obtain ⟨gLoop, hLoopBT⟩ := detBT_loopK (spec := spec) (w := w) (M := M) (p := p) (o := oL) (lb := A.len + 26)
      (nslTB' A.time l) (.eq rN rZ) (nslInv' A l acc H R c0) (fun c => c.data.regs rN) B₀ hbrL hjL
      (fun _ _ pc' h => ⟨h.1, h.2.1, h.2.2.1, wrPre_goto pc' h.2.2.2.1, h.2.2.2.2⟩)
      (fun _ _ h => by simp [condHolds, h.2.1, h.2.2.2.1.zero])
      (fun _ _ _ h => by simp [condHolds, h.2.1, h.2.2.2.1.zero]) (fun _ _ h => h.2.1) hBodyK l.length
    have hPostRBT : DetBT (spec := spec) w M p oP 3 (nslInv' A l acc H R c0 0) (execs (nslPostR stkA)) (fun _ _ => True) 3 (fun _ => B₀) :=
      DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p) (nslPostR stkA) oP
        (Pre := nslInv' A l acc H R c0 0) (B := fun _ => B₀) hbPostR
        (fun d hd => by
          have hS3 : Fits w (stkA + 3) := fits_mono hFitC0 (by omega)
          have hs0F : Fits w (c0.data.regs rC - (stkA + 3)) := fits_mono hFitC0 (by omega)
          dsimp only [nslPostR, SafeAll, Safe, exec]
          exact ⟨hS3, by simp +decide [set_regs, RAMBinOp.eval, hd.2.2.2.2.1, hs0F], trivial, trivial⟩)
        (fun d hd => by simp +decide [nslPostR, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, hd.2.2.2.2.1, hB₀]; omega)) rfl
    obtain ⟨gFalse, hFalse0⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) lenR false (acc ++ (l.map fun a => true :: A.bits a).flatten) (oP + 3) h13 hbPostF
    have hFalseBT := DetBT.len_eq (DetBT.of_detB_blockTouched hFalse0 (wrConst_blockTouched lenR h13 false _ (oP + 3) hbPostF)) (wrConst_length _ _ _)
    rw [show oP + 3 = o1 + (6 + (A.len + 26 + 2)) + 3 by dsimp only [oP, oL]; omega] at hFalseBT
    rw [show oP = o1 + (6 + (A.len + 26 + 2)) by dsimp only [oP, oL]; omega] at hPostRBT
    have hFull := DetBT.len_eq (detBT_seq (detBT_seq (detBT_seq hPreBT hLoopBT (fun _ _ _ h => h) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
      hPostRBT (fun _ _ _ ⟨_, h⟩ => h) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) hFalseBT
      (fun c _ hc' ⟨⟨_, hinv0⟩, _⟩ => by
        cases hc'.symm; obtain ⟨_, _, _, wr0, _⟩ := hinv0
        simp only [Nat.sub_zero, List.take_length, List.drop_length, List.map_nil, List.flatten_nil, List.nil_append, List.length_singleton] at wr0
        exact wrPre_of_keep wr0 (by simp [nslPostR, exec]) (by simp [nslPostR, exec]) (by simp [nslPostR, exec])
          (by simp [nslPostR, exec]) (by simp [nslPostR, exec, hneLD, hneLR]) (by simpa [nslPostR, exec] using wr0.words))
      (fun _ _ _ => le_rfl)
      (fun c _ hc' ⟨⟨_, hinv0⟩, _⟩ => by
        cases hc'.symm
        have hdLC : (execs (nslPostR stkA) (gLoop (execs (nslPre stkA) c0))).data.regs rC = c0.data.regs rC := by
          simpa [nslPostR, exec] using hinv0.2.2.2.2.1
        rw [hdLC, hB₀, hBitsEq]; exact Nat.add_le_add_left (wordsFor_mono (by simp [List.length_append])) _))
      (by omega : (6 + (A.len + 26 + 2)) + 3 + 12 = 6 + ((A.len + 26 + 2) + (3 + 12)))
    exact ⟨_, hFull.mono (fun _ h => h) (fun _ _ _ _ _ => trivial) (fun _ _ _ => le_rfl) (by rw [loopT_nslTB']; omega)⟩
  obtain ⟨_, hRest⟩ := hAfterNav
  exact blockTouched_after_navSerS h13 hnav hRest.toBlockExitsTouched

theorem noTblSer_t {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (ht : t.NoTbl) (π : List Bool),
      NSerST (noTblSer (w := w) h13 t ht π)
  | .base b, _, π => nserS_ofNSerI_t (nserBase_t h13 b π)
  | .unit, _, π => nserS_ofNSerI_t (nserUnit_t π)
  | .bool, _, π => nserS_ofNSerI_t (nserBool_t h13 π)
  | .nat, _, π => nserS_ofNSerI_t (nserNat_t h13 π)
  | .opt t, h, π => nsersOpt_t h13 (noTblSer_t h13 t h (π ++ [false]))
  | .prod t u, h, π => nsersProd_t h13 (noTblSer_t h13 t h.1 (π ++ [false])) (noTblSer_t h13 u h.2 (π ++ [true]))
  | .sum t u, h, π => nsersSum_t h13 (noTblSer_t h13 t h.1 (π ++ [true])) (noTblSer_t h13 u h.2 (π ++ [true]))
  | .list t, h, π => nsersList_t h13 (noTblSer_t h13 t h []) π
  | .tbl _, h, _ => h.elim

theorem nsersConst_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} (stk : Nat) (h13 : 13 ≤ lenR.val) (t : Ty S) (bs : List Bool)
    (π : List Bool) :
    NSerST (nsersConst (w := w) (enc := enc) stk h13 t bs π) :=
  nsersRaiseStk_t (Nat.zero_le stk) (nserS_ofNSerI_t (nserConst_t h13 t bs π))

theorem nsersBranch_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stk : Nat} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerS w enc lenR stk t (π ++ [true])} {B : NSerS w enc lenR stk u (π ++ [true])}
    (hA : NSerST A) (hB : NSerST B) :
    NSerST (nsersBranch h13 A B) := by
  intro ι spec _ _ M p o hb H R v acc hc
  cases v with
  | inl a =>
    exact blockTouched_navLoadIte (spec := spec) h13 false B.code A.code B.code_length A.code_length hc
      (fun _ hc' => ⟨hc'.navIn, hc'.repr.2.2.1, hc'.repr.2.2.2.1⟩)
      (fun oA _ hT =>
        let ⟨g, h2⟩ := hA.detBT (spec := spec) M p oA hb H R a acc hT
        ⟨g, _, _, h2.mono (fun _ hc' => by
          obtain ⟨_, _, hxH, _, hr⟩ := hc'.repr
          exact ⟨hc'.wrPre, hc'.root, hc'.hpStkLeC, navIn_append _ _ _ _ true hc'.navIn (by simp; omega), by rw [navFrom_append]; simpa using hr⟩)
          (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) le_rfl⟩)
  | inr b =>
    exact blockTouched_navLoadIte (spec := spec) h13 true B.code A.code B.code_length A.code_length hc
      (fun _ hc' => ⟨hc'.navIn, hc'.repr.2.2.1, hc'.repr.2.2.2.1⟩)
      (fun oA _ hE =>
        let ⟨g, h2⟩ := hB.detBT (spec := spec) M p oA hb H R b acc hE
        ⟨g, _, _, h2.mono (fun _ hc' => by
          obtain ⟨_, _, hxH, _, hr⟩ := hc'.repr
          exact ⟨hc'.wrPre, hc'.root, hc'.hpStkLeC, navIn_append _ _ _ _ true hc'.navIn (by simp; omega), by rw [navFrom_append]; simpa using hr⟩)
          (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) le_rfl⟩)

@[expose] def NSerSPT {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stk : Nat} {T : Ty S} {π : List Bool} {P : T.denote → Prop}
    (A : NSerSP w enc lenR stk T π P) : Prop :=
  ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : Nat) (v : T.denote) (hv : P v) (acc : List Bool),
    BlockAt p o (A.code o) →
    BlockTouched (spec := spec) w M p o A.len
      (NSerPreS w enc lenR stk hb H R T v π acc (A.bits v hv).length)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits v hv).length))

theorem NSerSPT.detBT {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stk : Nat} {T : Ty S} {π : List Bool} {P : T.denote → Prop}
    {A : NSerSP w enc lenR stk T π P} (hT : NSerSPT A)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : Nat) (v : T.denote) (hv : P v) (acc : List Bool) (hc : BlockAt p o (A.code o)) :
    ∃ g, DetBT (spec := spec) w M p o A.len
      (NSerPreS w enc lenR stk hb H R T v π acc (A.bits v hv).length) g
      (WrPostS w lenR stk acc (A.bits v hv)) (A.time v hv)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits v hv).length)) := by
  obtain ⟨g, hg⟩ := A.ok (spec := spec) M p o hb H R v hv acc hc
  exact ⟨g, DetBT.of_detB_blockTouched hg (hT M p o hb H R v hv acc hc)⟩

theorem NSerSP.toNSerS_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stk : Nat} {T : Ty S} {π : List Bool}
    {A : NSerSP w enc lenR stk T π (fun _ => True)} (hA : NSerSPT A) :
    NSerST A.toNSerS := fun M p o hb H R v acc hc => hA M p o hb H R v trivial acc hc

theorem nsersSub_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stk : Nat} {T subT : Ty S} {π : List Bool} {P : T.denote → Prop}
    (F : SubNav w enc T π P subT) {A : NSerS w enc lenR stk subT F.πs} (hA : NSerST A) :
    NSerSPT (nsersSub F A) := fun M p o hb H R v hv acc hc =>
  (hA M p o hb H R (F.proj v hv) acc hc).mono (fun c _ hc' =>
    let ⟨hn', hr'⟩ := F.valid hb H c.data.mem R v hv hc'.navIn hc'.repr
    ⟨hc'.wrPre, hc'.root, hc'.hpStkLeC, hn', hr'⟩) (fun _ _ _ => le_rfl)

theorem nsersCaseSub_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stk : Nat} {T A B : Ty S} {π : List Bool} {P : T.denote → Prop}
    (h13 : 13 ≤ lenR.val) (F : SubNav w enc T π P (.sum A B))
    {onInl : NSerSP w enc lenR stk T π (fun v => DepAnd (P v) (fun hv => IsInl (F.proj v hv)))}
    {onInr : NSerSP w enc lenR stk T π (fun v => DepAnd (P v) (fun hv => IsInr (F.proj v hv)))}
    (hL_ok : NSerSPT onInl) (hR_ok : NSerSPT onInr) :
    NSerSPT (nsersCaseSub h13 F onInl onInr) := by
  intro ι spec _ _ M p o hb H R v hv acc hc
  cases hfv : F.proj v hv with
  | inl a =>
    have hvL : DepAnd (P v) (fun hv' => IsInl (F.proj v hv')) := ⟨hv, hfv ▸ trivial⟩
    have hout : (nsersCaseSub h13 F onInl onInr).bits v hv = onInl.bits v hvL := sumDispatch_inl hfv _ _
    exact blockTouched_navLoadIte (spec := spec) h13 false onInr.code onInl.code onInr.code_length onInl.code_length hc
      (fun c hc' => by
        obtain ⟨hn', hr'⟩ := F.valid hb H c.data.mem R v hv hc'.navIn hc'.repr; rw [hfv] at hr'
        exact ⟨hn', hr'.2.2.1, hr'.2.2.2.1⟩)
      (fun oA _ hT =>
        let ⟨g, h2⟩ := hL_ok.detBT (spec := spec) M p oA hb H R v hvL acc hT
        ⟨g, _, _, h2.mono (fun _ hc' => hout ▸ hc') (fun _ _ _ hq => hout.symm ▸ hq) (fun _ _ _ => by rw [hout]) le_rfl⟩)
  | inr b =>
    have hvR : DepAnd (P v) (fun hv' => IsInr (F.proj v hv')) := ⟨hv, hfv ▸ trivial⟩
    have hout : (nsersCaseSub h13 F onInl onInr).bits v hv = onInr.bits v hvR := sumDispatch_inr hfv _ _
    exact blockTouched_navLoadIte (spec := spec) h13 true onInr.code onInl.code onInr.code_length onInl.code_length hc
      (fun c hc' => by
        obtain ⟨hn', hr'⟩ := F.valid hb H c.data.mem R v hv hc'.navIn hc'.repr; rw [hfv] at hr'
        exact ⟨hn', hr'.2.2.1, hr'.2.2.2.1⟩)
      (fun oA _ hE =>
        let ⟨g, h2⟩ := hR_ok.detBT (spec := spec) M p oA hb H R v hvR acc hE
        ⟨g, _, _, h2.mono (fun _ hc' => hout ▸ hc') (fun _ _ _ hq => hout.symm ▸ hq) (fun _ _ _ => by rw [hout]) le_rfl⟩)

/-! ### 1.2 Closed `NSerIT` & `NSerST` instances for `CompGameDesSer` serializers -/

theorem unitSerA_t {ℓ : Nat} {Pt : Type} [BitCodec Pt] (w : Nat) (π : List Bool := []) :
    NSerIT (unitSerA (ℓ := ℓ) (Pt := Pt) w π) := pqFlatSer_t regLen_ge13 .unit trivial π

theorem boolSerA_t {ℓ : Nat} {Pt : Type} [BitCodec Pt] (w : Nat) (π : List Bool := []) :
    NSerIT (boolSerA (ℓ := ℓ) (Pt := Pt) w π) := pqFlatSer_t regLen_ge13 .bool trivial π

theorem prefixCtxSerA_t {ℓ : Nat} {Pt : Type} [BitCodec Pt] (w : Nat) (π : List Bool := []) :
    NSerIT (prefixCtxSerA (ℓ := ℓ) (Pt := Pt) w π) :=
  pqFlatSer_t regLen_ge13 (prefixCtxT (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial, trivial⟩ π

theorem idxFlatArmS_t {ℓ : Nat} {Pt : Type} [BitCodec Pt] (w idx : Nat)
    (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t) {π : List Bool} :
    NSerST (idxFlatArmS (ℓ := ℓ) (Pt := Pt) w idx t ht (π := π)) :=
  nsersRaiseStk_t (Nat.zero_le 3) (nserS_ofNSerI_t (nserPrefixed_t regLen_ge13 (BitCodec.encode idx) (pqFlatSer_t regLen_ge13 t ht π)))

theorem dhSecretsArmS_t {ℓ : Nat} {Pt : Type} [BitCodec Pt] (w : Nat) {π : List Bool} :
    NSerST (dhSecretsArmS (ℓ := ℓ) (Pt := Pt) w (π := π)) :=
  nsersPrefixed_t regLen_ge13 (BitCodec.encode (9 : Nat))
    (noTblSer_t (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (dhSecretsT (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial, trivial, trivial⟩ π)

theorem keyIndRSerFull_t {ℓ : Nat} {Pt : Type} [BitCodec Pt] (w : Nat) (π : List Bool := []) :
    NSerST (keyIndRSerFull (ℓ := ℓ) (Pt := Pt) w π) := by
  unfold keyIndRSerFull
  repeat (refine nsersBranch_t regLen_ge13 ?_ ?_; · first | exact idxFlatArmS_t _ _ _ _ | exact dhSecretsArmS_t _)
  exact idxFlatArmS_t _ _ _ _

theorem bhRespPairSer_t (S : Setup) (ℓ w : Nat) (Pt : Type) [BitCodec Pt] (π : List Bool := []) :
    NSerST (bhRespPairSer S ℓ w Pt π) := by
  unfold bhRespPairSer
  refine NSerSP.toNSerS_t (nsersCaseSub_t regLen_ge13 _ ?_ ?_)
  · refine nsersCaseSub_t regLen_ge13 _ ?_ ?_
    · refine nsersCaseSub_t regLen_ge13 _ ?_ (nsersSub_t _ (nsersConst_t 3 regLen_ge13 _ _ _))
      exact nsersCaseSub_t regLen_ge13 _ (nsersSub_t _ (keyIndRSerFull_t w _)) (nsersSub_t _ (nsersConst_t 3 regLen_ge13 _ _ _))
    · refine nsersCaseSub_t regLen_ge13 _ ?_ (nsersSub_t _ (nsersConst_t 3 regLen_ge13 _ _ _))
      exact nsersCaseSub_t regLen_ge13 _ (nsersSub_t _ (nsersConst_t 3 regLen_ge13 _ _ _))
        (nsersSub_t _ (nsersRaiseStk_t _ (noTblSer_t (S := atomicSig ℓ Pt) regLen_ge13 (.opt .nat) trivial _)))
  · refine nsersCaseSub_t regLen_ge13 _ (nsersSub_t _ (nsersConst_t 3 regLen_ge13 _ _ _)) ?_
    refine nsersCaseSub_t regLen_ge13 _ (nsersSub_t _ (nsersRaiseStk_t _ (noTblSer_t (S := atomicSig ℓ Pt) regLen_ge13 (.opt (B 32)) trivial _))) ?_
    refine nsersCaseSub_t regLen_ge13 _ (nsersSub_t _ (nsersRaiseStk_t _ (noTblSer_t (S := atomicSig ℓ Pt) regLen_ge13 (.opt (B 32)) trivial _))) ?_
    refine nsersCaseSub_t regLen_ge13 _ (nsersSub_t _ (nsersRaiseStk_t _ (noTblSer_t (S := atomicSig ℓ Pt) regLen_ge13 (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ⟨trivial, trivial, trivial, trivial⟩ _))) ?_
    exact nsersCaseSub_t regLen_ge13 _ (nsersSub_t _ (nsersRaiseStk_t _ (noTblSer_t (S := atomicSig ℓ Pt) regLen_ge13 (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ⟨trivial, trivial, trivial, trivial⟩ _)))
      (nsersSub_t _ (nsersRaiseStk_t _ (noTblSer_t (S := atomicSig ℓ Pt) regLen_ge13 (.opt GhostStT) trivial _)))

theorem bhRespDirectSer_t (ℓ w : Nat) (Pt : Type) [BitCodec Pt] (π : List Bool := []) :
    NSerST (bhRespDirectSer ℓ w Pt π) :=
  nsersBranch_t regLen_ge13
    (nsersBranch_t regLen_ge13 (keyIndRSerFull_t w _)
      (nsersRaiseStk_t _ (noTblSer_t (S := atomicSig ℓ Pt) regLen_ge13 (.opt .nat) trivial _)))
    (nsersConst_t 3 regLen_ge13 _ [false] _)

theorem sndPrefixCtxSer_t (S : Setup) (ℓ w : Nat) (Pt : Type) [BitCodec Pt] (π : List Bool) :
    NSerST (sndPrefixCtxSer S ℓ w Pt π) :=
  NSerSP.toNSerS_t (nsersSub_t _ (nsersRaiseStk_t (Nat.zero_le 3) (nserS_ofNSerI_t (prefixCtxSerA_t w (π ++ [true])))))

theorem compPreSumSer_t (S : Setup) (ℓ w : Nat) (Pt : Type) [BitCodec Pt] :
    NSerST (compPreSumSer S ℓ w Pt) :=
  nsersBranch_t regLen_ge13
    (nsersPrefixed_t regLen_ge13 [false] (bhRespPairSer_t S ℓ w Pt [true]))
    (nsersPrefixed_t regLen_ge13 [true] (sndPrefixCtxSer_t S ℓ w Pt [true]))

/-! ### 1.3 `natSerHaltST_spec` -/

private theorem nwSer_serFS_bt {S : Sig} {w : Nat} (hw : 0 < w)
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    {stk : Nat} {t : Ty S} (S0 : NSerS w enc lenR stk t []) (hS0 : NSerST S0)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H : Nat) (src : Fin numRegs) (v : t.denote) (hc : BlockAt p o (nwSerCodeS S0 src o)) :
    BlockTouched (spec := spec) w M p o (5 + S0.len + 5)
      (SerFSPre w enc stk hb H src (5 + S0.time v + 5) t v)
      (fun c => c.data.regs regC + (5 + S0.time v + 5)) := by
  obtain ⟨hbP, hrest⟩ := blockAt_app hc (nwSerPre_length w src lenR)
  obtain ⟨hbS, hbE⟩ := blockAt_app hrest (S0.code_length (o + 5))
  rw [show o + 5 + S0.len = o + (5 + S0.len) by omega] at hbE
  obtain ⟨_, hP'⟩ := (detBT_point (spec := spec) (w := w) (M := M) (p := p) (o := o)
    (len := 5 + S0.len + 5) (Pre := SerFSPre w enc stk hb H src (5 + S0.time v + 5) t v)
    (Q := fun _ _ => True) (t := 5 + S0.time v + 5) (B := fun c => c.data.regs regC + (5 + S0.time v + 5))
    (fun c0 _ hpre => by
      set B₀ := c0.data.regs regC + (5 + S0.time v + 5) with hB₀
      have hD1 := detBT_straight (spec := spec) (w := w) (M := M) (p := p) (nwSerPre w src lenR) o
        (Pre := fun c => c = c0) (B := fun _ => B₀) hbP (fun _ _ => nwSerPre_safe hw src lenR _)
        (fun _ _ => by simp [nwSerPre, InstrsTouchedBelow, InstrTouchedBelow])
      set d0 := execs (nwSerPre w src lenR) c0
      obtain ⟨m1, rR1, rONE1, rZ1, rWR1, rL1, ro1⟩ := nwSerPre_facts w src lenR h13 c0
      have rC1 : d0.data.regs rC = c0.data.regs regC :=
        ro1 rC (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
      have hbt := S0.bits_le_time v; have hwf := wordsFor_le_self hw (S0.bits v).length
      obtain ⟨gM, hM0⟩ := hS0.detBT (spec := spec) M p (o + 5) hb H (d0.data.regs rR) v [] hbS
      have hW0 : WordsAt d0.data.mem (d0.data.regs rC) (packBits w []) := fun _ hk => by
        have hk' : _ < wordsFor w 0 := packBits_length hw [] ▸ hk
        simp [wordsFor, show w ≠ 0 by omega, Nat.div_eq_of_lt (show w - 1 < w by omega)] at hk'
      have hM := hM0.mono (Pre' := fun c => c = d0) (B' := fun _ => B₀)
        (fun c ec => by
          subst c
          exact ⟨⟨hw, rONE1, rZ1, rWR1, hW0, rL1, by rw [rC1]; exact fits_mono hpre.2.2 (by simp; omega)⟩,
            rfl, by rw [rC1]; exact hpre.2.1, trivial, by rw [m1, rR1]; exact hpre.1⟩)
        (fun _ _ _ hq => hq) (fun c _ ec => by subst c; rw [rC1, List.length_nil, Nat.zero_add]; simp only [hB₀]; omega) le_rfl
      have hE := detBT_straight (spec := spec) (w := w) (M := M) (p := p) (nwSerPost lenR) _
        (Pre := fun e => e.data.regs rWR = w ∧ Fits w (e.data.regs rC + e.data.regs lenR)) (B := fun _ => B₀) hbE
        (fun e ⟨hwr, hfit⟩ => nwSerPost_safe hw lenR h13 e hwr hfit) (fun _ _ => by simp [nwSerPost, InstrsTouchedBelow, InstrTouchedBelow])
      have h123 := detBT_seq (detBT_seq hD1 hM (fun _ _ ec _ => by rw [ec]) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) hE
        (fun c _ ec ⟨_, hq1⟩ => by
          subst c
          exact ⟨(hq1.2.2.2 rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm).trans rWR1,
            by rw [wrPostS_rC h13 hq1, rC1, hq1.1]; exact fits_mono hpre.2.2 (by simp; omega)⟩)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      exact ⟨_, DetBT.len_eq (h123.mono (fun _ e => e) (fun _ _ _ _ _ => trivial) (fun _ _ _ => le_rfl)
        (by simp [nwSerPre, nwSerPost])) (by simp [nwSerPre, nwSerPost])⟩))
  exact hP'.toBlockTouched

theorem natSerHaltST_spec {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {stk : Nat} {St : Ty S} (S0 : NSerS w enc regLen stk St []) (hS0 : NSerST S0)
    {p : RAMProgram numRegs} {o extra HB Hm tS B : Nat} (hB : Hm + tS ≤ B)
    (Pser : St.denote → Prop)
    (htS : ∀ v, Pser v → extra + stk + (5 + S0.time v + 5) ≤ tS)
    (hblk : BlockAt p o (natSerSufS extra S0 o)) :
    ∃ (tSH' : Nat) (gH : RAMCfg numRegs → RAMCfg numRegs),
      BlockSpec (spec := spec) w M p o (natSerSufS extra S0 o).length
        (fun c => ∃ v, Pser v ∧ NatSerHaltPreS w enc extra HB Hm tS St v c)
        (fun _ c' => c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ B) tSH'
        (fun c => pure (some (gH c))) ∧
      BlockTouched (spec := spec) w M p o (natSerSufS extra S0 o).length
        (fun c => ∃ v, Pser v ∧ NatSerHaltPreS w enc extra HB Hm tS St v c)
        (fun _ => B) := by
  have hpre : BlockAt p o (serPreOffCode (extra + stk)) := hblk.left
  have hserB : BlockAt p (o + 3) (nwSerCodeS S0 regX (o + 3)) := blockAt_cons_right hblk (by simp)
  have hKeepOut : SerKeepN regLen regOut := ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  let PreV : Nat × { v : St.denote // Pser v } → RAMCfg numRegs → Prop := fun hpv c =>
    c.data.regs regHp = hpv.1 ∧ NatSerHaltPreS w enc extra HB Hm tS St hpv.2.1 c
  obtain ⟨gH, hgH⟩ := blockSpec_choose (spec := spec) (w := w) (M := M) (p := p)
      (V := Nat × { v : St.denote // Pser v }) (o := o) (len := 3 + (5 + S0.len + 5)) (t := 3 + tS) (Pre := PreV)
      (Post := fun _ _ c' => c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ B)
      (fun ⟨hp0, ⟨v, hvP⟩⟩ => by
        have htv := htS v hvP; have hbt := S0.bits_le_time v; have hwf := wordsFor_le_self hw (S0.bits v).length
        obtain ⟨gS, hS⟩ := nwSer_serFSOK_of (spec := spec) hw regLen_ge13 S0 M p (o + 3) HB (hp0 + extra) regX
          (Out := fun n ws v => ws = packBits w (S0.bits v) ∧ n = (S0.bits v).length)
          (fun _ h => h) (fun _ => le_rfl) (fun _ => ⟨rfl, rfl⟩) hserB v
        have h1 := block_mono (straight_spec (spec := spec) w M p (serPreOffCode (extra + stk)) o hpre)
          (Pre' := PreV (hp0, ⟨v, hvP⟩))
          (fun c _ ⟨_, _, _, _, hF⟩ => serPreOffCode_safe w (extra + stk) c (fits_mono hF (by omega)) (fits_mono hF (by omega)))
          (fun _ _ _ _ _ h => h) le_rfl
        have h12 := det_seq h1 (block_mono hS (fun _ _ h => h) (fun _ _ _ _ _ h => h) (show 5 + S0.time v + 5 ≤ tS by omega)) (by
          rintro c - ⟨hhp0, hr, -, hH, hF⟩ - -
          dsimp only [PreV] at hhp0 hr
          obtain ⟨-, e2, -, -, -, e6, e7⟩ := serPreOffCode_exec (extra + stk) c
          exact ⟨by rw [e6, e7, ← hhp0]; exact hr, by rw [e2, hhp0]; omega, by dsimp only; rw [e2]; exact fits_mono hF (by omega)⟩)
        refine ⟨_, block_mono h12 (fun _ _ h => h) ?_ le_rfl⟩
        rintro c c'' - ⟨_, _, _, hH, _⟩ - ⟨_, -, ws, ⟨_, hlenR⟩, _, _, _, _, _, _, hKeep⟩
        obtain ⟨e1, _⟩ := serPreOffCode_exec (extra + stk) c; rw [hKeep regOut hKeepOut, e1, hlenR]; omega)
  have hS1 := block_mono (straight_spec (spec := spec) w M p (serPreOffCode (extra + stk)) o hpre)
    (Pre' := fun c => ∃ v, Pser v ∧ NatSerHaltPreS w enc extra HB Hm tS St v c)
    (fun c _ ⟨v, hvP, _, _, _, hF⟩ => by have := htS v hvP; exact serPreOffCode_safe w (extra + stk) c (fits_mono hF (by omega)) (fits_mono hF (by omega)))
    (fun _ _ _ _ _ h => h) le_rfl
  have hT1 : BlockTouched (spec := spec) w M p o 3 (fun c => ∃ v, Pser v ∧ NatSerHaltPreS w enc extra HB Hm tS St v c) (fun _ => B) :=
    simple_blockTouched (serPreOffCode (extra + stk)) hpre rfl (fun _ _ _ => by simp [serPreOffCode, InstrsTouchedBelow, InstrTouchedBelow])
  have hT2 : BlockExitsTouched (spec := spec) w M p (o + 3) (5 + S0.len + 5)
      (fun d => ∃ H' v, Pser v ∧ SerFSPre w enc stk HB H' regX (5 + S0.time v + 5) St v d ∧ d.data.regs regC + (5 + S0.time v + 5) ≤ B) (fun _ => B) := by
    intro T' d c' hpc ⟨H', v, _, hpreV, hBV⟩ hm
    obtain ⟨gSv, hSv⟩ := nwSer_serFSOK_of (spec := spec) hw regLen_ge13 S0 M p (o + 3) HB H' regX
      (Out := fun n ws v => ws = packBits w (S0.bits v) ∧ n = (S0.bits v).length)
      (fun _ h => h) (fun _ => le_rfl) (fun _ => ⟨rfl, rfl⟩) hserB v
    obtain ⟨hpc', ht⟩ := blockExitsTouched_of_blockSpec hSv
      (fun _ _ hpc₁ hpreB hc₂ => touchedBelow_of_blockSpec hSv (nwSer_serFS_bt hw regLen_ge13 S0 hS0 M p (o + 3) HB H' regX v hserB) hpc₁ hpreB hc₂)
      T' d c' hpc hpreV hm
    exact ⟨hpc', ht.mono hBV⟩
  have hT12 := (blockExitsTouched_seq_of_left hS1 hT1 hT2 (fun _ _ _ => le_rfl) (by
    rintro c _ _ ⟨v, hvP, hr, _, hH, hF⟩ _ h'; rw [h']
    obtain ⟨-, e2, _, _, _, e6, e7⟩ := serPreOffCode_exec (extra + stk) c; have := htS v hvP
    exact ⟨⟨c.data.regs regHp + extra, v, hvP, ⟨by rw [e6, e7]; exact hr, by rw [e2]; omega, by rw [e2]; exact fits_mono hF (by omega)⟩, by rw [e2]; omega⟩, le_rfl⟩)).toBlockTouched
  have hlenEq : (natSerSufS extra S0 o).length = 3 + (5 + S0.len + 5) := by rw [natSerSufS_length]; omega
  refine ⟨3 + tS, gH, ?_, hlenEq ▸ hT12⟩
  rw [hlenEq]
  exact block_mono hgH (fun c _ ⟨v, hvP, hSH⟩ => ⟨(c.data.regs regHp, ⟨v, hvP⟩), rfl, hSH⟩)
    (fun c _ _ ⟨v, hvP, hSH⟩ _ hp => hp (c.data.regs regHp, ⟨v, hvP⟩) ⟨rfl, hSH⟩) le_rfl

end StackSerializers

/-! ## 2. Shift-Clamped `BhG` Query Deserializer (`bhQueryDes_desOKT`) -/

section BhQueryDeserializer

private def NDesFrame (_w : Nat) (bs : List Bool) (n : Nat) (c c' : RAMCfg numRegs) : Prop :=
  c'.data.regs regHp = c.data.regs regHp + n ∧
  c'.data.regs rSB = c.data.regs rSB + bs.length ∧
  (∀ x < c.data.regs regHp, x ≠ c.data.regs rR → c'.data.mem x = c.data.mem x) ∧
  (∀ i, ¬ NScratch i → i ≠ regHp → c'.data.regs i = c.data.regs i)

private theorem ndesI_detBT_frame {S₀ : Sig} {w : Nat} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    (hw : 0 < w) {t : Ty S₀} (L : Lay t) (hL : LayW w L)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o : Nat) (v : t.denote) (hl : LayOK enc L v) (hvf : ValFitsW w enc t v)
    (hc : BlockAt p o ((ndes w enc hw L hL).code o)) :
    ∃ g, DetBT (spec := spec) w M p o (ndes w enc hw L hL).len
      (NDesPre w (layEnc enc L v) ((ndes w enc hw L hL).alloc v)) g
      (NDesFrame w (layEnc enc L v) ((ndes w enc hw L hL).alloc v))
      ((ndes w enc hw L hL).time v)
      (fun c => c.data.regs regHp + (ndes w enc hw L hL).alloc v) := by
  obtain ⟨g, hd0⟩ := (ndes w enc hw L hL).ok (spec := spec) M p o v hl hvf hc
  exact ⟨g, (DetBT.of_detB_blockTouched hd0 (ndes_t w enc hw L hL M p o v hl hvf hc)).mono
    (fun _ h => h) (fun _ _ _ hq => ⟨hq.1, hq.2.1, fun x hx hne => hq.2.2.2.1 x hne (Or.inl hx), hq.2.2.2.2⟩)
    (fun _ _ _ => le_rfl) le_rfl⟩

private theorem ndesNatShift_BT {S₀ : Sig} {w k : Nat} (hk : k < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o v : Nat) (hc : BlockAt p o ((ndesNatShift (S₀ := S₀) w k).code o)) :
    ∃ g, DetBT (spec := spec) w M p o 53 (NDesPre w (BitCodec.encode v) 0) g
      (NDesFrame w (BitCodec.encode v) 0) (rdNatT v + 5) (fun c => c.data.regs regHp + 0) := by
  simp only [ndesNatShift] at hc
  obtain ⟨hb52B, hbSt⟩ := blockAt_app hc (show (rdNat o ++ clampShiftRegCode k).length = 52 by simp [rdNat_length, clampShiftRegCode])
  obtain ⟨hbR, hbC⟩ := blockAt_app hb52B (rdNat_length o)
  obtain ⟨gR, hgR0⟩ := rdNatOK (spec := spec) (w := w) (M := M) (p := p) o v hbR
  have hgR := DetBT.of_detB_blockTouched hgR0 (rdNat_blockTouched (spec := spec) (w := w) (M := M) (p := p) v o hbR)
  rw [rdNat_length] at hgR
  have hkeep : ∀ c, (execs (clampShiftRegCode k) c).data.mem = c.data.mem ∧
      ∀ i, i ≠ rD → i ≠ rX → i ≠ rN → (execs (clampShiftRegCode k) c).data.regs i = c.data.regs i := fun c =>
    ⟨rfl, fun i hD hX hN => by simp +decide [clampShiftRegCode, execs, exec, set_regs, hD, hX, hN]⟩
  have hC := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p) (clampShiftRegCode k) (o + 48)
    (Pre := fun d => d.data.regs rONE = 1) (B := fun _ => 0) hbC
    (fun d h1 => by
      have hfk : Fits w k := lt_trans hk Nat.lt_two_pow_self
      have hf2k : Fits w (2 ^ k) := Nat.pow_lt_pow_right (by decide) hk
      simp +decide [clampShiftRegCode, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1,
        show 1 <<< k = 2 ^ k by rw [Nat.shiftLeft_eq, Nat.one_mul], hfk, hf2k,
        fits_mono hf2k (Nat.sub_le _ _ : 2 ^ k - d.data.regs rN ≤ 2 ^ k),
        fits_mono hf2k (Nat.sub_le _ _ : 2 ^ k - (2 ^ k - d.data.regs rN) ≤ 2 ^ k)])
    (fun _ _ => by simp [clampShiftRegCode, InstrsTouchedBelow, InstrTouchedBelow])) (rfl : (clampShiftRegCode k).length = 4)
  have hRC := DetBT.len_eq (detBT_seq (hgR.mono (Pre' := NDesPre w (BitCodec.encode v) 0) (B' := fun c => c.data.regs regHp + 0)
      (fun _ h => rdPre_of h) (fun _ _ _ hq => hq) (fun _ _ hpre => by have := hpre.sR; have := hpre.Rhp; omega) le_rfl) hC
    (fun c _ hpre ⟨_, _, _, hRg⟩ => (hRg rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hpre.one)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => Nat.zero_le _)) (rfl : 48 + 4 = 52)
  have hSt := detBT_straight (spec := spec) (w := w) (M := M) (p := p) [.store rR rN] (o + 52)
    (Pre := fun e => e.data.regs rR < e.data.regs regHp) (B := fun e => e.data.regs regHp + 0) hbSt
    (fun _ _ => by simp [SafeAll, Safe]) (fun _ hlt => by simp [InstrsTouchedBelow, InstrTouchedBelow]; omega)
  have hAll := detBT_seq hRC hSt
    (fun c _ hpre ⟨⟨_, _, _, hRg⟩, _⟩ => by
      obtain ⟨_, hK⟩ := hkeep (gR c)
      rw [hK rR (by decide) (by decide) (by decide), hRg rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hK regHp (by decide) (by decide) (by decide), hRg regHp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hpre.Rhp)
    (fun _ _ _ => le_rfl)
    (fun c _ _ ⟨⟨_, _, _, hRg⟩, _⟩ => by
      obtain ⟨_, hK⟩ := hkeep (gR c)
      rw [hK regHp (by decide) (by decide) (by decide), hRg regHp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
  refine ⟨_, DetBT.len_eq (hAll.mono (fun _ h => h) (fun c _ _ ⟨⟨⟨_, hSB, hM, hRg⟩, _⟩, _⟩ => ?_)
    (fun _ _ _ => le_rfl) (by simp only [clampShiftRegCode, List.length_cons, List.length_nil]; omega)) rfl⟩
  obtain ⟨hMc, hKc⟩ := hkeep (gR c)
  have hrR_eq : (execs (clampShiftRegCode k) (gR c)).data.regs rR = c.data.regs rR :=
    (hKc rR (by decide) (by decide) (by decide)).trans (hRg rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact ⟨by simp only [execs, exec]; rw [hKc regHp (by decide) (by decide) (by decide), hRg regHp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), Nat.add_zero],
    by simp only [execs, exec]; rw [hKc rSB (by decide) (by decide) (by decide), hSB],
    fun x _ hxne => by simp only [execs, exec, hrR_eq, Function.update_of_ne hxne, hMc]; rw [hM],
    fun i hi hh => by obtain ⟨h1, h2, h3, h4, h5, h6⟩ := nscr_ne hi; simp only [execs, exec]; rw [hKc i h4 h1 h5, hRg i h1 h2 h3 h4 h5 h6]⟩

/-- Unified `wrapInlCap` (`isR = false`) / `wrapInrCap` (`isR = true`) combinator that also extracts the inner `BlockAt`. -/
private theorem wrapArm_BT {S₀ : Sig} {w : Nat} {t u : Ty S₀} (isR : Bool) (A : DesNode w t)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o nA tA : Nat) (bs : List Bool)
    (hc : BlockAt p o (if isR then (wrapInrCap u A).code o else (wrapInlCap u A).code o))
    (hA : BlockAt p (o + 7) (A.code (o + 7)) →
      ∃ gA, DetBT (spec := spec) w M p (o + 7) A.len (NDesPre w bs nA) gA
        (NDesFrame w bs nA) tA (fun c => c.data.regs regHp + nA)) :
    ∃ g, DetBT (spec := spec) w M p o (if isR then (wrapInrCap u A).len else (wrapInlCap u A).len)
      (NDesPre w bs (3 + nA)) g (NDesFrame w bs (3 + nA)) (7 + (tA + 2))
      (fun c => c.data.regs regHp + (3 + nA)) := by
  let tagR : Fin numRegs := if isR then rONE else rZ
  have htag : tagR = rZ ∨ tagR = rONE := by cases isR <;> simp [tagR]
  have hc' : BlockAt p o (desSumArmP tagR ++ (A.code (o + 7) ++ desRestoreR)) := by cases isR <;> exact hc
  have hlen : (if isR then (wrapInrCap u A).len else (wrapInlCap u A).len) = 7 + (A.len + 2) := by cases isR <;> rfl
  rw [hlen]
  obtain ⟨hPb, hrest⟩ := blockAt_app hc' (by rfl : (desSumArmP tagR).length = 7)
  obtain ⟨hAb, hRb⟩ := blockAt_app hrest (A.code_length _)
  obtain ⟨gA, hgA⟩ := hA hAb
  refine detBT_point _ _ _ (fun c0 hpc hpre => ?_)
  set B₀ := c0.data.regs regHp + (3 + nA) with hB₀
  obtain ⟨hw, h1, h0, hwr, hbits, hsR, hRhp, hfitS, hfitH⟩ := hpre
  obtain ⟨mP, rPR, rPHp, rPo⟩ := desSumArmP_facts tagR htag c0 h1
  set c1 := execs (desSumArmP tagR) c0 with hc1
  have hD1 := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p) (desSumArmP tagR) o
    (Pre := fun c => c = c0) (B := fun _ => B₀) hPb
    (fun c ec => by subst c; simp +decide [desSumArmP, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1]; exact ⟨fits_mono hfitH (by omega), fits_mono hfitH (by omega), fits_mono hfitH (by omega)⟩)
    (fun c ec => by subst c; simp +decide [desSumArmP, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, h1, hB₀]; omega)) (rfl : (desSumArmP tagR).length = 7)
  have hpc1 : c1.pc = o + 7 := by rw [hc1, execs_pc, hpc]; rfl
  have r1o' : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp → c1.data.regs i = c0.data.regs i :=
    fun i hi hR' hh => rPo i hR' (nscr_ne hi).2.1 (nscr_ne hi).2.2.2.2.1 hh
  have r1C := r1o' rC (by decide) (by decide) (by decide)
  have r1SB : c1.data.regs rSB = c0.data.regs rSB := rPo rSB (by decide) (by decide) (by decide) (by decide)
  have hm1 : ∀ x, x ≠ c0.data.regs rR → (x < c0.data.regs regHp ∨ c0.data.regs regHp + 3 ≤ x) → c1.data.mem x = c0.data.mem x :=
    fun x hx hout => by rw [hc1, mP, Function.update_of_ne (by rcases hout with h' | h' <;> omega), Function.update_of_ne (by rcases hout with h' | h' <;> omega), Function.update_of_ne hx]
  have hpreA : NDesPre w bs nA c1 :=
    ⟨hw, (r1o' rONE (by decide) (by decide) (by decide)).trans h1, (r1o' rZ (by decide) (by decide) (by decide)).trans h0,
      (r1o' rWR (by decide) (by decide) (by decide)).trans hwr,
      by rw [r1C, r1SB]; exact bitsAt_frame hw (fun x hx => hm1 x (by omega) (Or.inl (by omega))) hbits,
      by rw [r1C, r1SB, rPR]; omega, by rw [rPR, rPHp]; omega, by rw [r1C, r1SB]; exact hfitS, by rw [rPHp]; exact fits_mono hfitH (by omega)⟩
  set c2 := gA c1 with hc2
  obtain ⟨_, ⟨⟨hpA, sbA, memA, regsA⟩, _⟩, -⟩ := hgA.facts hpc1 hpreA
  have r2R : c2.data.regs rR = c0.data.regs regHp + 1 := (regsA rR (by decide) (by decide)).trans rPR
  have c2ONE : c2.data.regs rONE = 1 := (regsA rONE (by decide) (by decide)).trans ((r1o' rONE (by decide) (by decide) (by decide)).trans h1)
  have hD2 := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p) desRestoreR (o + 7 + A.len)
    (Pre := fun c => c = c2) (B := fun _ => B₀) hRb
    (fun c ec => ec ▸ desRestoreR_safe c2 c2ONE (by rw [r2R]; exact fits_mono hfitH (by omega)))
    (fun c ec => by subst c; simp +decide [desRestoreR, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, r2R, c2ONE, hB₀]; omega)) (rfl : desRestoreR.length = 2)
  have h012 := detBT_seq hD1 (detBT_seq (hgA.mono (Pre' := fun c => c = c1) (B' := fun _ => B₀)
      (fun c ec => ec ▸ hpreA) (fun _ _ _ hq => hq) (fun c _ ec => by subst c; rw [rPHp, hB₀]; omega) le_rfl)
    hD2 (fun _ _ ec _ => by rw [ec]) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
    (fun _ _ ec _ => by rw [ec]) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  refine ⟨_, h012.mono (fun _ e => e) (fun c _ ec _ _ => ?_) (fun _ _ _ => le_rfl) le_rfl⟩
  rw [ec, ← hc1, ← hc2]
  have hmR_old : c2.data.mem (c0.data.regs regHp + 2) = c0.data.regs rR := by
    rw [hc2, memA (c0.data.regs regHp + 2) (by rw [rPHp]; omega) (by rw [rPR]; omega), hc1, mP, Function.update_self]
  refine ⟨by simp +decide [desRestoreR, execs, exec, set_regs]; rw [hpA, rPHp]; omega,
    by simp +decide [desRestoreR, execs, exec, set_regs]; rw [sbA, r1SB],
    fun x hx hxne => by change (gA c1).data.mem x = c0.data.mem x; rw [memA x (by rw [rPHp]; omega) (by rw [rPR]; omega), hm1 x hxne (Or.inl hx)],
    fun i hi hh => ?_⟩
  by_cases hiR : i = rR
  · subst hiR; simp +decide [desRestoreR, execs, exec, set_regs, RAMBinOp.eval]
    rw [r2R, c2ONE, show c0.data.regs regHp + 1 + 1 = c0.data.regs regHp + 2 by omega, hmR_old]
  · simp +decide [desRestoreR, execs, exec, set_regs, hiR]; exact (regsA i hi hh).trans (r1o' i hi hiR hh)

/-- Unified `branchBitCap` combinator for both `b = false` and `b = true`. -/
private theorem branchBitCap_BT {S₀ : Sig} {w : Nat} {t : Ty S₀} (b : Bool)
    (onFalse onTrue : DesNode w t)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o nA tA : Nat) (bs : List Bool)
    (hc : BlockAt p o ((branchBitCap onFalse onTrue).code o))
    (hA : BlockAt p (if b then o + 16 + 1 else o + 16 + onTrue.len + 2)
        ((if b then onTrue else onFalse).code (if b then o + 16 + 1 else o + 16 + onTrue.len + 2)) →
      ∃ gA, DetBT (spec := spec) w M p (if b then o + 16 + 1 else o + 16 + onTrue.len + 2)
        (if b then onTrue else onFalse).len (NDesPre w bs nA) gA (NDesFrame w bs nA) tA
        (fun c => c.data.regs regHp + nA)) :
    ∃ g, DetBT (spec := spec) w M p o (branchBitCap onFalse onTrue).len
      (NDesPre w (b :: bs) nA) g (NDesFrame w (b :: bs) nA) ((16 * 1 + 8) + (tA + 2))
      (fun c => c.data.regs regHp + nA) := by
  simp only [branchBitCap] at hc ⊢
  obtain ⟨hRd, hI⟩ := blockAt_app hc (rdFix_length 1 o)
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hI
  simp only [onTrue.code_length, onFalse.code_length] at hbr hj hT
  have hstep : ∀ {oA lA : Nat} {gA} (_ : DetBT (spec := spec) w M p oA lA (NDesPre w bs nA) gA (NDesFrame w bs nA) tA (fun c => c.data.regs regHp + nA))
      (c0 : RAMCfg numRegs) (hpc : c0.pc = o) (hpre : NDesPre w (b :: bs) nA c0),
      ∃ g0, DetBT (spec := spec) w M p o 16 (fun c => c = c0) g0 (fun _ _ => True) (16 * 1 + 8) (fun _ => c0.data.regs regHp + nA) ∧
        (g0 c0).data.regs rN = (if b then 1 else 0) ∧ (g0 c0).data.regs rZ = 0 ∧
        (g0 c0).data.regs rSB = c0.data.regs rSB + 1 ∧ (g0 c0).data.mem = c0.data.mem ∧
        (∀ i, ¬ NScratch i → (g0 c0).data.regs i = c0.data.regs i) ∧
        NDesPre w bs nA (goto (g0 c0) oA) := fun _ c0 hpc hpre => by
    obtain ⟨g0, hD0, _, r1N, r1SB, m1, r1o⟩ := tag_read_BT (spec := spec) (M := M) (p := p) b bs nA o c0 hpc hpre hRd
    have h1Z : (g0 c0).data.regs rZ = 0 := (r1o rZ (by decide)).trans hpre.zero
    refine ⟨g0, hD0, r1N, h1Z, r1SB, m1, r1o,
      hpre.wpos, (r1o rONE (by decide)).trans hpre.one, h1Z, (r1o rWR (by decide)).trans hpre.wr,
      by simp only [goto_data, m1, r1o rC (by decide), r1SB]; exact ((bitsAt_append (xs := [b]) (ys := bs)).mp hpre.bits).2,
      by simp only [goto_data, r1o rC (by decide), r1SB, r1o rR (by decide)]
         have hsr := hpre.sR; simp only [List.length_cons] at hsr
         have : (c0.data.regs rSB + 1 + bs.length) / w = (c0.data.regs rSB + (bs.length + 1)) / w := by congr 1; omega
         omega,
      by simp only [goto_data, r1o rR (by decide), r1o regHp (by decide)]; exact hpre.Rhp,
      by simp only [goto_data, r1o rC (by decide), r1SB]; exact fits_mono hpre.fitS (by simp only [List.length_cons]; omega),
      by simp only [goto_data, r1o regHp (by decide)]; exact fits_mono hpre.fitH (by simp only [List.length_cons]; omega)⟩
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hA hstep
    obtain ⟨gA, hgA⟩ := hA hT
    refine detBT_point _ _ _ (fun c0 hpc hpre => ?_)
    obtain ⟨g0, hD0, r1N, h1Z, r1SB, m1, r1o, hpreA⟩ := hstep hgA c0 hpc hpre
    have h01 := detBT_seq hD0 (detBT_ite_true (.eq rN rZ) (Pre := fun c => c = g0 c0) (B := fun _ => c0.data.regs regHp + nA) hbr hj hgA
      (fun c _ ec => by subst c; simp [condHolds, r1N, h1Z]) (fun c _ ec => by subst c; exact hpreA)
      (fun c _ ec => by subst c; simp [goto_data, r1o regHp (by decide)])) (fun _ _ ec _ => by rw [ec]) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    refine ⟨_, h01.mono (fun _ e => e) (fun c _ ec ⟨_, hpA, sbA, memA, regsA⟩ _ => ?_) (fun _ _ _ => le_rfl) le_rfl⟩
    rw [ec] at hpA sbA memA regsA ⊢; simp only [goto_data] at hpA sbA memA regsA
    rw [r1o regHp (by decide)] at hpA memA; rw [r1SB] at sbA; rw [m1, r1o rR (by decide)] at memA
    exact ⟨hpA, by simp only [List.length_cons]; rw [sbA]; omega, memA, fun i hi hh => (regsA i hi hh).trans (r1o i hi)⟩
  · simp only [↓reduceIte] at hA hstep
    obtain ⟨gA, hgA⟩ := hA hE
    refine detBT_point _ _ _ (fun c0 hpc hpre => ?_)
    obtain ⟨g0, hD0, r1N, h1Z, r1SB, m1, r1o, hpreA⟩ := hstep hgA c0 hpc hpre
    have h01 := detBT_seq hD0 (detBT_ite_false (.eq rN rZ) (Pre := fun c => c = g0 c0) (B := fun _ => c0.data.regs regHp + nA) hbr hj hgA
      (fun c _ ec => by subst c; simp [condHolds, r1N, h1Z]) (fun c _ ec => by subst c; exact hpreA)
      (fun c _ ec => by subst c; simp [goto_data, r1o regHp (by decide)])) (fun _ _ ec _ => by rw [ec]) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    refine ⟨_, h01.mono (fun _ e => e) (fun c _ ec ⟨_, hpA, sbA, memA, regsA⟩ _ => ?_) (fun _ _ _ => le_rfl) le_rfl⟩
    rw [ec] at hpA sbA memA regsA ⊢; simp only [goto_data] at hpA sbA memA regsA
    rw [r1o regHp (by decide)] at hpA memA; rw [r1SB] at sbA; rw [m1, r1o rR (by decide)] at memA
    exact ⟨hpA, by simp only [goto_data, List.length_cons]; rw [sbA]; omega, memA, fun i hi hh => (regsA i hi hh).trans (r1o i hi)⟩

private theorem desProdNode_BT {S₀ : Sig} {w : Nat} {t u : Ty S₀} (A : DesNode w t) (B : DesNode w u)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o n1 n2 t1 t2 : Nat) (bs1 bs2 : List Bool)
    (hc : BlockAt p o ((desProdNode A B).code o))
    (hA : BlockAt p (o + 6) (A.code (o + 6)) →
      ∃ gA, DetBT (spec := spec) w M p (o + 6) A.len (NDesPre w bs1 n1) gA (NDesFrame w bs1 n1) t1 (fun c => c.data.regs regHp + n1))
    (hB : BlockAt p (o + 6 + A.len + 1) (B.code (o + 6 + A.len + 1)) →
      ∃ gB, DetBT (spec := spec) w M p (o + 6 + A.len + 1) B.len (NDesPre w bs2 n2) gB (NDesFrame w bs2 n2) t2 (fun c => c.data.regs regHp + n2)) :
    ∃ g, DetBT (spec := spec) w M p o (desProdNode A B).len
      (NDesPre w (bs1 ++ bs2) (3 + n1 + n2)) g (NDesFrame w (bs1 ++ bs2) (3 + n1 + n2))
      (6 + (t1 + (1 + (t2 + 2)))) (fun c => c.data.regs regHp + (3 + n1 + n2)) := by
  simp only [desProdNode] at hc ⊢
  obtain ⟨hP1, hr1⟩ := blockAt_app hc (by rfl : desProdP1.length = 6)
  obtain ⟨hAc, hr2⟩ := blockAt_app hr1 (A.code_length _)
  obtain ⟨hP2, hr3⟩ := blockAt_app hr2 (by rfl : desProdP2.length = 1)
  obtain ⟨hBc, hP3⟩ := blockAt_app hr3 (B.code_length _)
  obtain ⟨gA, hAd⟩ := hA hAc; obtain ⟨gB, hBd⟩ := hB hBc
  refine detBT_point _ _ _ (fun c0 hpc hpre => ?_)
  set B₀ := c0.data.regs regHp + (3 + n1 + n2) with hB₀
  obtain ⟨hw, h1, h0, hwr, hbits, hsR, hRhp, hfitS, hfitH⟩ := hpre
  obtain ⟨hb1, hb2⟩ := bitsAt_append.mp hbits; simp only [List.length_append] at hsR hfitS hfitH
  have hdiv1 : (c0.data.regs rSB + bs1.length) / w ≤ (c0.data.regs rSB + (bs1.length + bs2.length)) / w := Nat.div_le_div_right (by omega)
  set c1 := execs desProdP1 c0 with hc1; obtain ⟨m1, r1R, r1Hp, r1o⟩ := desProdP1_facts c0 h1
  have hD1 := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p) desProdP1 o (Pre := fun c => c = c0) (B := fun _ => B₀) hP1
    (fun c ec => ec ▸ desProdP1_safe c0 h1 (fits_mono hfitH (by omega)))
    (fun c ec => by subst c; simp +decide [desProdP1, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, h1, hB₀]; omega)) (rfl : desProdP1.length = 6)
  have hpc1 : c1.pc = o + 6 := by rw [hc1, execs_pc, hpc]; rfl
  have r1o' : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp → c1.data.regs i = c0.data.regs i := fun i hi hR' hh => r1o i hR' (nscr_ne hi).2.1 hh
  have r1C := r1o' rC (by decide) (by decide) (by decide); have r1SB : c1.data.regs rSB = c0.data.regs rSB := r1o rSB (by decide) (by decide) (by decide)
  have hm1 : ∀ x, x ≠ c0.data.regs rR → x ≠ c0.data.regs regHp + 1 + 1 → c1.data.mem x = c0.data.mem x :=
    fun x hx1 hx2 => by rw [hc1, m1, Function.update_of_ne hx2, Function.update_of_ne hx1]
  have hpreA : NDesPre w bs1 n1 c1 :=
    ⟨hw, (r1o' rONE (by decide) (by decide) (by decide)).trans h1, (r1o' rZ (by decide) (by decide) (by decide)).trans h0,
      (r1o' rWR (by decide) (by decide) (by decide)).trans hwr,
      by rw [r1C, r1SB]; exact bitsAt_frame hw (fun x hx => hm1 x (by omega) (by omega)) hb1,
      by rw [r1C, r1SB, r1R]; omega, by rw [r1R, r1Hp]; omega, by rw [r1C, r1SB]; exact fits_mono hfitS (by omega), by rw [r1Hp]; exact fits_mono hfitH (by omega)⟩
  set c2 := gA c1 with hc2; obtain ⟨hpc2, ⟨⟨hpA, sbA, memA, regsA⟩, _⟩, -⟩ := hAd.facts hpc1 hpreA
  rw [r1Hp] at hpA memA; rw [r1R] at memA; rw [r1SB] at sbA
  have r2o : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp → c2.data.regs i = c0.data.regs i := fun i hi hR' hh => by rw [hc2, regsA i hi hh, r1o' i hi hR' hh]
  have r2R : c2.data.regs rR = c0.data.regs regHp := by rw [hc2, regsA rR (by decide) (by decide), r1R]
  have c2ONE : c2.data.regs rONE = 1 := (r2o rONE (by decide) (by decide) (by decide)).trans h1
  set c3 := execs desProdP2 c2 with hc3; obtain ⟨m3, r3R, r3o⟩ := desProdP2_facts c2; rw [r2R, c2ONE] at r3R
  have hD2 := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p) desProdP2 (o + 6 + A.len) (Pre := fun c => c = c2) (B := fun _ => B₀) hP2
    (fun c ec => ec ▸ desProdP2_safe c2 c2ONE (by rw [r2R]; exact fits_mono hfitH (by omega)))
    (fun _ _ => by simp [desProdP2, InstrsTouchedBelow, InstrTouchedBelow])) (rfl : desProdP2.length = 1)
  have hpc3 : c3.pc = o + 6 + A.len + 1 := by rw [hc3, execs_pc, hc2, hpc2]; rfl
  have r3o' : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp → c3.data.regs i = c0.data.regs i := fun i hi hR' hh => by rw [r3o i hR', r2o i hi hR' hh]
  have r3Hp : c3.data.regs regHp = c0.data.regs regHp + 1 + 1 + 1 + n1 := by rw [r3o regHp (by decide), hc2, hpA]
  have r3SB : c3.data.regs rSB = c0.data.regs rSB + bs1.length := by rw [r3o rSB (by decide), hc2, sbA]
  have r3C := r3o' rC (by decide) (by decide) (by decide)
  have hm3 : ∀ x, x < c0.data.regs regHp → x ≠ c0.data.regs rR → c3.data.mem x = c0.data.mem x :=
    fun x hx1 hx2 => by rw [m3, hc2, memA x (by omega) (by omega), hm1 x hx2 (by omega)]
  have hdiv2 : (c0.data.regs rSB + bs1.length + bs2.length) / w = (c0.data.regs rSB + (bs1.length + bs2.length)) / w := by rw [Nat.add_assoc]
  have hpreB : NDesPre w bs2 n2 c3 :=
    ⟨hw, (r3o' rONE (by decide) (by decide) (by decide)).trans h1, (r3o' rZ (by decide) (by decide) (by decide)).trans h0,
      (r3o' rWR (by decide) (by decide) (by decide)).trans hwr,
      by rw [r3C, r3SB]; exact bitsAt_frame hw (fun x hx => hm3 x (by omega) (by omega)) hb2,
      by rw [r3C, r3SB, r3R]; omega, by rw [r3R, r3Hp]; omega, by rw [r3C, r3SB]; exact fits_mono hfitS (by omega), by rw [r3Hp]; exact fits_mono hfitH (by omega)⟩
  set c4 := gB c3 with hc4; obtain ⟨_, ⟨⟨hpB, sbB, memB, regsB⟩, _⟩, -⟩ := hBd.facts hpc3 hpreB
  have r4R : c4.data.regs rR = c0.data.regs regHp + 1 := by rw [hc4, regsB rR (by decide) (by decide), r3R]
  have c4ONE : c4.data.regs rONE = 1 := by rw [hc4, regsB rONE (by decide) (by decide), r3o' rONE (by decide) (by decide) (by decide), h1]
  have hD3 := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p) desRestoreR _ (Pre := fun c => c = c4) (B := fun _ => B₀) hP3
    (fun c ec => ec ▸ desRestoreR_safe c4 c4ONE (by rw [r4R]; exact fits_mono hfitH (by omega)))
    (fun c ec => by subst c; simp +decide [desRestoreR, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, r4R, c4ONE, hB₀]; omega)) (rfl : desRestoreR.length = 2)
  have h04 := detBT_seq hD1 (detBT_seq (hAd.mono (Pre' := fun c => c = c1) (B' := fun _ => B₀) (fun c ec => ec ▸ hpreA) (fun _ _ _ hq => hq) (fun c _ ec => by subst c; rw [r1Hp, hB₀]; omega) le_rfl)
    (detBT_seq hD2 (detBT_seq (hBd.mono (Pre' := fun c => c = c3) (B' := fun _ => B₀) (fun c ec => ec ▸ hpreB) (fun _ _ _ hq => hq) (fun c _ ec => by subst c; rw [r3Hp, hB₀]; omega) le_rfl)
      hD3 (fun _ _ ec _ => by rw [ec]) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
      (fun _ _ ec _ => by rw [ec]) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
    (fun _ _ ec _ => by rw [ec]) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
    (fun _ _ ec _ => by rw [ec]) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  refine ⟨_, h04.mono (fun _ e => e) (fun c _ ec _ _ => ?_) (fun _ _ _ => le_rfl) le_rfl⟩
  rw [ec, ← hc1, ← hc2, ← hc3, ← hc4]
  have hmR_old : c4.data.mem (c0.data.regs regHp + 1 + 1) = c0.data.regs rR := by
    rw [hc4, memB (c0.data.regs regHp + 1 + 1) (by rw [r3Hp]; omega) (by rw [r3R]; omega),
      m3, hc2, memA (c0.data.regs regHp + 1 + 1) (by omega) (by omega), hc1, m1, Function.update_self]
  refine ⟨by simp +decide [desRestoreR, execs, exec, set_regs]; rw [hpB, r3Hp]; omega,
    by simp +decide [desRestoreR, execs, exec, set_regs]; rw [sbB, r3SB]; omega,
    fun x hx hxne => by change (gB c3).data.mem x = c0.data.mem x; rw [memB x (by rw [r3Hp]; omega) (by rw [r3R]; omega), hm3 x hx hxne],
    fun i hi hh => ?_⟩
  by_cases hiR : i = rR
  · subst hiR; simp +decide [desRestoreR, execs, exec, set_regs, RAMBinOp.eval]; rw [r4R, c4ONE, hmR_old]
  · simp +decide [desRestoreR, execs, exec, set_regs, hiR]; exact (regsB i hi hh).trans (r3o' i hi hiR hh)

private theorem encode_party_eq' (pt : Party) : BitCodec.encode pt = BitCodec.encode (partyToBool pt) := by cases pt <;> rfl

private theorem layOK_opt_allA' {S₀ : Sig} {enc : (b : S₀.Base) → S₀.den b → List Bool} {t : Ty S₀}
    (L : Lay t) (h : ∀ x : t.denote, LayOK enc L x) : ∀ v : (Ty.opt t).denote, LayOK enc (.opt L) v
  | none => by simp [LayOK] | some a => by simpa [LayOK] using h a

private theorem smQDes_BT {ℓ w : Nat} {Pt : Type} [BitCodec Pt] (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (sq : (SessG ℓ).Domain) (hf : Fits w (BitCodec.encode sq).length) :
    ∃ n t0, n + t0 ≤ 147 * (BitCodec.encode sq).length + 700 ∧
      ∀ o, BlockAt p o ((smQDes ℓ w Pt hw).code o) →
        ∃ g, DetBT (spec := spec) w M p o (smQDes ℓ w Pt hw).len
          (NDesPre w (BitCodec.encode sq) n) g (NDesFrame w (BitCodec.encode sq) n) t0
          (fun c => c.data.regs regHp + n) := by
  let tTr : Ty (atomicSig ℓ Pt) := .prod .bool (.prod PlainT (.opt BV512))
  let tCh : Ty (atomicSig ℓ Pt) := .prod .bool (.prod PlainT (.prod PlainT (.opt BV512)))
  let tDl : Ty (atomicSig ℓ Pt) := .prod .bool (B 32)
  let r3 := Ty.sum tDl .bool; let r2 := Ty.sum tDl r3; let r1 := Ty.sum tCh r2
  let DTr := ndes w (aEnc ℓ Pt) hw (smTrPayLay ℓ Pt) smTrPayLay_layW
  let DCh := ndes w (aEnc ℓ Pt) hw (smChPayLay ℓ Pt) smChPayLay_layW
  let DDl := ndes w (aEnc ℓ Pt) hw (smDlPayLay ℓ Pt) smDlPayLay_layW
  let DCr := ndes w (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial
  let dTr := wrapInlCap r1 (.ofNDesI DTr)
  let dCh := wrapInrCap tTr (wrapInlCap r2 (.ofNDesI DCh))
  let dDl := wrapInrCap tTr (wrapInrCap tCh (wrapInlCap r3 (.ofNDesI DDl)))
  let dIj := wrapInrCap tTr (wrapInrCap tCh (wrapInrCap tDl (wrapInlCap .bool (.ofNDesI DDl))))
  let dCr := wrapInrCap tTr (wrapInrCap tCh (wrapInrCap tDl (wrapInrCap tDl (.ofNDesI DCr))))
  have hokOptBV := layOK_opt_allA' (S₀ := atomicSig ℓ Pt) (enc := aEnc ℓ Pt) (Lay.base (S := atomicSig ℓ Pt) AtomicSort.bv512 (.fixed 512))
    (fun r => by simp only [LayOK]; exact encode_bitVec_length (w := 512) r)
  rcases sq with (((⟨pt, m, r?⟩ | ⟨pt, m0, m1, r?⟩) | ⟨pt, c⟩) | ⟨pt, c⟩) | pt
  · let v0 : tTr.denote := (partyToBool pt, (m, r?))
    have hbs : BitCodec.encode (Sum.inl (Sum.inl (Sum.inl (Sum.inl (pt, m, r?)))) : (SessG ℓ).Domain) =
        false :: false :: false :: false :: layEnc (aEnc ℓ Pt) (smTrPayLay ℓ Pt) v0 := by
      rw [smTrPayLay, sLay_layEnc]; change false :: false :: false :: false :: (BitCodec.encode pt ++ (BitCodec.encode m ++ BitCodec.encode r?)) = _; rw [encode_party_eq']; rfl
    have hvf0 := valFitsW_of_noNatList (aEnc ℓ Pt) (smTrPayLay ℓ Pt) rfl v0 (fits_mono (hbs ▸ hf) (by simp only [List.length_cons]; omega))
    have hsc := ndes_slope_cost (enc := aEnc ℓ Pt) hw (smTrPayLay ℓ Pt) smTrPayLay_layW rfl v0
    rw [show laySlope (smTrPayLay ℓ Pt) = 65 by simp [smTrPayLay, sLay, laySlope], show layConst (smTrPayLay ℓ Pt) = 378 by simp [smTrPayLay, sLay, aFrame, layConst, Frame.size]] at hsc
    refine ⟨3 + DTr.alloc v0, 24 + ((24 + ((24 + ((24 + ((7 + (DTr.time v0 + 2)) + 2)) + 2)) + 2)) + 2), by rw [hbs]; simp only [DTr, List.length_cons]; omega, fun o hc => by
      rw [hbs]; exact branchBitCap_BT false _ dCr M p o _ _ _ hc fun h1 => branchBitCap_BT false _ dIj M p _ _ _ _ h1 fun h2 =>
        branchBitCap_BT false _ dDl M p _ _ _ _ h2 fun h3 => branchBitCap_BT false dTr dCh M p _ _ _ _ h3 fun h4 =>
          wrapArm_BT false (.ofNDesI DTr) M p _ _ _ _ h4 fun h5 =>
            ndesI_detBT_frame hw (smTrPayLay ℓ Pt) smTrPayLay_layW M p _ v0
              (by simp only [smTrPayLay, sLay, LayOK, aFrame, Option.getD_some]; exact ⟨trivial, vector_bv8_length (n := ℓ) m, hokOptBV r?⟩) hvf0 h5⟩
  · let v0 : tCh.denote := (partyToBool pt, (m0, (m1, r?)))
    have hbs : BitCodec.encode (Sum.inl (Sum.inl (Sum.inl (Sum.inr (pt, m0, m1, r?)))) : (SessG ℓ).Domain) =
        false :: false :: false :: true :: layEnc (aEnc ℓ Pt) (smChPayLay ℓ Pt) v0 := by
      rw [smChPayLay, sLay_layEnc]; change false :: false :: false :: true :: (BitCodec.encode pt ++ (BitCodec.encode m0 ++ (BitCodec.encode m1 ++ BitCodec.encode r?))) = _; rw [encode_party_eq']; rfl
    have hvf0 := valFitsW_of_noNatList (aEnc ℓ Pt) (smChPayLay ℓ Pt) rfl v0 (fits_mono (hbs ▸ hf) (by simp only [List.length_cons]; omega))
    have hsc := ndes_slope_cost (enc := aEnc ℓ Pt) hw (smChPayLay ℓ Pt) smChPayLay_layW rfl v0
    rw [show laySlope (smChPayLay ℓ Pt) = 65 by simp [smChPayLay, sLay, laySlope], show layConst (smChPayLay ℓ Pt) = 537 by simp [smChPayLay, sLay, aFrame, layConst, Frame.size]] at hsc
    refine ⟨3 + (3 + DCh.alloc v0), 24 + ((24 + ((24 + ((24 + ((7 + ((7 + (DCh.time v0 + 2)) + 2)) + 2)) + 2)) + 2)) + 2), by rw [hbs]; simp only [DCh, List.length_cons]; omega, fun o hc => by
      rw [hbs]; exact branchBitCap_BT false _ dCr M p o _ _ _ hc fun h1 => branchBitCap_BT false _ dIj M p _ _ _ _ h1 fun h2 =>
        branchBitCap_BT false _ dDl M p _ _ _ _ h2 fun h3 => branchBitCap_BT true dTr dCh M p _ _ _ _ h3 fun h4 =>
          wrapArm_BT true (wrapInlCap r2 (.ofNDesI DCh)) M p _ _ _ _ h4 fun h5 => wrapArm_BT false (.ofNDesI DCh) M p _ _ _ _ h5 fun h6 =>
            ndesI_detBT_frame hw (smChPayLay ℓ Pt) smChPayLay_layW M p _ v0
              (by simp only [smChPayLay, sLay, LayOK, aFrame, Option.getD_some]; exact ⟨trivial, vector_bv8_length (n := ℓ) m0, vector_bv8_length (n := ℓ) m1, hokOptBV r?⟩) hvf0 h6⟩
  · let v0 : tDl.denote := (partyToBool pt, c)
    have hbs : BitCodec.encode (Sum.inl (Sum.inl (Sum.inr (pt, c))) : (SessG ℓ).Domain) =
        false :: false :: true :: layEnc (aEnc ℓ Pt) (smDlPayLay ℓ Pt) v0 := by
      rw [smDlPayLay, sLay_layEnc]; change false :: false :: true :: (BitCodec.encode pt ++ BitCodec.encode c) = _; rw [encode_party_eq']; rfl
    have hvf0 := valFitsW_of_noNatList (aEnc ℓ Pt) (smDlPayLay ℓ Pt) rfl v0 (fits_mono (hbs ▸ hf) (by simp only [List.length_cons]; omega))
    have hsc := ndes_slope_cost (enc := aEnc ℓ Pt) hw (smDlPayLay ℓ Pt) smDlPayLay_layW rfl v0
    rw [show laySlope (smDlPayLay ℓ Pt) = 65 by simp [smDlPayLay, sLay, laySlope], show layConst (smDlPayLay ℓ Pt) = 184 by simp [smDlPayLay, sLay, aFrame, layConst, Frame.size]] at hsc
    refine ⟨3 + (3 + (3 + DDl.alloc v0)), 24 + ((24 + ((24 + ((7 + ((7 + ((7 + (DDl.time v0 + 2)) + 2)) + 2)) + 2)) + 2)) + 2), by rw [hbs]; simp only [DDl, List.length_cons]; omega, fun o hc => by
      rw [hbs]; exact branchBitCap_BT false _ dCr M p o _ _ _ hc fun h1 => branchBitCap_BT false _ dIj M p _ _ _ _ h1 fun h2 =>
        branchBitCap_BT true _ dDl M p _ _ _ _ h2 fun h3 => wrapArm_BT true (wrapInrCap tCh (wrapInlCap r3 (.ofNDesI DDl))) M p _ _ _ _ h3 fun h4 =>
          wrapArm_BT true (wrapInlCap r3 (.ofNDesI DDl)) M p _ _ _ _ h4 fun h5 => wrapArm_BT false (.ofNDesI DDl) M p _ _ _ _ h5 fun h6 =>
            ndesI_detBT_frame hw (smDlPayLay ℓ Pt) smDlPayLay_layW M p _ v0
              (by simp only [smDlPayLay, sLay, LayOK, aFrame, Option.getD_some]; exact ⟨trivial, list_frameOK (α := BitVec 8) 8 encode_bitVec_length c⟩) hvf0 h6⟩
  · let v0 : tDl.denote := (partyToBool pt, c)
    have hbs : BitCodec.encode (Sum.inl (Sum.inr (pt, c)) : (SessG ℓ).Domain) =
        false :: true :: layEnc (aEnc ℓ Pt) (smDlPayLay ℓ Pt) v0 := by
      rw [smDlPayLay, sLay_layEnc]; change false :: true :: (BitCodec.encode pt ++ BitCodec.encode c) = _; rw [encode_party_eq']; rfl
    have hvf0 := valFitsW_of_noNatList (aEnc ℓ Pt) (smDlPayLay ℓ Pt) rfl v0 (fits_mono (hbs ▸ hf) (by simp only [List.length_cons]; omega))
    have hsc := ndes_slope_cost (enc := aEnc ℓ Pt) hw (smDlPayLay ℓ Pt) smDlPayLay_layW rfl v0
    rw [show laySlope (smDlPayLay ℓ Pt) = 65 by simp [smDlPayLay, sLay, laySlope], show layConst (smDlPayLay ℓ Pt) = 184 by simp [smDlPayLay, sLay, aFrame, layConst, Frame.size]] at hsc
    refine ⟨3 + (3 + (3 + (3 + DDl.alloc v0))), 24 + ((24 + ((7 + ((7 + ((7 + ((7 + (DDl.time v0 + 2)) + 2)) + 2)) + 2)) + 2)) + 2), by rw [hbs]; simp only [DDl, List.length_cons]; omega, fun o hc => by
      rw [hbs]; exact branchBitCap_BT false _ dCr M p o _ _ _ hc fun h1 => branchBitCap_BT true _ dIj M p _ _ _ _ h1 fun h2 =>
        wrapArm_BT true (wrapInrCap tCh (wrapInrCap tDl (wrapInlCap .bool (.ofNDesI DDl)))) M p _ _ _ _ h2 fun h3 =>
          wrapArm_BT true (wrapInrCap tDl (wrapInlCap .bool (.ofNDesI DDl))) M p _ _ _ _ h3 fun h4 =>
            wrapArm_BT true (wrapInlCap .bool (.ofNDesI DDl)) M p _ _ _ _ h4 fun h5 => wrapArm_BT false (.ofNDesI DDl) M p _ _ _ _ h5 fun h6 =>
              ndesI_detBT_frame hw (smDlPayLay ℓ Pt) smDlPayLay_layW M p _ v0
                (by simp only [smDlPayLay, sLay, LayOK, aFrame, Option.getD_some]; exact ⟨trivial, list_frameOK (α := BitVec 8) 8 encode_bitVec_length c⟩) hvf0 h6⟩
  · let v0 : Bool := partyToBool pt
    have hbs : BitCodec.encode (Sum.inr pt : (SessG ℓ).Domain) = true :: layEnc (aEnc ℓ Pt) (boolLayA (ℓ := ℓ) (Pt := Pt)) v0 := by
      rw [boolLayA_layEnc]; change true :: BitCodec.encode pt = _; rw [encode_party_eq']
    have hsc := ndes_slope_cost (enc := aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl v0
    rw [show laySlope (boolLayA (ℓ := ℓ) (Pt := Pt)) = 0 from rfl, show layConst (boolLayA (ℓ := ℓ) (Pt := Pt)) = 25 from rfl] at hsc
    refine ⟨3 + (3 + (3 + (3 + DCr.alloc v0))), 24 + ((7 + ((7 + ((7 + ((7 + (DCr.time v0 + 2)) + 2)) + 2)) + 2)) + 2), by rw [hbs]; simp only [DCr, List.length_cons]; omega, fun o hc => by
      rw [hbs]; exact branchBitCap_BT true _ dCr M p o _ _ _ hc fun h1 =>
        wrapArm_BT true (wrapInrCap tCh (wrapInrCap tDl (wrapInrCap tDl (.ofNDesI DCr)))) M p _ _ _ _ h1 fun h2 =>
          wrapArm_BT true (wrapInrCap tDl (wrapInrCap tDl (.ofNDesI DCr))) M p _ _ _ _ h2 fun h3 =>
            wrapArm_BT true (wrapInrCap tDl (.ofNDesI DCr)) M p _ _ _ _ h3 fun h4 => wrapArm_BT true (.ofNDesI DCr) M p _ _ _ _ h4 fun h5 =>
              ndesI_detBT_frame hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial M p _ v0 (boolLayA_layOK v0) trivial h5⟩

private theorem bhQueryNode_BT {S : Setup} {ℓ w : Nat} {Pt : Type} [BitCodec Pt] (hw4 : 4 ≤ w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (t : (BhG S ℓ).Domain) (hf : Fits w ((bhGame S ℓ).encQ t).length) :
    ∃ n t0, n + t0 ≤ 211 * ((bhGame S ℓ).encQ t).length + 2099 ∧
      ∀ o, BlockAt p o ((bhQueryNode S ℓ w Pt hw4).code o) →
        ∃ g, DetBT (spec := spec) w M p o (bhQueryNode S ℓ w Pt hw4).len
          (NDesPre w ((bhGame S ℓ).encQ t) n) g (NDesFrame w ((bhGame S ℓ).encQ t) n) t0
          (fun c => c.data.regs regHp + n) := by
  have hw0 : 0 < w := by omega
  let tL := Ty.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S)
  let tR := Ty.prod .nat (smQT (ℓ := ℓ) (Pt := Pt))
  let DKi := ndes w (aEnc ℓ Pt) hw0 (kiOrCtlLayA (ℓ := ℓ) (Pt := Pt) S) (kiOrCtlLayA_layW S hw4)
  have hLeft : ∀ (v0 : tL.denote), LayOK (aEnc ℓ Pt) (kiOrCtlLayA S) v0 →
      (bhGame S ℓ).encQ t = false :: layEnc (aEnc ℓ Pt) (kiOrCtlLayA S) v0 →
      ∃ n t0, n + t0 ≤ 211 * ((bhGame S ℓ).encQ t).length + 2099 ∧
        ∀ o, BlockAt p o ((bhQueryNode S ℓ w Pt hw4).code o) →
          ∃ g, DetBT (spec := spec) w M p o (bhQueryNode S ℓ w Pt hw4).len
            (NDesPre w ((bhGame S ℓ).encQ t) n) g (NDesFrame w ((bhGame S ℓ).encQ t) n) t0
            (fun c => c.data.regs regHp + n) := fun v0 hl0 hbs => by
    have hvf0 := valFitsW_of_noNatList (aEnc ℓ Pt) (kiOrCtlLayA S) (kiOrCtlLayA_noNatList S) v0
      (fits_mono (hbs ▸ hf) (by simp only [List.length_cons]; omega))
    have hsc : DKi.alloc v0 + DKi.time v0 ≤ laySlope (kiOrCtlLayA S) * (layEnc (aEnc ℓ Pt) (kiOrCtlLayA S) v0).length + layConst (kiOrCtlLayA S) :=
      ndes_slope_cost (enc := aEnc ℓ Pt) hw0 (kiOrCtlLayA S) (kiOrCtlLayA_layW S hw4) (kiOrCtlLayA_noList S) v0
    rw [kiOrCtlLayA_laySlope, kiOrCtlLayA_layConst] at hsc
    refine ⟨3 + DKi.alloc v0, 24 + ((7 + (DKi.time v0 + 2)) + 2), by rw [hbs]; simp only [List.length_cons]; omega, fun o hc => by
      rw [hbs]; exact branchBitCap_BT false (wrapInlCap tR (.ofNDesI DKi))
        (wrapInrCap tL (desProdNode (ndesNatShift w (w - 2)) (smQDes ℓ w Pt hw0))) M p o _ _ _ hc fun h1 =>
          wrapArm_BT false (.ofNDesI DKi) M p _ _ _ _ h1 fun h2 =>
            ndesI_detBT_frame hw0 (kiOrCtlLayA S) (kiOrCtlLayA_layW S hw4) M p _ v0 hl0 hvf0 h2⟩
  rcases t with (kq | cq) | ⟨i, sq⟩
  · exact hLeft (.inl (keyIndQenc kq)) (by rw [kiOrCtlLayA]; unfold LayOK; exact keyIndQLayA_layOK (ℓ := ℓ) (Pt := Pt) S kq)
      (by rw [kiOrCtlLayA, Computational.Proofs.WordRAM.Native.DesComb.layEnc_sum_inl, keyIndQLayA_layEnc]; rfl)
  · cases cq with | startDR sid =>
      exact hLeft (.inr (sidV sid)) (by rw [kiOrCtlLayA]; unfold LayOK; exact sidLayA_layOK (ℓ := ℓ) (Pt := Pt) S (sidV sid))
        (by rw [kiOrCtlLayA, Computational.Proofs.WordRAM.Native.DesComb.layEnc_sum_inr, sidLayA_layEnc]; rfl)
  · have hbs : (bhGame S ℓ).encQ (.inr ⟨i, sq⟩) = true :: (BitCodec.encode i ++ BitCodec.encode sq) := rfl
    obtain ⟨n2, t2, hsc2, hok2⟩ := smQDes_BT (Pt := Pt) hw0 (spec := spec) M p sq
      (fits_mono (hbs ▸ hf) (by simp only [List.length_cons, List.length_append]; omega))
    refine ⟨3 + (3 + 0 + n2), 24 + ((7 + ((6 + ((rdNatT i + 5) + (1 + (t2 + 2)))) + 2)) + 2),
      by rw [hbs]; simp only [rdNatT, List.length_cons, List.length_append]; omega, fun o hc => by
      rw [hbs]; exact branchBitCap_BT true (wrapInlCap tR (.ofNDesI DKi))
        (wrapInrCap tL (desProdNode (ndesNatShift w (w - 2)) (smQDes ℓ w Pt hw0))) M p o _ _ _ hc fun h1 =>
          wrapArm_BT true (desProdNode (ndesNatShift w (w - 2)) (smQDes ℓ w Pt hw0)) M p _ _ _ _ h1 fun h2 =>
            desProdNode_BT (ndesNatShift w (w - 2)) (smQDes ℓ w Pt hw0) M p _ 0 n2 (rdNatT i + 5) t2
              (BitCodec.encode i) (BitCodec.encode sq) h2 (fun hcA => ndesNatShift_BT (by omega) M p _ i hcA) (fun hcB => hok2 _ hcB)⟩

private theorem bhQueryNode_len_eq' (S : Setup) (ℓ w : Nat) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w) :
    4 + (8 + (bhQueryNode S ℓ w Pt hw4).len + 1) = bhQueryDesLen := by
  have hw0 : 0 < w := by omega
  have h1 : (ndes w (aEnc ℓ Pt) hw0 (smTrPayLay ℓ Pt) smTrPayLay_layW).len = 127 := by
    rw [Computational.Proofs.WordRAM.Native.DesSlope.ndes_len_eq_layDesLenN (aEnc ℓ Pt) hw0 _ _ rfl]
    simp [smTrPayLay, sLay, aFrame, Computational.Proofs.WordRAM.Native.DesSlope.layDesLenN, Computational.Proofs.WordRAM.Native.Code.cpFrameLen]
  have h2 : (ndes w (aEnc ℓ Pt) hw0 (smChPayLay ℓ Pt) smChPayLay_layW).len = 169 := by
    rw [Computational.Proofs.WordRAM.Native.DesSlope.ndes_len_eq_layDesLenN (aEnc ℓ Pt) hw0 _ _ rfl]
    simp [smChPayLay, sLay, aFrame, Computational.Proofs.WordRAM.Native.DesSlope.layDesLenN, Computational.Proofs.WordRAM.Native.Code.cpFrameLen]
  have h3 : (ndes w (aEnc ℓ Pt) hw0 (smDlPayLay ℓ Pt) smDlPayLay_layW).len = 103 := by
    rw [Computational.Proofs.WordRAM.Native.DesSlope.ndes_len_eq_layDesLenN (aEnc ℓ Pt) hw0 _ _ rfl]
    simp [smDlPayLay, sLay, aFrame, Computational.Proofs.WordRAM.Native.DesSlope.layDesLenN, Computational.Proofs.WordRAM.Native.Code.cpFrameLen]
  have h4 : (ndes w (aEnc ℓ Pt) hw0 (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial).len = 17 := rfl
  have hkiL : (ndes w (aEnc ℓ Pt) hw0 (kiOrCtlLayA (ℓ := ℓ) (Pt := Pt) S) (kiOrCtlLayA_layW S hw4)).len = 8206 := by
    rw [Computational.Proofs.WordRAM.Native.DesSlope.ndes_len_eq_layDesLenN (aEnc ℓ Pt) hw0 _ _ (kiOrCtlLayA_noList S), kiOrCtlLayA_desLenN]
  have hlen : (bhQueryNode S ℓ w Pt hw4).len = 9021 := by
    simp only [bhQueryNode, smQDes, branchBitCap, wrapInlCap, wrapInrCap, desProdNode, ndesNatShift, DesNode.ofNDesI, hkiL, h1, h2, h3, h4]
  simp [hlen, bhQueryDesLen]

private theorem desPrologueN_plus_desNode_touched {S₀ : Sig} {w : Nat} {t : Ty S₀} (D : DesNode w t)
    (hw0 : 0 < w) {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB T innerT : Nat) (bs0 : List Bool) (n t0 : Nat)
    (hbd : n + t0 + bs0.length + w + 16 ≤ innerT) (hT4 : 4 + innerT ≤ T)
    (hD : BlockAt p (o + 4 + 8) (D.code (o + 4 + 8)) →
      ∃ gD, DetBT (spec := spec) w M p (o + 4 + 8) D.len (NDesPre w bs0 n) gD (NDesFrame w bs0 n) t0
        (fun c => c.data.regs regHp + n))
    (hc : BlockAt p o (desPrologueN ++ (nwP w regC rZ ++ (D.code (o + 4 + 8) ++ [.load regX rR])))) :
    BlockTouched (spec := spec) w M p o (4 + (8 + D.len + 1)) (DesPre w HB T bs0)
      (fun c => c.data.regs regHp + T) := by
  obtain ⟨hpro, hnw⟩ := blockAt_app hc desPrologueN_length
  have hS1 := block_mono (straight_spec (spec := spec) w M p desPrologueN o hpro) (Pre' := DesPre w HB T bs0)
    (fun c _ hcP => by
      have h1 : Fits w 1 := fits_mono hcP.2.2.2.2 (show 1 ≤ c.data.regs regHp + T by omega)
      simp +decide [desPrologueN, SafeAll, Safe, fits_mono h1 (Nat.zero_le 1), h1]) (fun _ _ _ _ _ h' => h') le_rfl
  have hT1 : BlockTouched (spec := spec) w M p o 4 (DesPre w HB T bs0) (fun c => c.data.regs regHp + T) := by
    simpa [show desPrologueN.length = 4 from rfl] using
      (simple_blockExitsTouched desPrologueN hpro desPrologueN_isSimpleAll
        (fun c _ hcP => desPrologueN_instrsTouchedBelow _ c (by have := hcP.2.2.1; have := hcP.2.2.2.1; omega))).toBlockTouched
  obtain ⟨hbP, hrest⟩ := blockAt_app hnw (nwP_length w regC rZ)
  obtain ⟨hbD, hbL⟩ := blockAt_app hrest (D.code_length (o + 4 + 8))
  rw [show o + 4 + 8 + D.len = o + 4 + (8 + D.len) by omega] at hbL
  obtain ⟨gD, hDd⟩ := hD hbD
  have hplen : ∀ xs : List Bool, (packBits w xs).length = wordsFor w xs.length := fun xs => packBits_length hw0 xs
  obtain ⟨_, hnwDetBT'⟩ := (detBT_point (spec := spec) (w := w) (M := M) (p := p) (o := o + 4) (len := 8 + D.len + 1)
    (Pre := DesFPreN w HB regC rZ regT innerT [] bs0) (Q := fun _ _ => True) (t := innerT) (B := fun d => d.data.regs regHp + innerT)
    (fun c0 _ hpre => by
      set B₀ := c0.data.regs regHp + innerT with hB₀
      have hD1 := detBT_straight (spec := spec) (w := w) (M := M) (p := p) (nwP w regC rZ) (o + 4)
        (Pre := fun c => c = c0) (B := fun _ => B₀) hbP
        (fun c ec => by
          subst c; obtain ⟨hoff, -, -, hin, -, -, hfit⟩ := hpre; rw [hplen, List.length_append] at hin
          have := div_le_wordsFor (w := w) (([] : List Bool).length + bs0.length)
          have := Nat.div_le_div_right (c := w) (Nat.le_add_right ([] : List Bool).length bs0.length)
          exact nwP_safe hw0 nwRegs_regC_rZ c0 (fits_mono hfit (by rw [hoff]; omega)) (fits_mono hfit (by omega)))
        (fun _ _ => by simp [nwP, InstrsTouchedBelow, InstrTouchedBelow])
      obtain ⟨m1, rWR1, rONE1, rZ1, rC1, rSB1, rR1, rHp1, -⟩ := nwP_facts (w := w) nwRegs_regC_rZ c0
      have h1 := detBT_seq hD1 hDd
        (fun c _ ec _ => by
          subst c; obtain ⟨hoff, -, hW, hin, -, -, hfit⟩ := hpre; rw [hplen, List.length_append] at hin
          have hdiv := div_le_wordsFor (w := w) (([] : List Bool).length + bs0.length)
          have hsp := div_split hw0 ([] : List Bool).length bs0.length
          have hmod := Nat.mod_lt ([] : List Bool).length hw0
          have h2 := Nat.div_le_div_right (c := w) (Nat.le_add_right ([] : List Bool).length bs0.length)
          rw [hoff] at rC1 rSB1
          exact ⟨hw0, rONE1, rZ1, rWR1, by rw [m1, rC1, rSB1]; exact bitsAt_norm hw0 (bitsAt_of_packBits_append hw0 hW),
            by rw [rC1, rSB1, rR1]; simp at hin hdiv hsp hmod h2 ⊢; omega, by rw [rR1, rHp1]; omega,
            by rw [rC1, rSB1]; simp; exact fits_mono hfit (by omega), by rw [rHp1]; exact fits_mono hfit (by omega)⟩)
        (fun _ _ _ => le_rfl) (fun c _ ec _ => by subst c; rw [rHp1, hB₀]; omega)
      have hL := detBT_straight (spec := spec) (w := w) (M := M) (p := p) [.load regX rR] _
        (Pre := fun d => d.data.regs rR = c0.data.regs regHp + 1) (B := fun _ => B₀) hbL
        (fun _ _ => by simp [SafeAll, Safe]) (fun _ hR' => by simp [InstrsTouchedBelow, InstrTouchedBelow, hR', hB₀]; omega)
      have h2 := detBT_seq h1 hL (fun c _ ec ⟨_, _, _, _, regsD⟩ => by subst c; exact (regsD rR (by decide) (by decide)).trans rR1)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      exact ⟨_, DetBT.len_eq (h2.mono (fun _ e => e) (fun _ _ _ _ _ => trivial) (fun _ _ _ => le_rfl) (by simp [nwP]; omega)) (by simp [nwP])⟩))
  exact (blockExitsTouched_seq_of_left hS1 hT1 hnwDetBT'.toBlockExitsTouched (fun _ _ _ => le_rfl) (by
    rintro c _ _ ⟨hm, hpk, h0, hHB, hF⟩ _ h'; rw [h']
    obtain ⟨hC, hTr, hZ0, hHp, -, hmem⟩ := Computational.Proofs.WordRAM.Native.DesSlope.desPrologueN_exec c
    refine ⟨⟨hZ0, by rw [hTr, hm 0 (by omega)]; rfl, fun k hk => by
        simp only [List.nil_append] at hk ⊢; rw [hmem, hC, Nat.add_comm, hm (k + 1) (by omega)]; simp [List.getElem?_eq_getElem hk],
      by simp only [List.nil_append]; rw [hC, hHp]; omega, h0, by rw [hHp]; exact hHB, by rw [hHp]; exact fits_mono hF (by omega)⟩,
      by rw [hHp]; omega⟩)).toBlockTouched

theorem bhQueryDes_desOKT {S : Setup} {ℓ w : Nat} {Pt : Type} [BitCodec Pt] (hw4 : 4 ≤ w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB T : Nat) (In : List Bool → (e2eTargetGameCodecSat S ℓ Pt w).Q.denote → Prop)
    (hIn : ∀ bs q, In bs q → ∃ t : (BhG S ℓ).Domain,
      bs = (bhGame S ℓ).encQ t ∧
      q = (e2eTargetGameCodecSat S ℓ Pt w).qenc t ∧
      Fits w bs.length ∧
      bhQueryTD w bs.length ≤ T)
    (hc : BlockAt p o (bhQueryDesCode S ℓ w Pt hw4 o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o bhQueryDesLen HB T
      (e2eTargetGameCodecSat S ℓ Pt w).Q In := by
  have hw0 : 0 < w := by omega
  refine ⟨bhQueryDes_desOK (spec := spec) hw4 M p o HB T In hIn hc, fun bs q hq => ?_⟩
  obtain ⟨t, rfl, rfl, hf, hTbd⟩ := hIn bs q hq
  obtain ⟨n, t0, hbd, hNodeBT⟩ := bhQueryNode_BT (Pt := Pt) hw4 (spec := spec) M p t hf
  have hT12 := desPrologueN_plus_desNode_touched (bhQueryNode S ℓ w Pt hw4) hw0 M p o HB T
    (212 * ((bhGame S ℓ).encQ t).length + w + 2115) ((bhGame S ℓ).encQ t) n t0
    (by omega) (le_trans (by unfold bhQueryTD; omega) hTbd) (hNodeBT (o + 4 + 8)) hc
  exact @Eq.ndrec Nat (4 + (8 + (bhQueryNode S ℓ w Pt hw4).len + 1))
    (fun L => BlockTouched (spec := spec) w M p o L (DesPre w HB T ((bhGame S ℓ).encQ t)) (fun c => c.data.regs regHp + T))
    hT12 bhQueryDesLen (bhQueryNode_len_eq' S ℓ w Pt hw4)

end BhQueryDeserializer

/-! ## 3. Glue Helpers & Closed Phase-Level `ramRunPhase` Touched Bounds (`CompGameDesSer`) -/

section CompPhaseTouched

@[simp] theorem pairQLoadCode_isSimpleAll (dst qSlot : Nat) : isSimpleAll (pairQLoadCode dst qSlot) = true := rfl
@[simp] theorem preQLoadCode_isSimpleAll (dst : Nat) : isSimpleAll (preQLoadCode dst) = true := rfl
@[simp] theorem preQLoadSaveCode_isSimpleAll (dst : Nat) : isSimpleAll (preQLoadSaveCode dst) = true := rfl
@[simp] theorem resQGlue_isSimpleAll (FB : Nat) : isSimpleAll (resQGlue FB) = true := rfl

theorem pairQLoadCode_instrsTouchedBelow (dst qSlot B : Nat) (c : RAMCfg numRegs)
    (hq : c.data.regs regFp + qSlot < B) (hd : c.data.regs regFp + dst < B)
    (hp : c.data.mem (c.data.regs regFp + dst) + 1 < B) (hhp : c.data.regs regHp + 1 < B) :
    InstrsTouchedBelow B (pairQLoadCode dst qSlot) c := by
  simp [pairQLoadCode, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set, Function.update,
    RAMBinOp.eval, regFp, regHp, regX, regC, regT, regSt, rI, rN, rD] at hq hd hp hhp ⊢; omega

theorem preQLoadCode_instrsTouchedBelow (dst B : Nat) (c : RAMCfg numRegs)
    (hf1 : c.data.regs regFp + 1 < B) (hd : c.data.regs regFp + dst < B)
    (hp : c.data.mem (c.data.regs regFp + dst) + 1 < B)
    (hq : c.data.mem (c.data.mem (c.data.regs regFp + dst) + 1) + 1 < B)
    (hhp : c.data.regs regHp + 3 < B) :
    InstrsTouchedBelow B (preQLoadCode dst) c := by
  simp [preQLoadCode, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set, Function.update,
    RAMBinOp.eval, regFp, regHp, regX, regC, regT, regSt, rI, rN, rSB, rD] at hf1 hd hp hq hhp ⊢; omega

theorem preQLoadSaveCode_instrsTouchedBelow {HB : Nat} (dst B : Nat) (c : RAMCfg numRegs)
    (hfHB : c.data.regs regFp + 2 < HB) (hHBB : HB ≤ B)
    (hd : c.data.regs regFp + dst < B) (hdst3 : 3 ≤ dst)
    (hpHB : HB ≤ c.data.mem (c.data.regs regFp + dst))
    (hp : c.data.mem (c.data.regs regFp + dst) + 1 < B)
    (_hqHB : HB ≤ c.data.mem (c.data.mem (c.data.regs regFp + dst) + 1))
    (hq : c.data.mem (c.data.mem (c.data.regs regFp + dst) + 1) + 1 < B)
    (hhp : c.data.regs regHp + 3 < B) :
    InstrsTouchedBelow B (preQLoadSaveCode dst) c := by
  let save5 : List (RAMInstr numRegs) :=
    [.const regT 1, .bin .add rD regFp regT, .load rI rD, .bin .add rD rD regT, .store rD rI]
  change InstrsTouchedBelow B (save5 ++ preQLoadCode dst) c
  rw [Basic.instrsTouchedBelow_append]
  refine ⟨by simp [save5, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set, Function.update, RAMBinOp.eval, regFp, regT, rI, rD] at hfHB hHBB ⊢; omega, ?_⟩
  have hm : (execs save5 c).data.mem = Function.update c.data.mem (c.data.regs regFp + 2) (c.data.mem (c.data.regs regFp + 1)) := by
    simp +decide [save5, exec, RAMData.set, Function.update, RAMBinOp.eval, regFp, regT, rI, rD]
  have hdst_eq : (execs save5 c).data.mem (c.data.regs regFp + dst) = c.data.mem (c.data.regs regFp + dst) := by rw [hm, Function.update_of_ne (by omega)]
  have hp1_eq : (execs save5 c).data.mem (c.data.mem (c.data.regs regFp + dst) + 1) = c.data.mem (c.data.mem (c.data.regs regFp + dst) + 1) := by rw [hm, Function.update_of_ne (by omega)]
  exact preQLoadCode_instrsTouchedBelow dst B (execs save5 c) (by change c.data.regs regFp + 1 < B; omega) hd
    (by change (execs save5 c).data.mem (c.data.regs regFp + dst) + 1 < B; rw [hdst_eq]; exact hp)
    (by change (execs save5 c).data.mem ((execs save5 c).data.mem (c.data.regs regFp + dst) + 1) + 1 < B; rw [hdst_eq, hp1_eq]; exact hq) hhp

theorem resQGlue_instrsTouchedBelow (FB B : Nat) (c : RAMCfg numRegs)
    (hst : c.data.regs regSt + 1 < B) (hFB : FB + 3 < B) :
    InstrsTouchedBelow B (resQGlue FB) c := by
  let hd4 : List (RAMInstr numRegs) := [.const regFp FB, .const regLen 2, .bin .add rD regFp regLen, .load rI rD]
  let tl3 : List (RAMInstr numRegs) := [.const regLen 3, .bin .add rD regFp regLen, .store rD rI]
  change InstrsTouchedBelow B (hd4 ++ resGlue FB ++ tl3) c
  rw [List.append_assoc, Basic.instrsTouchedBelow_append, Basic.instrsTouchedBelow_append]
  refine ⟨by simp [hd4, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set, Function.update, RAMBinOp.eval, regFp, regLen, rD] at hFB ⊢; omega,
    resGlue_instrsTouchedBelow FB B (execs hd4 c) hst (by omega), ?_⟩
  have hfp' : (execs (resGlue FB) (execs hd4 c)).data.regs regFp = FB := (resGlue_exec FB (execs hd4 c)).1
  simp [tl3, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set, Function.update, RAMBinOp.eval, regFp, regLen, rD, hfp'] at hfp' hFB ⊢; omega

private theorem upd2_apply' (m : Nat → Nat) (a b hp : Nat) :
    let m' := Function.update (Function.update m hp a) (hp + 1) b
    m' hp = a ∧ m' (hp + 1) = b ∧ ∀ z, z < hp → m' z = m z :=
  ⟨by rw [Function.update_of_ne (by omega), Function.update_self], by simp,
   fun z hz => by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]⟩

private theorem upd4_apply' (m : Nat → Nat) (a b c d hp : Nat) :
    let m' := Function.update (Function.update (Function.update (Function.update m hp a) (hp + 1) b) (hp + 2) c) (hp + 3) d
    m' hp = a ∧ m' (hp + 1) = b ∧ m' (hp + 2) = c ∧ m' (hp + 3) = d ∧ ∀ z, z < hp → m' z = m z :=
  ⟨by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self],
   by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self],
   by rw [Function.update_of_ne (by omega), Function.update_self], by simp,
   fun z hz => by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]⟩

private theorem blockAt_phase5 {p a b body ld suf : RAMProgram numRegs} {la lb lB lL : Nat}
    (h0 : BlockAt p 0 (a ++ (b ++ (body ++ (ld ++ (suf ++ [.halt regOut regLen]))))))
    (ha : a.length = la) (hb : b.length = lb) (hB : body.length = lB) (hL : ld.length = lL) :
    BlockAt p 0 a ∧ BlockAt p la b ∧ BlockAt p (la + lb + lB) ld ∧ BlockAt p (la + lb + lB + lL) suf := by
  have h1 := blockAt_cons_right h0 (o' := la) (by simp [ha])
  have h2 := blockAt_cons_right h1 (o' := la + lb) (by simp [hb])
  have h3 := blockAt_cons_right h2 (o' := la + lb + lB) (by simp [hB])
  have h4 := blockAt_cons_right h3 (o' := la + lb + lB + lL) (by simp [hL])
  exact ⟨h0.left, h1.left, h3.left, h4.left⟩

private theorem desResQGlue_prefix_spec_touched {S₀ : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {p : RAMProgram numRegs} {lP lD FB HB Hm tD tB B : Nat} (hlP : lP = lD + 18)
    {Yt Qt : Ty S₀} {InD : List Bool → Yt.denote → Prop} {bs : List Bool} {y : Yt.denote} {q : Qt.denote}
    {c₀ : RAMCfg numRegs} (hpc0 : c₀.pc = 0)
    (hDes : DesOKT (spec := spec) w M enc p 0 lD HB tD Yt InD) (hres : BlockAt p lD (resQGlue FB))
    (hFB_fit : Fits w (FB + 3)) (hSt_fit : Fits w (c₀.data.regs regSt + 1))
    (hSt_lt : c₀.data.regs regSt + 1 < c₀.data.regs regHp) (hSt_ge : HB ≤ c₀.data.regs regSt)
    (hFB : FB + 4 ≤ HB) (hy : InD bs y)
    (hq0 : Repr w enc HB (c₀.data.regs regHp) c₀.data.mem Qt q (c₀.data.mem (FB + 2)))
    (hDpre : DesPre w HB tD bs c₀) (hHm : c₀.data.regs regHp + tD + tB ≤ Hm) (hB : Hm ≤ B) :
    ∃ (tP' : Nat) (gP' : RAMCfg numRegs → RAMCfg numRegs),
      BlockSpec (spec := spec) w M p 0 lP (fun c => c = c₀) (fun _ _ => True) tP' (fun c => pure (some (gP' c))) ∧
      BlockTouched (spec := spec) w M p 0 lP (fun c => c = c₀) (fun _ => B) ∧
      (gP' c₀).data.regs regHp + tB ≤ B ∧ (gP' c₀).data.regs regFp = FB ∧
      (HB ≤ (gP' c₀).data.regs regHp ∧ (gP' c₀).data.regs regHp + tB ≤ Hm ∧
        Repr w enc HB ((gP' c₀).data.regs regHp) (gP' c₀).data.mem Qt q ((gP' c₀).data.mem (FB + 3))) := by
  subst hlP; have hHB_c0 := hDpre.2.2.2.1; obtain ⟨gD, hSD⟩ := hDes.1 bs y hy
  have hSD0 := block_mono hSD (Pre' := fun c => c = c₀) (fun c _ h => h ▸ hDpre) (fun _ _ _ _ _ h => h) le_rfl
  have hTD0 := (hDes.2 bs y hy).mono (Pre' := fun c => c = c₀) (B' := fun _ => B) (fun c _ h => h ▸ hDpre) (fun c _ h => by subst h; omega)
  have hG := straight_spec (spec := spec) w M p (resQGlue FB) (0 + lD) (by simpa using hres)
  have hlenG : (resQGlue FB).length = 18 := rfl; rw [hlenG] at hG
  have hSpec := det_seq (o := 0) hSD0 (block_mono hG (Pre' := fun cD => cD.data.regs regSt = c₀.data.regs regSt)
    (fun cD _ hst => resQGlue_safe w FB cD hFB_fit (hst ▸ hSt_fit)) (fun _ _ _ _ _ h => h) le_rfl) (by rintro c - rfl - ⟨_, _, _, _, hst⟩; exact hst)
  have hT2 : BlockExitsTouched (spec := spec) w M p (0 + lD) 18 (fun cD => cD.data.regs regSt = c₀.data.regs regSt) (fun _ => B) := by
    simpa [hlenG] using simple_blockExitsTouched (resQGlue FB) (by simpa using hres) (resQGlue_isSimpleAll FB)
      (fun cD _ hst => resQGlue_instrsTouchedBelow FB B cD (by rw [hst]; omega) (by omega))
  have hT := (blockExitsTouched_seq_of_left hSD0 hTD0 hT2 (fun _ _ _ => le_rfl) (by rintro c _ _ rfl _ ⟨_, _, _, _, hst⟩; exact ⟨hst, le_rfl⟩)).toBlockTouched
  obtain ⟨_, _, hD1, hD2, hDm, hDst⟩ := det_post hSD0 hpc0 rfl
  obtain ⟨e1, e2, e3⟩ := resQGlue_exec FB (gD c₀)
  rw [hDst, hDm (FB + 2) (by omega), hDm _ (by omega), hDm _ (by omega)] at e3
  obtain ⟨_, _, _, u3, _⟩ := upd4_apply' (gD c₀).data.mem (c₀.data.mem (c₀.data.regs regSt + 1)) (c₀.data.mem (c₀.data.regs regSt)) ((gD c₀).data.regs regX) (c₀.data.mem (FB + 2)) FB
  have hag : AgreeOn HB (c₀.data.regs regHp) c₀.data.mem (execs (resQGlue FB) (gD c₀)).data.mem := fun a ha1 ha2 => by
    rw [e3, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hDm a ha2]
  exact ⟨tD + 18, fun c => execs (resQGlue FB) (gD c), block_mono hSpec (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl,
    hT, by dsimp only; rw [e2]; omega, e1, ⟨by dsimp only; rw [e2]; omega, by dsimp only; rw [e2]; omega, by rw [e2, show (execs (resQGlue FB) (gD c₀)).data.mem (FB + 3) = c₀.data.mem (FB + 2) by rw [e3]; exact u3]; exact Repr_transfer w enc hag hD1 Qt q _ hq0⟩⟩

/-- Shared `pairQLoadCode dst qSlot ++ natSerSufS 2 (bhRespPairSer ...)` suffix combinator
(reused by both `compHandlePC_touched_where` at `qSlot = 1` and `compResPairPC_touched_where` at `qSlot = 3`). -/
private theorem pairQLoad_suf {S : Setup} {ℓ w B : Nat} {Pt : Type} [BitCodec Pt]
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros}
    {p : RAMProgram numRegs} {o lS lH tH FB HB dst room Hm tS qSlot : Nat} {σ : Ty (atomicSig ℓ Pt)}
    {qt : (e2eTargetGameCodecSat S ℓ Pt w).Q.denote} {gH : RAMCfg numRegs → RAMCfg numRegs}
    (hlS : lS = 14 + lH) (hB : Hm + tS ≤ B) (hWH : Fits w (Hm + tS)) (hFB : FB + dst + room ≤ HB)
    (hqSlot : qSlot < dst) (hHB_Hm : HB ≤ Hm)
    (hld : BlockAt p o (pairQLoadCode dst qSlot))
    (hH_sp : BlockSpec (spec := spec) w M p (o + 14) lH
      (fun c => ∃ u, (u.1 = qt ∧ 2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time u + 5) ≤ tS) ∧
        NatSerHaltPreS w (aEnc ℓ Pt) 2 0 Hm tS (.prod (e2eTargetGameCodecSat S ℓ Pt w).Q (e2eTargetGameCodecSat S ℓ Pt w).R) u c)
      (fun _ c' => c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ B) tH (fun c => pure (some (gH c))))
    (hH_tch : BlockTouched (spec := spec) w M p (o + 14) lH
      (fun c => ∃ u, (u.1 = qt ∧ 2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time u + 5) ≤ tS) ∧
        NatSerHaltPreS w (aEnc ℓ Pt) 2 0 Hm tS (.prod (e2eTargetGameCodecSat S ℓ Pt w).Q (e2eTargetGameCodecSat S ℓ Pt w).R) u c)
      (fun _ => B)) :
    ∃ (tS' : Nat) (gS' : RAMCfg numRegs → RAMCfg numRegs),
      BlockSpec (spec := spec) w M p o lS
        (fun c => 0 < c.data.regs regHp ∧ c.data.regs regFp = FB ∧
          Repr w (aEnc ℓ Pt) 0 (c.data.regs regHp) c.data.mem (e2eTargetGameCodecSat S ℓ Pt w).Q qt (c.data.mem (FB + qSlot)) ∧
          ∃ v : (Ty.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ).denote,
            (2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time (qt, v.1) + 5) ≤ tS) ∧
            Repr w (aEnc ℓ Pt) 0 (c.data.regs regHp) c.data.mem (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ) v (c.data.mem (FB + dst)) ∧
            c.data.regs regHp ≤ Hm)
        (fun _ _ => True) tS' (fun c => pure (some (gS' c))) ∧
      BlockTouched (spec := spec) w M p o lS
        (fun c => 0 < c.data.regs regHp ∧ c.data.regs regFp = FB ∧
          Repr w (aEnc ℓ Pt) 0 (c.data.regs regHp) c.data.mem (e2eTargetGameCodecSat S ℓ Pt w).Q qt (c.data.mem (FB + qSlot)) ∧
          ∃ v : (Ty.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ).denote,
            (2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time (qt, v.1) + 5) ≤ tS) ∧
            Repr w (aEnc ℓ Pt) 0 (c.data.regs regHp) c.data.mem (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ) v (c.data.mem (FB + dst)) ∧
            c.data.regs regHp ≤ Hm)
        (fun _ => B) ∧
      ∀ c₂, c₂.pc = o →
        (0 < c₂.data.regs regHp ∧ c₂.data.regs regFp = FB ∧
          Repr w (aEnc ℓ Pt) 0 (c₂.data.regs regHp) c₂.data.mem (e2eTargetGameCodecSat S ℓ Pt w).Q qt (c₂.data.mem (FB + qSlot)) ∧
          ∃ v : (Ty.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ).denote,
            (2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time (qt, v.1) + 5) ≤ tS) ∧
            Repr w (aEnc ℓ Pt) 0 (c₂.data.regs regHp) c₂.data.mem (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ) v (c₂.data.mem (FB + dst)) ∧
            c₂.data.regs regHp ≤ Hm) →
        (gS' c₂).data.regs regOut + wordsFor w ((gS' c₂).data.regs regLen) ≤ B := by
  have hFm : Fits w Hm := fits_mono hWH (by omega)
  refine glue_suf_spec_touched hlS (pairQLoadCode dst qSlot) rfl (pairQLoadCode_isSimpleAll dst qSlot) hld
    (fun c ⟨hhp0, hfpC, hqR, v, hvP, hr, hhpHm⟩ => ?_) hH_sp hH_tch
  obtain ⟨_, _, xp2, xrR, _⟩ := hr
  obtain ⟨g1, _, g3, _, g5⟩ := pairQLoadCode_exec dst qSlot c; rw [hfpC] at g5
  obtain ⟨u0, u1, u2⟩ := upd2_apply' c.data.mem (c.data.mem (FB + qSlot)) (c.data.mem (c.data.mem (FB + dst))) (c.data.regs regHp)
  have hagL : AgreeOn 0 (c.data.regs regHp) c.data.mem (execs (pairQLoadCode dst qSlot) c).data.mem := fun a _ ha => by rw [g5]; exact u2 a ha
  refine ⟨pairQLoadCode_safe w dst qSlot c (by rw [hfpC]; exact fits_mono hFm (by omega)) (by rw [hfpC]; exact fits_mono hFm (by omega))
      (fits_mono hFm (by omega)) (fits_mono hFm (by omega)) (by rw [hfpC]; exact fits_mono hFm (by omega)) (fits_mono hWH (by omega)),
    pairQLoadCode_instrsTouchedBelow dst qSlot B c (by rw [hfpC]; omega) (by rw [hfpC]; omega) (by rw [hfpC]; omega) (by omega),
    ⟨(qt, v.1), ⟨rfl, hvP⟩, ⟨?_, Nat.zero_le _, by rw [g3]; exact hhpHm, hWH⟩⟩⟩
  rw [g1, g3]
  exact ⟨hhp0, Nat.zero_le _, le_rfl,
    by rw [show (execs (pairQLoadCode dst qSlot) c).data.mem (c.data.regs regHp) = c.data.mem (FB + qSlot) by rw [g5]; exact u0]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ hqR,
    by rw [show (execs (pairQLoadCode dst qSlot) c).data.mem (c.data.regs regHp + 1) = c.data.mem (c.data.mem (FB + dst)) by rw [g5]; exact u1]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ xrR⟩

theorem compInitPC_touched_where {ℓ w B : Nat} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hw : 0 < w) (M : RAMMacros) (Ans : AnsPred I)
    (FB HB dst room Δ Q xMax lB tB tD tS : Nat)
    (hB : Hmax HB Δ Q + tS ≤ B)
    {σ : Ty (atomicSig ℓ Pt)} (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [.unit] (.prod .unit σ))
    (hW : NatWidthOK w HB Δ Q tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (htD : w + 25 ≤ tD) (htS : 10 ≤ tS)
    (bs : List Bool) (hbs : bs = [])
    {time : Env [.unit] → Nat} (htime : time (.cons () .nil) ≤ tB)
    (hfits : compFitsW w (aEnc ℓ Pt) Ans cm (.cons () .nil))
    (hok : CompOKGHT P w M (aEnc ℓ Pt) Ans
      (phaseProg (compInitPC ℓ w Pt hw FB HB room xMax lB tD tS dst) body)
      (compInitPC ℓ w Pt hw FB HB room xMax lB tD tS dst).pre.length lB cm [1] dst room time)
    (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg (compInitPC ℓ w Pt hw FB HB room xMax lB tD tS dst) body)
          fuel (RAMSnapshot.empty numRegs) bs) →
      ∀ a ∈ c_end.touched, a < B := by
  subst hbs; intro out c_end
  have hHB0 := hL.2.1
  have hin : InOK w HB [] := ⟨fits_mono hW.2 (by change 0 ≤ Hmax HB Δ Q + tS; omega), by
    rw [packBits_length hw]
    simp [wordsFor, show w ≠ 0 by omega, Nat.div_eq_of_lt (show w - 1 < w by omega)]; omega⟩
  exact natInitPC_touched_where P hw M (aEnc ℓ Pt) Ans FB HB dst room Δ Q xMax lB tB tD tS hB
    (unitLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl (unitSerA (ℓ := ℓ) (Pt := Pt) w []) (unitSerA_t w [])
    body hlB cm (x := ()) (fun _ => True) (fun _ _ => trivial) hW hL hΔ
    (fun _ _ => by rw [unitSerA_time]; omega) [] hin (unitLayA_layEnc ()).symm (unitLayA_layOK ()) trivial
    (by simp [unitLayA, ndesSlopeTD, laySlope, layConst]; omega) htime hfits hok fuel

theorem compHandlePC_touched_where {S : Setup} {ℓ w B : Nat} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hw4 : 4 ≤ w) (M : RAMMacros) (Ans : AnsPred I)
    (FB HB dst room Δ Q xMax lB tB tD tS : Nat)
    (hB : Hmax HB Δ Q + tS ≤ B)
    {σ : Ty (atomicSig ℓ Pt)} (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ))
    {s : σ.denote} (t : (BhG S ℓ).Domain)
    (hResp : ∀ v ∈ gsupp I Ans (wireEval cm
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
        ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, v.1) + 5) ≤ tS)
    (hW : NatWidthOK w HB Δ Q tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    {k k' : Nat} (hk : k' < k) (hkQ : k ≤ Q)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : InvN w (aEnc ℓ Pt) HB Δ Q σ k snap s)
    (hin : InOK w HB ((bhGame S ℓ).encQ t))
    (htD : bhQueryTD w ((bhGame S ℓ).encQ t).length ≤ tD)
    {time : Env [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → Nat}
    (htime : time (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) ≤ tB)
    (hfits : compFitsW w (aEnc ℓ Pt) Ans cm
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)))
    (hok : CompOKGHT P w M (aEnc ℓ Pt) Ans
      (phaseProg (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body)
      (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst).pre.length lB cm [0, 1] dst room time)
    (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body)
          fuel snap ((bhGame S ℓ).encQ t)) →
      ∀ a ∈ c_end.touched, a < B := by
  intro out c_end; have hw0 : 0 < w := by omega
  set pc := compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst with hpcDef
  set bs := (bhGame S ℓ).encQ t with hbsDef; set qt := (e2eTargetGameCodecSat S ℓ Pt w).qenc t with hqtDef
  set Hm := Hmax HB Δ Q
  obtain ⟨hdst, hHB0, hFB⟩ := hL; have hWH := hW.2; have hinv1 := hinv.1; have hinv2 := hinv.2.1
  have hk1 : (Q - k + 1) * Δ + Δ ≤ (Q - k' + 1) * Δ := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hk2 : (Q - k' + 1) * Δ ≤ (Q + 2) * Δ := Nat.mul_le_mul_right _ (by omega)
  have hHm_eq : Hm = HB + (Q + 2) * Δ := rfl; have hFm : Fits w Hm := fits_mono hWH (by omega)
  have hDS := compHandle_desSerOKV (I := I) hw4 M FB HB dst room Δ Q xMax lB tB tD tS body hlB t (fun _ _ => True)
    (fun r => 2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time (qt, r) + 5) ≤ tS)
    (fun v => v ∈ gsupp I Ans (wireEval cm (.cons s (.cons qt .nil)))) hResp hW ⟨hdst, hHB0, hFB⟩ hΔ (fun _ hr => hr) (fun _ _ => trivial) k k' hk hkQ snap s hinv hin htD
  obtain ⟨b0, b1, b3, b4⟩ := blockAt_phase5
    (show BlockAt (phaseProg pc body) 0 (bhQueryDesCode S ℓ w Pt hw4 0 ++ (stStoreCode FB ++ (body ++ (pairQLoadCode dst 1 ++
      (natSerSufS 2 (bhRespPairSer S ℓ w Pt []) (bhQueryDesLen + 5 + lB + 14) ++ [.halt regOut regLen]))))) by
      rw [hpcDef]; simp only [phaseProg, compHandlePC, List.append_assoc]; exact blockAt_whole _)
    (la := bhQueryDesLen) (lb := 5) (lB := lB) (lL := 14) (bhQueryDesCode_length _ _ _ _ _ _) (by simp [stStoreCode]) hlB (by simp [pairQLoadCode])
  have hpl : pc.pre.length = bhQueryDesLen + 5 := by simp [hpcDef, compHandlePC, bhQueryDesCode_length, stStoreCode]
  have hDesT := bhQueryDes_desOKT (spec := wireSpec I) hw4 M (phaseProg pc body) 0 HB tD (fun bs' q' => bs' = bs ∧ q' = qt)
    (fun _ _ ⟨hb, hq⟩ => ⟨t, hb, hq, hb ▸ hin.1, hb ▸ htD⟩) b0
  obtain ⟨_, _, hH_sp, hH_tch⟩ := natSerHaltST_spec (spec := wireSpec I) (HB := 0) hw0 (bhRespPairSer S ℓ w Pt [])
    (bhRespPairSer_t S ℓ w Pt []) hB (fun qr => qr.1 = qt ∧ 2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time qr + 5) ≤ tS) (fun _ h => h.2) b4
  have hSuf := pairQLoad_suf (lS := pc.suf.length) (σ := σ) (by simp [hpcDef, compHandlePC, pairQLoadCode]; omega)
    hB hWH hFB hdst (by omega) b3 hH_sp hH_tch
  rw [← hpl] at hSuf
  exact desSerOKV_touched_where P (B := B) hlB hDS (fun _ hv => hv) htime hfits hok
    (fun c₀ hload => ramLoad_touched_lt hload hsnap_tch (by rw [← hbsDef]; have := hin.2; omega))
    (PostP₀ := fun c₁ => HB ≤ c₁.data.regs regHp ∧ c₁.data.regs regHp + tB ≤ Hm ∧
      Repr w (aEnc ℓ Pt) HB (c₁.data.regs regHp) c₁.data.mem (e2eTargetGameCodecSat S ℓ Pt w).Q qt (c₁.data.mem (FB + 1))) (FB := FB)
    (fun c₀ hload => by
      rw [ramLoad_eq w HB snap bs hin (fits_mono hFm (by omega)), Option.some.injEq] at hload; subst hload
      exact desStore_prefix_spec_touched (tB := tB) (Hm := Hm) (B := B) hpl rfl hDesT b1 (fits_mono hFm (by omega)) (by omega) ⟨rfl, rfl⟩
        ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, hinv1, fits_mono hWH (by show snap.data.regs regHp + tD ≤ Hm + tS; omega)⟩
        (by show snap.data.regs regHp + tD + tB ≤ Hm; omega) (by omega))
    hSuf
    (fun hb c₁ v c₂ hfp _ ⟨hHB1, hHm1, hq1⟩ _ _ ⟨d1, d2, d3, d4, d5⟩ hv => by
      have hag : AgreeOn HB (c₁.data.regs regHp) c₁.data.mem c₂.data.mem :=
        fun a ha1 ha2 => d5 a ha2 (Or.inr (by rw [hfp]; simp only [compHandlePC]; omega))
      have hFB1_eq : c₂.data.mem (FB + 1) = c₁.data.mem (FB + 1) :=
        d5 (FB + 1) (by omega) (Or.inl (by rw [hfp]; simp only [compHandlePC]; omega))
      rw [hfp, show pc.dst = dst by rw [hpcDef]; rfl] at d4
      rw [← hqtDef] at d3
      exact ⟨by omega, by rw [d1, hfp], Repr_lower_all (Nat.zero_le HB) _ _ _ (by rw [hFB1_eq]; exact Repr_transfer w (aEnc ℓ Pt) hag d2 _ _ _ hq1),
        v, hResp v hv, Repr_lower_all (Nat.zero_le hb) _ _ _ d4, by omega⟩) fuel

theorem compFinishPC_touched_where {ℓ w B : Nat} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hw : 0 < w) (M : RAMMacros) (Ans : AnsPred I)
    (FB HB dst room Δ Q xMax lB tB tD tS : Nat)
    (hB : Hmax HB Δ Q + tS ≤ B)
    {σ : Ty (atomicSig ℓ Pt)} (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, .bool] .bool)
    {s : σ.denote} {b : Bool} {k : Nat} (hkQ : k ≤ Q)
    (hW : NatWidthOK w HB Δ Q tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (htD : w + 50 ≤ tD) (htS : 23 ≤ tS)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : InvN w (aEnc ℓ Pt) HB Δ Q σ k snap s)
    (bs : List Bool) (hbs : bs = (nativeWire false).encode b) (hin : InOK w HB bs)
    {time : Env [σ, .bool] → Nat} (htime : time (.cons s (.cons b .nil)) ≤ tB)
    (hfits : compFitsW w (aEnc ℓ Pt) Ans cm (.cons s (.cons b .nil)))
    (hok : CompOKGHT P w M (aEnc ℓ Pt) Ans
      (phaseProg (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst) body)
      (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst).pre.length lB cm [0, 1] dst room time)
    (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst) body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  subst hbs; intro out c_end
  have hbs1 : ((nativeWire false).encode b).length = 1 := by cases b <;> rfl
  exact natFinishPC_touched_where P hw M (aEnc ℓ Pt) Ans FB HB dst room Δ Q xMax lB tB tD tS hB
    (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl (boolSerA (ℓ := ℓ) (Pt := Pt) w []) (boolSerA_t w [])
    body hlB cm (s := s) (b := b) (fun _ => True) (fun _ _ => trivial) hW hL hΔ
    (fun o _ => by rw [boolSerA_time]; omega) hkQ snap hsnap_tch hinv _ hin (boolLayA_layEnc b).symm
    (boolLayA_layOK b) trivial (by rw [hbs1]; simp [boolLayA, ndesSlopeTD, laySlope, layConst]; omega) htime hfits hok fuel

theorem compPreSaveQPC_touched_where {S : Setup} {ℓ w B : Nat} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hw4 : 4 ≤ w) (M : RAMMacros) (Ans : AnsPred I)
    (R : TwoStageCostedReduction O I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (FB HB dst room Δ q₁ q₂ xMax lB tB tD tS : Nat)
    (hB : Hmax HB Δ (q₁ + q₂ + 1) + tS ≤ B)
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    {t : (BhG S ℓ).Domain} {n : Nat} (hn : n < q₁) {s : R.σ.denote}
    (hResp : ∀ r s',
      .inl (r, s') ∈ gsupp I Ans (wireEval R.handlePre
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) →
      4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time
        (.inl ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r)) + 5) ≤ tS)
    (htSR : 37250 ≤ tS)
    (hW : NatWidthOK w HB Δ (q₁ + q₂ + 1) tS) (hL : LayoutOK FB HB dst room)
    (hdst3 : 3 ≤ dst) (hΔ : tD + tB ≤ Δ)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : Inv1N w (aEnc ℓ Pt) HB Δ q₁ q₂ R.σ (n + 1) snap s)
    (hin : InOK w HB ((bhGame S ℓ).encQ t))
    (htD : bhQueryTD w ((bhGame S ℓ).encQ t).length ≤ tD)
    {time : Env [R.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → Nat}
    (htime : time (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) ≤ tB)
    (hfits : compFitsW w (aEnc ℓ Pt) Ans R.handlePre
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)))
    (hok : CompOKGHT P w M (aEnc ℓ Pt) Ans
      (phaseProg (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body)
      (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst).pre.length lB R.handlePre [0, 1]
      dst room time)
    (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body)
          fuel snap ((bhGame S ℓ).encQ t)) →
      ∀ a ∈ c_end.touched, a < B := by
  intro out c_end; have hw0 : 0 < w := by omega
  set Q := q₁ + q₂ + 1; set pc := compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst with hpcDef
  set bs := (bhGame S ℓ).encQ t with hbsDef; set qt := (e2eTargetGameCodecSat S ℓ Pt w).qenc t with hqtDef
  set Hm := Hmax HB Δ Q
  obtain ⟨hdst, hHB0, hFB⟩ := hL; have hWH := hW.2; have hinv1 := hinv.1
  have hinv2 : snap.data.regs regHp ≤ HB + (Q - (n + 1 + q₂ + 1) + 1) * Δ := hinv.2.1
  have hk1a : (Q - (n + 1 + q₂ + 1) + 1) * Δ + Δ ≤ (Q - (n + q₂ + 1) + 1) * Δ := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hk1b : (Q - (n + q₂ + 1) + 1) * Δ ≤ (Q + 2) * Δ := Nat.mul_le_mul_right _ (by omega)
  have hHm_eq : Hm = HB + (Q + 2) * Δ := rfl; have hFm : Fits w Hm := fits_mono hWH (by omega)
  have hDS := compPreSaveQ_dsPre (I := I) hw4 M Ans R (prefixWire S ℓ Pt).cCh rfl FB HB dst room Δ q₁ q₂ xMax lB tB tD tS body hlB hn hResp htSR hW ⟨hdst, hHB0, hFB⟩ hdst3 hΔ hinv hin htD
  obtain ⟨b0, b1, b3, b4⟩ := blockAt_phase5
    (show BlockAt (phaseProg pc body) 0 (bhQueryDesCode S ℓ w Pt hw4 0 ++ (stStoreCode FB ++ (body ++ (preQLoadSaveCode dst ++
      (natSerSufS 4 (compPreSumSer S ℓ w Pt) (bhQueryDesLen + 5 + lB + 25) ++ [.halt regOut regLen]))))) by
      rw [hpcDef]; simp only [phaseProg, compPreSaveQPC, List.append_assoc]; exact blockAt_whole _)
    (la := bhQueryDesLen) (lb := 5) (lB := lB) (lL := 25) (bhQueryDesCode_length _ _ _ _ _ _) (by simp [stStoreCode]) hlB (by simp [preQLoadSaveCode, preQLoadCode])
  have hpl : pc.pre.length = bhQueryDesLen + 5 := by simp [hpcDef, compPreSaveQPC, bhQueryDesCode_length, stStoreCode]
  have hsl : pc.suf.length = 25 + (natSerSufS 4 (compPreSumSer S ℓ w Pt) (bhQueryDesLen + 5 + lB + 25)).length := by
    simp [hpcDef, compPreSaveQPC, preQLoadSaveCode, preQLoadCode]; omega
  have hDesT := bhQueryDes_desOKT (spec := wireSpec I) hw4 M (phaseProg pc body) 0 HB tD (fun bs' q' => bs' = bs ∧ q' = qt)
    (fun _ _ ⟨hb, hq⟩ => ⟨t, hb, hq, hb ▸ hin.1, hb ▸ htD⟩) b0
  let SumT := Ty.sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).Q (e2eTargetGameCodecSat S ℓ Pt w).R)
    (.prod (e2eTargetGameCodecSat S ℓ Pt w).Q (prefixCtxT (ℓ := ℓ) (Pt := Pt)))
  let PserS : SumT.denote → Prop
    | .inl (q, r) => q = qt ∧ 4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time (.inl (q, r)) + 5) ≤ tS
    | .inr _ => True
  obtain ⟨_, _, hH_sp, hH_tch⟩ := natSerHaltST_spec (spec := wireSpec I) (HB := 0) hw0 (compPreSumSer S ℓ w Pt)
    (compPreSumSer_t S ℓ w Pt) hB PserS
    (by rintro (⟨_, _⟩ | ⟨q, ctx⟩) hu; exact hu.2; exact le_trans (compPreSumSer_inr_tS_le S ℓ w Pt q ctx) htSR) b4
  exact desSerOKG_touched_where P (B := B) hlB hDS htime hfits hok
    (fun c₀ hload => ramLoad_touched_lt hload hsnap_tch (by rw [← hbsDef]; have := hin.2; omega))
    (PostP₀ := fun c₁ => HB ≤ c₁.data.regs regHp ∧ c₁.data.regs regHp + tB ≤ Hm ∧
      Repr w (aEnc ℓ Pt) HB (c₁.data.regs regHp) c₁.data.mem (e2eTargetGameCodecSat S ℓ Pt w).Q qt (c₁.data.mem (FB + 1))) (FB := FB)
    (fun c₀ hload => by
      rw [ramLoad_eq w HB snap bs hin (fits_mono hFm (by omega)), Option.some.injEq] at hload; subst hload
      exact desStore_prefix_spec_touched (tB := tB) (Hm := Hm) (B := B) hpl rfl hDesT b1 (fits_mono hFm (by omega)) (by omega) ⟨rfl, rfl⟩
        ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, hinv1, fits_mono hWH (by show snap.data.regs regHp + tD ≤ Hm + tS; omega)⟩
        (by show snap.data.regs regHp + tD + tB ≤ Hm; omega) (by omega))
    (by
      rw [hpl]
      refine glue_suf_spec_touched hsl (preQLoadSaveCode dst) rfl (preQLoadSaveCode_isSimpleAll dst) b3
        (PreL := fun c => c.data.regs regFp = FB ∧
          Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem (e2eTargetGameCodecSat S ℓ Pt w).Q qt (c.data.mem (FB + 1)) ∧
          ∃ (hb_b : Nat) (v : (Ty.sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R R.σ) (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod R.π R.σ))).denote),
            FB + dst ≤ hb_b ∧ hb_b ≤ Hm ∧ (∀ r s', v = .inl (r, s') → PserS (.inl (qt, r))) ∧
            Repr w (aEnc ℓ Pt) hb_b (c.data.regs regHp) c.data.mem
              (.sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R R.σ) (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod R.π R.σ))) v (c.data.mem (FB + dst)) ∧
            c.data.regs regHp ≤ Hm)
        (fun c ⟨hfpC, hqR, hb_b, v, hFB_hb, hhb_Hm, hvP, hr_hb, hhpHm⟩ => ?_) hH_sp hH_tch
      obtain ⟨g1, _, g3, _, g5⟩ := preQLoadSaveCode_exec dst c; rw [hfpC] at g5
      set m1 := Function.update c.data.mem (FB + 2) (c.data.mem (FB + 1)) with hm1Def
      have hm1_ge : ∀ a, hb_b ≤ a → m1 a = c.data.mem a := fun a _ => by rw [hm1Def, Function.update_of_ne (by omega)]
      have hm1_dst : m1 (FB + dst) = c.data.mem (FB + dst) := by rw [hm1Def, Function.update_of_ne (by omega)]
      obtain ⟨u0, u1, u2, u3, u4⟩ := upd4_apply' m1 (m1 (FB + 1)) (m1 (m1 (m1 (FB + dst) + 1))) (m1 (m1 (FB + dst))) (c.data.regs regHp) (c.data.regs regHp)
      have hagL_HB : AgreeOn HB (c.data.regs regHp) c.data.mem (execs (preQLoadSaveCode dst) c).data.mem :=
        fun a ha1 ha2 => by rw [g5, u4 a ha2, hm1Def, Function.update_of_ne (by omega)]
      have hagL_hb : AgreeOn hb_b (c.data.regs regHp) c.data.mem (execs (preQLoadSaveCode dst) c).data.mem :=
        fun a ha1 ha2 => by rw [g5, u4 a ha2, hm1_ge a ha1]
      have hqR_0 := Repr_lower_all (Nat.zero_le HB) _ _ _ (Repr_transfer w (aEnc ℓ Pt) hagL_HB (show c.data.regs regHp ≤ c.data.regs regHp + 4 by omega) _ _ _ hqR)
      have hm0 : (execs (preQLoadSaveCode dst) c).data.mem (c.data.regs regHp) = c.data.mem (FB + 1) := by rw [g5, u0, hm1Def, Function.update_of_ne (by omega)]
      have hm1 : (execs (preQLoadSaveCode dst) c).data.mem (c.data.regs regHp + 1) = m1 (m1 (m1 (FB + dst) + 1)) := by rw [g5, u1]
      have hm2 : (execs (preQLoadSaveCode dst) c).data.mem (c.data.regs regHp + 2) = m1 (m1 (FB + dst)) := by rw [g5, u2]
      have hm3 : (execs (preQLoadSaveCode dst) c).data.mem (c.data.regs regHp + 3) = c.data.regs regHp := by rw [g5, u3]
      rcases v with ⟨r, s'⟩ | ⟨ctx, pv, s'⟩ <;>
      · obtain ⟨_, p0_hb, p2, ptag, _, q0_hb, q2, hPay_hb, _⟩ := hr_hb
        have hq_m1 : m1 (m1 (FB + dst) + 1) = c.data.mem (c.data.mem (FB + dst) + 1) := by rw [hm1_dst, hm1_ge _ (by omega)]
        have hpay_m1 : m1 (m1 (m1 (FB + dst) + 1)) = c.data.mem (c.data.mem (c.data.mem (FB + dst) + 1)) := by rw [hq_m1, hm1_ge _ (by omega)]
        have htag_m1 : m1 (m1 (FB + dst)) = c.data.mem (c.data.mem (FB + dst)) := by rw [hm1_dst, hm1_ge _ (by omega)]
        refine ⟨preQLoadSaveCode_safe w dst c (fits_mono hFm (by omega)) hdst3 (by rw [hfpC]; exact fits_mono hFm (by omega))
            (by rw [hfpC]; exact fits_mono hFm (by omega)) (by rw [hfpC]; omega) (by rw [hfpC]; exact fits_mono hFm (by omega))
            (by rw [hfpC]; exact fits_mono hFm (by omega)) (fits_mono hWH (by omega)),
          preQLoadSaveCode_instrsTouchedBelow (HB := hb_b) dst B c (by rw [hfpC]; omega) (by omega) (by rw [hfpC]; omega) hdst3
            (by rw [hfpC]; exact p0_hb) (by rw [hfpC]; omega) (by rw [hfpC]; exact q0_hb) (by rw [hfpC]; omega) (by omega),
          ?_, ?_, ⟨?_, Nat.zero_le _, by rw [g3]; exact hhpHm, hWH⟩⟩
        · first | exact .inl (qt, r) | exact .inr (qt, ctx)
        · first | exact hvP r s' rfl | exact trivial
        · rw [g1, g3]; refine ⟨by omega, Nat.zero_le _, le_rfl, by rw [hm2, htag_m1, ptag], ?_⟩
          rw [show c.data.regs regHp + 2 + 1 = c.data.regs regHp + 3 by omega, hm3]
          exact ⟨by omega, Nat.zero_le _, by omega, by rw [hm0]; exact hqR_0,
            by rw [hm1, hpay_m1]; exact Repr_lower_all (Nat.zero_le hb_b) _ _ _ (Repr_transfer w (aEnc ℓ Pt) hagL_hb (show c.data.regs regHp ≤ c.data.regs regHp + 4 by omega) _ _ _ hPay_hb)⟩)
    (fun hb c₁ v c₂ hfp _ ⟨hHB1, hHm1, hq1⟩ ⟨_, _, _, hFP_hb, hhb_hp, _, _⟩ _ ⟨d1, d2, d3, d4, d5⟩ hv => by
      have hag : AgreeOn HB (c₁.data.regs regHp) c₁.data.mem c₂.data.mem :=
        fun a ha1 ha2 => d5 a ha2 (Or.inr (by rw [hfp]; simp only [compPreSaveQPC]; omega))
      have hFB1_eq : c₂.data.mem (FB + 1) = c₁.data.mem (FB + 1) :=
        d5 (FB + 1) (by omega) (Or.inl (by rw [hfp]; simp only [compPreSaveQPC]; omega))
      rw [hfp, show pc.dst = dst by rw [hpcDef]; rfl] at d4
      rw [hfp, show pc.dst = dst by rw [hpcDef]; rfl, show pc.room = room by rw [hpcDef]; rfl] at hFP_hb
      rw [← hqtDef] at d3
      exact ⟨by rw [d1, hfp], by rw [hFB1_eq]; exact Repr_transfer w (aEnc ℓ Pt) hag d2 _ _ _ hq1,
        hb, v, by omega, by omega, fun r s' hvEq => ⟨rfl, hResp r s' (hvEq ▸ hv)⟩, d4, by omega⟩) fuel

theorem compCdPC_touched_where {ℓ w B : Nat} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hw : 0 < w) (M : RAMMacros) (Ans : AnsPred I)
    (FB HB dst room Δ Q xMax lB tB tD tS : Nat)
    (hB : Hmax HB Δ Q + tS ≤ B)
    {σ : Ty (atomicSig ℓ Pt)} (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, .bool] (prefixCtxT (ℓ := ℓ) (Pt := Pt)))
    {s : σ.denote} {b : Bool} {k k' : Nat} (hk : k' < k) (hkQ : k ≤ Q)
    (hW : NatWidthOK w HB Δ Q tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (htD : w + 50 ≤ tD) (htS : 37210 ≤ tS)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : InvN w (aEnc ℓ Pt) HB Δ Q σ k snap s)
    (bs : List Bool) (hbs : bs = (nativeWire false).encode b) (hin : InOK w HB bs)
    {time : Env [σ, .bool] → Nat} (htime : time (.cons s (.cons b .nil)) ≤ tB)
    (hfits : compFitsW w (aEnc ℓ Pt) Ans cm (.cons s (.cons b .nil)))
    (hok : CompOKGHT P w M (aEnc ℓ Pt) Ans
      (phaseProg (compCdPC ℓ w Pt hw FB room xMax lB tD tS dst) body)
      (compCdPC ℓ w Pt hw FB room xMax lB tD tS dst).pre.length lB cm [0, 1] dst room time)
    (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg (compCdPC ℓ w Pt hw FB room xMax lB tD tS dst) body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  subst hbs; intro out c_end
  have hbs1 : ((nativeWire false).encode b).length = 1 := by cases b <;> rfl
  exact natCdPC_touched_where P hw M (aEnc ℓ Pt) Ans FB HB dst room Δ Q xMax lB tB tD tS hB
    (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl (prefixCtxSerA (ℓ := ℓ) (Pt := Pt) w []) (prefixCtxSerA_t w [])
    body hlB cm (s := s) (b := b) (fun _ => True) (fun _ _ => trivial) hW hL hΔ
    (fun ctx _ => by have := prefixCtxSerA_time_le (ℓ := ℓ) (Pt := Pt) w [] ctx (by simp); omega)
    hk hkQ snap hsnap_tch hinv _ hin (boolLayA_layEnc b).symm (boolLayA_layOK b) trivial
    (by rw [hbs1]; simp [boolLayA, ndesSlopeTD, laySlope, layConst]; omega) htime hfits hok fuel

theorem compResPairPC_touched_where {S : Setup} {ℓ w B : Nat} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hw : 0 < w) (M : RAMMacros) (Ans : AnsPred I)
    (FB HB dst room Δ q₁ q₂ xMax lB tB tD tS : Nat)
    (hB : Hmax HB Δ (q₁ + q₂ + 1) + tS ≤ B)
    {σ π : Ty (atomicSig ℓ Pt)} (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, π, .bool] (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ))
    {t : (BhG S ℓ).Domain} {pv : π.denote} {s : σ.denote} {y : Bool}
    (hResp : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons pv (.cons y .nil)))),
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
        ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, v.1) + 5) ≤ tS)
    (hW : NatWidthOK w HB Δ (q₁ + q₂ + 1) tS) (hL : LayoutOK FB HB dst room) (hdst : 3 < dst)
    (hΔ : tD + tB ≤ Δ) (htD : w + 50 ≤ tD)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : InvPQT S ℓ w FB HB Δ q₁ q₂ Pt π σ t snap pv s)
    (bs : List Bool) (hbs : bs = (nativeWire false).encode y) (hin : InOK w HB bs)
    {time : Env [σ, π, .bool] → Nat}
    (htime : time (.cons s (.cons pv (.cons y .nil))) ≤ tB)
    (hfits : compFitsW w (aEnc ℓ Pt) Ans cm (.cons s (.cons pv (.cons y .nil))))
    (hok : CompOKGHT P w M (aEnc ℓ Pt) Ans
      (phaseProg (compResPairPC S ℓ w Pt hw FB room xMax lB tD tS dst) body)
      (compResPairPC S ℓ w Pt hw FB room xMax lB tD tS dst).pre.length lB cm [0, 1, 2] dst room
      time)
    (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg (compResPairPC S ℓ w Pt hw FB room xMax lB tD tS dst) body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  subst hbs; intro out c_end
  set Q := q₁ + q₂ + 1; set pc := compResPairPC S ℓ w Pt hw FB room xMax lB tD tS dst with hpcDef
  set bs := (nativeWire false).encode y with hbsDef; set qt := (e2eTargetGameCodecSat S ℓ Pt w).qenc t with hqtDef
  set lD := natDesLen (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial with hlD
  set Hm := Hmax HB Δ Q
  obtain ⟨hdst1, hHB0, hFB⟩ := hL; have hWH := hW.2
  rcases hinv with ⟨⟨hinv1, hinv2_raw, hinv3⟩, hqSnap⟩
  have hinv2 : snap.data.regs regHp ≤ HB + (Q - (q₂ + 1) + 1) * Δ := hinv2_raw
  have hk1 : (Q - (q₂ + 1) + 1) * Δ + Δ ≤ (Q - q₂ + 1) * Δ := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hk2 : (Q - q₂ + 1) * Δ ≤ (Q + 2) * Δ := Nat.mul_le_mul_right _ (by omega)
  have hHm_eq : Hm = HB + (Q + 2) * Δ := rfl; have hFm : Fits w Hm := fits_mono hWH (by omega)
  have hst_ge := hinv3.2.1; have hst_bnd := (repr_prod_bounds hinv3).2.2.1
  have hbs1 : bs.length = 1 := by rw [hbsDef]; cases y <;> rfl
  have hDS := compResPair_dsRes (I := I) hw M Ans FB HB dst room Δ q₁ q₂ xMax lB tB tD tS body hlB cm (nativeWire false) rfl (t := t) hResp hW ⟨hdst1, hHB0, hFB⟩ hdst hΔ htD ⟨⟨hinv1, hinv2, hinv3⟩, hqSnap⟩ hin
  obtain ⟨b0, b1, b3, b4⟩ := blockAt_phase5
    (show BlockAt (phaseProg pc body) 0 (ndesPhaseCode w (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial 0 ++
      (resQGlue FB ++ (body ++ (pairQLoadCode dst 3 ++ (natSerSufS 2 (bhRespPairSer S ℓ w Pt []) (lD + 18 + lB + 14) ++ [.halt regOut regLen]))))) by
      rw [hpcDef]; simp only [phaseProg, compResPairPC, hlD, List.append_assoc]; exact blockAt_whole _)
    (la := lD) (lb := 18) (lB := lB) (lL := 14)
    (by rw [hlD]; exact (ndesPhaseCode_len_natDesLen (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial 0).symm)
    (by simp [resQGlue, resGlue, splitCode, store3Code]) hlB (by simp [pairQLoadCode])
  have hpl : pc.pre.length = lD + 18 := by
    rw [hpcDef]; dsimp only [compResPairPC]; rw [List.length_append, ndesPhaseCode_len_natDesLen (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial 0, ← hlD]; rfl
  have hDesT : DesOKT (spec := wireSpec I) w M (aEnc ℓ Pt) (phaseProg pc body) 0 lD HB tD .bool (fun bs' y' => bs' = bs ∧ y' = y) :=
    ndesPhase_desOKT (spec := wireSpec I) (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl hw M (phaseProg pc body) 0 HB tD _
      (fun _ _ ⟨hb, hy⟩ => ⟨hb ▸ hy ▸ (boolLayA_layEnc y).symm, hy ▸ boolLayA_layOK y, trivial,
        by subst hb; rw [hbs1]; simp [boolLayA, ndesSlopeTD, laySlope, layConst]; omega⟩) b0
  obtain ⟨_, _, hH_sp, hH_tch⟩ := natSerHaltST_spec (spec := wireSpec I) (HB := 0) hw (bhRespPairSer S ℓ w Pt [])
    (bhRespPairSer_t S ℓ w Pt []) hB (fun qr => qr.1 = qt ∧ 2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time qr + 5) ≤ tS) (fun _ h => h.2) b4
  have hSuf := pairQLoad_suf (lS := pc.suf.length) (σ := σ) (by simp [hpcDef, compResPairPC, hlD, pairQLoadCode]; omega)
    hB hWH hFB hdst (by omega) b3 hH_sp hH_tch
  rw [← hpl] at hSuf
  exact desSerOKG_touched_where P (B := B) hlB hDS htime hfits hok
    (fun c₀ hload => ramLoad_touched_lt hload hsnap_tch (by rw [← hbsDef]; have := hin.2; omega))
    (PostP₀ := fun c₁ => HB ≤ c₁.data.regs regHp ∧ c₁.data.regs regHp + tB ≤ Hm ∧
      Repr w (aEnc ℓ Pt) HB (c₁.data.regs regHp) c₁.data.mem (e2eTargetGameCodecSat S ℓ Pt w).Q qt (c₁.data.mem (FB + 3))) (FB := FB)
    (fun c₀ hload => by
      rw [ramLoad_eq w HB snap bs hin (fits_mono hFm (by omega)), Option.some.injEq] at hload; subst hload
      have hqLoad : Repr w (aEnc ℓ Pt) HB ((loadCfg w snap bs).data.regs regHp) (loadCfg w snap bs).data.mem
          (e2eTargetGameCodecSat S ℓ Pt w).Q qt ((loadCfg w snap bs).data.mem (FB + 2)) := by
        have hm2 : (loadCfg w snap bs).data.mem (FB + 2) = snap.data.mem (FB + 2) :=
          writeWords_input_ge snap.data.mem bs w (FB + 2) (by
            have : (packBits w bs).length ≤ 1 := by rw [packBits_length hw, hbs1]; exact wordsFor_le_self hw 1
            omega)
        rw [hm2]
        exact Repr_stable w (aEnc ℓ Pt) (fun a ha1 _ => writeWords_input_ge snap.data.mem bs w a (by have := hin.2; omega)) _ _ _ (hqtDef ▸ hqSnap)
      exact desResQGlue_prefix_spec_touched (tB := tB) (Hm := Hm) (B := B) hpl rfl hDesT b1 (fits_mono hFm (by omega))
        (fits_mono hFm (by show snap.data.regs regSt + 1 ≤ Hm; omega)) (by show snap.data.regs regSt + 1 < snap.data.regs regHp; omega) hst_ge (by omega)
        ⟨rfl, rfl⟩ hqLoad ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, hinv1, fits_mono hWH (by show snap.data.regs regHp + tD ≤ Hm + tS; omega)⟩
        (by show snap.data.regs regHp + tD + tB ≤ Hm; omega) (by omega))
    hSuf
    (fun hb c₁ v c₂ hfp _ ⟨hHB1, hHm1, hq1⟩ _ _ ⟨d1, d2, d3, d4, d5⟩ hv => by
      have hag : AgreeOn HB (c₁.data.regs regHp) c₁.data.mem c₂.data.mem :=
        fun a ha1 ha2 => d5 a ha2 (Or.inr (by rw [hfp]; simp only [compResPairPC]; omega))
      have hFB3_eq : c₂.data.mem (FB + 3) = c₁.data.mem (FB + 3) :=
        d5 (FB + 3) (by omega) (Or.inl (by rw [hfp]; simp only [compResPairPC]; omega))
      rw [hfp, show pc.dst = dst by rw [hpcDef]; rfl] at d4
      exact ⟨by omega, by rw [d1, hfp], Repr_lower_all (Nat.zero_le HB) _ _ _ (by rw [hFB3_eq]; exact Repr_transfer w (aEnc ℓ Pt) hag d2 _ _ _ hq1),
        v, hResp v hv, Repr_lower_all (Nat.zero_le hb) _ _ _ d4, by omega⟩) fuel

theorem compFin2PC_touched_where {ℓ w B : Nat} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hw : 0 < w) (M : RAMMacros) (Ans : AnsPred I)
    (FB HB dst room Δ Q xMax lB tB tD tS : Nat)
    (hB : Hmax HB Δ Q + tS ≤ B)
    {σ : Ty (atomicSig ℓ Pt)} (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, .bool, .bool] .bool)
    {s : σ.denote} {b y : Bool} {k : Nat} (hkQ : k ≤ Q)
    (hW : NatWidthOK w HB Δ Q tS) (hL : LayoutOK FB HB dst room) (hdst : 2 < dst)
    (hΔ : tD + tB ≤ Δ) (htD : w + 90 ≤ tD) (htS : 23 ≤ tS)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : InvN w (aEnc ℓ Pt) HB Δ Q σ k snap s)
    (bs : List Bool) (hbs : bs = (nativeWire false).encode b ++ (nativeWire false).encode y)
    (hin : InOK w HB bs)
    {time : Env [σ, .bool, .bool] → Nat}
    (htime : time (.cons s (.cons b (.cons y .nil))) ≤ tB)
    (hfits : compFitsW w (aEnc ℓ Pt) Ans cm (.cons s (.cons b (.cons y .nil))))
    (hok : CompOKGHT P w M (aEnc ℓ Pt) Ans
      (phaseProg (compFin2PC ℓ w Pt hw FB room xMax lB tD tS dst) body)
      (compFin2PC ℓ w Pt hw FB room xMax lB tD tS dst).pre.length lB cm [0, 1, 2] dst room time)
    (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg (compFin2PC ℓ w Pt hw FB room xMax lB tD tS dst) body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  subst hbs; intro out c_end
  have hbs2 : ((nativeWire false).encode b ++ (nativeWire false).encode y).length = 2 := by cases b <;> cases y <;> rfl
  exact natFin2PC_touched_where P hw M (aEnc ℓ Pt) Ans FB HB dst room Δ Q xMax lB tB tD tS hB
    (boolPairLayA (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial⟩ rfl (boolSerA (ℓ := ℓ) (Pt := Pt) w []) (boolSerA_t w [])
    body hlB cm (s := s) (b := b) (y := y) (fun _ => True) (fun _ _ => trivial) hW hL hdst hΔ
    (fun o _ => by rw [boolSerA_time]; omega) hkQ snap hsnap_tch hinv _ hin (boolPairLayA_layEnc b y).symm
    (boolPairLayA_layOK (b, y)) ⟨trivial, trivial⟩ (by rw [hbs2]; simp [boolPairLayA, ndesSlopeTD, laySlope, layConst]; omega)
    htime hfits hok fuel

end CompPhaseTouched

end Computational.Proofs.WordRAM.Compile.Touched.CompGamePhase
