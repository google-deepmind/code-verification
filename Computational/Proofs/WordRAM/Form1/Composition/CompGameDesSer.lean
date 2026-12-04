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

/-!
# Native `BhG` Game Deserializer, Response Serializer, and Phase Assembly (`CompGameDesSer`)

Untrusted, proofs only. Provides:
1. Saturating game codec `e2eTargetGameCodecSat S ℓ Pt w` (clamping `SM` session index `i` to
   `min i (2 ^ (w - 2))`) and `rfl`-transparent reduction re-typing (`withCodecSat`,
   `withCodec2Sat`);
2. Native `BhG S ℓ` query deserializer into `(e2eTargetGameCodecSat S ℓ Pt w).Q` using shift-computed
   `1 <<< (w - 2)` clamping (`SmallP` with tiny immediates), plus boundary input layouts;
3. Stack-buffered native `BhG S ℓ` response serializer (`NSerS` at `stk = 3`, covering all 11
   `KeyIndResponse` constructors including `.dhSecretsResp`, `startDR`, and query-dispatched `SM`
   responses) and boundary output serializers (`Unit`, `Bool`, `PrefixCtx`);
4. Complete 1-stage (`compNatRC`) and 2-stage (`compNatRC2`, zero `shift1Code`) phase assembly with
   `DesSerOK`/`DesSerOKG` against `kindWire` / `kindWireN` / `prefixWire`, `wideSum` / `PCCaps`,
   `NoHalt` / `QFree`, and `BlockTouched` (`Compile/Touched/Basic.lean`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer

open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr
  RAMBinOp RAMCond RAMSnapshot RAMWordWindow Fits wordsFor packBits writeWords unpackWords
  natToBits nativeWire TransducerWireSpec TwoStageWireSpec RAMTransducerMid)
open _root_.SignalPqxdh (Setup SetupFits32 PreKeyBundleInput HandshakeHdr SessionId KeyIndQuery
  KeyIndResponse)
open _root_.SignalPqxdh.NativeCodecs (instBitCodecUInt32 instBitCodecDRKey
  instBitCodecPreKeyBundleInput instBitCodecHandshakeHdr instBitCodecSessionId
  instBitCodecKeyIndQuery instBitCodecKeyIndResponse)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec CostedReduction
  TwoStageCostedReduction Mid AtomicSort atomicSig PK B PB PU32 U32 U64 BV128 BV256 BV512 PlainT
  GhostStT FinT bundleT bundleV bundleOfV hdrT hdrV hdrOfV drKeyT drKeyOfV dhSecretsT sidT sidV
  sidOfV keyIndQT keyIndQenc keyIndQdec keyIndRT keyIndRdec recvResultT recvResultDec smQT smQenc
  smRT smRdec prefixCtxT partyToBool e2eGameCodec)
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
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_via lawful_listIdx
  lawful_party lawful_publicKey lawful_identityKey)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_data condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr ValFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT regSt regOut regLen DesOK)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe)
open Computational.Proofs.WordRAM.Compile.DescBits (natToBits_length_le_iff)
open Computational.Proofs.WordRAM.Compile.CodeSize (fmax wideBits wideSum wideSum_append
  wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append
  wideSum_of_smallP)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_ite_true
  det_ite_false QFree QFree.append noQ_of_block DetB.queries)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB rD
  fits_mono set_regs NavIn navFrom navFrom_append navIn_append navCode navCode_length_le)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc DetB.len_eq iteC iteC_parts)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (qfree_lit qfree_navCode qfree_iteC)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (det_point blockAt_app)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (Repr_lower_all desProdP1 desProdP2
  desRestoreR desSumArmP desSumArmP_facts)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFPreN DesFOKN)
open Computational.Proofs.WordRAM.Native.Layout (Lay TagLay Frame layEnc tagPay LayOK TagOK)
open Computational.Proofs.WordRAM.Native.LeafSpec (rdNatT Frame.size)
open Computational.Proofs.WordRAM.Native.Code (rdNat rdFix rdNat_length rdFix_length cpFrame
  cpFrameLen cpN cpN_length)
open Computational.Proofs.WordRAM.Native.DesI (NScratch nscr_ne NDesPre NDesPost NDesI leaf_ok
  leafQ_of_rd rdPre_of qfree_rdNat qfree_rdFix)
open Computational.Proofs.WordRAM.Native.DesComb (prod_core arm_coreQ tag_read)
open Computational.Proofs.WordRAM.Native.DesTag (layEnc_tag tagPay_one tagPay_inl tagPay_inr)
open Computational.Proofs.WordRAM.Native.Des (LayW TagW rdAll ndes ntag)
open Computational.Proofs.WordRAM.Native.DesFOKN (nwP nwP_length qfree_nwP nwP_facts nwP_safe
  load_facts div_split div_le_wordsFor bitsAt_norm)
open Computational.Proofs.WordRAM.Native.DesCost (layWB layW_of_le)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListLay NoListTag
  laySlope tagSlope layConst tagConst ndes_slope_cost ndesSlopeTD
  desPrologueN desPrologueN_length nwRegs_regC_rZ regX_ne_regHp keep_regSt DesFOKN.toDesOK
  frameMaxK layMaxK tagMaxK layDesLenN tagDesLenN layPhaseDesLen sp_ndes_noList
  finLayGen pu32LayGen nat_encode_frameOK)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc pbLay uint8_encode_length)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoNatListLay NoNatListTag
  valFitsW_of_noNatList regLen_ge13 nserConst sp_nserConst sp_nserPrefixed flatSer_time_bits_le
  nativeWire_decodeOut_encode)
open Computational.Proofs.WordRAM.Native.PqQuerySer (sp_iteC sp_loopC sp_rdBit sp_putBit
  sp_navCode sp_wrConst sp_wrConstSeq flatSer flatSer_bits sp_flatSer)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat tyNodes)
open Computational.Proofs.WordRAM.Native.BitsWr (lenR_ne)
open Computational.Proofs.WordRAM.Native.SerI (NSerI nserPrefixed)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (WrPostS wrPostS_of_wrPost
  wrPostS_mono_stk wrPostS_data wrPostS_trans NSerPreS nserPreS_after_postS det_after_navSerS
  NSerS nsersPrefixed nsersProd nsersOpt nsersSum noTblStk noTblLen noTblConst noTblBitSlope
  noTblSer noTblSer_len noTblSer_bits noTblSer_time_le sp_noTblSer nwSerCodeS nwSerCodeS_length
  sp_nwSerCodeS SerFSPre SerFSPost SerFSOK nwSer_serFSOK_of)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (sLay sLay_layEnc list_frameOK vector_bv8_length)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (encode_nat_length_eq)

/-! ## 1. Saturating Game Codec `e2eTargetGameCodecSat` & Reduction Re-typing -/

/-- Saturating `BhG S ℓ` game codec: identical to `e2eTargetGameCodec S ℓ Pt` (`Q`, `R`, `rdec`,
`codecCost` definitionally equal) except that on `.inr ⟨i, sq⟩` the unbounded session index `i : ℕ`
is clamped to `min i (2 ^ (w - 2))` so `ValFitsW w` holds unconditionally for `2 ≤ w`. -/
@[expose, reducible] def e2eTargetGameCodecSat (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type := Empty)
    (w : ℕ) : GameCodec (atomicSig ℓ Pt) (BhG S ℓ) :=
  { e2eTargetGameCodec S ℓ Pt with
    qenc
      | .inl q => (e2eTargetGameCodec S ℓ Pt).qenc (.inl q)
      | .inr ⟨i, sq⟩ => (e2eTargetGameCodec S ℓ Pt).qenc (.inr ⟨min i (2 ^ (w - 2)), sq⟩) }

@[simp] theorem e2eTargetGameCodecSat_Q (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) (w : ℕ) :
    (e2eTargetGameCodecSat S ℓ Pt w).Q = (e2eTargetGameCodec S ℓ Pt).Q := rfl

@[simp] theorem e2eTargetGameCodecSat_R (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) (w : ℕ) :
    (e2eTargetGameCodecSat S ℓ Pt w).R = (e2eTargetGameCodec S ℓ Pt).R := rfl

@[simp] theorem e2eTargetGameCodecSat_rdec (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) (w : ℕ) :
    (e2eTargetGameCodecSat S ℓ Pt w).rdec = (e2eTargetGameCodec S ℓ Pt).rdec := rfl

@[simp] theorem e2eTargetGameCodecSat_codecCost (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type)
    (w : ℕ) :
    (e2eTargetGameCodecSat S ℓ Pt w).codecCost = (e2eTargetGameCodec S ℓ Pt).codecCost := rfl

@[simp] theorem e2eTargetGameCodecSat_qenc_inl (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) (w : ℕ)
    (q : (SignalPqxdh.keyIndSpec S + bhDrCtlSpec S).Domain) :
    (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl q) =
      (e2eTargetGameCodec S ℓ Pt).qenc (.inl q) := rfl

@[simp] theorem e2eTargetGameCodecSat_qenc_inr (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) (w : ℕ)
    (i : ℕ) (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr ⟨i, sq⟩) =
      Sum.inr (min i (2 ^ (w - 2)), smQenc (ℓ := ℓ) (Pt := Pt) sq) := rfl

/-- Re-type any 1-stage `CostedReduction` from `e2eTargetGameCodec S ℓ Pt` to
`e2eTargetGameCodecSat S ℓ Pt w` with definitionally identical `σ` and phase ASTs (`rfl`). -/
@[expose, reducible] def withCodecSat {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} (w : ℕ)
    (R : CostedReduction O I (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt) rIn aIn aOut out) :
    CostedReduction O I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) rIn aIn aOut out where
  σ := R.σ
  init := R.init
  handle := R.handle
  finish := R.finish

/-- Re-type any 2-stage `TwoStageCostedReduction` from `e2eTargetGameCodec S ℓ Pt` to
`e2eTargetGameCodecSat S ℓ Pt w` with definitionally identical `σ`, `π`, and phase ASTs (`rfl`). -/
@[expose, reducible] def withCodec2Sat {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)} (w : ℕ)
    (R : TwoStageCostedReduction O I (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      rIn aIn aOut ch rIn2 out) :
    TwoStageCostedReduction O I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      rIn aIn aOut ch rIn2 out where
  σ := R.σ
  π := R.π
  init := R.init
  handlePre := R.handlePre
  chDone := R.chDone
  resume := R.resume
  handlePost := R.handlePost
  finish := R.finish

@[simp] theorem withCodecSat_totalCost {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} (w : ℕ)
    (R : CostedReduction O I (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt) rIn aIn aOut out) (q : ℕ) :
    (withCodecSat w R).totalCost q = R.totalCost q := rfl

@[simp] theorem withCodecSat_size {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} (w : ℕ)
    (R : CostedReduction O I (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt) rIn aIn aOut out) :
    (withCodecSat w R).size = R.size := rfl

@[simp] theorem withCodec2Sat_totalCost {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)} (w : ℕ)
    (R : TwoStageCostedReduction O I (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      rIn aIn aOut ch rIn2 out) (q : ℕ) :
    (withCodec2Sat w R).totalCost q = R.totalCost q := rfl

@[simp] theorem withCodec2Sat_size {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)} (w : ℕ)
    (R : TwoStageCostedReduction O I (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      rIn aIn aOut ch rIn2 out) :
    (withCodec2Sat w R).size = R.size := rfl

/-! ## 2. Boundary Input Layouts & Native `BhG S ℓ` Query Deserializer -/

/-! ### 2.1 Boundary Input Layouts over `atomicSig ℓ Pt` -/

/-- Native layout of `.unit` over `atomicSig ℓ Pt`. -/
@[expose] def unitLayA {ℓ : ℕ} {Pt : Type} : Lay (S := atomicSig ℓ Pt) .unit := .unit

/-- Native layout of `.bool` over `atomicSig ℓ Pt`. -/
@[expose] def boolLayA {ℓ : ℕ} {Pt : Type} : Lay (S := atomicSig ℓ Pt) .bool := .bool

/-- Native layout of `(.prod .bool .bool)` (`fin2`) over `atomicSig ℓ Pt`. -/
@[expose] def boolPairLayA {ℓ : ℕ} {Pt : Type} :
    Lay (S := atomicSig ℓ Pt) (.prod .bool .bool) := .prod .bool .bool

/-- Native layout of `prefixCtxT` (`PrefixCtx`) over `atomicSig ℓ Pt`. -/
@[expose] def prefixCtxLayA {ℓ : ℕ} {Pt : Type} :
    Lay (S := atomicSig ℓ Pt) (prefixCtxT (ℓ := ℓ) (Pt := Pt)) :=
  sLay ℓ Pt (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (adm_noTbl _ rfl)

@[simp] theorem unitLayA_noList {ℓ : ℕ} {Pt : Type} :
    NoListLay (unitLayA (ℓ := ℓ) (Pt := Pt)) = true := rfl
@[simp] theorem boolLayA_noList {ℓ : ℕ} {Pt : Type} :
    NoListLay (boolLayA (ℓ := ℓ) (Pt := Pt)) = true := rfl
@[simp] theorem boolPairLayA_noList {ℓ : ℕ} {Pt : Type} :
    NoListLay (boolPairLayA (ℓ := ℓ) (Pt := Pt)) = true := rfl
@[simp] theorem unitLayA_layMaxK {ℓ : ℕ} {Pt : Type} :
    layMaxK (unitLayA (ℓ := ℓ) (Pt := Pt)) = 0 := rfl
@[simp] theorem boolLayA_layMaxK {ℓ : ℕ} {Pt : Type} :
    layMaxK (boolLayA (ℓ := ℓ) (Pt := Pt)) = 1 := rfl
@[simp] theorem boolPairLayA_layMaxK {ℓ : ℕ} {Pt : Type} :
    layMaxK (boolPairLayA (ℓ := ℓ) (Pt := Pt)) = 1 := rfl
@[simp] theorem unitLayA_phaseDesLen {ℓ : ℕ} {Pt : Type} :
    layPhaseDesLen (unitLayA (ℓ := ℓ) (Pt := Pt)) = 14 := by
  simp [unitLayA, layPhaseDesLen, layDesLenN]
@[simp] theorem boolLayA_phaseDesLen {ℓ : ℕ} {Pt : Type} :
    layPhaseDesLen (boolLayA (ℓ := ℓ) (Pt := Pt)) = 30 := by
  simp [boolLayA, layPhaseDesLen, layDesLenN]
@[simp] theorem boolPairLayA_phaseDesLen {ℓ : ℕ} {Pt : Type} :
    layPhaseDesLen (boolPairLayA (ℓ := ℓ) (Pt := Pt)) = 56 := by
  simp [boolPairLayA, layPhaseDesLen, layDesLenN]
theorem unitLayA_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (v : Unit) :
    layEnc (aEnc ℓ Pt) (unitLayA (ℓ := ℓ) (Pt := Pt)) v = BitCodec.encode v := by
  simp [unitLayA, layEnc]; rfl
theorem boolLayA_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (b : Bool) :
    layEnc (aEnc ℓ Pt) (boolLayA (ℓ := ℓ) (Pt := Pt)) b = BitCodec.encode b := by
  simp [boolLayA, layEnc]; rfl
theorem boolPairLayA_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (b y : Bool) :
    layEnc (aEnc ℓ Pt) (boolPairLayA (ℓ := ℓ) (Pt := Pt)) (b, y) =
      BitCodec.encode b ++ BitCodec.encode y := by
  simp [boolPairLayA, layEnc]; cases b <;> cases y <;> rfl

theorem prefixCtxLayA_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (ctx : PrefixCtx) :
    layEnc (aEnc ℓ Pt) (prefixCtxLayA (ℓ := ℓ) (Pt := Pt)) ctx = BitCodec.encode ctx := by
  rw [prefixCtxLayA, sLay_layEnc]

theorem unitLayA_layOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (v : Unit) :
    LayOK (aEnc ℓ Pt) (unitLayA (ℓ := ℓ) (Pt := Pt)) v := by simp [unitLayA, LayOK]
theorem boolLayA_layOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (b : Bool) :
    LayOK (aEnc ℓ Pt) (boolLayA (ℓ := ℓ) (Pt := Pt)) b := by simp [boolLayA, LayOK]
theorem boolPairLayA_layOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (p : Bool × Bool) :
    LayOK (aEnc ℓ Pt) (boolPairLayA (ℓ := ℓ) (Pt := Pt)) p := by simp [boolPairLayA, LayOK]

theorem prefixCtxLayA_layOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (ctx : PrefixCtx) :
    LayOK (aEnc ℓ Pt) (prefixCtxLayA (ℓ := ℓ) (Pt := Pt)) ctx := by
  simp only [prefixCtxLayA, prefixCtxT, sLay, LayOK,
    Computational.Proofs.WordRAM.Native.SessLay.aFrame, Option.getD_some]
  exact ⟨vector_bv8_length ctx.1.publicKey.bytes,
    vector_bv8_length ctx.2.1.publicKey.bytes,
    encode_bitVec_length ctx.2.2⟩

theorem prefixCtxLayA_valFitsW {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw9 : 9 ≤ w)
    (ctx : PrefixCtx) :
    ValFitsW w (aEnc ℓ Pt) (prefixCtxT (ℓ := ℓ) (Pt := Pt)) ctx := by
  have h512 : 256 < 2 ^ w :=
    lt_of_lt_of_le (by decide : 256 < 2 ^ 9) (Nat.pow_le_pow_right (by decide) hw9)
  refine ⟨?_, ?_, ?_⟩
  · change (BitCodec.encode ctx.1.publicKey.bytes).length < 2 ^ w
    rw [vector_bv8_length ctx.1.publicKey.bytes]; exact h512
  · change (BitCodec.encode ctx.2.1.publicKey.bytes).length < 2 ^ w
    rw [vector_bv8_length ctx.2.1.publicKey.bytes]; exact h512
  · change (BitCodec.encode ctx.2.2).length < 2 ^ w
    rw [encode_bitVec_length ctx.2.2]; exact h512

/-! ### 2.2 Polymorphic `sidLayA S`, `keyIndQLayA S`, and `kiOrCtlLayA S` over `atomicSig ℓ Pt` -/

/-- Native layout of `bundleT` over `atomicSig ℓ Pt`. -/
@[expose] def bundleLayA {ℓ : ℕ} {Pt : Type} :
    Lay (S := atomicSig ℓ Pt) (bundleT (ℓ := ℓ) (Pt := Pt)) :=
  let pb (k : ℕ+) := pbLay (ℓ := ℓ) (Pt := Pt) k
  let pu := pu32LayGen (ℓ := ℓ) (Pt := Pt)
  .prod (pb 32) (.prod pu (.prod (pb 32) (.prod (pb 64)
    (.prod (.opt (.prod pu (pb 32)))
      (.prod pu (.prod (pb 1568) (pb 64)))))))

/-- Native layout of `hdrT` over `atomicSig ℓ Pt`. -/
@[expose] def hdrLayA {ℓ : ℕ} {Pt : Type} :
    Lay (S := atomicSig ℓ Pt) (hdrT (ℓ := ℓ) (Pt := Pt)) :=
  let pb (k : ℕ+) := pbLay (ℓ := ℓ) (Pt := Pt) k
  let pu := pu32LayGen (ℓ := ℓ) (Pt := Pt)
  .prod (pb 32) (.prod (pb 32) (.prod pu
    (.prod (.opt pu) (.prod pu (pb 1568)))))

/-- Native layout of `sidT S` over `atomicSig ℓ Pt`. -/
@[expose] def sidLayA {ℓ : ℕ} {Pt : Type} (S : Setup) :
    Lay (S := atomicSig ℓ Pt) (sidT (ℓ := ℓ) (Pt := Pt) S) :=
  let fl (m : ℕ) := finLayGen (ℓ := ℓ) (Pt := Pt) m
  .tag (.cons (.prod (fl S.N_id) (fl S.N_send_opk))
    (.cons (.prod (fl S.N_id) (fl S.N_send_no_opk))
      (.cons (.prod (fl S.N_id) (.prod (fl S.N_recv) (fl S.N_opk)))
        (.one (.prod (fl S.N_id) (.prod (fl S.N_recv) (fl S.N_no_opk)))))))

/-- Native layout of `keyIndQT S` over `atomicSig ℓ Pt`. -/
@[expose] def keyIndQLayA {ℓ : ℕ} {Pt : Type} (S : Setup) :
    Lay (S := atomicSig ℓ Pt) (keyIndQT (ℓ := ℓ) (Pt := Pt) S) :=
  let fl (m : ℕ) := finLayGen (ℓ := ℓ) (Pt := Pt) m
  let pb (k : ℕ+) := pbLay (ℓ := ℓ) (Pt := Pt) k
  .tag (.cons (fl S.N_id)
    (.cons (fl S.N_id)
    (.cons (.prod (fl S.N_id) (fl S.N_recv))
    (.cons (.prod (fl S.N_id) (.prod (fl S.N_recv) (fl S.N_opk)))
    (.cons (.prod (fl S.N_id) (.prod (fl S.N_send_opk) bundleLayA))
    (.cons (.prod (fl S.N_id) (.prod (fl S.N_send_no_opk) bundleLayA))
    (.cons (.prod (fl S.N_id) (.prod (fl S.N_recv) (.prod (fl S.N_opk) hdrLayA)))
    (.cons (.prod (fl S.N_id) (.prod (fl S.N_recv) (.prod (fl S.N_no_opk) hdrLayA)))
    (.cons (sidLayA S)
    (.cons (pb 192)
    (.cons unitLayA
    (.cons (sidLayA S)
    (.cons (pb 32)
      (.one (.prod (fl S.N_id) (fl S.N_recv))))))))))))))))

/-- Combined layout for the left sum `.sum (keyIndQT S) (sidT S)` (`KeyIndQuery S ⊕ BHDRCtlQuery S`). -/
@[expose] def kiOrCtlLayA {ℓ : ℕ} {Pt : Type} (S : Setup) :
    Lay (S := atomicSig ℓ Pt)
      (.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S)) :=
  .sum (keyIndQLayA S) (sidLayA S)

private theorem pbA_layOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (k : ℕ+)
    (x : (PB (ℓ := ℓ) (Pt := Pt) k).denote) :
    LayOK (aEnc ℓ Pt) (pbLay (ℓ := ℓ) (Pt := Pt) k) x := by
  simp only [pbLay, LayOK]
  exact list_frameOK (α := UInt8) 8 uint8_encode_length x

private theorem pbA_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (k : ℕ+)
    (x : (PB (ℓ := ℓ) (Pt := Pt) k).denote) :
    layEnc (aEnc ℓ Pt) (pbLay (ℓ := ℓ) (Pt := Pt) k) x = BitCodec.encode x := by
  simp [pbLay, layEnc]; rfl

private theorem pu32A_layOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (x : UInt32) :
    LayOK (aEnc ℓ Pt) (pu32LayGen (ℓ := ℓ) (Pt := Pt)) x := by
  simp only [pu32LayGen, LayOK]
  exact encode_bitVec_length x.toBitVec

private theorem pu32A_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (x : UInt32) :
    layEnc (aEnc ℓ Pt) (pu32LayGen (ℓ := ℓ) (Pt := Pt)) x =
      @BitCodec.encode UInt32 instBitCodecUInt32 x := by
  simp [pu32LayGen, layEnc]; rfl

private theorem finA_layOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (m : ℕ) (i : Fin m) :
    LayOK (aEnc ℓ Pt) (finLayGen (ℓ := ℓ) (Pt := Pt) m) i := by
  simp only [finLayGen, LayOK]
  exact nat_encode_frameOK i.val

private theorem finA_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (m : ℕ) (i : Fin m) :
    layEnc (aEnc ℓ Pt) (finLayGen (ℓ := ℓ) (Pt := Pt) m) i = BitCodec.encode i := by
  simp [finLayGen, layEnc]; rfl

private theorem layOK_opt_allA {S₀ : Sig} {enc : (b : S₀.Base) → S₀.den b → List Bool} {t : Ty S₀}
    (L : Lay t) (h : ∀ x : t.denote, LayOK enc L x) :
    ∀ v : (Ty.opt t).denote, LayOK enc (.opt L) v
  | none => by simp [LayOK]
  | some a => by simpa [LayOK] using h a

private theorem tagOK_oneA {S₀ : Sig} {enc : (b : S₀.Base) → S₀.den b → List Bool} {t : Ty S₀}
    {L : Lay t} {v : t.denote} (h : LayOK enc L v) : TagOK enc (.one L) v := by
  simpa [TagOK] using h

private theorem tagOK_inlA {S₀ : Sig} {enc : (b : S₀.Base) → S₀.den b → List Bool} {t u : Ty S₀}
    {L : Lay t} {T : TagLay u} {a : t.denote} (h : LayOK enc L a) :
    TagOK enc (.cons L T) (.inl a) := by
  simpa [TagOK] using h

private theorem tagOK_inrA {S₀ : Sig} {enc : (b : S₀.Base) → S₀.den b → List Bool} {t u : Ty S₀}
    {L : Lay t} {T : TagLay u} {b : u.denote} (h : TagOK enc T b) :
    TagOK enc (.cons L T) (.inr b) := by
  simpa [TagOK] using h

private theorem bundleLayA_layOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (v : (bundleT (ℓ := ℓ) (Pt := Pt)).denote) :
    LayOK (aEnc ℓ Pt) bundleLayA v := by
  simp only [bundleLayA, LayOK]
  exact ⟨pbA_layOK 32 _, pu32A_layOK _, pbA_layOK 32 _, pbA_layOK 64 _,
    layOK_opt_allA _ (fun p => by simp only [LayOK]; exact ⟨pu32A_layOK p.1, pbA_layOK 32 p.2⟩) _,
    pu32A_layOK _, pbA_layOK 1568 _, pbA_layOK 64 _⟩

private theorem optPu32Pb32A_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (v : (Ty.opt (S := atomicSig ℓ Pt)
      (.prod (PU32 (ℓ := ℓ) (Pt := Pt)) (PB (ℓ := ℓ) (Pt := Pt) 32))).denote) :
    layEnc (aEnc ℓ Pt) (.opt (.prod pu32LayGen (pbLay 32))) v =
      (@MainSecurity.instBitCodecOption (UInt32 × List UInt8) inferInstance).encode v :=
  Computational.Proofs.WordRAM.Native.PqLay.layEnc_opt_codec (aEnc ℓ Pt)
    (.prod pu32LayGen (pbLay 32)) inferInstance
    (fun p => by simp only [layEnc, pu32A_layEnc, pbA_layEnc]; rfl) v

private theorem optPu32A_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (v : (Ty.opt (S := atomicSig ℓ Pt) (PU32 (ℓ := ℓ) (Pt := Pt))).denote) :
    layEnc (aEnc ℓ Pt) (.opt pu32LayGen) v =
      (@MainSecurity.instBitCodecOption UInt32 inferInstance).encode v :=
  Computational.Proofs.WordRAM.Native.PqLay.layEnc_opt_codec (aEnc ℓ Pt) pu32LayGen
    inferInstance pu32A_layEnc v

private theorem bundleLayA_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (b : PreKeyBundleInput) :
    layEnc (aEnc ℓ Pt) bundleLayA (bundleV (ℓ := ℓ) (Pt := Pt) b) = BitCodec.encode b := by
  rcases b with ⟨ikB, spkId, spkB, spkSig, opkB?, pqspkId, pqspkB, pqspkSig⟩
  delta instBitCodecPreKeyBundleInput
  simp only [bundleLayA, bundleV, layEnc, pu32A_layEnc, pbA_layEnc, List.append_assoc]
  rw [optPu32Pb32A_layEnc]

private theorem hdrLayA_layOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (v : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) :
    LayOK (aEnc ℓ Pt) hdrLayA v := by
  simp only [hdrLayA, LayOK]
  exact ⟨pbA_layOK 32 _, pbA_layOK 32 _, pu32A_layOK _,
    layOK_opt_allA _ pu32A_layOK _, pu32A_layOK _, pbA_layOK 1568 _⟩

private theorem hdrLayA_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (h : HandshakeHdr) :
    layEnc (aEnc ℓ Pt) hdrLayA (hdrV (ℓ := ℓ) (Pt := Pt) h) = BitCodec.encode h := by
  rcases h with ⟨ikAPk, ekAPk, spkId, opkId?, pqspkId, kemCt⟩
  delta instBitCodecHandshakeHdr
  simp only [hdrLayA, hdrV, layEnc, pu32A_layEnc, pbA_layEnc, List.append_assoc]
  rw [optPu32A_layEnc]

theorem sidLayA_layOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (S : Setup)
    (v : (sidT (ℓ := ℓ) (Pt := Pt) S).denote) :
    LayOK (aEnc ℓ Pt) (sidLayA S) v := by
  simp only [sidLayA, LayOK]
  rcases v with ⟨u, i⟩ | ⟨u, i⟩ | ⟨k, j, o⟩ | ⟨k, j, l⟩ <;>
    { repeat first | apply tagOK_inrA | apply tagOK_inlA | apply tagOK_oneA
      simp [LayOK, finA_layOK] }

theorem sidLayA_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (S : Setup) (sid : SessionId S) :
    layEnc (aEnc ℓ Pt) (sidLayA S) (sidV (ℓ := ℓ) (Pt := Pt) sid) = BitCodec.encode sid := by
  cases sid <;>
    { delta instBitCodecSessionId
      dsimp only [sidLayA, sidV]
      rw [layEnc_tag]
      repeat first | rw [tagPay_inr] | rw [tagPay_inl] | rw [tagPay_one]
      simp only [TagLay.idx, layEnc, finA_layEnc, List.append_assoc] }

theorem keyIndQLayA_layOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (S : Setup) (kq : KeyIndQuery S) :
    LayOK (aEnc ℓ Pt) (keyIndQLayA S) (keyIndQenc (ℓ := ℓ) (Pt := Pt) kq) := by
  simp only [keyIndQLayA, LayOK]
  cases kq <;>
    { dsimp only [keyIndQenc]
      repeat first | apply tagOK_inrA | apply tagOK_inlA | apply tagOK_oneA
      simp [LayOK, finA_layOK, bundleLayA_layOK, hdrLayA_layOK, sidLayA_layOK, pbA_layOK,
        unitLayA_layOK] }

theorem keyIndQLayA_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (S : Setup) (kq : KeyIndQuery S) :
    layEnc (aEnc ℓ Pt) (keyIndQLayA S) (keyIndQenc (ℓ := ℓ) (Pt := Pt) kq) =
      BitCodec.encode kq := by
  have heu : BitCodec.encode () = [] := rfl
  cases kq <;>
    { delta instBitCodecKeyIndQuery
      dsimp only [keyIndQenc, keyIndQLayA]
      rw [layEnc_tag]
      repeat first | rw [tagPay_inr] | rw [tagPay_inl] | rw [tagPay_one]
      simp only [TagLay.idx, layEnc, finA_layEnc, bundleLayA_layEnc, hdrLayA_layEnc,
        sidLayA_layEnc, pbA_layEnc, unitLayA_layEnc, heu, List.append_nil, List.append_assoc] }

theorem kiOrCtlLayA_noList {ℓ : ℕ} {Pt : Type} (S : Setup) :
    NoListLay (kiOrCtlLayA (ℓ := ℓ) (Pt := Pt) S) = true := by
  simp [kiOrCtlLayA, keyIndQLayA, sidLayA, bundleLayA, hdrLayA, pbLay, finLayGen, pu32LayGen,
    unitLayA, NoListLay, NoListTag]

theorem kiOrCtlLayA_noNatList {ℓ : ℕ} {Pt : Type} (S : Setup) :
    NoNatListLay (kiOrCtlLayA (ℓ := ℓ) (Pt := Pt) S) = true := by
  simp [kiOrCtlLayA, keyIndQLayA, sidLayA, bundleLayA, hdrLayA, pbLay, finLayGen, pu32LayGen,
    unitLayA, NoNatListLay, NoNatListTag]

theorem kiOrCtlLayA_layW {ℓ w : ℕ} {Pt : Type} (S : Setup) (hw4 : 4 ≤ w) :
    LayW w (kiOrCtlLayA (ℓ := ℓ) (Pt := Pt) S) := by
  have h13 : 13 < 2 ^ w :=
    lt_of_lt_of_le (by decide : 13 < 2 ^ 4) (Nat.pow_le_pow_right (by decide) hw4)
  have h3 : 3 < 2 ^ w := by omega
  simp [kiOrCtlLayA, keyIndQLayA, sidLayA, bundleLayA, hdrLayA, pbLay, finLayGen, pu32LayGen,
    unitLayA, LayW, TagW, Computational.Proofs.WordRAM.Native.DesTag.TagLay.depth, h13, h3]

theorem kiOrCtlLayA_laySlope {ℓ : ℕ} {Pt : Type} (S : Setup) :
    laySlope (kiOrCtlLayA (ℓ := ℓ) (Pt := Pt) S) = 65 := by
  simp [kiOrCtlLayA, keyIndQLayA, sidLayA, bundleLayA, hdrLayA, pbLay, finLayGen, pu32LayGen,
    unitLayA, laySlope, tagSlope]

theorem kiOrCtlLayA_layConst {ℓ : ℕ} {Pt : Type} (S : Setup) :
    layConst (kiOrCtlLayA (ℓ := ℓ) (Pt := Pt) S) = 2061 := by
  simp [kiOrCtlLayA, keyIndQLayA, sidLayA, bundleLayA, hdrLayA, pbLay, finLayGen, pu32LayGen,
    unitLayA, layConst, tagConst, Frame.size]

theorem kiOrCtlLayA_layMaxK {ℓ : ℕ} {Pt : Type} (S : Setup) :
    layMaxK (kiOrCtlLayA (ℓ := ℓ) (Pt := Pt) S) = 32 := by
  simp [kiOrCtlLayA, keyIndQLayA, sidLayA, bundleLayA, hdrLayA, pbLay, finLayGen, pu32LayGen,
    unitLayA, layMaxK, tagMaxK, frameMaxK]

private theorem sidLayA_desLenN {ℓ : ℕ} {Pt : Type} (S : Setup) :
    layDesLenN (sidLayA (ℓ := ℓ) (Pt := Pt) S) = 1176 := by
  simp [sidLayA, finLayGen, layDesLenN, tagDesLenN, cpFrameLen]

private theorem bundleLayA_desLenN {ℓ : ℕ} {Pt : Type} :
    layDesLenN (bundleLayA (ℓ := ℓ) (Pt := Pt)) = 659 := by
  simp [bundleLayA, pbLay, pu32LayGen, layDesLenN, cpFrameLen]

private theorem hdrLayA_desLenN {ℓ : ℕ} {Pt : Type} :
    layDesLenN (hdrLayA (ℓ := ℓ) (Pt := Pt)) = 401 := by
  simp [hdrLayA, pbLay, pu32LayGen, layDesLenN, cpFrameLen]

private theorem keyIndQLayA_desLenN {ℓ : ℕ} {Pt : Type} (S : Setup) :
    layDesLenN (keyIndQLayA (ℓ := ℓ) (Pt := Pt) S) = 6994 := by
  simp [keyIndQLayA, sidLayA_desLenN, bundleLayA_desLenN, hdrLayA_desLenN,
    pbLay, finLayGen, unitLayA, layDesLenN, tagDesLenN, cpFrameLen]

theorem kiOrCtlLayA_desLenN {ℓ : ℕ} {Pt : Type} (S : Setup) :
    layDesLenN (kiOrCtlLayA (ℓ := ℓ) (Pt := Pt) S) = 8206 := by
  simp [kiOrCtlLayA, keyIndQLayA_desLenN, sidLayA_desLenN, layDesLenN]

/-! ### 2.3 Shift-Clamped `.nat`, `wrapInlCap` / `wrapInrCap` / `branchBitCap`, and `bhQueryDesCode` -/

/-- 4-instruction branchless clamp `rN := min rN (2 ^ k)` computing `2 ^ k = 1 <<< k` from
`rONE = 1` so the immediate `k` stays `≤ w` (`SmallP N` holds for any `w ≤ N`). -/
@[expose] def clampShiftRegCode (k : ℕ) : List (RAMInstr numRegs) :=
  [.const rD k, .bin .shiftLeft rD rONE rD, .bin .sub rX rD rN, .bin .sub rN rD rX]

private theorem clampShiftRegCode_safe {w k : ℕ} (hk : k < w) (c : RAMCfg numRegs)
    (h1 : c.data.regs rONE = 1) : SafeAll w (clampShiftRegCode k) c := by
  have hfk : Fits w k := lt_trans hk Nat.lt_two_pow_self
  have hshl : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hf2k : Fits w (2 ^ k) := Nat.pow_lt_pow_right (by decide) hk
  have hfsub1 : Fits w (2 ^ k - c.data.regs rN) := fits_mono hf2k (Nat.sub_le _ _)
  have hfsub2 : Fits w (2 ^ k - (2 ^ k - c.data.regs rN)) := fits_mono hf2k (Nat.sub_le _ _)
  simp +decide [clampShiftRegCode, SafeAll, Safe, exec, set_regs, RAMBinOp.eval,
    h1, hshl, hfk, hf2k, hfsub1, hfsub2]

private theorem clampShiftRegCode_facts (k : ℕ) (c : RAMCfg numRegs)
    (h1 : c.data.regs rONE = 1) :
    (execs (clampShiftRegCode k) c).data.regs rN = min (c.data.regs rN) (2 ^ k) ∧
    (execs (clampShiftRegCode k) c).data.mem = c.data.mem ∧
    (∀ i, i ≠ rD → i ≠ rX → i ≠ rN →
      (execs (clampShiftRegCode k) c).data.regs i = c.data.regs i) := by
  have hshl : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  refine ⟨?_, rfl, fun i hD hX hN => ?_⟩
  · have hmin : 2 ^ k - (2 ^ k - c.data.regs rN) = min (c.data.regs rN) (2 ^ k) := by
      have hp : 0 < 2 ^ k := Nat.two_pow_pos k
      rw [Nat.min_def]; split_ifs <;> omega
    simpa +decide [clampShiftRegCode, execs, exec, set_regs, RAMBinOp.eval, h1, hshl] using hmin
  · simp +decide [clampShiftRegCode, execs, exec, set_regs, hD, hX, hN]

/-- Layout-free native deserializer node bundling code, length, query-freeness, and per-value
heap/time accounting. -/
structure DesNode {S₀ : Sig} (w : ℕ) (t : Ty S₀) where
  code : ℕ → List (RAMInstr numRegs)
  len : ℕ
  code_length : ∀ o, (code o).length = len
  qfree : ∀ o, QFree (code o)
  alloc : t.denote → ℕ
  time : t.denote → ℕ

@[expose] def DesNode.ofNDesI {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {t : Ty S₀} {L : Lay t} (D : NDesI w enc L) : DesNode w t where
  code := D.code
  len := D.len
  code_length := D.code_length
  qfree := D.qfree
  alloc := D.alloc
  time := D.time

@[expose] def desProdNode {S₀ : Sig} {w : ℕ} {t u : Ty S₀}
    (A : DesNode w t) (B : DesNode w u) : DesNode w (.prod t u) where
  code o := desProdP1 ++ (A.code (o + 6) ++ (desProdP2 ++ (B.code (o + 6 + A.len + 1) ++
    desRestoreR)))
  len := 6 + (A.len + (1 + (B.len + 2)))
  code_length o := by simp [desProdP1, desProdP2, desRestoreR, A.code_length, B.code_length]; omega
  qfree o := (qfree_lit rfl).append ((A.qfree _).append
    ((qfree_lit rfl).append ((B.qfree _).append (qfree_lit rfl))))
  alloc v := 3 + A.alloc v.1 + B.alloc v.2
  time v := 6 + (A.time v.1 + (1 + (B.time v.2 + 2)))

/-- Framed `ℕ` leaf deserializer saturating at `2 ^ k` via `1 <<< k` (`len = 53`). -/
@[expose] def ndesNatShift {S₀ : Sig} (w k : ℕ) : DesNode (S₀ := S₀) w .nat where
  code o := (rdNat o ++ clampShiftRegCode k) ++ [.store rR rN]
  len := 53
  code_length o := by simp [rdNat_length, clampShiftRegCode]
  qfree o := ((qfree_rdNat o).append (qfree_lit rfl)).append (qfree_lit rfl)
  alloc _ := 0
  time v := rdNatT v + 5

private theorem ndesNatShift_ok {S₀ : Sig} {w k : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    (hk : k < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o v : ℕ) (hc : BlockAt p o ((ndesNatShift (S₀ := S₀) w k).code o)) :
    ∃ g, DetB (spec := spec) w M p o 53
      (NDesPre w (BitCodec.encode v) 0) g
      (NDesPost w enc .nat (min v (2 ^ k)) (BitCodec.encode v) 0)
      (rdNatT v + 5) := by
  simp only [ndesNatShift] at hc
  have hb52 : (rdNat o ++ clampShiftRegCode k).length = 52 := by
    simp [rdNat_length, clampShiftRegCode]
  have hb := (blockAt_app hc hb52).1
  obtain ⟨hbR, hbC⟩ := blockAt_app hb (rdNat_length o)
  obtain ⟨gR, hgR⟩ := (rdAll w spec M p).1 o v hbR
  rw [rdNat_length] at hgR
  have hC : DetB (spec := spec) w M p (o + 48) 4 (fun c => c.data.regs rONE = 1)
      (execs (clampShiftRegCode k)) (fun _ _ => True) 4 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) (clampShiftRegCode k) (o + 48)
      hbC).mono' (fun c h1 => clampShiftRegCode_safe hk c h1) (fun _ _ _ _ => trivial) le_rfl
  have hRC := det_seq
    (hgR.mono' (Pre' := NDesPre w (BitCodec.encode v) 0) (fun c hpre => rdPre_of hpre)
      (fun _ _ _ h => h) le_rfl)
    hC (fun _ _ hpre hpost =>
      (hpost.2.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hpre.one)
  have hf2k : Fits w (2 ^ k) := Nat.pow_lt_pow_right (by decide) hk
  have hv' : Fits w (min v (2 ^ k)) := fits_mono hf2k (Nat.min_le_right v (2 ^ k))
  have hcapLe : 2 ^ k ≤ 2 ^ w - 1 := Nat.le_sub_one_of_lt hf2k
  refine leaf_ok (spec := spec) (enc := enc) (t := .nat) (min v (2 ^ k)) _ 0 (rdNatT v + 4) 52 rN _
    hb52 o _
    (hRC.mono' (fun c h => h) (fun c _ hpre hq => ?_) le_rfl) hc
  obtain ⟨⟨hN, hSB, hM, hRg⟩, -⟩ := hq
  have h1' : (gR c).data.regs rONE = 1 :=
    (hRg rONE (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hpre.one
  obtain ⟨hNc, hMc, hRgc⟩ := clampShiftRegCode_facts k (gR c) h1'
  have hmin : min (min v (2 ^ w - 1)) (2 ^ k) = min v (2 ^ k) := by
    rw [Nat.min_assoc, Nat.min_eq_right hcapLe]
  exact leafQ_of_rd (w := w) (enc := enc) (t := .nat) (min v (2 ^ k)) _ _
    (fun _ _ _ => ⟨rfl, hv'⟩) c _
    ⟨by rw [hNc, hN, hmin],
     by rw [hRgc rSB (by decide) (by decide) (by decide), hSB],
     by rw [hMc, hM],
     fun i d1 d2 d3 d4 d5 d6 => by
       rw [hRgc i d4 d1 d5, hRg i d1 d2 d3 d4 d5 d6]⟩

/-- Tag-less `.inl` wrapper over `DesNode`: reads zero extra tag bits and wraps `A`'s output in a
fresh `.inl` sum cell at `regHp` (`len = 9 + A.len`). -/
@[expose] def wrapInlCap {S₀ : Sig} {w : ℕ} {t : Ty S₀} (u : Ty S₀) (A : DesNode w t) :
    DesNode w (.sum t u) where
  code o := desSumArmP rZ ++ (A.code (o + 7) ++ desRestoreR)
  len := 7 + (A.len + 2)
  code_length o := by simp [desSumArmP, desRestoreR, A.code_length]; omega
  qfree o := (qfree_lit rfl).append ((A.qfree _).append (qfree_lit rfl))
  alloc a_or_b := match a_or_b with | .inl a => 3 + A.alloc a | .inr _ => 3
  time a_or_b := match a_or_b with | .inl a => 7 + (A.time a + 2) | .inr _ => 9

/-- Tag-less `.inr` wrapper over `DesNode`: reads zero extra tag bits and wraps `B`'s output in a
fresh `.inr` sum cell at `regHp` (`len = 9 + B.len`). -/
@[expose] def wrapInrCap {S₀ : Sig} {w : ℕ} (t : Ty S₀) {u : Ty S₀} (B : DesNode w u) :
    DesNode w (.sum t u) where
  code o := desSumArmP rONE ++ (B.code (o + 7) ++ desRestoreR)
  len := 7 + (B.len + 2)
  code_length o := by simp [desSumArmP, desRestoreR, B.code_length]; omega
  qfree o := (qfree_lit rfl).append ((B.qfree _).append (qfree_lit rfl))
  alloc a_or_b := match a_or_b with | .inl _ => 3 | .inr b => 3 + B.alloc b
  time a_or_b := match a_or_b with | .inl _ => 9 | .inr b => 7 + (B.time b + 2)

/-- Read one leading bit (`rdFix 1`) and dispatch to `onFalse` on `false` or `onTrue` on `true`,
producing the same target type `t` in both arms. -/
@[expose] def branchBitCap {S₀ : Sig} {w : ℕ} {t : Ty S₀}
    (onFalse onTrue : DesNode w t) : DesNode w t where
  code o := rdFix 1 o ++ iteC (.eq rN rZ) (o + 16)
    (fun o' => onTrue.code o')
    (fun o' => onFalse.code o')
  len := 16 + (onTrue.len + 2 + onFalse.len)
  code_length o := by simp [iteC, rdFix_length, onTrue.code_length, onFalse.code_length]; omega
  qfree o := (qfree_rdFix 1 o).append (qfree_iteC _ _ _ _
    (fun _ => onTrue.qfree _) (fun _ => onFalse.qfree _))
  alloc v := max (onFalse.alloc v) (onTrue.alloc v)
  time v := (16 * 1 + 8) + (max (onFalse.time v) (onTrue.time v) + 2)

private theorem wrapInlCap_ok {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {t u : Ty S₀} (A : DesNode w t)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o nA tA : ℕ) (bs : List Bool) (a : t.denote)
    (hc : BlockAt p o ((wrapInlCap u A).code o))
    (hA : ∃ gA, DetB (spec := spec) w M p (o + 7) A.len (NDesPre w bs nA) gA
      (NDesPost w enc t a bs nA) tA) :
    ∃ g, DetB (spec := spec) w M p o (wrapInlCap u A).len
      (NDesPre w bs (3 + nA)) g
      (NDesPost w enc (.sum t u) (.inl a) bs (3 + nA)) (7 + (tA + 2)) := by
  simp only [wrapInlCap] at hc ⊢
  obtain ⟨hPb, hrest⟩ := blockAt_app hc (by rfl : (desSumArmP rZ).length = 7)
  obtain ⟨hAc, hRb⟩ := blockAt_app hrest (A.code_length _)
  obtain ⟨gA, hgA⟩ := hA
  refine det_point _ _ (fun c0 _ hpre => ?_)
  have hpre0 : NDesPre w ([] ++ bs) (1 + 2 + nA) c0 := by
    simpa [show 1 + 2 + nA = 3 + nA by omega] using hpre
  have hRhp := hpre.Rhp
  have hfitH := hpre.fitH
  have h1 : c0.data.regs rONE = 1 := hpre.one
  have hz : c0.data.regs rZ = 0 := hpre.zero
  obtain ⟨mP, rPR, rPHp, rPo⟩ := desSumArmP_facts rZ (Or.inl rfl) c0 h1
  rw [hz] at mP
  have hsafeP : SafeAll w (desSumArmP rZ) c0 := by
    simp +decide [desSumArmP, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1]
    exact ⟨fits_mono hfitH (by omega), fits_mono hfitH (by omega), fits_mono hfitH (by omega)⟩
  obtain ⟨gE, hE⟩ := arm_coreQ (spec := spec) (M := M) (p := p) (enc := enc)
    (t := t) (t' := .sum t u) a (.inl a) [] bs nA A.len tA gA (desSumArmP rZ) 7 1 o c0 c0
    (Q := fun _ => True) rfl hPb
    (hgA.mono' (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    hRb hpre0 hsafeP (by rw [rPR]) (by rw [rPHp])
    (by simp [rPo rSB (by decide) (by decide) (by decide) (by decide)])
    (fun i hi hR' hh => rPo i hR' (nscr_ne hi).2.1 (nscr_ne hi).2.2.2.2.1 hh)
    (by rw [mP, Function.update_of_ne (by omega),
         Function.update_of_ne (by omega), Function.update_self])
    (by rw [mP, Function.update_self])
    (fun x hx hout => by
      rw [mP, Function.update_of_ne (by rcases hout with h' | h' <;> omega),
        Function.update_of_ne (by rcases hout with h' | h' <;> omega), Function.update_of_ne hx])
    (fun mem hlow hr hb' hle => ⟨by omega, hle, by omega,
      by rw [hlow _ (by omega) (by omega), mP, Function.update_of_ne (by omega),
           Function.update_self],
      Repr_lower_all (by omega) t a _ hr⟩)
    trivial
  exact ⟨gE, hE.mono' (fun c h => h) (fun c _ e hq => by subst e; simpa using hq rfl) le_rfl⟩

private theorem wrapInrCap_ok {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {t u : Ty S₀} (B : DesNode w u)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o nB tB : ℕ) (bs : List Bool) (bv : u.denote)
    (hc : BlockAt p o ((wrapInrCap t B).code o))
    (hB : ∃ gB, DetB (spec := spec) w M p (o + 7) B.len (NDesPre w bs nB) gB
      (NDesPost w enc u bv bs nB) tB) :
    ∃ g, DetB (spec := spec) w M p o (wrapInrCap t B).len
      (NDesPre w bs (3 + nB)) g
      (NDesPost w enc (.sum t u) (.inr bv) bs (3 + nB)) (7 + (tB + 2)) := by
  simp only [wrapInrCap] at hc ⊢
  obtain ⟨hPb, hrest⟩ := blockAt_app hc (by rfl : (desSumArmP rONE).length = 7)
  obtain ⟨hBc, hRb⟩ := blockAt_app hrest (B.code_length _)
  obtain ⟨gB, hgB⟩ := hB
  refine det_point _ _ (fun c0 _ hpre => ?_)
  have hpre0 : NDesPre w ([] ++ bs) (1 + 2 + nB) c0 := by
    simpa [show 1 + 2 + nB = 3 + nB by omega] using hpre
  have hRhp := hpre.Rhp
  have hfitH := hpre.fitH
  have h1 : c0.data.regs rONE = 1 := hpre.one
  obtain ⟨mP, rPR, rPHp, rPo⟩ := desSumArmP_facts rONE (Or.inr rfl) c0 h1
  rw [h1] at mP
  have hsafeP : SafeAll w (desSumArmP rONE) c0 := by
    simp +decide [desSumArmP, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1]
    exact ⟨fits_mono hfitH (by omega), fits_mono hfitH (by omega), fits_mono hfitH (by omega)⟩
  obtain ⟨gE, hE⟩ := arm_coreQ (spec := spec) (M := M) (p := p) (enc := enc)
    (t := u) (t' := .sum t u) bv (.inr bv) [] bs nB B.len tB gB (desSumArmP rONE) 7 1 o c0 c0
    (Q := fun _ => True) rfl hPb
    (hgB.mono' (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    hRb hpre0 hsafeP (by rw [rPR]) (by rw [rPHp])
    (by simp [rPo rSB (by decide) (by decide) (by decide) (by decide)])
    (fun i hi hR' hh => rPo i hR' (nscr_ne hi).2.1 (nscr_ne hi).2.2.2.2.1 hh)
    (by rw [mP, Function.update_of_ne (by omega),
         Function.update_of_ne (by omega), Function.update_self])
    (by rw [mP, Function.update_self])
    (fun x hx hout => by
      rw [mP, Function.update_of_ne (by rcases hout with h' | h' <;> omega),
        Function.update_of_ne (by rcases hout with h' | h' <;> omega), Function.update_of_ne hx])
    (fun mem hlow hr hb' hle => ⟨by omega, hle, by omega,
      by rw [hlow _ (by omega) (by omega), mP, Function.update_of_ne (by omega),
           Function.update_self],
      Repr_lower_all (by omega) u bv _ hr⟩)
    trivial
  exact ⟨gE, hE.mono' (fun c h => h) (fun c _ e hq => by subst e; simpa using hq rfl) le_rfl⟩

private theorem branchBitCap_ok_false {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {t : Ty S₀} (onFalse onTrue : DesNode w t)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o nF tF : ℕ) (bs : List Bool) (v : t.denote)
    (hc : BlockAt p o ((branchBitCap onFalse onTrue).code o))
    (hF : BlockAt p (o + 16 + onTrue.len + 2) (onFalse.code (o + 16 + onTrue.len + 2)) →
      ∃ gF, DetB (spec := spec) w M p (o + 16 + onTrue.len + 2) onFalse.len
        (NDesPre w bs nF) gF (NDesPost w enc t v bs nF) tF) :
    ∃ g, DetB (spec := spec) w M p o (branchBitCap onFalse onTrue).len
      (NDesPre w (false :: bs) nF) g
      (NDesPost w enc t v (false :: bs) nF) ((16 * 1 + 8) + (tF + 2)) := by
  simp only [branchBitCap] at hc ⊢
  obtain ⟨hRd, hI⟩ := blockAt_app hc (rdFix_length 1 o)
  obtain ⟨hbr, hj, _, hT⟩ := iteC_parts (p := p) hI
  simp only [onTrue.code_length, onFalse.code_length] at hbr hj hT
  obtain ⟨gF, hgF⟩ := hF hT
  refine det_point _ _ (fun c0 hpc hpre => ?_)
  obtain ⟨g0, hD0, hpc1, r1N, r1SB, m1, r1o⟩ :=
    tag_read (spec := spec) (M := M) (p := p) (rdAll w) false bs nF o c0 hpc hpre hRd
  obtain ⟨c1, hc1⟩ : ∃ c1, g0 c0 = c1 := ⟨_, rfl⟩
  rw [hc1] at hpc1 r1N r1SB m1 r1o
  have h1Z : c1.data.regs rZ = 0 := (r1o rZ (by decide)).trans hpre.zero
  have hpreF : NDesPre w bs nF (goto c1 (o + 16 + onTrue.len + 2)) := by
    refine ⟨hpre.wpos, (r1o rONE (by decide)).trans hpre.one, h1Z,
      (r1o rWR (by decide)).trans hpre.wr, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [goto_data, m1, r1o rC (by decide), r1SB]
      exact (Computational.Proofs.WordRAM.Native.Bits.bitsAt_append (xs := [false]) (ys := bs)).mp
        hpre.bits |>.2
    · simp only [goto_data, r1o rC (by decide), r1SB, r1o rR (by decide)]
      have hsr := hpre.sR; simp only [List.length_cons] at hsr
      have hdv : (c0.data.regs rSB + 1 + bs.length) / w =
          (c0.data.regs rSB + (bs.length + 1)) / w := by congr 1; omega
      omega
    · simp only [goto_data, r1o rR (by decide), r1o regHp (by decide)]; exact hpre.Rhp
    · simp only [goto_data, r1o rC (by decide), r1SB]
      exact fits_mono hpre.fitS (by simp only [List.length_cons]; omega)
    · simp only [goto_data, r1o regHp (by decide)]
      exact fits_mono hpre.fitH (by simp only [List.length_cons]; omega)
  have hI2 := det_ite_true (.eq rN rZ) (Pre := fun c => c = c1) hbr hj hgF
    (fun c _ e => by subst e; simp [condHolds, r1N, h1Z])
    (fun c _ e => by subst e; exact hpreF)
  have h01 := det_seq hD0 hI2 (fun c _ e _ => by rw [e, hc1])
  refine ⟨_, h01.mono' (fun c h => h) (fun c _ e ⟨_, hq⟩ _ => ?_) le_rfl⟩
  subst e; subst hc1
  obtain ⟨hpF, sbF, repF, memF, regsF⟩ := hq
  simp only [goto_data, r1o regHp (by decide), r1SB, m1, r1o rR (by decide)] at hpF sbF repF memF
  exact ⟨hpF, by simp only [List.length_cons]; omega, repF, memF,
    fun i hi hh => (regsF i hi hh).trans (r1o i hi)⟩

private theorem branchBitCap_ok_true {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {t : Ty S₀} (onFalse onTrue : DesNode w t)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o nT tT : ℕ) (bs : List Bool) (v : t.denote)
    (hc : BlockAt p o ((branchBitCap onFalse onTrue).code o))
    (hT : BlockAt p (o + 16 + 1) (onTrue.code (o + 16 + 1)) →
      ∃ gT, DetB (spec := spec) w M p (o + 16 + 1) onTrue.len
        (NDesPre w bs nT) gT (NDesPost w enc t v bs nT) tT) :
    ∃ g, DetB (spec := spec) w M p o (branchBitCap onFalse onTrue).len
      (NDesPre w (true :: bs) nT) g
      (NDesPost w enc t v (true :: bs) nT) ((16 * 1 + 8) + (tT + 2)) := by
  simp only [branchBitCap] at hc ⊢
  obtain ⟨hRd, hI⟩ := blockAt_app hc (rdFix_length 1 o)
  obtain ⟨hbr, hj, hE, _⟩ := iteC_parts (p := p) hI
  simp only [onTrue.code_length, onFalse.code_length] at hbr hj
  obtain ⟨gT, hgT⟩ := hT hE
  refine det_point _ _ (fun c0 hpc hpre => ?_)
  obtain ⟨g0, hD0, hpc1, r1N, r1SB, m1, r1o⟩ :=
    tag_read (spec := spec) (M := M) (p := p) (rdAll w) true bs nT o c0 hpc hpre hRd
  obtain ⟨c1, hc1⟩ : ∃ c1, g0 c0 = c1 := ⟨_, rfl⟩
  rw [hc1] at hpc1 r1N r1SB m1 r1o
  have h1Z : c1.data.regs rZ = 0 := (r1o rZ (by decide)).trans hpre.zero
  have hpreT : NDesPre w bs nT (goto c1 (o + 16 + 1)) := by
    refine ⟨hpre.wpos, (r1o rONE (by decide)).trans hpre.one, h1Z,
      (r1o rWR (by decide)).trans hpre.wr, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [goto_data, m1, r1o rC (by decide), r1SB]
      exact (Computational.Proofs.WordRAM.Native.Bits.bitsAt_append (xs := [true]) (ys := bs)).mp
        hpre.bits |>.2
    · simp only [goto_data, r1o rC (by decide), r1SB, r1o rR (by decide)]
      have hsr := hpre.sR; simp only [List.length_cons] at hsr
      have hdv : (c0.data.regs rSB + 1 + bs.length) / w =
          (c0.data.regs rSB + (bs.length + 1)) / w := by congr 1; omega
      omega
    · simp only [goto_data, r1o rR (by decide), r1o regHp (by decide)]; exact hpre.Rhp
    · simp only [goto_data, r1o rC (by decide), r1SB]
      exact fits_mono hpre.fitS (by simp only [List.length_cons]; omega)
    · simp only [goto_data, r1o regHp (by decide)]
      exact fits_mono hpre.fitH (by simp only [List.length_cons]; omega)
  have hI2 := det_ite_false (.eq rN rZ) (Pre := fun c => c = c1) hbr hj hgT
    (fun c _ e => by subst e; simp [condHolds, r1N, h1Z])
    (fun c _ e => by subst e; exact hpreT)
  have h01 := det_seq hD0 hI2 (fun c _ e _ => by rw [e, hc1])
  refine ⟨_, h01.mono' (fun c h => h) (fun c _ e ⟨_, hq⟩ _ => ?_) le_rfl⟩
  subst e; subst hc1
  obtain ⟨hpT, sbT, repT, memT, regsT⟩ := hq
  simp only [goto_data, r1o regHp (by decide), r1SB, m1, r1o rR (by decide)] at hpT sbT repT memT
  exact ⟨hpT, by simp only [goto_data, sbT, List.length_cons]; omega, repT, memT,
    fun i hi hh => (regsT i hi hh).trans (r1o i hi)⟩

/-- Layouts of the 5 `SM` query payload tuples over `atomicSig ℓ Pt`. -/
@[expose] def smTrPayLay (ℓ : ℕ) (Pt : Type) :
    Lay (S := atomicSig ℓ Pt) (.prod .bool (.prod PlainT (.opt BV512))) :=
  sLay ℓ Pt (.prod .bool (.prod PlainT (.opt BV512))) (adm_noTbl _ rfl)

@[expose] def smChPayLay (ℓ : ℕ) (Pt : Type) :
    Lay (S := atomicSig ℓ Pt) (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512)))) :=
  sLay ℓ Pt (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512)))) (adm_noTbl _ rfl)

@[expose] def smDlPayLay (ℓ : ℕ) (Pt : Type) :
    Lay (S := atomicSig ℓ Pt) (.prod .bool (B 32)) :=
  sLay ℓ Pt (.prod .bool (B 32)) (adm_noTbl _ rfl)

theorem smTrPayLay_layW {ℓ w : ℕ} {Pt : Type} : LayW w (smTrPayLay ℓ Pt) := by
  simp [smTrPayLay, sLay, LayW]

theorem smChPayLay_layW {ℓ w : ℕ} {Pt : Type} : LayW w (smChPayLay ℓ Pt) := by
  simp [smChPayLay, sLay, LayW]

theorem smDlPayLay_layW {ℓ w : ℕ} {Pt : Type} : LayW w (smDlPayLay ℓ Pt) := by
  simp [smDlPayLay, sLay, LayW]

/-- Native deserializer for `SessG ℓ` queries `BitCodec.encode sq` into `smQenc sq : smQT.denote`
(handling the left-associated `SM.spec` wire sum tags into right-associated `smQT`). -/
@[expose] def smQDes (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw : 0 < w) :
    DesNode (S₀ := atomicSig ℓ Pt) w (smQT (ℓ := ℓ) (Pt := Pt)) :=
  let tTr : Ty (atomicSig ℓ Pt) := .prod .bool (.prod PlainT (.opt BV512))
  let tCh : Ty (atomicSig ℓ Pt) := .prod .bool (.prod PlainT (.prod PlainT (.opt BV512)))
  let tDl : Ty (atomicSig ℓ Pt) := .prod .bool (B 32)
  let r3 : Ty (atomicSig ℓ Pt) := .sum tDl .bool
  let r2 : Ty (atomicSig ℓ Pt) := .sum tDl r3
  let r1 : Ty (atomicSig ℓ Pt) := .sum tCh r2
  let dTr := wrapInlCap r1 (.ofNDesI (ndes w (aEnc ℓ Pt) hw (smTrPayLay ℓ Pt) smTrPayLay_layW))
  let dCh := wrapInrCap tTr (wrapInlCap r2
    (.ofNDesI (ndes w (aEnc ℓ Pt) hw (smChPayLay ℓ Pt) smChPayLay_layW)))
  let dDl := wrapInrCap tTr (wrapInrCap tCh (wrapInlCap r3
    (.ofNDesI (ndes w (aEnc ℓ Pt) hw (smDlPayLay ℓ Pt) smDlPayLay_layW))))
  let dIj := wrapInrCap tTr (wrapInrCap tCh (wrapInrCap tDl (wrapInlCap .bool
    (.ofNDesI (ndes w (aEnc ℓ Pt) hw (smDlPayLay ℓ Pt) smDlPayLay_layW)))))
  let dCr := wrapInrCap tTr (wrapInrCap tCh (wrapInrCap tDl (wrapInrCap tDl
    (.ofNDesI (ndes w (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial)))))
  branchBitCap (branchBitCap (branchBitCap (branchBitCap dTr dCh) dDl) dIj) dCr

/-- Complete inner `DesNode` for `(e2eTargetGameCodecSat S ℓ Pt w).Q`. -/
@[expose] def bhQueryNode (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w) :
    DesNode (S₀ := atomicSig ℓ Pt) w (e2eTargetGameCodecSat S ℓ Pt w).Q :=
  let hw : 0 < w := by omega
  let tL := Ty.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S)
  let tR := Ty.prod .nat (smQT (ℓ := ℓ) (Pt := Pt))
  branchBitCap
    (wrapInlCap tR (.ofNDesI (ndes w (aEnc ℓ Pt) hw (kiOrCtlLayA S) (kiOrCtlLayA_layW S hw4))))
    (wrapInrCap tL (desProdNode (ndesNatShift w (w - 2)) (smQDes ℓ w Pt hw)))

/-- Phase-prefix deserializer code block for `BhG S ℓ` queries into
`(e2eTargetGameCodecSat S ℓ Pt w).Q` (`desPrologueN ++ nwP ++ bhQueryNode ++ load`). -/
@[expose] def bhQueryDesCode (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w)
    (o : ℕ) : List (RAMInstr numRegs) :=
  desPrologueN ++
    (nwP w regC rZ ++ ((bhQueryNode S ℓ w Pt hw4).code (o + 4 + 8) ++ [.load regX rR]))

/-- Static instruction count of `bhQueryDesCode` (`= 9034`, independent of `S, ℓ, w, Pt, o`). -/
@[expose] def bhQueryDesLen : ℕ := 9034

private theorem smQDes_len (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw : 0 < w) :
    (smQDes ℓ w Pt hw).len = 717 := by
  have h1 : (ndes w (aEnc ℓ Pt) hw (smTrPayLay ℓ Pt) smTrPayLay_layW).len = 127 := by
    rw [Computational.Proofs.WordRAM.Native.DesSlope.ndes_len_eq_layDesLenN (aEnc ℓ Pt) hw
      (smTrPayLay ℓ Pt) smTrPayLay_layW rfl]
    simp [smTrPayLay, sLay, Computational.Proofs.WordRAM.Native.SessLay.aFrame,
      layDesLenN, cpFrameLen]
  have h2 : (ndes w (aEnc ℓ Pt) hw (smChPayLay ℓ Pt) smChPayLay_layW).len = 169 := by
    rw [Computational.Proofs.WordRAM.Native.DesSlope.ndes_len_eq_layDesLenN (aEnc ℓ Pt) hw
      (smChPayLay ℓ Pt) smChPayLay_layW rfl]
    simp [smChPayLay, sLay, Computational.Proofs.WordRAM.Native.SessLay.aFrame,
      layDesLenN, cpFrameLen]
  have h3 : (ndes w (aEnc ℓ Pt) hw (smDlPayLay ℓ Pt) smDlPayLay_layW).len = 103 := by
    rw [Computational.Proofs.WordRAM.Native.DesSlope.ndes_len_eq_layDesLenN (aEnc ℓ Pt) hw
      (smDlPayLay ℓ Pt) smDlPayLay_layW rfl]
    simp [smDlPayLay, sLay, Computational.Proofs.WordRAM.Native.SessLay.aFrame,
      layDesLenN, cpFrameLen]
  have h4 : (ndes w (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial).len = 17 := rfl
  simp only [smQDes, branchBitCap, wrapInlCap, wrapInrCap, DesNode.ofNDesI, h1, h2, h3, h4]

theorem bhQueryDesCode_length (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w)
    (o : ℕ) :
    (bhQueryDesCode S ℓ w Pt hw4 o).length = bhQueryDesLen := by
  have hw0 : 0 < w := by omega
  have hkiL :
      (ndes w (aEnc ℓ Pt) hw0 (kiOrCtlLayA (ℓ := ℓ) (Pt := Pt) S)
        (kiOrCtlLayA_layW S hw4)).len = 8206 := by
    rw [Computational.Proofs.WordRAM.Native.DesSlope.ndes_len_eq_layDesLenN (aEnc ℓ Pt) hw0
      (kiOrCtlLayA S) (kiOrCtlLayA_layW S hw4) (kiOrCtlLayA_noList S), kiOrCtlLayA_desLenN]
  have hnode := (bhQueryNode S ℓ w Pt hw4).code_length (o + 4 + 8)
  have hsm := smQDes_len ℓ w Pt hw0
  simp only [bhQueryDesCode, desPrologueN, nwP, List.length_append, List.length_cons,
    List.length_nil, hnode]
  simp only [bhQueryNode, branchBitCap, wrapInlCap, wrapInrCap, desProdNode, ndesNatShift,
    DesNode.ofNDesI, hkiL, hsm, bhQueryDesLen]

/-! ### 2.4 `Phase.DesOK`, Linear `tD`, `QFree`, and `wideSum` for `bhQueryDesCode` -/

private theorem desProdNode_ok {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {t u : Ty S₀} (A : DesNode w t) (B : DesNode w u)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o n1 n2 t1 t2 : ℕ) (bs1 bs2 : List Bool) (v1 : t.denote) (v2 : u.denote)
    (hc : BlockAt p o ((desProdNode A B).code o))
    (hA : BlockAt p (o + 6) (A.code (o + 6)) →
      ∃ gA, DetB (spec := spec) w M p (o + 6) A.len (NDesPre w bs1 n1) gA
        (NDesPost w enc t v1 bs1 n1) t1)
    (hB : BlockAt p (o + 6 + A.len + 1) (B.code (o + 6 + A.len + 1)) →
      ∃ gB, DetB (spec := spec) w M p (o + 6 + A.len + 1) B.len (NDesPre w bs2 n2) gB
        (NDesPost w enc u v2 bs2 n2) t2) :
    ∃ g, DetB (spec := spec) w M p o (desProdNode A B).len
      (NDesPre w (bs1 ++ bs2) (3 + n1 + n2)) g
      (NDesPost w enc (.prod t u) (v1, v2) (bs1 ++ bs2) (3 + n1 + n2))
      (6 + (t1 + (1 + (t2 + 2)))) := by
  simp only [desProdNode] at hc ⊢
  obtain ⟨hP1, hrest⟩ := blockAt_app hc (by rfl : desProdP1.length = 6)
  obtain ⟨hAc, hrest⟩ := blockAt_app hrest (A.code_length _)
  obtain ⟨hP2, hrest⟩ := blockAt_app hrest (by rfl : desProdP2.length = 1)
  obtain ⟨hBc, hP3⟩ := blockAt_app hrest (B.code_length _)
  obtain ⟨gA, hgA⟩ := hA hAc
  obtain ⟨gB, hgB⟩ := hB hBc
  exact prod_core (spec := spec) v1 v2 bs1 bs2 n1 n2 A.len B.len t1 t2 o gA gB
    hgA hgB hP1 hP2 hP3

private theorem desNode_desFOKN {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {t : Ty S₀} (D : DesNode w t) (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (inp off inLen dstR : Fin numRegs) (Keep : Fin numRegs → Prop) (tD : ℕ → ℕ)
    (In : List Bool → t.denote → Prop)
    (hr : Computational.Proofs.WordRAM.Native.DesFOKN.NwRegs inp off) (hdH : dstR ≠ regHp)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧
      i ≠ rR ∧ i ≠ dstR)
    (hIn : ∀ bs v, In bs v →
      ∃ n t0, n + t0 + bs.length + w + 16 ≤ tD bs.length ∧
        (BlockAt p (o + 8) (D.code (o + 8)) →
          ∃ gD, DetB (spec := spec) w M p (o + 8) D.len
            (NDesPre w bs n) gD (NDesPost w enc t v bs n) t0))
    (hc : BlockAt p o (nwP w inp off ++ (D.code (o + 8) ++ [.load dstR rR]))) :
    DesFOKN (spec := spec) w M enc p o (8 + D.len + 1) hb inp off inLen dstR Keep t tD In := by
  intro pre bs v hv
  obtain ⟨n, t0, hbd, hDok⟩ := hIn bs v hv
  obtain ⟨hbP, hrest⟩ := blockAt_app hc (nwP_length w inp off)
  obtain ⟨hbD, hbL⟩ := blockAt_app hrest (D.code_length (o + 8))
  rw [show o + 8 + D.len = o + (8 + D.len) by omega] at hbL
  obtain ⟨gD, hD⟩ := hDok hbD
  have hplen : ∀ xs : List Bool, (packBits w xs).length = wordsFor w xs.length :=
    fun xs => Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_length hw xs
  let Pre := DesFPreN w hb inp off inLen (tD bs.length) pre bs
  have hP : DetB (spec := spec) w M p o 8 Pre (execs (nwP w inp off)) (fun _ _ => True) 8 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) (nwP w inp off) o hbP).mono'
      (fun c h => by
        obtain ⟨hoff, -, -, hin, -, -, hfit⟩ := h
        rw [hplen, List.length_append] at hin
        have := div_le_wordsFor (w := w) (pre.length + bs.length)
        have h2 := Nat.div_le_div_right (c := w) (Nat.le_add_right pre.length bs.length)
        refine nwP_safe hw hr c (fits_mono hfit ?_) (fits_mono hfit (by omega))
        rw [hoff]; omega)
      (fun _ _ _ _ => trivial) le_rfl
  have hL : DetB (spec := spec) w M p (o + (8 + D.len)) 1 (fun _ => True)
      (execs [.load dstR rR]) (fun _ _ => True) 1 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) [.load dstR rR] _ hbL).mono'
      (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ _ => trivial) le_rfl
  have h1 := det_seq hP hD (fun c _ hpre _ => by
    obtain ⟨m1, rWR1, rONE1, rZ1, rC1, rSB1, rR1, rHp1, -⟩ := nwP_facts (w := w) hr c
    obtain ⟨hoff, -, hW, hin, -, -, hfit⟩ := hpre
    rw [hplen, List.length_append] at hin
    have hdiv := div_le_wordsFor (w := w) (pre.length + bs.length)
    have hsp := div_split hw pre.length bs.length
    have hmod := Nat.mod_lt pre.length hw
    have h2 := Nat.div_le_div_right (c := w) (Nat.le_add_right pre.length bs.length)
    rw [hoff] at rC1 rSB1
    refine ⟨hw, rONE1, rZ1, rWR1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [m1, rC1, rSB1]
      exact bitsAt_norm hw
        (Computational.Proofs.WordRAM.Native.Bits.bitsAt_of_packBits_append hw hW)
    · rw [rC1, rSB1, rR1]; omega
    · rw [rR1, rHp1]; omega
    · rw [rC1, rSB1]; exact fits_mono hfit (by omega)
    · rw [rHp1]; exact fits_mono hfit (by omega))
  have h2 := det_seq h1 hL (fun _ _ _ _ => trivial)
  have hQF : QFree (nwP w inp off ++ (D.code (o + 8) ++ [RAMInstr.load dstR rR])) :=
    (qfree_nwP w inp off).append ((D.qfree (o + 8)).append (qfree_lit rfl))
  have hNQ := noQ_of_block hc hQF
  have hclen : (nwP w inp off ++ (D.code (o + 8) ++ [RAMInstr.load dstR rR])).length =
      8 + D.len + 1 := by
    simp [nwP_length, D.code_length]; omega
  rw [hclen] at hNQ
  refine ⟨_, h2.mono (fun c hc' => hc') (fun c c' hcc hh => ?_) (by omega)⟩
  obtain ⟨hpc, hpre⟩ := hcc
  obtain ⟨hpc', rfl, ⟨⟨-, hpost⟩, -⟩⟩ := hh
  refine ⟨hpc', ?_⟩
  have hq := DetB.queries h2 hNQ hpc hpre
  obtain ⟨m1, -, -, -, -, -, rR1, rHp1, r1o⟩ := nwP_facts (w := w) hr c
  obtain ⟨hHp, -, hRep, hMem, hRegs⟩ := hpost
  obtain ⟨mL, rLd, rLo⟩ := load_facts dstR (gD (execs (nwP w inp off) c))
  obtain ⟨-, -, -, -, -, hbhp, -⟩ := hpre
  have hRR : (gD (execs (nwP w inp off) c)).data.regs rR = c.data.regs regHp + 1 := by
    rw [hRegs rR (by decide) (by decide), rR1]
  have hHp' : (execs [.load dstR rR] (gD (execs (nwP w inp off) c))).data.regs regHp =
      c.data.regs regHp + 2 + n := by
    rw [rLo regHp (Ne.symm hdH), hHp, rHp1]
  refine ⟨?_, ?_, ?_, ?_, hq, fun i hi => ?_⟩
  · rw [hHp', mL, rLd, hRR]
    have := hRep hb (by rw [rHp1]; omega)
    rwa [rHp1, rR1] at this
  · rw [hHp']; omega
  · rw [hHp']; omega
  · intro a ha
    rw [mL, hMem a (by rw [rR1]; omega) (Or.inl (by rw [rHp1]; omega)), m1]
  · obtain ⟨hs, hh, h1', hz, hwr, hcc, hrr, hd⟩ := hKeep i hi
    obtain ⟨-, ht, -, -, -, hsb⟩ := nscr_ne hs
    rw [rLo i hd, hRegs i hs hh, r1o i hwr ht hcc hsb h1' hz hrr hh]

private theorem encode_party_eq (pt : Party) :
    BitCodec.encode pt = BitCodec.encode (partyToBool pt) := by
  cases pt <;> rfl

private theorem smTrPayLay_layOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (v : (Ty.prod (S := atomicSig ℓ Pt) .bool (.prod PlainT (.opt BV512))).denote) :
    LayOK (aEnc ℓ Pt) (smTrPayLay ℓ Pt) v := by
  rcases v with ⟨b, m, r?⟩
  simp only [smTrPayLay, sLay, LayOK,
    Computational.Proofs.WordRAM.Native.SessLay.aFrame, Option.getD_some]
  refine ⟨trivial, vector_bv8_length (n := ℓ) m,
    layOK_opt_allA _ (fun r => by simp only [LayOK]; exact encode_bitVec_length (w := 512) r) r?⟩

private theorem smChPayLay_layOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (v : (Ty.prod (S := atomicSig ℓ Pt) .bool
      (.prod PlainT (.prod PlainT (.opt BV512)))).denote) :
    LayOK (aEnc ℓ Pt) (smChPayLay ℓ Pt) v := by
  rcases v with ⟨b, m0, m1, r?⟩
  simp only [smChPayLay, sLay, LayOK,
    Computational.Proofs.WordRAM.Native.SessLay.aFrame, Option.getD_some]
  refine ⟨trivial, vector_bv8_length (n := ℓ) m0, vector_bv8_length (n := ℓ) m1,
    layOK_opt_allA _ (fun r => by simp only [LayOK]; exact encode_bitVec_length (w := 512) r) r?⟩

private theorem smDlPayLay_layOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (v : (Ty.prod (S := atomicSig ℓ Pt) .bool (B 32)).denote) :
    LayOK (aEnc ℓ Pt) (smDlPayLay ℓ Pt) v := by
  rcases v with ⟨b, c⟩
  simp only [smDlPayLay, sLay, LayOK,
    Computational.Proofs.WordRAM.Native.SessLay.aFrame, Option.getD_some]
  exact ⟨trivial, list_frameOK (α := BitVec 8) 8 encode_bitVec_length c⟩

private theorem smQDes_ok {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (sq : (CryptoVerification.E2E.RAM.SessG ℓ).Domain)
    (hf : Fits w (BitCodec.encode sq).length) :
    ∃ n t0, n + t0 ≤ 147 * (BitCodec.encode sq).length + 700 ∧
      ∀ o, BlockAt p o ((smQDes ℓ w Pt hw).code o) →
        ∃ g, DetB (spec := spec) w M p o (smQDes ℓ w Pt hw).len
          (NDesPre w (BitCodec.encode sq) n) g
          (NDesPost w (aEnc ℓ Pt) (smQT (ℓ := ℓ) (Pt := Pt)) (smQenc sq)
            (BitCodec.encode sq) n) t0 := by
  let tTr : Ty (atomicSig ℓ Pt) := .prod .bool (.prod PlainT (.opt BV512))
  let tCh : Ty (atomicSig ℓ Pt) := .prod .bool (.prod PlainT (.prod PlainT (.opt BV512)))
  let tDl : Ty (atomicSig ℓ Pt) := .prod .bool (B 32)
  let r3 : Ty (atomicSig ℓ Pt) := .sum tDl .bool
  let r2 : Ty (atomicSig ℓ Pt) := .sum tDl r3
  let r1 : Ty (atomicSig ℓ Pt) := .sum tCh r2
  let DTr := ndes w (aEnc ℓ Pt) hw (smTrPayLay ℓ Pt) smTrPayLay_layW
  let DCh := ndes w (aEnc ℓ Pt) hw (smChPayLay ℓ Pt) smChPayLay_layW
  let DDl := ndes w (aEnc ℓ Pt) hw (smDlPayLay ℓ Pt) smDlPayLay_layW
  let DCr := ndes w (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial
  let dTr := wrapInlCap r1 (.ofNDesI DTr)
  let dCh := wrapInrCap tTr (wrapInlCap r2 (.ofNDesI DCh))
  let dDl := wrapInrCap tTr (wrapInrCap tCh (wrapInlCap r3 (.ofNDesI DDl)))
  let dIj := wrapInrCap tTr (wrapInrCap tCh (wrapInrCap tDl (wrapInlCap .bool (.ofNDesI DDl))))
  let dCr := wrapInrCap tTr (wrapInrCap tCh (wrapInrCap tDl (wrapInrCap tDl (.ofNDesI DCr))))
  rcases sq with (((⟨pt, m, r?⟩ | ⟨pt, m0, m1, r?⟩) | ⟨pt, c⟩) | ⟨pt, c⟩) | pt
  · -- .tr: false :: false :: false :: false :: pay
    let v0 : tTr.denote := (partyToBool pt, (m, r?))
    have hbs : BitCodec.encode (Sum.inl (Sum.inl (Sum.inl (Sum.inl (pt, m, r?)))) :
        (CryptoVerification.E2E.RAM.SessG ℓ).Domain) =
        false :: false :: false :: false :: layEnc (aEnc ℓ Pt) (smTrPayLay ℓ Pt) v0 := by
      rw [smTrPayLay, sLay_layEnc]
      change false :: false :: false :: false ::
        (BitCodec.encode pt ++ (BitCodec.encode m ++ BitCodec.encode r?)) = _
      rw [encode_party_eq]; rfl
    have hf0 : Fits w (layEnc (aEnc ℓ Pt) (smTrPayLay ℓ Pt) v0).length := by
      rw [hbs] at hf; exact fits_mono hf (by simp only [List.length_cons]; omega)
    have hvf0 := valFitsW_of_noNatList (aEnc ℓ Pt) (smTrPayLay ℓ Pt) rfl v0 hf0
    have hsc : DTr.alloc v0 + DTr.time v0 ≤
        laySlope (smTrPayLay ℓ Pt) * (layEnc (aEnc ℓ Pt) (smTrPayLay ℓ Pt) v0).length +
          layConst (smTrPayLay ℓ Pt) :=
      ndes_slope_cost (enc := aEnc ℓ Pt) hw (smTrPayLay ℓ Pt) smTrPayLay_layW rfl v0
    have hsl : laySlope (smTrPayLay ℓ Pt) = 65 := by
      simp [smTrPayLay, sLay, laySlope]
    have hco : layConst (smTrPayLay ℓ Pt) = 378 := by
      simp [smTrPayLay, sLay, Computational.Proofs.WordRAM.Native.SessLay.aFrame,
        layConst, Frame.size]
    rw [hsl, hco] at hsc
    refine ⟨3 + DTr.alloc v0,
      24 + ((24 + ((24 + ((24 + ((7 + (DTr.time v0 + 2)) + 2)) + 2)) + 2)) + 2),
      ?_, fun o hc => ?_⟩
    · rw [hbs]; simp only [List.length_cons]; omega
    · rw [hbs]
      exact branchBitCap_ok_false _ dCr M p o _ _ _ _ hc (fun hc1 =>
        branchBitCap_ok_false _ dIj M p _ _ _ _ _ hc1 (fun hc2 =>
          branchBitCap_ok_false _ dDl M p _ _ _ _ _ hc2 (fun hc3 =>
            branchBitCap_ok_false dTr dCh M p _ _ _ _ _ hc3 (fun hc4 =>
              wrapInlCap_ok (.ofNDesI DTr) M p _ _ _ _ _ hc4
                (DTr.ok M p _ v0 (smTrPayLay_layOK v0) hvf0
                  (blockAt_app (blockAt_app hc4 (by rfl : (desSumArmP rZ).length = 7)).2
                    (DTr.code_length _)).1)))))
  · -- .ch: false :: false :: false :: true :: pay
    let v0 : tCh.denote := (partyToBool pt, (m0, (m1, r?)))
    have hbs : BitCodec.encode (Sum.inl (Sum.inl (Sum.inl (Sum.inr (pt, m0, m1, r?)))) :
        (CryptoVerification.E2E.RAM.SessG ℓ).Domain) =
        false :: false :: false :: true :: layEnc (aEnc ℓ Pt) (smChPayLay ℓ Pt) v0 := by
      rw [smChPayLay, sLay_layEnc]
      change false :: false :: false :: true ::
        (BitCodec.encode pt ++ (BitCodec.encode m0 ++ (BitCodec.encode m1 ++ BitCodec.encode r?))) = _
      rw [encode_party_eq]; rfl
    have hf0 : Fits w (layEnc (aEnc ℓ Pt) (smChPayLay ℓ Pt) v0).length := by
      rw [hbs] at hf; exact fits_mono hf (by simp only [List.length_cons]; omega)
    have hvf0 := valFitsW_of_noNatList (aEnc ℓ Pt) (smChPayLay ℓ Pt) rfl v0 hf0
    have hsc : DCh.alloc v0 + DCh.time v0 ≤
        laySlope (smChPayLay ℓ Pt) * (layEnc (aEnc ℓ Pt) (smChPayLay ℓ Pt) v0).length +
          layConst (smChPayLay ℓ Pt) :=
      ndes_slope_cost (enc := aEnc ℓ Pt) hw (smChPayLay ℓ Pt) smChPayLay_layW rfl v0
    have hsl : laySlope (smChPayLay ℓ Pt) = 65 := by
      simp [smChPayLay, sLay, laySlope]
    have hco : layConst (smChPayLay ℓ Pt) = 537 := by
      simp [smChPayLay, sLay, Computational.Proofs.WordRAM.Native.SessLay.aFrame,
        layConst, Frame.size]
    rw [hsl, hco] at hsc
    refine ⟨3 + (3 + DCh.alloc v0),
      24 + ((24 + ((24 + ((24 + ((7 + ((7 + (DCh.time v0 + 2)) + 2)) + 2)) + 2)) + 2)) + 2),
      ?_, fun o hc => ?_⟩
    · rw [hbs]; simp only [List.length_cons]; omega
    · rw [hbs]
      exact branchBitCap_ok_false _ dCr M p o _ _ _ _ hc (fun hc1 =>
        branchBitCap_ok_false _ dIj M p _ _ _ _ _ hc1 (fun hc2 =>
          branchBitCap_ok_false _ dDl M p _ _ _ _ _ hc2 (fun hc3 =>
            branchBitCap_ok_true dTr dCh M p _ _ _ _ _ hc3 (fun hc4 =>
              wrapInrCap_ok (wrapInlCap r2 (.ofNDesI DCh)) M p _ _ _ _ _ hc4
                (by
                  have hc5 := (blockAt_app (blockAt_app hc4
                    (by rfl : (desSumArmP rONE).length = 7)).2
                    ((wrapInlCap r2 (.ofNDesI DCh)).code_length _)).1
                  exact wrapInlCap_ok (.ofNDesI DCh) M p _ _ _ _ _ hc5
                    (DCh.ok M p _ v0 (smChPayLay_layOK v0) hvf0
                      (blockAt_app (blockAt_app hc5 (by rfl : (desSumArmP rZ).length = 7)).2
                        (DCh.code_length _)).1))))))
  · -- .dl: false :: false :: true :: pay
    let v0 : tDl.denote := (partyToBool pt, c)
    have hbs : BitCodec.encode (Sum.inl (Sum.inl (Sum.inr (pt, c))) :
        (CryptoVerification.E2E.RAM.SessG ℓ).Domain) =
        false :: false :: true :: layEnc (aEnc ℓ Pt) (smDlPayLay ℓ Pt) v0 := by
      rw [smDlPayLay, sLay_layEnc]
      change false :: false :: true :: (BitCodec.encode pt ++ BitCodec.encode c) = _
      rw [encode_party_eq]; rfl
    have hf0 : Fits w (layEnc (aEnc ℓ Pt) (smDlPayLay ℓ Pt) v0).length := by
      rw [hbs] at hf; exact fits_mono hf (by simp only [List.length_cons]; omega)
    have hvf0 := valFitsW_of_noNatList (aEnc ℓ Pt) (smDlPayLay ℓ Pt) rfl v0 hf0
    have hsc : DDl.alloc v0 + DDl.time v0 ≤
        laySlope (smDlPayLay ℓ Pt) * (layEnc (aEnc ℓ Pt) (smDlPayLay ℓ Pt) v0).length +
          layConst (smDlPayLay ℓ Pt) :=
      ndes_slope_cost (enc := aEnc ℓ Pt) hw (smDlPayLay ℓ Pt) smDlPayLay_layW rfl v0
    have hsl : laySlope (smDlPayLay ℓ Pt) = 65 := by
      simp [smDlPayLay, sLay, laySlope]
    have hco : layConst (smDlPayLay ℓ Pt) = 184 := by
      simp [smDlPayLay, sLay, Computational.Proofs.WordRAM.Native.SessLay.aFrame,
        layConst, Frame.size]
    rw [hsl, hco] at hsc
    refine ⟨3 + (3 + (3 + DDl.alloc v0)),
      24 + ((24 + ((24 + ((7 + ((7 + ((7 + (DDl.time v0 + 2)) + 2)) + 2)) + 2)) + 2)) + 2),
      ?_, fun o hc => ?_⟩
    · rw [hbs]; simp only [List.length_cons]; omega
    · rw [hbs]
      exact branchBitCap_ok_false _ dCr M p o _ _ _ _ hc (fun hc1 =>
        branchBitCap_ok_false _ dIj M p _ _ _ _ _ hc1 (fun hc2 =>
          branchBitCap_ok_true _ dDl M p _ _ _ _ _ hc2 (fun hc3 =>
            wrapInrCap_ok (wrapInrCap tCh (wrapInlCap r3 (.ofNDesI DDl))) M p _ _ _ _ _ hc3
              (by
                have hc4 := (blockAt_app (blockAt_app hc3
                  (by rfl : (desSumArmP rONE).length = 7)).2
                  ((wrapInrCap tCh (wrapInlCap r3 (.ofNDesI DDl))).code_length _)).1
                exact wrapInrCap_ok (wrapInlCap r3 (.ofNDesI DDl)) M p _ _ _ _ _ hc4
                  (by
                    have hc5 := (blockAt_app (blockAt_app hc4
                      (by rfl : (desSumArmP rONE).length = 7)).2
                      ((wrapInlCap r3 (.ofNDesI DDl)).code_length _)).1
                    exact wrapInlCap_ok (.ofNDesI DDl) M p _ _ _ _ _ hc5
                      (DDl.ok M p _ v0 (smDlPayLay_layOK v0) hvf0
                        (blockAt_app (blockAt_app hc5 (by rfl : (desSumArmP rZ).length = 7)).2
                          (DDl.code_length _)).1))))))
  · -- .ij: false :: true :: pay
    let v0 : tDl.denote := (partyToBool pt, c)
    have hbs : BitCodec.encode (Sum.inl (Sum.inr (pt, c)) :
        (CryptoVerification.E2E.RAM.SessG ℓ).Domain) =
        false :: true :: layEnc (aEnc ℓ Pt) (smDlPayLay ℓ Pt) v0 := by
      rw [smDlPayLay, sLay_layEnc]
      change false :: true :: (BitCodec.encode pt ++ BitCodec.encode c) = _
      rw [encode_party_eq]; rfl
    have hf0 : Fits w (layEnc (aEnc ℓ Pt) (smDlPayLay ℓ Pt) v0).length := by
      rw [hbs] at hf; exact fits_mono hf (by simp only [List.length_cons]; omega)
    have hvf0 := valFitsW_of_noNatList (aEnc ℓ Pt) (smDlPayLay ℓ Pt) rfl v0 hf0
    have hsc : DDl.alloc v0 + DDl.time v0 ≤
        laySlope (smDlPayLay ℓ Pt) * (layEnc (aEnc ℓ Pt) (smDlPayLay ℓ Pt) v0).length +
          layConst (smDlPayLay ℓ Pt) :=
      ndes_slope_cost (enc := aEnc ℓ Pt) hw (smDlPayLay ℓ Pt) smDlPayLay_layW rfl v0
    have hsl : laySlope (smDlPayLay ℓ Pt) = 65 := by
      simp [smDlPayLay, sLay, laySlope]
    have hco : layConst (smDlPayLay ℓ Pt) = 184 := by
      simp [smDlPayLay, sLay, Computational.Proofs.WordRAM.Native.SessLay.aFrame,
        layConst, Frame.size]
    rw [hsl, hco] at hsc
    refine ⟨3 + (3 + (3 + (3 + DDl.alloc v0))),
      24 + ((24 + ((7 + ((7 + ((7 + ((7 + (DDl.time v0 + 2)) + 2)) + 2)) + 2)) + 2)) + 2),
      ?_, fun o hc => ?_⟩
    · rw [hbs]; simp only [List.length_cons]; omega
    · rw [hbs]
      exact branchBitCap_ok_false _ dCr M p o _ _ _ _ hc (fun hc1 =>
        branchBitCap_ok_true _ dIj M p _ _ _ _ _ hc1 (fun hc2 =>
          wrapInrCap_ok (wrapInrCap tCh (wrapInrCap tDl (wrapInlCap .bool (.ofNDesI DDl))))
            M p _ _ _ _ _ hc2
            (by
              have hc3 := (blockAt_app (blockAt_app hc2
                (by rfl : (desSumArmP rONE).length = 7)).2
                ((wrapInrCap tCh (wrapInrCap tDl (wrapInlCap .bool (.ofNDesI DDl)))).code_length
                  _)).1
              exact wrapInrCap_ok (wrapInrCap tDl (wrapInlCap .bool (.ofNDesI DDl)))
                M p _ _ _ _ _ hc3
                (by
                  have hc4 := (blockAt_app (blockAt_app hc3
                    (by rfl : (desSumArmP rONE).length = 7)).2
                    ((wrapInrCap tDl (wrapInlCap .bool (.ofNDesI DDl))).code_length _)).1
                  exact wrapInrCap_ok (wrapInlCap .bool (.ofNDesI DDl)) M p _ _ _ _ _ hc4
                    (by
                      have hc5 := (blockAt_app (blockAt_app hc4
                        (by rfl : (desSumArmP rONE).length = 7)).2
                        ((wrapInlCap .bool (.ofNDesI DDl)).code_length _)).1
                      exact wrapInlCap_ok (.ofNDesI DDl) M p _ _ _ _ _ hc5
                        (DDl.ok M p _ v0 (smDlPayLay_layOK v0) hvf0
                          (blockAt_app (blockAt_app hc5 (by rfl : (desSumArmP rZ).length = 7)).2
                            (DDl.code_length _)).1))))))
  · -- .cr: true :: pay
    let v0 : Bool := partyToBool pt
    have hbs : BitCodec.encode (Sum.inr pt :
        (CryptoVerification.E2E.RAM.SessG ℓ).Domain) =
        true :: layEnc (aEnc ℓ Pt) (boolLayA (ℓ := ℓ) (Pt := Pt)) v0 := by
      rw [boolLayA_layEnc]
      change true :: BitCodec.encode pt = _
      rw [encode_party_eq]
    have hsc : DCr.alloc v0 + DCr.time v0 ≤
        laySlope (boolLayA (ℓ := ℓ) (Pt := Pt)) *
          (layEnc (aEnc ℓ Pt) (boolLayA (ℓ := ℓ) (Pt := Pt)) v0).length +
          layConst (boolLayA (ℓ := ℓ) (Pt := Pt)) :=
      ndes_slope_cost (enc := aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl v0
    have hsl : laySlope (boolLayA (ℓ := ℓ) (Pt := Pt)) = 0 := rfl
    have hco : layConst (boolLayA (ℓ := ℓ) (Pt := Pt)) = 25 := rfl
    rw [hsl, hco] at hsc
    refine ⟨3 + (3 + (3 + (3 + DCr.alloc v0))),
      24 + ((7 + ((7 + ((7 + ((7 + (DCr.time v0 + 2)) + 2)) + 2)) + 2)) + 2),
      ?_, fun o hc => ?_⟩
    · rw [hbs]; simp only [List.length_cons]; omega
    · rw [hbs]
      exact branchBitCap_ok_true _ dCr M p o _ _ _ _ hc (fun hc1 =>
        wrapInrCap_ok (wrapInrCap tCh (wrapInrCap tDl (wrapInrCap tDl (.ofNDesI DCr))))
          M p _ _ _ _ _ hc1
          (by
            have hc2 := (blockAt_app (blockAt_app hc1
              (by rfl : (desSumArmP rONE).length = 7)).2
              ((wrapInrCap tCh (wrapInrCap tDl (wrapInrCap tDl (.ofNDesI DCr)))).code_length _)).1
            exact wrapInrCap_ok (wrapInrCap tDl (wrapInrCap tDl (.ofNDesI DCr)))
              M p _ _ _ _ _ hc2
              (by
                have hc3 := (blockAt_app (blockAt_app hc2
                  (by rfl : (desSumArmP rONE).length = 7)).2
                  ((wrapInrCap tDl (wrapInrCap tDl (.ofNDesI DCr))).code_length _)).1
                exact wrapInrCap_ok (wrapInrCap tDl (.ofNDesI DCr)) M p _ _ _ _ _ hc3
                  (by
                    have hc4 := (blockAt_app (blockAt_app hc3
                      (by rfl : (desSumArmP rONE).length = 7)).2
                      ((wrapInrCap tDl (.ofNDesI DCr)).code_length _)).1
                    exact wrapInrCap_ok (.ofNDesI DCr) M p _ _ _ _ _ hc4
                      (DCr.ok M p _ v0 (boolLayA_layOK v0) trivial
                        (blockAt_app (blockAt_app hc4 (by rfl : (desSumArmP rONE).length = 7)).2
                          (DCr.code_length _)).1)))))

private theorem bhQueryNode_ok {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw4 : 4 ≤ w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (t : (BhG S ℓ).Domain) (hf : Fits w ((bhGame S ℓ).encQ t).length) :
    ∃ n t0, n + t0 ≤ 211 * ((bhGame S ℓ).encQ t).length + 2099 ∧
      ∀ o, BlockAt p o ((bhQueryNode S ℓ w Pt hw4).code o) →
        ∃ g, DetB (spec := spec) w M p o (bhQueryNode S ℓ w Pt hw4).len
          (NDesPre w ((bhGame S ℓ).encQ t) n) g
          (NDesPost w (aEnc ℓ Pt) (e2eTargetGameCodecSat S ℓ Pt w).Q
            ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) ((bhGame S ℓ).encQ t) n) t0 := by
  have hw0 : 0 < w := by omega
  let tL := Ty.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S)
  let tR := Ty.prod .nat (smQT (ℓ := ℓ) (Pt := Pt))
  let DKi := ndes w (aEnc ℓ Pt) hw0 (kiOrCtlLayA (ℓ := ℓ) (Pt := Pt) S) (kiOrCtlLayA_layW S hw4)
  rcases t with (kq | cq) | ⟨i, sq⟩
  · -- KeyIndQuery: false :: false :: BitCodec.encode kq
    let v0 : tL.denote := .inl (keyIndQenc kq)
    have hbs : (bhGame S ℓ).encQ (.inl (.inl kq)) =
        false :: layEnc (aEnc ℓ Pt) (kiOrCtlLayA S) v0 := by
      rw [kiOrCtlLayA, Computational.Proofs.WordRAM.Native.DesComb.layEnc_sum_inl,
        keyIndQLayA_layEnc]
      rfl
    have hl0 : LayOK (aEnc ℓ Pt) (kiOrCtlLayA S) v0 := by
      rw [kiOrCtlLayA]; dsimp only [v0]; unfold LayOK
      exact keyIndQLayA_layOK (ℓ := ℓ) (Pt := Pt) S kq
    have hf0 : Fits w (layEnc (aEnc ℓ Pt) (kiOrCtlLayA S) v0).length := by
      rw [hbs] at hf; exact fits_mono hf (by simp only [List.length_cons]; omega)
    have hvf0 := valFitsW_of_noNatList (aEnc ℓ Pt) (kiOrCtlLayA S) (kiOrCtlLayA_noNatList S) v0 hf0
    have hsc : DKi.alloc v0 + DKi.time v0 ≤
        laySlope (kiOrCtlLayA (ℓ := ℓ) (Pt := Pt) S) *
          (layEnc (aEnc ℓ Pt) (kiOrCtlLayA S) v0).length +
          layConst (kiOrCtlLayA (ℓ := ℓ) (Pt := Pt) S) :=
      ndes_slope_cost (enc := aEnc ℓ Pt) hw0 (kiOrCtlLayA S) (kiOrCtlLayA_layW S hw4)
        (kiOrCtlLayA_noList S) v0
    rw [kiOrCtlLayA_laySlope, kiOrCtlLayA_layConst] at hsc
    refine ⟨3 + DKi.alloc v0, 24 + ((7 + (DKi.time v0 + 2)) + 2), ?_, fun o hc => ?_⟩
    · rw [hbs]; simp only [List.length_cons]; omega
    · rw [hbs]
      exact branchBitCap_ok_false (wrapInlCap tR (.ofNDesI DKi))
        (wrapInrCap tL (desProdNode (ndesNatShift w (w - 2)) (smQDes ℓ w Pt hw0)))
        M p o _ _ _ _ hc (fun hc1 =>
          wrapInlCap_ok (.ofNDesI DKi) M p _ _ _ _ _ hc1
            (DKi.ok M p _ v0 hl0 hvf0
              (blockAt_app (blockAt_app hc1 (by rfl : (desSumArmP rZ).length = 7)).2
                (DKi.code_length _)).1))
  · -- BHDRCtlQuery.startDR sid: false :: true :: BitCodec.encode sid
    cases cq with
    | startDR sid =>
      let v0 : tL.denote := .inr (sidV sid)
      have hbs : (bhGame S ℓ).encQ (.inl (.inr (.startDR sid))) =
          false :: layEnc (aEnc ℓ Pt) (kiOrCtlLayA S) v0 := by
        rw [kiOrCtlLayA, Computational.Proofs.WordRAM.Native.DesComb.layEnc_sum_inr,
          sidLayA_layEnc]
        rfl
      have hl0 : LayOK (aEnc ℓ Pt) (kiOrCtlLayA S) v0 := by
        rw [kiOrCtlLayA]; dsimp only [v0]; unfold LayOK
        exact sidLayA_layOK (ℓ := ℓ) (Pt := Pt) S (sidV sid)
      have hf0 : Fits w (layEnc (aEnc ℓ Pt) (kiOrCtlLayA S) v0).length := by
        rw [hbs] at hf; exact fits_mono hf (by simp only [List.length_cons]; omega)
      have hvf0 := valFitsW_of_noNatList (aEnc ℓ Pt) (kiOrCtlLayA S) (kiOrCtlLayA_noNatList S) v0
        hf0
      have hsc : DKi.alloc v0 + DKi.time v0 ≤
          laySlope (kiOrCtlLayA (ℓ := ℓ) (Pt := Pt) S) *
            (layEnc (aEnc ℓ Pt) (kiOrCtlLayA S) v0).length +
            layConst (kiOrCtlLayA (ℓ := ℓ) (Pt := Pt) S) :=
        ndes_slope_cost (enc := aEnc ℓ Pt) hw0 (kiOrCtlLayA S) (kiOrCtlLayA_layW S hw4)
          (kiOrCtlLayA_noList S) v0
      rw [kiOrCtlLayA_laySlope, kiOrCtlLayA_layConst] at hsc
      refine ⟨3 + DKi.alloc v0, 24 + ((7 + (DKi.time v0 + 2)) + 2), ?_, fun o hc => ?_⟩
      · rw [hbs]; simp only [List.length_cons]; omega
      · rw [hbs]
        exact branchBitCap_ok_false (wrapInlCap tR (.ofNDesI DKi))
          (wrapInrCap tL (desProdNode (ndesNatShift w (w - 2)) (smQDes ℓ w Pt hw0)))
          M p o _ _ _ _ hc (fun hc1 =>
            wrapInlCap_ok (.ofNDesI DKi) M p _ _ _ _ _ hc1
              (DKi.ok M p _ v0 hl0 hvf0
                (blockAt_app (blockAt_app hc1 (by rfl : (desSumArmP rZ).length = 7)).2
                  (DKi.code_length _)).1))
  · -- SM query: true :: (BitCodec.encode i ++ BitCodec.encode sq)
    have hbs : (bhGame S ℓ).encQ (.inr ⟨i, sq⟩) =
        true :: (BitCodec.encode i ++ BitCodec.encode sq) := rfl
    have hfsq : Fits w (BitCodec.encode sq).length := by
      rw [hbs] at hf
      exact fits_mono hf (by simp only [List.length_cons, List.length_append]; omega)
    obtain ⟨n2, t2, hsc2, hok2⟩ := smQDes_ok (Pt := Pt) hw0 (spec := spec) M p sq hfsq
    have hklt : w - 2 < w := by omega
    refine ⟨3 + (3 + 0 + n2),
      24 + ((7 + ((6 + ((rdNatT i + 5) + (1 + (t2 + 2)))) + 2)) + 2),
      ?_, fun o hc => ?_⟩
    · rw [hbs]; simp only [rdNatT, List.length_cons, List.length_append]; omega
    · rw [hbs]
      exact branchBitCap_ok_true (wrapInlCap tR (.ofNDesI DKi))
        (wrapInrCap tL (desProdNode (ndesNatShift w (w - 2)) (smQDes ℓ w Pt hw0)))
        M p o _ _ _ _ hc (fun hc1 =>
          wrapInrCap_ok (desProdNode (ndesNatShift w (w - 2)) (smQDes ℓ w Pt hw0))
            M p _ _ _ _ _ hc1
            (by
              have hc2 := (blockAt_app (blockAt_app hc1
                (by rfl : (desSumArmP rONE).length = 7)).2
                ((desProdNode (ndesNatShift (S₀ := atomicSig ℓ Pt) w (w - 2))
                  (smQDes ℓ w Pt hw0)).code_length _)).1
              exact desProdNode_ok (ndesNatShift w (w - 2)) (smQDes ℓ w Pt hw0)
                M p _ 0 n2 (rdNatT i + 5) t2 (BitCodec.encode i) (BitCodec.encode sq)
                (min i (2 ^ (w - 2))) (smQenc sq) hc2
                (fun hcA => ndesNatShift_ok (enc := aEnc ℓ Pt) hklt M p _ i hcA)
                (fun hcB => hok2 _ hcB)))

/-- Linear time/heap budget of `bhQueryDesCode` on an `n`-bit wire query (`215 * n + w + 2200`,
independent of `S`, `ℓ`, and `Pt`). -/
@[expose] def bhQueryTD (w n : ℕ) : ℕ := 215 * n + w + 2200

theorem bhQueryTD_mono {w n m : ℕ} (h : n ≤ m) : bhQueryTD w n ≤ bhQueryTD w m := by
  unfold bhQueryTD; omega

/-- Canonical input relation for `BhG S ℓ` query deserialization up to wire bit-cap `cap`. -/
@[expose] def InBhQ (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w cap : ℕ)
    (bs : List Bool) (q : (e2eTargetGameCodecSat S ℓ Pt w).Q.denote) : Prop :=
  ∃ t : (BhG S ℓ).Domain,
    bs = (bhGame S ℓ).encQ t ∧
    q = (e2eTargetGameCodecSat S ℓ Pt w).qenc t ∧
    bs.length ≤ cap ∧
    Fits w bs.length

private theorem bhInnerTD_add_four (w n : ℕ) :
    4 + (212 * n + w + 2115) ≤ bhQueryTD w n := by
  unfold bhQueryTD; omega

private theorem bhQueryNode_len (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w) :
    (bhQueryNode S ℓ w Pt hw4).len = 9021 := by
  have hw0 : 0 < w := by omega
  have hkiL :
      (ndes w (aEnc ℓ Pt) hw0 (kiOrCtlLayA (ℓ := ℓ) (Pt := Pt) S)
        (kiOrCtlLayA_layW S hw4)).len = 8206 := by
    rw [Computational.Proofs.WordRAM.Native.DesSlope.ndes_len_eq_layDesLenN (aEnc ℓ Pt) hw0
      (kiOrCtlLayA S) (kiOrCtlLayA_layW S hw4) (kiOrCtlLayA_noList S), kiOrCtlLayA_desLenN]
  have hsm := smQDes_len ℓ w Pt hw0
  simp [bhQueryNode, branchBitCap, wrapInlCap, wrapInrCap, desProdNode, ndesNatShift,
    DesNode.ofNDesI, hkiL, hsm]

private theorem bhQueryNode_len_eq (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w) :
    4 + (8 + (bhQueryNode S ℓ w Pt hw4).len + 1) = bhQueryDesLen := by
  simp [bhQueryNode_len S ℓ w Pt hw4, bhQueryDesLen]

/-- **`Phase.DesOK` for `bhQueryDesCode` on any input relation `In` whose pairs arise from
`(bhGame S ℓ).encQ` with `Fits w |bs|` and `bhQueryTD w |bs| ≤ T`.** -/
theorem bhQueryDes_desOK {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw4 : 4 ≤ w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB T : ℕ) (In : List Bool → (e2eTargetGameCodecSat S ℓ Pt w).Q.denote → Prop)
    (hIn : ∀ bs q, In bs q → ∃ t : (BhG S ℓ).Domain,
      bs = (bhGame S ℓ).encQ t ∧
      q = (e2eTargetGameCodecSat S ℓ Pt w).qenc t ∧
      Fits w bs.length ∧
      bhQueryTD w bs.length ≤ T)
    (hc : BlockAt p o (bhQueryDesCode S ℓ w Pt hw4 o)) :
    DesOK (spec := spec) w M (aEnc ℓ Pt) p o bhQueryDesLen HB T
      (e2eTargetGameCodecSat S ℓ Pt w).Q In := by
  have hw0 : 0 < w := by omega
  obtain ⟨hpro, hnw⟩ := blockAt_app hc desPrologueN_length
  let innerTD : ℕ → ℕ := fun n => 212 * n + w + 2115
  have hinner : DesFOKN (spec := spec) w M (aEnc ℓ Pt) p (o + 4)
      (8 + (bhQueryNode S ℓ w Pt hw4).len + 1) HB regC rZ regT regX (· = regSt)
      (e2eTargetGameCodecSat S ℓ Pt w).Q innerTD In :=
    desNode_desFOKN (bhQueryNode S ℓ w Pt hw4) hw0 M p (o + 4) HB regC rZ regT regX
      (· = regSt) innerTD In nwRegs_regC_rZ regX_ne_regHp keep_regSt
      (fun bs q hq => by
        obtain ⟨t, rfl, rfl, hf, -⟩ := hIn bs q hq
        obtain ⟨n, t0, hbd, hok⟩ := bhQueryNode_ok (Pt := Pt) hw4 (spec := spec) M p t hf
        exact ⟨n, t0, by dsimp only [innerTD]; omega, fun hb => hok (o + 4 + 8) hb⟩)
      hnw
  have hd := DesFOKN.toDesOK hpro hinner rfl (fun bs q hq =>
    le_trans (bhInnerTD_add_four w bs.length) (hIn bs q hq).choose_spec.2.2.2)
  exact @Eq.ndrec ℕ (4 + (8 + (bhQueryNode S ℓ w Pt hw4).len + 1))
    (fun L => DesOK (spec := spec) w M (aEnc ℓ Pt) p o L HB T
      (e2eTargetGameCodecSat S ℓ Pt w).Q In)
    hd bhQueryDesLen (bhQueryNode_len_eq S ℓ w Pt hw4)

theorem bhQueryDesCode_qfree (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w)
    (o : ℕ) : QFree (bhQueryDesCode S ℓ w Pt hw4 o) :=
  (qfree_lit rfl).append
    ((qfree_nwP w regC rZ).append
      (((bhQueryNode S ℓ w Pt hw4).qfree (o + 4 + 8)).append (qfree_lit rfl)))

private theorem sp_rdFix1 {N o : ℕ} (h1 : 1 ≤ N) (ho : o + 16 ≤ N) :
    SmallP N (rdFix 1 o) := by
  unfold rdFix
  simp only [smallP_append]
  refine ⟨by simp [SmallP, SmallF]; omega, ?_⟩
  refine sp_loopC (lB := 11) (by simp) (by omega) ?_
  simp only [smallP_append]
  exact ⟨sp_rdBit N rC rSB, by simp [SmallP, SmallF]⟩

private theorem ws_wrapInlCap {S₀ : Sig} {w N o : ℕ} {t : Ty S₀} (u : Ty S₀) (A : DesNode w t)
    (h16 : 16 ≤ N) :
    wideSum N ((wrapInlCap u A).code o) = wideSum N (A.code (o + 7)) := by
  have h15 : 15 ≤ N := by omega
  simp only [wrapInlCap, wideSum_append]
  have h1 : wideSum N (desSumArmP rZ) = 0 :=
    wideSum_of_smallP h15 (by simp [desSumArmP, SmallP, SmallF])
  have h2 : wideSum N desRestoreR = 0 :=
    wideSum_of_smallP h15 (by simp [desRestoreR, SmallP, SmallF])
  omega

private theorem ws_wrapInrCap {S₀ : Sig} {w N o : ℕ} (t : Ty S₀) {u : Ty S₀} (B : DesNode w u)
    (h16 : 16 ≤ N) :
    wideSum N ((wrapInrCap t B).code o) = wideSum N (B.code (o + 7)) := by
  have h15 : 15 ≤ N := by omega
  simp only [wrapInrCap, wideSum_append]
  have h1 : wideSum N (desSumArmP rONE) = 0 :=
    wideSum_of_smallP h15 (by simp [desSumArmP, SmallP, SmallF])
  have h2 : wideSum N desRestoreR = 0 :=
    wideSum_of_smallP h15 (by simp [desRestoreR, SmallP, SmallF])
  omega

private theorem ws_desProdNode {S₀ : Sig} {w N o : ℕ} {t u : Ty S₀}
    (A : DesNode w t) (B : DesNode w u) (h16 : 16 ≤ N) :
    wideSum N ((desProdNode A B).code o) =
      wideSum N (A.code (o + 6)) + wideSum N (B.code (o + 6 + A.len + 1)) := by
  have h15 : 15 ≤ N := by omega
  simp only [desProdNode, wideSum_append]
  have h1 : wideSum N desProdP1 = 0 :=
    wideSum_of_smallP h15 (by simp [desProdP1, SmallP, SmallF])
  have h2 : wideSum N desProdP2 = 0 :=
    wideSum_of_smallP h15 (by simp [desProdP2, SmallP, SmallF])
  have h3 : wideSum N desRestoreR = 0 :=
    wideSum_of_smallP h15 (by simp [desRestoreR, SmallP, SmallF])
  omega

private theorem ws_branchBitCap {S₀ : Sig} {w N o : ℕ} {t : Ty S₀}
    (onFalse onTrue : DesNode w t) (h16 : 16 ≤ N) (ho : o + (branchBitCap onFalse onTrue).len ≤ N) :
    wideSum N ((branchBitCap onFalse onTrue).code o) =
      wideSum N (onTrue.code (o + 16 + 1)) + wideSum N (onFalse.code (o + 16 + onTrue.len + 2)) := by
  have h15 : 15 ≤ N := by omega
  simp only [branchBitCap] at ho ⊢
  rw [wideSum_append]
  have hrd : wideSum N (rdFix 1 o) = 0 :=
    wideSum_of_smallP h15 (sp_rdFix1 (by omega) (by omega))
  change wideSum N (rdFix 1 o) +
    wideSum N (.branch (.eq rN rZ) (o + 16 + (onTrue.code (o + 16 + 1)).length + 2) ::
      (onTrue.code (o + 16 + 1) ++
        .jump (o + 16 + ((onTrue.code (o + 16 + 1)).length + 2 +
          (onFalse.code (o + 16 + (onTrue.code (o + 16 + 1)).length + 2)).length)) ::
          onFalse.code (o + 16 + (onTrue.code (o + 16 + 1)).length + 2))) = _
  simp only [onTrue.code_length, onFalse.code_length, wideSum_cons, wideSum_append, hrd]
  have hb : wideBits N (.branch (.eq rN rZ) (o + 16 + onTrue.len + 2)) = 0 :=
    Computational.Proofs.WordRAM.Compile.CodeSize.wideBits_eq_zero
      (Computational.Proofs.WordRAM.Compile.CodeSizeCompile.instrFieldsLe_of_smallF h15
        (by simp [SmallF]; omega))
  have hj : wideBits N (.jump (o + 16 + (onTrue.len + 2 + onFalse.len))) = 0 :=
    Computational.Proofs.WordRAM.Compile.CodeSize.wideBits_eq_zero
      (Computational.Proofs.WordRAM.Compile.CodeSizeCompile.instrFieldsLe_of_smallF h15
        (by simp [SmallF]; omega))
  omega

private theorem ws_plainBase {ℓ w N o : ℕ} {Pt : Type} [BitCodec Pt] (hw : 0 < w)
    (h16 : 16 ≤ N) (ho : o + 33 ≤ N) :
    wideSum N ((ndes w (aEnc ℓ Pt) hw
      (Lay.base (S := atomicSig ℓ Pt) AtomicSort.plain (.fixed (8 * ℓ)))
      (show LayW w (Lay.base (S := atomicSig ℓ Pt) AtomicSort.plain (.fixed (8 * ℓ)))
        from trivial)).code o) =
      wideBits N (.const rN (8 * ℓ)) := by
  have h15 : 15 ≤ N := by omega
  have hcp : SmallP N (cpN (o + 1 + 1)) :=
    (Computational.Proofs.WordRAM.Native.DesSlope.sp_cpFrame (.fixed 1) (o + 1)
      (by simp [frameMaxK]; omega) (by simp [cpFrameLen]; omega)).2
  have hc0 : wideBits N (.const rI 0) = 0 :=
    Computational.Proofs.WordRAM.Compile.CodeSize.wideBits_eq_zero
      (Computational.Proofs.WordRAM.Compile.CodeSizeCompile.instrFieldsLe_of_smallF h15
        (by simp [SmallF]))
  have hcp0 : wideSum N (cpN (o + 1 + 1)) = 0 := wideSum_of_smallP h15 hcp
  have hbf0 : wideSum N Computational.Proofs.WordRAM.Native.Code.baseFin = 0 :=
    wideSum_of_smallP h15
      (by simp [Computational.Proofs.WordRAM.Native.Code.baseFin, SmallP, SmallF])
  have hst0 : wideSum N [.store rR rN] = 0 :=
    wideSum_of_smallP h15 (by simp [SmallP, SmallF])
  dsimp only [ndes, Computational.Proofs.WordRAM.Native.DesI.ndesBase,
    Computational.Proofs.WordRAM.Native.Code.rdBase, cpFrame]
  rw [wideSum_append, hst0, wideSum_cons, hc0, wideSum_append, hbf0, wideSum_cons, hcp0]
  omega

private theorem ws_ndesProd {S₀ : Sig} {w N o : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {t u : Ty S₀} {L1 : Lay t} {L2 : Lay u} (A : NDesI w enc L1) (B : NDesI w enc L2)
    (h16 : 16 ≤ N) :
    wideSum N ((Computational.Proofs.WordRAM.Native.DesComb.ndesProd A B).code o) =
      wideSum N (A.code (o + 6)) + wideSum N (B.code (o + 6 + A.len + 1)) :=
  ws_desProdNode (.ofNDesI A) (.ofNDesI B) h16

private theorem ws_ndes_prod {S₀ : Sig} {w N o : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    (hw : 0 < w) {t u : Ty S₀} (L1 : Lay t) (L2 : Lay u) (hL : LayW w (.prod L1 L2))
    (h16 : 16 ≤ N) :
    wideSum N ((ndes w enc hw (.prod L1 L2) hL).code o) =
      wideSum N ((ndes w enc hw L1 hL.1).code (o + 6)) +
        wideSum N ((ndes w enc hw L2 hL.2).code (o + 6 + (ndes w enc hw L1 hL.1).len + 1)) :=
  ws_ndesProd (ndes w enc hw L1 hL.1) (ndes w enc hw L2 hL.2) h16

/-- Exact `wideSum N₀` of `bhQueryDesCode`: every field fits in `N₀` (`≥ max 512 (max w (o + len))`)
except the three `.const rN (8 * ℓ)` instructions reading `Plain ℓ` frames in `smQDes`. -/
theorem bhQueryDesCode_wideSum {S : Setup} {ℓ w N₀ o : ℕ} {Pt : Type} [BitCodec Pt]
    (hw4 : 4 ≤ w) (h512 : 512 ≤ N₀) (hwN : w ≤ N₀) (ho : o + bhQueryDesLen ≤ N₀) :
    wideSum N₀ (bhQueryDesCode S ℓ w Pt hw4 o) = 3 * wideBits N₀ (.const rN (8 * ℓ)) := by
  have hw0 : 0 < w := by omega
  have h16 : 16 ≤ N₀ := by omega
  have h15 : 15 ≤ N₀ := by omega
  have h1 : 1 ≤ N₀ := by omega
  rw [bhQueryDesLen] at ho
  simp only [bhQueryDesCode, wideSum_append]
  have hpro : wideSum N₀ desPrologueN = 0 :=
    wideSum_of_smallP h15 (by simp [desPrologueN, SmallP, SmallF]; omega)
  have hnw : wideSum N₀ (nwP w regC rZ) = 0 :=
    wideSum_of_smallP h15 (by simp [nwP, SmallP, SmallF]; omega)
  have hld : wideSum N₀ [.load regX rR] = 0 :=
    wideSum_of_smallP h15 (by simp [SmallP, SmallF])
  have hkiL : (ndes w (aEnc ℓ Pt) hw0 (kiOrCtlLayA (ℓ := ℓ) (Pt := Pt) S)
      (kiOrCtlLayA_layW S hw4)).len = 8206 := by
    rw [Computational.Proofs.WordRAM.Native.DesSlope.ndes_len_eq_layDesLenN (aEnc ℓ Pt) hw0
      (kiOrCtlLayA S) (kiOrCtlLayA_layW S hw4) (kiOrCtlLayA_noList S), kiOrCtlLayA_desLenN]
  have hsmL := smQDes_len ℓ w Pt hw0
  -- Left arm (kiOrCtlLayA): SmallP N₀
  have hkiW : ∀ o', o' + 8206 ≤ N₀ →
      wideSum N₀ ((ndes w (aEnc ℓ Pt) hw0 (kiOrCtlLayA (ℓ := ℓ) (Pt := Pt) S)
        (kiOrCtlLayA_layW S hw4)).code o') = 0 := fun o' ho' =>
    wideSum_of_smallP h15 (sp_ndes_noList (aEnc ℓ Pt) hw0 h1 (kiOrCtlLayA S) (kiOrCtlLayA_layW S hw4)
      (kiOrCtlLayA_noList S) (by rw [kiOrCtlLayA_layMaxK]; omega) o' (by rw [hkiL]; exact ho'))
  -- ndesNatShift: SmallP N₀
  have hnatW : ∀ o', o' + 53 ≤ N₀ →
      wideSum N₀ ((ndesNatShift (S₀ := atomicSig ℓ Pt) w (w - 2)).code o') = 0 := by
    intro o' ho'
    simp only [ndesNatShift, wideSum_append]
    have hrdN : SmallP N₀ (rdNat o') := by
      have hsp := sp_ndes_noList (aEnc ℓ Pt) hw0 h1 .nat trivial rfl (by simp [layMaxK]) o'
        (by change o' + 49 ≤ N₀; omega)
      exact (smallP_append.1 hsp).1
    have hcl : SmallP N₀ (clampShiftRegCode (w - 2)) := by
      simp [clampShiftRegCode, SmallP, SmallF]; omega
    have hst : SmallP N₀ [.store rR rN] := by simp [SmallP, SmallF]
    rw [wideSum_of_smallP h15 hrdN, wideSum_of_smallP h15 hcl, wideSum_of_smallP h15 hst]
  -- smTrPayLay: 1 * wideBits (.const rN (8 * ℓ))
  have hTrW : ∀ o', o' + 127 ≤ N₀ →
      wideSum N₀ ((ndes w (aEnc ℓ Pt) hw0 (smTrPayLay ℓ Pt) smTrPayLay_layW).code o') =
        wideBits N₀ (.const rN (8 * ℓ)) := by
    intro o' ho'
    have hLW1 : LayW w (Lay.prod (S := atomicSig ℓ Pt) .bool
        (.prod (Lay.base (S := atomicSig ℓ Pt) AtomicSort.plain (.fixed (8 * ℓ)))
          (.opt (Lay.base (S := atomicSig ℓ Pt) AtomicSort.bv512 (.fixed 512))))) := by
      simp [LayW]
    have heq : (ndes w (aEnc ℓ Pt) hw0 (smTrPayLay ℓ Pt) smTrPayLay_layW).code o' =
        (ndes w (aEnc ℓ Pt) hw0
          (Lay.prod (S := atomicSig ℓ Pt) .bool
            (.prod (Lay.base (S := atomicSig ℓ Pt) AtomicSort.plain (.fixed (8 * ℓ)))
              (.opt (Lay.base (S := atomicSig ℓ Pt) AtomicSort.bv512 (.fixed 512)))))
          hLW1).code o' := rfl
    rw [heq,
      ws_ndes_prod hw0 .bool
        (.prod (Lay.base (S := atomicSig ℓ Pt) AtomicSort.plain (.fixed (8 * ℓ)))
          (.opt (Lay.base (S := atomicSig ℓ Pt) AtomicSort.bv512 (.fixed 512)))) _ h16,
      ws_ndes_prod hw0 (Lay.base (S := atomicSig ℓ Pt) AtomicSort.plain (.fixed (8 * ℓ)))
        (.opt (Lay.base (S := atomicSig ℓ Pt) AtomicSort.bv512 (.fixed 512))) _ h16]
    have hbL : (ndes w (aEnc ℓ Pt) hw0 (Lay.bool (S := atomicSig ℓ Pt)) hLW1.1).len = 17 := rfl
    have hpL : (ndes w (aEnc ℓ Pt) hw0
        (Lay.base (S := atomicSig ℓ Pt) AtomicSort.plain (.fixed (8 * ℓ))) hLW1.2.1).len = 33 := rfl
    rw [hbL, hpL]
    have hb0 : wideSum N₀ ((ndes w (aEnc ℓ Pt) hw0
        (Lay.bool (S := atomicSig ℓ Pt)) hLW1.1).code (o' + 6)) = 0 :=
      wideSum_of_smallP h15 (sp_ndes_noList (aEnc ℓ Pt) hw0 h1 .bool _ rfl
        (by simp [layMaxK]; omega) _ (by change o' + 6 + 17 ≤ N₀; omega))
    have hopt0 : wideSum N₀ ((ndes w (aEnc ℓ Pt) hw0
        (Lay.opt (Lay.base (S := atomicSig ℓ Pt) AtomicSort.bv512 (.fixed 512))) hLW1.2.2).code
        (o' + 6 + 17 + 1 + 6 + 33 + 1)) = 0 :=
      wideSum_of_smallP h15 (sp_ndes_noList (aEnc ℓ Pt) hw0 h1
        (.opt (Lay.base (S := atomicSig ℓ Pt) AtomicSort.bv512 (.fixed 512))) _ rfl
        (by simp [layMaxK, frameMaxK]; omega) _
        (by change o' + 6 + 17 + 1 + 6 + 33 + 1 + 59 ≤ N₀; omega))
    have hpl := ws_plainBase (Pt := Pt) (ℓ := ℓ) hw0 h16 (o := o' + 6 + 17 + 1 + 6) (by omega)
    rw [hb0, hopt0, hpl]
    omega
  -- smChPayLay: 2 * wideBits (.const rN (8 * ℓ))
  have hChW : ∀ o', o' + 169 ≤ N₀ →
      wideSum N₀ ((ndes w (aEnc ℓ Pt) hw0 (smChPayLay ℓ Pt) smChPayLay_layW).code o') =
        2 * wideBits N₀ (.const rN (8 * ℓ)) := by
    intro o' ho'
    have hLW2 : LayW w (Lay.prod (S := atomicSig ℓ Pt) .bool
        (.prod (Lay.base (S := atomicSig ℓ Pt) AtomicSort.plain (.fixed (8 * ℓ)))
          (.prod (Lay.base (S := atomicSig ℓ Pt) AtomicSort.plain (.fixed (8 * ℓ)))
            (.opt (Lay.base (S := atomicSig ℓ Pt) AtomicSort.bv512 (.fixed 512)))))) :=
      ⟨trivial, trivial, trivial, trivial⟩
    have heq : (ndes w (aEnc ℓ Pt) hw0 (smChPayLay ℓ Pt) smChPayLay_layW).code o' =
        (ndes w (aEnc ℓ Pt) hw0
          (Lay.prod (S := atomicSig ℓ Pt) .bool
            (.prod (Lay.base (S := atomicSig ℓ Pt) AtomicSort.plain (.fixed (8 * ℓ)))
              (.prod (Lay.base (S := atomicSig ℓ Pt) AtomicSort.plain (.fixed (8 * ℓ)))
                (.opt (Lay.base (S := atomicSig ℓ Pt) AtomicSort.bv512 (.fixed 512))))))
          hLW2).code o' := rfl
    rw [heq,
      ws_ndes_prod hw0 .bool
        (.prod (Lay.base (S := atomicSig ℓ Pt) AtomicSort.plain (.fixed (8 * ℓ)))
          (.prod (Lay.base (S := atomicSig ℓ Pt) AtomicSort.plain (.fixed (8 * ℓ)))
            (.opt (Lay.base (S := atomicSig ℓ Pt) AtomicSort.bv512 (.fixed 512)))))
        hLW2 h16,
      ws_ndes_prod hw0 (Lay.base (S := atomicSig ℓ Pt) AtomicSort.plain (.fixed (8 * ℓ)))
        (.prod (Lay.base (S := atomicSig ℓ Pt) AtomicSort.plain (.fixed (8 * ℓ)))
          (.opt (Lay.base (S := atomicSig ℓ Pt) AtomicSort.bv512 (.fixed 512))))
        hLW2.2 h16,
      ws_ndes_prod hw0 (Lay.base (S := atomicSig ℓ Pt) AtomicSort.plain (.fixed (8 * ℓ)))
        (.opt (Lay.base (S := atomicSig ℓ Pt) AtomicSort.bv512 (.fixed 512)))
        hLW2.2.2 h16]
    change wideSum N₀
        ((ndes w (aEnc ℓ Pt) hw0 (Lay.bool (S := atomicSig ℓ Pt)) hLW2.1).code (o' + 6)) +
      (wideSum N₀
          ((ndes w (aEnc ℓ Pt) hw0
            (Lay.base (S := atomicSig ℓ Pt) AtomicSort.plain (.fixed (8 * ℓ))) hLW2.2.1).code
            (o' + 6 + 17 + 1 + 6)) +
        (wideSum N₀
            ((ndes w (aEnc ℓ Pt) hw0
              (Lay.base (S := atomicSig ℓ Pt) AtomicSort.plain (.fixed (8 * ℓ))) hLW2.2.2.1).code
              (o' + 6 + 17 + 1 + 6 + 33 + 1 + 6)) +
          wideSum N₀
            ((ndes w (aEnc ℓ Pt) hw0
              (Lay.opt (Lay.base (S := atomicSig ℓ Pt) AtomicSort.bv512 (.fixed 512)))
              hLW2.2.2.2).code
              (o' + 6 + 17 + 1 + 6 + 33 + 1 + 6 + 33 + 1)))) =
      2 * wideBits N₀ (.const rN (8 * ℓ))
    have hb0 : wideSum N₀ ((ndes w (aEnc ℓ Pt) hw0
        (Lay.bool (S := atomicSig ℓ Pt)) hLW2.1).code (o' + 6)) = 0 :=
      wideSum_of_smallP h15 (sp_ndes_noList (aEnc ℓ Pt) hw0 h1 .bool _ rfl
        (by simp [layMaxK]; omega) _ (by change o' + 6 + 17 ≤ N₀; omega))
    have hopt0 : wideSum N₀ ((ndes w (aEnc ℓ Pt) hw0
        (Lay.opt (Lay.base (S := atomicSig ℓ Pt) AtomicSort.bv512 (.fixed 512))) hLW2.2.2.2).code
        (o' + 6 + 17 + 1 + 6 + 33 + 1 + 6 + 33 + 1)) = 0 :=
      wideSum_of_smallP h15 (sp_ndes_noList (aEnc ℓ Pt) hw0 h1
        (.opt (Lay.base (S := atomicSig ℓ Pt) AtomicSort.bv512 (.fixed 512))) _ rfl
        (by simp [layMaxK, frameMaxK]; omega) _
        (by change o' + 6 + 17 + 1 + 6 + 33 + 1 + 6 + 33 + 1 + 59 ≤ N₀; omega))
    have hpl1 := ws_plainBase (Pt := Pt) (ℓ := ℓ) hw0 h16 (o := o' + 6 + 17 + 1 + 6) (by omega)
    have hpl2 := ws_plainBase (Pt := Pt) (ℓ := ℓ) hw0 h16
      (o := o' + 6 + 17 + 1 + 6 + 33 + 1 + 6) (by omega)
    rw [hb0, hopt0, hpl1, hpl2]
    omega
  have hbnL := bhQueryNode_len S ℓ w Pt hw4
  -- smDlPayLay and boolLayA: SmallP N₀
  have hDlW : ∀ o', o' + 103 ≤ N₀ →
      wideSum N₀ ((ndes w (aEnc ℓ Pt) hw0 (smDlPayLay ℓ Pt) smDlPayLay_layW).code o') = 0 :=
    fun o' ho' => wideSum_of_smallP h15 (sp_ndes_noList (aEnc ℓ Pt) hw0 h1 (smDlPayLay ℓ Pt)
      smDlPayLay_layW rfl (by
        simp [smDlPayLay, sLay, Computational.Proofs.WordRAM.Native.SessLay.aFrame,
          layMaxK, frameMaxK]; omega) o'
      (by
        have hl : (ndes w (aEnc ℓ Pt) hw0 (smDlPayLay ℓ Pt) smDlPayLay_layW).len = 103 := by
          rw [Computational.Proofs.WordRAM.Native.DesSlope.ndes_len_eq_layDesLenN (aEnc ℓ Pt) hw0
            (smDlPayLay ℓ Pt) smDlPayLay_layW rfl]
          simp [smDlPayLay, sLay, Computational.Proofs.WordRAM.Native.SessLay.aFrame,
            layDesLenN, cpFrameLen]
        rw [hl]; exact ho'))
  have hCrW : ∀ o', o' + 17 ≤ N₀ →
      wideSum N₀ ((ndes w (aEnc ℓ Pt) hw0 (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial).code o') = 0 :=
    fun o' ho' => wideSum_of_smallP h15 (sp_ndes_noList (aEnc ℓ Pt) hw0 h1
      (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl (by simp; omega) o' ho')
  have hsmW : ∀ o', o' + 717 ≤ N₀ →
      wideSum N₀ ((smQDes ℓ w Pt hw0).code o') = 3 * wideBits N₀ (.const rN (8 * ℓ)) := by
    intro o' ho'
    have h1L : (ndes w (aEnc ℓ Pt) hw0 (smTrPayLay ℓ Pt) smTrPayLay_layW).len = 127 := by
      rw [Computational.Proofs.WordRAM.Native.DesSlope.ndes_len_eq_layDesLenN (aEnc ℓ Pt) hw0
        (smTrPayLay ℓ Pt) smTrPayLay_layW rfl]
      simp [smTrPayLay, sLay, Computational.Proofs.WordRAM.Native.SessLay.aFrame,
        layDesLenN, cpFrameLen]
    have h2L : (ndes w (aEnc ℓ Pt) hw0 (smChPayLay ℓ Pt) smChPayLay_layW).len = 169 := by
      rw [Computational.Proofs.WordRAM.Native.DesSlope.ndes_len_eq_layDesLenN (aEnc ℓ Pt) hw0
        (smChPayLay ℓ Pt) smChPayLay_layW rfl]
      simp [smChPayLay, sLay, Computational.Proofs.WordRAM.Native.SessLay.aFrame,
        layDesLenN, cpFrameLen]
    have h3L : (ndes w (aEnc ℓ Pt) hw0 (smDlPayLay ℓ Pt) smDlPayLay_layW).len = 103 := by
      rw [Computational.Proofs.WordRAM.Native.DesSlope.ndes_len_eq_layDesLenN (aEnc ℓ Pt) hw0
        (smDlPayLay ℓ Pt) smDlPayLay_layW rfl]
      simp [smDlPayLay, sLay, Computational.Proofs.WordRAM.Native.SessLay.aFrame,
        layDesLenN, cpFrameLen]
    have h4L : (ndes w (aEnc ℓ Pt) hw0 (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial).len = 17 := rfl
    unfold smQDes
    dsimp only
    rw [ws_branchBitCap _ _ h16 (by
        simp only [branchBitCap, wrapInlCap, wrapInrCap, DesNode.ofNDesI, h1L, h2L, h3L, h4L]
        omega)]
    rw [ws_branchBitCap _ _ h16 (by
        simp only [branchBitCap, wrapInlCap, wrapInrCap, DesNode.ofNDesI, h1L, h2L, h3L]
        omega)]
    rw [ws_branchBitCap _ _ h16 (by
        simp only [branchBitCap, wrapInlCap, wrapInrCap, DesNode.ofNDesI, h1L, h2L, h3L]
        omega)]
    rw [ws_branchBitCap _ _ h16 (by
        simp only [branchBitCap, wrapInlCap, wrapInrCap, DesNode.ofNDesI, h1L, h2L]
        omega)]
    repeat first | rw [ws_wrapInrCap _ _ h16] | rw [ws_wrapInlCap _ _ h16]
    simp only [DesNode.ofNDesI]
    rw [hCrW _ (by omega)]
    rw [hDlW _ (by simp only [wrapInrCap, h4L]; omega)]
    rw [hDlW _ (by simp only [wrapInlCap, wrapInrCap, h3L, h4L]; omega)]
    rw [hChW _ (by simp only [wrapInlCap, wrapInrCap, h3L, h4L]; omega)]
    rw [hTrW _ (by simp only [wrapInlCap, wrapInrCap, h2L, h3L, h4L]; omega)]
    omega
  have hnodeW : wideSum N₀ ((bhQueryNode S ℓ w Pt hw4).code (o + 4 + 8)) =
      3 * wideBits N₀ (.const rN (8 * ℓ)) := by
    have hbnBound : o + 4 + 8 + (bhQueryNode S ℓ w Pt hw4).len ≤ N₀ := by omega
    unfold bhQueryNode at hbnBound ⊢
    dsimp only at hbnBound ⊢
    rw [ws_branchBitCap _ _ h16 hbnBound]
    rw [ws_wrapInrCap _ _ h16, ws_desProdNode _ _ h16, ws_wrapInlCap _ _ h16]
    simp only [DesNode.ofNDesI]
    rw [hnatW _ (by omega)]
    rw [hsmW _ (by simp only [ndesNatShift]; omega)]
    rw [hkiW _ (by simp only [wrapInrCap, desProdNode, ndesNatShift, hsmL]; omega)]
    omega
  omega

/-! ## 3. Boundary Output Serializers & Native `BhG S ℓ` Response Serializer -/

/-! ### 3.1 Boundary Output Serializers (`Unit`, `Bool`, `PrefixCtx`) over `atomicSig ℓ Pt` -/

@[expose] def unitSerA {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool := []) :
    NSerI w (aEnc ℓ Pt) regLen .unit π :=
  flatSer regLen_ge13 .unit trivial π

@[expose] def boolSerA {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool := []) :
    NSerI w (aEnc ℓ Pt) regLen .bool π :=
  flatSer regLen_ge13 .bool trivial π

@[expose] def prefixCtxSerA {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool := []) :
    NSerI w (aEnc ℓ Pt) regLen (prefixCtxT (ℓ := ℓ) (Pt := Pt)) π :=
  flatSer regLen_ge13 (prefixCtxT (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial, trivial⟩ π

@[simp] theorem unitSerA_bits {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool) (u : Unit) :
    (unitSerA (ℓ := ℓ) (Pt := Pt) w π).bits u = BitCodec.encode u := rfl

@[simp] theorem boolSerA_bits {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool) (b : Bool) :
    (boolSerA (ℓ := ℓ) (Pt := Pt) w π).bits b = BitCodec.encode b := rfl

@[simp] theorem prefixCtxSerA_bits {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool)
    (ctx : PrefixCtx) :
    (prefixCtxSerA (ℓ := ℓ) (Pt := Pt) w π).bits ctx = BitCodec.encode ctx := rfl

theorem prefixCtxSerA_bits_ne_nil {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool)
    (ctx : PrefixCtx) :
    (prefixCtxSerA (ℓ := ℓ) (Pt := Pt) w π).bits ctx ≠ [] := by
  have hlen : (BitCodec.encode ctx).length = 768 := by
    change (BitCodec.encode ctx.1.publicKey.bytes ++
      (BitCodec.encode ctx.2.1.publicKey.bytes ++ BitCodec.encode ctx.2.2)).length = 768
    simp only [List.length_append, vector_bv8_length, encode_bitVec_length]
  rw [prefixCtxSerA_bits]
  intro h; rw [h] at hlen; cases hlen

theorem unitSerA_time {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool) (u : Unit) :
    (unitSerA (ℓ := ℓ) (Pt := Pt) w π).time u = 0 := rfl

theorem boolSerA_time {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (b : Bool) :
    (boolSerA (ℓ := ℓ) (Pt := Pt) w []).time b = 13 := rfl

theorem prefixCtxSerA_time_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool)
    (ctx : PrefixCtx) (hπ : π.length ≤ 2) :
    (prefixCtxSerA (ℓ := ℓ) (Pt := Pt) w π).time ctx ≤ 37200 := by
  have ht := flatSer_time_bits_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13
    (prefixCtxT (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial, trivial⟩ π ctx
  have hb : ((flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13
      (prefixCtxT (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial, trivial⟩ π).bits ctx).length = 768 := by
    change (aEnc ℓ Pt .idKey ctx.1 ++ (aEnc ℓ Pt .idKey ctx.2.1 ++ aEnc ℓ Pt .bv256 ctx.2.2)).length = 768
    have h1 : (aEnc ℓ Pt .idKey ctx.1).length = 256 := vector_bv8_length ctx.1.publicKey.bytes
    have h2 : (aEnc ℓ Pt .idKey ctx.2.1).length = 256 := vector_bv8_length ctx.2.1.publicKey.bytes
    have h3 : (aEnc ℓ Pt .bv256 ctx.2.2).length = 256 := encode_bitVec_length ctx.2.2
    rw [List.length_append, List.length_append, h1, h2, h3]
  exact le_trans ht (by
    rw [hb]
    change 48 * 768 + 5 * (2 * (π.length + 5) + 42) ≤ 37200
    omega)

theorem sp_unitSerA {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] (π : List Bool) (o : ℕ) :
    SmallP N ((unitSerA (ℓ := ℓ) (Pt := Pt) w π).code o) := trivial

theorem sp_boolSerA {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] (π : List Bool) (o : ℕ)
    (ho : o + (boolSerA (ℓ := ℓ) (Pt := Pt) w π).len ≤ N) :
    SmallP N ((boolSerA (ℓ := ℓ) (Pt := Pt) w π).code o) :=
  sp_flatSer regLen_ge13 .bool trivial π o ho

theorem sp_prefixCtxSerA {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] (π : List Bool) (o : ℕ)
    (ho : o + (prefixCtxSerA (ℓ := ℓ) (Pt := Pt) w π).len ≤ N) :
    SmallP N ((prefixCtxSerA (ℓ := ℓ) (Pt := Pt) w π).code o) :=
  sp_flatSer regLen_ge13 (prefixCtxT (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial, trivial⟩ π o ho

theorem lawful_prefixCtx : LawfulBitCodec PrefixCtx :=
  Computational.Proofs.MainSecurity.BitCodecProofs.lawfulBitCodec_prod
    Computational.Proofs.WordRAM.Form1.SessionCodecsLawful.lawful_identityKey
    (Computational.Proofs.MainSecurity.BitCodecProofs.lawfulBitCodec_prod
      Computational.Proofs.WordRAM.Form1.SessionCodecsLawful.lawful_identityKey
      (Computational.Proofs.MainSecurity.BitCodecProofs.lawfulBitCodec_bitVec 256))

theorem prefixWire_cCh_decode_prefixCtxSerA (S : Setup) (ℓ w : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] (π : List Bool) (ctx : PrefixCtx) :
    (prefixWire S ℓ Pt).cCh.decodeOut ((prefixCtxSerA (ℓ := ℓ) (Pt := Pt) w π).bits ctx) = ctx := by
  rw [prefixCtxSerA_bits]
  exact nativeWire_decodeOut_encode lawful_prefixCtx _ ctx

/-! ### 3.2 Stack-Buffered Combinators (`nsersRaiseStk`, `nsersConst`, `nsersBranch`, `NSerSP`) -/

/-- Monotone stack-depth weakening `stk ≤ stk'` for `NSerS`. -/
@[expose] def nsersRaiseStk {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {lenR : Fin numRegs} {stk stk' : ℕ} {t : Ty S₀} {π : List Bool} (hs : stk ≤ stk')
    (A : NSerS w enc lenR stk t π) : NSerS w enc lenR stk' t π where
  code := A.code
  len := A.len
  code_length := A.code_length
  qfree := A.qfree
  bits := A.bits
  time := A.time
  bits_le_time := A.bits_le_time
  ok {ι spec _ _} M p o hb H R v acc hc := by
    obtain ⟨g, hg⟩ := A.ok (spec := spec) M p o hb H R v acc hc
    exact ⟨g, hg.mono' (fun _ h => h.mono_stk hs) (fun _ _ _ hq => wrPostS_mono_stk hs hq) le_rfl⟩

/-- Constant-bits stack-buffered serializer `nsersConst` at arbitrary stack depth `stk`. -/
@[expose] def nsersConst {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {lenR : Fin numRegs} (stk : ℕ) (h13 : 13 ≤ lenR.val) (t : Ty S₀) (bs : List Bool)
    (π : List Bool) : NSerS w enc lenR stk t π :=
  nsersRaiseStk (Nat.zero_le stk) (NSerS.ofNSerI (nserConst h13 t bs π))

theorem sp_nsersConst {S₀ : Sig} {w N : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {lenR : Fin numRegs} (stk : ℕ) (h13 : 13 ≤ lenR.val) (t : Ty S₀) (bs : List Bool)
    (π : List Bool) (o : ℕ) (ho : o + (nsersConst (w := w) (enc := enc) stk h13 t bs π).len ≤ N) :
    SmallP N ((nsersConst (w := w) (enc := enc) stk h13 t bs π).code o) :=
  sp_nserConst (w := w) (enc := enc) h13 t bs π o ho

/-- Tag-less sum branch dispatcher `nsersBranch` over `NSerS` at uniform stack depth `stk`. -/
@[expose] def nsersBranch {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {t u : Ty S₀} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerS w enc lenR stk t (π ++ [true])) (B : NSerS w enc lenR stk u (π ++ [true])) :
    NSerS w enc lenR stk (.sum t u) π where
  code o :=
    navCode π ++ (.load rT rX :: iteC (.eq rT rZ) (o + (navCode π).length + 1)
      (fun o' => B.code o') (fun o' => A.code o'))
  len := (navCode π).length + (1 + (B.len + 2 + A.len))
  code_length _ := by simp [iteC, A.code_length, B.code_length]; omega
  qfree _ := (qfree_navCode π).append (QFree.cons rfl (qfree_iteC _ _ _ _
    (fun _ => B.qfree _) (fun _ => A.qfree _)))
  bits
    | .inl a => A.bits a
    | .inr b => B.bits b
  time
    | .inl a => (navCode π).length + 3 + A.time a
    | .inr b => (navCode π).length + 3 + B.time b
  bits_le_time
    | .inl a => by have := A.bits_le_time a; simp; omega
    | .inr b => by have := B.bits_le_time b; simp; omega
  ok {ι spec _ _} M p o hb H R v acc hc := by
    obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
    obtain ⟨hL, hite⟩ := blockAt_app
      (show BlockAt p (o + (navCode π).length)
        ([RAMInstr.load rT rX] ++ iteC (.eq rT rZ) (o + (navCode π).length + 1)
          (fun o' => B.code o') (fun o' => A.code o')) from hrest) rfl
    rw [Nat.add_assoc] at hite
    obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
    set oI := o + ((navCode π).length + [RAMInstr.load rT rX].length)
    set oE := oI + 1
    set oT := oI + (B.code oE).length + 2
    set mBits : ℕ := match v with | .inl a => (A.bits a).length | .inr b => (B.bits b).length
    have hLoad := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
      [RAMInstr.load rT rX] _ hL) (rfl : _ = 1)).mono'
      (Pre' := fun c => NSerPreS w enc lenR stk hb H R (.sum t u) v π acc mBits c ∧
        c.data.regs rX = navFrom c.data.mem R π)
      (Q' := fun _ _ => True) (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ q => q) le_rfl
    have hLoadPre : ∀ c,
        NSerPreS w enc lenR stk hb H R (.sum t u) v π acc mBits c →
        c.data.regs rX = navFrom c.data.mem R π →
        NSerPreS w enc lenR stk hb H R (.sum t u) v π acc mBits
          (execs [RAMInstr.load rT rX] c) ∧
        (execs [RAMInstr.load rT rX] c).data.regs rT = c.data.mem (navFrom c.data.mem R π) := by
      intro c hc' hX
      have hneL : lenR ≠ rT := lenR_ne h13 (by decide)
      refine ⟨⟨⟨hc'.wrPre.wpos, by simp [exec, hc'.wrPre.one],
        by simp [exec, hc'.wrPre.zero], by simp [exec, hc'.wrPre.wr],
        by simpa [exec] using hc'.wrPre.words,
        by simp [exec, hneL, hc'.wrPre.len],
        by simpa [exec] using hc'.wrPre.fit⟩,
        by simp [exec, hc'.root], by simpa [exec] using hc'.hpStkLeC,
        by simpa [exec] using hc'.navIn, by simpa [exec] using hc'.repr⟩,
        by simp [exec, hX]⟩
    cases v with
    | inl a =>
        obtain ⟨g2, h2⟩ := A.ok (spec := spec) M p oT hb H R a acc hT
        have h2' := (DetB.len_eq h2 (A.code_length oT).symm).mono'
          (Pre' := NSerPreS w enc lenR stk hb H R (.sum t u) (.inl a) π acc (A.bits a).length)
          (fun c hc' => by
            obtain ⟨_, _, hxH, _, hr⟩ := hc'.repr
            refine ⟨hc'.wrPre, hc'.root, hc'.hpStkLeC,
              navIn_append _ _ _ _ true hc'.navIn (by simp; omega), ?_⟩
            rw [navFrom_append]; simpa using hr)
          (fun _ _ _ hq => hq) le_rfl
        have hI := det_ite_true (.eq rT rZ)
          (Pre := fun c => NSerPreS w enc lenR stk hb H R (.sum t u) (.inl a) π acc
              (A.bits a).length c ∧
            c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
          hbr hj h2'
          (fun c _ ⟨hc', hT0⟩ => by
            have htag : c.data.mem (navFrom c.data.mem R π) = 0 := hc'.repr.2.2.2.1
            simp [condHolds, hT0, htag, hc'.wrPre.zero])
          (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _)
        have hLI := det_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX)
        have hLI' : DetB (spec := spec) w M p (o + (navCode π).length) (1 + (B.len + 2 + A.len))
            (fun c => NSerPreS w enc lenR stk hb H R (.sum t u) (.inl a) π acc (A.bits a).length c ∧
              c.data.regs rX = navFrom c.data.mem R π)
            _ (WrPostS w lenR stk acc (A.bits a)) (3 + A.time a) :=
          DetB.len_eq (hLI.mono' (Q' := WrPostS w lenR stk acc (A.bits a))
            (t' := 3 + A.time a) (fun _ h => h) (fun _ _ _ hq => by
              obtain ⟨hl, hW, hlow, hr⟩ := wrPostS_data (goto_data _ _).symm rfl hq.2
              refine ⟨hl, by simpa [exec] using hW,
                fun a0 ha0 => by simpa [exec] using hlow a0 (by simpa [exec] using ha0),
                fun i i1 i2 i3 i4 i5 i6 i7 => ?_⟩
              rw [hr i i1 i2 i3 i4 i5 i6 i7]
              simp [exec, i2]) (by simp; omega))
            (by simp [A.code_length, B.code_length])
        exact ⟨_, (det_after_navSerS h13 hnav hLI').mono'
          (t' := (navCode π).length + 3 + A.time a)
          (fun _ h => h) (fun _ _ _ hq => hq) (by omega)⟩
    | inr b =>
        obtain ⟨g2, h2⟩ := B.ok (spec := spec) M p oE hb H R b acc hE
        have h2' := (DetB.len_eq h2 (B.code_length oE).symm).mono'
          (Pre' := NSerPreS w enc lenR stk hb H R (.sum t u) (.inr b) π acc (B.bits b).length)
          (fun c hc' => by
            obtain ⟨_, _, hxH, _, hr⟩ := hc'.repr
            refine ⟨hc'.wrPre, hc'.root, hc'.hpStkLeC,
              navIn_append _ _ _ _ true hc'.navIn (by simp; omega), ?_⟩
            rw [navFrom_append]; simpa using hr)
          (fun _ _ _ hq => hq) le_rfl
        have hI := det_ite_false (.eq rT rZ)
          (Pre := fun c => NSerPreS w enc lenR stk hb H R (.sum t u) (.inr b) π acc
              (B.bits b).length c ∧
            c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
          hbr hj h2'
          (fun c _ ⟨hc', hT0⟩ => by
            have htag : c.data.mem (navFrom c.data.mem R π) = 1 := hc'.repr.2.2.2.1
            simp [condHolds, hT0, htag, hc'.wrPre.zero])
          (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _)
        have hLI := det_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX)
        have hLI' : DetB (spec := spec) w M p (o + (navCode π).length) (1 + (B.len + 2 + A.len))
            (fun c => NSerPreS w enc lenR stk hb H R (.sum t u) (.inr b) π acc (B.bits b).length c ∧
              c.data.regs rX = navFrom c.data.mem R π)
            _ (WrPostS w lenR stk acc (B.bits b)) (3 + B.time b) :=
          DetB.len_eq (hLI.mono' (Q' := WrPostS w lenR stk acc (B.bits b))
            (t' := 3 + B.time b) (fun _ h => h) (fun _ _ _ hq => by
              obtain ⟨hl, hW, hlow, hr⟩ := wrPostS_data (goto_data _ _).symm (goto_data _ _) hq.2
              refine ⟨hl, by simpa [exec] using hW,
                fun a0 ha0 => by simpa [exec] using hlow a0 (by simpa [exec] using ha0),
                fun i i1 i2 i3 i4 i5 i6 i7 => ?_⟩
              rw [hr i i1 i2 i3 i4 i5 i6 i7]
              simp [exec, i2]) (by simp; omega))
            (by simp [A.code_length, B.code_length])
        exact ⟨_, (det_after_navSerS h13 hnav hLI').mono'
          (t' := (navCode π).length + 3 + B.time b)
          (fun _ h => h) (fun _ _ _ hq => hq) (by omega)⟩

theorem sp_nsersBranch {S₀ : Sig} {w N : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {t u : Ty S₀} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerS w enc lenR stk t (π ++ [true])) (B : NSerS w enc lenR stk u (π ++ [true]))
    (hA : ∀ o, o + A.len ≤ N → SmallP N (A.code o))
    (hB : ∀ o, o + B.len ≤ N → SmallP N (B.code o))
    (o : ℕ) (ho : o + (nsersBranch h13 A B).len ≤ N) :
    SmallP N ((nsersBranch h13 A B).code o) := by
  simp only [nsersBranch] at ho ⊢
  rw [smallP_append]
  refine ⟨sp_navCode N π, trivial, ?_⟩
  exact sp_iteC (lE := B.len) (lT := A.len) (B.code_length _) (A.code_length _) (by omega)
    (hB _ (by omega)) (hA _ (by omega))

/-- Proof-irrelevant dependent conjunction in `Prop` with primitive projections into `Type`. -/
structure DepAnd (P : Prop) (Q : P → Prop) : Prop where
  fst : P
  snd : Q fst

@[expose] def IsInl {α β : Type} : α ⊕ β → Prop
  | .inl _ => True
  | .inr _ => False

@[expose] def getInl {α β : Type} : (s : α ⊕ β) → IsInl s → α
  | .inl a, _ => a
  | .inr _, h => False.elim h

theorem getInl_of_eq {α β : Type} {s : α ⊕ β} {a : α} (hs : s = .inl a) (h : IsInl s) :
    getInl s h = a := by
  cases hs; rfl

@[expose] def IsInr {α β : Type} : α ⊕ β → Prop
  | .inl _ => False
  | .inr _ => True

@[expose] def getInr {α β : Type} : (s : α ⊕ β) → IsInr s → β
  | .inl _, h => False.elim h
  | .inr b, _ => b

theorem getInr_of_eq {α β : Type} {s : α ⊕ β} {b : β} (hs : s = .inr b) (h : IsInr s) :
    getInr s h = b := by
  cases hs; rfl

@[expose] def sumDispatch {α β γ : Type} (s : α ⊕ β)
    (fL : IsInl s → γ) (fR : IsInr s → γ) : γ :=
  match s with
  | .inl _ => fL trivial
  | .inr _ => fR trivial

theorem sumDispatch_inl {α β γ : Type} {s : α ⊕ β} {a : α} (hs : s = .inl a)
    (fL : IsInl s → γ) (fR : IsInr s → γ) :
    sumDispatch s fL fR = fL (hs ▸ trivial) := by
  cases hs; rfl

theorem sumDispatch_inr {α β γ : Type} {s : α ⊕ β} {b : β} (hs : s = .inr b)
    (fL : IsInl s → γ) (fR : IsInr s → γ) :
    sumDispatch s fL fR = fR (hs ▸ trivial) := by
  cases hs; rfl

/-- Verified sub-value navigation witness from `(T, π)` under `P` to `(subT, πs)`. -/
structure SubNav {S₀ : Sig} (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (T : Ty S₀) (π : List Bool) (P : T.denote → Prop) (subT : Ty S₀) where
  πs : List Bool
  proj : (v : T.denote) → P v → subT.denote
  valid : ∀ hb H (mem : ℕ → ℕ) R (v : T.denote) (hv : P v),
    NavIn mem H R π → Repr w enc hb H mem T v (navFrom mem R π) →
    NavIn mem H R πs ∧ Repr w enc hb H mem subT (proj v hv) (navFrom mem R πs)

@[expose] def SubNav.root {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    (T : Ty S₀) (π : List Bool) (P : T.denote → Prop) : SubNav w enc T π P T where
  πs := π
  proj v _ := v
  valid _ _ _ _ _ _ hn hr := ⟨hn, hr⟩

@[expose] def SubNav.weaken {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {T : Ty S₀} {π : List Bool} {P P' : T.denote → Prop} {subT : Ty S₀}
    (imp : ∀ v, P' v → P v) (F : SubNav w enc T π P subT) : SubNav w enc T π P' subT where
  πs := F.πs
  proj v hv := F.proj v (imp v hv)
  valid hb H mem R v hv hn hr := F.valid hb H mem R v (imp v hv) hn hr

@[expose] def SubNav.fst {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {T : Ty S₀} {π : List Bool} {P : T.denote → Prop} {A B : Ty S₀}
    (F : SubNav w enc T π P (.prod A B)) : SubNav w enc T π P A where
  πs := F.πs ++ [false]
  proj v hv := (F.proj v hv).1
  valid hb H mem R v hv hn hr := by
    obtain ⟨hn', _, _, hxH, hr1, _⟩ := F.valid hb H mem R v hv hn hr
    exact ⟨navIn_append _ _ _ _ false hn' (by simp; omega),
      by rw [navFrom_append]; simpa using hr1⟩

@[expose] def SubNav.snd {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {T : Ty S₀} {π : List Bool} {P : T.denote → Prop} {A B : Ty S₀}
    (F : SubNav w enc T π P (.prod A B)) : SubNav w enc T π P B where
  πs := F.πs ++ [true]
  proj v hv := (F.proj v hv).2
  valid hb H mem R v hv hn hr := by
    obtain ⟨hn', _, _, hxH, _, hr2⟩ := F.valid hb H mem R v hv hn hr
    exact ⟨navIn_append _ _ _ _ true hn' (by simp; omega),
      by rw [navFrom_append]; simpa using hr2⟩

@[expose] def SubNav.asInl {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {T : Ty S₀} {π : List Bool} {P : T.denote → Prop} {A B : Ty S₀}
    (F : SubNav w enc T π P (.sum A B)) :
    SubNav w enc T π (fun v => DepAnd (P v) (fun hv => IsInl (F.proj v hv))) A where
  πs := F.πs ++ [true]
  proj v hv := getInl (F.proj v hv.fst) hv.snd
  valid hb H mem R v hv hn hr := by
    obtain ⟨hn', hsum⟩ := F.valid hb H mem R v hv.fst hn hr
    have hsplit : (∃ a, F.proj v hv.fst = .inl a) ∨ (∃ b, F.proj v hv.fst = .inr b) := by
      cases F.proj v hv.fst with
      | inl a => exact Or.inl ⟨a, rfl⟩
      | inr b => exact Or.inr ⟨b, rfl⟩
    rcases hsplit with ⟨a, hfv⟩ | ⟨b, hfv⟩
    · rw [hfv] at hsum
      obtain ⟨_, _, hxH, _, hr1⟩ := hsum
      refine ⟨navIn_append _ _ _ _ true hn' (by simp; omega), ?_⟩
      rw [navFrom_append, getInl_of_eq hfv hv.snd]
      simpa using hr1
    · have hf : IsInl (F.proj v hv.fst) := hv.snd
      rw [hfv] at hf
      exact False.elim hf

@[expose] def SubNav.asInr {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {T : Ty S₀} {π : List Bool} {P : T.denote → Prop} {A B : Ty S₀}
    (F : SubNav w enc T π P (.sum A B)) :
    SubNav w enc T π (fun v => DepAnd (P v) (fun hv => IsInr (F.proj v hv))) B where
  πs := F.πs ++ [true]
  proj v hv := getInr (F.proj v hv.fst) hv.snd
  valid hb H mem R v hv hn hr := by
    obtain ⟨hn', hsum⟩ := F.valid hb H mem R v hv.fst hn hr
    have hsplit : (∃ a, F.proj v hv.fst = .inl a) ∨ (∃ b, F.proj v hv.fst = .inr b) := by
      cases F.proj v hv.fst with
      | inl a => exact Or.inl ⟨a, rfl⟩
      | inr b => exact Or.inr ⟨b, rfl⟩
    rcases hsplit with ⟨a, hfv⟩ | ⟨b, hfv⟩
    · have hf : IsInr (F.proj v hv.fst) := hv.snd
      rw [hfv] at hf
      exact False.elim hf
    · rw [hfv] at hsum
      obtain ⟨_, _, hxH, _, hr2⟩ := hsum
      refine ⟨navIn_append _ _ _ _ true hn' (by simp; omega), ?_⟩
      rw [navFrom_append, getInr_of_eq hfv hv.snd]
      simpa using hr2

/-- Guarded stack-buffered serializer node on `(T, π)` restricted to values satisfying `P`. -/
structure NSerSP {S₀ : Sig} (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (lenR : Fin numRegs) (stk : ℕ) (T : Ty S₀) (π : List Bool) (P : T.denote → Prop) where
  code : ℕ → List (RAMInstr numRegs)
  len : ℕ
  code_length : ∀ o, (code o).length = len
  qfree : ∀ o, QFree (code o)
  bits : (v : T.denote) → P v → List Bool
  time : (v : T.denote) → P v → ℕ
  bits_le_time : ∀ v hv, (bits v hv).length ≤ time v hv
  ok : ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : ℕ) (v : T.denote) (hv : P v) (acc : List Bool),
    BlockAt p o (code o) →
    ∃ g, DetB (spec := spec) w M p o len
      (NSerPreS w enc lenR stk hb H R T v π acc (bits v hv).length) g
      (WrPostS w lenR stk acc (bits v hv)) (time v hv)

@[expose] def NSerSP.toNSerS {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {T : Ty S₀} {π : List Bool}
    (A : NSerSP w enc lenR stk T π (fun _ => True)) : NSerS w enc lenR stk T π where
  code := A.code
  len := A.len
  code_length := A.code_length
  qfree := A.qfree
  bits v := A.bits v trivial
  time v := A.time v trivial
  bits_le_time v := A.bits_le_time v trivial
  ok M p o hb H R v acc hc := A.ok M p o hb H R v trivial acc hc

/-- Run a child `NSerS` serializer at navigated sub-value `F` inside `NSerSP`. -/
@[expose] def nsersSub {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {T subT : Ty S₀} {π : List Bool} {P : T.denote → Prop}
    (F : SubNav w enc T π P subT) (A : NSerS w enc lenR stk subT F.πs) :
    NSerSP w enc lenR stk T π P where
  code := A.code
  len := A.len
  code_length := A.code_length
  qfree := A.qfree
  bits v hv := A.bits (F.proj v hv)
  time v hv := A.time (F.proj v hv)
  bits_le_time v hv := A.bits_le_time (F.proj v hv)
  ok {ι spec _ _} M p o hb H R v hv acc hc := by
    obtain ⟨g, hg⟩ := A.ok (spec := spec) M p o hb H R (F.proj v hv) acc hc
    refine ⟨g, hg.mono' (fun c hc' => ?_) (fun _ _ _ hq => hq) le_rfl⟩
    obtain ⟨hn', hr'⟩ := F.valid hb H c.data.mem R v hv hc'.navIn hc'.repr
    exact ⟨hc'.wrPre, hc'.root, hc'.hpStkLeC, hn', hr'⟩

/-- Inspect a sub-sum `F : SubNav w enc T π P (.sum A B)` at `F.πs` and branch between `onInl`
and `onInr` without emitting any tag bits. -/
@[expose] def nsersCaseSub {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {T A B : Ty S₀} {π : List Bool} {P : T.denote → Prop}
    (h13 : 13 ≤ lenR.val) (F : SubNav w enc T π P (.sum A B))
    (onInl : NSerSP w enc lenR stk T π (fun v => DepAnd (P v) (fun hv => IsInl (F.proj v hv))))
    (onInr : NSerSP w enc lenR stk T π (fun v => DepAnd (P v) (fun hv => IsInr (F.proj v hv)))) :
    NSerSP w enc lenR stk T π P where
  code o :=
    navCode F.πs ++ (.load rT rX :: iteC (.eq rT rZ) (o + (navCode F.πs).length + 1)
      (fun o' => onInr.code o') (fun o' => onInl.code o'))
  len := (navCode F.πs).length + (1 + (onInr.len + 2 + onInl.len))
  code_length _ := by simp [iteC, onInl.code_length, onInr.code_length]; omega
  qfree _ := (qfree_navCode F.πs).append (QFree.cons rfl (qfree_iteC _ _ _ _
    (fun _ => onInr.qfree _) (fun _ => onInl.qfree _)))
  bits v hv :=
    sumDispatch (F.proj v hv)
      (fun hL => onInl.bits v ⟨hv, hL⟩)
      (fun hR => onInr.bits v ⟨hv, hR⟩)
  time v hv :=
    (navCode F.πs).length + 3 +
      sumDispatch (F.proj v hv)
        (fun hL => onInl.time v ⟨hv, hL⟩)
        (fun hR => onInr.time v ⟨hv, hR⟩)
  bits_le_time v hv := by
    have hsplit : (∃ a, F.proj v hv = .inl a) ∨ (∃ b, F.proj v hv = .inr b) := by
      cases F.proj v hv with
      | inl a => exact Or.inl ⟨a, rfl⟩
      | inr b => exact Or.inr ⟨b, rfl⟩
    rcases hsplit with ⟨a, hfv⟩ | ⟨b, hfv⟩
    · rw [sumDispatch_inl hfv, sumDispatch_inl hfv]
      have hb := onInl.bits_le_time v ⟨hv, hfv ▸ trivial⟩; omega
    · rw [sumDispatch_inr hfv, sumDispatch_inr hfv]
      have hb := onInr.bits_le_time v ⟨hv, hfv ▸ trivial⟩; omega
  ok {ι spec _ _} M p o hb H R v hv acc hc := by
    obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
    obtain ⟨hL, hite⟩ := blockAt_app
      (show BlockAt p (o + (navCode F.πs).length)
        ([RAMInstr.load rT rX] ++ iteC (.eq rT rZ) (o + (navCode F.πs).length + 1)
          (fun o' => onInr.code o') (fun o' => onInl.code o')) from hrest) rfl
    rw [Nat.add_assoc] at hite
    obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
    set oI := o + ((navCode F.πs).length + [RAMInstr.load rT rX].length)
    set oE := oI + 1
    set oT := oI + (onInr.code oE).length + 2
    let outBits : List Bool :=
      sumDispatch (F.proj v hv)
        (fun hL0 => onInl.bits v ⟨hv, hL0⟩)
        (fun hR0 => onInr.bits v ⟨hv, hR0⟩)
    have hSubPre : ∀ c, NSerPreS w enc lenR stk hb H R T v π acc outBits.length c →
        NSerPreS w enc lenR stk hb H R (.sum A B) (F.proj v hv) F.πs acc outBits.length c := by
      intro c hc'
      obtain ⟨hn', hr'⟩ := F.valid hb H c.data.mem R v hv hc'.navIn hc'.repr
      exact ⟨hc'.wrPre, hc'.root, hc'.hpStkLeC, hn', hr'⟩
    have hLoad := (DetB.len_eq (det_straight (spec := spec) (w := w) (M := M) (p := p)
      [RAMInstr.load rT rX] _ hL) (rfl : _ = 1)).mono'
      (Pre' := fun c => NSerPreS w enc lenR stk hb H R T v π acc outBits.length c ∧
        c.data.regs rX = navFrom c.data.mem R F.πs)
      (Q' := fun _ _ => True) (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ q => q) le_rfl
    have hLoadPre : ∀ c,
        NSerPreS w enc lenR stk hb H R T v π acc outBits.length c →
        c.data.regs rX = navFrom c.data.mem R F.πs →
        NSerPreS w enc lenR stk hb H R T v π acc outBits.length
          (execs [RAMInstr.load rT rX] c) ∧
        (execs [RAMInstr.load rT rX] c).data.regs rT = c.data.mem (navFrom c.data.mem R F.πs) := by
      intro c hc' hX
      have hneL : lenR ≠ rT := lenR_ne h13 (by decide)
      refine ⟨⟨⟨hc'.wrPre.wpos, by simp [exec, hc'.wrPre.one],
        by simp [exec, hc'.wrPre.zero], by simp [exec, hc'.wrPre.wr],
        by simpa [exec] using hc'.wrPre.words,
        by simp [exec, hneL, hc'.wrPre.len],
        by simpa [exec] using hc'.wrPre.fit⟩,
        by simp [exec, hc'.root], by simpa [exec] using hc'.hpStkLeC,
        by simpa [exec] using hc'.navIn, by simpa [exec] using hc'.repr⟩,
        by simp [exec, hX]⟩
    have hNavDet := (det_straight (spec := spec) (w := w) (M := M) (p := p) (navCode F.πs) o
      hnav).mono'
      (Pre' := NSerPreS w enc lenR stk hb H R T v π acc outBits.length) (Q' := fun _ _ => True)
      (fun c hc' => by
        have hs := hSubPre c hc'
        exact Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navCode_safe w H hs.fitsH F.πs c
          hs.wrPre.one (hs.root ▸ hs.navIn))
      (fun _ _ _ hq => hq) le_rfl
    have hNavPost : ∀ c, NSerPreS w enc lenR stk hb H R T v π acc outBits.length c →
        NSerPreS w enc lenR stk hb H R T v π acc outBits.length (execs (navCode F.πs) c) ∧
        (execs (navCode F.πs) c).data.regs rX =
          navFrom (execs (navCode F.πs) c).data.mem R F.πs := by
      intro c hc'
      have hd := Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navCode_data F.πs c
        hc'.wrPre.one
      have hneL : lenR ≠ rX := lenR_ne h13 (by decide)
      refine ⟨⟨⟨hc'.wrPre.wpos, by simp [hd, hc'.wrPre.one], by simp [hd, hc'.wrPre.zero],
        by simp [hd, hc'.wrPre.wr], by simp [hd]; exact hc'.wrPre.words,
        by simp [hd, hneL, hc'.wrPre.len], by simp [hd]; exact hc'.wrPre.fit⟩,
        by simp [hd, hc'.root], by simp [hd]; exact hc'.hpStkLeC,
        by simp [hd]; exact hc'.navIn, by simp [hd]; exact hc'.repr⟩,
        by simp [hd, hc'.root]⟩
    have hsplit : (∃ a, F.proj v hv = .inl a) ∨ (∃ b, F.proj v hv = .inr b) := by
      cases F.proj v hv with
      | inl a => exact Or.inl ⟨a, rfl⟩
      | inr b => exact Or.inr ⟨b, rfl⟩
    rcases hsplit with ⟨a, hfv⟩ | ⟨b, hfv⟩
    · have hvL : DepAnd (P v) (fun hv' => IsInl (F.proj v hv')) := ⟨hv, hfv ▸ trivial⟩
      have hout : outBits = onInl.bits v hvL := sumDispatch_inl hfv _ _
      have htime : (navCode F.πs).length + 3 +
          sumDispatch (F.proj v hv)
            (fun hL0 => onInl.time v ⟨hv, hL0⟩)
            (fun hR0 => onInr.time v ⟨hv, hR0⟩) =
          (navCode F.πs).length + 3 + onInl.time v hvL := by
        rw [sumDispatch_inl hfv]
      obtain ⟨g2, h2⟩ := onInl.ok (spec := spec) M p oT hb H R v hvL acc hT
      have h2' := (DetB.len_eq h2 (onInl.code_length oT).symm).mono'
        (Pre' := NSerPreS w enc lenR stk hb H R T v π acc outBits.length)
        (fun _ hc' => hout ▸ hc') (fun _ _ _ hq => hout.symm ▸ hq) le_rfl
      have hI := det_ite_true (.eq rT rZ)
        (Pre := fun c => NSerPreS w enc lenR stk hb H R T v π acc outBits.length c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R F.πs))
        hbr hj h2'
        (fun c _ ⟨hc', hT0⟩ => by
          have hs := hSubPre c hc'
          have hrep := hs.repr
          rw [hfv] at hrep
          simp [condHolds, hT0, hrep.2.2.2.1, hc'.wrPre.zero])
        (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _)
      have hLI := det_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX)
      have hLI' : DetB (spec := spec) w M p (o + (navCode F.πs).length)
          (1 + (onInr.len + 2 + onInl.len))
          (fun c => NSerPreS w enc lenR stk hb H R T v π acc outBits.length c ∧
            c.data.regs rX = navFrom c.data.mem R F.πs)
          _ (WrPostS w lenR stk acc outBits) (3 + onInl.time v hvL) :=
        DetB.len_eq (hLI.mono' (Q' := WrPostS w lenR stk acc outBits)
          (t' := 3 + onInl.time v hvL) (fun _ h => h) (fun _ _ _ hq => by
            obtain ⟨hl, hW, hlow, hr⟩ := wrPostS_data (goto_data _ _).symm rfl hq.2
            refine ⟨hl, by simpa [exec] using hW,
              fun a0 ha0 => by simpa [exec] using hlow a0 (by simpa [exec] using ha0),
              fun i i1 i2 i3 i4 i5 i6 i7 => ?_⟩
            rw [hr i i1 i2 i3 i4 i5 i6 i7]
            simp [exec, i2]) (by simp; omega))
          (by simp [onInl.code_length, onInr.code_length])
      have hAll := (det_seq hNavDet hLI' (fun c _ hc' _ => hNavPost c hc')).mono'
        (Q' := WrPostS w lenR stk acc outBits)
        (t' := (navCode F.πs).length + 3 +
          sumDispatch (F.proj v hv)
            (fun hL0 => onInl.time v ⟨hv, hL0⟩)
            (fun hR0 => onInr.time v ⟨hv, hR0⟩))
        (fun _ hc' => hc')
        (fun c _ hc' hq => by
          have hd := Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navCode_data F.πs c
            hc'.wrPre.one
          obtain ⟨hl, hW, hlow, hr⟩ := hq.2
          exact ⟨hl, by simpa [hd] using hW,
            fun a0 ha0 => by simpa [hd] using hlow a0 (by simpa [hd] using ha0),
            fun i i1 i2 i3 i4 i5 i6 i7 => by rw [hr i i1 i2 i3 i4 i5 i6 i7]; simp [hd, i1]⟩)
        (by rw [htime]; omega)
      exact ⟨_, hAll⟩
    · have hvR : DepAnd (P v) (fun hv' => IsInr (F.proj v hv')) := ⟨hv, hfv ▸ trivial⟩
      have hout : outBits = onInr.bits v hvR := sumDispatch_inr hfv _ _
      have htime : (navCode F.πs).length + 3 +
          sumDispatch (F.proj v hv)
            (fun hL0 => onInl.time v ⟨hv, hL0⟩)
            (fun hR0 => onInr.time v ⟨hv, hR0⟩) =
          (navCode F.πs).length + 3 + onInr.time v hvR := by
        rw [sumDispatch_inr hfv]
      obtain ⟨g2, h2⟩ := onInr.ok (spec := spec) M p oE hb H R v hvR acc hE
      have h2' := (DetB.len_eq h2 (onInr.code_length oE).symm).mono'
        (Pre' := NSerPreS w enc lenR stk hb H R T v π acc outBits.length)
        (fun _ hc' => hout ▸ hc') (fun _ _ _ hq => hout.symm ▸ hq) le_rfl
      have hI := det_ite_false (.eq rT rZ)
        (Pre := fun c => NSerPreS w enc lenR stk hb H R T v π acc outBits.length c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R F.πs))
        hbr hj h2'
        (fun c _ ⟨hc', hT0⟩ => by
          have hs := hSubPre c hc'
          have hrep := hs.repr
          rw [hfv] at hrep
          simp [condHolds, hT0, hrep.2.2.2.1, hc'.wrPre.zero])
        (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _)
      have hLI := det_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX)
      have hLI' : DetB (spec := spec) w M p (o + (navCode F.πs).length)
          (1 + (onInr.len + 2 + onInl.len))
          (fun c => NSerPreS w enc lenR stk hb H R T v π acc outBits.length c ∧
            c.data.regs rX = navFrom c.data.mem R F.πs)
          _ (WrPostS w lenR stk acc outBits) (3 + onInr.time v hvR) :=
        DetB.len_eq (hLI.mono' (Q' := WrPostS w lenR stk acc outBits)
          (t' := 3 + onInr.time v hvR) (fun _ h => h) (fun _ _ _ hq => by
            obtain ⟨hl, hW, hlow, hr⟩ := wrPostS_data (goto_data _ _).symm (goto_data _ _) hq.2
            refine ⟨hl, by simpa [exec] using hW,
              fun a0 ha0 => by simpa [exec] using hlow a0 (by simpa [exec] using ha0),
              fun i i1 i2 i3 i4 i5 i6 i7 => ?_⟩
            rw [hr i i1 i2 i3 i4 i5 i6 i7]
            simp [exec, i2]) (by simp; omega))
          (by simp [onInl.code_length, onInr.code_length])
      have hAll := (det_seq hNavDet hLI' (fun c _ hc' _ => hNavPost c hc')).mono'
        (Q' := WrPostS w lenR stk acc outBits)
        (t' := (navCode F.πs).length + 3 +
          sumDispatch (F.proj v hv)
            (fun hL0 => onInl.time v ⟨hv, hL0⟩)
            (fun hR0 => onInr.time v ⟨hv, hR0⟩))
        (fun _ hc' => hc')
        (fun c _ hc' hq => by
          have hd := Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navCode_data F.πs c
            hc'.wrPre.one
          obtain ⟨hl, hW, hlow, hr⟩ := hq.2
          exact ⟨hl, by simpa [hd] using hW,
            fun a0 ha0 => by simpa [hd] using hlow a0 (by simpa [hd] using ha0),
            fun i i1 i2 i3 i4 i5 i6 i7 => by rw [hr i i1 i2 i3 i4 i5 i6 i7]; simp [hd, i1]⟩)
        (by rw [htime]; omega)
      exact ⟨_, hAll⟩

theorem sp_nsersCaseSub {S₀ : Sig} {w N : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {T A B : Ty S₀} {π : List Bool} {P : T.denote → Prop}
    (h13 : 13 ≤ lenR.val) (F : SubNav w enc T π P (.sum A B))
    (onInl : NSerSP w enc lenR stk T π (fun v => DepAnd (P v) (fun hv => IsInl (F.proj v hv))))
    (onInr : NSerSP w enc lenR stk T π (fun v => DepAnd (P v) (fun hv => IsInr (F.proj v hv))))
    (hL : ∀ o, o + onInl.len ≤ N → SmallP N (onInl.code o))
    (hR : ∀ o, o + onInr.len ≤ N → SmallP N (onInr.code o))
    (o : ℕ) (ho : o + (nsersCaseSub h13 F onInl onInr).len ≤ N) :
    SmallP N ((nsersCaseSub h13 F onInl onInr).code o) := by
  simp only [nsersCaseSub] at ho ⊢
  rw [smallP_append]
  refine ⟨sp_navCode N F.πs, trivial, ?_⟩
  exact sp_iteC (lE := onInr.len) (lT := onInl.len) (onInr.code_length _) (onInl.code_length _)
    (by omega) (hR _ (by omega)) (hL _ (by omega))

/-! ### 3.3 Full 11-Constructor `KeyIndResponse` Serializer (`keyIndRSerFull`, `stk = 3`) -/

theorem tyFlat_pb2A {ℓ : ℕ} {Pt : Type} :
    tyFlat (S := atomicSig ℓ Pt) (.prod (PB 32) (PB 32)) := ⟨trivial, trivial⟩
theorem tyFlat_bundleA {ℓ : ℕ} {Pt : Type} :
    tyFlat (bundleT (ℓ := ℓ) (Pt := Pt)) :=
  ⟨trivial, trivial, trivial, trivial, ⟨trivial, trivial⟩, trivial, trivial, trivial⟩
theorem tyFlat_hdrA {ℓ : ℕ} {Pt : Type} :
    tyFlat (hdrT (ℓ := ℓ) (Pt := Pt)) := ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
theorem tyFlat_drKeyA {ℓ : ℕ} {Pt : Type} :
    tyFlat (drKeyT (ℓ := ℓ) (Pt := Pt)) := ⟨trivial, trivial, trivial⟩

@[expose] def idxFlatArmS {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w idx : ℕ)
    (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t) {π : List Bool} :
    NSerS w (aEnc ℓ Pt) regLen 3 t π :=
  nsersRaiseStk (Nat.zero_le 3)
    (NSerS.ofNSerI (nserPrefixed regLen_ge13 (BitCodec.encode idx) (flatSer regLen_ge13 t ht π)))

theorem sp_idxFlatArmS {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] (idx : ℕ)
    (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t) {π : List Bool} (o : ℕ)
    (ho : o + (idxFlatArmS (ℓ := ℓ) (Pt := Pt) w idx t ht (π := π)).len ≤ N) :
    SmallP N ((idxFlatArmS (ℓ := ℓ) (Pt := Pt) w idx t ht (π := π)).code o) := by
  simp only [idxFlatArmS, nsersRaiseStk, NSerS.ofNSerI, nserPrefixed] at ho
  exact sp_nserPrefixed regLen_ge13 (BitCodec.encode idx) (flatSer regLen_ge13 t ht π) o ho
    (sp_flatSer regLen_ge13 t ht π _ (by omega))

private theorem idxFlatArmS_time_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w idx : ℕ)
    (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t) (π : List Bool) (v : t.denote) :
    (idxFlatArmS (ℓ := ℓ) (Pt := Pt) w idx t ht (π := π)).time v ≤
      48 * ((idxFlatArmS (ℓ := ℓ) (Pt := Pt) w idx t ht (π := π)).bits v).length +
        tyNodes t * (2 * (π.length + tyNodes t) + 42) := by
  have h := flatSer_time_bits_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t ht π v
  simp only [idxFlatArmS, nsersRaiseStk, NSerS.ofNSerI, nserPrefixed, List.length_append]
  omega

/-- Arm serializer for constructor `9` (`.dhSecretsResp`) using `noTblSer` (`noTblStk = 3`). -/
@[expose] def dhSecretsArmS {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) {π : List Bool} :
    NSerS w (aEnc ℓ Pt) regLen 3 (dhSecretsT (ℓ := ℓ) (Pt := Pt)) π :=
  nsersPrefixed regLen_ge13 (BitCodec.encode (9 : ℕ))
    (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (dhSecretsT (ℓ := ℓ) (Pt := Pt))
      ⟨trivial, trivial, trivial, trivial⟩ π)

private theorem sp_noTblSer_of_len {S₀ : Sig} [ReductionDsl.SigCodec S₀] {w N : ℕ}
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (t : Ty S₀) (ht : t.NoTbl) (π : List Bool) (o : ℕ)
    (hstk : noTblStk t ≤ N) (ho : o + (noTblSer (w := w) h13 t ht π).len ≤ N) :
    SmallP N ((noTblSer (w := w) h13 t ht π).code o) :=
  sp_noTblSer h13 t ht π o hstk (noTblSer_len (w := w) h13 t ht π ▸ ho)

theorem sp_dhSecretsArmS {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] {π : List Bool}
    (h3 : 3 ≤ N) (o : ℕ)
    (ho : o + (dhSecretsArmS (ℓ := ℓ) (Pt := Pt) w (π := π)).len ≤ N) :
    SmallP N ((dhSecretsArmS (ℓ := ℓ) (Pt := Pt) w (π := π)).code o) := by
  simp only [dhSecretsArmS, nsersPrefixed] at ho
  simp only [dhSecretsArmS, nsersPrefixed, smallP_append]
  exact ⟨sp_wrConstSeq regLen (BitCodec.encode (9 : ℕ)) o (by omega),
    sp_noTblSer_of_len regLen_ge13 (dhSecretsT (ℓ := ℓ) (Pt := Pt))
      ⟨trivial, trivial, trivial, trivial⟩ π _ (by simp [noTblStk]; omega) (by omega)⟩

private theorem bundleA_flat_bits {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool)
    (ht : tyFlat (bundleT (ℓ := ℓ) (Pt := Pt))) (v : (bundleT (ℓ := ℓ) (Pt := Pt)).denote) :
    (flatSer (w := w) (lenR := regLen) regLen_ge13 (bundleT (ℓ := ℓ) (Pt := Pt)) ht π).bits v =
      BitCodec.encode (bundleOfV (ℓ := ℓ) (Pt := Pt) v) := by
  rw [flatSer_bits]
  rcases v with ⟨ikB, spkId, spkB, spkSig, opkB?, pqspkId, pqspkB, pqspkSig⟩
  cases opkB? with
  | none =>
      delta instBitCodecPreKeyBundleInput
      simp [bundleOfV, List.append_assoc]
  | some p =>
      rcases p with ⟨oid, opk⟩
      delta instBitCodecPreKeyBundleInput
      simp [bundleOfV, List.append_assoc]

private theorem hdrA_flat_bits {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool)
    (ht : tyFlat (hdrT (ℓ := ℓ) (Pt := Pt))) (v : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) :
    (flatSer (w := w) (lenR := regLen) regLen_ge13 (hdrT (ℓ := ℓ) (Pt := Pt)) ht π).bits v =
      BitCodec.encode (hdrOfV (ℓ := ℓ) (Pt := Pt) v) := by
  rw [flatSer_bits]
  rcases v with ⟨ikAPk, ekAPk, spkId, opkId?, pqspkId, kemCt⟩
  cases opkId? with
  | none =>
      delta instBitCodecHandshakeHdr
      simp [hdrOfV, List.append_assoc]
  | some oid =>
      delta instBitCodecHandshakeHdr
      simp [hdrOfV, List.append_assoc]

private theorem drKeyA_flat_bits {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool)
    (ht : tyFlat (drKeyT (ℓ := ℓ) (Pt := Pt))) (v : (drKeyT (ℓ := ℓ) (Pt := Pt)).denote) :
    (flatSer (w := w) (lenR := regLen) regLen_ge13 (drKeyT (ℓ := ℓ) (Pt := Pt)) ht π).bits v =
      BitCodec.encode (drKeyOfV (ℓ := ℓ) (Pt := Pt) v) := by
  rw [flatSer_bits]
  rcases v with ⟨rk, ck, pk⟩
  delta instBitCodecDRKey
  simp [drKeyOfV, List.append_assoc]

/-- Complete stack-buffered serializer (`stk = 3`) for ALL 11 constructors of `keyIndRT`, including
constructor `9` (`.dhSecretsResp`). -/
@[expose] def keyIndRSerFull {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool := []) :
    NSerS w (aEnc ℓ Pt) regLen 3 (keyIndRT (ℓ := ℓ) (Pt := Pt)) π :=
  nsersBranch regLen_ge13
    (idxFlatArmS w 0 .unit trivial)
    (nsersBranch regLen_ge13
      (idxFlatArmS w 1 (.prod (PB 32) (PB 32)) tyFlat_pb2A)
      (nsersBranch regLen_ge13
        (idxFlatArmS w 2 (PB 32) trivial)
        (nsersBranch regLen_ge13
          (idxFlatArmS w 3 (.prod (PB 32) (PB 32)) tyFlat_pb2A)
          (nsersBranch regLen_ge13
            (idxFlatArmS w 4 (bundleT (ℓ := ℓ) (Pt := Pt)) tyFlat_bundleA)
            (nsersBranch regLen_ge13
              (idxFlatArmS w 5 (hdrT (ℓ := ℓ) (Pt := Pt)) tyFlat_hdrA)
              (nsersBranch regLen_ge13
                (idxFlatArmS w 6 (.prod (drKeyT (ℓ := ℓ) (Pt := Pt))
                  (hdrT (ℓ := ℓ) (Pt := Pt))) ⟨tyFlat_drKeyA, tyFlat_hdrA⟩)
                (nsersBranch regLen_ge13
                  (idxFlatArmS w 7 .unit trivial)
                  (nsersBranch regLen_ge13
                    (idxFlatArmS w 8 (drKeyT (ℓ := ℓ) (Pt := Pt)) tyFlat_drKeyA)
                    (nsersBranch regLen_ge13
                      (dhSecretsArmS w)
                      (idxFlatArmS w 10 (PB 32) trivial))))))))))

/-- **Exact bit equality for `keyIndRSerFull` across ALL 11 constructors unconditionally!** -/
theorem keyIndRSerFull_bits {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool)
    (v : (keyIndRT (ℓ := ℓ) (Pt := Pt)).denote) :
    (keyIndRSerFull (ℓ := ℓ) (Pt := Pt) w π).bits v =
      BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) v) := by
  rcases v with u0 | ⟨a, b⟩ | pk | ⟨a, b⟩ | bnd | hdr | ⟨dk, hdr⟩ | u7 | dk | ⟨l1, l2, l3, l4⟩ | sk
  · cases u0
    delta instBitCodecKeyIndResponse
    dsimp only [keyIndRdec, keyIndRSerFull, nsersBranch, idxFlatArmS, nsersRaiseStk,
      NSerS.ofNSerI, nserPrefixed, flatSer]
    simp [Computational.Proofs.WordRAM.Native.SerI.nserUnit, List.append_nil]
  · delta instBitCodecKeyIndResponse
    dsimp only [keyIndRdec, keyIndRSerFull, nsersBranch, idxFlatArmS, nsersRaiseStk,
      NSerS.ofNSerI, nserPrefixed, flatSer,
      Computational.Proofs.WordRAM.Native.SerI.nserProd,
      Computational.Proofs.WordRAM.Native.SerI.nserBase, sEnc]
    simp only [List.append_assoc]
  · rfl
  · delta instBitCodecKeyIndResponse
    dsimp only [keyIndRdec, keyIndRSerFull, nsersBranch, idxFlatArmS, nsersRaiseStk,
      NSerS.ofNSerI, nserPrefixed, flatSer,
      Computational.Proofs.WordRAM.Native.SerI.nserProd,
      Computational.Proofs.WordRAM.Native.SerI.nserBase, sEnc]
    simp only [List.append_assoc]
  · delta instBitCodecKeyIndResponse
    dsimp only [keyIndRdec, keyIndRSerFull, nsersBranch, idxFlatArmS, nsersRaiseStk,
      NSerS.ofNSerI, nserPrefixed]
    rw [bundleA_flat_bits]
  · delta instBitCodecKeyIndResponse
    dsimp only [keyIndRdec, keyIndRSerFull, nsersBranch, idxFlatArmS, nsersRaiseStk,
      NSerS.ofNSerI, nserPrefixed]
    rw [hdrA_flat_bits]
  · delta instBitCodecKeyIndResponse
    dsimp only [keyIndRdec, keyIndRSerFull, nsersBranch, idxFlatArmS, nsersRaiseStk,
      NSerS.ofNSerI, nserPrefixed, flatSer,
      Computational.Proofs.WordRAM.Native.SerI.nserProd]
    change BitCodec.encode (6 : ℕ) ++
      ((flatSer regLen_ge13 (drKeyT (ℓ := ℓ) (Pt := Pt)) tyFlat_drKeyA _).bits dk ++
       (flatSer regLen_ge13 (hdrT (ℓ := ℓ) (Pt := Pt)) tyFlat_hdrA _).bits hdr) = _
    rw [drKeyA_flat_bits, hdrA_flat_bits, List.append_assoc]
  · cases u7
    delta instBitCodecKeyIndResponse
    dsimp only [keyIndRdec, keyIndRSerFull, nsersBranch, idxFlatArmS, nsersRaiseStk,
      NSerS.ofNSerI, nserPrefixed, flatSer]
    simp [Computational.Proofs.WordRAM.Native.SerI.nserUnit, List.append_nil]
  · delta instBitCodecKeyIndResponse
    dsimp only [keyIndRdec, keyIndRSerFull, nsersBranch, idxFlatArmS, nsersRaiseStk,
      NSerS.ofNSerI, nserPrefixed]
    rw [drKeyA_flat_bits]
  · delta instBitCodecKeyIndResponse
    dsimp only [keyIndRdec, keyIndRSerFull, nsersBranch, dhSecretsArmS, nsersPrefixed]
    rw [noTblSer_bits (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (dhSecretsT (ℓ := ℓ) (Pt := Pt))
      ⟨trivial, trivial, trivial, trivial⟩ _ (l1, (l2, (l3, l4)))]
    change BitCodec.encode (9 : ℕ) ++
      (BitCodec.encode l1 ++ (BitCodec.encode l2 ++ (BitCodec.encode l3 ++ BitCodec.encode l4))) = _
    simp only [List.append_assoc]
  · rfl

private theorem nav_app_leA (π s : List Bool) :
    (navCode (π ++ s)).length ≤ 2 * π.length + 2 * s.length + 1 := by
  simpa [Nat.mul_add, Nat.add_assoc] using navCode_length_le (π ++ s)

/-- Linear time bound for `keyIndRSerFull` at any path `π` with `π.length ≤ 4`. -/
theorem keyIndRSerFull_time_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) {π : List Bool}
    (hπ : π.length ≤ 4) (v : (keyIndRT (ℓ := ℓ) (Pt := Pt)).denote) :
    (keyIndRSerFull (ℓ := ℓ) (Pt := Pt) w π).time v ≤
      64 * (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) v)).length + 4500 := by
  rw [← keyIndRSerFull_bits w π v]
  have hn0 := navCode_length_le π
  have hn1 := nav_app_leA π [true]
  have hn2 : (navCode (π ++ [true] ++ [true])).length ≤ 2 * π.length + 5 := by
    simpa [List.append_assoc] using nav_app_leA π [true, true]
  have hn3 : (navCode (π ++ [true] ++ [true] ++ [true])).length ≤ 2 * π.length + 7 := by
    simpa [List.append_assoc] using nav_app_leA π [true, true, true]
  have hn4 : (navCode (π ++ [true] ++ [true] ++ [true] ++ [true])).length ≤ 2 * π.length + 9 := by
    simpa [List.append_assoc] using nav_app_leA π [true, true, true, true]
  have hn5 : (navCode (π ++ [true] ++ [true] ++ [true] ++ [true] ++ [true])).length ≤
      2 * π.length + 11 := by
    simpa [List.append_assoc] using nav_app_leA π [true, true, true, true, true]
  have hn6 : (navCode (π ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true])).length ≤
      2 * π.length + 13 := by
    simpa [List.append_assoc] using nav_app_leA π [true, true, true, true, true, true]
  have hn7 : (navCode (π ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++
      [true])).length ≤ 2 * π.length + 15 := by
    simpa [List.append_assoc] using nav_app_leA π [true, true, true, true, true, true, true]
  have hn8 : (navCode (π ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++
      [true] ++ [true])).length ≤ 2 * π.length + 17 := by
    simpa [List.append_assoc] using nav_app_leA π [true, true, true, true, true, true, true, true]
  have hn9 : (navCode (π ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++
      [true] ++ [true] ++ [true])).length ≤ 2 * π.length + 19 := by
    simpa [List.append_assoc] using
      nav_app_leA π [true, true, true, true, true, true, true, true, true]
  dsimp only [List.length_cons, List.length_nil] at hn1
  rcases v with u0 | v1 | v2 | v3 | v4 | v5 | v6 | u7 | v8 | v9 | v10
  · have ha := idxFlatArmS_time_le (ℓ := ℓ) (Pt := Pt) w 0 .unit trivial (π ++ [true]) u0
    simp only [List.length_append, List.length_singleton, tyNodes] at ha
    dsimp only [keyIndRSerFull, nsersBranch] at ha ⊢; omega
  · have ha := idxFlatArmS_time_le (ℓ := ℓ) (Pt := Pt) w 1 (.prod (PB 32) (PB 32)) tyFlat_pb2A
      (π ++ [true] ++ [true]) v1
    simp only [List.length_append, List.length_singleton, tyNodes] at ha
    dsimp only [keyIndRSerFull, nsersBranch] at ha ⊢; omega
  · have ha := idxFlatArmS_time_le (ℓ := ℓ) (Pt := Pt) w 2 (PB 32) trivial
      (π ++ [true] ++ [true] ++ [true]) v2
    simp only [List.length_append, List.length_singleton, tyNodes] at ha
    dsimp only [keyIndRSerFull, nsersBranch] at ha ⊢; omega
  · have ha := idxFlatArmS_time_le (ℓ := ℓ) (Pt := Pt) w 3 (.prod (PB 32) (PB 32)) tyFlat_pb2A
      (π ++ [true] ++ [true] ++ [true] ++ [true]) v3
    simp only [List.length_append, List.length_singleton, tyNodes] at ha
    dsimp only [keyIndRSerFull, nsersBranch] at ha ⊢; omega
  · have ha := idxFlatArmS_time_le (ℓ := ℓ) (Pt := Pt) w 4 (bundleT (ℓ := ℓ) (Pt := Pt))
      tyFlat_bundleA (π ++ [true] ++ [true] ++ [true] ++ [true] ++ [true]) v4
    simp only [List.length_append, List.length_singleton, bundleT, tyNodes] at ha
    dsimp only [keyIndRSerFull, nsersBranch, bundleT] at ha ⊢; omega
  · have ha := idxFlatArmS_time_le (ℓ := ℓ) (Pt := Pt) w 5 (hdrT (ℓ := ℓ) (Pt := Pt)) tyFlat_hdrA
      (π ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true]) v5
    simp only [List.length_append, List.length_singleton, hdrT, tyNodes] at ha
    dsimp only [keyIndRSerFull, nsersBranch, hdrT] at ha ⊢; omega
  · have ha := idxFlatArmS_time_le (ℓ := ℓ) (Pt := Pt) w 6
      (.prod (drKeyT (ℓ := ℓ) (Pt := Pt)) (hdrT (ℓ := ℓ) (Pt := Pt))) ⟨tyFlat_drKeyA, tyFlat_hdrA⟩
      (π ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true]) v6
    simp only [List.length_append, List.length_singleton, drKeyT, hdrT, tyNodes] at ha
    dsimp only [keyIndRSerFull, nsersBranch, drKeyT, hdrT] at ha ⊢; omega
  · have ha := idxFlatArmS_time_le (ℓ := ℓ) (Pt := Pt) w 7 .unit trivial
      (π ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true]) u7
    simp only [List.length_append, List.length_singleton, tyNodes] at ha
    dsimp only [keyIndRSerFull, nsersBranch] at ha ⊢; omega
  · have ha := idxFlatArmS_time_le (ℓ := ℓ) (Pt := Pt) w 8 (drKeyT (ℓ := ℓ) (Pt := Pt))
      tyFlat_drKeyA
      (π ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true])
      v8
    simp only [List.length_append, List.length_singleton, drKeyT, tyNodes] at ha
    dsimp only [keyIndRSerFull, nsersBranch, drKeyT] at ha ⊢; omega
  · let π9 := π ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++
      [true] ++ [true]
    have ha := noTblSer_time_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13
      (dhSecretsT (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial, trivial, trivial⟩ π9 v9
    have hsl : noTblBitSlope (dhSecretsT (ℓ := ℓ) (Pt := Pt)) = 50 := rfl
    have hc1 := nav_app_leA π9 [false]
    have hc2 := nav_app_leA (π9 ++ [true]) [false]
    have hc3 := nav_app_leA (π9 ++ [true] ++ [true]) [false]
    have hc4 := nav_app_leA (π9 ++ [true] ++ [true]) [true]
    have hπ9 : π9.length = π.length + 10 := by simp [π9]
    simp only [List.length_append, List.length_cons, List.length_nil, hπ9] at hc1 hc2 hc3 hc4
    have hco : noTblConst (dhSecretsT (ℓ := ℓ) (Pt := Pt)) π9 ≤ 300 := by
      simp only [noTblConst]; omega
    have he9 : (BitCodec.encode (9 : ℕ)).length ≤ 20 := by
      rw [encode_nat_length_eq]
      have hnb : (natToBits 9).length ≤ 4 := (natToBits_length_le_iff 9 4).2 (by omega)
      omega
    rw [hsl] at ha
    dsimp only [keyIndRSerFull, nsersBranch, dhSecretsArmS, nsersPrefixed, π9] at ha hco ⊢
    simp only [List.length_append]
    omega
  · have ha := idxFlatArmS_time_le (ℓ := ℓ) (Pt := Pt) w 10 (PB 32) trivial
      (π ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++
        [true] ++ [true]) v10
    simp only [List.length_append, List.length_singleton, tyNodes] at ha
    dsimp only [keyIndRSerFull, nsersBranch] at ha ⊢; omega

theorem sp_keyIndRSerFull {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] (π : List Bool)
    (h3 : 3 ≤ N) (o : ℕ) (ho : o + (keyIndRSerFull (ℓ := ℓ) (Pt := Pt) w π).len ≤ N) :
    SmallP N ((keyIndRSerFull (ℓ := ℓ) (Pt := Pt) w π).code o) := by
  unfold keyIndRSerFull at ho ⊢
  repeat (
    refine sp_nsersBranch regLen_ge13 _ _ (fun _ ho' => ?_) (fun _ ho' => ?_) _ (by omega)
    · first | exact sp_idxFlatArmS _ _ _ _ ho' | exact sp_dhSecretsArmS h3 _ ho')
  exact sp_idxFlatArmS _ _ _ _ ho'

/-! ### 3.4 Query-Dispatched `BhG S ℓ` Response Serializer (`bhRespPairSer`, `stk = 3`) -/

/-- Query-dispatched stack-buffered serializer (`stk = 3`) on
`(.prod (e2eTargetGameCodecSat S ℓ Pt w).Q (e2eTargetGameCodecSat S ℓ Pt w).R)` at path `π`:
emits `BitCodec.encode ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r)` unconditionally for ALL `t` and
ALL `r`! -/
@[expose] def bhRespPairSer (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (π : List Bool := []) :
    NSerS w (aEnc ℓ Pt) regLen 3
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).Q (e2eTargetGameCodecSat S ℓ Pt w).R) π :=
  let PairT := Ty.prod (e2eTargetGameCodecSat S ℓ Pt w).Q (e2eTargetGameCodecSat S ℓ Pt w).R
  let root := SubNav.root (w := w) (enc := aEnc ℓ Pt) PairT π (fun _ => True)
  let qNav := root.fst
  let rNav := root.snd
  let noneKi := fun {P : PairT.denote → Prop} =>
    nsersSub (SubNav.root (w := w) (enc := aEnc ℓ Pt) PairT π P)
      (nsersConst 3 regLen_ge13 PairT (BitCodec.encode (0 : ℕ)) π)
  let noneOpt := fun {P : PairT.denote → Prop} =>
    nsersSub (SubNav.root (w := w) (enc := aEnc ℓ Pt) PairT π P)
      (nsersConst 3 regLen_ge13 PairT [false] π)
  -- Branch 1: q = .inl qc (KeyInd ⊕ startDR)
  let qL := qNav.asInl
  -- Branch 1a: qc = .inl kq (KeyInd)
  let rAtKi := rNav.weaken (fun _ h => h.fst.fst)
  let rL_ki := rAtKi.asInl
  let armKi := nsersCaseSub regLen_ge13 rAtKi
    (nsersCaseSub regLen_ge13 rL_ki
      (nsersSub rL_ki.asInl (keyIndRSerFull w rL_ki.asInl.πs))
      noneKi)
    noneKi
  -- Branch 1b: qc = .inr sid (startDR)
  let rAtCtl := rNav.weaken (fun _ h => h.fst.fst)
  let rL_ctl := rAtCtl.asInl
  let optNatSer := fun (πs : List Bool) =>
    nsersRaiseStk (show noTblStk (Ty.opt (S := atomicSig ℓ Pt) .nat) ≤ 3 by simp [noTblStk])
      (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt .nat) trivial πs)
  let armCtl := nsersCaseSub regLen_ge13 rAtCtl
    (nsersCaseSub regLen_ge13 rL_ctl
      noneOpt
      (nsersSub rL_ctl.asInr (optNatSer rL_ctl.asInr.πs)))
    noneOpt
  let armLeft := nsersCaseSub regLen_ge13 qL armKi armCtl
  -- Branch 2: q = .inr (i, sq) (SM)
  let qR := qNav.asInr
  let rAtSm := rNav.weaken (fun _ h => h.fst)
  let rR_sm := rAtSm.asInr
  let sqAtSm := (qR.weaken (fun _ h => h.fst)).snd
  let optB32Ser := fun (πs : List Bool) =>
    nsersRaiseStk (show noTblStk (Ty.opt (S := atomicSig ℓ Pt) (B 32)) ≤ 3 by simp [noTblStk])
      (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (B 32)) trivial πs)
  let optRrSer := fun (πs : List Bool) =>
    nsersRaiseStk
      (show noTblStk (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ≤ 3 by simp [noTblStk])
      (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13
        (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ⟨trivial, trivial, trivial, trivial⟩ πs)
  let optGstSer := fun (πs : List Bool) =>
    nsersRaiseStk (show noTblStk (Ty.opt (S := atomicSig ℓ Pt) GhostStT) ≤ 3 by simp [noTblStk])
      (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt GhostStT) trivial πs)
  let wNav := fun {P : PairT.denote → Prop}
      (imp : ∀ v, P v → DepAnd (DepAnd True (fun hv => IsInr (qNav.proj v hv)))
        (fun hv => IsInr (rAtSm.proj v hv))) =>
    (rR_sm.weaken imp).fst
  let rrNav := fun {P : PairT.denote → Prop}
      (imp : ∀ v, P v → DepAnd (DepAnd True (fun hv => IsInr (qNav.proj v hv)))
        (fun hv => IsInr (rAtSm.proj v hv))) =>
    ((rR_sm.weaken imp).snd).fst
  let stNav := fun {P : PairT.denote → Prop}
      (imp : ∀ v, P v → DepAnd (DepAnd True (fun hv => IsInr (qNav.proj v hv)))
        (fun hv => IsInr (rAtSm.proj v hv))) =>
    ((rR_sm.weaken imp).snd).snd
  let sq1 := sqAtSm.asInr
  let sq2 := sq1.asInr
  let sq3 := sq2.asInr
  let armSmOk := nsersCaseSub regLen_ge13 sqAtSm
    -- .tr
    (nsersSub (wNav (fun _ h => h.fst)) (optB32Ser (wNav (fun _ h => h.fst)).πs))
    (nsersCaseSub regLen_ge13 sq1
      -- .ch
      (nsersSub (wNav (fun _ h => h.fst.fst)) (optB32Ser (wNav (fun _ h => h.fst.fst)).πs))
      (nsersCaseSub regLen_ge13 sq2
        -- .dl
        (nsersSub (rrNav (fun _ h => h.fst.fst.fst))
          (optRrSer (rrNav (fun _ h => h.fst.fst.fst)).πs))
        (nsersCaseSub regLen_ge13 sq3
          -- .ij
          (nsersSub (rrNav (fun _ h => h.fst.fst.fst.fst))
            (optRrSer (rrNav (fun _ h => h.fst.fst.fst.fst)).πs))
          -- .cr
          (nsersSub (stNav (fun _ h => h.fst.fst.fst.fst))
            (optGstSer (stNav (fun _ h => h.fst.fst.fst.fst)).πs)))))
  let armRight := nsersCaseSub regLen_ge13 rAtSm noneOpt armSmOk
  (nsersCaseSub regLen_ge13 qNav armLeft armRight).toNSerS

/-- Direct (`Q`-free) response serializer (`stk = 3`) on `(e2eTargetGameCodecSat S ℓ Pt w).R`,
used by `compResDirectPC` (`dst = 3`, standard `InvPN`) when the paused query is `startDR` or
`KeyInd`. -/
@[expose] def bhRespDirectSer (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (π : List Bool := []) :
    NSerS w (aEnc ℓ Pt) regLen 3
      (.sum (.sum (keyIndRT (ℓ := ℓ) (Pt := Pt)) (.opt .nat))
        (smRT (ℓ := ℓ) (Pt := Pt) GhostStT)) π :=
  nsersBranch regLen_ge13
    (nsersBranch regLen_ge13
      (keyIndRSerFull w (π ++ [true] ++ [true]))
      (nsersRaiseStk (show noTblStk (Ty.opt (S := atomicSig ℓ Pt) .nat) ≤ 3 by simp [noTblStk])
        (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt .nat) trivial
          (π ++ [true] ++ [true]))))
    (nsersConst 3 regLen_ge13 (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) [false] (π ++ [true]))

private theorem optRecvResult_bits {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (π : List Bool)
    (rr? : Option (recvResultT (ℓ := ℓ) (Pt := Pt)).denote) :
    (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13
      (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ⟨trivial, trivial, trivial, trivial⟩ π).bits rr? =
      BitCodec.encode (rr?.map recvResultDec) := by
  rw [noTblSer_bits (S := atomicSig ℓ Pt) (w := w) regLen_ge13
    (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ⟨trivial, trivial, trivial, trivial⟩ π rr?]
  rcases rr? with _ | (⟨⟩ | ⟨t0, i0, m?⟩)
  · rfl
  · rfl
  · cases m? <;> rfl

/-- **Exact bit equality for `bhRespPairSer` on EVERY query `t : (BhG S ℓ).Domain` and EVERY
response `r : R.denote`, with zero side conditions!** -/
theorem bhRespPairSer_bits (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (π : List Bool)
    (t : (BhG S ℓ).Domain) (r : (e2eTargetGameCodecSat S ℓ Pt w).R.denote) :
    (bhRespPairSer S ℓ w Pt π).bits ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r) =
      @BitCodec.encode ((BhG S ℓ).Range t) (_root_.MainSecurity.OracleRangeCodec.codec t)
        ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r) := by
  rcases t with (kq | ⟨sid⟩) | ⟨i, (((trq | chq) | dlq) | ijq) | crq⟩
  · -- KeyIndQuery
    rcases r with (kr | _) | _
    · dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, bhRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, SubNav.root, SubNav.fst, SubNav.snd,
        SubNav.weaken, SubNav.asInl, getInl]
      exact keyIndRSerFull_bits w _ kr
    · rfl
    · rfl
  · -- startDR
    rcases r with (_ | optIdx) | _
    · rfl
    · dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, bhRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk, SubNav.root, SubNav.fst,
        SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr, getInl, getInr]
      exact noTblSer_bits (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt .nat) trivial _ optIdx
    · rfl
  · -- SM .tr
    rcases r with _ | ⟨w?, rr?, st?⟩
    · rfl
    · dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, smQenc, smRdec,
        bhRespPairSer, NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk,
        SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr, getInl,
        getInr]
      exact noTblSer_bits (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (B 32)) trivial _ w?
  · -- SM .ch
    rcases r with _ | ⟨w?, rr?, st?⟩
    · rfl
    · dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, smQenc, smRdec,
        bhRespPairSer, NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk,
        SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr, getInl,
        getInr]
      exact noTblSer_bits (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (B 32)) trivial _ w?
  · -- SM .dl
    rcases r with _ | ⟨w?, rr?, st?⟩
    · rfl
    · dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, smQenc, smRdec,
        bhRespPairSer, NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk,
        SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr, getInl,
        getInr]
      exact optRecvResult_bits _ rr?
  · -- SM .ij
    rcases r with _ | ⟨w?, rr?, st?⟩
    · rfl
    · dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, smQenc, smRdec,
        bhRespPairSer, NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk,
        SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr, getInl,
        getInr]
      exact optRecvResult_bits _ rr?
  · -- SM .cr
    rcases r with _ | ⟨w?, rr?, st?⟩
    · rfl
    · dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, smQenc, smRdec,
        bhRespPairSer, NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk,
        SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr, getInl,
        getInr]
      simpa using noTblSer_bits (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt GhostStT) trivial
        _ st?

/-- Every serialized `BhG S ℓ` response is non-empty (`≠ []`), so halting never triggers an
empty-output abort. -/
theorem bhRespPairSer_bits_ne_nil (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (π : List Bool)
    (t : (BhG S ℓ).Domain) (r : (e2eTargetGameCodecSat S ℓ Pt w).R.denote) :
    (bhRespPairSer S ℓ w Pt π).bits ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r) ≠ [] := by
  rw [bhRespPairSer_bits]
  rcases t with (kq | ctlq) | ⟨i, (((trq | chq) | dlq) | ijq) | crq⟩
  · change @BitCodec.encode KeyIndResponse instBitCodecKeyIndResponse
        ((e2eTargetGameCodecSat S ℓ Pt w).rdec (.inl (.inl kq)) r) ≠ []
    cases (e2eTargetGameCodecSat S ℓ Pt w).rdec (.inl (.inl kq)) r <;>
      { delta instBitCodecKeyIndResponse
        intro h
        have hlen := congrArg List.length h
        simp only [List.length_append, encode_nat_length_eq, List.length_nil] at hlen
        omega }
  · change @BitCodec.encode (Option ℕ) inferInstance
        ((e2eTargetGameCodecSat S ℓ Pt w).rdec (.inl (.inr ctlq)) r) ≠ []
    cases (e2eTargetGameCodecSat S ℓ Pt w).rdec (.inl (.inr ctlq)) r <;> simp
  · cases (e2eTargetGameCodecSat S ℓ Pt w).rdec (.inr ⟨i, .inl (.inl (.inl (.inl trq)))⟩) r <;>
      simp
  · cases (e2eTargetGameCodecSat S ℓ Pt w).rdec (.inr ⟨i, .inl (.inl (.inl (.inr chq)))⟩) r <;>
      simp
  · cases (e2eTargetGameCodecSat S ℓ Pt w).rdec (.inr ⟨i, .inl (.inl (.inr dlq))⟩) r <;> simp
  · cases (e2eTargetGameCodecSat S ℓ Pt w).rdec (.inr ⟨i, .inl (.inr ijq)⟩) r <;> simp
  · cases (e2eTargetGameCodecSat S ℓ Pt w).rdec (.inr ⟨i, .inr crq⟩) r <;> simp

private theorem lawful_bhRange (S : Setup) (ℓ : ℕ) (t : (BhG S ℓ).Domain) :
    @LawfulBitCodec ((BhG S ℓ).Range t) (_root_.MainSecurity.OracleRangeCodec.codec t) := by
  rcases t with (kq | ⟨_⟩) | ⟨_, (((_ | _) | _) | _) | _⟩
  · exact Computational.Proofs.WordRAM.Form1.NativeCodecsLawful.lawful_keyIndResponse
  · lawful_codec
  · lawful_codec
  · lawful_codec
  · lawful_codec
  · lawful_codec
  · have := lawful_party; have := lawful_publicKey; have := lawful_identityKey
    lawful_codec

/-- **Exact `(bhGame S ℓ).decR` round-trip for `bhRespPairSer` across ALL `t` and ALL `r`!** -/
theorem bhGame_decR_bhRespPairSer (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (π : List Bool)
    (t : (BhG S ℓ).Domain) (r : (e2eTargetGameCodecSat S ℓ Pt w).R.denote) :
    (bhGame S ℓ).decR t ((bhRespPairSer S ℓ w Pt π).bits
        ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r)) =
      (e2eTargetGameCodecSat S ℓ Pt w).rdec t r := by
  rw [bhRespPairSer_bits]
  exact @nativeWire_decodeOut_encode ((BhG S ℓ).Range t)
    (_root_.MainSecurity.OracleRangeCodec.codec t) (lawful_bhRange S ℓ t) _
    ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r)

private theorem bhRespPairSer_time_le_left (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    {π : List Bool} (hπ : π.length ≤ 1) (qc : KeyIndQuery S ⊕ BHDRCtlQuery S)
    (r : (e2eTargetGameCodecSat S ℓ Pt w).R.denote) :
    (bhRespPairSer S ℓ w Pt π).time ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl qc), r) ≤
      64 * ((bhRespPairSer S ℓ w Pt π).bits
        ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl qc), r)).length + 4800 := by
  have hn0 := navCode_length_le π
  have hn_f := nav_app_leA π [false]
  have hn_t := nav_app_leA π [true]
  have hn_ft : (navCode (π ++ [false] ++ [true])).length ≤ 2 * π.length + 5 := by
    simpa [List.append_assoc] using nav_app_leA π [false, true]
  have hn_tt : (navCode (π ++ [true] ++ [true])).length ≤ 2 * π.length + 5 := by
    simpa [List.append_assoc] using nav_app_leA π [true, true]
  dsimp only [List.length_cons, List.length_nil] at hn_f hn_t
  rcases qc with kq | ⟨sid⟩
  · rcases r with (kr | _) | _
    · have hk := keyIndRSerFull_time_le (ℓ := ℓ) (Pt := Pt) w
        (π := π ++ [true] ++ [true] ++ [true]) (by simp; omega) kr
      rw [← keyIndRSerFull_bits w (π ++ [true] ++ [true] ++ [true]) kr] at hk
      dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, bhRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, SubNav.root, SubNav.fst, SubNav.snd,
        SubNav.weaken, SubNav.asInl, getInl] at hk ⊢
      omega
    · dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, bhRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersConst, nsersRaiseStk,
        NSerS.ofNSerI, nserConst, SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl,
        getInl, getInr]
      omega
    · dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, bhRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersConst, nsersRaiseStk,
        NSerS.ofNSerI, nserConst, SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl,
        getInl, getInr]
      omega
  · rcases r with (_ | optIdx) | _
    · dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, bhRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersConst, nsersRaiseStk,
        NSerS.ofNSerI, nserConst, SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl,
        SubNav.asInr, getInl, getInr]
      simp only [List.length_singleton]; omega
    · let πs := π ++ [true] ++ [true] ++ [true]
      have ha := noTblSer_time_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt .nat) trivial
        πs optIdx
      have hsl : noTblBitSlope (Ty.opt (S := atomicSig ℓ Pt) .nat) = 48 := rfl
      have hc1 : (navCode πs).length ≤ 9 := by
        have := nav_app_leA π [true, true, true]
        simpa [πs, List.append_assoc] using le_trans this (by simp; omega)
      have hc2 : (navCode (πs ++ [false])).length ≤ 11 := by
        have := nav_app_leA π [true, true, true, false]
        simpa [πs, List.append_assoc] using le_trans this (by simp; omega)
      have hco : noTblConst (Ty.opt (S := atomicSig ℓ Pt) .nat) πs ≤ 80 := by
        simp only [noTblConst]; omega
      rw [hsl] at ha
      dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, bhRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk, SubNav.root,
        SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr, getInl, getInr,
        πs] at ha hco ⊢
      omega
    · dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, bhRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersConst, nsersRaiseStk,
        NSerS.ofNSerI, nserConst, SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl,
        SubNav.asInr, getInl, getInr]
      simp only [List.length_singleton]; omega

private theorem bhRespPairSer_time_le_right (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    {π : List Bool} (hπ : π.length ≤ 1) (i : ℕ)
    (sq : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (r : (e2eTargetGameCodecSat S ℓ Pt w).R.denote) :
    (bhRespPairSer S ℓ w Pt π).time ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr ⟨i, sq⟩), r) ≤
      64 * ((bhRespPairSer S ℓ w Pt π).bits
        ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr ⟨i, sq⟩), r)).length + 4800 := by
  have hn0 := navCode_length_le π
  have hn_f := nav_app_leA π [false]
  have hn_t := nav_app_leA π [true]
  have hn_ftt : (navCode (π ++ [false] ++ [true] ++ [true])).length ≤ 2 * π.length + 7 := by
    simpa [List.append_assoc] using nav_app_leA π [false, true, true]
  have hn_fttt : (navCode (π ++ [false] ++ [true] ++ [true] ++ [true])).length ≤
      2 * π.length + 9 := by
    simpa [List.append_assoc] using nav_app_leA π [false, true, true, true]
  have hn_ftttt : (navCode (π ++ [false] ++ [true] ++ [true] ++ [true] ++ [true])).length ≤
      2 * π.length + 11 := by
    simpa [List.append_assoc] using nav_app_leA π [false, true, true, true, true]
  have hn_fttttt :
      (navCode (π ++ [false] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true])).length ≤
        2 * π.length + 13 := by
    simpa [List.append_assoc] using nav_app_leA π [false, true, true, true, true, true]
  dsimp only [List.length_cons, List.length_nil] at hn_f hn_t
  rcases r with _ | ⟨w?, rr?, st?⟩
  · dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, smQenc, bhRespPairSer,
      NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersConst, nsersRaiseStk,
      NSerS.ofNSerI, nserConst, SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInr,
      getInl, getInr]
    simp only [List.length_singleton]; omega
  · rcases sq with (((trq | chq) | dlq) | ijq) | crq
    · let πs := π ++ [true] ++ [true] ++ [false]
      have ha := noTblSer_time_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (B 32)) trivial
        πs w?
      have hsl : noTblBitSlope (Ty.opt (S := atomicSig ℓ Pt) (B 32)) = 48 := rfl
      have hc1 : (navCode πs).length ≤ 9 := by
        have := nav_app_leA π [true, true, false]
        simpa [πs, List.append_assoc] using le_trans this (by simp; omega)
      have hc2 : (navCode (πs ++ [false])).length ≤ 11 := by
        have := nav_app_leA π [true, true, false, false]
        simpa [πs, List.append_assoc] using le_trans this (by simp; omega)
      have hco : noTblConst (Ty.opt (S := atomicSig ℓ Pt) (B 32)) πs ≤ 60 := by
        simp only [noTblConst]; omega
      rw [hsl] at ha
      dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, smQenc, bhRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk, SubNav.root,
        SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr, getInl, getInr,
        πs] at ha hco ⊢
      omega
    · let πs := π ++ [true] ++ [true] ++ [false]
      have ha := noTblSer_time_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (B 32)) trivial
        πs w?
      have hsl : noTblBitSlope (Ty.opt (S := atomicSig ℓ Pt) (B 32)) = 48 := rfl
      have hc1 : (navCode πs).length ≤ 9 := by
        have := nav_app_leA π [true, true, false]
        simpa [πs, List.append_assoc] using le_trans this (by simp; omega)
      have hc2 : (navCode (πs ++ [false])).length ≤ 11 := by
        have := nav_app_leA π [true, true, false, false]
        simpa [πs, List.append_assoc] using le_trans this (by simp; omega)
      have hco : noTblConst (Ty.opt (S := atomicSig ℓ Pt) (B 32)) πs ≤ 60 := by
        simp only [noTblConst]; omega
      rw [hsl] at ha
      dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, smQenc, bhRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk, SubNav.root,
        SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr, getInl, getInr,
        πs] at ha hco ⊢
      omega
    · let πs := π ++ [true] ++ [true] ++ [true] ++ [false]
      have ha := noTblSer_time_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13
        (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ⟨trivial, trivial, trivial, trivial⟩ πs rr?
      have hsl : noTblBitSlope (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) = 48 := by
        simp [noTblBitSlope]
      have hco : noTblConst (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) πs ≤ 450 := by
        have hπs : πs.length ≤ 5 := by simp [πs]; omega
        have c0 := navCode_length_le πs
        have c1 := navCode_length_le (πs ++ [false])
        have c6 := navCode_length_le (πs ++ [false] ++ [true] ++ [false])
        have c7 := navCode_length_le (πs ++ [false] ++ [true] ++ [true] ++ [false])
        have c8 := navCode_length_le (πs ++ [false] ++ [true] ++ [true] ++ [true])
        have c9 := navCode_length_le (πs ++ [false] ++ [true] ++ [true] ++ [true] ++ [false])
        simp only [List.length_append, List.length_singleton] at c1 c6 c7 c8 c9
        simp only [noTblConst]; omega
      rw [hsl] at ha
      dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, smQenc, bhRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk, SubNav.root,
        SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr, getInl, getInr,
        πs] at ha hco ⊢
      omega
    · let πs := π ++ [true] ++ [true] ++ [true] ++ [false]
      have ha := noTblSer_time_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13
        (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ⟨trivial, trivial, trivial, trivial⟩ πs rr?
      have hsl : noTblBitSlope (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) = 48 := by
        simp [noTblBitSlope]
      have hco : noTblConst (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) πs ≤ 450 := by
        have hπs : πs.length ≤ 5 := by simp [πs]; omega
        have c0 := navCode_length_le πs
        have c1 := navCode_length_le (πs ++ [false])
        have c6 := navCode_length_le (πs ++ [false] ++ [true] ++ [false])
        have c7 := navCode_length_le (πs ++ [false] ++ [true] ++ [true] ++ [false])
        have c8 := navCode_length_le (πs ++ [false] ++ [true] ++ [true] ++ [true])
        have c9 := navCode_length_le (πs ++ [false] ++ [true] ++ [true] ++ [true] ++ [false])
        simp only [List.length_append, List.length_singleton] at c1 c6 c7 c8 c9
        simp only [noTblConst]; omega
      rw [hsl] at ha
      dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, smQenc, bhRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk, SubNav.root,
        SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr, getInl, getInr,
        πs] at ha hco ⊢
      omega
    · let πs := π ++ [true] ++ [true] ++ [true] ++ [true]
      have ha := noTblSer_time_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt GhostStT) trivial
        πs st?
      have hsl : noTblBitSlope (Ty.opt (S := atomicSig ℓ Pt) GhostStT) = 48 := rfl
      have hco : noTblConst (Ty.opt (S := atomicSig ℓ Pt) GhostStT) πs ≤ 80 := by
        have hπs : πs.length ≤ 5 := by simp [πs]; omega
        have c0 := navCode_length_le πs
        have c1 := navCode_length_le (πs ++ [false])
        simp only [List.length_append, List.length_singleton] at c1
        simp only [noTblConst]; omega
      rw [hsl] at ha
      dsimp only [e2eTargetGameCodecSat, e2eTargetGameCodec, e2eGameCodec, smQenc, bhRespPairSer,
        NSerSP.toNSerS, nsersCaseSub, sumDispatch, nsersSub, nsersRaiseStk, SubNav.root,
        SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr, getInl, getInr,
        πs] at ha hco ⊢
      omega

/-- Linear step bound for `bhRespPairSer` at any path `π` with `π.length ≤ 1`:
`time ((qenc t), r) ≤ 64 * |encode (rdec t r)| + 4800` (independent of `S`, `ℓ`, `w`, `Pt`!). -/
theorem bhRespPairSer_time_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] {π : List Bool}
    (hπ : π.length ≤ 1) (t : (BhG S ℓ).Domain) (r : (e2eTargetGameCodecSat S ℓ Pt w).R.denote) :
    (bhRespPairSer S ℓ w Pt π).time ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r) ≤
      64 * (@BitCodec.encode ((BhG S ℓ).Range t) (_root_.MainSecurity.OracleRangeCodec.codec t)
        ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r)).length + 4800 := by
  rw [← bhRespPairSer_bits S ℓ w Pt π t r]
  rcases t with qc | ⟨i, sq⟩
  · exact bhRespPairSer_time_le_left S ℓ w Pt hπ qc r
  · exact bhRespPairSer_time_le_right S ℓ w Pt hπ i sq r

theorem sp_bhRespPairSer (S : Setup) (ℓ w : ℕ) {N : ℕ} (Pt : Type) [BitCodec Pt] (π : List Bool)
    (h3 : 3 ≤ N) (o : ℕ) (ho : o + (bhRespPairSer S ℓ w Pt π).len ≤ N) :
    SmallP N ((bhRespPairSer S ℓ w Pt π).code o) := by
  unfold bhRespPairSer at ho ⊢
  dsimp +zeta only [NSerSP.toNSerS] at ho ⊢
  refine sp_nsersCaseSub regLen_ge13 _ _ _ (fun _ hoL => ?_) (fun _ hoR => ?_) _ ho
  · refine sp_nsersCaseSub regLen_ge13 _ _ _ (fun _ hoKi => ?_) (fun _ hoCtl => ?_) _ hoL
    · refine sp_nsersCaseSub regLen_ge13 _ _ _ (fun _ ho1 => ?_) (fun _ ho2 => ?_) _ hoKi
      · refine sp_nsersCaseSub regLen_ge13 _ _ _ (fun _ ho11 => ?_) (fun _ ho12 => ?_) _ ho1
        · dsimp only [nsersSub] at ho11 ⊢; exact sp_keyIndRSerFull _ h3 _ ho11
        · dsimp only [nsersSub] at ho12 ⊢; exact sp_nsersConst 3 regLen_ge13 _ _ _ _ ho12
      · dsimp only [nsersSub] at ho2 ⊢; exact sp_nsersConst 3 regLen_ge13 _ _ _ _ ho2
    · refine sp_nsersCaseSub regLen_ge13 _ _ _ (fun _ ho1 => ?_) (fun _ ho2 => ?_) _ hoCtl
      · refine sp_nsersCaseSub regLen_ge13 _ _ _ (fun _ ho11 => ?_) (fun _ ho12 => ?_) _ ho1
        · dsimp only [nsersSub] at ho11 ⊢; exact sp_nsersConst 3 regLen_ge13 _ _ _ _ ho11
        · dsimp only [nsersSub, nsersRaiseStk] at ho12 ⊢
          exact sp_noTblSer_of_len regLen_ge13 _ _ _ _ (Nat.zero_le N) ho12
      · dsimp only [nsersSub] at ho2 ⊢; exact sp_nsersConst 3 regLen_ge13 _ _ _ _ ho2
  · refine sp_nsersCaseSub regLen_ge13 _ _ _ (fun _ ho1 => ?_) (fun _ ho2 => ?_) _ hoR
    · dsimp only [nsersSub] at ho1 ⊢; exact sp_nsersConst 3 regLen_ge13 _ _ _ _ ho1
    · refine sp_nsersCaseSub regLen_ge13 _ _ _ (fun _ hoTr => ?_) (fun _ hoS1 => ?_) _ ho2
      · dsimp only [nsersSub, nsersRaiseStk] at hoTr ⊢
        exact sp_noTblSer_of_len regLen_ge13 _ _ _ _ (by simp [noTblStk]) hoTr
      · refine sp_nsersCaseSub regLen_ge13 _ _ _ (fun _ hoCh => ?_) (fun _ hoS2 => ?_) _ hoS1
        · dsimp only [nsersSub, nsersRaiseStk] at hoCh ⊢
          exact sp_noTblSer_of_len regLen_ge13 _ _ _ _ (by simp [noTblStk]) hoCh
        · refine sp_nsersCaseSub regLen_ge13 _ _ _ (fun _ hoDl => ?_) (fun _ hoS3 => ?_) _ hoS2
          · dsimp only [nsersSub, nsersRaiseStk] at hoDl ⊢
            exact sp_noTblSer_of_len regLen_ge13 _ _ _ _ (by simp [noTblStk]) hoDl
          · refine sp_nsersCaseSub regLen_ge13 _ _ _ (fun _ hoIj => ?_) (fun _ hoCr => ?_) _ hoS3
            · dsimp only [nsersSub, nsersRaiseStk] at hoIj ⊢
              exact sp_noTblSer_of_len regLen_ge13 _ _ _ _ (by simp [noTblStk]) hoIj
            · dsimp only [nsersSub, nsersRaiseStk] at hoCr ⊢
              exact sp_noTblSer_of_len regLen_ge13 _ _ _ _ (Nat.zero_le N) hoCr

/-! ## 4. 1-Stage (`compNatRC`) & 2-Stage (`compNatRC2`, Zero `shift1Code`) Phase Assembly -/

section PhaseAssembly

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open _root_.MainSecurity (ramLoad WireCodec GameWireCodec)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec)
open Computational.Proofs.WordRAM.Compile.Interface (FrameRepr FrameDiscipline EnvFitsW wireSpec
  AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre)
open Computational.Proofs.WordRAM.Compile.Prims (straight_spec AgreeOn Repr_transfer Repr_stable)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut haltSnap ramLoad_pc)
open Computational.Proofs.WordRAM.Compile.Phase (DesPre DesPost SerHaltPost stStoreCode
  stStoreCode_safe desStore_facts pairLoadCode pairLoadCode_exec pairLoadCode_safe finLoadCode
  Repr_valFitsW blockSpec_choose det_post InvN Hmax WidthOK LayoutOK InOK loadCfg ramLoad_eq
  writeWords_input_lt writeWords_input_ge)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compReq compLen)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode phaseProg compilePhase
  DesSerOK)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel)
open Computational.Proofs.WordRAM.Compile.CompileCodec (frameDiscipline_mono blockAt_cons_right
  blockAt_whole)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (DesSerOKV desSerOK_of_V desSerOKG_of_V
  cdLoadCode resGlue resGlue_exec resGlue_safe finGlue upd2_apply upd3_apply splitCode store3Code
  Inv1N Inv2N InvPN)
open Computational.Proofs.WordRAM.Compile.CodeSizePhase (sp_pairLoad)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (PCCaps)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow InstrTouchedBelow
  InstrsTouchedBelow isSimple isSimpleAll isSimpleAll_cons isSimpleAll_append exec_touchedBelow
  execs_touchedBelow RunTouched BlockTouched BlockExitsTouched simple_blockExitsTouched
  simple_blockTouched blockExitsTouched_of_det blockTouched_of_det touchedBelow_of_det
  blockExitsTouched_seq_of_left blockTouched_seq loopG_touchedBelow)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Native.SerI (SerKeepN)
open Computational.Proofs.WordRAM.Native.DesSlope (ndesPhaseCode ndesPhaseCode_len_eq
  ndesPhase_desOK sp_ndesPhaseCode)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (NatWidthOK natWidthOK_of_widthOK
  unpackWords_writeWords_packBits natSerSuf natDesLen ndesPhaseCode_len_natDesLen natDesLen_eq
  natInitPC natFinishPC natCdPC natFin2PC
  natDesSerOK_init natDesSerOKG_fin natDesSerOKG_cd natDesSerOKG_fin2
  natInitPC_size_wide natFinishPC_size_wide natCdPC_size_wide natFin2PC_size_wide
  pcCaps_of_init_wide pcCaps_of_step_wide)

@[simp] theorem aEnc_eq_sEnc (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    aEnc ℓ Pt = @sEnc (atomicSig ℓ Pt) _ := rfl

/-! ### 4.1 Stack-Buffered Exact-Bit Serialize-and-Halt (`natSerSufS`, `natDesSerOK_haltVS`) -/

/-- Set `regOut := regHp + off; regC := regOut` (`3` simple instructions, `regHp` unchanged). -/
@[expose] def serPreOffCode (off : ℕ) : List (RAMInstr numRegs) :=
  [.const rD off, .bin .add regOut regHp rD, .copy regC regOut]

@[simp] theorem serPreOffCode_length (off : ℕ) : (serPreOffCode off).length = 3 := rfl

theorem qfree_serPreOffCode (off : ℕ) : QFree (serPreOffCode off) := qfree_lit rfl

theorem sp_serPreOffCode {N off : ℕ} (h15 : 15 ≤ N) (hoff : off ≤ N) :
    SmallP N (serPreOffCode off) := by
  simp only [serPreOffCode, SmallP, SmallF, true_and, and_true]; omega

theorem serPreOffCode_exec (off : ℕ) (c : RAMCfg numRegs) :
    (execs (serPreOffCode off) c).data.regs regOut = c.data.regs regHp + off ∧
    (execs (serPreOffCode off) c).data.regs regC = c.data.regs regHp + off ∧
    (execs (serPreOffCode off) c).data.regs regHp = c.data.regs regHp ∧
    (execs (serPreOffCode off) c).data.regs regFp = c.data.regs regFp ∧
    (execs (serPreOffCode off) c).data.regs regSt = c.data.regs regSt ∧
    (execs (serPreOffCode off) c).data.regs regX = c.data.regs regX ∧
    (execs (serPreOffCode off) c).data.mem = c.data.mem := by
  simp +decide [serPreOffCode, exec, RAMData.set, Function.update, RAMBinOp.eval,
    regOut, regC, regHp, regFp, regSt, regX, rD]

theorem serPreOffCode_safe (w off : ℕ) (c : RAMCfg numRegs)
    (h1 : Fits w off) (h2 : Fits w (c.data.regs regHp + off)) :
    SafeAll w (serPreOffCode off) c := by
  simp +decide [serPreOffCode, SafeAll, Safe, exec, RAMData.set, Function.update,
    RAMBinOp.eval, regOut, regC, regHp, rD]
  exact ⟨h1, h2⟩

/-- Stack-buffered phase serializer suffix with `extra` words of post-body root cells above `regHp`
and `stk` words of stack scratch above `regHp + extra`:
`serPreOffCode (extra + stk) ++ nwSerCodeS S0 regX (o + 3)` (`13 + S0.len` instructions, leaving
`regHp` completely unchanged!). -/
@[expose] def natSerSufS {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {stk : ℕ} {t : Ty S₀} (extra : ℕ) (S0 : NSerS w enc regLen stk t []) (o : ℕ) :
    List (RAMInstr numRegs) :=
  serPreOffCode (extra + stk) ++ nwSerCodeS S0 regX (o + 3)

@[simp] theorem natSerSufS_length {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {stk : ℕ} {t : Ty S₀} (extra : ℕ) (S0 : NSerS w enc regLen stk t []) (o : ℕ) :
    (natSerSufS extra S0 o).length = 13 + S0.len := by
  simp only [natSerSufS, List.length_append, serPreOffCode_length, nwSerCodeS_length]; omega

theorem qfree_natSerSufS {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {stk : ℕ} {t : Ty S₀} (extra : ℕ) (S0 : NSerS w enc regLen stk t []) (o : ℕ) :
    QFree (natSerSufS extra S0 o) :=
  (qfree_serPreOffCode _).append (Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.qfree_nwSerCodeS S0 regX (o + 3))

theorem sp_natSerSufS {S₀ : Sig} {w N : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {stk : ℕ} {t : Ty S₀} (extra : ℕ) (S0 : NSerS w enc regLen stk t []) (o : ℕ)
    (h15 : 15 ≤ N) (hwN : w ≤ N) (ho : extra + stk ≤ N)
    (hS : SmallP N (S0.code (o + 8))) :
    SmallP N (natSerSufS extra S0 o) := by
  unfold natSerSufS
  rw [smallP_append]
  exact ⟨sp_serPreOffCode h15 ho,
    Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.sp_nwSerCodeS S0 regX (o + 3)
      (by omega) hwN (by simpa [Nat.add_assoc] using hS)⟩

/-- Entry precondition for `natSerSufS`: `regX` represents `v : t` in `[HB, regHp + extra)`,
`HB ≤ regHp ≤ Hm`, and `Fits w (Hm + tS)` (reusing `NatWidthOK w HB Δ Q tS` directly!). -/
@[expose] def NatSerHaltPreS {S₀ : Sig} (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (extra HB Hm tS : ℕ) (t : Ty S₀) (v : t.denote) (c : RAMCfg numRegs) : Prop :=
  Repr w enc HB (c.data.regs regHp + extra) c.data.mem t v (c.data.regs regX) ∧
  HB ≤ c.data.regs regHp ∧ c.data.regs regHp ≤ Hm ∧ Fits w (Hm + tS)

private theorem serKeepN_regFp' : SerKeepN regLen regFp :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
private theorem serKeepN_regOut' : SerKeepN regLen regOut :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
private theorem serKeepN_regSt' : SerKeepN regLen regSt :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Stack-buffered serialize-and-halt block spec (`natSerHaltS_spec`)**:
`natSerSufS extra S0 o` runs deterministically in `≤ 3 + tS` steps (`hw' := tS`, so
`tSH' + hw' ≤ 3 + 2 * tS`), preserves `regHp`, `regFp`, `regSt` and all memory `< regHp` (indeed
`< regHp + extra`), and leaves `haltOut w regOut regLen c'' = S0.bits v`. -/
theorem natSerHaltS_spec {S₀ : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (p : RAMProgram numRegs) (o extra stk HB Hm tS : ℕ) {St : Ty S₀}
    (S0 : NSerS w enc regLen stk St [])
    (Pser : St.denote → Prop) (Out : List Bool → St.denote → Prop)
    (htS : ∀ v, Pser v → extra + stk + (5 + S0.time v + 5) ≤ tS)
    (hOut : ∀ v, Pser v → Out (S0.bits v) v)
    (hblk : BlockAt p o (natSerSufS extra S0 o)) :
    ∃ (tSH' hw' : ℕ) (gH : RAMCfg numRegs → RAMCfg numRegs),
      tSH' + hw' ≤ 3 + 2 * tS ∧
      BlockSpec (spec := spec) w M p o (natSerSufS extra S0 o).length
        (fun c => ∃ v, Pser v ∧ NatSerHaltPreS w enc extra HB Hm tS St v c)
        (fun c c' => ∀ v, Pser v → NatSerHaltPreS w enc extra HB Hm tS St v c →
          SerHaltPost w hw' Out v c c') tSH'
        (fun c => pure (some (gH c))) := by
  have hpre : BlockAt p o (serPreOffCode (extra + stk)) := hblk.left
  have hserB : BlockAt p (o + 3) (nwSerCodeS S0 regX (o + 3)) :=
    blockAt_cons_right hblk (by simp)
  let OutS : ℕ → List ℕ → St.denote → Prop :=
    fun n ws u => ws = packBits w (S0.bits u) ∧ n = (S0.bits u).length
  obtain ⟨g, hg⟩ : ∃ g : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := spec) w M p o (3 + (5 + S0.len + 5))
        (fun c => ∃ hpv : ℕ × { v : St.denote // Pser v },
          c.data.regs regHp = hpv.1 ∧ NatSerHaltPreS w enc extra HB Hm tS St hpv.2.1 c)
        (fun c c' => ∀ hpv : ℕ × { v : St.denote // Pser v },
          (c.data.regs regHp = hpv.1 ∧ NatSerHaltPreS w enc extra HB Hm tS St hpv.2.1 c) →
          SerHaltPost w tS Out hpv.2.1 c c') (3 + tS)
        (fun c => pure (some (g c))) := by
    refine blockSpec_choose (spec := spec) (V := ℕ × { v : St.denote // Pser v })
      (fun ⟨hp0, ⟨v, hvP⟩⟩ => ?_)
    have htv : extra + stk + (5 + S0.time v + 5) ≤ tS := htS v hvP
    have hFOK := nwSer_serFSOK_of (spec := spec) hw regLen_ge13 S0 M p (o + 3) HB (hp0 + extra)
      regX (Keep := SerKeepN regLen) (tS := fun u => 5 + S0.time u + 5) (Out := OutS)
      (fun _ h => h) (fun _ => le_rfl) (fun _ => ⟨rfl, rfl⟩) hserB v
    obtain ⟨gS, hS⟩ := hFOK
    have h1 := straight_spec (spec := spec) w M p (serPreOffCode (extra + stk)) o hpre
    have h1' : BlockSpec (spec := spec) w M p o 3
        (fun c => c.data.regs regHp = hp0 ∧ NatSerHaltPreS w enc extra HB Hm tS St v c)
        (fun c c' => c' = execs (serPreOffCode (extra + stk)) c) 3
        (fun c => pure (some (execs (serPreOffCode (extra + stk)) c))) :=
      block_mono h1 (fun c _ ⟨_, _, _, hH, hF⟩ =>
        serPreOffCode_safe w (extra + stk) c
          (fits_mono hF (by omega)) (fits_mono hF (by omega)))
        (fun _ _ _ _ _ h => h) le_rfl
    have hS' := block_mono hS (fun _ _ h => h) (fun _ _ _ _ _ h => h)
      (show 5 + S0.time v + 5 ≤ tS by omega)
    have h12 := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq h1' hS' (by
      rintro c - ⟨hhp0, hr, -, hH, hF⟩ - -
      obtain ⟨-, e2, -, -, -, e6, e7⟩ := serPreOffCode_exec (extra + stk) c
      refine ⟨by rw [e6, e7, ← hhp0]; exact hr, by rw [e2, hhp0]; omega, ?_⟩
      dsimp only
      rw [e2]
      exact fits_mono hF (by omega))
    refine ⟨_, block_mono h12 (fun _ _ h => h) ?_ le_rfl⟩
    rintro c c'' - ⟨hhp0, -, -, hH, hF⟩ - ⟨-, -, hP⟩
    obtain ⟨e1, e2, e3, e4, e5, -, e7⟩ := serPreOffCode_exec (extra + stk) c
    obtain ⟨ws, ⟨rfl, hlenR⟩, hwsL, hW1, hBelow, -, hHp, -, hKeep⟩ := hP
    dsimp only at hwsL
    have hFp := hKeep regFp serKeepN_regFp'
    have hOutR := hKeep regOut serKeepN_regOut'
    have hSt := hKeep regSt serKeepN_regSt'
    have hwf : wordsFor w (S0.bits v).length = (packBits w (S0.bits v)).length :=
      (packBits_length hw (S0.bits v)).symm
    have hmW : c''.data.mem =
        writeWords c''.data.mem ((execs (serPreOffCode (extra + stk)) c).data.regs regC)
          (packBits w (S0.bits v)) :=
      Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.mem_eq_writeWords_self hW1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [haltOut]
      rw [hlenR, hOutR, e1, ← e2, hmW, unpackWords_writeWords_packBits hw]
      exact hOut v hvP
    · rw [hOutR, e1, hlenR, hwf]
      exact fits_mono hF (by omega)
    · rw [hHp, e3]
    · rw [hFp, e4]
    · rw [hSt, e5]
    · intro a ha
      rw [hBelow a (by rw [e2]; omega), e7]
    · rw [hlenR, hwf]; omega
  refine ⟨3 + tS, tS, g, by omega, ?_⟩
  rw [natSerSufS_length, show 13 + S0.len = 3 + (5 + S0.len + 5) by omega]
  exact block_mono hg (fun c _ ⟨v, hvP, hSH⟩ => ⟨(c.data.regs regHp, ⟨v, hvP⟩), rfl, hSH⟩)
    (fun c _ _ _ _ hp v hvP hSH => hp (c.data.regs regHp, ⟨v, hvP⟩) ⟨rfl, hSH⟩) le_rfl

/-- **Value-guarded generic stack-buffered phase assembly (`natDesSerOK_haltVS`)**:
combines a `Phase.DesOK` prefix with `natSerHaltS_spec` into `CompileCodec2.DesSerOKV`. -/
theorem natDesSerOK_haltVS {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (pc : PhaseCode) (body : RAMProgram numRegs) (lB tB : ℕ)
    (lD extra stk HB Hm tD tS : ℕ) {Qt St : Ty S₀} (des : RAMProgram numRegs)
    (S0 : NSerS w enc regLen stk St []) (glueS glueL : List (RAMInstr numRegs)) (hb : ℕ)
    (hlD : des.length = lD) (hlB : body.length = lB)
    (hpre : pc.pre = des ++ glueS)
    (hsuf : pc.suf = glueL ++ natSerSufS extra S0 (lD + glueS.length + lB + glueL.length))
    (hptr : pc.ptr = regOut) (hlen : pc.len = regLen)
    (htP : tD + glueS.length ≤ pc.tPre) (htS_suf : glueL.length + (3 + 2 * tS) ≤ pc.tSuf)
    (InD : List Bool → Qt.denote → Prop)
    (hDes : DesOK (spec := wireSpec I) w M enc (phaseProg pc body) 0 lD HB tD Qt InD)
    (Pser : St.denote → Prop) (Out : List Bool → St.denote → Prop)
    (htS : ∀ u, Pser u → extra + stk + (5 + S0.time u + 5) ≤ tS)
    (hOut : ∀ u, Pser u → Out (S0.bits u) u)
    (snap : RAMSnapshot numRegs) (bs : List Bool) (c0 : RAMCfg numRegs)
    (hload : ramLoad w snap bs = some c0) (q : Qt.denote) (hq : InD bs q)
    (hDpre : DesPre w HB tD bs c0)
    {Γ : List (Ty S₀)} (ρ : Env Γ) {t : Ty S₀} {β : Type} (m : t.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop) (G : t.denote → Prop)
    (hmid : ∀ cD, DesPost w enc HB tD Qt q c0 cD →
      SafeAll w glueS cD ∧ FramePre w enc ρ pc.offs hb pc.dst pc.room tB (execs glueS cD) ∧
      ∀ v c', FrameDiscipline w enc t hb pc.dst pc.room tB (execs glueS cD) v c' → G v →
        SafeAll w glueL c' ∧ ∃ u, Pser u ∧ NatSerHaltPreS w enc extra HB Hm tS St u (execs glueL c') ∧
          ∀ c'', Out (haltOut w regOut regLen c'') u →
            c''.data.regs regHp = (execs glueL c').data.regs regHp →
            c''.data.regs regFp = (execs glueL c').data.regs regFp →
            c''.data.regs regSt = (execs glueL c').data.regs regSt →
            (∀ a, a < (execs glueL c').data.regs regHp →
              c''.data.mem a = (execs glueL c').data.mem a) →
            Rel (haltOut w regOut regLen c'', haltSnap w regOut regLen c'') (m v)) :
    DesSerOKV I w M enc pc (phaseProg pc body) lB tB snap bs t ρ m Rel G := by
  set P := phaseProg pc body with hPdef
  set oS := lD + glueS.length + lB + glueL.length with hoS
  have h0 : BlockAt P 0 (des ++ (glueS ++ (body ++ (glueL ++
      (natSerSufS extra S0 oS ++ [.halt pc.ptr pc.len]))))) := by
    rw [hPdef]; simp only [phaseProg, hpre, hsuf, hoS, List.append_assoc]; exact blockAt_whole _
  have h1 := blockAt_cons_right h0 (o' := lD) (by simp [hlD])
  have h2 := blockAt_cons_right h1 (o' := lD + glueS.length) (by simp)
  have h3 := blockAt_cons_right h2 (o' := lD + glueS.length + lB) (by simp [hlB])
  have h4 := blockAt_cons_right h3 (o' := oS) (by simp [hoS])
  have hgS : BlockAt P lD glueS := h1.left
  have hgL : BlockAt P (lD + glueS.length + lB) glueL := h3.left
  have hpl : pc.pre.length = lD + glueS.length := by simp [hpre, hlD]
  have hsl : pc.suf.length = glueL.length + (natSerSufS extra S0 oS).length := by simp [hsuf, hoS]
  obtain ⟨gD, hD⟩ := hDes bs q hq
  have hG := straight_spec (spec := wireSpec I) w M P glueS lD hgS
  have hD' : BlockSpec (spec := wireSpec I) w M P 0 lD (fun c => c = c0)
      (DesPost w enc HB tD Qt q) tD (fun c => pure (some (gD c))) :=
    block_mono hD (fun c _ h => by subst h; exact hDpre) (fun _ _ _ _ _ h => h) le_rfl
  have hPre := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq (o := 0) hD'
    (by simpa using hG) (by
      rintro c - rfl - hpost
      exact (hmid _ hpost).1)
  have hpc0 : c0.pc = 0 := ramLoad_pc hload
  obtain ⟨-, hPpost, -⟩ := det_post hPre hpc0 rfl
  obtain ⟨-, hFP, hFD⟩ := hmid _ hPpost
  set c1 := execs glueS (gD c0) with hc1
  have hL := straight_spec (spec := wireSpec I) w M P glueL _ hgL
  obtain ⟨tSH', hw', gH, hSH_le, hH⟩ :=
    natSerHaltS_spec (spec := wireSpec I) hw M enc P oS extra stk HB Hm tS S0 Pser Out htS hOut
      h4.left
  let FD : t.denote → RAMCfg numRegs → Prop := fun v c' =>
    FrameDiscipline w enc t hb pc.dst pc.room tB c1 v c' ∧ G v
  have hSfx := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq
    (block_mono hL (Pre' := fun c => ∃ v, FD v c)
      (fun c _ h => (hFD h.choose c h.choose_spec.1 h.choose_spec.2).1)
      (fun _ _ _ _ _ h => h) le_rfl) hH (by
      rintro c - ⟨v, hv, hg⟩ - -
      obtain ⟨u, hPu, hu, -⟩ := (hFD v c hv hg).2
      exact ⟨u, hPu, hu⟩)
  refine ⟨c0, tD + glueS.length, glueL.length + tSH', hw', fun c => execs glueS (gD c),
    fun c => gH (execs glueL c), hb, fun c => ∃ v, FD v c, hload, htP, by omega, ?_, hFP, ?_, ?_⟩
  · rw [hpl]
    exact block_mono hPre (fun c _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl
  · rw [hpl, hsl]
    exact block_mono hSfx (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl
  · intro tm htm v c' hpc hv hg
    rw [hpl] at hpc
    have hv' : FrameDiscipline w enc t hb pc.dst pc.room tB c1 v c' :=
      frameDiscipline_mono hv htm
    obtain ⟨-, u, hPu, hSH, hR⟩ := hFD v c' hv' hg
    obtain ⟨-, -, hHpost⟩ := (det_post hSfx (c := c') hpc ⟨v, hv', hg⟩).2
    obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hHpost u hPu hSH
    refine ⟨⟨v, hv', hg⟩, ?_, ?_, ?_⟩
    · rw [hptr, hlen]; exact o2
    · rw [hlen]; exact o7
    · rw [hptr, hlen]; exact hR _ o1 o3 o4 o5 o6

/-! ### 4.2 Phase Glue, `compPreSumSer`, and `RedCode` / `RedCode2` Bundles -/

/-- Build `(mem[fp + qSlot], mem[mem[fp + dst]])` at `[hp, hp + 2)` (`extra = 2`), set
`regSt := mem[mem[fp + dst] + 1]` and `regX := hp`, leaving `regHp` unchanged (`14` simple
instructions). -/
@[expose] def pairQLoadCode (dst qSlot : ℕ) : List (RAMInstr numRegs) :=
  [.const rD qSlot, .bin .add rD regFp rD, .load rI rD,
   .const rD dst, .bin .add rD regFp rD, .load regC rD,
   .load rN regC,
   .const regT 1, .bin .add regC regC regT, .load regSt regC,
   .store regHp rI,
   .bin .add rD regHp regT, .store rD rN,
   .copy regX regHp]

@[simp] theorem pairQLoadCode_length (dst qSlot : ℕ) : (pairQLoadCode dst qSlot).length = 14 := rfl

theorem qfree_pairQLoadCode (dst qSlot : ℕ) : QFree (pairQLoadCode dst qSlot) := qfree_lit rfl

theorem sp_pairQLoadCode {N dst qSlot : ℕ} (h15 : 15 ≤ N) (hdst : dst ≤ N) (hq : qSlot ≤ N) :
    SmallP N (pairQLoadCode dst qSlot) := by
  simp only [pairQLoadCode, SmallP, SmallF, true_and, and_true]; omega

theorem pairQLoadCode_exec (dst qSlot : ℕ) (c : RAMCfg numRegs) :
    let fp := c.data.regs regFp
    let hp := c.data.regs regHp
    let p := c.data.mem (fp + dst)
    (execs (pairQLoadCode dst qSlot) c).data.regs regX = hp ∧
    (execs (pairQLoadCode dst qSlot) c).data.regs regSt = c.data.mem (p + 1) ∧
    (execs (pairQLoadCode dst qSlot) c).data.regs regHp = hp ∧
    (execs (pairQLoadCode dst qSlot) c).data.regs regFp = fp ∧
    (execs (pairQLoadCode dst qSlot) c).data.mem =
      Function.update (Function.update c.data.mem hp (c.data.mem (fp + qSlot))) (hp + 1)
        (c.data.mem p) := by
  simp +decide [pairQLoadCode, exec, RAMData.set, Function.update, RAMBinOp.eval,
    regFp, regHp, regX, regC, regT, regSt, rI, rN, rD]

theorem pairQLoadCode_safe (w dst qSlot : ℕ) (c : RAMCfg numRegs)
    (hfpQ : Fits w (c.data.regs regFp + qSlot))
    (hfpD : Fits w (c.data.regs regFp + dst))
    (hdst : Fits w dst) (hq : Fits w qSlot)
    (hp1 : Fits w (c.data.mem (c.data.regs regFp + dst) + 1))
    (hhp1 : Fits w (c.data.regs regHp + 1)) :
    SafeAll w (pairQLoadCode dst qSlot) c := by
  have h1 : Fits w 1 := fits_mono hhp1 (by omega)
  simp +decide [pairQLoadCode, SafeAll, Safe, exec, RAMData.set, Function.update,
    RAMBinOp.eval, regFp, regHp, regX, regC, regT, regSt, rI, rN, rD]
  exact ⟨hq, hfpQ, hdst, hfpD, h1, hp1, hhp1⟩

/-- Four updates at `hp`, `hp + 1`, `hp + 2`, `hp + 3`. -/
private theorem upd4_apply (m : ℕ → ℕ) (a b c d hp : ℕ) :
    let m' := Function.update
      (Function.update (Function.update (Function.update m hp a) (hp + 1) b) (hp + 2) c) (hp + 3) d
    m' hp = a ∧ m' (hp + 1) = b ∧ m' (hp + 2) = c ∧ m' (hp + 3) = d ∧
    ∀ z, z < hp → m' z = m z := by
  refine ⟨?_, ?_, ?_, ?_, fun z hz => ?_⟩
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_self]
  · rw [Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

/-- Branch-free `handlePre` glue (`20` simple instructions, `extra = 4`, zero `shift1Code` and
zero `regHp` advance!): from `xq = mem[fp + 1]` and `p = mem[fp + dst]` (`tag = mem[p]`,
`q = mem[p + 1]`, `pay = mem[q]`, `regSt := mem[q + 1]`), writes `[xq, pay, tag, hp]` at
`[hp, hp + 4)` and sets `regX := hp + 2`. -/
@[expose] def preQLoadCode (dst : ℕ) : List (RAMInstr numRegs) :=
  [.const regT 1,
   .bin .add rD regFp regT, .load rI rD,
   .const rD dst, .bin .add rD regFp rD, .load regC rD,
   .load rSB regC,
   .bin .add regC regC regT, .load regC regC,
   .load rN regC,
   .bin .add regC regC regT, .load regSt regC,
   .store regHp rI,
   .bin .add rD regHp regT, .store rD rN,
   .bin .add rD rD regT, .store rD rSB,
   .copy regX rD,
   .bin .add rD rD regT, .store rD regHp]

@[simp] theorem preQLoadCode_length (dst : ℕ) : (preQLoadCode dst).length = 20 := rfl

theorem qfree_preQLoadCode (dst : ℕ) : QFree (preQLoadCode dst) := qfree_lit rfl

theorem sp_preQLoadCode {N dst : ℕ} (h15 : 15 ≤ N) (hdst : dst ≤ N) :
    SmallP N (preQLoadCode dst) := by
  simp only [preQLoadCode, SmallP, SmallF, true_and, and_true]; omega

theorem preQLoadCode_exec (dst : ℕ) (c : RAMCfg numRegs) :
    let fp := c.data.regs regFp
    let hp := c.data.regs regHp
    let p := c.data.mem (fp + dst)
    let q := c.data.mem (p + 1)
    (execs (preQLoadCode dst) c).data.regs regX = hp + 2 ∧
    (execs (preQLoadCode dst) c).data.regs regSt = c.data.mem (q + 1) ∧
    (execs (preQLoadCode dst) c).data.regs regHp = hp ∧
    (execs (preQLoadCode dst) c).data.regs regFp = fp ∧
    (execs (preQLoadCode dst) c).data.mem =
      Function.update
        (Function.update
          (Function.update (Function.update c.data.mem hp (c.data.mem (fp + 1))) (hp + 1)
            (c.data.mem q))
          (hp + 2) (c.data.mem p))
        (hp + 3) hp := by
  simp +decide [preQLoadCode, exec, RAMData.set, Function.update, RAMBinOp.eval,
    regFp, regHp, regX, regC, regT, regSt, rI, rN, rSB, rD]

theorem preQLoadCode_safe (w dst : ℕ) (c : RAMCfg numRegs)
    (hdst : Fits w dst)
    (hfp1 : Fits w (c.data.regs regFp + 1))
    (hfpD : Fits w (c.data.regs regFp + dst))
    (hp1 : Fits w (c.data.mem (c.data.regs regFp + dst) + 1))
    (hq1 : Fits w (c.data.mem (c.data.mem (c.data.regs regFp + dst) + 1) + 1))
    (hhp3 : Fits w (c.data.regs regHp + 3)) :
    SafeAll w (preQLoadCode dst) c := by
  have h1 : Fits w 1 := fits_mono hhp3 (by omega)
  have hhp1 : Fits w (c.data.regs regHp + 1) := fits_mono hhp3 (by omega)
  have hhp2 : Fits w (c.data.regs regHp + 2) := fits_mono hhp3 (by omega)
  have hhp2' : Fits w (c.data.regs regHp + 1 + 1) := by simpa [Nat.add_assoc] using hhp2
  have hhp3' : Fits w (c.data.regs regHp + 1 + 1 + 1) := by simpa [Nat.add_assoc] using hhp3
  simp +decide [preQLoadCode, SafeAll, Safe, exec, RAMData.set, Function.update,
    RAMBinOp.eval, regFp, regHp, regX, regC, regT, regSt, rI, rN, rSB, rD]
  exact ⟨h1, hfp1, hdst, hfpD, hp1, hq1, hhp1, hhp2', hhp3'⟩

/-- Stack-buffered serializer on `.prod Q prefixCtxT` emitting `BitCodec.encode ctx` (`stk = 3`). -/
@[expose] def sndPrefixCtxSer (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (π : List Bool) :
    NSerS w (aEnc ℓ Pt) regLen 3
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).Q (prefixCtxT (ℓ := ℓ) (Pt := Pt))) π :=
  (nsersSub
    (SubNav.root (.prod (e2eTargetGameCodecSat S ℓ Pt w).Q (prefixCtxT (ℓ := ℓ) (Pt := Pt))) π
      (fun _ => True)).snd
    (nsersRaiseStk (Nat.zero_le 3)
      (NSerS.ofNSerI (prefixCtxSerA (ℓ := ℓ) (Pt := Pt) w (π ++ [true]))))).toNSerS

/-- Stack-buffered serializer (`stk = 3`) for `handlePre` on
`.sum (.prod Q R) (.prod Q prefixCtxT)` emitting `false :: respBits` on `.inl` and
`true :: BitCodec.encode ctx` on `.inr` (**zero `shift1Code`**!). -/
@[expose] def compPreSumSer (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] :
    NSerS w (aEnc ℓ Pt) regLen 3
      (.sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).Q (e2eTargetGameCodecSat S ℓ Pt w).R)
            (.prod (e2eTargetGameCodecSat S ℓ Pt w).Q (prefixCtxT (ℓ := ℓ) (Pt := Pt)))) [] :=
  nsersBranch regLen_ge13
    (nsersPrefixed regLen_ge13 [false] (bhRespPairSer S ℓ w Pt [true]))
    (nsersPrefixed regLen_ge13 [true] (sndPrefixCtxSer S ℓ w Pt [true]))

theorem sp_compPreSumSer (S : Setup) (ℓ w : ℕ) {N : ℕ} (Pt : Type) [BitCodec Pt]
    (h3 : 3 ≤ N) (o : ℕ) (ho : o + (compPreSumSer S ℓ w Pt).len ≤ N) :
    SmallP N ((compPreSumSer S ℓ w Pt).code o) := by
  unfold compPreSumSer at ho ⊢
  refine sp_nsersBranch regLen_ge13 _ _ (fun _ hoL => ?_) (fun _ hoR => ?_) o ho
  · simp only [nsersPrefixed] at hoL
    simp only [nsersPrefixed, smallP_append]
    exact ⟨sp_wrConstSeq regLen [false] _ (by omega),
      sp_bhRespPairSer S ℓ w Pt [true] h3 _ (by omega)⟩
  · simp only [nsersPrefixed] at hoR
    simp only [nsersPrefixed, smallP_append]
    refine ⟨sp_wrConstSeq regLen [true] _ (by omega), ?_⟩
    dsimp only [sndPrefixCtxSer, NSerSP.toNSerS, nsersSub, nsersRaiseStk, NSerS.ofNSerI,
      SubNav.root, SubNav.snd] at hoR ⊢
    exact sp_prefixCtxSerA ([true] ++ [true]) _ (by omega)

/-- Native **init** phase code for `kindRed` and `prefixRed` (`Unit → Unit`, `dst := 3`). -/
@[expose] def compInitPC (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw : 0 < w)
    (FB HB room xMax lB tD tS : ℕ) (dst : ℕ := 3) : PhaseCode :=
  natInitPC hw FB HB room xMax lB tD tS (unitLayA (ℓ := ℓ) (Pt := Pt)) trivial
    (unitSerA (ℓ := ℓ) (Pt := Pt) w []) dst

/-- Native **handle / handlePost** phase code for `BhG S ℓ` (`dst := 3`, `offs := [0, 1]`),
clamping `.inr (i, sq)` via `1 <<< (w - 2)` and serializing `(qenc t, r)` via `bhRespPairSer`. -/
@[expose] def compHandlePC (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w)
    (FB room xMax lB tD tS : ℕ) (dst : ℕ := 3) : PhaseCode where
  pre := bhQueryDesCode S ℓ w Pt hw4 0 ++ stStoreCode FB
  suf := pairQLoadCode dst 1 ++
    natSerSufS 2 (bhRespPairSer S ℓ w Pt []) (bhQueryDesLen + 5 + lB + 14)
  ptr := regOut
  len := regLen
  offs := [0, 1]
  dst := dst
  room := room
  tPre := tD + 5
  tSuf := 14 + (3 + 2 * tS)
  xMax := xMax

/-- Native 1-stage **finish** phase code (`Bool → Bool`, `dst := 3`). -/
@[expose] def compFinishPC (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw : 0 < w)
    (FB room xMax lB tD tS : ℕ) (dst : ℕ := 3) : PhaseCode :=
  natFinishPC hw FB room xMax lB tD tS (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial
    (boolSerA (ℓ := ℓ) (Pt := Pt) w []) dst

/-- Native 2-stage **handlePre** phase code (`dst := 3`, `offs := [0, 1]`, **zero `shift1Code`**!). -/
@[expose] def compPrePC (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w)
    (FB room xMax lB tD tS : ℕ) (dst : ℕ := 3) : PhaseCode where
  pre := bhQueryDesCode S ℓ w Pt hw4 0 ++ stStoreCode FB
  suf := preQLoadCode dst ++
    natSerSufS 4 (compPreSumSer S ℓ w Pt) (bhQueryDesLen + 5 + lB + 20)
  ptr := regOut
  len := regLen
  offs := [0, 1]
  dst := dst
  room := room
  tPre := tD + 5
  tSuf := 20 + (3 + 2 * tS)
  xMax := xMax

/-- Native 2-stage **chDone** phase code (`Bool → PrefixCtx`, `dst := 3`). -/
@[expose] def compCdPC (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw : 0 < w)
    (FB room xMax lB tD tS : ℕ) (dst : ℕ := 3) : PhaseCode :=
  natCdPC hw FB room xMax lB tD tS (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial
    (prefixCtxSerA (ℓ := ℓ) (Pt := Pt) w []) dst

/-- Native 2-stage **resume** phase code (`Bool → R`, `dst := 3`, `offs := [0, 1, 2]`, standard
`InvPN`, using `bhRespDirectSer`). -/
@[expose] def compResDirectPC (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw : 0 < w)
    (FB room xMax lB tD tS : ℕ) (dst : ℕ := 3) : PhaseCode where
  pre := ndesPhaseCode w (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial 0 ++ resGlue FB
  suf := pairLoadCode dst ++
    natSerSufS 0 (bhRespDirectSer ℓ w Pt [])
      (natDesLen (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial + 11 + lB + 7)
  ptr := regOut
  len := regLen
  offs := [0, 1, 2]
  dst := dst
  room := room
  tPre := tD + 11
  tSuf := 7 + (3 + 2 * tS)
  xMax := xMax

/-- Native 2-stage **finish** phase code (`Bool × Bool → Bool`, `dst := 3`). -/
@[expose] def compFin2PC (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw : 0 < w)
    (FB room xMax lB tD tS : ℕ) (dst : ℕ := 3) : PhaseCode :=
  natFin2PC hw FB room xMax lB tD tS (boolPairLayA (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial⟩
    (boolSerA (ℓ := ℓ) (Pt := Pt) w []) dst

/-- `handlePre` glue variant saving `xq = mem[fp + 1]` into `mem[fp + 2]` (`23` simple
instructions), so `compResPairPC` can recover `qenc t` in Stage 2 unconditionally for ALL `t, r`! -/
@[expose] def preQLoadSaveCode (dst : ℕ) : List (RAMInstr numRegs) :=
  [.const regT 1, .bin .add rD regFp regT, .load rI rD,
   .bin .add rD rD regT, .store rD rI] ++ preQLoadCode dst

@[simp] theorem preQLoadSaveCode_length (dst : ℕ) : (preQLoadSaveCode dst).length = 25 := rfl

theorem qfree_preQLoadSaveCode (dst : ℕ) : QFree (preQLoadSaveCode dst) := qfree_lit rfl

theorem sp_preQLoadSaveCode {N dst : ℕ} (h15 : 15 ≤ N) (hdst : dst ≤ N) :
    SmallP N (preQLoadSaveCode dst) := by
  simp only [preQLoadSaveCode, smallP_append, SmallP, SmallF, true_and, and_true]
  exact ⟨by omega, sp_preQLoadCode h15 hdst⟩

/-- `resume` prefix glue variant copying the saved query pointer `mem[FB + 2]` into `mem[FB + 3]`
before running `resGlue FB` (`18` simple instructions, `dst := 4`). -/
@[expose] def resQGlue (FB : ℕ) : List (RAMInstr numRegs) :=
  [.const regFp FB, .const regLen 2, .bin .add rD regFp regLen, .load rI rD] ++
    resGlue FB ++
    [.const regLen 3, .bin .add rD regFp regLen, .store rD rI]

@[simp] theorem resQGlue_length (FB : ℕ) : (resQGlue FB).length = 18 := rfl

theorem qfree_resQGlue (FB : ℕ) : QFree (resQGlue FB) := qfree_lit rfl

/-- Native 2-stage **handlePre** phase code saving `qenc t` at `FB + 2` (`dst := 3`). -/
@[expose] def compPreSaveQPC (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w)
    (FB room xMax lB tD tS : ℕ) (dst : ℕ := 3) : PhaseCode where
  pre := bhQueryDesCode S ℓ w Pt hw4 0 ++ stStoreCode FB
  suf := preQLoadSaveCode dst ++
    natSerSufS 4 (compPreSumSer S ℓ w Pt) (bhQueryDesLen + 5 + lB + 25)
  ptr := regOut
  len := regLen
  offs := [0, 1]
  dst := dst
  room := room
  tPre := tD + 5
  tSuf := 25 + (3 + 2 * tS)
  xMax := xMax

/-- Native 2-stage **resume** phase code (`dst := 4`, `offs := [0, 1, 2]`) serializing `(qenc t, r)`
via `bhRespPairSer` unconditionally for ALL `t, r` using `qenc t` saved at `FB + 2`. -/
@[expose] def compResPairPC (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw : 0 < w)
    (FB room xMax lB tD tS : ℕ) (dst : ℕ := 4) : PhaseCode where
  pre := ndesPhaseCode w (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial 0 ++ resQGlue FB
  suf := pairQLoadCode dst 3 ++
    natSerSufS 2 (bhRespPairSer S ℓ w Pt [])
      (natDesLen (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial + 18 + lB + 14)
  ptr := regOut
  len := regLen
  offs := [0, 1, 2]
  dst := dst
  room := room
  tPre := tD + 18
  tSuf := 14 + (3 + 2 * tS)
  xMax := xMax

/-- **Complete 1-stage `RedCode` bundle (`compNatRC`, `dst = 3`)** for `kindRed` over
`e2eTargetGameCodecSat S ℓ Pt w`. -/
@[expose] def compNatRC {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (hw4 : 4 ≤ w) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool .bool)
    (FB HB xI xS xF tDI tSI tDS tSS tDF tSF : ℕ) (dst : ℕ := 3) : RedCode where
  init := compInitPC ℓ w Pt (by omega) FB HB (compReq E EC R.init) xI (compLen E EC R.init) tDI
    tSI dst
  step := compHandlePC S ℓ w Pt hw4 FB (compReq E EC R.handle) xS (compLen E EC R.handle) tDS tSS
    dst
  fin := compFinishPC ℓ w Pt (by omega) FB (compReq E EC R.finish) xF (compLen E EC R.finish) tDF
    tSF dst

/-- **Complete 2-stage `RedCode2` bundle (`compNatRC2`, `dst = 3`, zero `shift1Code`)** for
`prefixRed` over `e2eTargetGameCodecSat S ℓ Pt w` (with standard `InvPN`). -/
@[expose] def compNatRC2 {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (hw4 : 4 ≤ w) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (FB HB xI xP xC xR xO xF tDI tSI tDP tSP tDC tSC tDR tSR tDO tSO tDF tSF : ℕ)
    (dst : ℕ := 3) : RedCode2 where
  init := compInitPC ℓ w Pt (by omega) FB HB (compReq E EC R.init) xI (compLen E EC R.init) tDI
    tSI dst
  pre := compPrePC S ℓ w Pt hw4 FB (compReq E EC R.handlePre) xP (compLen E EC R.handlePre) tDP
    tSP dst
  cd := compCdPC ℓ w Pt (by omega) FB (compReq E EC R.chDone) xC (compLen E EC R.chDone) tDC tSC
    dst
  res := compResDirectPC ℓ w Pt (by omega) FB (compReq E EC R.resume) xR (compLen E EC R.resume)
    tDR tSR dst
  post := compHandlePC S ℓ w Pt hw4 FB (compReq E EC R.handlePost) xO (compLen E EC R.handlePost)
    tDO tSO dst
  fin := compFin2PC ℓ w Pt (by omega) FB (compReq E EC R.finish) xF (compLen E EC R.finish) tDF
    tSF dst

/-- **Query-saving 2-stage `RedCode2` bundle (`compNatRC2SaveQ`, zero `shift1Code`)** saving
`qenc t` at `FB + 2` across the Stage 1 → Stage 2 pause so `compResPairPC` (`dst = 4`) dispatches on
`qenc t` unconditionally for ALL `t, r`. -/
@[expose] def compNatRC2SaveQ {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (hw4 : 4 ≤ w) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (FB HB xI xP xC xR xO xF tDI tSI tDP tSP tDC tSC tDR tSR tDO tSO tDF tSF : ℕ) : RedCode2 where
  init := compInitPC ℓ w Pt (by omega) FB HB (compReq E EC R.init) xI (compLen E EC R.init) tDI tSI
  pre := compPreSaveQPC S ℓ w Pt hw4 FB (compReq E EC R.handlePre) xP (compLen E EC R.handlePre)
    tDP tSP
  cd := compCdPC ℓ w Pt (by omega) FB (compReq E EC R.chDone) xC (compLen E EC R.chDone) tDC tSC
  res := compResPairPC S ℓ w Pt (by omega) FB (compReq E EC R.resume) xR (compLen E EC R.resume)
    tDR tSR
  post := compHandlePC S ℓ w Pt hw4 FB (compReq E EC R.handlePost) xO (compLen E EC R.handlePost)
    tDO tSO
  fin := compFin2PC ℓ w Pt (by omega) FB (compReq E EC R.finish) xF (compLen E EC R.finish) tDF tSF

/-! ### 4.3 Linear Step Budgets & `DesSerOK` / `DesSerOKG` Theorems -/

/-- Direct-serializer compatibility predicate (`CompatDirectResp`): holds whenever `bhRespDirectSer`
emits `BitCodec.encode (rdec t r)` (in particular for ALL `startDR` responses `.inl (.inr pv)`, ALL
`KeyInd` responses `.inl (.inl kr)`, and `none` SM fallbacks!). -/
@[expose] def CompatDirectResp (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ)
    (t : (BhG S ℓ).Domain) (r : (e2eTargetGameCodecSat S ℓ Pt w).R.denote) : Prop :=
  (bhRespDirectSer ℓ w Pt []).bits r =
    @BitCodec.encode ((BhG S ℓ).Range t) (_root_.MainSecurity.OracleRangeCodec.codec t)
      ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r)

/-- Linear `tS` bound (`2 + 3 + (5 + time + 5) ≤ 64 * n + 4820`) for `compHandlePC`. -/
theorem bhRespPairSer_tS_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (t : (BhG S ℓ).Domain) (r : (e2eTargetGameCodecSat S ℓ Pt w).R.denote) {n : ℕ}
    (hn : (@BitCodec.encode ((BhG S ℓ).Range t) (_root_.MainSecurity.OracleRangeCodec.codec t)
      ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r)).length ≤ n) :
    2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r) + 5) ≤ 64 * n + 4820 := by
  have ht := bhRespPairSer_time_le S ℓ w Pt (π := []) (by simp) t r
  omega

/-- Linear `tS` bound (`4 + 3 + (5 + time + 5) ≤ 64 * n + 4840`) for `compPrePC` on `.inl` exits. -/
theorem compPreSumSer_inl_tS_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (t : (BhG S ℓ).Domain) (r : (e2eTargetGameCodecSat S ℓ Pt w).R.denote) {n : ℕ}
    (hn : (@BitCodec.encode ((BhG S ℓ).Range t) (_root_.MainSecurity.OracleRangeCodec.codec t)
      ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r)).length ≤ n) :
    4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time
      (.inl ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r)) + 5) ≤ 64 * n + 4840 := by
  have ht := bhRespPairSer_time_le S ℓ w Pt (π := [true]) (by simp) t r
  have hn0 : (navCode ([] : List Bool)).length = 1 := rfl
  generalize (e2eTargetGameCodecSat S ℓ Pt w).qenc t = qt at ht ⊢
  dsimp only [compPreSumSer, nsersBranch, nsersPrefixed, List.length_singleton]
  rw [hn0]; omega

/-- Constant `tS` bound (`≤ 37250`) for `compPrePC` on `.inr` (`PrefixCtx`) exits. -/
theorem compPreSumSer_inr_tS_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (q : (e2eTargetGameCodecSat S ℓ Pt w).Q.denote) (ctx : PrefixCtx) :
    4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time (.inr (q, ctx)) + 5) ≤ 37250 := by
  have ht := prefixCtxSerA_time_le (ℓ := ℓ) (Pt := Pt) w ([true] ++ [true]) ctx (by simp)
  have hn0 : (navCode ([] : List Bool)).length = 1 := rfl
  dsimp only [compPreSumSer, sndPrefixCtxSer, NSerSP.toNSerS, nsersBranch, nsersPrefixed,
    nsersSub, nsersRaiseStk, NSerS.ofNSerI, SubNav.root, SubNav.snd, List.length_singleton]
  rw [hn0]; omega

/-- **4. Master 2-stage `compPrePC` `DesSerOKV` (`compPre_desSerOKV`, zero `shift1Code`!)**:
on `.inl (v, s')` emits `false :: resp` with `resp = BitCodec.encode (rdec t v) ∧ resp ≠ [] ∧
(bhGame S ℓ).decR t resp = rdec t v`, and on `.inr (ctx, pv, s')` emits `true :: chBits` with
`chBits = BitCodec.encode ctx ∧ chBits ≠ [] ∧ cCh.decodeOut chBits = ctx`, with **zero `regHp`
growth** (`tD + tB ≤ Δ`, no `+ 2`!). -/
theorem compPre_desSerOKV {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw4 : 4 ≤ w) (M : RAMMacros)
    (FB HB dst room Δ Q xMax lB tB tD tS : ℕ) {σ π : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (t : (BhG S ℓ).Domain)
    (decCh : List Bool → PrefixCtx)
    (PserL : (e2eTargetGameCodecSat S ℓ Pt w).R.denote → Prop)
    (G : (Ty.sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ)
                 (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod π σ))).denote → Prop)
    (hPGL : ∀ r s', G (.inl (r, s')) → PserL r)
    (hW : NatWidthOK w HB Δ Q tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (htSL : ∀ r, PserL r →
      4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time
        (.inl ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r)) + 5) ≤ tS)
    (htSR : 37250 ≤ tS)
    (hOutR : ∀ ctx, decCh (BitCodec.encode ctx) = ctx)
    (k k₁ k₂ : ℕ) (hk₁ : k₁ < k) (hk₂ : k₂ < k) (hkQ : k ≤ Q)
    (snap : RAMSnapshot numRegs) (s : σ.denote) (hinv : InvN w (aEnc ℓ Pt) HB Δ Q σ k snap s)
    (hin : InOK w HB ((bhGame S ℓ).encQ t))
    (htD : bhQueryTD w ((bhGame S ℓ).encQ t).length ≤ tD) :
    DesSerOKV I w M (aEnc ℓ Pt)
      (compPrePC S ℓ w Pt hw4 FB room xMax lB tD tS dst)
      (phaseProg (compPrePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body) lB tB
      snap ((bhGame S ℓ).encQ t)
      (.sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ)
            (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod π σ)))
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil) :
        Env [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]) id
      (fun (p : List Bool × RAMSnapshot numRegs)
           (o : ((e2eTargetGameCodecSat S ℓ Pt w).R.denote × σ.denote) ⊕
                (PrefixCtx × π.denote × σ.denote)) =>
        match o with
        | .inl (v, s') =>
            ∃ resp, p.1 = false :: resp ∧
              resp = @BitCodec.encode ((BhG S ℓ).Range t)
                (_root_.MainSecurity.OracleRangeCodec.codec t)
                ((e2eTargetGameCodecSat S ℓ Pt w).rdec t v) ∧
              resp ≠ [] ∧
              (bhGame S ℓ).decR t resp = (e2eTargetGameCodecSat S ℓ Pt w).rdec t v ∧
              InvN w (aEnc ℓ Pt) HB Δ Q σ k₁ p.2 s'
        | .inr (c, pv, s') =>
            ∃ chBits, p.1 = true :: chBits ∧ chBits = BitCodec.encode c ∧ chBits ≠ [] ∧
              decCh chBits = c ∧ InvN w (aEnc ℓ Pt) HB Δ Q (.prod π σ) k₂ p.2 (pv, s')) G := by
  have hw0 : 0 < w := by omega
  set pc := compPrePC S ℓ w Pt hw4 FB room xMax lB tD tS dst with hpcDef
  set P := phaseProg pc body with hPdef
  set bs := (bhGame S ℓ).encQ t with hbsDef
  obtain ⟨-, hWH⟩ := hW
  obtain ⟨hdst, hHB0, hFB⟩ := hL
  obtain ⟨hinv1, hinv2, hinv3⟩ := hinv
  set Hm := Hmax HB Δ Q with hHm
  have hk1a : (Q - k + 1) * Δ + Δ ≤ (Q - k₁ + 1) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hk1b : (Q - k₁ + 1) * Δ ≤ (Q + 2) * Δ := Nat.mul_le_mul_right _ (by omega)
  have hk2a : (Q - k + 1) * Δ + Δ ≤ (Q - k₂ + 1) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hk2b : (Q - k₂ + 1) * Δ ≤ (Q + 2) * Δ := Nat.mul_le_mul_right _ (by omega)
  have hHm' : Hm = HB + (Q + 2) * Δ := rfl
  have hFm : Fits w Hm := fits_mono hWH (by omega)
  have hload := ramLoad_eq w HB snap bs hin (fits_mono hFm (by omega))
  have hhp0 : (loadCfg w snap bs).data.regs regHp = snap.data.regs regHp := rfl
  have hst0 : (loadCfg w snap bs).data.regs regSt = snap.data.regs regSt := rfl
  have hDpre : DesPre w HB tD bs (loadCfg w snap bs) := by
    refine ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, by omega, ?_⟩
    rw [hhp0]; exact fits_mono hWH (by omega)
  have h0 : BlockAt P 0 (bhQueryDesCode S ℓ w Pt hw4 0 ++
      (stStoreCode FB ++ (body ++ (preQLoadCode dst ++
        (natSerSufS 4 (compPreSumSer S ℓ w Pt) (bhQueryDesLen + 5 + lB + 20) ++
          [.halt regOut regLen]))))) := by
    rw [hPdef, hpcDef]; simp only [phaseProg, compPrePC, List.append_assoc]
    exact blockAt_whole _
  let InSingle : List Bool → (e2eTargetGameCodecSat S ℓ Pt w).Q.denote → Prop :=
    fun bs' q' => bs' = bs ∧ q' = (e2eTargetGameCodecSat S ℓ Pt w).qenc t
  have hDes := bhQueryDes_desOK (S := S) (ℓ := ℓ) (Pt := Pt) hw4 (spec := wireSpec I) M P 0 HB tD
    InSingle (fun _ _ ⟨hb, hq⟩ => ⟨t, hb, hq, hb ▸ hin.1, hb ▸ htD⟩) h0.left
  have hIn : InSingle bs ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) := ⟨rfl, rfl⟩
  let SumT := Ty.sum
    (.prod (e2eTargetGameCodecSat S ℓ Pt w).Q (e2eTargetGameCodecSat S ℓ Pt w).R)
    (.prod (e2eTargetGameCodecSat S ℓ Pt w).Q (prefixCtxT (ℓ := ℓ) (Pt := Pt)))
  let PserS : SumT.denote → Prop := fun u =>
    match u with
    | .inl (q, r) => q = (e2eTargetGameCodecSat S ℓ Pt w).qenc t ∧ PserL r
    | .inr _ => True
  have htS_all : ∀ u, PserS u → 4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time u + 5) ≤ tS := by
    rintro (⟨q, r⟩ | ⟨q, ctx⟩) hu
    · exact hu.1 ▸ htSL r hu.2
    · exact le_trans (compPreSumSer_inr_tS_le S ℓ w Pt q ctx) htSR
  refine natDesSerOK_haltVS hw0 M (aEnc ℓ Pt) pc body lB tB bhQueryDesLen 4 3 HB Hm tD tS
    (bhQueryDesCode S ℓ w Pt hw4 0) (compPreSumSer S ℓ w Pt) (stStoreCode FB) (preQLoadCode dst)
    HB (bhQueryDesCode_length S ℓ w Pt hw4 0) hlB rfl rfl rfl rfl
    (by simp [hpcDef, compPrePC, stStoreCode])
    (by simp [hpcDef, compPrePC, preQLoadCode]) _ hDes PserS
    (fun bs' u => bs' = (compPreSumSer S ℓ w Pt).bits u) htS_all (fun _ _ => rfl) snap bs _
    hload _ hIn hDpre _
    (t := .sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ)
               (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod π σ)))
    id _ G ?_
  intro cD hD
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ :=
    desStore_facts w (aEnc ℓ Pt) FB HB tD (e2eTargetGameCodecSat S ℓ Pt w).Q
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) (loadCfg w snap bs) hD (by omega)
  rw [hhp0] at f3 f4 f8
  rw [hst0] at f5 f6
  set c1 := execs (stStoreCode FB) cD with hc1
  have hagree : AgreeOn HB (snap.data.regs regHp) snap.data.mem c1.data.mem := by
    intro a ha1 ha2
    rw [f8 a (by omega) (by omega) (by omega)]
    exact writeWords_input_ge _ bs w a (by have := hin.2; omega)
  have hs : Repr w (aEnc ℓ Pt) HB (cD.data.regs regHp) c1.data.mem σ s (c1.data.mem FB) := by
    rw [f6]; exact Repr_transfer w (aEnc ℓ Pt) hagree (by omega) σ s _ hinv3
  have e1 : c1.data.regs regFp = FB := f1
  have e2 : c1.data.regs regHp = cD.data.regs regHp := f2
  refine ⟨stStoreCode_safe w FB cD (fits_mono hFm (by omega)), ?_, ?_⟩
  · show FrameRepr w (aEnc ℓ Pt) HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp)
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) [0, 1] ∧
      (∀ o ∈ [0, 1], o < dst) ∧ 0 < HB ∧
      c1.data.regs regFp + dst + room ≤ HB ∧ HB ≤ c1.data.regs regHp ∧
      Fits w (c1.data.regs regHp + tB) ∧
      EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))
    rw [e1, e2]
    refine ⟨⟨hs, f7, trivial⟩, ?_, hHB0, by omega, by omega, fits_mono hFm (by omega),
      ⟨Repr_valFitsW w (aEnc ℓ Pt) _ _ _ σ s _ hs,
       Repr_valFitsW w (aEnc ℓ Pt) _ _ _ _ _ _ f7, trivial⟩⟩
    intro o ho; simp at ho; omega
  · intro v c' hv hG
    obtain ⟨d1, d2, d3, d4, d5⟩ := hv
    simp only [e1, e2, hpcDef, compPrePC] at d1 d2 d3 d4 d5
    obtain ⟨g1, g2, g3, -, g5⟩ := preQLoadCode_exec dst c'
    rw [d1] at g2 g5
    set cL := execs (preQLoadCode dst) c' with hcL
    obtain ⟨u0, u1, u2, u3, u4⟩ := upd4_apply c'.data.mem (c'.data.mem (FB + 1))
      (c'.data.mem (c'.data.mem (c'.data.mem (FB + dst) + 1)))
      (c'.data.mem (c'.data.mem (FB + dst))) (c'.data.regs regHp) (c'.data.regs regHp)
    have hagBody : AgreeOn HB (cD.data.regs regHp) c1.data.mem c'.data.mem :=
      fun a _ ha2 => d5 a ha2 (Or.inr (by omega))
    have hFB1 : c'.data.mem (FB + 1) = c1.data.mem (FB + 1) :=
      d5 (FB + 1) (by omega) (Or.inl (by omega))
    have hqR' : Repr w (aEnc ℓ Pt) HB (c'.data.regs regHp) c'.data.mem
        (e2eTargetGameCodecSat S ℓ Pt w).Q ((e2eTargetGameCodecSat S ℓ Pt w).qenc t)
        (c'.data.mem (FB + 1)) := by
      rw [hFB1]; exact Repr_transfer w (aEnc ℓ Pt) hagBody d2 _ _ _ f7
    have hagL : AgreeOn HB (c'.data.regs regHp) c'.data.mem cL.data.mem :=
      fun a _ ha => by rw [g5]; exact u4 a ha
    have hmL0 : cL.data.mem (c'.data.regs regHp) = c'.data.mem (FB + 1) := by rw [g5]; exact u0
    have hmL1 : cL.data.mem (c'.data.regs regHp + 1) =
        c'.data.mem (c'.data.mem (c'.data.mem (FB + dst) + 1)) := by rw [g5]; exact u1
    have hmL2 : cL.data.mem (c'.data.regs regHp + 2) = c'.data.mem (c'.data.mem (FB + dst)) := by
      rw [g5]; exact u2
    have hmL3 : cL.data.mem (c'.data.regs regHp + 3) = c'.data.regs regHp := by rw [g5]; exact u3
    rcases v with ⟨r, s'⟩ | ⟨ctx, pv, s'⟩
    · obtain ⟨p0, p1, p2, ptag, q0, q1, q2, hrR, hsR⟩ := d4
      have hPr := hPGL r s' hG
      refine ⟨preQLoadCode_safe w dst c' (fits_mono hFm (by omega))
        (by rw [d1]; exact fits_mono hFm (by omega))
        (by rw [d1]; exact fits_mono hFm (by omega))
        (by rw [d1]; exact fits_mono hFm (by omega))
        (by rw [d1]; exact fits_mono hFm (by omega))
        (fits_mono hWH (by omega)),
        .inl ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r), ⟨rfl, hPr⟩,
        ⟨?_, by rw [g3]; omega, by rw [g3]; omega, hWH⟩, ?_⟩
      · rw [g1, g3]
        refine ⟨by omega, by omega, le_rfl, by rw [hmL2, ptag], ?_⟩
        rw [show c'.data.regs regHp + 2 + 1 = c'.data.regs regHp + 3 by omega, hmL3]
        refine ⟨by omega, by omega, by omega, ?_, ?_⟩
        · rw [hmL0]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ hqR'
        · rw [hmL1]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ hrR
      · intro c'' o1 o3 _ o5 o6
        refine ⟨(bhRespPairSer S ℓ w Pt [true]).bits
          ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r), o1,
          bhRespPairSer_bits S ℓ w Pt [true] t r,
          bhRespPairSer_bits_ne_nil S ℓ w Pt [true] t r,
          bhGame_decR_bhRespPairSer S ℓ w Pt [true] t r, ?_⟩
        simp only [InvN, haltSnap]
        rw [o3, g3, o5, g2]
        refine ⟨by omega, by omega, ?_⟩
        exact Repr_stable w (aEnc ℓ Pt)
          (fun a _ ha => by rw [o6 a (by rw [g3]; exact ha)]; exact hagL a (by omega) ha)
          σ s' _ hsR
    · obtain ⟨p0, p1, p2, ptag, q0, q1, q2, hcR, hpsR⟩ := d4
      refine ⟨preQLoadCode_safe w dst c' (fits_mono hFm (by omega))
        (by rw [d1]; exact fits_mono hFm (by omega))
        (by rw [d1]; exact fits_mono hFm (by omega))
        (by rw [d1]; exact fits_mono hFm (by omega))
        (by rw [d1]; exact fits_mono hFm (by omega))
        (fits_mono hWH (by omega)),
        .inr ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, ctx), trivial,
        ⟨?_, by rw [g3]; omega, by rw [g3]; omega, hWH⟩, ?_⟩
      · rw [g1, g3]
        refine ⟨by omega, by omega, le_rfl, by rw [hmL2, ptag], ?_⟩
        rw [show c'.data.regs regHp + 2 + 1 = c'.data.regs regHp + 3 by omega, hmL3]
        refine ⟨by omega, by omega, by omega, ?_, ?_⟩
        · rw [hmL0]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ hqR'
        · rw [hmL1]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ hcR
      · intro c'' o1 o3 _ o5 o6
        refine ⟨BitCodec.encode ctx, o1, rfl,
          by simpa using prefixCtxSerA_bits_ne_nil (ℓ := ℓ) (Pt := Pt) w [] ctx,
          hOutR ctx, ?_⟩
        simp only [InvN, haltSnap]
        rw [o3, g3, o5, g2]
        refine ⟨by omega, by omega, ?_⟩
        exact Repr_stable w (aEnc ℓ Pt)
          (fun a _ ha => by rw [o6 a (by rw [g3]; exact ha)]; exact hagL a (by omega) ha)
          (.prod π σ) (pv, s') _ hpsR

/-- **6. Master 2-stage `compResDirectPC` `DesSerOKV` (`compResDirect_desSerOKV`)** using standard
`InvPN` (`dst = 3`). -/
theorem compResDirect_desSerOKV {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (M : RAMMacros)
    (FB HB dst room Δ Q xMax lB tB tD tS : ℕ) {σ π : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (RelO : List Bool → (e2eTargetGameCodecSat S ℓ Pt w).R.denote → Prop)
    (Pser : (e2eTargetGameCodecSat S ℓ Pt w).R.denote → Prop)
    (G : (Ty.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ).denote → Prop)
    (hPG : ∀ v, G v → Pser v.1)
    (hW : NatWidthOK w HB Δ Q tS) (hL : LayoutOK FB HB dst room) (hdst : 2 < dst)
    (hΔ : tD + tB ≤ Δ)
    (htS : ∀ r, Pser r → 0 + 3 + (5 + (bhRespDirectSer ℓ w Pt []).time r + 5) ≤ tS)
    (hOut : ∀ v, G v → RelO ((bhRespDirectSer ℓ w Pt []).bits v.1) v.1)
    (k k' : ℕ) (hk : k' < k) (hkQ : k ≤ Q) (snap : RAMSnapshot numRegs)
    (pv : π.denote) (s : σ.denote) (hinv : InvN w (aEnc ℓ Pt) HB Δ Q (.prod π σ) k snap (pv, s))
    (bs : List Bool) {y : Bool} (hin : InOK w HB bs)
    (hyEnc : bs = layEnc (aEnc ℓ Pt) (boolLayA (ℓ := ℓ) (Pt := Pt)) y)
    (htD : w + 50 ≤ tD) :
    DesSerOKV I w M (aEnc ℓ Pt)
      (compResDirectPC ℓ w Pt hw FB room xMax lB tD tS dst)
      (phaseProg (compResDirectPC ℓ w Pt hw FB room xMax lB tD tS dst) body) lB tB
      snap bs (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ)
      (.cons s (.cons pv (.cons y .nil)) : Env [σ, π, .bool]) id
      (fun (p : List Bool × RAMSnapshot numRegs)
          (v : (e2eTargetGameCodecSat S ℓ Pt w).R.denote × σ.denote) =>
        RelO p.1 v.1 ∧ InvN w (aEnc ℓ Pt) HB Δ Q σ k' p.2 v.2) G := by
  set pc := compResDirectPC ℓ w Pt hw FB room xMax lB tD tS dst with hpcDef
  set P := phaseProg pc body with hPdef
  set lD := natDesLen (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial with hlD
  obtain ⟨-, hWH⟩ := hW
  obtain ⟨-, hHB0, hFB⟩ := hL
  obtain ⟨hinv1, hinv2, hinv3⟩ := hinv
  set Hm := Hmax HB Δ Q with hHm
  have hk1 : (Q - k + 1) * Δ + Δ ≤ (Q - k' + 1) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hk2 : (Q - k' + 1) * Δ ≤ (Q + 2) * Δ := Nat.mul_le_mul_right _ (by omega)
  have hHm' : Hm = HB + (Q + 2) * Δ := rfl
  have hFm : Fits w Hm := fits_mono hWH (by omega)
  have hload := ramLoad_eq w HB snap bs hin (fits_mono hFm (by omega))
  have hhp0 : (loadCfg w snap bs).data.regs regHp = snap.data.regs regHp := rfl
  have hst0 : (loadCfg w snap bs).data.regs regSt = snap.data.regs regSt := rfl
  have hDpre : DesPre w HB tD bs (loadCfg w snap bs) := by
    refine ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, by omega, ?_⟩
    rw [hhp0]; exact fits_mono hWH (by omega)
  have h0 : BlockAt P 0 (ndesPhaseCode w (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial 0 ++
      (resGlue FB ++ (body ++ (pairLoadCode dst ++
        (natSerSufS 0 (bhRespDirectSer ℓ w Pt []) (lD + 11 + lB + 7) ++
          [.halt regOut regLen]))))) := by
    rw [hPdef, hpcDef]; simp only [phaseProg, compResDirectPC, hlD, List.append_assoc]
    exact blockAt_whole _
  have hyOK : LayOK (aEnc ℓ Pt) (boolLayA (ℓ := ℓ) (Pt := Pt)) y := boolLayA_layOK y
  have hbs1 : bs.length = 1 := by
    rw [hyEnc, boolLayA_layEnc]; cases y <;> rfl
  have hDes : DesOK (spec := wireSpec I) w M (aEnc ℓ Pt) P 0 lD HB tD .bool
      (fun bs' y' => bs' = bs ∧ y' = y) :=
    ndesPhase_desOK (spec := wireSpec I) (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl hw M P 0 HB tD
      (fun bs' y' => bs' = bs ∧ y' = y)
      (fun _ _ ⟨hb, hy⟩ => ⟨hb ▸ hy ▸ hyEnc, hy ▸ hyOK, trivial,
        by subst hb; rw [hbs1]; simp [boolLayA, ndesSlopeTD, laySlope, layConst]; omega⟩) h0.left
  refine natDesSerOK_haltVS hw M (aEnc ℓ Pt) pc body lB tB lD 0 3 HB Hm tD tS
    (ndesPhaseCode w (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial 0)
    (bhRespDirectSer ℓ w Pt []) (resGlue FB) (pairLoadCode dst) HB
    (by rw [hlD]; exact ndesPhaseCode_len_natDesLen (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial 0)
    hlB rfl rfl rfl rfl (by simp [hpcDef, compResDirectPC, resGlue, splitCode, store3Code])
    (by simp [hpcDef, compResDirectPC, pairLoadCode]) _ hDes Pser
    (fun bs' r => bs' = (bhRespDirectSer ℓ w Pt []).bits r) htS (fun _ _ => rfl) snap bs _
    hload y ⟨rfl, rfl⟩ hDpre _ (t := .prod (e2eTargetGameCodecSat S ℓ Pt w).R σ) id _ G ?_
  intro cD hD
  obtain ⟨hr, hD1, hD2, hDm, hDst⟩ := hD
  rw [hhp0] at hD1 hD2 hDm
  rw [hst0] at hDst
  obtain ⟨xp0, xp1, xp2, xpA, xpB⟩ := hinv3
  have hmD : ∀ a, HB ≤ a → a < snap.data.regs regHp → cD.data.mem a = snap.data.mem a := by
    intro a ha0 ha
    rw [hDm a ha]; exact writeWords_input_ge _ bs w a (by have := hin.2; omega)
  obtain ⟨e1, e2, e3⟩ := resGlue_exec FB cD
  rw [hDst] at e3
  rw [hmD _ (by omega) (by omega), hmD _ (by omega) (by omega)] at e3
  set c1 := execs (resGlue FB) cD with hc1
  obtain ⟨u0, u1, u2, u3⟩ := upd3_apply cD.data.mem (snap.data.mem (snap.data.regs regSt + 1))
    (snap.data.mem (snap.data.regs regSt)) (cD.data.regs regX) FB
  have hag : AgreeOn HB (cD.data.regs regHp) cD.data.mem c1.data.mem :=
    fun a ha1 _ => by rw [e3]; exact u3 a (Or.inr (by omega))
  have hag0 : AgreeOn HB (snap.data.regs regHp) snap.data.mem c1.data.mem :=
    fun a ha1 ha2 => by rw [e3, u3 a (Or.inr (by omega))]; exact hmD a ha1 ha2
  have hc1m0 : c1.data.mem FB = snap.data.mem (snap.data.regs regSt + 1) := by rw [e3]; exact u0
  have hc1m1 : c1.data.mem (FB + 1) = snap.data.mem (snap.data.regs regSt) := by rw [e3]; exact u1
  have hc1m2 : c1.data.mem (FB + 2) = cD.data.regs regX := by rw [e3]; exact u2
  have hsA : Repr w (aEnc ℓ Pt) HB (cD.data.regs regHp) c1.data.mem σ s (c1.data.mem FB) := by
    rw [hc1m0]; exact Repr_transfer w (aEnc ℓ Pt) hag0 hD1 σ s _ xpB
  have hpA : Repr w (aEnc ℓ Pt) HB (cD.data.regs regHp) c1.data.mem π pv (c1.data.mem (FB + 1)) := by
    rw [hc1m1]; exact Repr_transfer w (aEnc ℓ Pt) hag0 hD1 π pv _ xpA
  have hyA : Repr w (aEnc ℓ Pt) HB (cD.data.regs regHp) c1.data.mem .bool y (c1.data.mem (FB + 2)) := by
    rw [hc1m2]; exact Repr_stable w (aEnc ℓ Pt) hag .bool y _ hr
  have f1 : c1.data.regs regFp = FB := e1
  have f2 : c1.data.regs regHp = cD.data.regs regHp := e2
  refine ⟨resGlue_safe w FB cD (fits_mono hFm (by omega))
    (by rw [hDst]; exact fits_mono hFm (by omega)), ?_, ?_⟩
  · show FrameRepr w (aEnc ℓ Pt) HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp)
        (.cons s (.cons pv (.cons y .nil)) : Env [σ, π, .bool]) [0, 1, 2] ∧
      (∀ o ∈ [0, 1, 2], o < dst) ∧ 0 < HB ∧
      c1.data.regs regFp + dst + room ≤ HB ∧ HB ≤ c1.data.regs regHp ∧
      Fits w (c1.data.regs regHp + tB) ∧
      EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons pv (.cons y .nil)) : Env [σ, π, .bool])
    rw [f1, f2]
    refine ⟨⟨hsA, hpA, hyA, trivial⟩, ?_, hHB0, by omega, by omega, fits_mono hFm (by omega),
      ⟨Repr_valFitsW w (aEnc ℓ Pt) _ _ _ σ s _ hsA,
       Repr_valFitsW w (aEnc ℓ Pt) _ _ _ π pv _ hpA,
       Repr_valFitsW w (aEnc ℓ Pt) _ _ _ .bool y _ hyA, trivial⟩⟩
    intro o ho; simp at ho; omega
  · intro v c' hv hG
    obtain ⟨d1, d2, d3, d4, -⟩ := hv
    simp only [f1, f2, hpcDef, compResDirectPC] at d1 d2 d3 d4
    obtain ⟨-, -, x2, x3, x4⟩ := d4
    obtain ⟨g1, g2, g3, -, g5⟩ := pairLoadCode_exec dst c'
    refine ⟨?_, v.1, hPG v hG, ⟨?_, by rw [g3]; omega, by rw [g3]; omega, hWH⟩, ?_⟩
    · refine pairLoadCode_safe w dst c' (fits_mono hFm (by omega)) ?_ ?_
      · rw [d1]; exact fits_mono hFm (by omega)
      · rw [d1]; exact fits_mono hFm (by omega)
    · rw [g1, g3, g5, d1, Nat.add_zero]; exact x3
    · intro c'' o1 o3 _ o5 o6
      refine ⟨by rw [o1]; exact hOut v hG, ?_⟩
      simp only [InvN, haltSnap]
      rw [o3, g3, o5, g2, d1]
      refine ⟨by omega, by omega, ?_⟩
      exact Repr_stable w (aEnc ℓ Pt) (fun a _ ha => by rw [o6 a (by rw [g3]; exact ha), g5])
        σ v.2 _ x4

/-- Paused-state invariant `InvPQT` for `compNatRC2SaveQ`: extends `InvPN` with `snap.data.mem (FB + 2)`
representing `qenc t` in `[HB, snap.data.regs regHp)` (saved by `compPreSaveQPC` and copied to
`FB + 3` by `compResPairPC` for unconditional `bhRespPairSer` dispatch on ANY `t, r`!). -/
@[expose] def InvPQT (S : Setup) (ℓ w FB HB Δ q₁ q₂ : ℕ) (Pt : Type) [BitCodec Pt]
    (π σ : Ty (atomicSig ℓ Pt)) (t : (BhG S ℓ).Domain) (snap : RAMSnapshot numRegs)
    (pv : π.denote) (s : σ.denote) : Prop :=
  InvPN w (aEnc ℓ Pt) HB Δ q₁ q₂ π σ snap pv s ∧
  Repr w (aEnc ℓ Pt) HB (snap.data.regs regHp) snap.data.mem
    (e2eTargetGameCodecSat S ℓ Pt w).Q ((e2eTargetGameCodecSat S ℓ Pt w).qenc t)
    (snap.data.mem (FB + 2))

theorem preQLoadSaveCode_exec (dst : ℕ) (c : RAMCfg numRegs) :
    let fp := c.data.regs regFp
    let hp := c.data.regs regHp
    let m1 := Function.update c.data.mem (fp + 2) (c.data.mem (fp + 1))
    let p := m1 (fp + dst)
    let q := m1 (p + 1)
    (execs (preQLoadSaveCode dst) c).data.regs regX = hp + 2 ∧
    (execs (preQLoadSaveCode dst) c).data.regs regSt = m1 (q + 1) ∧
    (execs (preQLoadSaveCode dst) c).data.regs regHp = hp ∧
    (execs (preQLoadSaveCode dst) c).data.regs regFp = fp ∧
    (execs (preQLoadSaveCode dst) c).data.mem =
      Function.update
        (Function.update
          (Function.update (Function.update m1 hp (m1 (fp + 1))) (hp + 1) (m1 q))
          (hp + 2) (m1 p))
        (hp + 3) hp := by
  unfold preQLoadSaveCode
  rw [Computational.Proofs.WordRAM.Compile.Prims.execs_append]
  set cS := execs [.const regT 1, .bin .add rD regFp regT, .load rI rD,
    .bin .add rD rD regT, .store rD rI] c
  have hfp : cS.data.regs regFp = c.data.regs regFp := rfl
  have hhp : cS.data.regs regHp = c.data.regs regHp := rfl
  have hm : cS.data.mem =
      Function.update c.data.mem (c.data.regs regFp + 2) (c.data.mem (c.data.regs regFp + 1)) := by
    simp +decide [cS, exec, RAMData.set, Function.update, RAMBinOp.eval, regFp, regT, rI, rD]
  simpa [hfp, hhp, hm] using preQLoadCode_exec dst cS

theorem preQLoadSaveCode_safe (w dst : ℕ) (c : RAMCfg numRegs)
    (hdst : Fits w dst) (hdst3 : 3 ≤ dst)
    (hfp2 : Fits w (c.data.regs regFp + 2))
    (hfpD : Fits w (c.data.regs regFp + dst))
    (hHB : c.data.regs regFp + dst ≤ c.data.mem (c.data.regs regFp + dst))
    (hp1 : Fits w (c.data.mem (c.data.regs regFp + dst) + 1))
    (hq1 : Fits w (c.data.mem (c.data.mem (c.data.regs regFp + dst) + 1) + 1))
    (hhp3 : Fits w (c.data.regs regHp + 3)) :
    SafeAll w (preQLoadSaveCode dst) c := by
  have h1 : Fits w 1 := fits_mono hhp3 (by omega)
  have hfp1 : Fits w (c.data.regs regFp + 1) := fits_mono hfp2 (by omega)
  have hfp2' : Fits w (c.data.regs regFp + 1 + 1) := by simpa [Nat.add_assoc] using hfp2
  set cS := execs [.const regT 1, .bin .add rD regFp regT, .load rI rD,
    .bin .add rD rD regT, .store rD rI] c
  have hcS_fp : cS.data.regs regFp = c.data.regs regFp := rfl
  have hcS_hp : cS.data.regs regHp = c.data.regs regHp := rfl
  have hcS_mem : cS.data.mem =
      Function.update c.data.mem (c.data.regs regFp + 2) (c.data.mem (c.data.regs regFp + 1)) := by
    simp +decide [cS, exec, RAMData.set, Function.update, RAMBinOp.eval, regFp, regT, rI, rD]
  have hp_eq : cS.data.mem (c.data.regs regFp + dst) = c.data.mem (c.data.regs regFp + dst) := by
    rw [hcS_mem, Function.update_of_ne (by omega)]
  have hq_eq : cS.data.mem (c.data.mem (c.data.regs regFp + dst) + 1) =
      c.data.mem (c.data.mem (c.data.regs regFp + dst) + 1) := by
    rw [hcS_mem, Function.update_of_ne (by omega)]
  have hpreS : SafeAll w [.const regT 1, .bin .add rD regFp regT, .load rI rD,
      .bin .add rD rD regT, .store rD rI] c := by
    simp +decide [SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval,
      regFp, regT, rI, rD]
    exact ⟨h1, hfp1, hfp2'⟩
  unfold preQLoadSaveCode
  rw [Computational.Proofs.WordRAM.Compile.Prims.safeAll_append]
  refine ⟨hpreS, preQLoadCode_safe w dst cS hdst
    (by rw [hcS_fp]; exact hfp1) (by rw [hcS_fp]; exact hfpD)
    (by rw [hcS_fp, hp_eq]; exact hp1) (by rw [hcS_fp, hp_eq, hq_eq]; exact hq1)
    (by rw [hcS_hp]; exact hhp3)⟩

theorem resQGlue_exec (FB : ℕ) (c : RAMCfg numRegs) :
    (execs (resQGlue FB) c).data.regs regFp = FB ∧
    (execs (resQGlue FB) c).data.regs regHp = c.data.regs regHp ∧
    (execs (resQGlue FB) c).data.mem =
      Function.update
        (Function.update (Function.update (Function.update c.data.mem FB
          (c.data.mem (c.data.regs regSt + 1))) (FB + 1) (c.data.mem (c.data.regs regSt))) (FB + 2)
          (c.data.regs regX))
        (FB + 3) (c.data.mem (FB + 2)) := by
  simp +decide [resQGlue, resGlue, splitCode, store3Code, exec, RAMData.set, Function.update,
    RAMBinOp.eval, regFp, regHp, regSt, regX, regC, regT, regOut, regLen, rI, rD]

theorem resQGlue_safe (w FB : ℕ) (c : RAMCfg numRegs)
    (hFB3 : Fits w (FB + 3)) (hSt1 : Fits w (c.data.regs regSt + 1)) :
    SafeAll w (resQGlue FB) c := by
  have hFB : Fits w FB := fits_mono hFB3 (by omega)
  have h2 : Fits w 2 := fits_mono hFB3 (by omega)
  have h3 : Fits w 3 := fits_mono hFB3 (by omega)
  have hFB2 : Fits w (FB + 2) := fits_mono hFB3 (by omega)
  set cA := execs [.const regFp FB, .const regLen 2, .bin .add rD regFp regLen, .load rI rD] c
  have hA : SafeAll w [.const regFp FB, .const regLen 2, .bin .add rD regFp regLen, .load rI rD] c := by
    simp +decide [SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval,
      regFp, regLen, rI, rD]
    exact ⟨hFB, h2, hFB2⟩
  have hB : SafeAll w (resGlue FB) cA := resGlue_safe w FB cA hFB2 hSt1
  set cB := execs (resGlue FB) cA
  have hB_fp : cB.data.regs regFp = FB := (resGlue_exec FB cA).1
  have hC : SafeAll w [.const regLen 3, .bin .add rD regFp regLen, .store rD rI] cB := by
    simp +decide [SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval,
      regFp, regLen, rI, rD, hB_fp]
    exact ⟨h3, hFB3⟩
  unfold resQGlue
  rw [List.append_assoc, Computational.Proofs.WordRAM.Compile.Prims.safeAll_append,
      Computational.Proofs.WordRAM.Compile.Prims.safeAll_append]
  exact ⟨hA, hB, hC⟩

/-! ### 4.4 `NoHalt`, `QFree`, Static Code Lengths (`≤ 14000`), `wideSum N₀`, and `PCCaps` -/

private def flatSerLenB {S₀ : Sig} : Ty S₀ → ℕ → ℕ
  | .unit, _ => 0
  | .bool, d => 2 * d + 29
  | .nat, d => 2 * d + 85
  | .base _, d => 2 * d + 30
  | .opt t, d => 2 * d + 28 + flatSerLenB t (d + 1)
  | .prod t u, d => flatSerLenB t (d + 1) + flatSerLenB u (d + 1)
  | .sum t u, d => 2 * d + 28 + flatSerLenB t (d + 1) + flatSerLenB u (d + 1)
  | .list _, _ | .tbl _, _ => 0

private theorem flatSer_len_le_B {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t) (π : List Bool),
      (flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t ht π).len ≤ flatSerLenB t π.length
  | .unit, _, _ => le_rfl
  | .bool, _, π => by
      have := navCode_length_le π
      simp only [flatSer, Computational.Proofs.WordRAM.Native.SerI.nserBool, flatSerLenB]; omega
  | .nat, _, π => by
      have := navCode_length_le π
      simp only [flatSer, Computational.Proofs.WordRAM.Native.SerI.nserNat, flatSerLenB]; omega
  | .base _, _, π => by
      have := navCode_length_le π
      simp only [flatSer, Computational.Proofs.WordRAM.Native.SerI.nserBase, flatSerLenB]; omega
  | .opt t, ht, π => by
      have hn := navCode_length_le π
      have ih := flatSer_len_le_B (ℓ := ℓ) (w := w) (Pt := Pt) t ht (π ++ [false])
      simp only [List.length_append, List.length_singleton] at ih
      simp only [flatSer, Computational.Proofs.WordRAM.Native.SerI.nserOpt, flatSerLenB]; omega
  | .prod t u, ht, π => by
      have ih1 := flatSer_len_le_B (ℓ := ℓ) (w := w) (Pt := Pt) t ht.1 (π ++ [false])
      have ih2 := flatSer_len_le_B (ℓ := ℓ) (w := w) (Pt := Pt) u ht.2 (π ++ [true])
      simp only [List.length_append, List.length_singleton] at ih1 ih2
      simp only [flatSer, Computational.Proofs.WordRAM.Native.SerI.nserProd, flatSerLenB]; omega
  | .sum t u, ht, π => by
      have hn := navCode_length_le π
      have ih1 := flatSer_len_le_B (ℓ := ℓ) (w := w) (Pt := Pt) t ht.1 (π ++ [true])
      have ih2 := flatSer_len_le_B (ℓ := ℓ) (w := w) (Pt := Pt) u ht.2 (π ++ [true])
      simp only [List.length_append, List.length_singleton] at ih1 ih2
      simp only [flatSer, Computational.Proofs.WordRAM.Native.SerI.nserSum, flatSerLenB]; omega
  | .list _, ht, _ | .tbl _, ht, _ => nomatch ht

private theorem nsersBranch_len_le {S₀ : Sig} {w stk : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {t u : Ty S₀} {π : List Bool}
    (A : NSerS w enc regLen stk t (π ++ [true])) (B : NSerS w enc regLen stk u (π ++ [true]))
    {la lb : ℕ} (ha : A.len ≤ la) (hb : B.len ≤ lb) :
    (nsersBranch regLen_ge13 A B).len ≤ 2 * π.length + 4 + la + lb := by
  have hn := navCode_length_le π
  simp only [nsersBranch]; omega

private theorem nsersCaseSub_len_le {S₀ : Sig} {w stk : ℕ}
    {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {T A B : Ty S₀} {π : List Bool} {P : T.denote → Prop}
    (F : SubNav w enc T π P (.sum A B))
    (onInl : NSerSP w enc regLen stk T π (fun v => DepAnd (P v) (fun hv => IsInl (F.proj v hv))))
    (onInr : NSerSP w enc regLen stk T π (fun v => DepAnd (P v) (fun hv => IsInr (F.proj v hv))))
    {la lb : ℕ} (ha : onInl.len ≤ la) (hb : onInr.len ≤ lb) :
    (nsersCaseSub regLen_ge13 F onInl onInr).len ≤ 2 * F.πs.length + 4 + la + lb := by
  have hn := navCode_length_le F.πs
  simp only [nsersCaseSub]; omega

private theorem encode_nat_le10_len {n : ℕ} (hn : n ≤ 10) :
    (BitCodec.encode n).length ≤ 10 := by
  rw [encode_nat_length_eq]
  have hnb : (natToBits n).length ≤ 4 := (natToBits_length_le_iff n 4).2 (by omega)
  omega

private theorem idxFlatArmS_len_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (idx : ℕ) (hidx : idx ≤ 10) (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t) (π : List Bool) :
    (idxFlatArmS (ℓ := ℓ) (Pt := Pt) w idx t ht (π := π)).len ≤ 120 + flatSerLenB t π.length := by
  have h := flatSer_len_le_B (ℓ := ℓ) (w := w) (Pt := Pt) t ht π
  have hi := encode_nat_le10_len hidx
  simp only [idxFlatArmS, nsersRaiseStk, NSerS.ofNSerI, nserPrefixed]; omega

private theorem nsersSub_len_le {S₀ : Sig} {w stk : ℕ}
    {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {T subT : Ty S₀} {π : List Bool} {P : T.denote → Prop}
    (F : SubNav w enc T π P subT) (A : NSerS w enc regLen stk subT F.πs)
    {la : ℕ} (ha : A.len ≤ la) :
    (nsersSub F A).len ≤ la := ha

private theorem keyIndRSerFull_len_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {π : List Bool}
    (hπ : π.length ≤ 5) :
    (keyIndRSerFull (ℓ := ℓ) (Pt := Pt) w π).len ≤ 4300 := by
  let π9 := π ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++
    [true] ++ [true]
  have hd9 : (dhSecretsArmS (ℓ := ℓ) (Pt := Pt) w (π := π9)).len ≤ 650 := by
    have hi := encode_nat_le10_len (show (9 : ℕ) ≤ 10 by omega)
    have hnt := noTblSer_len (S := atomicSig ℓ Pt) (w := w) regLen_ge13
      (dhSecretsT (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial, trivial, trivial⟩ π9
    have c0 : (navCode ([] : List Bool)).length = 1 := rfl
    have c1 := nav_app_leA π9 [false]
    have c2 := nav_app_leA (π9 ++ [true]) [false]
    have c3 := nav_app_leA (π9 ++ [true] ++ [true]) [false]
    have c4 := nav_app_leA (π9 ++ [true] ++ [true]) [true]
    have hπ9 : π9.length = π.length + 10 := by simp [π9]
    simp only [List.length_append, List.length_cons, List.length_nil, hπ9] at c1 c2 c3 c4
    simp only [dhSecretsArmS, nsersPrefixed, nsersRaiseStk]
    rw [hnt]
    simp only [dhSecretsT, PB, noTblLen, c0]
    omega
  unfold keyIndRSerFull
  refine le_trans (nsersBranch_len_le _ _ (idxFlatArmS_len_le 0 (by omega) _ _ _)
    (nsersBranch_len_le _ _ (idxFlatArmS_len_le 1 (by omega) _ _ _)
    (nsersBranch_len_le _ _ (idxFlatArmS_len_le 2 (by omega) _ _ _)
    (nsersBranch_len_le _ _ (idxFlatArmS_len_le 3 (by omega) _ _ _)
    (nsersBranch_len_le _ _ (idxFlatArmS_len_le 4 (by omega) _ _ _)
    (nsersBranch_len_le _ _ (idxFlatArmS_len_le 5 (by omega) _ _ _)
    (nsersBranch_len_le _ _ (idxFlatArmS_len_le 6 (by omega) _ _ _)
    (nsersBranch_len_le _ _ (idxFlatArmS_len_le 7 (by omega) _ _ _)
    (nsersBranch_len_le _ _ (idxFlatArmS_len_le 8 (by omega) _ _ _)
    (nsersBranch_len_le _ _ hd9
      (idxFlatArmS_len_le 10 (by omega) _ _ _))))))))))) ?_
  simp only [List.length_append, List.length_singleton, bundleT, hdrT, drKeyT, PK, BV256, BV128,
    BV512, U64, U32, B, PB, PU32, flatSerLenB]
  omega

theorem bhRespPairSer_len_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] {π : List Bool}
    (hπ : π.length ≤ 1) :
    (bhRespPairSer S ℓ w Pt π).len ≤ 6200 := by
  have hk : ∀ (p0 : List Bool), p0.length ≤ 5 →
      (keyIndRSerFull (ℓ := ℓ) (Pt := Pt) w p0).len ≤ 4300 :=
    fun _ hp => keyIndRSerFull_len_le hp
  have he0 := encode_nat_le10_len (show (0 : ℕ) ≤ 10 by omega)
  have hfbKi : ∀ (t0 : Ty (atomicSig ℓ Pt)) (p0 : List Bool),
      (nsersConst (w := w) (enc := aEnc ℓ Pt) 3 regLen_ge13 t0
        (BitCodec.encode (0 : ℕ)) p0).len ≤ 120 := by
    intro t0 p0; simp only [nsersConst, nsersRaiseStk, NSerS.ofNSerI, nserConst]; omega
  have hfb1 : ∀ (t0 : Ty (atomicSig ℓ Pt)) (p0 : List Bool),
      (nsersConst (w := w) (enc := aEnc ℓ Pt) 3 regLen_ge13 t0 [false] p0).len ≤ 12 :=
    fun _ _ => le_rfl
  have ho_nat : ∀ (p0 : List Bool), p0.length ≤ 6 →
      (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt .nat) trivial p0).len ≤ 130 := by
    intro p0 hp
    rw [noTblSer_len (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt .nat) trivial]
    have c0 := navCode_length_le p0
    have c1 := navCode_length_le (p0 ++ [false])
    simp only [List.length_append, List.length_singleton] at c1
    simp only [noTblLen]; omega
  have ho_b32 : ∀ (p0 : List Bool), p0.length ≤ 6 →
      (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (B 32)) trivial p0).len ≤ 100 := by
    intro p0 hp
    rw [noTblSer_len (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt (B 32)) trivial]
    have c0 := navCode_length_le p0
    have c1 := navCode_length_le (p0 ++ [false])
    simp only [List.length_append, List.length_singleton] at c1
    simp only [B, noTblLen]; omega
  have ho_rr : ∀ (p0 : List Bool), p0.length ≤ 6 →
      (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13
        (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ⟨trivial, trivial, trivial, trivial⟩
        p0).len ≤ 470 := by
    intro p0 hp
    rw [noTblSer_len (S := atomicSig ℓ Pt) (w := w) regLen_ge13
      (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ⟨trivial, trivial, trivial, trivial⟩ p0]
    have c0 := navCode_length_le p0
    have c1 := navCode_length_le (p0 ++ [false])
    have c6 := navCode_length_le (p0 ++ [false] ++ [true] ++ [false])
    have c7 := navCode_length_le (p0 ++ [false] ++ [true] ++ [true] ++ [false])
    have c8 := navCode_length_le (p0 ++ [false] ++ [true] ++ [true] ++ [true])
    have c9 := navCode_length_le (p0 ++ [false] ++ [true] ++ [true] ++ [true] ++ [false])
    simp only [List.length_append, List.length_singleton] at c1 c6 c7 c8 c9
    simp only [recvResultT, PlainT, noTblLen]; omega
  have ho_gst : ∀ (p0 : List Bool), p0.length ≤ 6 →
      (noTblSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt GhostStT) trivial p0).len ≤ 100 := by
    intro p0 hp
    rw [noTblSer_len (S := atomicSig ℓ Pt) (w := w) regLen_ge13 (.opt GhostStT) trivial]
    have c0 := navCode_length_le p0
    have c1 := navCode_length_le (p0 ++ [false])
    simp only [List.length_append, List.length_singleton] at c1
    simp only [GhostStT, noTblLen]; omega
  unfold bhRespPairSer
  dsimp only [NSerSP.toNSerS]
  refine le_trans (nsersCaseSub_len_le _ _ _
    (nsersCaseSub_len_le _ _ _
      (nsersCaseSub_len_le _ _ _
        (nsersCaseSub_len_le _ _ _
          (nsersSub_len_le _ _ (hk _ (by simp [SubNav.root, SubNav.snd, SubNav.weaken, SubNav.asInl]; omega)))
          (nsersSub_len_le _ _ (hfbKi _ _)))
        (nsersSub_len_le _ _ (hfbKi _ _)))
      (nsersCaseSub_len_le _ _ _
        (nsersCaseSub_len_le _ _ _ (nsersSub_len_le _ _ (hfb1 _ _))
          (nsersSub_len_le _ _ (ho_nat _ (by simp [SubNav.root, SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr]; omega))))
        (nsersSub_len_le _ _ (hfb1 _ _))))
    (nsersCaseSub_len_le _ _ _
      (nsersSub_len_le _ _ (hfb1 _ _))
      (nsersCaseSub_len_le _ _ _
        (nsersSub_len_le _ _ (ho_b32 _ (by simp [SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr]; omega)))
        (nsersCaseSub_len_le _ _ _
          (nsersSub_len_le _ _ (ho_b32 _ (by simp [SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr]; omega)))
          (nsersCaseSub_len_le _ _ _
            (nsersSub_len_le _ _ (ho_rr _ (by simp [SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr]; omega)))
            (nsersCaseSub_len_le _ _ _
              (nsersSub_len_le _ _ (ho_rr _ (by simp [SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr]; omega)))
              (nsersSub_len_le _ _ (ho_gst _ (by simp [SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr]; omega))))))))) ?_
  simp only [SubNav.root, SubNav.fst, SubNav.snd, SubNav.weaken, SubNav.asInl, SubNav.asInr,
    List.length_append, List.length_singleton]
  omega

theorem prefixCtxSerA_len_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {π : List Bool}
    (hπ : π.length ≤ 2) :
    (prefixCtxSerA (ℓ := ℓ) (Pt := Pt) w π).len ≤ 150 := by
  have h := flatSer_len_le_B (ℓ := ℓ) (w := w) (Pt := Pt)
    (prefixCtxT (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial, trivial⟩ π
  simp only [prefixCtxSerA, prefixCtxT, PK, BV256, flatSerLenB] at h ⊢
  omega

theorem compPreSumSer_len_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] :
    (compPreSumSer S ℓ w Pt).len ≤ 6400 := by
  have h1 := bhRespPairSer_len_le S ℓ w Pt (π := [true]) (by simp)
  have h2 := prefixCtxSerA_len_le (ℓ := ℓ) (Pt := Pt) (w := w) (π := [true] ++ [true]) (by simp)
  have h1' : (nsersPrefixed regLen_ge13 [false] (bhRespPairSer S ℓ w Pt [true])).len ≤ 6212 := by
    simp only [nsersPrefixed, List.length_singleton]; omega
  have h2' : (nsersPrefixed regLen_ge13 [true] (sndPrefixCtxSer S ℓ w Pt [true])).len ≤ 162 := by
    simp only [nsersPrefixed, sndPrefixCtxSer, NSerSP.toNSerS, nsersSub, nsersRaiseStk,
      NSerS.ofNSerI, SubNav.root, SubNav.snd, List.length_singleton]
    omega
  exact le_trans (nsersBranch_len_le _ _ h1' h2') (by simp)

private theorem wideSum_stStore' {N₀ FB : ℕ} (hN : 15 ≤ N₀) :
    wideSum N₀ (stStoreCode FB) = wideBits N₀ (.const regFp FB) := by
  have ht : SmallP N₀
      ([.store regFp regSt, .const regT 1, .bin .add regT regFp regT, .store regT regX] :
        List (RAMInstr numRegs)) := by
    simp only [SmallP, SmallF, true_and, and_true]; omega
  change wideSum N₀ (.const regFp FB ::
    [.store regFp regSt, .const regT 1, .bin .add regT regFp regT, .store regT regX]) = _
  rw [wideSum_cons, wideSum_of_smallP hN ht, Nat.add_zero]

private theorem wideSum_resGlue' {N₀ FB : ℕ} (hN : 15 ≤ N₀) :
    wideSum N₀ (resGlue FB) = wideBits N₀ (.const regFp FB) := by
  have hsp : SmallP N₀ (splitCode regSt) := by
    simp only [splitCode, SmallP, SmallF, and_true]; omega
  have htl : SmallP N₀ ([.store regFp regC, .const regLen 1, .bin .add regOut regFp regLen,
      .store regOut regT, .bin .add regOut regOut regLen, .store regOut regX] :
        List (RAMInstr numRegs)) := by
    simp only [SmallP, SmallF, true_and, and_true]; omega
  unfold resGlue store3Code
  rw [wideSum_append, wideSum_of_smallP hN hsp, zero_add, wideSum_cons,
    wideSum_of_smallP hN htl, Nat.add_zero]

/-- **`compHandlePC` size (`≤ 16000`), `wideSum N₀`, `QFree`, and `offs ≤ 2`**. -/
theorem compHandlePC_size_wide (S : Setup) (ℓ w N₀ : ℕ) (Pt : Type) [BitCodec Pt]
    (hw4 : 4 ≤ w) (h512 : 512 ≤ N₀) (hwN : w ≤ N₀)
    (FB room xMax lB tD tS : ℕ) {dst : ℕ} (hdst : dst ≤ N₀)
    (hend : bhQueryDesLen + 5 + lB + 14 + (13 + (bhRespPairSer S ℓ w Pt []).len) ≤ N₀) :
    let pc := compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst
    pc.pre.length + pc.suf.length ≤ 16000 ∧
    wideSum N₀ pc.pre + wideSum N₀ pc.suf =
      3 * wideBits N₀ (.const rN (8 * ℓ)) + wideBits N₀ (.const regFp FB) ∧
    (∀ k ∈ pc.offs, k ≤ 2) ∧ QFree pc.pre ∧ QFree pc.suf := by
  have h15 : 15 ≤ N₀ := by omega
  have hsL := bhRespPairSer_len_le S ℓ w Pt (π := []) (by simp)
  have hsuf : SmallP N₀ (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst).suf := by
    unfold compHandlePC
    rw [smallP_append]
    exact ⟨sp_pairQLoadCode h15 hdst (by omega),
      sp_natSerSufS 2 (bhRespPairSer S ℓ w Pt []) _ h15 hwN (by omega)
        (sp_bhRespPairSer S ℓ w Pt [] (by omega) _ (by omega))⟩
  refine ⟨?_, ?_, by simp [compHandlePC],
    (bhQueryDesCode_qfree S ℓ w Pt hw4 0).append (qfree_lit rfl),
    (qfree_pairQLoadCode dst 1).append (qfree_natSerSufS 2 (bhRespPairSer S ℓ w Pt []) _)⟩
  · simp only [compHandlePC, List.length_append, bhQueryDesCode_length, stStoreCode,
      pairQLoadCode_length, natSerSufS_length, List.length_cons, List.length_nil]
    unfold bhQueryDesLen; omega
  · rw [wideSum_of_smallP h15 hsuf, Nat.add_zero]
    unfold compHandlePC; dsimp only
    rw [wideSum_append, bhQueryDesCode_wideSum hw4 h512 hwN (by omega), wideSum_stStore' h15]

/-- **`compPrePC` size (`≤ 16000`), `wideSum N₀`, `QFree`, and `offs ≤ 2`**. -/
theorem compPrePC_size_wide (S : Setup) (ℓ w N₀ : ℕ) (Pt : Type) [BitCodec Pt]
    (hw4 : 4 ≤ w) (h512 : 512 ≤ N₀) (hwN : w ≤ N₀)
    (FB room xMax lB tD tS : ℕ) {dst : ℕ} (hdst : dst ≤ N₀)
    (hend : bhQueryDesLen + 5 + lB + 20 + (13 + (compPreSumSer S ℓ w Pt).len) ≤ N₀) :
    let pc := compPrePC S ℓ w Pt hw4 FB room xMax lB tD tS dst
    pc.pre.length + pc.suf.length ≤ 16000 ∧
    wideSum N₀ pc.pre + wideSum N₀ pc.suf =
      3 * wideBits N₀ (.const rN (8 * ℓ)) + wideBits N₀ (.const regFp FB) ∧
    (∀ k ∈ pc.offs, k ≤ 2) ∧ QFree pc.pre ∧ QFree pc.suf := by
  have h15 : 15 ≤ N₀ := by omega
  have hsL := compPreSumSer_len_le S ℓ w Pt
  have hsuf : SmallP N₀ (compPrePC S ℓ w Pt hw4 FB room xMax lB tD tS dst).suf := by
    unfold compPrePC
    rw [smallP_append]
    exact ⟨sp_preQLoadCode h15 hdst,
      sp_natSerSufS 4 (compPreSumSer S ℓ w Pt) _ h15 hwN (by omega)
        (sp_compPreSumSer S ℓ w Pt (by omega) _ (by omega))⟩
  refine ⟨?_, ?_, by simp [compPrePC],
    (bhQueryDesCode_qfree S ℓ w Pt hw4 0).append (qfree_lit rfl),
    (qfree_preQLoadCode dst).append (qfree_natSerSufS 4 (compPreSumSer S ℓ w Pt) _)⟩
  · simp only [compPrePC, List.length_append, bhQueryDesCode_length, stStoreCode,
      preQLoadCode_length, natSerSufS_length, List.length_cons, List.length_nil]
    unfold bhQueryDesLen; omega
  · rw [wideSum_of_smallP h15 hsuf, Nat.add_zero]
    unfold compPrePC; dsimp only
    rw [wideSum_append, bhQueryDesCode_wideSum hw4 h512 hwN (by omega), wideSum_stStore' h15]

/-- Upgrade `compHandlePC_size_wide` / `compPrePC_size_wide` to `PCCaps N₀ 14000 pc` whenever
`FB ≤ N₀` and `8 * ℓ ≤ N₀`. -/
theorem pcCaps_of_bhPhase_wide {N₀ cP ℓ FB : ℕ} {pc : PhaseCode}
    (h15 : 15 ≤ N₀) (hFB : FB ≤ N₀) (hℓ : 8 * ℓ ≤ N₀)
    (hlen : pc.pre.length + pc.suf.length ≤ cP)
    (hw : wideSum N₀ pc.pre + wideSum N₀ pc.suf =
      3 * wideBits N₀ (.const rN (8 * ℓ)) + wideBits N₀ (.const regFp FB))
    (hoffs : ∀ k ∈ pc.offs, k ≤ 2) :
    PCCaps N₀ cP pc := by
  have h0_ℓ : wideBits N₀ (.const rN (8 * ℓ)) = 0 :=
    Computational.Proofs.WordRAM.Compile.CodeSize.wideBits_eq_zero
      (Computational.Proofs.WordRAM.Compile.CodeSizeCompile.instrFieldsLe_of_smallF h15
        (by simp [SmallF]; omega))
  have h0_fb : wideBits N₀ (.const regFp FB) = 0 :=
    Computational.Proofs.WordRAM.Compile.CodeSize.wideBits_eq_zero
      (Computational.Proofs.WordRAM.Compile.CodeSizeCompile.instrFieldsLe_of_smallF h15
        (by simp [SmallF]; omega))
  exact ⟨hlen, by rw [hw, h0_ℓ, h0_fb], fun k hk => le_trans (hoffs k hk) (by omega)⟩

/-- **`compPreSaveQPC` size (`≤ 16000`), `wideSum N₀`, `QFree`, and `offs ≤ 2`**. -/
theorem compPreSaveQPC_size_wide (S : Setup) (ℓ w N₀ : ℕ) (Pt : Type) [BitCodec Pt]
    (hw4 : 4 ≤ w) (h512 : 512 ≤ N₀) (hwN : w ≤ N₀)
    (FB room xMax lB tD tS : ℕ) {dst : ℕ} (hdst : dst ≤ N₀)
    (hend : bhQueryDesLen + 5 + lB + 25 + (13 + (compPreSumSer S ℓ w Pt).len) ≤ N₀) :
    let pc := compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst
    pc.pre.length + pc.suf.length ≤ 16000 ∧
    wideSum N₀ pc.pre + wideSum N₀ pc.suf =
      3 * wideBits N₀ (.const rN (8 * ℓ)) + wideBits N₀ (.const regFp FB) ∧
    (∀ k ∈ pc.offs, k ≤ 2) ∧ QFree pc.pre ∧ QFree pc.suf := by
  have h15 : 15 ≤ N₀ := by omega
  have hsL := compPreSumSer_len_le S ℓ w Pt
  have hsuf : SmallP N₀ (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst).suf := by
    unfold compPreSaveQPC
    rw [smallP_append]
    exact ⟨sp_preQLoadSaveCode h15 hdst,
      sp_natSerSufS 4 (compPreSumSer S ℓ w Pt) _ h15 hwN (by omega)
        (sp_compPreSumSer S ℓ w Pt (by omega) _ (by omega))⟩
  refine ⟨?_, ?_, by simp [compPreSaveQPC],
    (bhQueryDesCode_qfree S ℓ w Pt hw4 0).append (qfree_lit rfl),
    (qfree_preQLoadSaveCode dst).append (qfree_natSerSufS 4 (compPreSumSer S ℓ w Pt) _)⟩
  · simp only [compPreSaveQPC, List.length_append, bhQueryDesCode_length,
      stStoreCode, preQLoadSaveCode_length, natSerSufS_length, List.length_cons, List.length_nil]
    unfold bhQueryDesLen; omega
  · rw [wideSum_of_smallP h15 hsuf, Nat.add_zero]
    unfold compPreSaveQPC; dsimp only
    rw [wideSum_append, bhQueryDesCode_wideSum hw4 h512 hwN (by omega), wideSum_stStore' h15]

private theorem wideSum_resQGlue' {N₀ FB : ℕ} (hN : 15 ≤ N₀) :
    wideSum N₀ (resQGlue FB) = 2 * wideBits N₀ (.const regFp FB) := by
  have hhd : SmallP N₀
      ([.const regLen 2, .bin .add rD regFp regLen, .load rI rD] :
        List (RAMInstr numRegs)) := by
    simp only [SmallP, SmallF, true_and, and_true]; omega
  have htl : SmallP N₀
      ([.const regLen 3, .bin .add rD regFp regLen, .store rD rI] :
        List (RAMInstr numRegs)) := by
    simp only [SmallP, SmallF, true_and, and_true]; omega
  unfold resQGlue
  rw [wideSum_append, wideSum_append,
    show ([.const regFp FB, .const regLen 2, .bin .add rD regFp regLen, .load rI rD] :
      List (RAMInstr numRegs)) =
      .const regFp FB :: [.const regLen 2, .bin .add rD regFp regLen, .load rI rD] from rfl,
    wideSum_cons, wideSum_of_smallP hN hhd, Nat.add_zero, wideSum_resGlue' hN,
    wideSum_of_smallP hN htl, Nat.add_zero]
  omega

/-- **`compResPairPC` size (`≤ 14000`), `wideSum N₀`, `QFree`, and `offs ≤ 2`**. -/
theorem compResPairPC_size_wide (S : Setup) (ℓ w N₀ : ℕ) (Pt : Type) [BitCodec Pt]
    (hw : 0 < w) (h15 : 15 ≤ N₀) (hwN : w ≤ N₀)
    (FB room xMax lB tD tS : ℕ) {dst : ℕ} (hdst : dst ≤ N₀)
    (hend : 30 + 18 + lB + 14 + (13 + (bhRespPairSer S ℓ w Pt []).len) ≤ N₀) :
    let pc := compResPairPC S ℓ w Pt hw FB room xMax lB tD tS dst
    pc.pre.length + pc.suf.length ≤ 14000 ∧
    wideSum N₀ pc.pre + wideSum N₀ pc.suf = 2 * wideBits N₀ (.const regFp FB) ∧
    (∀ k ∈ pc.offs, k ≤ 2) ∧ QFree pc.pre ∧ QFree pc.suf := by
  have hdEq : natDesLen (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial = 30 := by
    rw [natDesLen_eq (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl]; rfl
  have hdes : SmallP N₀ (ndesPhaseCode w (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial 0) :=
    sp_ndesPhaseCode (aEnc ℓ Pt) hw hwN (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl
      (by simp [boolLayA, layMaxK]; omega) 0 (by change 0 + 30 ≤ N₀; omega)
  have hsL := bhRespPairSer_len_le S ℓ w Pt (π := []) (by simp)
  have hsuf : SmallP N₀ (compResPairPC S ℓ w Pt hw FB room xMax lB tD tS dst).suf := by
    unfold compResPairPC
    rw [smallP_append, hdEq]
    exact ⟨sp_pairQLoadCode h15 hdst (by omega),
      sp_natSerSufS 2 (bhRespPairSer S ℓ w Pt []) _ h15 hwN (by omega)
        (sp_bhRespPairSer S ℓ w Pt [] (by omega) _ (by omega))⟩
  have hqf_des : QFree (ndesPhaseCode w (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial 0) :=
    (qfree_lit rfl).append ((qfree_nwP w _ _).append
      (((ndes w (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial).qfree _).append
        (qfree_lit rfl)))
  refine ⟨?_, ?_, by simp [compResPairPC], hqf_des.append (qfree_resQGlue FB),
    (qfree_pairQLoadCode dst 3).append (qfree_natSerSufS 2 (bhRespPairSer S ℓ w Pt []) _)⟩
  · simp only [compResPairPC, List.length_append,
      ndesPhaseCode_len_eq (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl,
      resQGlue_length, pairQLoadCode_length, natSerSufS_length, boolLayA_phaseDesLen]
    omega
  · rw [wideSum_of_smallP h15 hsuf, Nat.add_zero]
    unfold compResPairPC; dsimp only
    rw [wideSum_append, wideSum_of_smallP h15 hdes, zero_add, wideSum_resQGlue' h15]

/-- Upgrade `compResPairPC_size_wide` to `PCCaps N₀ cP pc` whenever `FB ≤ N₀`. -/
theorem pcCaps_of_resPair_wide {N₀ cP FB : ℕ} {pc : PhaseCode}
    (h15 : 15 ≤ N₀) (hFB : FB ≤ N₀)
    (hlen : pc.pre.length + pc.suf.length ≤ cP)
    (hw : wideSum N₀ pc.pre + wideSum N₀ pc.suf = 2 * wideBits N₀ (.const regFp FB))
    (hoffs : ∀ k ∈ pc.offs, k ≤ 2) :
    PCCaps N₀ cP pc := by
  have h0_fb : wideBits N₀ (.const regFp FB) = 0 :=
    Computational.Proofs.WordRAM.Compile.CodeSize.wideBits_eq_zero
      (Computational.Proofs.WordRAM.Compile.CodeSizeCompile.instrFieldsLe_of_smallF h15
        (by simp [SmallF]; omega))
  exact ⟨hlen, by rw [hw, h0_fb], fun k hk => le_trans (hoffs k hk) (by omega)⟩

end PhaseAssembly

/-! ## 4.5 `BlockTouched`, `DesSerOKT`/`DesSerOKGT`, `phaseProg_touched_where`, and `_strong` Phase Theorems -/

section TouchedSerializersAndPhases

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMStep RAMSnapshot RAMInstr
  RAMBinOp RAMCond Fits wordsFor packBits wordBits ramStep ramInstrPreCost ramStepWithin
  ramRunWithin ramLoad ramRunPhase)
open _root_.SignalPqxdh (Setup)
open _root_.ReductionDsl (Sig SigCodec Ty Env Ops Comp Iface atomicSig prefixCtxT)
open _root_.CryptoVerification.E2E.RAM (BhG bhGame PrefixCtx)
open Computational.Proofs.WordRAM.RamLib.Run (runIn ramRunWithin_zero ramRunWithin_succ)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt blockAt_append)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_data condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots Repr ValFitsW
  FrameDiscipline wireSpec wireEval AnsPred gsupp cellPtr)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerList (cellPtr_succ)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  straight_spec AgreeOn Repr_stable)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut haltSnap ramLoad_pc)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT regOut regLen regSt DesPre DesPost
  SerHaltPre SerHaltPost serPreCode stStoreCode pairLoadCode finLoadCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode phaseProg DesSerOK)
open Computational.Proofs.WordRAM.Compile.CompileCodec (frameDiscipline_mono blockAt_cons_right
  blockAt_whole)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_seq det_straight det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB rD
  fits_mono set_regs set_mem navFrom NavIn navFrom_append navIn_append navCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc iteC iteC_parts DetB.len_eq)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Native.Layout (encList)
open Computational.Proofs.WordRAM.Native.Code (loopC wrConst wrConst_length)
open Computational.Proofs.WordRAM.Native.LeafSpec (WrPre WrPost)
open Computational.Proofs.WordRAM.Native.BitsRdBase (wordsFor_mono wordsFor_le_self)
open Computational.Proofs.WordRAM.Native.BitsWr (lenR_ne loopC_parts wrConstOK)
open Computational.Proofs.WordRAM.Native.SerI (wrConstSeq wrConstSeq_length wrPre_mono
  wrPre_goto NSerI nserPrefixed nwSerPre nwSerPost nwSerPre_length nwSerCode nwSerPre_safe
  nwSerPre_facts nwSerPost_safe SerKeepN)
open Computational.Proofs.WordRAM.Native.PqQuerySer (flatSer)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (regLen_ge13)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (nserConst)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (NatSerHaltPre natSerSuf natSerSuf_length)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere supportWhere_subset_support)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (NSerPreS WrPostS NSerS
  nsersPrefixed nsersProd nsersOpt nsersSum nslPre nslB1 nslB2 nslPostR nslBody nslBody_length
  flatten_true_append_false nslTB loopT_nslTB nslInv nsersList noTblStk noTblSer SerFSPre
  nwSerCodeS nwSerCodeS_length wrPostS_of_wrPost wrPostS_trans wrPostS_data
  nserPreS_after_postS wrPre_after_postS NSerST nsersPrefixed_t nsersProd_t nsersOpt_t
  nsersSum_t nsersList_t noTblSer_t nwSerCodeS_touched)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow isSimpleAll
  InstrTouchedBelow InstrsTouchedBelow BlockTouched BlockExitsTouched simple_blockTouched
  simple_blockExitsTouched blockExitsTouched_of_det blockExitsTouched_seq_of_left)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (DetBT DetBT.of_detB_blockTouched
  detBT_vac detBT_straight detBT_seq detBT_ite_true detBT_ite_false detBT_point detBT_loopK
  navCode_instrsTouchedBelow)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (HaltOrExit outCfg runInOrHalt
  mem_supportWhere_runInOrHalt_inl_iff runIn_some_supportWhere_mono_T
  mem_ramRunWithin_split_runInOrHalt BlockHaltTouchedWhere blockExitsHaltTouchedWhere_of_det
  CompOKGHT GenOKCFHT)
open Computational.Proofs.WordRAM.Compile.Touched.Native (NSerIT wrConst_blockTouched wrConstSeq_detBT nserPrefixed_t nserUnit_t
  nserBool_t nserNat_t nserBase_t nserProd_t nserOpt_t nserSum_t nwSer_serFOKT_of)

/-! ### 1. `nserConst_t`, `flatSer_t`, `NSerST`, `noTblSer_t`, and `NSerSPT` -/

theorem nserConst_t {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (t : Ty S₀) (bs : List Bool) (π : List Bool) :
    NSerIT (nserConst (w := w) (enc := enc) h13 t bs π) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨_, h1⟩ := wrConstSeq_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 bs acc o hc
  exact (h1.mono (fun _ hc' => hc'.wrPre) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl)
    le_rfl).toBlockTouched

theorem flatSer_t {S₀ : Sig} [SigCodec S₀] {w : ℕ} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S₀) (ht : tyFlat t) (π : List Bool),
      NSerIT (flatSer (w := w) h13 t ht π)
  | .base b, _, π => nserBase_t h13 b π
  | .unit, _, π => nserUnit_t π
  | .bool, _, π => nserBool_t h13 π
  | .nat, _, π => nserNat_t h13 π
  | .opt t, ht, π => nserOpt_t h13 (flatSer_t h13 t ht (π ++ [false]))
  | .prod t u, ht, π =>
      nserProd_t h13 (flatSer_t h13 t ht.1 (π ++ [false])) (flatSer_t h13 u ht.2 (π ++ [true]))
  | .sum t u, ht, π =>
      nserSum_t h13 (flatSer_t h13 t ht.1 (π ++ [true])) (flatSer_t h13 u ht.2 (π ++ [true]))
  | .list _, ht, _ => ht.elim
  | .tbl _, ht, _ => ht.elim

theorem nsersRaiseStk_t {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {lenR : Fin numRegs} {stk stk' : ℕ} {t : Ty S₀} {π : List Bool} (hs : stk ≤ stk')
    {A : NSerS w enc lenR stk t π} (hA : NSerST A) :
    NSerST (nsersRaiseStk hs A) := by
  intro ι spec _ _ M p o hb H R v acc hc
  exact (hA (spec := spec) M p o hb H R v acc hc).mono
    (fun _ _ h => h.mono_stk hs) (fun _ _ _ => le_rfl)

theorem nsersConst_t {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {lenR : Fin numRegs} (stk : ℕ) (h13 : 13 ≤ lenR.val) (t : Ty S₀) (bs : List Bool)
    (π : List Bool) :
    NSerST (nsersConst (w := w) (enc := enc) stk h13 t bs π) :=
  nsersRaiseStk_t (Nat.zero_le stk) (CompQuerySer.NSerS.ofNSerI_t (nserConst_t h13 t bs π))

private theorem blockTouched_after_navSerS {S₀ : Sig} {w : ℕ}
    {enc : (b : S₀.Base) → S₀.den b → List Bool} {lenR : Fin numRegs} {stk : ℕ}
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    (h13 : 13 ≤ lenR.val) {hb H R : ℕ} {t : Ty S₀} {v : t.denote} {π acc : List Bool}
    {m o L : ℕ} (hnav : BlockAt p o (navCode π))
    (hrest : BlockExitsTouched (spec := spec) w M p (o + (navCode π).length) L
      (fun c => NSerPreS w enc lenR stk hb H R t v π acc m c ∧
        c.data.regs rX = navFrom c.data.mem R π)
      (fun c => c.data.regs rC + wordsFor w (acc.length + m))) :
    BlockTouched (spec := spec) w M p o ((navCode π).length + L)
      (NSerPreS w enc lenR stk hb H R t v π acc m)
      (fun c => c.data.regs rC + wordsFor w (acc.length + m)) := by
  have hSA := (det_straight (spec := spec) (w := w) (M := M) (p := p) (navCode π) o hnav).mono'
    (Pre' := NSerPreS w enc lenR stk hb H R t v π acc m) (Q' := fun _ _ => True)
    (fun _ hc => Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navCode_safe w H hc.fitsH π _
      hc.wrPre.one (hc.root ▸ hc.navIn))
    (fun _ _ _ q => q) le_rfl
  have hTA := simple_blockTouched (spec := spec) (w := w) (M := M) (p := p) (navCode π)
    (Pre := NSerPreS w enc lenR stk hb H R t v π acc m)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + m)) hnav
    (Computational.Proofs.WordRAM.Compile.Touched.MacroWord.navCode_isSimpleAll π)
    (fun _ _ hc => navCode_instrsTouchedBelow π hc.wrPre.one (hc.root ▸ hc.navIn)
      (by have := hc.hpStkLeC; omega))
  exact (blockExitsTouched_seq_of_left hSA hTA hrest
    (fun _ _ _ => le_rfl)
    (fun c _ _ hc _ ⟨e1, _⟩ => by
      subst e1
      have hd := Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navCode_data π c hc.wrPre.one
      exact ⟨CompQuerySer.nserPreS_after_nav h13 hc, by simp [hd]⟩)).toBlockTouched

theorem nsersBranch_t {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {t u : Ty S₀} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerS w enc lenR stk t (π ++ [true])} {B : NSerS w enc lenR stk u (π ++ [true])}
    (hA : NSerST A) (hB : NSerST B) :
    NSerST (nsersBranch h13 A B) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
  obtain ⟨hL, hite⟩ := blockAt_app
    (show BlockAt p (o + (navCode π).length)
      ([RAMInstr.load rT rX] ++ iteC (.eq rT rZ) (o + (navCode π).length + 1)
        (fun o' => B.code o') (fun o' => A.code o')) from hrest) rfl
  rw [Nat.add_assoc] at hite
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  set mBits : ℕ := match v with | .inl a => (A.bits a).length | .inr b => (B.bits b).length
  have hLoad := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.load rT rX] _
    (Pre := fun c => NSerPreS w enc lenR stk hb H R (.sum t u) v π acc mBits c ∧
      c.data.regs rX = navFrom c.data.mem R π)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + mBits)) hL
    (fun _ _ => by simp [SafeAll, Safe])
    (fun c ⟨hc', hX⟩ => by
      have hxH : navFrom c.data.mem R π + 2 ≤ H := by
        cases v <;> exact hc'.repr.2.2.1
      have hHC := hc'.hpStkLeC
      simp [InstrsTouchedBelow, InstrTouchedBelow, hX]; omega)) (rfl : _ = 1)
  have hLoadPre : ∀ c,
      NSerPreS w enc lenR stk hb H R (.sum t u) v π acc mBits c →
      c.data.regs rX = navFrom c.data.mem R π →
      NSerPreS w enc lenR stk hb H R (.sum t u) v π acc mBits (execs [RAMInstr.load rT rX] c) ∧
      (execs [RAMInstr.load rT rX] c).data.regs rT = c.data.mem (navFrom c.data.mem R π) := by
    intro c hc' hX
    have hneL : lenR ≠ rT := lenR_ne h13 (by decide)
    exact ⟨⟨⟨hc'.wrPre.wpos, by simp [exec, hc'.wrPre.one],
      by simp [exec, hc'.wrPre.zero], by simp [exec, hc'.wrPre.wr],
      by simpa [exec] using hc'.wrPre.words, by simp [exec, hneL, hc'.wrPre.len],
      by simpa [exec] using hc'.wrPre.fit⟩,
      by simp [exec, hc'.root], by simpa [exec] using hc'.hpStkLeC,
      by simpa [exec] using hc'.navIn, by simpa [exec] using hc'.repr⟩,
      by simp [exec, hX]⟩
  cases v with
  | inl a =>
      set oT := o + ((navCode π).length + [RAMInstr.load rT rX].length) + (B.code (o + ((navCode π).length + [RAMInstr.load rT rX].length) + 1)).length + 2
      obtain ⟨_, h2⟩ := hA.detBT (spec := spec) M p oT hb H R a acc hT
      have h2' := (DetBT.len_eq h2 (A.code_length oT).symm).mono
        (Pre' := NSerPreS w enc lenR stk hb H R (.sum t u) (.inl a) π acc (A.bits a).length)
        (fun c hc' => by
          obtain ⟨_, _, hxH, _, hr⟩ := hc'.repr
          exact ⟨hc'.wrPre, hc'.root, hc'.hpStkLeC,
            navIn_append _ _ _ _ true hc'.navIn (by simp; omega),
            by rw [navFrom_append]; simpa using hr⟩)
        (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) le_rfl
      have hI := detBT_ite_true (.eq rT rZ)
        (Pre := fun c => NSerPreS w enc lenR stk hb H R (.sum t u) (.inl a) π acc (A.bits a).length c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits a).length))
        hbr hj h2'
        (fun c _ ⟨hc', hT0⟩ => by
          have htag : c.data.mem (navFrom c.data.mem R π) = 0 := hc'.repr.2.2.2.1
          simp [condHolds, hT0, htag, hc'.wrPre.zero])
        (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _) (fun _ _ _ => le_rfl)
      have hLI := detBT_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => by simp [exec, mBits])
      exact blockTouched_after_navSerS h13 hnav (by
        simpa [nsersBranch, mBits] using
          (DetBT.len_eq hLI (len' := 1 + (B.len + 2 + A.len))
            (by simp [A.code_length, B.code_length])).toBlockExitsTouched)
  | inr b =>
      set oE := o + ((navCode π).length + [RAMInstr.load rT rX].length) + 1
      obtain ⟨_, h2⟩ := hB.detBT (spec := spec) M p oE hb H R b acc hE
      have h2' := (DetBT.len_eq h2 (B.code_length oE).symm).mono
        (Pre' := NSerPreS w enc lenR stk hb H R (.sum t u) (.inr b) π acc (B.bits b).length)
        (fun c hc' => by
          obtain ⟨_, _, hxH, _, hr⟩ := hc'.repr
          exact ⟨hc'.wrPre, hc'.root, hc'.hpStkLeC,
            navIn_append _ _ _ _ true hc'.navIn (by simp; omega),
            by rw [navFrom_append]; simpa using hr⟩)
        (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) le_rfl
      have hI := detBT_ite_false (.eq rT rZ)
        (Pre := fun c => NSerPreS w enc lenR stk hb H R (.sum t u) (.inr b) π acc (B.bits b).length c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + (B.bits b).length))
        hbr hj h2'
        (fun c _ ⟨hc', hT0⟩ => by
          have htag : c.data.mem (navFrom c.data.mem R π) = 1 := hc'.repr.2.2.2.1
          simp [condHolds, hT0, htag, hc'.wrPre.zero])
        (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _) (fun _ _ _ => le_rfl)
      have hLI := detBT_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => by simp [exec, mBits])
      exact blockTouched_after_navSerS h13 hnav (by
        simpa [nsersBranch, mBits] using
          (DetBT.len_eq hLI (len' := 1 + (B.len + 2 + A.len))
            (by simp [A.code_length, B.code_length])).toBlockExitsTouched)

/-- Touched-address sidecar predicate for guarded `NSerSP` serializer nodes. -/
@[expose] def NSerSPT {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {T : Ty S₀} {π : List Bool} {P : T.denote → Prop}
    (A : NSerSP w enc lenR stk T π P) : Prop :=
  ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : ℕ) (v : T.denote) (hv : P v) (acc : List Bool),
    BlockAt p o (A.code o) →
    BlockTouched (spec := spec) w M p o A.len
      (NSerPreS w enc lenR stk hb H R T v π acc (A.bits v hv).length)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits v hv).length))

theorem NSerSP.toNSerS_t {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {T : Ty S₀} {π : List Bool}
    {A : NSerSP w enc lenR stk T π (fun _ => True)} (hA : NSerSPT A) :
    NSerST A.toNSerS :=
  fun M p o hb H R v acc hc => hA M p o hb H R v trivial acc hc

theorem nsersSub_t {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {T subT : Ty S₀} {π : List Bool} {P : T.denote → Prop}
    (F : SubNav w enc T π P subT) {A : NSerS w enc lenR stk subT F.πs} (hA : NSerST A) :
    NSerSPT (nsersSub F A) := by
  intro ι spec _ _ M p o hb H R v hv acc hc
  refine (hA (spec := spec) M p o hb H R (F.proj v hv) acc hc).mono (fun c _ hc' => ?_)
    (fun _ _ _ => le_rfl)
  obtain ⟨hn', hr'⟩ := F.valid hb H c.data.mem R v hv hc'.navIn hc'.repr
  exact ⟨hc'.wrPre, hc'.root, hc'.hpStkLeC, hn', hr'⟩

theorem nsersCaseSub_t {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {T A B : Ty S₀} {π : List Bool} {P : T.denote → Prop}
    (h13 : 13 ≤ lenR.val) (F : SubNav w enc T π P (.sum A B))
    {onInl : NSerSP w enc lenR stk T π (fun v => DepAnd (P v) (fun hv => IsInl (F.proj v hv)))}
    {onInr : NSerSP w enc lenR stk T π (fun v => DepAnd (P v) (fun hv => IsInr (F.proj v hv)))}
    (hInl : NSerSPT onInl) (hInr : NSerSPT onInr) :
    NSerSPT (nsersCaseSub h13 F onInl onInr) := by
  intro ι spec _ _ M p o hb H R v hv acc hc
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
  obtain ⟨hL, hite⟩ := blockAt_app
    (show BlockAt p (o + (navCode F.πs).length)
      ([RAMInstr.load rT rX] ++ iteC (.eq rT rZ) (o + (navCode F.πs).length + 1)
        (fun o' => onInr.code o') (fun o' => onInl.code o')) from hrest) rfl
  rw [Nat.add_assoc] at hite
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  let outBits : List Bool :=
    sumDispatch (F.proj v hv) (fun hL0 => onInl.bits v ⟨hv, hL0⟩) (fun hR0 => onInr.bits v ⟨hv, hR0⟩)
  have hSubPre : ∀ c, NSerPreS w enc lenR stk hb H R T v π acc outBits.length c →
      NSerPreS w enc lenR stk hb H R (.sum A B) (F.proj v hv) F.πs acc outBits.length c := by
    intro c hc'
    obtain ⟨hn', hr'⟩ := F.valid hb H c.data.mem R v hv hc'.navIn hc'.repr
    exact ⟨hc'.wrPre, hc'.root, hc'.hpStkLeC, hn', hr'⟩
  have hNavBT := detBT_straight (spec := spec) (w := w) (M := M) (p := p) (navCode F.πs) o hnav
    (Pre := NSerPreS w enc lenR stk hb H R T v π acc outBits.length)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + outBits.length))
    (fun c hc' => by
      have hs := hSubPre c hc'
      exact Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navCode_safe w H hs.fitsH F.πs c
        hs.wrPre.one (hs.root ▸ hs.navIn))
    (fun c hc' => by
      have hs := hSubPre c hc'
      exact navCode_instrsTouchedBelow F.πs hs.wrPre.one (hs.root ▸ hs.navIn)
        (by have := hs.hpStkLeC; omega))
  have hNavPost : ∀ c, NSerPreS w enc lenR stk hb H R T v π acc outBits.length c →
      NSerPreS w enc lenR stk hb H R T v π acc outBits.length (execs (navCode F.πs) c) ∧
      (execs (navCode F.πs) c).data.regs rX =
        navFrom (execs (navCode F.πs) c).data.mem R F.πs := by
    intro c hc'
    have hd := Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navCode_data F.πs c hc'.wrPre.one
    have hneL : lenR ≠ rX := lenR_ne h13 (by decide)
    refine ⟨⟨⟨hc'.wrPre.wpos, by simp [hd, hc'.wrPre.one], by simp [hd, hc'.wrPre.zero],
      by simp [hd, hc'.wrPre.wr], by simp [hd]; exact hc'.wrPre.words,
      by simp [hd, hneL, hc'.wrPre.len], by simp [hd]; exact hc'.wrPre.fit⟩,
      by simp [hd, hc'.root], by simp [hd]; exact hc'.hpStkLeC,
      by simp [hd]; exact hc'.navIn, by simp [hd]; exact hc'.repr⟩,
      by simp [hd, hc'.root]⟩
  have hLoad := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.load rT rX] _ hL
    (Pre := fun c => NSerPreS w enc lenR stk hb H R T v π acc outBits.length c ∧
      c.data.regs rX = navFrom c.data.mem R F.πs)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + outBits.length))
    (fun _ _ => by simp [SafeAll, Safe])
    (fun c ⟨hc', hX⟩ => by
      have hs := hSubPre c hc'
      have hxH : navFrom c.data.mem R F.πs + 2 ≤ H := by
        have hrep := hs.repr; cases hfv0 : F.proj v hv <;> (rw [hfv0] at hrep; exact hrep.2.2.1)
      have hHC := hc'.hpStkLeC
      simp [InstrsTouchedBelow, InstrTouchedBelow, hX]; omega)) (rfl : _ = 1)
  have hLoadPre : ∀ c,
      NSerPreS w enc lenR stk hb H R T v π acc outBits.length c →
      c.data.regs rX = navFrom c.data.mem R F.πs →
      NSerPreS w enc lenR stk hb H R T v π acc outBits.length (execs [RAMInstr.load rT rX] c) ∧
      (execs [RAMInstr.load rT rX] c).data.regs rT = c.data.mem (navFrom c.data.mem R F.πs) := by
    intro c hc' hX
    have hneL : lenR ≠ rT := lenR_ne h13 (by decide)
    exact ⟨⟨⟨hc'.wrPre.wpos, by simp [exec, hc'.wrPre.one],
      by simp [exec, hc'.wrPre.zero], by simp [exec, hc'.wrPre.wr],
      by simpa [exec] using hc'.wrPre.words, by simp [exec, hneL, hc'.wrPre.len],
      by simpa [exec] using hc'.wrPre.fit⟩,
      by simp [exec, hc'.root], by simpa [exec] using hc'.hpStkLeC,
      by simpa [exec] using hc'.navIn, by simpa [exec] using hc'.repr⟩,
      by simp [exec, hX]⟩
  have hsplit : (∃ a, F.proj v hv = .inl a) ∨ (∃ b, F.proj v hv = .inr b) := by
    cases F.proj v hv with
    | inl a => exact Or.inl ⟨a, rfl⟩
    | inr b => exact Or.inr ⟨b, rfl⟩
  rcases hsplit with ⟨a, hfv⟩ | ⟨b, hfv⟩
  · have hvL : DepAnd (P v) (fun hv' => IsInl (F.proj v hv')) := ⟨hv, hfv ▸ trivial⟩
    have hout : outBits = onInl.bits v hvL := sumDispatch_inl hfv _ _
    set oT := o + ((navCode F.πs).length + [RAMInstr.load rT rX].length) + (onInr.code (o + ((navCode F.πs).length + [RAMInstr.load rT rX].length) + 1)).length + 2
    obtain ⟨g2, hd2⟩ := onInl.ok (spec := spec) M p oT hb H R v hvL acc hT
    have h2BT := (DetBT.len_eq (DetBT.of_detB_blockTouched hd2
      (hInl (spec := spec) M p oT hb H R v hvL acc hT)) (onInl.code_length oT).symm).mono
      (Pre' := NSerPreS w enc lenR stk hb H R T v π acc outBits.length)
      (B' := fun c => c.data.regs rC + wordsFor w (acc.length + outBits.length))
      (fun _ hc' => hout ▸ hc') (fun _ _ _ hq => hq)
      (fun _ _ _ => by rw [hout]) le_rfl
    have hI := detBT_ite_true (.eq rT rZ)
      (Pre := fun c => NSerPreS w enc lenR stk hb H R T v π acc outBits.length c ∧
        c.data.regs rT = c.data.mem (navFrom c.data.mem R F.πs))
      (B := fun c => c.data.regs rC + wordsFor w (acc.length + outBits.length))
      hbr hj h2BT
      (fun c _ ⟨hc', hT0⟩ => by
        have hs := hSubPre c hc'
        have hrep := hs.repr; rw [hfv] at hrep
        simp [condHolds, hT0, hrep.2.2.2.1, hc'.wrPre.zero])
      (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _) (fun _ _ _ => le_rfl)
    have hLI := DetBT.len_eq (detBT_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => by simp [exec]))
      (by simp [onInl.code_length, onInr.code_length] : _ = 1 + (onInr.len + 2 + onInl.len))
    have hAll := detBT_seq hNavBT hLI (fun c _ hc' _ => hNavPost c hc')
      (fun _ _ _ => le_rfl)
      (fun c _ hc' _ => by
        have hd := Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navCode_data F.πs c hc'.wrPre.one
        simp [hd])
    exact hAll.toBlockTouched
  · have hvR : DepAnd (P v) (fun hv' => IsInr (F.proj v hv')) := ⟨hv, hfv ▸ trivial⟩
    have hout : outBits = onInr.bits v hvR := sumDispatch_inr hfv _ _
    set oE := o + ((navCode F.πs).length + [RAMInstr.load rT rX].length) + 1
    obtain ⟨g2, hd2⟩ := onInr.ok (spec := spec) M p oE hb H R v hvR acc hE
    have h2BT := (DetBT.len_eq (DetBT.of_detB_blockTouched hd2
      (hInr (spec := spec) M p oE hb H R v hvR acc hE)) (onInr.code_length oE).symm).mono
      (Pre' := NSerPreS w enc lenR stk hb H R T v π acc outBits.length)
      (B' := fun c => c.data.regs rC + wordsFor w (acc.length + outBits.length))
      (fun _ hc' => hout ▸ hc') (fun _ _ _ hq => hq)
      (fun _ _ _ => by rw [hout]) le_rfl
    have hI := detBT_ite_false (.eq rT rZ)
      (Pre := fun c => NSerPreS w enc lenR stk hb H R T v π acc outBits.length c ∧
        c.data.regs rT = c.data.mem (navFrom c.data.mem R F.πs))
      (B := fun c => c.data.regs rC + wordsFor w (acc.length + outBits.length))
      hbr hj h2BT
      (fun c _ ⟨hc', hT0⟩ => by
        have hs := hSubPre c hc'
        have hrep := hs.repr; rw [hfv] at hrep
        simp [condHolds, hT0, hrep.2.2.2.1, hc'.wrPre.zero])
      (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _) (fun _ _ _ => le_rfl)
    have hLI := DetBT.len_eq (detBT_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => by simp [exec]))
      (by simp [onInl.code_length, onInr.code_length] : _ = 1 + (onInr.len + 2 + onInl.len))
    have hAll := detBT_seq hNavBT hLI (fun c _ hc' _ => hNavPost c hc')
      (fun _ _ _ => le_rfl)
      (fun c _ hc' _ => by
        have hd := Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navCode_data F.πs c hc'.wrPre.one
        simp [hd])
    exact hAll.toBlockTouched

theorem idxFlatArmS_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w idx : ℕ)
    (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t) {π : List Bool} :
    NSerST (idxFlatArmS (ℓ := ℓ) (Pt := Pt) w idx t ht (π := π)) :=
  nsersRaiseStk_t (Nat.zero_le 3)
    (CompQuerySer.NSerS.ofNSerI_t (nserPrefixed_t regLen_ge13 (BitCodec.encode idx)
      (flatSer_t regLen_ge13 t ht π)))

theorem dhSecretsArmS_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) {π : List Bool} :
    NSerST (dhSecretsArmS (ℓ := ℓ) (Pt := Pt) w (π := π)) :=
  nsersPrefixed_t regLen_ge13 (BitCodec.encode (9 : ℕ))
    (noTblSer_t regLen_ge13 (ReductionDsl.dhSecretsT (ℓ := ℓ) (Pt := Pt))
      ⟨trivial, trivial, trivial, trivial⟩ π)

theorem keyIndRSerFull_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool := []) :
    NSerST (keyIndRSerFull (ℓ := ℓ) (Pt := Pt) w π) :=
  nsersBranch_t regLen_ge13 (idxFlatArmS_t w 0 .unit trivial)
    (nsersBranch_t regLen_ge13 (idxFlatArmS_t w 1 (.prod (ReductionDsl.PB 32) (ReductionDsl.PB 32)) tyFlat_pb2A)
      (nsersBranch_t regLen_ge13 (idxFlatArmS_t w 2 (ReductionDsl.PB 32) trivial)
        (nsersBranch_t regLen_ge13 (idxFlatArmS_t w 3 (.prod (ReductionDsl.PB 32) (ReductionDsl.PB 32)) tyFlat_pb2A)
          (nsersBranch_t regLen_ge13 (idxFlatArmS_t w 4 (ReductionDsl.bundleT (ℓ := ℓ) (Pt := Pt)) tyFlat_bundleA)
            (nsersBranch_t regLen_ge13 (idxFlatArmS_t w 5 (ReductionDsl.hdrT (ℓ := ℓ) (Pt := Pt)) tyFlat_hdrA)
              (nsersBranch_t regLen_ge13 (idxFlatArmS_t w 6 (.prod (ReductionDsl.drKeyT (ℓ := ℓ) (Pt := Pt))
                (ReductionDsl.hdrT (ℓ := ℓ) (Pt := Pt))) ⟨tyFlat_drKeyA, tyFlat_hdrA⟩)
                (nsersBranch_t regLen_ge13 (idxFlatArmS_t w 7 .unit trivial)
                  (nsersBranch_t regLen_ge13 (idxFlatArmS_t w 8 (ReductionDsl.drKeyT (ℓ := ℓ) (Pt := Pt)) tyFlat_drKeyA)
                    (nsersBranch_t regLen_ge13 (dhSecretsArmS_t w)
                      (idxFlatArmS_t w 10 (ReductionDsl.PB 32) trivial))))))))))

theorem bhRespPairSer_t (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (π : List Bool := []) :
    NSerST (bhRespPairSer S ℓ w Pt π) := by
  unfold bhRespPairSer
  refine NSerSP.toNSerS_t (nsersCaseSub_t regLen_ge13 _ ?_ ?_)
  · refine nsersCaseSub_t regLen_ge13 _ ?_ ?_
    · refine nsersCaseSub_t regLen_ge13 _ ?_ ?_
      · refine nsersCaseSub_t regLen_ge13 _ ?_ ?_
        · exact nsersSub_t _ (keyIndRSerFull_t w _)
        · exact nsersSub_t _ (nsersConst_t 3 regLen_ge13 _ _ _)
      · exact nsersSub_t _ (nsersConst_t 3 regLen_ge13 _ _ _)
    · refine nsersCaseSub_t regLen_ge13 _ ?_ ?_
      · refine nsersCaseSub_t regLen_ge13 _ ?_ ?_
        · exact nsersSub_t _ (nsersConst_t 3 regLen_ge13 _ _ _)
        · exact nsersSub_t _ (nsersRaiseStk_t _ (noTblSer_t regLen_ge13 _ _ _))
      · exact nsersSub_t _ (nsersConst_t 3 regLen_ge13 _ _ _)
  · refine nsersCaseSub_t regLen_ge13 _ ?_ ?_
    · exact nsersSub_t _ (nsersConst_t 3 regLen_ge13 _ _ _)
    · refine nsersCaseSub_t regLen_ge13 _ ?_ ?_
      · exact nsersSub_t _ (nsersRaiseStk_t _ (noTblSer_t regLen_ge13 _ _ _))
      · refine nsersCaseSub_t regLen_ge13 _ ?_ ?_
        · exact nsersSub_t _ (nsersRaiseStk_t _ (noTblSer_t regLen_ge13 _ _ _))
        · refine nsersCaseSub_t regLen_ge13 _ ?_ ?_
          · exact nsersSub_t _ (nsersRaiseStk_t _ (noTblSer_t regLen_ge13 _ _ _))
          · refine nsersCaseSub_t regLen_ge13 _ ?_ ?_
            · exact nsersSub_t _ (nsersRaiseStk_t _ (noTblSer_t regLen_ge13 _ _ _))
            · exact nsersSub_t _ (nsersRaiseStk_t _ (noTblSer_t regLen_ge13 _ _ _))

theorem bhRespDirectSer_t (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (π : List Bool := []) :
    NSerST (bhRespDirectSer ℓ w Pt π) :=
  nsersBranch_t regLen_ge13
    (nsersBranch_t regLen_ge13 (keyIndRSerFull_t w _)
      (nsersRaiseStk_t _ (noTblSer_t regLen_ge13 _ _ _)))
    (nsersConst_t 3 regLen_ge13 _ _ _)

theorem sndPrefixCtxSer_t (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (π : List Bool) :
    NSerST (sndPrefixCtxSer S ℓ w Pt π) :=
  NSerSP.toNSerS_t (nsersSub_t _
    (nsersRaiseStk_t (Nat.zero_le 3)
      (CompQuerySer.NSerS.ofNSerI_t (flatSer_t regLen_ge13 (prefixCtxT (ℓ := ℓ) (Pt := Pt))
        ⟨trivial, trivial, trivial⟩ (π ++ [true])))))

theorem compPreSumSer_t (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] :
    NSerST (compPreSumSer S ℓ w Pt) :=
  nsersBranch_t regLen_ge13
    (nsersPrefixed_t regLen_ge13 [false] (bhRespPairSer_t S ℓ w Pt [true]))
    (nsersPrefixed_t regLen_ge13 [true] (sndPrefixCtxSer_t S ℓ w Pt [true]))

theorem unitSerA_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool := []) :
    NSerIT (unitSerA (ℓ := ℓ) (Pt := Pt) w π) :=
  nserUnit_t π

theorem boolSerA_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool := []) :
    NSerIT (boolSerA (ℓ := ℓ) (Pt := Pt) w π) :=
  flatSer_t regLen_ge13 .bool trivial π

theorem prefixCtxSerA_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) (π : List Bool := []) :
    NSerIT (prefixCtxSerA (ℓ := ℓ) (Pt := Pt) w π) :=
  flatSer_t regLen_ge13 (prefixCtxT (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial, trivial⟩ π

/-! ### 2. `nwSerCodeS_touched`, `natSerSuf_touched`, and `natSerSufS_touched` -/

/-- **`BlockTouched` for `natSerSuf S0 o`**: touches strictly `< c.data.regs regHp + tS`. -/
theorem natSerSuf_touched {S₀ : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (p : RAMProgram numRegs) (o HB Hm tS : ℕ) {St : Ty S₀}
    (S0 : NSerI w enc regLen St []) (hS0 : NSerIT S0) (Pser : St.denote → Prop)
    (htS : ∀ v, Pser v → 5 + S0.time v + 5 ≤ tS)
    (hblk : BlockAt p o (natSerSuf S0 o)) :
    BlockTouched (spec := spec) w M p o (natSerSuf S0 o).length
      (fun c => ∃ v, Pser v ∧ NatSerHaltPre w enc HB Hm tS St v c)
      (fun c => c.data.regs regHp + tS) := by
  have hpre : BlockAt p o serPreCode := hblk.left
  have hserB : BlockAt p (o + 2) (nwSerCode S0 regX (o + 2)) :=
    blockAt_cons_right hblk (by rfl : o + serPreCode.length = o + 2)
  have hS1 := block_mono (straight_spec (spec := spec) w M p serPreCode o hpre)
    (Pre' := fun c => ∃ v, Pser v ∧ NatSerHaltPre w enc HB Hm tS St v c)
    (fun _ _ _ => by simp [serPreCode, SafeAll, Safe]) (fun _ _ _ _ _ h => h) le_rfl
  have hT1 : BlockTouched (spec := spec) w M p o 2
      (fun c => ∃ v, Pser v ∧ NatSerHaltPre w enc HB Hm tS St v c)
      (fun c => c.data.regs regHp + tS) := by
    simpa only [show serPreCode.length = 2 from rfl] using
      simple_blockTouched serPreCode hpre rfl
        (fun _ _ _ => by simp [serPreCode, InstrsTouchedBelow, InstrTouchedBelow])
  have hT2 : BlockExitsTouched (spec := spec) w M p (o + 2) (5 + S0.len + 5)
      (fun d => ∃ v, Pser v ∧
        Computational.Proofs.WordRAM.Compile.Codec.SerFPre w enc HB regX regC
          (5 + S0.time v + 5) St v d)
      (fun d => d.data.regs regC + tS) := by
    intro Td d d' hpc ⟨v, hvP, hfp⟩ hd'
    have hFOKT := nwSer_serFOKT_of (spec := spec) hw regLen_ge13 S0 hS0 M p (o + 2) HB regX
      (Keep := SerKeepN regLen) (tS := fun u => 5 + S0.time u + 5)
      (Out := fun n ws u => ws = packBits w (S0.bits u) ∧ n = (S0.bits u).length)
      (fun _ h => h) (fun _ => le_rfl) (fun _ => ⟨rfl, rfl⟩) hserB
    obtain ⟨gS, hSpec⟩ := hFOKT.1 v
    have hd'_f := Computational.Proofs.WordRAM.Compile.Touched.Basic.runIn_some_mono_T w M p
      (o + 2) (o + 2 + (5 + S0.len + 5)) (le_max_left Td (d.time + (5 + S0.time v + 5))) d d' hd'
    rw [hSpec.run d ⟨hpc, hfp⟩ _ (le_max_right _ _)] at hd'_f
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hd'_f
    have hpc' := (hSpec.post d ⟨hpc, hfp⟩ d' (by rw [← hd'_f]; simp)).1.1
    have htb := hFOKT.2 v Td d d' ⟨hpc, hfp⟩ hd'
    exact ⟨by omega, htb.mono (by dsimp only; have := htS v hvP; omega)⟩
  have hSeq := (blockExitsTouched_seq_of_left hS1 hT1 hT2 (fun _ _ _ => le_rfl)
    (fun c d _ ⟨v, hvP, hr, _, hHm, hF⟩ _ hd => by
      subst hd
      have htv := htS v hvP
      have hdC : (execs serPreCode c).data.regs regC = c.data.regs regHp := rfl
      have hdX : (execs serPreCode c).data.regs regX = c.data.regs regX := rfl
      have hdHp : (execs serPreCode c).data.regs regHp = c.data.regs regHp := rfl
      have hdM : (execs serPreCode c).data.mem = c.data.mem := rfl
      refine ⟨⟨v, hvP, ?_, ?_, ?_⟩, ?_⟩
      · rw [hdHp, hdM, hdX]; exact hr
      · rw [hdHp, hdC]
      · rw [hdC]; exact fits_mono hF (by omega)
      · rw [hdC])).toBlockTouched
  rwa [natSerSuf_length, show 12 + S0.len = 2 + (5 + S0.len + 5) by omega]

/-- **`BlockTouched` for `natSerSufS extra S0 o`**: touches strictly `< c.data.regs regHp + tS`. -/
theorem natSerSufS_touched {S₀ : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (p : RAMProgram numRegs) (o extra stk HB Hm tS : ℕ) {St : Ty S₀}
    (S0 : NSerS w enc regLen stk St []) (hS0 : NSerST S0) (Pser : St.denote → Prop)
    (htS : ∀ v, Pser v → extra + stk + (5 + S0.time v + 5) ≤ tS)
    (hblk : BlockAt p o (natSerSufS extra S0 o)) :
    BlockTouched (spec := spec) w M p o (natSerSufS extra S0 o).length
      (fun c => ∃ v, Pser v ∧ NatSerHaltPreS w enc extra HB Hm tS St v c)
      (fun c => c.data.regs regHp + tS) := by
  have hpre : BlockAt p o (serPreOffCode (extra + stk)) := hblk.left
  have hserB : BlockAt p (o + 3) (nwSerCodeS S0 regX (o + 3)) :=
    blockAt_cons_right hblk (by simp)
  have hS1 := block_mono (straight_spec (spec := spec) w M p (serPreOffCode (extra + stk)) o hpre)
    (Pre' := fun c => ∃ v, Pser v ∧ NatSerHaltPreS w enc extra HB Hm tS St v c)
    (fun c _ ⟨v, hvP, _, _, hHm, hF⟩ => by
      have := htS v hvP
      exact serPreOffCode_safe w (extra + stk) c
        (fits_mono hF (by omega)) (fits_mono hF (by omega)))
    (fun _ _ _ _ _ h => h) le_rfl
  have hT1 : BlockTouched (spec := spec) w M p o 3
      (fun c => ∃ v, Pser v ∧ NatSerHaltPreS w enc extra HB Hm tS St v c)
      (fun c => c.data.regs regHp + tS) := by
    simpa only [show (serPreOffCode (extra + stk)).length = 3 from rfl] using
      simple_blockTouched (serPreOffCode (extra + stk)) hpre rfl
        (fun _ _ _ => by simp [serPreOffCode, InstrsTouchedBelow, InstrTouchedBelow])
  have hT2 : BlockExitsTouched (spec := spec) w M p (o + 3) (5 + S0.len + 5)
      (fun d => ∃ v, Pser v ∧
        SerFSPre w enc stk HB (d.data.regs regHp + extra) regX (5 + S0.time v + 5) St v d ∧
        d.data.regs regC = d.data.regs regHp + (extra + stk))
      (fun d => d.data.regs regHp + tS) := by
    intro Td d d' hpc ⟨v, hvP, hfp, hCeq⟩ hd'
    have hFOK := CompQuerySer.nwSer_serFSOK_of (spec := spec) hw regLen_ge13 S0 M p (o + 3)
      HB (d.data.regs regHp + extra) regX (Keep := SerKeepN regLen)
      (tS := fun u => 5 + S0.time u + 5)
      (Out := fun n ws u => ws = packBits w (S0.bits u) ∧ n = (S0.bits u).length)
      (fun _ h => h) (fun _ => le_rfl) (fun _ => ⟨rfl, rfl⟩) hserB v
    obtain ⟨gS, hSpec⟩ := hFOK
    have hTch := nwSerCodeS_touched (spec := spec) hw regLen_ge13 S0 hS0 M p (o + 3) HB
      (d.data.regs regHp + extra) regX (tS := fun u => 5 + S0.time u + 5) (fun _ => le_rfl) hserB v
    have hd'_f := Computational.Proofs.WordRAM.Compile.Touched.Basic.runIn_some_mono_T w M p
      (o + 3) (o + 3 + (5 + S0.len + 5)) (le_max_left Td (d.time + (5 + S0.time v + 5))) d d' hd'
    rw [hSpec.run d ⟨hpc, hfp⟩ _ (le_max_right _ _)] at hd'_f
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hd'_f
    have hpc' := (hSpec.post d ⟨hpc, hfp⟩ d' (by rw [← hd'_f]; simp)).1.1
    have htb := hTch Td d d' ⟨hpc, hfp⟩ hd'
    have hwf := wordsFor_le_self hw (S0.bits v).length
    have hbt := S0.bits_le_time v
    have htv := htS v hvP
    exact ⟨by omega, htb.mono (by dsimp only; rw [hCeq]; omega)⟩
  have hSeq := (blockExitsTouched_seq_of_left hS1 hT1 hT2 (fun _ _ _ => le_rfl)
    (fun c d _ ⟨v, hvP, hr, _, hHm, hF⟩ _ hd => by
      subst hd
      obtain ⟨_, eC, eHp, _, _, eX, eM⟩ := serPreOffCode_exec (extra + stk) c
      have htv := htS v hvP
      refine ⟨⟨v, hvP, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
      · rw [eHp, eM, eX]; exact hr
      · rw [eHp, eC]; omega
      · rw [eC]; exact fits_mono hF (by omega)
      · rw [eC, eHp]
      · rw [eHp])).toBlockTouched
  rwa [natSerSufS_length, show 13 + S0.len = 3 + (5 + S0.len + 5) by omega]

end TouchedSerializersAndPhases

section DeserializerAndPhaseTouched

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMMacros RAMProgram RAMCfg RAMData RAMStep
  RAMSnapshot RAMInstr RAMBinOp RAMCond Fits wordsFor packBits wordBits writeWords ramStep
  ramInstrPreCost ramStepWithin ramRunWithin ramLoad ramRunPhase WireCodec nativeWire ShortAnsAt
  specAnsAt restrictAnsAt supportAnsAt)
open _root_.SignalPqxdh (Setup)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface CostedReduction TwoStageCostedReduction
  atomicSig B BV512 PlainT prefixCtxT)
open _root_.CryptoVerification.E2E.RAM (BhG bhGame PrefixCtx kindWire kindWireN prefixWire)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bool)
open Computational.Proofs.WordRAM.RamLib.Run (runIn ramRunWithin_zero ramRunWithin_succ)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt blockAt_append)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_data condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots Repr ValFitsW
  FrameRepr FrameDiscipline EnvFitsW wireSpec wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll straight_spec AgreeOn
  Repr_transfer Repr_stable execs_pc)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono det_seq)
open Computational.Proofs.WordRAM.Compile.Compose (FramePre.mono_head)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut haltSnap ramLoad_pc)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT regOut regLen regSt DesOK DesPre
  DesPost SerHaltPost serPreCode stStoreCode stStoreCode_safe desStore_facts pairLoadCode
  pairLoadCode_exec pairLoadCode_safe finLoadCode finLoadCode_exec finLoadCode_safe InvN Hmax
  LayoutOK InOK loadCfg ramLoad_eq writeWords_input_lt writeWords_input_ge blockSpec_choose
  det_post Repr_valFitsW)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode phaseProg DesSerOK)
open Computational.Proofs.WordRAM.Compile.CompileCodec (frameDiscipline_mono blockAt_cons_right
  blockAt_whole)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (DesSerOKV desSerOK_of_V desSerOKG_of_V
  cdLoadCode cdLoadCode_exec cdLoadCode_safe resGlue resGlue_exec resGlue_safe finGlue finGlue_exec
  finGlue_safe upd2_apply upd3_apply splitCode store3Code Inv1N Inv2N InvPN)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB rD
  fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC iteC_parts DetB.len_eq)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (desRestoreR desRestoreR_safe desProdP1
  desProdP1_facts desProdP1_safe desProdP2 desProdP2_facts desProdP2_safe desSumArmP
  desSumArmP_facts)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc LayOK)
open Computational.Proofs.WordRAM.Native.Code (rdFix rdFix_length rdNat rdNat_length)
open Computational.Proofs.WordRAM.Native.LeafSpec (rdNatT)
open Computational.Proofs.WordRAM.Native.BitsRdBase (wordsFor_le_self)
open Computational.Proofs.WordRAM.Native.BitsRd (rdNatOK)
open Computational.Proofs.WordRAM.Native.DesI (nscr_ne NDesPre NDesPost bitsAt_frame rdPre_of
  leafQ_of_rd)
open Computational.Proofs.WordRAM.Native.Des (LayW ndes)
open Computational.Proofs.WordRAM.Native.DesFOKN (div_le_wordsFor nwP nwP_length nwP_facts
  nwP_safe bitsAt_norm)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListLay laySlope layConst ndesSlopeTD
  desPrologueN desPrologueN_length ndesPhaseCode nwRegs_regC_rZ ndesPhase_desOK
  ndes_slope_cost)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (lawful_unit nativeWire_decodeOut_encode
  valFitsW_of_noNatList regLen_ge13)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (NatWidthOK NatSerHaltPre natSerSuf
  natSerSuf_length natDesLen ndesPhaseCode_len_natDesLen natDesLen_eq natInitPC natFinishPC natCdPC
  natFin2PC unpackWords_writeWords_packBits)
open Computational.Proofs.WordRAM.Native.SerI (NSerI SerKeepN nwSer_serFOK)
open Computational.Proofs.WordRAM.Native.SessLay (aFrame sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (NSerS NSerST)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere implWhere
  supportWhere_eq_support_simulateQ supportWhere_subset_support)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow isSimpleAll InstrTouchedBelow
  InstrsTouchedBelow BlockTouched BlockExitsTouched simple_blockTouched simple_blockExitsTouched
  blockExitsTouched_of_det touchedBelow_of_det blockExitsTouched_seq_of_left)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (DetBT DetBT.of_detB_blockTouched
  detBT_straight detBT_seq detBT_ite_true detBT_ite_false detBT_point)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (mem_supportWhere_runInOrHalt_inl_iff
  runIn_some_supportWhere_mono_T mem_ramRunWithin_split_runInOrHalt BlockHaltTouchedWhere
  blockExitsHaltTouchedWhere_of_det CompOKGHT GenOKCFHT)
open Computational.Proofs.WordRAM.Compile.Touched.Native (NSerIT rdNat_blockTouched leaf_blockTouched arm_coreQ_BT tag_read_BT ndes_t)

/-! ### 2. Deserializer `BlockTouched`: `ndesPhaseCode_touched` and `bhQueryDesCode_touched` -/

private theorem ndesNatShift_touched {S₀ : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w k : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} (hk : k < w)
    {M : RAMMacros} {p : RAMProgram numRegs} (o v : ℕ)
    (hc : BlockAt p o ((ndesNatShift (S₀ := S₀) w k).code o)) :
    BlockTouched (spec := spec) w M p o 53 (NDesPre w (BitCodec.encode v) 0)
      (fun c => c.data.regs regHp + 0) := by
  simp only [ndesNatShift] at hc
  have hb52 : (rdNat o ++ clampShiftRegCode k).length = 52 := by
    simp [rdNat_length, clampShiftRegCode]
  obtain ⟨hb, _⟩ := blockAt_app hc hb52
  obtain ⟨hbR, hbC⟩ := blockAt_app hb (rdNat_length o)
  obtain ⟨gR, hRd⟩ := rdNatOK (spec := spec) (w := w) (M := M) (p := p) o v hbR
  have hRt := rdNat_blockTouched (spec := spec) (w := w) (M := M) (p := p) v o hbR
  have hRBT := (DetBT.len_eq (DetBT.of_detB_blockTouched hRd hRt) (rdNat_length o)).mono
    (Pre' := NDesPre w (BitCodec.encode v) 0)
    (B' := fun c => c.data.regs regHp + 0)
    (fun _ hpre => rdPre_of hpre)
    (fun _ _ _ hq => hq)
    (fun _ _ hpre => by have := hpre.sR; have := hpre.Rhp; omega) le_rfl
  have hCBT := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    (clampShiftRegCode k) (o + 48) hbC
    (Pre := fun c => c.data.regs rONE = 1) (B := fun _ => 0)
    (fun c h1 => clampShiftRegCode_safe hk c h1)
    (fun _ _ => by simp [clampShiftRegCode, InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 4)
  have hf2k : Fits w (2 ^ k) := Nat.pow_lt_pow_right (by decide) hk
  have hv' : Fits w (min v (2 ^ k)) := fits_mono hf2k (Nat.min_le_right v (2 ^ k))
  have hcapLe : 2 ^ k ≤ 2 ^ w - 1 := Nat.le_sub_one_of_lt hf2k
  have hRC := (detBT_seq hRBT hCBT
    (fun _ _ hpre hpost =>
      (hpost.2.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hpre.one)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ _ => Nat.zero_le _)).mono
    (fun _ h => h)
    (fun c _ hpre ⟨hq, _⟩ => by
      obtain ⟨hN, hSB, hM, hRg⟩ := hq
      have h1' : (gR c).data.regs rONE = 1 :=
        (hRg rONE (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hpre.one
      obtain ⟨hNc, hMc, hRgc⟩ := clampShiftRegCode_facts k (gR c) h1'
      have hmin : min (min v (2 ^ w - 1)) (2 ^ k) = min v (2 ^ k) := by
        rw [Nat.min_assoc, Nat.min_eq_right hcapLe]
      exact leafQ_of_rd (w := w) (enc := enc) (t := .nat) (min v (2 ^ k)) _ _
        (fun _ _ _ => ⟨rfl, hv'⟩) c _
        ⟨by rw [hNc, hN, hmin],
         by rw [hRgc rSB (by decide) (by decide) (by decide), hSB],
         by rw [hMc, hM],
         fun i d1 d2 d3 d4 d5 d6 => by
           rw [hRgc i d4 d1 d5, hRg i d1 d2 d3 d4 d5 d6]⟩)
    (fun _ _ _ => le_rfl) le_rfl
  exact leaf_blockTouched (enc := enc) (t := .nat) (min v (2 ^ k)) (BitCodec.encode v) 0
    (rdNatT v + 4) 52 rN (rdNat o ++ clampShiftRegCode k) hb52 o hRC hc

private theorem wrapInlCap_touched {S₀ : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {M : RAMMacros} {p : RAMProgram numRegs}
    {t : Ty S₀} (u : Ty S₀) (A : DesNode w t) (o nA tA : ℕ) (bs : List Bool) (a : t.denote)
    (hc : BlockAt p o ((wrapInlCap u A).code o))
    (hAd : ∃ gA, DetB (spec := spec) w M p (o + 7) A.len (NDesPre w bs nA) gA
      (NDesPost w enc t a bs nA) tA)
    (hAt : BlockTouched (spec := spec) w M p (o + 7) A.len (NDesPre w bs nA)
      (fun c => c.data.regs regHp + nA)) :
    BlockTouched (spec := spec) w M p o (wrapInlCap u A).len
      (NDesPre w bs (3 + nA)) (fun c => c.data.regs regHp + (3 + nA)) := by
  simp only [wrapInlCap] at hc ⊢
  obtain ⟨hPb, hrest⟩ := blockAt_app hc (by rfl : (desSumArmP rZ).length = 7)
  obtain ⟨_, hRb⟩ := blockAt_app hrest (A.code_length _)
  obtain ⟨gA, hgA⟩ := hAd
  have hABT := DetBT.of_detB_blockTouched hgA hAt
  have hDet : ∃ g, DetBT (spec := spec) w M p o (7 + (A.len + 2))
      (NDesPre w bs (3 + nA)) g (fun _ _ => True) (7 + (tA + 2))
      (fun c => c.data.regs regHp + (3 + nA)) := by
    refine detBT_point _ _ _ (fun c0 _ hpre => ?_)
    have h1 := hpre.one
    have hz := hpre.zero
    have hfit := hpre.fitH
    have hRhp := hpre.Rhp
    obtain ⟨mP, rPR, rPHp, rPo⟩ := desSumArmP_facts rZ (Or.inl rfl) c0 h1
    rw [hz] at mP
    have hsafeP : SafeAll w (desSumArmP rZ) c0 := by
      simp +decide [desSumArmP, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1]
      exact ⟨fits_mono hfit (by omega), fits_mono hfit (by omega), fits_mono hfit (by omega)⟩
    have htchP : InstrsTouchedBelow (c0.data.regs regHp + (1 + 2 + nA)) (desSumArmP rZ) c0 := by
      simp +decide [desSumArmP, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
        RAMBinOp.eval, h1]
      omega
    obtain ⟨gE, hE⟩ := arm_coreQ_BT (spec := spec) (M := M) (p := p) (enc := enc)
      (Q := fun _ => True) a [] bs nA A.len tA gA (desSumArmP rZ) 7 1 o c0 c0 rfl hPb
      (hABT.mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ _ => le_rfl) le_rfl)
      hRb (by simpa [show 1 + 2 + nA = 3 + nA by omega] using hpre)
      hsafeP htchP (by omega) (by omega)
      (by rw [rPo rSB (by decide) (by decide) (by decide) (by decide)]; rfl)
      (fun i hi hR' hh => rPo i hR' (nscr_ne hi).2.1 (nscr_ne hi).2.2.2.2.1 hh)
      (fun x hx hout => by
        rw [mP, Function.update_of_ne (by rcases hout with h | h <;> omega),
          Function.update_of_ne (by rcases hout with h | h <;> omega), Function.update_of_ne hx])
      trivial
    exact ⟨gE, hE.mono (fun _ h => h) (fun _ _ _ _ _ => trivial)
      (fun _ _ _ => by omega) le_rfl⟩
  obtain ⟨_, hg⟩ := hDet
  exact hg.toBlockTouched

private theorem wrapInrCap_touched {S₀ : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {M : RAMMacros} {p : RAMProgram numRegs}
    (t : Ty S₀) {u : Ty S₀} (B : DesNode w u) (o nB tB : ℕ) (bs : List Bool) (b : u.denote)
    (hc : BlockAt p o ((wrapInrCap t B).code o))
    (hBd : ∃ gB, DetB (spec := spec) w M p (o + 7) B.len (NDesPre w bs nB) gB
      (NDesPost w enc u b bs nB) tB)
    (hBt : BlockTouched (spec := spec) w M p (o + 7) B.len (NDesPre w bs nB)
      (fun c => c.data.regs regHp + nB)) :
    BlockTouched (spec := spec) w M p o (wrapInrCap t B).len
      (NDesPre w bs (3 + nB)) (fun c => c.data.regs regHp + (3 + nB)) := by
  simp only [wrapInrCap] at hc ⊢
  obtain ⟨hPb, hrest⟩ := blockAt_app hc (by rfl : (desSumArmP rONE).length = 7)
  obtain ⟨_, hRb⟩ := blockAt_app hrest (B.code_length _)
  obtain ⟨gB, hgB⟩ := hBd
  have hBBT := DetBT.of_detB_blockTouched hgB hBt
  have hDet : ∃ g, DetBT (spec := spec) w M p o (7 + (B.len + 2))
      (NDesPre w bs (3 + nB)) g (fun _ _ => True) (7 + (tB + 2))
      (fun c => c.data.regs regHp + (3 + nB)) := by
    refine detBT_point _ _ _ (fun c0 _ hpre => ?_)
    have h1 := hpre.one
    have hfit := hpre.fitH
    have hRhp := hpre.Rhp
    obtain ⟨mP, rPR, rPHp, rPo⟩ := desSumArmP_facts rONE (Or.inr rfl) c0 h1
    rw [h1] at mP
    have hsafeP : SafeAll w (desSumArmP rONE) c0 := by
      simp +decide [desSumArmP, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1]
      exact ⟨fits_mono hfit (by omega), fits_mono hfit (by omega), fits_mono hfit (by omega)⟩
    have htchP : InstrsTouchedBelow (c0.data.regs regHp + (1 + 2 + nB)) (desSumArmP rONE) c0 := by
      simp +decide [desSumArmP, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
        RAMBinOp.eval, h1]
      omega
    obtain ⟨gE, hE⟩ := arm_coreQ_BT (spec := spec) (M := M) (p := p) (enc := enc)
      (Q := fun _ => True) b [] bs nB B.len tB gB (desSumArmP rONE) 7 1 o c0 c0 rfl hPb
      (hBBT.mono (fun _ h => h.1) (fun _ _ _ h => h) (fun _ _ _ => le_rfl) le_rfl)
      hRb (by simpa [show 1 + 2 + nB = 3 + nB by omega] using hpre)
      hsafeP htchP (by omega) (by omega)
      (by rw [rPo rSB (by decide) (by decide) (by decide) (by decide)]; rfl)
      (fun i hi hR' hh => rPo i hR' (nscr_ne hi).2.1 (nscr_ne hi).2.2.2.2.1 hh)
      (fun x hx hout => by
        rw [mP, Function.update_of_ne (by rcases hout with h | h <;> omega),
          Function.update_of_ne (by rcases hout with h | h <;> omega), Function.update_of_ne hx])
      trivial
    exact ⟨gE, hE.mono (fun _ h => h) (fun _ _ _ _ _ => trivial)
      (fun _ _ _ => by omega) le_rfl⟩
  obtain ⟨_, hg⟩ := hDet
  exact hg.toBlockTouched

private theorem branchBitCap_touched_false {S₀ : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {M : RAMMacros} {p : RAMProgram numRegs}
    {t : Ty S₀} (onFalse onTrue : DesNode w t) (o nF tF : ℕ) (bs : List Bool) (v : t.denote)
    (hc : BlockAt p o ((branchBitCap onFalse onTrue).code o))
    (hFd : BlockAt p (o + 16 + onTrue.len + 2) (onFalse.code (o + 16 + onTrue.len + 2)) →
      ∃ gF, DetB (spec := spec) w M p (o + 16 + onTrue.len + 2) onFalse.len
        (NDesPre w bs nF) gF (NDesPost w enc t v bs nF) tF)
    (hFt : BlockAt p (o + 16 + onTrue.len + 2) (onFalse.code (o + 16 + onTrue.len + 2)) →
      BlockTouched (spec := spec) w M p (o + 16 + onTrue.len + 2) onFalse.len
        (NDesPre w bs nF) (fun c => c.data.regs regHp + nF)) :
    BlockTouched (spec := spec) w M p o (branchBitCap onFalse onTrue).len
      (NDesPre w (false :: bs) nF) (fun c => c.data.regs regHp + nF) := by
  simp only [branchBitCap] at hc ⊢
  obtain ⟨hRd, hI⟩ := blockAt_app hc (rdFix_length 1 o)
  obtain ⟨hbr, hj, _, hT⟩ := iteC_parts (p := p) hI
  simp only [onTrue.code_length, onFalse.code_length] at hbr hj hT
  obtain ⟨gF, hgF⟩ := hFd hT
  have hFBT := DetBT.of_detB_blockTouched hgF (hFt hT)
  have hDet : ∃ g, DetBT (spec := spec) w M p o (16 + (onTrue.len + 2 + onFalse.len))
      (NDesPre w (false :: bs) nF) g (fun _ _ => True) ((16 * 1 + 8) + (tF + 2))
      (fun c => c.data.regs regHp + nF) := by
    refine detBT_point _ _ _ (fun c0 hpc hpre => ?_)
    obtain ⟨g0, hD0T, _, r1N, r1SB, m1, r1o⟩ :=
      tag_read_BT (spec := spec) (M := M) (p := p) false bs nF o c0 hpc hpre hRd
    let c1 := g0 c0
    have h1Z : c1.data.regs rZ = 0 := (r1o rZ (by decide)).trans hpre.zero
    have hpreF : NDesPre w bs nF (goto c1 (o + 16 + onTrue.len + 2)) := by
      refine ⟨hpre.wpos, (r1o rONE (by decide)).trans hpre.one, h1Z,
        (r1o rWR (by decide)).trans hpre.wr, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [c1, goto_data, m1, r1o rC (by decide), r1SB]
        exact ((Computational.Proofs.WordRAM.Native.Bits.bitsAt_append (xs := [false])
          (ys := bs)).mp hpre.bits).2
      · simp only [c1, goto_data, r1o rC (by decide), r1SB, r1o rR (by decide)]
        have hsr := hpre.sR; simp only [List.length_cons] at hsr
        rw [show c0.data.regs rSB + 1 + bs.length = c0.data.regs rSB + (bs.length + 1) by omega]
        exact hsr
      · simp only [c1, goto_data, r1o rR (by decide), r1o regHp (by decide)]; exact hpre.Rhp
      · simp only [c1, goto_data, r1o rC (by decide), r1SB]
        exact fits_mono hpre.fitS (by simp only [List.length_cons]; omega)
      · simp only [c1, goto_data, r1o regHp (by decide)]
        exact fits_mono hpre.fitH (by simp only [List.length_cons]; omega)
    have hI2 := detBT_ite_true (.eq rN rZ) (Pre := fun c => c = c1)
      (B := fun _ => c0.data.regs regHp + nF) hbr hj hFBT
      (fun c _ ec => by subst c; simp [c1, condHolds, r1N, h1Z])
      (fun c _ ec => by subst c; exact hpreF)
      (fun c _ ec => by subst c; simp [c1, goto_data, r1o regHp (by decide)])
    have h01 := detBT_seq hD0T hI2 (fun _ _ ec _ => by rw [ec])
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    exact ⟨_, h01.mono (fun _ h => h) (fun _ _ _ _ _ => trivial) (fun _ _ _ => le_rfl) le_rfl⟩
  obtain ⟨_, hg⟩ := hDet
  exact hg.toBlockTouched

private theorem branchBitCap_touched_true {S₀ : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {M : RAMMacros} {p : RAMProgram numRegs}
    {t : Ty S₀} (onFalse onTrue : DesNode w t) (o nT tT : ℕ) (bs : List Bool) (v : t.denote)
    (hc : BlockAt p o ((branchBitCap onFalse onTrue).code o))
    (hTd : BlockAt p (o + 16 + 1) (onTrue.code (o + 16 + 1)) →
      ∃ gT, DetB (spec := spec) w M p (o + 16 + 1) onTrue.len
        (NDesPre w bs nT) gT (NDesPost w enc t v bs nT) tT)
    (hTt : BlockAt p (o + 16 + 1) (onTrue.code (o + 16 + 1)) →
      BlockTouched (spec := spec) w M p (o + 16 + 1) onTrue.len
        (NDesPre w bs nT) (fun c => c.data.regs regHp + nT)) :
    BlockTouched (spec := spec) w M p o (branchBitCap onFalse onTrue).len
      (NDesPre w (true :: bs) nT) (fun c => c.data.regs regHp + nT) := by
  simp only [branchBitCap] at hc ⊢
  obtain ⟨hRd, hI⟩ := blockAt_app hc (rdFix_length 1 o)
  obtain ⟨hbr, hj, hE, _⟩ := iteC_parts (p := p) hI
  simp only [onTrue.code_length, onFalse.code_length] at hbr hj hE
  obtain ⟨gT, hgT⟩ := hTd hE
  have hTBT := DetBT.of_detB_blockTouched hgT (hTt hE)
  have hDet : ∃ g, DetBT (spec := spec) w M p o (16 + (onTrue.len + 2 + onFalse.len))
      (NDesPre w (true :: bs) nT) g (fun _ _ => True) ((16 * 1 + 8) + (tT + 2))
      (fun c => c.data.regs regHp + nT) := by
    refine detBT_point _ _ _ (fun c0 hpc hpre => ?_)
    obtain ⟨g0, hD0T, _, r1N, r1SB, m1, r1o⟩ :=
      tag_read_BT (spec := spec) (M := M) (p := p) true bs nT o c0 hpc hpre hRd
    let c1 := g0 c0
    have h1Z : c1.data.regs rZ = 0 := (r1o rZ (by decide)).trans hpre.zero
    have hpreT : NDesPre w bs nT (goto c1 (o + 16 + 1)) := by
      refine ⟨hpre.wpos, (r1o rONE (by decide)).trans hpre.one, h1Z,
        (r1o rWR (by decide)).trans hpre.wr, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [c1, goto_data, m1, r1o rC (by decide), r1SB]
        exact ((Computational.Proofs.WordRAM.Native.Bits.bitsAt_append (xs := [true])
          (ys := bs)).mp hpre.bits).2
      · simp only [c1, goto_data, r1o rC (by decide), r1SB, r1o rR (by decide)]
        have hsr := hpre.sR; simp only [List.length_cons] at hsr
        rw [show c0.data.regs rSB + 1 + bs.length = c0.data.regs rSB + (bs.length + 1) by omega]
        exact hsr
      · simp only [c1, goto_data, r1o rR (by decide), r1o regHp (by decide)]; exact hpre.Rhp
      · simp only [c1, goto_data, r1o rC (by decide), r1SB]
        exact fits_mono hpre.fitS (by simp only [List.length_cons]; omega)
      · simp only [c1, goto_data, r1o regHp (by decide)]
        exact fits_mono hpre.fitH (by simp only [List.length_cons]; omega)
    have hI2 := detBT_ite_false (.eq rN rZ) (Pre := fun c => c = c1)
      (B := fun _ => c0.data.regs regHp + nT) hbr hj hTBT
      (fun c _ ec => by subst c; simp [c1, condHolds, r1N, h1Z])
      (fun c _ ec => by subst c; exact hpreT)
      (fun c _ ec => by subst c; simp [c1, goto_data, r1o regHp (by decide)])
    have h01 := detBT_seq hD0T hI2 (fun _ _ ec _ => by rw [ec])
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    exact ⟨_, h01.mono (fun _ h => h) (fun _ _ _ _ _ => trivial) (fun _ _ _ => le_rfl) le_rfl⟩
  obtain ⟨_, hg⟩ := hDet
  exact hg.toBlockTouched

private theorem desProdNode_touched_core {S₀ : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {M : RAMMacros} {p : RAMProgram numRegs} {t u : Ty S₀}
    (v1 : t.denote) (v2 : u.denote) (bs1 bs2 : List Bool) (n1 n2 lA lB t1 t2 o : ℕ)
    (gA gB : RAMCfg numRegs → RAMCfg numRegs)
    (hAd : DetBT (spec := spec) w M p (o + 6) lA (NDesPre w bs1 n1) gA
      (NDesPost w enc t v1 bs1 n1) t1 (fun c => c.data.regs regHp + n1))
    (hBd : DetBT (spec := spec) w M p (o + 6 + lA + 1) lB (NDesPre w bs2 n2) gB
      (NDesPost w enc u v2 bs2 n2) t2 (fun c => c.data.regs regHp + n2))
    (hP1 : BlockAt p o desProdP1)
    (hP2 : BlockAt p (o + 6 + lA) desProdP2)
    (hP3 : BlockAt p (o + 6 + lA + 1 + lB) desRestoreR) :
    BlockTouched (spec := spec) w M p o (6 + lA + 1 + lB + 2)
      (NDesPre w (bs1 ++ bs2) (3 + n1 + n2))
      (fun c => c.data.regs regHp + (3 + n1 + n2)) := by
  have hP : ∃ g, DetBT (spec := spec) w M p o (6 + (lA + (1 + (lB + 2))))
      (NDesPre w (bs1 ++ bs2) (3 + n1 + n2)) g (fun _ _ => True)
      (6 + (t1 + (1 + (t2 + 2))))
      (fun c => c.data.regs regHp + (3 + n1 + n2)) := by
    refine detBT_point _ _ _ (fun c0 hpc hpre => ?_)
    set B₀ := c0.data.regs regHp + (3 + n1 + n2) with hB₀
    obtain ⟨hw, h1, h0, hwr, hbits, hsR, hRhp, hfitS, hfitH⟩ := hpre
    obtain ⟨hb1, hb2⟩ := Computational.Proofs.WordRAM.Native.Bits.bitsAt_append.mp hbits
    simp only [List.length_append] at hsR hfitS hfitH
    have hdiv1 : (c0.data.regs rSB + bs1.length) / w ≤
        (c0.data.regs rSB + (bs1.length + bs2.length)) / w := Nat.div_le_div_right (by omega)
    set c1 := execs desProdP1 c0 with hc1
    obtain ⟨m1, r1R, r1Hp, r1o⟩ := desProdP1_facts c0 h1
    have hD1 := detBT_straight (spec := spec) (w := w) (M := M) (p := p) desProdP1 o
      (Pre := fun c => c = c0) (B := fun _ => B₀) hP1
      (fun c ec => ec ▸ desProdP1_safe c0 h1 (fits_mono hfitH (by omega)))
      (fun c ec => by
        subst c
        simp +decide [desProdP1, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
          RAMBinOp.eval, h1]
        simp only [hB₀]; omega)
    have hpc1 : c1.pc = o + 6 := by rw [hc1, execs_pc, hpc]; rfl
    have r1o' : ∀ i, ¬ Computational.Proofs.WordRAM.Native.DesI.NScratch i →
        i ≠ rR → i ≠ regHp → c1.data.regs i = c0.data.regs i :=
      fun i hi hR hh => r1o i hR (nscr_ne hi).2.1 hh
    have r1C := r1o' rC (by decide) (by decide) (by decide)
    have r1SB : c1.data.regs rSB = c0.data.regs rSB := r1o rSB (by decide) (by decide) (by decide)
    have hm1 : ∀ x, x ≠ c0.data.regs rR → x ≠ c0.data.regs regHp + 1 + 1 →
        c1.data.mem x = c0.data.mem x := fun x hx1 hx2 => by
      rw [m1, Function.update_of_ne hx2, Function.update_of_ne hx1]
    have hpreA : NDesPre w bs1 n1 c1 :=
      ⟨hw, (r1o' rONE (by decide) (by decide) (by decide)).trans h1,
        (r1o' rZ (by decide) (by decide) (by decide)).trans h0,
        (r1o' rWR (by decide) (by decide) (by decide)).trans hwr,
        by rw [r1C, r1SB]; exact bitsAt_frame hw (fun x hx => hm1 x (by omega) (by omega)) hb1,
        by rw [r1C, r1SB, r1R]; omega, by rw [r1R, r1Hp]; omega,
        by rw [r1C, r1SB]; exact fits_mono hfitS (by omega),
        by rw [r1Hp]; exact fits_mono hfitH (by omega)⟩
    have hA1 := hAd.mono (Pre' := fun c => c = c1) (B' := fun _ => B₀)
      (fun c ec => ec ▸ hpreA) (fun _ _ _ hq => hq)
      (fun c _ ec => by subst c; rw [r1Hp]; simp only [hB₀]; omega) le_rfl
    set c2 := gA c1 with hc2
    obtain ⟨hpc2, ⟨⟨hpA, sbA, _, memA, regsA⟩, _⟩, -⟩ := hAd.facts hpc1 hpreA
    rw [r1Hp] at hpA memA; rw [r1R] at memA; rw [r1SB] at sbA
    have r2o : ∀ i, ¬ Computational.Proofs.WordRAM.Native.DesI.NScratch i →
        i ≠ rR → i ≠ regHp → c2.data.regs i = c0.data.regs i :=
      fun i hi hR hh => by rw [hc2, regsA i hi hh, r1o' i hi hR hh]
    have r2R : c2.data.regs rR = c0.data.regs regHp := by
      rw [hc2, regsA rR (by decide) (by decide), r1R]
    have c2ONE : c2.data.regs rONE = 1 := (r2o rONE (by decide) (by decide) (by decide)).trans h1
    set c3 := execs desProdP2 c2 with hc3
    obtain ⟨m3, r3R, r3o⟩ := desProdP2_facts c2
    rw [r2R, c2ONE] at r3R
    have hD2 := detBT_straight (spec := spec) (w := w) (M := M) (p := p) desProdP2 (o + 6 + lA)
      (Pre := fun c => c = c2) (B := fun _ => B₀) hP2
      (fun c ec => ec ▸ desProdP2_safe c2 c2ONE (by rw [r2R]; exact fits_mono hfitH (by omega)))
      (fun _ _ => by simp [desProdP2, InstrsTouchedBelow, InstrTouchedBelow])
    have hpc3 : c3.pc = o + 6 + lA + 1 := by rw [hc3, execs_pc, hc2, hpc2]; rfl
    have r3o' : ∀ i, ¬ Computational.Proofs.WordRAM.Native.DesI.NScratch i →
        i ≠ rR → i ≠ regHp → c3.data.regs i = c0.data.regs i :=
      fun i hi hR hh => by rw [r3o i hR, r2o i hi hR hh]
    have r3Hp : c3.data.regs regHp = c0.data.regs regHp + 1 + 1 + 1 + n1 := by
      rw [r3o regHp (by decide), hc2, hpA]
    have r3SB : c3.data.regs rSB = c0.data.regs rSB + bs1.length := by
      rw [r3o rSB (by decide), hc2, sbA]
    have r3C := r3o' rC (by decide) (by decide) (by decide)
    have hm3 : ∀ x, x < c0.data.regs regHp → x ≠ c0.data.regs rR → c3.data.mem x = c0.data.mem x :=
      fun x hx1 hx2 => by
        rw [m3, hc2, memA x (by omega) (Or.inl (by omega)), hm1 x hx2 (by omega)]
    have hdiv2 : (c0.data.regs rSB + bs1.length + bs2.length) / w =
        (c0.data.regs rSB + (bs1.length + bs2.length)) / w := by rw [Nat.add_assoc]
    have hpreB : NDesPre w bs2 n2 c3 :=
      ⟨hw, (r3o' rONE (by decide) (by decide) (by decide)).trans h1,
        (r3o' rZ (by decide) (by decide) (by decide)).trans h0,
        (r3o' rWR (by decide) (by decide) (by decide)).trans hwr,
        by rw [r3C, r3SB]; exact bitsAt_frame hw (fun x hx => hm3 x (by omega) (by omega)) hb2,
        by rw [r3C, r3SB, r3R]; omega, by rw [r3R, r3Hp]; omega,
        by rw [r3C, r3SB]; exact fits_mono hfitS (by omega),
        by rw [r3Hp]; exact fits_mono hfitH (by omega)⟩
    have hB3 := hBd.mono (Pre' := fun c => c = c3) (B' := fun _ => B₀)
      (fun c ec => ec ▸ hpreB) (fun _ _ _ hq => hq)
      (fun c _ ec => by subst c; rw [r3Hp]; simp only [hB₀]; omega) le_rfl
    set c4 := gB c3 with hc4
    obtain ⟨_, ⟨⟨_, _, _, _, regsB⟩, _⟩, -⟩ := hBd.facts hpc3 hpreB
    have r4R : c4.data.regs rR = c0.data.regs regHp + 1 := by
      rw [hc4, regsB rR (by decide) (by decide), r3R]
    have c4ONE : c4.data.regs rONE = 1 := by
      rw [hc4, regsB rONE (by decide) (by decide),
        r3o' rONE (by decide) (by decide) (by decide), h1]
    have hD3 := detBT_straight (spec := spec) (w := w) (M := M) (p := p) desRestoreR _
      (Pre := fun c => c = c4) (B := fun _ => B₀) hP3
      (fun c ec => ec ▸ desRestoreR_safe c4 c4ONE (by rw [r4R]; exact fits_mono hfitH (by omega)))
      (fun c ec => by
        subst c
        simp +decide [desRestoreR, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
          RAMBinOp.eval, r4R, c4ONE]
        simp only [hB₀]; omega)
    have h34 := detBT_seq hB3 hD3 (fun _ _ ec _ => by rw [ec])
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    have h24 := detBT_seq hD2 h34 (fun _ _ ec _ => by rw [ec])
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    have h14 := detBT_seq hA1 h24 (fun _ _ ec _ => by rw [ec])
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    have h04 := detBT_seq hD1 h14 (fun _ _ ec _ => by rw [ec])
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    exact ⟨_, h04.mono (fun _ e => e) (fun _ _ _ _ _ => trivial)
      (fun _ _ _ => le_rfl) le_rfl⟩
  obtain ⟨_, hP'⟩ := hP
  exact (DetBT.len_eq hP' (by omega)).toBlockTouched

private def DesNodeBT {S₀ : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (M : RAMMacros) (p : RAMProgram numRegs) {t : Ty S₀}
    (D : DesNode w t) (bs : List Bool) (v : t.denote) (n t0 : ℕ) : Prop :=
  ∀ o, BlockAt p o (D.code o) →
    (∃ g, DetB (spec := spec) w M p o D.len (NDesPre w bs n) g
      (NDesPost w enc t v bs n) t0) ∧
    BlockTouched (spec := spec) w M p o D.len (NDesPre w bs n) (fun c => c.data.regs regHp + n)

private theorem DesNodeBT.ofNDesI {S₀ : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} (hw : 0 < w)
    {M : RAMMacros} {p : RAMProgram numRegs} {t : Ty S₀}
    (L : Lay t) (hL : LayW w L) (v : t.denote)
    (hl : LayOK enc L v) (hv : ValFitsW w enc t v) :
    DesNodeBT (spec := spec) w enc M p (.ofNDesI (ndes w enc hw L hL))
      (layEnc enc L v) v ((ndes w enc hw L hL).alloc v) ((ndes w enc hw L hL).time v) :=
  fun o hc => ⟨(ndes w enc hw L hL).ok M p o v hl hv hc,
    ndes_t w enc hw L hL M p o v hl hv hc⟩

private theorem DesNodeBT.natShift {S₀ : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w k : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} (hk : k < w)
    {M : RAMMacros} {p : RAMProgram numRegs} (v : ℕ) :
    DesNodeBT (spec := spec) w enc M p (ndesNatShift (S₀ := S₀) w k)
      (BitCodec.encode v) (min v (2 ^ k)) 0 (rdNatT v + 5) :=
  fun o hc => ⟨ndesNatShift_ok (enc := enc) hk M p o v hc,
    ndesNatShift_touched (enc := enc) hk o v hc⟩

private theorem DesNodeBT.wrapInl {S₀ : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {M : RAMMacros} {p : RAMProgram numRegs} {t : Ty S₀} (u : Ty S₀)
    {A : DesNode w t} {bs : List Bool} {a : t.denote} {nA tA : ℕ}
    (hA : DesNodeBT (spec := spec) w enc M p A bs a nA tA) :
    DesNodeBT (spec := spec) w enc M p (wrapInlCap u A) bs (.inl a) (3 + nA) (7 + (tA + 2)) :=
  fun o hc => by
    have hcA := (blockAt_app (blockAt_app hc (by rfl : (desSumArmP rZ).length = 7)).2
      (A.code_length _)).1
    obtain ⟨hd, ht⟩ := hA (o + 7) hcA
    exact ⟨wrapInlCap_ok A M p o nA tA bs a hc hd,
      wrapInlCap_touched u A o nA tA bs a hc hd ht⟩

private theorem DesNodeBT.wrapInr {S₀ : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {M : RAMMacros} {p : RAMProgram numRegs} (t : Ty S₀) {u : Ty S₀}
    {B : DesNode w u} {bs : List Bool} {b : u.denote} {nB tB : ℕ}
    (hB : DesNodeBT (spec := spec) w enc M p B bs b nB tB) :
    DesNodeBT (spec := spec) w enc M p (wrapInrCap t B) bs (.inr b) (3 + nB) (7 + (tB + 2)) :=
  fun o hc => by
    have hcB := (blockAt_app (blockAt_app hc (by rfl : (desSumArmP rONE).length = 7)).2
      (B.code_length _)).1
    obtain ⟨hd, ht⟩ := hB (o + 7) hcB
    exact ⟨wrapInrCap_ok B M p o nB tB bs b hc hd,
      wrapInrCap_touched t B o nB tB bs b hc hd ht⟩

private theorem DesNodeBT.branchFalse {S₀ : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {M : RAMMacros} {p : RAMProgram numRegs} {t : Ty S₀}
    {onFalse : DesNode w t} (onTrue : DesNode w t)
    {bs : List Bool} {v : t.denote} {nF tF : ℕ}
    (hF : DesNodeBT (spec := spec) w enc M p onFalse bs v nF tF) :
    DesNodeBT (spec := spec) w enc M p (branchBitCap onFalse onTrue)
      (false :: bs) v nF (24 + (tF + 2)) :=
  fun o hc => ⟨branchBitCap_ok_false onFalse onTrue M p o nF tF bs v hc (fun hcF => (hF _ hcF).1),
    branchBitCap_touched_false (enc := enc) onFalse onTrue o nF tF bs v hc
      (fun hcF => (hF _ hcF).1) (fun hcF => (hF _ hcF).2)⟩

private theorem DesNodeBT.branchTrue {S₀ : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {M : RAMMacros} {p : RAMProgram numRegs} {t : Ty S₀}
    (onFalse : DesNode w t) {onTrue : DesNode w t}
    {bs : List Bool} {v : t.denote} {nT tT : ℕ}
    (hT : DesNodeBT (spec := spec) w enc M p onTrue bs v nT tT) :
    DesNodeBT (spec := spec) w enc M p (branchBitCap onFalse onTrue)
      (true :: bs) v nT (24 + (tT + 2)) :=
  fun o hc => ⟨branchBitCap_ok_true onFalse onTrue M p o nT tT bs v hc (fun hcT => (hT _ hcT).1),
    branchBitCap_touched_true (enc := enc) onFalse onTrue o nT tT bs v hc
      (fun hcT => (hT _ hcT).1) (fun hcT => (hT _ hcT).2)⟩

private theorem DesNodeBT.prod {S₀ : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {M : RAMMacros} {p : RAMProgram numRegs} {t u : Ty S₀}
    {A : DesNode w t} {B : DesNode w u}
    {bs1 bs2 : List Bool} {v1 : t.denote} {v2 : u.denote} {n1 t1 n2 t2 : ℕ}
    (hA : DesNodeBT (spec := spec) w enc M p A bs1 v1 n1 t1)
    (hB : DesNodeBT (spec := spec) w enc M p B bs2 v2 n2 t2) :
    DesNodeBT (spec := spec) w enc M p (desProdNode A B)
      (bs1 ++ bs2) (v1, v2) (3 + n1 + n2) (6 + (t1 + (1 + (t2 + 2)))) :=
  fun o hc => by
    refine ⟨desProdNode_ok A B M p o n1 n2 t1 t2 bs1 bs2 v1 v2 hc
      (fun hcA => (hA _ hcA).1) (fun hcB => (hB _ hcB).1), ?_⟩
    simp only [desProdNode] at hc ⊢
    obtain ⟨hP1, hrest⟩ := blockAt_app hc (by rfl : desProdP1.length = 6)
    obtain ⟨hAc, hrest⟩ := blockAt_app hrest (A.code_length _)
    obtain ⟨hP2, hrest⟩ := blockAt_app hrest (by rfl : desProdP2.length = 1)
    obtain ⟨hBc, hP3⟩ := blockAt_app hrest (B.code_length _)
    obtain ⟨⟨gA, hgA⟩, htA⟩ := hA (o + 6) hAc
    obtain ⟨⟨gB, hgB⟩, htB⟩ := hB (o + 6 + A.len + 1) hBc
    have hcore := desProdNode_touched_core v1 v2 bs1 bs2 n1 n2 A.len B.len t1 t2 o gA gB
      (DetBT.of_detB_blockTouched hgA htA) (DetBT.of_detB_blockTouched hgB htB) hP1 hP2 hP3
    rwa [show 6 + (A.len + (1 + (B.len + 2))) = 6 + A.len + 1 + B.len + 2 by omega]

private theorem smQDes_bt {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (sq : (CryptoVerification.E2E.RAM.SessG ℓ).Domain)
    (hf : Fits w (BitCodec.encode sq).length) :
    ∃ n t0, n + t0 ≤ 147 * (BitCodec.encode sq).length + 700 ∧
      DesNodeBT (spec := spec) w (aEnc ℓ Pt) M p
        (smQDes ℓ w Pt hw) (BitCodec.encode sq) (ReductionDsl.smQenc sq) n t0 := by
  let tTr : Ty (atomicSig ℓ Pt) := .prod .bool (.prod PlainT (.opt BV512))
  let tCh : Ty (atomicSig ℓ Pt) := .prod .bool (.prod PlainT (.prod PlainT (.opt BV512)))
  let tDl : Ty (atomicSig ℓ Pt) := .prod .bool (B 32)
  let r3 : Ty (atomicSig ℓ Pt) := .sum tDl .bool
  let r2 : Ty (atomicSig ℓ Pt) := .sum tDl r3
  let r1 : Ty (atomicSig ℓ Pt) := .sum tCh r2
  let DTr := ndes w (aEnc ℓ Pt) hw (smTrPayLay ℓ Pt) smTrPayLay_layW
  let DCh := ndes w (aEnc ℓ Pt) hw (smChPayLay ℓ Pt) smChPayLay_layW
  let DDl := ndes w (aEnc ℓ Pt) hw (smDlPayLay ℓ Pt) smDlPayLay_layW
  let DCr := ndes w (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial
  let dTr := wrapInlCap r1 (.ofNDesI DTr)
  let dCh := wrapInrCap tTr (wrapInlCap r2 (.ofNDesI DCh))
  let dDl := wrapInrCap tTr (wrapInrCap tCh (wrapInlCap r3 (.ofNDesI DDl)))
  let dIj := wrapInrCap tTr (wrapInrCap tCh (wrapInrCap tDl (wrapInlCap .bool (.ofNDesI DDl))))
  let dCr := wrapInrCap tTr (wrapInrCap tCh (wrapInrCap tDl (wrapInrCap tDl (.ofNDesI DCr))))
  rcases sq with (((⟨pt, m, r?⟩ | ⟨pt, m0, m1, r?⟩) | ⟨pt, c⟩) | ⟨pt, c⟩) | pt
  · let v0 : tTr.denote := (ReductionDsl.partyToBool pt, (m, r?))
    have hbs : BitCodec.encode (Sum.inl (Sum.inl (Sum.inl (Sum.inl (pt, m, r?)))) :
        (CryptoVerification.E2E.RAM.SessG ℓ).Domain) =
        false :: false :: false :: false :: layEnc (aEnc ℓ Pt) (smTrPayLay ℓ Pt) v0 := by
      rw [smTrPayLay, sLay_layEnc]
      change false :: false :: false :: false ::
        (BitCodec.encode pt ++ (BitCodec.encode m ++ BitCodec.encode r?)) = _
      rw [encode_party_eq]; rfl
    have hf0 : Fits w (layEnc (aEnc ℓ Pt) (smTrPayLay ℓ Pt) v0).length := by
      rw [hbs] at hf; exact fits_mono hf (by simp only [List.length_cons]; omega)
    have hvf0 := valFitsW_of_noNatList (aEnc ℓ Pt) (smTrPayLay ℓ Pt) rfl v0 hf0
    have hsc := ndes_slope_cost (enc := aEnc ℓ Pt) hw (smTrPayLay ℓ Pt) smTrPayLay_layW rfl v0
    have hsl : laySlope (smTrPayLay ℓ Pt) = 65 := by
      simp [smTrPayLay, sLay, laySlope]
    have hco : layConst (smTrPayLay ℓ Pt) = 378 := by
      simp [smTrPayLay, sLay, aFrame, layConst, Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size]
    rw [hsl, hco] at hsc
    refine ⟨3 + DTr.alloc v0,
      24 + ((24 + ((24 + ((24 + ((7 + (DTr.time v0 + 2)) + 2)) + 2)) + 2)) + 2), ?_, ?_⟩
    · dsimp only [DTr]; rw [hbs]; simp only [List.length_cons]; omega
    · rw [hbs]
      exact DesNodeBT.branchFalse dCr (DesNodeBT.branchFalse dIj (DesNodeBT.branchFalse dDl
        (DesNodeBT.branchFalse dCh (DesNodeBT.wrapInl r1
          (DesNodeBT.ofNDesI hw (smTrPayLay ℓ Pt) smTrPayLay_layW v0
            (smTrPayLay_layOK v0) hvf0)))))
  · let v0 : tCh.denote := (ReductionDsl.partyToBool pt, (m0, (m1, r?)))
    have hbs : BitCodec.encode (Sum.inl (Sum.inl (Sum.inl (Sum.inr (pt, m0, m1, r?)))) :
        (CryptoVerification.E2E.RAM.SessG ℓ).Domain) =
        false :: false :: false :: true :: layEnc (aEnc ℓ Pt) (smChPayLay ℓ Pt) v0 := by
      rw [smChPayLay, sLay_layEnc]
      change false :: false :: false :: true ::
        (BitCodec.encode pt ++ (BitCodec.encode m0 ++ (BitCodec.encode m1 ++ BitCodec.encode r?))) = _
      rw [encode_party_eq]; rfl
    have hf0 : Fits w (layEnc (aEnc ℓ Pt) (smChPayLay ℓ Pt) v0).length := by
      rw [hbs] at hf; exact fits_mono hf (by simp only [List.length_cons]; omega)
    have hvf0 := valFitsW_of_noNatList (aEnc ℓ Pt) (smChPayLay ℓ Pt) rfl v0 hf0
    have hsc := ndes_slope_cost (enc := aEnc ℓ Pt) hw (smChPayLay ℓ Pt) smChPayLay_layW rfl v0
    have hsl : laySlope (smChPayLay ℓ Pt) = 65 := by
      simp [smChPayLay, sLay, laySlope]
    have hco : layConst (smChPayLay ℓ Pt) = 537 := by
      simp [smChPayLay, sLay, aFrame, layConst, Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size]
    rw [hsl, hco] at hsc
    refine ⟨3 + (3 + DCh.alloc v0),
      24 + ((24 + ((24 + ((24 + ((7 + ((7 + (DCh.time v0 + 2)) + 2)) + 2)) + 2)) + 2)) + 2),
      ?_, ?_⟩
    · dsimp only [DCh]; rw [hbs]; simp only [List.length_cons]; omega
    · rw [hbs]
      exact DesNodeBT.branchFalse dCr (DesNodeBT.branchFalse dIj (DesNodeBT.branchFalse dDl
        (DesNodeBT.branchTrue dTr (DesNodeBT.wrapInr tTr (DesNodeBT.wrapInl r2
          (DesNodeBT.ofNDesI hw (smChPayLay ℓ Pt) smChPayLay_layW v0
            (smChPayLay_layOK v0) hvf0))))))
  · let v0 : tDl.denote := (ReductionDsl.partyToBool pt, c)
    have hbs : BitCodec.encode (Sum.inl (Sum.inl (Sum.inr (pt, c))) :
        (CryptoVerification.E2E.RAM.SessG ℓ).Domain) =
        false :: false :: true :: layEnc (aEnc ℓ Pt) (smDlPayLay ℓ Pt) v0 := by
      rw [smDlPayLay, sLay_layEnc]
      change false :: false :: true :: (BitCodec.encode pt ++ BitCodec.encode c) = _
      rw [encode_party_eq]; rfl
    have hf0 : Fits w (layEnc (aEnc ℓ Pt) (smDlPayLay ℓ Pt) v0).length := by
      rw [hbs] at hf; exact fits_mono hf (by simp only [List.length_cons]; omega)
    have hvf0 := valFitsW_of_noNatList (aEnc ℓ Pt) (smDlPayLay ℓ Pt) rfl v0 hf0
    have hsc := ndes_slope_cost (enc := aEnc ℓ Pt) hw (smDlPayLay ℓ Pt) smDlPayLay_layW rfl v0
    have hsl : laySlope (smDlPayLay ℓ Pt) = 65 := by
      simp [smDlPayLay, sLay, laySlope]
    have hco : layConst (smDlPayLay ℓ Pt) = 184 := by
      simp [smDlPayLay, sLay, aFrame, layConst, Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size]
    rw [hsl, hco] at hsc
    refine ⟨3 + (3 + (3 + DDl.alloc v0)),
      24 + ((24 + ((24 + ((7 + ((7 + ((7 + (DDl.time v0 + 2)) + 2)) + 2)) + 2)) + 2)) + 2),
      ?_, ?_⟩
    · dsimp only [DDl]; rw [hbs]; simp only [List.length_cons]; omega
    · rw [hbs]
      exact DesNodeBT.branchFalse dCr (DesNodeBT.branchFalse dIj
        (DesNodeBT.branchTrue (branchBitCap dTr dCh)
          (DesNodeBT.wrapInr tTr (DesNodeBT.wrapInr tCh (DesNodeBT.wrapInl r3
            (DesNodeBT.ofNDesI hw (smDlPayLay ℓ Pt) smDlPayLay_layW v0
              (smDlPayLay_layOK v0) hvf0))))))
  · let v0 : tDl.denote := (ReductionDsl.partyToBool pt, c)
    have hbs : BitCodec.encode (Sum.inl (Sum.inr (pt, c)) :
        (CryptoVerification.E2E.RAM.SessG ℓ).Domain) =
        false :: true :: layEnc (aEnc ℓ Pt) (smDlPayLay ℓ Pt) v0 := by
      rw [smDlPayLay, sLay_layEnc]
      change false :: true :: (BitCodec.encode pt ++ BitCodec.encode c) = _
      rw [encode_party_eq]; rfl
    have hf0 : Fits w (layEnc (aEnc ℓ Pt) (smDlPayLay ℓ Pt) v0).length := by
      rw [hbs] at hf; exact fits_mono hf (by simp only [List.length_cons]; omega)
    have hvf0 := valFitsW_of_noNatList (aEnc ℓ Pt) (smDlPayLay ℓ Pt) rfl v0 hf0
    have hsc := ndes_slope_cost (enc := aEnc ℓ Pt) hw (smDlPayLay ℓ Pt) smDlPayLay_layW rfl v0
    have hsl : laySlope (smDlPayLay ℓ Pt) = 65 := by
      simp [smDlPayLay, sLay, laySlope]
    have hco : layConst (smDlPayLay ℓ Pt) = 184 := by
      simp [smDlPayLay, sLay, aFrame, layConst, Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size]
    rw [hsl, hco] at hsc
    refine ⟨3 + (3 + (3 + (3 + DDl.alloc v0))),
      24 + ((24 + ((7 + ((7 + ((7 + ((7 + (DDl.time v0 + 2)) + 2)) + 2)) + 2)) + 2)) + 2),
      ?_, ?_⟩
    · dsimp only [DDl]; rw [hbs]; simp only [List.length_cons]; omega
    · rw [hbs]
      exact DesNodeBT.branchFalse dCr
        (DesNodeBT.branchTrue (branchBitCap (branchBitCap dTr dCh) dDl)
          (DesNodeBT.wrapInr tTr (DesNodeBT.wrapInr tCh (DesNodeBT.wrapInr tDl
            (DesNodeBT.wrapInl .bool
              (DesNodeBT.ofNDesI hw (smDlPayLay ℓ Pt) smDlPayLay_layW v0
                (smDlPayLay_layOK v0) hvf0))))))
  · let v0 : Bool := ReductionDsl.partyToBool pt
    have hbs : BitCodec.encode (Sum.inr pt :
        (CryptoVerification.E2E.RAM.SessG ℓ).Domain) =
        true :: layEnc (aEnc ℓ Pt) (boolLayA (ℓ := ℓ) (Pt := Pt)) v0 := by
      rw [boolLayA_layEnc]
      change true :: BitCodec.encode pt = _
      rw [encode_party_eq]
    have hsc := ndes_slope_cost (enc := aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl v0
    have hsl : laySlope (boolLayA (ℓ := ℓ) (Pt := Pt)) = 0 := rfl
    have hco : layConst (boolLayA (ℓ := ℓ) (Pt := Pt)) = 25 := rfl
    rw [hsl, hco] at hsc
    refine ⟨3 + (3 + (3 + (3 + DCr.alloc v0))),
      24 + ((7 + ((7 + ((7 + ((7 + (DCr.time v0 + 2)) + 2)) + 2)) + 2)) + 2), ?_, ?_⟩
    · dsimp only [DCr]; rw [hbs]; simp only [List.length_cons]; omega
    · rw [hbs]
      exact DesNodeBT.branchTrue (branchBitCap (branchBitCap (branchBitCap dTr dCh) dDl) dIj)
        (DesNodeBT.wrapInr tTr (DesNodeBT.wrapInr tCh (DesNodeBT.wrapInr tDl
          (DesNodeBT.wrapInr tDl
            (DesNodeBT.ofNDesI hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial v0
              (boolLayA_layOK v0) trivial)))))

private theorem bhQueryNode_bt {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw4 : 4 ≤ w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (t : (BhG S ℓ).Domain) (hf : Fits w ((bhGame S ℓ).encQ t).length) :
    ∃ n t0, n + t0 ≤ 211 * ((bhGame S ℓ).encQ t).length + 2099 ∧
      DesNodeBT (spec := spec) w (aEnc ℓ Pt) M p
        (bhQueryNode S ℓ w Pt hw4) ((bhGame S ℓ).encQ t)
        ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) n t0 := by
  have hw0 : 0 < w := by omega
  let tL := Ty.sum (ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S)
    (ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S)
  let tR := Ty.prod .nat (ReductionDsl.smQT (ℓ := ℓ) (Pt := Pt))
  let DKi := ndes w (aEnc ℓ Pt) hw0 (kiOrCtlLayA (ℓ := ℓ) (Pt := Pt) S) (kiOrCtlLayA_layW S hw4)
  rcases t with (kq | cq) | ⟨i, sq⟩
  · let v0 : tL.denote := .inl (ReductionDsl.keyIndQenc kq)
    have hbs : (bhGame S ℓ).encQ (.inl (.inl kq)) =
        false :: layEnc (aEnc ℓ Pt) (kiOrCtlLayA S) v0 := by
      rw [kiOrCtlLayA, Computational.Proofs.WordRAM.Native.DesComb.layEnc_sum_inl,
        keyIndQLayA_layEnc]; rfl
    have hl0 : LayOK (aEnc ℓ Pt) (kiOrCtlLayA S) v0 := by
      rw [kiOrCtlLayA]; dsimp only [v0]; unfold LayOK
      exact keyIndQLayA_layOK (ℓ := ℓ) (Pt := Pt) S kq
    have hf0 : Fits w (layEnc (aEnc ℓ Pt) (kiOrCtlLayA S) v0).length := by
      rw [hbs] at hf; exact fits_mono hf (by simp only [List.length_cons]; omega)
    have hvf0 := valFitsW_of_noNatList (aEnc ℓ Pt) (kiOrCtlLayA S) (kiOrCtlLayA_noNatList S) v0 hf0
    have hsc := ndes_slope_cost (enc := aEnc ℓ Pt) hw0 (kiOrCtlLayA S) (kiOrCtlLayA_layW S hw4)
      (kiOrCtlLayA_noList S) v0
    rw [kiOrCtlLayA_laySlope, kiOrCtlLayA_layConst] at hsc
    refine ⟨3 + DKi.alloc v0, 24 + ((7 + (DKi.time v0 + 2)) + 2), ?_, ?_⟩
    · dsimp only [DKi]; rw [hbs]; simp only [List.length_cons]; omega
    · rw [hbs]
      exact DesNodeBT.branchFalse
        (wrapInrCap tL (desProdNode (ndesNatShift w (w - 2)) (smQDes ℓ w Pt hw0)))
        (DesNodeBT.wrapInl tR
          (DesNodeBT.ofNDesI hw0 (kiOrCtlLayA S) (kiOrCtlLayA_layW S hw4) v0 hl0 hvf0))
  · cases cq with
    | startDR sid =>
      let v0 : tL.denote := .inr (ReductionDsl.sidV sid)
      have hbs : (bhGame S ℓ).encQ (.inl (.inr (.startDR sid))) =
          false :: layEnc (aEnc ℓ Pt) (kiOrCtlLayA S) v0 := by
        rw [kiOrCtlLayA, Computational.Proofs.WordRAM.Native.DesComb.layEnc_sum_inr,
          sidLayA_layEnc]; rfl
      have hl0 : LayOK (aEnc ℓ Pt) (kiOrCtlLayA S) v0 := by
        rw [kiOrCtlLayA]; dsimp only [v0]; unfold LayOK
        exact sidLayA_layOK (ℓ := ℓ) (Pt := Pt) S (ReductionDsl.sidV sid)
      have hf0 : Fits w (layEnc (aEnc ℓ Pt) (kiOrCtlLayA S) v0).length := by
        rw [hbs] at hf; exact fits_mono hf (by simp only [List.length_cons]; omega)
      have hvf0 := valFitsW_of_noNatList (aEnc ℓ Pt) (kiOrCtlLayA S) (kiOrCtlLayA_noNatList S) v0
        hf0
      have hsc := ndes_slope_cost (enc := aEnc ℓ Pt) hw0 (kiOrCtlLayA S) (kiOrCtlLayA_layW S hw4)
        (kiOrCtlLayA_noList S) v0
      rw [kiOrCtlLayA_laySlope, kiOrCtlLayA_layConst] at hsc
      refine ⟨3 + DKi.alloc v0, 24 + ((7 + (DKi.time v0 + 2)) + 2), ?_, ?_⟩
      · dsimp only [DKi]; rw [hbs]; simp only [List.length_cons]; omega
      · rw [hbs]
        exact DesNodeBT.branchFalse
          (wrapInrCap tL (desProdNode (ndesNatShift w (w - 2)) (smQDes ℓ w Pt hw0)))
          (DesNodeBT.wrapInl tR
            (DesNodeBT.ofNDesI hw0 (kiOrCtlLayA S) (kiOrCtlLayA_layW S hw4) v0 hl0 hvf0))
  · have hbs : (bhGame S ℓ).encQ (.inr ⟨i, sq⟩) =
        true :: (BitCodec.encode i ++ BitCodec.encode sq) := rfl
    have hfsq : Fits w (BitCodec.encode sq).length := by
      rw [hbs] at hf
      exact fits_mono hf (by simp only [List.length_cons, List.length_append]; omega)
    obtain ⟨n2, t2, hsc2, hbt2⟩ := smQDes_bt (Pt := Pt) hw0 (spec := spec) M p sq hfsq
    have hklt : w - 2 < w := by omega
    refine ⟨3 + (3 + 0 + n2),
      24 + ((7 + ((6 + ((rdNatT i + 5) + (1 + (t2 + 2)))) + 2)) + 2), ?_, ?_⟩
    · rw [hbs]; simp only [rdNatT, List.length_cons, List.length_append]; omega
    · rw [hbs]
      exact DesNodeBT.branchTrue (wrapInlCap tR (.ofNDesI DKi))
        (DesNodeBT.wrapInr tL (DesNodeBT.prod (DesNodeBT.natShift hklt i) hbt2))

private theorem desNode_phase_touched {S₀ : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} (hw : 0 < w)
    {M : RAMMacros} {p : RAMProgram numRegs} {t : Ty S₀}
    (D : DesNode w t) (o HB T n t0 : ℕ) (bs : List Bool) (v : t.denote)
    (hbt : DesNodeBT (spec := spec) w enc M p D bs v n t0)
    (hbd : n + bs.length + w + 16 ≤ T)
    (hc : BlockAt p o (desPrologueN ++ (nwP w regC rZ ++ (D.code (o + 4 + 8) ++ [.load regX rR])))) :
    BlockTouched (spec := spec) w M p o (4 + (8 + D.len + 1))
      (DesPre w HB T bs) (fun c => c.data.regs regHp + T) := by
  obtain ⟨hpro, hnw⟩ := blockAt_app hc desPrologueN_length
  obtain ⟨hbP, hrest⟩ := blockAt_app hnw (nwP_length w regC rZ)
  obtain ⟨hbD, hbL⟩ := blockAt_app hrest (D.code_length (o + 4 + 8))
  obtain ⟨⟨gD, hgD⟩, htD⟩ := hbt (o + 4 + 8) hbD
  have hDBT := DetBT.of_detB_blockTouched hgD htD
  have hplen : ∀ xs : List Bool, (packBits w xs).length = wordsFor w xs.length :=
    fun xs => packBits_length hw xs
  have hDet : ∃ g, DetBT (spec := spec) w M p o (4 + (8 + (D.len + 1)))
      (DesPre w HB T bs) g (fun _ _ => True) (4 + (8 + (t0 + 1)))
      (fun c => c.data.regs regHp + T) := by
    refine detBT_point _ _ _ (fun c0 hpc0 hpre0 => ?_)
    obtain ⟨hm0, hpk0, hHB0, hHBhp, hfit0⟩ := hpre0
    let B₀ := c0.data.regs regHp + T
    have h1_fit : Fits w 1 := fits_mono hfit0 (by omega)
    have h0_fit : Fits w 0 := fits_mono h1_fit (Nat.zero_le 1)
    have hProBT := detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      desPrologueN o hpro (Pre := fun c => c = c0) (B := fun _ => B₀)
      (fun c ec => by subst c; simp +decide [desPrologueN, SafeAll, Safe, h0_fit, h1_fit])
      (fun c ec => by
        subst c
        have hlt0 : 0 < B₀ := by dsimp [B₀]; omega
        simp +decide [desPrologueN, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, hlt0])
    let c1 := execs desPrologueN c0
    obtain ⟨hC1, hTr1, hZ1, hHp1, -, hmem1⟩ :=
      Computational.Proofs.WordRAM.Native.DesSlope.desPrologueN_exec c0
    have hdiv := div_le_wordsFor (w := w) bs.length
    have hNwSafe : SafeAll w (nwP w regC rZ) c1 :=
      nwP_safe hw nwRegs_regC_rZ c1
        (by simp only [c1, hC1, hZ1, Nat.zero_div, Nat.add_zero]; exact fits_mono hfit0 (by omega))
        (by simp only [c1, hHp1]; exact fits_mono hfit0 (by omega))
    have hNwBT := detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      (nwP w regC rZ) (o + 4) hbP (Pre := fun c => c = c1) (B := fun _ => B₀)
      (fun c ec => ec ▸ hNwSafe)
      (fun _ _ => by simp [nwP, InstrsTouchedBelow, InstrTouchedBelow])
    let c2 := execs (nwP w regC rZ) c1
    obtain ⟨m2, rWR2, rONE2, rZ2, rC2, rSB2, rR2, rHp2, -⟩ :=
      nwP_facts (w := w) nwRegs_regC_rZ c1
    have hW1 : ∀ k (hk : k < (packBits w ([] ++ bs)).length),
        c1.data.mem (c1.data.regs regC + k) = (packBits w ([] ++ bs))[k] := by
      intro k hk
      simp only [List.nil_append] at hk ⊢
      simp only [c1]
      rw [hmem1, hC1, Nat.add_comm, hm0 (k + 1) (by omega)]
      simp [List.getElem?_eq_getElem hk]
    have hpreD : NDesPre w bs n c2 := by
      rw [show c1.data.regs rZ = 0 from hZ1] at rC2 rSB2
      rw [hplen] at hpk0
      refine ⟨hw, rONE2, rZ2, rWR2, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [c2, m2, rC2, rSB2]
        exact bitsAt_norm hw
          (Computational.Proofs.WordRAM.Native.Bits.bitsAt_of_packBits_append (pre := []) hw hW1)
      · simp only [c2, rC2, rSB2, rR2, c1, hC1, hHp1, Nat.zero_div, Nat.zero_mod, Nat.zero_add,
          Nat.add_zero]
        omega
      · simp only [c2, rR2, rHp2]; omega
      · simp only [c2, rC2, rSB2, c1, hC1, Nat.zero_div, Nat.zero_mod, Nat.add_zero]
        exact fits_mono hfit0 (by omega)
      · simp only [c2, rHp2, c1, hHp1]; exact fits_mono hfit0 (by omega)
    have hpc2 : c2.pc = o + 4 + 8 := by
      change (execs (nwP w regC rZ) (execs desPrologueN c0)).pc = o + 4 + 8
      rw [execs_pc, nwP_length, execs_pc, desPrologueN_length, hpc0]
    obtain ⟨_, ⟨⟨_, _, _, _, regsD⟩, _⟩, _⟩ := hDBT.facts hpc2 hpreD
    let c3 := gD c2
    have hR3 : c3.data.regs rR = c0.data.regs regHp + 1 := by
      simp only [c3]; rw [regsD rR (by decide) (by decide), rR2]; simp only [c1, hHp1]
    have hD2 := hDBT.mono (Pre' := fun c => c = c2) (B' := fun _ => B₀) (fun c ec => ec ▸ hpreD)
      (fun _ _ _ h => h)
      (fun c _ ec => by subst c; simp only [c2, rHp2, c1, hHp1, B₀]; omega) le_rfl
    have hLdBT := detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      [.load regX rR] (o + 4 + 8 + D.len) hbL (Pre := fun c => c = c3) (B := fun _ => B₀)
      (fun _ _ => by simp [SafeAll, Safe])
      (fun c ec => by
        subst c
        have hltR : c0.data.regs regHp + 1 < B₀ := by dsimp [B₀]; omega
        simp [InstrsTouchedBelow, InstrTouchedBelow, hR3, hltR])
    have s34 := detBT_seq hD2 hLdBT (fun _ _ ec _ => by subst ec; rfl)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    have s234 := detBT_seq (DetBT.len_eq hNwBT (nwP_length w regC rZ)) s34
      (fun _ _ ec _ => by rw [ec])
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    have s1234 := detBT_seq (DetBT.len_eq hProBT desPrologueN_length) s234
      (fun _ _ ec _ => by rw [ec])
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    exact ⟨_, s1234.mono (fun _ h => h) (fun _ _ _ _ _ => trivial) (fun _ _ _ => le_rfl) le_rfl⟩
  obtain ⟨_, hg⟩ := hDet
  exact (DetBT.len_eq hg (by omega)).toBlockTouched

/-- **`BlockTouched` for `ndesPhaseCode` on any list-free layout `L`**: touches strictly below
`c.data.regs regHp + T` whenever `ndesSlopeTD L w |bs| ≤ T`. -/
theorem ndesPhaseCode_touched {S₀ : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} (hw : 0 < w)
    {M : RAMMacros} {p : RAMProgram numRegs} {t : Ty S₀}
    (L : Lay t) (hL : LayW w L) (hn : NoListLay L = true) (o HB T : ℕ)
    (bs : List Bool) (v : t.denote)
    (hbs : bs = layEnc enc L v) (hl : LayOK enc L v) (hv : ValFitsW w enc t v)
    (hT : ndesSlopeTD L w bs.length ≤ T)
    (hc : BlockAt p o (ndesPhaseCode w enc hw L hL o)) :
    BlockTouched (spec := spec) w M p o (natDesLen enc hw L hL)
      (DesPre w HB T bs) (fun c => c.data.regs regHp + T) := by
  subst hbs
  have hsc := ndes_slope_cost (enc := enc) hw L hL hn v
  have hbd : (ndes w enc hw L hL).alloc v + (layEnc enc L v).length + w + 16 ≤ T := by
    unfold ndesSlopeTD at hT; nlinarith [hsc]
  have h := desNode_phase_touched (spec := spec) (M := M) hw (.ofNDesI (ndes w enc hw L hL)) o HB T
    ((ndes w enc hw L hL).alloc v) ((ndes w enc hw L hL).time v) (layEnc enc L v) v
    (DesNodeBT.ofNDesI (M := M) hw L hL v hl hv) hbd hc
  have hlen : 4 + (8 + (ndes w enc hw L hL).len + 1) = natDesLen enc hw L hL := by
    unfold natDesLen; omega
  exact hlen ▸ h

/-- **`BlockTouched` for `bhQueryDesCode`**: touches strictly below `c.data.regs regHp + T`
whenever `bs = (bhGame S ℓ).encQ t`, `Fits w |bs|`, and `bhQueryTD w |bs| ≤ T`. -/
theorem bhQueryDesCode_touched {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw4 : 4 ≤ w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {M : RAMMacros} {p : RAMProgram numRegs} (o HB T : ℕ)
    (bs : List Bool) (t : (BhG S ℓ).Domain)
    (hbs : bs = (bhGame S ℓ).encQ t) (hf : Fits w bs.length) (hT : bhQueryTD w bs.length ≤ T)
    (hc : BlockAt p o (bhQueryDesCode S ℓ w Pt hw4 o)) :
    BlockTouched (spec := spec) w M p o bhQueryDesLen
      (DesPre w HB T bs) (fun c => c.data.regs regHp + T) := by
  subst hbs
  have hw0 : 0 < w := by omega
  obtain ⟨n, t0, hsc, hbt⟩ := bhQueryNode_bt (Pt := Pt) hw4 (spec := spec) M p t hf
  have hbd : n + ((bhGame S ℓ).encQ t).length + w + 16 ≤ T := by
    unfold bhQueryTD at hT; omega
  have h := desNode_phase_touched (spec := spec) (M := M) hw0 (bhQueryNode S ℓ w Pt hw4) o HB T n t0
    ((bhGame S ℓ).encQ t) ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) hbt hbd hc
  exact bhQueryNode_len_eq S ℓ w Pt hw4 ▸ h

/-! ### 3. Phase Glue `InstrsTouchedBelow`, `DesSerOKVT`/`DesSerOKT`/`DesSerOKGT`, and `phaseProg_touched_where` -/

theorem supportAnsAt_eq_supportWhere {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansW : spec.Domain → ℕ) {α : Type} (oa : OracleComp (unifSpec + spec) α) :
    supportAnsAt (spec := spec) ansW oa = supportWhere (ShortAnsAt spec ansW) oa := by
  have heq : restrictAnsAt (spec := spec) ansW = implWhere (ShortAnsAt spec ansW) := by
    ext q; cases q <;> rfl
  unfold supportAnsAt
  rw [heq, ← supportWhere_eq_support_simulateQ]

theorem emptySnap_touched_lt (r B : ℕ) :
    ∀ a ∈ (RAMSnapshot.empty r).touched, a < B := by
  intro a ha; simp [RAMSnapshot.empty] at ha

theorem ramLoad_time_zero {r w : ℕ} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (h : ramLoad w snap bs = some c₀) : c₀.time = 0 := by
  unfold ramLoad at h; dsimp only at h; split_ifs at h; cases h; rfl

theorem ramLoad_touched_lt {r w B : ℕ} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (hload : ramLoad w snap bs = some c₀)
    (hsnap : ∀ a ∈ snap.touched, a < B)
    (hin : (packBits w bs).length + 1 ≤ B) :
    ∀ a ∈ c₀.touched, a < B := by
  unfold ramLoad at hload
  dsimp only at hload
  split_ifs at hload
  cases hload
  intro a ha
  rcases Finset.mem_union.mp ha with hs | hr
  · exact hsnap a hs
  · have := Finset.mem_range.mp hr; omega

theorem ramRunWithin_halt_step_touchedBelow {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (P : ∀ q : spec.Domain, spec.Range q → Prop)
    (w : ℕ) (M : RAMMacros) (p : RAMProgram r) (maxTime F B : ℕ)
    (c : RAMCfg r) (ptr len : Fin r) {out : List Bool} {c_end : RAMCfg r}
    (hp : p[c.pc]? = some (.halt ptr len))
    (hbnd : c.data.regs ptr + wordsFor w (c.data.regs len) ≤ B)
    (hm : some (out, c_end) ∈ supportWhere P (ramRunWithin (spec := spec) w M p maxTime F c)) :
    TouchedBelow B c c_end := by
  have hm_raw := supportWhere_subset_support P _ hm
  cases F with
  | zero => rw [ramRunWithin_zero] at hm_raw; simp at hm_raw
  | succ F' =>
    rw [ramRunWithin_succ, mem_support_bind_iff] at hm_raw
    obtain ⟨s, hs, hk⟩ := hm_raw
    unfold ramStepWithin at hs
    rw [hp] at hs
    dsimp only at hs
    split_ifs at hs with hpre
    · rw [mem_support_bind_iff] at hs
      obtain ⟨s0, hs0, hs1⟩ := hs
      unfold ramStep at hs0
      rw [hp] at hs0
      dsimp only at hs0
      split_ifs at hs0 with hfit
      · simp only [support_pure, Set.mem_singleton_iff] at hs0
        subst hs0
        dsimp only at hs1
        split_ifs at hs1 with hpost
        · simp only [support_pure, Set.mem_singleton_iff] at hs1
          subst hs1
          simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hk
          obtain ⟨rfl, rfl⟩ := hk
          exact Computational.Proofs.WordRAM.Compile.Touched.Basic.TouchedBelow.of_ico_le rfl hbnd
        · simp only [support_pure, Set.mem_singleton_iff] at hs1
          subst hs1; simp at hk
      · simp only [support_pure, Set.mem_singleton_iff] at hs0
        subst hs0; simp at hs1; subst hs1; simp at hk
    · simp only [support_pure, Set.mem_singleton_iff] at hs
      subst hs; simp at hk

theorem phase3_touched_where {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (P : ∀ q : spec.Domain, spec.Range q → Prop)
    (w : ℕ) (M : RAMMacros) (p : RAMProgram r) (fuel B : ℕ)
    (snap : RAMSnapshot r) (bs : List Bool)
    {c₀ : RAMCfg r} (hload : ramLoad w snap bs = some c₀)
    (hc₀_tch : ∀ a ∈ c₀.touched, a < B)
    {lP lB lS tP tB tS : ℕ}
    {PostP PostB PostS : RAMCfg r → RAMCfg r → Prop}
    {gP gS : RAMCfg r → RAMCfg r}
    {fB : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    {PreB PreS : RAMCfg r → Prop}
    (hP : BlockSpec (spec := spec) w M p 0 lP (fun c => c = c₀) PostP tP
      (fun c => pure (some (gP c))))
    (hPT : BlockTouched (spec := spec) w M p 0 lP (fun c => c = c₀) (fun _ => B))
    (hPreB : PreB (gP c₀))
    (hB : BlockSpec (spec := spec) w M p lP lB PreB PostB tB fB)
    (hBT : BlockHaltTouchedWhere (spec := spec) P w M p lP lB PreB (fun _ => B))
    (hPreS : ∀ c₂, c₂.pc = lP + lB → some c₂ ∈ supportWhere P (fB (gP c₀)) →
      PostB (gP c₀) c₂ → PreS c₂)
    (hS : BlockSpec (spec := spec) w M p (lP + lB) lS PreS PostS tS
      (fun c => pure (some (gS c))))
    (hST : BlockTouched (spec := spec) w M p (lP + lB) lS PreS (fun _ => B))
    {ptr len : Fin r} (hhalt : p[lP + lB + lS]? = some (.halt ptr len))
    (hhalt_bnd : ∀ c₂, c₂.pc = lP + lB → some c₂ ∈ supportWhere P (fB (gP c₀)) →
      PostB (gP c₀) c₂ →
      (gS c₂).data.regs ptr + wordsFor w ((gS c₂).data.regs len) ≤ B) :
    ∀ {out : List Bool} {c_end : RAMCfg r},
      some (out, c_end) ∈ supportWhere P (ramRunPhase (spec := spec) w M p fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  intro out c_end hm
  unfold ramRunPhase at hm
  rw [hload] at hm
  have hc₀_pc : c₀.pc = 0 := ramLoad_pc hload
  have hc₀_t : c₀.time = 0 := ramLoad_time_zero hload
  suffices hTB : TouchedBelow B c₀ c_end by
    intro a ha
    by_cases h0 : a ∈ c₀.touched
    · exact hc₀_tch a h0
    · exact hTB a (Finset.mem_sdiff.mpr ⟨ha, h0⟩)
  have hPEx := blockExitsHaltTouchedWhere_of_det (P := P) hP hPT (fun _ _ h => h)
  rcases mem_ramRunWithin_split_runInOrHalt P w M p 0 lP fuel c₀ fuel (by omega) hm with
    hinr₁ | ⟨c₁, F₁, hF₁, hinl₁, hm₁⟩
  · exact (hPEx fuel c₀ (.inr (out, c_end)) hc₀_pc rfl (by simpa [Nat.zero_add] using hinr₁)).2
  · have ht₁ := (hPEx fuel c₀ (.inl c₁) hc₀_pc rfl (by simpa [Nat.zero_add] using hinl₁)).2
    dsimp only at ht₁
    have hc₁_r := supportWhere_subset_support P _
      ((mem_supportWhere_runInOrHalt_inl_iff P w M p 0 lP fuel c₀ c₁).1 hinl₁)
    have hc₁_f : some c₁ ∈ support (runIn (spec := spec) w M p 0 (0 + lP)
        (max fuel (c₀.time + tP)) c₀) := by
      simpa [Nat.zero_add] using
        Computational.Proofs.WordRAM.Compile.Touched.Basic.runIn_some_mono_T w M p 0 lP
          (le_max_left fuel (c₀.time + tP)) c₀ c₁ hc₁_r
    rw [hP.run c₀ ⟨hc₀_pc, rfl⟩ _ (le_max_right _ _)] at hc₁_f
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc₁_f
    subst hc₁_f
    have hpc₁ : (gP c₀).pc = lP := by
      have := (hP.post c₀ ⟨hc₀_pc, rfl⟩ (gP c₀) (by simp)).1.1; omega
    rcases mem_ramRunWithin_split_runInOrHalt P w M p lP (lP + lB) fuel (gP c₀) F₁ hF₁ hm₁ with
      hinr₂ | ⟨c₂, F₂, hF₂, hinl₂, hm₂⟩
    · exact ht₁.trans (hBT fuel (gP c₀) (.inr (out, c_end)) ⟨hpc₁, hPreB⟩ hinr₂)
    · have ht₂ := hBT fuel (gP c₀) (.inl c₂) ⟨hpc₁, hPreB⟩ hinl₂
      dsimp only at ht₂
      have hc₂_w := (mem_supportWhere_runInOrHalt_inl_iff P w M p lP (lP + lB) fuel
        (gP c₀) c₂).1 hinl₂
      have hc₂_f := runIn_some_supportWhere_mono_T P w M p lP (lP + lB)
        (le_max_left fuel ((gP c₀).time + tB)) (gP c₀) c₂ hc₂_w
      rw [hB.run (gP c₀) ⟨hpc₁, hPreB⟩ _ (le_max_right _ _)] at hc₂_f
      obtain ⟨⟨hpc₂, hpB⟩, -⟩ :=
        hB.post (gP c₀) ⟨hpc₁, hPreB⟩ c₂ (supportWhere_subset_support P _ hc₂_f)
      have hpreS₂ := hPreS c₂ hpc₂ hc₂_f hpB
      have hSEx := blockExitsHaltTouchedWhere_of_det (P := P) hS hST (fun _ _ h => h)
      rcases mem_ramRunWithin_split_runInOrHalt P w M p (lP + lB) (lP + lB + lS) fuel c₂ F₂
          hF₂ hm₂ with hinr₃ | ⟨c₃, F₃, _, hinl₃, hm₃⟩
      · exact (ht₁.trans ht₂).trans (hSEx fuel c₂ (.inr (out, c_end)) hpc₂ hpreS₂ hinr₃).2
      · have ht₃ := (hSEx fuel c₂ (.inl c₃) hpc₂ hpreS₂ hinl₃).2
        dsimp only at ht₃
        have hc₃_r := supportWhere_subset_support P _
          ((mem_supportWhere_runInOrHalt_inl_iff P w M p (lP + lB) (lP + lB + lS) fuel c₂ c₃).1
            hinl₃)
        have hc₃_f := Computational.Proofs.WordRAM.Compile.Touched.Basic.runIn_some_mono_T w M p
          (lP + lB) (lP + lB + lS) (le_max_left fuel (c₂.time + tS)) c₂ c₃ hc₃_r
        rw [hS.run c₂ ⟨hpc₂, hpreS₂⟩ _ (le_max_right _ _)] at hc₃_f
        simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc₃_f
        subst hc₃_f
        have hpc₃ : (gS c₂).pc = lP + lB + lS := by
          have := (hS.post c₂ ⟨hpc₂, hpreS₂⟩ (gS c₂) (by simp)).1.1; omega
        have ht₄ := ramRunWithin_halt_step_touchedBelow P w M p fuel F₃ B (gS c₂) ptr len
          (by rw [hpc₃]; exact hhalt) (hhalt_bnd c₂ hpc₂ hc₂_f hpB) hm₃
        exact ((ht₁.trans ht₂).trans ht₃).trans ht₄

/-- **Value-guarded phase codec + touched-address contract (`DesSerOKVT`)**:
extends `CompileCodec2.DesSerOKV` with prefix `BlockTouched < B`, body heap headroom `≤ B`,
suffix `BlockTouched < B`, and final `.halt` read window `≤ B`. -/
@[expose] def DesSerOKVT {S₀ : Sig} {ι : Type} {T : OracleSpec ι}
    (I : Iface S₀ T) [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : ℕ) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool) (pc : PhaseCode)
    (p : RAMProgram numRegs) (lB tB : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S₀)} (t : Ty S₀) (ρ : Env Γ) {β : Type} (m : t.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop) (G : t.denote → Prop) (B : ℕ) : Prop :=
  ∃ (c0 : RAMCfg numRegs) (tP tS hw : ℕ) (gP gS : RAMCfg numRegs → RAMCfg numRegs) (hb : ℕ)
    (PreS : RAMCfg numRegs → Prop),
    ramLoad w snap bs = some c0 ∧ tP ≤ pc.tPre ∧ tS + hw ≤ pc.tSuf ∧
    BlockSpec (spec := wireSpec I) w M p 0 pc.pre.length (fun c => c = c0) (fun _ _ => True) tP
      (fun c => pure (some (gP c))) ∧
    BlockTouched (spec := wireSpec I) w M p 0 pc.pre.length (fun c => c = c0) (fun _ => B) ∧
    FramePre w enc ρ pc.offs hb pc.dst pc.room tB (gP c0) ∧
    (gP c0).data.regs regHp + tB ≤ B ∧
    BlockSpec (spec := wireSpec I) w M p (pc.pre.length + lB) pc.suf.length PreS
      (fun _ _ => True) tS (fun c => pure (some (gS c))) ∧
    BlockTouched (spec := wireSpec I) w M p (pc.pre.length + lB) pc.suf.length PreS (fun _ => B) ∧
    ∀ tm, tm ≤ tB → ∀ v c', c'.pc = pc.pre.length + lB →
      FrameDiscipline w enc t hb pc.dst pc.room tm (gP c0) v c' → G v →
      PreS c' ∧
      Fits w ((gS c').data.regs pc.ptr + wordsFor w ((gS c').data.regs pc.len)) ∧
      wordsFor w ((gS c').data.regs pc.len) ≤ hw ∧
      (gS c').data.regs pc.ptr + wordsFor w ((gS c').data.regs pc.len) ≤ B ∧
      Rel (haltOut w pc.ptr pc.len (gS c'), haltSnap w pc.ptr pc.len (gS c')) (m v)

/-- Unguarded phase codec + touched-address contract (`DesSerOK` + `< B`). -/
@[expose] def DesSerOKT {S₀ : Sig} {ι : Type} {T : OracleSpec ι}
    (I : Iface S₀ T) [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : ℕ) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool) (pc : PhaseCode)
    (p : RAMProgram numRegs) (lB tB : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S₀)} (t : Ty S₀) (ρ : Env Γ) {β : Type} (m : t.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop) (B : ℕ) : Prop :=
  DesSerOKVT I w M enc pc p lB tB snap bs t ρ m Rel (fun _ => True) B

/-- `gsupp`-guarded phase codec + touched-address contract (`DesSerOKG` + `< B`). -/
@[expose] def DesSerOKGT {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    (I : Iface S₀ T) [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : ℕ) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool) (A : AnsPred I)
    (pc : PhaseCode) (p : RAMProgram numRegs) (lB tB : ℕ) (snap : RAMSnapshot numRegs)
    (bs : List Bool) {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ)
    {β : Type} (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (B : ℕ) : Prop :=
  DesSerOKVT I w M enc pc p lB tB snap bs t ρ m Rel (fun v => v ∈ gsupp I A (wireEval cm ρ)) B

theorem DesSerOKVT.toDesSerOKV {S₀ : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} {pc : PhaseCode}
    {p : RAMProgram numRegs} {lB tB : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {Γ : List (Ty S₀)} {t : Ty S₀} {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop} {G : t.denote → Prop} {B : ℕ}
    (h : DesSerOKVT I w M enc pc p lB tB snap bs t ρ m Rel G B) :
    DesSerOKV I w M enc pc p lB tB snap bs t ρ m Rel G := by
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, i1, i2, i3, i4, _, i6, _, i8, _, i10⟩ := h
  refine ⟨c0, tP, tS, hw, gP, gS, hb, PreS, i1, i2, i3, i4, i6, i8, ?_⟩
  intro tm htm v c' hpc hD hG
  obtain ⟨s1, s2, s3, _, s5⟩ := i10 tm htm v c' hpc hD hG
  exact ⟨s1, s2, s3, s5⟩

theorem DesSerOKT.toDesSerOK {S₀ : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} {pc : PhaseCode}
    {p : RAMProgram numRegs} {lB tB : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {Γ : List (Ty S₀)} {t : Ty S₀} {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop} {B : ℕ}
    (h : DesSerOKT I w M enc pc p lB tB snap bs t ρ m Rel B) :
    DesSerOK I w M enc pc p lB tB snap bs t ρ m Rel :=
  desSerOK_of_V h.toDesSerOKV

theorem DesSerOKGT.toDesSerOKG {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {pc : PhaseCode} {p : RAMProgram numRegs} {lB tB : ℕ} {snap : RAMSnapshot numRegs}
    {bs : List Bool} {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {ρ : Env Γ}
    {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop} {B : ℕ}
    (h : DesSerOKGT I w M enc A pc p lB tB snap bs cm ρ m Rel B) :
    DesSerOKG I w M enc A pc p lB tB snap bs cm ρ m Rel :=
  desSerOKG_of_V h.toDesSerOKV

theorem DesSerOKVT.mono_G_Rel_B {S₀ : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} {pc : PhaseCode}
    {p : RAMProgram numRegs} {lB tB : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {Γ : List (Ty S₀)} {t : Ty S₀} {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel₁ Rel₂ : List Bool × RAMSnapshot numRegs → β → Prop}
    {G₁ G₂ : t.denote → Prop} {B₁ B₂ : ℕ}
    (h : DesSerOKVT I w M enc pc p lB tB snap bs t ρ m Rel₁ G₁ B₁)
    (hG : ∀ v, G₂ v → G₁ v)
    (hRel : ∀ out v, G₂ v → Rel₁ out (m v) → Rel₂ out (m v))
    (hB : B₁ ≤ B₂) :
    DesSerOKVT I w M enc pc p lB tB snap bs t ρ m Rel₂ G₂ B₂ := by
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := h
  refine ⟨c0, tP, tS, hw, gP, gS, hb, PreS, i1, i2, i3, i4,
    i5.mono (fun _ _ e => e) (fun _ _ _ => hB), i6, i7.trans hB, i8,
    i9.mono (fun _ _ e => e) (fun _ _ _ => hB), ?_⟩
  intro tm htm v c' hpc hD hG₂
  obtain ⟨s1, s2, s3, s4, s5⟩ := i10 tm htm v c' hpc hD (hG v hG₂)
  exact ⟨s1, s2, s3, s4.trans hB, hRel _ v hG₂ s5⟩

theorem DesSerOKT.toDesSerOKGT {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} (A : AnsPred I)
    {pc : PhaseCode} {p : RAMProgram numRegs} {lB tB : ℕ} {snap : RAMSnapshot numRegs}
    {bs : List Bool} {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) {ρ : Env Γ}
    {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop} {B : ℕ}
    (h : DesSerOKT I w M enc pc p lB tB snap bs t ρ m Rel B) :
    DesSerOKGT I w M enc A pc p lB tB snap bs cm ρ m Rel B :=
  h.mono_G_Rel_B (fun _ _ => trivial) (fun _ _ _ hr => hr) le_rfl

theorem DesSerOKGT.mono_rel {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {pc : PhaseCode} {p : RAMProgram numRegs} {lB tB : ℕ} {snap : RAMSnapshot numRegs}
    {bs : List Bool} {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {ρ : Env Γ}
    {β : Type} {m : t.denote → β} {Rel₁ Rel₂ : List Bool × RAMSnapshot numRegs → β → Prop} {B : ℕ}
    (h : DesSerOKGT I w M enc A pc p lB tB snap bs cm ρ m Rel₁ B)
    (hRel : ∀ out v, v ∈ gsupp I A (wireEval cm ρ) → Rel₁ out (m v) → Rel₂ out (m v)) :
    DesSerOKGT I w M enc A pc p lB tB snap bs cm ρ m Rel₂ B :=
  h.mono_G_Rel_B (fun _ hv => hv) hRel le_rfl

/-- **Master 1-call phase touched theorem (`DesSerOKGT.phaseProg_touched_where`)**:
combines `GenOKCFHT P` on the compiled body with `DesSerOKGT ... B` on the phase wrapper to bound
`∀ a ∈ c_end.touched, a < B` for **arbitrary `fuel`** (including `stepFuel` / `withKindFuels` /
`withKindFuels2`!). -/
theorem DesSerOKGT.phaseProg_touched_where {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} {Ans : AnsPred I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t}
    {g : Computational.Proofs.WordRAM.Compile.ExprCompile.Gen}
    {lB req : ℕ} {F : Env Γ → ℕ}
    (hg : GenOKCFHT P w M enc Ans g lB req F cm)
    {pc : PhaseCode} (hreq : req ≤ pc.room) (fuel : ℕ) {B : ℕ}
    {snap : RAMSnapshot numRegs} {bs : List Bool} {ρ : Env Γ}
    {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hfits : compFitsW w enc Ans cm ρ)
    (hsnap : ∀ a ∈ snap.touched, a < B)
    (hin : (packBits w bs).length + 1 ≤ B)
    (hDS : DesSerOKGT I w M enc Ans pc
      (phaseProg pc (g pc.offs pc.dst pc.pre.length)) lB (F ρ) snap bs cm ρ m Rel B) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg pc (g pc.offs pc.dst pc.pre.length)) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  obtain ⟨hl, time, htb, ok⟩ := hg
  obtain ⟨c₀, tP, tS, _, gP, gS, hb, PreS, hload, _, _, hP, hPT, hpre, hhpB, hS, hST, hsuf⟩ := hDS
  let Pprog := phaseProg pc (g pc.offs pc.dst pc.pre.length)
  have hc₀_tch := ramLoad_touched_lt hload hsnap hin
  have hblk : BlockAt Pprog pc.pre.length (g pc.offs pc.dst pc.pre.length) :=
    blockAt_append _ _ _
  have hok := ok Pprog pc.offs pc.dst pc.room pc.pre.length hreq hblk
  have hlen : (g pc.offs pc.dst pc.pre.length).length = lB := hl _ _ _
  have hhalt : Pprog[pc.pre.length + lB + pc.suf.length]? = some (.halt pc.ptr pc.len) := by
    simp only [Pprog, phaseProg, List.append_assoc]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega)]
    simp [hlen, show pc.pre.length + lB + pc.suf.length - pc.pre.length - lB - pc.suf.length = 0
      by omega]
  obtain ⟨FJ, _, hJ⟩ := hok.1 ρ hb
  have hpre_t := FramePre.mono_head hpre (htb ρ)
  have hB1 : BlockSpec (spec := wireSpec I) w M Pprog pc.pre.length lB (fun c => c = gP c₀)
      (fun _ c₂ => ∃ v, FrameDiscipline w enc t hb pc.dst pc.room (time ρ) (gP c₀) v c₂ ∧
        v ∈ gsupp I Ans (wireEval cm ρ))
      (time ρ) (fun _ => Option.map Prod.snd <$> FJ (gP c₀)) := by
    refine ((hJ.toBlockSpec.mono
      (fun c hc => ⟨hc.1, by rw [hc.2]; exact ⟨hpre_t, hfits⟩⟩)
      (fun c c₂ ⟨_, hc⟩ ⟨hpc₂, v, _, hd, hgs⟩ => by
        subst hc; exact ⟨hpc₂, v, hd, hgs⟩)
      le_rfl).congr_f (fun c hc => by rw [hc.2]))
  have hBT1 : BlockHaltTouchedWhere (spec := wireSpec I) P w M Pprog pc.pre.length lB
      (fun c => c = gP c₀) (fun _ => B) :=
    (hok.2 ρ hb).mono (fun _ _ h => by subst h; exact ⟨hpre_t, hfits⟩)
      (fun _ _ h => by subst h; have := htb ρ; omega)
  intro out c_end hm
  exact phase3_touched_where P w M Pprog fuel B snap bs hload hc₀_tch
    (PreB := fun c => c = gP c₀) (PreS := PreS)
    hP hPT rfl hB1 hBT1
    (fun c₂ hpc₂ _ ⟨v, hd, hv⟩ => (hsuf (time ρ) (htb ρ) v c₂ hpc₂ hd hv).1)
    hS hST hhalt
    (fun c₂ hpc₂ _ ⟨v, hd, hv⟩ => (hsuf (time ρ) (htb ρ) v c₂ hpc₂ hd hv).2.2.2.1) hm

/-- 1-call phase touched theorem for `DesSerOKT` (`init` phase). -/
theorem DesSerOKT.phaseProg_touched_where {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} {Ans : AnsPred I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t}
    {g : Computational.Proofs.WordRAM.Compile.ExprCompile.Gen}
    {lB req : ℕ} {F : Env Γ → ℕ}
    (hg : GenOKCFHT P w M enc Ans g lB req F cm)
    {pc : PhaseCode} (hreq : req ≤ pc.room) (fuel : ℕ) {B : ℕ}
    {snap : RAMSnapshot numRegs} {bs : List Bool} {ρ : Env Γ}
    {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hfits : compFitsW w enc Ans cm ρ)
    (hsnap : ∀ a ∈ snap.touched, a < B)
    (hin : (packBits w bs).length + 1 ≤ B)
    (hDS : DesSerOKT I w M enc pc
      (phaseProg pc (g pc.offs pc.dst pc.pre.length)) lB (F ρ) snap bs t ρ m Rel B) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg pc (g pc.offs pc.dst pc.pre.length)) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B :=
  (hDS.toDesSerOKGT Ans cm).phaseProg_touched_where P hg hreq fuel hfits hsnap hin

/-! ### 4. Glue `InstrsTouchedBelow` & Generic `natDesSerOK_haltVT` / `natDesSerOK_haltVST` / `natDesSerOK_initVRT` -/

theorem stStoreCode_instrsTouchedBelow (FB B : ℕ) (c : RAMCfg numRegs) (hFB : FB + 1 < B) :
    InstrsTouchedBelow B (stStoreCode FB) c := by
  simp +decide only [stStoreCode, regFp, regSt, regT, regX, InstrsTouchedBelow, InstrTouchedBelow,
    exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true, ite_false,
    true_and, and_true] at hFB ⊢
  exact ⟨by omega, hFB⟩

theorem resGlue_instrsTouchedBelow (FB B : ℕ) (c : RAMCfg numRegs)
    (hSt : c.data.regs regSt + 1 < B) (hFB : FB + 2 < B) :
    InstrsTouchedBelow B (resGlue FB) c := by
  simp +decide only [resGlue, splitCode, store3Code, List.cons_append, List.nil_append,
    regFp, regSt, regX, regC, regT, regOut, regLen,
    InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, set_mem,
    Function.update_apply, ite_true, ite_false, true_and, and_true] at hSt hFB ⊢
  exact ⟨hSt, by omega, by omega, by omega, by simpa [Nat.add_assoc] using hFB⟩

theorem resQGlue_instrsTouchedBelow (FB B : ℕ) (c : RAMCfg numRegs)
    (hSt : c.data.regs regSt + 1 < B) (hFB : FB + 3 < B) :
    InstrsTouchedBelow B (resQGlue FB) c := by
  simp +decide only [resQGlue, resGlue, splitCode, store3Code, List.cons_append, List.nil_append,
    regFp, regSt, regX, regC, regT,
    regOut, regLen, rI, rD, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval, set_regs,
    set_mem, Function.update_apply, ite_true, ite_false, true_and, and_true] at hSt hFB ⊢
  exact ⟨by omega, hSt, by omega, by omega, by omega, by omega, hFB⟩

theorem finGlue_instrsTouchedBelow (FB B : ℕ) (c : RAMCfg numRegs)
    (hX : c.data.regs regX + 1 < B) (hFB : FB + 2 < B) :
    InstrsTouchedBelow B (finGlue FB) c := by
  simp +decide only [finGlue, splitCode, store3Code, List.cons_append, List.nil_append,
    regFp, regSt, regX, regC, regT, regOut, regLen,
    InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, set_mem,
    Function.update_apply, ite_true, ite_false, true_and, and_true] at hX hFB ⊢
  exact ⟨hX, by omega, by omega, by omega, by simpa [Nat.add_assoc] using hFB⟩

theorem pairLoadCode_instrsTouchedBelow (dst B : ℕ) (c : RAMCfg numRegs)
    (hd : c.data.regs regFp + dst < B)
    (hp : c.data.mem (c.data.regs regFp + dst) + 1 < B) :
    InstrsTouchedBelow B (pairLoadCode dst) c := by
  simp +decide only [pairLoadCode,
    regFp, regC, regX, regT, regSt, InstrsTouchedBelow,
    InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply,
    ite_true, ite_false, true_and, and_true] at hd hp ⊢
  exact ⟨hd, by omega, hp⟩

theorem finLoadCode_instrsTouchedBelow (dst B : ℕ) (c : RAMCfg numRegs)
    (hd : c.data.regs regFp + dst < B) :
    InstrsTouchedBelow B (finLoadCode dst) c := by
  simp +decide only [finLoadCode,
    regFp, regC, regX, InstrsTouchedBelow, InstrTouchedBelow,
    exec, RAMBinOp.eval, set_regs, Function.update_apply, ite_true, ite_false,
    true_and, and_true] at hd ⊢
  exact hd

theorem cdLoadCode_instrsTouchedBelow (dst B : ℕ) (c : RAMCfg numRegs)
    (hfp : c.data.regs regFp < B) (hd : c.data.regs regFp + dst < B) :
    InstrsTouchedBelow B (cdLoadCode dst) c := by
  simp +decide only [cdLoadCode, finLoadCode, List.cons_append, List.nil_append,
    regFp, regC, regX, regSt, InstrsTouchedBelow,
    InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, Function.update_apply,
    ite_true, ite_false, true_and, and_true] at hfp hd ⊢
  exact ⟨hfp, hd⟩

theorem pairQLoadCode_instrsTouchedBelow (dst qSlot B : ℕ) (c : RAMCfg numRegs)
    (hq : c.data.regs regFp + qSlot < B)
    (hd : c.data.regs regFp + dst < B)
    (hp : c.data.mem (c.data.regs regFp + dst) + 1 < B)
    (hhp : c.data.regs regHp + 1 < B) :
    InstrsTouchedBelow B (pairQLoadCode dst qSlot) c := by
  simp +decide only [pairQLoadCode, regFp, regHp, regX, regC, regT, regSt, rI, rN, rD,
    InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, set_mem,
    Function.update_apply, ite_true, ite_false, true_and, and_true] at hq hd hp hhp ⊢
  exact ⟨hq, hd, by omega, hp, by omega, hhp⟩

theorem preQLoadCode_instrsTouchedBelow (dst B : ℕ) (c : RAMCfg numRegs)
    (h1 : c.data.regs regFp + 1 < B)
    (hd : c.data.regs regFp + dst < B)
    (hp : c.data.mem (c.data.regs regFp + dst) + 1 < B)
    (hq : c.data.mem (c.data.mem (c.data.regs regFp + dst) + 1) + 1 < B)
    (hhp : c.data.regs regHp + 3 < B) :
    InstrsTouchedBelow B (preQLoadCode dst) c := by
  simp +decide only [preQLoadCode, regFp, regHp, regX, regC, regT, regSt, rI, rN, rSB, rD,
    InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, set_mem,
    Function.update_apply, ite_true, ite_false, true_and, and_true] at h1 hd hp hq hhp ⊢
  exact ⟨h1, hd, by omega, hp, by omega, hq, by omega, by omega, by omega,
    by simpa [Nat.add_assoc] using hhp⟩

theorem preQLoadSaveCode_instrsTouchedBelow (dst B : ℕ) (c : RAMCfg numRegs)
    (hdst3 : 3 ≤ dst)
    (h2 : c.data.regs regFp + 2 < B)
    (hd : c.data.regs regFp + dst < B)
    (hHB : c.data.regs regFp + dst ≤ c.data.mem (c.data.regs regFp + dst))
    (hp : c.data.mem (c.data.regs regFp + dst) + 1 < B)
    (hq : c.data.mem (c.data.mem (c.data.regs regFp + dst) + 1) + 1 < B)
    (hhp : c.data.regs regHp + 3 < B) :
    InstrsTouchedBelow B (preQLoadSaveCode dst) c := by
  set Pfx : List (RAMInstr numRegs) :=
    [.const regT 1, .bin .add rD regFp regT, .load rI rD, .bin .add rD rD regT, .store rD rI]
  set cS := execs Pfx c
  have hcS_fp : cS.data.regs regFp = c.data.regs regFp := rfl
  have hcS_hp : cS.data.regs regHp = c.data.regs regHp := rfl
  have hcS_mem : cS.data.mem =
      Function.update c.data.mem (c.data.regs regFp + 2) (c.data.mem (c.data.regs regFp + 1)) := by
    simp +decide [cS, Pfx, exec, RAMData.set, Function.update, RAMBinOp.eval, regFp, regT, rI, rD]
  have hp_eq : cS.data.mem (c.data.regs regFp + dst) = c.data.mem (c.data.regs regFp + dst) := by
    rw [hcS_mem, Function.update_of_ne (by omega)]
  have hq_eq : cS.data.mem (c.data.mem (c.data.regs regFp + dst) + 1) =
      c.data.mem (c.data.mem (c.data.regs regFp + dst) + 1) := by
    rw [hcS_mem, Function.update_of_ne (by omega)]
  have hPfx : InstrsTouchedBelow B Pfx c := by
    simp +decide only [Pfx, regFp, regT, rI, rD, InstrsTouchedBelow, InstrTouchedBelow, exec,
      RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true, ite_false, true_and,
      and_true] at h2 ⊢
    exact ⟨by omega, by simpa [Nat.add_assoc] using h2⟩
  unfold preQLoadSaveCode
  rw [Computational.Proofs.WordRAM.Compile.Touched.Basic.instrsTouchedBelow_append]
  refine ⟨hPfx, preQLoadCode_instrsTouchedBelow dst B cS
    (by rw [hcS_fp]; omega) (by rw [hcS_fp]; exact hd) (by rw [hcS_fp, hp_eq]; exact hp)
    (by rw [hcS_fp, hp_eq, hq_eq]; exact hq) (by rw [hcS_hp]; exact hhp)⟩

private theorem natSerHalt_spec_regOut {S₀ : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (p : RAMProgram numRegs) (o HB Hm tS : ℕ) {St : Ty S₀} (S0 : NSerI w enc regLen St [])
    (Pser : St.denote → Prop) (Out : List Bool → St.denote → Prop)
    (htS : ∀ v, Pser v → 5 + S0.time v + 5 ≤ tS)
    (hOut : ∀ v, Pser v → Out (S0.bits v) v)
    (hblk : BlockAt p o (natSerSuf S0 o)) :
    ∃ (tSH' hw' : ℕ) (gH : RAMCfg numRegs → RAMCfg numRegs),
      tSH' + hw' ≤ 2 + 2 * tS ∧
      BlockSpec (spec := spec) w M p o (natSerSuf S0 o).length
        (fun c => ∃ v, Pser v ∧ NatSerHaltPre w enc HB Hm tS St v c)
        (fun c c' => ∀ v, Pser v → NatSerHaltPre w enc HB Hm tS St v c →
          SerHaltPost w hw' Out v c c' ∧
          c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ c.data.regs regHp + tS) tSH'
        (fun c => pure (some (gH c))) := by
  have hpre : BlockAt p o serPreCode := hblk.left
  have hserB : BlockAt p (o + 2) (Computational.Proofs.WordRAM.Native.SerI.nwSerCode S0 regX (o + 2)) :=
    blockAt_cons_right hblk (by simp [serPreCode])
  have hFOK := nwSer_serFOK (spec := spec) hw regLen_ge13 S0 M p (o + 2) HB regX hserB
  obtain ⟨g, hg⟩ : ∃ g : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := spec) w M p o (2 + (5 + S0.len + 5))
        (fun c => ∃ vp : { v : St.denote // Pser v }, NatSerHaltPre w enc HB Hm tS St vp.1 c)
        (fun c c' => ∀ vp : { v : St.denote // Pser v },
          NatSerHaltPre w enc HB Hm tS St vp.1 c →
          SerHaltPost w tS Out vp.1 c c' ∧
          c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ c.data.regs regHp + tS) (2 + tS)
        (fun c => pure (some (g c))) := by
    refine blockSpec_choose (spec := spec) (V := { v : St.denote // Pser v }) (fun ⟨v, hvP⟩ => ?_)
    obtain ⟨gS, hS⟩ := hFOK v
    have htv : 5 + S0.time v + 5 ≤ tS := htS v hvP
    have h1 := straight_spec (spec := spec) w M p serPreCode o hpre
    have h1' : BlockSpec (spec := spec) w M p o 2 (NatSerHaltPre w enc HB Hm tS St v)
        (fun c c' => c' = execs serPreCode c) 2 (fun c => pure (some (execs serPreCode c))) :=
      block_mono h1 (fun c _ _ => Computational.Proofs.WordRAM.Compile.Phase.serPreCode_safe w c)
        (fun _ _ _ _ _ h => h) le_rfl
    have hS' := block_mono hS (fun _ _ h => h) (fun _ _ _ _ _ h => h) htv
    have h12 := det_seq h1' hS' (by
      rintro c - ⟨hr, -, hH, hF⟩ - -
      obtain ⟨-, e2, e3, -, -, e6, e7⟩ :=
        Computational.Proofs.WordRAM.Compile.Phase.serPreCode_exec c
      refine ⟨by rw [e3, e6, e7]; exact hr, by rw [e2, e3], ?_⟩
      dsimp only; rw [e2]; exact fits_mono hF (by omega))
    refine ⟨_, block_mono h12 (fun _ _ h => h) ?_ le_rfl⟩
    rintro c c'' - ⟨-, -, hH, hF⟩ - ⟨-, rfl, hP⟩
    obtain ⟨e1, e2, e3, e4, e5, -, e7⟩ :=
      Computational.Proofs.WordRAM.Compile.Phase.serPreCode_exec c
    obtain ⟨ws, ⟨rfl, hlenR⟩, hwsL, hm, -, hHp, -, hKeep⟩ := hP
    dsimp only at hwsL
    have hFp := hKeep regFp serKeepN_regFp'
    have hOutR := hKeep regOut serKeepN_regOut'
    have hSt := hKeep regSt serKeepN_regSt'
    have hwf : wordsFor w (S0.bits v).length = (packBits w (S0.bits v)).length :=
      (packBits_length hw (S0.bits v)).symm
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [haltOut]
      rw [hlenR, hOutR, e1, hm, e2, e7, unpackWords_writeWords_packBits hw]
      exact hOut v hvP
    · rw [hOutR, e1, hlenR, hwf]; exact fits_mono hF (by omega)
    · rw [hHp, e3]
    · rw [hFp, e4]
    · rw [hSt, e5]
    · intro a ha
      rw [hm, e2, e7]; simp only [writeWords]; split_ifs with h
      · omega
      · rfl
    · rw [hlenR, hwf]; omega
    · rw [hOutR, e1, hlenR, hwf]; omega
  refine ⟨2 + tS, tS, g, by omega, ?_⟩
  rw [natSerSuf_length, show 12 + S0.len = 2 + (5 + S0.len + 5) by omega]
  exact block_mono hg (fun _ _ ⟨v, hvP, hSH⟩ => ⟨⟨v, hvP⟩, hSH⟩)
    (fun _ _ _ _ _ hp v hvP hSH => hp ⟨v, hvP⟩ hSH) le_rfl

private theorem natSerHaltS_spec_regOut {S₀ : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (p : RAMProgram numRegs) (o extra stk HB Hm tS : ℕ) {St : Ty S₀}
    (S0 : NSerS w enc regLen stk St [])
    (Pser : St.denote → Prop) (Out : List Bool → St.denote → Prop)
    (htS : ∀ v, Pser v → extra + stk + (5 + S0.time v + 5) ≤ tS)
    (hOut : ∀ v, Pser v → Out (S0.bits v) v)
    (hblk : BlockAt p o (natSerSufS extra S0 o)) :
    ∃ (tSH' hw' : ℕ) (gH : RAMCfg numRegs → RAMCfg numRegs),
      tSH' + hw' ≤ 3 + 2 * tS ∧
      BlockSpec (spec := spec) w M p o (natSerSufS extra S0 o).length
        (fun c => ∃ v, Pser v ∧ NatSerHaltPreS w enc extra HB Hm tS St v c)
        (fun c c' => ∀ v, Pser v → NatSerHaltPreS w enc extra HB Hm tS St v c →
          SerHaltPost w hw' Out v c c' ∧
          c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ c.data.regs regHp + tS) tSH'
        (fun c => pure (some (gH c))) := by
  have hpre : BlockAt p o (serPreOffCode (extra + stk)) := hblk.left
  have hserB : BlockAt p (o + 3) (CompQuerySer.nwSerCodeS S0 regX (o + 3)) :=
    blockAt_cons_right hblk (by simp)
  let OutS : ℕ → List ℕ → St.denote → Prop :=
    fun n ws u => ws = packBits w (S0.bits u) ∧ n = (S0.bits u).length
  obtain ⟨g, hg⟩ : ∃ g : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := spec) w M p o (3 + (5 + S0.len + 5))
        (fun c => ∃ hpv : ℕ × { v : St.denote // Pser v },
          c.data.regs regHp = hpv.1 ∧ NatSerHaltPreS w enc extra HB Hm tS St hpv.2.1 c)
        (fun c c' => ∀ hpv : ℕ × { v : St.denote // Pser v },
          (c.data.regs regHp = hpv.1 ∧ NatSerHaltPreS w enc extra HB Hm tS St hpv.2.1 c) →
          SerHaltPost w tS Out hpv.2.1 c c' ∧
          c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ c.data.regs regHp + tS) (3 + tS)
        (fun c => pure (some (g c))) := by
    refine blockSpec_choose (spec := spec) (V := ℕ × { v : St.denote // Pser v })
      (fun ⟨hp0, ⟨v, hvP⟩⟩ => ?_)
    have htv : extra + stk + (5 + S0.time v + 5) ≤ tS := htS v hvP
    have hFOK := CompQuerySer.nwSer_serFSOK_of (spec := spec) hw regLen_ge13 S0 M p (o + 3) HB
      (hp0 + extra) regX (Keep := SerKeepN regLen) (tS := fun u => 5 + S0.time u + 5) (Out := OutS)
      (fun _ h => h) (fun _ => le_rfl) (fun _ => ⟨rfl, rfl⟩) hserB v
    obtain ⟨gS, hS⟩ := hFOK
    have h1 := straight_spec (spec := spec) w M p (serPreOffCode (extra + stk)) o hpre
    have h1' : BlockSpec (spec := spec) w M p o 3
        (fun c => c.data.regs regHp = hp0 ∧ NatSerHaltPreS w enc extra HB Hm tS St v c)
        (fun c c' => c' = execs (serPreOffCode (extra + stk)) c) 3
        (fun c => pure (some (execs (serPreOffCode (extra + stk)) c))) :=
      block_mono h1 (fun c _ ⟨_, _, _, hH, hF⟩ =>
        serPreOffCode_safe w (extra + stk) c
          (fits_mono hF (by omega)) (fits_mono hF (by omega)))
        (fun _ _ _ _ _ h => h) le_rfl
    have hS' := block_mono hS (fun _ _ h => h) (fun _ _ _ _ _ h => h)
      (show 5 + S0.time v + 5 ≤ tS by omega)
    have h12 := det_seq h1' hS' (by
      rintro c - ⟨hhp0, hr, -, hH, hF⟩ - -
      obtain ⟨-, e2, -, -, -, e6, e7⟩ := serPreOffCode_exec (extra + stk) c
      refine ⟨by rw [e6, e7, ← hhp0]; exact hr, by rw [e2, hhp0]; omega, ?_⟩
      dsimp only; rw [e2]; exact fits_mono hF (by omega))
    refine ⟨_, block_mono h12 (fun _ _ h => h) ?_ le_rfl⟩
    rintro c c'' - ⟨hhp0, -, -, hH, hF⟩ - ⟨-, -, hP⟩
    obtain ⟨e1, e2, e3, e4, e5, -, e7⟩ := serPreOffCode_exec (extra + stk) c
    obtain ⟨ws, ⟨rfl, hlenR⟩, hwsL, hW1, hBelow, -, hHp, -, hKeep⟩ := hP
    dsimp only at hwsL
    have hFp := hKeep regFp serKeepN_regFp'
    have hOutR := hKeep regOut serKeepN_regOut'
    have hSt := hKeep regSt serKeepN_regSt'
    have hwf : wordsFor w (S0.bits v).length = (packBits w (S0.bits v)).length :=
      (packBits_length hw (S0.bits v)).symm
    have hwf_le := wordsFor_le_self hw (S0.bits v).length
    have hbt_le := S0.bits_le_time v
    have hmW : c''.data.mem =
        writeWords c''.data.mem ((execs (serPreOffCode (extra + stk)) c).data.regs regC)
          (packBits w (S0.bits v)) :=
      CompQuerySer.mem_eq_writeWords_self hW1
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [haltOut]
      rw [hlenR, hOutR, e1, ← e2, hmW, unpackWords_writeWords_packBits hw]
      exact hOut v hvP
    · rw [hOutR, e1, hlenR, hwf]; exact fits_mono hF (by omega)
    · rw [hHp, e3]
    · rw [hFp, e4]
    · rw [hSt, e5]
    · intro a ha; rw [hBelow a (by rw [e2]; omega), e7]
    · rw [hlenR, hwf]; omega
    · rw [hOutR, e1, hlenR]; omega
  refine ⟨3 + tS, tS, g, by omega, ?_⟩
  rw [natSerSufS_length, show 13 + S0.len = 3 + (5 + S0.len + 5) by omega]
  exact block_mono hg (fun c _ ⟨v, hvP, hSH⟩ => ⟨(c.data.regs regHp, ⟨v, hvP⟩), rfl, hSH⟩)
    (fun c _ _ _ _ hp v hvP hSH => hp (c.data.regs regHp, ⟨v, hvP⟩) ⟨rfl, hSH⟩) le_rfl

/-- **Value-guarded generic `natSerSuf` phase assembly with `BlockTouched` (`natDesSerOK_haltVT`)**. -/
theorem natDesSerOK_haltVT {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (pc : PhaseCode) (body : RAMProgram numRegs) (lB tB : ℕ)
    (lD HB Hm tD tS B : ℕ) {Qt St : Ty S₀} (des : RAMProgram numRegs)
    (S0 : NSerI w enc regLen St []) (hS0 : NSerIT S0)
    (glueS glueL : List (RAMInstr numRegs)) (hb : ℕ)
    (hlD : des.length = lD) (hlB : body.length = lB)
    (hpre : pc.pre = des ++ glueS)
    (hsuf : pc.suf = glueL ++ natSerSuf S0 (lD + glueS.length + lB + glueL.length))
    (hptr : pc.ptr = regOut) (hlen : pc.len = regLen)
    (htP : tD + glueS.length ≤ pc.tPre) (htS_suf : glueL.length + (2 + 2 * tS) ≤ pc.tSuf)
    (hgS_s : isSimpleAll glueS = true) (hgL_s : isSimpleAll glueL = true)
    (hHmB : Hm + tS ≤ B)
    {snap : RAMSnapshot numRegs} {bs : List Bool}
    (InD : List Bool → Qt.denote → Prop)
    (hDes : DesOK (spec := wireSpec I) w M enc (phaseProg pc body) 0 lD HB tD Qt InD)
    (hDesT : BlockTouched (spec := wireSpec I) w M (phaseProg pc body) 0 lD
      (DesPre w HB tD bs) (fun c => c.data.regs regHp + tD))
    (Pser : St.denote → Prop) (Out : List Bool → St.denote → Prop)
    (htS : ∀ u, Pser u → 5 + S0.time u + 5 ≤ tS)
    (hOut : ∀ u, Pser u → Out (S0.bits u) u)
    (c0 : RAMCfg numRegs)
    (hload : ramLoad w snap bs = some c0) (q : Qt.denote) (hq : InD bs q)
    (hDpre : DesPre w HB tD bs c0)
    (hc0_hp : c0.data.regs regHp + tD ≤ B)
    {Γ : List (Ty S₀)} (ρ : Env Γ) {t : Ty S₀} {β : Type} (m : t.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop) (G : t.denote → Prop)
    (hmid : ∀ cD, DesPost w enc HB tD Qt q c0 cD →
      SafeAll w glueS cD ∧ InstrsTouchedBelow B glueS cD ∧
      FramePre w enc ρ pc.offs hb pc.dst pc.room tB (execs glueS cD) ∧
      (execs glueS cD).data.regs regHp + tB ≤ B ∧
      ∀ v c', FrameDiscipline w enc t hb pc.dst pc.room tB (execs glueS cD) v c' → G v →
        SafeAll w glueL c' ∧ InstrsTouchedBelow B glueL c' ∧
        ∃ u, Pser u ∧ NatSerHaltPre w enc HB Hm tS St u (execs glueL c') ∧
          ∀ c'', Out (haltOut w regOut regLen c'') u →
            c''.data.regs regHp = (execs glueL c').data.regs regHp →
            c''.data.regs regFp = (execs glueL c').data.regs regFp →
            c''.data.regs regSt = (execs glueL c').data.regs regSt →
            (∀ a, a < (execs glueL c').data.regs regHp →
              c''.data.mem a = (execs glueL c').data.mem a) →
            Rel (haltOut w regOut regLen c'', haltSnap w regOut regLen c'') (m v)) :
    DesSerOKVT I w M enc pc (phaseProg pc body) lB tB snap bs t ρ m Rel G B := by
  set P := phaseProg pc body with hPdef
  set oS := lD + glueS.length + lB + glueL.length with hoS
  have h0 : BlockAt P 0 (des ++ (glueS ++ (body ++ (glueL ++
      (natSerSuf S0 oS ++ [.halt pc.ptr pc.len]))))) := by
    rw [hPdef]; simp only [phaseProg, hpre, hsuf, hoS, List.append_assoc]; exact blockAt_whole _
  have h1 := blockAt_cons_right h0 (o' := lD) (by simp [hlD])
  have h2 := blockAt_cons_right h1 (o' := lD + glueS.length) (by simp)
  have h3 := blockAt_cons_right h2 (o' := lD + glueS.length + lB) (by simp [hlB])
  have h4 := blockAt_cons_right h3 (o' := oS) (by simp [hoS])
  have hgS : BlockAt P lD glueS := h1.left
  have hgL : BlockAt P (lD + glueS.length + lB) glueL := h3.left
  have hpl : pc.pre.length = lD + glueS.length := by simp [hpre, hlD]
  have hsl : pc.suf.length = glueL.length + (natSerSuf S0 oS).length := by simp [hsuf, hoS]
  obtain ⟨gD, hD⟩ := hDes bs q hq
  have hG := straight_spec (spec := wireSpec I) w M P glueS lD hgS
  have hD' : BlockSpec (spec := wireSpec I) w M P 0 lD (fun c => c = c0)
      (DesPost w enc HB tD Qt q) tD (fun c => pure (some (gD c))) :=
    block_mono hD (fun c _ h => by subst h; exact hDpre) (fun _ _ _ _ _ h => h) le_rfl
  have hPre := det_seq (o := 0) hD' (by simpa using hG) (by
    rintro c - rfl - hpost; exact (hmid _ hpost).1)
  have hpc0 : c0.pc = 0 := ramLoad_pc hload
  obtain ⟨-, hPpost, -⟩ := det_post hPre hpc0 rfl
  obtain ⟨-, hgS_t, hFP, hhpB, hFD⟩ := hmid _ hPpost
  have hDT_c0 : BlockTouched (spec := wireSpec I) w M P 0 lD (fun c => c = c0) (fun _ => B) :=
    hDesT.mono (fun c _ hc => hc ▸ hDpre) (fun c _ hc => by subst hc; exact hc0_hp)
  have hGT_cD := simple_blockExitsTouched (spec := wireSpec I) (w := w) (M := M) (p := P)
    (o := 0 + lD) (B := fun _ => B) glueS (by simpa only [Nat.zero_add] using hgS) hgS_s
    (Pre := fun d => DesPost w enc HB tD Qt q c0 d)
    (fun d _ hd => (hmid d hd).2.1)
  have hPreT : BlockTouched (spec := wireSpec I) w M P 0 (lD + glueS.length)
      (fun c => c = c0) (fun _ => B) :=
    (blockExitsTouched_seq_of_left hD' hDT_c0 hGT_cD (fun _ _ _ => le_rfl)
      (fun c _ _ hc _ hp => ⟨hc ▸ hp, le_rfl⟩)).toBlockTouched
  set c1 := execs glueS (gD c0) with hc1
  have hL := straight_spec (spec := wireSpec I) w M P glueL _ hgL
  obtain ⟨tSH', hw', gH, hSH_le, hH⟩ :=
    natSerHalt_spec_regOut (spec := wireSpec I) hw M enc P oS HB Hm tS S0 Pser Out htS hOut h4.left
  let FD : t.denote → RAMCfg numRegs → Prop := fun v c' =>
    FrameDiscipline w enc t hb pc.dst pc.room tB c1 v c' ∧ G v
  have hL_spec := block_mono hL (Pre' := fun c => ∃ v, FD v c)
    (fun c _ h => (hFD h.choose c h.choose_spec.1 h.choose_spec.2).1)
    (fun _ _ _ _ _ h => h) le_rfl
  have hSfx := det_seq hL_spec hH (by
    rintro c - ⟨v, hv, hg⟩ - -
    obtain ⟨u, hPu, hu, -⟩ := (hFD v c hv hg).2.2
    exact ⟨u, hPu, hu⟩)
  have hLT : BlockTouched (spec := wireSpec I) w M P (lD + glueS.length + lB) glueL.length
      (fun c => ∃ v, FD v c) (fun _ => B) :=
    simple_blockTouched glueL hgL hgL_s
      (fun c _ h => (hFD h.choose c h.choose_spec.1 h.choose_spec.2).2.1)
  have hHT := (blockExitsTouched_of_det hH (fun _ hpc hc =>
    touchedBelow_of_det hH
      (natSerSuf_touched (spec := wireSpec I) hw M enc P oS HB Hm tS S0 hS0 Pser htS h4.left)
      hpc hc)).mono
    (Pre' := fun d => ∃ u, Pser u ∧ NatSerHaltPre w enc HB Hm tS St u d)
    (B' := fun _ => B) (fun _ _ h => h)
    (fun d _ ⟨_, _, _, _, hHm, _⟩ => by omega)
  have hSfxT : BlockTouched (spec := wireSpec I) w M P (lD + glueS.length + lB)
      (glueL.length + (natSerSuf S0 oS).length) (fun c => ∃ v, FD v c) (fun _ => B) :=
    (blockExitsTouched_seq_of_left hL_spec hLT
      (by simpa only [hoS] using hHT) (fun _ _ _ => le_rfl)
      (fun c d _ ⟨v, hv, hg⟩ _ hd => by
        subst hd
        obtain ⟨u, hPu, hu, -⟩ := (hFD v c hv hg).2.2
        exact ⟨⟨u, hPu, hu⟩, le_rfl⟩)).toBlockTouched
  refine ⟨c0, tD + glueS.length, glueL.length + tSH', hw', fun c => execs glueS (gD c),
    fun c => gH (execs glueL c), hb, fun c => ∃ v, FD v c, hload, htP, by omega, ?_, ?_, hFP, hhpB,
    ?_, ?_, ?_⟩
  · rw [hpl]; exact block_mono hPre (fun c _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl
  · rwa [hpl]
  · rw [hpl, hsl]; exact block_mono hSfx (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl
  · rwa [hpl, hsl]
  · intro tm htm v c' hpc hv hg
    rw [hpl] at hpc
    have hv' : FrameDiscipline w enc t hb pc.dst pc.room tB c1 v c' :=
      frameDiscipline_mono hv htm
    obtain ⟨-, -, u, hPu, hSH, hR⟩ := hFD v c' hv' hg
    obtain ⟨-, -, hHpost⟩ := (det_post hSfx (c := c') hpc ⟨v, hv', hg⟩).2
    obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7⟩, o8⟩ := hHpost u hPu hSH
    have hHmL := hSH.2.2.1
    refine ⟨⟨v, hv', hg⟩, ?_, ?_, ?_, ?_⟩
    · rw [hptr, hlen]; exact o2
    · rw [hlen]; exact o7
    · dsimp only; rw [hptr, hlen]; omega
    · rw [hptr, hlen]; exact hR _ o1 o3 o4 o5 o6

/-- **Value-guarded generic `natSerSufS` phase assembly with `BlockTouched` (`natDesSerOK_haltVST`)**. -/
theorem natDesSerOK_haltVST {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (pc : PhaseCode) (body : RAMProgram numRegs) (lB tB : ℕ)
    (lD extra stk HB Hm tD tS B : ℕ) {Qt St : Ty S₀} (des : RAMProgram numRegs)
    (S0 : NSerS w enc regLen stk St []) (hS0 : NSerST S0)
    (glueS glueL : List (RAMInstr numRegs)) (hb : ℕ)
    (hlD : des.length = lD) (hlB : body.length = lB)
    (hpre : pc.pre = des ++ glueS)
    (hsuf : pc.suf = glueL ++ natSerSufS extra S0 (lD + glueS.length + lB + glueL.length))
    (hptr : pc.ptr = regOut) (hlen : pc.len = regLen)
    (htP : tD + glueS.length ≤ pc.tPre) (htS_suf : glueL.length + (3 + 2 * tS) ≤ pc.tSuf)
    (hgS_s : isSimpleAll glueS = true) (hgL_s : isSimpleAll glueL = true)
    (hHmB : Hm + tS ≤ B)
    {snap : RAMSnapshot numRegs} {bs : List Bool}
    (InD : List Bool → Qt.denote → Prop)
    (hDes : DesOK (spec := wireSpec I) w M enc (phaseProg pc body) 0 lD HB tD Qt InD)
    (hDesT : BlockTouched (spec := wireSpec I) w M (phaseProg pc body) 0 lD
      (DesPre w HB tD bs) (fun c => c.data.regs regHp + tD))
    (Pser : St.denote → Prop) (Out : List Bool → St.denote → Prop)
    (htS : ∀ u, Pser u → extra + stk + (5 + S0.time u + 5) ≤ tS)
    (hOut : ∀ u, Pser u → Out (S0.bits u) u)
    (c0 : RAMCfg numRegs)
    (hload : ramLoad w snap bs = some c0) (q : Qt.denote) (hq : InD bs q)
    (hDpre : DesPre w HB tD bs c0)
    (hc0_hp : c0.data.regs regHp + tD ≤ B)
    {Γ : List (Ty S₀)} (ρ : Env Γ) {t : Ty S₀} {β : Type} (m : t.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop) (G : t.denote → Prop)
    (hmid : ∀ cD, DesPost w enc HB tD Qt q c0 cD →
      SafeAll w glueS cD ∧ InstrsTouchedBelow B glueS cD ∧
      FramePre w enc ρ pc.offs hb pc.dst pc.room tB (execs glueS cD) ∧
      (execs glueS cD).data.regs regHp + tB ≤ B ∧
      ∀ v c', FrameDiscipline w enc t hb pc.dst pc.room tB (execs glueS cD) v c' → G v →
        SafeAll w glueL c' ∧ InstrsTouchedBelow B glueL c' ∧
        ∃ u, Pser u ∧ NatSerHaltPreS w enc extra HB Hm tS St u (execs glueL c') ∧
          ∀ c'', Out (haltOut w regOut regLen c'') u →
            c''.data.regs regHp = (execs glueL c').data.regs regHp →
            c''.data.regs regFp = (execs glueL c').data.regs regFp →
            c''.data.regs regSt = (execs glueL c').data.regs regSt →
            (∀ a, a < (execs glueL c').data.regs regHp →
              c''.data.mem a = (execs glueL c').data.mem a) →
            Rel (haltOut w regOut regLen c'', haltSnap w regOut regLen c'') (m v)) :
    DesSerOKVT I w M enc pc (phaseProg pc body) lB tB snap bs t ρ m Rel G B := by
  set P := phaseProg pc body with hPdef
  set oS := lD + glueS.length + lB + glueL.length with hoS
  have h0 : BlockAt P 0 (des ++ (glueS ++ (body ++ (glueL ++
      (natSerSufS extra S0 oS ++ [.halt pc.ptr pc.len]))))) := by
    rw [hPdef]; simp only [phaseProg, hpre, hsuf, hoS, List.append_assoc]; exact blockAt_whole _
  have h1 := blockAt_cons_right h0 (o' := lD) (by simp [hlD])
  have h2 := blockAt_cons_right h1 (o' := lD + glueS.length) (by simp)
  have h3 := blockAt_cons_right h2 (o' := lD + glueS.length + lB) (by simp [hlB])
  have h4 := blockAt_cons_right h3 (o' := oS) (by simp [hoS])
  have hgS : BlockAt P lD glueS := h1.left
  have hgL : BlockAt P (lD + glueS.length + lB) glueL := h3.left
  have hpl : pc.pre.length = lD + glueS.length := by simp [hpre, hlD]
  have hsl : pc.suf.length = glueL.length + (natSerSufS extra S0 oS).length := by simp [hsuf, hoS]
  obtain ⟨gD, hD⟩ := hDes bs q hq
  have hG := straight_spec (spec := wireSpec I) w M P glueS lD hgS
  have hD' : BlockSpec (spec := wireSpec I) w M P 0 lD (fun c => c = c0)
      (DesPost w enc HB tD Qt q) tD (fun c => pure (some (gD c))) :=
    block_mono hD (fun c _ h => by subst h; exact hDpre) (fun _ _ _ _ _ h => h) le_rfl
  have hPre := det_seq (o := 0) hD' (by simpa using hG) (by
    rintro c - rfl - hpost; exact (hmid _ hpost).1)
  have hpc0 : c0.pc = 0 := ramLoad_pc hload
  obtain ⟨-, hPpost, -⟩ := det_post hPre hpc0 rfl
  obtain ⟨-, hgS_t, hFP, hhpB, hFD⟩ := hmid _ hPpost
  have hDT_c0 : BlockTouched (spec := wireSpec I) w M P 0 lD (fun c => c = c0) (fun _ => B) :=
    hDesT.mono (fun c _ hc => hc ▸ hDpre) (fun c _ hc => by subst hc; exact hc0_hp)
  have hGT_cD := simple_blockExitsTouched (spec := wireSpec I) (w := w) (M := M) (p := P)
    (o := 0 + lD) (B := fun _ => B) glueS (by simpa only [Nat.zero_add] using hgS) hgS_s
    (Pre := fun d => DesPost w enc HB tD Qt q c0 d)
    (fun d _ hd => (hmid d hd).2.1)
  have hPreT : BlockTouched (spec := wireSpec I) w M P 0 (lD + glueS.length)
      (fun c => c = c0) (fun _ => B) :=
    (blockExitsTouched_seq_of_left hD' hDT_c0 hGT_cD (fun _ _ _ => le_rfl)
      (fun c _ _ hc _ hp => ⟨hc ▸ hp, le_rfl⟩)).toBlockTouched
  set c1 := execs glueS (gD c0) with hc1
  have hL := straight_spec (spec := wireSpec I) w M P glueL _ hgL
  obtain ⟨tSH', hw', gH, hSH_le, hH⟩ :=
    natSerHaltS_spec_regOut (spec := wireSpec I) hw M enc P oS extra stk HB Hm tS S0 Pser Out htS
      hOut h4.left
  let FD : t.denote → RAMCfg numRegs → Prop := fun v c' =>
    FrameDiscipline w enc t hb pc.dst pc.room tB c1 v c' ∧ G v
  have hL_spec := block_mono hL (Pre' := fun c => ∃ v, FD v c)
    (fun c _ h => (hFD h.choose c h.choose_spec.1 h.choose_spec.2).1)
    (fun _ _ _ _ _ h => h) le_rfl
  have hSfx := det_seq hL_spec hH (by
    rintro c - ⟨v, hv, hg⟩ - -
    obtain ⟨u, hPu, hu, -⟩ := (hFD v c hv hg).2.2
    exact ⟨u, hPu, hu⟩)
  have hLT : BlockTouched (spec := wireSpec I) w M P (lD + glueS.length + lB) glueL.length
      (fun c => ∃ v, FD v c) (fun _ => B) :=
    simple_blockTouched glueL hgL hgL_s
      (fun c _ h => (hFD h.choose c h.choose_spec.1 h.choose_spec.2).2.1)
  have hHT := (blockExitsTouched_of_det hH (fun _ hpc hc =>
    touchedBelow_of_det hH
      (natSerSufS_touched (spec := wireSpec I) hw M enc P oS extra stk HB Hm tS S0 hS0 Pser htS
        h4.left) hpc hc)).mono
    (Pre' := fun d => ∃ u, Pser u ∧ NatSerHaltPreS w enc extra HB Hm tS St u d)
    (B' := fun _ => B) (fun _ _ h => h)
    (fun d _ ⟨_, _, _, _, hHm, _⟩ => by omega)
  have hSfxT : BlockTouched (spec := wireSpec I) w M P (lD + glueS.length + lB)
      (glueL.length + (natSerSufS extra S0 oS).length) (fun c => ∃ v, FD v c) (fun _ => B) :=
    (blockExitsTouched_seq_of_left hL_spec hLT
      (by simpa only [hoS] using hHT) (fun _ _ _ => le_rfl)
      (fun c d _ ⟨v, hv, hg⟩ _ hd => by
        subst hd
        obtain ⟨u, hPu, hu, -⟩ := (hFD v c hv hg).2.2
        exact ⟨⟨u, hPu, hu⟩, le_rfl⟩)).toBlockTouched
  refine ⟨c0, tD + glueS.length, glueL.length + tSH', hw', fun c => execs glueS (gD c),
    fun c => gH (execs glueL c), hb, fun c => ∃ v, FD v c, hload, htP, by omega, ?_, ?_, hFP, hhpB,
    ?_, ?_, ?_⟩
  · rw [hpl]; exact block_mono hPre (fun c _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl
  · rwa [hpl]
  · rw [hpl, hsl]; exact block_mono hSfx (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl
  · rwa [hpl, hsl]
  · intro tm htm v c' hpc hv hg
    rw [hpl] at hpc
    have hv' : FrameDiscipline w enc t hb pc.dst pc.room tB c1 v c' :=
      frameDiscipline_mono hv htm
    obtain ⟨-, -, u, hPu, hSH, hR⟩ := hFD v c' hv' hg
    obtain ⟨-, -, hHpost⟩ := (det_post hSfx (c := c') hpc ⟨v, hv', hg⟩).2
    obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7⟩, o8⟩ := hHpost u hPu hSH
    have hHmL := hSH.2.2.1
    refine ⟨⟨v, hv', hg⟩, ?_, ?_, ?_, ?_⟩
    · rw [hptr, hlen]; exact o2
    · rw [hlen]; exact o7
    · dsimp only; rw [hptr, hlen]; omega
    · rw [hptr, hlen]; exact hR _ o1 o3 o4 o5 o6

/-! ### 5. All 10 Concrete Phase `DesSerOKT`/`DesSerOKGT` Theorems & `_strong` Exact-Bit Corollaries -/

/-- **1. Init phase `DesSerOKT` (`compInit_dsInit_touched`)** with exact-bit output, decode witness,
and touched ceiling `< B` (`Hmax HB Δ Q + tS ≤ B`). -/
theorem compInit_dsInit_touched {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (M : RAMMacros)
    (FB HB dst room Δ Q xMax lB tB tD tS B : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cIn cAIn : WireCodec Unit) (hcIn : cIn = nativeWire ()) (hcAIn : cAIn = nativeWire ())
    (hW : NatWidthOK w HB Δ Q tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (htD : w + 25 ≤ tD) (htS : 10 ≤ tS) (hB : Hmax HB Δ Q + tS ≤ B) :
    DesSerOKT I w M (aEnc ℓ Pt) (compInitPC ℓ w Pt hw FB HB room xMax lB tD tS dst)
      (phaseProg (compInitPC ℓ w Pt hw FB HB room xMax lB tD tS dst) body) lB tB
      (RAMSnapshot.empty numRegs) (cIn.encode ()) (.prod .unit σ) (.cons () .nil : Env [.unit]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (z : Unit × σ.denote) =>
        (p.1 = BitCodec.encode z.1 ∧ cAIn.decode p.1 = some (z.1, []) ∧
          cAIn.decodeOut p.1 = z.1) ∧
        InvN w (aEnc ℓ Pt) HB Δ Q σ Q p.2 z.2) B := by
  subst hcIn; subst hcAIn
  set pc := compInitPC ℓ w Pt hw FB HB room xMax lB tD tS dst with hpcDef
  set P := phaseProg pc body with hPdef
  set bs := (nativeWire ()).encode () with hbsDef
  set lD := natDesLen (aEnc ℓ Pt) hw (unitLayA (ℓ := ℓ) (Pt := Pt)) trivial with hlD
  obtain ⟨-, hWH⟩ := hW
  obtain ⟨hdst, hHB0, hFB⟩ := hL
  set Hm := Hmax HB Δ Q with hHm
  have hk3 : Δ ≤ (Q + 2) * Δ := Nat.le_mul_of_pos_left _ (by omega)
  have hHm' : Hm = HB + (Q + 2) * Δ := rfl
  have hFm : Fits w Hm := fits_mono hWH (by omega)
  have hHBf : Fits w HB := fits_mono hFm (by omega)
  have hbs0 : bs = [] := rfl
  have hin : InOK w HB bs := by
    refine ⟨by rw [hbs0]; simp only [List.length_nil]; exact fits_mono hWH (by omega), ?_⟩
    change (packBits w ([] : List Bool)).length + 1 ≤ HB
    rw [packBits_length hw]
    have h0' : wordsFor w 0 = 0 := by
      simp [wordsFor, show w ≠ 0 by omega, Nat.div_eq_of_lt (show w - 1 < w by omega)]
    simp only [List.length_nil, h0']; omega
  have hload := ramLoad_eq w HB (RAMSnapshot.empty numRegs) bs hin hHBf
  set c0 := loadCfg w (RAMSnapshot.empty numRegs) bs with hc0
  have h0 : BlockAt P 0 ([.const regHp HB] ++
      (ndesPhaseCode w (aEnc ℓ Pt) hw (unitLayA (ℓ := ℓ) (Pt := Pt)) trivial 1 ++
        (stStoreCode FB ++ (body ++ (pairLoadCode dst ++
          (natSerSuf (unitSerA (ℓ := ℓ) (Pt := Pt) w []) (1 + lD + 5 + lB + 7) ++
            [.halt regOut regLen])))))) := by
    rw [hPdef, hpcDef]; simp only [compInitPC, phaseProg, natInitPC, hlD, List.append_assoc]
    exact blockAt_whole _
  have h0' := blockAt_cons_right h0 (o' := 1) (by simp)
  have h1 := blockAt_cons_right h0' (o' := 1 + lD) (by
    rw [hlD, ndesPhaseCode_len_natDesLen (aEnc ℓ Pt) hw (unitLayA (ℓ := ℓ) (Pt := Pt)) trivial 1])
  have h2 := blockAt_cons_right h1 (o' := 1 + lD + 5) (by simp [stStoreCode])
  have h3 := blockAt_cons_right h2 (o' := 1 + lD + 5 + lB) (by simp [hlB])
  have h4 := blockAt_cons_right h3 (o' := 1 + lD + 5 + lB + 7) (by simp [pairLoadCode])
  have htdU : ndesSlopeTD (unitLayA (ℓ := ℓ) (Pt := Pt)) w bs.length ≤ tD := by
    rw [hbs0]; simp [unitLayA, ndesSlopeTD, laySlope, layConst]; omega
  have hDes : DesOK (spec := wireSpec I) w M (aEnc ℓ Pt) P 1 lD HB tD .unit
      (fun bs' q' => bs' = bs ∧ q' = ()) :=
    ndesPhase_desOK (spec := wireSpec I) (unitLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl hw M P 1 HB tD
      (fun bs' q' => bs' = bs ∧ q' = ())
      (fun _ _ ⟨hb, hq⟩ => ⟨hb ▸ hq ▸ (unitLayA_layEnc ()).symm, hq ▸ unitLayA_layOK (), trivial,
        hb ▸ htdU⟩) h0'.left
  obtain ⟨gD, hD⟩ := hDes bs () ⟨rfl, rfl⟩
  have hP1 := straight_spec (spec := wireSpec I) w M P [.const regHp HB] 0 h0.left
  have hP1' : BlockSpec (spec := wireSpec I) w M P 0 1 (fun c => c = c0)
      (fun c c' => c' = execs [.const regHp HB] c) 1
      (fun c => pure (some (execs [.const regHp HB] c))) :=
    block_mono hP1 (fun _ _ _ => ⟨hHBf, trivial⟩) (fun _ _ _ _ _ h => h) le_rfl
  set cA := execs [RAMInstr.const regHp HB] c0 with hcA
  have hA1 : cA.data.regs regHp = HB := by
    simp [cA, exec, RAMData.set, Function.update]
  have hA2 : cA.data.mem = c0.data.mem := by simp [cA, exec, RAMData.set]
  have hDpre : DesPre w HB tD bs cA := by
    refine ⟨fun i hi => by rw [hA2]; exact writeWords_input_lt _ bs w i hi, hin.2, hHB0,
      by omega, ?_⟩
    rw [hA1]; exact fits_mono hWH (by omega)
  have hP2 := Computational.Proofs.WordRAM.Compile.Phase.desStore_spec w M (aEnc ℓ Pt) P 1 lD FB
    HB tD .unit bs () hD h1.left (fits_mono hFm (by omega))
  have hP0 := det_seq (o := 0) (la := 1) hP1' hP2 (by rintro c - rfl - -; exact hDpre)
  have hlenP : 1 + (lD + 5) = 1 + lD + 5 := by omega
  rw [hlenP] at hP0
  obtain ⟨-, -, -, hPpost, -⟩ := det_post hP0 (c := c0) rfl rfl
  set cD := gD cA with hcD
  set c1 := execs (stStoreCode FB) cD with hc1
  obtain ⟨f1, f2, f3, f4, -, -, f7, -⟩ :=
    desStore_facts w (aEnc ℓ Pt) FB HB tD .unit () cA hPpost (by omega)
  rw [hA1] at f3 f4
  have hframe : FramePre w (aEnc ℓ Pt) (.cons () .nil : Env [.unit]) [1] HB dst room tB c1 := by
    have e1 : c1.data.regs regFp = FB := f1
    have e2 : c1.data.regs regHp = cD.data.regs regHp := f2
    show FrameRepr w (aEnc ℓ Pt) HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp)
        (.cons () .nil : Env [.unit]) [1] ∧ (∀ o ∈ [1], o < dst) ∧ 0 < HB ∧
      c1.data.regs regFp + dst + room ≤ HB ∧ HB ≤ c1.data.regs regHp ∧
      Fits w (c1.data.regs regHp + tB) ∧ EnvFitsW w (aEnc ℓ Pt) (.cons () .nil : Env [.unit])
    rw [e1, e2]
    refine ⟨⟨f7, trivial⟩, ?_, hHB0, by omega, by omega, fits_mono hFm (by omega),
      ⟨Repr_valFitsW w (aEnc ℓ Pt) _ _ _ .unit () _ f7, trivial⟩⟩
    intro o ho; simp at ho; omega
  -- Prefix `BlockTouched`
  have hP1T : BlockTouched (spec := wireSpec I) w M P 0 1 (fun c => c = c0) (fun _ => B) :=
    simple_blockTouched [.const regHp HB] h0.left rfl
      (fun _ _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])
  have hDesBt := ndesPhaseCode_touched (spec := wireSpec I) (M := M) hw
    (unitLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl 1 HB tD bs () (unitLayA_layEnc ()).symm
    (unitLayA_layOK ()) trivial htdU h0'.left
  have hDesT := (blockExitsTouched_of_det hD
    (fun _ hpc hc => touchedBelow_of_det hD hDesBt hpc hc)).mono
    (Pre' := fun d => d = cA) (B' := fun _ => B)
    (fun d _ hd => hd ▸ hDpre) (fun d _ hd => by subst hd; rw [hA1]; omega)
  have hStT := simple_blockExitsTouched (spec := wireSpec I) (w := w) (M := M) (p := P)
    (o := 1 + lD) (B := fun _ => B) (stStoreCode FB) h1.left rfl
    (Pre := fun _ => True) (fun d _ _ => stStoreCode_instrsTouchedBelow FB B d (by omega))
  have hP01T := (blockExitsTouched_seq_of_left hP1' hP1T hDesT (fun _ _ _ => le_rfl)
    (fun _ _ _ hc _ hd => ⟨by rw [hd, hc], le_rfl⟩)).toBlockTouched
  have hD_cA : BlockSpec (spec := wireSpec I) w M P 1 lD (fun d => d = cA)
      (DesPost w (aEnc ℓ Pt) HB tD .unit ()) tD (fun d => pure (some (gD d))) :=
    block_mono hD (fun d _ hd => hd ▸ hDpre) (fun _ _ _ _ _ h => h) le_rfl
  have hP01_spec := det_seq (o := 0) (la := 1) hP1' hD_cA
    (by rintro c - rfl - h; exact h.trans hcA.symm)
  have hPreT : BlockTouched (spec := wireSpec I) w M P 0 (1 + lD + 5) (fun c => c = c0)
      (fun _ => B) := by
    have hSeq := (blockExitsTouched_seq_of_left hP01_spec hP01T hStT (fun _ _ _ => le_rfl)
      (fun _ _ _ _ _ _ => ⟨trivial, le_rfl⟩)).toBlockTouched
    simpa [stStoreCode, Nat.add_assoc] using hSeq
  -- Suffix `BlockSpec` & `BlockTouched`
  have hL1 := straight_spec (spec := wireSpec I) w M P (pairLoadCode dst) (1 + lD + 5 + lB) h3.left
  have hlen7 : (pairLoadCode dst).length = 7 := rfl
  rw [hlen7] at hL1
  obtain ⟨tSH', hw', gH, hSH_le, hH⟩ :=
    natSerHalt_spec_regOut (spec := wireSpec I) hw M (aEnc ℓ Pt) P (1 + lD + 5 + lB + 7) HB Hm tS
      (unitSerA (ℓ := ℓ) (Pt := Pt) w []) (fun _ => True)
      (fun bs' a => bs' = (unitSerA (ℓ := ℓ) (Pt := Pt) w []).bits a)
      (fun _ _ => by rw [unitSerA_time]; omega) (fun _ _ => rfl) h4.left
  let FD : (Ty.prod .unit σ).denote → RAMCfg numRegs → Prop := fun v c' =>
    FrameDiscipline w (aEnc ℓ Pt) (.prod .unit σ) HB dst room tB c1 v c'
  have hFD : ∀ v c', FD v c' →
      c'.data.regs regHp ≤ HB + Δ ∧
      SafeAll w (pairLoadCode dst) c' ∧
      InstrsTouchedBelow B (pairLoadCode dst) c' ∧
      NatSerHaltPre w (aEnc ℓ Pt) HB Hm tS .unit v.1 (execs (pairLoadCode dst) c') ∧
      Repr w (aEnc ℓ Pt) HB (c'.data.regs regHp) c'.data.mem σ v.2
        ((execs (pairLoadCode dst) c').data.regs regSt) ∧ HB ≤ c'.data.regs regHp := by
    rintro v c' ⟨d1, d2, d3, d4, -⟩
    have hpc1' : c1.data.regs regFp = FB := f1
    have hhc1 : c1.data.regs regHp = cD.data.regs regHp := f2
    simp only [hpc1', hhc1] at d1 d2 d3 d4
    obtain ⟨-, xp1, x2, x3, x4⟩ := d4
    obtain ⟨e1, e2, e3, -, e5⟩ := pairLoadCode_exec dst c'
    refine ⟨by omega, ?_,
      pairLoadCode_instrsTouchedBelow dst B c' (by rw [d1]; omega) (by rw [d1]; omega),
      ⟨by rw [e1, e3, e5, d1]; exact x3, by rw [e3]; omega, by rw [e3]; omega, hWH⟩,
      by rw [e2, d1]; exact x4, by omega⟩
    refine pairLoadCode_safe w dst c' (fits_mono hFm (by omega)) ?_ ?_
    · rw [d1]; exact fits_mono hFm (by omega)
    · rw [d1]; exact fits_mono hFm (by omega)
  have hL_spec := block_mono hL1 (Pre' := fun c => ∃ v, FD v c)
    (fun c _ h => (hFD h.choose c h.choose_spec).2.1) (fun _ _ _ _ _ h => h) le_rfl
  have hSfx := det_seq hL_spec hH (by
    rintro c - ⟨v, hv⟩ - -
    exact ⟨v.1, trivial, (hFD v c hv).2.2.2.1⟩)
  have hLT : BlockTouched (spec := wireSpec I) w M P (1 + lD + 5 + lB) 7
      (fun c => ∃ v, FD v c) (fun _ => B) := by
    simpa only [hlen7] using
      simple_blockTouched (pairLoadCode dst) h3.left rfl
        (fun c _ h => (hFD h.choose c h.choose_spec).2.2.1)
  have hHT := (blockExitsTouched_of_det hH (fun _ hpc hc =>
    touchedBelow_of_det hH
      (natSerSuf_touched (spec := wireSpec I) hw M (aEnc ℓ Pt) P (1 + lD + 5 + lB + 7) HB Hm tS
        (unitSerA (ℓ := ℓ) (Pt := Pt) w []) (unitSerA_t w []) (fun _ => True)
        (fun _ _ => by rw [unitSerA_time]; omega) h4.left) hpc hc)).mono
    (Pre' := fun d => ∃ u, True ∧ NatSerHaltPre w (aEnc ℓ Pt) HB Hm tS .unit u d)
    (B' := fun _ => B) (fun _ _ h => h)
    (fun d _ ⟨_, _, _, _, hHmD, _⟩ => by omega)
  have hSfxT : BlockTouched (spec := wireSpec I) w M P (1 + lD + 5 + lB)
      (7 + (natSerSuf (unitSerA (ℓ := ℓ) (Pt := Pt) w []) (1 + lD + 5 + lB + 7)).length)
      (fun c => ∃ v, FD v c) (fun _ => B) :=
    (blockExitsTouched_seq_of_left hL_spec hLT hHT (fun _ _ _ => le_rfl)
      (fun c d _ ⟨v, hv⟩ _ hd => by
        subst hd; exact ⟨⟨v.1, trivial, (hFD v c hv).2.2.2.1⟩, le_rfl⟩)).toBlockTouched
  have hpl : pc.pre.length = 1 + lD + 5 := by
    have := ndesPhaseCode_len_natDesLen (@Computational.Proofs.WordRAM.Compile.MacroWord.Ser.sEnc
      (atomicSig ℓ Pt) _) hw (unitLayA (ℓ := ℓ) (Pt := Pt)) trivial 1
    simp [hpcDef, compInitPC, natInitPC, hlD, stStoreCode]; omega
  have hsl : pc.suf.length =
      7 + (natSerSuf (unitSerA (ℓ := ℓ) (Pt := Pt) w []) (1 + lD + 5 + lB + 7)).length := by
    simp [hpcDef, compInitPC, natInitPC, hlD, pairLoadCode]; omega
  refine ⟨c0, 1 + (tD + 5), 7 + tSH', hw',
    fun c => execs (stStoreCode FB) (gD (execs [.const regHp HB] c)),
    fun c => gH (execs (pairLoadCode dst) c), HB, fun c => ∃ v, FD v c, hload, le_rfl,
    by simp [hpcDef, compInitPC, natInitPC]; omega, ?_, ?_, hframe, ?_, ?_, ?_, ?_⟩
  · rw [hpl]; exact block_mono hP0 (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) (by omega)
  · rwa [hpl]
  · change c1.data.regs regHp + tB ≤ B; rw [f2]; omega
  · rw [hpl, hsl]; exact block_mono hSfx (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl
  · rwa [hpl, hsl]
  · intro tm htm v c' hpc hv _
    rw [hpl] at hpc
    have hv' : FD v c' := frameDiscipline_mono hv htm
    obtain ⟨hbound, -, -, hSH, hSt, hHB'⟩ := hFD v c' hv'
    obtain ⟨-, -, hHpost⟩ := (det_post hSfx (c := c') hpc ⟨v, hv'⟩).2
    obtain ⟨⟨o1, o2, o3, -, o5, o6, o7⟩, o8⟩ := hHpost v.1 trivial hSH
    obtain ⟨-, -, e3, -, e5⟩ := pairLoadCode_exec dst c'
    refine ⟨⟨v, hv'⟩, o2, o7, ?_, ?_, ?_⟩
    · dsimp only [pc, compInitPC, natInitPC]; rw [e3] at o8; omega
    · dsimp only [pc, compInitPC, natInitPC]
      rw [o1, unitSerA_bits]
      cases v.1
      exact ⟨rfl, rfl, rfl⟩
    · dsimp only [pc, compInitPC, natInitPC]
      simp only [InvN, haltSnap, Nat.sub_self, zero_add, one_mul]
      rw [o3, e3, o5]
      refine ⟨hHB', hbound, ?_⟩
      exact Repr_stable w (aEnc ℓ Pt) (fun a _ ha => by rw [o6 a (by rw [e3]; exact ha), e5])
        σ v.2 _ hSt

/-- **2. Master `compHandlePC` `DesSerOKVT` (`compHandle_desSerOKVT`)** at ceiling `B`
(`Hmax HB Δ Q + tS ≤ B`). -/
theorem compHandle_desSerOKVT {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw4 : 4 ≤ w) (M : RAMMacros)
    (FB HB dst room Δ Q xMax lB tB tD tS B : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (t : (BhG S ℓ).Domain)
    (RelO : List Bool → (e2eTargetGameCodecSat S ℓ Pt w).R.denote → Prop)
    (Pser : (e2eTargetGameCodecSat S ℓ Pt w).R.denote → Prop)
    (G : (Ty.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ).denote → Prop)
    (hPG : ∀ v, G v → Pser v.1)
    (hW : NatWidthOK w HB Δ Q tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (htS : ∀ r, Pser r →
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
        ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r) + 5) ≤ tS)
    (hOut : ∀ v, G v →
      RelO ((bhRespPairSer S ℓ w Pt []).bits ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, v.1)) v.1)
    (k k' : ℕ) (hk : k' < k) (hkQ : k ≤ Q) (snap : RAMSnapshot numRegs) (s : σ.denote)
    (hinv : InvN w (aEnc ℓ Pt) HB Δ Q σ k snap s)
    (hin : InOK w HB ((bhGame S ℓ).encQ t))
    (htD : bhQueryTD w ((bhGame S ℓ).encQ t).length ≤ tD)
    (hB : Hmax HB Δ Q + tS ≤ B) :
    DesSerOKVT I w M (aEnc ℓ Pt)
      (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst)
      (phaseProg (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body) lB tB
      snap ((bhGame S ℓ).encQ t) (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ)
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil) :
        Env [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]) id
      (fun (p : List Bool × RAMSnapshot numRegs)
          (v : (e2eTargetGameCodecSat S ℓ Pt w).R.denote × σ.denote) =>
        RelO p.1 v.1 ∧ InvN w (aEnc ℓ Pt) HB Δ Q σ k' p.2 v.2) G B := by
  have hw0 : 0 < w := by omega
  set pc := compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst with hpcDef
  set P := phaseProg pc body with hPdef
  set bs := (bhGame S ℓ).encQ t with hbsDef
  obtain ⟨-, hWH⟩ := hW
  obtain ⟨hdst, hHB0, hFB⟩ := hL
  obtain ⟨hinv1, hinv2, hinv3⟩ := hinv
  set Hm := Hmax HB Δ Q with hHm
  have hk1 : (Q - k + 1) * Δ + Δ ≤ (Q - k' + 1) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hk2 : (Q - k' + 1) * Δ ≤ (Q + 2) * Δ := Nat.mul_le_mul_right _ (by omega)
  have hHm' : Hm = HB + (Q + 2) * Δ := rfl
  have hFm : Fits w Hm := fits_mono hWH (by omega)
  have hload := ramLoad_eq w HB snap bs hin (fits_mono hFm (by omega))
  have hhp0 : (loadCfg w snap bs).data.regs regHp = snap.data.regs regHp := rfl
  have hst0 : (loadCfg w snap bs).data.regs regSt = snap.data.regs regSt := rfl
  have hDpre : DesPre w HB tD bs (loadCfg w snap bs) := by
    refine ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, by omega, ?_⟩
    rw [hhp0]; exact fits_mono hWH (by omega)
  have h0 : BlockAt P 0 (bhQueryDesCode S ℓ w Pt hw4 0 ++
      (stStoreCode FB ++ (body ++ (pairQLoadCode dst 1 ++
        (natSerSufS 2 (bhRespPairSer S ℓ w Pt []) (bhQueryDesLen + 5 + lB + 14) ++
          [.halt regOut regLen]))))) := by
    rw [hPdef, hpcDef]; simp only [phaseProg, compHandlePC, List.append_assoc]
    exact blockAt_whole _
  let InSingle : List Bool → (e2eTargetGameCodecSat S ℓ Pt w).Q.denote → Prop :=
    fun bs' q' => bs' = bs ∧ q' = (e2eTargetGameCodecSat S ℓ Pt w).qenc t
  have hDes := bhQueryDes_desOK (S := S) (ℓ := ℓ) (Pt := Pt) hw4 (spec := wireSpec I) M P 0 HB tD
    InSingle (fun _ _ ⟨hb, hq⟩ => ⟨t, hb, hq, hb ▸ hin.1, hb ▸ htD⟩) h0.left
  have hDesT := bhQueryDesCode_touched hw4 (spec := wireSpec I) (M := M) (p := P) 0 HB tD bs t
    rfl hin.1 htD h0.left
  let PairT := Ty.prod (e2eTargetGameCodecSat S ℓ Pt w).Q (e2eTargetGameCodecSat S ℓ Pt w).R
  let PserP : PairT.denote → Prop :=
    fun qr => qr.1 = (e2eTargetGameCodecSat S ℓ Pt w).qenc t ∧ Pser qr.2
  refine natDesSerOK_haltVST hw0 M (aEnc ℓ Pt) pc body lB tB bhQueryDesLen 2 3 HB Hm tD tS B
    (bhQueryDesCode S ℓ w Pt hw4 0) (bhRespPairSer S ℓ w Pt []) (bhRespPairSer_t S ℓ w Pt [])
    (stStoreCode FB) (pairQLoadCode dst 1) HB (bhQueryDesCode_length S ℓ w Pt hw4 0) hlB
    rfl rfl rfl rfl (by simp [hpcDef, compHandlePC, stStoreCode])
    (by simp [hpcDef, compHandlePC, pairQLoadCode]) rfl rfl hB _ hDes hDesT PserP
    (fun bs' qr => bs' = (bhRespPairSer S ℓ w Pt []).bits qr)
    (fun ⟨q, r⟩ ⟨hq, hr⟩ => by dsimp only at hq; subst hq; exact htS r hr)
    (fun _ _ => rfl) _ hload _ ⟨rfl, rfl⟩ hDpre (by rw [hhp0]; omega) _
    (t := .prod (e2eTargetGameCodecSat S ℓ Pt w).R σ) id _ G ?_
  intro cD hD
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ :=
    desStore_facts w (aEnc ℓ Pt) FB HB tD (e2eTargetGameCodecSat S ℓ Pt w).Q
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) (loadCfg w snap bs) hD (by omega)
  rw [hhp0] at f3 f4 f8
  rw [hst0] at f5 f6
  set c1 := execs (stStoreCode FB) cD with hc1
  have hagree : AgreeOn HB (snap.data.regs regHp) snap.data.mem c1.data.mem := by
    intro a ha1 ha2
    rw [f8 a (by omega) (by omega) (by omega)]
    exact writeWords_input_ge _ bs w a (by have := hin.2; omega)
  have hs : Repr w (aEnc ℓ Pt) HB (cD.data.regs regHp) c1.data.mem σ s (c1.data.mem FB) := by
    rw [f6]; exact Repr_transfer w (aEnc ℓ Pt) hagree (by omega) σ s _ hinv3
  have e1 : c1.data.regs regFp = FB := f1
  have e2 : c1.data.regs regHp = cD.data.regs regHp := f2
  refine ⟨stStoreCode_safe w FB cD (fits_mono hFm (by omega)),
    stStoreCode_instrsTouchedBelow FB B cD (by omega), ?_, by rw [e2]; omega, ?_⟩
  · show FrameRepr w (aEnc ℓ Pt) HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp)
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) [0, 1] ∧
      (∀ o ∈ [0, 1], o < dst) ∧ 0 < HB ∧
      c1.data.regs regFp + dst + room ≤ HB ∧ HB ≤ c1.data.regs regHp ∧
      Fits w (c1.data.regs regHp + tB) ∧
      EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))
    rw [e1, e2]
    refine ⟨⟨hs, f7, trivial⟩, ?_, hHB0, by omega, by omega, fits_mono hFm (by omega),
      ⟨Repr_valFitsW w (aEnc ℓ Pt) _ _ _ σ s _ hs,
       Repr_valFitsW w (aEnc ℓ Pt) _ _ _ _ _ _ f7, trivial⟩⟩
    intro o ho; simp at ho; omega
  · intro v c' hv hG
    obtain ⟨d1, d2, d3, d4, d5⟩ := hv
    simp only [e1, e2, hpcDef, compHandlePC] at d1 d2 d3 d4 d5
    obtain ⟨xp0, xp1, xp2, xrR, xsR⟩ := d4
    obtain ⟨g1, g2, g3, -, g5⟩ := pairQLoadCode_exec dst 1 c'
    rw [d1] at g2 g5
    set cL := execs (pairQLoadCode dst 1) c' with hcL
    obtain ⟨u0, u1, u2⟩ := upd2_apply c'.data.mem (c'.data.mem (FB + 1))
      (c'.data.mem (c'.data.mem (FB + dst))) (c'.data.regs regHp)
    have hagBody : AgreeOn HB (cD.data.regs regHp) c1.data.mem c'.data.mem :=
      fun a _ ha2 => d5 a ha2 (Or.inr (by omega))
    have hFB1 : c'.data.mem (FB + 1) = c1.data.mem (FB + 1) :=
      d5 (FB + 1) (by omega) (Or.inl (by omega))
    have hqR' : Repr w (aEnc ℓ Pt) HB (c'.data.regs regHp) c'.data.mem
        (e2eTargetGameCodecSat S ℓ Pt w).Q ((e2eTargetGameCodecSat S ℓ Pt w).qenc t)
        (c'.data.mem (FB + 1)) := by
      rw [hFB1]; exact Repr_transfer w (aEnc ℓ Pt) hagBody d2 _ _ _ f7
    have hagL : AgreeOn HB (c'.data.regs regHp) c'.data.mem cL.data.mem :=
      fun a _ ha => by rw [g5]; exact u2 a ha
    have hmL0 : cL.data.mem (c'.data.regs regHp) = c'.data.mem (FB + 1) := by rw [g5]; exact u0
    have hmL1 : cL.data.mem (c'.data.regs regHp + 1) = c'.data.mem (c'.data.mem (FB + dst)) := by
      rw [g5]; exact u1
    have htS_pos := htS v.1 (hPG v hG)
    refine ⟨pairQLoadCode_safe w dst 1 c'
      (by rw [d1]; exact fits_mono hFm (by omega))
      (by rw [d1]; exact fits_mono hFm (by omega))
      (fits_mono hFm (by omega)) (fits_mono hFm (by omega))
      (by rw [d1]; exact fits_mono hFm (by omega)) (fits_mono hWH (by omega)),
      pairQLoadCode_instrsTouchedBelow dst 1 B c' (by rw [d1]; omega) (by rw [d1]; omega)
        (by rw [d1]; omega) (by omega),
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, v.1), ⟨rfl, hPG v hG⟩,
      ⟨?_, by rw [g3]; omega, by rw [g3]; omega, hWH⟩, ?_⟩
    · rw [g1, g3]
      refine ⟨by omega, by omega, le_rfl, ?_, ?_⟩
      · rw [hmL0]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ hqR'
      · rw [hmL1]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ xrR
    · intro c'' o1 o3 _ o5 o6
      refine ⟨by rw [o1]; exact hOut v hG, ?_⟩
      simp only [InvN, haltSnap]
      rw [o3, g3, o5, g2]
      refine ⟨by omega, by omega, ?_⟩
      exact Repr_stable w (aEnc ℓ Pt)
        (fun a _ ha => by rw [o6 a (by rw [g3]; exact ha)]; exact hagL a (by omega) ha)
        σ v.2 _ xsR

/-- **1-stage `dsStep` `DesSerOKGT` (`compHandle_dsStep_touched`)** with strong exact-bit output. -/
theorem compHandle_dsStep_touched {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw4 : 4 ≤ w) (M : RAMMacros) (A : AnsPred I)
    (FB HB dst room Δ qFuel xMax lB tB tD tS B : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ))
    {n : ℕ} (hn : n < qFuel) {snap : RAMSnapshot numRegs} {s : σ.denote} {t : (BhG S ℓ).Domain}
    (hResp : ∀ v ∈ gsupp I A (wireEval cm
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
        ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, v.1) + 5) ≤ tS)
    (hW : NatWidthOK w HB Δ qFuel tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (hinv : InvN w (aEnc ℓ Pt) HB Δ qFuel σ (n + 1) snap s)
    (hin : InOK w HB ((bhGame S ℓ).encQ t))
    (htD : bhQueryTD w ((bhGame S ℓ).encQ t).length ≤ tD)
    (hB : Hmax HB Δ qFuel + tS ≤ B) :
    DesSerOKGT I w M (aEnc ℓ Pt) A
      (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst)
      (phaseProg (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body) lB tB
      snap ((bhGame S ℓ).encQ t) cm
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil) :
        Env [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]) id
      (fun (p : List Bool × RAMSnapshot numRegs)
          (v : (e2eTargetGameCodecSat S ℓ Pt w).R.denote × σ.denote) =>
        (p.1 = @BitCodec.encode ((BhG S ℓ).Range t) (_root_.MainSecurity.OracleRangeCodec.codec t)
            ((e2eTargetGameCodecSat S ℓ Pt w).rdec t v.1) ∧
          p.1 ≠ [] ∧
          (bhGame S ℓ).decR t p.1 = (e2eTargetGameCodecSat S ℓ Pt w).rdec t v.1) ∧
        InvN w (aEnc ℓ Pt) HB Δ qFuel σ n p.2 v.2) B :=
  compHandle_desSerOKVT (I := I) hw4 M FB HB dst room Δ qFuel xMax lB tB tD tS B body hlB t
    (fun bs' r =>
      bs' = @BitCodec.encode ((BhG S ℓ).Range t) (_root_.MainSecurity.OracleRangeCodec.codec t)
        ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r) ∧
      bs' ≠ [] ∧
      (bhGame S ℓ).decR t bs' = (e2eTargetGameCodecSat S ℓ Pt w).rdec t r)
    (fun r => 2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r) + 5) ≤ tS)
    (fun v => v ∈ gsupp I A (wireEval cm
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))))
    hResp hW hL hΔ (fun _ hr => hr)
    (fun v _ => ⟨bhRespPairSer_bits S ℓ w Pt [] t v.1,
      bhRespPairSer_bits_ne_nil S ℓ w Pt [] t v.1,
      bhGame_decR_bhRespPairSer S ℓ w Pt [] t v.1⟩)
    (n + 1) n (Nat.lt_succ_self n) (by omega) snap s hinv hin htD hB

/-- **2-stage `dsPost` `DesSerOKGT` (`compHandle_dsPost_touched`)** with strong exact-bit output. -/
theorem compHandle_dsPost_touched {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw4 : 4 ≤ w) (M : RAMMacros) (A : AnsPred I)
    (FB HB dst room Δ q₁ q₂ xMax lB tB tD tS B : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ))
    {n : ℕ} (hn : n < q₂) {snap : RAMSnapshot numRegs} {s : σ.denote} {t : (BhG S ℓ).Domain}
    (hResp : ∀ v ∈ gsupp I A (wireEval cm
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
        ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, v.1) + 5) ≤ tS)
    (hW : NatWidthOK w HB Δ (q₁ + q₂ + 1) tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (hinv : Inv2N w (aEnc ℓ Pt) HB Δ q₁ q₂ σ (n + 1) snap s)
    (hin : InOK w HB ((bhGame S ℓ).encQ t))
    (htD : bhQueryTD w ((bhGame S ℓ).encQ t).length ≤ tD)
    (hB : Hmax HB Δ (q₁ + q₂ + 1) + tS ≤ B) :
    DesSerOKGT I w M (aEnc ℓ Pt) A
      (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst)
      (phaseProg (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body) lB tB
      snap ((bhGame S ℓ).encQ t) cm
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil) :
        Env [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q])
      (fun p => ((e2eTargetGameCodecSat S ℓ Pt w).rdec t p.1, p.2))
      (fun (p : List Bool × RAMSnapshot numRegs) (q : (BhG S ℓ).Range t × σ.denote) =>
        (p.1 = @BitCodec.encode ((BhG S ℓ).Range t) (_root_.MainSecurity.OracleRangeCodec.codec t) q.1 ∧
          p.1 ≠ [] ∧
          (bhGame S ℓ).decR t p.1 = q.1) ∧
        Inv2N w (aEnc ℓ Pt) HB Δ q₁ q₂ σ n p.2 q.2) B := by
  have hVT := compHandle_desSerOKVT (I := I) hw4 M FB HB dst room Δ (q₁ + q₂ + 1) xMax lB tB tD tS
    B body hlB t
    (fun bs' r =>
      bs' = @BitCodec.encode ((BhG S ℓ).Range t) (_root_.MainSecurity.OracleRangeCodec.codec t)
        ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r) ∧
      bs' ≠ [] ∧
      (bhGame S ℓ).decR t bs' = (e2eTargetGameCodecSat S ℓ Pt w).rdec t r)
    (fun r => 2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r) + 5) ≤ tS)
    (fun v => v ∈ gsupp I A (wireEval cm
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))))
    hResp hW hL hΔ (fun _ hr => hr)
    (fun v _ => ⟨bhRespPairSer_bits S ℓ w Pt [] t v.1,
      bhRespPairSer_bits_ne_nil S ℓ w Pt [] t v.1,
      bhGame_decR_bhRespPairSer S ℓ w Pt [] t v.1⟩)
    (n + 1) n (Nat.lt_succ_self n) (by omega) snap s hinv hin htD hB
  obtain ⟨c0, tP, tS', hw', gP, gS, hb, PreS, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := hVT
  exact ⟨c0, tP, tS', hw', gP, gS, hb, PreS, i1, i2, i3, i4, i5, i6, i7, i8, i9,
    fun tm htm v c' hpc hD hG => i10 tm htm v c' hpc hD hG⟩

/-- **3. 1-stage `dsFin` `DesSerOKGT` (`compFinish_dsFin_touched`)** with exact-bit output + decode. -/
theorem compFinish_dsFin_touched {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (M : RAMMacros) (A : AnsPred I)
    (FB HB dst room Δ qFuel xMax lB tB tD tS B : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, .bool] .bool)
    (cAOut cOut : WireCodec Bool)
    (hcAOut : cAOut = nativeWire false) (hcOut : cOut = nativeWire false)
    {s : σ.denote} {b : Bool} {n : ℕ} (hn : n ≤ qFuel) {snap : RAMSnapshot numRegs}
    (hW : NatWidthOK w HB Δ qFuel tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (htD : w + 50 ≤ tD) (htS : 23 ≤ tS)
    (hinv : InvN w (aEnc ℓ Pt) HB Δ qFuel σ n snap s)
    (hin : InOK w HB (cAOut.encode b))
    (hB : Hmax HB Δ qFuel + tS ≤ B) :
    DesSerOKGT I w M (aEnc ℓ Pt) A
      (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst)
      (phaseProg (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst) body) lB tB
      snap (cAOut.encode b) cm (.cons s (.cons b .nil) : Env [σ, .bool]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Bool) =>
        p.1 = BitCodec.encode o ∧ p.1 ≠ [] ∧ cOut.decode p.1 = some (o, []) ∧
          cOut.decodeOut p.1 = o) B := by
  subst hcAOut; subst hcOut
  set pc := compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst with hpcDef
  set P := phaseProg pc body with hPdef
  set bs := (nativeWire false).encode b with hbsDef
  set lD := natDesLen (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial with hlD
  obtain ⟨-, hWH⟩ := hW
  obtain ⟨hdst, hHB0, hFB⟩ := hL
  obtain ⟨hinv1, hinv2, hinv3⟩ := hinv
  set Hm := Hmax HB Δ qFuel with hHm
  have hk3 : (qFuel - n + 1) * Δ + Δ ≤ (qFuel + 2) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hHm' : Hm = HB + (qFuel + 2) * Δ := rfl
  have hFm : Fits w Hm := fits_mono hWH (by omega)
  have hload := ramLoad_eq w HB snap bs hin (fits_mono hFm (by omega))
  have hhp0 : (loadCfg w snap bs).data.regs regHp = snap.data.regs regHp := rfl
  have hst0 : (loadCfg w snap bs).data.regs regSt = snap.data.regs regSt := rfl
  have hDpre : DesPre w HB tD bs (loadCfg w snap bs) := by
    refine ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, by omega, ?_⟩
    rw [hhp0]; exact fits_mono hWH (by omega)
  have h0 : BlockAt P 0 (ndesPhaseCode w (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial 0 ++
      (stStoreCode FB ++ (body ++ (finLoadCode dst ++
        (natSerSuf (boolSerA (ℓ := ℓ) (Pt := Pt) w []) (lD + 5 + lB + 3) ++
          [.halt regOut regLen]))))) := by
    rw [hPdef, hpcDef]; simp only [compFinishPC, phaseProg, natFinishPC, hlD, List.append_assoc]
    exact blockAt_whole _
  have hbs1 : bs.length = 1 := by rw [hbsDef]; cases b <;> rfl
  have htdB : ndesSlopeTD (boolLayA (ℓ := ℓ) (Pt := Pt)) w bs.length ≤ tD := by
    rw [hbs1]; simp [boolLayA, ndesSlopeTD, laySlope, layConst]; omega
  have hDes : DesOK (spec := wireSpec I) w M (aEnc ℓ Pt) P 0 lD HB tD .bool
      (fun bs' q' => bs' = bs ∧ q' = b) :=
    ndesPhase_desOK (spec := wireSpec I) (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl hw M P 0 HB tD
      (fun bs' q' => bs' = bs ∧ q' = b)
      (fun _ _ ⟨hb, hq⟩ => ⟨hb ▸ hq ▸ (boolLayA_layEnc b).symm, hq ▸ boolLayA_layOK b, trivial,
        hb ▸ htdB⟩) h0.left
  have hDesT := ndesPhaseCode_touched (spec := wireSpec I) (M := M) hw
    (boolLayA (ℓ := ℓ) (Pt := Pt))
    trivial rfl 0 HB tD bs b (boolLayA_layEnc b).symm (boolLayA_layOK b) trivial htdB h0.left
  refine natDesSerOK_haltVT hw M (aEnc ℓ Pt) pc body lB tB lD HB Hm tD tS B
    (ndesPhaseCode w (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial 0)
    (boolSerA (ℓ := ℓ) (Pt := Pt) w []) (boolSerA_t w []) (stStoreCode FB) (finLoadCode dst) HB
    (by rw [hlD]; exact ndesPhaseCode_len_natDesLen (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial 0) hlB rfl rfl rfl rfl
    (by simp [hpcDef, compFinishPC, natFinishPC, stStoreCode])
    (by simp [hpcDef, compFinishPC, natFinishPC, finLoadCode]) rfl rfl hB _ hDes hDesT
    (fun _ => True) (fun bs' o => bs' = (boolSerA (ℓ := ℓ) (Pt := Pt) w []).bits o)
    (fun o _ => by rw [boolSerA_time]; omega) (fun _ _ => rfl) _ hload b ⟨rfl, rfl⟩ hDpre
    (by rw [hhp0]; omega) _ (t := .bool) id _ _ ?_
  intro cD hD
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ :=
    desStore_facts w (aEnc ℓ Pt) FB HB tD .bool b (loadCfg w snap bs) hD (by omega)
  rw [hhp0] at f3 f4 f8
  rw [hst0] at f5 f6
  set c1 := execs (stStoreCode FB) cD with hc1
  have hagree : AgreeOn HB (snap.data.regs regHp) snap.data.mem c1.data.mem := by
    intro a ha1 ha2
    rw [f8 a (by omega) (by omega) (by omega)]
    exact writeWords_input_ge _ bs w a (by have := hin.2; omega)
  have hs : Repr w (aEnc ℓ Pt) HB (cD.data.regs regHp) c1.data.mem σ s (c1.data.mem FB) := by
    rw [f6]; exact Repr_transfer w (aEnc ℓ Pt) hagree (by omega) σ s _ hinv3
  have e1 : c1.data.regs regFp = FB := f1
  have e2 : c1.data.regs regHp = cD.data.regs regHp := f2
  refine ⟨stStoreCode_safe w FB cD (fits_mono hFm (by omega)),
    stStoreCode_instrsTouchedBelow FB B cD (by omega), ?_, by rw [e2]; omega, ?_⟩
  · show FrameRepr w (aEnc ℓ Pt) HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp)
        (.cons s (.cons b .nil) : Env [σ, .bool]) [0, 1] ∧ (∀ o ∈ [0, 1], o < dst) ∧ 0 < HB ∧
      c1.data.regs regFp + dst + room ≤ HB ∧ HB ≤ c1.data.regs regHp ∧
      Fits w (c1.data.regs regHp + tB) ∧
      EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons b .nil) : Env [σ, .bool])
    rw [e1, e2]
    refine ⟨⟨hs, f7, trivial⟩, ?_, hHB0, by omega, by omega, fits_mono hFm (by omega),
      ⟨Repr_valFitsW w (aEnc ℓ Pt) _ _ _ σ s _ hs,
       Repr_valFitsW w (aEnc ℓ Pt) _ _ _ .bool b _ f7, trivial⟩⟩
    intro o ho; simp at ho; omega
  · intro v c' hv _
    obtain ⟨d1, d2, d3, d4, -⟩ := hv
    simp only [e1, e2, hpcDef, compFinishPC, natFinishPC] at d1 d2 d3 d4
    obtain ⟨g1, -, g3, -, g5⟩ := finLoadCode_exec dst c'
    refine ⟨finLoadCode_safe w dst c' (fits_mono hFm (by omega))
        (by rw [d1]; exact fits_mono hFm (by omega)),
      finLoadCode_instrsTouchedBelow dst B c' (by rw [d1]; omega),
      v, trivial, ⟨by rw [g1, g3, g5, d1]; exact d4, by rw [g3]; omega, by rw [g3]; omega, hWH⟩, ?_⟩
    intro c'' o1 _ _ _ _
    dsimp only
    rw [o1, boolSerA_bits]
    cases v <;> exact ⟨rfl, by decide, rfl, rfl⟩

/-- **5. Query-saving 2-stage `compPreSaveQPC` `DesSerOKGT` (`compPreSaveQ_dsPre_touched`)** with
strong exact-bit output, decode witness, `InvPQT`, and touched ceiling `< B`! -/
theorem compPreSaveQ_dsPre_touched {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw4 : 4 ≤ w) (M : RAMMacros) (A : AnsPred I)
    (R : TwoStageCostedReduction O I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (cCh : WireCodec PrefixCtx) (hcCh : cCh = (prefixWire S ℓ Pt).cCh)
    (FB HB dst room Δ q₁ q₂ xMax lB tB tD tS B : ℕ)
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    {t : (BhG S ℓ).Domain} {n : ℕ} (hn : n < q₁) {snap : RAMSnapshot numRegs} {s : R.σ.denote}
    (hResp : ∀ r s',
      .inl (r, s') ∈ gsupp I A (wireEval R.handlePre
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) →
      4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time
        (.inl ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r)) + 5) ≤ tS)
    (htSR : 37250 ≤ tS)
    (hW : NatWidthOK w HB Δ (q₁ + q₂ + 1) tS) (hL : LayoutOK FB HB dst room)
    (hdst3 : 3 ≤ dst) (hΔ : tD + tB ≤ Δ)
    (hinv : Inv1N w (aEnc ℓ Pt) HB Δ q₁ q₂ R.σ (n + 1) snap s)
    (hin : InOK w HB ((bhGame S ℓ).encQ t))
    (htD : bhQueryTD w ((bhGame S ℓ).encQ t).length ≤ tD)
    (hB : Hmax HB Δ (q₁ + q₂ + 1) + tS ≤ B) :
    DesSerOKGT I w M (aEnc ℓ Pt) A
      (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst)
      (phaseProg (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body) lB tB
      snap ((bhGame S ℓ).encQ t) R.handlePre
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil) :
        Env [R.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]) id
      (fun (p : List Bool × RAMSnapshot numRegs)
           (o : ((e2eTargetGameCodecSat S ℓ Pt w).R.denote × R.σ.denote) ⊕
                (PrefixCtx × R.π.denote × R.σ.denote)) =>
        match o with
        | .inl (v, s') =>
            ∃ resp, p.1 = false :: resp ∧
              resp = @BitCodec.encode ((BhG S ℓ).Range t)
                (_root_.MainSecurity.OracleRangeCodec.codec t)
                ((e2eTargetGameCodecSat S ℓ Pt w).rdec t v) ∧
              resp ≠ [] ∧
              (bhGame S ℓ).decR t resp = (e2eTargetGameCodecSat S ℓ Pt w).rdec t v ∧
              Inv1N w (aEnc ℓ Pt) HB Δ q₁ q₂ R.σ n p.2 s'
        | .inr (c, pv, s') =>
            ∃ chBits, p.1 = true :: chBits ∧ chBits = BitCodec.encode c ∧ chBits ≠ [] ∧
              cCh.decode chBits = some (c, []) ∧ cCh.decodeOut chBits = c ∧
              InvPQT S ℓ w FB HB Δ q₁ q₂ Pt R.π R.σ t p.2 pv s') B := by
  subst hcCh
  have hw0 : 0 < w := by omega
  set pc := compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst with hpcDef
  set P := phaseProg pc body with hPdef
  set bs := (bhGame S ℓ).encQ t with hbsDef
  obtain ⟨-, hWH⟩ := hW
  obtain ⟨hdst, hHB0, hFB⟩ := hL
  obtain ⟨hinv1, hinv2, hinv3⟩ := hinv
  set Hm := Hmax HB Δ (q₁ + q₂ + 1) with hHm
  have hk1a : (q₁ + q₂ + 1 - (n + 1 + q₂ + 1) + 1) * Δ + Δ ≤
      (q₁ + q₂ + 1 - (n + q₂ + 1) + 1) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hk1b : (q₁ + q₂ + 1 - (n + q₂ + 1) + 1) * Δ ≤ (q₁ + q₂ + 1 + 2) * Δ :=
    Nat.mul_le_mul_right _ (by omega)
  have hk2a : (q₁ + q₂ + 1 - (n + 1 + q₂ + 1) + 1) * Δ + Δ ≤
      (q₁ + q₂ + 1 - (q₂ + 1) + 1) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hk2b : (q₁ + q₂ + 1 - (q₂ + 1) + 1) * Δ ≤ (q₁ + q₂ + 1 + 2) * Δ :=
    Nat.mul_le_mul_right _ (by omega)
  have hHm' : Hm = HB + (q₁ + q₂ + 1 + 2) * Δ := rfl
  have hFm : Fits w Hm := fits_mono hWH (by omega)
  have hload := ramLoad_eq w HB snap bs hin (fits_mono hFm (by omega))
  have hhp0 : (loadCfg w snap bs).data.regs regHp = snap.data.regs regHp := rfl
  have hst0 : (loadCfg w snap bs).data.regs regSt = snap.data.regs regSt := rfl
  have hDpre : DesPre w HB tD bs (loadCfg w snap bs) := by
    refine ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, by omega, ?_⟩
    rw [hhp0]; exact fits_mono hWH (by omega)
  have h0 : BlockAt P 0 (bhQueryDesCode S ℓ w Pt hw4 0 ++
      (stStoreCode FB ++ (body ++ (preQLoadSaveCode dst ++
        (natSerSufS 4 (compPreSumSer S ℓ w Pt) (bhQueryDesLen + 5 + lB + 25) ++
          [.halt regOut regLen]))))) := by
    rw [hPdef, hpcDef]; simp only [phaseProg, compPreSaveQPC, List.append_assoc]
    exact blockAt_whole _
  let InSingle : List Bool → (e2eTargetGameCodecSat S ℓ Pt w).Q.denote → Prop :=
    fun bs' q' => bs' = bs ∧ q' = (e2eTargetGameCodecSat S ℓ Pt w).qenc t
  have hDes := bhQueryDes_desOK (S := S) (ℓ := ℓ) (Pt := Pt) hw4 (spec := wireSpec I) M P 0 HB tD
    InSingle (fun _ _ ⟨hb, hq⟩ => ⟨t, hb, hq, hb ▸ hin.1, hb ▸ htD⟩) h0.left
  have hDesT := bhQueryDesCode_touched hw4 (spec := wireSpec I) (M := M) (p := P) 0 HB tD bs t
    rfl hin.1 htD h0.left
  let SumT := Ty.sum
    (.prod (e2eTargetGameCodecSat S ℓ Pt w).Q (e2eTargetGameCodecSat S ℓ Pt w).R)
    (.prod (e2eTargetGameCodecSat S ℓ Pt w).Q (prefixCtxT (ℓ := ℓ) (Pt := Pt)))
  let PserS : SumT.denote → Prop := fun u =>
    match u with
    | .inl (q, r) => q = (e2eTargetGameCodecSat S ℓ Pt w).qenc t ∧
        4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time (.inl (q, r)) + 5) ≤ tS
    | .inr _ => True
  have htS_all : ∀ u, PserS u → 4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time u + 5) ≤ tS := by
    rintro (⟨q, r⟩ | ⟨q, ctx⟩) hu
    · exact hu.2
    · exact le_trans (compPreSumSer_inr_tS_le S ℓ w Pt q ctx) htSR
  refine natDesSerOK_haltVST hw0 M (aEnc ℓ Pt) pc body lB tB bhQueryDesLen 4 3 HB Hm tD tS B
    (bhQueryDesCode S ℓ w Pt hw4 0) (compPreSumSer S ℓ w Pt) (compPreSumSer_t S ℓ w Pt)
    (stStoreCode FB) (preQLoadSaveCode dst) HB (bhQueryDesCode_length S ℓ w Pt hw4 0) hlB
    rfl rfl rfl rfl (by simp [hpcDef, compPreSaveQPC, stStoreCode])
    (by simp [hpcDef, compPreSaveQPC, preQLoadSaveCode]) rfl rfl hB _ hDes hDesT PserS
    (fun bs' u => bs' = (compPreSumSer S ℓ w Pt).bits u) htS_all (fun _ _ => rfl) _ hload _
    ⟨rfl, rfl⟩ hDpre (by rw [hhp0]; omega) _
    (t := .sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R R.σ)
               (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod R.π R.σ)))
    id _ _ ?_
  intro cD hD
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ :=
    desStore_facts w (aEnc ℓ Pt) FB HB tD (e2eTargetGameCodecSat S ℓ Pt w).Q
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) (loadCfg w snap bs) hD (by omega)
  rw [hhp0] at f3 f4 f8
  rw [hst0] at f5 f6
  set c1 := execs (stStoreCode FB) cD with hc1
  have hagree : AgreeOn HB (snap.data.regs regHp) snap.data.mem c1.data.mem := by
    intro a ha1 ha2
    rw [f8 a (by omega) (by omega) (by omega)]
    exact writeWords_input_ge _ bs w a (by have := hin.2; omega)
  have hs : Repr w (aEnc ℓ Pt) HB (cD.data.regs regHp) c1.data.mem R.σ s (c1.data.mem FB) := by
    rw [f6]; exact Repr_transfer w (aEnc ℓ Pt) hagree (by omega) R.σ s _ hinv3
  have e1 : c1.data.regs regFp = FB := f1
  have e2 : c1.data.regs regHp = cD.data.regs regHp := f2
  refine ⟨stStoreCode_safe w FB cD (fits_mono hFm (by omega)),
    stStoreCode_instrsTouchedBelow FB B cD (by omega), ?_, by rw [e2]; omega, ?_⟩
  · show FrameRepr w (aEnc ℓ Pt) HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp)
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) [0, 1] ∧
      (∀ o ∈ [0, 1], o < dst) ∧ 0 < HB ∧
      c1.data.regs regFp + dst + room ≤ HB ∧ HB ≤ c1.data.regs regHp ∧
      Fits w (c1.data.regs regHp + tB) ∧
      EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))
    rw [e1, e2]
    refine ⟨⟨hs, f7, trivial⟩, ?_, hHB0, by omega, by omega, fits_mono hFm (by omega),
      ⟨Repr_valFitsW w (aEnc ℓ Pt) _ _ _ R.σ s _ hs,
       Repr_valFitsW w (aEnc ℓ Pt) _ _ _ _ _ _ f7, trivial⟩⟩
    intro o ho; simp at ho; omega
  · intro v c' hv hG
    obtain ⟨d1, d2, d3, d4, d5⟩ := hv
    simp only [e1, e2, hpcDef, compPreSaveQPC] at d1 d2 d3 d4 d5
    obtain ⟨g1, g2, g3, -, g5⟩ := preQLoadSaveCode_exec dst c'
    rw [d1] at g2 g5
    set m1 := Function.update c'.data.mem (FB + 2) (c'.data.mem (FB + 1)) with hm1Def
    have hm1_ge : ∀ a, HB ≤ a → m1 a = c'.data.mem a := by
      intro a _; rw [hm1Def, Function.update_of_ne (by omega)]
    have hm1_dst : m1 (FB + dst) = c'.data.mem (FB + dst) := by
      rw [hm1Def, Function.update_of_ne (by omega)]
    have hm1_1 : m1 (FB + 1) = c'.data.mem (FB + 1) := by
      rw [hm1Def, Function.update_of_ne (by omega)]
    have hm1_2 : m1 (FB + 2) = c'.data.mem (FB + 1) := by
      rw [hm1Def, Function.update_self]
    set cL := execs (preQLoadSaveCode dst) c' with hcL
    obtain ⟨u0, u1, u2, u3, u4⟩ := upd4_apply m1 (m1 (FB + 1))
      (m1 (m1 (m1 (FB + dst) + 1))) (m1 (m1 (FB + dst)))
      (c'.data.regs regHp) (c'.data.regs regHp)
    have hagBody : AgreeOn HB (cD.data.regs regHp) c1.data.mem c'.data.mem :=
      fun a _ ha2 => d5 a ha2 (Or.inr (by omega))
    have hFB1 : c'.data.mem (FB + 1) = c1.data.mem (FB + 1) :=
      d5 (FB + 1) (by omega) (Or.inl (by omega))
    have hqR' : Repr w (aEnc ℓ Pt) HB (c'.data.regs regHp) c'.data.mem
        (e2eTargetGameCodecSat S ℓ Pt w).Q ((e2eTargetGameCodecSat S ℓ Pt w).qenc t)
        (c'.data.mem (FB + 1)) := by
      rw [hFB1]; exact Repr_transfer w (aEnc ℓ Pt) hagBody d2 _ _ _ f7
    have hagL : AgreeOn HB (c'.data.regs regHp) c'.data.mem cL.data.mem :=
      fun a ha1 ha2 => by rw [g5, u4 a ha2, hm1_ge a ha1]
    have hmL2_slot : cL.data.mem (FB + 2) = c'.data.mem (FB + 1) := by
      rw [g5, u4 (FB + 2) (by omega), hm1_2]
    have hmL0 : cL.data.mem (c'.data.regs regHp) = c'.data.mem (FB + 1) := by
      rw [g5, u0, hm1_1]
    have hmL1 : cL.data.mem (c'.data.regs regHp + 1) = m1 (m1 (m1 (FB + dst) + 1)) := by
      rw [g5, u1]
    have hmL2 : cL.data.mem (c'.data.regs regHp + 2) = m1 (m1 (FB + dst)) := by
      rw [g5, u2]
    have hmL3 : cL.data.mem (c'.data.regs regHp + 3) = c'.data.regs regHp := by
      rw [g5, u3]
    rcases v with ⟨r, s'⟩ | ⟨ctx, pv, s'⟩
    · obtain ⟨p0, p1, p2, ptag, q0, q1, q2, hrR, hsR⟩ := d4
      have hPr := hResp r s' hG
      have hq_m1 : m1 (m1 (FB + dst) + 1) = c'.data.mem (c'.data.mem (FB + dst) + 1) := by
        rw [hm1_dst, hm1_ge _ (by omega)]
      have hpay_m1 : m1 (m1 (m1 (FB + dst) + 1)) =
          c'.data.mem (c'.data.mem (c'.data.mem (FB + dst) + 1)) := by
        rw [hq_m1, hm1_ge _ (by omega)]
      have htag_m1 : m1 (m1 (FB + dst)) = c'.data.mem (c'.data.mem (FB + dst)) := by
        rw [hm1_dst, hm1_ge _ (by omega)]
      have hst_m1 : m1 (m1 (m1 (FB + dst) + 1) + 1) =
          c'.data.mem (c'.data.mem (c'.data.mem (FB + dst) + 1) + 1) := by
        rw [hq_m1, hm1_ge _ (by omega)]
      refine ⟨preQLoadSaveCode_safe w dst c' (fits_mono hFm (by omega)) hdst3
        (by rw [d1]; exact fits_mono hFm (by omega))
        (by rw [d1]; exact fits_mono hFm (by omega))
        (by rw [d1]; omega)
        (by rw [d1]; exact fits_mono hFm (by omega))
        (by rw [d1]; exact fits_mono hFm (by omega))
        (fits_mono hWH (by omega)),
        preQLoadSaveCode_instrsTouchedBelow dst B c' hdst3 (by rw [d1]; omega) (by rw [d1]; omega)
          (by rw [d1]; omega) (by rw [d1]; omega) (by rw [d1]; omega) (by omega),
        .inl ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r), ⟨rfl, hPr⟩,
        ⟨?_, by rw [g3]; omega, by rw [g3]; omega, hWH⟩, ?_⟩
      · rw [g1, g3]
        refine ⟨by omega, by omega, le_rfl, by rw [hmL2, htag_m1, ptag], ?_⟩
        rw [show c'.data.regs regHp + 2 + 1 = c'.data.regs regHp + 3 by omega, hmL3]
        refine ⟨by omega, by omega, by omega, ?_, ?_⟩
        · rw [hmL0]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ hqR'
        · rw [hmL1, hpay_m1]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ hrR
      · intro c'' o1 o3 _ o5 o6
        refine ⟨(bhRespPairSer S ℓ w Pt [true]).bits
          ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r), o1,
          bhRespPairSer_bits S ℓ w Pt [true] t r,
          bhRespPairSer_bits_ne_nil S ℓ w Pt [true] t r,
          bhGame_decR_bhRespPairSer S ℓ w Pt [true] t r, ?_⟩
        simp only [Inv1N, InvN, haltSnap]
        rw [o3, g3, o5, g2, hst_m1]
        refine ⟨by omega, by omega, ?_⟩
        exact Repr_stable w (aEnc ℓ Pt)
          (fun a _ ha => by rw [o6 a (by rw [g3]; exact ha)]; exact hagL a (by omega) ha)
          R.σ s' _ hsR
    · obtain ⟨p0, p1, p2, ptag, q0, q1, q2, hcR, hpsR⟩ := d4
      have hq_m1 : m1 (m1 (FB + dst) + 1) = c'.data.mem (c'.data.mem (FB + dst) + 1) := by
        rw [hm1_dst, hm1_ge _ (by omega)]
      have hpay_m1 : m1 (m1 (m1 (FB + dst) + 1)) =
          c'.data.mem (c'.data.mem (c'.data.mem (FB + dst) + 1)) := by
        rw [hq_m1, hm1_ge _ (by omega)]
      have htag_m1 : m1 (m1 (FB + dst)) = c'.data.mem (c'.data.mem (FB + dst)) := by
        rw [hm1_dst, hm1_ge _ (by omega)]
      have hst_m1 : m1 (m1 (m1 (FB + dst) + 1) + 1) =
          c'.data.mem (c'.data.mem (c'.data.mem (FB + dst) + 1) + 1) := by
        rw [hq_m1, hm1_ge _ (by omega)]
      refine ⟨preQLoadSaveCode_safe w dst c' (fits_mono hFm (by omega)) hdst3
        (by rw [d1]; exact fits_mono hFm (by omega))
        (by rw [d1]; exact fits_mono hFm (by omega))
        (by rw [d1]; omega)
        (by rw [d1]; exact fits_mono hFm (by omega))
        (by rw [d1]; exact fits_mono hFm (by omega))
        (fits_mono hWH (by omega)),
        preQLoadSaveCode_instrsTouchedBelow dst B c' hdst3 (by rw [d1]; omega) (by rw [d1]; omega)
          (by rw [d1]; omega) (by rw [d1]; omega) (by rw [d1]; omega) (by omega),
        .inr ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, ctx), trivial,
        ⟨?_, by rw [g3]; omega, by rw [g3]; omega, hWH⟩, ?_⟩
      · rw [g1, g3]
        refine ⟨by omega, by omega, le_rfl, by rw [hmL2, htag_m1, ptag], ?_⟩
        rw [show c'.data.regs regHp + 2 + 1 = c'.data.regs regHp + 3 by omega, hmL3]
        refine ⟨by omega, by omega, by omega, ?_, ?_⟩
        · rw [hmL0]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ hqR'
        · rw [hmL1, hpay_m1]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ hcR
      · intro c'' o1 o3 _ o5 o6
        refine ⟨BitCodec.encode ctx, o1, rfl,
          by simpa using prefixCtxSerA_bits_ne_nil (ℓ := ℓ) (Pt := Pt) w [] ctx,
          by simpa [prefixWire, nativeWire] using lawful_prefixCtx ctx [],
          nativeWire_decodeOut_encode lawful_prefixCtx _ ctx, ?_, ?_⟩
        · simp only [InvPN, InvN, haltSnap]
          rw [o3, g3, o5, g2, hst_m1]
          refine ⟨by omega, by omega, ?_⟩
          exact Repr_stable w (aEnc ℓ Pt)
            (fun a _ ha => by rw [o6 a (by rw [g3]; exact ha)]; exact hagL a (by omega) ha)
            (.prod R.π R.σ) (pv, s') _ hpsR
        · simp only [haltSnap]
          rw [o3, g3, o6 (FB + 2) (by rw [g3]; omega), hmL2_slot]
          exact Repr_stable w (aEnc ℓ Pt)
            (fun a _ ha => by rw [o6 a (by rw [g3]; exact ha)]; exact hagL a (by omega) ha)
            _ _ _ hqR'

/-- **Strong query-saving 2-stage `dsPre` (`compPreSaveQ_dsPre_strong`)** exposing exact-bit
`resp = BitCodec.encode (rdec t v) ∧ resp ≠ []` on `.inl` and `chBits = BitCodec.encode c ∧
chBits ≠ [] ∧ cCh.decode chBits = some (c, [])` on `.inr` alongside `InvPQT`! -/
theorem compPreSaveQ_dsPre_strong {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw4 : 4 ≤ w) (M : RAMMacros) (A : AnsPred I)
    (R : TwoStageCostedReduction O I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (cCh : WireCodec PrefixCtx) (hcCh : cCh = (prefixWire S ℓ Pt).cCh)
    (FB HB dst room Δ q₁ q₂ xMax lB tB tD tS : ℕ)
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    {t : (BhG S ℓ).Domain} {n : ℕ} (hn : n < q₁) {snap : RAMSnapshot numRegs} {s : R.σ.denote}
    (hResp : ∀ r s',
      .inl (r, s') ∈ gsupp I A (wireEval R.handlePre
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) →
      4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time
        (.inl ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r)) + 5) ≤ tS)
    (htSR : 37250 ≤ tS)
    (hW : NatWidthOK w HB Δ (q₁ + q₂ + 1) tS) (hL : LayoutOK FB HB dst room)
    (hdst3 : 3 ≤ dst) (hΔ : tD + tB ≤ Δ)
    (hinv : Inv1N w (aEnc ℓ Pt) HB Δ q₁ q₂ R.σ (n + 1) snap s)
    (hin : InOK w HB ((bhGame S ℓ).encQ t))
    (htD : bhQueryTD w ((bhGame S ℓ).encQ t).length ≤ tD) :
    DesSerOKG I w M (aEnc ℓ Pt) A
      (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst)
      (phaseProg (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body) lB tB
      snap ((bhGame S ℓ).encQ t) R.handlePre
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil) :
        Env [R.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]) id
      (fun (p : List Bool × RAMSnapshot numRegs)
           (o : ((e2eTargetGameCodecSat S ℓ Pt w).R.denote × R.σ.denote) ⊕
                (PrefixCtx × R.π.denote × R.σ.denote)) =>
        match o with
        | .inl (v, s') =>
            ∃ resp, p.1 = false :: resp ∧
              resp = @BitCodec.encode ((BhG S ℓ).Range t)
                (_root_.MainSecurity.OracleRangeCodec.codec t)
                ((e2eTargetGameCodecSat S ℓ Pt w).rdec t v) ∧
              resp ≠ [] ∧
              (bhGame S ℓ).decR t resp = (e2eTargetGameCodecSat S ℓ Pt w).rdec t v ∧
              Inv1N w (aEnc ℓ Pt) HB Δ q₁ q₂ R.σ n p.2 s'
        | .inr (c, pv, s') =>
            ∃ chBits, p.1 = true :: chBits ∧ chBits = BitCodec.encode c ∧ chBits ≠ [] ∧
              cCh.decode chBits = some (c, []) ∧ cCh.decodeOut chBits = c ∧
              InvPQT S ℓ w FB HB Δ q₁ q₂ Pt R.π R.σ t p.2 pv s') :=
  (compPreSaveQ_dsPre_touched hw4 M A R cCh hcCh FB HB dst room Δ q₁ q₂ xMax lB tB tD tS
    (Hmax HB Δ (q₁ + q₂ + 1) + tS) body hlB hn hResp htSR hW hL hdst3 hΔ hinv hin htD
    le_rfl).toDesSerOKG

/-- **6. 2-stage `dsCD` `DesSerOKGT` (`compCd_dsCD_touched`)** with exact-bit output + decode. -/
theorem compCd_dsCD_touched {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (M : RAMMacros) (A : AnsPred I)
    (FB HB dst room Δ q₁ q₂ xMax lB tB tD tS B : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, .bool] (prefixCtxT (ℓ := ℓ) (Pt := Pt)))
    (cAOut : WireCodec Bool) (cCh : WireCodec PrefixCtx)
    (hcAOut : cAOut = nativeWire false) (hcCh : cCh = (prefixWire S ℓ Pt).cCh)
    {s : σ.denote} {b : Bool} {n : ℕ} (hn : n ≤ q₁) {snap : RAMSnapshot numRegs}
    (hW : NatWidthOK w HB Δ (q₁ + q₂ + 1) tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (htD : w + 50 ≤ tD) (htS : 37210 ≤ tS)
    (hinv : Inv1N w (aEnc ℓ Pt) HB Δ q₁ q₂ σ n snap s)
    (hin : InOK w HB (cAOut.encode b))
    (hB : Hmax HB Δ (q₁ + q₂ + 1) + tS ≤ B) :
    DesSerOKGT I w M (aEnc ℓ Pt) A
      (compCdPC ℓ w Pt hw FB room xMax lB tD tS dst)
      (phaseProg (compCdPC ℓ w Pt hw FB room xMax lB tD tS dst) body) lB tB
      snap (cAOut.encode b) cm (.cons s (.cons b .nil) : Env [σ, .bool]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (c : PrefixCtx) =>
        (p.1 = BitCodec.encode c ∧ p.1 ≠ [] ∧ cCh.decode p.1 = some (c, []) ∧
          cCh.decodeOut p.1 = c) ∧
        Inv2N w (aEnc ℓ Pt) HB Δ q₁ q₂ σ q₂ p.2 s) B := by
  subst hcAOut; subst hcCh
  set pc := compCdPC ℓ w Pt hw FB room xMax lB tD tS dst with hpcDef
  set P := phaseProg pc body with hPdef
  set bs := (nativeWire false).encode b with hbsDef
  set lD := natDesLen (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial with hlD
  obtain ⟨-, hWH⟩ := hW
  obtain ⟨hdst, hHB0, hFB⟩ := hL
  obtain ⟨hinv1, hinv2, hinv3⟩ := hinv
  set Hm := Hmax HB Δ (q₁ + q₂ + 1) with hHm
  have hk1 : (q₁ + q₂ + 1 - (n + q₂ + 1) + 1) * Δ + Δ ≤ (q₁ + q₂ + 1 - q₂ + 1) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hk2 : (q₁ + q₂ + 1 - q₂ + 1) * Δ ≤ (q₁ + q₂ + 1 + 2) * Δ :=
    Nat.mul_le_mul_right _ (by omega)
  have hHm' : Hm = HB + (q₁ + q₂ + 1 + 2) * Δ := rfl
  have hFm : Fits w Hm := fits_mono hWH (by omega)
  have hload := ramLoad_eq w HB snap bs hin (fits_mono hFm (by omega))
  have hhp0 : (loadCfg w snap bs).data.regs regHp = snap.data.regs regHp := rfl
  have hst0 : (loadCfg w snap bs).data.regs regSt = snap.data.regs regSt := rfl
  have hDpre : DesPre w HB tD bs (loadCfg w snap bs) := by
    refine ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, by omega, ?_⟩
    rw [hhp0]; exact fits_mono hWH (by omega)
  have h0 : BlockAt P 0 (ndesPhaseCode w (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial 0 ++
      (stStoreCode FB ++ (body ++ (cdLoadCode dst ++
        (natSerSuf (prefixCtxSerA (ℓ := ℓ) (Pt := Pt) w []) (lD + 5 + lB + 4) ++
          [.halt regOut regLen]))))) := by
    rw [hPdef, hpcDef]; simp only [compCdPC, phaseProg, natCdPC, hlD, List.append_assoc]
    exact blockAt_whole _
  have hbs1 : bs.length = 1 := by rw [hbsDef]; cases b <;> rfl
  have htdB : ndesSlopeTD (boolLayA (ℓ := ℓ) (Pt := Pt)) w bs.length ≤ tD := by
    rw [hbs1]; simp [boolLayA, ndesSlopeTD, laySlope, layConst]; omega
  have hDes : DesOK (spec := wireSpec I) w M (aEnc ℓ Pt) P 0 lD HB tD .bool
      (fun bs' q' => bs' = bs ∧ q' = b) :=
    ndesPhase_desOK (spec := wireSpec I) (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl hw M P 0 HB tD
      (fun bs' q' => bs' = bs ∧ q' = b)
      (fun _ _ ⟨hb, hq⟩ => ⟨hb ▸ hq ▸ (boolLayA_layEnc b).symm, hq ▸ boolLayA_layOK b, trivial,
        hb ▸ htdB⟩) h0.left
  have hDesT := ndesPhaseCode_touched (spec := wireSpec I) (M := M) hw
    (boolLayA (ℓ := ℓ) (Pt := Pt))
    trivial rfl 0 HB tD bs b (boolLayA_layEnc b).symm (boolLayA_layOK b) trivial htdB h0.left
  refine natDesSerOK_haltVT hw M (aEnc ℓ Pt) pc body lB tB lD HB Hm tD tS B
    (ndesPhaseCode w (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial 0)
    (prefixCtxSerA (ℓ := ℓ) (Pt := Pt) w []) (prefixCtxSerA_t w []) (stStoreCode FB) (cdLoadCode dst)
    HB (by rw [hlD]; exact ndesPhaseCode_len_natDesLen (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial 0) hlB rfl rfl rfl rfl
    (by simp [hpcDef, compCdPC, natCdPC, stStoreCode])
    (by simp [hpcDef, compCdPC, natCdPC, cdLoadCode, finLoadCode]) rfl rfl hB _ hDes hDesT
    (fun _ => True) (fun bs' c => bs' = (prefixCtxSerA (ℓ := ℓ) (Pt := Pt) w []).bits c)
    (fun ctx _ => by have := prefixCtxSerA_time_le (ℓ := ℓ) (Pt := Pt) w [] ctx (by simp); omega)
    (fun _ _ => rfl) _ hload b ⟨rfl, rfl⟩ hDpre (by rw [hhp0]; omega) _
    (t := prefixCtxT (ℓ := ℓ) (Pt := Pt)) id _ _ ?_
  intro cD hD
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ :=
    desStore_facts w (aEnc ℓ Pt) FB HB tD .bool b (loadCfg w snap bs) hD (by omega)
  rw [hhp0] at f3 f4 f8
  rw [hst0] at f5 f6
  set c1 := execs (stStoreCode FB) cD with hc1
  have hagree : AgreeOn HB (snap.data.regs regHp) snap.data.mem c1.data.mem := by
    intro a ha1 ha2
    rw [f8 a (by omega) (by omega) (by omega)]
    exact writeWords_input_ge _ bs w a (by have := hin.2; omega)
  have hs : Repr w (aEnc ℓ Pt) HB (cD.data.regs regHp) c1.data.mem σ s (c1.data.mem FB) := by
    rw [f6]; exact Repr_transfer w (aEnc ℓ Pt) hagree (by omega) σ s _ hinv3
  have e1 : c1.data.regs regFp = FB := f1
  have e2 : c1.data.regs regHp = cD.data.regs regHp := f2
  refine ⟨stStoreCode_safe w FB cD (fits_mono hFm (by omega)),
    stStoreCode_instrsTouchedBelow FB B cD (by omega), ?_, by rw [e2]; omega, ?_⟩
  · show FrameRepr w (aEnc ℓ Pt) HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp)
        (.cons s (.cons b .nil) : Env [σ, .bool]) [0, 1] ∧ (∀ o ∈ [0, 1], o < dst) ∧ 0 < HB ∧
      c1.data.regs regFp + dst + room ≤ HB ∧ HB ≤ c1.data.regs regHp ∧
      Fits w (c1.data.regs regHp + tB) ∧
      EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons b .nil) : Env [σ, .bool])
    rw [e1, e2]
    refine ⟨⟨hs, f7, trivial⟩, ?_, hHB0, by omega, by omega, fits_mono hFm (by omega),
      ⟨Repr_valFitsW w (aEnc ℓ Pt) _ _ _ σ s _ hs,
       Repr_valFitsW w (aEnc ℓ Pt) _ _ _ .bool b _ f7, trivial⟩⟩
    intro o ho; simp at ho; omega
  · intro v c' hv _
    obtain ⟨d1, d2, d3, d4, d5⟩ := hv
    simp only [e1, e2, hpcDef, compCdPC, natCdPC] at d1 d2 d3 d4 d5
    obtain ⟨g1, g2, g3, -, g5⟩ := cdLoadCode_exec dst c'
    refine ⟨cdLoadCode_safe w dst c' (fits_mono hFm (by omega))
        (by rw [d1]; exact fits_mono hFm (by omega)),
      cdLoadCode_instrsTouchedBelow dst B c' (by rw [d1]; omega) (by rw [d1]; omega),
      v, trivial, ⟨by rw [g1, g3, g5, d1]; exact d4, by rw [g3]; omega, by rw [g3]; omega, hWH⟩, ?_⟩
    intro c'' o1 o3 _ o5 o6
    dsimp only
    refine ⟨⟨by rw [o1, prefixCtxSerA_bits]; rfl,
      by rw [o1]; exact prefixCtxSerA_bits_ne_nil (ℓ := ℓ) (Pt := Pt) w [] v,
      by rw [o1, prefixCtxSerA_bits]
         simpa [prefixWire, nativeWire] using lawful_prefixCtx v [],
      by rw [o1]; exact prefixWire_cCh_decode_prefixCtxSerA S ℓ w Pt [] v⟩, ?_⟩
    simp only [Inv2N, InvN, haltSnap]
    rw [o3, g3, o5, g2, d1]
    refine ⟨by omega, by omega, ?_⟩
    have hFBm : c'.data.mem FB = c1.data.mem FB := d5 FB (by omega) (Or.inl (by omega))
    rw [hFBm]
    have hag1 : AgreeOn HB (cD.data.regs regHp) c1.data.mem c'.data.mem :=
      fun a _ ha2 => d5 a ha2 (Or.inr (by omega))
    have hag2 : AgreeOn HB (c'.data.regs regHp) c'.data.mem c''.data.mem :=
      fun a _ ha2 => by rw [o6 a (by rw [g3]; exact ha2), g5]
    exact Repr_stable w (aEnc ℓ Pt) hag2 σ s _
      (Repr_transfer w (aEnc ℓ Pt) hag1 d2 σ s _ hs)

/-- **8. Unconditional query-saving 2-stage `compResPairPC` `DesSerOKGT` (`compResPair_dsRes_touched`)**
from `InvPQT`, with strong exact-bit output and touched ceiling `< B`! -/
theorem compResPair_dsRes_touched {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (M : RAMMacros) (A : AnsPred I)
    (FB HB dst room Δ q₁ q₂ xMax lB tB tD tS B : ℕ) {σ π : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, π, .bool] (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ))
    (cIn₂ : WireCodec Bool) (hcIn₂ : cIn₂ = nativeWire false)
    {t : (BhG S ℓ).Domain} {pv : π.denote} {s : σ.denote} {y : Bool} {snap : RAMSnapshot numRegs}
    (hResp : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons pv (.cons y .nil)))),
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
        ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, v.1) + 5) ≤ tS)
    (hW : NatWidthOK w HB Δ (q₁ + q₂ + 1) tS) (hL : LayoutOK FB HB dst room) (hdst : 3 < dst)
    (hΔ : tD + tB ≤ Δ) (htD : w + 50 ≤ tD)
    (hinv : InvPQT S ℓ w FB HB Δ q₁ q₂ Pt π σ t snap pv s)
    (hin : InOK w HB (cIn₂.encode y))
    (hB : Hmax HB Δ (q₁ + q₂ + 1) + tS ≤ B) :
    DesSerOKGT I w M (aEnc ℓ Pt) A
      (compResPairPC S ℓ w Pt hw FB room xMax lB tD tS dst)
      (phaseProg (compResPairPC S ℓ w Pt hw FB room xMax lB tD tS dst) body) lB tB
      snap (cIn₂.encode y) cm (.cons s (.cons pv (.cons y .nil)) : Env [σ, π, .bool])
      (fun p => ((e2eTargetGameCodecSat S ℓ Pt w).rdec t p.1, p.2))
      (fun (p : List Bool × RAMSnapshot numRegs) (z : (BhG S ℓ).Range t × σ.denote) =>
        (p.1 = @BitCodec.encode ((BhG S ℓ).Range t) (_root_.MainSecurity.OracleRangeCodec.codec t) z.1 ∧
          p.1 ≠ [] ∧
          (bhGame S ℓ).decR t p.1 = z.1) ∧
        Inv2N w (aEnc ℓ Pt) HB Δ q₁ q₂ σ q₂ p.2 z.2) B := by
  subst hcIn₂
  set pc := compResPairPC S ℓ w Pt hw FB room xMax lB tD tS dst with hpcDef
  set P := phaseProg pc body with hPdef
  set bs := (nativeWire false).encode y with hbsDef
  set lD := natDesLen (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial with hlD
  obtain ⟨-, hWH⟩ := hW
  obtain ⟨-, hHB0, hFB⟩ := hL
  obtain ⟨⟨hinv1, hinv2, hinv3⟩, hqSnap⟩ := hinv
  set Hm := Hmax HB Δ (q₁ + q₂ + 1) with hHm
  have hk1 : (q₁ + q₂ + 1 - (q₂ + 1) + 1) * Δ + Δ ≤ (q₁ + q₂ + 1 - q₂ + 1) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hk2 : (q₁ + q₂ + 1 - q₂ + 1) * Δ ≤ (q₁ + q₂ + 1 + 2) * Δ :=
    Nat.mul_le_mul_right _ (by omega)
  have hHm' : Hm = HB + (q₁ + q₂ + 1 + 2) * Δ := rfl
  have hFm : Fits w Hm := fits_mono hWH (by omega)
  have hload := ramLoad_eq w HB snap bs hin (fits_mono hFm (by omega))
  have hhp0 : (loadCfg w snap bs).data.regs regHp = snap.data.regs regHp := rfl
  have hst0 : (loadCfg w snap bs).data.regs regSt = snap.data.regs regSt := rfl
  have hDpre : DesPre w HB tD bs (loadCfg w snap bs) := by
    refine ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, by omega, ?_⟩
    rw [hhp0]; exact fits_mono hWH (by omega)
  have h0 : BlockAt P 0 (ndesPhaseCode w (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial 0 ++
      (resQGlue FB ++ (body ++ (pairQLoadCode dst 3 ++
        (natSerSufS 2 (bhRespPairSer S ℓ w Pt []) (lD + 18 + lB + 14) ++
          [.halt regOut regLen]))))) := by
    rw [hPdef, hpcDef]; simp only [phaseProg, compResPairPC, hlD, List.append_assoc]
    exact blockAt_whole _
  have hbs1 : bs.length = 1 := by rw [hbsDef]; cases y <;> rfl
  have htdB : ndesSlopeTD (boolLayA (ℓ := ℓ) (Pt := Pt)) w bs.length ≤ tD := by
    rw [hbs1]; simp [boolLayA, ndesSlopeTD, laySlope, layConst]; omega
  have hDes : DesOK (spec := wireSpec I) w M (aEnc ℓ Pt) P 0 lD HB tD .bool
      (fun bs' y' => bs' = bs ∧ y' = y) :=
    ndesPhase_desOK (spec := wireSpec I) (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial rfl hw M P 0 HB tD
      (fun bs' y' => bs' = bs ∧ y' = y)
      (fun _ _ ⟨hb, hy⟩ => ⟨hb ▸ hy ▸ (boolLayA_layEnc y).symm, hy ▸ boolLayA_layOK y, trivial,
        hb ▸ htdB⟩) h0.left
  have hDesT := ndesPhaseCode_touched (spec := wireSpec I) (M := M) hw
    (boolLayA (ℓ := ℓ) (Pt := Pt))
    trivial rfl 0 HB tD bs y (boolLayA_layEnc y).symm (boolLayA_layOK y) trivial htdB h0.left
  let PairT := Ty.prod (e2eTargetGameCodecSat S ℓ Pt w).Q (e2eTargetGameCodecSat S ℓ Pt w).R
  let PserP : PairT.denote → Prop := fun qr =>
    qr.1 = (e2eTargetGameCodecSat S ℓ Pt w).qenc t ∧
    2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time qr + 5) ≤ tS
  refine natDesSerOK_haltVST hw M (aEnc ℓ Pt) pc body lB tB lD 2 3 HB Hm tD tS B
    (ndesPhaseCode w (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial 0)
    (bhRespPairSer S ℓ w Pt []) (bhRespPairSer_t S ℓ w Pt []) (resQGlue FB) (pairQLoadCode dst 3) HB
    (by rw [hlD]; exact ndesPhaseCode_len_natDesLen (aEnc ℓ Pt) hw (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial 0) hlB rfl rfl rfl rfl (by simp [hpcDef, compResPairPC])
    (by simp [hpcDef, compResPairPC, pairQLoadCode]) rfl rfl hB _ hDes hDesT PserP
    (fun bs' qr => bs' = (bhRespPairSer S ℓ w Pt []).bits qr) (fun _ h => h.2) (fun _ _ => rfl) _
    hload y ⟨rfl, rfl⟩ hDpre (by rw [hhp0]; omega) _
    (t := .prod (e2eTargetGameCodecSat S ℓ Pt w).R σ)
    (fun p => ((e2eTargetGameCodecSat S ℓ Pt w).rdec t p.1, p.2)) _ _ ?_
  intro cD hD
  obtain ⟨hr, hD1, hD2, hDm, hDst⟩ := hD
  rw [hhp0] at hD1 hD2 hDm
  rw [hst0] at hDst
  obtain ⟨xp0, xp1, xp2, xpA, xpB⟩ := hinv3
  have hmD : ∀ a, HB ≤ a → a < snap.data.regs regHp → cD.data.mem a = snap.data.mem a := by
    intro a ha0 ha
    rw [hDm a ha]; exact writeWords_input_ge _ bs w a (by have := hin.2; omega)
  have hpb1 : (packBits w bs).length ≤ 1 := by
    rw [packBits_length hw, hbs1]; exact wordsFor_le_self hw 1
  have hmFB2 : cD.data.mem (FB + 2) = snap.data.mem (FB + 2) := by
    rw [hDm (FB + 2) (by omega)]; exact writeWords_input_ge _ bs w (FB + 2) (by omega)
  obtain ⟨e1, e2, e3⟩ := resQGlue_exec FB cD
  rw [hDst, hmFB2, hmD _ (by omega) (by omega), hmD _ (by omega) (by omega)] at e3
  set c1 := execs (resQGlue FB) cD with hc1
  obtain ⟨u0, u1, u2, u3, u4⟩ := upd4_apply cD.data.mem
    (snap.data.mem (snap.data.regs regSt + 1)) (snap.data.mem (snap.data.regs regSt))
    (cD.data.regs regX) (snap.data.mem (FB + 2)) FB
  have hag : AgreeOn HB (cD.data.regs regHp) cD.data.mem c1.data.mem :=
    fun a ha1 _ => by rw [e3, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have hag0 : AgreeOn HB (snap.data.regs regHp) snap.data.mem c1.data.mem :=
    fun a ha1 ha2 => (hag a ha1 (by omega)).trans (hmD a ha1 ha2)
  have hc1m0 : c1.data.mem FB = snap.data.mem (snap.data.regs regSt + 1) := by rw [e3]; exact u0
  have hc1m1 : c1.data.mem (FB + 1) = snap.data.mem (snap.data.regs regSt) := by rw [e3]; exact u1
  have hc1m2 : c1.data.mem (FB + 2) = cD.data.regs regX := by rw [e3]; exact u2
  have hc1m3 : c1.data.mem (FB + 3) = snap.data.mem (FB + 2) := by rw [e3]; exact u3
  have hsA : Repr w (aEnc ℓ Pt) HB (cD.data.regs regHp) c1.data.mem σ s (c1.data.mem FB) := by
    rw [hc1m0]; exact Repr_transfer w (aEnc ℓ Pt) hag0 hD1 σ s _ xpB
  have hpA : Repr w (aEnc ℓ Pt) HB (cD.data.regs regHp) c1.data.mem π pv (c1.data.mem (FB + 1)) := by
    rw [hc1m1]; exact Repr_transfer w (aEnc ℓ Pt) hag0 hD1 π pv _ xpA
  have hyA : Repr w (aEnc ℓ Pt) HB (cD.data.regs regHp) c1.data.mem .bool y (c1.data.mem (FB + 2)) := by
    rw [hc1m2]; exact Repr_stable w (aEnc ℓ Pt) hag .bool y _ hr
  have hqA : Repr w (aEnc ℓ Pt) HB (cD.data.regs regHp) c1.data.mem
      (e2eTargetGameCodecSat S ℓ Pt w).Q ((e2eTargetGameCodecSat S ℓ Pt w).qenc t)
      (c1.data.mem (FB + 3)) := by
    rw [hc1m3]; exact Repr_transfer w (aEnc ℓ Pt) hag0 hD1 _ _ _ hqSnap
  have f1 : c1.data.regs regFp = FB := e1
  have f2 : c1.data.regs regHp = cD.data.regs regHp := e2
  refine ⟨resQGlue_safe w FB cD (fits_mono hFm (by omega))
      (by rw [hDst]; exact fits_mono hFm (by omega)),
    resQGlue_instrsTouchedBelow FB B cD (by rw [hDst]; omega) (by omega),
    ?_, by rw [f2]; omega, ?_⟩
  · show FrameRepr w (aEnc ℓ Pt) HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp)
        (.cons s (.cons pv (.cons y .nil)) : Env [σ, π, .bool]) [0, 1, 2] ∧
      (∀ o ∈ [0, 1, 2], o < dst) ∧ 0 < HB ∧
      c1.data.regs regFp + dst + room ≤ HB ∧ HB ≤ c1.data.regs regHp ∧
      Fits w (c1.data.regs regHp + tB) ∧
      EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons pv (.cons y .nil)) : Env [σ, π, .bool])
    rw [f1, f2]
    refine ⟨⟨hsA, hpA, hyA, trivial⟩, ?_, hHB0, by omega, by omega, fits_mono hFm (by omega),
      ⟨Repr_valFitsW w (aEnc ℓ Pt) _ _ _ σ s _ hsA,
       Repr_valFitsW w (aEnc ℓ Pt) _ _ _ π pv _ hpA,
       Repr_valFitsW w (aEnc ℓ Pt) _ _ _ .bool y _ hyA, trivial⟩⟩
    intro o ho; simp at ho; omega
  · intro v c' hv hG
    obtain ⟨d1, d2, d3, d4, d5⟩ := hv
    simp only [f1, f2, hpcDef, compResPairPC] at d1 d2 d3 d4 d5
    obtain ⟨-, xp1, x2, x3, x4⟩ := d4
    obtain ⟨g1, g2, g3, -, g5⟩ := pairQLoadCode_exec dst 3 c'
    rw [d1] at g2 g5
    set cL := execs (pairQLoadCode dst 3) c' with hcL
    obtain ⟨w0, w1, w2⟩ := upd2_apply c'.data.mem (c'.data.mem (FB + 3))
      (c'.data.mem (c'.data.mem (FB + dst))) (c'.data.regs regHp)
    have hagBody : AgreeOn HB (cD.data.regs regHp) c1.data.mem c'.data.mem :=
      fun a _ ha2 => d5 a ha2 (Or.inr (by omega))
    have hFB3 : c'.data.mem (FB + 3) = c1.data.mem (FB + 3) :=
      d5 (FB + 3) (by omega) (Or.inl (by omega))
    have hqR' : Repr w (aEnc ℓ Pt) HB (c'.data.regs regHp) c'.data.mem
        (e2eTargetGameCodecSat S ℓ Pt w).Q ((e2eTargetGameCodecSat S ℓ Pt w).qenc t)
        (c'.data.mem (FB + 3)) := by
      rw [hFB3]; exact Repr_transfer w (aEnc ℓ Pt) hagBody d2 _ _ _ hqA
    have hagL : AgreeOn HB (c'.data.regs regHp) c'.data.mem cL.data.mem :=
      fun a _ ha => by rw [g5]; exact w2 a ha
    have hmL0 : cL.data.mem (c'.data.regs regHp) = c'.data.mem (FB + 3) := by rw [g5]; exact w0
    have hmL1 : cL.data.mem (c'.data.regs regHp + 1) = c'.data.mem (c'.data.mem (FB + dst)) := by
      rw [g5]; exact w1
    have htS_pos := hResp v hG
    refine ⟨pairQLoadCode_safe w dst 3 c'
      (by rw [d1]; exact fits_mono hFm (by omega))
      (by rw [d1]; exact fits_mono hFm (by omega))
      (fits_mono hFm (by omega)) (fits_mono hFm (by omega))
      (by rw [d1]; exact fits_mono hFm (by omega)) (fits_mono hWH (by omega)),
      pairQLoadCode_instrsTouchedBelow dst 3 B c' (by rw [d1]; omega) (by rw [d1]; omega)
        (by rw [d1]; omega) (by omega),
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, v.1), ⟨rfl, hResp v hG⟩,
      ⟨?_, by rw [g3]; omega, by rw [g3]; omega, hWH⟩, ?_⟩
    · rw [g1, g3]
      refine ⟨by omega, by omega, le_rfl, ?_, ?_⟩
      · rw [hmL0]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ hqR'
      · rw [hmL1]; exact Repr_transfer w (aEnc ℓ Pt) hagL (by omega) _ _ _ x3
    · intro c'' o1 o3 _ o5 o6
      refine ⟨⟨by rw [o1]; exact bhRespPairSer_bits S ℓ w Pt [] t v.1,
        by rw [o1]; exact bhRespPairSer_bits_ne_nil S ℓ w Pt [] t v.1,
        by rw [o1]; exact bhGame_decR_bhRespPairSer S ℓ w Pt [] t v.1⟩, ?_⟩
      simp only [Inv2N, InvN, haltSnap]
      rw [o3, g3, o5, g2]
      refine ⟨by omega, by omega, ?_⟩
      exact Repr_stable w (aEnc ℓ Pt)
        (fun a _ ha => by rw [o6 a (by rw [g3]; exact ha)]; exact hagL a (by omega) ha)
        σ v.2 _ x4

/-- **Strong unconditional query-saving 2-stage `dsRes` (`compResPair_dsRes_strong`)** exposing
`p.1 = BitCodec.encode z.1 ∧ p.1 ≠ [] ∧ (bhGame S ℓ).decR t p.1 = z.1`! -/
theorem compResPair_dsRes_strong {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (M : RAMMacros) (A : AnsPred I)
    (FB HB dst room Δ q₁ q₂ xMax lB tB tD tS : ℕ) {σ π : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, π, .bool] (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ))
    (cIn₂ : WireCodec Bool) (hcIn₂ : cIn₂ = nativeWire false)
    {t : (BhG S ℓ).Domain} {pv : π.denote} {s : σ.denote} {y : Bool} {snap : RAMSnapshot numRegs}
    (hResp : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons pv (.cons y .nil)))),
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
        ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, v.1) + 5) ≤ tS)
    (hW : NatWidthOK w HB Δ (q₁ + q₂ + 1) tS) (hL : LayoutOK FB HB dst room) (hdst : 3 < dst)
    (hΔ : tD + tB ≤ Δ) (htD : w + 50 ≤ tD)
    (hinv : InvPQT S ℓ w FB HB Δ q₁ q₂ Pt π σ t snap pv s)
    (hin : InOK w HB (cIn₂.encode y)) :
    DesSerOKG I w M (aEnc ℓ Pt) A
      (compResPairPC S ℓ w Pt hw FB room xMax lB tD tS dst)
      (phaseProg (compResPairPC S ℓ w Pt hw FB room xMax lB tD tS dst) body) lB tB
      snap (cIn₂.encode y) cm (.cons s (.cons pv (.cons y .nil)) : Env [σ, π, .bool])
      (fun p => ((e2eTargetGameCodecSat S ℓ Pt w).rdec t p.1, p.2))
      (fun (p : List Bool × RAMSnapshot numRegs) (z : (BhG S ℓ).Range t × σ.denote) =>
        (p.1 = @BitCodec.encode ((BhG S ℓ).Range t) (_root_.MainSecurity.OracleRangeCodec.codec t) z.1 ∧
          p.1 ≠ [] ∧
          (bhGame S ℓ).decR t p.1 = z.1) ∧
        Inv2N w (aEnc ℓ Pt) HB Δ q₁ q₂ σ q₂ p.2 z.2) :=
  (compResPair_dsRes_touched hw M A FB HB dst room Δ q₁ q₂ xMax lB tB tD tS
    (Hmax HB Δ (q₁ + q₂ + 1) + tS) body hlB cm cIn₂ hcIn₂ hResp hW hL hdst hΔ htD hinv hin
    le_rfl).toDesSerOKG

/-- **9. 2-stage `dsFin` `DesSerOKGT` (`compFin2_dsFin_touched`)** with exact-bit output + decode. -/
theorem compFin2_dsFin_touched {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (M : RAMMacros) (A : AnsPred I)
    (FB HB dst room Δ q₁ q₂ xMax lB tB tD tS B : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, .bool, .bool] .bool)
    (cAOut cIn₂ cOut : WireCodec Bool)
    (hcAOut : cAOut = nativeWire false) (hcIn₂ : cIn₂ = nativeWire false)
    (hcOut : cOut = nativeWire false)
    {s : σ.denote} {b y : Bool} {n : ℕ} (hn : n ≤ q₂) {snap : RAMSnapshot numRegs}
    (hW : NatWidthOK w HB Δ (q₁ + q₂ + 1) tS) (hL : LayoutOK FB HB dst room) (hdst : 2 < dst)
    (hΔ : tD + tB ≤ Δ) (htD : w + 90 ≤ tD) (htS : 23 ≤ tS)
    (hinv : Inv2N w (aEnc ℓ Pt) HB Δ q₁ q₂ σ n snap s)
    (hin : InOK w HB (cAOut.encode b ++ cIn₂.encode y))
    (hB : Hmax HB Δ (q₁ + q₂ + 1) + tS ≤ B) :
    DesSerOKGT I w M (aEnc ℓ Pt) A
      (compFin2PC ℓ w Pt hw FB room xMax lB tD tS dst)
      (phaseProg (compFin2PC ℓ w Pt hw FB room xMax lB tD tS dst) body) lB tB
      snap (cAOut.encode b ++ cIn₂.encode y) cm
      (.cons s (.cons b (.cons y .nil)) : Env [σ, .bool, .bool]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Bool) =>
        p.1 = BitCodec.encode o ∧ p.1 ≠ [] ∧ cOut.decode p.1 = some (o, []) ∧
          cOut.decodeOut p.1 = o) B := by
  subst hcAOut; subst hcIn₂; subst hcOut
  set pc := compFin2PC ℓ w Pt hw FB room xMax lB tD tS dst with hpcDef
  set P := phaseProg pc body with hPdef
  set bs := (nativeWire false).encode b ++ (nativeWire false).encode y with hbsDef
  set lD := natDesLen (aEnc ℓ Pt) hw (boolPairLayA (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial⟩ with hlD
  obtain ⟨-, hWH⟩ := hW
  obtain ⟨-, hHB0, hFB⟩ := hL
  obtain ⟨hinv1, hinv2, hinv3⟩ := hinv
  set Hm := Hmax HB Δ (q₁ + q₂ + 1) with hHm
  have hk1 : (q₁ + q₂ + 1 - n + 1) * Δ + Δ ≤ (q₁ + q₂ + 1 + 2) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hHm' : Hm = HB + (q₁ + q₂ + 1 + 2) * Δ := rfl
  have hFm : Fits w Hm := fits_mono hWH (by omega)
  have hload := ramLoad_eq w HB snap bs hin (fits_mono hFm (by omega))
  have hhp0 : (loadCfg w snap bs).data.regs regHp = snap.data.regs regHp := rfl
  have hst0 : (loadCfg w snap bs).data.regs regSt = snap.data.regs regSt := rfl
  have hDpre : DesPre w HB tD bs (loadCfg w snap bs) := by
    refine ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, by omega, ?_⟩
    rw [hhp0]; exact fits_mono hWH (by omega)
  have h0 : BlockAt P 0
      (ndesPhaseCode w (aEnc ℓ Pt) hw (boolPairLayA (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial⟩ 0 ++
        (finGlue FB ++ (body ++ (finLoadCode dst ++
          (natSerSuf (boolSerA (ℓ := ℓ) (Pt := Pt) w []) (lD + 11 + lB + 3) ++
            [.halt regOut regLen]))))) := by
    rw [hPdef, hpcDef]; simp only [compFin2PC, phaseProg, natFin2PC, hlD, List.append_assoc]
    exact blockAt_whole _
  have hbs2 : bs.length = 2 := by rw [hbsDef]; cases b <;> cases y <;> rfl
  have htdBY : ndesSlopeTD (boolPairLayA (ℓ := ℓ) (Pt := Pt)) w bs.length ≤ tD := by
    rw [hbs2]; simp [boolPairLayA, ndesSlopeTD, laySlope, layConst]; omega
  have hDes : DesOK (spec := wireSpec I) w M (aEnc ℓ Pt) P 0 lD HB tD (.prod .bool .bool)
      (fun bs' q' => bs' = bs ∧ q' = (b, y)) :=
    ndesPhase_desOK (spec := wireSpec I) (boolPairLayA (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial⟩ rfl
      hw M P 0 HB tD (fun bs' q' => bs' = bs ∧ q' = (b, y))
      (fun _ _ ⟨hb, hq⟩ => ⟨hb ▸ hq ▸ (boolPairLayA_layEnc b y).symm,
        hq ▸ boolPairLayA_layOK (b, y), ⟨trivial, trivial⟩, hb ▸ htdBY⟩) h0.left
  have hDesT := ndesPhaseCode_touched (spec := wireSpec I) (M := M) hw
    (boolPairLayA (ℓ := ℓ) (Pt := Pt))
    ⟨trivial, trivial⟩ rfl 0 HB tD bs (b, y) (boolPairLayA_layEnc b y).symm
    (boolPairLayA_layOK (b, y)) ⟨trivial, trivial⟩ htdBY h0.left
  refine natDesSerOK_haltVT hw M (aEnc ℓ Pt) pc body lB tB lD HB Hm tD tS B
    (ndesPhaseCode w (aEnc ℓ Pt) hw (boolPairLayA (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial⟩ 0)
    (boolSerA (ℓ := ℓ) (Pt := Pt) w []) (boolSerA_t w []) (finGlue FB) (finLoadCode dst) HB
    (by rw [hlD]; exact ndesPhaseCode_len_natDesLen (aEnc ℓ Pt) hw (boolPairLayA (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial⟩ 0) hlB rfl rfl rfl rfl
    (by simp [hpcDef, compFin2PC, natFin2PC, finGlue, splitCode, store3Code])
    (by simp [hpcDef, compFin2PC, natFin2PC, finLoadCode]) rfl rfl hB _ hDes hDesT
    (fun _ => True) (fun bs' o => bs' = (boolSerA (ℓ := ℓ) (Pt := Pt) w []).bits o)
    (fun o _ => by rw [boolSerA_time]; omega) (fun _ _ => rfl) _ hload (b, y) ⟨rfl, rfl⟩ hDpre
    (by rw [hhp0]; omega) _ (t := .bool) id _ _ ?_
  intro cD hD
  obtain ⟨hr, hD1, hD2, hDm, hDst⟩ := hD
  rw [hhp0] at hD1 hD2 hDm
  rw [hst0] at hDst
  obtain ⟨xr0, xr1, xr2, xrA, xrB⟩ := hr
  have hmD : ∀ a, HB ≤ a → a < snap.data.regs regHp → cD.data.mem a = snap.data.mem a := by
    intro a ha0 ha
    rw [hDm a ha]; exact writeWords_input_ge _ bs w a (by have := hin.2; omega)
  obtain ⟨e1, e2, e3, e4⟩ := finGlue_exec FB cD
  rw [hDst] at e3 e4
  set c1 := execs (finGlue FB) cD with hc1
  obtain ⟨u0, u1, u2, u3⟩ := upd3_apply cD.data.mem (snap.data.regs regSt)
    (cD.data.mem (cD.data.regs regX)) (cD.data.mem (cD.data.regs regX + 1)) FB
  have hag : AgreeOn HB (cD.data.regs regHp) cD.data.mem c1.data.mem :=
    fun a ha1 _ => by rw [e4]; exact u3 a (Or.inr (by omega))
  have hag0 : AgreeOn HB (snap.data.regs regHp) snap.data.mem c1.data.mem :=
    fun a ha1 ha2 => by rw [e4, u3 a (Or.inr (by omega))]; exact hmD a ha1 ha2
  have hc1m0 : c1.data.mem FB = snap.data.regs regSt := by rw [e4]; exact u0
  have hc1m1 : c1.data.mem (FB + 1) = cD.data.mem (cD.data.regs regX) := by rw [e4]; exact u1
  have hc1m2 : c1.data.mem (FB + 2) = cD.data.mem (cD.data.regs regX + 1) := by rw [e4]; exact u2
  have hsA : Repr w (aEnc ℓ Pt) HB (cD.data.regs regHp) c1.data.mem σ s (c1.data.mem FB) := by
    rw [hc1m0]; exact Repr_transfer w (aEnc ℓ Pt) hag0 hD1 σ s _ hinv3
  have hbA : Repr w (aEnc ℓ Pt) HB (cD.data.regs regHp) c1.data.mem .bool b (c1.data.mem (FB + 1)) := by
    rw [hc1m1]; exact Repr_stable w (aEnc ℓ Pt) hag .bool b _ xrA
  have hyA : Repr w (aEnc ℓ Pt) HB (cD.data.regs regHp) c1.data.mem .bool y (c1.data.mem (FB + 2)) := by
    rw [hc1m2]; exact Repr_stable w (aEnc ℓ Pt) hag .bool y _ xrB
  have f1 : c1.data.regs regFp = FB := e1
  have f2 : c1.data.regs regHp = cD.data.regs regHp := e2
  refine ⟨finGlue_safe w FB cD (fits_mono hFm (by omega)) (fits_mono hFm (by omega)),
    finGlue_instrsTouchedBelow FB B cD (by omega) (by omega),
    ?_, by rw [f2]; omega, ?_⟩
  · show FrameRepr w (aEnc ℓ Pt) HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp)
        (.cons s (.cons b (.cons y .nil)) : Env [σ, .bool, .bool]) [0, 1, 2] ∧
      (∀ o ∈ [0, 1, 2], o < dst) ∧ 0 < HB ∧
      c1.data.regs regFp + dst + room ≤ HB ∧ HB ≤ c1.data.regs regHp ∧
      Fits w (c1.data.regs regHp + tB) ∧
      EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons b (.cons y .nil)) : Env [σ, .bool, .bool])
    rw [f1, f2]
    refine ⟨⟨hsA, hbA, hyA, trivial⟩, ?_, hHB0, by omega, by omega, fits_mono hFm (by omega),
      ⟨Repr_valFitsW w (aEnc ℓ Pt) _ _ _ σ s _ hsA,
       Repr_valFitsW w (aEnc ℓ Pt) _ _ _ .bool b _ hbA,
       Repr_valFitsW w (aEnc ℓ Pt) _ _ _ .bool y _ hyA, trivial⟩⟩
    intro o ho; simp at ho; omega
  · intro v c' hv _
    obtain ⟨d1, d2, d3, d4, -⟩ := hv
    simp only [f1, f2, hpcDef, compFin2PC, natFin2PC] at d1 d2 d3 d4
    obtain ⟨g1, -, g3, -, g5⟩ := finLoadCode_exec dst c'
    refine ⟨finLoadCode_safe w dst c' (fits_mono hFm (by omega))
        (by rw [d1]; exact fits_mono hFm (by omega)),
      finLoadCode_instrsTouchedBelow dst B c' (by rw [d1]; omega),
      v, trivial, ⟨by rw [g1, g3, g5, d1]; exact d4, by rw [g3]; omega, by rw [g3]; omega, hWH⟩, ?_⟩
    intro c'' o1 _ _ _ _
    dsimp only
    rw [o1, boolSerA_bits]
    cases v <;> exact ⟨rfl, by decide, rfl, rfl⟩

/-! ### 5. Non-touched phase corollaries (projected from `*_touched`) -/

/-- **1. Init phase `DesSerOK` (`compInit_dsInit`)** for `compInitPC` (`Unit → Unit`), matching
both `kindWire` / `kindWireN` and `prefixWire`! -/
theorem compInit_dsInit {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (M : RAMMacros)
    (FB HB dst room Δ Q xMax lB tB tD tS : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cIn cAIn : WireCodec Unit) (hcIn : cIn = nativeWire ()) (hcAIn : cAIn = nativeWire ())
    (hW : NatWidthOK w HB Δ Q tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (htD : w + 25 ≤ tD) (htS : 10 ≤ tS) :
    DesSerOK I w M (aEnc ℓ Pt) (compInitPC ℓ w Pt hw FB HB room xMax lB tD tS dst)
      (phaseProg (compInitPC ℓ w Pt hw FB HB room xMax lB tD tS dst) body) lB tB
      (RAMSnapshot.empty numRegs) (cIn.encode ()) (.prod .unit σ) (.cons () .nil : Env [.unit]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (z : Unit × σ.denote) =>
        cAIn.decodeOut p.1 = z.1 ∧ InvN w (aEnc ℓ Pt) HB Δ Q σ Q p.2 z.2) :=
  DesSerOKT.toDesSerOK
    ((compInit_dsInit_touched hw M FB HB dst room Δ Q xMax lB tB tD tS (Hmax HB Δ Q + tS) body hlB
      cIn cAIn hcIn hcAIn hW hL hΔ htD htS le_rfl).mono_G_Rel_B (fun _ h => h)
      (fun _ _ _ h => ⟨h.1.2.2, h.2⟩) le_rfl)

/-- **2. Master `compHandlePC` `DesSerOKV` (`compHandle_desSerOKV`)** at arbitrary `RelO` on
`(bhRespPairSer S ℓ w Pt []).bits ((qenc t), v.1)`. -/
theorem compHandle_desSerOKV {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw4 : 4 ≤ w) (M : RAMMacros)
    (FB HB dst room Δ Q xMax lB tB tD tS : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (t : (BhG S ℓ).Domain)
    (RelO : List Bool → (e2eTargetGameCodecSat S ℓ Pt w).R.denote → Prop)
    (Pser : (e2eTargetGameCodecSat S ℓ Pt w).R.denote → Prop)
    (G : (Ty.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ).denote → Prop)
    (hPG : ∀ v, G v → Pser v.1)
    (hW : NatWidthOK w HB Δ Q tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (htS : ∀ r, Pser r →
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
        ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r) + 5) ≤ tS)
    (hOut : ∀ v, G v →
      RelO ((bhRespPairSer S ℓ w Pt []).bits ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, v.1)) v.1)
    (k k' : ℕ) (hk : k' < k) (hkQ : k ≤ Q) (snap : RAMSnapshot numRegs) (s : σ.denote)
    (hinv : InvN w (aEnc ℓ Pt) HB Δ Q σ k snap s)
    (hin : InOK w HB ((bhGame S ℓ).encQ t))
    (htD : bhQueryTD w ((bhGame S ℓ).encQ t).length ≤ tD) :
    DesSerOKV I w M (aEnc ℓ Pt)
      (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst)
      (phaseProg (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body) lB tB
      snap ((bhGame S ℓ).encQ t) (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ)
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil) :
        Env [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]) id
      (fun (p : List Bool × RAMSnapshot numRegs)
          (v : (e2eTargetGameCodecSat S ℓ Pt w).R.denote × σ.denote) =>
        RelO p.1 v.1 ∧ InvN w (aEnc ℓ Pt) HB Δ Q σ k' p.2 v.2) G :=
  (compHandle_desSerOKVT hw4 M FB HB dst room Δ Q xMax lB tB tD tS (Hmax HB Δ Q + tS) body hlB t
    RelO Pser G hPG hW hL hΔ htS hOut k k' hk hkQ snap s hinv hin htD le_rfl).toDesSerOKV

/-- **Strong 1-stage `dsStep` (`compHandle_dsStep_strong`)**: proves exact bit output
`p.1 = BitCodec.encode (rdec t v.1)`, non-emptiness `p.1 ≠ []`, and `(bhGame S ℓ).decR t p.1 = rdec t v.1`! -/
theorem compHandle_dsStep_strong {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw4 : 4 ≤ w) (M : RAMMacros) (A : AnsPred I)
    (FB HB dst room Δ qFuel xMax lB tB tD tS : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ))
    {n : ℕ} (hn : n < qFuel) {snap : RAMSnapshot numRegs} {s : σ.denote} {t : (BhG S ℓ).Domain}
    (hResp : ∀ v ∈ gsupp I A (wireEval cm
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
        ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, v.1) + 5) ≤ tS)
    (hW : NatWidthOK w HB Δ qFuel tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (hinv : InvN w (aEnc ℓ Pt) HB Δ qFuel σ (n + 1) snap s)
    (hin : InOK w HB ((bhGame S ℓ).encQ t))
    (htD : bhQueryTD w ((bhGame S ℓ).encQ t).length ≤ tD) :
    DesSerOKG I w M (aEnc ℓ Pt) A
      (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst)
      (phaseProg (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body) lB tB
      snap ((bhGame S ℓ).encQ t) cm
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil) :
        Env [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]) id
      (fun (p : List Bool × RAMSnapshot numRegs)
          (v : (e2eTargetGameCodecSat S ℓ Pt w).R.denote × σ.denote) =>
        (p.1 = @BitCodec.encode ((BhG S ℓ).Range t) (_root_.MainSecurity.OracleRangeCodec.codec t)
            ((e2eTargetGameCodecSat S ℓ Pt w).rdec t v.1) ∧
          p.1 ≠ [] ∧
          (bhGame S ℓ).decR t p.1 = (e2eTargetGameCodecSat S ℓ Pt w).rdec t v.1) ∧
        InvN w (aEnc ℓ Pt) HB Δ qFuel σ n p.2 v.2) :=
  (compHandle_dsStep_touched hw4 M A FB HB dst room Δ qFuel xMax lB tB tD tS (Hmax HB Δ qFuel + tS)
    body hlB cm hn hResp hW hL hΔ hinv hin htD le_rfl).toDesSerOKG

/-- **Strong 2-stage `dsPost` (`compHandle_dsPost_strong`)** proving exact bit output and
non-emptiness `p.1 ≠ []` alongside `(bhGame S ℓ).decR t p.1 = q.1`. -/
theorem compHandle_dsPost_strong {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw4 : 4 ≤ w) (M : RAMMacros) (A : AnsPred I)
    (FB HB dst room Δ q₁ q₂ xMax lB tB tD tS : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ))
    {n : ℕ} (hn : n < q₂) {snap : RAMSnapshot numRegs} {s : σ.denote} {t : (BhG S ℓ).Domain}
    (hResp : ∀ v ∈ gsupp I A (wireEval cm
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
        ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, v.1) + 5) ≤ tS)
    (hW : NatWidthOK w HB Δ (q₁ + q₂ + 1) tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (hinv : Inv2N w (aEnc ℓ Pt) HB Δ q₁ q₂ σ (n + 1) snap s)
    (hin : InOK w HB ((bhGame S ℓ).encQ t))
    (htD : bhQueryTD w ((bhGame S ℓ).encQ t).length ≤ tD) :
    DesSerOKG I w M (aEnc ℓ Pt) A
      (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst)
      (phaseProg (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body) lB tB
      snap ((bhGame S ℓ).encQ t) cm
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil) :
        Env [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q])
      (fun p => ((e2eTargetGameCodecSat S ℓ Pt w).rdec t p.1, p.2))
      (fun (p : List Bool × RAMSnapshot numRegs) (q : (BhG S ℓ).Range t × σ.denote) =>
        (p.1 = @BitCodec.encode ((BhG S ℓ).Range t) (_root_.MainSecurity.OracleRangeCodec.codec t) q.1 ∧
          p.1 ≠ [] ∧
          (bhGame S ℓ).decR t p.1 = q.1) ∧
        Inv2N w (aEnc ℓ Pt) HB Δ q₁ q₂ σ n p.2 q.2) :=
  (compHandle_dsPost_touched hw4 M A FB HB dst room Δ q₁ q₂ xMax lB tB tD tS
    (Hmax HB Δ (q₁ + q₂ + 1) + tS) body hlB cm hn hResp hW hL hΔ hinv hin htD le_rfl).toDesSerOKG

/-- **3. 1-stage `dsFin` (`compFinish_dsFin`)** matching `RedHolesRB.dsFin` (`Bool → Bool`). -/
theorem compFinish_dsFin {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (M : RAMMacros) (A : AnsPred I)
    (FB HB dst room Δ qFuel xMax lB tB tD tS : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, .bool] .bool)
    (cAOut cOut : WireCodec Bool)
    (hcAOut : cAOut = nativeWire false) (hcOut : cOut = nativeWire false)
    {s : σ.denote} {b : Bool} {n : ℕ} (hn : n ≤ qFuel) {snap : RAMSnapshot numRegs}
    (hW : NatWidthOK w HB Δ qFuel tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (htD : w + 50 ≤ tD) (htS : 23 ≤ tS)
    (hinv : InvN w (aEnc ℓ Pt) HB Δ qFuel σ n snap s)
    (hin : InOK w HB (cAOut.encode b)) :
    DesSerOKG I w M (aEnc ℓ Pt) A
      (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst)
      (phaseProg (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst) body) lB tB
      snap (cAOut.encode b) cm (.cons s (.cons b .nil) : Env [σ, .bool]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Bool) => cOut.decodeOut p.1 = o) :=
  ((compFinish_dsFin_touched hw M A FB HB dst room Δ qFuel xMax lB tB tD tS (Hmax HB Δ qFuel + tS)
    body hlB cm cAOut cOut hcAOut hcOut hn hW hL hΔ htD htS hinv hin le_rfl).mono_rel
    (fun _ _ _ h => h.2.2.2)).toDesSerOKG

/-- **5. 2-stage `dsCD` (`compCd_dsCD`)** matching `RedHoles2NYB.dsCD` (`Bool → PrefixCtx`). -/
theorem compCd_dsCD {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (M : RAMMacros) (A : AnsPred I)
    (FB HB dst room Δ q₁ q₂ xMax lB tB tD tS : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, .bool] (prefixCtxT (ℓ := ℓ) (Pt := Pt)))
    (cAOut : WireCodec Bool) (cCh : WireCodec PrefixCtx)
    (hcAOut : cAOut = nativeWire false) (hcCh : cCh = (prefixWire S ℓ Pt).cCh)
    {s : σ.denote} {b : Bool} {n : ℕ} (hn : n ≤ q₁) {snap : RAMSnapshot numRegs}
    (hW : NatWidthOK w HB Δ (q₁ + q₂ + 1) tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (htD : w + 50 ≤ tD) (htS : 37210 ≤ tS)
    (hinv : Inv1N w (aEnc ℓ Pt) HB Δ q₁ q₂ σ n snap s)
    (hin : InOK w HB (cAOut.encode b)) :
    DesSerOKG I w M (aEnc ℓ Pt) A
      (compCdPC ℓ w Pt hw FB room xMax lB tD tS dst)
      (phaseProg (compCdPC ℓ w Pt hw FB room xMax lB tD tS dst) body) lB tB
      snap (cAOut.encode b) cm (.cons s (.cons b .nil) : Env [σ, .bool]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (c : PrefixCtx) =>
        cCh.decodeOut p.1 = c ∧ Inv2N w (aEnc ℓ Pt) HB Δ q₁ q₂ σ q₂ p.2 s) :=
  ((compCd_dsCD_touched hw M A FB HB dst room Δ q₁ q₂ xMax lB tB tD tS
    (Hmax HB Δ (q₁ + q₂ + 1) + tS) body hlB cm cAOut cCh hcAOut hcCh hn hW hL hΔ htD htS hinv hin
    le_rfl).mono_rel (fun _ _ _ h => ⟨h.1.2.2.2, h.2⟩)).toDesSerOKG

/-- **7. 2-stage `dsFin` (`compFin2_dsFin`)** matching `RedHoles2NYB.dsFin` (`Bool × Bool → Bool`). -/
theorem compFin2_dsFin {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (M : RAMMacros) (A : AnsPred I)
    (FB HB dst room Δ q₁ q₂ xMax lB tB tD tS : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, .bool, .bool] .bool)
    (cAOut cIn₂ cOut : WireCodec Bool)
    (hcAOut : cAOut = nativeWire false) (hcIn₂ : cIn₂ = nativeWire false)
    (hcOut : cOut = nativeWire false)
    {s : σ.denote} {b y : Bool} {n : ℕ} (hn : n ≤ q₂) {snap : RAMSnapshot numRegs}
    (hW : NatWidthOK w HB Δ (q₁ + q₂ + 1) tS) (hL : LayoutOK FB HB dst room) (hdst : 2 < dst)
    (hΔ : tD + tB ≤ Δ) (htD : w + 90 ≤ tD) (htS : 23 ≤ tS)
    (hinv : Inv2N w (aEnc ℓ Pt) HB Δ q₁ q₂ σ n snap s)
    (hin : InOK w HB (cAOut.encode b ++ cIn₂.encode y)) :
    DesSerOKG I w M (aEnc ℓ Pt) A
      (compFin2PC ℓ w Pt hw FB room xMax lB tD tS dst)
      (phaseProg (compFin2PC ℓ w Pt hw FB room xMax lB tD tS dst) body) lB tB
      snap (cAOut.encode b ++ cIn₂.encode y) cm
      (.cons s (.cons b (.cons y .nil)) : Env [σ, .bool, .bool]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Bool) => cOut.decodeOut p.1 = o) :=
  ((compFin2_dsFin_touched hw M A FB HB dst room Δ q₁ q₂ xMax lB tB tD tS
    (Hmax HB Δ (q₁ + q₂ + 1) + tS) body hlB cm cAOut cIn₂ cOut hcAOut hcIn₂ hcOut hn hW hL hdst hΔ
    htD htS hinv hin le_rfl).mono_rel (fun _ _ _ h => h.2.2.2)).toDesSerOKG

/-- **Query-saving `dsPre` (`compPreSaveQ_dsPre`)** establishing `InvPQT` on `.inr` pause! -/
theorem compPreSaveQ_dsPre {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw4 : 4 ≤ w) (M : RAMMacros) (A : AnsPred I)
    (R : TwoStageCostedReduction O I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (cCh : WireCodec PrefixCtx) (hcCh : cCh = (prefixWire S ℓ Pt).cCh)
    (FB HB dst room Δ q₁ q₂ xMax lB tB tD tS : ℕ)
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    {t : (BhG S ℓ).Domain} {n : ℕ} (hn : n < q₁) {snap : RAMSnapshot numRegs} {s : R.σ.denote}
    (hResp : ∀ r s',
      .inl (r, s') ∈ gsupp I A (wireEval R.handlePre
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) →
      4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time
        (.inl ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r)) + 5) ≤ tS)
    (htSR : 37250 ≤ tS)
    (hW : NatWidthOK w HB Δ (q₁ + q₂ + 1) tS) (hL : LayoutOK FB HB dst room)
    (hdst3 : 3 ≤ dst) (hΔ : tD + tB ≤ Δ)
    (hinv : Inv1N w (aEnc ℓ Pt) HB Δ q₁ q₂ R.σ (n + 1) snap s)
    (hin : InOK w HB ((bhGame S ℓ).encQ t))
    (htD : bhQueryTD w ((bhGame S ℓ).encQ t).length ≤ tD) :
    DesSerOKG I w M (aEnc ℓ Pt) A
      (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst)
      (phaseProg (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body) lB tB
      snap ((bhGame S ℓ).encQ t) R.handlePre
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil) :
        Env [R.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]) id
      (PreRel R t (bhGame S ℓ) cCh (Inv1N w (aEnc ℓ Pt) HB Δ q₁ q₂ R.σ n)
        (InvPQT S ℓ w FB HB Δ q₁ q₂ Pt R.π R.σ t)) :=
  ((compPreSaveQ_dsPre_touched hw4 M A R cCh hcCh FB HB dst room Δ q₁ q₂ xMax lB tB tD tS
    (Hmax HB Δ (q₁ + q₂ + 1) + tS) body hlB hn hResp htSR hW hL hdst3 hΔ hinv hin htD
    le_rfl).mono_rel (fun p o _ ho => by
      rcases o with ⟨v, s'⟩ | ⟨c, pv, s'⟩
      · obtain ⟨resp, h1, -, -, h4, h5⟩ := ho
        exact ⟨resp, h1, h4, h5⟩
      · obtain ⟨chBits, h1, -, -, -, h5, h6⟩ := ho
        exact ⟨chBits, h1, h5, h6⟩)).toDesSerOKG

/-- **Unconditional 2-stage `dsRes` (`compResPair_dsRes`)** from `InvPQT`, dispatching on the saved
`qenc t` via `bhRespPairSer` for **ALL** `t` and **ALL** `r` with ZERO `CompatDirectResp` side
condition! -/
theorem compResPair_dsRes {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (M : RAMMacros) (A : AnsPred I)
    (FB HB dst room Δ q₁ q₂ xMax lB tB tD tS : ℕ) {σ π : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, π, .bool] (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ))
    (cIn₂ : WireCodec Bool) (hcIn₂ : cIn₂ = nativeWire false)
    {t : (BhG S ℓ).Domain} {pv : π.denote} {s : σ.denote} {y : Bool} {snap : RAMSnapshot numRegs}
    (hResp : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons pv (.cons y .nil)))),
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
        ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, v.1) + 5) ≤ tS)
    (hW : NatWidthOK w HB Δ (q₁ + q₂ + 1) tS) (hL : LayoutOK FB HB dst room) (hdst : 3 < dst)
    (hΔ : tD + tB ≤ Δ) (htD : w + 50 ≤ tD)
    (hinv : InvPQT S ℓ w FB HB Δ q₁ q₂ Pt π σ t snap pv s)
    (hin : InOK w HB (cIn₂.encode y)) :
    DesSerOKG I w M (aEnc ℓ Pt) A
      (compResPairPC S ℓ w Pt hw FB room xMax lB tD tS dst)
      (phaseProg (compResPairPC S ℓ w Pt hw FB room xMax lB tD tS dst) body) lB tB
      snap (cIn₂.encode y) cm (.cons s (.cons pv (.cons y .nil)) : Env [σ, π, .bool])
      (fun p => ((e2eTargetGameCodecSat S ℓ Pt w).rdec t p.1, p.2))
      (fun (p : List Bool × RAMSnapshot numRegs) (z : (BhG S ℓ).Range t × σ.denote) =>
        (bhGame S ℓ).decR t p.1 = z.1 ∧ Inv2N w (aEnc ℓ Pt) HB Δ q₁ q₂ σ q₂ p.2 z.2) :=
  ((compResPair_dsRes_touched hw M A FB HB dst room Δ q₁ q₂ xMax lB tB tD tS
    (Hmax HB Δ (q₁ + q₂ + 1) + tS) body hlB cm cIn₂ hcIn₂ hResp hW hL hdst hΔ htD hinv hin
    le_rfl).mono_rel (fun _ _ _ h => ⟨h.1.2.2, h.2⟩)).toDesSerOKG

end DeserializerAndPhaseTouched

end Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
