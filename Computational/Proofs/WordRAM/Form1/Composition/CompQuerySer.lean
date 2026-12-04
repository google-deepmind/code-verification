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

open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr
  RAMBinOp RAMCond Fits wordsFor packBits writeWords unpackWords natToBits)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface SigCodec AtomicSort AtomicSymOp AtomicGroupOp
  AtomicSpqrKemOp AtomicCurveCheckOp AtomicPqxdhOp atomicSig atomicPureOps PK PtT B PB PU32 U32 U64
  BV128 BV256 BV512 PlainT GhostStT FinT bundleT bundleOfV hdrT hdrOfV drKeyT drKeyOfV dhSecretsT
  sidT sidOfV keyIndQT keyIndQdec keyIndRT keyIndRdec recvResultT E2EKeyIndTag E2ESessionTag)
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (GhostState)
open CryptoVerification.E2E (Bytes bhModelSmDefault)
open CryptoVerification.E2E.RAM (MPrimG SessG ModelPrimArgs modelDflt)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_data condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt ValFitsW
  wireSpec AnsPred cellPtr)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT)
open Computational.Proofs.WordRAM.Compile.QueryG (regD regQ writeWords_below)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFPreN DesFOKN qSeg3N codeQueryN)
open Computational.Proofs.WordRAM.Compile.Codec (DesFPost)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe safeAll_append execs_append
  unpackWords_congr AgreeOn Repr_stable loadSlot storeSlot)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (PrimW sp_storeSlot_regX)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_ite_true
  det_ite_false QFree QFree.cons QFree.append noQ_of_block DetB.queries)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB rD
  fits_mono set_regs)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc iteC iteC_parts DetB.len_eq)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (qfree_lit qfree_iteC)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (det_point blockAt_app)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (desProdP1 desProdP2 desRestoreR
  desOptArmP desSumArmP)
open Computational.Proofs.WordRAM.Native.Layout (Lay TagLay Frame layEnc layEncList tagPay
  LayOK LayOKList TagOK encList encList_cons)
open Computational.Proofs.WordRAM.Native.LeafSpec (Frame.size)
open Computational.Proofs.WordRAM.Native.Code (BitsAt loopC rdBit maxCode rdNatBody rdNat rdFix
  cpBit cpN cpFrame cpFrameLen baseFin rdBase putD putBit wrConst wrBlob rdNat_length rdFix_length
  cpBit_length cpN_length cpFrame_length rdBase_length putBit_length)
open Computational.Proofs.WordRAM.Native.Bits (bitsAt_append bitsAt_of_packBits_append
  bitsAt_zero_iff)
open Computational.Proofs.WordRAM.Native.BitsRdAux (rdBit_data rdBit_safe)
open Computational.Proofs.WordRAM.Native.BitsRdBase (Env CpSt cp_regs cpN_det baseFin_data
  packBits_nil writeWords_nil writeWords_lt writeWords_ge packBits_len wordsFor_le_self fin_fit)
open Computational.Proofs.WordRAM.Native.DesI (NDesI ndesUnit ndesBool ndesNat ndesFix ndesBase
  qfree_cpFrame)
open Computational.Proofs.WordRAM.Native.DesComb (ndesProd ndesOpt ndesOptCode ndesSum ndesSumCode)
open Computational.Proofs.WordRAM.Native.DesList (ndesList ndesListCode nlPre nlB1 nlB2)
open Computational.Proofs.WordRAM.Native.DesTag (NTagI ntagOne ntagCons ntagConsCode ntagP
  ndesTag ndesTagCode tagPay_one tagPay_inl tagPay_inr idx_inl idx_inr layEnc_tag)
open Computational.Proofs.WordRAM.Native.Des (LayW TagW rdAll ndes ntag)
open Computational.Proofs.WordRAM.Native.DesFOKN (nwP nwP_length qfree_nwP nwP_facts nwP_safe
  nwCode nwCode_length div_split div_le_wordsFor bitsAt_norm)
open Computational.Proofs.WordRAM.Native.DesCost (layWB layK tagK layW_of_le ndesTD ndesTD_mono
  ndes_desFOKN')
open Computational.Proofs.WordRAM.Native.PqLay (aEnc pbLay uint8_encode_length)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (nwRegs_regC_regQ regX_ne_regHp keep_regFp)
open Computational.Proofs.WordRAM.Native.PqQuerySer (sp_iteC sp_loopC sp_rdBit sp_putBit)
open Computational.Proofs.WordRAM.Native.SessLay (aFrame sLay adm list_frameOK vector_bv8_length
  sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessQuerySer (layNoNatTag valFitsW_of_layNoNatTag)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow InstrTouchedBelow
  InstrsTouchedBelow instrsTouchedBelow_append BlockTouched BlockExitsTouched simple_blockTouched
  blockExitsTouched_seq_of_left runIn_some_mono_T)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (DetBT DetBT.of_detB_blockTouched
  detBT_vac detBT_straight detBT_seq detBT_ite_true detBT_ite_false detBT_point detBT_param
  detBT_loop detBT_loopK navCode_instrsTouchedBelow)
open Computational.Proofs.WordRAM.Compile.Touched.Native (NSerIT DesFOKNT
  rdBit_instrsTouchedBelow_rC wrConst_blockTouched wrConstSeq_detBT nserPrefixed_t nserUnit_t
  nserBool_t nserNat_t nserBase_t rdNat_blockTouched cpN_detBT ndes_desFOKNT')
open Computational.Proofs.WordRAM.Compile.Touched.Queries (isControlOrHalt
  controlOrHalt_blockTouched mem_supportWhere_query_inr queryCfg_touchedBelow sessFlatSer_t
  prefixedFlatSer_t sessDomSer_t)

/-! ## 0. Public `BitCodec` instances for `Inst1.compKindIface` -/

instance instBitCodecCompKindDom (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) :
    BitCodec (Σ g : (Inst1.compKindIface S ℓ Pt MP w hw).Tag,
      ((Inst1.compKindIface S ℓ Pt MP w hw).dom g).denote) :=
  (Inst1.compKindBij S ℓ Pt MP w hw).domCodec

instance instBitCodecCompKindPair (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) :
    BitCodec (Σ q : (Σ g : (Inst1.compKindIface S ℓ Pt MP w hw).Tag,
      ((Inst1.compKindIface S ℓ Pt MP w hw).dom g).denote),
      (wireSpec (Inst1.compKindIface S ℓ Pt MP w hw)).Range q) :=
  (Inst1.compKindBij S ℓ Pt MP w hw).pairCodec

/-! ## 1. Point-width-polymorphic `sLayK`, `keyIndRespLay`, and `SmallP N` for `ndes` / `ntag` -/

/-- Canonical bit width of `Pt` read off `default : Pt` (equals `k` whenever every `p : Pt` encodes
to `k` bits). -/
@[expose] def ptWidth (Pt : Type) [BitCodec Pt] [Inhabited Pt] : ℕ :=
  (BitCodec.encode (default : Pt)).length

/-- Payload frame of an atomic sort parameterized by point bit width `kPt`. -/
@[expose] def aFrameK (ℓ kPt : ℕ) : AtomicSort → Option Frame
  | .pbytes _ => some (.listFixed 8)
  | .bytes _ => some (.listFixed 8)
  | .pu32 => some (.fixed 32)
  | .u8 => some (.fixed 8)
  | .u32 => some (.fixed 32)
  | .u64 => some (.fixed 64)
  | .bv128 => some (.fixed 128)
  | .bv256 => some (.fixed 256)
  | .bv512 => some (.fixed 512)
  | .plain => some (.fixed (8 * ℓ))
  | .pk => some (.fixed 256)
  | .idKey => some (.fixed 256)
  | .pt => some (.fixed kPt)
  | .fin _ => none
  | .ghostSt => none
  | .binSt => none

theorem aFrameK_isSome_eq (ℓ kPt : ℕ) (b : AtomicSort) :
    (aFrameK ℓ kPt b).isSome = (aFrame ℓ b).isSome := by
  cases b <;> rfl

theorem aFrameK_ok {ℓ kPt : ℕ} {Pt : Type} [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = kPt) :
    ∀ (b : AtomicSort) (fr : Frame), aFrameK ℓ kPt b = some fr →
      ∀ v : (atomicSig ℓ Pt).den b, fr.OK (aEnc ℓ Pt b v) := by
  intro b fr hfr v
  cases b <;> simp only [aFrameK, reduceCtorEq, Option.some.injEq] at hfr <;> subst hfr
  · exact list_frameOK (α := UInt8) 8 uint8_encode_length v
  · exact encode_bitVec_length (UInt32.toBitVec v)
  · exact list_frameOK (α := BitVec 8) 8 encode_bitVec_length v
  · exact encode_bitVec_length (w := 8) v
  · exact encode_bitVec_length (w := 32) v
  · exact encode_bitVec_length (w := 64) v
  · exact encode_bitVec_length (w := 128) v
  · exact encode_bitVec_length (w := 256) v
  · exact encode_bitVec_length (w := 512) v
  · exact vector_bv8_length v.bytes
  · exact vector_bv8_length v.publicKey.bytes
  · exact vector_bv8_length (n := ℓ) v
  · exact hPt v

/-- Point-width-polymorphic structural layout of a table-free `atomicSig ℓ Pt` type. -/
@[expose] def sLayK (ℓ kPt : ℕ) (Pt : Type) : (t : Ty (atomicSig ℓ Pt)) → t.NoTbl → Lay t
  | .base b, _ => .base b ((aFrameK ℓ kPt b).getD (.fixed 0))
  | .unit, _ => .unit
  | .bool, _ => .bool
  | .nat, _ => .nat
  | .opt t, h => .opt (sLayK ℓ kPt Pt t h)
  | .prod t u, h => .prod (sLayK ℓ kPt Pt t h.1) (sLayK ℓ kPt Pt u h.2)
  | .sum t u, h => .sum (sLayK ℓ kPt Pt t h.1) (sLayK ℓ kPt Pt u h.2)
  | .list t, h => .list (sLayK ℓ kPt Pt t h)
  | .tbl _, h => h.elim

theorem sLayK_layEnc_eq_sLay {ℓ kPt : ℕ} {Pt : Type} [BitCodec Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (v : t.denote),
      layEnc (aEnc ℓ Pt) (sLayK ℓ kPt Pt t h) v = layEnc (aEnc ℓ Pt) (sLay ℓ Pt t h) v
  | .base _, _, _ | .unit, _, _ | .bool, _, _ | .nat, _, _ => by simp only [sLayK, sLay, layEnc]
  | .opt _, _, none => by simp only [sLayK, sLay, layEnc]
  | .opt t, h, some a => by
      simp only [sLayK, sLay, layEnc]
      rw [sLayK_layEnc_eq_sLay (kPt := kPt) t h a]
  | .prod t u, h, v => by
      simp only [sLayK, sLay, layEnc]
      rw [sLayK_layEnc_eq_sLay (kPt := kPt) t h.1 v.1, sLayK_layEnc_eq_sLay (kPt := kPt) u h.2 v.2]
  | .sum t _, h, .inl a => by
      simp only [sLayK, sLay, layEnc]
      rw [sLayK_layEnc_eq_sLay (kPt := kPt) t h.1 a]
  | .sum _ u, h, .inr b => by
      simp only [sLayK, sLay, layEnc]
      rw [sLayK_layEnc_eq_sLay (kPt := kPt) u h.2 b]
  | .list t, h, l => by
      simp only [sLayK, sLay, layEnc]
      induction l with
      | nil => simp only [layEncList]
      | cons a l ih =>
          simp only [layEncList]
          rw [sLayK_layEnc_eq_sLay (kPt := kPt) t h a, ih]
  | .tbl _, h, _ => h.elim

theorem aFrameK_size_eq (ℓ kPt : ℕ) (b : AtomicSort) :
    Frame.size ((aFrameK ℓ kPt b).getD (.fixed 0)) =
      Frame.size ((aFrame ℓ b).getD (.fixed 0)) := by
  cases b <;> rfl

theorem sLayK_layK_eq_sLay (ℓ kPt : ℕ) (Pt : Type) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl),
      layK (sLayK ℓ kPt Pt t h) = layK (sLay ℓ Pt t h)
  | .base b, _ => by simp only [sLayK, sLay, layK, aFrameK_size_eq]
  | .unit, _ | .bool, _ | .nat, _ => rfl
  | .opt t, h => by
      simp only [sLayK, sLay, layK, sLayK_layK_eq_sLay ℓ kPt Pt t h]
  | .prod t u, h => by
      simp only [sLayK, sLay, layK, sLayK_layK_eq_sLay ℓ kPt Pt t h.1,
        sLayK_layK_eq_sLay ℓ kPt Pt u h.2]
  | .sum t u, h => by
      simp only [sLayK, sLay, layK, sLayK_layK_eq_sLay ℓ kPt Pt t h.1,
        sLayK_layK_eq_sLay ℓ kPt Pt u h.2]
  | .list t, h => by
      simp only [sLayK, sLay, layK, sLayK_layK_eq_sLay ℓ kPt Pt t h]
  | .tbl _, h => h.elim

theorem sLayK_ndesTD_eq (ℓ kPt : ℕ) (Pt : Type) (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl)
    (w : ℕ) :
    ndesTD (sLayK ℓ kPt Pt t h) w = ndesTD (sLay ℓ Pt t h) w := by
  unfold ndesTD
  rw [sLayK_layK_eq_sLay]

theorem sLayK_layWB (ℓ kPt : ℕ) (Pt : Type) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl), layWB (sLayK ℓ kPt Pt t h) = 0
  | .base _, _ => rfl
  | .unit, _ => rfl
  | .bool, _ => rfl
  | .nat, _ => rfl
  | .opt t, h => sLayK_layWB ℓ kPt Pt t h
  | .list t, h => sLayK_layWB ℓ kPt Pt t h
  | .prod t u, h => by
      change max (layWB (sLayK ℓ kPt Pt t h.1)) (layWB (sLayK ℓ kPt Pt u h.2)) = 0
      rw [sLayK_layWB ℓ kPt Pt t h.1, sLayK_layWB ℓ kPt Pt u h.2]; rfl
  | .sum t u, h => by
      change max (layWB (sLayK ℓ kPt Pt t h.1)) (layWB (sLayK ℓ kPt Pt u h.2)) = 0
      rw [sLayK_layWB ℓ kPt Pt t h.1, sLayK_layWB ℓ kPt Pt u h.2]; rfl
  | .tbl _, h => h.elim

theorem sLayK_layW (ℓ kPt w : ℕ) (Pt : Type) (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) :
    LayW w (sLayK ℓ kPt Pt t h) :=
  layW_of_le (sLayK ℓ kPt Pt t h) (by rw [sLayK_layWB]; exact Nat.zero_le w)

theorem sLayK_layOK {ℓ kPt : ℕ} {Pt : Type} [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = kPt) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl), adm ℓ Pt t = true →
      ∀ v : t.denote, LayOK (aEnc ℓ Pt) (sLayK ℓ kPt Pt t h) v
  | .base b, _, ha, v => by
      simp only [adm] at ha
      rw [← aFrameK_isSome_eq ℓ kPt b] at ha
      obtain ⟨fr, hfr⟩ := Option.isSome_iff_exists.1 ha
      simp only [sLayK, LayOK]
      rw [hfr, Option.getD_some]
      exact aFrameK_ok hPt b fr hfr v
  | .unit, _, _, _ | .bool, _, _, _ | .nat, _, _, _ => by simp only [sLayK, LayOK]
  | .opt _, _, _, none => by simp only [sLayK, LayOK]
  | .opt t, h, ha, some a => by
      simp only [sLayK, LayOK]
      exact sLayK_layOK hPt t h ha a
  | .prod t u, h, ha, v => by
      obtain ⟨ht, hu⟩ := Bool.and_eq_true_iff.1 ha
      simp only [sLayK, LayOK]
      exact ⟨sLayK_layOK hPt t h.1 ht v.1, sLayK_layOK hPt u h.2 hu v.2⟩
  | .sum t _, h, ha, .inl a => by
      simp only [sLayK, LayOK]
      exact sLayK_layOK hPt t h.1 (Bool.and_eq_true_iff.1 ha).1 a
  | .sum _ u, h, ha, .inr b => by
      simp only [sLayK, LayOK]
      exact sLayK_layOK hPt u h.2 (Bool.and_eq_true_iff.1 ha).2 b
  | .list t, h, ha, l => by
      simp only [sLayK, LayOK]
      induction l with
      | nil => simp only [LayOKList]
      | cons a l ih =>
          simp only [LayOKList]
          exact ⟨sLayK_layOK hPt t h ha a, ih⟩
  | .tbl _, h, _, _ => h.elim

/-- Concrete `nwCode`-wrapped native deserializer block for `sLayK ℓ kPt Pt t h`. -/
@[expose] def sLayKDesCode (ℓ kPt w : ℕ) (Pt : Type) [BitCodec Pt] (hw : 0 < w)
    (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : ℕ) : List (RAMInstr numRegs) :=
  nwCode (ndes w (aEnc ℓ Pt) hw (sLayK ℓ kPt Pt t h) (sLayK_layW ℓ kPt w Pt t h))
    regC regQ regX o

@[expose] def sLayKDesLen (ℓ kPt w : ℕ) (Pt : Type) [BitCodec Pt] (hw : 0 < w)
    (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) : ℕ :=
  8 + (ndes w (aEnc ℓ Pt) hw (sLayK ℓ kPt Pt t h) (sLayK_layW ℓ kPt w Pt t h)).len + 1

theorem sLayKDesCode_length (ℓ kPt w : ℕ) (Pt : Type) [BitCodec Pt] (hw : 0 < w)
    (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (o : ℕ) :
    (sLayKDesCode ℓ kPt w Pt hw t h o).length = sLayKDesLen ℓ kPt w Pt hw t h :=
  nwCode_length _ _ _ _ _

theorem sLayK_desFOKN {ℓ kPt w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = kPt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (hc : BlockAt p o (sLayKDesCode ℓ kPt w Pt hw t (adm_noTbl t ha) o)) :
    DesFOKN (spec := spec) w M (aEnc ℓ Pt) p o (sLayKDesLen ℓ kPt w Pt hw t (adm_noTbl t ha)) hb
      regC regQ regT regX (· = regFp) t (ndesTD (sLay ℓ Pt t (adm_noTbl t ha)) w)
      (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLay ℓ Pt t (adm_noTbl t ha)) v ∧
        ValFitsW w (aEnc ℓ Pt) t v) := by
  rw [← sLayK_ndesTD_eq ℓ kPt Pt t (adm_noTbl t ha) w]
  exact ndes_desFOKN' (sLayK ℓ kPt Pt t (adm_noTbl t ha))
    (sLayK_layW ℓ kPt w Pt t (adm_noTbl t ha)) hw M p o hb regC regQ regT regX (· = regFp) _
    nwRegs_regC_regQ regX_ne_regHp keep_regFp
    (fun _ v ⟨hbs, hvf⟩ =>
      ⟨hbs.trans (sLayK_layEnc_eq_sLay t (adm_noTbl t ha) v).symm,
       sLayK_layOK hPt t (adm_noTbl t ha) ha v, hvf⟩) hc

theorem sLayK_desFOKN_of_fits {ℓ kPt w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = kPt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true)
    (hno : layNoNatTag (sLay ℓ Pt t (adm_noTbl t ha)) = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (hc : BlockAt p o (sLayKDesCode ℓ kPt w Pt hw t (adm_noTbl t ha) o)) :
    DesFOKN (spec := spec) w M (aEnc ℓ Pt) p o (sLayKDesLen ℓ kPt w Pt hw t (adm_noTbl t ha)) hb
      regC regQ regT regX (· = regFp) t (ndesTD (sLay ℓ Pt t (adm_noTbl t ha)) w)
      (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLay ℓ Pt t (adm_noTbl t ha)) v ∧
        Fits w bs.length) := by
  rw [← sLayK_ndesTD_eq ℓ kPt Pt t (adm_noTbl t ha) w]
  exact ndes_desFOKN' (sLayK ℓ kPt Pt t (adm_noTbl t ha))
    (sLayK_layW ℓ kPt w Pt t (adm_noTbl t ha)) hw M p o hb regC regQ regT regX (· = regFp) _
    nwRegs_regC_regQ regX_ne_regHp keep_regFp
    (fun _ v ⟨hbs, hf⟩ =>
      ⟨hbs.trans (sLayK_layEnc_eq_sLay t (adm_noTbl t ha) v).symm,
       sLayK_layOK hPt t (adm_noTbl t ha) ha v,
       valFitsW_of_layNoNatTag (sLay ℓ Pt t (adm_noTbl t ha)) hno v (hbs ▸ hf)⟩) hc

/-! ### 1.2 `keyIndRespLay` (`Lay keyIndRT`) -/

/-- Tag-chain layout for `keyIndRT` matching `SignalPqxdh.NativeCodecs.instBitCodecKeyIndResponse`
constructor-by-constructor (indices `0 .. 10`). -/
@[expose] def keyIndRespChain (ℓ : ℕ) (Pt : Type) : TagLay (keyIndRT (ℓ := ℓ) (Pt := Pt)) :=
  let pb32 := pbLay (ℓ := ℓ) (Pt := Pt) 32
  let bL := sLay ℓ Pt bundleT (adm_noTbl (ℓ := ℓ) (Pt := Pt) bundleT rfl)
  let hL := sLay ℓ Pt hdrT (adm_noTbl (ℓ := ℓ) (Pt := Pt) hdrT rfl)
  let dL := sLay ℓ Pt drKeyT (adm_noTbl (ℓ := ℓ) (Pt := Pt) drKeyT rfl)
  let sL := sLay ℓ Pt dhSecretsT (adm_noTbl (ℓ := ℓ) (Pt := Pt) dhSecretsT rfl)
  .cons .unit
  (.cons (.prod pb32 pb32)
  (.cons pb32
  (.cons (.prod pb32 pb32)
  (.cons bL
  (.cons hL
  (.cons (.prod dL hL)
  (.cons .unit
  (.cons dL
  (.cons sL
  (.one pb32))))))))))

/-- Native `Lay` for `keyIndRT` (`TagLay.depth = 10`). -/
@[expose] def keyIndRespLay (ℓ : ℕ) (Pt : Type) : Lay (keyIndRT (ℓ := ℓ) (Pt := Pt)) :=
  .tag (keyIndRespChain ℓ Pt)

theorem keyIndRespLay_layW (ℓ w : ℕ) (Pt : Type) (hw4 : 4 ≤ w) :
    LayW w (keyIndRespLay ℓ Pt) := by
  refine ⟨?_, ?_⟩
  · change (10 : ℕ) < 2 ^ w
    have h16 : (16 : ℕ) ≤ 2 ^ w := by
      calc 16 = 2 ^ 4 := rfl
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw4
    omega
  · simp [keyIndRespChain, TagW, LayW, pbLay, sLay]

private theorem pbytes_layOK (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (k : ℕ+)
    (v : List UInt8) : Frame.OK (.listFixed 8) (aEnc ℓ Pt (.pbytes k) v) :=
  list_frameOK (α := UInt8) 8 uint8_encode_length v

private theorem pu32_layOK (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (v : UInt32) :
    Frame.OK (.fixed 32) (aEnc ℓ Pt .pu32 v) :=
  encode_bitVec_length (UInt32.toBitVec v)

private theorem tagOK_mk_one {S : Sig} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    {L : Lay t} {v : t.denote} (h : LayOK enc L v) : TagOK enc (.one L) v := by
  simpa [TagOK] using h

private theorem tagOK_mk_inl {S : Sig} {enc : (b : S.Base) → S.den b → List Bool} {t u : Ty S}
    {L : Lay t} {T : TagLay u} {a : t.denote} (h : LayOK enc L a) :
    TagOK enc (.cons L T) (.inl a : (Ty.sum t u).denote) := by
  simpa [TagOK] using h

private theorem tagOK_mk_inr {S : Sig} {enc : (b : S.Base) → S.den b → List Bool} {t u : Ty S}
    {L : Lay t} {T : TagLay u} {b : u.denote} (h : TagOK enc T b) :
    TagOK enc (.cons L T) (.inr b : (Ty.sum t u).denote) := by
  simpa [TagOK] using h

private theorem layOK_opt_none {S : Sig} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    (L : Lay t) : LayOK enc (.opt L) (none : (Ty.opt t).denote) := by
  simp [LayOK]

private theorem layOK_opt_some {S : Sig} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    {L : Lay t} {a : t.denote} (h : LayOK enc L a) :
    LayOK enc (.opt L) (some a : (Ty.opt t).denote) := by
  simpa [LayOK] using h

private theorem layOKList_nil {S : Sig} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    (L : Lay t) : LayOKList enc L ([] : List t.denote) := by
  simp [LayOKList]

private theorem layOKList_cons {S : Sig} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    {L : Lay t} {a : t.denote} {l : List t.denote}
    (ha : LayOK enc L a) (hl : LayOKList enc L l) :
    LayOKList enc L (a :: l) := by
  rw [LayOKList]; exact ⟨ha, hl⟩

private theorem pbList_layOK (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (k : ℕ+)
    (h : (Ty.list (PB (ℓ := ℓ) (Pt := Pt) k)).NoTbl) :
    ∀ l : (Ty.list (PB (ℓ := ℓ) (Pt := Pt) k)).denote,
      LayOK (aEnc ℓ Pt) (sLay ℓ Pt (.list (PB k)) h) l := by
  intro l
  have hL : LayOKList (aEnc ℓ Pt) (sLay ℓ Pt (PB k) h) l := by
    induction l with
    | nil => exact layOKList_nil _
    | cons a l ih =>
        exact layOKList_cons (by simpa [sLay, LayOK, aFrame] using pbytes_layOK ℓ Pt k a) ih
  simpa [sLay, LayOK] using hL

theorem keyIndRespLay_layOK (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (v : (keyIndRT (ℓ := ℓ) (Pt := Pt)).denote) :
    LayOK (aEnc ℓ Pt) (keyIndRespLay ℓ Pt) v := by
  have hTag : TagOK (aEnc ℓ Pt) (keyIndRespChain ℓ Pt) v := by
    unfold keyIndRespChain
    rcases v with ⟨⟩ | v
    · exact tagOK_mk_inl (by simp [LayOK])
    apply tagOK_mk_inr; rcases v with ⟨a, b⟩ | v
    · exact tagOK_mk_inl (by simp [LayOK, pbLay]; exact ⟨pbytes_layOK ℓ Pt 32 a, pbytes_layOK ℓ Pt 32 b⟩)
    apply tagOK_mk_inr; rcases v with pk | v
    · exact tagOK_mk_inl (by simpa [LayOK, pbLay] using pbytes_layOK ℓ Pt 32 pk)
    apply tagOK_mk_inr; rcases v with ⟨a, b⟩ | v
    · exact tagOK_mk_inl (by simp [LayOK, pbLay]; exact ⟨pbytes_layOK ℓ Pt 32 a, pbytes_layOK ℓ Pt 32 b⟩)
    apply tagOK_mk_inr; rcases v with ⟨ikB, spkId, spkB, spkSig, opkB?, pqspkId, pqspkB, pqspkSig⟩ | v
    · refine tagOK_mk_inl ?_
      simp only [bundleT, sLay, LayOK, aFrame, Option.getD_some]
      refine ⟨pbytes_layOK ℓ Pt 32 ikB, pu32_layOK ℓ Pt spkId, pbytes_layOK ℓ Pt 32 spkB,
        pbytes_layOK ℓ Pt 64 spkSig, ?_, pu32_layOK ℓ Pt pqspkId, pbytes_layOK ℓ Pt 1568 pqspkB,
        pbytes_layOK ℓ Pt 64 pqspkSig⟩
      rcases opkB? with _ | ⟨oid, opk⟩
      · exact layOK_opt_none _
      · refine layOK_opt_some ?_
        rw [LayOK]
        exact ⟨by simpa [LayOK] using pu32_layOK ℓ Pt oid,
          by simpa [LayOK] using pbytes_layOK ℓ Pt 32 opk⟩
    apply tagOK_mk_inr; rcases v with ⟨ikA, ekA, spkId, opkId?, pqspkId, kemCt⟩ | v
    · refine tagOK_mk_inl ?_
      simp only [hdrT, sLay, LayOK, aFrame, Option.getD_some]
      refine ⟨pbytes_layOK ℓ Pt 32 ikA, pbytes_layOK ℓ Pt 32 ekA, pu32_layOK ℓ Pt spkId, ?_,
        pu32_layOK ℓ Pt pqspkId, pbytes_layOK ℓ Pt 1568 kemCt⟩
      rcases opkId? with _ | oid
      · exact layOK_opt_none _
      · exact layOK_opt_some (by simpa [LayOK] using pu32_layOK ℓ Pt oid)
    apply tagOK_mk_inr; rcases v with ⟨⟨rk, ck, pk'⟩, ⟨ikA, ekA, spkId, opkId?, pqspkId, kemCt⟩⟩ | v
    · refine tagOK_mk_inl ?_
      simp only [drKeyT, hdrT, sLay, LayOK, aFrame, Option.getD_some]
      refine ⟨⟨pbytes_layOK ℓ Pt 32 rk, pbytes_layOK ℓ Pt 32 ck, pbytes_layOK ℓ Pt 32 pk'⟩,
        ⟨pbytes_layOK ℓ Pt 32 ikA, pbytes_layOK ℓ Pt 32 ekA, pu32_layOK ℓ Pt spkId, ?_,
          pu32_layOK ℓ Pt pqspkId, pbytes_layOK ℓ Pt 1568 kemCt⟩⟩
      rcases opkId? with _ | oid
      · exact layOK_opt_none _
      · exact layOK_opt_some (by simpa [LayOK] using pu32_layOK ℓ Pt oid)
    apply tagOK_mk_inr; rcases v with ⟨⟩ | v
    · exact tagOK_mk_inl (by simp [LayOK])
    apply tagOK_mk_inr; rcases v with ⟨rk, ck, pk'⟩ | v
    · refine tagOK_mk_inl ?_
      simp only [drKeyT, sLay, LayOK, aFrame, Option.getD_some]
      exact ⟨pbytes_layOK ℓ Pt 32 rk, pbytes_layOK ℓ Pt 32 ck, pbytes_layOK ℓ Pt 32 pk'⟩
    apply tagOK_mk_inr; rcases v with ⟨l1, l2, l3, l4⟩ | sk
    · refine tagOK_mk_inl ?_
      simp only [dhSecretsT, sLay, LayOK]
      exact ⟨by simpa [sLay, LayOK] using pbList_layOK ℓ Pt 32 (adm_noTbl _ rfl) l1,
        by simpa [sLay, LayOK] using pbList_layOK ℓ Pt 32 (adm_noTbl _ rfl) l2,
        by simpa [sLay, LayOK] using pbList_layOK ℓ Pt 32 (adm_noTbl _ rfl) l3,
        by simpa [sLay, LayOK] using pbList_layOK ℓ Pt 32 (adm_noTbl _ rfl) l4⟩
    · apply tagOK_mk_inr
      refine tagOK_mk_one ?_
      simp only [pbLay, LayOK]
      exact pbytes_layOK ℓ Pt 32 sk
  simpa [keyIndRespLay, LayOK] using hTag

theorem sLay_bundle_layEnc (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (h : (bundleT (ℓ := ℓ) (Pt := Pt)).NoTbl)
    (v : (bundleT (ℓ := ℓ) (Pt := Pt)).denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt bundleT h) v = BitCodec.encode (bundleOfV v) := by
  rw [sLay_layEnc bundleT h v]
  rcases v with ⟨ikB, spkId, spkB, spkSig, opkB?, pqspkId, pqspkB, pqspkSig⟩
  change Option (UInt32 × List UInt8) at opkB?
  dsimp only [bundleOfV, BitCodec.encode, SignalPqxdh.NativeCodecs.instBitCodecPreKeyBundleInput,
    SignalPqxdh.NativeCodecs.enc]
  simp only [List.append_assoc]

theorem sLay_hdr_layEnc (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (h : (hdrT (ℓ := ℓ) (Pt := Pt)).NoTbl)
    (v : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt hdrT h) v = BitCodec.encode (hdrOfV v) := by
  rw [sLay_layEnc hdrT h v]
  rcases v with ⟨ikA, ekA, spkId, opkId?, pqspkId, kemCt⟩
  change Option UInt32 at opkId?
  dsimp only [hdrOfV, BitCodec.encode, SignalPqxdh.NativeCodecs.instBitCodecHandshakeHdr,
    SignalPqxdh.NativeCodecs.enc]
  simp only [List.append_assoc]

theorem sLay_drKey_layEnc (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (h : (drKeyT (ℓ := ℓ) (Pt := Pt)).NoTbl)
    (v : (drKeyT (ℓ := ℓ) (Pt := Pt)).denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt drKeyT h) v = BitCodec.encode (drKeyOfV v) := by
  rw [sLay_layEnc drKeyT h v]
  rcases v with ⟨rk, ck, pk⟩
  dsimp only [drKeyOfV, BitCodec.encode, SignalPqxdh.NativeCodecs.instBitCodecDRKey,
    SignalPqxdh.NativeCodecs.enc]
  exact (List.append_assoc (BitCodec.encode rk) (BitCodec.encode ck) (BitCodec.encode pk)).symm

private theorem sLay_pbList_layEnc (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (k : ℕ+)
    (h : (Ty.list (PB (ℓ := ℓ) (Pt := Pt) k)).NoTbl) :
    ∀ l : List (List UInt8),
      layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.list (PB k)) h) l = BitCodec.encode l := by
  intro l
  exact sLay_layEnc (.list (PB k)) h l

theorem keyIndRespLay_layEnc (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (v : (keyIndRT (ℓ := ℓ) (Pt := Pt)).denote) :
    layEnc (aEnc ℓ Pt) (keyIndRespLay ℓ Pt) v = BitCodec.encode (keyIndRdec v) := by
  rw [keyIndRespLay, layEnc_tag]
  unfold keyIndRespChain
  rcases v with ⟨⟩ | v
  · rw [idx_inl, tagPay_inl]; simp [layEnc]; rfl
  rw [idx_inr, tagPay_inr]; rcases v with ⟨a, b⟩ | v
  · rw [idx_inl, tagPay_inl]
    simp only [layEnc, pbLay, aEnc, SigCodec.codec, keyIndRdec]
    exact (List.append_assoc (BitCodec.encode (1 : ℕ)) (BitCodec.encode a) (BitCodec.encode b)).symm
  rw [idx_inr, tagPay_inr]; rcases v with pk | v
  · rw [idx_inl, tagPay_inl]
    simp only [layEnc, pbLay, aEnc, SigCodec.codec, keyIndRdec]; rfl
  rw [idx_inr, tagPay_inr]; rcases v with ⟨a, b⟩ | v
  · rw [idx_inl, tagPay_inl]
    simp only [layEnc, pbLay, aEnc, SigCodec.codec, keyIndRdec]
    exact (List.append_assoc (BitCodec.encode (3 : ℕ)) (BitCodec.encode a) (BitCodec.encode b)).symm
  rw [idx_inr, tagPay_inr]; rcases v with bnd | v
  · rw [idx_inl, tagPay_inl, sLay_bundle_layEnc]; rfl
  rw [idx_inr, tagPay_inr]; rcases v with hdr | v
  · rw [idx_inl, tagPay_inl, sLay_hdr_layEnc]; rfl
  rw [idx_inr, tagPay_inr]; rcases v with ⟨dk, hdr⟩ | v
  · rw [idx_inl, tagPay_inl]
    simp only [layEnc, sLay_drKey_layEnc, sLay_hdr_layEnc, keyIndRdec]
    exact (List.append_assoc (BitCodec.encode (6 : ℕ)) (BitCodec.encode (drKeyOfV dk))
      (BitCodec.encode (hdrOfV hdr))).symm
  rw [idx_inr, tagPay_inr]; rcases v with ⟨⟩ | v
  · rw [idx_inl, tagPay_inl]; simp [layEnc]; rfl
  rw [idx_inr, tagPay_inr]; rcases v with dk | v
  · rw [idx_inl, tagPay_inl, sLay_drKey_layEnc]; rfl
  rw [idx_inr, tagPay_inr]; rcases v with ⟨l1, l2, l3, l4⟩ | sk
  · rw [idx_inl, tagPay_inl]
    simp only [dhSecretsT, sLay, layEnc]
    have h1 := sLay_pbList_layEnc ℓ Pt 32 (adm_noTbl _ rfl) l1
    have h2 := sLay_pbList_layEnc ℓ Pt 32 (adm_noTbl _ rfl) l2
    have h3 := sLay_pbList_layEnc ℓ Pt 32 (adm_noTbl _ rfl) l3
    have h4 := sLay_pbList_layEnc ℓ Pt 32 (adm_noTbl _ rfl) l4
    simp only [sLay, layEnc] at h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    dsimp only [TagLay.idx, keyIndRdec, BitCodec.encode,
      SignalPqxdh.NativeCodecs.instBitCodecKeyIndResponse, SignalPqxdh.NativeCodecs.enc]
    simp only [List.append_assoc]
  · rw [idx_inr, tagPay_inr, tagPay_one]
    simp only [TagLay.idx, layEnc, pbLay, aEnc, SigCodec.codec, keyIndRdec]; rfl

private def tagNoNatTag {S : Sig} : {t : Ty S} → TagLay t → Bool
  | _, .one L => layNoNatTag L
  | _, .cons L T => layNoNatTag L && tagNoNatTag T

private theorem valFitsW_of_tagNoNatTag {S : Sig} {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} :
    ∀ {t : Ty S} (T : TagLay t), tagNoNatTag T = true → ∀ (v : t.denote),
      Fits w (tagPay enc T v).length → ValFitsW w enc t v
  | _, .one L, h, v, hf =>
      valFitsW_of_layNoNatTag L h v (by rwa [tagPay_one] at hf)
  | _, .cons L T, h, .inl a, hf =>
      valFitsW_of_layNoNatTag L (Bool.and_eq_true_iff.1 h).1 a (by rwa [tagPay_inl L T a] at hf)
  | _, .cons L T, h, .inr b, hf =>
      valFitsW_of_tagNoNatTag T (Bool.and_eq_true_iff.1 h).2 b (by rwa [tagPay_inr L T b] at hf)

theorem keyIndRespLay_valFitsW (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (v : (keyIndRT (ℓ := ℓ) (Pt := Pt)).denote)
    (hf : Fits w (layEnc (aEnc ℓ Pt) (keyIndRespLay ℓ Pt) v).length) :
    ValFitsW w (aEnc ℓ Pt) keyIndRT v := by
  have hpay : Fits w (tagPay (aEnc ℓ Pt) (keyIndRespChain ℓ Pt) v).length :=
    fits_mono hf (by simp [keyIndRespLay, layEnc])
  exact valFitsW_of_tagNoNatTag (keyIndRespChain ℓ Pt) rfl v hpay

/-- Concrete `nwCode` deserializer block for `keyIndRespLay`. -/
@[expose] def keyIndRespDesCode (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w) (o : ℕ) :
    List (RAMInstr numRegs) :=
  nwCode (ndes w (aEnc ℓ Pt) (by omega) (keyIndRespLay ℓ Pt) (keyIndRespLay_layW ℓ w Pt hw4))
    regC regQ regX o

@[expose] def keyIndRespDesLen (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w) : ℕ :=
  8 + (ndes w (aEnc ℓ Pt) (by omega) (keyIndRespLay ℓ Pt) (keyIndRespLay_layW ℓ w Pt hw4)).len + 1

theorem keyIndRespDesCode_length (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w) (o : ℕ) :
    (keyIndRespDesCode ℓ w Pt hw4 o).length = keyIndRespDesLen ℓ w Pt hw4 :=
  nwCode_length _ _ _ _ _

theorem keyIndResp_desFOKN {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw4 : 4 ≤ w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (hc : BlockAt p o (keyIndRespDesCode ℓ w Pt hw4 o)) :
    DesFOKN (spec := spec) w M (aEnc ℓ Pt) p o (keyIndRespDesLen ℓ w Pt hw4) hb
      regC regQ regT regX (· = regFp) keyIndRT (ndesTD (keyIndRespLay ℓ Pt) w)
      (fun bs v => bs = BitCodec.encode (keyIndRdec v) ∧ Fits w bs.length) :=
  ndes_desFOKN' (keyIndRespLay ℓ Pt) (keyIndRespLay_layW ℓ w Pt hw4) (by omega) M p o hb
    regC regQ regT regX (· = regFp) _ nwRegs_regC_regQ regX_ne_regHp keep_regFp
    (fun _ v ⟨hbs, hf⟩ =>
      ⟨hbs.trans (keyIndRespLay_layEnc ℓ Pt v).symm,
       keyIndRespLay_layOK ℓ Pt v,
       keyIndRespLay_valFitsW ℓ w Pt v (by rw [keyIndRespLay_layEnc ℓ Pt v, ← hbs]; exact hf)⟩) hc

/-! ### 1.3 `SmallP N` and static code-length bounds for arbitrary `ndes` / `ntag` -/

/-- Largest literal constant appearing inside `cpFrame fr`. -/
@[expose] def frameMax : Frame → ℕ
  | .fixed k | .listFixed k => k
  | .seq f g => max (frameMax f) (frameMax g)

mutual

/-- Largest literal constant appearing inside `ndes` on `L`. -/
@[expose] def layFrameMax {S : Sig} : {t : Ty S} → Lay t → ℕ
  | _, .unit | _, .nat => 0
  | _, .bool => 1
  | _, .natFix k => max 1 k
  | _, .base _ fr => frameMax fr
  | _, .opt L | _, .list L => max 1 (layFrameMax L)
  | _, .prod L M => max (layFrameMax L) (layFrameMax M)
  | _, .sum L M => max 1 (max (layFrameMax L) (layFrameMax M))
  | _, .tag T => max 1 (tagFrameMax T)

@[expose] def tagFrameMax {S : Sig} : {t : Ty S} → TagLay t → ℕ
  | _, .one L => layFrameMax L
  | _, .cons L T => max (layFrameMax L) (tagFrameMax T)

end

mutual

/-- Closed static instruction length of `(ndes w enc hw L hL).len` (independent of `w`, `enc`,
`hw`, and `hL`). -/
@[expose] def ndesStaticLen {S : Sig} : {t : Ty S} → Lay t → ℕ
  | _, .unit => 1
  | _, .bool => 17
  | _, .nat => 49
  | _, .natFix _ => 17
  | _, .base _ fr => (cpFrameLen fr + 8) + 1
  | _, .opt L => 16 + ((5 + (ndesStaticLen L + 2)) + 2 + 1)
  | _, .prod L M => 6 + (ndesStaticLen L + (1 + (ndesStaticLen M + 2)))
  | _, .sum L M => 16 + ((7 + (ndesStaticLen M + 2)) + 2 + (7 + (ndesStaticLen L + 2)))
  | _, .list L => 9 + (16 + ((15 + (ndesStaticLen L + (3 + 16)) + 2) + 3))
  | _, .tag T => 48 + 1 + ntagStaticLen T

@[expose] def ntagStaticLen {S : Sig} : {t : Ty S} → TagLay t → ℕ
  | _, .one L => ndesStaticLen L
  | _, .cons L T => (8 + (ntagStaticLen T + 2)) + 2 + (7 + (ndesStaticLen L + 2))

end

mutual

theorem ndes_len_eq_static {S : Sig} {w : ℕ} (enc : (b : S.Base) → S.den b → List Bool)
    (hw : 0 < w) : ∀ {t : Ty S} (L : Lay t) (hL : LayW w L),
      (ndes w enc hw L hL).len = ndesStaticLen L
  | _, .unit, _ | _, .bool, _ | _, .nat, _ | _, .natFix _, _ | _, .base _ _, _ => rfl
  | _, .opt L, h => by
      change 16 + ((5 + ((ndes w enc hw L h).len + 2)) + 2 + 1) = ndesStaticLen (.opt L)
      rw [ndes_len_eq_static enc hw L h]; rfl
  | _, .prod L M, h => by
      change 6 + ((ndes w enc hw L h.1).len + (1 + ((ndes w enc hw M h.2).len + 2))) =
        ndesStaticLen (.prod L M)
      rw [ndes_len_eq_static enc hw L h.1, ndes_len_eq_static enc hw M h.2]; rfl
  | _, .sum L M, h => by
      change 16 + ((7 + ((ndes w enc hw M h.2).len + 2)) + 2 +
        (7 + ((ndes w enc hw L h.1).len + 2))) = ndesStaticLen (.sum L M)
      rw [ndes_len_eq_static enc hw L h.1, ndes_len_eq_static enc hw M h.2]; rfl
  | _, .list L, h => by
      change 9 + (16 + ((15 + ((ndes w enc hw L h).len + (3 + 16)) + 2) + 3)) =
        ndesStaticLen (.list L)
      rw [ndes_len_eq_static enc hw L h]; rfl
  | _, .tag T, h => by
      change 48 + 1 + (ntag w enc hw T h.2).len = ndesStaticLen (.tag T)
      rw [ntag_len_eq_static enc hw T h.2]; rfl

theorem ntag_len_eq_static {S : Sig} {w : ℕ} (enc : (b : S.Base) → S.den b → List Bool)
    (hw : 0 < w) : ∀ {t : Ty S} (T : TagLay t) (hT : TagW w T),
      (ntag w enc hw T hT).len = ntagStaticLen T
  | _, .one L, h => ndes_len_eq_static enc hw L h
  | _, .cons L T, h => by
      change (8 + ((ntag w enc hw T h.2).len + 2)) + 2 +
        (7 + ((ndes w enc hw L h.1).len + 2)) = ntagStaticLen (.cons L T)
      rw [ndes_len_eq_static enc hw L h.1, ntag_len_eq_static enc hw T h.2]; rfl

end

theorem sp_cpBit {N o : ℕ} (ho : o + 20 ≤ N) : SmallP N (cpBit o) := by
  unfold cpBit
  rw [smallP_append]
  exact ⟨sp_rdBit N rC rSB, sp_putBit regHp rI true (by simpa using ho)⟩

theorem sp_cpN {N o : ℕ} (ho : o + 23 ≤ N) : SmallP N (cpN o) := by
  unfold cpN
  refine sp_loopC (lB := 21) (by simp [cpBit_length]) ho ?_
  rw [smallP_append]
  exact ⟨sp_cpBit (by omega), by simp [SmallP, SmallF]⟩

theorem sp_cpFrame {N : ℕ} :
    ∀ (fr : Frame) (o : ℕ), frameMax fr ≤ N → o + cpFrameLen fr ≤ N → SmallP N (cpFrame fr o)
  | .fixed k, o, hk, ho => by
      simp only [frameMax] at hk
      simp only [cpFrameLen] at ho
      exact ⟨by simp [SmallF]; omega, sp_cpN (by omega)⟩
  | .listFixed k, o, hk, ho => by
      simp only [frameMax] at hk
      simp only [cpFrameLen] at ho
      unfold cpFrame
      rw [smallP_append]
      have hFlag : ∀ o', o' + 21 ≤ N →
          SmallP N (rdBit rC rSB ++ (.copy rN rT :: putD (o' + 9))) := fun o' ho' => by
        rw [smallP_append]
        exact ⟨sp_rdBit N rC rSB, trivial, sp_putBit regHp rI true (by simpa using by omega)⟩
      refine ⟨hFlag o (by omega), ?_⟩
      refine sp_loopC (lB := 45)
        (by simp [cpN_length, putBit_length, rdBit])
        (by simp [putBit_length, rdBit]; omega) ?_
      rw [smallP_append]
      exact ⟨⟨by simp [SmallF]; omega, sp_cpN (by simp [putBit_length, rdBit]; omega)⟩,
        hFlag _ (by simp [cpN_length, putBit_length, rdBit]; omega)⟩
  | .seq f g, o, hk, ho => by
      simp only [frameMax] at hk
      simp only [cpFrameLen] at ho
      unfold cpFrame
      rw [smallP_append, cpFrame_length]
      exact ⟨sp_cpFrame f o (le_trans (Nat.le_max_left _ _) hk) (by omega),
        sp_cpFrame g (o + cpFrameLen f) (le_trans (Nat.le_max_right _ _) hk) (by omega)⟩

theorem sp_rdBase {N o : ℕ} (fr : Frame) (hfr : frameMax fr ≤ N)
    (ho : o + ((cpFrameLen fr + 8) + 1) ≤ N) : SmallP N (rdBase fr o) := by
  unfold rdBase
  refine ⟨by simp [SmallF], ?_⟩
  rw [smallP_append]
  exact ⟨sp_cpFrame fr (o + 1) hfr (by omega), by simp [baseFin, SmallP, SmallF]⟩

theorem sp_rdFix {N k o : ℕ} (hk : k ≤ N) (ho : o + 16 ≤ N) : SmallP N (rdFix k o) := by
  unfold rdFix
  rw [smallP_append]
  refine ⟨by simp [SmallP, SmallF]; omega, ?_⟩
  refine sp_loopC (lB := 11) (by simp [rdBit]) (by omega) ?_
  rw [smallP_append]
  exact ⟨sp_rdBit N rC rSB, by simp [SmallP, SmallF]⟩

theorem sp_rdNat {N o : ℕ} (ho : o + 48 ≤ N) : SmallP N (rdNat o) := by
  unfold rdNat
  simp only [smallP_append]
  refine ⟨⟨⟨by simp [maxCode, SmallP, SmallF], by simp [SmallP, SmallF]⟩,
    sp_rdBit N rC rSB⟩, ?_, sp_rdBit N rC rSB⟩
  refine sp_loopC (lB := 24)
    (by simp [rdNatBody, iteC, rdBit])
    (by omega) ?_
  unfold rdNatBody
  rw [smallP_append]
  refine ⟨sp_rdBit N rC rSB, ?_⟩
  rw [smallP_append]
  refine ⟨sp_iteC (lE := 3) (lT := 2) (by simp [iteC]) rfl (by omega) ?_
    (by simp [SmallP, SmallF]), ⟨trivial, sp_rdBit N rC rSB⟩⟩
  exact sp_iteC (lE := 1) (lT := 0) rfl rfl (by omega) (by simp [SmallP, SmallF]) trivial

mutual

theorem sp_ndes_all {S : Sig} {w N : ℕ} (enc : (b : S.Base) → S.den b → List Bool)
    (hw : 0 < w) :
    ∀ {t : Ty S} (L : Lay t) (hL : LayW w L) (o : ℕ),
      layFrameMax L ≤ N → o + (ndes w enc hw L hL).len ≤ N →
        SmallP N ((ndes w enc hw L hL).code o)
  | _, .unit, _, _, _, _ => by simp [ndes, ndesUnit, SmallP, SmallF]
  | _, .bool, _, o, hf, ho => by
      simp only [layFrameMax] at hf
      simp only [ndes, ndesBool, smallP_append] at ho ⊢
      exact ⟨sp_rdFix hf (by omega), by simp [SmallP, SmallF]⟩
  | _, .nat, _, o, _, ho => by
      simp only [ndes, ndesNat, smallP_append] at ho ⊢
      exact ⟨sp_rdNat (by omega), by simp [SmallP, SmallF]⟩
  | _, .natFix k, hL, o, hf, ho => by
      simp only [layFrameMax] at hf
      simp only [ndes, ndesFix, smallP_append] at ho ⊢
      exact ⟨sp_rdFix (le_trans (Nat.le_max_right _ _) hf) (by omega),
        by simp [SmallP, SmallF]⟩
  | _, .base b fr, _, o, hf, ho => by
      simp only [ndes, ndesBase, rdBase_length, smallP_append] at ho ⊢
      exact ⟨sp_rdBase fr hf (by omega), by simp [SmallP, SmallF]⟩
  | _, .opt L, hL, o, hf, ho => by
      simp only [layFrameMax] at hf
      have h1 : 1 ≤ N := le_trans (Nat.le_max_left _ _) hf
      have hfL : layFrameMax L ≤ N := le_trans (Nat.le_max_right _ _) hf
      simp only [ndes, ndesOpt] at ho ⊢
      unfold ndesOptCode
      rw [smallP_append]
      refine ⟨sp_rdFix h1 (by omega), ?_⟩
      refine sp_iteC (lE := 5 + ((ndes w enc hw L hL).len + 2)) (lT := 1)
        (by simp [desOptArmP, desRestoreR, (ndes w enc hw L hL).code_length]; omega) rfl
        (by omega) ?_ (by simp [SmallP, SmallF])
      simp only [smallP_append]
      exact ⟨by simp [desOptArmP, SmallP, SmallF],
        sp_ndes_all enc hw L hL _ hfL (by omega),
        by simp [desRestoreR, SmallP, SmallF]⟩
  | _, .prod L M, hL, o, hf, ho => by
      simp only [layFrameMax] at hf
      have hfL : layFrameMax L ≤ N := le_trans (Nat.le_max_left _ _) hf
      have hfM : layFrameMax M ≤ N := le_trans (Nat.le_max_right _ _) hf
      simp only [ndes, ndesProd, smallP_append] at ho ⊢
      refine ⟨by simp [desProdP1, SmallP, SmallF],
        sp_ndes_all enc hw L hL.1 _ hfL (by omega),
        by simp [desProdP2, SmallP, SmallF],
        sp_ndes_all enc hw M hL.2 _ hfM (by omega),
        by simp [desRestoreR, SmallP, SmallF]⟩
  | _, .sum L M, hL, o, hf, ho => by
      simp only [layFrameMax] at hf
      have h1 : 1 ≤ N := le_trans (Nat.le_max_left _ _) hf
      have hfLM := le_trans (Nat.le_max_right _ _) hf
      have hfL : layFrameMax L ≤ N := le_trans (Nat.le_max_left _ _) hfLM
      have hfM : layFrameMax M ≤ N := le_trans (Nat.le_max_right _ _) hfLM
      simp only [ndes, ndesSum] at ho ⊢
      unfold ndesSumCode
      rw [smallP_append]
      refine ⟨sp_rdFix h1 (by omega), ?_⟩
      refine sp_iteC (lE := 7 + ((ndes w enc hw M hL.2).len + 2))
        (lT := 7 + ((ndes w enc hw L hL.1).len + 2))
        (by simp [desSumArmP, desRestoreR, (ndes w enc hw M hL.2).code_length]; omega)
        (by simp [desSumArmP, desRestoreR, (ndes w enc hw L hL.1).code_length]; omega)
        (by omega) ?_ ?_
      · simp only [smallP_append]
        exact ⟨by simp [desSumArmP, SmallP, SmallF],
          sp_ndes_all enc hw M hL.2 _ hfM (by omega),
          by simp [desRestoreR, SmallP, SmallF]⟩
      · simp only [smallP_append]
        exact ⟨by simp [desSumArmP, SmallP, SmallF],
          sp_ndes_all enc hw L hL.1 _ hfL (by omega),
          by simp [desRestoreR, SmallP, SmallF]⟩
  | _, .list L, hL, o, hf, ho => by
      simp only [layFrameMax] at hf
      have h1 : 1 ≤ N := le_trans (Nat.le_max_left _ _) hf
      have hfL : layFrameMax L ≤ N := le_trans (Nat.le_max_right _ _) hf
      simp only [ndes, ndesList] at ho ⊢
      unfold ndesListCode
      simp only [smallP_append]
      refine ⟨by simp [nlPre, SmallP, SmallF], sp_rdFix h1 (by omega), ?_⟩
      refine ⟨by simp [SmallF]; omega, ?_⟩
      simp only [smallP_append]
      refine ⟨by simp [nlB1, SmallP, SmallF],
        sp_ndes_all enc hw L hL _ hfL (by omega),
        by simp [nlB2, SmallP, SmallF],
        sp_rdFix h1 (by omega),
        ⟨by simp [SmallF]; omega, by simp [nlB2, SmallP, SmallF]⟩⟩
  | _, .tag T, hL, o, hf, ho => by
      simp only [layFrameMax] at hf
      have hfT : tagFrameMax T ≤ N := le_trans (Nat.le_max_right _ _) hf
      simp only [ndes, ndesTag] at ho ⊢
      unfold ndesTagCode
      simp only [smallP_append]
      exact ⟨sp_rdNat (by omega), by simp [SmallP, SmallF],
        sp_ntag_all enc hw T hL.2 _ hfT (by omega)⟩

theorem sp_ntag_all {S : Sig} {w N : ℕ} (enc : (b : S.Base) → S.den b → List Bool)
    (hw : 0 < w) :
    ∀ {t : Ty S} (T : TagLay t) (hT : TagW w T) (o : ℕ),
      tagFrameMax T ≤ N → o + (ntag w enc hw T hT).len ≤ N →
        SmallP N ((ntag w enc hw T hT).code o)
  | _, .one L, hT, o, hf, ho => sp_ndes_all enc hw L hT o hf ho
  | _, .cons L T, hT, o, hf, ho => by
      simp only [tagFrameMax] at hf
      have hfL : layFrameMax L ≤ N := le_trans (Nat.le_max_left _ _) hf
      have hfT : tagFrameMax T ≤ N := le_trans (Nat.le_max_right _ _) hf
      simp only [ntag, ntagCons] at ho ⊢
      unfold ntagConsCode
      refine sp_iteC (lE := 8 + ((ntag w enc hw T hT.2).len + 2))
        (lT := 7 + ((ndes w enc hw L hT.1).len + 2))
        (by simp [ntagP, desSumArmP, desRestoreR, (ntag w enc hw T hT.2).code_length]; omega)
        (by simp [desSumArmP, desRestoreR, (ndes w enc hw L hT.1).code_length]; omega)
        (by omega) ?_ ?_
      · simp only [smallP_append]
        exact ⟨by simp [ntagP, desSumArmP, SmallP, SmallF],
          sp_ntag_all enc hw T hT.2 _ hfT (by omega),
          by simp [desRestoreR, SmallP, SmallF]⟩
      · simp only [smallP_append]
        exact ⟨by simp [desSumArmP, SmallP, SmallF],
          sp_ndes_all enc hw L hT.1 _ hfL (by omega),
          by simp [desRestoreR, SmallP, SmallF]⟩

end

theorem sp_nwCode {S : Sig} {w N : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} {L : Lay t} (D : NDesI w enc L) (inp off dstR : Fin numRegs) (o : ℕ)
    (h1 : 1 ≤ N) (hw : w ≤ N) (_ho : o + (8 + D.len + 1) ≤ N)
    (hD : SmallP N (D.code (o + 8))) :
    SmallP N (nwCode D inp off dstR o) := by
  unfold nwCode
  simp only [smallP_append]
  refine ⟨?_, hD, by simp [SmallP, SmallF]⟩
  simp only [nwP, SmallP, SmallF, true_and, and_true]
  omega

/-! ## 2. Custom `.cr` tail deserializer (`optBaseTailDesCode`), `.dl`/`.ij` guard, and `NSerS` -/

/-! ### 2.1 Tail-copy native deserializer for `.opt (.base .ghostSt)` (`.cr` on `prefixLiftIface`) -/

@[expose] def optBasePre (w : ℕ) : List (RAMInstr numRegs) :=
  .copy rD regT :: (nwP w regC regQ ++ rdBit rC rSB)

@[expose] def optBaseSomeTail : List (RAMInstr numRegs) :=
  [.store regHp rN, .copy regX regHp, .bin .add regHp regHp rONE]

@[expose] def optBaseSomeArm (o : ℕ) : List (RAMInstr numRegs) :=
  [.bin .sub rN rD rONE, .const rI 0] ++ (cpN (o + 2) ++ (baseFin ++ optBaseSomeTail))

/-- Direct `DesFOKN` deserializer block for `.opt (.base b)` where `enc b v = BitCodec.encode v`:
reads the 1-bit `Option` tag (`false ↦ 0`, `true ↦ copy the remaining |bs| - 1 bits into a fresh
heap blob and wrap in a 1-word Option cell`). -/
@[expose] def optBaseTailDesCode (w o : ℕ) : List (RAMInstr numRegs) :=
  optBasePre w ++ iteC (.eq rT rZ) (o + 17) optBaseSomeArm (fun _ => [.const regX 0])

@[expose] def optBaseTailDesLen : ℕ := 55

@[expose] def optBaseTailTD (w m : ℕ) : ℕ := 32 * m + 2 * w + 64

theorem optBaseTailTD_mono (w : ℕ) : Monotone (optBaseTailTD w) := by
  intro a b hab; unfold optBaseTailTD; omega

theorem optBaseSomeArm_length (o : ℕ) : (optBaseSomeArm o).length = 35 := by
  simp [optBaseSomeArm, cpN_length, baseFin, optBaseSomeTail]

theorem optBaseTailDesCode_length (w o : ℕ) :
    (optBaseTailDesCode w o).length = optBaseTailDesLen := by
  simp [optBaseTailDesCode, optBasePre, nwP_length, rdBit, iteC, optBaseSomeArm_length,
    optBaseTailDesLen]

theorem qfree_optBaseTailDesCode (w o : ℕ) : QFree (optBaseTailDesCode w o) := by
  unfold optBaseTailDesCode optBasePre
  have h1 : QFree ([.copy rD regT] ++ (nwP w regC regQ ++ rdBit rC rSB)) :=
    (qfree_lit rfl).append ((qfree_nwP w regC regQ).append (qfree_lit rfl))
  refine h1.append ?_
  refine qfree_iteC _ _ _ _ (fun o' => ?_) (fun _ => qfree_lit rfl)
  unfold optBaseSomeArm
  have hcp : QFree (cpN (o' + 2)) :=
    fun i hi => qfree_cpFrame (.fixed 0) (o' + 1) i (List.mem_cons_of_mem _ hi)
  exact (qfree_lit rfl).append (hcp.append ((qfree_lit rfl).append (qfree_lit rfl)))

theorem sp_optBaseTailDesCode {w N o : ℕ} (h1 : 1 ≤ N) (hw : w ≤ N) (ho : o + 55 ≤ N) :
    SmallP N (optBaseTailDesCode w o) := by
  unfold optBaseTailDesCode optBasePre
  rw [smallP_append]
  refine ⟨⟨trivial, ?_⟩, ?_⟩
  · rw [smallP_append]
    exact ⟨by simp only [nwP, SmallP, SmallF, true_and, and_true]; omega, sp_rdBit N rC rSB⟩
  · refine sp_iteC (lE := 35) (lT := 1) (optBaseSomeArm_length _) rfl (by omega) ?_
      (by simp [SmallP, SmallF])
    unfold optBaseSomeArm
    simp only [smallP_append]
    exact ⟨by simp [SmallP, SmallF], sp_cpN (by omega),
      by simp [baseFin, SmallP, SmallF], by simp [optBaseSomeTail, SmallP, SmallF]⟩

private theorem div_lt_wordsFor_of_pos {w a m : ℕ} (hw : 0 < w) (hm : 0 < m) :
    a / w < wordsFor w (a + m) := by
  have h1 : w * (a / w + 1) ≤ a + m + w - 1 := by
    have := Nat.div_add_mod a w
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have h2 := Nat.div_le_div_right (c := w) h1
  rw [Nat.mul_div_right _ hw] at h2
  unfold wordsFor
  simp only [show w ≠ 0 by omega, ↓reduceIte]
  omega

private theorem optBaseTail_detBT {S : Sig} {w : ℕ} (hw : 0 < w)
    (enc : (b : S.Base) → S.den b → List Bool) (b : S.Base)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (hc : BlockAt p o (optBaseTailDesCode w o))
    (pre bs : List Bool) (v : (Ty.opt (Ty.base b)).denote)
    (hbs : bs = match v with | none => [false] | some a => true :: enc b a) :
    ∃ g, DetBT (spec := spec) w M p o optBaseTailDesLen
      (DesFPreN w hb regC regQ regT (optBaseTailTD w bs.length) pre bs) g
      (fun c e =>
        Repr w enc hb (e.data.regs regHp) e.data.mem (.opt (.base b)) v (e.data.regs regX) ∧
        c.data.regs regHp ≤ e.data.regs regHp ∧
        e.data.regs regHp ≤ c.data.regs regHp + optBaseTailTD w bs.length ∧
        (∀ a < c.data.regs regHp, e.data.mem a = c.data.mem a) ∧
        e.data.regs regFp = c.data.regs regFp)
      (optBaseTailTD w bs.length)
      (fun c => c.data.regs regHp + optBaseTailTD w bs.length) := by
  subst hbs
  have hplen : ∀ xs : List Bool, (packBits w xs).length = wordsFor w xs.length :=
    fun xs => Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_length hw xs
  set bsV : List Bool := match v with | none => [false] | some a => true :: enc b a
  set tD0 : ℕ := optBaseTailTD w bsV.length
  have hbsPos : 0 < bsV.length := by cases v <;> simp [bsV]
  obtain ⟨hbPre, hbIte⟩ := blockAt_app hc (by simp [optBasePre, nwP_length, rdBit] :
    (optBasePre w).length = 17)
  obtain ⟨hbr, hj, hbSome, hbNone⟩ := iteC_parts (cnd := .eq rT rZ) (o := o + 17)
    (E := optBaseSomeArm) (T := fun _ => [.const regX 0]) hbIte
  rw [optBaseSomeArm_length] at hbr hj hbNone
  refine detBT_point _ _ _ (fun c0 _ hpre0 => ?_)
  obtain ⟨hoff, hinL, hW, hin, _, _, hfit⟩ := hpre0
  rw [hplen, List.length_append] at hin
  let B₀ := c0.data.regs regHp + tD0
  have hdiv := div_le_wordsFor (w := w) (pre.length + bsV.length)
  have hsp := div_split hw pre.length bsV.length
  have hmod := Nat.mod_lt pre.length hw
  have hdivLt : pre.length / w < wordsFor w (pre.length + bsV.length) :=
    div_lt_wordsFor_of_pos hw hbsPos
  let c1 := exec (.copy rD regT) c0
  let c2 := execs (nwP w regC regQ) c1
  obtain ⟨m2, rWR2, rONE2, rZ2, rC2, rSB2, _, rHp2, r2o⟩ :=
    nwP_facts (w := w) nwRegs_regC_regQ c1
  obtain ⟨m3, hT3, rSB3, r3o⟩ := rdBit_data c2 rONE2 rWR2
  have hPreSafe : SafeAll w (optBasePre w) c0 := by
    have hnwS : SafeAll w (nwP w regC regQ) c1 :=
      nwP_safe hw nwRegs_regC_regQ c1
        (by change Fits w (c0.data.regs regC + c0.data.regs regQ / w); rw [hoff]
            exact fits_mono hfit (by dsimp only [tD0, optBaseTailTD]; omega))
        (by change Fits w (c0.data.regs regHp + 2)
            exact fits_mono hfit (by dsimp only [tD0, optBaseTailTD]; omega))
    have hrdS : SafeAll w (rdBit rC rSB) c2 :=
      rdBit_safe c2 hw rONE2 rWR2 (by
        rw [rC2, rSB2]
        change Fits w (c0.data.regs regC + c0.data.regs regQ / w + c0.data.regs regQ % w + 1)
        rw [hoff]; exact fits_mono hfit (by dsimp only [tD0, optBaseTailTD]; omega))
    unfold optBasePre
    change Safe w (.copy rD regT) c0 ∧ SafeAll w (nwP w regC regQ ++ rdBit rC rSB) c1
    rw [safeAll_append]; exact ⟨trivial, hnwS, hrdS⟩
  have hPreTch : InstrsTouchedBelow B₀ (optBasePre w) c0 := by
    unfold optBasePre
    change InstrTouchedBelow B₀ (.copy rD regT) c0 ∧
      InstrsTouchedBelow B₀ (nwP w regC regQ ++ rdBit rC rSB) c1
    refine ⟨trivial, ?_⟩
    rw [instrsTouchedBelow_append]
    refine ⟨by simp [nwP, InstrsTouchedBelow, InstrTouchedBelow], rdBit_instrsTouchedBelow_rC rWR2 ?_⟩
    rw [rC2, rSB2]
    change c0.data.regs regC + c0.data.regs regQ / w + c0.data.regs regQ % w / w < B₀
    rw [hoff, Nat.div_eq_of_lt hmod]; dsimp only [B₀, tD0, optBaseTailTD]; omega
  have hPreBT : DetBT (spec := spec) w M p o 17 (fun c => c = c0) (execs (optBasePre w))
      (fun _ _ => True) 17 (fun _ => B₀) :=
    DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p) (optBasePre w) o hbPre
      (Pre := fun c => c = c0) (B := fun _ => B₀)
      (fun c ec => ec ▸ hPreSafe) (fun c ec => ec ▸ hPreTch)) rfl
  let dPre := execs (optBasePre w) c0
  have hd0M : dPre.data.mem = c0.data.mem := by
    change (execs (rdBit rC rSB) c2).data.mem = c0.data.mem; rw [m3, m2]; rfl
  have hd0Z : dPre.data.regs rZ = 0 := by
    change (execs (rdBit rC rSB) c2).data.regs rZ = 0
    rw [r3o rZ (by decide) (by decide) (by decide), rZ2]
  have hd0Hp : dPre.data.regs regHp = c0.data.regs regHp + 2 := by
    change (execs (rdBit rC rSB) c2).data.regs regHp = _
    rw [r3o regHp (by decide) (by decide) (by decide), rHp2]; rfl
  have hd0Fp : dPre.data.regs regFp = c0.data.regs regFp := by
    change (execs (rdBit rC rSB) c2).data.regs regFp = _
    rw [r3o regFp (by decide) (by decide) (by decide),
      r2o regFp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)]; rfl
  cases v with
  | none =>
      have hbits : BitsAt w c2.data.mem (c2.data.regs rC) (c2.data.regs rSB) [false] := by
        rw [m2, rC2, rSB2]
        change BitsAt w c0.data.mem (c0.data.regs regC + c0.data.regs regQ / w)
          (c0.data.regs regQ % w) [false]
        rw [hoff]; exact bitsAt_norm hw (bitsAt_of_packBits_append hw hW)
      have hb0 := hbits 0 (by simp); simp only [Nat.add_zero] at hb0
      have hT0 : dPre.data.regs rT = 0 := by
        change (execs (rdBit rC rSB) c2).data.regs rT = 0; rw [hT3, hb0]; rfl
      have hNoneBT := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
        [.const regX 0] _ hbNone (Pre := fun _ => True) (B := fun _ => B₀)
        (fun _ _ => by simp [SafeAll, Safe, Fits])
        (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 1)
      have hIte := DetBT.len_eq (detBT_ite_true (.eq rT rZ) (Pre := fun d => d = dPre)
        (B := fun _ => B₀) hbr hj hNoneBT
        (fun d _ hd => by subst hd; simp [condHolds, hT0, hd0Z])
        (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)) (by rfl : 35 + 2 + 1 = 38)
      have hAll := DetBT.len_eq (detBT_seq hPreBT hIte (fun c _ ec _ => by subst ec; rfl)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 17 + 38 = optBaseTailDesLen)
      refine ⟨_, hAll.mono (fun _ e => e) (fun c _ hc _ => ?_) (fun _ _ _ => le_rfl)
        (by simp [tD0, optBaseTailTD, bsV])⟩
      cases hc.symm; intro _
      let cEnd := execs [.const regX 0] (goto dPre (o + 17 + 35 + 2))
      have hcEndX : cEnd.data.regs regX = 0 := by simp [cEnd, exec, goto_data]
      have hcEndHp : cEnd.data.regs regHp = c0.data.regs regHp + 2 := by
        simp [cEnd, exec, goto_data, Function.update_of_ne regX_ne_regHp.symm, hd0Hp]
      have hcEndFp : cEnd.data.regs regFp = c0.data.regs regFp := by
        simp [cEnd, exec, goto_data, show regFp ≠ regX by decide, hd0Fp]
      have hcEndM : cEnd.data.mem = c0.data.mem := by simp [cEnd, exec, goto_data, hd0M]
      exact ⟨by rw [hcEndX]; trivial, by rw [hcEndHp]; omega,
        by rw [hcEndHp]; simp [optBaseTailTD, tD0, bsV], fun _ _ => by rw [hcEndM], hcEndFp⟩
  | some val =>
      let pay := enc b val
      have hbsLen : bsV.length = pay.length + 1 := by simp [bsV, pay]
      have hwfLe : wordsFor w pay.length ≤ pay.length := wordsFor_le_self hw pay.length
      have hbS0 : BlockAt p (o + 17 + 1) (optBaseSomeArm (o + 17 + 1)) := hbSome
      obtain ⟨hbInit, hbRest1⟩ := blockAt_app (b₁ := [.bin .sub rN rD rONE, .const rI 0]) hbS0 rfl
      rw [show ([RAMInstr.bin .sub rN rD rONE, .const rI 0] : List (RAMInstr numRegs)).length = 2
        from rfl] at hbRest1
      obtain ⟨hbCpN, hbRest2⟩ := blockAt_app hbRest1 (cpN_length (o + 17 + 1 + 2))
      obtain ⟨hbFin, hbTail⟩ := blockAt_app (b₁ := baseFin) hbRest2 rfl
      rw [show baseFin.length = 7 by simp [baseFin]] at hbTail
      have hd0D : dPre.data.regs rD = bsV.length := by
        change (execs (rdBit rC rSB) c2).data.regs rD = bsV.length
        rw [r3o rD (by decide) (by decide) (by decide),
          r2o rD (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)]; exact hinL
      have hd01 : dPre.data.regs rONE = 1 := by
        change (execs (rdBit rC rSB) c2).data.regs rONE = 1
        rw [r3o rONE (by decide) (by decide) (by decide), rONE2]
      have hd0W : dPre.data.regs rWR = w := by
        change (execs (rdBit rC rSB) c2).data.regs rWR = w
        rw [r3o rWR (by decide) (by decide) (by decide), rWR2]
      have hd0C : dPre.data.regs rC = c0.data.regs regC + pre.length / w := by
        change (execs (rdBit rC rSB) c2).data.regs rC = _
        rw [r3o rC (by decide) (by decide) (by decide), rC2]; exact congrArg (_ + · / w) hoff
      have hd0SB : dPre.data.regs rSB = pre.length % w + 1 := by
        change (execs (rdBit rC rSB) c2).data.regs rSB = _
        rw [rSB3, rSB2]; exact congrArg (· % w + 1) hoff
      have hbitsFull : BitsAt w c0.data.mem (c0.data.regs regC + pre.length / w)
          (pre.length % w) ([true] ++ pay) :=
        bitsAt_norm hw (bitsAt_of_packBits_append hw hW)
      have hT_one : dPre.data.regs rT = 1 := by
        have hb0 := hbitsFull 0 (by simp); simp only [Nat.add_zero] at hb0
        change (execs (rdBit rC rSB) c2).data.regs rT = 1
        rw [hT3, show c2.data.mem = c0.data.mem from m2, rC2, rSB2]
        change (if (c0.data.mem (c0.data.regs regC + c0.data.regs regQ / w +
            c0.data.regs regQ % w / w)).testBit (c0.data.regs regQ % w % w) then 1 else 0) = 1
        rw [hoff, hb0]; rfl
      let d0 := goto dPre (o + 17 + 1)
      let d1 := execs [.bin .sub rN rD rONE, .const rI 0] d0
      have hd1R : ∀ i, i ≠ rI → i ≠ rN → d1.data.regs i = dPre.data.regs i :=
        fun i hi1 hi2 => by simp [d1, d0, goto_data, exec, hi1, hi2]
      have hd1Hp : d1.data.regs regHp = c0.data.regs regHp + 2 :=
        (hd1R regHp (by decide) (by decide)).trans hd0Hp
      have hd1Fp : d1.data.regs regFp = c0.data.regs regFp :=
        (hd1R regFp (by decide) (by decide)).trans hd0Fp
      have hd1M : d1.data.mem = c0.data.mem := by simp [d1, d0, goto_data, exec, hd0M]
      have hbitsPay : BitsAt w d0.data.mem (d0.data.regs rC) (d0.data.regs rSB) pay := by
        simp only [d0, goto_data, hd0M, hd0C, hd0SB]; exact (bitsAt_append.1 hbitsFull).2
      have hEnv : Env w pay d1.data := by
        refine ⟨hw, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hd1R rONE (by decide) (by decide)]; exact hd01
        · rw [hd1R rZ (by decide) (by decide)]; exact hd0Z
        · rw [hd1R rWR (by decide) (by decide)]; exact hd0W
        · rw [hd1R rC (by decide) (by decide), hd1R rSB (by decide) (by decide)]
          simpa [d1, d0, goto_data, exec] using hbitsPay
        · rw [hd1R rC (by decide) (by decide), hd1R rSB (by decide) (by decide), hd0C, hd0SB]
          exact fits_mono hfit (by
            have := Nat.div_le_div_right (c := w) (Nat.le_add_right pre.length bsV.length)
            dsimp only [tD0, optBaseTailTD]; omega)
        · rw [hd1R rC (by decide) (by decide), hd1R rSB (by decide) (by decide),
            hd1R regHp (by decide) (by decide), hd0C, hd0SB, hd0Hp]
          have : pre.length / w + (pre.length % w + 1 + pay.length) / w =
              (pre.length + bsV.length) / w := by
            rw [show pre.length % w + 1 + pay.length = pre.length % w + bsV.length by omega]; exact hsp
          omega
        · rw [hd1R regHp (by decide) (by decide), hd0Hp]
          exact fits_mono hfit (by dsimp only [tD0, optBaseTailTD]; omega)
      have hABT := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
        [.bin .sub rN rD rONE, .const rI 0] (o + 17 + 1) hbInit
        (Pre := fun d => d = d0) (B := fun _ => B₀)
        (fun d hd => by
          subst hd
          have h0 : Fits w 0 := Nat.two_pow_pos w
          have hsub : Fits w (bsV.length - 1) :=
            fits_mono hfit (by dsimp only [tD0, optBaseTailTD]; omega)
          simp [d0, goto_data, SafeAll, Safe, exec, RAMBinOp.eval, hd0D, hd01, hsub, h0])
        (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 2)
      obtain ⟨gCp, hCp0⟩ := cpN_detBT (spec := spec) (M := M) (p := p) hEnv 0 pay.length
        (by omega) (o + 17 + 1 + 2) hbCpN
      have hCpBT := DetBT.len_eq (hCp0.mono
        (Pre' := fun d => d = d1) (Q' := fun _ c' => CpSt w pay d1.data (0 + pay.length) c')
        (B' := fun _ => B₀)
        (fun d hd => by
          subst hd
          refine ⟨⟨Nat.zero_le _, by simp [d1, exec], by simp [d1, exec], ?_, ?_⟩, ?_⟩
          · simp [d1, packBits_nil, writeWords_nil]
          · intro _ _ _ _ _ _ _; rfl
          · simp [d1, d0, goto_data, exec, RAMBinOp.eval, hd0D, hd01, hbsLen])
        (fun _ _ _ hq => hq)
        (fun _ _ _ => by rw [hd1Hp]; dsimp only [B₀, tD0, optBaseTailTD]; omega)
        le_rfl) (cpN_length (o + 17 + 1 + 2))
      have hFinBT := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
        baseFin _ hbFin (Pre := CpSt w pay d1.data (0 + pay.length)) (B := fun _ => B₀)
        (fun d hcp => by
          rw [Nat.zero_add] at hcp; obtain ⟨h1', _, hw', _, hH⟩ := cp_regs hEnv hcp
          exact (baseFin_data d hw h1' hw'
            (by rw [hcp.2.1]; exact fits_mono hfit (by dsimp only [tD0, optBaseTailTD]; omega))
            (by rw [hcp.2.1, hH, hd1Hp]; exact fits_mono hfit (by dsimp only [tD0, optBaseTailTD]; omega))).1)
        (fun d hcp => by
          rw [Nat.zero_add] at hcp; obtain ⟨h1', _, _, _, hH⟩ := cp_regs hEnv hcp
          simp +decide [baseFin, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
            RAMBinOp.eval, h1', hH, hd1Hp]
          dsimp only [B₀, tD0, optBaseTailTD]; omega))
        (by simp [baseFin] : baseFin.length = 7)
      have hTailBT := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
        optBaseSomeTail _ hbTail
        (Pre := fun d => d.data.regs rONE = 1 ∧
          d.data.regs regHp = c0.data.regs regHp + 2 + 1 + wordsFor w pay.length)
        (B := fun _ => B₀)
        (fun d ⟨h1'', hHp''⟩ => by
          have hHpF : Fits w (d.data.regs regHp + 1) := by
            rw [hHp'']; exact fits_mono hfit (by dsimp only [tD0, optBaseTailTD]; omega)
          dsimp only [optBaseSomeTail, SafeAll, Safe, exec]
          refine ⟨trivial, trivial, ?_, trivial⟩
          simp [Function.update_of_ne regX_ne_regHp.symm,
            Function.update_of_ne (by decide : rONE ≠ regX), RAMBinOp.eval, h1'', hHpF])
        (fun d ⟨_, hHp''⟩ => by
          simp only [optBaseSomeTail, InstrsTouchedBelow, InstrTouchedBelow, hHp'', and_true]
          dsimp only [B₀, tD0, optBaseTailTD]; omega)) (rfl : _ = 3)
      have hS12 := detBT_seq hABT hCpBT (fun d _ hd _ => by subst hd; rfl)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      have hS123 := detBT_seq hS12 hFinBT (fun _ _ _ ⟨_, hcp⟩ => hcp)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      have hS1234 := detBT_seq hS123 hTailBT
        (fun c _ hc ⟨⟨_, hcp⟩, _⟩ => by
          subst hc; rw [Nat.zero_add] at hcp; obtain ⟨h1', _, hw', _, hH⟩ := cp_regs hEnv hcp
          obtain ⟨_, _, _, hHpFin, hRFin⟩ := baseFin_data (gCp d1) hw h1' hw'
            (by rw [hcp.2.1]; exact fits_mono hfit (by dsimp only [tD0, optBaseTailTD]; omega))
            (by rw [hcp.2.1, hH, hd1Hp]; exact fits_mono hfit (by dsimp only [tD0, optBaseTailTD]; omega))
          exact ⟨by rw [hRFin rONE (by decide) (by decide) (by decide), h1'],
            by rw [hHpFin, hH, hd1Hp, hcp.2.1]⟩)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      have hSomeBT := DetBT.len_eq hS1234 (by rfl : 2 + 23 + 7 + 3 = 35)
      have hIte := DetBT.len_eq (detBT_ite_false (.eq rT rZ) (Pre := fun d => d = dPre)
        (B := fun _ => B₀) hbr hj hSomeBT
        (fun d _ hd => by subst hd; simp [condHolds, hT_one, hd0Z])
        (fun d _ hd => by subst hd; rfl) (fun _ _ _ => le_rfl)) (by rfl : 35 + 2 + 1 = 38)
      have hAll := DetBT.len_eq (detBT_seq hPreBT hIte (fun c _ ec _ => by subst ec; rfl)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 17 + 38 = optBaseTailDesLen)
      refine ⟨_, hAll.mono (fun _ e => e) (fun c _ hc ⟨_, ⟨⟨⟨_, hcp⟩, _⟩, _⟩⟩ => ?_)
        (fun _ _ _ => le_rfl) (by simp [tD0, optBaseTailTD, baseFin, optBaseSomeTail, hbsLen]; omega)⟩
      cases hc.symm; intro _
      rw [Nat.zero_add] at hcp
      obtain ⟨h1', _, hw', _, hH⟩ := cp_regs hEnv hcp
      obtain ⟨_, hI, _, hMcp, hRcp⟩ := hcp
      rw [List.take_length] at hMcp
      let cCp := gCp d1
      have hcCpHp : cCp.data.regs regHp = c0.data.regs regHp + 2 := hH.trans hd1Hp
      obtain ⟨_, hMFin, hNFin, hHpFin, hRFin⟩ := baseFin_data cCp hw h1' hw'
        (fits_mono hfit (by rw [hI]; dsimp only [tD0, optBaseTailTD]; omega))
        (fits_mono hfit (by rw [hI, hcCpHp]; dsimp only [tD0, optBaseTailTD]; omega))
      let cFin := execs baseFin cCp
      have hcFinHp : cFin.data.regs regHp = c0.data.regs regHp + 2 + 1 + wordsFor w pay.length := by
        change (execs baseFin cCp).data.regs regHp = _; rw [hHpFin, hcCpHp, hI]
      have hcFinN : cFin.data.regs rN = c0.data.regs regHp + 2 := by
        change (execs baseFin cCp).data.regs rN = _; rw [hNFin, hcCpHp]
      have hcFin1 : cFin.data.regs rONE = 1 := by
        change (execs baseFin cCp).data.regs rONE = 1
        rw [hRFin rONE (by decide) (by decide) (by decide), h1']
      have hcFinFp : cFin.data.regs regFp = c0.data.regs regFp := by
        change (execs baseFin cCp).data.regs regFp = _
        rw [hRFin regFp (by decide) (by decide) (by decide),
          hRcp regFp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hd1Fp]
      let e := goto (execs optBaseSomeTail cFin)
        (o + 17 + (35 + 2 + ([RAMInstr.const regX 0] : List (RAMInstr numRegs)).length))
      have heData : e.data = (execs optBaseSomeTail cFin).data := goto_data _ _
      let hpCell := c0.data.regs regHp + 2 + 1 + wordsFor w pay.length
      have heHp : e.data.regs regHp = hpCell + 1 := by
        rw [heData]; simp [optBaseSomeTail, exec, RAMBinOp.eval,
          Function.update_of_ne regX_ne_regHp.symm,
          Function.update_of_ne (by decide : rONE ≠ regX), hcFinHp, hcFin1, hpCell]
      have heX : e.data.regs regX = hpCell := by
        rw [heData]; simp [optBaseSomeTail, exec, Function.update_of_ne regX_ne_regHp, hcFinHp, hpCell]
      have heFp : e.data.regs regFp = c0.data.regs regFp := by
        rw [heData]; simp [optBaseSomeTail, exec, show regFp ≠ regX by decide,
          show regFp ≠ regHp by decide, hcFinFp]
      have heMem : e.data.mem = Function.update cFin.data.mem hpCell (c0.data.regs regHp + 2) := by
        rw [heData]; simp [optBaseSomeTail, exec, hcFinHp, hcFinN, hpCell]
      have hBlob : BlobAt w e.data.mem hb (hpCell + 1) (c0.data.regs regHp + 2) pay := by
        refine ⟨?_, by omega, by unfold hpCell; omega, ?_⟩
        · rw [heMem, Function.update_of_ne (by unfold hpCell; omega)]
          change (execs baseFin cCp).data.mem (c0.data.regs regHp + 2) = pay.length
          rw [hMFin, hcCpHp, Function.update_self, hI]
        · rw [heMem, unpackWords_congr (w := w)
            (mem := writeWords c0.data.mem (c0.data.regs regHp + 2 + 1) (packBits w pay))]
          · exact Computational.Proofs.WordRAM.Compile.QueryG.unpackWords_writeWords_packBits hw _ _ pay
          · intro j hj
            have hjw : j < wordsFor w pay.length := by
              have := packBits_len (w := w) (bs := pay) hw; omega
            rw [Function.update_of_ne (by unfold hpCell; omega)]
            change (execs baseFin cCp).data.mem (c0.data.regs regHp + 2 + 1 + j) = _
            rw [hMFin, hcCpHp, Function.update_of_ne (by omega), hMcp, hd1Hp, hd1M]
      refine ⟨?_, by rw [heHp]; unfold hpCell; omega,
        by rw [heHp]; dsimp only [hpCell, tD0, optBaseTailTD]; omega,
        fun a ha => ?_, heFp⟩
      · rw [heHp, heX]
        refine ⟨by unfold hpCell; omega, by unfold hpCell; omega, by omega, ?_⟩
        rw [heMem, Function.update_self]
        exact ⟨by omega, fits_mono hfit (by simp [optBaseTailTD, tD0, bsV, pay]; omega),
          heMem ▸ hBlob⟩
      · rw [heMem, Function.update_of_ne (by unfold hpCell; omega)]
        change (execs baseFin cCp).data.mem a = c0.data.mem a
        rw [hMFin, hcCpHp, Function.update_of_ne (by omega), hMcp, hd1Hp, hd1M]
        exact writeWords_lt _ (by omega)

theorem optBaseTail_desFOKN {S : Sig} {w : ℕ} (hw : 0 < w)
    (enc : (b : S.Base) → S.den b → List Bool) (b : S.Base)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (hc : BlockAt p o (optBaseTailDesCode w o)) :
    DesFOKN (spec := spec) w M enc p o optBaseTailDesLen hb regC regQ regT regX (· = regFp)
      (.opt (.base b)) (optBaseTailTD w)
      (fun bs v => bs = match v with | none => [false] | some a => true :: enc b a) := by
  intro pre bs v hbs
  have hNQ := noQ_of_block hc (qfree_optBaseTailDesCode w o)
  rw [optBaseTailDesCode_length] at hNQ
  obtain ⟨g, hg⟩ := optBaseTail_detBT (spec := spec) hw enc b M p o hb hc pre bs v hbs
  refine ⟨g, hg.toDetB.mono (fun _ h => h) (fun c c' ⟨hpc, hpre⟩ ⟨hpc', hc'eq, hpost⟩ => ?_) le_rfl⟩
  subst hc'eq
  exact ⟨hpc', hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1,
    DetB.queries hg.toDetB hNQ hpc hpre, fun i hi => by subst hi; exact hpost.2.2.2.2⟩

/-! ### 2.1b Word-slice native deserializer `wordBaseDesCode` for `.base b` (`.pow8` on `e2eIface`) -/

section WordBaseDes

@[expose] def wbShiftWord (w sh lo hi : ℕ) : ℕ :=
  (lo >>> sh) ||| ((hi &&& ((1 <<< sh) - 1)) <<< (w - sh))

private theorem wbShiftWord_parts {w sh lo hi : ℕ} (hsh : sh < w) (hlo : lo < 2 ^ w) :
    1 <<< sh < 2 ^ w ∧
    lo >>> sh < 2 ^ w ∧
    hi &&& ((1 <<< sh) - 1) < 2 ^ w ∧
    ((hi &&& ((1 <<< sh) - 1)) <<< (w - sh)) < 2 ^ w ∧
    wbShiftWord w sh lo hi < 2 ^ w := by
  have h1sh : 1 <<< sh = 2 ^ sh := by simp [Nat.shiftLeft_eq]
  have h2sh_lt : 2 ^ sh < 2 ^ w := Nat.pow_lt_pow_right (by decide) hsh
  have hshr : lo >>> sh < 2 ^ w := by
    rw [Nat.shiftRight_eq_div_pow]
    exact lt_of_le_of_lt (Nat.div_le_self lo _) hlo
  have hand_lt_sh : hi &&& ((1 <<< sh) - 1) < 2 ^ sh := by
    rw [h1sh, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt hi (Nat.two_pow_pos sh)
  have hand_lt : hi &&& ((1 <<< sh) - 1) < 2 ^ w := lt_trans hand_lt_sh h2sh_lt
  have hshl_lt : (hi &&& ((1 <<< sh) - 1)) <<< (w - sh) < 2 ^ w := by
    rw [Nat.shiftLeft_eq]
    calc (hi &&& ((1 <<< sh) - 1)) * 2 ^ (w - sh)
        < 2 ^ sh * 2 ^ (w - sh) := Nat.mul_lt_mul_of_pos_right hand_lt_sh (Nat.two_pow_pos _)
      _ = 2 ^ (sh + (w - sh)) := (Nat.pow_add 2 sh (w - sh)).symm
      _ = 2 ^ w := by congr 1; omega
  exact ⟨h1sh.symm ▸ h2sh_lt, hshr, hand_lt, hshl_lt, Nat.or_lt_two_pow hshr hshl_lt⟩

private theorem wbShiftWord_testBit {w sh lo hi b : ℕ} (hsh : sh < w)
    (hlo : lo < 2 ^ w) (hb : b < w) :
    (wbShiftWord w sh lo hi).testBit b =
      if sh + b < w then lo.testBit (sh + b) else hi.testBit (sh + b - w) := by
  have h1sh : 1 <<< sh = 2 ^ sh := by simp [Nat.shiftLeft_eq]
  unfold wbShiftWord
  rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_and,
    h1sh, Nat.testBit_two_pow_sub_one]
  by_cases hlt : sh + b < w
  · have hge : ¬ (b ≥ w - sh) := by omega
    simp [hlt, hge]
  · have hge : b ≥ w - sh := by omega
    have hlo_f : lo.testBit (sh + b) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) (by omega)))
    have hsub_eq : b - (w - sh) = sh + b - w := by omega
    simp only [hlt, ↓reduceIte, hge, decide_true, Bool.true_and, hlo_f, Bool.false_or, hsub_eq,
      Bool.and_eq_left_iff_imp, decide_eq_true_eq]
    intro _
    omega

private theorem mul_lt_of_lt_wordsFor {w m j : ℕ} (hw : 0 < w) (hj : j < wordsFor w m) :
    j * w < m := by
  unfold wordsFor at hj
  simp only [show w ≠ 0 by omega, ↓reduceIte] at hj
  by_contra hge
  have h1 : m + w - 1 ≤ j * w + (w - 1) := by omega
  have h2 := Nat.div_le_div_right (c := w) h1
  rw [Nat.mul_comm j w, Nat.mul_add_div hw,
    Nat.div_eq_of_lt (show w - 1 < w by omega)] at h2
  omega

private theorem sub_one_div_lt_wordsFor {w m : ℕ} (hw : 0 < w) (hm : 0 < m) :
    (m - 1) / w < wordsFor w m := by
  unfold wordsFor
  simp only [show w ≠ 0 by omega, ↓reduceIte]
  rw [show m + w - 1 = (m - 1) + w by omega, Nat.add_div_right _ hw]
  omega

private theorem wordsFor_le_div_succ {w m : ℕ} (hw : 0 < w) :
    wordsFor w m ≤ m / w + 1 := by
  unfold wordsFor
  simp only [show w ≠ 0 by omega, ↓reduceIte]
  have h1 : m + w - 1 ≤ m + w := by omega
  exact (Nat.div_le_div_right h1).trans (by rw [Nat.add_div_right m hw])

@[expose] def wbInit (w : ℕ) : List (RAMInstr numRegs) :=
  [.const rONE 1,
   .const rZ 0,
   .const rWR w,
   .store regHp regT,
   .bin .add rD regHp rONE,
   .bin .div rX regQ rWR,
   .bin .add rC regC rX,
   .bin .mod rSB regQ rWR]

@[expose] def wbWordsForPos : List (RAMInstr numRegs) :=
  [.bin .sub rN regT rONE,
   .bin .div rN rN rWR,
   .bin .add rN rN rONE]

@[expose] def wbPre (w o : ℕ) : List (RAMInstr numRegs) :=
  wbInit w ++ iteC (.eq regT rZ) (o + 8) (fun _ => wbWordsForPos) (fun _ => [.const rN 0])

@[expose] def wbAlignStep : List (RAMInstr numRegs) :=
  [.load rX rC,
   .store rD rX,
   .bin .add rC rC rONE,
   .bin .add rD rD rONE,
   .bin .sub rN rN rONE]

@[expose] def wbAlignArm (o : ℕ) : List (RAMInstr numRegs) :=
  loopC (.eq rN rZ) o (fun _ => wbAlignStep)

@[expose] def wbShiftSetup : List (RAMInstr numRegs) :=
  [.bin .sub rR rWR rSB,
   .bin .shiftLeft rI rONE rSB,
   .bin .sub rI rI rONE]

@[expose] def wbShiftStep : List (RAMInstr numRegs) :=
  [.load rX rC,
   .bin .shiftRight rX rX rSB,
   .bin .add rC rC rONE,
   .load rT rC,
   .bin .and rT rT rI,
   .bin .shiftLeft rT rT rR,
   .bin .or rX rX rT,
   .store rD rX,
   .bin .add rD rD rONE,
   .bin .sub rN rN rONE]

@[expose] def wbShiftArm (o : ℕ) : List (RAMInstr numRegs) :=
  wbShiftSetup ++ loopC (.eq rN rZ) (o + 3) (fun _ => wbShiftStep)

@[expose] def wbPost : List (RAMInstr numRegs) :=
  [.copy regX regHp, .copy regHp rD]

/-- Word-slice `DesFOKN` / `DesFOKNT` deserializer block (`40` instructions) for `.base b` (used on
`AtomicPqxdhOp.pow8` at `e2eOpGuardCap = 2 ^ 17`): copies `wordsFor w |bs|` packed words directly
from `(regC, regQ)` into a fresh heap blob at `regHp` in `O(|bs| / w)` steps (`≤ 12 * (|bs| / w) +
33`), handling both word-aligned (`regQ % w = 0`) and bit-shifted (`0 < regQ % w < w`) offsets,
with zero `.query` or `.halt` instructions (`QFree`). -/
@[expose] def wordBaseDesCode (w o : ℕ) : List (RAMInstr numRegs) :=
  wbPre w o ++ (iteC (.eq rSB rZ) (o + 14) wbShiftArm wbAlignArm ++ wbPost)

@[expose] def wordBaseDesLen : ℕ := 40

/-- Time/heap budget of `wordBaseDesCode`: `12 * (m / w) + 64` for all `w ≥ 18` (so
`wordBaseTD w (2 ^ 17) ≤ 13 * (2 ^ 17 / w)` for `18 ≤ w ≤ 2048`), with `+ m` on tiny `w < 18` so
`m ≤ 2 ^ 17` always implies `Fits w m` from `DesFPreN`. -/
@[expose] def wordBaseTD (w m : ℕ) : ℕ :=
  12 * (m / w) + (if w < 18 then m else 0) + 64

theorem wordBaseTD_mono (w : ℕ) : Monotone (wordBaseTD w) := by
  intro a b hab
  unfold wordBaseTD
  have hdiv : a / w ≤ b / w := Nat.div_le_div_right hab
  split_ifs <;> omega

theorem wordBaseTD_pow17_le_all (w : ℕ) :
    wordBaseTD w (2 ^ 17) ≤ 12 * (2 ^ 17 / w) + 2 ^ 17 + 64 := by
  unfold wordBaseTD
  split_ifs <;> omega

/-- For every `18 ≤ w ≤ 2048` (in particular every `RAMWordWindow w`, `64 ≤ w ≤ 192`),
`wordBaseTD w (2 ^ 17) ≤ 13 * (2 ^ 17 / w)`. -/
theorem wordBaseTD_pow17_le {w : ℕ} (hw18 : 18 ≤ w) (hw2048 : w ≤ 2048) :
    wordBaseTD w (2 ^ 17) ≤ 13 * (2 ^ 17 / w) := by
  unfold wordBaseTD
  have hnot : ¬ w < 18 := by omega
  have h64 : 64 ≤ 2 ^ 17 / w := by
    have hmul : 64 * w ≤ 2 ^ 17 := by omega
    exact (Nat.le_div_iff_mul_le (by omega)).2 hmul
  simp only [hnot, ↓reduceIte, Nat.add_zero]
  omega

theorem wbPre_length (w o : ℕ) : (wbPre w o).length = 14 := by
  simp [wbPre, wbInit, iteC, wbWordsForPos]

theorem wbAlignArm_length (o : ℕ) : (wbAlignArm o).length = 7 := by
  simp [wbAlignArm, loopC, wbAlignStep]

theorem wbShiftArm_length (o : ℕ) : (wbShiftArm o).length = 15 := by
  simp [wbShiftArm, wbShiftSetup, loopC, wbShiftStep]

theorem wordBaseDesCode_length (w o : ℕ) :
    (wordBaseDesCode w o).length = wordBaseDesLen := by
  simp [wordBaseDesCode, wbPre_length, iteC, wbShiftArm_length, wbAlignArm_length, wbPost,
    wordBaseDesLen]

theorem qfree_wordBaseDesCode (w o : ℕ) : QFree (wordBaseDesCode w o) := by
  unfold wordBaseDesCode wbPre
  refine ((qfree_lit rfl).append (qfree_iteC _ _ _ _ (fun _ => qfree_lit rfl)
    (fun _ => qfree_lit rfl))).append ?_
  refine (qfree_iteC _ _ _ _ (fun o' => ?_) (fun o' => ?_)).append (qfree_lit rfl)
  · unfold wbShiftArm loopC
    exact (qfree_lit rfl).append (QFree.cons rfl ((qfree_lit rfl).append (qfree_lit rfl)))
  · unfold wbAlignArm loopC
    exact QFree.cons rfl ((qfree_lit rfl).append (qfree_lit rfl))

theorem sp_wordBaseDesCode {w N o : ℕ} (h1 : 1 ≤ N) (hw : w ≤ N) (ho : o + 40 ≤ N) :
    SmallP N (wordBaseDesCode w o) := by
  unfold wordBaseDesCode wbPre
  rw [smallP_append, smallP_append, smallP_append]
  refine ⟨⟨?_, ?_⟩, ?_, by simp [wbPost, SmallP, SmallF]⟩
  · simp only [wbInit, SmallP, SmallF, true_and, and_true]; omega
  · exact sp_iteC (lE := 3) (lT := 1) rfl rfl (by omega)
      (by simp [wbWordsForPos, SmallP, SmallF])
      (by simp [SmallP, SmallF])
  · refine sp_iteC (lE := 15) (lT := 7) (wbShiftArm_length _) (wbAlignArm_length _) (by omega)
      ?_ ?_
    · unfold wbShiftArm
      rw [smallP_append]
      exact ⟨by simp [wbShiftSetup, SmallP, SmallF],
        sp_loopC (lB := 10) rfl (by omega) (by simp [wbShiftStep, SmallP, SmallF])⟩
    · exact sp_loopC (lB := 5) rfl (by omega) (by simp [wbAlignStep, SmallP, SmallF])

theorem wordBase_detBT {S₀ : Sig} {w : ℕ} (hw : 0 < w)
    (enc : (b : S₀.Base) → S₀.den b → List Bool) (b : S₀.Base)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (hc : BlockAt p o (wordBaseDesCode w o))
    (pre bs : List Bool) (val : S₀.den b) (hbs : bs = enc b val) (hfBs : Fits w bs.length) :
    let tD0 := wordBaseTD w bs.length
    ∃ g, DetBT (spec := spec) w M p o wordBaseDesLen
      (DesFPreN w hb regC regQ regT tD0 pre bs) g
      (fun c e =>
        Repr w enc hb (e.data.regs regHp) e.data.mem (.base b) val (e.data.regs regX) ∧
        c.data.regs regHp ≤ e.data.regs regHp ∧
        e.data.regs regHp ≤ c.data.regs regHp + tD0 ∧
        (∀ a < c.data.regs regHp, e.data.mem a = c.data.mem a) ∧
        e.data.regs regFp = c.data.regs regFp)
      tD0
      (fun c => c.data.regs regHp + tD0) := by
  subst hbs
  have hplen : ∀ xs : List Bool, (packBits w xs).length = wordsFor w xs.length :=
    fun xs => Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_length hw xs
  obtain ⟨hbPre, hbRest⟩ := blockAt_app hc (wbPre_length w o)
  obtain ⟨hbInit, hbWF⟩ := blockAt_app hbPre (by rfl : (wbInit w).length = 8)
  obtain ⟨hbrWF, hjWF, hbWFE, hbWFT⟩ := iteC_parts hbWF
  simp only [wbWordsForPos, List.length_cons, List.length_nil] at hbrWF hjWF hbWFT
  obtain ⟨hbCopy, hbPost⟩ := blockAt_app hbRest
    (by simp [iteC, wbShiftArm_length, wbAlignArm_length] :
      (iteC (.eq rSB rZ) (o + 14) wbShiftArm wbAlignArm).length = 24)
  obtain ⟨hbrC, hjC, hbShift, hbAlign⟩ := iteC_parts hbCopy
  rw [wbShiftArm_length] at hbrC hjC hbAlign
  refine detBT_point _ _ _ (fun c0 _ hpre0 => ?_)
  obtain ⟨hoff, hinL, hW, hin, hb0, hbhp, hfit⟩ := hpre0
  rw [hplen, List.length_append] at hin
  set bsV := enc b val
  let tD0 := wordBaseTD w bsV.length
  set hp0 := c0.data.regs regHp
  set base := c0.data.regs regC
  set sh := pre.length % w
  set K := wordsFor w bsV.length
  set B₀ := hp0 + tD0
  have hK_le : K ≤ bsV.length / w + 1 := wordsFor_le_div_succ hw
  have hK_le_self : K ≤ bsV.length := wordsFor_le_self hw bsV.length
  have hK_fit : Fits w K := fits_mono hfBs hK_le_self
  have hsh_lt : sh < w := Nat.mod_lt _ hw
  have hdiv_le_wf : pre.length / w ≤ wordsFor w (pre.length + bsV.length) :=
    le_trans (Nat.div_le_div_right (Nat.le_add_right _ _)) (div_le_wordsFor _)
  have hbitsBs : BitsAt w c0.data.mem (base + pre.length / w) sh bsV :=
    bitsAt_norm hw (bitsAt_of_packBits_append hw hW)
  have hj_src : ∀ j < K, pre.length / w + j < wordsFor w (pre.length + bsV.length) := by
    intro j hj
    have hjm := mul_lt_of_lt_wordsFor hw hj
    have h1 : (pre.length / w + j) * w < pre.length + bsV.length := by
      have := Nat.div_mul_le_self pre.length w
      rw [Nat.add_mul]; omega
    have h2 : pre.length / w + j = ((pre.length / w + j) * w) / w :=
      (Nat.mul_div_cancel _ hw).symm
    rw [h2]
    exact lt_of_le_of_lt
      (Nat.div_le_div_right (show (pre.length / w + j) * w ≤ (pre.length + bsV.length) - 1 by omega))
      (sub_one_div_lt_wordsFor hw (by omega))
  have hj_lo_lt : ∀ j < K, c0.data.mem (base + pre.length / w + j) < 2 ^ w := by
    intro j hj
    have hidx : pre.length / w + j < (packBits w (pre ++ bsV)).length := by
      rw [hplen, List.length_append]; exact hj_src j hj
    have hw_eq := hW (pre.length / w + j) hidx
    rw [← Nat.add_assoc] at hw_eq
    rw [hw_eq]
    exact Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_lt w (pre ++ bsV) _
      (List.getElem_mem hidx)
  -- 1. `wbInit w` (`8` instrs)
  have hInitBT := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    (wbInit w) o hbInit (Pre := fun c => c = c0) (B := fun _ => B₀)
    (fun c ec => by
      subst c
      have h1F : Fits w 1 := Nat.one_lt_two_pow (by omega)
      have h0F : Fits w 0 := Nat.two_pow_pos w
      have hwF : Fits w w := Nat.lt_two_pow_self
      have hhp1F : Fits w (hp0 + 1) :=
        fits_mono hfit (by dsimp only [B₀, hp0, tD0, wordBaseTD]; omega)
      have hdivF : Fits w (c0.data.regs regQ / w) :=
        fits_mono hfit (by rw [hoff]; dsimp only [B₀, hp0, tD0, wordBaseTD]; omega)
      have haddCF : Fits w (base + c0.data.regs regQ / w) :=
        fits_mono hfit (by rw [hoff]; dsimp only [B₀, hp0, base, tD0, wordBaseTD]; omega)
      have hmodF : Fits w (c0.data.regs regQ % w) :=
        lt_trans (Nat.mod_lt _ hw) Nat.lt_two_pow_self
      dsimp only [wbInit, SafeAll, Safe, exec]
      refine ⟨h1F, h0F, hwF, trivial, ?_, ?_, ?_, ?_, trivial⟩
      · simp +decide [set_regs, RAMBinOp.eval]; exact hhp1F
      · simp +decide [set_regs, RAMBinOp.eval, hdivF]
      · simp +decide [set_regs, RAMBinOp.eval]; exact haddCF
      · simp +decide [set_regs, RAMBinOp.eval, hmodF])
    (fun c ec => by
      subst c
      simp +decide [wbInit, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs]
      dsimp only [B₀, hp0, tD0, wordBaseTD]; omega)) (rfl : _ = 8)
  let cI := execs (wbInit w) c0
  have hcI1 : cI.data.regs rONE = 1 := by simp +decide [cI, wbInit, exec, set_regs]
  have hcIZ : cI.data.regs rZ = 0 := by simp +decide [cI, wbInit, exec, set_regs]
  have hcIW : cI.data.regs rWR = w := by simp +decide [cI, wbInit, exec, set_regs]
  have hcID : cI.data.regs rD = hp0 + 1 := by
    simp +decide [cI, wbInit, exec, set_regs, RAMBinOp.eval, hp0]
  have hcIC : cI.data.regs rC = base + pre.length / w := by
    simp +decide [cI, wbInit, exec, set_regs, RAMBinOp.eval, hoff, base]
  have hcISB : cI.data.regs rSB = sh := by
    simp +decide [cI, wbInit, exec, set_regs, RAMBinOp.eval, hoff, sh]
  have hcIT : cI.data.regs regT = bsV.length := by
    simp +decide [cI, wbInit, exec, set_regs]; exact hinL
  have hcIHp : cI.data.regs regHp = hp0 := by simp +decide [cI, wbInit, exec, set_regs, hp0]
  have hcIFp : cI.data.regs regFp = c0.data.regs regFp := by
    simp +decide [cI, wbInit, exec, set_regs]
  have hcIM : cI.data.mem = Function.update c0.data.mem hp0 bsV.length := by
    simp +decide [cI, wbInit, exec, set_regs, hp0]; rw [hinL]
  -- 2. `wbWordsFor` (`6` instrs)
  let PreMid : RAMCfg numRegs → Prop := fun d =>
    d.data.regs rONE = 1 ∧ d.data.regs rZ = 0 ∧ d.data.regs rWR = w ∧
    d.data.regs rD = hp0 + 1 ∧ d.data.regs rC = base + pre.length / w ∧
    d.data.regs rSB = sh ∧ d.data.regs rN = K ∧
    d.data.regs regHp = hp0 ∧ d.data.regs regFp = c0.data.regs regFp ∧
    d.data.mem = Function.update c0.data.mem hp0 bsV.length
  have hWF : ∃ gWF, DetBT (spec := spec) w M p (o + 8) 6 (fun d => d = cI) gWF
      (fun _ d' => PreMid d') 5 (fun _ => B₀) := by
    by_cases hbs0 : bsV.length = 0
    · have hK0 : K = 0 := by simp [K, hbs0, wordsFor, Nat.div_eq_of_lt (show w - 1 < w by omega)]
      have hT := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
        [.const rN 0] _ hbWFT (Pre := fun d => d = goto cI (o + 8 + 3 + 2)) (B := fun _ => B₀)
        (fun _ _ => by simp [SafeAll, Safe, Fits, Nat.two_pow_pos w])
        (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 1)
      have hI := DetBT.len_eq (detBT_ite_true (.eq regT rZ) (Pre := fun d => d = cI)
        (B := fun _ => B₀) hbrWF hjWF hT
        (fun d _ hd => by subst hd; simp [condHolds, hcIT, hcIZ, hbs0])
        (fun d _ hd => by subst hd; rfl) (fun _ _ _ => le_rfl)) (by rfl : 3 + 2 + 1 = 6)
      refine ⟨_, hI.mono (fun _ h => h) (fun d _ hd _ => ?_) (fun _ _ _ => le_rfl) (by decide)⟩
      subst hd
      simp +decide [PreMid, exec, goto_data, set_regs, hcI1, hcIZ, hcIW, hcID, hcIC, hcISB,
        hcIHp, hcIFp, hcIM, hK0]
    · have hK_eq : (bsV.length - 1) / w + 1 = K := by
        unfold K wordsFor
        simp only [show w ≠ 0 by omega, ↓reduceIte]
        rw [show bsV.length + w - 1 = (bsV.length - 1) + w by omega, Nat.add_div_right _ hw]
      have hE := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
        wbWordsForPos _ hbWFE (Pre := fun d => d = goto cI (o + 8 + 1)) (B := fun _ => B₀)
        (fun d hd => by
          subst hd
          have hsubF : Fits w (bsV.length - 1) := fits_mono hfBs (by omega)
          have hdivF : Fits w ((bsV.length - 1) / w) :=
            fits_mono hsubF (Nat.div_le_self _ _)
          have haddF : Fits w ((bsV.length - 1) / w + 1) := by rw [hK_eq]; exact hK_fit
          dsimp only [wbWordsForPos, SafeAll, Safe, exec]
          refine ⟨?_, ?_, ?_, trivial⟩
          · simp +decide [goto_data, set_regs, RAMBinOp.eval, hcIT, hcI1, hsubF]
          · simp +decide [goto_data, set_regs, RAMBinOp.eval, hcIT, hcI1, hcIW, hdivF]
          · simp +decide [goto_data, set_regs, RAMBinOp.eval, hcIT, hcI1, hcIW, haddF])
        (fun _ _ => by simp [wbWordsForPos, InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 3)
      have hI := DetBT.len_eq (detBT_ite_false (.eq regT rZ) (Pre := fun d => d = cI)
        (B := fun _ => B₀) hbrWF hjWF hE
        (fun d _ hd => by subst hd; simp [condHolds, hcIT, hcIZ, hbs0])
        (fun d _ hd => by subst hd; rfl) (fun _ _ _ => le_rfl)) (by rfl : 3 + 2 + 1 = 6)
      refine ⟨_, hI.mono (fun _ h => h) (fun d _ hd _ => ?_) (fun _ _ _ => le_rfl) le_rfl⟩
      subst hd
      simp +decide [PreMid, wbWordsForPos, exec, goto_data, set_regs, RAMBinOp.eval,
        hcI1, hcIZ, hcIW, hcID, hcIC, hcISB, hcIT, hcIHp, hcIFp, hcIM, hK_eq]
  obtain ⟨gWF, hWFBT⟩ := hWF
  have hPreBT := DetBT.len_eq (detBT_seq hInitBT hWFBT
    (fun c _ ec _ => by subst ec; rfl) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
    (by rfl : 8 + 6 = 14)
  -- 3. `wbCopy` (`24` instrs) producing `PostCopy`
  let PostCopy : RAMCfg numRegs → Prop := fun d =>
    d.data.regs rD = hp0 + 1 + K ∧
    d.data.regs regHp = hp0 ∧
    d.data.regs regFp = c0.data.regs regFp ∧
    (∀ a < hp0, d.data.mem a = c0.data.mem a) ∧
    d.data.mem hp0 = bsV.length ∧
    BitsAt w d.data.mem (hp0 + 1) 0 bsV
  have hCopy : ∃ gCp, DetBT (spec := spec) w M p (o + 14) 24 PreMid gCp
      (fun _ d' => PostCopy d') (12 * K + 6) (fun _ => B₀) := by
    by_cases hsh0 : sh = 0
    · -- Word-aligned arm (`wbAlignArm`, `7` instrs)
      have hbAL : BlockAt p (o + 14 + 15 + 2) (loopC (.eq rN rZ) (o + 14 + 15 + 2)
        (fun _ => wbAlignStep)) := hbAlign
      obtain ⟨hbrL, hjL, hbBody⟩ :=
        Computational.Proofs.WordRAM.Native.BitsRdAux.loopC_parts hbAL
      simp only [wbAlignStep, List.length_cons, List.length_nil] at hbrL hjL
      let AlignInv : ℕ → RAMCfg numRegs → Prop := fun k d =>
        k ≤ K ∧ d.data.regs rONE = 1 ∧ d.data.regs rZ = 0 ∧ d.data.regs rN = k ∧
        d.data.regs rC = base + pre.length / w + (K - k) ∧
        d.data.regs rD = hp0 + 1 + (K - k) ∧
        d.data.regs regHp = hp0 ∧ d.data.regs regFp = c0.data.regs regFp ∧
        (∀ a < hp0, d.data.mem a = c0.data.mem a) ∧
        d.data.mem hp0 = bsV.length ∧
        (∀ u < K - k, d.data.mem (hp0 + 1 + u) = c0.data.mem (base + pre.length / w + u))
      have hStep : ∀ k, DetBT (spec := spec) w M p (o + 14 + 15 + 2 + 1) 5 (AlignInv (k + 1))
          (execs wbAlignStep) (fun _ d' => AlignInv k d') 5 (fun _ => B₀) := by
        intro k
        refine (DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
          wbAlignStep _ hbBody (Pre := AlignInv (k + 1)) (B := fun _ => B₀)
          (fun d hd => ?_) (fun d hd => ?_)) (rfl : _ = 5)).mono
          (fun _ h => h) (fun d _ hd _ => ?_) (fun _ _ _ => le_rfl) le_rfl
        · obtain ⟨hkK, h1, _, hN, hC, hD, _, _, _, _, _⟩ := hd
          have hjK : K - (k + 1) < K := by omega
          have hsrc := hj_src (K - (k + 1)) hjK
          have hCF : Fits w (base + pre.length / w + (K - (k + 1)) + 1) :=
            fits_mono hfit (by dsimp only [B₀, hp0, base, tD0, wordBaseTD]; omega)
          have hDF : Fits w (hp0 + 1 + (K - (k + 1)) + 1) :=
            fits_mono hfit (by dsimp only [B₀, hp0, tD0, wordBaseTD]; omega)
          have hNF : Fits w k := fits_mono hK_fit (by omega)
          dsimp only [wbAlignStep, SafeAll, Safe, exec]
          refine ⟨trivial, trivial, ?_, ?_, ?_, trivial⟩
          · simp +decide [set_regs, RAMBinOp.eval, hC, h1, hCF]
          · simp +decide [set_regs, RAMBinOp.eval, hD, h1, hDF]
          · simp +decide [set_regs, RAMBinOp.eval, hN, h1, hNF]
        · obtain ⟨hkK, _, _, _, hC, hD, _, _, _, _, _⟩ := hd
          have hjK : K - (k + 1) < K := by omega
          have hsrc := hj_src (K - (k + 1)) hjK
          simp +decide [wbAlignStep, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, hC, hD]
          dsimp only [B₀, hp0, base, tD0, wordBaseTD]; omega
        · obtain ⟨hkK, h1, hZ, hN, hC, hD, hHp, hFp, hMlt, hMhp, hMcp⟩ := hd
          have hjK : K - (k + 1) < K := by omega
          have hsrc := hj_src (K - (k + 1)) hjK
          have hsrc_lt_hp : base + pre.length / w + (K - (k + 1)) < hp0 := by omega
          refine ⟨by omega,
            by simp +decide [wbAlignStep, exec, set_regs, h1],
            by simp +decide [wbAlignStep, exec, set_regs, hZ],
            by simp +decide [wbAlignStep, exec, set_regs, RAMBinOp.eval, hN, h1],
            by simp +decide [wbAlignStep, exec, set_regs, RAMBinOp.eval, hC, h1]; omega,
            by simp +decide [wbAlignStep, exec, set_regs, RAMBinOp.eval, hD, h1]; omega,
            by simp +decide [wbAlignStep, exec, set_regs, hHp],
            by simp +decide [wbAlignStep, exec, set_regs, hFp],
            fun a ha => ?_, ?_, fun u hu => ?_⟩
          · simp +decide [wbAlignStep, exec, set_regs, hD]
            rw [Function.update_of_ne (by omega)]
            exact hMlt a ha
          · simp +decide [wbAlignStep, exec, set_regs, hD]
            rw [Function.update_of_ne (by omega)]
            exact hMhp
          · simp +decide [wbAlignStep, exec, set_regs, hD, hC]
            by_cases huEq : u = K - (k + 1)
            · subst huEq
              rw [Function.update_self]
              exact hMlt _ hsrc_lt_hp
            · rw [Function.update_of_ne (by omega)]
              exact hMcp u (by omega)
      obtain ⟨gL, hLBT⟩ := detBT_loop (spec := spec) (w := w) (M := M) (p := p) (.eq rN rZ)
        AlignInv B₀ hbrL hjL
        (fun _ _ _ h => h)
        (fun d _ hd => by simp [condHolds, hd.2.2.2.1, hd.2.2.1])
        (fun k d _ hd => by simp [condHolds, hd.2.2.2.1, hd.2.2.1])
        hStep K
      have hIte := DetBT.len_eq (detBT_ite_true (.eq rSB rZ) (Pre := PreMid) (B := fun _ => B₀)
        hbrC hjC (DetBT.len_eq hLBT (by rfl : 5 + 2 = 7))
        (fun d _ hd => by simp [condHolds, hd.2.2.2.2.2.1, hd.2.1, hsh0])
        (fun d _ hd => ⟨le_rfl, hd.1, hd.2.1, hd.2.2.2.2.2.2.1,
          by simp [goto_data, hd.2.2.2.2.1],
          by simp [goto_data, hd.2.2.2.1],
          hd.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.1,
          fun a ha => by
            change (goto d _).data.mem a = _
            rw [goto_data, hd.2.2.2.2.2.2.2.2.2, Function.update_of_ne (by omega)],
          by
            change (goto d _).data.mem hp0 = _
            rw [goto_data, hd.2.2.2.2.2.2.2.2.2, Function.update_self],
          fun _ hu => by simp at hu⟩)
        (fun _ _ _ => le_rfl)) (by rfl : 15 + 2 + 7 = 24)
      refine ⟨_, hIte.mono (fun _ h => h) (fun _ _ _ hd' => ?_) (fun _ _ _ => le_rfl) (by omega)⟩
      obtain ⟨_, _, _, _, _, hD, hHp, hFp, hMlt, hMhp, hMcp⟩ := hd'
      rw [Nat.sub_zero] at hD hMcp
      refine ⟨hD, hHp, hFp, hMlt, hMhp, fun i hi => ?_⟩
      have huK : i / w < K :=
        lt_of_le_of_lt (Nat.div_le_div_right (show i ≤ bsV.length - 1 by omega))
          (sub_one_div_lt_wordsFor hw (by omega))
      simp only [Nat.zero_add]
      rw [hMcp (i / w) huK]
      have hb := hbitsBs i hi
      rwa [hsh0, Nat.zero_add] at hb
    · -- Bit-shifted arm (`0 < sh < w`, `wbShiftArm`, `15` instrs)
      have hsh_pos : 0 < sh := Nat.pos_of_ne_zero hsh0
      have hbSh : BlockAt p (o + 14 + 1) (wbShiftArm (o + 14 + 1)) := hbShift
      obtain ⟨hbSS, hbSL⟩ := blockAt_app hbSh (by rfl : wbShiftSetup.length = 3)
      obtain ⟨hbrL, hjL, hbBody⟩ :=
        Computational.Proofs.WordRAM.Native.BitsRdAux.loopC_parts hbSL
      simp only [wbShiftStep, List.length_cons, List.length_nil] at hbrL hjL
      let ShiftInv : ℕ → RAMCfg numRegs → Prop := fun k d =>
        k ≤ K ∧ d.data.regs rONE = 1 ∧ d.data.regs rZ = 0 ∧
        d.data.regs rSB = sh ∧ d.data.regs rR = w - sh ∧ d.data.regs rI = (1 <<< sh) - 1 ∧
        d.data.regs rN = k ∧
        d.data.regs rC = base + pre.length / w + (K - k) ∧
        d.data.regs rD = hp0 + 1 + (K - k) ∧
        d.data.regs regHp = hp0 ∧ d.data.regs regFp = c0.data.regs regFp ∧
        (∀ a < hp0, d.data.mem a = c0.data.mem a) ∧
        d.data.mem hp0 = bsV.length ∧
        (∀ u < K - k, ∃ hi,
          d.data.mem (hp0 + 1 + u) =
            wbShiftWord w sh (c0.data.mem (base + pre.length / w + u)) hi ∧
          (base + pre.length / w + u + 1 < hp0 →
            hi = c0.data.mem (base + pre.length / w + u + 1)))
      have hSSBT := (DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
        wbShiftSetup _ hbSS (Pre := PreMid) (B := fun _ => B₀)
        (fun d hd => by
          obtain ⟨h1, _, hWR, _, _, hSB, _, _, _, _⟩ := hd
          have hsubF : Fits w (w - sh) := lt_of_le_of_lt (Nat.sub_le w sh) Nat.lt_two_pow_self
          have h1shF : Fits w (1 <<< sh) := (wbShiftWord_parts (hi := 0) hsh_lt (Nat.two_pow_pos w)).1
          have hmskF : Fits w ((1 <<< sh) - 1) := fits_mono h1shF (Nat.sub_le _ _)
          dsimp only [wbShiftSetup, SafeAll, Safe, exec]
          refine ⟨?_, ?_, ?_, trivial⟩
          · simp +decide [set_regs, RAMBinOp.eval, hWR, hSB, hsubF]
          · simp +decide [set_regs, RAMBinOp.eval, h1, hSB, h1shF]
          · simp +decide [set_regs, RAMBinOp.eval, h1, hSB, hmskF])
        (fun _ _ => by simp [wbShiftSetup, InstrsTouchedBelow, InstrTouchedBelow]))
        (rfl : _ = 3)).mono (Q' := fun _ d' => ShiftInv K d') (fun _ h => h)
        (fun d _ hd _ => by
          obtain ⟨h1, hZ, hWR, hD, hC, hSB, hN, hHp, hFp, hM⟩ := hd
          refine ⟨le_rfl,
            by simp +decide [wbShiftSetup, exec, set_regs, h1],
            by simp +decide [wbShiftSetup, exec, set_regs, hZ],
            by simp +decide [wbShiftSetup, exec, set_regs, hSB],
            by simp +decide [wbShiftSetup, exec, set_regs, RAMBinOp.eval, hWR, hSB],
            by simp +decide [wbShiftSetup, exec, set_regs, RAMBinOp.eval, h1, hSB],
            by simp +decide [wbShiftSetup, exec, set_regs, hN],
            by simp +decide [wbShiftSetup, exec, set_regs, hC],
            by simp +decide [wbShiftSetup, exec, set_regs, hD],
            by simp +decide [wbShiftSetup, exec, set_regs, hHp],
            by simp +decide [wbShiftSetup, exec, set_regs, hFp],
            fun a ha => by
              simp +decide [wbShiftSetup, exec, set_regs]
              rw [hM, Function.update_of_ne (by omega)],
            by simp +decide [wbShiftSetup, exec, set_regs, hM],
            fun _ hu => by simp at hu⟩)
        (fun _ _ _ => le_rfl) le_rfl
      have hStep : ∀ k, DetBT (spec := spec) w M p (o + 14 + 1 + 3 + 1) 10 (ShiftInv (k + 1))
          (execs wbShiftStep) (fun _ d' => ShiftInv k d') 10 (fun _ => B₀) := by
        intro k
        refine (DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
          wbShiftStep _ hbBody (Pre := ShiftInv (k + 1)) (B := fun _ => B₀)
          (fun d hd => ?_) (fun d hd => ?_)) (rfl : _ = 10)).mono
          (fun _ h => h) (fun d _ hd _ => ?_) (fun _ _ _ => le_rfl) le_rfl
        · obtain ⟨hkK, h1, _, hSB, hR, hI, hN, hC, hD, _, _, hMlt, _, _⟩ := hd
          have hjK : K - (k + 1) < K := by omega
          have hsrc := hj_src (K - (k + 1)) hjK
          have hsrc_lt_hp : base + pre.length / w + (K - (k + 1)) < hp0 := by omega
          have hlo_eq : d.data.mem (base + pre.length / w + (K - (k + 1))) =
              c0.data.mem (base + pre.length / w + (K - (k + 1))) := hMlt _ hsrc_lt_hp
          have hlo_lt : d.data.mem (base + pre.length / w + (K - (k + 1))) < 2 ^ w := by
            rw [hlo_eq]; exact hj_lo_lt _ hjK
          obtain ⟨_, hshrF, handF, hshlF, horF⟩ :=
            wbShiftWord_parts (hi := d.data.mem (base + pre.length / w + (K - (k + 1)) + 1))
              hsh_lt hlo_lt
          have hCF : Fits w (base + pre.length / w + (K - (k + 1)) + 1) :=
            fits_mono hfit (by dsimp only [B₀, hp0, base, tD0, wordBaseTD]; omega)
          have hDF : Fits w (hp0 + 1 + (K - (k + 1)) + 1) :=
            fits_mono hfit (by dsimp only [B₀, hp0, tD0, wordBaseTD]; omega)
          have hNF : Fits w k := fits_mono hK_fit (by omega)
          dsimp only [wbShiftStep, SafeAll, Safe, exec]
          refine ⟨trivial, ?_, ?_, trivial, ?_, ?_, ?_, trivial, ?_, ?_, trivial⟩
          · simp +decide [set_regs, RAMBinOp.eval, hC, hSB]; exact hshrF
          · simp +decide [set_regs, RAMBinOp.eval, hC, h1, hCF]
          · simp +decide [set_regs, RAMBinOp.eval, hC, h1, hI]; exact handF
          · simp +decide [set_regs, RAMBinOp.eval, hC, h1, hI, hR]; exact hshlF
          · simp +decide [set_regs, RAMBinOp.eval, hC, h1, hSB, hI, hR]
            exact horF
          · simp +decide [set_regs, RAMBinOp.eval, hD, h1, hDF]
          · simp +decide [set_regs, RAMBinOp.eval, hN, h1, hNF]
        · obtain ⟨hkK, h1, _, _, _, _, _, hC, hD, _, _, _, _, _⟩ := hd
          have hjK : K - (k + 1) < K := by omega
          have hsrc := hj_src (K - (k + 1)) hjK
          simp +decide [wbShiftStep, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
            RAMBinOp.eval, hC, hD, h1]
          dsimp only [B₀, hp0, base, tD0, wordBaseTD]; omega
        · obtain ⟨hkK, h1, hZ, hSB, hR, hI, hN, hC, hD, hHp, hFp, hMlt, hMhp, hMcp⟩ := hd
          have hjK : K - (k + 1) < K := by omega
          have hsrc := hj_src (K - (k + 1)) hjK
          have hsrc_lt_hp : base + pre.length / w + (K - (k + 1)) < hp0 := by omega
          refine ⟨by omega,
            by simp +decide [wbShiftStep, exec, set_regs, h1],
            by simp +decide [wbShiftStep, exec, set_regs, hZ],
            by simp +decide [wbShiftStep, exec, set_regs, hSB],
            by simp +decide [wbShiftStep, exec, set_regs, hR],
            by simp +decide [wbShiftStep, exec, set_regs, hI],
            by simp +decide [wbShiftStep, exec, set_regs, RAMBinOp.eval, hN, h1],
            by simp +decide [wbShiftStep, exec, set_regs, RAMBinOp.eval, hC, h1]; omega,
            by simp +decide [wbShiftStep, exec, set_regs, RAMBinOp.eval, hD, h1]; omega,
            by simp +decide [wbShiftStep, exec, set_regs, hHp],
            by simp +decide [wbShiftStep, exec, set_regs, hFp],
            fun a ha => ?_, ?_, fun u hu => ?_⟩
          · simp +decide [wbShiftStep, exec, set_regs, hD]
            rw [Function.update_of_ne (by omega)]
            exact hMlt a ha
          · simp +decide [wbShiftStep, exec, set_regs, hD]
            rw [Function.update_of_ne (by omega)]
            exact hMhp
          · simp +decide [wbShiftStep, exec, set_regs, RAMBinOp.eval, hD, hC, h1, hSB, hI, hR]
            by_cases huEq : u = K - (k + 1)
            · subst huEq
              rw [Function.update_self, hMlt _ hsrc_lt_hp]
              exact ⟨d.data.mem (base + pre.length / w + (K - (k + 1)) + 1), rfl,
                fun hlt1 => hMlt _ hlt1⟩
            · rw [Function.update_of_ne (by omega)]
              exact hMcp u (by omega)
      obtain ⟨gL, hLBT⟩ := detBT_loop (spec := spec) (w := w) (M := M) (p := p) (.eq rN rZ)
        ShiftInv B₀ hbrL hjL
        (fun _ _ _ h => h)
        (fun d _ hd => by simp [condHolds, hd.2.2.2.2.2.2.1, hd.2.2.1])
        (fun k d _ hd => by simp [condHolds, hd.2.2.2.2.2.2.1, hd.2.2.1])
        hStep K
      have hShiftBT := DetBT.len_eq (detBT_seq hSSBT
        (DetBT.len_eq hLBT (by rfl : 10 + 2 = 12))
        (fun _ _ _ h => h) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
        (by rfl : 3 + 12 = 15)
      have hIte := DetBT.len_eq (detBT_ite_false (.eq rSB rZ) (Pre := PreMid) (B := fun _ => B₀)
        hbrC hjC hShiftBT
        (fun d _ hd => by simp [condHolds, hd.2.2.2.2.2.1, hd.2.1, hsh0])
        (fun d _ hd => hd)
        (fun _ _ _ => le_rfl)) (by rfl : 15 + 2 + 7 = 24)
      refine ⟨_, hIte.mono (fun _ h => h) (fun _ _ _ hd' => ?_) (fun _ _ _ => le_rfl)
        (by simp only [wbShiftSetup, List.length_cons, List.length_nil]; omega)⟩
      obtain ⟨_, _, _, _, _, _, _, _, hD, hHp, hFp, hMlt, hMhp, hMcp⟩ := hd'.2
      rw [Nat.sub_zero] at hD hMcp
      refine ⟨by rw [goto_data]; exact hD, by rw [goto_data]; exact hHp,
        by rw [goto_data]; exact hFp,
        fun a ha => by rw [goto_data]; exact hMlt a ha,
        by rw [goto_data]; exact hMhp, fun i hi => ?_⟩
      have huK : i / w < K :=
        lt_of_le_of_lt (Nat.div_le_div_right (show i ≤ bsV.length - 1 by omega))
          (sub_one_div_lt_wordsFor hw (by omega))
      simp only [Nat.zero_add]
      obtain ⟨hi_val, hmem_u, hhi_eq⟩ := hMcp (i / w) huK
      rw [goto_data, hmem_u, wbShiftWord_testBit hsh_lt (hj_lo_lt (i / w) huK) (Nat.mod_lt i hw)]
      have hb := hbitsBs i hi
      by_cases hlt : sh + i % w < w
      · simp only [hlt, ↓reduceIte]
        have hq_eq : (sh + i) / w = i / w := by
          have hdecomp : sh + i = (i / w) * w + (sh + i % w) := by
            have := Nat.div_add_mod' i w; omega
          rw [hdecomp, Nat.mul_comm (i / w) w, Nat.mul_add_div hw,
            Nat.div_eq_of_lt hlt, Nat.add_zero]
        have hr_eq : (sh + i) % w = sh + i % w := by
          have hdecomp : sh + i = (i / w) * w + (sh + i % w) := by
            have := Nat.div_add_mod' i w; omega
          rw [hdecomp, Nat.mul_comm (i / w) w, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        rwa [hq_eq, hr_eq] at hb
      · simp only [hlt, ↓reduceIte]
        have hlt2 : sh + i % w - w < w := by have := Nat.mod_lt i hw; omega
        have hdecomp : sh + i = (i / w + 1) * w + (sh + i % w - w) := by
          have := Nat.div_add_mod' i w; rw [Nat.add_mul, Nat.one_mul]; omega
        have hq_eq : (sh + i) / w = i / w + 1 := by
          rw [hdecomp, Nat.mul_comm (i / w + 1) w, Nat.mul_add_div hw,
            Nat.div_eq_of_lt hlt2, Nat.add_zero]
        have hr_eq : (sh + i) % w = sh + i % w - w := by
          rw [hdecomp, Nat.mul_comm (i / w + 1) w, Nat.mul_add_mod,
            Nat.mod_eq_of_lt hlt2]
        have hhi_in : base + pre.length / w + (i / w) + 1 < hp0 := by
          have hmul_le : (pre.length / w + (i / w) + 1) * w ≤ pre.length + i := by
            have hpre_dm := Nat.div_add_mod' pre.length w
            change (pre.length / w + i / w + 1) * w ≤ pre.length + i
            rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
            have : sh = pre.length % w := rfl
            have := Nat.div_add_mod' i w
            omega
          have hwf_lt : pre.length / w + (i / w) + 1 < wordsFor w (pre.length + bsV.length) := by
            have h1 : pre.length / w + (i / w) + 1 =
                ((pre.length / w + (i / w) + 1) * w) / w := (Nat.mul_div_cancel _ hw).symm
            rw [h1]
            exact lt_of_le_of_lt
              (Nat.div_le_div_right
                (show (pre.length / w + (i / w) + 1) * w ≤ (pre.length + bsV.length) - 1 by omega))
              (sub_one_div_lt_wordsFor hw (by omega))
          omega
        rw [hhi_eq hhi_in]
        rwa [hq_eq, hr_eq, ← Nat.add_assoc] at hb
  obtain ⟨gCp, hCopyBT⟩ := hCopy
  -- 4. `wbPost` (`2` instrs)
  have hPostBT := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    wbPost _ hbPost (Pre := PostCopy) (B := fun _ => B₀)
    (fun _ _ => by simp [wbPost, SafeAll, Safe])
    (fun _ _ => by simp [wbPost, InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 2)
  have hTailBT := DetBT.len_eq (detBT_seq hCopyBT hPostBT
    (fun _ _ _ h => h) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 24 + 2 = 26)
  have hAllBT := DetBT.len_eq (detBT_seq hPreBT hTailBT
    (fun _ _ _ h => h.2) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl))
    (by rfl : 14 + 26 = wordBaseDesLen)
  refine ⟨_, hAllBT.mono (fun _ h => h) (fun c _ hc ⟨_, hpost, _⟩ => ?_)
    (fun _ _ _ => le_rfl)
    (by simp only [wbInit, wbPost, List.length_cons, List.length_nil]
        dsimp only [K, tD0, wordBaseTD] at hK_le ⊢; omega)⟩
  subst c
  intro _
  obtain ⟨hD, hHp, hFp, hMlt, hMhp, hBits0⟩ := hpost
  have heHp : (execs wbPost (gCp (gWF (execs (wbInit w) c0)))).data.regs regHp = hp0 + 1 + K := by
    simp +decide [wbPost, exec, set_regs, hD]
  have heX : (execs wbPost (gCp (gWF (execs (wbInit w) c0)))).data.regs regX = hp0 := by
    simp +decide [wbPost, exec, set_regs, hHp]
  have heFp : (execs wbPost (gCp (gWF (execs (wbInit w) c0)))).data.regs regFp =
      c0.data.regs regFp := by
    simp +decide [wbPost, exec, set_regs, hFp]
  have heMem : (execs wbPost (gCp (gWF (execs (wbInit w) c0)))).data.mem =
      (gCp (gWF (execs (wbInit w) c0))).data.mem := by
    simp +decide [wbPost, exec, set_regs]
  refine ⟨?_, by rw [heHp]; omega,
    by rw [heHp]; dsimp only [K, tD0, wordBaseTD] at hK_le ⊢; omega,
    fun a ha => by rw [heMem]; exact hMlt a ha, heFp⟩
  rw [heHp, heX, heMem]
  exact ⟨by omega, hfBs, ⟨hMhp, hbhp, le_rfl, (bitsAt_zero_iff hw _ _ _).1 hBits0⟩⟩

theorem wordBase_desFOKN {S₀ : Sig} {w : ℕ} (hw : 0 < w)
    (enc : (b : S₀.Base) → S₀.den b → List Bool) (b : S₀.Base)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (hc : BlockAt p o (wordBaseDesCode w o)) :
    DesFOKN (spec := spec) w M enc p o wordBaseDesLen hb regC regQ regT regX (· = regFp)
      (.base b) (wordBaseTD w) (fun bs v => bs = enc b v ∧ Fits w bs.length) := by
  intro pre bs v ⟨hbs, hfBs⟩
  obtain ⟨g, hg⟩ := wordBase_detBT (spec := spec) hw enc b M p o hb hc pre bs v hbs hfBs
  have hNQ := noQ_of_block hc (qfree_wordBaseDesCode w o)
  rw [wordBaseDesCode_length] at hNQ
  have hDet : DetB (spec := spec) w M p o wordBaseDesLen
      (DesFPreN w hb regC regQ regT (wordBaseTD w bs.length) pre bs) g
      (fun c e =>
        Repr w enc hb (e.data.regs regHp) e.data.mem (.base b) v (e.data.regs regX) ∧
        c.data.regs regHp ≤ e.data.regs regHp ∧
        e.data.regs regHp ≤ c.data.regs regHp + wordBaseTD w bs.length ∧
        (∀ a < c.data.regs regHp, e.data.mem a = c.data.mem a) ∧
        e.data.regs regFp = c.data.regs regFp)
      (wordBaseTD w bs.length) :=
    hg.mono' (fun _ h => h) (fun _ _ _ ⟨hq, _⟩ => hq) le_rfl
  refine ⟨g, hDet.mono (fun _ h => h) (fun c c' ⟨hpc, hpre⟩ ⟨hpc', hc'eq, hpost⟩ => ?_) le_rfl⟩
  subst hc'eq
  exact ⟨hpc', hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1,
    DetB.queries hDet hNQ hpc hpre, fun i hi => by subst hi; exact hpost.2.2.2.2⟩

theorem wordBase_desFOKN_cap17 {S₀ : Sig} {w : ℕ} (hw : 0 < w)
    (enc : (b : S₀.Base) → S₀.den b → List Bool) (b : S₀.Base)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (hc : BlockAt p o (wordBaseDesCode w o)) :
    DesFOKN (spec := spec) w M enc p o wordBaseDesLen hb regC regQ regT regX (· = regFp)
      (.base b) (wordBaseTD w) (fun bs v => bs = enc b v ∧ bs.length ≤ 2 ^ 17) := by
  intro pre bs v ⟨hbs, h17⟩
  by_cases hf : Fits w bs.length
  · exact wordBase_desFOKN hw enc b M p o hb hc pre bs v ⟨hbs, hf⟩
  · have hw18 : w < 18 := by
      by_contra hge
      exact hf (lt_of_le_of_lt h17 (lt_of_lt_of_le (by decide : 2 ^ 17 < 2 ^ 18)
        (Nat.pow_le_pow_right (by decide) (by omega))))
    have htD : bs.length ≤ wordBaseTD w bs.length := by
      unfold wordBaseTD; simp only [hw18, ↓reduceIte]; omega
    refine ⟨id, ⟨fun c ⟨_, hc'⟩ _ _ => ?_, fun c ⟨_, hc'⟩ _ _ => ?_⟩⟩
    · exact absurd (fits_mono hc'.2.2.2.2.2.2 (le_trans htD (Nat.le_add_left _ _))) hf
    · exact absurd (fits_mono hc'.2.2.2.2.2.2 (le_trans htD (Nat.le_add_left _ _))) hf

end WordBaseDes

/-! ### 2.2 Single-tag `AGuardOKAt` and `.dl` / `.ij` `RecvResult` guard (`rrGuardBlk`) -/

section GuardAt

open Computational.Proofs.WordRAM.Compile.SpecG (AnsBits AGuardOK WordsAt)
open Computational.Proofs.WordRAM.Compile.Phase (regOut regSt)
open Computational.Proofs.WordRAM.Compile.LenGuard (runIn_next runIn_bin_fault runIn_halt)
open Computational.Proofs.WordRAM.RamLib.Run (InR runIn runIn_out obind)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec)
open Computational.Proofs.WordRAM.RamLib.Instr (adv adv_pc goto_pc ramStep_bin ramStep_const
  ramStep_branch ramStep_jump)
open Computational.Proofs.WordRAM.Native.LeafSpec (RdPre RdPost rdNatT)
open Computational.Proofs.WordRAM.Native.BitsRd (rdNatOK)

open Classical in
/-- Single-tag answer-guard contract with `ext` extra fit headroom above `regs out + regs qlen`.
`queryTailN_at` and `queryPrimOKN_stk` only ever invoke the guard on the single tag `g` being
compiled, where `PreQ` already guarantees `Fits w (regs out + regs qlen + ext)`. -/
@[expose] def AGuardOKAt {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    (w : ℕ) (M : RAMMacros) (ext : ℕ) (A : AnsPred I) (g : I.Tag)
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (p : RAMProgram numRegs) (o len : ℕ) (qlen out outLen : Fin numRegs) (tG : ℕ → ℕ) : Prop :=
  ∀ (x : (I.dom g).denote) (y : (I.cod g).denote) {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)],
  ∃ gG : RAMCfg numRegs → RAMCfg numRegs,
    BlockSpec (spec := spec) w M p o len
      (fun c => AnsBits w out outLen c
          (BitCodec.encode (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)) ∧
        c.data.regs qlen = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length ∧
        Fits w (c.data.regs out + c.data.regs qlen + ext))
      (fun c c' => c' = gG c ∧ c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.regs out = c.data.regs out ∧ c'.data.regs outLen = c.data.regs outLen ∧
        c'.data.regs qlen = c.data.regs qlen)
      (tG (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length)
      (fun c => pure (if A g x y then some (gG c) else none))

/-- **6-instruction zero-touching static answer-length guard (`|bs| ≤ cap`):**
checks `outLen - qlen ≤ cap` and halts with `rD := 0; .halt rD rD` (`Finset.Ico 0 0 = ∅`) on
over-cap answers so no `.halt` ever touches addresses above `bankSize`. -/
@[expose] def zeroLenGuardBlk (cap o : ℕ) : List (RAMInstr numRegs) :=
  [.bin .sub rD regT regQ,
   .const rX cap,
   .branch (.lt rX rD) (o + 4),
   .jump (o + 6),
   .const rD 0,
   .halt rD rD]

theorem zeroLenGuardBlk_length (cap o : ℕ) : (zeroLenGuardBlk cap o).length = 6 := rfl

theorem sp_zeroLenGuardBlk {N cap o : ℕ} (hcap : cap ≤ N) (ho : o + 6 ≤ N) :
    (zeroLenGuardBlk cap o).length = 6 ∧ SmallP N (zeroLenGuardBlk cap o) := by
  refine ⟨rfl, ?_⟩
  simp only [zeroLenGuardBlk, SmallP, SmallF, true_and, and_true]
  omega

@[expose] def zeroLenGuardExit (cap o : ℕ) (c : RAMCfg numRegs) : RAMCfg numRegs :=
  let c₁ := adv c (c.data.set rD (c.data.regs regT - c.data.regs regQ)) c.touched
  let c₂ := adv c₁ (c₁.data.set rX cap) c₁.touched
  goto (goto c₂ (o + 3)) (o + 6)

private theorem zeroLenGuardExit_regs (cap o : ℕ) (c : RAMCfg numRegs) (i : Fin numRegs)
    (hd : i ≠ rD) (hx : i ≠ rX) :
    (zeroLenGuardExit cap o c).data.regs i = c.data.regs i := by
  simp [zeroLenGuardExit, RAMData.set, Function.update_of_ne hd, Function.update_of_ne hx]

open Classical in
/-- `zeroLenGuardBlk cap` satisfies `AGuardOKAt` (with `tG := fun _ => 5`) at any tag `g` whose
admissibility predicate is `ansLen x y ≤ cap`. -/
theorem zeroLenGuardOKAt {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w cap ext : ℕ} {M : RAMMacros} {A : AnsPred I} (g : I.Tag)
    (ansLen : (I.dom g).denote → (I.cod g).denote → ℕ)
    (hA : ∀ x y, A g x y ↔ ansLen x y ≤ cap)
    (hsplit : ∀ x y,
      (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)).length =
      (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length + ansLen x y)
    (hext : cap ≤ ext) {p : RAMProgram numRegs} {o : ℕ}
    (hblk : BlockAt p o (zeroLenGuardBlk cap o)) :
    AGuardOKAt w M ext A g p o 6 regQ regC regT (fun _ => 5) := by
  intro x y ι spec _ _
  refine ⟨zeroLenGuardExit cap o, ⟨?_, ?_⟩⟩
  · rintro c ⟨hpc, ⟨hlen, -, -⟩, hq, hFext⟩ Tm hTm
    have h0 : p[c.pc]? = some (.bin .sub rD regT regQ) := by
      simpa [hpc, zeroLenGuardBlk] using hblk 0 (by simp [zeroLenGuardBlk])
    have h1 : p[c.pc + 1]? = some (.const rX cap) := by
      simpa [hpc, zeroLenGuardBlk] using hblk 1 (by simp [zeroLenGuardBlk])
    have h2 : p[c.pc + 1 + 1]? = some (.branch (.lt rX rD) (o + 4)) := by
      simpa [hpc, zeroLenGuardBlk] using hblk 2 (by simp [zeroLenGuardBlk])
    have h3 : p[o + 3]? = some (.jump (o + 6)) := by
      simpa [zeroLenGuardBlk] using hblk 3 (by simp [zeroLenGuardBlk])
    have h4 : p[o + 4]? = some (.const rD 0) := by
      simpa [zeroLenGuardBlk] using hblk 4 (by simp [zeroLenGuardBlk])
    have h5 : p[o + 4 + 1]? = some (.halt rD rD) := by
      simpa [zeroLenGuardBlk] using hblk 5 (by simp [zeroLenGuardBlk])
    have hd0 : c.data.regs regT - c.data.regs regQ = ansLen x y := by
      have := hsplit x y
      rw [hlen, hq]; omega
    have hcap : Fits w cap := fits_mono hFext (by omega)
    have hF0 : Fits w 0 := fits_mono hcap (Nat.zero_le cap)
    simp only at hTm
    by_cases hfit : Fits w (RAMBinOp.sub.eval (c.data.regs regT) (c.data.regs regQ))
    · set c₁ := adv c (c.data.set rD (RAMBinOp.sub.eval (c.data.regs regT) (c.data.regs regQ)))
        c.touched
      set c₂ := adv c₁ (c₁.data.set rX cap) c₁.touched
      rw [runIn_next (by simp only [InR]; omega) (by omega)
        (ramStep_bin w M p c .sub rD regT regQ h0 hfit) (by simp)]
      rw [runIn_next (by simp only [InR, c₁, adv_pc]; omega) (by simp [c₁]; omega)
        (ramStep_const w M p c₁ rX cap (by simpa [c₁] using h1) hcap) (by simp)]
      rw [runIn_next (by simp only [InR, c₂, c₁, adv_pc]; omega) (by simp [c₂, c₁]; omega)
        (ramStep_branch w M p c₂ _ (o + 4) (by simpa [c₂, c₁] using h2)) (by simp)]
      have hcnd : condHolds c₂ (.lt rX rD) = decide (cap < ansLen x y) := by
        simp [c₂, c₁, condHolds, RAMData.set, Function.update_of_ne (by decide : rD ≠ rX),
          RAMBinOp.eval, hd0]
      change runIn w M p o (o + 6) Tm
        (goto c₂ (if condHolds c₂ (.lt rX rD) then o + 4 else c.pc + 1 + 1 + 1)) = _
      rw [hcnd]
      by_cases hAy : A g x y
      · have hle : ¬ (cap < ansLen x y) := by
          have := (hA x y).1 hAy; omega
        simp only [hle, decide_false, Bool.false_eq_true, ite_false, hAy, ite_true]
        rw [show c.pc + 1 + 1 + 1 = o + 3 by omega]
        rw [runIn_next (by simp only [InR, goto_pc]; omega) (by simp [c₂, c₁]; omega)
          (ramStep_jump w M p _ (o + 6) (by simpa using h3)) (by simp)]
        rw [runIn_out w M p _ _ _ _ (by simp only [InR, goto_pc]; omega)]
        rfl
      · have hlt : cap < ansLen x y := by
          have := mt (hA x y).2 hAy; omega
        simp only [hlt, decide_true, ite_true, hAy, ite_false]
        rw [runIn_next (by simp only [InR, goto_pc]; omega) (by simp [c₂, c₁]; omega)
          (ramStep_const w M p _ rD 0 (by simpa using h4) hF0) (by simp)]
        exact runIn_halt (by simp only [InR, adv_pc, goto_pc]; omega)
          (by simp [c₂, c₁]; omega) (by simpa using h5)
    · have hAy : ¬ A g x y := by
        intro hAy
        apply hfit
        have := (hA x y).1 hAy
        simp only [RAMBinOp.eval, hd0]
        exact fits_mono hcap this
      simp only [hAy, ite_false]
      exact runIn_bin_fault (by simp only [InR]; omega) (by omega) h0 hfit
  · rintro c ⟨hpc, -⟩ c' hc'
    by_cases hAy : A g x y
    · simp only [hAy, ite_true, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'
      subst hc'
      refine ⟨⟨by simp [zeroLenGuardExit], rfl, by simp [zeroLenGuardExit],
        by simp [zeroLenGuardExit, RAMData.set],
        zeroLenGuardExit_regs cap o c regFp (by decide) (by decide),
        zeroLenGuardExit_regs cap o c regHp (by decide) (by decide),
        zeroLenGuardExit_regs cap o c regC (by decide) (by decide),
        zeroLenGuardExit_regs cap o c regT (by decide) (by decide),
        zeroLenGuardExit_regs cap o c regQ (by decide) (by decide)⟩,
        by simp [zeroLenGuardExit]⟩
    · simp [hAy] at hc'

private theorem flatMap_pair_length : ∀ bs : List Bool,
    (bs.flatMap fun b => [true, b]).length = 2 * bs.length
  | [] => rfl
  | _ :: bs => by simp [List.flatMap_cons, flatMap_pair_length bs]; omega

theorem encode_nat_length (n : ℕ) :
    (BitCodec.encode n).length = 2 * (natToBits n).length + 2 := by
  change (((natToBits n).flatMap fun b => [true, b]) ++ [false, false]).length = _
  rw [List.length_append, flatMap_pair_length]
  rfl

theorem natToBits_length_le_iff : ∀ (k n : ℕ), (natToBits n).length ≤ k ↔ n < 2 ^ k
  | 0, 0 => by simp [natToBits]
  | 0, n + 1 => by simp [natToBits]
  | k + 1, 0 => by simp [natToBits, Nat.two_pow_pos]
  | k + 1, n + 1 => by
      rw [natToBits]
      simp only [List.length_cons, Nat.add_le_add_iff_right, natToBits_length_le_iff k]
      rw [Nat.pow_succ]
      omega

theorem fits_iff_encode_nat_le (w n : ℕ) :
    Fits w n ↔ (BitCodec.encode n).length ≤ 2 * w + 2 := by
  unfold Fits
  rw [encode_nat_length, ← natToBits_length_le_iff]
  omega

private theorem two_mul_add_two_lt_two_pow : ∀ {w : ℕ}, 4 ≤ w → 2 * w + 2 < 2 ^ w
  | 4, _ => by decide
  | w + 5, _ => by
      have ih := two_mul_add_two_lt_two_pow (w := w + 4) (by omega)
      rw [Nat.pow_succ]
      omega

/-- `Fits w` check on the two `ℕ` counters (`t`, `i`) of an `Option (SM.RecvResult M)` answer. -/
@[expose] def rrFitsW {M : Type} (w : ℕ) : Option (CryptoGames.SM.RecvResult M) → Prop
  | none => True
  | some .rejected => True
  | some (.accepted t i _) => Fits w t ∧ Fits w i

def rrInit (w : ℕ) : List (RAMInstr numRegs) :=
  [.copy regOut regC, .copy regSt regT, .const rWR w, .const rONE 1, .const rZ 0,
   .bin .div rX regQ rWR, .bin .add rC regC rX, .bin .mod rSB regQ rWR]

def rrChkNat (o : ℕ) : List (RAMInstr numRegs) :=
  [.copy rR rSB] ++ rdNat (o + 1) ++
    [.bin .sub rD rSB rR, .bin .add rX rWR rWR, .bin .add rX rX rONE, .bin .add rX rX rONE]

def rrInnerIte (o : ℕ) : List (RAMInstr numRegs) :=
  iteC (.lt rX rD) o (fun _ => [.const rN 1]) (fun _ => [.const rN 0])

def rrAcceptedArm (o : ℕ) : List (RAMInstr numRegs) :=
  rrChkNat o ++
    iteC (.lt rX rD) (o + 53) (fun o2 => rrChkNat o2 ++ rrInnerIte (o2 + 53))
      (fun _ => [.const rN 0])

def rrSomeArm (o : ℕ) : List (RAMInstr numRegs) :=
  rdBit rC rSB ++ iteC (.eq rT rZ) (o + 8) rrAcceptedArm (fun _ => [.const rN 1])

def rrCheckBody (w o : ℕ) : List (RAMInstr numRegs) :=
  rrInit w ++ rdBit rC rSB ++
    iteC (.eq rT rZ) (o + 16) rrSomeArm (fun _ => [.const rN 1]) ++
    [.copy regC regOut, .copy regT regSt]

def rrExit (o : ℕ) : List (RAMInstr numRegs) :=
  [.branch (.eq rN rZ) (o + 2), .jump (o + 3), .halt rZ rZ]

/-- Native answer guard for `.dl` / `.ij` (`Option (SM.RecvResult (Plain ℓ))`):
1. `zeroLenGuardBlk cap o` (`6` instrs) faults/halts with `rD = 0` (`Finset.Ico 0 0 = ∅`) whenever
   `|bs| > cap`;
2. `rrCheckBody w (o + 6)` (`145` instrs) deterministically inspects the `Option` tag, the
   `RecvResult` tag, and (when `.accepted t i m?`) the framed-`ℕ` bit lengths of `t` and `i` via
   `rdNat`, setting `rN = 1` iff `Fits w t ∧ Fits w i` and restoring `regC` and `regT`;
3. `rrExit (o + 151)` (`3` instrs) jumps to `o + 154` on `rN = 1` and executes `.halt rZ rZ`
   (`rZ = 0`) on `rN = 0`. -/
@[expose] def rrGuardBlk (w cap o : ℕ) : List (RAMInstr numRegs) :=
  zeroLenGuardBlk cap o ++ (rrCheckBody w (o + 6) ++ rrExit (o + 151))

@[expose] def rrGuardLen : ℕ := 154

@[expose] def rrGuardTime (n : ℕ) : ℕ := 32 * n + 200

theorem monotone_rrGuardTime : Monotone rrGuardTime := fun _ _ h => by
  unfold rrGuardTime; omega

private theorem rrChkNat_length (o : ℕ) : (rrChkNat o).length = 53 := by
  simp [rrChkNat, rdNat_length]

private theorem rrInnerIte_length (o : ℕ) : (rrInnerIte o).length = 4 := by
  simp [rrInnerIte, iteC]

private theorem rrAcceptedArm_length (o : ℕ) : (rrAcceptedArm o).length = 113 := by
  simp [rrAcceptedArm, iteC, rrChkNat_length, rrInnerIte_length]

private theorem rrSomeArm_length (o : ℕ) : (rrSomeArm o).length = 124 := by
  simp [rrSomeArm, iteC, rdBit, rrAcceptedArm_length]

private theorem rrCheckBody_length (w o : ℕ) : (rrCheckBody w o).length = 145 := by
  simp [rrCheckBody, rrInit, rdBit, iteC, rrSomeArm_length]

theorem rrGuardBlk_length (w cap o : ℕ) : (rrGuardBlk w cap o).length = rrGuardLen := by
  simp [rrGuardBlk, zeroLenGuardBlk_length, rrCheckBody_length, rrExit, rrGuardLen]

theorem sp_rrGuardBlk {N w cap o : ℕ} (h1 : 1 ≤ N) (hw : w ≤ N) (hcap : cap ≤ N)
    (ho : o + rrGuardLen ≤ N) :
    (rrGuardBlk w cap o).length = rrGuardLen ∧ SmallP N (rrGuardBlk w cap o) := by
  unfold rrGuardLen at ho
  refine ⟨rrGuardBlk_length w cap o, ?_⟩
  have hChk : ∀ o', o' + 53 ≤ N → SmallP N (rrChkNat o') := fun o' ho' => by
    unfold rrChkNat
    simp only [smallP_append]
    exact ⟨⟨by simp [SmallP, SmallF], sp_rdNat (by omega)⟩, by simp [SmallP, SmallF]⟩
  have hIn : ∀ o', o' + 4 ≤ N → SmallP N (rrInnerIte o') := fun o' ho' =>
    sp_iteC (lE := 1) (lT := 1) rfl rfl ho'
      (by simp [SmallP, SmallF]; exact h1) (by simp [SmallP, SmallF])
  have hAcc : ∀ o', o' + 113 ≤ N → SmallP N (rrAcceptedArm o') := fun o' ho' => by
    unfold rrAcceptedArm
    rw [smallP_append]
    refine ⟨hChk o' (by omega), sp_iteC (lE := 57) (lT := 1)
      (by simp [rrChkNat_length, rrInnerIte_length]) rfl (by omega) ?_
      (by simp [SmallP, SmallF])⟩
    rw [smallP_append]
    exact ⟨hChk _ (by omega), hIn _ (by omega)⟩
  have hSm : ∀ o', o' + 124 ≤ N → SmallP N (rrSomeArm o') := fun o' ho' => by
    unfold rrSomeArm
    rw [smallP_append]
    exact ⟨sp_rdBit N rC rSB,
      sp_iteC (lE := 113) (lT := 1) (rrAcceptedArm_length _) rfl (by omega)
        (hAcc _ (by omega)) (by simp [SmallP, SmallF]; exact h1)⟩
  unfold rrGuardBlk
  rw [smallP_append]
  refine ⟨(sp_zeroLenGuardBlk hcap (by omega)).2, ?_⟩
  rw [smallP_append]
  refine ⟨?_, by simp [rrExit, SmallP, SmallF]; omega⟩
  unfold rrCheckBody
  simp only [smallP_append]
  refine ⟨⟨⟨by simp [rrInit, SmallP, SmallF]; omega, sp_rdBit N rC rSB⟩, ?_⟩,
    by simp [SmallP, SmallF]⟩
  exact sp_iteC (lE := 124) (lT := 1) (rrSomeArm_length _) rfl (by omega)
    (hSm _ (by omega)) (by simp [SmallP, SmallF]; exact h1)

theorem qfree_rrCheckBody (w o : ℕ) : QFree (rrCheckBody w o) := by
  have hqBody : ∀ o', QFree (rdNatBody o') := fun o' => by
    unfold rdNatBody
    refine QFree.append (qfree_lit rfl) (QFree.append ?_ (QFree.cons rfl (qfree_lit rfl)))
    exact qfree_iteC _ _ _ _
      (fun _ => qfree_iteC _ _ _ _ (fun _ => qfree_lit rfl) (fun _ => qfree_lit rfl))
      (fun _ => qfree_lit rfl)
  have hqNat : ∀ o', QFree (rdNat o') := fun o' => by
    unfold rdNat loopC
    refine QFree.append (QFree.append (QFree.append (qfree_lit rfl) (qfree_lit rfl))
      (qfree_lit rfl)) ?_
    exact QFree.append (QFree.cons rfl (QFree.append (hqBody _) (qfree_lit rfl))) (qfree_lit rfl)
  have hqChk : ∀ o', QFree (rrChkNat o') := fun o' =>
    ((qfree_lit rfl).append (hqNat (o' + 1))).append (qfree_lit rfl)
  have hqIn : ∀ o', QFree (rrInnerIte o') := fun o' =>
    qfree_iteC _ _ _ _ (fun _ => qfree_lit rfl) (fun _ => qfree_lit rfl)
  have hqAcc : ∀ o', QFree (rrAcceptedArm o') := fun o' =>
    (hqChk o').append (qfree_iteC _ _ _ _
      (fun o2 => (hqChk o2).append (hqIn (o2 + 53))) (fun _ => qfree_lit rfl))
  have hqSm : ∀ o', QFree (rrSomeArm o') := fun o' =>
    (qfree_lit rfl).append (qfree_iteC _ _ _ _ hqAcc (fun _ => qfree_lit rfl))
  exact (((qfree_lit rfl).append (qfree_lit rfl)).append
    (qfree_iteC _ _ _ _ hqSm (fun _ => qfree_lit rfl))).append (qfree_lit rfl)

theorem qfree_rrGuardBlk (w cap o : ℕ) : QFree (rrGuardBlk w cap o) :=
  (qfree_lit rfl).append ((qfree_rrCheckBody w (o + 6)).append (qfree_lit rfl))

private theorem rrChkNat_detBT {w : ℕ} (hw4 : 4 ≤ w) {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs) (n : ℕ) (rest : List Bool) (o : ℕ)
    (hb : BlockAt p o (rrChkNat o)) :
    ∃ g, DetBT (spec := spec) w M p o 53
      (fun c => RdPre w (BitCodec.encode n ++ rest) c) g
      (fun c c' =>
        c'.data.regs rD = (BitCodec.encode n).length ∧
        c'.data.regs rX = 2 * w + 2 ∧
        c'.data.regs rSB = c.data.regs rSB + (BitCodec.encode n).length ∧
        c'.data.mem = c.data.mem ∧
        c'.data.regs rONE = 1 ∧ c'.data.regs rZ = 0 ∧ c'.data.regs rWR = w ∧
        c'.data.regs rC = c.data.regs rC ∧
        c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.regs regOut = c.data.regs regOut ∧ c'.data.regs regSt = c.data.regs regSt ∧
        c'.data.regs regQ = c.data.regs regQ)
      (1 + rdNatT n + 4)
      (fun c => c.data.regs rC + (c.data.regs rSB + (BitCodec.encode n).length) / w + 1) := by
  obtain ⟨hb0, hbRest⟩ := blockAt_app (b₁ := [.copy rR rSB]) hb rfl
  obtain ⟨hbNat, hbPost⟩ := blockAt_app hbRest (rdNat_length (o + 1))
  let Bfn : RAMCfg numRegs → ℕ :=
    fun c => c.data.regs rC + (c.data.regs rSB + (BitCodec.encode n).length) / w + 1
  have h0 := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p) [.copy rR rSB]
    o hb0 (Pre := fun c => RdPre w (BitCodec.encode n ++ rest) c) (B := Bfn)
    (fun _ _ => by simp [SafeAll, Safe])
    (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 1)
  obtain ⟨gNat, hNat0⟩ := rdNatOK (spec := spec) (w := w) (M := M) (p := p) (o + 1) n hbNat
  have hNatBT := DetBT.len_eq (DetBT.of_detB_blockTouched hNat0
    (rdNat_blockTouched n (o + 1) hbNat)) (rdNat_length (o + 1))
  let postI : List (RAMInstr numRegs) :=
    [.bin .sub rD rSB rR, .bin .add rX rWR rWR, .bin .add rX rX rONE, .bin .add rX rX rONE]
  have h2w2 := two_mul_add_two_lt_two_pow hw4
  have h01 := detBT_seq h0 hNatBT
    (fun c _ hpre _ =>
      ⟨hpre.wpos, by simp [exec, hpre.one], by simp [exec, hpre.zero],
        by simp [exec, hpre.wr], by simpa [exec] using (bitsAt_append.1 hpre.bits).1,
        by simp +decide [exec, set_regs]; exact fits_mono hpre.fit (by simp [List.length_append])⟩)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ _ => by simp [Bfn, exec])
  have hPost := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p) postI
    (o + 1 + 48) hbPost
    (Pre := fun c1 => ∃ c, RdPre w (BitCodec.encode n ++ rest) c ∧
      c1.data.regs rR = c.data.regs rSB ∧
      c1.data.regs rSB = c.data.regs rSB + (BitCodec.encode n).length ∧
      c1.data.regs rWR = w ∧ c1.data.regs rONE = 1)
    (B := fun _ => 0)
    (fun c1 ⟨c, hpre, hR_val, hSB_val, hWR_val, h1_val⟩ => by
      have hD_fit : Fits w (BitCodec.encode n).length :=
        fits_mono hpre.fit (by simp [List.length_append]; omega)
      have h2w : Fits w (w + w) := by unfold Fits; omega
      have h2w1 : Fits w (w + w + 1) := by unfold Fits; omega
      have h2w2' : Fits w (w + w + 1 + 1) := by unfold Fits; omega
      dsimp only [postI, SafeAll, Safe, exec]
      refine ⟨?_, ?_, ?_, ?_, trivial⟩
      · simp [RAMBinOp.eval, hSB_val, hR_val, hD_fit]
      · simp [RAMBinOp.eval, Function.update_of_ne (by decide : rWR ≠ rD), hWR_val, h2w]
      · simp [RAMBinOp.eval, Function.update_of_ne (by decide : rONE ≠ rX),
          Function.update_of_ne (by decide : rONE ≠ rD), hWR_val, h1_val, h2w1]
      · simp [RAMBinOp.eval, Function.update_of_ne (by decide : rONE ≠ rX),
          Function.update_of_ne (by decide : rONE ≠ rD), hWR_val, h1_val, h2w2'])
    (fun _ _ => by simp [postI, InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 4)
  have h012 := DetBT.len_eq (detBT_seq h01 hPost
    (fun c _ hpre ⟨_, _, hSB, _, hR⟩ =>
      ⟨c, hpre,
        by rw [hR rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [exec],
        by rw [hSB]; simp [exec],
        by rw [hR rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [exec, hpre.wr],
        by rw [hR rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [exec, hpre.one]⟩)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ _ => Nat.zero_le _)) (by rfl : (1 + 48) + 4 = 53)
  refine ⟨_, h012.mono (fun _ h => h) (fun c _ hpre ⟨⟨_, hrd⟩, _⟩ => ?_)
    (fun _ _ _ => le_rfl) le_rfl⟩
  obtain ⟨_, hSB, hM, hR⟩ := hrd
  set c1 := gNat (execs [.copy rR rSB] c)
  have hR_val : c1.data.regs rR = c.data.regs rSB := by
    change (gNat (execs [.copy rR rSB] c)).data.regs rR = _
    rw [hR rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [exec]
  have hSB_val : c1.data.regs rSB = c.data.regs rSB + (BitCodec.encode n).length := by
    change (gNat (execs [.copy rR rSB] c)).data.regs rSB = _; rw [hSB]; simp [exec]
  have hWR_val : c1.data.regs rWR = w := by
    change (gNat (execs [.copy rR rSB] c)).data.regs rWR = _
    rw [hR rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [exec, hpre.wr]
  have h1_val : c1.data.regs rONE = 1 := by
    change (gNat (execs [.copy rR rSB] c)).data.regs rONE = _
    rw [hR rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [exec, hpre.one]
  have hM_val : c1.data.mem = c.data.mem := by
    change (gNat (execs [.copy rR rSB] c)).data.mem = _; rw [hM]; rfl
  have hKeep : ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ rR →
      (execs postI c1).data.regs i = c.data.regs i := fun i h1 h2 h3 h4 h5 h6 h7 => by
    have hp : (execs postI c1).data.regs i = c1.data.regs i := by simp [postI, exec, h1, h4]
    rw [hp]; change (gNat (execs [.copy rR rSB] c)).data.regs i = _
    rw [hR i h1 h2 h3 h4 h5 h6]; simp [exec, h7]
  refine ⟨by simp +decide [postI, exec, set_regs, RAMBinOp.eval, hSB_val, hR_val],
    by simp +decide [postI, exec, set_regs, RAMBinOp.eval, hWR_val, h1_val]; omega,
    by simp +decide [postI, exec, set_regs, hSB_val],
    by simp +decide [postI, exec, set_regs, hM_val],
    (hKeep rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hpre.one,
    (hKeep rZ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hpre.zero,
    (hKeep rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hpre.wr,
    hKeep rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hKeep regFp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hKeep regHp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hKeep regOut (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hKeep regSt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hKeep regQ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private theorem rrInnerIte_detBT {w : ℕ} (hw : 0 < w) {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs) (b : Bool) (o : ℕ)
    (hb : BlockAt p o (rrInnerIte o)) :
    ∃ g, DetBT (spec := spec) w M p o 4
      (fun c => decide (c.data.regs rX < c.data.regs rD) = !b) g
      (fun c c' =>
        c'.data.regs rN = (if b then 1 else 0) ∧
        c'.data.mem = c.data.mem ∧
        ∀ i, i ≠ rN → c'.data.regs i = c.data.regs i)
      3 (fun _ => 0) := by
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hb
  simp only [List.length_singleton] at hbr hj hT
  have h1 : Fits w 1 := Nat.one_lt_two_pow (by omega)
  have h0 : Fits w 0 := Nat.two_pow_pos w
  cases b
  · have hTB := (detBT_straight (spec := spec) (w := w) (M := M) (p := p) [.const rN 0] _ hT
      (Pre := fun _ => True) (B := fun _ => 0)
      (fun _ _ => by simp [SafeAll, Safe, h0])
      (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])).mono
      (Q' := fun c c' => c'.data.regs rN = 0 ∧ c'.data.mem = c.data.mem ∧
        ∀ i, i ≠ rN → c'.data.regs i = c.data.regs i)
      (fun _ h => h)
      (fun c _ _ _ => ⟨by simp [exec], by simp [exec], fun i hi => by simp [exec, hi]⟩)
      (fun _ _ _ => le_rfl) le_rfl
    have hI := detBT_ite_true (.lt rX rD)
      (Pre := fun c => decide (c.data.regs rX < c.data.regs rD) = true) (B := fun _ => 0) hbr hj hTB
      (fun c _ hc => by simpa [condHolds] using hc) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)
    exact ⟨_, (DetBT.len_eq hI rfl).mono (fun _ h => h)
      (fun _ _ _ ⟨hN, hM, hR⟩ => ⟨hN, hM, fun i hi => hR i hi⟩) (fun _ _ _ => le_rfl) le_rfl⟩
  · have hEB := (detBT_straight (spec := spec) (w := w) (M := M) (p := p) [.const rN 1] _ hE
      (Pre := fun _ => True) (B := fun _ => 0)
      (fun _ _ => by simp [SafeAll, Safe, h1])
      (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])).mono
      (Q' := fun c c' => c'.data.regs rN = 1 ∧ c'.data.mem = c.data.mem ∧
        ∀ i, i ≠ rN → c'.data.regs i = c.data.regs i)
      (fun _ h => h)
      (fun c _ _ _ => ⟨by simp [exec], by simp [exec], fun i hi => by simp [exec, hi]⟩)
      (fun _ _ _ => le_rfl) le_rfl
    have hI := detBT_ite_false (.lt rX rD)
      (Pre := fun c => decide (c.data.regs rX < c.data.regs rD) = false) (B := fun _ => 0) hbr hj hEB
      (fun c _ hc => by simpa [condHolds] using hc) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)
    exact ⟨_, (DetBT.len_eq hI rfl).mono (fun _ h => h)
      (fun _ _ _ ⟨hN, hM, hR⟩ => ⟨hN, by simpa [goto_data] using hM,
        fun i hi => by simpa [goto_data] using hR i hi⟩) (fun _ _ _ => le_rfl) le_rfl⟩

open Classical in
private theorem rrCheckBody_detBT {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {Msg : Type} [BitCodec Msg] {w cap o : ℕ} (hw4 : 4 ≤ w)
    (M : RAMMacros) (p : RAMProgram numRegs)
    (eQ : List Bool) (rr : Option (CryptoGames.SM.RecvResult Msg))
    (hbsCap : (BitCodec.encode rr).length ≤ cap)
    (hbChk : BlockAt p (o + 6) (rrCheckBody w (o + 6))) :
    let bs := BitCodec.encode rr
    let eP := eQ ++ bs
    ∃ gChk, DetBT (spec := spec) w M p (o + 6) 145
      (fun c => AnsBits w regC regT c eP ∧ c.data.regs regQ = eQ.length ∧
        Fits w (c.data.regs regC + c.data.regs regQ + (2 * w + cap + 4)))
      gChk
      (fun c c' =>
        c'.data.regs rN = (if decide (rrFitsW w rr) then 1 else 0) ∧
        c'.data.regs rZ = 0 ∧
        c'.data.mem = c.data.mem ∧
        c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
        c'.data.regs regQ = c.data.regs regQ)
      (32 * bs.length + 180)
      (fun c => c.data.regs regC + eP.length) := by
  dsimp only
  have hw0 : 0 < w := by omega
  let bs := BitCodec.encode rr
  change bs.length ≤ cap at hbsCap
  let eP := eQ ++ bs
  have heP_eq : eP = eQ ++ bs := rfl
  obtain ⟨hbPre, hbRestor⟩ := blockAt_app hbChk
    (by simp [rrInit, rdBit, iteC, rrSomeArm_length] :
      (rrInit w ++ rdBit rC rSB ++
        iteC (.eq rT rZ) (o + 6 + 16) rrSomeArm (fun _ => [.const rN 1])).length = 143)
  obtain ⟨hbInitRd, hbOuter⟩ := blockAt_app hbPre
    (by rfl : (rrInit w ++ rdBit rC rSB).length = 16)
  obtain ⟨hbInit, hbRd1⟩ := blockAt_app hbInitRd (by rfl : (rrInit w).length = 8)
  obtain ⟨hbrOut, hjOut, hbSome, hbNone⟩ := iteC_parts (p := p) hbOuter
  simp only [rrSomeArm_length, List.length_singleton] at hbrOut hjOut hbNone
  refine detBT_point _ _ _ (fun c0 _ hpre0 => ?_)
  obtain ⟨⟨_, hW, _⟩, hQ0, hFit0⟩ := hpre0
  set B₀ := c0.data.regs regC + eP.length with hB₀
  have hbsPos : 1 ≤ bs.length := by cases rr <;> simp [bs, BitCodec.encode]
  have hePLen : eP.length = eQ.length + bs.length := List.length_append
  have hW' : WordsAt c0.data.mem (c0.data.regs regC) (packBits w (eQ ++ bs)) := heP_eq ▸ hW
  have hbitsBs : BitsAt w c0.data.mem (c0.data.regs regC + eQ.length / w) (eQ.length % w) bs :=
    bitsAt_norm hw0 (bitsAt_of_packBits_append hw0 hW')
  have hmodLt := Nat.mod_lt eQ.length hw0
  have hdivLe := Nat.div_le_self eQ.length w
  have hdivMod : eQ.length / w + eQ.length % w ≤ eQ.length := by
    have := Nat.div_add_mod eQ.length w; have := Nat.mul_le_mul_right (eQ.length / w) hw0; omega
  have hInitBT := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    (rrInit w) (o + 6) hbInit (Pre := fun c => c = c0) (B := fun _ => B₀)
    (fun c ec => by
      subst c
      have hwF : Fits w w := Nat.lt_two_pow_self
      have h1F : Fits w 1 := Nat.one_lt_two_pow (by omega)
      have h0F : Fits w 0 := Nat.two_pow_pos w
      have hdivF : Fits w (c0.data.regs regQ / w) :=
        fits_mono hFit0 (le_trans (Nat.div_le_self _ _) (by omega))
      have haddF : Fits w (c0.data.regs regC + c0.data.regs regQ / w) :=
        fits_mono hFit0 (by have := Nat.div_le_self (c0.data.regs regQ) w; omega)
      have hmodF : Fits w (c0.data.regs regQ % w) := lt_trans (Nat.mod_lt _ hw0) Nat.lt_two_pow_self
      dsimp only [rrInit, SafeAll, Safe, exec]
      refine ⟨trivial, trivial, hwF, h1F, h0F, ?_, ?_, ?_, trivial⟩
      · simp +decide [set_regs, RAMBinOp.eval, hdivF]
      · simp +decide [set_regs, RAMBinOp.eval, haddF]
      · simp +decide [set_regs, RAMBinOp.eval, hmodF])
    (fun _ _ => by simp [rrInit, InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 8)
  obtain ⟨cI, hcI⟩ : ∃ cI, execs (rrInit w) c0 = cI := ⟨_, rfl⟩
  have hcIM : cI.data.mem = c0.data.mem := by rw [← hcI]; simp +decide [rrInit, exec, set_regs]
  have hcIOut : cI.data.regs regOut = c0.data.regs regC := by rw [← hcI]; simp +decide [rrInit, exec, set_regs]
  have hcISt : cI.data.regs regSt = c0.data.regs regT := by rw [← hcI]; simp +decide [rrInit, exec, set_regs]
  have hcIW : cI.data.regs rWR = w := by rw [← hcI]; simp +decide [rrInit, exec, set_regs]
  have hcI1 : cI.data.regs rONE = 1 := by rw [← hcI]; simp +decide [rrInit, exec, set_regs]
  have hcIZ : cI.data.regs rZ = 0 := by rw [← hcI]; simp +decide [rrInit, exec, set_regs]
  have hcIC : cI.data.regs rC = c0.data.regs regC + eQ.length / w := by
    rw [← hcI]; simp +decide [rrInit, exec, set_regs, RAMBinOp.eval, hQ0]
  have hcISB : cI.data.regs rSB = eQ.length % w := by
    rw [← hcI]; simp +decide [rrInit, exec, set_regs, RAMBinOp.eval, hQ0]
  have hcIFp : cI.data.regs regFp = c0.data.regs regFp := by rw [← hcI]; simp +decide [rrInit, exec, set_regs]
  have hcIHp : cI.data.regs regHp = c0.data.regs regHp := by rw [← hcI]; simp +decide [rrInit, exec, set_regs]
  have hcIQ : cI.data.regs regQ = c0.data.regs regQ := by rw [← hcI]; simp +decide [rrInit, exec, set_regs]
  have hRd1BT := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    (rdBit rC rSB) (o + 6 + 8) hbRd1 (Pre := fun c => c = cI) (B := fun _ => B₀)
    (fun c ec => by
      subst c; exact rdBit_safe cI hw0 hcI1 hcIW
        (by rw [hcIC, hcISB]; exact fits_mono hFit0 (by rw [hQ0]; omega)))
    (fun c ec => by
      subst c; refine rdBit_instrsTouchedBelow_rC hcIW ?_
      rw [hcIC, hcISB, Nat.div_eq_of_lt hmodLt]; simp only [hB₀, hePLen]; omega)) (rfl : _ = 8)
  obtain ⟨cR1, hcR1⟩ : ∃ cR1, execs (rdBit rC rSB) cI = cR1 := ⟨_, rfl⟩
  obtain ⟨mR1, hTR1, hSBR1, hRR1⟩ := rdBit_data cI hcI1 hcIW
  rw [hcR1] at mR1 hTR1 hSBR1 hRR1
  have hZR1 : cR1.data.regs rZ = 0 := (hRR1 rZ (by decide) (by decide) (by decide)).trans hcIZ
  have hSeq1 := DetBT.len_eq (detBT_seq hInitBT hRd1BT (fun c _ ec _ => by subst ec; exact hcI)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 8 + 8 = 16)
  have hRestorBT : ∀ d0 : RAMCfg numRegs,
      DetBT (spec := spec) w M p (o + 6 + 143) 2 (fun c => c = d0)
        (execs [.copy regC regOut, .copy regT regSt]) (fun _ _ => True) 2 (fun _ => B₀) := fun d0 =>
    DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      [.copy regC regOut, .copy regT regSt] (o + 6 + 143) hbRestor
      (Pre := fun c => c = d0) (B := fun _ => B₀)
      (fun _ _ => by simp [SafeAll, Safe])
      (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 2)
  rcases hrr : rr with _ | msg
  · have hbs_eq : bs = [false] := by simp [bs, hrr]; rfl
    have hb0 := hbitsBs 0 (by rw [hbs_eq]; simp); simp only [Nat.add_zero, hbs_eq] at hb0
    have hTR1_0 : cR1.data.regs rT = 0 := by rw [hTR1, hcIM, hcIC, hcISB, hb0]; rfl
    have h1F : Fits w 1 := Nat.one_lt_two_pow (by omega)
    have hNoneBT := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      [.const rN 1] _ hbNone (Pre := fun _ => True) (B := fun _ => B₀)
      (fun _ _ => by simp [SafeAll, Safe, h1F])
      (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 1)
    have hIte := DetBT.len_eq (detBT_ite_true (.eq rT rZ) (Pre := fun c => c = cR1)
      (B := fun _ => B₀) hbrOut hjOut hNoneBT
      (fun c _ hc => by subst hc; simp [condHolds, hTR1_0, hZR1])
      (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)) (by rfl : 124 + 2 + 1 = 127)
    obtain ⟨dAfter, hdAfter⟩ : ∃ dAfter,
        execs [.const rN 1] (goto cR1 (o + 6 + 16 + 124 + 2)) = dAfter := ⟨_, rfl⟩
    have hSeq2 := DetBT.len_eq (detBT_seq hSeq1 hIte (fun c _ hc _ => by subst hc; rw [hcI, hcR1])
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 16 + 127 = 143)
    have hSeq3 := DetBT.len_eq (detBT_seq hSeq2 (hRestorBT dAfter)
      (fun c _ hc _ => by subst hc; rw [hcI, hcR1]; exact hdAfter)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 143 + 2 = 145)
    refine ⟨_, hSeq3.mono (fun _ h => h) (fun c _ hc _ => ?_) (fun _ _ _ => le_rfl)
      (by simp [rrInit, rdBit])⟩
    rw [hc, hcI, hcR1, hdAfter]
    rw [decide_eq_true (by trivial : rrFitsW w (none : Option (CryptoGames.SM.RecvResult Msg)))]
    simp +decide [← hdAfter, exec, set_regs, goto_data, mR1, hcIM, hZR1,
      hRR1 regFp (by decide) (by decide) (by decide), hcIFp,
      hRR1 regHp (by decide) (by decide) (by decide), hcIHp,
      hRR1 regOut (by decide) (by decide) (by decide), hcIOut,
      hRR1 regSt (by decide) (by decide) (by decide), hcISt,
      hRR1 regQ (by decide) (by decide) (by decide), hcIQ]
  · obtain ⟨hbRd2, hbMid⟩ := blockAt_app hbSome (by rfl : (rdBit rC rSB).length = 8)
    obtain ⟨hbrMid, hjMid, hbAcc, hbRej⟩ := iteC_parts (p := p) hbMid
    simp only [rrAcceptedArm_length, List.length_singleton] at hbrMid hjMid hbRej
    have h1R1 : cR1.data.regs rONE = 1 := (hRR1 rONE (by decide) (by decide) (by decide)).trans hcI1
    have hWR1 : cR1.data.regs rWR = w := (hRR1 rWR (by decide) (by decide) (by decide)).trans hcIW
    have hCR1 : cR1.data.regs rC = c0.data.regs regC + eQ.length / w :=
      (hRR1 rC (by decide) (by decide) (by decide)).trans hcIC
    have hSBR1' : cR1.data.regs rSB = eQ.length % w + 1 := hSBR1.trans (by rw [hcISB])
    obtain ⟨cS0, hcS0⟩ : ∃ cS0, goto cR1 (o + 6 + 16 + 1) = cS0 := ⟨_, rfl⟩
    have hcS0D : cS0.data = cR1.data := by rw [← hcS0]; exact goto_data _ _
    have hbsGe2 : 2 ≤ bs.length := by
      cases msg <;> simp [bs, hrr, BitCodec.encode, MainSecurity.instBitCodecSMRecvResult]
    have hRd2BT := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
      (rdBit rC rSB) _ hbRd2 (Pre := fun c => c = cS0) (B := fun _ => B₀)
      (fun c ec => by
        subst c; exact rdBit_safe cS0 hw0 (by rw [hcS0D]; exact h1R1) (by rw [hcS0D]; exact hWR1)
          (by rw [hcS0D, hCR1, hSBR1']; exact fits_mono hFit0 (by rw [hQ0]; omega)))
      (fun c ec => by
        subst c; refine rdBit_instrsTouchedBelow_rC (w := w) (by rw [hcS0D]; exact hWR1) ?_
        rw [hcS0D, hCR1, hSBR1']
        have := Nat.div_le_self (eQ.length % w + 1) w
        simp only [hB₀, hePLen]; omega)) (rfl : _ = 8)
    obtain ⟨cR2, hcR2⟩ : ∃ cR2, execs (rdBit rC rSB) cS0 = cR2 := ⟨_, rfl⟩
    obtain ⟨mR2, hTR2, hSBR2, hRR2⟩ :=
      rdBit_data (w := w) cS0 (by rw [hcS0D]; exact h1R1) (by rw [hcS0D]; exact hWR1)
    rw [hcR2] at mR2 hTR2 hSBR2 hRR2
    have hZR2 : cR2.data.regs rZ = 0 :=
      ((hRR2 rZ (by decide) (by decide) (by decide)).trans (by rw [hcS0D])).trans hZR1
    have hr2Keep : ∀ r, r ≠ rX → r ≠ rT → r ≠ rSB → cR2.data.regs r = cI.data.regs r :=
      fun r a b d => ((hRR2 r a b d).trans (by rw [hcS0D])).trans (hRR1 r a b d)
    rcases msg with _ | ⟨t, i, m?⟩
    · have hbs_eq : bs = [true, false] := by
        simp [bs, hrr, BitCodec.encode, MainSecurity.instBitCodecSMRecvResult]
      have hb0 := hbitsBs 0 (by rw [hbs_eq]; simp); simp only [Nat.add_zero, hbs_eq] at hb0
      have hb1 := hbitsBs 1 (by rw [hbs_eq]; simp); simp only [hbs_eq] at hb1
      have hTR1_1 : cR1.data.regs rT = 1 := by rw [hTR1, hcIM, hcIC, hcISB, hb0]; simp
      have hTR2_0 : cR2.data.regs rT = 0 := by rw [hTR2, hcS0D, mR1, hcIM, hCR1, hSBR1', hb1]; simp
      have h1F : Fits w 1 := Nat.one_lt_two_pow (by omega)
      have hRejBT := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
        [.const rN 1] _ hbRej (Pre := fun _ => True) (B := fun _ => B₀)
        (fun _ _ => by simp [SafeAll, Safe, h1F])
        (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 1)
      have hMidIte := DetBT.len_eq (detBT_ite_true (.eq rT rZ) (Pre := fun c => c = cR2)
        (B := fun _ => B₀) hbrMid hjMid hRejBT
        (fun c _ hc => by subst hc; simp [condHolds, hTR2_0, hZR2])
        (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)) (by rfl : 113 + 2 + 1 = 116)
      have hSomeBT := DetBT.len_eq (detBT_seq hRd2BT hMidIte (fun c _ hc _ => by subst hc; exact hcR2)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 8 + 116 = 124)
      have hOuterIte := DetBT.len_eq (detBT_ite_false (.eq rT rZ) (Pre := fun c => c = cR1)
        (B := fun _ => B₀) hbrOut hjOut hSomeBT
        (fun c _ hc => by subst hc; simp [condHolds, hTR1_1, hZR1])
        (fun c _ hc => by subst hc; exact hcS0) (fun _ _ _ => le_rfl)) (by rfl : 124 + 2 + 1 = 127)
      obtain ⟨dAfter, hdAfter⟩ : ∃ dAfter,
          goto (execs [.const rN 1] (goto cR2 (o + 6 + 16 + 1 + 8 + 113 + 2)))
            (o + 6 + 16 + (124 + 2 + 1)) = dAfter := ⟨_, rfl⟩
      have hSeq2 := DetBT.len_eq (detBT_seq hSeq1 hOuterIte (fun c _ hc _ => by subst hc; rw [hcI, hcR1])
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 16 + 127 = 143)
      have hSeq3 := DetBT.len_eq (detBT_seq hSeq2 (hRestorBT dAfter)
        (fun c _ hc _ => by subst hc; rw [hcI, hcR1, hcS0, hcR2, hdAfter])
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 143 + 2 = 145)
      refine ⟨_, hSeq3.mono (fun _ h => h) (fun c _ hc _ => ?_) (fun _ _ _ => le_rfl)
        (by simp [rrInit, rdBit])⟩
      rw [hc, hcI, hcR1, hcS0, hcR2, hdAfter]
      rw [decide_eq_true (by trivial : rrFitsW w (some (CryptoGames.SM.RecvResult.rejected : CryptoGames.SM.RecvResult Msg)))]
      simp +decide [← hdAfter, exec, set_regs, goto_data, mR2, hcS0D, mR1, hcIM, hZR2,
        hr2Keep regFp (by decide) (by decide) (by decide), hcIFp,
        hr2Keep regHp (by decide) (by decide) (by decide), hcIHp,
        hr2Keep regOut (by decide) (by decide) (by decide), hcIOut,
        hr2Keep regSt (by decide) (by decide) (by decide), hcISt,
        hr2Keep regQ (by decide) (by decide) (by decide), hcIQ]
    · have hbs_eq : bs = [true, true] ++ (BitCodec.encode t ++
          (BitCodec.encode i ++ BitCodec.encode m?)) := by
        simp [bs, hrr, BitCodec.encode, MainSecurity.instBitCodecSMRecvResult]
      have hmPos : 1 ≤ (BitCodec.encode m?).length := by cases m? <;> simp [BitCodec.encode]
      have hiGe2 : 2 ≤ (BitCodec.encode i).length := by rw [encode_nat_length]; omega
      have hbs_full : bs.length =
          2 + (BitCodec.encode t).length + (BitCodec.encode i).length +
            (BitCodec.encode m?).length := by rw [hbs_eq]; simp [List.length_append]; omega
      have hb0 := hbitsBs 0 (by rw [hbs_eq]; simp); simp only [Nat.add_zero, hbs_eq] at hb0
      have hb1 := hbitsBs 1 (by rw [hbs_eq]; simp); simp only [hbs_eq] at hb1
      have hTR1_1 : cR1.data.regs rT = 1 := by rw [hTR1, hcIM, hcIC, hcISB, hb0]; simp
      have hTR2_1 : cR2.data.regs rT = 1 := by rw [hTR2, hcS0D, mR1, hcIM, hCR1, hSBR1', hb1]; simp
      have h1R2 : cR2.data.regs rONE = 1 := (hr2Keep rONE (by decide) (by decide) (by decide)).trans hcI1
      have hWR2 : cR2.data.regs rWR = w := (hr2Keep rWR (by decide) (by decide) (by decide)).trans hcIW
      have hCR2 : cR2.data.regs rC = c0.data.regs regC + eQ.length / w :=
        (hr2Keep rC (by decide) (by decide) (by decide)).trans hcIC
      have hSBR2' : cR2.data.regs rSB = eQ.length % w + 2 := hSBR2.trans (by rw [hcS0D, hSBR1'])
      have hbitsPay : BitsAt w c0.data.mem (c0.data.regs regC + eQ.length / w)
          (eQ.length % w + 2) (BitCodec.encode t ++ (BitCodec.encode i ++ BitCodec.encode m?)) := by
        have hbitsBs' := hbitsBs; rw [hbs_eq] at hbitsBs'; exact (bitsAt_append.1 hbitsBs').2
      obtain ⟨hbChkT, hbIteT⟩ := blockAt_app hbAcc (rrChkNat_length _)
      obtain ⟨hbrT, hjT, hbChkI_arm, hbBadT⟩ := iteC_parts (p := p) hbIteT
      have hChkI_len : (rrChkNat (o + 6 + 16 + 1 + 8 + 1 + 53 + 1) ++
          rrInnerIte (o + 6 + 16 + 1 + 8 + 1 + 53 + 1 + 53)).length = 57 := by
        simp [rrChkNat_length, rrInnerIte_length]
      simp only [hChkI_len, List.length_singleton] at hbrT hjT hbBadT
      obtain ⟨hbChkI, hbInI⟩ := blockAt_app hbChkI_arm (rrChkNat_length _)
      obtain ⟨gChkT, hChkT0⟩ := rrChkNat_detBT (spec := spec) hw4 M p t
        (BitCodec.encode i ++ BitCodec.encode m?) _ hbChkT
      obtain ⟨cA0, hcA0⟩ : ∃ cA0, goto cR2 (o + 6 + 16 + 1 + 8 + 1) = cA0 := ⟨_, rfl⟩
      have hcA0D : cA0.data = cR2.data := by rw [← hcA0]; exact goto_data _ _
      have hPreT : RdPre w (BitCodec.encode t ++ (BitCodec.encode i ++ BitCodec.encode m?)) cA0 :=
        ⟨hw0, by rw [hcA0D]; exact h1R2, by rw [hcA0D]; exact hZR2, by rw [hcA0D]; exact hWR2,
          by rw [hcA0D, mR2, hcS0D, mR1, hcIM, hCR2, hSBR2']; exact hbitsPay,
          by rw [hcA0D, hCR2, hSBR2']; exact fits_mono hFit0 (by simp only [List.length_append]; omega)⟩
      let QChk (n : ℕ) (c c' : RAMCfg numRegs) : Prop :=
        c'.data.regs rD = (BitCodec.encode n).length ∧
        c'.data.regs rX = 2 * w + 2 ∧
        c'.data.regs rSB = c.data.regs rSB + (BitCodec.encode n).length ∧
        c'.data.mem = c.data.mem ∧
        c'.data.regs rONE = 1 ∧ c'.data.regs rZ = 0 ∧ c'.data.regs rWR = w ∧
        c'.data.regs rC = c.data.regs rC ∧ c'.data.regs regFp = c.data.regs regFp ∧
        c'.data.regs regHp = c.data.regs regHp ∧ c'.data.regs regOut = c.data.regs regOut ∧
        c'.data.regs regSt = c.data.regs regSt ∧ c'.data.regs regQ = c.data.regs regQ
      have hChkTBT := hChkT0.mono (Pre' := fun c => c = cA0) (Q' := QChk t) (B' := fun _ => B₀)
        (fun c ec => ec ▸ hPreT) (fun _ _ _ h => h)
        (fun c _ ec => by
          subst c; rw [hcA0D, hCR2, hSBR2']
          have := Nat.div_le_self (eQ.length % w + 2 + (BitCodec.encode t).length) w
          simp only [hB₀, hePLen]; omega)
        le_rfl
      by_cases htFit : Fits w t
      · have htLe : (BitCodec.encode t).length ≤ 2 * w + 2 := (fits_iff_encode_nat_le w t).1 htFit
        obtain ⟨gChkI, hChkI0⟩ := rrChkNat_detBT (spec := spec) hw4 M p i (BitCodec.encode m?) _ hbChkI
        obtain ⟨gInI, hInI0⟩ := rrInnerIte_detBT (spec := spec) hw0 M p (decide (Fits w i)) _ hbInI
        have hInIBT := hInI0.mono
          (Q' := fun c c' => c'.data.regs rN = (if decide (Fits w i) then 1 else 0) ∧
            c'.data.mem = c.data.mem ∧ ∀ j, j ≠ rN → c'.data.regs j = c.data.regs j)
          (B' := fun _ => B₀) (fun _ h => h) (fun _ _ _ h => h)
          (fun _ _ _ => Nat.zero_le B₀) le_rfl
        have hChkIBT := hChkI0.mono
          (Pre' := fun d => RdPre w (BitCodec.encode i ++ BitCodec.encode m?) d ∧
            d.data.regs rC = c0.data.regs regC + eQ.length / w ∧
            d.data.regs rSB = eQ.length % w + 2 + (BitCodec.encode t).length)
          (Q' := QChk i) (B' := fun _ => B₀)
          (fun _ h => h.1) (fun _ _ _ h => h)
          (fun d _ ⟨_, hdC, hdSB⟩ => by
            rw [hdC, hdSB]
            have := Nat.div_le_self
              (eQ.length % w + 2 + (BitCodec.encode t).length + (BitCodec.encode i).length) w
            simp only [hB₀, hePLen]; omega)
          le_rfl
        have hBothI := DetBT.len_eq (detBT_seq hChkIBT hInIBT
          (fun c _ _ hq => by
            rw [hq.1, hq.2.1]
            by_cases hiFit : Fits w i
            · have : (BitCodec.encode i).length ≤ 2 * w + 2 := (fits_iff_encode_nat_le w i).1 hiFit
              simp [hiFit]; omega
            · have : ¬ (BitCodec.encode i).length ≤ 2 * w + 2 := mt (fits_iff_encode_nat_le w i).2 hiFit
              simp [hiFit]; omega)
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 53 + 4 = 57)
        have hIteT := DetBT.len_eq (detBT_ite_false (.lt rX rD)
          (Pre := fun d => d.data.regs rD = (BitCodec.encode t).length ∧
            d.data.regs rX = 2 * w + 2 ∧
            RdPre w (BitCodec.encode i ++ BitCodec.encode m?) d ∧
            d.data.regs rC = c0.data.regs regC + eQ.length / w ∧
            d.data.regs rSB = eQ.length % w + 2 + (BitCodec.encode t).length)
          (B := fun _ => B₀) hbrT hjT hBothI
          (fun d _ ⟨hD, hX, _⟩ => by simp [condHolds, hD, hX]; omega)
          (fun d _ ⟨_, _, hrd, hdC, hdSB⟩ =>
            ⟨⟨hrd.wpos, hrd.one, hrd.zero, hrd.wr, hrd.bits, hrd.fit⟩, hdC, hdSB⟩)
          (fun _ _ _ => le_rfl)) (by rfl : 57 + 2 + 1 = 60)
        have hAccBT := DetBT.len_eq (detBT_seq hChkTBT hIteT
          (fun c _ ec hq => by
            subst c; obtain ⟨hDT, hXT, hSBT, hMT, h1T, hZT, hWT, hCT, _⟩ := hq
            have hCT' : (gChkT cA0).data.regs rC = c0.data.regs regC + eQ.length / w :=
              hCT.trans (by rw [hcA0D]; exact hCR2)
            have hSBT' : (gChkT cA0).data.regs rSB = eQ.length % w + 2 + (BitCodec.encode t).length :=
              hSBT.trans (by rw [hcA0D, hSBR2'])
            refine ⟨hDT, hXT, ⟨hw0, h1T, hZT, hWT, ?_, ?_⟩, hCT', hSBT'⟩
            · rw [hMT, hcA0D, mR2, hcS0D, mR1, hcIM, hCT', hSBT']; exact (bitsAt_append.1 hbitsPay).2
            · rw [hCT', hSBT']; exact fits_mono hFit0 (by simp only [List.length_append]; omega))
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 53 + 60 = 113)
        have hMidIte := DetBT.len_eq (detBT_ite_false (.eq rT rZ) (Pre := fun c => c = cR2)
          (B := fun _ => B₀) hbrMid hjMid hAccBT
          (fun c _ hc => by subst hc; simp [condHolds, hTR2_1, hZR2])
          (fun c _ hc => by subst hc; exact hcA0) (fun _ _ _ => le_rfl)) (by rfl : 113 + 2 + 1 = 116)
        have hSomeBT := DetBT.len_eq (detBT_seq hRd2BT hMidIte (fun c _ hc _ => by subst hc; exact hcR2)
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 8 + 116 = 124)
        have hOuterIte := DetBT.len_eq (detBT_ite_false (.eq rT rZ) (Pre := fun c => c = cR1)
          (B := fun _ => B₀) hbrOut hjOut hSomeBT
          (fun c _ hc => by subst hc; simp [condHolds, hTR1_1, hZR1])
          (fun c _ hc => by subst hc; exact hcS0) (fun _ _ _ => le_rfl)) (by rfl : 124 + 2 + 1 = 127)
        have hSeq2 := DetBT.len_eq (detBT_seq hSeq1 hOuterIte (fun c _ hc _ => by subst hc; rw [hcI, hcR1])
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 16 + 127 = 143)
        obtain ⟨dAfter, hdAfter⟩ : ∃ dAfter,
            goto (goto (goto (gInI (gChkI (goto (gChkT cA0)
              (o + 6 + 16 + 1 + 8 + 1 + 53 + 1))))
              (o + 6 + 16 + 1 + 8 + 1 + 53 + (57 + 2 + 1)))
              (o + 6 + 16 + 1 + 8 + (113 + 2 + 1)))
              (o + 6 + 16 + (124 + 2 + 1)) = dAfter := ⟨_, rfl⟩
        have hSeq3 := DetBT.len_eq (detBT_seq hSeq2 (hRestorBT dAfter)
          (fun c _ hc _ => by subst hc; rw [hcI, hcR1, hcS0, hcR2, hcA0, hdAfter])
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 143 + 2 = 145)
        refine ⟨_, hSeq3.mono (fun _ h => h) (fun c _ hc hqAll => ?_) (fun _ _ _ => le_rfl) (by
          have htT : rdNatT t ≤ 32 * (BitCodec.encode t).length + 7 := by unfold rdNatT; rw [encode_nat_length]; omega
          have hiT : rdNatT i ≤ 32 * (BitCodec.encode i).length + 7 := by unfold rdNatT; rw [encode_nat_length]; omega
          simp only [rrInit, rdBit, List.length_cons, List.length_nil]
          rw [← hrr]; change _ ≤ 32 * bs.length + 180; omega)⟩
        have hqT := hqAll.1.2.2.1; have hqI := hqAll.1.2.2.2.1; have hqIn := hqAll.1.2.2.2.2
        rw [hc, hcI, hcR1, hcS0, hcR2, hcA0] at hqT hqI hqIn ⊢; rw [hdAfter]
        obtain ⟨_, _, _, hMT, _, hZT, _, _, hFpT, hHpT, hOutT, hStT, hQT⟩ := hqT
        obtain ⟨_, _, _, hMI, _, hZI, _, _, hFpI, hHpI, hOutI, hStI, hQI⟩ := hqI
        obtain ⟨hNI, hMIn, hRIn⟩ := hqIn
        have hrrDec : decide (rrFitsW w (some (CryptoGames.SM.RecvResult.accepted t i m?))) =
            decide (Fits w i) := by simp [rrFitsW, htFit]
        rw [hrrDec]
        have hdAfterData : dAfter.data = (gInI (gChkI (goto (gChkT cA0)
            (o + 6 + 16 + 1 + 8 + 1 + 53 + 1)))).data := by rw [← hdAfter]; simp [goto_data]
        have hdAfterN : dAfter.data.regs rN = (if decide (Fits w i) = true then 1 else 0) := by
          rw [hdAfterData]; exact hNI
        have hdAfterM : dAfter.data.mem = c0.data.mem := by
          rw [hdAfterData, hMIn, hMI, goto_data, hMT, hcA0D, mR2, hcS0D, mR1, hcIM]
        have hdAfterReg : ∀ r, r ≠ rN →
            (gChkI (goto (gChkT cA0) (o + 6 + 16 + 1 + 8 + 1 + 53 + 1))).data.regs r = (gChkT cA0).data.regs r →
            (gChkT cA0).data.regs r = cA0.data.regs r → dAfter.data.regs r = cR2.data.regs r :=
          fun r hr1 hr2 hr3 => by rw [hdAfterData, hRIn r hr1, hr2, hr3, hcA0D]
        have hdZ : dAfter.data.regs rZ = 0 := by rw [hdAfterData, hRIn rZ (by decide), hZI]
        simp +decide [exec, set_regs, hdAfterN, hdZ, hdAfterM,
          (hdAfterReg regFp (by decide) hFpI hFpT).trans ((hr2Keep regFp (by decide) (by decide) (by decide)).trans hcIFp),
          (hdAfterReg regHp (by decide) hHpI hHpT).trans ((hr2Keep regHp (by decide) (by decide) (by decide)).trans hcIHp),
          (hdAfterReg regOut (by decide) hOutI hOutT).trans ((hr2Keep regOut (by decide) (by decide) (by decide)).trans hcIOut),
          (hdAfterReg regSt (by decide) hStI hStT).trans ((hr2Keep regSt (by decide) (by decide) (by decide)).trans hcISt),
          (hdAfterReg regQ (by decide) hQI hQT).trans ((hr2Keep regQ (by decide) (by decide) (by decide)).trans hcIQ)]
      · have htGt : 2 * w + 2 < (BitCodec.encode t).length := by
          have := mt (fits_iff_encode_nat_le w t).2 htFit; omega
        have h0F : Fits w 0 := Nat.two_pow_pos w
        have hBadTBT := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
          [.const rN 0] _ hbBadT (Pre := fun _ => True) (B := fun _ => B₀)
          (fun _ _ => by simp [SafeAll, Safe, h0F])
          (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 1)
        have hIteT := DetBT.len_eq (detBT_ite_true (.lt rX rD)
          (Pre := fun d => d.data.regs rD = (BitCodec.encode t).length ∧ d.data.regs rX = 2 * w + 2)
          (B := fun _ => B₀) hbrT hjT hBadTBT
          (fun d _ ⟨hD, hX⟩ => by simp [condHolds, hD, hX, htGt])
          (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)) (by rfl : 57 + 2 + 1 = 60)
        have hAccBT := DetBT.len_eq (detBT_seq hChkTBT hIteT
          (fun c _ ec hq => by subst ec; exact ⟨hq.1, hq.2.1⟩)
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 53 + 60 = 113)
        have hMidIte := DetBT.len_eq (detBT_ite_false (.eq rT rZ) (Pre := fun c => c = cR2)
          (B := fun _ => B₀) hbrMid hjMid hAccBT
          (fun c _ hc => by subst hc; simp [condHolds, hTR2_1, hZR2])
          (fun c _ hc => by subst hc; exact hcA0) (fun _ _ _ => le_rfl)) (by rfl : 113 + 2 + 1 = 116)
        have hSomeBT := DetBT.len_eq (detBT_seq hRd2BT hMidIte (fun c _ hc _ => by subst hc; exact hcR2)
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 8 + 116 = 124)
        have hOuterIte := DetBT.len_eq (detBT_ite_false (.eq rT rZ) (Pre := fun c => c = cR1)
          (B := fun _ => B₀) hbrOut hjOut hSomeBT
          (fun c _ hc => by subst hc; simp [condHolds, hTR1_1, hZR1])
          (fun c _ hc => by subst hc; exact hcS0) (fun _ _ _ => le_rfl)) (by rfl : 124 + 2 + 1 = 127)
        have hSeq2 := DetBT.len_eq (detBT_seq hSeq1 hOuterIte (fun c _ hc _ => by subst hc; rw [hcI, hcR1])
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 16 + 127 = 143)
        obtain ⟨dAfter, hdAfter⟩ : ∃ dAfter,
            goto (goto (execs [.const rN 0]
              (goto (gChkT cA0) (o + 6 + 16 + 1 + 8 + 1 + 53 + 57 + 2)))
              (o + 6 + 16 + 1 + 8 + (113 + 2 + 1)))
              (o + 6 + 16 + (124 + 2 + 1)) = dAfter := ⟨_, rfl⟩
        have hSeq3 := DetBT.len_eq (detBT_seq hSeq2 (hRestorBT dAfter)
          (fun c _ hc _ => by subst hc; rw [hcI, hcR1, hcS0, hcR2, hcA0, hdAfter])
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) (by rfl : 143 + 2 = 145)
        refine ⟨_, hSeq3.mono (fun _ h => h) (fun c _ hc hqAll => ?_) (fun _ _ _ => le_rfl) (by
          have htT : rdNatT t ≤ 32 * (BitCodec.encode t).length + 7 := by unfold rdNatT; rw [encode_nat_length]; omega
          simp only [rrInit, rdBit, List.length_cons, List.length_nil]
          rw [← hrr]; change _ ≤ 32 * bs.length + 180; omega)⟩
        have hqT := hqAll.1.2.2.1
        rw [hc, hcI, hcR1, hcS0, hcR2, hcA0] at hqT ⊢; rw [hdAfter]
        obtain ⟨_, _, _, hMT, _, hZT, _, _, hFpT, hHpT, hOutT, hStT, hQT⟩ := hqT
        have hrrDec : decide (rrFitsW w (some (CryptoGames.SM.RecvResult.accepted t i m?))) = false := by
          simp [rrFitsW, htFit]
        rw [hrrDec]
        have hdAfterData : dAfter.data = (execs [.const rN 0]
            (goto (gChkT cA0) (o + 6 + 16 + 1 + 8 + 1 + 53 + 57 + 2))).data := by
          rw [← hdAfter]; simp [goto_data]
        simp +decide [exec, set_regs, hdAfterData, goto_data, hMT, hcA0D, mR2, hcS0D, mR1, hcIM, hZT,
          hFpT, hHpT, hOutT, hStT, hQT,
          hr2Keep regFp (by decide) (by decide) (by decide), hcIFp,
          hr2Keep regHp (by decide) (by decide) (by decide), hcIHp,
          hr2Keep regOut (by decide) (by decide) (by decide), hcIOut,
          hr2Keep regSt (by decide) (by decide) (by decide), hcISt,
          hr2Keep regQ (by decide) (by decide) (by decide), hcIQ]

open Classical in
private theorem rrCheckBody_det {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {Msg : Type} [BitCodec Msg] {w cap o : ℕ} (hw4 : 4 ≤ w)
    (M : RAMMacros) (p : RAMProgram numRegs)
    (eQ : List Bool) (rr : Option (CryptoGames.SM.RecvResult Msg))
    (hbsCap : (BitCodec.encode rr).length ≤ cap)
    (hbChk : BlockAt p (o + 6) (rrCheckBody w (o + 6))) :
    let bs := BitCodec.encode rr
    let eP := eQ ++ bs
    ∃ gChk, DetB (spec := spec) w M p (o + 6) 145
      (fun c => AnsBits w regC regT c eP ∧ c.data.regs regQ = eQ.length ∧
        Fits w (c.data.regs regC + c.data.regs regQ + (2 * w + cap + 4)))
      gChk
      (fun c c' =>
        c'.data.regs rN = (if decide (rrFitsW w rr) then 1 else 0) ∧
        c'.data.regs rZ = 0 ∧
        c'.data.mem = c.data.mem ∧
        c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
        c'.data.regs regQ = c.data.regs regQ)
      (32 * bs.length + 180) :=
  let ⟨g, hg⟩ := rrCheckBody_detBT (spec := spec) hw4 M p eQ rr hbsCap hbChk
  ⟨g, hg.toDetB⟩

open Classical in
/-- **`rrGuardBlk w cap` satisfies `AGuardOKAt`** (with `ext := 2 * w + cap + 4`) for any tag `g`
whose wire answer suffix encodes an `Option (SM.RecvResult M)` (`[false]` on `none`, `[true, false]`
on `some .rejected`, `true :: true :: encode t ++ encode i ++ encode m?` on
`some (.accepted t i m?)`) and whose admissibility predicate is `bs.length ≤ cap ∧ rrFitsW w r`. -/
theorem rrGuardOKAt {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T} {Msg : Type}
    [BitCodec Msg]
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w cap : ℕ} {M : RAMMacros} {A : AnsPred I} (hw4 : 4 ≤ w)
    (g : I.Tag) (toRR : (I.dom g).denote → (I.cod g).denote → Option (CryptoGames.SM.RecvResult Msg))
    (hA : ∀ x y, A g x y ↔
      (BitCodec.encode (toRR x y)).length ≤ cap ∧ rrFitsW w (toRR x y))
    (hsplit : ∀ x y,
      BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q) =
      BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote) ++ BitCodec.encode (toRR x y))
    (_hsplitAll : ∀ (g' : I.Tag) (x' : (I.dom g').denote) (y' : (I.cod g').denote),
      (BitCodec.encode (⟨g', x'⟩ : Σ g'' : I.Tag, (I.dom g'').denote)).length ≤
      (BitCodec.encode
        (⟨⟨g', x'⟩, y'⟩ : Σ q : (Σ g'' : I.Tag, (I.dom g'').denote), (wireSpec I).Range q)).length)
    {p : RAMProgram numRegs} {o : ℕ} (hblk : BlockAt p o (rrGuardBlk w cap o)) :
    AGuardOKAt w M (2 * w + cap + 4) A g p o rrGuardLen regQ regC regT
      (fun _ => rrGuardTime cap) := by
  intro x y ι spec _ _
  let eQ := BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)
  let rr := toRR x y
  let bs := BitCodec.encode rr
  let eP := BitCodec.encode
    (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)
  have heP_eq : eP = eQ ++ bs := hsplit x y
  obtain ⟨hbLen, hbRest⟩ := blockAt_app hblk (zeroLenGuardBlk_length cap o)
  obtain ⟨hbChk, hbEx⟩ := blockAt_app hbRest (rrCheckBody_length w (o + 6))
  obtain ⟨gL, hLB⟩ := zeroLenGuardOKAt (M := M) (ext := 2 * w + cap + 4)
    (A := fun g' x' y' =>
      if h : g' = g then (BitCodec.encode (toRR (h ▸ x') (h ▸ y'))).length ≤ cap else True)
    g (fun x' y' => (BitCodec.encode (toRR x' y')).length)
    (fun _ _ => by simp)
    (fun x' y' => by rw [hsplit x' y', List.length_append])
    (by omega) hbLen x y (spec := spec)
  simp only [dite_true] at hLB
  change BlockSpec (spec := spec) w M p o 6
    (fun c => AnsBits w regC regT c eP ∧ c.data.regs regQ = eQ.length ∧
      Fits w (c.data.regs regC + c.data.regs regQ + (2 * w + cap + 4)))
    _ 5 (fun c => pure (if bs.length ≤ cap then some (gL c) else none)) at hLB
  by_cases hbsCap : bs.length ≤ cap
  swap
  · have hNotA : ¬ A g x y := fun h => hbsCap ((hA x y).1 h).1
    have hNone6 : BlockSpec (spec := spec) w M p o 6
        (fun c => AnsBits w regC regT c eP ∧ c.data.regs regQ = eQ.length ∧
          Fits w (c.data.regs regC + c.data.regs regQ + (2 * w + cap + 4)))
        (fun _ _ => False) 5 (fun _ => pure none) :=
      { run := fun c hc T hT => (hLB.run c hc T hT).trans (by simp [hbsCap])
        post := fun _ _ _ hc' => by simp at hc' }
    have hWide : BlockSpec (spec := spec) w M p o rrGuardLen
        (fun c => AnsBits w regC regT c eP ∧ c.data.regs regQ = eQ.length ∧
          Fits w (c.data.regs regC + c.data.regs regQ + (2 * w + cap + 4)))
        (fun c c' => c' = id c ∧ c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
          c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
          c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
          c'.data.regs regQ = c.data.regs regQ)
        (rrGuardTime cap) (fun _ => pure none) :=
      (CodeSpec.widen (lo := o) (hi := o + rrGuardLen) ⟨le_rfl, by
        unfold rrGuardLen; omega⟩ hNone6 (fun _ _ _ h => h.2.elim)).mono
        (fun _ h => h) (fun _ _ _ h => h.2.elim)
        (by unfold rrGuardTime; omega : 5 ≤ rrGuardTime cap)
    exact ⟨id, hWide.congr_f (fun _ _ => by simp [hNotA])⟩
  have hLDet : DetB (spec := spec) w M p o 6
      (fun c => AnsBits w regC regT c eP ∧ c.data.regs regQ = eQ.length ∧
        Fits w (c.data.regs regC + c.data.regs regQ + (2 * w + cap + 4)))
      gL
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
        c'.data.regs regQ = c.data.regs regQ) 5 :=
    Computational.Proofs.WordRAM.Compile.MacroExtDet.det_of
      ((hLB.congr_f (fun _ _ => by simp [hbsCap])).mono (fun _ h => h)
        (fun _ _ _ ⟨hpc', _, hpost⟩ => ⟨hpc', hpost⟩) le_rfl)
  have hNQChk := noQ_of_block hbChk (qfree_rrCheckBody w (o + 6))
  rw [rrCheckBody_length] at hNQChk
  obtain ⟨gChk, hChkB0⟩ := rrCheckBody_det (spec := spec) (cap := cap) hw4 M p eQ rr hbsCap hbChk
  have hChkB := hChkB0.mono'
    (Pre' := fun c => AnsBits w regC regT c eP ∧ c.data.regs regQ = eQ.length ∧
      Fits w (c.data.regs regC + c.data.regs regQ + (2 * w + cap + 4)))
    (Q' := fun c c' =>
      c'.data.regs rN = (if decide (rrFitsW w rr) then 1 else 0) ∧
      c'.data.regs rZ = 0 ∧ c'.data.mem = c.data.mem ∧
      c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
      c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
      c'.data.regs regQ = c.data.regs regQ)
    (fun c ⟨hA', hQ', hF'⟩ => ⟨heP_eq ▸ hA', hQ', hF'⟩)
    (fun _ _ _ h => h) le_rfl
  have hPref := det_seq hLDet hChkB (fun c _ ⟨hAns, hQ, hF⟩ ⟨_, hM, _, _, hC, hT, hQ'⟩ => by
    refine ⟨⟨?_, ?_, ?_⟩, hQ'.trans hQ, ?_⟩
    · rw [hT]; exact hAns.1
    · rw [hM, hC]; exact hAns.2.1
    · rw [hC]; exact hAns.2.2
    · rw [hC, hQ']; exact hF)
  -- Step 3: `rrExit` (`3` instrs at `o + 151`)
  have hEx0 : p[o + 151]? = some (.branch (.eq rN rZ) (o + 151 + 2)) := by
    simpa [rrExit] using hbEx 0 (by simp [rrExit])
  have hEx1 : p[o + 151 + 1]? = some (.jump (o + 151 + 3)) := by
    simpa [rrExit] using hbEx 1 (by simp [rrExit])
  have hEx2 : p[o + 151 + 2]? = some (.halt rZ rZ) := by
    simpa [rrExit] using hbEx 2 (by simp [rrExit])
  have hExSpec : BlockSpec (spec := spec) w M p (o + (6 + 145)) 3
      (fun d => d.data.regs rN = (if decide (rrFitsW w rr) then 1 else 0) ∧ d.data.regs rZ = 0)
      (fun d d' => d' = goto (goto d (o + 151 + 1)) (o + 151 + 3)) 2
      (fun d => pure (if rrFitsW w rr then some (goto (goto d (o + 151 + 1)) (o + 151 + 3))
        else none)) := by
    refine ⟨?_, ?_⟩
    · rintro d ⟨hpc, hN, hZ⟩ Tm hTm
      have hpc' : d.pc = o + 151 := by omega
      rw [runIn_next (by simp only [InR]; omega) (by omega)
        (ramStep_branch w M p d (.eq rN rZ) (o + 151 + 2) (hpc' ▸ hEx0)) (by simp)]
      by_cases hF : rrFitsW w rr
      · have hcnd : condHolds d (.eq rN rZ) = false := by simp [condHolds, hN, hZ, hF]
        simp only [hcnd, Bool.false_eq_true, ite_false, hF, ite_true]
        rw [runIn_next (by simp only [InR, goto_pc]; omega) (by simp; omega)
          (ramStep_jump w M p _ (o + 151 + 3) (by simpa [hpc'] using hEx1)) (by simp)]
        rw [runIn_out w M p _ _ _ _ (by simp only [InR, goto_pc]; omega)]
        simp [hpc']
      · have hcnd : condHolds d (.eq rN rZ) = true := by simp [condHolds, hN, hZ, hF]
        simp only [hcnd, ite_true, hF, ite_false]
        exact runIn_halt (by simp only [InR, goto_pc]; omega) (by simp; omega)
          (by simpa using hEx2)
    · rintro d ⟨_, _, _⟩ d' hd'
      by_cases hF : rrFitsW w rr
      · simp only [hF, ite_true, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hd'
        subst hd'
        exact ⟨⟨by simp [goto_pc], rfl⟩, by simp [goto]⟩
      · simp [hF] at hd'
  let gFinal : RAMCfg numRegs → RAMCfg numRegs := fun c =>
    goto (goto (gChk (gL c)) (o + 151 + 1)) (o + 151 + 3)
  have hFull := BlockSpec.seq hPref hExSpec
    (fun _ _ _ _ _ ⟨_, _, ⟨hN, hZ, _⟩⟩ => ⟨hN, hZ⟩)
  have hA_iff : A g x y ↔ rrFitsW w rr := by
    rw [hA x y]; exact ⟨fun h => h.2, fun h => ⟨hbsCap, h⟩⟩
  refine ⟨gFinal, (hFull.congr_f (fun c _ => ?_)).mono
    (fun _ h => h)
    (fun c c' ⟨hpc, hpre⟩ ⟨hpc', d1, ⟨hd1, hqL, hqC⟩, hc'⟩ => ?_)
    (by unfold rrGuardTime; dsimp only [bs] at hbsCap ⊢; omega)⟩
  · by_cases hF : rrFitsW w rr <;> simp [obind, hF, hA_iff, gFinal]
  · subst hd1; subst hc'
    have hqChk := DetB.queries hChkB hNQChk (by
        obtain ⟨h1, _, _⟩ := hLDet.facts hpc hpre; omega)
      ⟨⟨hqL.2.2.2.2.2.1 ▸ hpre.1.1, by rw [hqL.2.1, hqL.2.2.2.2.1]; exact hpre.1.2.1,
        hqL.2.2.2.2.1 ▸ hpre.1.2.2⟩, hqL.2.2.2.2.2.2.trans hpre.2.1,
        by rw [hqL.2.2.2.2.1, hqL.2.2.2.2.2.2]; exact hpre.2.2⟩
    refine ⟨by unfold rrGuardLen; omega, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [gFinal, goto, hqChk, hqL.1]
    · simp [gFinal, goto_data, hqC.2.2.1, hqL.2.1]
    · simp [gFinal, goto_data, hqC.2.2.2.1, hqL.2.2.1]
    · simp [gFinal, goto_data, hqC.2.2.2.2.1, hqL.2.2.2.1]
    · simp [gFinal, goto_data, hqC.2.2.2.2.2.1, hqL.2.2.2.2.1]
    · simp [gFinal, goto_data, hqC.2.2.2.2.2.2.1, hqL.2.2.2.2.2.1]
    · simp [gFinal, goto_data, hqC.2.2.2.2.2.2.2, hqL.2.2.2.2.2.2]

end GuardAt

/-! ## 2.3. Stack-buffered native serializer `NSerS`, `noTblSer`, and `queryPrimOKN_stk` -/

section StackSer

open Computational.Proofs.WordRAM.Compile.SpecG (WordsAt JSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navFrom NavIn navFrom_append navIn_append
  nav_stable navCode navCode_data navCode_safe)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (det_param)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (qfree_navCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT det_loopK)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerList (cellPtr_succ sum_take_le
  sum_take_succ)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (det_vac)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length packBits_length_le)
open Computational.Proofs.WordRAM.Native.Code (wrNat wrNat_length wrConst_length wrBlob_length)
open Computational.Proofs.WordRAM.Native.DesI (NScratch nscr_ne)
open Computational.Proofs.WordRAM.Native.LeafSpec (WrPre WrPost)
open Computational.Proofs.WordRAM.Native.BitsWrAux (wordsAt_writeWords)
open Computational.Proofs.WordRAM.Native.BitsWr (lenR_ne loopC_parts wrConstOK)
open Computational.Proofs.WordRAM.Native.SerI (wrPre_mono wrPre_goto wrPost_nil wrConstSeq
  wrConstSeq_length qfree_wrConst qfree_wrConstSeq wrConstSeq_ok NSerPre NSerI nserUnit nserBool
  nserNat nserBase nwSerPre nwSerPost nwSerPre_length nwSerPre_safe nwSerPre_facts nwSerPost_safe
  nwSerPost_facts SerKeepN)
open Computational.Proofs.WordRAM.Native.PqQuerySer (sp_navCode sp_wrConst sp_wrConstSeq sp_wrBlob
  sp_wrNat sp_qSeg3N)
open Computational.Proofs.WordRAM.Compile.Interface (Slots FrameDiscipline wireEval ansGuard
  guardRun gsupp)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen blockAt_cast)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC)
open Computational.Proofs.WordRAM.Compile.Prims (straight_spec loadSlot_regs loadSlot_mem
  Repr_update)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono)
open Computational.Proofs.WordRAM.Compile.QueryG (TailPre TailPost envHead envHead_cons qEnc
  framePre_head qSeg4_exec qSeg4_safe guardRun_queryThen mem_gsupp_query unpackWords_writeWords_take
  runIn_none_of_block queryCfg_regs_ne queryCfg_regs_outLen)
open Computational.Proofs.WordRAM.Compile.QueryGN (qSeg3N_exec qSeg3N_safe)
open Computational.Proofs.WordRAM.RamLib.Instr (queryCfg queryOK queryIn)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (headD_zero_le)

/-- Any memory `m` that already holds `ws` at `base` (`WordsAt m base ws`) equals
`writeWords m base ws` pointwise. -/
theorem mem_eq_writeWords_self {m : ℕ → ℕ} {base : ℕ} {ws : List ℕ} (h : WordsAt m base ws) :
    m = writeWords m base ws := by
  funext a
  unfold writeWords
  by_cases ha : base ≤ a ∧ a < base + ws.length
  · simp only [ha, and_self, ↓reduceIte]
    have hk : a - base < ws.length := by omega
    have h1 := h (a - base) hk
    rw [show base + (a - base) = a by omega] at h1
    rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  · simp [ha]

/-- Stack-buffered writer postcondition (`stk` scratch words directly below `c.data.regs rC` may be
mutated; every address `a` with `a + stk < c.data.regs rC` is preserved, and `packBits w (acc ++ new)`
lies at `c.data.regs rC`). -/
@[expose] def WrPostS (w : ℕ) (lenR : Fin numRegs) (stk : ℕ) (acc new : List Bool)
    (c c' : RAMCfg numRegs) : Prop :=
  c'.data.regs lenR = (acc ++ new).length ∧
  WordsAt c'.data.mem (c.data.regs rC) (packBits w (acc ++ new)) ∧
  (∀ a, a + stk < c.data.regs rC → c'.data.mem a = c.data.mem a) ∧
  ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ lenR →
    c'.data.regs i = c.data.regs i

theorem wrPostS_of_wrPost {w : ℕ} {lenR : Fin numRegs} {stk : ℕ} {acc new : List Bool}
    {c c' : RAMCfg numRegs} (hp : WrPost w lenR acc new c c') :
    WrPostS w lenR stk acc new c c' := by
  obtain ⟨hlen, hmem, hregs⟩ := hp
  refine ⟨hlen, ?_, fun a ha => ?_, hregs⟩
  · rw [hmem]; exact wordsAt_writeWords _ _ _
  · rw [hmem]; exact writeWords_below _ _ _ (by omega)

theorem wrPostS_mono_stk {w : ℕ} {lenR : Fin numRegs} {stk stk' : ℕ} {acc new : List Bool}
    {c c' : RAMCfg numRegs} (hs : stk ≤ stk') (hp : WrPostS w lenR stk acc new c c') :
    WrPostS w lenR stk' acc new c c' :=
  ⟨hp.1, hp.2.1, fun a ha => hp.2.2.1 a (by omega), hp.2.2.2⟩

theorem wrPostS_data {w : ℕ} {lenR : Fin numRegs} {stk : ℕ} {acc new : List Bool}
    {c d c' d' : RAMCfg numRegs} (hc : c.data = d.data) (hc' : c'.data = d'.data)
    (hp : WrPostS w lenR stk acc new d d') : WrPostS w lenR stk acc new c c' := by
  simp only [WrPostS, hc, hc']
  exact hp

theorem wrPre_after_postS {w : ℕ} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) {stk : ℕ}
    {acc bs₁ : List Bool} {m₂ : ℕ} {c c₁ : RAMCfg numRegs}
    (hpre : WrPre w lenR acc (bs₁.length + m₂) c) (hp₁ : WrPostS w lenR stk acc bs₁ c c₁) :
    WrPre w lenR (acc ++ bs₁) m₂ c₁ := by
  obtain ⟨hlen, hW, _, hregs⟩ := hp₁
  have hr1 := hregs rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (lenR_ne h13 (by decide)).symm
  have hrZ := hregs rZ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (lenR_ne h13 (by decide)).symm
  have hrW := hregs rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (lenR_ne h13 (by decide)).symm
  have hrC := hregs rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (lenR_ne h13 (by decide)).symm
  refine ⟨hpre.wpos, hr1.trans hpre.one, hrZ.trans hpre.zero, hrW.trans hpre.wr, ?_, hlen, ?_⟩
  · rw [hrC]; exact hW
  · rw [hrC, List.length_append]
    exact fits_mono hpre.fit (by omega)

theorem wrPostS_trans {w : ℕ} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    {stk₁ stk₂ stk : ℕ} (hs1 : stk₁ ≤ stk) (hs2 : stk₂ ≤ stk)
    {acc bs₁ bs₂ : List Bool} {c c₁ c₂ : RAMCfg numRegs}
    (hp₁ : WrPostS w lenR stk₁ acc bs₁ c c₁) (hp₂ : WrPostS w lenR stk₂ (acc ++ bs₁) bs₂ c₁ c₂) :
    WrPostS w lenR stk acc (bs₁ ++ bs₂) c c₂ := by
  obtain ⟨_, _, hlow₁, hregs₁⟩ := hp₁
  obtain ⟨hlen₂, hW₂, hlow₂, hregs₂⟩ := hp₂
  have hrC := hregs₁ rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (lenR_ne h13 (by decide)).symm
  refine ⟨by rw [hlen₂, List.append_assoc], ?_, fun a ha => ?_, fun i h1 h2 h3 h4 h5 h6 h7 => ?_⟩
  · rw [← List.append_assoc, ← hrC]; exact hW₂
  · rw [hlow₂ a (by rw [hrC]; omega), hlow₁ a (by omega)]
  · rw [hregs₂ i h1 h2 h3 h4 h5 h6 h7, hregs₁ i h1 h2 h3 h4 h5 h6 h7]

/-- Entry precondition of a stack-buffered native serializer node (`[H, rC)` contains at least `stk`
scratch stack words). -/
structure NSerPreS {S : Sig} (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool)
    (lenR : Fin numRegs) (stk hb H R : ℕ) (t : Ty S) (v : t.denote) (π : List Bool)
    (acc : List Bool) (m : ℕ) (c : RAMCfg numRegs) : Prop where
  wrPre : WrPre w lenR acc m c
  root : c.data.regs rR = R
  hpStkLeC : H + stk ≤ c.data.regs rC
  navIn : NavIn c.data.mem H R π
  repr : Repr w enc hb H c.data.mem t v (navFrom c.data.mem R π)

theorem NSerPreS.toNSerPre {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stk hb H R : ℕ} {t : Ty S} {v : t.denote} {π acc : List Bool} {m : ℕ}
    {c : RAMCfg numRegs} (h : NSerPreS w enc lenR stk hb H R t v π acc m c) :
    NSerPre w enc lenR hb H R t v π acc m c :=
  ⟨h.wrPre, h.root, by have := h.hpStkLeC; omega, h.navIn, h.repr⟩

theorem NSerPreS.fitsH {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stk hb H R : ℕ} {t : Ty S} {v : t.denote} {π acc : List Bool} {m : ℕ}
    {c : RAMCfg numRegs} (h : NSerPreS w enc lenR stk hb H R t v π acc m c) : Fits w H :=
  h.toNSerPre.fitsH

theorem NSerPreS.mono {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stk hb H R : ℕ} {t : Ty S} {v : t.denote} {π acc : List Bool}
    {m m' : ℕ} {c : RAMCfg numRegs} (h : NSerPreS w enc lenR stk hb H R t v π acc m c)
    (hm : m' ≤ m) : NSerPreS w enc lenR stk hb H R t v π acc m' c :=
  { h with wrPre := wrPre_mono h.wrPre hm }

theorem NSerPreS.mono_stk {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stk stk' hb H R : ℕ} {t : Ty S} {v : t.denote} {π acc : List Bool}
    {m : ℕ} {c : RAMCfg numRegs} (hs : stk' ≤ stk)
    (h : NSerPreS w enc lenR stk hb H R t v π acc m c) :
    NSerPreS w enc lenR stk' hb H R t v π acc m c :=
  { h with hpStkLeC := by have := h.hpStkLeC; omega }

theorem NSerPreS.goto_pc {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stk hb H R : ℕ} {t : Ty S} {v : t.denote} {π acc : List Bool} {m : ℕ}
    {c : RAMCfg numRegs} (pc : ℕ) (h : NSerPreS w enc lenR stk hb H R t v π acc m c) :
    NSerPreS w enc lenR stk hb H R t v π acc m (goto c pc) :=
  ⟨wrPre_goto pc h.wrPre, h.root, h.hpStkLeC, h.navIn, h.repr⟩

theorem mem_below_of_wrPostS {w : ℕ} {lenR : Fin numRegs} {stk H : ℕ} {acc bs : List Bool}
    {c c' : RAMCfg numRegs} (hHC : H + stk ≤ c.data.regs rC)
    (hp : WrPostS w lenR stk acc bs c c') :
    ∀ a, a < H → c'.data.mem a = c.data.mem a :=
  fun a ha => hp.2.2.1 a (by omega)

theorem nserPreS_after_postS {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) {stk₁ stk₂ stk hb H R : ℕ}
    (hs1 : stk₁ ≤ stk) (hs2 : stk₂ ≤ stk) {t : Ty S} {v : t.denote}
    {π acc bs₁ : List Bool} {m₂ : ℕ} {c c₁ : RAMCfg numRegs}
    (hpre : WrPre w lenR acc (bs₁.length + m₂) c) (hR : c.data.regs rR = R)
    (hHC : H + stk ≤ c.data.regs rC) (hnav : NavIn c.data.mem H R π)
    (hrep : Repr w enc hb H c.data.mem t v (navFrom c.data.mem R π))
    (hp₁ : WrPostS w lenR stk₁ acc bs₁ c c₁) :
    NSerPreS w enc lenR stk₂ hb H R t v π (acc ++ bs₁) m₂ c₁ := by
  have hm := mem_below_of_wrPostS (stk := stk₁) (H := H) (by omega) hp₁
  obtain ⟨eNav, hnav'⟩ := nav_stable hm R π hnav
  have hag : AgreeOn hb H c.data.mem c₁.data.mem := fun a _ ha => hm a ha
  have hrR := hp₁.2.2.2 rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (lenR_ne h13 (by decide)).symm
  have hrC := hp₁.2.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (lenR_ne h13 (by decide)).symm
  refine ⟨wrPre_after_postS h13 hpre hp₁, hrR.trans hR, ?_, hnav', ?_⟩
  · rw [hrC]; omega
  · rw [eNav]; exact Repr_stable (w := w) (enc := enc) hag t v _ hrep

theorem nserPreS_after_nav {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) {stk hb H R : ℕ} {t : Ty S} {v : t.denote}
    {π acc : List Bool} {m : ℕ} {c : RAMCfg numRegs}
    (h : NSerPreS w enc lenR stk hb H R t v π acc m c) :
    NSerPreS w enc lenR stk hb H R t v π acc m (execs (navCode π) c) ∧
      (execs (navCode π) c).data.regs rX = navFrom (execs (navCode π) c).data.mem R π := by
  have hd := navCode_data π c h.wrPre.one
  have hneL : lenR ≠ rX := lenR_ne h13 (by decide)
  refine ⟨⟨⟨h.wrPre.wpos, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [hd, h.wrPre.one]
  · simp [hd, h.wrPre.zero]
  · simp [hd, h.wrPre.wr]
  · simp [hd]; exact h.wrPre.words
  · simp [hd, hneL, h.wrPre.len]
  · simp [hd]; exact h.wrPre.fit
  · simp [hd, h.root]
  · simp [hd]; exact h.hpStkLeC
  · simp [hd]; exact h.navIn
  · simp [hd]; exact h.repr
  · simp [hd, h.root]

theorem wrPostS_after_nav {w : ℕ} {lenR : Fin numRegs} {stk : ℕ} {π acc new : List Bool}
    {c c' : RAMCfg numRegs} (h1 : c.data.regs rONE = 1)
    (hp : WrPostS w lenR stk acc new (execs (navCode π) c) c') :
    WrPostS w lenR stk acc new c c' := by
  have hd := navCode_data π c h1
  obtain ⟨hl, hW, hlow, hr⟩ := hp
  refine ⟨hl, by simpa [hd] using hW, fun a ha => ?_, fun i i1 i2 i3 i4 i5 i6 i7 => ?_⟩
  · simpa [hd] using hlow a (by simpa [hd] using ha)
  · rw [hr i i1 i2 i3 i4 i5 i6 i7]
    simp [hd, i1]

private theorem wordsFor_mono {w a b : ℕ} (h : a ≤ b) : wordsFor w a ≤ wordsFor w b := by
  unfold wordsFor; split
  · exact le_rfl
  · exact Nat.div_le_div_right (by omega)

@[expose] def DetBG {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (tMode : Bool) (w : ℕ) (M : RAMMacros) (p : RAMProgram numRegs) (o len : ℕ)
    (Pre : RAMCfg numRegs → Prop) (g : RAMCfg numRegs → RAMCfg numRegs)
    (Q : RAMCfg numRegs → RAMCfg numRegs → Prop) (t : ℕ)
    (B : RAMCfg numRegs → ℕ) : Prop :=
  if tMode then DetBT (spec := spec) w M p o len Pre g Q t B
  else DetB (spec := spec) w M p o len Pre g Q t

private theorem DetBG.ofDetBT {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w o len t : ℕ} {M : RAMMacros} {p : RAMProgram numRegs}
    {Pre : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {B : RAMCfg numRegs → ℕ}
    (tMode : Bool) (h : DetBT (spec := spec) w M p o len Pre g Q t B) :
    DetBG (spec := spec) tMode w M p o len Pre g Q t B := by
  cases tMode; exact h.toDetB; exact h

private theorem DetBG.len_eq {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {tMode : Bool} {w o len len' t : ℕ} {M : RAMMacros} {p : RAMProgram numRegs}
    {Pre : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {B : RAMCfg numRegs → ℕ}
    (h : DetBG (spec := spec) tMode w M p o len Pre g Q t B) (e : len = len') :
    DetBG (spec := spec) tMode w M p o len' Pre g Q t B := by
  cases tMode; exact DetB.len_eq h e; exact DetBT.len_eq h e

private theorem DetBG.mono {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {tMode : Bool} {w o len t t' : ℕ} {M : RAMMacros} {p : RAMProgram numRegs}
    {Pre Pre' : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {Q Q' : RAMCfg numRegs → RAMCfg numRegs → Prop} {B B' : RAMCfg numRegs → ℕ}
    (h : DetBG (spec := spec) tMode w M p o len Pre g Q t B)
    (hPre : ∀ c, Pre' c → Pre c)
    (hQ : ∀ c, c.pc = o → Pre' c → Q c (g c) → Q' c (g c))
    (hB : tMode = true → ∀ c, c.pc = o → Pre' c → B c ≤ B' c)
    (ht : t ≤ t') :
    DetBG (spec := spec) tMode w M p o len Pre' g Q' t' B' := by
  cases tMode
  · exact DetB.mono' h hPre hQ ht
  · exact DetBT.mono h hPre hQ (hB rfl) ht

private theorem detBG_vac {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {tMode : Bool} {w : ℕ} {M : RAMMacros} {p : RAMProgram numRegs}
    (o len t : ℕ) (g : RAMCfg numRegs → RAMCfg numRegs)
    (Q : RAMCfg numRegs → RAMCfg numRegs → Prop) (B : RAMCfg numRegs → ℕ) :
    DetBG (spec := spec) tMode w M p o len (fun _ => False) g Q t B := by
  cases tMode; exact det_vac o len t g Q; exact detBT_vac o len t g Q B

private theorem detBG_straight {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {tMode : Bool} {w : ℕ} {M : RAMMacros} {p : RAMProgram numRegs}
    (is : List (RAMInstr numRegs)) (o : ℕ) {Pre : RAMCfg numRegs → Prop}
    {B : RAMCfg numRegs → ℕ} (hb : BlockAt p o is)
    (hsafe : ∀ c, Pre c → SafeAll w is c)
    (htch : tMode = true → ∀ c, Pre c → InstrsTouchedBelow (B c) is c) :
    DetBG (spec := spec) tMode w M p o is.length Pre (execs is) (fun _ _ => True) is.length B := by
  cases tMode
  · exact (det_straight (spec := spec) (w := w) (M := M) (p := p) is o hb).mono'
      hsafe (fun _ _ _ _ => trivial) le_rfl
  · exact detBT_straight (spec := spec) (w := w) (M := M) (p := p) is o hb hsafe (htch rfl)

private theorem detBG_seq {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {tMode : Bool} {w o la lb tA tB : ℕ} {M : RAMMacros} {p : RAMProgram numRegs}
    {PreA PreB : RAMCfg numRegs → Prop} {gA gB : RAMCfg numRegs → RAMCfg numRegs}
    {QA QB : RAMCfg numRegs → RAMCfg numRegs → Prop} {BA BB B : RAMCfg numRegs → ℕ}
    (hA : DetBG (spec := spec) tMode w M p o la PreA gA QA tA BA)
    (hB : DetBG (spec := spec) tMode w M p (o + la) lb PreB gB QB tB BB)
    (hmid : ∀ c, c.pc = o → PreA c → QA c (gA c) → PreB (gA c))
    (hBA : tMode = true → ∀ c, c.pc = o → PreA c → BA c ≤ B c)
    (hBB : tMode = true → ∀ c, c.pc = o → PreA c → QA c (gA c) → BB (gA c) ≤ B c) :
    DetBG (spec := spec) tMode w M p o (la + lb) PreA (fun c => gB (gA c))
      (fun c c'' => QA c (gA c) ∧ QB (gA c) c'') (tA + tB) B := by
  cases tMode; exact det_seq hA hB hmid; exact detBT_seq hA hB hmid (hBA rfl) (hBB rfl)

private theorem detBG_ite_true {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {tMode : Bool} {w o le lt tT : ℕ} {M : RAMMacros} {p : RAMProgram numRegs}
    (cnd : RAMCond numRegs) {Pre PreT : RAMCfg numRegs → Prop}
    {gT : RAMCfg numRegs → RAMCfg numRegs} {QT : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {BT B : RAMCfg numRegs → ℕ}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hT : DetBG (spec := spec) tMode w M p (o + le + 2) lt PreT gT QT tT BT)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = true)
    (hPT : ∀ c, c.pc = o → Pre c → PreT (goto c (o + le + 2)))
    (hBT : tMode = true → ∀ c, c.pc = o → Pre c → BT (goto c (o + le + 2)) ≤ B c) :
    DetBG (spec := spec) tMode w M p o (le + 2 + lt) Pre (fun c => gT (goto c (o + le + 2)))
      (fun c c' => QT (goto c (o + le + 2)) c') (tT + 2) B := by
  cases tMode
  · exact det_ite_true cnd hbr hj hT hc hPT
  · exact detBT_ite_true cnd hbr hj hT hc hPT (hBT rfl)

private theorem detBG_ite_false {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {tMode : Bool} {w o le lt tE : ℕ} {M : RAMMacros} {p : RAMProgram numRegs}
    (cnd : RAMCond numRegs) {Pre PreE : RAMCfg numRegs → Prop}
    {gE : RAMCfg numRegs → RAMCfg numRegs} {QE : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {BE B : RAMCfg numRegs → ℕ}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hE : DetBG (spec := spec) tMode w M p (o + 1) le PreE gE QE tE BE)
    (hc : ∀ c, c.pc = o → Pre c → condHolds c cnd = false)
    (hPE : ∀ c, c.pc = o → Pre c → PreE (goto c (o + 1)))
    (hBE : tMode = true → ∀ c, c.pc = o → Pre c → BE (goto c (o + 1)) ≤ B c) :
    DetBG (spec := spec) tMode w M p o (le + 2 + lt) Pre
      (fun c => goto (gE (goto c (o + 1))) (o + (le + 2 + lt)))
      (fun c _ => QE (goto c (o + 1)) (gE (goto c (o + 1)))) (tE + 2) B := by
  cases tMode
  · exact det_ite_false cnd hbr hj hE hc hPE
  · exact detBT_ite_false cnd hbr hj hE hc hPE (hBE rfl)

private theorem detBG_param {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {tMode : Bool} {A : Type} {w o len t : ℕ} {M : RAMMacros} {p : RAMProgram numRegs}
    (Pre : RAMCfg numRegs → Prop) (φ : RAMCfg numRegs → A)
    (Pa : A → RAMCfg numRegs → Prop) (Q : RAMCfg numRegs → RAMCfg numRegs → Prop)
    (B : RAMCfg numRegs → ℕ)
    (hPa : ∀ c, Pre c → Pa (φ c) c)
    (h : ∀ a, ∃ g, DetBG (spec := spec) tMode w M p o len (Pa a) g
      (fun c c' => φ c = a → Q c c') t B) :
    ∃ g, DetBG (spec := spec) tMode w M p o len Pre g Q t B := by
  cases tMode; exact det_param Pre φ Pa Q hPa h; exact detBT_param Pre φ Pa Q B hPa h

private theorem detBG_point {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {tMode : Bool} {w o len t : ℕ} {M : RAMMacros} {p : RAMProgram numRegs}
    (Pre : RAMCfg numRegs → Prop) (Q : RAMCfg numRegs → RAMCfg numRegs → Prop)
    (B : RAMCfg numRegs → ℕ)
    (h : ∀ c0, c0.pc = o → Pre c0 →
      ∃ g, DetBG (spec := spec) tMode w M p o len (fun c => c = c0) g
        (fun c c' => c = c0 → Q c c') t (fun _ => B c0)) :
    ∃ g, DetBG (spec := spec) tMode w M p o len Pre g Q t B := by
  cases tMode; exact det_point Pre Q h; exact detBT_point Pre Q B h

private theorem detBG_loopK {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {tMode : Bool} {w o lb : ℕ} {M : RAMMacros} {p : RAMProgram numRegs}
    (tB : ℕ → ℕ) (cnd : RAMCond numRegs) (Inv : ℕ → RAMCfg numRegs → Prop)
    (κ : RAMCfg numRegs → ℕ) (B₀ : ℕ)
    (hbr : p[o]? = some (.branch cnd (o + lb + 2))) (hj : p[o + 1 + lb]? = some (.jump o))
    (hInv : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hcnd0 : ∀ c, c.pc = o → Inv 0 c → condHolds c cnd = true)
    (hcndS : ∀ k c, c.pc = o → Inv (k + 1) c → condHolds c cnd = false)
    (hκ : ∀ k c, Inv (k + 1) c → κ c = k + 1)
    (hB : ∀ k, ∃ g, DetBG (spec := spec) tMode w M p (o + 1) lb (Inv (k + 1)) g
      (fun _ c' => Inv k c') (tB k) (fun _ => B₀))
    (K : ℕ) :
    ∃ g, DetBG (spec := spec) tMode w M p o (lb + 2) (Inv K) g
      (fun _ c' => Inv 0 c') (loopT tB K) (fun _ => B₀) := by
  cases tMode
  · exact det_loopK tB cnd Inv κ hbr hj hInv hcnd0 hcndS hκ hB K
  · exact detBT_loopK tB cnd Inv κ B₀ hbr hj hInv hcnd0 hcndS hκ hB K

private theorem detBG_after_navSerS {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {tMode : Bool} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {M : RAMMacros} {p : RAMProgram numRegs}
    (h13 : 13 ≤ lenR.val) {stk hb H R : ℕ} {t : Ty S} {v : t.denote} {π acc new : List Bool}
    {m o L T : ℕ} (hnav : BlockAt p o (navCode π))
    {g : RAMCfg numRegs → RAMCfg numRegs}
    (hrest : DetBG (spec := spec) tMode w M p (o + (navCode π).length) L
      (fun c => NSerPreS w enc lenR stk hb H R t v π acc m c ∧
        c.data.regs rX = navFrom c.data.mem R π) g
      (WrPostS w lenR stk acc new) T
      (fun c => c.data.regs rC + wordsFor w (acc.length + m))) :
    DetBG (spec := spec) tMode w M p o ((navCode π).length + L)
      (NSerPreS w enc lenR stk hb H R t v π acc m)
      (fun c => g (execs (navCode π) c))
      (WrPostS w lenR stk acc new) ((navCode π).length + T)
      (fun c => c.data.regs rC + wordsFor w (acc.length + m)) := by
  have hA := detBG_straight (spec := spec) (tMode := tMode) (w := w) (M := M) (p := p)
    (navCode π) o (Pre := NSerPreS w enc lenR stk hb H R t v π acc m)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + m)) hnav
    (fun c hc => navCode_safe w H hc.fitsH π c hc.wrPre.one (hc.root ▸ hc.navIn))
    (fun _ c hc => navCode_instrsTouchedBelow π hc.wrPre.one (hc.root ▸ hc.navIn)
      (by have := hc.hpStkLeC; omega))
  exact (detBG_seq hA hrest (fun _ _ hc _ => nserPreS_after_nav h13 hc)
    (fun _ _ _ _ => le_rfl)
    (fun _ c _ hc _ => by rw [navCode_data π c hc.wrPre.one]; simp [set_regs])).mono
    (fun _ h => h) (fun _ _ hc hq => wrPostS_after_nav hc.wrPre.one hq.2)
    (fun _ _ _ _ => le_rfl) le_rfl

theorem det_after_navSerS {S : Sig} {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {M : RAMMacros} {p : RAMProgram numRegs}
    (h13 : 13 ≤ lenR.val) {stk hb H R : ℕ} {t : Ty S} {v : t.denote} {π acc new : List Bool}
    {m o L T : ℕ} (hnav : BlockAt p o (navCode π))
    {g : RAMCfg numRegs → RAMCfg numRegs}
    (hrest : DetB (spec := spec) w M p (o + (navCode π).length) L
      (fun c => NSerPreS w enc lenR stk hb H R t v π acc m c ∧
        c.data.regs rX = navFrom c.data.mem R π) g
      (WrPostS w lenR stk acc new) T) :
    DetB (spec := spec) w M p o ((navCode π).length + L)
      (NSerPreS w enc lenR stk hb H R t v π acc m)
      (fun c => g (execs (navCode π) c))
      (WrPostS w lenR stk acc new) ((navCode π).length + T) :=
  detBG_after_navSerS (tMode := false) h13 hnav hrest

/-- **Path-based stack-buffered native bit-stream serializer** of `t` at path `π`, using at most
`stk` scratch words directly below `rC`. -/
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
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : ℕ) (v : t.denote) (acc : List Bool),
    BlockAt p o (code o) →
    ∃ g, DetB (spec := spec) w M p o len
      (NSerPreS w enc lenR stk hb H R t v π acc (bits v).length) g
      (WrPostS w lenR stk acc (bits v)) (time v)

/-- Touched-address sidecar predicate for a stack-buffered serializer `S0 : NSerS w enc lenR stk t π`. -/
@[expose] def NSerST {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {t : Ty S₀} {π : List Bool}
    (S0 : NSerS w enc lenR stk t π) : Prop :=
  ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : ℕ) (v : t.denote) (acc : List Bool),
    BlockAt p o (S0.code o) →
    BlockTouched (spec := spec) w M p o S0.len
      (NSerPreS w enc lenR stk hb H R t v π acc (S0.bits v).length)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (S0.bits v).length))

theorem NSerST.detBT {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {t : Ty S₀} {π : List Bool} {S0 : NSerS w enc lenR stk t π}
    (hT : NSerST S0) {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : ℕ) (v : t.denote) (acc : List Bool) (hc : BlockAt p o (S0.code o)) :
    ∃ g, DetBT (spec := spec) w M p o S0.len
      (NSerPreS w enc lenR stk hb H R t v π acc (S0.bits v).length) g
      (WrPostS w lenR stk acc (S0.bits v)) (S0.time v)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (S0.bits v).length)) := by
  obtain ⟨g, hg⟩ := S0.ok (spec := spec) M p o hb H R v acc hc
  exact ⟨g, DetBT.of_detB_blockTouched hg (hT M p o hb H R v acc hc)⟩

private theorem NSerS.okG {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {t : Ty S} {π : List Bool} {S0 : NSerS w enc lenR stk t π}
    (tMode : Bool) (hT : tMode = true → NSerST S0)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : ℕ) (v : t.denote) (acc : List Bool) (hc : BlockAt p o (S0.code o)) :
    ∃ g, DetBG (spec := spec) tMode w M p o S0.len
      (NSerPreS w enc lenR stk hb H R t v π acc (S0.bits v).length) g
      (WrPostS w lenR stk acc (S0.bits v)) (S0.time v)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (S0.bits v).length)) := by
  cases tMode
  · exact S0.ok (spec := spec) M p o hb H R v acc hc
  · exact NSerST.detBT (hT rfl) (spec := spec) M p o hb H R v acc hc

/-- Lift any stack-free `NSerI` node to `NSerS` at `stk = 0`. -/
@[expose] def NSerS.ofNSerI {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (A : NSerI w enc lenR t π) :
    NSerS w enc lenR 0 t π where
  code := A.code
  len := A.len
  code_length := A.code_length
  qfree := A.qfree
  bits := A.bits
  time := A.time
  bits_le_time := A.bits_le_time
  ok {ι spec _ _} M p o hb H R v acc hc := by
    obtain ⟨g, hg⟩ := A.ok (spec := spec) M p o hb H R v acc hc
    exact ⟨g, hg.mono' (fun _ h => h.toNSerPre) (fun _ _ _ hq => wrPostS_of_wrPost hq) le_rfl⟩

theorem NSerS.ofNSerI_t {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S₀} {π : List Bool} {A : NSerI w enc lenR t π} (hA : NSerIT A) :
    NSerST (NSerS.ofNSerI A) := by
  intro ι spec _ _ M p o hb H R v acc hc
  exact (hA (spec := spec) M p o hb H R v acc hc).mono
    (fun _ _ h => h.toNSerPre) (fun _ _ _ => le_rfl)

theorem nsersPrefixed_okG {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) {A : NSerS w enc lenR stk t π} (tMode : Bool) (hA : tMode = true → NSerST A)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : ℕ) (v : t.denote) (acc : List Bool)
    (hc : BlockAt p o (wrConstSeq lenR pre o ++ A.code (o + 12 * pre.length))) :
    ∃ g, DetBG (spec := spec) tMode w M p o (12 * pre.length + A.len)
      (NSerPreS w enc lenR stk hb H R t v π acc (pre ++ A.bits v).length) g
      (WrPostS w lenR stk acc (pre ++ A.bits v)) (16 * pre.length + A.time v)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (pre ++ A.bits v).length)) := by
  obtain ⟨hb1, hb2⟩ := blockAt_app hc (wrConstSeq_length lenR pre o)
  obtain ⟨_, h1BT⟩ := wrConstSeq_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 pre acc o hb1
  have h1' := (DetBG.ofDetBT tMode h1BT).mono
    (Pre' := NSerPreS w enc lenR stk hb H R t v π acc (pre ++ A.bits v).length)
    (Q' := WrPostS w lenR 0 acc pre)
    (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (pre ++ A.bits v).length))
    (fun _ hc' => wrPre_mono hc'.wrPre (by simp))
    (fun _ _ _ hq => wrPostS_of_wrPost hq)
    (fun _ _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp)) _) le_rfl
  obtain ⟨_, h2⟩ := A.okG tMode hA (spec := spec) M p (o + 12 * pre.length) hb H R v (acc ++ pre) hb2
  have h12 := detBG_seq h1' h2
    (fun _ _ hc' hq1 => by
      have hlen : (pre ++ A.bits v).length = pre.length + (A.bits v).length := List.length_append
      exact nserPreS_after_postS h13 (Nat.zero_le stk) le_rfl (hlen ▸ hc'.wrPre) hc'.root
        hc'.hpStkLeC hc'.navIn hc'.repr hq1)
    (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ hq1 => by
      rw [hq1.2.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (lenR_ne h13 (by decide)).symm]
      exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)
  exact ⟨_, h12.mono (fun _ h => h)
    (fun _ _ _ ⟨hq1, hq2⟩ => wrPostS_trans h13 (Nat.zero_le stk) le_rfl hq1 hq2)
    (fun _ _ _ _ => le_rfl) le_rfl⟩

/-- Prepend a static bit list `pre` before `A : NSerS`. -/
@[expose] def nsersPrefixed {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (A : NSerS w enc lenR stk t π) : NSerS w enc lenR stk t π where
  code o := wrConstSeq lenR pre o ++ A.code (o + 12 * pre.length)
  len := 12 * pre.length + A.len
  code_length o := by simp [wrConstSeq_length, A.code_length]
  qfree o := (qfree_wrConstSeq lenR pre o).append (A.qfree _)
  bits v := pre ++ A.bits v
  time v := 16 * pre.length + A.time v
  bits_le_time v := by have := A.bits_le_time v; simp [List.length_append]; omega
  ok {ι spec _ _} M p o hb H R v acc hc :=
    nsersPrefixed_okG h13 pre false (fun h => Bool.noConfusion h) (spec := spec) M p o hb H R v acc hc

theorem nsersPrefixed_t {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {t : Ty S₀} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) {A : NSerS w enc lenR stk t π} (hA : NSerST A) :
    NSerST (nsersPrefixed h13 pre A) :=
  fun M p o hb H R v acc hc =>
    (nsersPrefixed_okG h13 pre true (fun _ => hA) M p o hb H R v acc hc).choose_spec.toBlockTouched

theorem nsersProd_okG {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stkA stkB : ℕ} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerS w enc lenR stkA t (π ++ [false])} {B : NSerS w enc lenR stkB u (π ++ [true])}
    (tMode : Bool) (hA : tMode = true → NSerST A) (hB : tMode = true → NSerST B)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : ℕ) (v : (Ty.prod t u).denote) (acc : List Bool)
    (hc : BlockAt p o (A.code o ++ B.code (o + A.len))) :
    ∃ g, DetBG (spec := spec) tMode w M p o (A.len + B.len)
      (NSerPreS w enc lenR (max stkA stkB) hb H R (.prod t u) v π acc (A.bits v.1 ++ B.bits v.2).length) g
      (WrPostS w lenR (max stkA stkB) acc (A.bits v.1 ++ B.bits v.2)) (A.time v.1 + B.time v.2)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits v.1 ++ B.bits v.2).length)) := by
  obtain ⟨hb1, hb2⟩ := blockAt_app hc (A.code_length o)
  obtain ⟨_, h1⟩ := A.okG tMode hA (spec := spec) M p o hb H R v.1 acc hb1
  have h1' := h1.mono
    (Pre' := NSerPreS w enc lenR (max stkA stkB) hb H R (.prod t u) v π acc (A.bits v.1 ++ B.bits v.2).length)
    (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits v.1 ++ B.bits v.2).length))
    (fun _ hc' => by
      obtain ⟨_, _, hxH, hr1, _⟩ := hc'.repr
      refine ⟨wrPre_mono hc'.wrPre (by simp), hc'.root, by have := hc'.hpStkLeC; omega,
        navIn_append _ _ _ _ false hc'.navIn (by simp; omega), ?_⟩
      rw [navFrom_append]; simpa using hr1)
    (fun _ _ _ hq => hq)
    (fun _ _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp)) _) le_rfl
  obtain ⟨_, h2⟩ := B.okG tMode hB (spec := spec) M p (o + A.len) hb H R v.2 (acc ++ A.bits v.1) hb2
  have h12 := detBG_seq h1' h2
    (fun _ _ hc' hq1 => by
      obtain ⟨_, _, hxH, _, hr2⟩ := hc'.repr
      have hlen : (A.bits v.1 ++ B.bits v.2).length = (A.bits v.1).length + (B.bits v.2).length := List.length_append
      exact nserPreS_after_postS h13 (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        (hlen ▸ hc'.wrPre) hc'.root hc'.hpStkLeC
        (navIn_append _ _ _ _ true hc'.navIn (by simp; omega))
        (by rw [navFrom_append]; simpa using hr2) hq1)
    (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ hq1 => by
      rw [hq1.2.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (lenR_ne h13 (by decide)).symm]
      exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)
  exact ⟨_, h12.mono (fun _ h => h)
    (fun _ _ _ ⟨hq1, hq2⟩ => wrPostS_trans h13 (Nat.le_max_left _ _) (Nat.le_max_right _ _) hq1 hq2)
    (fun _ _ _ _ => le_rfl) le_rfl⟩

/-- Product combinator for `NSerS` (`stk = max stkA stkB`). -/
@[expose] def nsersProd {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stkA stkB : ℕ} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerS w enc lenR stkA t (π ++ [false])) (B : NSerS w enc lenR stkB u (π ++ [true])) :
    NSerS w enc lenR (max stkA stkB) (.prod t u) π where
  code o := A.code o ++ B.code (o + A.len)
  len := A.len + B.len
  code_length o := by simp [A.code_length, B.code_length]
  qfree o := (A.qfree o).append (B.qfree _)
  bits v := A.bits v.1 ++ B.bits v.2
  time v := A.time v.1 + B.time v.2
  bits_le_time v := by
    have h1 := A.bits_le_time v.1; have h2 := B.bits_le_time v.2
    simp only [List.length_append]; omega
  ok {ι spec _ _} M p o hb H R v acc hc :=
    nsersProd_okG h13 false (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
      (spec := spec) M p o hb H R v acc hc

theorem nsersProd_t {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {lenR : Fin numRegs} {stkA stkB : ℕ} {t u : Ty S₀} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerS w enc lenR stkA t (π ++ [false])} {B : NSerS w enc lenR stkB u (π ++ [true])}
    (hA : NSerST A) (hB : NSerST B) :
    NSerST (nsersProd h13 A B) :=
  fun M p o hb H R v acc hc =>
    (nsersProd_okG h13 true (fun _ => hA) (fun _ => hB) M p o hb H R v acc hc).choose_spec.toBlockTouched

theorem nsersOpt_okG {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerS w enc lenR stk t (π ++ [false])} (tMode : Bool) (hA : tMode = true → NSerST A)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : ℕ) (v : (Ty.opt t).denote) (acc : List Bool)
    (hc : BlockAt p o (navCode π ++ iteC (.eq rX rZ) (o + (navCode π).length)
      (fun o' => wrConst lenR true o' ++ A.code (o' + 12))
      (fun o' => wrConst lenR false o'))) :
    let bitsV := match v with | none => [false] | some a => true :: A.bits a
    let timeV := match v with | none => (navCode π).length + 18 | some a => (navCode π).length + 18 + A.time a
    ∃ g, DetBG (spec := spec) tMode w M p o ((navCode π).length + ((12 + A.len) + 2 + 12))
      (NSerPreS w enc lenR stk hb H R (.opt t) v π acc bitsV.length) g
      (WrPostS w lenR stk acc bitsV) timeV
      (fun c => c.data.regs rC + wordsFor w (acc.length + bitsV.length)) := by
  dsimp only
  obtain ⟨hnav, hite⟩ := blockAt_app hc rfl
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  have hELen : (wrConst lenR true (o + (navCode π).length + 1) ++
      A.code (o + (navCode π).length + 1 + 12)).length = 12 + A.len := by
    simp [wrConst_length, A.code_length]
  have hTLen : (wrConst lenR false
      (o + (navCode π).length + (wrConst lenR true (o + (navCode π).length + 1) ++
        A.code (o + (navCode π).length + 1 + 12)).length + 2)).length = 12 :=
    wrConst_length _ _ _
  cases v with
  | none =>
      obtain ⟨_, h00⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) lenR false acc _ h13 hT
      have h0' := DetBG.len_eq (DetBG.ofDetBT tMode (DetBT.of_detB_blockTouched h00
        (wrConst_blockTouched lenR h13 false acc _ hT))) hTLen
      have hI := detBG_ite_true (.eq rX rZ)
        (Pre := fun c => NSerPreS w enc lenR stk hb H R (.opt t) none π acc 1 c ∧
          c.data.regs rX = navFrom c.data.mem R π)
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + 1)) hbr hj h0'
        (fun c _ ⟨hc', hX⟩ => by have hrep : navFrom c.data.mem R π = 0 := hc'.repr; simp [condHolds, hX, hrep, hc'.wrPre.zero])
        (fun _ _ ⟨hc', _⟩ => wrPre_goto _ hc'.wrPre)
        (fun _ _ _ _ => le_rfl)
      have hI' := DetBG.len_eq (len' := (12 + A.len) + 2 + 12) (hI.mono (Q' := WrPostS w lenR stk acc [false]) (t' := 18) (fun _ h => h)
        (fun c _ _ hq => wrPostS_data (goto_data c _).symm rfl (wrPostS_of_wrPost hq))
        (fun _ _ _ _ => le_rfl) (by decide)) (by simp [wrConst_length, A.code_length])
      exact ⟨_, detBG_after_navSerS h13 hnav hI'⟩
  | some a =>
      obtain ⟨hE1, hE2⟩ := blockAt_app hE (wrConst_length lenR true _)
      obtain ⟨_, h10⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) lenR true acc _ h13 hE1
      have h1' := (DetBG.len_eq (DetBG.ofDetBT tMode (DetBT.of_detB_blockTouched h10
        (wrConst_blockTouched lenR h13 true acc _ hE1))) (wrConst_length _ _ _)).mono
        (Pre' := NSerPreS w enc lenR stk hb H R (.opt t) (some a) π acc (1 + (A.bits a).length))
        (Q' := WrPostS w lenR 0 acc [true])
        (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (1 + (A.bits a).length)))
        (fun _ hc' => wrPre_mono hc'.wrPre (by omega))
        (fun _ _ _ hq => wrPostS_of_wrPost hq)
        (fun _ _ _ _ => Nat.add_le_add_left (wordsFor_mono (by omega)) _) le_rfl
      obtain ⟨_, h2⟩ := A.okG tMode hA (spec := spec) M p _ hb H R a (acc ++ [true]) hE2
      have h12 := detBG_seq h1' h2
        (fun c _ hc' hq1 => by
          obtain ⟨_, _, hxH, hr⟩ := hc'.repr
          exact nserPreS_after_postS h13 (Nat.zero_le stk) le_rfl
            (show WrPre w lenR acc ([true].length + (A.bits a).length) c from hc'.wrPre)
            hc'.root hc'.hpStkLeC (navIn_append _ _ _ _ false hc'.navIn (by simp; omega))
            (by rw [navFrom_append]; simpa using hr) hq1)
        (fun _ _ _ _ => le_rfl)
        (fun _ _ _ _ hq1 => by
          rw [hq1.2.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (lenR_ne h13 (by decide)).symm]
          exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)
      have h12' := DetBG.len_eq (h12.mono (Q' := WrPostS w lenR stk acc (true :: A.bits a))
        (fun _ h => h)
        (fun _ _ _ ⟨hq1, hq2⟩ => wrPostS_trans h13 (Nat.zero_le stk) le_rfl hq1 hq2)
        (fun _ _ _ _ => le_rfl) le_rfl) hELen.symm
      have hI := detBG_ite_false (.eq rX rZ)
        (Pre := fun c => NSerPreS w enc lenR stk hb H R (.opt t) (some a) π acc (1 + (A.bits a).length) c ∧
          c.data.regs rX = navFrom c.data.mem R π)
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + (1 + (A.bits a).length)))
        hbr hj h12'
        (fun c _ ⟨hc', hX⟩ => by have hpos : 0 < navFrom c.data.mem R π := hc'.repr.1; simp only [condHolds, decide_eq_false_iff_not, hX, hc'.wrPre.zero]; omega)
        (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _) (fun _ _ _ _ => le_rfl)
      have hI' := DetBG.len_eq (len' := (12 + A.len) + 2 + 12) (hI.mono (Q' := WrPostS w lenR stk acc (true :: A.bits a))
        (t' := 18 + A.time a) (fun _ h => h)
        (fun c _ _ hq => wrPostS_data (goto_data c _).symm (goto_data _ _) hq)
        (fun _ _ _ _ => le_rfl) (by omega)) (by simp [wrConst_length, A.code_length])
      exact ⟨_, (detBG_after_navSerS h13 hnav hI').mono
        (t' := (navCode π).length + 18 + A.time a)
        (fun _ h => h.mono (by simp; omega)) (fun _ _ _ hq => hq)
        (fun _ _ _ _ => by simp only [List.length_cons, Nat.add_comm 1]; exact le_rfl) (by omega)⟩

/-- `Option` combinator for `NSerS`. -/
@[expose] def nsersOpt {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerS w enc lenR stk t (π ++ [false])) : NSerS w enc lenR stk (.opt t) π where
  code o :=
    navCode π ++ iteC (.eq rX rZ) (o + (navCode π).length)
      (fun o' => wrConst lenR true o' ++ A.code (o' + 12))
      (fun o' => wrConst lenR false o')
  len := (navCode π).length + ((12 + A.len) + 2 + 12)
  code_length _ := by simp [iteC, wrConst_length, A.code_length]; omega
  qfree _ := (qfree_navCode π).append (qfree_iteC _ _ _ _
    (fun _ => (qfree_wrConst lenR true _).append (A.qfree _))
    (fun _ => qfree_wrConst lenR false _))
  bits
    | none => [false]
    | some a => true :: A.bits a
  time
    | none => (navCode π).length + 18
    | some a => (navCode π).length + 18 + A.time a
  bits_le_time
    | none => by simp
    | some a => by have := A.bits_le_time a; simp; omega
  ok {ι spec _ _} M p o hb H R v acc hc :=
    nsersOpt_okG h13 false (fun h => Bool.noConfusion h) (spec := spec) M p o hb H R v acc hc

theorem nsersOpt_t {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {t : Ty S₀} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerS w enc lenR stk t (π ++ [false])} (hA : NSerST A) :
    NSerST (nsersOpt h13 A) :=
  fun M p o hb H R v acc hc =>
    (nsersOpt_okG h13 true (fun _ => hA) M p o hb H R v acc hc).choose_spec.toBlockTouched

theorem nsersSum_okG {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stkA stkB : ℕ} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerS w enc lenR stkA t (π ++ [true])} {B : NSerS w enc lenR stkB u (π ++ [true])}
    (tMode : Bool) (hA : tMode = true → NSerST A) (hB : tMode = true → NSerST B)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : ℕ) (v : (Ty.sum t u).denote) (acc : List Bool)
    (hc : BlockAt p o (navCode π ++ (.load rT rX :: iteC (.eq rT rZ) (o + (navCode π).length + 1)
      (fun o' => wrConst lenR true o' ++ B.code (o' + 12))
      (fun o' => wrConst lenR false o' ++ A.code (o' + 12))))) :
    let bitsV := match v with | .inl a => false :: A.bits a | .inr b => true :: B.bits b
    let timeV := match v with | .inl a => (navCode π).length + 19 + A.time a | .inr b => (navCode π).length + 19 + B.time b
    ∃ g, DetBG (spec := spec) tMode w M p o ((navCode π).length + (1 + ((12 + B.len) + 2 + (12 + A.len))))
      (NSerPreS w enc lenR (max stkA stkB) hb H R (.sum t u) v π acc bitsV.length) g
      (WrPostS w lenR (max stkA stkB) acc bitsV) timeV
      (fun c => c.data.regs rC + wordsFor w (acc.length + bitsV.length)) := by
  dsimp only
  let stk := max stkA stkB
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
  obtain ⟨hL, hite⟩ := blockAt_app
    (show BlockAt p (o + (navCode π).length)
      ([RAMInstr.load rT rX] ++ iteC (.eq rT rZ) (o + (navCode π).length + 1)
        (fun o' => wrConst lenR true o' ++ B.code (o' + 12))
        (fun o' => wrConst lenR false o' ++ A.code (o' + 12))) from hrest) rfl
  rw [Nat.add_assoc] at hite
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  have hELen : (wrConst lenR true (o + (navCode π).length + 1 + 1) ++
      B.code (o + (navCode π).length + 1 + 1 + 12)).length = 12 + B.len := by
    simp [wrConst_length, B.code_length]
  have hTLen : (wrConst lenR false
      (o + (navCode π).length + 1 +
        (wrConst lenR true (o + (navCode π).length + 1 + 1) ++
          B.code (o + (navCode π).length + 1 + 1 + 12)).length + 2) ++
      A.code
        (o + (navCode π).length + 1 +
          (wrConst lenR true (o + (navCode π).length + 1 + 1) ++
            B.code (o + (navCode π).length + 1 + 1 + 12)).length + 2 + 12)).length =
      12 + A.len := by
    simp [wrConst_length, A.code_length]
  set mBits : ℕ := match v with | .inl a => 1 + (A.bits a).length | .inr b => 1 + (B.bits b).length
  have hLoad := DetBG.len_eq (detBG_straight (spec := spec) (tMode := tMode) (w := w) (M := M) (p := p)
    [RAMInstr.load rT rX] _
    (Pre := fun c => NSerPreS w enc lenR stk hb H R (.sum t u) v π acc mBits c ∧
      c.data.regs rX = navFrom c.data.mem R π)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + mBits)) hL
    (fun _ _ => by simp [SafeAll, Safe])
    (fun _ c ⟨hc', hX⟩ => by
      have hxH : navFrom c.data.mem R π + 2 ≤ H := by cases v <;> exact hc'.repr.2.2.1
      have hHC := hc'.hpStkLeC; simp [InstrsTouchedBelow, InstrTouchedBelow, hX]; omega)) (rfl : _ = 1)
  have hLoadPre : ∀ c,
      NSerPreS w enc lenR stk hb H R (.sum t u) v π acc mBits c →
      c.data.regs rX = navFrom c.data.mem R π →
      NSerPreS w enc lenR stk hb H R (.sum t u) v π acc mBits (execs [RAMInstr.load rT rX] c) ∧
      (execs [RAMInstr.load rT rX] c).data.regs rT = c.data.mem (navFrom c.data.mem R π) := by
    intro c hc' hX
    have hneL : lenR ≠ rT := lenR_ne h13 (by decide)
    exact ⟨⟨⟨hc'.wrPre.wpos, by simp [exec, hc'.wrPre.one], by simp [exec, hc'.wrPre.zero],
      by simp [exec, hc'.wrPre.wr], by simpa [exec] using hc'.wrPre.words,
      by simp [exec, hneL, hc'.wrPre.len], by simpa [exec] using hc'.wrPre.fit⟩,
      by simp [exec, hc'.root], by simpa [exec] using hc'.hpStkLeC,
      by simpa [exec] using hc'.navIn, by simpa [exec] using hc'.repr⟩, by simp [exec, hX]⟩
  have hPostLoad : ∀ (bs' : List Bool) (c c' : RAMCfg numRegs),
      WrPostS w lenR stk acc bs' (execs [RAMInstr.load rT rX] c) c' → WrPostS w lenR stk acc bs' c c' := by
    intro bs' c c' ⟨hl, hW, hlow, hr⟩
    refine ⟨hl, by simpa [exec] using hW,
      fun b' hb' => by simpa [exec] using hlow b' (by simpa [exec] using hb'),
      fun i i1 i2 i3 i4 i5 i6 i7 => ?_⟩
    rw [hr i i1 i2 i3 i4 i5 i6 i7]; simp [exec, i2]
  cases v with
  | inl a =>
      obtain ⟨hT1, hT2⟩ := blockAt_app hT (wrConst_length lenR false _)
      obtain ⟨_, h10⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) lenR false acc _ h13 hT1
      have h1' := (DetBG.len_eq (DetBG.ofDetBT tMode (DetBT.of_detB_blockTouched h10
        (wrConst_blockTouched lenR h13 false acc _ hT1))) (wrConst_length _ _ _)).mono
        (Pre' := NSerPreS w enc lenR stk hb H R (.sum t u) (.inl a) π acc (1 + (A.bits a).length))
        (Q' := WrPostS w lenR 0 acc [false])
        (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (1 + (A.bits a).length)))
        (fun _ hc' => wrPre_mono hc'.wrPre (by omega))
        (fun _ _ _ hq => wrPostS_of_wrPost hq)
        (fun _ _ _ _ => Nat.add_le_add_left (wordsFor_mono (by omega)) _) le_rfl
      obtain ⟨_, h2⟩ := A.okG tMode hA (spec := spec) M p _ hb H R a (acc ++ [false]) hT2
      have h12 := detBG_seq h1' h2
        (fun c _ hc' hq1 => by
          obtain ⟨_, _, hxH, _, hr⟩ := hc'.repr
          exact nserPreS_after_postS h13 (Nat.zero_le stk) (Nat.le_max_left _ _)
            (show WrPre w lenR acc ([false].length + (A.bits a).length) c from hc'.wrPre)
            hc'.root hc'.hpStkLeC (navIn_append _ _ _ _ true hc'.navIn (by simp; omega))
            (by rw [navFrom_append]; simpa using hr) hq1)
        (fun _ _ _ _ => le_rfl)
        (fun _ _ _ _ hq1 => by
          rw [hq1.2.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (lenR_ne h13 (by decide)).symm]
          exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)
      have h12' := DetBG.len_eq (h12.mono (Q' := WrPostS w lenR stk acc (false :: A.bits a))
        (fun _ h => h) (fun _ _ _ ⟨hq1, hq2⟩ => wrPostS_trans h13 (Nat.zero_le stk) (Nat.le_max_left _ _) hq1 hq2)
        (fun _ _ _ _ => le_rfl) le_rfl) hTLen.symm
      have hI := detBG_ite_true (.eq rT rZ)
        (Pre := fun c => NSerPreS w enc lenR stk hb H R (.sum t u) (.inl a) π acc (1 + (A.bits a).length) c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + (1 + (A.bits a).length))) hbr hj h12'
        (fun c _ ⟨hc', hT0⟩ => by have htag : c.data.mem (navFrom c.data.mem R π) = 0 := hc'.repr.2.2.2.1; simp [condHolds, hT0, htag, hc'.wrPre.zero])
        (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _) (fun _ _ _ _ => le_rfl)
      have hLI := detBG_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX)
        (fun _ _ _ _ => le_rfl) (fun _ _ _ _ _ => by simp [exec, mBits])
      have hLI' := DetBG.len_eq (len' := 1 + ((12 + B.len) + 2 + (12 + A.len))) (hLI.mono (Q' := WrPostS w lenR stk acc (false :: A.bits a))
        (t' := 19 + A.time a) (fun _ h => h)
        (fun _ _ _ hq => hPostLoad _ _ _ (wrPostS_data (goto_data _ _).symm rfl hq.2))
        (fun _ _ _ _ => le_rfl) (by simp; omega)) (by simp [wrConst_length, A.code_length, B.code_length])
      exact ⟨_, (detBG_after_navSerS h13 hnav hLI').mono (t' := (navCode π).length + 19 + A.time a)
        (fun _ h => h.mono (by simp [mBits]; omega)) (fun _ _ _ hq => hq)
        (fun _ _ _ _ => by simp only [mBits, List.length_cons, Nat.add_comm 1]; exact le_rfl) (by omega)⟩
  | inr b =>
      obtain ⟨hE1, hE2⟩ := blockAt_app hE (wrConst_length lenR true _)
      obtain ⟨_, h10⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) lenR true acc _ h13 hE1
      have h1' := (DetBG.len_eq (DetBG.ofDetBT tMode (DetBT.of_detB_blockTouched h10
        (wrConst_blockTouched lenR h13 true acc _ hE1))) (wrConst_length _ _ _)).mono
        (Pre' := NSerPreS w enc lenR stk hb H R (.sum t u) (.inr b) π acc (1 + (B.bits b).length))
        (Q' := WrPostS w lenR 0 acc [true])
        (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (1 + (B.bits b).length)))
        (fun _ hc' => wrPre_mono hc'.wrPre (by omega))
        (fun _ _ _ hq => wrPostS_of_wrPost hq)
        (fun _ _ _ _ => Nat.add_le_add_left (wordsFor_mono (by omega)) _) le_rfl
      obtain ⟨_, h2⟩ := B.okG tMode hB (spec := spec) M p _ hb H R b (acc ++ [true]) hE2
      have h12 := detBG_seq h1' h2
        (fun c _ hc' hq1 => by
          obtain ⟨_, _, hxH, _, hr⟩ := hc'.repr
          exact nserPreS_after_postS h13 (Nat.zero_le stk) (Nat.le_max_right _ _)
            (show WrPre w lenR acc ([true].length + (B.bits b).length) c from hc'.wrPre)
            hc'.root hc'.hpStkLeC (navIn_append _ _ _ _ true hc'.navIn (by simp; omega))
            (by rw [navFrom_append]; simpa using hr) hq1)
        (fun _ _ _ _ => le_rfl)
        (fun _ _ _ _ hq1 => by
          rw [hq1.2.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (lenR_ne h13 (by decide)).symm]
          exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)
      have h12' := DetBG.len_eq (h12.mono (Q' := WrPostS w lenR stk acc (true :: B.bits b))
        (fun _ h => h) (fun _ _ _ ⟨hq1, hq2⟩ => wrPostS_trans h13 (Nat.zero_le stk) (Nat.le_max_right _ _) hq1 hq2)
        (fun _ _ _ _ => le_rfl) le_rfl) hELen.symm
      have hI := detBG_ite_false (.eq rT rZ)
        (Pre := fun c => NSerPreS w enc lenR stk hb H R (.sum t u) (.inr b) π acc (1 + (B.bits b).length) c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + (1 + (B.bits b).length))) hbr hj h12'
        (fun c _ ⟨hc', hT0⟩ => by have htag : c.data.mem (navFrom c.data.mem R π) = 1 := hc'.repr.2.2.2.1; simp [condHolds, hT0, htag, hc'.wrPre.zero])
        (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _) (fun _ _ _ _ => le_rfl)
      have hLI := detBG_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX)
        (fun _ _ _ _ => le_rfl) (fun _ _ _ _ _ => by simp [exec, mBits])
      have hLI' := DetBG.len_eq (len' := 1 + ((12 + B.len) + 2 + (12 + A.len))) (hLI.mono (Q' := WrPostS w lenR stk acc (true :: B.bits b))
        (t' := 19 + B.time b) (fun _ h => h)
        (fun _ _ _ hq => hPostLoad _ _ _ (wrPostS_data (goto_data _ _).symm (goto_data _ _) hq.2))
        (fun _ _ _ _ => le_rfl) (by simp; omega)) (by simp [wrConst_length, A.code_length, B.code_length])
      exact ⟨_, (detBG_after_navSerS h13 hnav hLI').mono (t' := (navCode π).length + 19 + B.time b)
        (fun _ h => h.mono (by simp [mBits]; omega)) (fun _ _ _ hq => hq)
        (fun _ _ _ _ => by simp only [mBits, List.length_cons, Nat.add_comm 1]; exact le_rfl) (by omega)⟩

/-- `Sum` combinator for `NSerS` (`stk = max stkA stkB`). -/
@[expose] def nsersSum {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stkA stkB : ℕ} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerS w enc lenR stkA t (π ++ [true])) (B : NSerS w enc lenR stkB u (π ++ [true])) :
    NSerS w enc lenR (max stkA stkB) (.sum t u) π where
  code o :=
    navCode π ++ (.load rT rX :: iteC (.eq rT rZ) (o + (navCode π).length + 1)
      (fun o' => wrConst lenR true o' ++ B.code (o' + 12))
      (fun o' => wrConst lenR false o' ++ A.code (o' + 12)))
  len := (navCode π).length + (1 + ((12 + B.len) + 2 + (12 + A.len)))
  code_length _ := by simp [iteC, wrConst_length, A.code_length, B.code_length]; omega
  qfree _ := (qfree_navCode π).append (QFree.cons rfl (qfree_iteC _ _ _ _
    (fun _ => (qfree_wrConst lenR true _).append (B.qfree _))
    (fun _ => (qfree_wrConst lenR false _).append (A.qfree _))))
  bits
    | .inl a => false :: A.bits a
    | .inr b => true :: B.bits b
  time
    | .inl a => (navCode π).length + 19 + A.time a
    | .inr b => (navCode π).length + 19 + B.time b
  bits_le_time
    | .inl a => by have := A.bits_le_time a; simp; omega
    | .inr b => by have := B.bits_le_time b; simp; omega
  ok {ι spec _ _} M p o hb H R v acc hc :=
    nsersSum_okG h13 false (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
      (spec := spec) M p o hb H R v acc hc

theorem nsersSum_t {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {lenR : Fin numRegs} {stkA stkB : ℕ} {t u : Ty S₀} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerS w enc lenR stkA t (π ++ [true])} {B : NSerS w enc lenR stkB u (π ++ [true])}
    (hA : NSerST A) (hB : NSerST B) :
    NSerST (nsersSum h13 A B) :=
  fun M p o hb H R v acc hc =>
    (nsersSum_okG h13 true (fun _ => hA) (fun _ => hB) M p o hb H R v acc hc).choose_spec.toBlockTouched

/-! ### List combinator `nsersList` -/

@[expose] def nslPre (stkA : ℕ) : List (RAMInstr numRegs) :=
  [.const rD (stkA + 3), .bin .sub rD rC rD, .store rD rR,
   .load rN rX, .bin .add rT rX rONE, .load rT rT]

@[expose] def nslB1 (stkA : ℕ) : List (RAMInstr numRegs) :=
  [.const rD (stkA + 2), .bin .sub rD rC rD, .store rD rT,
   .bin .add rD rD rONE, .bin .sub rN rN rONE, .store rD rN,
   .load rR rT]

@[expose] def nslB2 (stkA : ℕ) : List (RAMInstr numRegs) :=
  [.const rD (stkA + 2), .bin .sub rD rC rD, .load rT rD,
   .bin .add rD rD rONE, .load rN rD,
   .bin .add rT rT rONE, .load rT rT]

@[expose] def nslPostR (stkA : ℕ) : List (RAMInstr numRegs) :=
  [.const rD (stkA + 3), .bin .sub rD rC rD, .load rR rD]

@[expose] def nslBody {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stkA : ℕ} {t : Ty S} (A : NSerS w enc lenR stkA t []) (o : ℕ) :
    List (RAMInstr numRegs) :=
  nslB1 stkA ++ (wrConst lenR true (o + 7) ++ (A.code (o + 19) ++ nslB2 stkA))

theorem nslBody_length {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stkA : ℕ} {t : Ty S} (A : NSerS w enc lenR stkA t []) (o : ℕ) :
    (nslBody A o).length = A.len + 26 := by
  simp [nslBody, nslB1, nslB2, wrConst_length, A.code_length]; omega

theorem flatten_true_append_false {α : Type} (f : α → List Bool) :
    ∀ l : List α, (l.map fun a => true :: f a).flatten ++ [false] = encList f l
  | [] => rfl
  | a :: l => by
      simp only [List.map_cons, List.flatten_cons, List.cons_append, List.append_assoc,
        flatten_true_append_false f l, encList_cons]

def nslTB {α : Type} (f : α → ℕ) (l : List α) (k : ℕ) : ℕ :=
  (l.reverse[k]?.map f).getD 0 + 30

theorem loopT_nslTB {α : Type} (f : α → ℕ) (l : List α) :
    loopT (nslTB f l) l.length = (l.map fun a => f a + 32).sum + 1 := by
  unfold loopT nslTB
  congr 1
  rw [← List.sum_reverse (l.map _), ← List.map_reverse]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp [List.getElem?_eq_getElem (by simpa using h1 : i < l.reverse.length)]

theorem wordsAt_update_below {m : ℕ → ℕ} {base a val : ℕ} {ws : List ℕ} (ha : a < base)
    (hW : WordsAt m base ws) : WordsAt (Function.update m a val) base ws := by
  intro k hk
  rw [Function.update_of_ne (by omega)]
  exact hW k hk

/-- Loop invariant for `nsersList` at `k` remaining elements. -/
def nslInv {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stkA : ℕ} {t : Ty S} (A : NSerS w enc lenR stkA t [])
    (l : List t.denote) (acc : List Bool) (H R : ℕ) (c0 : RAMCfg numRegs) (k : ℕ)
    (c : RAMCfg numRegs) : Prop :=
  let pref := ((l.take (l.length - k)).map fun a => true :: A.bits a).flatten
  let rem := ((l.drop (l.length - k)).map fun a => true :: A.bits a).flatten ++ [false]
  k ≤ l.length ∧
  c.data.regs rN = k ∧
  c.data.regs rT = cellPtr c0.data.mem (c0.data.mem (c0.data.regs rX + 1)) (l.length - k) ∧
  WrPre w lenR (acc ++ pref) rem.length c ∧
  c.data.regs rC = c0.data.regs rC ∧
  c.data.mem (c0.data.regs rC - (stkA + 3)) = R ∧
  (∀ b, b < H → c.data.mem b = c0.data.mem b) ∧
  (∀ b, b + (stkA + 3) < c0.data.regs rC → c.data.mem b = c0.data.mem b) ∧
  ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ rR → i ≠ lenR →
    c.data.regs i = c0.data.regs i

theorem flatten_take_drop {α β : Type} (f : α → List β) (l : List α) (j : ℕ) :
    ((l.take j).map f).flatten.length + ((l.drop j).map f).flatten.length =
      (l.map f).flatten.length := by
  conv_rhs => rw [← List.take_append_drop j l]
  rw [List.map_append, List.flatten_append, List.length_append]

theorem flatten_drop_succ {α β : Type} (f : α → List β) (l : List α) (j : ℕ)
    (hj : j < l.length) :
    ((l.drop j).map f).flatten = f l[j] ++ ((l.drop (j + 1)).map f).flatten := by
  rw [List.drop_eq_getElem_cons hj, List.map_cons, List.flatten_cons]

theorem nsersList_okG {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stkA : ℕ} {t : Ty S} (h13 : 13 ≤ lenR.val)
    {A : NSerS w enc lenR stkA t []} (tMode : Bool) (hA : tMode = true → NSerST A) (π : List Bool)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : ℕ) (l : List t.denote) (acc : List Bool)
    (hc : BlockAt p o (let o1 := o + (navCode π).length; let oL := o1 + 6; let oP := oL + (A.len + 26 + 2)
      navCode π ++ (nslPre stkA ++ (loopC (.eq rN rZ) oL (nslBody A) ++
        (nslPostR stkA ++ wrConst lenR false (oP + 3)))))) :
    ∃ g, DetBG (spec := spec) tMode w M p o ((navCode π).length + (6 + ((A.len + 26 + 2) + (3 + 12))))
      (NSerPreS w enc lenR (stkA + 3) hb H R (.list t) l π acc (encList A.bits l).length) g
      (WrPostS w lenR (stkA + 3) acc (encList A.bits l))
      ((navCode π).length + 26 + (l.map fun a => A.time a + 32).sum)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (encList A.bits l).length)) := by
  let o1 := o + (navCode π).length
  let oL := o1 + 6
  let oP := oL + (A.len + 26 + 2)
  obtain ⟨hnav, hr1⟩ := blockAt_app hc rfl
  obtain ⟨hbPre, hr2⟩ := blockAt_app hr1 (by rfl : (nslPre stkA).length = 6)
  obtain ⟨hbLoop, hr3⟩ := blockAt_app hr2
    (by simp [loopC, nslBody_length] : (loopC (.eq rN rZ) oL (nslBody A)).length = A.len + 26 + 2)
  obtain ⟨hbPostR, hbPostF⟩ := blockAt_app hr3 (by rfl : (nslPostR stkA).length = 3)
  obtain ⟨hbrL, hjL, hbBody⟩ := loopC_parts hbLoop
  rw [nslBody_length] at hbrL hjL
  obtain ⟨hbB1, hrB1⟩ := blockAt_app hbBody (by rfl : (nslB1 stkA).length = 7)
  obtain ⟨hbTrue, hrB2⟩ := blockAt_app hrB1 (wrConst_length lenR true (oL + 1 + 7))
  obtain ⟨hbA, hbB2⟩ := blockAt_app hrB2 (A.code_length (oL + 1 + 19))
  have hneLD : lenR ≠ rD := lenR_ne h13 (by decide)
  have hneLN : lenR ≠ rN := lenR_ne h13 (by decide)
  have hneLT : lenR ≠ rT := lenR_ne h13 (by decide)
  have hneLR : lenR ≠ rR := lenR_ne h13 (by decide)
  have hBitsEq : encList A.bits l = (l.map fun a => true :: A.bits a).flatten ++ [false] :=
    (flatten_true_append_false A.bits l).symm
  have hAfterNav : ∃ gRest, DetBG (spec := spec) tMode w M p o1 (6 + ((A.len + 26 + 2) + (3 + 12)))
      (fun c0 => NSerPreS w enc lenR (stkA + 3) hb H R (.list t) l π acc (encList A.bits l).length c0 ∧
        c0.data.regs rX = navFrom c0.data.mem R π)
      gRest (WrPostS w lenR (stkA + 3) acc (encList A.bits l))
      (26 + (l.map fun a => A.time a + 32).sum)
      (fun c0 => c0.data.regs rC + wordsFor w (acc.length + (encList A.bits l).length)) := by
    refine detBG_point _ _ _ (fun c0 _ ⟨hc0, hX0⟩ => ?_)
    set B₀ := c0.data.regs rC + wordsFor w (acc.length + (encList A.bits l).length) with hB₀
    have hRepr0 : Repr w enc hb H c0.data.mem (.list t) l (c0.data.regs rX) := by rw [hX0]; exact hc0.repr
    simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr] at hRepr0
    obtain ⟨_, _, hxH, hlen0, hfn0, hcells⟩ := hRepr0
    have hHC0 : H + (stkA + 3) ≤ c0.data.regs rC := hc0.hpStkLeC
    have hFitC0 : Fits w (c0.data.regs rC) := fits_mono hc0.wrPre.fit (by omega)
    have hFitH : Fits w H := hc0.fitsH
    have hPreSafe : SafeAll w (nslPre stkA) c0 := by
      have hS3 : Fits w (stkA + 3) := fits_mono hFitC0 (by omega)
      have hSub : Fits w (c0.data.regs rC - (stkA + 3)) := fits_mono hFitC0 (by omega)
      have hXp1 : Fits w (c0.data.regs rX + 1) := fits_mono hFitH (by omega)
      dsimp only [nslPre, SafeAll, Safe, exec]
      refine ⟨hS3, ?_, trivial, trivial, ?_, trivial, trivial⟩
      · simp +decide [set_regs, RAMBinOp.eval, hSub]
      · simp +decide [set_regs, RAMBinOp.eval, hc0.wrPre.one, hXp1]
    have hPreTch : InstrsTouchedBelow B₀ (nslPre stkA) c0 := by
      simp +decide [nslPre, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
        hc0.wrPre.one]
      exact ⟨by omega, by omega, by omega⟩
    have hPreBG : DetBG (spec := spec) tMode w M p o1 6 (fun c => c = c0) (execs (nslPre stkA))
        (fun _ c1 => nslInv A l acc H R c0 l.length c1) 6 (fun _ => B₀) := by
      refine (DetBG.len_eq (detBG_straight (spec := spec) (tMode := tMode) (w := w) (M := M) (p := p)
        (nslPre stkA) o1 hbPre (Pre := fun c => c = c0) (B := fun _ => B₀)
        (fun c hc => hc ▸ hPreSafe) (fun _ c hc => hc ▸ hPreTch)) (by rfl)).mono
        (fun _ h => h) (fun c _ hc _ => ?_) (fun _ _ _ _ => le_rfl) le_rfl
      cases hc.symm
      obtain ⟨c1, hc1⟩ : ∃ c1, execs (nslPre stkA) c0 = c1 := ⟨_, rfl⟩
      rw [hc1]
      have hs0_lt_C : c0.data.regs rC - (stkA + 3) < c0.data.regs rC := by omega
      have hc1M : c1.data.mem = Function.update c0.data.mem (c0.data.regs rC - (stkA + 3)) R := by
        rw [← hc1]; simp +decide [nslPre, exec, set_regs, RAMBinOp.eval, hc0.root]
      have hc1N : c1.data.regs rN = l.length := by
        rw [← hc1]; simp +decide [nslPre, exec, set_regs, RAMBinOp.eval,
          Function.update_of_ne (by omega : c0.data.regs rX ≠ c0.data.regs rC - (stkA + 3)), hlen0]
      have hc1T : c1.data.regs rT = c0.data.mem (c0.data.regs rX + 1) := by
        rw [← hc1]; simp +decide [nslPre, exec, set_regs, RAMBinOp.eval, hc0.wrPre.one,
          Function.update_of_ne (by omega : c0.data.regs rX + 1 ≠ c0.data.regs rC - (stkA + 3))]
      have hc1Keep : ∀ i, i ≠ rD → i ≠ rN → i ≠ rT → c1.data.regs i = c0.data.regs i := by
        intro i h1 h2 h3; rw [← hc1]; simp +decide [nslPre, exec, set_regs, h1, h2, h3]
      refine ⟨le_rfl, hc1N, by simp [Nat.sub_self, cellPtr, hc1T], ?_,
        hc1Keep rC (by decide) (by decide) (by decide),
        by rw [hc1M, Function.update_self],
        fun b hb' => by rw [hc1M, Function.update_of_ne (by omega)],
        fun b hb' => by rw [hc1M, Function.update_of_ne (by omega)],
        fun i _ h2 _ h4 h5 _ _ _ => hc1Keep i h4 h5 h2⟩
      simp only [Nat.sub_self, List.take_zero, List.map_nil, List.flatten_nil, List.append_nil, List.drop_zero]
      refine ⟨hc0.wrPre.wpos, (hc1Keep rONE (by decide) (by decide) (by decide)).trans hc0.wrPre.one,
        (hc1Keep rZ (by decide) (by decide) (by decide)).trans hc0.wrPre.zero,
        (hc1Keep rWR (by decide) (by decide) (by decide)).trans hc0.wrPre.wr,
        by rw [hc1Keep rC (by decide) (by decide) (by decide), hc1M]; exact wordsAt_update_below hs0_lt_C hc0.wrPre.words,
        (hc1Keep lenR hneLD hneLN hneLT).trans hc0.wrPre.len,
        by rw [hc1Keep rC (by decide) (by decide) (by decide), ← hBitsEq]; exact hc0.wrPre.fit⟩
    rw [show oL + 1 + 7 + 12 + A.len = oL + 1 + (19 + A.len) by omega] at hbB2
    have hBodyK : ∀ k, ∃ gB, DetBG (spec := spec) tMode w M p (oL + 1) (A.len + 26)
        (nslInv A l acc H R c0 (k + 1)) gB (fun _ c' => nslInv A l acc H R c0 k c')
        (nslTB A.time l k) (fun _ => B₀) := by
      intro k
      by_cases hk : k + 1 ≤ l.length
      swap
      · exact ⟨id, (detBG_vac (spec := spec) (tMode := tMode) (w := w) (M := M) (p := p) (oL + 1) _ _ id
          (fun _ c' => nslInv A l acc H R c0 k c') (fun _ => B₀)).mono
          (fun _ h => hk h.1) (fun _ _ h _ => (hk h.1).elim) (fun _ _ _ h => (hk h.1).elim) le_rfl⟩
      have hjIdx : l.length - (k + 1) < l.length := by omega
      let j := l.length - (k + 1)
      have hj1 : l.length - k = j + 1 := by omega
      let elem := l[j]
      have hTB_eq : nslTB A.time l k = A.time elem + 30 := by
        unfold nslTB; have hr : j = l.length - 1 - k := by omega
        have hrev : l.reverse[k]? = some elem := by
          rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_reverse]; simp [elem, j, hr]
        rw [hrev]; rfl
      obtain ⟨cur, hcur⟩ : ∃ cur, cellPtr c0.data.mem (c0.data.mem (c0.data.regs rX + 1)) j = cur := ⟨_, rfl⟩
      obtain ⟨_, hcurH, hreprElem⟩ := hcells j hjIdx
      rw [hcur] at hcurH hreprElem
      refine detBG_point _ _ _ (fun c _ hinv => ?_)
      obtain ⟨_, rNc, rTc, wrPrec, rCc, ms0c, mHc, mLowc, regc⟩ := hinv
      dsimp only [j] at hcur; rw [hcur] at rTc
      let prefJ := ((l.take j).map fun a => true :: A.bits a).flatten
      let remJ := ((l.drop j).map fun a => true :: A.bits a).flatten ++ [false]
      change WrPre w lenR (acc ++ prefJ) remJ.length c at wrPrec
      have hremJ_eq : remJ = true :: (A.bits elem ++
          (((l.drop (j + 1)).map fun a => true :: A.bits a).flatten ++ [false])) := by
        simp only [remJ, flatten_drop_succ _ l j hjIdx, elem, List.cons_append, List.append_assoc]
      have hprefJ1 : ((l.take (j + 1)).map fun a => true :: A.bits a).flatten =
          prefJ ++ (true :: A.bits elem) := by
        simp only [prefJ, List.take_add_one, List.getElem?_eq_getElem (show j < l.length from hjIdx),
          Option.toList, List.map_append, List.flatten_append, List.map_cons, List.map_nil,
          List.flatten_cons, List.flatten_nil, List.append_nil, elem]
      have hTotBits : prefJ.length + remJ.length = (encList A.bits l).length := by
        rw [hBitsEq, List.length_append, List.length_singleton]
        have := flatten_take_drop (fun a => true :: A.bits a) l j
        dsimp only [prefJ, remJ]; simp only [List.length_append, List.length_singleton]; omega
      have c1Val : c.data.regs rONE = 1 := wrPrec.one
      have hB1Safe : SafeAll w (nslB1 stkA) c := by
        have hS2 : Fits w (stkA + 2) := fits_mono hFitC0 (by omega)
        have hs1F : Fits w (c0.data.regs rC - (stkA + 2)) := fits_mono hFitC0 (by omega)
        have hs2F : Fits w (c0.data.regs rC - (stkA + 2) + 1) := fits_mono hFitC0 (by omega)
        have hkF : Fits w k := fits_mono hfn0 (by omega)
        dsimp only [nslB1, SafeAll, Safe, exec]
        refine ⟨hS2, ?_, trivial, ?_, ?_, trivial, trivial, trivial⟩
        · simp +decide [set_regs, RAMBinOp.eval, rCc, hs1F]
        · simp +decide [set_regs, RAMBinOp.eval, rCc, c1Val, hs2F]
        · simp +decide [set_regs, RAMBinOp.eval, rNc, c1Val, hkF]
      have hB1Tch : InstrsTouchedBelow B₀ (nslB1 stkA) c := by
        simp +decide [nslB1, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
          rCc, rTc, c1Val]; exact ⟨by omega, by omega, by omega⟩
      have hB1BG : DetBG (spec := spec) tMode w M p (oL + 1) 7 (fun d => d = c) (execs (nslB1 stkA))
          (fun _ _ => True) 7 (fun _ => B₀) :=
        DetBG.len_eq (detBG_straight (spec := spec) (tMode := tMode) (w := w) (M := M) (p := p) (nslB1 stkA)
          (oL + 1) hbB1 (Pre := fun d => d = c) (B := fun _ => B₀)
          (fun d hd => hd ▸ hB1Safe) (fun _ d hd => hd ▸ hB1Tch)) (by rfl)
      obtain ⟨c1, hc1⟩ : ∃ c1, execs (nslB1 stkA) c = c1 := ⟨_, rfl⟩
      let s0 := c0.data.regs rC - (stkA + 3)
      let s1 := c0.data.regs rC - (stkA + 2)
      let s2 := c0.data.regs rC - (stkA + 2) + 1
      have hsOrder : H ≤ s0 ∧ s0 < s1 ∧ s1 < s2 ∧ s2 < c0.data.regs rC := by dsimp only [s0, s1, s2]; omega
      have hc1M : c1.data.mem = Function.update (Function.update c.data.mem s1 cur) s2 k := by
        rw [← hc1]; simp +decide [nslB1, exec, set_regs, RAMBinOp.eval, rCc, rTc, rNc, c1Val, s1, s2]
      have hc1R : c1.data.regs rR = c0.data.mem cur := by
        have hcur_eq : c.data.mem cur = c0.data.mem cur := mHc cur (by omega)
        rw [← hc1]; simp +decide [nslB1, exec, set_regs, RAMBinOp.eval, rCc, rTc, rNc, c1Val,
          Function.update_of_ne (by omega : cur ≠ c0.data.regs rC - (stkA + 2) + 1),
          Function.update_of_ne (by omega : cur ≠ c0.data.regs rC - (stkA + 2)), hcur_eq]
      have hc1Keep : ∀ i, i ≠ rD → i ≠ rN → i ≠ rR → c1.data.regs i = c.data.regs i := by
        intro i a b d; rw [← hc1]; simp +decide [nslB1, exec, set_regs, a, b, d]
      have hWrC1 : WrPre w lenR (acc ++ prefJ) remJ.length c1 := by
        refine ⟨wrPrec.wpos, (hc1Keep rONE (by decide) (by decide) (by decide)).trans wrPrec.one,
          (hc1Keep rZ (by decide) (by decide) (by decide)).trans wrPrec.zero,
          (hc1Keep rWR (by decide) (by decide) (by decide)).trans wrPrec.wr, ?_,
          (hc1Keep lenR hneLD hneLN hneLR).trans wrPrec.len,
          by rw [hc1Keep rC (by decide) (by decide) (by decide)]; exact wrPrec.fit⟩
        rw [hc1Keep rC (by decide) (by decide) (by decide), rCc, hc1M]
        exact wordsAt_update_below hsOrder.2.2.2 (wordsAt_update_below (by omega) (rCc ▸ wrPrec.words))
      obtain ⟨gTrue, hTrue0⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) lenR true
        (acc ++ prefJ) (oL + 1 + 7) h13 hbTrue
      have hTrueBG : DetBG (spec := spec) tMode w M p (oL + 1 + 7) 12 (fun d => d = c1) gTrue
          (WrPostS w lenR 0 (acc ++ prefJ) [true]) 16 (fun _ => B₀) :=
        (DetBG.len_eq (DetBG.ofDetBT tMode (DetBT.of_detB_blockTouched hTrue0
          (wrConst_blockTouched lenR h13 true (acc ++ prefJ) (oL + 1 + 7) hbTrue)))
          (wrConst_length _ _ _)).mono (Pre' := fun d => d = c1)
          (Q' := WrPostS w lenR 0 (acc ++ prefJ) [true]) (B' := fun _ => B₀)
          (fun d hd => hd ▸ wrPre_mono hWrC1 (by rw [hremJ_eq]; simp))
          (fun _ _ _ hq => wrPostS_of_wrPost hq)
          (fun _ d _ hd => by
            subst d; rw [hc1Keep rC (by decide) (by decide) (by decide), rCc]
            refine Nat.add_le_add_left (wordsFor_mono ?_) _
            have hremPos : 1 ≤ remJ.length := by rw [hremJ_eq]; simp
            simp only [List.length_append]; omega) le_rfl
      obtain ⟨gA, hA0⟩ := A.okG tMode hA (spec := spec) M p (oL + 1 + 19) hb H (c0.data.mem cur) elem
        ((acc ++ prefJ) ++ [true]) hbA
      have hStep12 := DetBG.len_eq (detBG_seq hB1BG hTrueBG
        (fun d _ hd _ => by subst hd; exact hc1) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ _ => le_rfl))
        (by rfl : 7 + 12 = 19)
      have hStep123 := detBG_seq hStep12 hA0
        (fun d _ hd ⟨_, hqT⟩ => by
          subst hd; rw [hc1] at hqT ⊢
          have hag1 : AgreeOn hb H c0.data.mem c1.data.mem := fun b _ hb' => by
            rw [hc1M, Function.update_of_ne (by omega), Function.update_of_ne (by omega), mHc b hb']
          exact nserPreS_after_postS h13 (Nat.zero_le stkA) le_rfl
            (wrPre_mono hWrC1 (by rw [hremJ_eq]; simp [List.length_append]; omega))
            hc1R (by rw [hc1Keep rC (by decide) (by decide) (by decide), rCc]; omega) trivial
            (by simpa [navFrom] using Repr_stable (w := w) (enc := enc) hag1 t elem _ hreprElem) hqT)
        (fun _ _ _ _ => le_rfl)
        (fun _ d _ hd ⟨_, hqT⟩ => by
          subst hd; rw [hc1] at hqT ⊢
          have hrC2 := (hqT.2.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (lenR_ne h13 (by decide)).symm).trans
            ((hc1Keep rC (by decide) (by decide) (by decide)).trans rCc)
          rw [hrC2]; refine Nat.add_le_add_left (wordsFor_mono ?_) _
          have hremElem : 1 + (A.bits elem).length ≤ remJ.length := by
            rw [hremJ_eq]; simp [List.length_append]; omega
          simp only [List.length_append, List.length_singleton]; omega)
      let PreB2 : RAMCfg numRegs → Prop := fun d =>
        d.data.regs rONE = 1 ∧ d.data.regs rC = c0.data.regs rC ∧ d.data.mem s1 = cur
      have hB2BG : DetBG (spec := spec) tMode w M p (oL + 1 + (19 + A.len)) 7 PreB2 (execs (nslB2 stkA))
          (fun _ _ => True) 7 (fun _ => B₀) :=
        DetBG.len_eq (detBG_straight (spec := spec) (tMode := tMode) (w := w) (M := M) (p := p) (nslB2 stkA) _
          hbB2 (Pre := PreB2) (B := fun _ => B₀)
          (fun d ⟨h1d, hCd, hm1d⟩ => by
            have hS2 : Fits w (stkA + 2) := fits_mono hFitC0 (by omega)
            have hs1F : Fits w (c0.data.regs rC - (stkA + 2)) := fits_mono hFitC0 (by omega)
            have hs2F : Fits w (c0.data.regs rC - (stkA + 2) + 1) := fits_mono hFitC0 (by omega)
            have hcur1F : Fits w (cur + 1) := fits_mono hFitH (by omega)
            dsimp only [nslB2, SafeAll, Safe, exec]
            refine ⟨hS2, ?_, trivial, ?_, trivial, ?_, trivial, trivial⟩
            · simp +decide [set_regs, RAMBinOp.eval, hCd, hs1F]
            · simp +decide [set_regs, RAMBinOp.eval, hCd, h1d, hs2F]
            · simp +decide [set_regs, RAMBinOp.eval, hCd, h1d, s1, hm1d, hcur1F])
          (fun _ d ⟨h1d, hCd, hm1d⟩ => by
            simp +decide [nslB2, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
              RAMBinOp.eval, hCd, h1d, s1, hm1d]; exact ⟨by omega, by omega, by omega⟩)) (by rfl)
      have hAllB := DetBG.len_eq (detBG_seq hStep123 hB2BG
        (fun d _ hd ⟨⟨_, hqT⟩, hqA⟩ => by
          subst hd; rw [hc1] at hqT hqA ⊢
          have hComb := wrPostS_trans h13 (Nat.zero_le stkA) le_rfl hqT hqA
          exact ⟨(hComb.2.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (lenR_ne h13 (by decide)).symm).trans ((hc1Keep rONE (by decide) (by decide) (by decide)).trans c1Val),
            (hComb.2.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (lenR_ne h13 (by decide)).symm).trans ((hc1Keep rC (by decide) (by decide) (by decide)).trans rCc),
            by rw [hComb.2.2.1 s1 (by rw [hc1Keep rC (by decide) (by decide) (by decide), rCc]; omega),
                hc1M, Function.update_of_ne (by omega : s1 ≠ s2), Function.update_self]⟩)
        (fun _ _ _ _ => le_rfl) (fun _ _ _ _ _ => le_rfl)) (by omega : 19 + A.len + 7 = A.len + 26)
      refine ⟨_, hAllB.mono (fun _ h => h) (fun d _ hd ⟨⟨⟨_, hqT⟩, hqA⟩, _⟩ _ => ?_)
        (fun _ _ _ _ => le_rfl) (by rw [hTB_eq]; omega)⟩
      cases hd.symm; rw [hc1] at hqT hqA ⊢
      have hComb : WrPostS w lenR stkA (acc ++ prefJ) (true :: A.bits elem) c1 (gA (gTrue c1)) :=
        wrPostS_trans h13 (Nat.zero_le stkA) le_rfl hqT hqA
      obtain ⟨c2, hc2⟩ : ∃ c2, gA (gTrue c1) = c2 := ⟨_, rfl⟩; rw [hc2] at hComb
      obtain ⟨c3, hc3⟩ : ∃ c3, execs (nslB2 stkA) c2 = c3 := ⟨_, rfl⟩; rw [hc2, hc3]
      have hc2C : c2.data.regs rC = c0.data.regs rC :=
        (hComb.2.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (lenR_ne h13 (by decide)).symm).trans ((hc1Keep rC (by decide) (by decide) (by decide)).trans rCc)
      have hc21 : c2.data.regs rONE = 1 :=
        (hComb.2.2.2 rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (lenR_ne h13 (by decide)).symm).trans ((hc1Keep rONE (by decide) (by decide) (by decide)).trans c1Val)
      have hm2s1 : c2.data.mem s1 = cur := by
        rw [hComb.2.2.1 s1 (by rw [hc1Keep rC (by decide) (by decide) (by decide), rCc]; omega),
          hc1M, Function.update_of_ne (by omega : s1 ≠ s2), Function.update_self]
      have hm2s2 : c2.data.mem s2 = k := by
        rw [hComb.2.2.1 s2 (by rw [hc1Keep rC (by decide) (by decide) (by decide), rCc]; omega),
          hc1M, Function.update_self]
      have hm2cur1 : c2.data.mem (cur + 1) = c0.data.mem (cur + 1) := by
        rw [hComb.2.2.1 (cur + 1) (by rw [hc1Keep rC (by decide) (by decide) (by decide), rCc]; omega),
          hc1M, Function.update_of_ne (by omega), Function.update_of_ne (by omega), mHc (cur + 1) (by omega)]
      have hc3M : c3.data.mem = c2.data.mem := by rw [← hc3]; simp +decide [nslB2, exec, set_regs]
      have hc3N : c3.data.regs rN = k := by
        rw [← hc3]; simp +decide [nslB2, exec, set_regs, RAMBinOp.eval, hc2C, hc21, s2, hm2s2]
      have hc3T : c3.data.regs rT = c0.data.mem (cur + 1) := by
        rw [← hc3]; simp +decide [nslB2, exec, set_regs, RAMBinOp.eval, hc2C, hc21, s1, hm2s1, hm2cur1]
      have hc3Keep : ∀ i, i ≠ rD → i ≠ rT → i ≠ rN → c3.data.regs i = c2.data.regs i := by
        intro i a b d; rw [← hc3]; simp +decide [nslB2, exec, set_regs, a, b, d]
      have hWr2 : WrPre w lenR ((acc ++ prefJ) ++ (true :: A.bits elem))
          (((l.drop (j + 1)).map fun a => true :: A.bits a).flatten ++ [false]).length c2 :=
        wrPre_after_postS h13
          (by rw [hremJ_eq] at hWrC1; exact wrPre_mono hWrC1 (by simp [List.length_append]; omega)) hComb
      refine ⟨by omega, hc3N, by rw [hj1, cellPtr_succ, hcur, hc3T], ?_,
        (hc3Keep rC (by decide) (by decide) (by decide)).trans hc2C,
        by rw [hc3M, hComb.2.2.1 s0 (by rw [hc1Keep rC (by decide) (by decide) (by decide), rCc]; omega),
            hc1M, Function.update_of_ne (by omega), Function.update_of_ne (by omega), ms0c],
        fun b hb' => by rw [hc3M, hComb.2.2.1 b (by rw [hc1Keep rC (by decide) (by decide) (by decide), rCc]; omega),
            hc1M, Function.update_of_ne (by omega), Function.update_of_ne (by omega), mHc b hb'],
        fun b hb' => by rw [hc3M, hComb.2.2.1 b (by rw [hc1Keep rC (by decide) (by decide) (by decide), rCc]; omega),
            hc1M, Function.update_of_ne (by omega), Function.update_of_ne (by omega), mLowc b hb'],
        fun i i1 i2 i3 i4 i5 i6 i7 i8 => by
          rw [hc3Keep i i4 i2 i5, hComb.2.2.2 i i1 i2 i3 i4 i5 i6 i8, hc1Keep i i4 i5 i7,
            regc i i1 i2 i3 i4 i5 i6 i7 i8]⟩
      simp only [hj1, hprefJ1, ← List.append_assoc] at hWr2 ⊢
      exact ⟨hWr2.wpos, (hc3Keep rONE (by decide) (by decide) (by decide)).trans hWr2.one,
        (hc3Keep rZ (by decide) (by decide) (by decide)).trans hWr2.zero,
        (hc3Keep rWR (by decide) (by decide) (by decide)).trans hWr2.wr,
        by rw [hc3M, hc3Keep rC (by decide) (by decide) (by decide)]; exact hWr2.words,
        (hc3Keep lenR hneLD hneLT hneLN).trans hWr2.len,
        by rw [hc3Keep rC (by decide) (by decide) (by decide)]; exact hWr2.fit⟩
    obtain ⟨gLoop, hLoopBG⟩ := detBG_loopK (spec := spec) (tMode := tMode) (w := w) (M := M) (p := p)
      (nslTB A.time l) (.eq rN rZ) (nslInv A l acc H R c0) (fun c => c.data.regs rN) B₀ hbrL hjL
      (fun k c pc' h => ⟨h.1, h.2.1, h.2.2.1, wrPre_goto pc' h.2.2.2.1, h.2.2.2.2⟩)
      (fun c _ h => by simp [condHolds, h.2.1, h.2.2.2.1.zero])
      (fun k c _ h => by simp [condHolds, h.2.1, h.2.2.2.1.zero])
      (fun k c h => h.2.1) hBodyK l.length
    let PrePost : RAMCfg numRegs → Prop := nslInv A l acc H R c0 0
    have hPostRBG : DetBG (spec := spec) tMode w M p oP 3 PrePost (execs (nslPostR stkA))
        (fun _ _ => True) 3 (fun _ => B₀) :=
      DetBG.len_eq (detBG_straight (spec := spec) (tMode := tMode) (w := w) (M := M) (p := p) (nslPostR stkA)
        oP hbPostR (Pre := PrePost) (B := fun _ => B₀)
        (fun d hd => by
          have hS3 : Fits w (stkA + 3) := fits_mono hFitC0 (by omega)
          have hs0F : Fits w (c0.data.regs rC - (stkA + 3)) := fits_mono hFitC0 (by omega)
          dsimp only [nslPostR, SafeAll, Safe, exec]
          refine ⟨hS3, ?_, trivial, trivial⟩; simp +decide [set_regs, RAMBinOp.eval, hd.2.2.2.2.1, hs0F])
        (fun _ d hd => by
          simp +decide [nslPostR, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
            RAMBinOp.eval, hd.2.2.2.2.1]; omega)) (by rfl)
    obtain ⟨_, hFalse0⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) lenR false
      (acc ++ (l.map fun a => true :: A.bits a).flatten) (oP + 3) h13 hbPostF
    have hFalseBG := DetBG.len_eq (DetBG.ofDetBT tMode (DetBT.of_detB_blockTouched hFalse0
      (wrConst_blockTouched lenR h13 false (acc ++ (l.map fun a => true :: A.bits a).flatten)
        (oP + 3) hbPostF))) (wrConst_length _ _ _)
    rw [show oP + 3 = o1 + (6 + (A.len + 26 + 2)) + 3 by dsimp only [oP, oL]; omega] at hFalseBG
    rw [show oP = o1 + (6 + (A.len + 26 + 2)) by dsimp only [oP, oL]; omega] at hPostRBG
    have hPreLoop := detBG_seq hPreBG hLoopBG (fun _ _ _ h => h) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ _ => le_rfl)
    have hPreLoopR := detBG_seq hPreLoop hPostRBG (fun _ _ _ ⟨_, h⟩ => h) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ _ => le_rfl)
    have hFull := DetBG.len_eq (detBG_seq hPreLoopR hFalseBG
      (fun c _ hc ⟨⟨_, hinv0⟩, _⟩ => by
        subst hc; obtain ⟨_, _, _, wr0, _, _, _, _, _⟩ := hinv0
        simp only [Nat.sub_zero, List.take_length, List.drop_length, List.map_nil,
          List.flatten_nil, List.nil_append, List.length_singleton] at wr0
        exact ⟨wr0.wpos, by simp [nslPostR, exec, wr0.one], by simp [nslPostR, exec, wr0.zero],
          by simp [nslPostR, exec, wr0.wr], by simpa [nslPostR, exec] using wr0.words,
          by simp [nslPostR, exec, hneLD, hneLR, wr0.len], by simpa [nslPostR, exec] using wr0.fit⟩)
      (fun _ _ _ _ => le_rfl)
      (fun _ c _ hc ⟨⟨_, hinv0⟩, _⟩ => by
        cases hc.symm
        have hrC0 : (execs (nslPostR stkA) (gLoop (execs (nslPre stkA) c0))).data.regs rC = c0.data.regs rC := by
          simpa [nslPostR, exec] using hinv0.2.2.2.2.1
        rw [hrC0]; refine Nat.add_le_add_left (wordsFor_mono ?_) _
        rw [hBitsEq]; simp only [List.length_append, List.length_singleton]; omega))
      (by omega : (6 + (A.len + 26 + 2)) + 3 + 12 = 6 + ((A.len + 26 + 2) + (3 + 12)))
    refine ⟨_, hFull.mono (fun _ h => h) (fun c _ hc ⟨⟨⟨_, hinv0⟩, _⟩, hqF⟩ => ?_)
      (fun _ _ _ _ => le_rfl) (by rw [loopT_nslTB]; omega)⟩
    cases hc.symm; intro _
    obtain ⟨_, _, _, _, rC0, ms0, _, mLow0, reg0⟩ := hinv0
    obtain ⟨hlF, hWF, hlowF, hrF⟩ := wrPostS_of_wrPost (stk := stkA + 3) hqF
    let dL := gLoop (execs (nslPre stkA) c0)
    change dL.data.regs rC = c0.data.regs rC at rC0
    change dL.data.mem (c0.data.regs rC - (stkA + 3)) = R at ms0
    have hdLR : (execs (nslPostR stkA) dL).data.regs rR = R := by
      simp +decide [nslPostR, exec, set_regs, RAMBinOp.eval, rC0, ms0]
    have hdLC : (execs (nslPostR stkA) dL).data.regs rC = c0.data.regs rC := by
      simpa [nslPostR, exec] using rC0
    refine ⟨by rw [hlF, List.append_assoc, ← hBitsEq],
      by rw [hdLC] at hWF; simpa [List.append_assoc, ← hBitsEq] using hWF,
      fun b hb' => by rw [hlowF b (by rw [hdLC]; exact hb')]; simpa [nslPostR, exec] using mLow0 b hb',
      fun i i1 i2 i3 i4 i5 i6 i7 => ?_⟩
    rw [hrF i i1 i2 i3 i4 i5 i6 i7]
    by_cases hiR : i = rR
    · subst hiR; rw [hdLR, hc0.root]
    · have h1 : (execs (nslPostR stkA) dL).data.regs i = dL.data.regs i := by simp [nslPostR, exec, i4, hiR]
      rw [h1, reg0 i i1 i2 i3 i4 i5 i6 hiR i7]
  obtain ⟨gRest, hRest⟩ := hAfterNav
  exact ⟨_, (detBG_after_navSerS h13 hnav hRest).mono
    (t' := (navCode π).length + 26 + (l.map fun a => A.time a + 32).sum)
    (fun _ h => h) (fun _ _ _ hq => hq) (fun _ _ _ _ => le_rfl) (by omega)⟩

/-- **`List t` combinator for `NSerS`** (`stk = stkA + 3`, element serializer `A` at root `[]`):
emits `encList A.bits l` (`true :: A.bits a` per element followed by `false`). -/
@[expose] def nsersList {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stkA : ℕ} {t : Ty S} (h13 : 13 ≤ lenR.val)
    (A : NSerS w enc lenR stkA t []) (π : List Bool) :
    NSerS w enc lenR (stkA + 3) (.list t) π where
  code o :=
    let o1 := o + (navCode π).length
    let oL := o1 + 6
    let oP := oL + (A.len + 26 + 2)
    navCode π ++ (nslPre stkA ++ (loopC (.eq rN rZ) oL (nslBody A) ++
      (nslPostR stkA ++ wrConst lenR false (oP + 3))))
  len := (navCode π).length + (6 + ((A.len + 26 + 2) + (3 + 12)))
  code_length _ := by
    simp [nslPre, loopC, nslBody_length, nslPostR, wrConst_length]; omega
  qfree _ := by
    unfold loopC nslBody
    exact (qfree_navCode π).append ((qfree_lit rfl).append
      ((QFree.cons rfl (((qfree_lit rfl).append ((qfree_wrConst lenR true _).append
        ((A.qfree _).append (qfree_lit rfl)))).append (qfree_lit rfl))).append
        ((qfree_lit rfl).append (qfree_wrConst lenR false _))))
  bits l := encList A.bits l
  time l := (navCode π).length + 26 + (l.map fun a => A.time a + 32).sum
  bits_le_time l := by
    rw [← flatten_true_append_false A.bits l, List.length_append, List.length_singleton]
    have hsum : (l.map fun a => true :: A.bits a).flatten.length ≤
        (l.map fun a => A.time a + 32).sum := by
      induction l with
      | nil => simp
      | cons a l ih =>
          have ha := A.bits_le_time a
          simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
            List.sum_cons]
          omega
    omega
  ok {ι spec _ _} M p o hb H R l acc hc :=
    nsersList_okG h13 false (fun h => Bool.noConfusion h) π (spec := spec) M p o hb H R l acc hc

theorem nsersList_t {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {lenR : Fin numRegs} {stkA : ℕ} {t : Ty S₀} (h13 : 13 ≤ lenR.val)
    {A : NSerS w enc lenR stkA t []} (hA : NSerST A) (π : List Bool) :
    NSerST (nsersList h13 A π) :=
  fun M p o hb H R l acc hc =>
    (nsersList_okG h13 true (fun _ => hA) π M p o hb H R l acc hc).choose_spec.toBlockTouched

/-! ### Generic `noTblSer` for arbitrary table-free `Ty S` -/

/-- Scratch-stack word budget of `noTblSer` on `t` (`0` on `tyFlat` types, `+ 3` per nested `.list`). -/
@[expose] def noTblStk {S : Sig} : Ty S → ℕ
  | .base _ | .unit | .bool | .nat | .tbl _ => 0
  | .opt t => noTblStk t
  | .prod t u | .sum t u => max (noTblStk t) (noTblStk u)
  | .list t => noTblStk t + 3

/-- Static instruction count of `noTblSer` on `t` at path `π` (independent of `w`). -/
@[expose] def noTblLen {S : Sig} : Ty S → List Bool → ℕ
  | .unit, _ => 0
  | .bool, π => (navCode π).length + 12
  | .nat, π => (navCode π).length + 52
  | .base _, π => (navCode π).length + 28
  | .opt t, π => (navCode π).length + ((12 + noTblLen t (π ++ [false])) + 2 + 12)
  | .prod t u, π => noTblLen t (π ++ [false]) + noTblLen u (π ++ [true])
  | .sum t u, π =>
      (navCode π).length + (1 + ((12 + noTblLen u (π ++ [true])) + 2 +
        (12 + noTblLen t (π ++ [true]))))
  | .list t, π => (navCode π).length + (6 + ((noTblLen t [] + 26 + 2) + (3 + 12)))
  | .tbl _, _ => 0

/-- Structural stack-buffered native bit-stream serializer for any `t.NoTbl`. -/
@[expose] def noTblSer {S : Sig} [SigCodec S] {w : ℕ} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) : (t : Ty S) → t.NoTbl → (π : List Bool) →
      NSerS w sEnc lenR (noTblStk t) t π
  | .base b, _, π => NSerS.ofNSerI (nserBase h13 b π)
  | .unit, _, π => NSerS.ofNSerI (nserUnit π)
  | .bool, _, π => NSerS.ofNSerI (nserBool h13 π)
  | .nat, _, π => NSerS.ofNSerI (nserNat h13 π)
  | .opt t, h, π => nsersOpt h13 (noTblSer h13 t h (π ++ [false]))
  | .prod t u, h, π =>
      nsersProd h13 (noTblSer h13 t h.1 (π ++ [false])) (noTblSer h13 u h.2 (π ++ [true]))
  | .sum t u, h, π =>
      nsersSum h13 (noTblSer h13 t h.1 (π ++ [true])) (noTblSer h13 u h.2 (π ++ [true]))
  | .list t, h, π => nsersList h13 (noTblSer h13 t h []) π
  | .tbl _, h, _ => h.elim

theorem noTblSer_len {S : Sig} [SigCodec S] {w : ℕ} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : t.NoTbl) (π : List Bool),
      (noTblSer (w := w) h13 t h π).len = noTblLen t π
  | .base _, _, _ | .unit, _, _ | .bool, _, _ | .nat, _, _ => rfl
  | .opt t, h, π => by simp [noTblSer, nsersOpt, noTblLen, noTblSer_len (w := w) h13 t h]
  | .prod t u, h, π => by
      simp [noTblSer, nsersProd, noTblLen, noTblSer_len (w := w) h13 t h.1,
        noTblSer_len (w := w) h13 u h.2]
  | .sum t u, h, π => by
      simp [noTblSer, nsersSum, noTblLen, noTblSer_len (w := w) h13 t h.1,
        noTblSer_len (w := w) h13 u h.2]
  | .list t, h, π => by simp [noTblSer, nsersList, noTblLen, noTblSer_len (w := w) h13 t h]
  | .tbl _, h, _ => h.elim

/-- **`noTblSer` emits the exact `Ty.bitCodec` bit string for every `t.NoTbl`.** -/
theorem noTblSer_bits {S : Sig} [SigCodec S] {w : ℕ} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : t.NoTbl) (π : List Bool) (v : t.denote),
      (noTblSer (w := w) h13 t h π).bits v = (t.bitCodec h).encode v
  | .base _, _, _, _ | .unit, _, _, _ | .bool, _, _, _ | .nat, _, _, _ => rfl
  | .opt _, _, _, none => rfl
  | .opt t, h, π, some a => by
      simp only [noTblSer, nsersOpt]
      rw [noTblSer_bits (w := w) h13 t h (π ++ [false]) a]; rfl
  | .prod t u, h, π, v => by
      simp only [noTblSer, nsersProd]
      rw [noTblSer_bits (w := w) h13 t h.1 (π ++ [false]) v.1,
        noTblSer_bits (w := w) h13 u h.2 (π ++ [true]) v.2]
      rfl
  | .sum t _, h, π, .inl a => by
      simp only [noTblSer, nsersSum]
      rw [noTblSer_bits (w := w) h13 t h.1 (π ++ [true]) a]; rfl
  | .sum _ u, h, π, .inr b => by
      simp only [noTblSer, nsersSum]
      rw [noTblSer_bits (w := w) h13 u h.2 (π ++ [true]) b]; rfl
  | .list t, h, π, l => by
      simp only [noTblSer, nsersList]
      induction l with
      | nil => rfl
      | cons a l ih =>
          rw [encList_cons, noTblSer_bits (w := w) h13 t h [] a, ih]; rfl
  | .tbl _, h, _, _ => h.elim

/-- Static additive step overhead of `noTblSer.time` at path `π`. -/
@[expose] def noTblConst {S : Sig} : Ty S → List Bool → ℕ
  | .unit, _ => 0
  | .bool, π => (navCode π).length + 12
  | .nat, π => (navCode π).length + 41
  | .base _, π => (navCode π).length + 17
  | .opt t, π => (navCode π).length + 18 + noTblConst t (π ++ [false])
  | .prod t u, π => noTblConst t (π ++ [false]) + noTblConst u (π ++ [true])
  | .sum t u, π =>
      (navCode π).length + 19 +
        max (noTblConst t (π ++ [true])) (noTblConst u (π ++ [true]))
  | .list _, π => (navCode π).length + 26
  | .tbl _, _ => 0

/-- Bit-linear slope of `noTblSer.time`, defined directly over `noTblConst`. -/
@[expose] def noTblBitSlope {S : Sig} : Ty S → ℕ
  | .unit | .bool | .nat | .base _ | .tbl _ => 48
  | .opt t => noTblBitSlope t
  | .prod t u | .sum t u => max (noTblBitSlope t) (noTblBitSlope u)
  | .list t => max (noTblBitSlope t) (noTblConst t [] + 32)

private def minSerBits {S : Sig} : Ty S → ℕ
  | .unit | .nat | .base _ | .tbl _ => 0
  | .bool | .opt _ | .sum _ _ | .list _ => 1
  | .prod t u => minSerBits t + minSerBits u

private theorem minSerBits_le_noTblSer_bits {S : Sig} [SigCodec S] {w : ℕ} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : t.NoTbl) (π : List Bool) (v : t.denote),
      minSerBits t ≤ ((noTblSer (w := w) h13 t h π).bits v).length
  | .unit, _, _, _ | .nat, _, _, _ | .base _, _, _, _ => Nat.zero_le _
  | .bool, _, _, _ => by simp [noTblSer, NSerS.ofNSerI, nserBool, minSerBits]
  | .opt _, _, _, none => by simp [noTblSer, nsersOpt, minSerBits]
  | .opt _, _, _, some _ => by simp [noTblSer, nsersOpt, minSerBits]
  | .prod t u, h, π, v => by
      have h1 := minSerBits_le_noTblSer_bits (w := w) h13 t h.1 (π ++ [false]) v.1
      have h2 := minSerBits_le_noTblSer_bits (w := w) h13 u h.2 (π ++ [true]) v.2
      simp only [noTblSer, nsersProd, minSerBits, List.length_append]; omega
  | .sum _ _, _, _, .inl _ => by simp [noTblSer, nsersSum, minSerBits]
  | .sum _ _, _, _, .inr _ => by simp [noTblSer, nsersSum, minSerBits]
  | .list _, _, _, [] => by simp [noTblSer, nsersList, encList, minSerBits]
  | .list _, _, _, _ :: _ => by simp [noTblSer, nsersList, encList_cons, minSerBits]
  | .tbl _, h, _, _ => h.elim

private def noTblTightSlope {S : Sig} : Ty S → ℕ
  | .unit | .bool | .nat | .base _ | .tbl _ => 48
  | .opt t => noTblTightSlope t
  | .prod t u | .sum t u => max (noTblTightSlope t) (noTblTightSlope u)
  | .list t =>
      let S0 := noTblTightSlope t
      let C0 := noTblConst t [] + 32
      let m := minSerBits t
      max S0 ((S0 * m + C0 + m) / (m + 1))

private theorem noTblTightSlope_le_noTblBitSlope {S : Sig} :
    ∀ t : Ty S, noTblTightSlope t ≤ noTblBitSlope t
  | .unit | .bool | .nat | .base _ | .tbl _ => le_rfl
  | .opt t => noTblTightSlope_le_noTblBitSlope t
  | .prod t u | .sum t u =>
      max_le_max (noTblTightSlope_le_noTblBitSlope t) (noTblTightSlope_le_noTblBitSlope u)
  | .list t => by
      dsimp only [noTblTightSlope, noTblBitSlope]
      set S0 := noTblTightSlope t
      set C0 := noTblConst t [] + 32
      set m := minSerBits t
      set M := max (noTblBitSlope t) C0
      have hS : S0 ≤ M := le_trans (noTblTightSlope_le_noTblBitSlope t) (Nat.le_max_left _ _)
      have hC : C0 ≤ M := Nat.le_max_right _ _
      refine max_le hS ?_
      have hmul : S0 * m ≤ M * m := Nat.mul_le_mul_right m hS
      have hlt : S0 * m + C0 + m < (M + 1) * (m + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (m + 1)]; exact hlt))

private theorem noTblSer_time_le_tight {S : Sig} [SigCodec S] {w : ℕ} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : t.NoTbl) (π : List Bool) (v : t.denote),
      (noTblSer (w := w) h13 t h π).time v ≤
        noTblTightSlope t * ((noTblSer (w := w) h13 t h π).bits v).length + noTblConst t π
  | .unit, _, _, _ => by simp [noTblSer, NSerS.ofNSerI, nserUnit, noTblConst]
  | .bool, _, π, _ => by simp [noTblSer, NSerS.ofNSerI, nserBool, noTblTightSlope, noTblConst]
  | .nat, _, π, v => by simp [noTblSer, NSerS.ofNSerI, nserNat, noTblTightSlope, noTblConst]; omega
  | .base _, _, π, v => by
      simp [noTblSer, NSerS.ofNSerI, nserBase, noTblTightSlope, noTblConst]; omega
  | .opt _, _, π, none => by simp [noTblSer, nsersOpt, noTblConst]; omega
  | .opt t, h, π, some a => by
      have ih := noTblSer_time_le_tight (w := w) h13 t h (π ++ [false]) a
      simp only [noTblSer, nsersOpt, noTblTightSlope, noTblConst, List.length_cons]
      rw [Nat.mul_add, Nat.mul_one]; omega
  | .prod t u, h, π, v => by
      have ih1 := noTblSer_time_le_tight (w := w) h13 t h.1 (π ++ [false]) v.1
      have ih2 := noTblSer_time_le_tight (w := w) h13 u h.2 (π ++ [true]) v.2
      simp only [noTblSer, nsersProd, noTblTightSlope, noTblConst, List.length_append]
      have h1 := Nat.mul_le_mul_right ((noTblSer (w := w) h13 t h.1 (π ++ [false])).bits v.1).length
        (Nat.le_max_left (noTblTightSlope t) (noTblTightSlope u))
      have h2 := Nat.mul_le_mul_right ((noTblSer (w := w) h13 u h.2 (π ++ [true])).bits v.2).length
        (Nat.le_max_right (noTblTightSlope t) (noTblTightSlope u))
      rw [Nat.left_distrib]; omega
  | .sum t u, h, π, .inl a => by
      have ih := noTblSer_time_le_tight (w := w) h13 t h.1 (π ++ [true]) a
      have hm := Nat.mul_le_mul_right ((noTblSer (w := w) h13 t h.1 (π ++ [true])).bits a).length
        (Nat.le_max_left (noTblTightSlope t) (noTblTightSlope u))
      have hc := Nat.le_max_left (noTblConst t (π ++ [true])) (noTblConst u (π ++ [true]))
      simp only [noTblSer, nsersSum, noTblTightSlope, noTblConst, List.length_cons]
      rw [Nat.mul_add]; omega
  | .sum t u, h, π, .inr b => by
      have ih := noTblSer_time_le_tight (w := w) h13 u h.2 (π ++ [true]) b
      have hm := Nat.mul_le_mul_right ((noTblSer (w := w) h13 u h.2 (π ++ [true])).bits b).length
        (Nat.le_max_right (noTblTightSlope t) (noTblTightSlope u))
      have hc := Nat.le_max_right (noTblConst t (π ++ [true])) (noTblConst u (π ++ [true]))
      simp only [noTblSer, nsersSum, noTblTightSlope, noTblConst, List.length_cons]
      rw [Nat.mul_add]; omega
  | .list t, h, π, l => by
      set S0 := noTblTightSlope t
      set C0 := noTblConst t [] + 32
      set m := minSerBits t
      set M := max S0 ((S0 * m + C0 + m) / (m + 1))
      have hM1 : S0 ≤ M := Nat.le_max_left _ _
      have hM2 : (S0 * m + C0 + m) / (m + 1) ≤ M := Nat.le_max_right _ _
      have hbase : S0 * m + C0 ≤ M * (m + 1) := by
        have hdiv : ((S0 * m + C0 + m) / (m + 1)) * (m + 1) + (S0 * m + C0 + m) % (m + 1) =
            S0 * m + C0 + m := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod (S0 * m + C0 + m) (m + 1)
        have hlt := Nat.mod_lt (S0 * m + C0 + m) (Nat.succ_pos m)
        have hstep : S0 * m + C0 ≤ ((S0 * m + C0 + m) / (m + 1)) * (m + 1) := by
          generalize (S0 * m + C0 + m) / (m + 1) = q at hdiv ⊢
          generalize (S0 * m + C0 + m) % (m + 1) = r at hdiv hlt
          generalize S0 * m + C0 = X at hdiv ⊢
          omega
        exact le_trans hstep (Nat.mul_le_mul_right (m + 1) hM2)
      have hList : (l.map fun a => (noTblSer (w := w) h13 t h []).time a + 32).sum ≤
          M * (encList (noTblSer (w := w) h13 t h []).bits l).length := by
        induction l with
        | nil => simp
        | cons a l ihl =>
            have iha := noTblSer_time_le_tight (w := w) h13 t h [] a
            have hb := minSerBits_le_noTblSer_bits (w := w) h13 t h [] a
            set b := ((noTblSer (w := w) h13 t h []).bits a).length
            have haM : S0 * b + C0 ≤ M * (b + 1) := by
              have hstep := Nat.mul_le_mul_right (b - m) hM1
              have hb_eq : b = m + (b - m) := (Nat.add_sub_of_le hb).symm
              calc S0 * b + C0 = S0 * (m + (b - m)) + C0 := by rw [← hb_eq]
                _ = (S0 * m + C0) + S0 * (b - m) := by rw [Nat.left_distrib]; omega
                _ ≤ M * (m + 1) + M * (b - m) := Nat.add_le_add hbase hstep
                _ = M * (b + 1) := by
                    rw [← Nat.left_distrib, show m + 1 + (b - m) = b + 1 by omega]
            rw [List.map_cons, List.sum_cons, encList_cons, List.length_cons, List.length_append,
              show b + (encList (noTblSer (w := w) h13 t h []).bits l).length + 1 =
                (b + 1) + (encList (noTblSer (w := w) h13 t h []).bits l).length by omega,
              Nat.left_distrib]
            have h1 : (noTblSer (w := w) h13 t h []).time a + 32 ≤ S0 * b + C0 := by
              dsimp only [S0, C0, b] at iha ⊢; omega
            exact Nat.add_le_add (le_trans h1 haM) ihl
      change (navCode π).length + 26 +
          (l.map fun a => (noTblSer (w := w) h13 t h []).time a + 32).sum ≤
        M * (encList (noTblSer (w := w) h13 t h []).bits l).length + noTblConst (.list t) π
      simp only [noTblConst]; omega
  | .tbl _, h, _, _ => h.elim

/-- **`noTblSer` runs in time purely linear in `(bits v).length` for every `t.NoTbl`!** -/
theorem noTblSer_time_le {S : Sig} [SigCodec S] {w : ℕ} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (t : Ty S) (h : t.NoTbl) (π : List Bool) (v : t.denote) :
    (noTblSer (w := w) h13 t h π).time v ≤
      noTblBitSlope t * ((noTblSer (w := w) h13 t h π).bits v).length + noTblConst t π :=
  le_trans (noTblSer_time_le_tight h13 t h π v)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (noTblTightSlope_le_noTblBitSlope t)) _)

/-- `SmallP N` for `noTblSer` whenever `noTblStk t ≤ N` and `o + noTblLen t π ≤ N`. -/
theorem sp_noTblSer {S : Sig} [SigCodec S] {w N : ℕ} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : t.NoTbl) (π : List Bool) (o : ℕ),
      noTblStk t ≤ N → o + noTblLen t π ≤ N →
      SmallP N ((noTblSer (w := w) h13 t h π).code o)
  | .unit, _, _, _, _, _ => trivial
  | .bool, _, π, o, _, ho => by
      simp only [noTblLen] at ho
      simp only [noTblSer, NSerS.ofNSerI, nserBool, smallP_append]
      exact ⟨sp_navCode N π, trivial, sp_putBit rC lenR false (by simpa using by omega)⟩
  | .nat, _, π, o, _, ho => by
      simp only [noTblLen] at ho
      simp only [noTblSer, NSerS.ofNSerI, nserNat, smallP_append]
      exact ⟨sp_navCode N π, trivial, sp_wrNat lenR (by omega)⟩
  | .base _, _, π, o, _, ho => by
      simp only [noTblLen] at ho
      simp only [noTblSer, NSerS.ofNSerI, nserBase, smallP_append]
      exact ⟨sp_navCode N π, trivial, sp_wrBlob lenR (by omega)⟩
  | .opt t, h, π, o, hstk, ho => by
      simp only [noTblStk, noTblLen] at hstk ho
      simp only [noTblSer, nsersOpt, smallP_append]
      refine ⟨sp_navCode N π, sp_iteC (lE := 12 + noTblLen t (π ++ [false])) (lT := 12)
        (by rw [List.length_append, wrConst_length,
          (noTblSer (w := w) h13 t h (π ++ [false])).code_length,
          noTblSer_len (w := w) h13 t h (π ++ [false])])
        (wrConst_length _ _ _) (by omega) ?_ (sp_wrConst lenR false (by omega))⟩
      rw [smallP_append]
      exact ⟨sp_wrConst lenR true (by omega),
        sp_noTblSer h13 t h (π ++ [false]) _ hstk (by omega)⟩
  | .prod t u, h, π, o, hstk, ho => by
      simp only [noTblStk, noTblLen] at hstk ho
      simp only [noTblSer, nsersProd, smallP_append, noTblSer_len (w := w) h13]
      exact ⟨sp_noTblSer h13 t h.1 (π ++ [false]) o (by omega) (by omega),
        sp_noTblSer h13 u h.2 (π ++ [true]) _ (by omega) (by omega)⟩
  | .sum t u, h, π, o, hstk, ho => by
      simp only [noTblStk, noTblLen] at hstk ho
      simp only [noTblSer, nsersSum, smallP_append]
      refine ⟨sp_navCode N π, trivial,
        sp_iteC (lE := 12 + noTblLen u (π ++ [true])) (lT := 12 + noTblLen t (π ++ [true]))
          (by rw [List.length_append, wrConst_length,
            (noTblSer (w := w) h13 u h.2 (π ++ [true])).code_length,
            noTblSer_len (w := w) h13 u h.2 (π ++ [true])])
          (by rw [List.length_append, wrConst_length,
            (noTblSer (w := w) h13 t h.1 (π ++ [true])).code_length,
            noTblSer_len (w := w) h13 t h.1 (π ++ [true])])
          (by omega) ?_ ?_⟩
      · rw [smallP_append]
        exact ⟨sp_wrConst lenR true (by omega),
          sp_noTblSer h13 u h.2 (π ++ [true]) _ (by omega) (by omega)⟩
      · rw [smallP_append]
        exact ⟨sp_wrConst lenR false (by omega),
          sp_noTblSer h13 t h.1 (π ++ [true]) _ (by omega) (by omega)⟩
  | .list t, h, π, o, hstk, ho => by
      change t.NoTbl at h
      simp only [noTblStk, noTblLen] at hstk ho
      simp only [noTblSer, nsersList, smallP_append, noTblSer_len (w := w) h13]
      refine ⟨sp_navCode N π, ?_, ?_, ?_, sp_wrConst lenR false (by omega)⟩
      · simp [nslPre, SmallP, SmallF, hstk]
      · refine sp_loopC (lB := noTblLen t [] + 26)
          (by rw [nslBody_length, noTblSer_len (w := w) h13]) (by omega) ?_
        unfold nslBody
        simp only [smallP_append]
        refine ⟨by simp [nslB1, SmallP, SmallF]; omega, sp_wrConst lenR true (by omega),
          sp_noTblSer h13 t h [] _ (by omega) (by omega),
          by simp [nslB2, SmallP, SmallF]; omega⟩
      · simp [nslPostR, SmallP, SmallF, hstk]
  | .tbl _, h, _, _, _, _ => h.elim

/-! ### `nwSerCodeS` wrapper and `queryPrimOKN_stk` -/

/-- Wrapped serializer block around a root stack-buffered serializer `S0 : NSerS w enc lenR stk t []`. -/
@[expose] def nwSerCodeS {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {t : Ty S} (S0 : NSerS w enc lenR stk t []) (src : Fin numRegs)
    (o : ℕ) : List (RAMInstr numRegs) :=
  nwSerPre w src lenR ++ (S0.code (o + 5) ++ nwSerPost lenR)

theorem nwSerCodeS_length {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {t : Ty S} (S0 : NSerS w enc lenR stk t []) (src : Fin numRegs)
    (o : ℕ) : (nwSerCodeS S0 src o).length = 5 + S0.len + 5 := by
  simp [nwSerCodeS, nwSerPre, nwSerPost, S0.code_length]; omega

theorem qfree_nwSerCodeS {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {t : Ty S} (S0 : NSerS w enc lenR stk t []) (src : Fin numRegs)
    (o : ℕ) : QFree (nwSerCodeS S0 src o) :=
  (qfree_lit rfl).append ((S0.qfree (o + 5)).append (qfree_lit rfl))

theorem sp_nwSerCodeS {S : Sig} {w N : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {stk : ℕ} {t : Ty S} (S0 : NSerS w enc lenR stk t []) (src : Fin numRegs)
    (o : ℕ) (h1 : 1 ≤ N) (hw : w ≤ N) (hS : SmallP N (S0.code (o + 5))) :
    SmallP N (nwSerCodeS S0 src o) := by
  unfold nwSerCodeS
  simp only [smallP_append]
  refine ⟨?_, hS, by simp [nwSerPost, SmallP, SmallF]⟩
  simp only [nwSerPre, SmallP, SmallF, true_and, and_true]; omega

/-- Entry precondition for `nwSerCodeS`: `src` represents `v : t` in `[hb, H)` and `[H, regC)` has
at least `stk` scratch words. -/
@[expose] def SerFSPre {S : Sig} (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool)
    (stk hb H : ℕ) (src : Fin numRegs) (tS : ℕ) (t : Ty S) (v : t.denote) (c : RAMCfg numRegs) :
    Prop :=
  Repr w enc hb H c.data.mem t v (c.data.regs src) ∧
  H + stk ≤ c.data.regs regC ∧ Fits w (c.data.regs regC + tS)

/-- Exit postcondition for `nwSerCodeS` (`regC` advances by `|ws|`, `WordsAt` holds at old `regC`,
every address `< regC - stk` is preserved, and `regHp` + `SerKeepN lenR` are preserved). -/
@[expose] def SerFSPost {S : Sig} (lenR : Fin numRegs) (stk : ℕ) (Keep : Fin numRegs → Prop)
    (tS : ℕ) {t : Ty S} (Out : ℕ → List ℕ → t.denote → Prop) (v : t.denote)
    (c c' : RAMCfg numRegs) : Prop :=
  ∃ ws : List ℕ, Out (c'.data.regs lenR) ws v ∧ ws.length ≤ tS ∧
    WordsAt c'.data.mem (c.data.regs regC) ws ∧
    (∀ a, a + stk < c.data.regs regC → c'.data.mem a = c.data.mem a) ∧
    c'.data.regs regC = c.data.regs regC + ws.length ∧
    c'.data.regs regHp = c.data.regs regHp ∧ c'.queries = c.queries ∧
    ∀ i, Keep i → c'.data.regs i = c.data.regs i

/-- Block contract for `nwSerCodeS` parameterized by explicit heap ceiling `H`. -/
@[expose] def SerFSOK {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (w : ℕ) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len stk hb H : ℕ) (src lenR : Fin numRegs)
    (Keep : Fin numRegs → Prop) (t : Ty S) (tS : t.denote → ℕ)
    (Out : ℕ → List ℕ → t.denote → Prop) : Prop :=
  ∀ v : t.denote, ∃ g : RAMCfg numRegs → RAMCfg numRegs,
    BlockSpec (spec := spec) w M p o len (SerFSPre w enc stk hb H src (tS v) t v)
      (SerFSPost lenR stk Keep (tS v) Out v) (tS v) (fun c => pure (some (g c)))

private theorem nwSerCodeS_okG {S : Sig} {w : ℕ} (hw : 0 < w)
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    {stk : ℕ} {t : Ty S} (S0 : NSerS w enc lenR stk t [])
    (tMode : Bool) (hS0 : tMode = true → NSerST S0)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H : ℕ) (src : Fin numRegs) {tS : t.denote → ℕ}
    (htS : ∀ v, 5 + S0.time v + 5 ≤ tS v)
    (hc : BlockAt p o (nwSerCodeS S0 src o)) (v : t.denote) :
    ∃ gMid : RAMCfg numRegs → RAMCfg numRegs,
      DetBG (spec := spec) tMode w M p o (5 + S0.len + 5)
        (SerFSPre w enc stk hb H src (tS v) t v)
        (fun c => execs (nwSerPost lenR) (gMid (execs (nwSerPre w src lenR) c)))
        (fun c _ => WrPostS w lenR stk [] (S0.bits v) (execs (nwSerPre w src lenR) c)
          (gMid (execs (nwSerPre w src lenR) c)))
        (tS v) (fun c => c.data.regs regC + wordsFor w (S0.bits v).length) := by
  obtain ⟨hbP, hrest⟩ := blockAt_app hc (nwSerPre_length w src lenR)
  obtain ⟨hbS, hbE⟩ := blockAt_app hrest (S0.code_length (o + 5))
  rw [show o + 5 + S0.len = o + (5 + S0.len) by omega] at hbE
  have hP := DetBG.len_eq (detBG_straight (spec := spec) (tMode := tMode) (w := w) (M := M) (p := p)
    (nwSerPre w src lenR) o (Pre := SerFSPre w enc stk hb H src (tS v) t v)
    (B := fun c => c.data.regs regC + wordsFor w (S0.bits v).length) hbP
    (fun c _ => nwSerPre_safe hw src lenR c)
    (fun _ _ _ => by simp [nwSerPre, InstrsTouchedBelow, InstrTouchedBelow])) (nwSerPre_length w src lenR)
  obtain ⟨gMid, hMid⟩ := detBG_param (spec := spec) (tMode := tMode) (w := w) (M := M) (p := p)
    (o := o + 5) (len := S0.len) (t := S0.time v)
    (fun d => NSerPreS w enc lenR stk hb H (d.data.regs rR) t v [] [] (S0.bits v).length d)
    (fun d => d.data.regs rR)
    (fun R' d => NSerPreS w enc lenR stk hb H R' t v [] [] (S0.bits v).length d ∧ d.data.regs rR = R')
    (WrPostS w lenR stk [] (S0.bits v))
    (fun d => d.data.regs rC + wordsFor w (S0.bits v).length)
    (fun _ h => ⟨h, rfl⟩)
    (fun R' => by
      obtain ⟨g, hg⟩ := S0.okG tMode hS0 (spec := spec) M p (o + 5) hb H R' v [] hbS
      exact ⟨g, hg.mono (fun _ h => h.1) (fun _ _ _ hq _ => hq)
        (fun _ _ _ _ => by rw [List.length_nil, Nat.zero_add]) le_rfl⟩)
  have h1 := detBG_seq hP hMid
    (fun c _ hpre _ => by
      obtain ⟨m1, rR1, rONE1, rZ1, rWR1, rL1, ro1⟩ := nwSerPre_facts w src lenR h13 c
      have rC1 : (execs (nwSerPre w src lenR) c).data.regs rC = c.data.regs regC :=
        ro1 rC (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
      have hbt := S0.bits_le_time v; have htSv := htS v
      have hW0 : WordsAt (execs (nwSerPre w src lenR) c).data.mem
          ((execs (nwSerPre w src lenR) c).data.regs rC) (packBits w []) := by
        intro _ hk
        have h0 : wordsFor w 0 = 0 := by
          simp [wordsFor, show w ≠ 0 by omega, Nat.div_eq_of_lt (show w - 1 < w by omega)]
        have hk' : _ < wordsFor w ([] : List Bool).length := packBits_length hw [] ▸ hk
        simp [h0] at hk'
      exact ⟨⟨hw, rONE1, rZ1, rWR1, hW0, rL1, by rw [rC1]; exact fits_mono hpre.2.2 (by simp; omega)⟩,
        rfl, by rw [rC1]; exact hpre.2.1, trivial, by rw [m1, rR1]; exact hpre.1⟩)
    (fun _ _ _ _ => le_rfl)
    (fun _ c _ _ _ => by
      obtain ⟨_, _, _, _, _, _, ro1⟩ := nwSerPre_facts w src lenR h13 c
      rw [ro1 rC (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm]; exact le_rfl)
  have hE := DetBG.len_eq (detBG_straight (spec := spec) (tMode := tMode) (w := w) (M := M) (p := p)
    (nwSerPost lenR) _ (Pre := fun e => e.data.regs rWR = w ∧ Fits w (e.data.regs rC + e.data.regs lenR))
    (B := fun _ => 0) hbE
    (fun e ⟨hwr, hfit⟩ => nwSerPost_safe hw lenR h13 e hwr hfit)
    (fun _ _ _ => by simp [nwSerPost, InstrsTouchedBelow, InstrTouchedBelow]))
    (by simp [nwSerPost] : (nwSerPost lenR).length = 5)
  have h2 := detBG_seq h1 hE
    (fun c _ hpre ⟨_, hq1⟩ => by
      obtain ⟨_, _, _, _, rWR1, _, ro1⟩ := nwSerPre_facts w src lenR h13 c
      have rC1 : (execs (nwSerPre w src lenR) c).data.regs rC = c.data.regs regC :=
        ro1 rC (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
      have rWR2 : (gMid (execs (nwSerPre w src lenR) c)).data.regs rWR = w := by
        rw [hq1.2.2.2 rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (lenR_ne h13 (by decide)).symm, rWR1]
      have rC2 : (gMid (execs (nwSerPre w src lenR) c)).data.regs rC = c.data.regs regC := by
        rw [hq1.2.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (lenR_ne h13 (by decide)).symm, rC1]
      have hbt := S0.bits_le_time v; have htSv := htS v
      exact ⟨rWR2, by rw [rC2, hq1.1]; exact fits_mono hpre.2.2 (by simp; omega)⟩)
    (fun _ _ _ _ => le_rfl) (fun _ _ _ _ _ => Nat.zero_le _)
  exact ⟨gMid, h2.mono (fun _ h => h) (fun _ _ _ ⟨⟨_, hq1⟩, _⟩ => hq1)
    (fun _ _ _ _ => le_rfl) (htS v)⟩

/-- **`nwSerCodeS S0` meets `SerFSOK`** for any `H : ℕ`, `Keep ⊆ SerKeepN lenR`, and
`tS v ≥ 5 + S0.time v + 5`. -/
theorem nwSer_serFSOK_of {S : Sig} {w : ℕ} (hw : 0 < w)
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    {stk : ℕ} {t : Ty S} (S0 : NSerS w enc lenR stk t [])
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H : ℕ) (src : Fin numRegs)
    {Keep : Fin numRegs → Prop} (hKeep : ∀ i, Keep i → SerKeepN lenR i)
    {tS : t.denote → ℕ} (htS : ∀ v, 5 + S0.time v + 5 ≤ tS v)
    {Out : ℕ → List ℕ → t.denote → Prop}
    (hOut : ∀ v, Out (S0.bits v).length (packBits w (S0.bits v)) v)
    (hc : BlockAt p o (nwSerCodeS S0 src o)) :
    SerFSOK (spec := spec) w M enc p o (5 + S0.len + 5) stk hb H src lenR Keep t tS Out := by
  intro v
  obtain ⟨gMid, h2⟩ := nwSerCodeS_okG hw h13 S0 false (fun h => Bool.noConfusion h)
    (spec := spec) M p o hb H src htS hc v
  have hNQ := noQ_of_block hc (qfree_nwSerCodeS S0 src o)
  rw [nwSerCodeS_length] at hNQ
  have h2' : DetB (spec := spec) w M p o (5 + S0.len + 5) (SerFSPre w enc stk hb H src (tS v) t v)
      (fun c => execs (nwSerPost lenR) (gMid (execs (nwSerPre w src lenR) c)))
      (fun c _ => WrPostS w lenR stk [] (S0.bits v) (execs (nwSerPre w src lenR) c)
        (gMid (execs (nwSerPre w src lenR) c))) (tS v) := h2
  refine ⟨_, h2'.mono (fun _ h => h) (fun c c' ⟨hpc, hpre⟩ ⟨hpc', hc', hq1⟩ => ?_) le_rfl⟩
  subst hc'
  refine ⟨hpc', ?_⟩
  have hq := DetB.queries h2 hNQ hpc hpre
  set d := execs (nwSerPre w src lenR) c
  set e := gMid d
  obtain ⟨m1, _, _, _, rWR1, _, ro1⟩ := nwSerPre_facts w src lenR h13 c
  have rC1 : d.data.regs rC = c.data.regs regC :=
    ro1 rC (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
  have rWR2 : e.data.regs rWR = w := by
    rw [hq1.2.2.2 rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (lenR_ne h13 (by decide)).symm, rWR1]
  have rC2 : e.data.regs rC = c.data.regs regC := by
    rw [hq1.2.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (lenR_ne h13 (by decide)).symm, rC1]
  obtain ⟨m3, rC3, ro3⟩ := nwSerPost_facts hw lenR h13 e rWR2
  have rL3 : (execs (nwSerPost lenR) e).data.regs lenR = (S0.bits v).length := by
    rw [ro3 lenR (lenR_ne h13 (by decide)) (lenR_ne h13 (by decide)) (lenR_ne h13 (by decide)),
      hq1.1, List.nil_append]
  have hpLen : (packBits w (S0.bits v)).length = wordsFor w (S0.bits v).length :=
    packBits_length hw (S0.bits v)
  have hwfLe : wordsFor w (S0.bits v).length ≤ (S0.bits v).length := wordsFor_le_self hw (S0.bits v).length
  have hbt := S0.bits_le_time v; have htSv := htS v
  refine ⟨packBits w (S0.bits v), by rw [rL3]; exact hOut v, by rw [hpLen]; omega,
    by rw [m3, ← rC1]; simpa [List.nil_append] using hq1.2.1,
    fun a ha => by rw [m3, hq1.2.2.1 a (by rw [rC1]; exact ha), m1],
    by change (execs (nwSerPost lenR) e).data.regs rC = c.data.regs regC + (packBits w (S0.bits v)).length
       rw [rC3, rC2, hq1.1, List.nil_append, hpLen],
    by rw [ro3 regHp (by decide) (by decide) (by decide),
         hq1.2.2.2 regHp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
           (lenR_ne h13 (by decide)).symm,
         ro1 regHp (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm],
    hq, fun i hi => by
      obtain ⟨hs, hR, hC, h1, hZ, hW, hL⟩ := hKeep i hi
      obtain ⟨hx, ht, hi', hd, hn, hsb⟩ := nscr_ne hs
      rw [ro3 i hi' ht hC, hq1.2.2.2 i hx ht hi' hd hn hsb hL, ro1 i hR h1 hZ hW hL]⟩

theorem nwSerCodeS_touched {S₀ : Sig} {w : ℕ} (hw : 0 < w)
    {enc : (b : S₀.Base) → S₀.den b → List Bool} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    {stk : ℕ} {t : Ty S₀} (S0 : NSerS w enc lenR stk t []) (hS0 : NSerST S0)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H : ℕ) (src : Fin numRegs) {tS : t.denote → ℕ}
    (htS : ∀ v, 5 + S0.time v + 5 ≤ tS v)
    (hc : BlockAt p o (nwSerCodeS S0 src o)) (v : t.denote) :
    BlockTouched (spec := spec) w M p o (5 + S0.len + 5)
      (SerFSPre w enc stk hb H src (tS v) t v)
      (fun c => c.data.regs regC + wordsFor w (S0.bits v).length) :=
  (nwSerCodeS_okG hw h13 S0 true (fun _ => hS0) (spec := spec) M p o hb H src htS hc v).choose_spec.toBlockTouched

/-- Segment 1 of `codeQueryNS`: loads argument from `slot`, reserves `stk` scratch words above
`regHp`, and sets `regC := regHp` (`6` instructions). -/
@[expose] def qSeg1S (stk slot : ℕ) : List (RAMInstr numRegs) :=
  loadSlot regX regD slot ++ [.const regD stk, .bin .add regHp regHp regD, .copy regC regHp]

theorem qSeg1S_length (stk slot : ℕ) : (qSeg1S stk slot).length = 6 := rfl

theorem qSeg1S_exec (stk slot : ℕ) (c : RAMCfg numRegs) :
    (execs (qSeg1S stk slot) c).data.regs regX = c.data.mem (c.data.regs regFp + slot) ∧
    (execs (qSeg1S stk slot) c).data.regs regC = c.data.regs regHp + stk ∧
    (execs (qSeg1S stk slot) c).data.regs regHp = c.data.regs regHp + stk ∧
    (execs (qSeg1S stk slot) c).data.regs regFp = c.data.regs regFp ∧
    (execs (qSeg1S stk slot) c).data.mem = c.data.mem := by
  simp +decide [qSeg1S, loadSlot, exec, set_regs, RAMBinOp.eval]

theorem qSeg1S_safe {w : ℕ} (stk slot : ℕ) (c : RAMCfg numRegs)
    (hfp : Fits w (c.data.regs regFp + slot)) (hhp : Fits w (c.data.regs regHp + stk)) :
    SafeAll w (qSeg1S stk slot) c := by
  have hslot : Fits w slot := fits_mono hfp (by omega)
  have hstk : Fits w stk := fits_mono hhp (by omega)
  simp +decide [qSeg1S, loadSlot, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, hslot, hfp, hstk,
    hhp]

theorem sp_qSeg1S {N stk : ℕ} {offs : Slots} (hstk : stk ≤ N) (ho : ∀ k ∈ offs, k ≤ N) :
    SmallP N (qSeg1S stk (offs.headD 0)) := by
  have hk := headD_zero_le ho
  simp only [qSeg1S, loadSlot, List.cons_append, List.nil_append, SmallP, SmallF, and_true,
    true_and]
  exact ⟨hk, hstk⟩

/-- **Stack-buffered native `query` template (`lS + lG + lD + 14` instructions).** -/
@[expose] def codeQueryNS (stk : ℕ) (serC guardC desC : ℕ → List (RAMInstr numRegs))
    (lS lG : ℕ) : Gen :=
  fun offs dst o =>
    qSeg1S stk (offs.headD 0) ++ serC (o + 6) ++ [.query regHp regQ regC regT] ++
      guardC (o + 6 + lS + 1) ++ qSeg3N ++ desC (o + 6 + lS + 1 + lG + 4) ++
      storeSlot regX regD dst

theorem codeQueryNS_length {stk : ℕ} {serC guardC desC : ℕ → List (RAMInstr numRegs)}
    {lS lG lD : ℕ} (hS : ∀ o, (serC o).length = lS) (hG : ∀ o, (guardC o).length = lG)
    (hD : ∀ o, (desC o).length = lD) (offs : Slots) (dst o : ℕ) :
    (codeQueryNS stk serC guardC desC lS lG offs dst o).length = lS + lG + lD + 14 := by
  simp [codeQueryNS, qSeg1S, qSeg3N, loadSlot, storeSlot, hS, hG, hD]; omega

theorem primW_codeQueryNS {N stk lS lG lD : ℕ} {serC guardC desC : ℕ → List (RAMInstr numRegs)}
    (hstk : stk ≤ N)
    (hS : ∀ o, o + lS ≤ N → (serC o).length = lS ∧ SmallP N (serC o))
    (hG : ∀ o, o + lG ≤ N → (guardC o).length = lG ∧ SmallP N (guardC o))
    (hD : ∀ o, o + lD ≤ N → (desC o).length = lD ∧ SmallP N (desC o)) :
    PrimW N (codeQueryNS stk serC guardC desC lS lG) (lS + lG + lD + 14) 1 := by
  intro offs dst o ho hd hl
  obtain ⟨hlS, hsS⟩ := hS (o + 6) (by omega)
  obtain ⟨hlG, hsG⟩ := hG (o + 6 + lS + 1) (by omega)
  obtain ⟨hlD, hsD⟩ := hD (o + 6 + lS + 1 + lG + 4) (by omega)
  refine ⟨?_, ?_⟩
  · simp only [codeQueryNS, qSeg1S_length, qSeg3N, storeSlot, List.length_append,
      List.length_cons, List.length_nil, hlS, hlG, hlD]
    omega
  · simp only [codeQueryNS, smallP_append]
    refine ⟨⟨⟨⟨⟨⟨sp_qSeg1S hstk ho, hsS⟩, ?_⟩, hsG⟩, sp_qSeg3N⟩, hsD⟩,
      sp_storeSlot_regX (by omega)⟩
    simp [SmallP, SmallF]

/-- Single-tag tail lemma with `AGuardOKAt` (`ext` extra headroom above `regC + regQ`). -/
theorem queryTailN_at {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w ext : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {p : RAMProgram numRegs} {oG lG lD hb dst : ℕ} {tG tD : ℕ → ℕ}
    (hw : 0 < w) (g : I.Tag) (x : (I.dom g).denote) (a : (I.cod g).denote) (hA : A g x a)
    (hG : AGuardOKAt w M ext A g p oG lG regQ regC regT tG) (hS3 : BlockAt p (oG + lG) qSeg3N)
    {Keep : Fin numRegs → Prop} (hKfp : Keep regFp) {In : List Bool → (I.cod g).denote → Prop}
    (hD : DesFOKN (spec := wireSpec I) w M enc p (oG + (lG + 4)) lD hb regC regQ regT regX Keep
      (I.cod g) tD In)
    (hS4 : BlockAt p (oG + (lG + 4 + lD)) (storeSlot regX regD dst))
    (eP eQ bs : List Bool) (hIn : In bs a)
    (heP : eP = BitCodec.encode
      (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q))
    (heQ : eQ = BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote))
    (hsplit : eP = eQ ++ bs) :
    ∃ gK : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := wireSpec I) w M p oG (lG + 4 + lD + 3)
        (fun c => TailPre w eP eQ hb dst (tD bs.length) c ∧
          Fits w (c.data.regs regC + eQ.length + ext))
        (fun c c' => c' = gK c ∧ TailPost w enc (I.cod g) a eP hb dst (tD bs.length) c c')
        (tG eP.length + 4 + tD bs.length + 3) (fun c => pure (some (gK c))) := by
  have hlen : eP.length = eQ.length + bs.length := by rw [hsplit, List.length_append]
  have hPk : (packBits w eP).length ≤ eP.length := packBits_length_le hw eP
  obtain ⟨gG, hGB⟩ := hG x a (spec := wireSpec I)
  rw [← heP, ← heQ] at hGB
  have hG1 := block_mono (hGB.congr_f (f' := fun c => pure (some (gG c)))
      (fun c _ => by simp [hA]))
    (Pre' := fun c => TailPre w eP eQ hb dst (tD bs.length) c ∧
      Fits w (c.data.regs regC + eQ.length + ext))
    (Post' := fun c c' => (c' = gG c ∧ c'.data.mem = c.data.mem ∧
      c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
      c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
      c'.data.regs regQ = c.data.regs regQ) ∧ TailPre w eP eQ hb dst (tD bs.length) c)
    (fun c _ ⟨hc, hFext⟩ => ⟨hc.1, hc.2.1, hc.2.1 ▸ hFext⟩)
    (fun c c' _ ⟨hc, _⟩ _ h => ⟨⟨h.1, h.2.2⟩, hc⟩) le_rfl
  have h3 := straight_spec (spec := wireSpec I) w M p qSeg3N (oG + lG) hS3
  have h12 := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq hG1 h3 (fun c _ _ _ h => by
    obtain ⟨⟨-, hm, hfp, hhp, hC, hT, hQ⟩, ⟨hTl, hW, hF⟩, hQ0, hC0, hb0, hbhp, hfd, hFit⟩ := h
    exact qSeg3N_safe _ (by omega) (fits_mono hFit (by omega)))
  obtain ⟨gD, hDB⟩ := hD eQ bs a hIn
  have h123 := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq h12 hDB (fun c _ _ _ h => by
    obtain ⟨⟨⟨-, hm, hfp, hhp, hC, hT, hQ⟩, ⟨hTl, hW, hF⟩, hQ0, hC0, hb0, hbhp, hfd, hFit⟩, -⟩ := h
    obtain ⟨hHp3, hC3, hT3, hQ3, -, hM3⟩ := qSeg3N_exec (gG c)
    refine ⟨?_, ?_, ?_, ?_, hb0, ?_, ?_⟩
    · rw [hQ3, hQ, hQ0]
    · rw [hT3, hT, hQ, hTl, hQ0, hlen]; omega
    · rw [hM3, hm, hC3, hC, ← hsplit]; exact hW
    · rw [hC3, hC, hHp3, hT, hTl, ← hsplit]; omega
    · rw [hHp3, hC, hT]; omega
    · rw [hHp3, hC, hT, hTl]; exact hFit)
  have h4 := straight_spec (spec := wireSpec I) w M p (storeSlot regX regD dst) _ hS4
  have h1234 := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq h123 h4 (fun c _ _ _ h => by
    obtain ⟨⟨⟨⟨-, hm, hfp, hhp, hC, hT, hQ⟩, ⟨hTl, hW, hF⟩, hQ0, hC0, hb0, hbhp, hfd, hFit⟩,
      -, -⟩, -, -, -, -, -, -, hK⟩ := h
    obtain ⟨-, -, -, -, hFp3, -⟩ := qSeg3N_exec (gG c)
    have hfp_eq : (gD (execs qSeg3N (gG c))).data.regs regFp = c.data.regs regFp := by
      rw [hK _ hKfp, hFp3, hfp]
    have hfit_dst : Fits w ((gD (execs qSeg3N (gG c))).data.regs regFp + dst) := by
      rw [hfp_eq]; exact fits_mono hFit (by omega)
    exact qSeg4_safe dst _ hfit_dst)
  refine ⟨_, block_mono h1234 (fun _ _ h => h) ?_ (by simp [qSeg3N, storeSlot])⟩
  rintro c c' - ⟨⟨⟨hTl, hW, hF⟩, hQ0, hC0, hb0, hbhp, hfd, hFit⟩, _⟩ -
    ⟨⟨⟨⟨⟨-, hm, hfp, hhp, hC, hT, hQ⟩, -⟩, -, -⟩, -, hR, hle, hle', hbelow, -, hK⟩, rfl, -⟩
  obtain ⟨hHp3, hC3, hT3, -, hFp3, hM3⟩ := qSeg3N_exec (gG c)
  obtain ⟨hFp4, hHp4, hM4⟩ := qSeg4_exec dst (gD (execs qSeg3N (gG c)))
  have hfp3 : (gD (execs qSeg3N (gG c))).data.regs regFp = c.data.regs regFp := by
    rw [hK _ hKfp, hFp3, hfp]
  refine ⟨rfl, by rw [hFp4, hfp3], ?_, ?_, ?_, ?_⟩
  · rw [hHp4]; rw [hHp3, hC, hT] at hle; omega
  · rw [hHp4]; rw [hHp3, hC, hT, hTl] at hle'; omega
  · rw [hHp4, hM4, hfp3, Function.update_self]
    exact Repr_update w enc (Or.inl (by omega)) _ _ _ hR
  · intro i hi hne
    rw [hM4, hfp3, Function.update_of_ne hne, hbelow i (by rw [hHp3, hC, hT]; omega), hM3, hm]

open Classical in
/-- **`PrimOKC` for `codeQueryNS stk` wrapping a stack-buffered `S0 : NSerS w enc regQ stk` and an
`AGuardOKAt` guard.** -/
theorem queryPrimOKN_stk {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w stk ext : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} (hw : 0 < w) (g : I.Tag)
    (S0 : NSerS w enc regQ stk (I.dom g) [])
    {guardC desC : ℕ → List (RAMInstr numRegs)} {lG lD : ℕ}
    (hlG : ∀ o, (guardC o).length = lG) (hlD : ∀ o, (desC o).length = lD)
    {L LAns : (I.dom g).denote → ℕ} {tG tD : ℕ → ℕ}
    {KeepD : Fin numRegs → Prop} (hKD : KeepD regFp)
    (hbits : ∀ x, S0.bits x = BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote))
    (hdec : ∀ x, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)) = some (⟨g, x⟩, []))
    (hG : ∀ (p : RAMProgram numRegs) (o : ℕ), BlockAt p o (guardC o) →
      AGuardOKAt w M ext A g p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w M enc p o lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ x y, A g x y → ∃ bs, In bs y ∧ bs.length ≤ LAns x ∧
      BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote) ++ bs)
    (hL : ∀ x y, A g x y → (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    let lS := 5 + S0.len + 5
    let tS := fun x => 5 + S0.time x + 5
    PrimOKC (O := O) w M enc A (codeQueryNS stk (nwSerCodeS S0 regX) guardC desC lS lG)
      (lS + lG + lD + 14) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x => stk + 2 * tS x + L x + ext + tG (L x) + tD (LAns x) + 14) := by
  dsimp only
  let lS := 5 + S0.len + 5
  let tS : (I.dom g).denote → ℕ := fun x => 5 + S0.time x + 5
  let aEncI := @Computational.Proofs.WordRAM.Compile.QueryG.aEnc S ι₀ T
  have hlS : ∀ o, (nwSerCodeS S0 regX o).length = lS := nwSerCodeS_length S0 regX
  refine ⟨codeQueryNS_length hlS hlG hlD,
    fun Δ => ⟨fun ρ => stk + 2 * tS (envHead ρ) + L (envHead ρ) + ext +
      tG (L (envHead ρ)) + tD (LAns (envHead ρ)) + 14, fun x ρ => le_rfl, ?_⟩⟩
  intro p offs dst room o hroom hblk ρ hb
  cases ρ with
  | cons x ρ' =>
  simp only [envHead_cons]
  have hoG : o + 6 + lS + 1 = o + (6 + lS) + 1 := by omega
  simp only [codeQueryNS] at hblk
  rw [hoG] at hblk
  have hB1 : BlockAt p o (qSeg1S stk (offs.headD 0)) := hblk.left.left.left.left.left.left
  have hBS : BlockAt p (o + 6) (nwSerCodeS S0 regX (o + 6)) := blockAt_cast _
    hblk.left.left.left.left.left.right (by simp [qSeg1S, loadSlot])
  have hBQ : BlockAt p (o + (6 + lS)) [.query regHp regQ regC regT] := blockAt_cast _
    hblk.left.left.left.left.right (by simp [qSeg1S, loadSlot, hlS]; omega)
  have hBG : BlockAt p (o + (6 + lS) + 1) (guardC (o + (6 + lS) + 1)) := blockAt_cast _
    hblk.left.left.left.right (by simp [qSeg1S, loadSlot, hlS]; omega)
  have hB3 : BlockAt p (o + (6 + lS) + 1 + lG) qSeg3N := blockAt_cast _
    hblk.left.left.right (by simp [qSeg1S, loadSlot, hlS, hlG]; omega)
  have hBD : BlockAt p (o + (6 + lS) + 1 + (lG + 4)) (desC (o + (6 + lS) + 1 + lG + 4)) :=
    blockAt_cast _ hblk.left.right (by simp [qSeg1S, qSeg3N, loadSlot, hlS, hlG]; omega)
  rw [show o + (6 + lS) + 1 + lG + 4 = o + (6 + lS) + 1 + (lG + 4) by omega] at hBD
  have hB4 : BlockAt p (o + (6 + lS) + 1 + (lG + 4 + lD)) (storeSlot regX regD dst) :=
    blockAt_cast _ hblk.right (by simp [qSeg1S, qSeg3N, loadSlot, hlS, hlG, hlD]; omega)
  have hIQ : p[o + (6 + lS)]? = some (.query regHp regQ regC regT) := by
    simpa using hBQ 0 (by simp)
  let Y1 := 2 * tS x + L x + ext + tG (L x) + tD (LAns x) + 14
  obtain ⟨Y, hY⟩ : ∃ Y, Y = stk + Y1 := ⟨_, rfl⟩
  rw [show stk + 2 * tS x + L x + ext + tG (L x) + tD (LAns x) + 14 = Y by
    rw [hY]; dsimp only [Y1]; omega]
  have key : ∀ a : (I.cod g).denote, ∃ bs : List Bool, A g x a → In bs a ∧
      bs.length ≤ LAns x ∧ aEncI I g x a = qEnc I g x ++ bs := by
    intro a
    by_cases ha : A g x a
    · obtain ⟨bs, h⟩ := hsplitN x a ha
      exact ⟨bs, fun _ => h⟩
    · exact ⟨[], fun h => absurd h ha⟩
  choose bsf hbsf using key
  have keyK : ∀ a : (I.cod g).denote, ∃ gK : RAMCfg numRegs → RAMCfg numRegs, A g x a →
      BlockSpec (spec := wireSpec I) w M p (o + (6 + lS) + 1) (lG + 4 + lD + 3)
        (fun c => TailPre w (aEncI I g x a) (qEnc I g x) hb dst (tD (bsf a).length) c ∧
          Fits w (c.data.regs regC + (qEnc I g x).length + ext))
        (fun c c' => c' = gK c ∧
          TailPost w enc (I.cod g) a (aEncI I g x a) hb dst (tD (bsf a).length) c c')
        (tG (aEncI I g x a).length + 4 + tD (bsf a).length + 3) (fun c => pure (some (gK c))) := by
    intro a
    by_cases ha : A g x a
    · obtain ⟨hIn, _, hsp⟩ := hbsf a ha
      obtain ⟨gK, h⟩ := queryTailN_at hw g x a ha (hG p _ hBG) hB3 hKD (hD p _ hb hBD) hB4 _ _ _
        hIn rfl rfl hsp
      exact ⟨gK, fun _ => h⟩
    · exact ⟨id, fun h => absurd h ha⟩
  choose gK hgK using keyK
  have hLa : ∀ a, A g x a → (aEncI I g x a).length ≤ L x := fun a ha => hL x a ha
  have hbsL : ∀ a, A g x a → (bsf a).length ≤ LAns x := fun a ha => (hbsf a ha).2.1
  let OutS : ℕ → List ℕ → (I.dom g).denote → Prop :=
    fun n ws v => ws = packBits w (S0.bits v) ∧ n = (S0.bits v).length
  have h13Q : 13 ≤ regQ.val := by decide
  have hKeepFp : SerKeepN regQ regFp :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  -- Head: `qSeg1S` (`6` instrs) + `nwSerCodeS` (`lS` instrs), parameterized by entry `hp₀`
  have hHeadDet : ∃ gHead : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := wireSpec I) w M p o (6 + lS)
        (FramePre w enc (Env.cons x ρ') offs hb dst room Y)
        (fun c c' => c' = gHead c ∧
          FramePre w enc (Env.cons x ρ') offs hb dst room Y c ∧
          SerFSPost regQ stk (SerKeepN regQ) (tS x) OutS x
            (execs (qSeg1S stk (offs.headD 0)) c) c')
        (6 + tS x) (fun c => pure (some (gHead c))) := by
    have hH1d : DetB (spec := wireSpec I) w M p o 6
        (FramePre w enc (Env.cons x ρ') offs hb dst room Y)
        (execs (qSeg1S stk (offs.headD 0)))
        (fun c _ => FramePre w enc (Env.cons x ρ') offs hb dst room Y c) 6 :=
      DetB.len_eq ((det_straight (spec := wireSpec I) (w := w) (M := M) (p := p)
        (qSeg1S stk (offs.headD 0)) o hB1).mono'
        (Pre' := FramePre w enc (Env.cons x ρ') offs hb dst room Y)
        (Q' := fun c _ => FramePre w enc (Env.cons x ρ') offs hb dst room Y c)
        (fun c hc => by
          obtain ⟨-, hk⟩ := framePre_head hc
          obtain ⟨-, -, -, hwin, hbhp, hfit, -⟩ := hc
          exact qSeg1S_safe stk _ c (fits_mono hfit (by omega))
            (fits_mono hfit (by rw [hY]; omega)))
        (fun c _ hc _ => hc) le_rfl) (qSeg1S_length _ _)
    obtain ⟨gS, hSd⟩ := det_param (spec := wireSpec I) (w := w) (M := M) (p := p)
      (o := o + 6) (len := lS) (t := tS x)
      (fun d => ∃ H0, d.data.regs regHp = H0 + stk ∧
        SerFSPre w enc stk hb H0 regX (tS x) (I.dom g) x d)
      (fun d => d.data.regs regHp - stk)
      (fun H0 d => d.data.regs regHp = H0 + stk ∧
        SerFSPre w enc stk hb H0 regX (tS x) (I.dom g) x d)
      (SerFSPost regQ stk (SerKeepN regQ) (tS x) OutS x)
      (fun d ⟨H0, h1, h2⟩ => ⟨by omega, by rw [show d.data.regs regHp - stk = H0 by omega]; exact h2⟩)
      (fun H0 => by
        obtain ⟨g, hg⟩ := nwSer_serFSOK_of (spec := wireSpec I) hw h13Q S0 M p (o + 6) hb H0 regX
          (Keep := SerKeepN regQ) (tS := tS) (Out := OutS)
          (fun _ h => h) (fun _ => le_rfl) (fun _ => ⟨rfl, rfl⟩) hBS x
        exact ⟨g, (Computational.Proofs.WordRAM.Compile.MacroExtDet.det_of hg).mono'
          (fun _ h => h.2) (fun _ _ _ hq _ => hq) le_rfl⟩)
    have hBoth := det_seq hH1d hSd (fun c _ hc _ => by
      obtain ⟨hR, _⟩ := framePre_head hc
      obtain ⟨_, _, _, _, _, hfit, _⟩ := hc
      obtain ⟨hX, hC, hHp, _, hM⟩ := qSeg1S_exec stk (offs.headD 0) c
      refine ⟨c.data.regs regHp, hHp, ?_, ?_, ?_⟩
      · rw [hX, hM]; exact hR
      · rw [hC]
      · rw [hC]; exact fits_mono hfit (by rw [hY]; dsimp only [Y1]; omega))
    exact ⟨_, hBoth⟩
  obtain ⟨gHead, hHeadB⟩ := hHeadDet
  have hHead := JSpec.ofDet x gHead hHeadB
  -- `PreQ` at `o + (6 + lS)` (`regHp` is already `hp₀ + stk`)
  obtain ⟨PreQ, hPreQ⟩ : ∃ PreQ : RAMCfg numRegs → Prop, ∀ c, PreQ c ↔
      (∃ mem0 ws, OutS (c.data.regs regQ) ws x ∧
        c.data.mem = writeWords mem0 (c.data.regs regHp) ws) ∧
      c.data.regs regQ = (qEnc I g x).length ∧
      c.data.regs regC = c.data.regs regHp + (packBits w (qEnc I g x)).length ∧
      (qEnc I g x).length ≤ tS x ∧
      (packBits w (qEnc I g x)).length ≤ tS x ∧ 0 < hb ∧ hb ≤ c.data.regs regHp ∧
      c.data.regs regFp + dst < hb ∧ Fits w (c.data.regs regHp + Y1) := ⟨_, fun _ => Iff.rfl⟩
  have hOut : ∀ n ws v, OutS n ws v →
      ws.length = (packBits w (BitCodec.encode (⟨g, v⟩ : Σ g' : I.Tag, (I.dom g').denote))).length ∧
      n = (BitCodec.encode (⟨g, v⟩ : Σ g' : I.Tag, (I.dom g').denote)).length ∧
      ∃ rest, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
        ((ws.flatMap (_root_.MainSecurity.wordBits w)).take n) = some (⟨g, v⟩, rest) := by
    intro n ws v ⟨hws, hn⟩
    rw [hbits v] at hws hn
    refine ⟨by rw [hws], hn, [], ?_⟩
    rw [hws, hn]
    obtain ⟨_, -, he⟩ := Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_spec hw
      (BitCodec.encode (⟨g, v⟩ : Σ g' : I.Tag, (I.dom g').denote))
    rw [he]
    simpa using hdec v
  have hfit : ∀ c, PreQ c → Fits w (c.data.regs regHp + wordsFor w (c.data.regs regQ)) := by
    intro c hc
    obtain ⟨-, hQ, -, -, hle, -, -, -, hF⟩ := (hPreQ c).1 hc
    rw [hQ, ← packBits_length hw]
    exact fits_mono hF (by dsimp only [Y1]; omega)
  have hin : ∀ c, PreQ c → ∃ rest,
      queryIn (spec := wireSpec I) w c regHp regQ = some (⟨g, x⟩, rest) := by
    intro c hc
    obtain ⟨⟨mem0, ws, hO, hm⟩, hQ, -⟩ := (hPreQ c).1 hc
    obtain ⟨hwsl, _, rest, hdec'⟩ := hOut _ _ _ hO
    have hwf : wordsFor w (c.data.regs regQ) = ws.length := by
      rw [hQ, ← packBits_length hw, hwsl]
    refine ⟨rest, ?_⟩
    unfold queryIn
    rw [hm, unpackWords_writeWords_take _ _ _ hwf]
    exact hdec'
  have hok : ∀ c a, PreQ c → A g x a →
      queryOK (spec := wireSpec I) w c regC ⟨g, x⟩ a := by
    intro c a hc ha
    obtain ⟨-, -, hC, -, hle, -, -, -, hF⟩ := (hPreQ c).1 hc
    have h1 : (BitCodec.encode (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote),
        (wireSpec I).Range q)).length ≤ L x := hLa a ha
    have h2 := packBits_length_le hw
      (BitCodec.encode (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote),
        (wireSpec I).Range q))
    have h3 := wordsFor_le_self hw
      (BitCodec.encode (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote),
        (wireSpec I).Range q)).length
    unfold queryOK
    exact ⟨fits_mono hF (by dsimp only [Y1]; omega),
      fits_mono hF (by dsimp only [Y1]; omega)⟩
  have hK : ∀ a, A g x a → JSpec (spec := wireSpec I) w M p (o + (6 + lS) + 1) (lG + 4 + lD + 3)
      (fun c => TailPre w (aEncI I g x a) (qEnc I g x) hb dst (tD (bsf a).length) c ∧
        Fits w (c.data.regs regC + (qEnc I g x).length + ext))
      (fun qc v c' => v = a ∧ c' = gK a qc ∧
        TailPost w enc (I.cod g) a (aEncI I g x a) hb dst (tD (bsf a).length) qc c')
      (tG (L x) + 4 + tD (LAns x) + 3) (fun c => pure (some (a, gK a c))) := by
    intro a ha
    refine (JSpec.ofDet a (gK a) (hgK a ha)).mono (fun _ h => h) (fun _ _ _ _ h => h) ?_
    have := hmG (hLa a ha)
    have := hmD (hbsL a ha)
    omega
  have hne : ∀ (c : RAMCfg numRegs) (a : (I.cod g).denote) (i : Fin numRegs), i ≠ regT →
      (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a).data.regs i =
        c.data.regs i := fun c a i hi => queryCfg_regs_ne hi
  have hpre : ∀ c a, c.pc = o + (6 + lS) → PreQ c → A g x a →
      TailPre w (aEncI I g x a) (qEnc I g x) hb dst (tD (bsf a).length)
        (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a) ∧
      Fits w ((queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a).data.regs regC +
        (qEnc I g x).length + ext) := by
    intro c a _ hc ha
    obtain ⟨-, hQ, hC, hqle, hle, h0, hbhp, hfd, hF⟩ := (hPreQ c).1 hc
    have h1 := hLa a ha
    have h2 := packBits_length_le hw (aEncI I g x a)
    have h3 := hmD (hbsL a ha)
    refine ⟨⟨⟨queryCfg_regs_outLen, ?_, ?_⟩, ?_, ?_, h0, ?_, ?_, ?_⟩, ?_⟩
    · rw [hne c a regC (by decide)]; exact wordsAt_writeWords _ _ _
    · rw [hne c a regC (by decide)]
      exact fits_mono hF (by dsimp only [Y1]; omega)
    · rw [hne c a regQ (by decide)]; exact hQ
    · rw [hne c a regC (by decide), hne c a regHp (by decide)]; exact hC
    · rw [hne c a regHp (by decide)]; exact hbhp
    · rw [hne c a regFp (by decide)]; exact hfd
    · rw [hne c a regC (by decide)]
      exact fits_mono hF (by dsimp only [Y1]; omega)
    · rw [hne c a regC (by decide)]
      exact fits_mono hF (by dsimp only [Y1]; omega)
  have hbad : ∀ c a, c.pc = o + (6 + lS) → PreQ c → ¬ A g x a →
      queryOK (spec := wireSpec I) w c regC ⟨g, x⟩ a → ∀ Tm,
      Computational.Proofs.WordRAM.RamLib.Run.runIn (spec := wireSpec I) w M p
        (o + (6 + lS) + 1) (o + (6 + lS) + 1 + (lG + 4 + lD + 3)) Tm
        (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a) = pure none := by
    intro c a hpc hc ha hok' Tm
    obtain ⟨-, hQ, hC, hqle, hle, -, -, -, hF⟩ := (hPreQ c).1 hc
    obtain ⟨gG, hGB⟩ := hG p _ hBG x a (spec := wireSpec I)
    refine runIn_none_of_block (hGB.congr_f (f' := fun _ => pure none) (fun _ _ => by simp [ha]))
      (by omega) _ (by simp [queryCfg, hpc]) ⟨⟨queryCfg_regs_outLen, ?_, ?_⟩, ?_, ?_⟩ Tm
    · rw [hne c a regC (by decide)]; exact wordsAt_writeWords _ _ _
    · rw [hne c a regC (by decide)]; exact hok'.2
    · rw [hne c a regQ (by decide)]; exact hQ
    · rw [hne c a regC (by decide), hne c a regQ (by decide), hQ]
      exact fits_mono hF (by dsimp only [Y1]; omega)
  have ht : ∀ c a, PreQ c → A g x a → 1 + wordsFor w (c.data.regs regQ) +
      (packBits w (aEncI I g x a)).length + (tG (L x) + 4 + tD (LAns x) + 3) ≤
        1 + tS x + L x + (tG (L x) + 4 + tD (LAns x) + 3) := by
    intro c a hc ha
    obtain ⟨-, hQ, -, -, hle, -⟩ := (hPreQ c).1 hc
    rw [hQ, ← packBits_length hw]
    have := packBits_length_le hw (aEncI I g x a)
    have := hLa a ha
    omega
  have hQT := Computational.Proofs.WordRAM.Compile.QueryG.JSpec.queryThen (spec := wireSpec I)
    (o := o + (6 + lS)) (lK := lG + 4 + lD + 3)
    (⟨g, x⟩ : (wireSpec I).Domain) regHp regQ regC regT hIQ hfit hin (fun a => A g x a) hok hK
    hpre hbad
    (fun c hc => by
      obtain ⟨-, hQ, -, -, hle, -⟩ := (hPreQ c).1 hc
      rw [hQ, ← packBits_length hw]; omega)
    ht
  have hAll := JSpec.bind hHead (fun _ => hQT) (fun c _ c₁ _ _ _ hD => by
    obtain ⟨-, hc₁, hFP, ws, hO, hwsl, hW1, _, hcur, hhp, -, hKp⟩ := hD
    obtain ⟨-, -, h0, hwin, hbhp, hfit0, -⟩ := hFP
    obtain ⟨_, hC1, hHp1, hFp1, _⟩ := qSeg1S_exec stk (offs.headD 0) c
    obtain ⟨hwslen, hn, -⟩ := hOut _ _ _ hO
    subst hc₁
    have hfp : (gHead c).data.regs regFp = c.data.regs regFp := by
      rw [hKp _ hKeepFp, hFp1]
    have hhp' : (gHead c).data.regs regHp = c.data.regs regHp + stk := by
      rw [hhp, hHp1]
    have hqle : (qEnc I g x).length ≤ tS x := by
      have := S0.bits_le_time x
      unfold qEnc
      rw [← hbits x]
      dsimp only [tS]
      omega
    refine (hPreQ _).2 ⟨⟨(gHead c).data.mem, ws, hO, ?_⟩, ?_, ?_, hqle, ?_, h0, ?_, ?_, ?_⟩
    · rw [hhp', ← hC1]; exact mem_eq_writeWords_self hW1
    · exact hn
    · rw [hcur, hC1, hhp', hwslen]
    · rw [← hwslen]; exact hwsl
    · rw [hhp']; omega
    · rw [hfp]; omega
    · rw [hhp']; exact fits_mono hfit0 (by rw [hY]; omega))
  rw [show lS + lG + lD + 14 = (6 + lS) + (1 + (lG + 4 + lD + 3)) by omega]
  refine ⟨_, fun c => ?_, hAll.mono (fun _ h => h.1) ?_ ?_⟩
  · simp only [Computational.Proofs.WordRAM.RamLib.Run.obind_pure_some]
    exact guardRun_queryThen A g x (fun a => gK a (queryCfg (spec := wireSpec I) w
      (gHead c) regHp regQ regC regT ⟨g, x⟩ a))
  · rintro c v c₂ ⟨hFP0, -⟩ ⟨v₁, c₁, -,
      ⟨-, hc₁, hFP, ws, hO, hwsl, -, hBelow, hcur, hhp, -, hKp⟩, -,
      a, ha, -, hva, hc₂, hTP⟩
    subst v
    obtain ⟨hTfp, hTle, hTle', hTR, hTbelow⟩ := hTP
    obtain ⟨hwslen, _, -⟩ := hOut _ _ _ hO
    obtain ⟨_, hC1, hHp1, hFp1, hM1⟩ := qSeg1S_exec stk (offs.headD 0) c
    obtain ⟨_, _, _, _, _, _, -⟩ := hFP0
    subst hc₁
    have hfp : (gHead c).data.regs regFp = c.data.regs regFp := by
      rw [hKp _ hKeepFp, hFp1]
    have hhp' : (gHead c).data.regs regHp = c.data.regs regHp + stk := by
      rw [hhp, hHp1]
    have hcC : (gHead c).data.regs regC =
        c.data.regs regHp + stk + (packBits w (qEnc I g x)).length := by
      rw [hcur, hC1, hwslen]
    have hqfp := hne (gHead c) a regFp (by decide)
    have hqhp := hne (gHead c) a regHp (by decide)
    have hqC := hne (gHead c) a regC (by decide)
    have h1 := hLa a ha
    have h2 := hbsL a ha
    have h3 := hmD h2
    have h4 : (packBits w (qEnc I g x)).length ≤ tS x := by rw [← hwslen]; exact hwsl
    refine ⟨?_, ?_⟩
    · dsimp only [FrameDiscipline]
      refine ⟨by rw [hTfp, hqfp, hfp], ?_, ?_, ?_, ?_⟩
      · rw [hqhp, hhp'] at hTle; omega
      · rw [hqC, hcC] at hTle'; rw [hY]; dsimp only [Y1]; omega
      · rw [hqfp, hfp] at hTR; exact hTR
      · intro i hi hne'
        have hi' : i ≠ c.data.regs regFp + dst := by omega
        rw [hTbelow i (by rw [hqC, hcC]; omega) (by rw [hqfp, hfp]; exact hi')]
        show writeWords _ _ _ i = _
        rw [writeWords_below _ _ _ (by rw [hcC]; omega),
          hBelow i (by rw [hC1]; omega), hM1]
    · exact mem_gsupp_query A g x a ha
  · rw [hY]; dsimp only [Y1]; omega

end StackSer

section ActiveAndHonest

open _root_.MainSecurity (BitCodec LawfulBitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr
  RAMBinOp RAMCond Fits wordsFor packBits writeWords unpackWords natToBits ShortAns ShortAnsAt
  ansBudgetSum)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface SigCodec AtomicSort AtomicSymOp AtomicGroupOp
  AtomicSpqrKemOp AtomicCurveCheckOp AtomicPqxdhOp atomicSig atomicPureOps atomicE2EOps PK PtT B PB
  PU32 U32 U64 BV128 BV256 BV512 PlainT GhostStT FinT bundleT bundleOfV hdrT hdrOfV drKeyT drKeyOfV
  dhSecretsT sidT sidOfV keyIndQT keyIndQdec keyIndRT keyIndRdec recvResultT recvResultDec
  recvResultEnc boolToParty E2EKeyIndTag E2ESessionTag e2eKeyIndTargetIface e2eSessionTargetIface)
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (GhostState)
open CryptoVerification.E2E (Bytes bhModelSmDefault)
open CryptoVerification.E2E.RAM (MPrimG SessG ModelPrimArgs primDflt modelDflt)
open CryptoVerification.E2E.Abstract (ModelPrimBundle mprimAnsBudget sessPrimAnsBudget
  sessionAnsSlack sessionGameAnsBound sessionIOBound)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndQuery KeyIndResponse KeyIndState
  Primitives Setup keyIndSpec primSpec primImpl pqxdhKeyIndImpl1KeyReal pqxdhKeyIndImpl1KeyRo)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded keyIndAnsBudget primAnsBudget ramWireMin)
open SessionPrim (SessOp SessPrimQuery sessPrimSpec sessPrimImpl symOpList grpOpList spqrOpList
  curveOpList instBitCodecSessCod instInhabitedSessCod instInhabitedSessPrimRange
  instInhabitedPublicKey)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij ptag liftIface liftToQ liftAnsFwd withOpQ)
open Computational.Proofs.ReductionDsl.OpQuery.Iface (addRest)
open Computational.Proofs.ReductionDsl.OpQuerySess (symIn spqrIn symOut spqrOut symOutInv spqrOutInv
  symOutInv_symOut spqrOutInv_spqrOut noStbl)
open Computational.Proofs.ReductionDsl.OpQueryE2E (pqxdhQ primImpl_eq_pure_primAns)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (pqxdhRawEnc pqxdhRawDec pqxdhRawEnc_dec
  pqxdhRawEntry e2eRawTbl modelRawTbl e2eRest e2eIface e2ePrimBij e2eToP e2eAnsFwd e2eWireBij)
open Computational.Proofs.WordRAM.RamLib.Run (InR runIn runIn_out)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.RamLib.Instr (adv adv_pc goto goto_pc condHolds ramStep_bin
  ramStep_const ramStep_branch ramStep_jump)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots Repr ValFitsW
  wireSpec AnsPred)
open Computational.Proofs.WordRAM.Compile.SpecG (AnsBits)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT)
open Computational.Proofs.WordRAM.Compile.QueryG (regD regQ PrimOKC.mono_time)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN codeQueryN queryPrimOKN)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryW QueryL QueryR)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs loadSlot storeSlot)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (PrimW sp_storeSlot_regX)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rC rD rX navCode navCode_length_le
  fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.LenGuard (lenGuardOK runIn_next runIn_bin_fault
  runIn_halt)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow InstrsTouchedBelow
  BlockTouched)
open Computational.Proofs.WordRAM.Native.Code (wrConst_length cpFrameLen)
open Computational.Proofs.WordRAM.Native.Layout (Lay TagLay Frame layEnc layEncList encList
  encList_cons)
open Computational.Proofs.WordRAM.Native.LeafSpec (Frame.size)
open Computational.Proofs.WordRAM.Native.Des (ndes)
open Computational.Proofs.WordRAM.Native.DesCost (layK tagK ndesTD ndesTD_mono)
open Computational.Proofs.WordRAM.Native.BitsRdBase (wordsFor_le_self)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc pbLay)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (nwRegs_regC_regQ regX_ne_regHp keep_regFp)
open Computational.Proofs.WordRAM.Native.SerI (NSerI nserPrefixed nserUnit nserBool nserNat
  nserBase nserProd nserOpt nserSum nwSerCode nwSerCode_length SerKeepN serKeepN_regFp_regQ
  nwSer_serFOK)
open Computational.Proofs.WordRAM.Native.PqQuerySer (primW_codeQueryN sp_navCode sp_putBit
  sp_wrConst sp_wrConstSeq sp_wrBlob sp_wrNat sp_iteC)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (nserBranch nserBranchBits nserBranchTime
  nserBranch_len nserBranch_bits_inl nserBranch_bits_inr nserBranch_time_inl nserBranch_time_inr
  sp_nserBranch sp_nserPrefixed sp_nserSum)
open Computational.Proofs.WordRAM.Native.SessLay (aFrame sLay adm vector_bv8_length sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl sessCodTy sessCodLay sessCodIn
  sessCod_adm sessCodLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (regQ_ge13 tyFlat tyFlat_noTbl flatSer
  flatSer_bits flatTimeConst flatSer_time_le prefixedFlatSer prefixedFlatSer_bits
  prefixedFlatSer_time_le sessOpTagBits spqrOpFlat sessOpFlat sessDomTy sessDomIn sessDom_noTbl
  sessDom_bitCodec sessDomSer sessDomSer_bits encode_boolToParty layNoNatTag sessCod_noNatTag
  lawful_wireBij_domCodec)
open Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful (lawful_kindWire_domain
  lawful_prefixWire_domain)
open Computational.Proofs.WordRAM.Form1.Composition.WireBij (e2eSessionToQ e2eSessionAnsFwd)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface compKindBij)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (isNonHmacE2EOp e2eActiveTag
  prefixLiftIface prefixWireBij instBitCodecPrefixLiftDom stageOneModelImpl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (AnswersFitAt KeyIndStateShort
  SessionGhostShort encode_nat_len_eq encode_bool_len encode_option_none_len encode_bytes_len
  encode_bitvec_len encode_prod_len encode_publicKey_len
  primImpl_shortAnsAt sessPrimImpl_shortAnsAt mprim_shortAnsAt
  primTightAnsBudget sessPrimTightAnsBudget mprimTightBudget
  primImpl_tightShortAnsAt sessPrimImpl_tightShortAnsAt mprim_tightShortAnsAt
  answersFitAt_sum smResp_shortAns_sessionGameAnsBound
  shortAnsAt_singleOracleSigma_iff shortAnsAt_sigmaCodec_iff shortAnsAt_sessPrimSigma_iff
  shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)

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

theorem noTblLen_le_B {S : Sig} : ∀ (t : Ty S) (π : List Bool), noTblLen t π ≤ noTblLenB t π.length
  | .unit, _ | .tbl _, _ => le_rfl
  | .bool, π => by have := navCode_length_le π; simp only [noTblLen, noTblLenB]; omega
  | .nat, π => by have := navCode_length_le π; simp only [noTblLen, noTblLenB]; omega
  | .base _, π => by have := navCode_length_le π; simp only [noTblLen, noTblLenB]; omega
  | .opt t, π => by
      have hn := navCode_length_le π
      have ih := noTblLen_le_B t (π ++ [false])
      simp only [List.length_append, List.length_singleton] at ih
      simp only [noTblLen, noTblLenB]; omega
  | .prod t u, π => by
      have ih1 := noTblLen_le_B t (π ++ [false])
      have ih2 := noTblLen_le_B u (π ++ [true])
      simp only [List.length_append, List.length_singleton] at ih1 ih2
      simp only [noTblLen, noTblLenB]; omega
  | .sum t u, π => by
      have hn := navCode_length_le π
      have ih1 := noTblLen_le_B t (π ++ [true])
      have ih2 := noTblLen_le_B u (π ++ [true])
      simp only [List.length_append, List.length_singleton] at ih1 ih2
      simp only [noTblLen, noTblLenB]; omega
  | .list t, π => by
      have hn := navCode_length_le π
      have ih := noTblLen_le_B t []
      simp only [List.length_nil] at ih
      simp only [noTblLen, noTblLenB]; omega

theorem sessFlatSer_len_le_B {S : Sig} [SigCodec S] {w : Nat} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (ht : tyFlat t = true) (π : List Bool),
      (flatSer (w := w) h13 t ht π).len ≤ noTblLenB t π.length
  | .unit, _, _ => le_rfl
  | .bool, _, π => by have := navCode_length_le π; simp only [flatSer, nserBool, noTblLenB]; omega
  | .nat, _, π => by have := navCode_length_le π; simp only [flatSer, nserNat, noTblLenB]; omega
  | .base _, _, π => by have := navCode_length_le π; simp only [flatSer, nserBase, noTblLenB]; omega
  | .opt t, ht, π => by
      have hn := navCode_length_le π
      have ih := sessFlatSer_len_le_B (w := w) h13 t ht (π ++ [false])
      simp only [List.length_append, List.length_singleton] at ih
      simp only [flatSer, nserOpt, noTblLenB]; omega
  | .prod t u, ht, π => by
      obtain ⟨ht1, ht2⟩ := Bool.and_eq_true_iff.1 ht
      have ih1 := sessFlatSer_len_le_B (w := w) h13 t ht1 (π ++ [false])
      have ih2 := sessFlatSer_len_le_B (w := w) h13 u ht2 (π ++ [true])
      simp only [List.length_append, List.length_singleton] at ih1 ih2
      simp only [flatSer, nserProd, noTblLenB]; omega
  | .sum t u, ht, π => by
      obtain ⟨ht1, ht2⟩ := Bool.and_eq_true_iff.1 ht
      have hn := navCode_length_le π
      have ih1 := sessFlatSer_len_le_B (w := w) h13 t ht1 (π ++ [true])
      have ih2 := sessFlatSer_len_le_B (w := w) h13 u ht2 (π ++ [true])
      simp only [List.length_append, List.length_singleton] at ih1 ih2
      simp only [flatSer, nserSum, noTblLenB]; omega
  | .list _, ht, _ | .tbl _, ht, _ => Bool.noConfusion ht

/-- Depth-indexed upper bound on `noTblConst t π` and `flatTimeConst t π`. -/
@[expose] def noTblConstB {S : Sig} : Ty S → Nat → Nat
  | .unit, _ | .tbl _, _ => 0
  | .bool, d => 2 * d + 13
  | .nat, d => 2 * d + 42
  | .base _, d => 2 * d + 18
  | .opt t, d => 2 * d + 19 + noTblConstB t (d + 1)
  | .prod t u, d => noTblConstB t (d + 1) + noTblConstB u (d + 1)
  | .sum t u, d => 2 * d + 20 + max (noTblConstB t (d + 1)) (noTblConstB u (d + 1))
  | .list _, d => 2 * d + 27

theorem noTblConst_le_B {S : Sig} :
    ∀ (t : Ty S) (π : List Bool), noTblConst t π ≤ noTblConstB t π.length
  | .unit, _ | .tbl _, _ => le_rfl
  | .bool, π => by have := navCode_length_le π; simp only [noTblConst, noTblConstB]; omega
  | .nat, π => by have := navCode_length_le π; simp only [noTblConst, noTblConstB]; omega
  | .base _, π => by have := navCode_length_le π; simp only [noTblConst, noTblConstB]; omega
  | .opt t, π => by
      have hn := navCode_length_le π
      have ih := noTblConst_le_B t (π ++ [false])
      simp only [List.length_append, List.length_singleton] at ih
      simp only [noTblConst, noTblConstB]; omega
  | .prod t u, π => by
      have ih1 := noTblConst_le_B t (π ++ [false])
      have ih2 := noTblConst_le_B u (π ++ [true])
      simp only [List.length_append, List.length_singleton] at ih1 ih2
      simp only [noTblConst, noTblConstB]; omega
  | .sum t u, π => by
      have hn := navCode_length_le π
      have ih1 := noTblConst_le_B t (π ++ [true])
      have ih2 := noTblConst_le_B u (π ++ [true])
      simp only [List.length_append, List.length_singleton] at ih1 ih2
      simp only [noTblConst, noTblConstB]; omega
  | .list _, π => by have := navCode_length_le π; simp only [noTblConst, noTblConstB]; omega

theorem flatTimeConst_le_B {S : Sig} :
    ∀ (t : Ty S) (π : List Bool), flatTimeConst t π ≤ noTblConstB t π.length
  | .unit, _ | .tbl _, _ => le_rfl
  | .list _, _ => Nat.zero_le _
  | .bool, π => by have := navCode_length_le π; simp only [flatTimeConst, noTblConstB]; omega
  | .nat, π => by have := navCode_length_le π; simp only [flatTimeConst, noTblConstB]; omega
  | .base _, π => by have := navCode_length_le π; simp only [flatTimeConst, noTblConstB]; omega
  | .opt t, π => by
      have hn := navCode_length_le π
      have ih := flatTimeConst_le_B t (π ++ [false])
      simp only [List.length_append, List.length_singleton] at ih
      simp only [flatTimeConst, noTblConstB]; omega
  | .prod t u, π => by
      have ih1 := flatTimeConst_le_B t (π ++ [false])
      have ih2 := flatTimeConst_le_B u (π ++ [true])
      simp only [List.length_append, List.length_singleton] at ih1 ih2
      simp only [flatTimeConst, noTblConstB]; omega
  | .sum t u, π => by
      have hn := navCode_length_le π
      have ih1 := flatTimeConst_le_B t (π ++ [true])
      have ih2 := flatTimeConst_le_B u (π ++ [true])
      simp only [List.length_append, List.length_singleton] at ih1 ih2
      simp only [flatTimeConst, noTblConstB]; omega

private theorem flatMap_pair_len :
    ∀ bs : List Bool, (bs.flatMap fun b => [true, b]).length = 2 * bs.length
  | [] => rfl
  | _ :: bs => by simp [flatMap_pair_len bs]; omega

private theorem encode_nat_lt16_len {n : Nat} (hn : n < 16) :
    (BitCodec.encode n).length ≤ 10 := by
  have h1 : (BitCodec.encode n).length = 2 * (natToBits n).length + 2 := by
    change (((natToBits n).flatMap fun b => [true, b]) ++ [false, false]).length = _
    rw [List.length_append, flatMap_pair_len]; rfl
  have h2 : (natToBits n).length ≤ 4 := by
    interval_cases n <;> simp [natToBits]
  omega

private theorem nserBranch_len_le {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerI w enc lenR t (π ++ [true])) (B : NSerI w enc lenR u (π ++ [true]))
    {la lb : Nat} (ha : A.len ≤ la) (hb : B.len ≤ lb) :
    (nserBranch h13 A B).len ≤ 2 * π.length + 4 + la + lb := by
  have hn := navCode_length_le π
  rw [nserBranch_len]; omega

private theorem nserBranch_time_le {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    (A : NSerI w enc lenR t (π ++ [true])) (B : NSerI w enc lenR u (π ++ [true]))
    {ca cb : Nat}
    (ha : ∀ a, A.time a ≤ 48 * (A.bits a).length + ca)
    (hb : ∀ b, B.time b ≤ 48 * (B.bits b).length + cb)
    (v : (Ty.sum t u).denote) :
    (nserBranch h13 A B).time v ≤
      48 * ((nserBranch h13 A B).bits v).length + (2 * π.length + 4 + max ca cb) := by
  have hn := navCode_length_le π
  cases v with
  | inl a => have := ha a; simp only [nserBranch_time_inl, nserBranch_bits_inl]; omega
  | inr b => have := hb b; simp only [nserBranch_time_inr, nserBranch_bits_inr]; omega

/-- `SmallP N` for `SessQuerySer.flatSer` (which includes `.nat` via `nserNat`). -/
theorem sp_sessFlatSer {S : Sig} [SigCodec S] {w N : Nat} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : tyFlat t = true) (π : List Bool) (o : Nat),
      o + (flatSer (w := w) h13 t h π).len ≤ N →
      SmallP N ((flatSer (w := w) h13 t h π).code o)
  | .base _, _, π, o, ho => by
      simp only [flatSer, nserBase, smallP_append] at ho ⊢
      exact ⟨sp_navCode N π, trivial, sp_wrBlob lenR (by omega)⟩
  | .unit, _, _, _, _ => trivial
  | .bool, _, π, o, ho => by
      simp only [flatSer, nserBool, smallP_append] at ho ⊢
      exact ⟨sp_navCode N π, trivial, sp_putBit rC lenR false (by simpa using by omega)⟩
  | .nat, _, π, o, ho => by
      simp only [flatSer, nserNat, smallP_append] at ho ⊢
      exact ⟨sp_navCode N π, trivial, sp_wrNat lenR (by omega)⟩
  | .opt t, h, π, o, ho => by
      simp only [flatSer, nserOpt, smallP_append] at ho ⊢
      refine ⟨sp_navCode N π, sp_iteC (lE := 12 + (flatSer (w := w) h13 t h (π ++ [false])).len)
        (lT := 12)
        (by rw [List.length_append, wrConst_length,
          (flatSer (w := w) h13 t h (π ++ [false])).code_length])
        (wrConst_length _ _ _) (by omega) ?_ (sp_wrConst lenR false (by omega))⟩
      rw [smallP_append]
      exact ⟨sp_wrConst lenR true (by omega), sp_sessFlatSer h13 t h (π ++ [false]) _ (by omega)⟩
  | .prod t u, h, π, o, ho => by
      obtain ⟨ht, hu⟩ := Bool.and_eq_true_iff.1 h
      simp only [flatSer, nserProd, smallP_append] at ho ⊢
      exact ⟨sp_sessFlatSer h13 t ht (π ++ [false]) o (by omega),
        sp_sessFlatSer h13 u hu (π ++ [true]) _ (by omega)⟩
  | .sum t u, h, π, o, ho => by
      obtain ⟨ht, hu⟩ := Bool.and_eq_true_iff.1 h
      let A := flatSer (w := w) h13 t ht (π ++ [true])
      let B := flatSer (w := w) h13 u hu (π ++ [true])
      change o + (nserSum h13 A B).len ≤ N at ho
      change SmallP N ((nserSum h13 A B).code o)
      exact sp_nserSum h13 A B
        (sp_sessFlatSer h13 t ht (π ++ [true]))
        (sp_sessFlatSer h13 u hu (π ++ [true])) o ho
  | .list _, h, _, _, _ | .tbl _, h, _, _, _ => Bool.noConfusion h

theorem sp_sessPrefixedFlatSer {S : Sig} [SigCodec S] {w N : Nat} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (t : Ty S) (h : tyFlat t = true) (o : Nat)
    (ho : o + (prefixedFlatSer (w := w) h13 pre t h).len ≤ N) :
    SmallP N ((prefixedFlatSer (w := w) h13 pre t h).code o) := by
  simp only [prefixedFlatSer] at ho ⊢
  exact sp_nserPrefixed h13 pre (flatSer h13 t h []) o ho
    (sp_sessFlatSer h13 t h [] _ (by dsimp only [nserPrefixed] at ho; omega))

/-! ### 3.1 `AtomicPqxdhOp` query serializers (11 handshake ops, wire prefix `[false, false]`) -/

/-- Constructor index (`0..10`) of `AtomicPqxdhOp` in `SignalPqxdh.PrimQuery`. -/
@[expose] def opToPTagIdx : AtomicPqxdhOp → Nat
  | .x25519 => 0
  | .x25519Base => 1
  | .isCanonical => 2
  | .pow8 => 3
  | .sigPkGen => 4
  | .sigSign => 5
  | .sigVerify => 6
  | .kemKeyGen => 7
  | .kemEncaps => 8
  | .kemDecaps => 9
  | .hkdfDerive96 => 10

theorem pqxdhOpDom_tyFlat {ℓ : ℕ} {Pt : Type} (o : AtomicPqxdhOp) :
    tyFlat (AtomicPqxdhOp.dom ℓ Pt o) = true := by
  cases o <;> rfl

/-- Native query serializer for `AtomicPqxdhOp` preceded by prefix `pre`. -/
@[expose] def pqxdhOpDomSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (o : AtomicPqxdhOp) :
    NSerI w (aEnc ℓ Pt) lenR (AtomicPqxdhOp.dom ℓ Pt o) [] :=
  prefixedFlatSer h13 (pre ++ BitCodec.encode (opToPTagIdx o))
    (AtomicPqxdhOp.dom ℓ Pt o) (pqxdhOpDom_tyFlat o)

theorem pqxdhOpDomSer_bits {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (o : AtomicPqxdhOp)
    (x : (AtomicPqxdhOp.dom ℓ Pt o).denote) :
    (pqxdhOpDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o).bits x =
      pre ++ BitCodec.encode (pqxdhQ ℓ Pt o x) := by
  rw [pqxdhOpDomSer, prefixedFlatSer_bits, List.append_assoc]
  congr 1
  cases o with
  | x25519 =>
      exact (List.append_assoc (BitCodec.encode 0) (BitCodec.encode x.1) (BitCodec.encode x.2)).symm
  | x25519Base | isCanonical | pow8 | sigPkGen | kemKeyGen | hkdfDerive96 => rfl
  | sigSign =>
      show BitCodec.encode 5 ++
          (BitCodec.encode x.1 ++ (BitCodec.encode x.2.1 ++ BitCodec.encode x.2.2)) =
        ((BitCodec.encode 5 ++ BitCodec.encode x.1) ++ BitCodec.encode x.2.1) ++ BitCodec.encode x.2.2
      simp only [List.append_assoc]
  | sigVerify =>
      show BitCodec.encode 6 ++
          (BitCodec.encode x.1 ++ (BitCodec.encode x.2.1 ++ BitCodec.encode x.2.2)) =
        ((BitCodec.encode 6 ++ BitCodec.encode x.1) ++ BitCodec.encode x.2.1) ++ BitCodec.encode x.2.2
      simp only [List.append_assoc]
  | kemEncaps =>
      exact (List.append_assoc (BitCodec.encode 8) (BitCodec.encode x.1) (BitCodec.encode x.2)).symm
  | kemDecaps =>
      exact (List.append_assoc (BitCodec.encode 9) (BitCodec.encode x.1) (BitCodec.encode x.2)).symm

theorem sp_pqxdhOpDomSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w N : Nat} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (o : AtomicPqxdhOp) (off : Nat)
    (ho : off + (pqxdhOpDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o).len ≤ N) :
    SmallP N ((pqxdhOpDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o).code off) :=
  sp_sessPrefixedFlatSer h13 _ _ _ off ho

theorem pqxdhOpDomSer_len_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (o : AtomicPqxdhOp) :
    (pqxdhOpDomSer (ℓ := ℓ) (Pt := Pt) w h13 [false, false] o).len ≤ 300 := by
  have hi : (BitCodec.encode (opToPTagIdx o)).length ≤ 10 :=
    encode_nat_lt16_len (by cases o <;> decide)
  have hf := sessFlatSer_len_le_B (w := w) (S := atomicSig ℓ Pt) h13
    (AtomicPqxdhOp.dom ℓ Pt o) (pqxdhOpDom_tyFlat o) []
  have hb : noTblLenB (AtomicPqxdhOp.dom ℓ Pt o) 0 ≤ 150 := by
    cases o <;>
      { dsimp only [AtomicPqxdhOp.dom, PB, B, PK, PtT, PU32, U32, U64, BV128, BV256, BV512,
          noTblLenB]
        omega }
  simp only [pqxdhOpDomSer, prefixedFlatSer, nserPrefixed, List.length_append,
    List.length_cons, List.length_nil] at hf ⊢
  omega

theorem pqxdhOpDomSer_time_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (o : AtomicPqxdhOp)
    (x : (AtomicPqxdhOp.dom ℓ Pt o).denote) :
    (pqxdhOpDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o).time x ≤
      48 * ((pqxdhOpDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o).bits x).length + 200 := by
  have ht := prefixedFlatSer_time_le (w := w) h13 (pre ++ BitCodec.encode (opToPTagIdx o))
    (AtomicPqxdhOp.dom ℓ Pt o) (pqxdhOpDom_tyFlat o) x
  have hc1 := flatTimeConst_le_B (AtomicPqxdhOp.dom ℓ Pt o) []
  have hc2 : noTblConstB (AtomicPqxdhOp.dom ℓ Pt o) 0 ≤ 200 := by
    cases o <;>
      { dsimp only [AtomicPqxdhOp.dom, PB, B, PK, PtT, PU32, U32, U64, BV128, BV256, BV512,
          noTblConstB]
        omega }
  exact le_trans ht (by rw [pqxdhOpDomSer]; simp only [List.length_nil] at hc1; omega)

/-! ### 3.2 Non-HMAC `SessOp` query serializers (25 flat + `.spqrChainAddEpoch` via `noTblSer`) -/

/-- Predicate excluding parametric `.sym (.hmacSha256Op _)`. -/
@[expose] def isNonHmacSessOp : SessOp → Bool
  | .sym (.hmacSha256Op _) => false
  | _ => true

theorem sessOpTagBits_len_le (o : SessOp) (ho : isNonHmacSessOp o = true) :
    (sessOpTagBits o).length ≤ 20 := by
  have h0 := encode_nat_lt16_len (show (0 : Nat) < 16 by omega)
  have h1 := encode_nat_lt16_len (show (1 : Nat) < 16 by omega)
  have h2 := encode_nat_lt16_len (show (2 : Nat) < 16 by omega)
  have h3 := encode_nat_lt16_len (show (3 : Nat) < 16 by omega)
  have h4 := encode_nat_lt16_len (show (4 : Nat) < 16 by omega)
  have h5 := encode_nat_lt16_len (show (5 : Nat) < 16 by omega)
  have h6 := encode_nat_lt16_len (show (6 : Nat) < 16 by omega)
  rcases o with os | og | osp | _ | _ | oc | _
  · cases os with
    | hmacSha256Op _ => exact Bool.noConfusion ho
    | sessionKeyPairGen =>
        have hi := encode_nat_lt16_len (by decide : symOpList.idxOf .sessionKeyPairGen + 1 < 16)
        change (BitCodec.encode (0 : Nat) ++
          BitCodec.encode (symOpList.idxOf .sessionKeyPairGen + 1)).length ≤ 20
        rw [List.length_append]; omega
    | sessionRootCreateChain =>
        have hi := encode_nat_lt16_len
          (by decide : symOpList.idxOf .sessionRootCreateChain + 1 < 16)
        change (BitCodec.encode (0 : Nat) ++
          BitCodec.encode (symOpList.idxOf .sessionRootCreateChain + 1)).length ≤ 20
        rw [List.length_append]; omega
    | chainStep =>
        have hi := encode_nat_lt16_len (by decide : symOpList.idxOf .chainStep + 1 < 16)
        change (BitCodec.encode (0 : Nat) ++
          BitCodec.encode (symOpList.idxOf .chainStep + 1)).length ≤ 20
        rw [List.length_append]; omega
    | deriveMsgKeys =>
        have hi := encode_nat_lt16_len (by decide : symOpList.idxOf .deriveMsgKeys + 1 < 16)
        change (BitCodec.encode (0 : Nat) ++
          BitCodec.encode (symOpList.idxOf .deriveMsgKeys + 1)).length ≤ 20
        rw [List.length_append]; omega
    | aes256CbcEnc =>
        have hi := encode_nat_lt16_len (by decide : symOpList.idxOf .aes256CbcEnc + 1 < 16)
        change (BitCodec.encode (0 : Nat) ++
          BitCodec.encode (symOpList.idxOf .aes256CbcEnc + 1)).length ≤ 20
        rw [List.length_append]; omega
    | aes256CbcDec =>
        have hi := encode_nat_lt16_len (by decide : symOpList.idxOf .aes256CbcDec + 1 < 16)
        change (BitCodec.encode (0 : Nat) ++
          BitCodec.encode (symOpList.idxOf .aes256CbcDec + 1)).length ≤ 20
        rw [List.length_append]; omega
    | signalMsgEncode =>
        have hi := encode_nat_lt16_len (by decide : symOpList.idxOf .signalMsgEncode + 1 < 16)
        change (BitCodec.encode (0 : Nat) ++
          BitCodec.encode (symOpList.idxOf .signalMsgEncode + 1)).length ≤ 20
        rw [List.length_append]; omega
    | signalMsgVerifyMac =>
        have hi := encode_nat_lt16_len (by decide : symOpList.idxOf .signalMsgVerifyMac + 1 < 16)
        change (BitCodec.encode (0 : Nat) ++
          BitCodec.encode (symOpList.idxOf .signalMsgVerifyMac + 1)).length ≤ 20
        rw [List.length_append]; omega
    | aes256EncBlock =>
        have hi := encode_nat_lt16_len (by decide : symOpList.idxOf .aes256EncBlock + 1 < 16)
        change (BitCodec.encode (0 : Nat) ++
          BitCodec.encode (symOpList.idxOf .aes256EncBlock + 1)).length ≤ 20
        rw [List.length_append]; omega
    | aes256DecBlock =>
        have hi := encode_nat_lt16_len (by decide : symOpList.idxOf .aes256DecBlock + 1 < 16)
        change (BitCodec.encode (0 : Nat) ++
          BitCodec.encode (symOpList.idxOf .aes256DecBlock + 1)).length ≤ 20
        rw [List.length_append]; omega
  · have hi : grpOpList.idxOf og < 16 := by cases og <;> decide
    have hgi := encode_nat_lt16_len hi
    change (BitCodec.encode (1 : Nat) ++ BitCodec.encode (grpOpList.idxOf og)).length ≤ 20
    rw [List.length_append]; omega
  · have hi : spqrOpList.idxOf osp < 16 := by cases osp <;> decide
    have hsi := encode_nat_lt16_len hi
    change (BitCodec.encode (2 : Nat) ++ BitCodec.encode (spqrOpList.idxOf osp)).length ≤ 20
    rw [List.length_append]; omega
  · change (BitCodec.encode (3 : Nat)).length ≤ 20; omega
  · change (BitCodec.encode (4 : Nat)).length ≤ 20; omega
  · have hi : curveOpList.idxOf oc < 16 := by cases oc <;> decide
    have hci := encode_nat_lt16_len hi
    change (BitCodec.encode (5 : Nat) ++ BitCodec.encode (curveOpList.idxOf oc)).length ≤ 20
    rw [List.length_append]; omega
  · change (BitCodec.encode (6 : Nat)).length ≤ 20; omega

theorem sessDomSer_len_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (o : SessOp) (ho : sessOpFlat o = true)
    (hnh : isNonHmacSessOp o = true) :
    (sessDomSer (ℓ := ℓ) (Pt := Pt) w h13 [false, true] o ho).len ≤ 1500 := by
  have htag := sessOpTagBits_len_le o hnh
  have hf := sessFlatSer_len_le_B (w := w) (S := atomicSig ℓ Pt) h13
    (sessDomTy ℓ Pt o) (Computational.Proofs.WordRAM.Native.SessQuerySer.sessDom_tyFlat o ho) []
  have hb : noTblLenB (sessDomTy ℓ Pt o) 0 ≤ 1200 := by
    rcases o with os | og | osp | _ | _ | oc | _
    · cases os <;> first | exact Bool.noConfusion hnh |
        (dsimp only [sessDomTy, AtomicSymOp.dom, PB, B, PK, PtT, PU32, U32, U64, BV128, BV256,
          BV512, PlainT, _root_.ReductionDsl.signalHdrT, noTblLenB]; omega)
    · cases og <;>
        (dsimp only [sessDomTy, AtomicGroupOp.dom, PB, B, PK, PtT, PU32, U32, U64, BV128, BV256,
          BV512, PlainT, noTblLenB]; omega)
    · cases osp <;> first | exact Bool.noConfusion ho |
        (dsimp only [sessDomTy, AtomicSpqrKemOp.dom, PB, B, PK, PtT, PU32, _root_.ReductionDsl.U8,
          U32, U64, BV128, BV256, BV512, PlainT, _root_.ReductionDsl.spqrParamsT,
          _root_.ReductionDsl.spqrVnT, _root_.ReductionDsl.spqrDirT,
          _root_.ReductionDsl.spqrPrevEntryT, _root_.ReductionDsl.spqrEpochLinkT,
          _root_.ReductionDsl.spqrChainT, noTblLenB]; omega)
    · dsimp only [sessDomTy, PtT, noTblLenB]; omega
    · dsimp only [sessDomTy, PK, noTblLenB]; omega
    · cases oc <;> dsimp only [sessDomTy, PK, B, noTblLenB] <;> omega
    · dsimp only [sessDomTy, noTblLenB]; omega
  simp only [sessDomSer, prefixedFlatSer, nserPrefixed, List.length_append,
    List.length_cons, List.length_nil] at hf ⊢
  omega

theorem sessDomSer_time_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (o : SessOp) (ho : sessOpFlat o = true)
    (hnh : isNonHmacSessOp o = true) (x : (sessDomTy ℓ Pt o).denote) :
    (sessDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o ho).time x ≤
      48 * ((sessDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o ho).bits x).length + 900 := by
  have ht := prefixedFlatSer_time_le (w := w) h13 (pre ++ sessOpTagBits o)
    (sessDomTy ℓ Pt o) (Computational.Proofs.WordRAM.Native.SessQuerySer.sessDom_tyFlat o ho) x
  have hc1 := flatTimeConst_le_B (sessDomTy ℓ Pt o) []
  have hc2 : noTblConstB (sessDomTy ℓ Pt o) 0 ≤ 900 := by
    rcases o with os | og | osp | _ | _ | oc | _
    · cases os <;> first | exact Bool.noConfusion hnh |
        (dsimp only [sessDomTy, AtomicSymOp.dom, PB, B, PK, PtT, PU32, U32, U64, BV128, BV256,
          BV512, PlainT, _root_.ReductionDsl.signalHdrT, noTblConstB]; omega)
    · cases og <;>
        (dsimp only [sessDomTy, AtomicGroupOp.dom, PB, B, PK, PtT, PU32, U32, U64, BV128, BV256,
          BV512, PlainT, noTblConstB]; omega)
    · cases osp <;> first | exact Bool.noConfusion ho |
        (dsimp only [sessDomTy, AtomicSpqrKemOp.dom, PB, B, PK, PtT, PU32, _root_.ReductionDsl.U8,
          U32, U64, BV128, BV256, BV512, PlainT, _root_.ReductionDsl.spqrParamsT,
          _root_.ReductionDsl.spqrVnT, _root_.ReductionDsl.spqrDirT,
          _root_.ReductionDsl.spqrPrevEntryT, _root_.ReductionDsl.spqrEpochLinkT,
          _root_.ReductionDsl.spqrChainT, noTblConstB]; omega)
    · dsimp only [sessDomTy, PtT, noTblConstB]; omega
    · dsimp only [sessDomTy, PK, noTblConstB]; omega
    · cases oc <;> dsimp only [sessDomTy, PK, B, noTblConstB] <;> omega
    · dsimp only [sessDomTy, noTblConstB]; omega
  exact le_trans ht (by rw [sessDomSer]; simp only [List.length_nil] at hc1; omega)

/-- Stack-allocated `NSerS` serializer (`stk = 6`) for `.spqr .spqrChainAddEpoch`. -/
@[expose] def spqrAddEpochSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) :
    NSerS w (aEnc ℓ Pt) lenR (noTblStk (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)))
      (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)) [] :=
  nsersPrefixed h13 (pre ++ sessOpTagBits (.spqr .spqrChainAddEpoch))
    (noTblSer h13 (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch))
      (sessDom_noTbl (.spqr .spqrChainAddEpoch)) [])

theorem spqrAddEpochSer_bits {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (x : (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)).denote) :
    (spqrAddEpochSer (ℓ := ℓ) (Pt := Pt) w h13 pre).bits x =
      pre ++ BitCodec.encode
        (⟨.spqr .spqrChainAddEpoch, sessDomIn ℓ Pt (.spqr .spqrChainAddEpoch) x⟩ :
          SessPrimQuery ℓ Pt) := by
  dsimp only [spqrAddEpochSer, nsersPrefixed]
  rw [noTblSer_bits, sessDom_bitCodec, sessOpTagBits, List.append_assoc]
  rfl

theorem sp_spqrAddEpochSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w N : Nat} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (off : Nat)
    (h16 : 16 ≤ N)
    (hoff : off + (spqrAddEpochSer (ℓ := ℓ) (Pt := Pt) w h13 pre).len ≤ N) :
    SmallP N ((spqrAddEpochSer (ℓ := ℓ) (Pt := Pt) w h13 pre).code off) := by
  have hstk : noTblStk (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)) ≤ N := by
    dsimp only [sessDomTy, AtomicSpqrKemOp.dom, _root_.ReductionDsl.spqrChainT,
      _root_.ReductionDsl.spqrEpochLinkT, _root_.ReductionDsl.spqrDirT,
      _root_.ReductionDsl.spqrPrevEntryT, _root_.ReductionDsl.spqrParamsT, U32, U64, B, BV256,
      noTblStk]
    omega
  dsimp only [spqrAddEpochSer, nsersPrefixed] at hoff ⊢
  rw [noTblSer_len (w := w) h13] at hoff
  rw [smallP_append]
  exact ⟨sp_wrConstSeq lenR _ off (by omega),
    sp_noTblSer h13 (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch))
      (sessDom_noTbl (.spqr .spqrChainAddEpoch)) [] _ hstk (by omega)⟩

theorem spqrAddEpochSer_len_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) :
    (spqrAddEpochSer (ℓ := ℓ) (Pt := Pt) w h13 [false, true]).len ≤ 1800 := by
  have htag := sessOpTagBits_len_le (.spqr .spqrChainAddEpoch) rfl
  have h1 := noTblLen_le_B (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)) []
  have h2 : noTblLenB (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)) 0 ≤ 1500 := by
    dsimp only [sessDomTy, AtomicSpqrKemOp.dom, _root_.ReductionDsl.spqrChainT,
      _root_.ReductionDsl.spqrEpochLinkT, _root_.ReductionDsl.spqrDirT,
      _root_.ReductionDsl.spqrPrevEntryT, _root_.ReductionDsl.spqrParamsT, U32, U64, B, BV256,
      noTblLenB]
    omega
  dsimp only [spqrAddEpochSer, nsersPrefixed]
  rw [noTblSer_len (w := w) h13, List.length_append]
  simp only [List.length_cons, List.length_nil] at h1 ⊢
  omega

private theorem noTblTightSlope_base {S : Sig} (b : S.Base) :
    noTblTightSlope (S := S) (.base b) = 48 := rfl

private theorem noTblTightSlope_opt {S : Sig} (t : Ty S) :
    noTblTightSlope (.opt t) = noTblTightSlope t := rfl

private theorem noTblTightSlope_prod {S : Sig} (t u : Ty S) :
    noTblTightSlope (.prod t u) = max (noTblTightSlope t) (noTblTightSlope u) := rfl

private theorem noTblTightSlope_list_le {S : Sig} (t : Ty S) {s c : ℕ}
    (hs : noTblTightSlope t ≤ s) (hc : noTblConst t [] ≤ c) :
    noTblTightSlope (.list t) ≤
      max s ((s * minSerBits t + (c + 32) + minSerBits t) / (minSerBits t + 1)) := by
  unfold noTblTightSlope
  apply max_le
  · exact le_trans hs (Nat.le_max_left _ _)
  · refine le_trans (Nat.div_le_div_right ?_) (Nat.le_max_right _ _)
    have hm := Nat.mul_le_mul_right (minSerBits t) hs
    omega

theorem spqrAddEpochSer_time_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (x : (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)).denote) :
    (spqrAddEpochSer (ℓ := ℓ) (Pt := Pt) w h13 pre).time x ≤
      160 * ((spqrAddEpochSer (ℓ := ℓ) (Pt := Pt) w h13 pre).bits x).length + 2500 := by
  have ht := noTblSer_time_le_tight (w := w) h13 (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch))
    (sessDom_noTbl (.spqr .spqrChainAddEpoch)) [] x
  have hc1 : noTblTightSlope (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)) ≤ 160 := by
    have cLink : noTblConst
        (_root_.ReductionDsl.spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)) ([] : List Bool) ≤ 275 := by
      have hB := noTblConst_le_B
        (_root_.ReductionDsl.spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)) ([] : List Bool)
      simp only [List.length_nil] at hB
      refine le_trans hB ?_
      dsimp only [_root_.ReductionDsl.spqrEpochLinkT, _root_.ReductionDsl.spqrDirT,
        _root_.ReductionDsl.spqrPrevEntryT, U32, B, BV256, noTblConstB]
      omega
    have cPrev : noTblConst
        (_root_.ReductionDsl.spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)) ([] : List Bool) ≤ 50 := by
      have hB := noTblConst_le_B
        (_root_.ReductionDsl.spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)) ([] : List Bool)
      simp only [List.length_nil] at hB
      refine le_trans hB ?_
      dsimp only [_root_.ReductionDsl.spqrPrevEntryT, U32, B, BV256, noTblConstB]
      omega
    have mPrev : minSerBits (_root_.ReductionDsl.spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)) = 0 := rfl
    have mLink : minSerBits (_root_.ReductionDsl.spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)) = 2 := rfl
    have sPrev : noTblTightSlope (_root_.ReductionDsl.spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)) ≤ 48 := by
      unfold _root_.ReductionDsl.spqrPrevEntryT U32 BV256
      simp only [noTblTightSlope_prod, noTblTightSlope_base]
      decide
    have sPrevList : noTblTightSlope
        (.list (_root_.ReductionDsl.spqrPrevEntryT (ℓ := ℓ) (Pt := Pt))) ≤ 82 :=
      le_trans (noTblTightSlope_list_le _ sPrev cPrev) (by rw [mPrev]; omega)
    have sDir : noTblTightSlope (_root_.ReductionDsl.spqrDirT (ℓ := ℓ) (Pt := Pt)) ≤ 82 := by
      unfold _root_.ReductionDsl.spqrDirT U32 B
      simp only [noTblTightSlope_prod, noTblTightSlope_base]
      omega
    have sLink : noTblTightSlope (_root_.ReductionDsl.spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)) ≤ 82 := by
      unfold _root_.ReductionDsl.spqrEpochLinkT
      simp only [noTblTightSlope_prod, noTblTightSlope_opt]
      exact max_le sDir sDir
    have sLinkList : noTblTightSlope
        (.list (_root_.ReductionDsl.spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))) ≤ 160 :=
      le_trans (noTblTightSlope_list_le _ sLink cLink) (by rw [mLink]; omega)
    have sParams : noTblTightSlope (_root_.ReductionDsl.spqrParamsT (ℓ := ℓ) (Pt := Pt)) ≤ 48 := by
      unfold _root_.ReductionDsl.spqrParamsT U32
      simp only [noTblTightSlope_prod, noTblTightSlope_base]
      decide
    have sChain : noTblTightSlope (_root_.ReductionDsl.spqrChainT (ℓ := ℓ) (Pt := Pt)) ≤ 160 := by
      unfold _root_.ReductionDsl.spqrChainT U32 U64 B
      simp only [noTblTightSlope_prod, noTblTightSlope_opt, noTblTightSlope_base]
      omega
    unfold sessDomTy AtomicSpqrKemOp.dom U32
    simp only [noTblTightSlope_prod, noTblTightSlope_opt, noTblTightSlope_base]
    omega
  have hc2 : noTblConst (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)) [] ≤ 2500 := by
    have hB := noTblConst_le_B (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)) []
    simp only [List.length_nil] at hB
    refine le_trans hB ?_
    dsimp only [sessDomTy, AtomicSpqrKemOp.dom, _root_.ReductionDsl.spqrChainT,
      _root_.ReductionDsl.spqrEpochLinkT, _root_.ReductionDsl.spqrDirT,
      _root_.ReductionDsl.spqrPrevEntryT, _root_.ReductionDsl.spqrParamsT, U32, U64, B, BV256,
      noTblConstB]
    omega
  dsimp only [spqrAddEpochSer, nsersPrefixed]
  simp only [List.length_append]
  have hmul := Nat.mul_le_mul_right
    (((noTblSer (w := w) h13 (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch))
      (sessDom_noTbl (.spqr .spqrChainAddEpoch)) []).bits x).length) hc1
  omega

/-! ### 3.3 `KeyIndQuery S` challenger serializer (`E2EKeyIndTag.keyInd`, `stk = 0`) -/

/-- Prefixed flat arm serializer over `atomicSig ℓ Pt`. -/
@[expose] def compIdxFlatArm {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (idx : Nat) (t : Ty (atomicSig ℓ Pt))
    (ht : tyFlat t = true) {π : List Bool} :
    NSerI w (aEnc ℓ Pt) lenR t π :=
  nserPrefixed h13 (pre ++ BitCodec.encode idx) (flatSer h13 t ht π)

theorem sp_compIdxFlatArm {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w N : Nat} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (idx : Nat) (t : Ty (atomicSig ℓ Pt))
    (ht : tyFlat t = true) {π : List Bool} (o : Nat)
    (ho : o + (compIdxFlatArm (ℓ := ℓ) (Pt := Pt) w h13 pre idx t ht (π := π)).len ≤ N) :
    SmallP N ((compIdxFlatArm (ℓ := ℓ) (Pt := Pt) w h13 pre idx t ht (π := π)).code o) := by
  simp only [compIdxFlatArm] at ho ⊢
  exact sp_nserPrefixed h13 _ _ o ho
    (sp_sessFlatSer h13 t ht π _ (by dsimp only [nserPrefixed] at ho; omega))

theorem compIdxFlatArm_len_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) {idx : Nat} (hidx : idx < 16)
    (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t = true) (π : List Bool) :
    (compIdxFlatArm (ℓ := ℓ) (Pt := Pt) w h13 pre idx t ht (π := π)).len ≤
      12 * pre.length + 120 + noTblLenB t π.length := by
  have hi := encode_nat_lt16_len hidx
  have hf := sessFlatSer_len_le_B (w := w) h13 t ht π
  simp only [compIdxFlatArm, nserPrefixed, List.length_append]
  omega

theorem compIdxFlatArm_time_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (idx : Nat) (t : Ty (atomicSig ℓ Pt))
    (ht : tyFlat t = true) (π : List Bool) (v : t.denote) :
    (compIdxFlatArm (ℓ := ℓ) (Pt := Pt) w h13 pre idx t ht (π := π)).time v ≤
      48 * ((compIdxFlatArm (ℓ := ℓ) (Pt := Pt) w h13 pre idx t ht (π := π)).bits v).length +
        noTblConstB t π.length := by
  have h := flatSer_time_le (w := w) h13 t ht π v
  have hb := flatTimeConst_le_B t π
  simp only [compIdxFlatArm, nserPrefixed, List.length_append]
  omega

theorem comp_tyFlat_bundle {ℓ : ℕ} {Pt : Type} :
    tyFlat (bundleT (ℓ := ℓ) (Pt := Pt)) = true := rfl

theorem comp_tyFlat_hdr {ℓ : ℕ} {Pt : Type} :
    tyFlat (hdrT (ℓ := ℓ) (Pt := Pt)) = true := rfl

/-- Native exact-bit serializer for `sidT S` (`SessionId S`) at path `π` with prefix `pre`. -/
@[expose] def sidChalSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (S : SignalPqxdh.Setup) (w : Nat)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (π : List Bool) :
    NSerI w (aEnc ℓ Pt) lenR (sidT (ℓ := ℓ) (Pt := Pt) S) π :=
  nserBranch h13
    (compIdxFlatArm w h13 pre 0 (.prod (FinT S.N_id) (FinT S.N_send_opk)) rfl)
    (nserBranch h13
      (compIdxFlatArm w h13 pre 1 (.prod (FinT S.N_id) (FinT S.N_send_no_opk)) rfl)
      (nserBranch h13
        (compIdxFlatArm w h13 pre 2
          (.prod (FinT S.N_id) (.prod (FinT S.N_recv) (FinT S.N_opk))) rfl)
        (compIdxFlatArm w h13 pre 3
          (.prod (FinT S.N_id) (.prod (FinT S.N_recv) (FinT S.N_no_opk))) rfl)))

theorem sidChalSer_bits {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (S : SignalPqxdh.Setup) (w : Nat)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (π : List Bool)
    (v : (sidT (ℓ := ℓ) (Pt := Pt) S).denote) :
    (sidChalSer (ℓ := ℓ) (Pt := Pt) S w h13 pre π).bits v =
      pre ++ BitCodec.encode (sidOfV (ℓ := ℓ) (Pt := Pt) v) := by
  rcases v with ⟨u, i⟩ | ⟨u, i⟩ | ⟨k, j, o⟩ | ⟨k, j, l⟩ <;>
    { delta SignalPqxdh.NativeCodecs.instBitCodecSessionId
      dsimp only [sidChalSer, nserBranch, nserBranchBits, compIdxFlatArm,
        nserPrefixed, sidOfV, flatSer, nserProd, nserNat, SignalPqxdh.NativeCodecs.enc]
      simp only [List.append_assoc]
      rfl }

theorem sp_sidChalSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (S : SignalPqxdh.Setup) {w N : Nat}
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (π : List Bool) (o : Nat)
    (ho : o + (sidChalSer (ℓ := ℓ) (Pt := Pt) S w h13 pre π).len ≤ N) :
    SmallP N ((sidChalSer (ℓ := ℓ) (Pt := Pt) S w h13 pre π).code o) := by
  unfold sidChalSer at ho ⊢
  exact sp_nserBranch h13 _ _ (sp_compIdxFlatArm h13 pre 0 _ rfl)
    (sp_nserBranch h13 _ _ (sp_compIdxFlatArm h13 pre 1 _ rfl)
      (sp_nserBranch h13 _ _ (sp_compIdxFlatArm h13 pre 2 _ rfl)
        (sp_compIdxFlatArm h13 pre 3 _ rfl))) o ho

theorem sidChalSer_len_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (S : SignalPqxdh.Setup) (w : Nat)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) {π : List Bool}
    (hπ : π.length ≤ 14) :
    (sidChalSer (ℓ := ℓ) (Pt := Pt) S w h13 pre π).len ≤ 48 * pre.length + 1600 := by
  unfold sidChalSer
  refine le_trans (nserBranch_len_le h13 _ _
    (compIdxFlatArm_len_le w h13 pre (by omega) _ rfl _)
    (nserBranch_len_le h13 _ _
      (compIdxFlatArm_len_le w h13 pre (by omega) _ rfl _)
      (nserBranch_len_le h13 _ _
        (compIdxFlatArm_len_le w h13 pre (by omega) _ rfl _)
        (compIdxFlatArm_len_le w h13 pre (by omega) _ rfl _)))) ?_
  simp only [List.length_append, List.length_singleton, FinT, noTblLenB]
  omega

theorem sidChalSer_time_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (S : SignalPqxdh.Setup) (w : Nat)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) {π : List Bool}
    (hπ : π.length ≤ 14) (v : (sidT (ℓ := ℓ) (Pt := Pt) S).denote) :
    (sidChalSer (ℓ := ℓ) (Pt := Pt) S w h13 pre π).time v ≤
      48 * ((sidChalSer (ℓ := ℓ) (Pt := Pt) S w h13 pre π).bits v).length + 400 := by
  unfold sidChalSer
  refine le_trans (nserBranch_time_le h13 _ _
    (compIdxFlatArm_time_le w h13 pre 0 _ rfl _)
    (nserBranch_time_le h13 _ _
      (compIdxFlatArm_time_le w h13 pre 1 _ rfl _)
      (nserBranch_time_le h13 _ _
        (compIdxFlatArm_time_le w h13 pre 2 _ rfl _)
        (compIdxFlatArm_time_le w h13 pre 3 _ rfl _))) v) ?_
  simp only [List.length_append, List.length_singleton, FinT, noTblConstB]
  omega

private theorem comp_bundle_flat_bits {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (ht : tyFlat (bundleT (ℓ := ℓ) (Pt := Pt)) = true)
    (π : List Bool) (v : (bundleT (ℓ := ℓ) (Pt := Pt)).denote) :
    (flatSer (w := w) h13 (bundleT (ℓ := ℓ) (Pt := Pt)) ht π).bits v =
      BitCodec.encode (bundleOfV (ℓ := ℓ) (Pt := Pt) v) := by
  rw [flatSer_bits]
  rcases v with ⟨ikB, spkId, spkB, spkSig, opkB?, pqspkId, pqspkB, pqspkSig⟩
  cases opkB? with
  | none =>
      delta SignalPqxdh.NativeCodecs.instBitCodecPreKeyBundleInput
      simp [bundleOfV, List.append_assoc]
  | some p =>
      rcases p with ⟨oid, opk⟩
      delta SignalPqxdh.NativeCodecs.instBitCodecPreKeyBundleInput
      simp [bundleOfV, List.append_assoc]

private theorem comp_hdr_flat_bits {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (ht : tyFlat (hdrT (ℓ := ℓ) (Pt := Pt)) = true)
    (π : List Bool) (v : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) :
    (flatSer (w := w) h13 (hdrT (ℓ := ℓ) (Pt := Pt)) ht π).bits v =
      BitCodec.encode (hdrOfV (ℓ := ℓ) (Pt := Pt) v) := by
  rw [flatSer_bits]
  rcases v with ⟨ikAPk, ekAPk, spkId, opkId?, pqspkId, kemCt⟩
  cases opkId? with
  | none =>
      delta SignalPqxdh.NativeCodecs.instBitCodecHandshakeHdr
      simp [hdrOfV, List.append_assoc]
  | some oid =>
      delta SignalPqxdh.NativeCodecs.instBitCodecHandshakeHdr
      simp [hdrOfV, List.append_assoc]

/-- Native exact-bit serializer for `keyIndQT S` (`KeyIndQuery S`) at root `[]` with prefix `pre`. -/
@[expose] def keyIndChalSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (S : SignalPqxdh.Setup) (w : Nat)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) :
    NSerI w (aEnc ℓ Pt) lenR (keyIndQT (ℓ := ℓ) (Pt := Pt) S) [] :=
  nserBranch h13
    (compIdxFlatArm w h13 pre 0 (FinT S.N_id) rfl)
    (nserBranch h13
      (compIdxFlatArm w h13 pre 1 (FinT S.N_id) rfl)
      (nserBranch h13
        (compIdxFlatArm w h13 pre 2 (.prod (FinT S.N_id) (FinT S.N_recv)) rfl)
        (nserBranch h13
          (compIdxFlatArm w h13 pre 3
            (.prod (FinT S.N_id) (.prod (FinT S.N_recv) (FinT S.N_opk))) rfl)
          (nserBranch h13
            (compIdxFlatArm w h13 pre 4
              (.prod (FinT S.N_id) (.prod (FinT S.N_send_opk) bundleT)) rfl)
            (nserBranch h13
              (compIdxFlatArm w h13 pre 5
                (.prod (FinT S.N_id) (.prod (FinT S.N_send_no_opk) bundleT)) rfl)
              (nserBranch h13
                (compIdxFlatArm w h13 pre 6
                  (.prod (FinT S.N_id) (.prod (FinT S.N_recv) (.prod (FinT S.N_opk) hdrT))) rfl)
                (nserBranch h13
                  (compIdxFlatArm w h13 pre 7
                    (.prod (FinT S.N_id) (.prod (FinT S.N_recv) (.prod (FinT S.N_no_opk) hdrT))) rfl)
                  (nserBranch h13
                    (sidChalSer S w h13 (pre ++ BitCodec.encode (8 : Nat)) _)
                    (nserBranch h13
                      (compIdxFlatArm w h13 pre 9 (PB 192) rfl)
                      (nserBranch h13
                        (compIdxFlatArm w h13 pre 10 .unit rfl)
                        (nserBranch h13
                          (sidChalSer S w h13 (pre ++ BitCodec.encode (11 : Nat)) _)
                          (nserBranch h13
                            (compIdxFlatArm w h13 pre 12 (PB 32) rfl)
                            (compIdxFlatArm w h13 pre 13
                              (.prod (FinT S.N_id) (FinT S.N_recv)) rfl)))))))))))))

theorem keyIndChalSer_bits {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (S : SignalPqxdh.Setup) (w : Nat)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (v : (keyIndQT (ℓ := ℓ) (Pt := Pt) S).denote) :
    (keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w h13 pre).bits v =
      pre ++ BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt) v) := by
  rcases v with u | u | ⟨u, j⟩ | ⟨u, j, o⟩ | ⟨u, i, b⟩ | ⟨u, i, b⟩ | ⟨k, j, o, h⟩ |
      ⟨k, j, l, h⟩ | sid | sec | ⟨⟩ | sid | sk | ⟨u, j⟩
  · delta SignalPqxdh.NativeCodecs.instBitCodecKeyIndQuery
    dsimp only [keyIndChalSer, nserBranch, nserBranchBits, compIdxFlatArm,
      nserPrefixed, keyIndQdec, flatSer, nserNat, SignalPqxdh.NativeCodecs.enc]
    simp only [List.append_assoc]; rfl
  · delta SignalPqxdh.NativeCodecs.instBitCodecKeyIndQuery
    dsimp only [keyIndChalSer, nserBranch, nserBranchBits, compIdxFlatArm,
      nserPrefixed, keyIndQdec, flatSer, nserNat, SignalPqxdh.NativeCodecs.enc]
    simp only [List.append_assoc]; rfl
  · delta SignalPqxdh.NativeCodecs.instBitCodecKeyIndQuery
    dsimp only [keyIndChalSer, nserBranch, nserBranchBits, compIdxFlatArm,
      nserPrefixed, keyIndQdec, flatSer, nserProd, nserNat, SignalPqxdh.NativeCodecs.enc]
    simp only [List.append_assoc]; rfl
  · delta SignalPqxdh.NativeCodecs.instBitCodecKeyIndQuery
    dsimp only [keyIndChalSer, nserBranch, nserBranchBits, compIdxFlatArm,
      nserPrefixed, keyIndQdec, flatSer, nserProd, nserNat, SignalPqxdh.NativeCodecs.enc]
    simp only [List.append_assoc]; rfl
  · delta SignalPqxdh.NativeCodecs.instBitCodecKeyIndQuery
    dsimp only [keyIndChalSer, nserBranch, nserBranchBits, compIdxFlatArm,
      nserPrefixed, keyIndQdec, SignalPqxdh.NativeCodecs.enc]
    change (pre ++ BitCodec.encode (4 : Nat)) ++
        (BitCodec.encode u ++ (BitCodec.encode i ++
          (flatSer h13 (bundleT (ℓ := ℓ) (Pt := Pt)) comp_tyFlat_bundle _).bits b)) = _
    rw [comp_bundle_flat_bits]
    simp only [List.append_assoc]
  · delta SignalPqxdh.NativeCodecs.instBitCodecKeyIndQuery
    dsimp only [keyIndChalSer, nserBranch, nserBranchBits, compIdxFlatArm,
      nserPrefixed, keyIndQdec, SignalPqxdh.NativeCodecs.enc]
    change (pre ++ BitCodec.encode (5 : Nat)) ++
        (BitCodec.encode u ++ (BitCodec.encode i ++
          (flatSer h13 (bundleT (ℓ := ℓ) (Pt := Pt)) comp_tyFlat_bundle _).bits b)) = _
    rw [comp_bundle_flat_bits]
    simp only [List.append_assoc]
  · delta SignalPqxdh.NativeCodecs.instBitCodecKeyIndQuery
    dsimp only [keyIndChalSer, nserBranch, nserBranchBits, compIdxFlatArm,
      nserPrefixed, keyIndQdec, SignalPqxdh.NativeCodecs.enc]
    change (pre ++ BitCodec.encode (6 : Nat)) ++
        (BitCodec.encode k ++ (BitCodec.encode j ++ (BitCodec.encode o ++
          (flatSer h13 (hdrT (ℓ := ℓ) (Pt := Pt)) comp_tyFlat_hdr _).bits h))) = _
    rw [comp_hdr_flat_bits]
    simp only [List.append_assoc]
  · delta SignalPqxdh.NativeCodecs.instBitCodecKeyIndQuery
    dsimp only [keyIndChalSer, nserBranch, nserBranchBits, compIdxFlatArm,
      nserPrefixed, keyIndQdec, SignalPqxdh.NativeCodecs.enc]
    change (pre ++ BitCodec.encode (7 : Nat)) ++
        (BitCodec.encode k ++ (BitCodec.encode j ++ (BitCodec.encode l ++
          (flatSer h13 (hdrT (ℓ := ℓ) (Pt := Pt)) comp_tyFlat_hdr _).bits h))) = _
    rw [comp_hdr_flat_bits]
    simp only [List.append_assoc]
  · delta SignalPqxdh.NativeCodecs.instBitCodecKeyIndQuery
    dsimp only [keyIndChalSer, nserBranch, nserBranchBits, keyIndQdec,
      SignalPqxdh.NativeCodecs.enc]
    rw [sidChalSer_bits, List.append_assoc]
  · delta SignalPqxdh.NativeCodecs.instBitCodecKeyIndQuery
    dsimp only [keyIndChalSer, nserBranch, nserBranchBits, compIdxFlatArm,
      nserPrefixed, keyIndQdec, flatSer, nserBase, sEnc, aEnc, SignalPqxdh.NativeCodecs.enc]
    simp only [List.append_assoc]
  · delta SignalPqxdh.NativeCodecs.instBitCodecKeyIndQuery
    dsimp only [keyIndChalSer, nserBranch, nserBranchBits, compIdxFlatArm,
      nserPrefixed, keyIndQdec, flatSer, nserUnit, SignalPqxdh.NativeCodecs.enc]
    simp only [List.append_nil]
  · delta SignalPqxdh.NativeCodecs.instBitCodecKeyIndQuery
    dsimp only [keyIndChalSer, nserBranch, nserBranchBits, keyIndQdec,
      SignalPqxdh.NativeCodecs.enc]
    rw [sidChalSer_bits, List.append_assoc]
  · delta SignalPqxdh.NativeCodecs.instBitCodecKeyIndQuery
    dsimp only [keyIndChalSer, nserBranch, nserBranchBits, compIdxFlatArm,
      nserPrefixed, keyIndQdec, flatSer, nserBase, sEnc, aEnc, SignalPqxdh.NativeCodecs.enc]
    simp only [List.append_assoc]
  · delta SignalPqxdh.NativeCodecs.instBitCodecKeyIndQuery
    dsimp only [keyIndChalSer, nserBranch, nserBranchBits, compIdxFlatArm,
      nserPrefixed, keyIndQdec, flatSer, nserProd, nserNat, SignalPqxdh.NativeCodecs.enc]
    simp only [List.append_assoc]; rfl

theorem sp_keyIndChalSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (S : SignalPqxdh.Setup) {w N : Nat}
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (o : Nat)
    (ho : o + (keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w h13 pre).len ≤ N) :
    SmallP N ((keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w h13 pre).code o) := by
  unfold keyIndChalSer at ho ⊢
  exact sp_nserBranch h13 _ _ (sp_compIdxFlatArm h13 pre 0 _ rfl)
    (sp_nserBranch h13 _ _ (sp_compIdxFlatArm h13 pre 1 _ rfl)
      (sp_nserBranch h13 _ _ (sp_compIdxFlatArm h13 pre 2 _ rfl)
        (sp_nserBranch h13 _ _ (sp_compIdxFlatArm h13 pre 3 _ rfl)
          (sp_nserBranch h13 _ _ (sp_compIdxFlatArm h13 pre 4 _ rfl)
            (sp_nserBranch h13 _ _ (sp_compIdxFlatArm h13 pre 5 _ rfl)
              (sp_nserBranch h13 _ _ (sp_compIdxFlatArm h13 pre 6 _ rfl)
                (sp_nserBranch h13 _ _ (sp_compIdxFlatArm h13 pre 7 _ rfl)
                  (sp_nserBranch h13 _ _ (sp_sidChalSer S h13 _ _)
                    (sp_nserBranch h13 _ _ (sp_compIdxFlatArm h13 pre 9 _ rfl)
                      (sp_nserBranch h13 _ _ (sp_compIdxFlatArm h13 pre 10 _ rfl)
                        (sp_nserBranch h13 _ _ (sp_sidChalSer S h13 _ _)
                          (sp_nserBranch h13 _ _ (sp_compIdxFlatArm h13 pre 12 _ rfl)
                            (sp_compIdxFlatArm h13 pre 13 _ rfl))))))))))))) o ho

theorem keyIndChalSer_len_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (S : SignalPqxdh.Setup) (w : Nat)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    (keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w h13 [true]).len ≤ 12000 := by
  unfold keyIndChalSer
  have e8 := encode_nat_lt16_len (show (8 : Nat) < 16 by omega)
  have e11 := encode_nat_lt16_len (show (11 : Nat) < 16 by omega)
  have a0 : (compIdxFlatArm (ℓ := ℓ) (Pt := Pt) w h13 [true] 0 (FinT S.N_id) rfl
      (π := [] ++ [true])).len ≤ 250 := by
    refine le_trans (compIdxFlatArm_len_le w h13 [true] (by omega) _ rfl _) ?_
    simp only [List.length_append, List.length_cons, List.length_nil, FinT, noTblLenB]; omega
  have a1 : (compIdxFlatArm (ℓ := ℓ) (Pt := Pt) w h13 [true] 1 (FinT S.N_id) rfl
      (π := [] ++ [true] ++ [true])).len ≤ 250 := by
    refine le_trans (compIdxFlatArm_len_le w h13 [true] (by omega) _ rfl _) ?_
    simp only [List.length_append, List.length_cons, List.length_nil, FinT, noTblLenB]; omega
  have a2 : (compIdxFlatArm (ℓ := ℓ) (Pt := Pt) w h13 [true] 2
      (.prod (FinT S.N_id) (FinT S.N_recv)) rfl
      (π := [] ++ [true] ++ [true] ++ [true])).len ≤ 350 := by
    refine le_trans (compIdxFlatArm_len_le w h13 [true] (by omega) _ rfl _) ?_
    simp only [List.length_append, List.length_cons, List.length_nil, FinT, noTblLenB]; omega
  have a3 : (compIdxFlatArm (ℓ := ℓ) (Pt := Pt) w h13 [true] 3
      (.prod (FinT S.N_id) (.prod (FinT S.N_recv) (FinT S.N_opk))) rfl
      (π := [] ++ [true] ++ [true] ++ [true] ++ [true])).len ≤ 450 := by
    refine le_trans (compIdxFlatArm_len_le w h13 [true] (by omega) _ rfl _) ?_
    simp only [List.length_append, List.length_cons, List.length_nil, FinT, noTblLenB]; omega
  have a4 : (compIdxFlatArm (ℓ := ℓ) (Pt := Pt) w h13 [true] 4
      (.prod (FinT S.N_id) (.prod (FinT S.N_send_opk) bundleT)) rfl
      (π := [] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true])).len ≤ 900 := by
    refine le_trans (compIdxFlatArm_len_le w h13 [true] (by omega) _ rfl _) ?_
    simp only [List.length_append, List.length_cons, List.length_nil, FinT, bundleT, PB, PK, PU32,
      B, noTblLenB]; omega
  have a5 : (compIdxFlatArm (ℓ := ℓ) (Pt := Pt) w h13 [true] 5
      (.prod (FinT S.N_id) (.prod (FinT S.N_send_no_opk) bundleT)) rfl
      (π := [] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true])).len ≤ 900 := by
    refine le_trans (compIdxFlatArm_len_le w h13 [true] (by omega) _ rfl _) ?_
    simp only [List.length_append, List.length_cons, List.length_nil, FinT, bundleT, PB, PK, PU32,
      B, noTblLenB]; omega
  have a6 : (compIdxFlatArm (ℓ := ℓ) (Pt := Pt) w h13 [true] 6
      (.prod (FinT S.N_id) (.prod (FinT S.N_recv) (.prod (FinT S.N_opk) hdrT))) rfl
      (π := [] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true])).len ≤ 900 := by
    refine le_trans (compIdxFlatArm_len_le w h13 [true] (by omega) _ rfl _) ?_
    simp only [List.length_append, List.length_cons, List.length_nil, FinT, hdrT, PB, PK, PU32,
      B, noTblLenB]; omega
  have a7 : (compIdxFlatArm (ℓ := ℓ) (Pt := Pt) w h13 [true] 7
      (.prod (FinT S.N_id) (.prod (FinT S.N_recv) (.prod (FinT S.N_no_opk) hdrT))) rfl
      (π := [] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true])).len ≤
      900 := by
    refine le_trans (compIdxFlatArm_len_le w h13 [true] (by omega) _ rfl _) ?_
    simp only [List.length_append, List.length_cons, List.length_nil, FinT, hdrT, PB, PK, PU32,
      B, noTblLenB]; omega
  have a9 : (compIdxFlatArm (ℓ := ℓ) (Pt := Pt) w h13 [true] 9 (PB 192) rfl
      (π := [] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++
        [true] ++ [true])).len ≤ 250 := by
    refine le_trans (compIdxFlatArm_len_le w h13 [true] (by omega) _ rfl _) ?_
    simp only [List.length_append, List.length_cons, List.length_nil, PB, noTblLenB]; omega
  have a10 : (compIdxFlatArm (ℓ := ℓ) (Pt := Pt) w h13 [true] 10 .unit rfl
      (π := [] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++
        [true] ++ [true] ++ [true])).len ≤ 200 := by
    refine le_trans (compIdxFlatArm_len_le w h13 [true] (by omega) _ rfl _) ?_
    simp only [List.length_append, List.length_cons, List.length_nil, noTblLenB]; omega
  have a12 : (compIdxFlatArm (ℓ := ℓ) (Pt := Pt) w h13 [true] 12 (PB 32) rfl
      (π := [] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++
        [true] ++ [true] ++ [true] ++ [true] ++ [true])).len ≤ 250 := by
    refine le_trans (compIdxFlatArm_len_le w h13 [true] (by omega) _ rfl _) ?_
    simp only [List.length_append, List.length_cons, List.length_nil, PB, noTblLenB]; omega
  have a13 : (compIdxFlatArm (ℓ := ℓ) (Pt := Pt) w h13 [true] 13
      (.prod (FinT S.N_id) (FinT S.N_recv)) rfl
      (π := [] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++
        [true] ++ [true] ++ [true] ++ [true] ++ [true])).len ≤ 350 := by
    refine le_trans (compIdxFlatArm_len_le w h13 [true] (by omega) _ rfl _) ?_
    simp only [List.length_append, List.length_cons, List.length_nil, FinT, noTblLenB]; omega
  have a8 : (sidChalSer (ℓ := ℓ) (Pt := Pt) S w h13 ([true] ++ BitCodec.encode (8 : Nat))
      ([] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++
        [true])).len ≤ 2200 := by
    refine le_trans (sidChalSer_len_le S w h13 _ (by decide)) ?_
    clear a0 a1 a2 a3 a4 a5 a6 a7
    simp only [List.length_append, List.length_cons, List.length_nil]
    generalize (BitCodec.encode (8 : Nat)).length = k8 at e8 ⊢
    omega
  have a11 : (sidChalSer (ℓ := ℓ) (Pt := Pt) S w h13 ([true] ++ BitCodec.encode (11 : Nat))
      ([] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++
        [true] ++ [true] ++ [true] ++ [true])).len ≤ 2200 := by
    refine le_trans (sidChalSer_len_le S w h13 _ (by decide)) ?_
    clear a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    simp only [List.length_append, List.length_cons, List.length_nil]
    generalize (BitCodec.encode (11 : Nat)).length = k11 at e11 ⊢
    omega
  refine le_trans (nserBranch_len_le (π := []) h13 _ _ a0
    (nserBranch_len_le h13 _ _ a1
      (nserBranch_len_le h13 _ _ a2
        (nserBranch_len_le h13 _ _ a3
          (nserBranch_len_le h13 _ _ a4
            (nserBranch_len_le h13 _ _ a5
              (nserBranch_len_le h13 _ _ a6
                (nserBranch_len_le h13 _ _ a7
                  (nserBranch_len_le h13 _ _ a8
                    (nserBranch_len_le h13 _ _ a9
                      (nserBranch_len_le h13 _ _ a10
                        (nserBranch_len_le h13 _ _ a11
                          (nserBranch_len_le h13 _ _ a12 a13))))))))))))) ?_
  clear e8 e11 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  have l0 : ([] : List Bool).length = 0 := rfl
  have l1 : ([] ++ [true]).length = 1 := rfl
  have l2 : ([] ++ [true] ++ [true]).length = 2 := rfl
  have l3 : ([] ++ [true] ++ [true] ++ [true]).length = 3 := rfl
  have l4 : ([] ++ [true] ++ [true] ++ [true] ++ [true]).length = 4 := rfl
  have l5 : ([] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true]).length = 5 := rfl
  have l6 : ([] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true]).length = 6 := rfl
  have l7 : ([] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true]).length = 7 := rfl
  have l8 : ([] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true]).length = 8 := rfl
  have l9 : ([] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true]).length = 9 := rfl
  have l10 : ([] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true]).length = 10 := rfl
  have l11 : ([] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true]).length = 11 := rfl
  have l12 : ([] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true] ++ [true]).length = 12 := rfl
  rw [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12]
  omega

theorem keyIndChalSer_time_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (S : SignalPqxdh.Setup) (w : Nat)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (v : (keyIndQT (ℓ := ℓ) (Pt := Pt) S).denote) :
    (keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w h13 pre).time v ≤
      48 * ((keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w h13 pre).bits v).length + 1200 := by
  unfold keyIndChalSer
  refine le_trans (nserBranch_time_le (π := []) h13 _ _
    (compIdxFlatArm_time_le w h13 pre 0 _ rfl _)
    (nserBranch_time_le h13 _ _
      (compIdxFlatArm_time_le w h13 pre 1 _ rfl _)
      (nserBranch_time_le h13 _ _
        (compIdxFlatArm_time_le w h13 pre 2 _ rfl _)
        (nserBranch_time_le h13 _ _
          (compIdxFlatArm_time_le w h13 pre 3 _ rfl _)
          (nserBranch_time_le h13 _ _
            (compIdxFlatArm_time_le w h13 pre 4 _ rfl _)
            (nserBranch_time_le h13 _ _
              (compIdxFlatArm_time_le w h13 pre 5 _ rfl _)
              (nserBranch_time_le h13 _ _
                (compIdxFlatArm_time_le w h13 pre 6 _ rfl _)
                (nserBranch_time_le h13 _ _
                  (compIdxFlatArm_time_le w h13 pre 7 _ rfl _)
                  (nserBranch_time_le h13 _ _
                    (sidChalSer_time_le S w h13 _ (by decide))
                    (nserBranch_time_le h13 _ _
                      (compIdxFlatArm_time_le w h13 pre 9 _ rfl _)
                      (nserBranch_time_le h13 _ _
                        (compIdxFlatArm_time_le w h13 pre 10 _ rfl _)
                        (nserBranch_time_le h13 _ _
                          (sidChalSer_time_le S w h13 _ (by decide))
                          (nserBranch_time_le h13 _ _
                            (compIdxFlatArm_time_le w h13 pre 12 _ rfl _)
                            (compIdxFlatArm_time_le w h13 pre 13 _ rfl _))))))))))))) v) ?_
  simp only [List.length_append, List.length_cons, List.length_nil]
  have hb1 : noTblConstB (bundleT (ℓ := ℓ) (Pt := Pt)) 7 ≤ 450 := by
    dsimp only [bundleT, PB, PK, PU32, B, noTblConstB]; omega
  have hb2 : noTblConstB (bundleT (ℓ := ℓ) (Pt := Pt)) 8 ≤ 450 := by
    dsimp only [bundleT, PB, PK, PU32, B, noTblConstB]; omega
  have hh1 : noTblConstB (hdrT (ℓ := ℓ) (Pt := Pt)) 10 ≤ 350 := by
    dsimp only [hdrT, PB, PK, PU32, B, noTblConstB]; omega
  have hh2 : noTblConstB (hdrT (ℓ := ℓ) (Pt := Pt)) 11 ≤ 350 := by
    dsimp only [hdrT, PB, PK, PU32, B, noTblConstB]; omega
  dsimp only [FinT, PB, noTblConstB]
  omega

/-! ### 3.4 `SessG ℓ` challenger serializer (`E2ESessionTag`, `stk = 0`) -/

@[expose] def e2eSessChalPrefix : E2ESessionTag → List Bool
  | .tr => [false, false, false, false]
  | .ch => [false, false, false, true]
  | .dl => [false, false, true]
  | .ij => [false, true]
  | .cr => [true]

theorem e2eSessDom_tyFlat {ℓ : ℕ} {Pt : Type} (g : E2ESessionTag) :
    tyFlat ((e2eSessionTargetIface ℓ Pt).dom g) = true := by
  cases g <;> rfl

@[expose] def e2eSessChalSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (g : E2ESessionTag) :
    NSerI w (aEnc ℓ Pt) lenR ((e2eSessionTargetIface ℓ Pt).dom g) [] :=
  prefixedFlatSer h13 (pre ++ e2eSessChalPrefix g) ((e2eSessionTargetIface ℓ Pt).dom g)
    (e2eSessDom_tyFlat g)

theorem e2eSessChalSer_bits {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (g : E2ESessionTag)
    (x : ((e2eSessionTargetIface ℓ Pt).dom g).denote) :
    (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g).bits x =
      pre ++ BitCodec.encode (e2eSessionToQ ℓ Pt g x : (SessG ℓ).Domain) := by
  rw [e2eSessChalSer, prefixedFlatSer_bits, List.append_assoc]
  congr 1
  rcases g with _ | _ | _ | _ | _
  · rcases x with ⟨p, m, r⟩
    change [false, false, false, false] ++
        (BitCodec.encode p ++ (BitCodec.encode m ++ BitCodec.encode r)) =
      [false, false, false, false] ++
        (BitCodec.encode (boolToParty p) ++ (BitCodec.encode m ++ BitCodec.encode r))
    rw [encode_boolToParty]
  · rcases x with ⟨p, m0, m1, r⟩
    change [false, false, false, true] ++
        (BitCodec.encode p ++ (BitCodec.encode m0 ++ (BitCodec.encode m1 ++ BitCodec.encode r))) =
      [false, false, false, true] ++
        (BitCodec.encode (boolToParty p) ++
          (BitCodec.encode m0 ++ (BitCodec.encode m1 ++ BitCodec.encode r)))
    rw [encode_boolToParty]
  · rcases x with ⟨p, c⟩
    change [false, false, true] ++ (BitCodec.encode p ++ BitCodec.encode c) =
      [false, false, true] ++ (BitCodec.encode (boolToParty p) ++ BitCodec.encode c)
    rw [encode_boolToParty]
  · rcases x with ⟨p, c⟩
    change [false, true] ++ (BitCodec.encode p ++ BitCodec.encode c) =
      [false, true] ++ (BitCodec.encode (boolToParty p) ++ BitCodec.encode c)
    rw [encode_boolToParty]
  · simpa [e2eSessChalPrefix, e2eSessionToQ] using (encode_boolToParty x).symm

theorem sp_e2eSessChalSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w N : Nat} {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (g : E2ESessionTag) (o : Nat)
    (ho : o + (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g).len ≤ N) :
    SmallP N ((e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g).code o) :=
  sp_sessPrefixedFlatSer h13 _ _ _ o ho

theorem e2eSessChalSer_len_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (g : E2ESessionTag) :
    (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w h13 [true] g).len ≤ 300 := by
  have hf := sessFlatSer_len_le_B (w := w) (S := atomicSig ℓ Pt) h13
    ((e2eSessionTargetIface ℓ Pt).dom g) (e2eSessDom_tyFlat g) []
  cases g <;>
    { simp only [e2eSessChalSer, prefixedFlatSer, nserPrefixed, e2eSessChalPrefix,
        e2eSessionTargetIface, PlainT, BV512, B, List.length_append, List.length_cons,
        List.length_nil, noTblLenB] at hf ⊢
      omega }

theorem e2eSessChalSer_time_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (g : E2ESessionTag)
    (x : ((e2eSessionTargetIface ℓ Pt).dom g).denote) :
    (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g).time x ≤
      48 * ((e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g).bits x).length + 200 := by
  have ht := prefixedFlatSer_time_le (w := w) h13 (pre ++ e2eSessChalPrefix g)
    ((e2eSessionTargetIface ℓ Pt).dom g) (e2eSessDom_tyFlat g) x
  have hc1 := flatTimeConst_le_B ((e2eSessionTargetIface ℓ Pt).dom g) []
  cases g <;>
    { rw [e2eSessChalSer]
      dsimp only [e2eSessionTargetIface, PlainT, BV512, B, List.length_nil, noTblConstB] at hc1 ht ⊢
      omega }

end ActiveQuerySer

/-! ## 4. Dynamic Zero-Touch Answer Guard & Assembled `QueryCode`s (`compKindIface`, `prefixLiftIface`) -/

section QueryAssembly

/-- Touched-address bound for `qSeg1S stk slot` (`Compile.Touched.Basic.InstrsTouchedBelow`). -/
theorem qSeg1S_instrsTouchedBelow {B : ℕ} (stk slot : ℕ) {c : RAMCfg numRegs}
    (hslot : c.data.regs regFp + slot < B) :
    InstrsTouchedBelow B (qSeg1S stk slot) c := by
  unfold qSeg1S
  rw [Computational.Proofs.WordRAM.Compile.Touched.Basic.instrsTouchedBelow_append]
  exact ⟨Computational.Proofs.WordRAM.Compile.Touched.Basic.loadSlot_instrsTouchedBelow
    regX regD slot (by decide) hslot, by simp [InstrsTouchedBelow,
      Computational.Proofs.WordRAM.Compile.Touched.Basic.InstrTouchedBelow]⟩

/-- **7-instruction zero-touching query-dynamic answer-length guard (`|bs| ≤ |encode q| + cap`):**
checks `outLen - qlen ≤ qlen + cap` (matching `ShortAnsAt` budgets of the form `|encode q| + cap`,
such as `sessPrimAnsBudget` on `aes256CbcEnc`/`aes256CbcDec`/`signalMsgEncode`) and halts with
`rD := 0; .halt rD rD` (`Finset.Ico 0 0 = ∅`) on over-budget answers. -/
@[expose] def dynLenGuardBlk (cap o : ℕ) : List (RAMInstr numRegs) :=
  [.bin .sub rD regT regQ,
   .const rX cap,
   .bin .add rX rX regQ,
   .branch (.lt rX rD) (o + 5),
   .jump (o + 7),
   .const rD 0,
   .halt rD rD]

theorem dynLenGuardBlk_length (cap o : ℕ) : (dynLenGuardBlk cap o).length = 7 := rfl

@[expose] def dynLenGuardExit (cap o : ℕ) (c : RAMCfg numRegs) : RAMCfg numRegs :=
  let c₁ := adv c (c.data.set rD (c.data.regs regT - c.data.regs regQ)) c.touched
  let c₂ := adv c₁ (c₁.data.set rX cap) c₁.touched
  let c₃ := adv c₂ (c₂.data.set rX (cap + c.data.regs regQ)) c₂.touched
  goto (goto c₃ (o + 4)) (o + 7)

private theorem dynLenGuardExit_regs (cap o : ℕ) (c : RAMCfg numRegs) (i : Fin numRegs)
    (hd : i ≠ rD) (hx : i ≠ rX) :
    (dynLenGuardExit cap o c).data.regs i = c.data.regs i := by
  simp [dynLenGuardExit, RAMData.set, Function.update_of_ne hd, Function.update_of_ne hx]

open Classical in
/-- `dynLenGuardBlk cap` satisfies `AGuardOKAt` (with `ext := cap` and `tG := fun _ => 6`) at any
tag `g` whose admissibility predicate is `ansLen x y ≤ |encode ⟨g, x⟩| + cap`. -/
theorem dynLenGuardOKAt {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w cap : ℕ} {M : RAMMacros} {A : AnsPred I} (_hw : 0 < w) (g : I.Tag)
    (ansLen : (I.dom g).denote → (I.cod g).denote → ℕ)
    (hA : ∀ x y, A g x y ↔
      ansLen x y ≤ (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length + cap)
    (hsplit : ∀ x y,
      (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)).length =
      (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length + ansLen x y)
    {p : RAMProgram numRegs} {o : ℕ} (hblk : BlockAt p o (dynLenGuardBlk cap o)) :
    AGuardOKAt w M cap A g p o 7 regQ regC regT (fun _ => 6) := by
  intro x y ι spec _ _
  refine ⟨dynLenGuardExit cap o, ⟨?_, ?_⟩⟩
  · rintro c ⟨hpc, ⟨hlen, -, -⟩, hq, hFext⟩ Tm hTm
    have h0 : p[c.pc]? = some (.bin .sub rD regT regQ) := by
      simpa [hpc, dynLenGuardBlk] using hblk 0 (by simp [dynLenGuardBlk])
    have h1 : p[c.pc + 1]? = some (.const rX cap) := by
      simpa [hpc, dynLenGuardBlk] using hblk 1 (by simp [dynLenGuardBlk])
    have h2 : p[c.pc + 1 + 1]? = some (.bin .add rX rX regQ) := by
      simpa [hpc, dynLenGuardBlk] using hblk 2 (by simp [dynLenGuardBlk])
    have h3 : p[c.pc + 1 + 1 + 1]? = some (.branch (.lt rX rD) (o + 5)) := by
      simpa [hpc, dynLenGuardBlk] using hblk 3 (by simp [dynLenGuardBlk])
    have h4 : p[o + 4]? = some (.jump (o + 7)) := by
      simpa [dynLenGuardBlk] using hblk 4 (by simp [dynLenGuardBlk])
    have h5 : p[o + 5]? = some (.const rD 0) := by
      simpa [dynLenGuardBlk] using hblk 5 (by simp [dynLenGuardBlk])
    have h6 : p[o + 5 + 1]? = some (.halt rD rD) := by
      simpa [dynLenGuardBlk] using hblk 6 (by simp [dynLenGuardBlk])
    have hd0 : c.data.regs regT - c.data.regs regQ = ansLen x y := by
      have := hsplit x y
      rw [hlen, hq]; omega
    have hFcap : Fits w cap := fits_mono hFext (by omega)
    have hFadd : Fits w (cap + c.data.regs regQ) := fits_mono hFext (by omega)
    have hF0 : Fits w 0 := Nat.two_pow_pos w
    simp only at hTm
    by_cases hfit : Fits w (RAMBinOp.sub.eval (c.data.regs regT) (c.data.regs regQ))
    · set c₁ := adv c (c.data.set rD (RAMBinOp.sub.eval (c.data.regs regT) (c.data.regs regQ)))
        c.touched
      set c₂ := adv c₁ (c₁.data.set rX cap) c₁.touched
      have hfitAdd : Fits w (RAMBinOp.add.eval (c₂.data.regs rX) (c₂.data.regs regQ)) := by
        simpa [c₂, c₁, RAMData.set, Function.update_of_ne (by decide : regQ ≠ rX),
          Function.update_of_ne (by decide : regQ ≠ rD), RAMBinOp.eval] using hFadd
      set c₃ := adv c₂ (c₂.data.set rX (RAMBinOp.add.eval (c₂.data.regs rX) (c₂.data.regs regQ)))
        c₂.touched
      rw [runIn_next (by simp only [InR]; omega) (by omega)
        (ramStep_bin w M p c .sub rD regT regQ h0 hfit) (by simp)]
      rw [runIn_next (by simp only [InR, c₁, adv_pc]; omega) (by simp [c₁]; omega)
        (ramStep_const w M p c₁ rX cap (by simpa [c₁] using h1) hFcap) (by simp)]
      rw [runIn_next (by simp only [InR, c₂, c₁, adv_pc]; omega) (by simp [c₂, c₁]; omega)
        (ramStep_bin w M p c₂ .add rX rX regQ (by simpa [c₂, c₁] using h2) hfitAdd) (by simp)]
      rw [runIn_next (by simp only [InR, c₃, c₂, c₁, adv_pc]; omega) (by simp [c₃, c₂, c₁]; omega)
        (ramStep_branch w M p c₃ _ (o + 5) (by simpa [c₃, c₂, c₁] using h3)) (by simp)]
      have hd0' : c.data.regs regT -
          (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length = ansLen x y := by
        rw [← hq]; exact hd0
      have hcnd : condHolds c₃ (.lt rX rD) =
          decide (cap + (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length <
            ansLen x y) := by
        simp [c₃, c₂, c₁, condHolds, RAMData.set, Function.update_of_ne (by decide : rD ≠ rX),
          Function.update_of_ne (by decide : regQ ≠ rX),
          Function.update_of_ne (by decide : regQ ≠ rD), RAMBinOp.eval, hq, hd0']
      change runIn w M p o (o + 7) Tm
        (goto c₃ (if condHolds c₃ (.lt rX rD) then o + 5 else c.pc + 1 + 1 + 1 + 1)) = _
      rw [hcnd]
      by_cases hAy : A g x y
      · have hle : ¬ (cap + (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length <
            ansLen x y) := by
          have := (hA x y).1 hAy; omega
        simp only [hle, decide_false, Bool.false_eq_true, ite_false, hAy, ite_true]
        rw [show c.pc + 1 + 1 + 1 + 1 = o + 4 by omega]
        rw [runIn_next (by simp only [InR, goto_pc]; omega) (by simp [c₃, c₂, c₁]; omega)
          (ramStep_jump w M p _ (o + 7) (by simpa using h4)) (by simp)]
        rw [runIn_out w M p _ _ _ _ (by simp only [InR, goto_pc]; omega)]
        rfl
      · have hlt : cap + (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length <
            ansLen x y := by
          have := mt (hA x y).2 hAy; omega
        simp only [hlt, decide_true, ite_true, hAy, ite_false]
        rw [runIn_next (by simp only [InR, goto_pc]; omega) (by simp [c₃, c₂, c₁]; omega)
          (ramStep_const w M p _ rD 0 (by simpa using h5) hF0) (by simp)]
        exact runIn_halt (by simp only [InR, adv_pc, goto_pc]; omega)
          (by simp [c₃, c₂, c₁]; omega) (by simpa using h6)
    · have hAy : ¬ A g x y := by
        intro hAy
        apply hfit
        have := (hA x y).1 hAy
        rw [← hq] at this
        simp only [RAMBinOp.eval, hd0]
        exact fits_mono hFext (by omega)
      simp only [hAy, ite_false]
      exact runIn_bin_fault (by simp only [InR]; omega) (by omega) h0 hfit
  · rintro c ⟨hpc, -⟩ c' hc'
    by_cases hAy : A g x y
    · simp only [hAy, ite_true, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'
      subst hc'
      refine ⟨⟨by simp [dynLenGuardExit], rfl, by simp [dynLenGuardExit],
        by simp [dynLenGuardExit, RAMData.set],
        dynLenGuardExit_regs cap o c regFp (by decide) (by decide),
        dynLenGuardExit_regs cap o c regHp (by decide) (by decide),
        dynLenGuardExit_regs cap o c regC (by decide) (by decide),
        dynLenGuardExit_regs cap o c regT (by decide) (by decide),
        dynLenGuardExit_regs cap o c regQ (by decide) (by decide)⟩,
        by simp [dynLenGuardExit]⟩
    · simp [hAy] at hc'

/-! ### 4.1 Exact sigma-split & answer-layout bridges on `MPrimG ℓ Pt + W` -/

/-- Answer-bit suffix of `MPrimG ℓ Pt = primSpec + sessPrimSpec ℓ Pt`. -/
@[expose] def mprimAnsEnc (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    (q : (MPrimG ℓ Pt).Domain) → (MPrimG ℓ Pt).Range q → List Bool
  | .inl pq, a => BitCodec.encode (α := primSpec pq) a
  | .inr sq, a => BitCodec.encode (α := SessOp.Cod ℓ Pt sq.1) a

/-- Answer-bit suffix on `MPrimG ℓ Pt + keyIndSpec S`. -/
@[expose] def kindWireAnsEnc (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    (q : (MPrimG ℓ Pt + keyIndSpec S).Domain) →
      (MPrimG ℓ Pt + keyIndSpec S).Range q → List Bool
  | .inl mq, a => mprimAnsEnc ℓ Pt mq a
  | .inr _, a => BitCodec.encode (α := KeyIndResponse) a

theorem kindWireSigma_split (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (q : (MPrimG ℓ Pt + keyIndSpec S).Domain) (a : (MPrimG ℓ Pt + keyIndSpec S).Range q) :
    BitCodec.encode (⟨q, a⟩ : Σ q' : (MPrimG ℓ Pt + keyIndSpec S).Domain,
        (MPrimG ℓ Pt + keyIndSpec S).Range q') =
      BitCodec.encode q ++ kindWireAnsEnc S ℓ Pt q a := by
  rcases q with (pq | sq) | kq <;> rfl

/-- Answer-bit suffix on `SessG ℓ`. -/
@[expose] def sessGAnsEnc (ℓ : ℕ) : (q : (SessG ℓ).Domain) → (SessG ℓ).Range q → List Bool
  | .inl (.inl (.inl (.inl _))), a => BitCodec.encode (α := Option Bytes) a
  | .inl (.inl (.inl (.inr _))), a => BitCodec.encode (α := Option Bytes) a
  | .inl (.inl (.inr _)), a => BitCodec.encode (α := Option (CryptoGames.SM.RecvResult (Plain ℓ))) a
  | .inl (.inr _), a => BitCodec.encode (α := Option (CryptoGames.SM.RecvResult (Plain ℓ))) a
  | .inr _, a => BitCodec.encode (α := Option (GhostState Bytes)) a

/-- Answer-bit suffix on `MPrimG ℓ Pt + SessG ℓ`. -/
@[expose] def prefixWireAnsEnc (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    (q : (MPrimG ℓ Pt + SessG ℓ).Domain) → (MPrimG ℓ Pt + SessG ℓ).Range q → List Bool
  | .inl mq, a => mprimAnsEnc ℓ Pt mq a
  | .inr sq, a => sessGAnsEnc ℓ sq a

theorem prefixWireSigma_split (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (q : (MPrimG ℓ Pt + SessG ℓ).Domain) (a : (MPrimG ℓ Pt + SessG ℓ).Range q) :
    BitCodec.encode (⟨q, a⟩ : Σ q' : (MPrimG ℓ Pt + SessG ℓ).Domain,
        (MPrimG ℓ Pt + SessG ℓ).Range q') =
      BitCodec.encode q ++ prefixWireAnsEnc ℓ Pt q a := by
  rcases q with (pq | sq) | ((((s | s) | s) | s) | s) <;> rfl

theorem compKindBij_sigma_split (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    (g : (compKindIface S ℓ Pt MP w hw).Tag)
    (x : ((compKindIface S ℓ Pt MP w hw).dom g).denote)
    (y : ((compKindIface S ℓ Pt MP w hw).cod g).denote) :
    let B := compKindBij S ℓ Pt MP w hw
    BitCodec.encode (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : (compKindIface S ℓ Pt MP w hw).Tag,
        ((compKindIface S ℓ Pt MP w hw).dom g').denote),
        (wireSpec (compKindIface S ℓ Pt MP w hw)).Range q) =
      BitCodec.encode (⟨g, x⟩ : Σ g' : (compKindIface S ℓ Pt MP w hw).Tag,
        ((compKindIface S ℓ Pt MP w hw).dom g').denote) ++
        kindWireAnsEnc S ℓ Pt (B.toQ g x) (B.ansFwd g x y) :=
  kindWireSigma_split S ℓ Pt _ _

theorem prefixWireBij_sigma_split (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (g : (prefixLiftIface ℓ Pt MP w hw0).Tag)
    (x : ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote)
    (y : ((prefixLiftIface ℓ Pt MP w hw0).cod g).denote) :
    let B := prefixWireBij ℓ Pt MP w hw0
    BitCodec.encode (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : (prefixLiftIface ℓ Pt MP w hw0).Tag,
        ((prefixLiftIface ℓ Pt MP w hw0).dom g').denote),
        (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Range q) =
      BitCodec.encode (⟨g, x⟩ : Σ g' : (prefixLiftIface ℓ Pt MP w hw0).Tag,
        ((prefixLiftIface ℓ Pt MP w hw0).dom g').denote) ++
        prefixWireAnsEnc ℓ Pt (B.toQ g x) (B.ansFwd g x y) :=
  prefixWireSigma_split ℓ Pt _ _

theorem shortAnsAt_kindWire_iff (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (b : (MPrimG ℓ Pt + keyIndSpec S).Domain → ℕ)
    (q : (MPrimG ℓ Pt + keyIndSpec S).Domain)
    (a : (MPrimG ℓ Pt + keyIndSpec S).Range q) :
    ShortAnsAt (MPrimG ℓ Pt + keyIndSpec S) b q a ↔ (kindWireAnsEnc S ℓ Pt q a).length ≤ b q := by
  unfold ShortAnsAt
  rw [kindWireSigma_split, List.length_append]
  omega

theorem shortAnsAt_prefixWire_iff (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (b : (MPrimG ℓ Pt + SessG ℓ).Domain → ℕ)
    (q : (MPrimG ℓ Pt + SessG ℓ).Domain)
    (a : (MPrimG ℓ Pt + SessG ℓ).Range q) :
    ShortAnsAt (MPrimG ℓ Pt + SessG ℓ) b q a ↔ (prefixWireAnsEnc ℓ Pt q a).length ≤ b q := by
  unfold ShortAnsAt
  rw [prefixWireSigma_split, List.length_append]
  omega

theorem pqxdhOp_adm (ℓ : ℕ) (Pt : Type) (o : AtomicPqxdhOp) :
    adm ℓ Pt (AtomicPqxdhOp.cod ℓ Pt o) = true := by
  cases o <;> rfl

theorem pqxdhOp_noNatTag (ℓ : ℕ) (Pt : Type) (o : AtomicPqxdhOp) :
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
    layEnc (aEnc ℓ Pt)
        (sLay ℓ Pt (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) (adm_noTbl _ rfl)) y =
      BitCodec.encode (y.map (recvResultDec (ℓ := ℓ) (Pt := Pt))) := by
  rw [sLay_layEnc]
  rcases y with _ | (_ | ⟨t, i, m?⟩) <;> rfl

theorem optRecvResult_valFitsW {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (y : (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))).denote)
    (hrr : rrFitsW w (y.map (recvResultDec (ℓ := ℓ) (Pt := Pt))))
    (hf : Fits w (BitCodec.encode (y.map (recvResultDec (ℓ := ℓ) (Pt := Pt)))).length) :
    ValFitsW w (aEnc ℓ Pt) (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) y := by
  rcases y with _ | (_ | ⟨t, i, _ | m⟩)
  · trivial
  · trivial
  · exact ⟨hrr.1, hrr.2, trivial⟩
  · refine ⟨hrr.1, hrr.2, ?_⟩
    change Fits w (aEnc ℓ Pt .plain m).length
    have hm : (aEnc ℓ Pt .plain m).length = 8 * ℓ := vector_bv8_length m
    have hm2 : (BitCodec.encode m).length = 8 * ℓ := vector_bv8_length m
    have hbs : (BitCodec.encode (some (CryptoGames.SM.RecvResult.accepted t i (some m)))).length =
        2 + ((BitCodec.encode t).length + ((BitCodec.encode i).length + (1 + 8 * ℓ))) := by
      change (true :: true :: (BitCodec.encode t ++ (BitCodec.encode i ++
          (true :: BitCodec.encode m)))).length = _
      simp only [List.length_cons, List.length_append, hm2]
      omega
    exact fits_mono hf (by dsimp only [Option.map, recvResultDec]; rw [hm, hbs]; omega)

/-! ### 4.2 Static `layFrameMax`, `ndesStaticLen`, `layK`, and `wordEnc` bounds -/

theorem sLayK_frameMax_le (ℓ kPt : ℕ) (Pt : Type) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl),
      layFrameMax (sLayK ℓ kPt Pt t h) ≤ max 512 (max kPt (8 * ℓ))
  | .unit, _ | .nat, _ => Nat.zero_le _
  | .bool, _ => le_trans (by decide : 1 ≤ 512) (Nat.le_max_left _ _)
  | .base b, _ => by
      cases b <;> simp only [sLayK, aFrameK, Option.getD, layFrameMax, frameMax]
      all_goals first
        | exact le_trans (by decide) (Nat.le_max_left _ _)
        | exact le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        | exact le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  | .opt t, h | .list t, h => by
      simp only [sLayK, layFrameMax]
      exact max_le (le_trans (by decide : 1 ≤ 512) (Nat.le_max_left _ _))
        (sLayK_frameMax_le ℓ kPt Pt t h)
  | .prod t u, h => by
      simp only [sLayK, layFrameMax]
      exact max_le (sLayK_frameMax_le ℓ kPt Pt t h.1) (sLayK_frameMax_le ℓ kPt Pt u h.2)
  | .sum t u, h => by
      simp only [sLayK, layFrameMax]
      exact max_le (le_trans (by decide : 1 ≤ 512) (Nat.le_max_left _ _))
        (max_le (sLayK_frameMax_le ℓ kPt Pt t h.1) (sLayK_frameMax_le ℓ kPt Pt u h.2))
  | .tbl _, h => h.elim

theorem keyIndRespLay_frameMax_le (ℓ : ℕ) (Pt : Type) :
    layFrameMax (keyIndRespLay ℓ Pt) ≤ 32 := by
  dsimp only [keyIndRespLay, keyIndRespChain, pbLay, bundleT, hdrT, drKeyT, dhSecretsT, PB, PU32,
    sLay, aFrame, Option.getD, layFrameMax, tagFrameMax, frameMax]
  decide

@[expose] def ndesStaticLenB {S : Sig} : Ty S → ℕ
  | .unit => 1
  | .bool => 17
  | .nat => 49
  | .base _ => 80
  | .opt t => 26 + ndesStaticLenB t
  | .prod t u => 9 + ndesStaticLenB t + ndesStaticLenB u
  | .sum t u => 36 + ndesStaticLenB t + ndesStaticLenB u
  | .list t => 64 + ndesStaticLenB t
  | .tbl _ => 0

theorem ndesStaticLen_sLayK_le (ℓ kPt : ℕ) (Pt : Type) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl),
      ndesStaticLen (sLayK ℓ kPt Pt t h) ≤ ndesStaticLenB t
  | .unit, _ | .bool, _ | .nat, _ => le_rfl
  | .base b, _ => by
      cases b <;>
        { dsimp only [sLayK, aFrameK, Option.getD, ndesStaticLen, cpFrameLen, ndesStaticLenB]
          omega }
  | .opt t, h => by
      have ih := ndesStaticLen_sLayK_le ℓ kPt Pt t h
      dsimp only [sLayK, ndesStaticLen, ndesStaticLenB]
      omega
  | .prod t u, h => by
      have ih1 := ndesStaticLen_sLayK_le ℓ kPt Pt t h.1
      have ih2 := ndesStaticLen_sLayK_le ℓ kPt Pt u h.2
      dsimp only [sLayK, ndesStaticLen, ndesStaticLenB]
      omega
  | .sum t u, h => by
      have ih1 := ndesStaticLen_sLayK_le ℓ kPt Pt t h.1
      have ih2 := ndesStaticLen_sLayK_le ℓ kPt Pt u h.2
      dsimp only [sLayK, ndesStaticLen, ndesStaticLenB]
      omega
  | .list t, h => by
      have ih := ndesStaticLen_sLayK_le ℓ kPt Pt t h
      dsimp only [sLayK, ndesStaticLen, ndesStaticLenB]
      omega
  | .tbl _, h => h.elim

theorem keyIndRespDesLen_le (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w) :
    keyIndRespDesLen ℓ w Pt hw4 ≤ 3600 := by
  unfold keyIndRespDesLen
  rw [ndes_len_eq_static]
  dsimp only [keyIndRespLay, keyIndRespChain, pbLay, bundleT, hdrT, drKeyT, dhSecretsT, PB, PU32,
    sLay, aFrame, Option.getD, ndesStaticLen, ntagStaticLen, cpFrameLen]
  decide

@[expose] def layKB {S : Sig} : Ty S → ℕ
  | .unit | .tbl _ => 1
  | .bool => 25
  | .nat => 33
  | .base _ => 147
  | .opt t => layKB t + 35
  | .list t => layKB t + 47
  | .prod t u => layKB t + layKB u + 12
  | .sum t u => layKB t + layKB u + 38

theorem layK_sLay_le (ℓ : ℕ) (Pt : Type) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl), layK (sLay ℓ Pt t h) ≤ layKB t
  | .unit, _ | .bool, _ | .nat, _ => le_rfl
  | .base b, _ => by
      cases b <;> dsimp only [sLay, aFrame, Option.getD, layK, Frame.size, layKB] <;> omega
  | .opt t, h => by
      have ih := layK_sLay_le ℓ Pt t h
      dsimp only [sLay, layK, layKB]
      omega
  | .list t, h => by
      have ih := layK_sLay_le ℓ Pt t h
      dsimp only [sLay, layK, layKB]
      omega
  | .prod t u, h => by
      have ih1 := layK_sLay_le ℓ Pt t h.1
      have ih2 := layK_sLay_le ℓ Pt u h.2
      dsimp only [sLay, layK, layKB]
      omega
  | .sum t u, h => by
      have ih1 := layK_sLay_le ℓ Pt t h.1
      have ih2 := layK_sLay_le ℓ Pt u h.2
      dsimp only [sLay, layK, layKB]
      omega
  | .tbl _, h => h.elim

theorem keyIndRespLay_layK_le (ℓ : ℕ) (Pt : Type) :
    layK (keyIndRespLay ℓ Pt) ≤ 10000 := by
  dsimp only [keyIndRespLay, keyIndRespChain, pbLay, bundleT, hdrT, drKeyT, dhSecretsT, PB, PU32,
    sLay, aFrame, Option.getD, layK, tagK, Frame.size]
  decide

/-- Minimum word count of `Ty.wordEnc` (0 only on all-`.unit` products, ≥ 1 otherwise). -/
@[expose] def minWordLen {S : Sig} : Ty S → ℕ
  | .unit | .tbl _ => 0
  | .prod t u => minWordLen t + minWordLen u
  | .base _ | .bool | .nat | .opt _ | .sum _ _ | .list _ => 1

/-- Every `.list` subtype in `t` has non-empty element `wordEnc` (`1 ≤ minWordLen elem`). -/
@[expose] def okListElems {S : Sig} : Ty S → Bool
  | .unit | .bool | .nat | .base _ | .tbl _ => true
  | .opt t => okListElems t
  | .prod t u | .sum t u => okListElems t && okListElems u
  | .list t => decide (1 ≤ minWordLen t) && okListElems t

private theorem le_wordsFor_mul_pos {w : ℕ} (hw : 0 < w) (n : ℕ) : n ≤ wordsFor w n * w := by
  unfold wordsFor
  simp only [show w ≠ 0 by omega, ↓reduceIte]
  have hmod := Nat.div_add_mod (n + w - 1) w
  rw [Nat.mul_comm] at hmod
  have hlt := Nat.mod_lt (n + w - 1) hw
  omega

/-- Exact telescoping bound `|(t.bitCodec h).encode v| ≤ 4 * |t.wordEnc w v| * w` for every
`t.NoTbl` with `okListElems t = true` (`0 < w`). -/
theorem bitCodec_encode_le_wordEnc {S : Sig} [SigCodec S] {w : ℕ} (hw : 0 < w) :
    ∀ (t : Ty S) (h : t.NoTbl), okListElems t = true → ∀ (v : t.denote),
      ((t.bitCodec h).encode v).length + (if 1 ≤ minWordLen t then 1 else 0) ≤
        4 * (t.wordEnc w v).length * w
  | .unit, _, _, _ => by simp [minWordLen, ReductionDsl.Ty.wordEnc]
  | .bool, _, _, _ => by
      change 1 + 1 ≤ 4 * 1 * w
      omega
  | .base b, _, _, v => by
      have hm := le_wordsFor_mul_pos hw ((SigCodec.codec b).encode v).length
      have hlen : ((Ty.base b : Ty S).wordEnc w v).length =
          wordsFor w ((SigCodec.codec b).encode v).length + 1 := by
        simp [ReductionDsl.Ty.wordEnc, Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_length hw]
      change ((SigCodec.codec b).encode v).length + 1 ≤ 4 * ((Ty.base b : Ty S).wordEnc w v).length * w
      rw [hlen]
      nlinarith
  | .nat, _, _, n => by
      have hm := le_wordsFor_mul_pos hw (natToBits n).length
      have henc : (((Ty.nat : Ty S).bitCodec trivial).encode n).length =
          2 * (natToBits n).length + 2 := encode_nat_len_eq n
      have hlen : ((Ty.nat : Ty S).wordEnc w n).length = wordsFor w (natToBits n).length + 1 := by
        simp [ReductionDsl.Ty.wordEnc, Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_length hw]
      change (((Ty.nat : Ty S).bitCodec trivial).encode n).length + 1 ≤
        4 * ((Ty.nat : Ty S).wordEnc w n).length * w
      rw [henc, hlen]
      nlinarith
  | .opt _, _, _, none => by
      change 1 + 1 ≤ 4 * 1 * w
      omega
  | .opt t, h, hok, some a => by
      have ih := bitCodec_encode_le_wordEnc hw t h hok a
      have h1 : (((Ty.opt t).bitCodec h).encode (some a)).length =
          1 + ((t.bitCodec h).encode a).length := by
        simp [ReductionDsl.Ty.bitCodec, BitCodec.encode]; omega
      have h2 : ((Ty.opt t).wordEnc w (some a)).length = 1 + (t.wordEnc w a).length := by
        simp [ReductionDsl.Ty.wordEnc]; omega
      have hif : (if 1 ≤ minWordLen (Ty.opt t) then 1 else 0) = 1 := rfl
      rw [hif, h1, h2]
      calc 1 + ((t.bitCodec h).encode a).length + 1
          ≤ ((t.bitCodec h).encode a).length + 4 * w := by omega
        _ ≤ 4 * (t.wordEnc w a).length * w + 4 * w := by omega
        _ = 4 * (1 + (t.wordEnc w a).length) * w := by ring
  | .sum t u, h, hok, .inl a => by
      have ih := bitCodec_encode_le_wordEnc hw t h.1 (Bool.and_eq_true_iff.1 hok).1 a
      have h1 : (((Ty.sum t u).bitCodec h).encode (.inl a)).length =
          1 + ((t.bitCodec h.1).encode a).length := by
        simp [ReductionDsl.Ty.bitCodec, BitCodec.encode]; omega
      have h2 : ((Ty.sum t u).wordEnc w (.inl a)).length = 1 + (t.wordEnc w a).length := by
        simp [ReductionDsl.Ty.wordEnc]; omega
      have hif : (if 1 ≤ minWordLen (Ty.sum t u) then 1 else 0) = 1 := rfl
      rw [hif, h1, h2]
      calc 1 + ((t.bitCodec h.1).encode a).length + 1
          ≤ ((t.bitCodec h.1).encode a).length + 4 * w := by omega
        _ ≤ 4 * (t.wordEnc w a).length * w + 4 * w := by omega
        _ = 4 * (1 + (t.wordEnc w a).length) * w := by ring
  | .sum t u, h, hok, .inr b => by
      have ih := bitCodec_encode_le_wordEnc hw u h.2 (Bool.and_eq_true_iff.1 hok).2 b
      have h1 : (((Ty.sum t u).bitCodec h).encode (.inr b)).length =
          1 + ((u.bitCodec h.2).encode b).length := by
        simp [ReductionDsl.Ty.bitCodec, BitCodec.encode]; omega
      have h2 : ((Ty.sum t u).wordEnc w (.inr b)).length = 1 + (u.wordEnc w b).length := by
        simp [ReductionDsl.Ty.wordEnc]; omega
      have hif : (if 1 ≤ minWordLen (Ty.sum t u) then 1 else 0) = 1 := rfl
      rw [hif, h1, h2]
      calc 1 + ((u.bitCodec h.2).encode b).length + 1
          ≤ ((u.bitCodec h.2).encode b).length + 4 * w := by omega
        _ ≤ 4 * (u.wordEnc w b).length * w + 4 * w := by omega
        _ = 4 * (1 + (u.wordEnc w b).length) * w := by ring
  | .prod t u, h, hok, v => by
      obtain ⟨hok1, hok2⟩ := Bool.and_eq_true_iff.1 hok
      have ih1 := bitCodec_encode_le_wordEnc hw t h.1 hok1 v.1
      have ih2 := bitCodec_encode_le_wordEnc hw u h.2 hok2 v.2
      have hm : (if 1 ≤ minWordLen t + minWordLen u then 1 else 0) ≤
          (if 1 ≤ minWordLen t then 1 else 0) + (if 1 ≤ minWordLen u then 1 else 0) := by
        split_ifs <;> omega
      have h1 : (((Ty.prod t u).bitCodec h).encode v).length =
          ((t.bitCodec h.1).encode v.1).length + ((u.bitCodec h.2).encode v.2).length := by
        simp [ReductionDsl.Ty.bitCodec, BitCodec.encode]
      have h2 : ((Ty.prod t u).wordEnc w v).length =
          (t.wordEnc w v.1).length + (u.wordEnc w v.2).length := by
        simp [ReductionDsl.Ty.wordEnc]
      dsimp only [minWordLen]
      rw [h1, h2]
      nlinarith
  | .list t, h, hok, l => by
      change t.NoTbl at h
      obtain ⟨hminB, hokT⟩ := Bool.and_eq_true_iff.1 hok
      have hmin : 1 ≤ minWordLen t := of_decide_eq_true hminB
      induction l with
      | nil =>
          change 1 + 1 ≤ 4 * 1 * w
          omega
      | cons a l ihl =>
          have iha := bitCodec_encode_le_wordEnc hw t h hokT a
          simp only [hmin, ↓reduceIte] at iha
          have h1 : (((Ty.list t).bitCodec h).encode (a :: l)).length =
              1 + ((t.bitCodec h).encode a).length + (((Ty.list t).bitCodec h).encode l).length := by
            change (true :: (((t.bitCodec h).encode a) ++ (((Ty.list t).bitCodec h).encode l))).length = _
            simp [List.length_append]
            omega
          have h2 : ((Ty.list t).wordEnc w (a :: l)).length + 1 =
              ((t.wordEnc w a).length + ((Ty.list t).wordEnc w l).length) + 1 := by
            simp [ReductionDsl.Ty.wordEnc, List.length_append]
            omega
          dsimp only [minWordLen, Nat.le_refl, ↓reduceIte] at ihl ⊢
          rw [h1]
          have h2' : ((Ty.list t).wordEnc w (a :: l)).length =
              (t.wordEnc w a).length + ((Ty.list t).wordEnc w l).length := by
            simp [ReductionDsl.Ty.wordEnc, List.length_append]
            omega
          rw [h2']
          nlinarith
  | .tbl _, h, _, _ => h.elim

/-! ### 4.3 Shared 37-op `MPrimG` primitive query helper + `compKindQueryCode` & `prefixLiftQueryCode` -/

/-- True on the 3 symmetric ops (`aes256CbcEnc`, `aes256CbcDec`, `signalMsgEncode`) whose
`sessPrimAnsBudget` has a query-linear `|encode q|` term. Every other `MPrimG` and `KeyInd` op has a
static `≤ 9 * ℓ + 2 ^ 23` answer budget. -/
@[expose] def isDynAnsE2EOp {ℓ : ℕ} {Pt : Type} {P : Primitives}
    {C : CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey} :
    (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op → Bool
  | .inr (.inr (.inl .aes256CbcEnc)) => true
  | .inr (.inr (.inl .aes256CbcDec)) => true
  | .inr (.inr (.inl .signalMsgEncode)) => true
  | _ => false

/-- True on `AtomicPqxdhOp.pow8` (`codT = PB 32`), which uses `wordBaseDesCode` at `2 ^ 17`. -/
@[expose] def isPow8E2EOp {ℓ : ℕ} {Pt : Type} {P : Primitives}
    {C : CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey} :
    (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op → Bool
  | .inr (.inr (.inr (.inr .pow8))) => true
  | _ => false

theorem isPow8E2EOp_eq_iff {ℓ : ℕ} {Pt : Type} {P : Primitives}
    {C : CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    (o : (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op) :
    isPow8E2EOp o = true ↔ o = .inr (.inr (.inr (.inr .pow8))) := by
  rcases o with _ | _ | _ | _ | op
  · constructor <;> rintro ⟨⟩
  · constructor <;> rintro ⟨⟩
  · constructor <;> rintro ⟨⟩
  · constructor <;> rintro ⟨⟩
  · cases op <;> (constructor <;> rintro ⟨⟩ <;> rfl)

/-- Tight per-op `zeroLenGuardBlk` answer-bit cap on `atomicE2EOps`, matching
`ShortAnsWitness.mprimTightBudget ℓ` op-for-op:
* `.pow8`: `2 ^ 17` (paired with `wordBaseDesCode`);
* `.kemKeyGen` / `.kemEncaps` / `.spqrV1InitOp` / `.kem768FromSeed` / `.kem768Encaps1` /
  `.kem768Encaps2`: `2 ^ 16`;
* `.aes256CbcEnc` / `.aes256CbcDec`: `9 * ℓ + 1024`;
* `.signalMsgEncode`: `18 * ℓ + 8192`;
* `.spqrNegotiateInit` / `.spqrBraidSend` / `.spqrBraidRecv`: `2 ^ 20`;
* `.spqrChainFromVn`: `2048`;
* `.spqrChainAddEpoch`: `6000000` (`≤ 2 ^ 23`);
* all remaining fixed-size `MPrimG` ops: `1024`. -/
@[expose] def e2eOpGuardCap (ℓ : ℕ) {Pt : Type} {P : Primitives}
    {C : CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey} :
    (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op → ℕ
  | .inr (.inr (.inr (.inr .pow8))) => 2 ^ 17
  | .inr (.inr (.inr (.inr .kemKeyGen))) | .inr (.inr (.inr (.inr .kemEncaps))) => 2 ^ 16
  | .inr (.inr (.inl .aes256CbcEnc)) | .inr (.inr (.inl .aes256CbcDec)) => 9 * ℓ + 1024
  | .inr (.inr (.inl .signalMsgEncode)) => 18 * ℓ + 8192
  | .inr (.inr (.inr (.inl .spqrNegotiateInit)))
  | .inr (.inr (.inr (.inl .spqrBraidSend)))
  | .inr (.inr (.inr (.inl .spqrBraidRecv))) => 2 ^ 20
  | .inr (.inr (.inr (.inl .spqrChainFromVn))) => 2048
  | .inr (.inr (.inr (.inl .spqrChainAddEpoch))) => 6000000
  | .inr (.inr (.inr (.inl .spqrV1InitOp)))
  | .inr (.inr (.inr (.inl .kem768FromSeed)))
  | .inr (.inr (.inr (.inl .kem768Encaps1)))
  | .inr (.inr (.inr (.inl .kem768Encaps2))) => 2 ^ 16
  | _ => 1024

/-- Raw `.query` write-buffer headroom (`ext`) on `atomicE2EOps`, dominating both `e2eOpGuardCap`
and `mprimAnsBudget ℓ` (with `qlen` slope `= 1` on `isDynAnsE2EOp` and `0` on all other ops). -/
@[expose] def e2eOpRawExt (ℓ : ℕ) {Pt : Type} {P : Primitives}
    {C : CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    (o : (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op) (qlen : ℕ) : ℕ :=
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

theorem e2eOpGuardCap_le_rawExt (ℓ : ℕ) {Pt : Type} {P : Primitives}
    {C : CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    (o : (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op) (qlen : ℕ) :
    e2eOpGuardCap ℓ o ≤ e2eOpRawExt ℓ o qlen := by
  rcases o with (_ | (_ | _)) | ((_ | _) | os | (osp | op))
  · simp [e2eOpGuardCap, e2eOpRawExt]
  · simp [e2eOpGuardCap, e2eOpRawExt]
  · simp [e2eOpGuardCap, e2eOpRawExt]
  · simp [e2eOpGuardCap, e2eOpRawExt]
  · simp [e2eOpGuardCap, e2eOpRawExt]
  · cases os <;> simp only [e2eOpGuardCap, e2eOpRawExt] <;> omega
  · cases osp <;> simp only [e2eOpGuardCap, e2eOpRawExt] <;> omega
  · cases op <;> simp only [e2eOpGuardCap, e2eOpRawExt] <;> omega

theorem one_zero_two_four_le_e2eOpGuardCap (ℓ : ℕ) {Pt : Type} {P : Primitives}
    {C : CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    (o : (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op) :
    1024 ≤ e2eOpGuardCap ℓ o := by
  rcases o with (_ | (_ | _)) | ((_ | _) | os | (osp | op))
  · simp [e2eOpGuardCap]
  · simp [e2eOpGuardCap]
  · simp [e2eOpGuardCap]
  · simp [e2eOpGuardCap]
  · simp [e2eOpGuardCap]
  · cases os <;> simp only [e2eOpGuardCap] <;> omega
  · cases osp <;> simp only [e2eOpGuardCap] <;> omega
  · cases op <;> simp only [e2eOpGuardCap] <;> omega

theorem e2eOpGuardCap_le_18ell_23 (ℓ : ℕ) {Pt : Type} {P : Primitives}
    {C : CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    (o : (atomicE2EOps ℓ (Pt := Pt) P C K decT encT).Op) :
    e2eOpGuardCap ℓ o ≤ 18 * ℓ + 2 ^ 23 := by
  rcases o with (_ | (_ | _)) | ((_ | _) | os | (osp | op))
  · simp [e2eOpGuardCap]
  · simp [e2eOpGuardCap]
  · simp [e2eOpGuardCap]
  · simp [e2eOpGuardCap]
  · simp [e2eOpGuardCap]
  · cases os <;> simp only [e2eOpGuardCap] <;> omega
  · cases osp <;> simp only [e2eOpGuardCap] <;> omega
  · cases op <;> simp only [e2eOpGuardCap] <;> omega

/-- Answer admissibility predicate on `compKindIface S ℓ Pt MP w hw`:
* on every active `MPrimG` op `o`, `ShortAnsAt` with tight per-op cap `e2eOpGuardCap ℓ o`;
* on `.keyInd`, `ShortAnsAt` with static `cap`;
* `True` on inactive tags. -/
@[expose] def compKindAnsPred (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) (cap : ℕ) :
    AnsPred (compKindIface S ℓ Pt MP w hw) :=
  let B := compKindBij S ℓ Pt MP w hw
  fun g x y =>
    match g, x, y with
    | .inl (.inl ⟨o, ho⟩), x, y =>
        isNonHmacE2EOp o = true →
          ShortAnsAt (MPrimG ℓ Pt + keyIndSpec S) (fun _ => e2eOpGuardCap ℓ o)
            (B.toQ (.inl (.inl ⟨o, ho⟩)) x) (B.ansFwd (.inl (.inl ⟨o, ho⟩)) x y)
    | .inl (.inr (.inl s)), _, _ => nomatch s
    | .inl (.inr (.inr .keyInd)), x, y =>
        ShortAnsAt (MPrimG ℓ Pt + keyIndSpec S) (fun _ => cap)
          (B.toQ (.inl (.inr (.inr .keyInd))) x) (B.ansFwd (.inl (.inr (.inr .keyInd))) x y)
    | .inr _, _, _ => True

/-- Answer admissibility predicate on `prefixLiftIface ℓ Pt MP w hw0`:
* on every active `MPrimG` op `o`, `ShortAnsAt` with tight per-op cap `e2eOpGuardCap ℓ o`;
* on `.tr` / `.ch` / `.cr`, `ShortAnsAt` with static `capS`;
* on `.dl` / `.ij`, `ShortAnsAt` with static `capS` plus `rrFitsW w` (`Fits w t ∧ Fits w i`);
* `True` on inactive tags. -/
@[expose] def prefixLiftAnsPred (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) (capM capS : ℕ) :
    AnsPred (prefixLiftIface ℓ Pt MP w hw0) :=
  let _ := capM
  let B := prefixWireBij ℓ Pt MP w hw0
  fun g x y =>
    match g, x, y with
    | .inl (.inl ⟨o, ho⟩), x, y =>
        isNonHmacE2EOp o = true →
          ShortAnsAt (MPrimG ℓ Pt + SessG ℓ) (fun _ => e2eOpGuardCap ℓ o)
            (B.toQ (.inl (.inl ⟨o, ho⟩)) x) (B.ansFwd (.inl (.inl ⟨o, ho⟩)) x y)
    | .inl (.inr (.inl s)), _, _ => nomatch s
    | .inl (.inr (.inr .tr)), x, y =>
        ShortAnsAt (MPrimG ℓ Pt + SessG ℓ) (fun _ => capS)
          (B.toQ (.inl (.inr (.inr .tr))) x) (B.ansFwd (.inl (.inr (.inr .tr))) x y)
    | .inl (.inr (.inr .ch)), x, y =>
        ShortAnsAt (MPrimG ℓ Pt + SessG ℓ) (fun _ => capS)
          (B.toQ (.inl (.inr (.inr .ch))) x) (B.ansFwd (.inl (.inr (.inr .ch))) x y)
    | .inl (.inr (.inr .cr)), x, y =>
        ShortAnsAt (MPrimG ℓ Pt + SessG ℓ) (fun _ => capS)
          (B.toQ (.inl (.inr (.inr .cr))) x) (B.ansFwd (.inl (.inr (.inr .cr))) x y)
    | .inl (.inr (.inr .dl)), x, y =>
        ShortAnsAt (MPrimG ℓ Pt + SessG ℓ) (fun _ => capS)
            (B.toQ (.inl (.inr (.inr .dl))) x) (B.ansFwd (.inl (.inr (.inr .dl))) x y) ∧
          rrFitsW w (y.map (recvResultDec (ℓ := ℓ) (Pt := Pt)))
    | .inl (.inr (.inr .ij)), x, y =>
        ShortAnsAt (MPrimG ℓ Pt + SessG ℓ) (fun _ => capS)
            (B.toQ (.inl (.inr (.inr .ij))) x) (B.ansFwd (.inl (.inr (.inr .ij))) x y) ∧
          rrFitsW w (y.map (recvResultDec (ℓ := ℓ) (Pt := Pt)))
    | .inr _, _, _ => True

/-- Per-tag `(stk, S0)` serializer bundle for an active `MPrimG` op `.inl (.inl ⟨o, ho⟩)` on
`e2eIface ℓ Pt W MP J` (`isNonHmacE2EOp o = true`). -/
@[expose] def e2eOpSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (_hnh : isNonHmacE2EOp o = true) :
    Σ stk : ℕ, NSerS w (aEnc ℓ Pt) regQ stk ((e2eIface ℓ Pt W MP J).dom (.inl (.inl ⟨o, ho⟩))) [] :=
  match o, ho with
  | .inl (.inl _), ho => Bool.noConfusion ho
  | .inl (.inr .decEncCheck), _ =>
      ⟨0, NSerS.ofNSerI (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true]
        (.curve .decEncCheck) rfl)⟩
  | .inl (.inr .checkRatchetKeyOnCurve), _ =>
      ⟨0, NSerS.ofNSerI (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true]
        (.curve .checkRatchetKeyOnCurve) rfl)⟩
  | .inr (.inl (.inl .ptEncPk)), _ =>
      ⟨0, NSerS.ofNSerI (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true] .ptEnc rfl)⟩
  | .inr (.inl (.inr .ptDecPk)), _ =>
      ⟨0, NSerS.ofNSerI (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true] .ptDec rfl)⟩
  | .inr (.inr (.inl os)), _ =>
      ⟨0, NSerS.ofNSerI (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true] (.sym os) rfl)⟩
  | .inr (.inr (.inr (.inl .spqrV1InitOp))), _ =>
      ⟨0, NSerS.ofNSerI (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true]
        (.spqr .spqrV1InitOp) rfl)⟩
  | .inr (.inr (.inr (.inl .spqrNegotiateInit))), _ =>
      ⟨0, NSerS.ofNSerI (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true]
        (.spqr .spqrNegotiateInit) rfl)⟩
  | .inr (.inr (.inr (.inl .spqrBraidSend))), _ =>
      ⟨0, NSerS.ofNSerI (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true]
        (.spqr .spqrBraidSend) rfl)⟩
  | .inr (.inr (.inr (.inl .spqrBraidRecv))), _ =>
      ⟨0, NSerS.ofNSerI (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true]
        (.spqr .spqrBraidRecv) rfl)⟩
  | .inr (.inr (.inr (.inl .spqrChainFromVn))), _ =>
      ⟨0, NSerS.ofNSerI (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true]
        (.spqr .spqrChainFromVn) rfl)⟩
  | .inr (.inr (.inr (.inl .spqrChainAddEpoch))), _ =>
      ⟨_, spqrAddEpochSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true]⟩
  | .inr (.inr (.inr (.inl .spqrChainNextKey))), _ =>
      ⟨0, NSerS.ofNSerI (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true]
        (.spqr .spqrChainNextKey) rfl)⟩
  | .inr (.inr (.inr (.inl .kem768FromSeed))), _ =>
      ⟨0, NSerS.ofNSerI (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true]
        (.spqr .kem768FromSeed) rfl)⟩
  | .inr (.inr (.inr (.inl .kem768Encaps1))), _ =>
      ⟨0, NSerS.ofNSerI (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true]
        (.spqr .kem768Encaps1) rfl)⟩
  | .inr (.inr (.inr (.inl .kem768Encaps2))), _ =>
      ⟨0, NSerS.ofNSerI (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true]
        (.spqr .kem768Encaps2) rfl)⟩
  | .inr (.inr (.inr (.inl .kem768Decaps))), _ =>
      ⟨0, NSerS.ofNSerI (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true]
        (.spqr .kem768Decaps) rfl)⟩
  | .inr (.inr (.inr (.inl .kem768ValidPk))), _ =>
      ⟨0, NSerS.ofNSerI (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true]
        (.spqr .kem768ValidPk) rfl)⟩
  | .inr (.inr (.inr (.inr op))), _ =>
      ⟨0, NSerS.ofNSerI (pqxdhOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, false] op)⟩

theorem e2eOpCod_adm {ℓ : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) :
    adm ℓ Pt ((e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩))) = true := by
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact Bool.noConfusion ho
  · rfl
  · rfl
  · rfl
  · rfl
  · exact sessCod_adm (.sym os)
  · exact sessCod_adm (.spqr osp)
  · exact pqxdhOp_adm ℓ Pt op

theorem e2eOpCod_noNatTag {ℓ : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) :
    layNoNatTag (sLay ℓ Pt ((e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩)))
      (adm_noTbl _ (e2eOpCod_adm MP J o ho))) = true := by
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact Bool.noConfusion ho
  · rfl
  · rfl
  · rfl
  · rfl
  · exact sessCod_noNatTag (.sym os)
  · exact sessCod_noNatTag (.spqr osp)
  · exact pqxdhOp_noNatTag ℓ Pt op

private theorem e2eOpSer_spqr_flat {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ)
    (osp : AtomicSpqrKemOp)
    (ho : (modelRawTbl ℓ Pt W MP (.inr (.inr (.inr (.inl osp))))).isSome = true)
    (hnh : isNonHmacE2EOp (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) (.inr (.inr (.inr (.inl osp)))) = true)
    (hf : sessOpFlat (.spqr osp) = true) :
    e2eOpSer MP J w (.inr (.inr (.inr (.inl osp)))) ho hnh =
      ⟨0, NSerS.ofNSerI (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true] (.spqr osp) hf)⟩ := by
  cases osp <;> first | exact Bool.noConfusion hf | rfl

theorem e2eOpSer_bits {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (BJ : WireBij W J) (w : ℕ)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (hnh : isNonHmacE2EOp o = true)
    (x : ((e2eIface ℓ Pt W MP J).dom (.inl (.inl ⟨o, ho⟩))).denote) :
    (e2eOpSer MP J w o ho hnh).2.bits x =
      BitCodec.encode ((e2eWireBij ℓ Pt W MP J BJ).toQ (.inl (.inl ⟨o, ho⟩)) x) := by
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

theorem e2eOpCod_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (BJ : WireBij W J)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt W MP o).isSome = true)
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

theorem e2eOpSer_stk_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (hnh : isNonHmacE2EOp o = true) :
    (e2eOpSer MP J w o ho hnh).1 ≤ 6 := by
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact Bool.noConfusion ho
  · exact Nat.zero_le 6
  · exact Nat.zero_le 6
  · exact Nat.zero_le 6
  · exact Nat.zero_le 6
  · exact Nat.zero_le 6
  · by_cases h : osp = .spqrChainAddEpoch
    · subst h
      dsimp only [e2eOpSer, sessDomTy, AtomicSpqrKemOp.dom, _root_.ReductionDsl.spqrChainT,
        _root_.ReductionDsl.spqrEpochLinkT, _root_.ReductionDsl.spqrDirT,
        _root_.ReductionDsl.spqrPrevEntryT, _root_.ReductionDsl.spqrParamsT, U32, U64, B, BV256,
        noTblStk]
      decide
    · have hf : sessOpFlat (.spqr osp) = true := by cases osp <;> first | exact absurd rfl h | rfl
      rw [e2eOpSer_spqr_flat MP J w osp ho hnh hf]; exact Nat.zero_le 6
  · exact Nat.zero_le 6

private theorem isNonHmacSessOp_sym {ℓ : ℕ} {Pt : Type} {P : Primitives}
    {C : CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    (os : AtomicSymOp)
    (h : isNonHmacE2EOp (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (.inr (.inr (.inl os))) = true) :
    isNonHmacSessOp (.sym os) = true := by
  cases os <;> cases h <;> rfl

theorem e2eOpSer_len_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (hnh : isNonHmacE2EOp o = true) :
    (e2eOpSer MP J w o ho hnh).2.len ≤ 1800 := by
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact Bool.noConfusion ho
  · exact le_trans (sessDomSer_len_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 (.curve .decEncCheck) rfl rfl) (by decide)
  · exact le_trans (sessDomSer_len_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 (.curve .checkRatchetKeyOnCurve) rfl rfl) (by decide)
  · exact le_trans (sessDomSer_len_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .ptEnc rfl rfl) (by decide)
  · exact le_trans (sessDomSer_len_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .ptDec rfl rfl) (by decide)
  · exact le_trans (sessDomSer_len_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 (.sym os) rfl (isNonHmacSessOp_sym os hnh)) (by decide)
  · by_cases h : osp = .spqrChainAddEpoch
    · subst h; exact spqrAddEpochSer_len_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13
    · have hf : sessOpFlat (.spqr osp) = true := by cases osp <;> first | exact absurd rfl h | rfl
      rw [e2eOpSer_spqr_flat MP J w osp ho hnh hf]
      exact le_trans (sessDomSer_len_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 (.spqr osp) hf rfl) (by decide)
  · exact le_trans (pqxdhOpDomSer_len_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 op) (by decide)

theorem sp_e2eOpSer {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) {w N : ℕ}
    (h16 : 16 ≤ N)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (hnh : isNonHmacE2EOp o = true)
    (off : ℕ) (hoff : off + (e2eOpSer MP J w o ho hnh).2.len ≤ N) :
    SmallP N ((e2eOpSer MP J w o ho hnh).2.code off) := by
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact Bool.noConfusion ho
  · exact sp_sessPrefixedFlatSer regQ_ge13 _ _ _ off hoff
  · exact sp_sessPrefixedFlatSer regQ_ge13 _ _ _ off hoff
  · exact sp_sessPrefixedFlatSer regQ_ge13 _ _ _ off hoff
  · exact sp_sessPrefixedFlatSer regQ_ge13 _ _ _ off hoff
  · exact sp_sessPrefixedFlatSer regQ_ge13 _ _ _ off hoff
  · by_cases h : osp = .spqrChainAddEpoch
    · subst h; exact sp_spqrAddEpochSer regQ_ge13 [false, true] off h16 hoff
    · have hf : sessOpFlat (.spqr osp) = true := by cases osp <;> first | exact absurd rfl h | rfl
      rw [e2eOpSer_spqr_flat MP J w osp ho hnh hf] at hoff ⊢
      exact sp_sessPrefixedFlatSer regQ_ge13 _ _ _ off hoff
  · exact sp_pqxdhOpDomSer regQ_ge13 [false, false] op off hoff

theorem e2eOpSer_time_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (hnh : isNonHmacE2EOp o = true)
    (x : ((e2eIface ℓ Pt W MP J).dom (.inl (.inl ⟨o, ho⟩))).denote) :
    (e2eOpSer MP J w o ho hnh).2.time x ≤
      160 * ((e2eOpSer MP J w o ho hnh).2.bits x).length + 2500 := by
  have hS : ∀ (so : SessOp) (hf : sessOpFlat so = true) (hns : isNonHmacSessOp so = true)
      (v : (sessDomTy ℓ Pt so).denote),
      (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true] so hf).time v ≤
        160 * ((sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true] so hf).bits v).length + 2500 :=
    fun so hf hns v => by
      have := sessDomSer_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true] so hf hns v; omega
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact Bool.noConfusion ho
  · exact hS (.curve .decEncCheck) rfl rfl x
  · exact hS (.curve .checkRatchetKeyOnCurve) rfl rfl x
  · exact hS .ptEnc rfl rfl x
  · exact hS .ptDec rfl rfl x
  · exact hS (.sym os) rfl (isNonHmacSessOp_sym os hnh) x
  · by_cases h : osp = .spqrChainAddEpoch
    · subst h; exact spqrAddEpochSer_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true] x
    · have hf : sessOpFlat (.spqr osp) = true := by cases osp <;> first | exact absurd rfl h | rfl
      rw [e2eOpSer_spqr_flat MP J w osp ho hnh hf]
      exact hS (.spqr osp) hf rfl x
  · have := pqxdhOpDomSer_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, false] op x
    change (pqxdhOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, false] op).time x ≤
      160 * ((pqxdhOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, false] op).bits x).length + 2500
    omega

theorem e2eOpSer_dyn_time_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (hnh : isNonHmacE2EOp o = true)
    (hdyn : isDynAnsE2EOp o = true)
    (x : ((e2eIface ℓ Pt W MP J).dom (.inl (.inl ⟨o, ho⟩))).denote) :
    (e2eOpSer MP J w o ho hnh).2.time x ≤
      48 * ((e2eOpSer MP J w o ho hnh).2.bits x).length + 900 := by
  rcases o with (_ | (_ | _)) | ((_ | _) | os | (_ | _)) <;>
    try exact Bool.noConfusion hdyn
  exact sessDomSer_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true] (.sym os) rfl
    (isNonHmacSessOp_sym os hnh) x

theorem e2eOpCod_desLen_le {ℓ kPt w : ℕ} {Pt : Type} [BitCodec Pt] {ιW : Type} {W : OracleSpec ιW}
    (hw : 0 < w) (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) :
    sLayKDesLen ℓ kPt w Pt hw ((e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩)))
      (adm_noTbl _ (e2eOpCod_adm MP J o ho)) ≤ 4000 := by
  unfold sLayKDesLen
  rw [ndes_len_eq_static]
  have hb := ndesStaticLen_sLayK_le ℓ kPt Pt ((e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩)))
    (adm_noTbl _ (e2eOpCod_adm MP J o ho))
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact Bool.noConfusion ho
  · dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get, atomicE2EOps,
      _root_.ReductionDsl.Ops.sum, _root_.ReductionDsl.atomicAdapterOps,
      _root_.ReductionDsl.atomicCurveCheckOps, modelRawTbl, e2eRawTbl, ndesStaticLenB] at hb ⊢
    omega
  · dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get, atomicE2EOps,
      _root_.ReductionDsl.Ops.sum, _root_.ReductionDsl.atomicAdapterOps,
      _root_.ReductionDsl.atomicCurveCheckOps, modelRawTbl, e2eRawTbl, ndesStaticLenB] at hb ⊢
    omega
  · dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get, atomicE2EOps,
      _root_.ReductionDsl.Ops.sum, _root_.ReductionDsl.atomicPtEncOps, modelRawTbl, e2eRawTbl,
      PK, B, ndesStaticLenB] at hb ⊢
    omega
  · dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get, atomicE2EOps,
      _root_.ReductionDsl.Ops.sum, _root_.ReductionDsl.atomicPtDecOps, modelRawTbl, e2eRawTbl,
      PtT, ndesStaticLenB] at hb ⊢
    omega
  · cases os <;> dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get,
      modelRawTbl, e2eRawTbl, AtomicSymOp.cod, PB, B, PK, PtT, PU32, U32, U64, BV128, BV256, BV512,
      PlainT, _root_.ReductionDsl.signalHdrT, ndesStaticLenB] at hb ⊢ <;> omega
  · cases osp <;> dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get,
      modelRawTbl, e2eRawTbl, AtomicSpqrKemOp.cod, PB, B, PK, PtT, PU32, _root_.ReductionDsl.U8,
      U32, U64, BV128, BV256, BV512, PlainT, _root_.ReductionDsl.spqrParamsT,
      _root_.ReductionDsl.spqrVnT, _root_.ReductionDsl.spqrDirT, _root_.ReductionDsl.spqrPrevEntryT,
      _root_.ReductionDsl.spqrEpochLinkT, _root_.ReductionDsl.spqrChainT, ndesStaticLenB] at hb ⊢ <;>
      omega
  · cases op <;> dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get,
      modelRawTbl, e2eRawTbl, pqxdhRawEntry, AtomicPqxdhOp.cod, drKeyT, PB, ndesStaticLenB] at hb ⊢ <;>
      omega

theorem e2eOpCod_layK_le {ℓ : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) :
    layK (sLay ℓ Pt ((e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩)))
      (adm_noTbl _ (e2eOpCod_adm MP J o ho))) ≤ 10000 := by
  refine le_trans (layK_sLay_le ℓ Pt _ _) ?_
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact Bool.noConfusion ho
  · dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get, atomicE2EOps,
      _root_.ReductionDsl.Ops.sum, _root_.ReductionDsl.atomicAdapterOps,
      _root_.ReductionDsl.atomicCurveCheckOps, modelRawTbl, e2eRawTbl, layKB]
    omega
  · dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get, atomicE2EOps,
      _root_.ReductionDsl.Ops.sum, _root_.ReductionDsl.atomicAdapterOps,
      _root_.ReductionDsl.atomicCurveCheckOps, modelRawTbl, e2eRawTbl, layKB]
    omega
  · dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get, atomicE2EOps,
      _root_.ReductionDsl.Ops.sum, _root_.ReductionDsl.atomicPtEncOps, modelRawTbl, e2eRawTbl,
      PK, B, layKB]
    omega
  · dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get, atomicE2EOps,
      _root_.ReductionDsl.Ops.sum, _root_.ReductionDsl.atomicPtDecOps, modelRawTbl, e2eRawTbl,
      PtT, layKB]
    omega
  · cases os <;> dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get,
      modelRawTbl, e2eRawTbl, AtomicSymOp.cod, PB, B, PK, PtT, PU32, U32, U64, BV128, BV256, BV512,
      PlainT, _root_.ReductionDsl.signalHdrT, layKB] <;> omega
  · cases osp <;> dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get,
      modelRawTbl, e2eRawTbl, AtomicSpqrKemOp.cod, PB, B, PK, PtT, PU32, _root_.ReductionDsl.U8,
      U32, U64, BV128, BV256, BV512, PlainT, _root_.ReductionDsl.spqrParamsT,
      _root_.ReductionDsl.spqrVnT, _root_.ReductionDsl.spqrDirT, _root_.ReductionDsl.spqrPrevEntryT,
      _root_.ReductionDsl.spqrEpochLinkT, _root_.ReductionDsl.spqrChainT, layKB] <;> omega
  · cases op <;> dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get,
      modelRawTbl, e2eRawTbl, pqxdhRawEntry, AtomicPqxdhOp.cod, drKeyT, PB, layKB] <;> omega

theorem e2eOpCod_dyn_layK_le {ℓ : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (hdyn : isDynAnsE2EOp o = true) :
    layK (sLay ℓ Pt ((e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩)))
      (adm_noTbl _ (e2eOpCod_adm MP J o ho))) ≤ 185 := by
  refine le_trans (layK_sLay_le ℓ Pt _ _) ?_
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact Bool.noConfusion ho
  · exact Bool.noConfusion hdyn
  · exact Bool.noConfusion hdyn
  · exact Bool.noConfusion hdyn
  · exact Bool.noConfusion hdyn
  · cases os <;> first | exact Bool.noConfusion hdyn |
      (dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get,
        modelRawTbl, e2eRawTbl, AtomicSymOp.cod, B, PlainT, layKB]; omega)
  · exact Bool.noConfusion hdyn
  · exact Bool.noConfusion hdyn

/-- Assembled `QueryCode` on `compKindIface S ℓ Pt MP w hw` (`4 ≤ w`). -/
@[expose] def compKindQueryCode (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) (hw4 : 4 ≤ w) (cap : ℕ) :
    QueryCode (compKindIface S ℓ Pt MP w hw) where
  gQ g :=
    match g with
    | .inl (.inl ⟨o, ho⟩) =>
        if hnh : isNonHmacE2EOp o = true then
          let J := Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw
          let codT := (e2eIface ℓ Pt (keyIndSpec S) MP J).cod (.inl (.inl ⟨o, ho⟩))
          let S0 := e2eOpSer MP J w o ho hnh
          let gCap := e2eOpGuardCap ℓ o
          if isPow8E2EOp o then
            codeQueryNS S0.1 (nwSerCodeS S0.2 regX) (zeroLenGuardBlk gCap)
              (wordBaseDesCode w) (5 + S0.2.len + 5) 6
          else
            codeQueryNS S0.1 (nwSerCodeS S0.2 regX) (zeroLenGuardBlk gCap)
              (sLayKDesCode ℓ (ptWidth Pt) w Pt hw codT (adm_noTbl codT (e2eOpCod_adm MP J o ho)))
              (5 + S0.2.len + 5) 6
        else fun _ dst _ => storeSlot regX regD dst
    | .inl (.inr (.inl s)) => nomatch s
    | .inl (.inr (.inr .keyInd)) =>
        let S0 := NSerS.ofNSerI (keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [true])
        codeQueryNS 0 (nwSerCodeS S0 regX) (zeroLenGuardBlk cap)
          (keyIndRespDesCode ℓ w Pt hw4) (5 + S0.len + 5) 6
    | .inr _ => fun _ dst _ => storeSlot regX regD dst
  lQ g :=
    match g with
    | .inl (.inl ⟨o, ho⟩) =>
        if hnh : isNonHmacE2EOp o = true then
          let J := Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw
          let codT := (e2eIface ℓ Pt (keyIndSpec S) MP J).cod (.inl (.inl ⟨o, ho⟩))
          let S0 := e2eOpSer MP J w o ho hnh
          if isPow8E2EOp o then
            (5 + S0.2.len + 5) + 6 + wordBaseDesLen + 14
          else
            (5 + S0.2.len + 5) + 6 +
              sLayKDesLen ℓ (ptWidth Pt) w Pt hw codT (adm_noTbl codT (e2eOpCod_adm MP J o ho)) + 14
        else 3
    | .inl (.inr (.inl s)) => nomatch s
    | .inl (.inr (.inr .keyInd)) =>
        let S0 := NSerS.ofNSerI (keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [true])
        (5 + S0.len + 5) + 6 + keyIndRespDesLen ℓ w Pt hw4 + 14
    | .inr _ => 3
  rQ _ := 1
  XQ g x :=
    let B := compKindBij S ℓ Pt MP w hw
    let qlen := (BitCodec.encode (B.toQ g x)).length
    let Lstat := qlen + cap
    match g with
    | .inl (.inl ⟨o, ho⟩) =>
        if hnh : isNonHmacE2EOp o = true then
          let J := Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw
          let codT := (e2eIface ℓ Pt (keyIndSpec S) MP J).cod (.inl (.inl ⟨o, ho⟩))
          let S0 := e2eOpSer MP J w o ho hnh
          let tSx := 5 + S0.2.time x + 5
          let gCap := e2eOpGuardCap ℓ o
          let rExt := e2eOpRawExt ℓ o qlen
          if isPow8E2EOp o then
            S0.1 + 2 * tSx + (qlen + rExt) + rExt + 5 + wordBaseTD w gCap + 14
          else
            S0.1 + 2 * tSx + (qlen + rExt) + rExt + 5 +
              ndesTD (sLay ℓ Pt codT (adm_noTbl codT (e2eOpCod_adm MP J o ho))) w gCap + 14
        else 0
    | .inl (.inr (.inl s)) => nomatch s
    | .inl (.inr (.inr .keyInd)) =>
        let S0 := NSerS.ofNSerI (keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [true])
        let tSx := 5 + S0.time x + 5
        0 + 2 * tSx + Lstat + cap + 5 + ndesTD (keyIndRespLay ℓ Pt) w cap + 14
    | .inr _ => 0

/-- Assembled `QueryCode` on `prefixLiftIface ℓ Pt MP w hw0` (`4 ≤ w`), parameterized by
`capM` (kept for signature uniformity) and `capS` (`SessG ℓ` answer cap). -/
@[expose] def prefixLiftQueryCode (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) (_hw4 : 4 ≤ w) (capM capS : ℕ) :
    QueryCode (prefixLiftIface ℓ Pt MP w hw0) where
  gQ g :=
    let _ := capM
    match g with
    | .inl (.inl ⟨o, ho⟩) =>
        if hnh : isNonHmacE2EOp o = true then
          let J := Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0
          let codT := (e2eIface ℓ Pt (SessG ℓ) MP J).cod (.inl (.inl ⟨o, ho⟩))
          let S0 := e2eOpSer MP J w o ho hnh
          let gCap := e2eOpGuardCap ℓ o
          if isPow8E2EOp o then
            codeQueryNS S0.1 (nwSerCodeS S0.2 regX) (zeroLenGuardBlk gCap)
              (wordBaseDesCode w) (5 + S0.2.len + 5) 6
          else
            codeQueryNS S0.1 (nwSerCodeS S0.2 regX) (zeroLenGuardBlk gCap)
              (sLayKDesCode ℓ (ptWidth Pt) w Pt hw0 codT (adm_noTbl codT (e2eOpCod_adm MP J o ho)))
              (5 + S0.2.len + 5) 6
        else fun _ dst _ => storeSlot regX regD dst
    | .inl (.inr (.inl s)) => nomatch s
    | .inl (.inr (.inr .tr)) =>
        let S0 := NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .tr)
        codeQueryNS 0 (nwSerCodeS S0 regX) (zeroLenGuardBlk capS)
          (sLayKDesCode ℓ (ptWidth Pt) w Pt hw0 (.opt (B 32)) (adm_noTbl _ rfl))
          (5 + S0.len + 5) 6
    | .inl (.inr (.inr .ch)) =>
        let S0 := NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ch)
        codeQueryNS 0 (nwSerCodeS S0 regX) (zeroLenGuardBlk capS)
          (sLayKDesCode ℓ (ptWidth Pt) w Pt hw0 (.opt (B 32)) (adm_noTbl _ rfl))
          (5 + S0.len + 5) 6
    | .inl (.inr (.inr .dl)) =>
        let S0 := NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .dl)
        codeQueryNS 0 (nwSerCodeS S0 regX) (rrGuardBlk w capS)
          (sLayKDesCode ℓ (ptWidth Pt) w Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl))
          (5 + S0.len + 5) rrGuardLen
    | .inl (.inr (.inr .ij)) =>
        let S0 := NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ij)
        codeQueryNS 0 (nwSerCodeS S0 regX) (rrGuardBlk w capS)
          (sLayKDesCode ℓ (ptWidth Pt) w Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl))
          (5 + S0.len + 5) rrGuardLen
    | .inl (.inr (.inr .cr)) =>
        let S0 := NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr)
        codeQueryNS 0 (nwSerCodeS S0 regX) (zeroLenGuardBlk capS)
          (optBaseTailDesCode w) (5 + S0.len + 5) 6
    | .inr _ => fun _ dst _ => storeSlot regX regD dst
  lQ g :=
    match g with
    | .inl (.inl ⟨o, ho⟩) =>
        if hnh : isNonHmacE2EOp o = true then
          let J := Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0
          let codT := (e2eIface ℓ Pt (SessG ℓ) MP J).cod (.inl (.inl ⟨o, ho⟩))
          let S0 := e2eOpSer MP J w o ho hnh
          if isPow8E2EOp o then
            (5 + S0.2.len + 5) + 6 + wordBaseDesLen + 14
          else
            (5 + S0.2.len + 5) + 6 +
              sLayKDesLen ℓ (ptWidth Pt) w Pt hw0 codT (adm_noTbl codT (e2eOpCod_adm MP J o ho)) + 14
        else 3
    | .inl (.inr (.inl s)) => nomatch s
    | .inl (.inr (.inr .tr)) =>
        let S0 := NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .tr)
        (5 + S0.len + 5) + 6 + sLayKDesLen ℓ (ptWidth Pt) w Pt hw0 (.opt (B 32)) (adm_noTbl _ rfl) + 14
    | .inl (.inr (.inr .ch)) =>
        let S0 := NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ch)
        (5 + S0.len + 5) + 6 + sLayKDesLen ℓ (ptWidth Pt) w Pt hw0 (.opt (B 32)) (adm_noTbl _ rfl) + 14
    | .inl (.inr (.inr .dl)) =>
        let S0 := NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .dl)
        (5 + S0.len + 5) + rrGuardLen +
          sLayKDesLen ℓ (ptWidth Pt) w Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl) + 14
    | .inl (.inr (.inr .ij)) =>
        let S0 := NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ij)
        (5 + S0.len + 5) + rrGuardLen +
          sLayKDesLen ℓ (ptWidth Pt) w Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl) + 14
    | .inl (.inr (.inr .cr)) =>
        let S0 := NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr)
        (5 + S0.len + 5) + 6 + optBaseTailDesLen + 14
    | .inr _ => 3
  rQ _ := 1
  XQ g x :=
    let B := prefixWireBij ℓ Pt MP w hw0
    let qlen := (BitCodec.encode (B.toQ g x)).length
    let LstatS := qlen + capS
    match g with
    | .inl (.inl ⟨o, ho⟩) =>
        if hnh : isNonHmacE2EOp o = true then
          let J := Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0
          let codT := (e2eIface ℓ Pt (SessG ℓ) MP J).cod (.inl (.inl ⟨o, ho⟩))
          let S0 := e2eOpSer MP J w o ho hnh
          let tSx := 5 + S0.2.time x + 5
          let gCap := e2eOpGuardCap ℓ o
          let rExt := e2eOpRawExt ℓ o qlen
          if isPow8E2EOp o then
            S0.1 + 2 * tSx + (qlen + rExt) + rExt + 5 + wordBaseTD w gCap + 14
          else
            S0.1 + 2 * tSx + (qlen + rExt) + rExt + 5 +
              ndesTD (sLay ℓ Pt codT (adm_noTbl codT (e2eOpCod_adm MP J o ho))) w gCap + 14
        else 0
    | .inl (.inr (.inl s)) => nomatch s
    | .inl (.inr (.inr .tr)) =>
        let S0 := NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .tr)
        let tSx := 5 + S0.time x + 5
        0 + 2 * tSx + LstatS + capS + 5 +
          ndesTD (sLay ℓ Pt (.opt (ReductionDsl.B 32)) (adm_noTbl _ rfl)) w capS + 14
    | .inl (.inr (.inr .ch)) =>
        let S0 := NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ch)
        let tSx := 5 + S0.time x + 5
        0 + 2 * tSx + LstatS + capS + 5 +
          ndesTD (sLay ℓ Pt (.opt (ReductionDsl.B 32)) (adm_noTbl _ rfl)) w capS + 14
    | .inl (.inr (.inr .dl)) =>
        let S0 := NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .dl)
        let tSx := 5 + S0.time x + 5
        0 + 2 * tSx + LstatS + (2 * w + capS + 4) + rrGuardTime capS +
          ndesTD (sLay ℓ Pt (.opt recvResultT) (adm_noTbl _ rfl)) w capS + 14
    | .inl (.inr (.inr .ij)) =>
        let S0 := NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ij)
        let tSx := 5 + S0.time x + 5
        0 + 2 * tSx + LstatS + (2 * w + capS + 4) + rrGuardTime capS +
          ndesTD (sLay ℓ Pt (.opt recvResultT) (adm_noTbl _ rfl)) w capS + 14
    | .inl (.inr (.inr .cr)) =>
        let S0 := NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr)
        let tSx := 5 + S0.time x + 5
        0 + 2 * tSx + LstatS + capS + 5 + optBaseTailTD w capS + 14
    | .inr _ => 0

/-! ### 4.4 `QueryCodeOKOn`, `QueryW`, `QueryL`, `QueryR`, and linear `XQ` bounds -/

/-- Whenever `m ≤ tD m`, `DesFPreN w hb regC regQ regT (tD bs.length) pre bs c` already implies
`Fits w bs.length` (via `Fits w (c.data.regs regHp + tD bs.length)`), so `Fits w bs.length` can be
dropped from `In bs v` unconditionally. -/
theorem desFOKN_drop_fits {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w lD hb : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o : ℕ} {Keep : Fin numRegs → Prop} {t : Ty S}
    {tD : ℕ → ℕ} {In : List Bool → t.denote → Prop}
    (htD : ∀ m, m ≤ tD m)
    (h : DesFOKN (spec := spec) w M enc p o lD hb regC regQ regT regX Keep t tD
      (fun bs v => In bs v ∧ Fits w bs.length)) :
    DesFOKN (spec := spec) w M enc p o lD hb regC regQ regT regX Keep t tD In := by
  intro pre bs v hIn
  by_cases hf : Fits w bs.length
  · exact h pre bs v ⟨hIn, hf⟩
  · refine ⟨id, ⟨fun c ⟨_, hc⟩ _ _ => ?_, fun c ⟨_, hc⟩ _ _ => ?_⟩⟩
    · exact absurd (fits_mono hc.2.2.2.2.2.2 (le_trans (htD bs.length) (Nat.le_add_left _ _))) hf
    · exact absurd (fits_mono hc.2.2.2.2.2.2 (le_trans (htD bs.length) (Nat.le_add_left _ _))) hf

private theorem self_le_ndesTD {S : Sig} {t : Ty S} (L : Lay t) (w m : ℕ) :
    m ≤ ndesTD L w m := by
  unfold ndesTD
  have h1 : 1 * (m + 1) ≤ (layK L + 1) * (m + 1) :=
    Nat.mul_le_mul_right (m + 1) (Nat.succ_pos _)
  omega

private theorem primW_storeSlot_dummy {N : ℕ} :
    PrimW N (fun _ dst _ => storeSlot regX regD dst) 3 1 :=
  fun _ _ _ _ hd _ => ⟨rfl, sp_storeSlot_regX (by omega)⟩

private theorem sp_sLayKDesCode {ℓ kPt w N : ℕ} {Pt : Type} [BitCodec Pt]
    (hw : 0 < w) (h512 : 512 ≤ N) (hwN : w ≤ N) (hkPt : kPt ≤ N) (h8ℓ : 8 * ℓ ≤ N)
    (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl) (off : ℕ)
    (hoff : off + sLayKDesLen ℓ kPt w Pt hw t h ≤ N) :
    (sLayKDesCode ℓ kPt w Pt hw t h off).length = sLayKDesLen ℓ kPt w Pt hw t h ∧
      SmallP N (sLayKDesCode ℓ kPt w Pt hw t h off) := by
  refine ⟨sLayKDesCode_length ℓ kPt w Pt hw t h off, ?_⟩
  have hf : layFrameMax (sLayK ℓ kPt Pt t h) ≤ N :=
    le_trans (sLayK_frameMax_le ℓ kPt Pt t h) (max_le h512 (max_le hkPt h8ℓ))
  exact sp_nwCode _ regC regQ regX off (by omega) hwN hoff
    (sp_ndes_all (aEnc ℓ Pt) hw _ _ (off + 8) hf (by unfold sLayKDesLen at hoff; omega))

private theorem sp_keyIndRespDesCode {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    (hw4 : 4 ≤ w) (h32 : 32 ≤ N) (hwN : w ≤ N) (off : ℕ)
    (hoff : off + keyIndRespDesLen ℓ w Pt hw4 ≤ N) :
    (keyIndRespDesCode ℓ w Pt hw4 off).length = keyIndRespDesLen ℓ w Pt hw4 ∧
      SmallP N (keyIndRespDesCode ℓ w Pt hw4 off) := by
  refine ⟨keyIndRespDesCode_length ℓ w Pt hw4 off, ?_⟩
  have hf : layFrameMax (keyIndRespLay ℓ Pt) ≤ N :=
    le_trans (keyIndRespLay_frameMax_le ℓ Pt) h32
  exact sp_nwCode _ regC regQ regX off (by omega) hwN hoff
    (sp_ndes_all (aEnc ℓ Pt) (by omega) _ _ (off + 8) hf
      (by unfold keyIndRespDesLen at hoff; omega))

/-- **`QueryW N` (`ExtWC`)** for `compKindQueryCode` (`512 ≤ N`, `w ≤ N`, `cap ≤ N`,
`18 * ℓ + 2 ^ 23 ≤ N`, `ptWidth Pt ≤ N`, `8 * ℓ ≤ N`). -/
theorem compKindQueryCode_queryW {S : Setup} {ℓ w cap N : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (hw4 : 4 ≤ w)
    (h512 : 512 ≤ N) (hwN : w ≤ N) (hcap : cap ≤ N) (hGuardN : 18 * ℓ + 2 ^ 23 ≤ N)
    (hPtN : ptWidth Pt ≤ N) (h8ℓ : 8 * ℓ ≤ N) :
    QueryW N (compKindQueryCode S ℓ Pt MP w hw hw4 cap) where
  primW g := by
    rcases g with (⟨o, ho⟩ | (s | gK)) | _
    · by_cases hnh : isNonHmacE2EOp o = true
      · let S0 := e2eOpSer MP (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw) w o ho hnh
        have hgN : e2eOpGuardCap ℓ o ≤ N := (e2eOpGuardCap_le_18ell_23 ℓ o).trans hGuardN
        cases hpow : isPow8E2EOp o
        · simp +zeta only [compKindQueryCode, hnh, ↓reduceDIte, hpow, Bool.false_eq_true, ↓reduceIte]
          exact primW_codeQueryNS
            (le_trans (e2eOpSer_stk_le MP _ w o ho hnh) (by omega))
            (fun off hoff => ⟨nwSerCodeS_length S0.2 regX off,
              sp_nwSerCodeS S0.2 regX off (by omega) hwN
                (sp_e2eOpSer MP _ (by omega) o ho hnh (off + 5) (by omega))⟩)
            (fun off hoff => sp_zeroLenGuardBlk hgN hoff)
            (fun off hoff => sp_sLayKDesCode hw h512 hwN hPtN h8ℓ _ _ off hoff)
        · simp +zeta only [compKindQueryCode, hnh, ↓reduceDIte, hpow, ↓reduceIte]
          exact primW_codeQueryNS
            (le_trans (e2eOpSer_stk_le MP _ w o ho hnh) (by omega))
            (fun off hoff => ⟨nwSerCodeS_length S0.2 regX off,
              sp_nwSerCodeS S0.2 regX off (by omega) hwN
                (sp_e2eOpSer MP _ (by omega) o ho hnh (off + 5) (by omega))⟩)
            (fun off hoff => sp_zeroLenGuardBlk hgN hoff)
            (fun off hoff => ⟨wordBaseDesCode_length w off,
              sp_wordBaseDesCode (by omega) hwN (by unfold wordBaseDesLen at hoff; omega)⟩)
      · simp +zeta only [compKindQueryCode, hnh, Bool.false_eq_true, ↓reduceDIte]
        exact primW_storeSlot_dummy
    · nomatch s
    · cases (gK : E2EKeyIndTag)
      simp +zeta only [compKindQueryCode]
      let S0 := NSerS.ofNSerI (keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [true])
      exact primW_codeQueryNS (Nat.zero_le N)
        (fun off hoff => ⟨nwSerCodeS_length S0 regX off,
          sp_nwSerCodeS S0 regX off (by omega) hwN
            (sp_keyIndChalSer S regQ_ge13 [true] (off + 5)
              (by dsimp only [NSerS.ofNSerI] at hoff; omega))⟩)
        (fun off hoff => sp_zeroLenGuardBlk hcap hoff)
        (fun off hoff => sp_keyIndRespDesCode hw4 (by omega) hwN off hoff)
    · simp +zeta only [compKindQueryCode]
      exact primW_storeSlot_dummy

/-- **`QueryW N` (`ExtWC`)** for `prefixLiftQueryCode` (`512 ≤ N`, `w ≤ N`, `capM ≤ N`,
`capS ≤ N`, `18 * ℓ + 2 ^ 23 ≤ N`, `ptWidth Pt ≤ N`, `8 * ℓ ≤ N`). -/
theorem prefixLiftQueryCode_queryW {ℓ w capM capS N : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    (h512 : 512 ≤ N) (hwN : w ≤ N) (_hcapM : capM ≤ N) (hcapS : capS ≤ N)
    (hGuardN : 18 * ℓ + 2 ^ 23 ≤ N) (hPtN : ptWidth Pt ≤ N)
    (h8ℓ : 8 * ℓ ≤ N) :
    QueryW N (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS) where
  primW g := by
    rcases g with (⟨o, ho⟩ | (s | gS)) | _
    · by_cases hnh : isNonHmacE2EOp o = true
      · let S0 := e2eOpSer MP (Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0) w o ho hnh
        have hgN : e2eOpGuardCap ℓ o ≤ N := (e2eOpGuardCap_le_18ell_23 ℓ o).trans hGuardN
        cases hpow : isPow8E2EOp o
        · simp +zeta only [prefixLiftQueryCode, hnh, ↓reduceDIte, hpow, Bool.false_eq_true, ↓reduceIte]
          exact primW_codeQueryNS
            (le_trans (e2eOpSer_stk_le MP _ w o ho hnh) (by omega))
            (fun off hoff => ⟨nwSerCodeS_length S0.2 regX off,
              sp_nwSerCodeS S0.2 regX off (by omega) hwN
                (sp_e2eOpSer MP _ (by omega) o ho hnh (off + 5) (by omega))⟩)
            (fun off hoff => sp_zeroLenGuardBlk hgN hoff)
            (fun off hoff => sp_sLayKDesCode hw0 h512 hwN hPtN h8ℓ _ _ off hoff)
        · simp +zeta only [prefixLiftQueryCode, hnh, ↓reduceDIte, hpow, ↓reduceIte]
          exact primW_codeQueryNS
            (le_trans (e2eOpSer_stk_le MP _ w o ho hnh) (by omega))
            (fun off hoff => ⟨nwSerCodeS_length S0.2 regX off,
              sp_nwSerCodeS S0.2 regX off (by omega) hwN
                (sp_e2eOpSer MP _ (by omega) o ho hnh (off + 5) (by omega))⟩)
            (fun off hoff => sp_zeroLenGuardBlk hgN hoff)
            (fun off hoff => ⟨wordBaseDesCode_length w off,
              sp_wordBaseDesCode (by omega) hwN (by unfold wordBaseDesLen at hoff; omega)⟩)
      · simp +zeta only [prefixLiftQueryCode, hnh, Bool.false_eq_true, ↓reduceDIte]
        exact primW_storeSlot_dummy
    · nomatch s
    · rcases gS with _ | _ | _ | _ | _
      · simp +zeta only [prefixLiftQueryCode]
        let S0 := NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .tr)
        exact primW_codeQueryNS (Nat.zero_le N)
          (fun off hoff => ⟨nwSerCodeS_length S0 regX off,
            sp_nwSerCodeS S0 regX off (by omega) hwN
              (sp_e2eSessChalSer regQ_ge13 [true] .tr (off + 5)
                (by dsimp only [NSerS.ofNSerI] at hoff; omega))⟩)
          (fun off hoff => sp_zeroLenGuardBlk hcapS hoff)
          (fun off hoff => sp_sLayKDesCode hw0 h512 hwN hPtN h8ℓ _ _ off hoff)
      · simp +zeta only [prefixLiftQueryCode]
        let S0 := NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ch)
        exact primW_codeQueryNS (Nat.zero_le N)
          (fun off hoff => ⟨nwSerCodeS_length S0 regX off,
            sp_nwSerCodeS S0 regX off (by omega) hwN
              (sp_e2eSessChalSer regQ_ge13 [true] .ch (off + 5)
                (by dsimp only [NSerS.ofNSerI] at hoff; omega))⟩)
          (fun off hoff => sp_zeroLenGuardBlk hcapS hoff)
          (fun off hoff => sp_sLayKDesCode hw0 h512 hwN hPtN h8ℓ _ _ off hoff)
      · simp +zeta only [prefixLiftQueryCode]
        let S0 := NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .dl)
        exact primW_codeQueryNS (Nat.zero_le N)
          (fun off hoff => ⟨nwSerCodeS_length S0 regX off,
            sp_nwSerCodeS S0 regX off (by omega) hwN
              (sp_e2eSessChalSer regQ_ge13 [true] .dl (off + 5)
                (by dsimp only [NSerS.ofNSerI] at hoff; omega))⟩)
          (fun off hoff => sp_rrGuardBlk (by omega) hwN hcapS hoff)
          (fun off hoff => sp_sLayKDesCode hw0 h512 hwN hPtN h8ℓ _ _ off hoff)
      · simp +zeta only [prefixLiftQueryCode]
        let S0 := NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ij)
        exact primW_codeQueryNS (Nat.zero_le N)
          (fun off hoff => ⟨nwSerCodeS_length S0 regX off,
            sp_nwSerCodeS S0 regX off (by omega) hwN
              (sp_e2eSessChalSer regQ_ge13 [true] .ij (off + 5)
                (by dsimp only [NSerS.ofNSerI] at hoff; omega))⟩)
          (fun off hoff => sp_rrGuardBlk (by omega) hwN hcapS hoff)
          (fun off hoff => sp_sLayKDesCode hw0 h512 hwN hPtN h8ℓ _ _ off hoff)
      · simp +zeta only [prefixLiftQueryCode]
        let S0 := NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr)
        exact primW_codeQueryNS (Nat.zero_le N)
          (fun off hoff => ⟨nwSerCodeS_length S0 regX off,
            sp_nwSerCodeS S0 regX off (by omega) hwN
              (sp_e2eSessChalSer regQ_ge13 [true] .cr (off + 5)
                (by dsimp only [NSerS.ofNSerI] at hoff; omega))⟩)
          (fun off hoff => sp_zeroLenGuardBlk hcapS hoff)
          (fun off hoff => ⟨optBaseTailDesCode_length w off,
            sp_optBaseTailDesCode (by omega) hwN (by unfold optBaseTailDesLen at hoff; omega)⟩)
    · simp +zeta only [prefixLiftQueryCode]
      exact primW_storeSlot_dummy

/-- **`QueryL 16000` (`ExtLC`)** for `compKindQueryCode` (`12000 + 3600 + 37 = 15637 ≤ 16000`). -/
theorem compKindQueryCode_queryL (S : Setup) (ℓ w cap : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (hw4 : 4 ≤ w) :
    QueryL 16000 (compKindQueryCode S ℓ Pt MP w hw hw4 cap) where
  len_le g := by
    rcases g with (⟨o, ho⟩ | (s | gK)) | _
    · by_cases hnh : isNonHmacE2EOp o = true
      · have hs := e2eOpSer_len_le MP (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw) w o ho hnh
        have hd := e2eOpCod_desLen_le (kPt := ptWidth Pt) hw MP
          (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw) o ho
        cases hpow : isPow8E2EOp o <;>
          simp +zeta only [compKindQueryCode, hnh, ↓reduceDIte, hpow, Bool.false_eq_true, ↓reduceIte,
            wordBaseDesLen] <;>
          omega
      · simp +zeta only [compKindQueryCode, hnh, Bool.false_eq_true, ↓reduceDIte]; omega
    · nomatch s
    · cases (gK : E2EKeyIndTag)
      simp +zeta only [compKindQueryCode, NSerS.ofNSerI]
      have hs := keyIndChalSer_len_le (ℓ := ℓ) (Pt := Pt) S w regQ_ge13
      have hd := keyIndRespDesLen_le ℓ w Pt hw4
      omega
    · simp +zeta only [compKindQueryCode]; omega

/-- **`QueryL 6000` (`ExtLC`)** for `prefixLiftQueryCode` (`1800 + 4000 + 37 = 5837 ≤ 6000`). -/
theorem prefixLiftQueryCode_queryL (ℓ w capM capS : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w) :
    QueryL 6000 (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS) where
  len_le g := by
    rcases g with (⟨o, ho⟩ | (s | gS)) | _
    · by_cases hnh : isNonHmacE2EOp o = true
      · have hs := e2eOpSer_len_le MP (Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0) w o ho hnh
        have hd := e2eOpCod_desLen_le (kPt := ptWidth Pt) hw0 MP
          (Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0) o ho
        cases hpow : isPow8E2EOp o <;>
          simp +zeta only [prefixLiftQueryCode, hnh, ↓reduceDIte, hpow, Bool.false_eq_true, ↓reduceIte,
            wordBaseDesLen] <;>
          omega
      · simp +zeta only [prefixLiftQueryCode, hnh, Bool.false_eq_true, ↓reduceDIte]; omega
    · nomatch s
    · rcases gS with _ | _ | _ | _ | _
      · simp +zeta only [prefixLiftQueryCode, NSerS.ofNSerI]
        have hs := e2eSessChalSer_len_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .tr
        have hd : sLayKDesLen ℓ (ptWidth Pt) w Pt hw0 (.opt (ReductionDsl.B 32)) (adm_noTbl _ rfl) ≤
            500 := by
          unfold sLayKDesLen; rw [ndes_len_eq_static]
          have := ndesStaticLen_sLayK_le ℓ (ptWidth Pt) Pt (.opt (ReductionDsl.B 32))
            (adm_noTbl _ rfl)
          dsimp only [ReductionDsl.B, ndesStaticLenB] at this
          dsimp only [ReductionDsl.B]; omega
        omega
      · simp +zeta only [prefixLiftQueryCode, NSerS.ofNSerI]
        have hs := e2eSessChalSer_len_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .ch
        have hd : sLayKDesLen ℓ (ptWidth Pt) w Pt hw0 (.opt (ReductionDsl.B 32)) (adm_noTbl _ rfl) ≤
            500 := by
          unfold sLayKDesLen; rw [ndes_len_eq_static]
          have := ndesStaticLen_sLayK_le ℓ (ptWidth Pt) Pt (.opt (ReductionDsl.B 32))
            (adm_noTbl _ rfl)
          dsimp only [ReductionDsl.B, ndesStaticLenB] at this
          dsimp only [ReductionDsl.B]; omega
        omega
      · simp +zeta only [prefixLiftQueryCode, NSerS.ofNSerI, rrGuardLen]
        have hs := e2eSessChalSer_len_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .dl
        have hd : sLayKDesLen ℓ (ptWidth Pt) w Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl) ≤
            600 := by
          unfold sLayKDesLen; rw [ndes_len_eq_static]
          have := ndesStaticLen_sLayK_le ℓ (ptWidth Pt) Pt (.opt recvResultT) (adm_noTbl _ rfl)
          dsimp only [recvResultT, PlainT, ndesStaticLenB] at this
          dsimp only [recvResultT, PlainT]; omega
        omega
      · simp +zeta only [prefixLiftQueryCode, NSerS.ofNSerI, rrGuardLen]
        have hs := e2eSessChalSer_len_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .ij
        have hd : sLayKDesLen ℓ (ptWidth Pt) w Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl) ≤
            600 := by
          unfold sLayKDesLen; rw [ndes_len_eq_static]
          have := ndesStaticLen_sLayK_le ℓ (ptWidth Pt) Pt (.opt recvResultT) (adm_noTbl _ rfl)
          dsimp only [recvResultT, PlainT, ndesStaticLenB] at this
          dsimp only [recvResultT, PlainT]; omega
        omega
      · simp +zeta only [prefixLiftQueryCode, NSerS.ofNSerI, optBaseTailDesLen]
        have hs := e2eSessChalSer_len_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .cr
        omega
    · simp +zeta only [prefixLiftQueryCode]; omega

/-- **`QueryR C` (`ExtRC`, `3 ≤ C`)** for `compKindQueryCode`. -/
theorem compKindQueryCode_queryR {C : ℕ} (hC : 3 ≤ C) (S : Setup) (ℓ w cap : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (hw4 : 4 ≤ w) :
    QueryR C (compKindQueryCode S ℓ Pt MP w hw hw4 cap) where
  req_le _ := by simpa [compKindQueryCode] using hC

/-- **`QueryR C` (`ExtRC`, `3 ≤ C`)** for `prefixLiftQueryCode`. -/
theorem prefixLiftQueryCode_queryR {C : ℕ} (hC : 3 ≤ C) (ℓ w capM capS : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w) :
    QueryR C (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS) where
  req_le _ := by simpa [prefixLiftQueryCode] using hC

/-- **Tight `.pow8` `XQ` bound on `compKindQueryCode`**, valid for all `w > 0` (`4 ≤ w`):
`XQ(.pow8, x) ≤ 97 * qlen + wordBaseTD w (2 ^ 17) + 2 * 2 ^ 17 + 439`
(and `≤ 97 * qlen + 13 * (2 ^ 17 / w) + 2 * 2 ^ 17 + 439` whenever `18 ≤ w ≤ 2048`). -/
theorem compKindQueryCode_XQ_pow8_all (S : Setup) (ℓ w cap : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (hw4 : 4 ≤ w)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP (.inr (.inr (.inr (.inr .pow8))))).isSome = true)
    (x : ((compKindIface S ℓ Pt MP w hw).dom
      (.inl (.inl ⟨.inr (.inr (.inr (.inr .pow8))), ho⟩))).denote) :
    let g0 : (compKindIface S ℓ Pt MP w hw).Tag :=
      .inl (.inl ⟨.inr (.inr (.inr (.inr .pow8))), ho⟩)
    (compKindQueryCode S ℓ Pt MP w hw hw4 cap).XQ g0 x ≤
      97 * (BitCodec.encode (⟨g0, x⟩ : Σ g' : (compKindIface S ℓ Pt MP w hw).Tag,
          ((compKindIface S ℓ Pt MP w hw).dom g').denote)).length +
        wordBaseTD w (2 ^ 17) + 2 * 2 ^ 17 + 439 := by
  let Bij := compKindBij S ℓ Pt MP w hw
  let o0 : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op :=
    .inr (.inr (.inr (.inr .pow8)))
  have hnh : isNonHmacE2EOp o0 = true := rfl
  have hpow : isPow8E2EOp o0 = true := rfl
  have hb := congrArg List.length (e2eOpSer_bits MP (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw)
    (Inst1.e2eKeyIndWireBijR S ℓ Pt w hw) w o0 ho hnh x)
  have ht := pqxdhOpDomSer_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, false] .pow8 x
  dsimp only [e2eOpSer, NSerS.ofNSerI, o0] at hb
  rw [hb] at ht
  have hbeq : (e2eWireBij ℓ Pt (keyIndSpec S) MP (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw)
      (Inst1.e2eKeyIndWireBijR S ℓ Pt w hw)).toQ (.inl (.inl ⟨o0, ho⟩)) x =
      Bij.toQ (.inl (.inl ⟨o0, ho⟩)) x := rfl
  rw [hbeq] at ht
  simp +zeta only [compKindQueryCode, hnh, ↓reduceDIte, hpow, ↓reduceIte, e2eOpGuardCap,
    e2eOpRawExt, e2eOpSer, NSerS.ofNSerI]
  change 0 + 2 * (5 + (pqxdhOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, false] .pow8).time x + 5) +
      ((BitCodec.encode (Bij.toQ (.inl (.inl ⟨o0, ho⟩)) x)).length + 2 ^ 17) + 2 ^ 17 + 5 +
      wordBaseTD w (2 ^ 17) + 14 ≤
    97 * (BitCodec.encode (Bij.toQ (.inl (.inl ⟨o0, ho⟩)) x)).length +
      wordBaseTD w (2 ^ 17) + 2 * 2 ^ 17 + 439
  omega

/-- **Tight `.pow8` `XQ` bound under `18 ≤ w ≤ 2048`** (`64 ≤ w ≤ 192` in `RAMWordWindow`):
`XQ(.pow8, x) ≤ 97 * qlen + 13 * (2 ^ 17 / w) + 2 * 2 ^ 17 + 439`. -/
theorem compKindQueryCode_XQ_pow8_le (S : Setup) (ℓ w cap : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (hw4 : 4 ≤ w)
    (hw18 : 18 ≤ w) (hw2048 : w ≤ 2048)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP (.inr (.inr (.inr (.inr .pow8))))).isSome = true)
    (x : ((compKindIface S ℓ Pt MP w hw).dom
      (.inl (.inl ⟨.inr (.inr (.inr (.inr .pow8))), ho⟩))).denote) :
    let g0 : (compKindIface S ℓ Pt MP w hw).Tag :=
      .inl (.inl ⟨.inr (.inr (.inr (.inr .pow8))), ho⟩)
    (compKindQueryCode S ℓ Pt MP w hw hw4 cap).XQ g0 x ≤
      97 * (BitCodec.encode (⟨g0, x⟩ : Σ g' : (compKindIface S ℓ Pt MP w hw).Tag,
          ((compKindIface S ℓ Pt MP w hw).dom g').denote)).length +
        13 * (2 ^ 17 / w) + 2 * 2 ^ 17 + 439 := by
  have h1 := compKindQueryCode_XQ_pow8_all S ℓ w cap Pt MP hw hw4 ho x
  have h2 := wordBaseTD_pow17_le hw18 hw2048
  dsimp only at h1 ⊢
  omega

/-- **Tight `.pow8` `XQ` bound on `prefixLiftQueryCode`**, valid for all `w > 0` (`4 ≤ w`). -/
theorem prefixLiftQueryCode_XQ_pow8_all (ℓ w capM capS : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    (ho : (modelRawTbl ℓ Pt (SessG ℓ) MP (.inr (.inr (.inr (.inr .pow8))))).isSome = true)
    (x : ((prefixLiftIface ℓ Pt MP w hw0).dom
      (.inl (.inl ⟨.inr (.inr (.inr (.inr .pow8))), ho⟩))).denote) :
    let g0 : (prefixLiftIface ℓ Pt MP w hw0).Tag :=
      .inl (.inl ⟨.inr (.inr (.inr (.inr .pow8))), ho⟩)
    (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).XQ g0 x ≤
      97 * (BitCodec.encode (⟨g0, x⟩ : Σ g' : (prefixLiftIface ℓ Pt MP w hw0).Tag,
          ((prefixLiftIface ℓ Pt MP w hw0).dom g').denote)).length +
        wordBaseTD w (2 ^ 17) + 2 * 2 ^ 17 + 439 := by
  let Bij := prefixWireBij ℓ Pt MP w hw0
  let o0 : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op :=
    .inr (.inr (.inr (.inr .pow8)))
  have hnh : isNonHmacE2EOp o0 = true := rfl
  have hpow : isPow8E2EOp o0 = true := rfl
  have hb := congrArg List.length (e2eOpSer_bits MP (Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0)
    (Inst2.e2eSessionWireBijR ℓ Pt w hw0) w o0 ho hnh x)
  have ht := pqxdhOpDomSer_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, false] .pow8 x
  dsimp only [e2eOpSer, NSerS.ofNSerI, o0] at hb
  rw [hb] at ht
  have hbeq : (e2eWireBij ℓ Pt (SessG ℓ) MP (Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0)
      (Inst2.e2eSessionWireBijR ℓ Pt w hw0)).toQ (.inl (.inl ⟨o0, ho⟩)) x =
      Bij.toQ (.inl (.inl ⟨o0, ho⟩)) x := rfl
  rw [hbeq] at ht
  simp +zeta only [prefixLiftQueryCode, hnh, ↓reduceDIte, hpow, ↓reduceIte, e2eOpGuardCap,
    e2eOpRawExt, e2eOpSer, NSerS.ofNSerI]
  change 0 + 2 * (5 + (pqxdhOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, false] .pow8).time x + 5) +
      ((BitCodec.encode (Bij.toQ (.inl (.inl ⟨o0, ho⟩)) x)).length + 2 ^ 17) + 2 ^ 17 + 5 +
      wordBaseTD w (2 ^ 17) + 14 ≤
    97 * (BitCodec.encode (Bij.toQ (.inl (.inl ⟨o0, ho⟩)) x)).length +
      wordBaseTD w (2 ^ 17) + 2 * 2 ^ 17 + 439
  omega

private theorem e2eOpRawExt_of_dyn {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (hdyn : isDynAnsE2EOp o = true) (n : ℕ) :
    e2eOpRawExt ℓ o n = n + 18 * ℓ + 2 ^ 18 := by
  rcases o with (_ | (_ | _)) | ((_ | _) | os | (_ | _)) <;> try exact Bool.noConfusion hdyn
  cases os <;> first | exact Bool.noConfusion hdyn | rfl

private theorem e2eOpRawExt_of_not_dyn {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (hdynF : isDynAnsE2EOp o = false) (n : ℕ) :
    e2eOpRawExt ℓ o n = e2eOpRawExt ℓ o 0 := by
  rcases o with (_ | (_ | _)) | ((_ | _) | os | (osp | op))
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · cases os <;> first | exact Bool.noConfusion hdynF | rfl
  · cases osp <;> rfl
  · cases op <;> rfl

private theorem e2eOpGuardCap_le_dyn {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (hdyn : isDynAnsE2EOp o = true) :
    e2eOpGuardCap ℓ o ≤ 18 * ℓ + 8192 := by
  rcases o with (_ | (_ | _)) | ((_ | _) | os | (_ | _)) <;> try exact Bool.noConfusion hdyn
  cases os <;> first | exact Bool.noConfusion hdyn | (dsimp only [e2eOpGuardCap]; omega)

private theorem e2eOpGuardCap_le_static {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (hdynF : isDynAnsE2EOp o = false) (hpowF : isPow8E2EOp o = false) :
    e2eOpGuardCap ℓ o ≤ 6000000 := by
  rcases o with (_ | (_ | _)) | ((_ | _) | os | (osp | op)) <;>
    try (simp [e2eOpGuardCap]; done)
  · cases os <;> first | exact Bool.noConfusion hdynF | (simp only [e2eOpGuardCap]; omega)
  · cases osp <;> simp only [e2eOpGuardCap] <;> omega
  · cases op <;> first | exact Bool.noConfusion hpowF | (simp only [e2eOpGuardCap]; omega)

private theorem e2eOpRawExt0_le_static {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (hdynF : isDynAnsE2EOp o = false) :
    e2eOpRawExt ℓ o 0 ≤ 2 ^ 23 := by
  rcases o with (_ | (_ | _)) | ((_ | _) | os | (osp | op)) <;>
    try (simp [e2eOpRawExt]; done)
  · cases os <;> first | exact Bool.noConfusion hdynF | (simp only [e2eOpRawExt]; omega)
  · cases osp <;> simp only [e2eOpRawExt] <;> omega

/-- **Tight dynamic-op `XQ` bound (`qlen` slope `= 99 ≤ 241`)** on `aes256CbcEnc`, `aes256CbcDec`,
and `signalMsgEncode` for `compKindQueryCode`: because `LAns = e2eOpGuardCap ℓ o ≤ 18 * ℓ + 8192`
has `0 * qlen` slope, `XQ ≤ 99 * qlen + 3400 * ℓ + 10 * w + 2100000`. -/
theorem compKindQueryCode_XQ_dyn_le (S : Setup) (ℓ w cap : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (hw4 : 4 ≤ w)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hdyn : isDynAnsE2EOp o = true)
    (x : ((compKindIface S ℓ Pt MP w hw).dom (.inl (.inl ⟨o, ho⟩))).denote) :
    (compKindQueryCode S ℓ Pt MP w hw hw4 cap).XQ (.inl (.inl ⟨o, ho⟩)) x ≤
      99 * (BitCodec.encode (⟨.inl (.inl ⟨o, ho⟩), x⟩ :
          Σ g' : (compKindIface S ℓ Pt MP w hw).Tag,
            ((compKindIface S ℓ Pt MP w hw).dom g').denote)).length +
        3400 * ℓ + 10 * w + 2100000 := by
  let Bij := compKindBij S ℓ Pt MP w hw
  have hnh : isNonHmacE2EOp o = true := by
    rcases o with (_ | (_ | _)) | ((_ | _) | os | (_ | _)) <;> try exact Bool.noConfusion hdyn
    cases os <;> first | exact Bool.noConfusion hdyn | rfl
  have hpowF : isPow8E2EOp o = false := by
    rcases o with (_ | (_ | _)) | ((_ | _) | _ | (_ | _)) <;> first | exact Bool.noConfusion hdyn | rfl
  have hst := e2eOpSer_stk_le MP (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw) w o ho hnh
  have hb := congrArg List.length (e2eOpSer_bits MP (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw)
    (Inst1.e2eKeyIndWireBijR S ℓ Pt w hw) w o ho hnh x)
  have ht := e2eOpSer_dyn_time_le MP (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw) w o ho hnh hdyn x
  rw [hb] at ht
  have hk := e2eOpCod_dyn_layK_le MP (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw) o ho hdyn
  have hcap_le := e2eOpGuardCap_le_dyn (MP := MP) o hdyn
  have hraw_eq := e2eOpRawExt_of_dyn (MP := MP) o hdyn
  have hmul : (layK (sLay ℓ Pt ((e2eIface ℓ Pt (keyIndSpec S) MP
        (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw)).cod (.inl (.inl ⟨o, ho⟩)))
        (adm_noTbl _ (e2eOpCod_adm MP _ o ho))) + 1) * (e2eOpGuardCap ℓ o + 1) ≤
      186 * (18 * ℓ + 8193) :=
    Nat.mul_le_mul (Nat.add_le_add_right hk 1) (Nat.add_le_add_right hcap_le 1)
  change (compKindQueryCode S ℓ Pt MP w hw hw4 cap).XQ (.inl (.inl ⟨o, ho⟩)) x ≤
    99 * (BitCodec.encode (Bij.toQ (.inl (.inl ⟨o, ho⟩)) x)).length + 3400 * ℓ + 10 * w + 2100000
  simp +zeta only [compKindQueryCode, hnh, ↓reduceDIte, hpowF, Bool.false_eq_true, ↓reduceIte,
    hraw_eq]
  unfold ndesTD
  dsimp only [Bij, compKindBij] at ht hmul ⊢
  omega

/-- **Tight per-op `XQ` bound on every static non-`.pow8` `MPrimG` op** of `compKindQueryCode`:
`XQ ≤ 321 * qlen + 2 * e2eOpRawExt ℓ o 0 + (layK + 1) * (e2eOpGuardCap ℓ o + 1) + 10 * w + 5500`. -/
theorem compKindQueryCode_XQ_static_le (S : Setup) (ℓ w cap : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (hw4 : 4 ≤ w)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hdynF : isDynAnsE2EOp o = false) (hpowF : isPow8E2EOp o = false)
    (x : ((compKindIface S ℓ Pt MP w hw).dom (.inl (.inl ⟨o, ho⟩))).denote) :
    let J := Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw
    let codT := (e2eIface ℓ Pt (keyIndSpec S) MP J).cod (.inl (.inl ⟨o, ho⟩))
    (compKindQueryCode S ℓ Pt MP w hw hw4 cap).XQ (.inl (.inl ⟨o, ho⟩)) x ≤
      321 * (BitCodec.encode (⟨.inl (.inl ⟨o, ho⟩), x⟩ :
          Σ g' : (compKindIface S ℓ Pt MP w hw).Tag,
            ((compKindIface S ℓ Pt MP w hw).dom g').denote)).length +
        2 * e2eOpRawExt ℓ o 0 +
        (layK (sLay ℓ Pt codT (adm_noTbl codT (e2eOpCod_adm MP J o ho))) + 1) *
          (e2eOpGuardCap ℓ o + 1) +
        10 * w + 5500 := by
  dsimp only
  let Bij := compKindBij S ℓ Pt MP w hw
  by_cases hnh : isNonHmacE2EOp o = true
  · have hst := e2eOpSer_stk_le MP (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw) w o ho hnh
    have hb := congrArg List.length (e2eOpSer_bits MP (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw)
      (Inst1.e2eKeyIndWireBijR S ℓ Pt w hw) w o ho hnh x)
    have ht := e2eOpSer_time_le MP (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw) w o ho hnh x
    rw [hb] at ht
    have hRawStat := e2eOpRawExt_of_not_dyn (MP := MP) o hdynF
    change (compKindQueryCode S ℓ Pt MP w hw hw4 cap).XQ (.inl (.inl ⟨o, ho⟩)) x ≤
      321 * (BitCodec.encode (Bij.toQ (.inl (.inl ⟨o, ho⟩)) x)).length + _ + _ + 10 * w + 5500
    simp +zeta only [compKindQueryCode, hnh, ↓reduceDIte, hpowF, Bool.false_eq_true, ↓reduceIte,
      hRawStat]
    unfold ndesTD
    dsimp only [Bij, compKindBij] at ht ⊢
    omega
  · simp +zeta only [compKindQueryCode, hnh, Bool.false_eq_true, ↓reduceDIte]; omega

/-- Tight Regime-B-safe linear upper bound on `(compKindQueryCode ...).XQ g x`:
query bit-length slope **`325`** (`< 988`), `n`-independent `10100 * max cap (9 * ℓ + 2 ^ 23)`,
and `10 * w + 18000`. -/
theorem compKindQueryCode_XQ_encode_le (S : Setup) (ℓ w cap : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (hw4 : 4 ≤ w)
    (g : (compKindIface S ℓ Pt MP w hw).Tag)
    (x : ((compKindIface S ℓ Pt MP w hw).dom g).denote) :
    (compKindQueryCode S ℓ Pt MP w hw hw4 cap).XQ g x ≤
      325 * (BitCodec.encode (⟨g, x⟩ : Σ g' : (compKindIface S ℓ Pt MP w hw).Tag,
          ((compKindIface S ℓ Pt MP w hw).dom g').denote)).length +
        10100 * max cap (9 * ℓ + 2 ^ 23) + 10 * w + 18000 := by
  let Bij := compKindBij S ℓ Pt MP w hw
  have hMax1 : cap ≤ max cap (9 * ℓ + 2 ^ 23) := Nat.le_max_left _ _
  have hMax2 : 9 * ℓ + 2 ^ 23 ≤ max cap (9 * ℓ + 2 ^ 23) := Nat.le_max_right _ _
  rcases g with (⟨o, ho⟩ | (s | gK)) | _
  · by_cases hpow : isPow8E2EOp o = true
    · obtain rfl := (isPow8E2EOp_eq_iff o).1 hpow
      have h1 := compKindQueryCode_XQ_pow8_all S ℓ w cap Pt MP hw hw4 ho x
      have h2 := wordBaseTD_pow17_le_all w
      have hdiv : 2 ^ 17 / w ≤ 2 ^ 17 := Nat.div_le_self _ _
      dsimp only at h1; omega
    · have hpowF : isPow8E2EOp o = false := Bool.eq_false_iff.2 hpow
      by_cases hdyn : isDynAnsE2EOp o = true
      · have h1 := compKindQueryCode_XQ_dyn_le S ℓ w cap Pt MP hw hw4 o ho hdyn x; omega
      · have hdynF : isDynAnsE2EOp o = false := Bool.eq_false_iff.2 hdyn
        have h1 := compKindQueryCode_XQ_static_le S ℓ w cap Pt MP hw hw4 o ho hdynF hpowF x
        dsimp only at h1
        have hk := e2eOpCod_layK_le MP (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw) o ho
        have hcap_le := e2eOpGuardCap_le_static (MP := MP) o hdynF hpowF
        have hraw_le := e2eOpRawExt0_le_static (MP := MP) o hdynF
        have hmul := Nat.mul_le_mul (Nat.add_le_add_right hk 1) (Nat.add_le_add_right hcap_le 1)
        omega
  · nomatch s
  · cases (gK : E2EKeyIndTag)
    change (compKindQueryCode S ℓ Pt MP w hw hw4 cap).XQ (.inl (.inr (.inr .keyInd))) x ≤
      325 * (BitCodec.encode (Bij.toQ (.inl (.inr (.inr .keyInd))) x)).length +
        10100 * max cap (9 * ℓ + 2 ^ 23) + 10 * w + 18000
    simp +zeta only [compKindQueryCode, NSerS.ofNSerI]
    have ht := keyIndChalSer_time_le (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [true] x
    have hb : ((keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [true]).bits x).length =
        (BitCodec.encode (Bij.toQ (.inl (.inr (.inr .keyInd))) x)).length :=
      congrArg List.length (keyIndChalSer_bits (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [true] x)
    rw [hb] at ht
    have hk := keyIndRespLay_layK_le ℓ Pt
    have hmul := Nat.mul_le_mul_right (cap + 1) (Nat.add_le_add_right hk 1)
    unfold ndesTD; dsimp only [Bij] at ht hmul ⊢; omega
  · simp +zeta only [compKindQueryCode]; omega

/-- Tight `SessG ℓ` (`E2ESessionTag`) upper bound on `(prefixLiftQueryCode ...).XQ`:
slope **`98 * |encode q| + 390 * capS`** (`≤ 488 * nIO`, independent of `capM`). -/
theorem prefixLiftQueryCode_XQ_sess_encode_le (ℓ w capM capS : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    (gS : E2ESessionTag)
    (x : ((prefixLiftIface ℓ Pt MP w hw0).dom (.inl (.inr (.inr gS)))).denote) :
    (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).XQ (.inl (.inr (.inr gS))) x ≤
      98 * (BitCodec.encode (⟨.inl (.inr (.inr gS)), x⟩ :
          Σ g' : (prefixLiftIface ℓ Pt MP w hw0).Tag,
            ((prefixLiftIface ℓ Pt MP w hw0).dom g').denote)).length +
        390 * capS + 10 * w + 2000 := by
  let Bij := prefixWireBij ℓ Pt MP w hw0
  change (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).XQ (.inl (.inr (.inr gS))) x ≤
    98 * (BitCodec.encode (Bij.toQ (.inl (.inr (.inr gS))) x)).length + 390 * capS + 10 * w + 2000
  have hkB32 : layK (sLay ℓ Pt (.opt (ReductionDsl.B 32)) (adm_noTbl _ rfl)) ≤ 185 :=
    le_trans (layK_sLay_le ℓ Pt _ _) (by dsimp only [ReductionDsl.B, layKB]; decide)
  have hkRR : layK (sLay ℓ Pt (.opt recvResultT) (adm_noTbl _ rfl)) ≤ 350 :=
    le_trans (layK_sLay_le ℓ Pt _ _) (by dsimp only [recvResultT, PlainT, layKB]; decide)
  have hT := fun gS' (x' : ((prefixLiftIface ℓ Pt MP w hw0).dom (.inl (.inr (.inr gS')))).denote) => by
    have ht := e2eSessChalSer_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] gS' x'
    have hb : ((e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] gS').bits x').length =
        (BitCodec.encode (Bij.toQ (.inl (.inr (.inr gS'))) x')).length :=
      congrArg List.length (e2eSessChalSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] gS' x')
    rw [hb] at ht; exact ht
  rcases gS with _ | _ | _ | _ | _
  · have ht := hT .tr x; have hmul := Nat.mul_le_mul_right (capS + 1) (Nat.add_le_add_right hkB32 1)
    simp +zeta only [prefixLiftQueryCode, NSerS.ofNSerI]; unfold ndesTD; dsimp only [Bij] at ht hmul ⊢; omega
  · have ht := hT .ch x; have hmul := Nat.mul_le_mul_right (capS + 1) (Nat.add_le_add_right hkB32 1)
    simp +zeta only [prefixLiftQueryCode, NSerS.ofNSerI]; unfold ndesTD; dsimp only [Bij] at ht hmul ⊢; omega
  · have ht := hT .dl x; have hmul := Nat.mul_le_mul_right (capS + 1) (Nat.add_le_add_right hkRR 1)
    simp +zeta only [prefixLiftQueryCode, NSerS.ofNSerI]; unfold rrGuardTime ndesTD; dsimp only [Bij] at ht hmul ⊢; omega
  · have ht := hT .ij x; have hmul := Nat.mul_le_mul_right (capS + 1) (Nat.add_le_add_right hkRR 1)
    simp +zeta only [prefixLiftQueryCode, NSerS.ofNSerI]; unfold rrGuardTime ndesTD; dsimp only [Bij] at ht hmul ⊢; omega
  · have ht := hT .cr x
    simp +zeta only [prefixLiftQueryCode, NSerS.ofNSerI]; unfold optBaseTailTD; dsimp only [Bij] at ht ⊢; omega

/-- Tight `MPrimG` upper bound on `(prefixLiftQueryCode ...).XQ` (independent of `capS`):
`≤ 325 * |encode q| + 10100 * max capM (9 * ℓ + 2 ^ 23) + 10 * w + 18000`. -/
theorem prefixLiftQueryCode_XQ_mprim_encode_le (ℓ w capM capS : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    (op : { o // (modelRawTbl ℓ Pt (SessG ℓ) MP o).isSome = true })
    (x : ((prefixLiftIface ℓ Pt MP w hw0).dom (.inl (.inl op))).denote) :
    (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).XQ (.inl (.inl op)) x ≤
      325 * (BitCodec.encode (⟨.inl (.inl op), x⟩ :
          Σ g' : (prefixLiftIface ℓ Pt MP w hw0).Tag,
            ((prefixLiftIface ℓ Pt MP w hw0).dom g').denote)).length +
        10100 * max capM (9 * ℓ + 2 ^ 23) + 10 * w + 18000 := by
  rcases op with ⟨o, ho⟩
  let Bij := prefixWireBij ℓ Pt MP w hw0
  have hMax2 : 9 * ℓ + 2 ^ 23 ≤ max capM (9 * ℓ + 2 ^ 23) := Nat.le_max_right _ _
  by_cases hpow : isPow8E2EOp o = true
  · obtain rfl := (isPow8E2EOp_eq_iff o).1 hpow
    have h1 := prefixLiftQueryCode_XQ_pow8_all ℓ w capM capS Pt MP hw0 hw4 ho x
    have h2 := wordBaseTD_pow17_le_all w
    have hdiv : 2 ^ 17 / w ≤ 2 ^ 17 := Nat.div_le_self _ _
    dsimp only at h1; omega
  · have hpowF : isPow8E2EOp o = false := Bool.eq_false_iff.2 hpow
    change (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).XQ (.inl (.inl ⟨o, ho⟩)) x ≤
      325 * (BitCodec.encode (Bij.toQ (.inl (.inl ⟨o, ho⟩)) x)).length +
        10100 * max capM (9 * ℓ + 2 ^ 23) + 10 * w + 18000
    by_cases hnh : isNonHmacE2EOp o = true
    · have hst := e2eOpSer_stk_le MP (Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0) w o ho hnh
      have hb : ((e2eOpSer MP (Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0) w o ho hnh).2.bits x).length =
          (BitCodec.encode (Bij.toQ (.inl (.inl ⟨o, ho⟩)) x)).length :=
        congrArg List.length (e2eOpSer_bits MP (Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0)
          (Inst2.e2eSessionWireBijR ℓ Pt w hw0) w o ho hnh x)
      by_cases hdyn : isDynAnsE2EOp o = true
      · have hraw_eq := e2eOpRawExt_of_dyn (MP := MP) o hdyn
        have hcap_le := e2eOpGuardCap_le_dyn (MP := MP) o hdyn
        simp +zeta only [prefixLiftQueryCode, hnh, ↓reduceDIte, hpowF, Bool.false_eq_true,
          ↓reduceIte, hraw_eq]
        have ht := e2eOpSer_dyn_time_le MP (Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0) w o ho hnh hdyn x
        rw [hb] at ht
        have hk := e2eOpCod_dyn_layK_le MP (Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0) o ho hdyn
        have hmul := Nat.mul_le_mul (Nat.add_le_add_right hk 1) (Nat.add_le_add_right hcap_le 1)
        unfold ndesTD; dsimp only [Bij] at ht hmul ⊢; omega
      · have hdynF : isDynAnsE2EOp o = false := Bool.eq_false_iff.2 hdyn
        have hRawStat := e2eOpRawExt_of_not_dyn (MP := MP) o hdynF
        have hcap_le := e2eOpGuardCap_le_static (MP := MP) o hdynF hpowF
        have hraw_le := e2eOpRawExt0_le_static (MP := MP) o hdynF
        simp +zeta only [prefixLiftQueryCode, hnh, ↓reduceDIte, hpowF, Bool.false_eq_true,
          ↓reduceIte, hRawStat]
        have ht := e2eOpSer_time_le MP (Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0) w o ho hnh x
        rw [hb] at ht
        have hk := e2eOpCod_layK_le MP (Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0) o ho
        have hmul := Nat.mul_le_mul (Nat.add_le_add_right hk 1) (Nat.add_le_add_right hcap_le 1)
        unfold ndesTD; dsimp only [Bij] at ht hmul ⊢; omega
    · simp +zeta only [prefixLiftQueryCode, hnh, Bool.false_eq_true, ↓reduceDIte]; omega

/-- Uniform linear upper bound on `(prefixLiftQueryCode ...).XQ g x` in query bit-length, `capM`,
`capS`, and `w`. -/
theorem prefixLiftQueryCode_XQ_encode_le (ℓ w capM capS : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    (g : (prefixLiftIface ℓ Pt MP w hw0).Tag)
    (x : ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote) :
    (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).XQ g x ≤
      325 * (BitCodec.encode (⟨g, x⟩ : Σ g' : (prefixLiftIface ℓ Pt MP w hw0).Tag,
          ((prefixLiftIface ℓ Pt MP w hw0).dom g').denote)).length +
        10100 * max capM (9 * ℓ + 2 ^ 23) + 390 * capS + 10 * w + 18000 := by
  rcases g with (op | (s | gS)) | _
  · have h := prefixLiftQueryCode_XQ_mprim_encode_le ℓ w capM capS Pt MP hw0 hw4 op x
    omega
  · nomatch s
  · have h := prefixLiftQueryCode_XQ_sess_encode_le ℓ w capM capS Pt MP hw0 hw4 gS x
    omega
  · simp +zeta only [prefixLiftQueryCode]; omega

/-- **Regime-B `nIO`-slope bound (`488 < 988`)** for `prefixLiftQueryCode`: whenever both
`|encode ⟨g, x⟩| ≤ nB` and `capS ≤ nB` (e.g. `nB = nIO = sessionIOBound ℓ qep n`,
`capS = sessionGameAnsBound ℓ qep n`, `capM = 9 * ℓ + 2 ^ 23`), `XQ g x ≤ 488 * nB +
10100 * max capM (9 * ℓ + 2 ^ 23) + 10 * w + 18000` across **all** tags `g`. -/
theorem prefixLiftQueryCode_XQ_le_of_bound {ℓ w capM capS nB : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    (g : (prefixLiftIface ℓ Pt MP w hw0).Tag)
    (x : ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote)
    (hq : (BitCodec.encode (⟨g, x⟩ : Σ g' : (prefixLiftIface ℓ Pt MP w hw0).Tag,
        ((prefixLiftIface ℓ Pt MP w hw0).dom g').denote)).length ≤ nB)
    (hcapS : capS ≤ nB) :
    (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS).XQ g x ≤
      488 * nB + 10100 * max capM (9 * ℓ + 2 ^ 23) + 10 * w + 18000 := by
  rcases g with (op | (s | gS)) | _
  · have h := prefixLiftQueryCode_XQ_mprim_encode_le ℓ w capM capS Pt MP hw0 hw4 op x
    omega
  · nomatch s
  · have h := prefixLiftQueryCode_XQ_sess_encode_le ℓ w capM capS Pt MP hw0 hw4 gS x
    omega
  · simp +zeta only [prefixLiftQueryCode]; omega

private theorem sessDomSer_bits_ty {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (o : SessOp)
    (ho : sessOpFlat o = true) (v : (sessDomTy ℓ Pt o).denote) :
    (sessDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o ho).bits v =
      (pre ++ sessOpTagBits o) ++ ((sessDomTy ℓ Pt o).bitCodec (sessDom_noTbl o)).encode v := by
  unfold sessDomSer
  rw [prefixedFlatSer_bits]

private theorem pqxdhOpDomSer_bits_ty {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (o : AtomicPqxdhOp)
    (v : (AtomicPqxdhOp.dom ℓ Pt o).denote) :
    (pqxdhOpDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o).bits v =
      (pre ++ BitCodec.encode (opToPTagIdx o)) ++
        ((AtomicPqxdhOp.dom ℓ Pt o).bitCodec (tyFlat_noTbl _ (pqxdhOpDom_tyFlat o))).encode v := by
  unfold pqxdhOpDomSer
  rw [prefixedFlatSer_bits]

private theorem spqrAddEpochSer_bits_ty {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (v : (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)).denote) :
    (spqrAddEpochSer (ℓ := ℓ) (Pt := Pt) w h13 pre).bits v =
      (pre ++ sessOpTagBits (.spqr .spqrChainAddEpoch)) ++
        ((sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)).bitCodec
          (sessDom_noTbl (.spqr .spqrChainAddEpoch))).encode v := by
  change (pre ++ sessOpTagBits (.spqr .spqrChainAddEpoch)) ++
    (noTblSer (w := w) h13 (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch))
      (sessDom_noTbl (.spqr .spqrChainAddEpoch)) []).bits v = _
  rw [noTblSer_bits]

private theorem compIdxFlatArm_bits_ty {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : Nat)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (idx : Nat)
    (t : Ty (atomicSig ℓ Pt)) (ht : tyFlat t = true) {π : List Bool} (v : t.denote) :
    (compIdxFlatArm (ℓ := ℓ) (Pt := Pt) w h13 pre idx t ht (π := π)).bits v =
      (pre ++ BitCodec.encode idx) ++ (t.bitCodec (tyFlat_noTbl t ht)).encode v := by
  change (pre ++ BitCodec.encode idx) ++ (flatSer (w := w) h13 t ht π).bits v = _
  rw [flatSer_bits]

private theorem e2eOp_encode_le_wordEnc {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {ιW : Type}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (hw : 0 < w) (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (BJ : WireBij W J)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (hnh : isNonHmacE2EOp o = true)
    (x : ((e2eIface ℓ Pt W MP J).dom (.inl (.inl ⟨o, ho⟩))).denote) :
    (BitCodec.encode ((e2eWireBij ℓ Pt W MP J BJ).toQ (.inl (.inl ⟨o, ho⟩)) x)).length ≤
      4 * (((e2eIface ℓ Pt W MP J).dom (.inl (.inl ⟨o, ho⟩))).wordEnc w x).length * w + 32 := by
  rw [← e2eOpSer_bits MP J BJ w o ho hnh x]
  have hSess : ∀ (so : SessOp) (hf : sessOpFlat so = true)
      (hok : okListElems (sessDomTy ℓ Pt so) = true) (hns : isNonHmacSessOp so = true)
      (v : (sessDomTy ℓ Pt so).denote),
      ((sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true] so hf).bits v).length ≤
        4 * ((sessDomTy ℓ Pt so).wordEnc w v).length * w + 32 := by
    intro so hf hok hns v
    have htag := sessOpTagBits_len_le so hns
    have he := bitCodec_encode_le_wordEnc hw (sessDomTy ℓ Pt so) (sessDom_noTbl so) hok v
    refine le_of_eq_of_le (congrArg List.length (sessDomSer_bits_ty w regQ_ge13 [false, true] so hf v)) ?_
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact Bool.noConfusion ho
  · exact hSess (.curve .decEncCheck) rfl rfl rfl x
  · exact hSess (.curve .checkRatchetKeyOnCurve) rfl rfl rfl x
  · exact hSess .ptEnc rfl rfl rfl x
  · exact hSess .ptDec rfl rfl rfl x
  · exact hSess (.sym os) rfl (by cases os <;> rfl) (isNonHmacSessOp_sym os hnh) x
  · by_cases h : osp = .spqrChainAddEpoch
    · subst h
      have htag := sessOpTagBits_len_le (.spqr .spqrChainAddEpoch) rfl
      have he := bitCodec_encode_le_wordEnc hw (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch))
        (sessDom_noTbl (.spqr .spqrChainAddEpoch)) rfl x
      change ((spqrAddEpochSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true]).bits x).length ≤
        4 * ((sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)).wordEnc w x).length * w + 32
      rw [spqrAddEpochSer_bits_ty w regQ_ge13 _ x]
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · have hf : sessOpFlat (.spqr osp) = true := by cases osp <;> first | exact absurd rfl h | rfl
      rw [e2eOpSer_spqr_flat MP J w osp ho hnh hf]
      exact hSess (.spqr osp) hf (by cases osp <;> first | exact absurd rfl h | rfl) rfl x
  · have hidx : (BitCodec.encode (opToPTagIdx op)).length ≤ 10 :=
      encode_nat_lt16_len (by cases op <;> decide)
    have hok : okListElems (AtomicPqxdhOp.dom ℓ Pt op) = true := by cases op <;> rfl
    have he := bitCodec_encode_le_wordEnc hw (AtomicPqxdhOp.dom ℓ Pt op)
      (tyFlat_noTbl _ (pqxdhOpDom_tyFlat op)) hok x
    change ((pqxdhOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, false] op).bits x).length ≤
      4 * ((AtomicPqxdhOp.dom ℓ Pt op).wordEnc w x).length * w + 32
    rw [pqxdhOpDomSer_bits_ty w regQ_ge13 _ _ x]
    simp only [List.length_append, List.length_cons, List.length_nil]; omega

private theorem keyIndQT_encode_le_wordEnc {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (S : Setup) (hw : 0 < w) (x : (keyIndQT (ℓ := ℓ) (Pt := Pt) S).denote) :
    (BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt) x)).length ≤
      4 * ((keyIndQT (ℓ := ℓ) (Pt := Pt) S).wordEnc w x).length * w + 32 := by
  have hi := keyIndChalSer_bits (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [] x
  simp only [List.nil_append] at hi
  rw [← hi]
  have he := bitCodec_encode_le_wordEnc hw (keyIndQT (ℓ := ℓ) (Pt := Pt) S)
    (tyFlat_noTbl _ (by rfl)) rfl x
  have hArm : ∀ (pre : List Bool) (n : ℕ) (_hn : n < 16) (t : Ty (atomicSig ℓ Pt))
      (ht : tyFlat t = true) (π : List Bool) (v : t.denote),
      ((compIdxFlatArm (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre n t ht (π := π)).bits v).length ≤
        pre.length + 10 + ((t.bitCodec (tyFlat_noTbl t ht)).encode v).length := by
    intro pre n hn t ht π v
    have hidx := encode_nat_lt16_len hn
    rw [compIdxFlatArm_bits_ty w regQ_ge13 pre n t ht v, List.length_append, List.length_append]
    omega
  have hsid : ∀ (s : (sidT (ℓ := ℓ) (Pt := Pt) S).denote) (pre : List Bool),
      ((sidChalSer (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 pre []).bits s).length ≤
        pre.length + 4 * ((sidT (ℓ := ℓ) (Pt := Pt) S).wordEnc w s).length * w + 12 := by
    intro s pre
    have hs := bitCodec_encode_le_wordEnc hw (sidT (ℓ := ℓ) (Pt := Pt) S)
      (tyFlat_noTbl _ (by rfl)) rfl s
    rcases s with ⟨u, i⟩ | ⟨u, i⟩ | ⟨k, j, o⟩ | ⟨k, j, l⟩ <;> (
      dsimp only [sidChalSer, nserBranch, nserBranchBits]
      refine le_trans (hArm pre _ (by decide) _ _ _ _) ?_
      simp only [sidT, ReductionDsl.Ty.bitCodec, BitCodec.encode, List.length_cons] at hs ⊢
      omega)
  have hSidCase : ∀ (n : ℕ) (_hn : n < 16) (π : List Bool) (s : (sidT (ℓ := ℓ) (Pt := Pt) S).denote)
      (k : ℕ) (_hwe : ((sidT (ℓ := ℓ) (Pt := Pt) S).wordEnc w s).length ≤ k),
      ((sidChalSer (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 ([] ++ BitCodec.encode n) π).bits s).length ≤
        4 * k * w + 32 := by
    intro n hn π s k hwe
    have hni := encode_nat_lt16_len hn
    have hs := hsid s ([] ++ BitCodec.encode n)
    rw [sidChalSer_bits] at hs ⊢
    simp only [List.nil_append, List.length_append] at hs ⊢
    nlinarith
  rcases x with u | u | ⟨k, j⟩ | ⟨k, j, o⟩ | ⟨u, i, b⟩ | ⟨u, i, b⟩ | ⟨k, j, o, h⟩ |
      ⟨k, j, l, h⟩ | sid | inp | ⟨⟩ | sid | pk | ⟨k, j⟩
  · exact le_trans (hArm [] 0 (by decide) _ _ _ _) (by simp only [keyIndQT, ReductionDsl.Ty.bitCodec, BitCodec.encode, List.length_cons, List.length_nil] at he ⊢; omega)
  · exact le_trans (hArm [] 1 (by decide) _ _ _ _) (by simp only [keyIndQT, ReductionDsl.Ty.bitCodec, BitCodec.encode, List.length_cons, List.length_nil] at he ⊢; omega)
  · exact le_trans (hArm [] 2 (by decide) _ _ _ _) (by simp only [keyIndQT, ReductionDsl.Ty.bitCodec, BitCodec.encode, List.length_cons, List.length_nil] at he ⊢; omega)
  · exact le_trans (hArm [] 3 (by decide) _ _ _ _) (by simp only [keyIndQT, ReductionDsl.Ty.bitCodec, BitCodec.encode, List.length_cons, List.length_nil] at he ⊢; omega)
  · exact le_trans (hArm [] 4 (by decide) _ _ _ _) (by simp only [keyIndQT, ReductionDsl.Ty.bitCodec, BitCodec.encode, List.length_cons, List.length_nil] at he ⊢; omega)
  · exact le_trans (hArm [] 5 (by decide) _ _ _ _) (by simp only [keyIndQT, ReductionDsl.Ty.bitCodec, BitCodec.encode, List.length_cons, List.length_nil] at he ⊢; omega)
  · exact le_trans (hArm [] 6 (by decide) _ _ _ _) (by simp only [keyIndQT, ReductionDsl.Ty.bitCodec, BitCodec.encode, List.length_cons, List.length_nil] at he ⊢; omega)
  · exact le_trans (hArm [] 7 (by decide) _ _ _ _) (by simp only [keyIndQT, ReductionDsl.Ty.bitCodec, BitCodec.encode, List.length_cons, List.length_nil] at he ⊢; omega)
  · exact hSidCase 8 (by decide) _ sid _ (by simp [keyIndQT, ReductionDsl.Ty.wordEnc]; omega)
  · exact le_trans (hArm [] 9 (by decide) _ _ _ _) (by simp only [keyIndQT, ReductionDsl.Ty.bitCodec, BitCodec.encode, List.length_cons, List.length_nil] at he ⊢; omega)
  · exact le_trans (hArm [] 10 (by decide) _ _ _ _) (by simp [ReductionDsl.Ty.bitCodec, BitCodec.encode])
  · exact hSidCase 11 (by decide) _ sid _ (by simp [keyIndQT, ReductionDsl.Ty.wordEnc]; omega)
  · exact le_trans (hArm [] 12 (by decide) _ _ _ _) (by simp only [keyIndQT, ReductionDsl.Ty.bitCodec, BitCodec.encode, List.length_cons, List.length_nil] at he ⊢; omega)
  · exact le_trans (hArm [] 13 (by decide) _ _ _ _) (by simp only [keyIndQT, ReductionDsl.Ty.bitCodec, BitCodec.encode, List.length_cons, List.length_nil] at he ⊢; omega)

/-- Linear upper bound on `(compKindQueryCode ...).XQ g x` in `wordEnc`-words (`* w`) and `cap`
(matching `PqQuerySer.XQ_le`). -/
theorem compKindQueryCode_XQ_wordEnc_le (S : Setup) (ℓ w cap : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (hw4 : 4 ≤ w)
    (g : (compKindIface S ℓ Pt MP w hw).Tag)
    (x : ((compKindIface S ℓ Pt MP w hw).dom g).denote) :
    (compKindQueryCode S ℓ Pt MP w hw hw4 cap).XQ g x ≤
      1300 * (((compKindIface S ℓ Pt MP w hw).dom g).wordEnc w x).length * w +
        10100 * max cap (9 * ℓ + 2 ^ 23) + 10 * w + 30000 := by
  rcases g with (⟨o, ho⟩ | (s | gK)) | _
  · by_cases hnh : isNonHmacE2EOp o = true
    · have h1 := compKindQueryCode_XQ_encode_le S ℓ w cap Pt MP hw hw4 (.inl (.inl ⟨o, ho⟩)) x
      have h2 := e2eOp_encode_le_wordEnc hw MP (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw)
        (Inst1.e2eKeyIndWireBijR S ℓ Pt w hw) o ho hnh x
      change (compKindQueryCode S ℓ Pt MP w hw hw4 cap).XQ (.inl (.inl ⟨o, ho⟩)) x ≤
        325 * (BitCodec.encode ((compKindBij S ℓ Pt MP w hw).toQ (.inl (.inl ⟨o, ho⟩)) x)).length +
          10100 * max cap (9 * ℓ + 2 ^ 23) + 10 * w + 18000 at h1
      change (BitCodec.encode ((compKindBij S ℓ Pt MP w hw).toQ (.inl (.inl ⟨o, ho⟩)) x)).length ≤ _ at h2
      nlinarith
    · simp only [compKindQueryCode, hnh, Bool.false_eq_true, ↓reduceDIte]; omega
  · nomatch s
  · cases (gK : E2EKeyIndTag)
    let x0 : (keyIndQT (ℓ := ℓ) (Pt := Pt) S).denote := x
    have h1 := compKindQueryCode_XQ_encode_le S ℓ w cap Pt MP hw hw4 (.inl (.inr (.inr .keyInd))) x
    have h2 := keyIndQT_encode_le_wordEnc S hw x0
    change (compKindQueryCode S ℓ Pt MP w hw hw4 cap).XQ (.inl (.inr (.inr .keyInd))) x ≤
      325 * ([true] ++ BitCodec.encode (keyIndQdec x0)).length +
        10100 * max cap (9 * ℓ + 2 ^ 23) + 10 * w + 18000 at h1
    simp only [List.length_append, List.length_singleton] at h1
    change (compKindQueryCode S ℓ Pt MP w hw hw4 cap).XQ (.inl (.inr (.inr .keyInd))) x ≤
      1300 * ((keyIndQT (ℓ := ℓ) (Pt := Pt) S).wordEnc w x0).length * w +
        10100 * max cap (9 * ℓ + 2 ^ 23) + 10 * w + 30000
    rw [Nat.mul_assoc 4] at h2
    rw [Nat.mul_assoc 1300]
    omega
  · simp only [compKindQueryCode]; omega

end QueryAssembly

/-! ## 5. Honest Answer-Validity Bridges (`compKindAnsPred` & `prefixLiftAnsPred`) -/

section HonestAns

theorem sessionGameAnsBound_le_sessionIOBound (ℓ qep n : ℕ) :
    sessionGameAnsBound ℓ qep n ≤ sessionIOBound ℓ qep n := by
  unfold sessionIOBound
  omega

theorem shortAnsAt_mono {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {b₁ b₂ : spec.Domain → ℕ} {q : spec.Domain} {a : spec.Range q}
    (h : ShortAnsAt spec b₁ q a) (hle : b₁ q ≤ b₂ q) : ShortAnsAt spec b₂ q a := by
  unfold ShortAnsAt at h ⊢
  omega

theorem prefixLiftAnsPred_mono {ℓ w capM₁ capM₂ capS₁ capS₂ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (_hleM : capM₁ ≤ capM₂) (hleS : capS₁ ≤ capS₂)
    {g : (prefixLiftIface ℓ Pt MP w hw0).Tag}
    {x : ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote}
    {y : ((prefixLiftIface ℓ Pt MP w hw0).cod g).denote}
    (h : prefixLiftAnsPred ℓ Pt MP w hw0 capM₁ capS₁ g x y) :
    prefixLiftAnsPred ℓ Pt MP w hw0 capM₂ capS₂ g x y := by
  rcases g with (⟨o, ho⟩ | (s | gS)) | _
  · exact h
  · nomatch s
  · rcases gS with _ | _ | _ | _ | _
    · dsimp only [prefixLiftAnsPred] at h ⊢; exact shortAnsAt_mono h hleS
    · dsimp only [prefixLiftAnsPred] at h ⊢; exact shortAnsAt_mono h hleS
    · dsimp only [prefixLiftAnsPred] at h ⊢; exact ⟨shortAnsAt_mono h.1 hleS, h.2⟩
    · dsimp only [prefixLiftAnsPred] at h ⊢; exact ⟨shortAnsAt_mono h.1 hleS, h.2⟩
    · dsimp only [prefixLiftAnsPred] at h ⊢; exact shortAnsAt_mono h hleS
  · trivial

/-- Exact op-for-op equality between `mprimTightBudget ℓ` and `e2eOpGuardCap ℓ o` across all 38
tabled `MPrimG` operations in `modelRawTbl`. -/
theorem mprimTightBudget_le_e2eOpGuardCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (BJ : WireBij W J)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt W MP o).isSome = true)
    (x : ((e2eIface ℓ Pt W MP J).dom (.inl (.inl ⟨o, ho⟩))).denote)
    {bW : W.Domain → ℕ} :
    ansBudgetSum (mprimTightBudget ℓ) bW
        ((e2eWireBij ℓ Pt W MP J BJ).toQ (.inl (.inl ⟨o, ho⟩)) x) ≤
      e2eOpGuardCap ℓ o := by
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact Bool.noConfusion ho
  · simp [e2eWireBij, liftToQ, e2ePrimBij, e2eToP, modelRawTbl, e2eRawTbl,
      Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPE,
      Computational.Proofs.ReductionDsl.OpQuery.WireBij.lift, Option.get, Sum.elim,
      ansBudgetSum, mprimTightBudget, sessPrimTightAnsBudget, e2eOpGuardCap]
  · simp [e2eWireBij, liftToQ, e2ePrimBij, e2eToP, modelRawTbl, e2eRawTbl,
      Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPE,
      Computational.Proofs.ReductionDsl.OpQuery.WireBij.lift, Option.get, Sum.elim,
      ansBudgetSum, mprimTightBudget, sessPrimTightAnsBudget, e2eOpGuardCap]
  · simp [e2eWireBij, liftToQ, e2ePrimBij, e2eToP, modelRawTbl, e2eRawTbl,
      Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPE,
      Computational.Proofs.ReductionDsl.OpQuery.WireBij.lift, Option.get, Sum.elim,
      ansBudgetSum, mprimTightBudget, sessPrimTightAnsBudget, e2eOpGuardCap]
  · simp [e2eWireBij, liftToQ, e2ePrimBij, e2eToP, modelRawTbl, e2eRawTbl,
      Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPE,
      Computational.Proofs.ReductionDsl.OpQuery.WireBij.lift, Option.get, Sum.elim,
      ansBudgetSum, mprimTightBudget, sessPrimTightAnsBudget, e2eOpGuardCap]
  · cases os <;>
      simp [e2eWireBij, liftToQ, e2ePrimBij, e2eToP, modelRawTbl, e2eRawTbl,
        Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPE,
        Computational.Proofs.ReductionDsl.OpQuery.WireBij.lift, Option.get, Sum.elim,
        ansBudgetSum, mprimTightBudget, sessPrimTightAnsBudget, e2eOpGuardCap]
  · cases osp <;>
      simp [e2eWireBij, liftToQ, e2ePrimBij, e2eToP, modelRawTbl, e2eRawTbl,
        Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPE,
        Computational.Proofs.ReductionDsl.OpQuery.WireBij.lift, Option.get, Sum.elim,
        ansBudgetSum, mprimTightBudget, sessPrimTightAnsBudget, e2eOpGuardCap]
  · cases op <;> (try rcases x with ⟨_, _, _⟩) <;> (try rcases x with ⟨_, _⟩) <;>
      simp [e2eWireBij, liftToQ, e2ePrimBij, e2eToP, modelRawTbl, e2eRawTbl, pqxdhRawEntry,
        Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPP,
        Computational.Proofs.ReductionDsl.OpQuery.WireBij.lift, Option.get, Sum.elim,
        pqxdhQ, ansBudgetSum, mprimTightBudget, primTightAnsBudget, e2eOpGuardCap]

/-- Every `mprimAnsBudget ℓ` fits inside `e2eOpRawExt ℓ o |encode q|` across all 38 tabled
`MPrimG` operations in `modelRawTbl`. -/
theorem mprimAnsBudget_le_e2eOpRawExt {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (BJ : WireBij W J)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt W MP o).isSome = true)
    (x : ((e2eIface ℓ Pt W MP J).dom (.inl (.inl ⟨o, ho⟩))).denote)
    {bW : W.Domain → ℕ} :
    let q := (e2eWireBij ℓ Pt W MP J BJ).toQ (.inl (.inl ⟨o, ho⟩)) x
    ansBudgetSum (mprimAnsBudget ℓ) bW q ≤ e2eOpRawExt ℓ o (BitCodec.encode q).length := by
  dsimp only
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact Bool.noConfusion ho
  · simp [e2eWireBij, liftToQ, e2ePrimBij, e2eToP, modelRawTbl, e2eRawTbl,
      Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPE,
      Computational.Proofs.ReductionDsl.OpQuery.WireBij.lift, Option.get, Sum.elim,
      ansBudgetSum, mprimAnsBudget, sessPrimAnsBudget, e2eOpRawExt]
  · simp [e2eWireBij, liftToQ, e2ePrimBij, e2eToP, modelRawTbl, e2eRawTbl,
      Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPE,
      Computational.Proofs.ReductionDsl.OpQuery.WireBij.lift, Option.get, Sum.elim,
      ansBudgetSum, mprimAnsBudget, sessPrimAnsBudget, e2eOpRawExt]
  · simp [e2eWireBij, liftToQ, e2ePrimBij, e2eToP, modelRawTbl, e2eRawTbl,
      Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPE,
      Computational.Proofs.ReductionDsl.OpQuery.WireBij.lift, Option.get, Sum.elim,
      ansBudgetSum, mprimAnsBudget, sessPrimAnsBudget, e2eOpRawExt]
  · simp [e2eWireBij, liftToQ, e2ePrimBij, e2eToP, modelRawTbl, e2eRawTbl,
      Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPE,
      Computational.Proofs.ReductionDsl.OpQuery.WireBij.lift, Option.get, Sum.elim,
      ansBudgetSum, mprimAnsBudget, sessPrimAnsBudget, e2eOpRawExt]
  · have hsub : ∀ sq : SessPrimQuery ℓ Pt,
        (BitCodec.encode sq).length ≤
          (BitCodec.encode (Sum.inl (Sum.inr sq) : (MPrimG ℓ Pt + W).Domain)).length := by
      intro sq
      change (BitCodec.encode sq).length ≤ (false :: true :: BitCodec.encode sq).length
      simp; omega
    cases os <;>
      { dsimp only [e2eWireBij, liftToQ, e2ePrimBij, e2eToP, modelRawTbl, e2eRawTbl,
          Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPE,
          Computational.Proofs.ReductionDsl.OpQuery.WireBij.lift, Option.get, Sum.elim,
          ansBudgetSum, mprimAnsBudget, sessPrimAnsBudget, e2eOpRawExt]
        first | omega |
          (refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_right (hsub _) _) _); omega) }
  · cases osp <;>
      simp [e2eWireBij, liftToQ, e2ePrimBij, e2eToP, modelRawTbl, e2eRawTbl,
        Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPE,
        Computational.Proofs.ReductionDsl.OpQuery.WireBij.lift, Option.get, Sum.elim,
        ansBudgetSum, mprimAnsBudget, sessPrimAnsBudget, e2eOpRawExt]
  · cases op <;> (try rcases x with ⟨_, _, _⟩) <;> (try rcases x with ⟨_, _⟩) <;>
      simp [e2eWireBij, liftToQ, e2ePrimBij, e2eToP, modelRawTbl, e2eRawTbl, pqxdhRawEntry,
        Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPP,
        Computational.Proofs.ReductionDsl.OpQuery.WireBij.lift, Option.get, Sum.elim,
        pqxdhQ, ansBudgetSum, mprimAnsBudget, primAnsBudget, e2eOpRawExt]

/-- **Direct bridge from `ansBudgetSum (mprimTightBudget ℓ) (keyIndAnsBudget S)` to `compKindAnsPred`:**
holds for every `(g, x, y)` whenever `2 ^ 17 ≤ cap` (in particular `9 * ℓ + 2 ^ 23 ≤ cap`). -/
theorem compKindAnsPred_of_shortAnsAt {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (hcap : 9 * ℓ + 2 ^ 23 ≤ cap)
    (g : (compKindIface S ℓ Pt MP w hw).Tag)
    (x : ((compKindIface S ℓ Pt MP w hw).dom g).denote)
    (y : ((compKindIface S ℓ Pt MP w hw).cod g).denote)
    (hShort : ShortAnsAt (MPrimG ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimTightBudget ℓ) (keyIndAnsBudget S))
      ((compKindBij S ℓ Pt MP w hw).toQ g x)
      ((compKindBij S ℓ Pt MP w hw).ansFwd g x y)) :
    compKindAnsPred S ℓ Pt MP w hw cap g x y := by
  rcases g with (⟨o, ho⟩ | (s | gK)) | _
  · intro _
    exact shortAnsAt_mono hShort
      (mprimTightBudget_le_e2eOpGuardCap MP (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw)
        (Inst1.e2eKeyIndWireBijR S ℓ Pt w hw) o ho x)
  · nomatch s
  · cases (gK : E2EKeyIndTag)
    dsimp only [compKindAnsPred]
    refine shortAnsAt_mono hShort ?_
    change keyIndAnsBudget S (keyIndQdec x) ≤ cap
    dsimp only [keyIndAnsBudget]
    omega
  · trivial

/-- **`prefixLiftAnsPred` from `ShortAnsAt` under `ansBudgetSum (mprimTightBudget ℓ) (fun _ => bSess)`
plus `rrFitsW w` on `.dl`/`.ij`** (`bSess ≤ capS`). -/
theorem prefixLiftAnsPred_of_shortAnsAt {ℓ w capM capS bSess : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    (_hcapM : 9 * ℓ + 2 ^ 23 ≤ capM) (hcapS : bSess ≤ capS)
    (g : (prefixLiftIface ℓ Pt MP w hw0).Tag)
    (x : ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote)
    (y : ((prefixLiftIface ℓ Pt MP w hw0).cod g).denote)
    (hShort : ShortAnsAt (MPrimG ℓ Pt + SessG ℓ)
      (ansBudgetSum (mprimTightBudget ℓ) (fun _ => bSess))
      ((prefixWireBij ℓ Pt MP w hw0).toQ g x)
      ((prefixWireBij ℓ Pt MP w hw0).ansFwd g x y))
    (hRR : match g with
      | .inl (.inr (.inr .dl)) => rrFitsW w (y.map (recvResultDec (ℓ := ℓ) (Pt := Pt)))
      | .inl (.inr (.inr .ij)) => rrFitsW w (y.map (recvResultDec (ℓ := ℓ) (Pt := Pt)))
      | _ => True) :
    prefixLiftAnsPred ℓ Pt MP w hw0 capM capS g x y := by
  rcases g with (⟨o, ho⟩ | (s | gS)) | _
  · intro _
    exact shortAnsAt_mono hShort
      (mprimTightBudget_le_e2eOpGuardCap MP (Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0)
        (Inst2.e2eSessionWireBijR ℓ Pt w hw0) o ho x)
  · nomatch s
  · rcases gS with _ | _ | _ | _ | _
    · dsimp only [prefixLiftAnsPred]; exact shortAnsAt_mono hShort hcapS
    · dsimp only [prefixLiftAnsPred]; exact shortAnsAt_mono hShort hcapS
    · refine ⟨?_, hRR⟩
      rw [shortAnsAt_prefixWire_iff] at hShort ⊢
      exact le_trans hShort hcapS
    · refine ⟨?_, hRR⟩
      rw [shortAnsAt_prefixWire_iff] at hShort ⊢
      exact le_trans hShort hcapS
    · dsimp only [prefixLiftAnsPred]; exact shortAnsAt_mono hShort hcapS
  · trivial

/-- Helper converting `BhAnsWordWFSat`-style counter bounds `t < 2 ^ 32 ∧ i < 2 ^ 33` (`33 ≤ w`)
into `rrFitsW w`. -/
theorem rrFitsW_of_lt_33 {M : Type} {w : ℕ} (hw33 : 33 ≤ w) (r : Option (CryptoGames.SM.RecvResult M))
    (h : ∀ t i m, r = some (.accepted t i m) → t < 2 ^ 32 ∧ i < 2 ^ 33) :
    rrFitsW w r := by
  rcases r with _ | (_ | ⟨t, i, m⟩)
  · trivial
  · trivial
  · obtain ⟨ht, hi⟩ := h t i m rfl
    have h32 : 2 ^ 32 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    have h33 : 2 ^ 33 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw33
    exact ⟨by unfold Fits; omega, by unfold Fits; omega⟩

private theorem mprimAnsEnc_dflt_len_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (hPt : ptWidth Pt ≤ 512) (mq : (MPrimG ℓ Pt).Domain) :
    (mprimAnsEnc ℓ Pt mq
      (match mq with
       | .inl p => primDflt p
       | .inr q => @Inhabited.default _ (instInhabitedSessPrimRange ℓ Pt q))).length ≤
      1024 := by
  rcases mq with pq | ⟨op, args⟩
  · cases pq <;>
      first
      | (change 1 ≤ 1024; omega)
      | (change 2 ≤ 1024; omega)
      | (change 3 ≤ 1024; omega)
  · rcases op with os | og | osp | _ | _ | oc | _
    · cases os with
      | sessionKeyPairGen =>
          dsimp only [mprimAnsEnc, sessPrimSpec]
          rw [encode_prod_len, encode_publicKey_len, encode_bitvec_len]; omega
      | sessionRootCreateChain => change 1 ≤ 1024; omega
      | chainStep => change 1 ≤ 1024; omega
      | deriveMsgKeys =>
          dsimp only [mprimAnsEnc, sessPrimSpec]
          rw [encode_prod_len, encode_prod_len, encode_prod_len]
          simp only [encode_bitvec_len]; omega
      | aes256CbcEnc => change 1 ≤ 1024; omega
      | aes256CbcDec => change 1 ≤ 1024; omega
      | signalMsgEncode => change 1 ≤ 1024; omega
      | signalMsgVerifyMac => change 1 ≤ 1024; omega
      | hmacSha256Op _ =>
          dsimp only [mprimAnsEnc, sessPrimSpec]
          rw [encode_bitvec_len]; omega
      | aes256EncBlock =>
          dsimp only [mprimAnsEnc, sessPrimSpec]
          rw [encode_bitvec_len]; omega
      | aes256DecBlock =>
          dsimp only [mprimAnsEnc, sessPrimSpec]
          rw [encode_bitvec_len]; omega
    · cases og with
      | ptBase =>
          dsimp only [mprimAnsEnc, sessPrimSpec, instInhabitedSessPrimRange, instInhabitedSessCod]
          change ptWidth Pt ≤ 1024; omega
      | ptLam =>
          dsimp only [mprimAnsEnc, sessPrimSpec, instInhabitedSessPrimRange, instInhabitedSessCod]
          change ptWidth Pt ≤ 1024; omega
      | ptDh =>
          dsimp only [mprimAnsEnc, sessPrimSpec, instInhabitedSessPrimRange, instInhabitedSessCod]
          change ptWidth Pt ≤ 1024; omega
      | ptIsZero => change 1 ≤ 1024; omega
      | ptEq => change 1 ≤ 1024; omega
      | ptEncBytes => change 1 ≤ 1024; omega
      | extractPrfTag =>
          dsimp only [mprimAnsEnc, sessPrimSpec]
          rw [encode_bitvec_len]; omega
      | rootExpandPrg =>
          dsimp only [mprimAnsEnc, sessPrimSpec]
          rw [encode_prod_len]; simp only [encode_bitvec_len]; omega
    · cases osp with
      | spqrV1InitOp => change 1 ≤ 1024; omega
      | spqrNegotiateInit => change 2 ≤ 1024; omega
      | spqrBraidSend => change 2 ≤ 1024; omega
      | spqrBraidRecv => change 3 ≤ 1024; omega
      | spqrChainFromVn => change 1 ≤ 1024; omega
      | spqrChainAddEpoch => change 2 ≤ 1024; omega
      | spqrChainNextKey => change 2 ≤ 1024; omega
      | kem768FromSeed => change 3 ≤ 1024; omega
      | kem768Encaps1 => change 1 ≤ 1024; omega
      | kem768Encaps2 => change 1 ≤ 1024; omega
      | kem768Decaps => change 1 ≤ 1024; omega
      | kem768ValidPk => change 1 ≤ 1024; omega
    · dsimp only [mprimAnsEnc, sessPrimSpec]
      rw [encode_publicKey_len]; omega
    · change 1 ≤ 1024; omega
    · cases oc <;> { change 1 ≤ 1024; omega }
    · dsimp only [mprimAnsEnc, sessPrimSpec, instInhabitedSessPrimRange, instInhabitedSessCod]
      change ptWidth Pt ≤ 1024; omega

/-- **`modelDflt` fallback validity (`hd`) for `prefixLiftAnsPred`** (`8 * ℓ + 1024 ≤ capM`,
`1 ≤ capS`). -/
theorem prefixLiftAnsPred_dflt {ℓ w capM capS : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (hPt : ptWidth Pt ≤ 512) (_hcapM : 8 * ℓ + 1024 ≤ capM) (hcapS : 1 ≤ capS)
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    (g : (prefixLiftIface ℓ Pt MP w hw0).Tag)
    (x : ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote) :
    prefixLiftAnsPred ℓ Pt MP w hw0 capM capS g x
      ((prefixLiftIface ℓ Pt MP w hw0).dec g x
        (modelDflt ℓ Pt (SessG ℓ) bhModelSmDefault
          ((prefixLiftIface ℓ Pt MP w hw0).enc g x))) := by
  let B := prefixWireBij ℓ Pt MP w hw0
  rcases g with (⟨o, ho⟩ | (s | gS)) | _
  · intro _
    have h1 := mprimAnsEnc_dflt_len_le (ℓ := ℓ) hPt
    have hg := one_zero_two_four_le_e2eOpGuardCap ℓ o
    rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
    · exact Bool.noConfusion ho
    · have hq := h1 (.inr ⟨.curve .decEncCheck, x⟩)
      dsimp only [prefixLiftAnsPred]
      rw [shortAnsAt_prefixWire_iff]
      dsimp only [B, prefixWireBij, e2eWireBij, liftToQ, liftAnsFwd, e2ePrimBij, e2eToP,
        Computational.Proofs.ReductionDsl.OpQuery.WireBij.lift, prefixLiftIface, e2eIface, liftIface,
        addRest, withOpQ, Sum.elim, Option.get, modelRawTbl, e2eRawTbl,
        Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPE, modelDflt, prefixWireAnsEnc]
      exact le_trans hq hg
    · have hq := h1 (.inr ⟨.curve .checkRatchetKeyOnCurve, x⟩)
      dsimp only [prefixLiftAnsPred]
      rw [shortAnsAt_prefixWire_iff]
      dsimp only [B, prefixWireBij, e2eWireBij, liftToQ, liftAnsFwd, e2ePrimBij, e2eToP,
        Computational.Proofs.ReductionDsl.OpQuery.WireBij.lift, prefixLiftIface, e2eIface, liftIface,
        addRest, withOpQ, Sum.elim, Option.get, modelRawTbl, e2eRawTbl,
        Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPE, modelDflt, prefixWireAnsEnc]
      exact le_trans hq hg
    · have hq := h1 (.inr ⟨.ptEnc, x⟩)
      dsimp only [prefixLiftAnsPred]
      rw [shortAnsAt_prefixWire_iff]
      dsimp only [B, prefixWireBij, e2eWireBij, liftToQ, liftAnsFwd, e2ePrimBij, e2eToP,
        Computational.Proofs.ReductionDsl.OpQuery.WireBij.lift, prefixLiftIface, e2eIface, liftIface,
        addRest, withOpQ, Sum.elim, Option.get, modelRawTbl, e2eRawTbl,
        Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPE, modelDflt, prefixWireAnsEnc]
      exact le_trans hq hg
    · have hq := h1 (.inr ⟨.ptDec, x⟩)
      dsimp only [prefixLiftAnsPred]
      rw [shortAnsAt_prefixWire_iff]
      dsimp only [B, prefixWireBij, e2eWireBij, liftToQ, liftAnsFwd, e2ePrimBij, e2eToP,
        Computational.Proofs.ReductionDsl.OpQuery.WireBij.lift, prefixLiftIface, e2eIface, liftIface,
        addRest, withOpQ, Sum.elim, Option.get, modelRawTbl, e2eRawTbl,
        Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPE, modelDflt, prefixWireAnsEnc]
      exact le_trans hq hg
    · let d0 := @Inhabited.default _ (instInhabitedSessPrimRange ℓ Pt ⟨.sym os, symIn ℓ Pt os x⟩)
      have hfwd : symOutInv ℓ Pt os (symOut ℓ Pt os d0) = d0 := symOutInv_symOut ℓ Pt os d0
      have hq := h1 (.inr ⟨.sym os, symIn ℓ Pt os x⟩)
      dsimp only [prefixLiftAnsPred]
      rw [shortAnsAt_prefixWire_iff]
      dsimp only [B, prefixWireBij, e2eWireBij, e2eAnsFwd, liftToQ, liftAnsFwd, e2ePrimBij, e2eToP,
        Computational.Proofs.ReductionDsl.OpQuery.WireBij.lift, prefixLiftIface, e2eIface, liftIface,
        addRest, withOpQ, Sum.elim, Option.get, modelRawTbl, e2eRawTbl,
        Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPE, modelDflt, prefixWireAnsEnc]
      change (mprimAnsEnc ℓ Pt (.inr ⟨.sym os, symIn ℓ Pt os x⟩)
        (symOutInv ℓ Pt os (symOut ℓ Pt os d0))).length ≤ e2eOpGuardCap ℓ _
      rw [hfwd]
      exact le_trans hq hg
    · let d0 := @Inhabited.default _ (instInhabitedSessPrimRange ℓ Pt ⟨.spqr osp, spqrIn ℓ Pt osp x⟩)
      have hfwd : spqrOutInv ℓ Pt osp (spqrOut ℓ Pt osp d0) = d0 := spqrOutInv_spqrOut ℓ Pt osp d0
      have hq := h1 (.inr ⟨.spqr osp, spqrIn ℓ Pt osp x⟩)
      dsimp only [prefixLiftAnsPred]
      rw [shortAnsAt_prefixWire_iff]
      dsimp only [B, prefixWireBij, e2eWireBij, e2eAnsFwd, liftToQ, liftAnsFwd, e2ePrimBij, e2eToP,
        Computational.Proofs.ReductionDsl.OpQuery.WireBij.lift, prefixLiftIface, e2eIface, liftIface,
        addRest, withOpQ, Sum.elim, Option.get, modelRawTbl, e2eRawTbl,
        Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPE, modelDflt, prefixWireAnsEnc]
      change (mprimAnsEnc ℓ Pt (.inr ⟨.spqr osp, spqrIn ℓ Pt osp x⟩)
        (spqrOutInv ℓ Pt osp (spqrOut ℓ Pt osp d0))).length ≤ e2eOpGuardCap ℓ _
      rw [hfwd]
      exact le_trans hq hg
    · have hfwd : pqxdhRawEnc ℓ Pt op x (pqxdhRawDec ℓ Pt op x (primDflt (pqxdhQ ℓ Pt op x))) =
          primDflt (pqxdhQ ℓ Pt op x) := pqxdhRawEnc_dec ℓ Pt op x _
      have hq := h1 (.inl (pqxdhQ ℓ Pt op x))
      dsimp only [prefixLiftAnsPred]
      rw [shortAnsAt_prefixWire_iff]
      dsimp only [B, prefixWireBij, e2eWireBij, e2eAnsFwd, liftToQ, liftAnsFwd, e2ePrimBij, e2eToP,
        Computational.Proofs.ReductionDsl.OpQuery.WireBij.lift, prefixLiftIface, e2eIface, liftIface,
        addRest, withOpQ, Sum.elim, Option.get, modelRawTbl, e2eRawTbl, pqxdhRawEntry,
        Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPP, modelDflt, prefixWireAnsEnc]
      rw [hfwd]
      exact le_trans hq hg
  · nomatch s
  · rcases gS with _ | _ | _ | _ | _
    · dsimp only [prefixLiftAnsPred]; rw [shortAnsAt_prefixWire_iff]
      exact hcapS
    · dsimp only [prefixLiftAnsPred]; rw [shortAnsAt_prefixWire_iff]
      exact hcapS
    · dsimp only [prefixLiftAnsPred]; rw [shortAnsAt_prefixWire_iff]
      exact ⟨hcapS, trivial⟩
    · dsimp only [prefixLiftAnsPred]; rw [shortAnsAt_prefixWire_iff]
      exact ⟨hcapS, trivial⟩
    · dsimp only [prefixLiftAnsPred]; rw [shortAnsAt_prefixWire_iff]
      exact hcapS
  · trivial

/-- Combined `MPrimG ℓ Pt` oracle (`primImpl MP.P + MP.sp.impl`) satisfies
`AnswersFitAt (mprimTightBudget ℓ)`. -/
theorem mprimArgs_tightShortAnsAt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimArgs ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) :
    AnswersFitAt (mprimTightBudget ℓ) (primImpl MP.P + MP.sp.impl) :=
  answersFitAt_sum (primImpl_tightShortAnsAt hP hSpqr)
    (sessPrimImpl_tightShortAnsAt ℓ Pt hPt MP.sp.C MP.sp.K MP.sp.Dh MP.sp.encPt MP.sp.encT
      MP.sp.decT MP.sp.lam)

/-- Helper: every tabled op `o` in `modelRawTbl` evaluates deterministically under `MP.sim W`, so
any `u ∈ support (MP.sim W ((e2eIface ...).enc (.inl (.inl ⟨o, ho⟩)) x))` maps via `ansFwd` to a
`ShortAnsAt (MPrimG ℓ Pt) (mprimTightBudget ℓ)` witness. -/
private theorem e2eOp_sim_shortAnsAt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimArgs ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (BJ : WireBij W J)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt W MP o).isSome = true)
    (x : ((e2eIface ℓ Pt W MP J).dom (.inl (.inl ⟨o, ho⟩))).denote)
    (u : (unifSpec + (MPrimG ℓ Pt + W)).Range
      ((e2eIface ℓ Pt W MP J).enc (.inl (.inl ⟨o, ho⟩)) x))
    (hu : u ∈ support (MP.sim W ((e2eIface ℓ Pt W MP J).enc (.inl (.inl ⟨o, ho⟩)) x))) :
    ShortAnsAt (MPrimG ℓ Pt + W)
      (ansBudgetSum (mprimTightBudget ℓ) (fun _ => 0))
      ((e2eWireBij ℓ Pt W MP J BJ).toQ (.inl (.inl ⟨o, ho⟩)) x)
      ((e2eWireBij ℓ Pt W MP J BJ).ansFwd (.inl (.inl ⟨o, ho⟩)) x
        ((e2eIface ℓ Pt W MP J).dec (.inl (.inl ⟨o, ho⟩)) x u)) := by
  have hMP := mprimArgs_tightShortAnsAt hPt MP hP hSpqr
  revert u hu
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact Bool.noConfusion ho
  · dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get, modelRawTbl, e2eRawTbl,
      Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPE,
      CryptoVerification.E2E.RAM.ModelPrimArgs.sim,
      CryptoVerification.E2E.RAM.SessPrimArgs.impl, sessPrimImpl,
      e2eWireBij, liftToQ, liftAnsFwd, e2ePrimBij, e2eToP,
      Computational.Proofs.ReductionDsl.OpQuery.WireBij.lift]
    intro u hu
    rw [liftM_pure, support_pure] at hu
    have hu' := Set.mem_singleton_iff.1 hu
    rw [hu']
    have hs := hMP (.inr ⟨.curve .decEncCheck, x⟩) _ (by
      change _ ∈ support (pure _)
      rw [support_pure]; exact Set.mem_singleton _)
    exact (shortAnsAt_sum_inl_iff (MPrimG ℓ Pt) W (mprimTightBudget ℓ)
      (fun _ => 0) (.inr ⟨.curve .decEncCheck, x⟩) _).2 hs
  · dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get, modelRawTbl, e2eRawTbl,
      Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPE,
      CryptoVerification.E2E.RAM.ModelPrimArgs.sim,
      CryptoVerification.E2E.RAM.SessPrimArgs.impl, sessPrimImpl,
      e2eWireBij, liftToQ, liftAnsFwd, e2ePrimBij, e2eToP,
      Computational.Proofs.ReductionDsl.OpQuery.WireBij.lift]
    intro u hu
    rw [liftM_pure, support_pure] at hu
    have hu' := Set.mem_singleton_iff.1 hu
    rw [hu']
    have hs := hMP (.inr ⟨.curve .checkRatchetKeyOnCurve, x⟩) _ (by
      change _ ∈ support (pure _)
      rw [support_pure]; exact Set.mem_singleton _)
    exact (shortAnsAt_sum_inl_iff (MPrimG ℓ Pt) W (mprimTightBudget ℓ)
      (fun _ => 0) (.inr ⟨.curve .checkRatchetKeyOnCurve, x⟩) _).2 hs
  · dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get, modelRawTbl, e2eRawTbl,
      Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPE,
      CryptoVerification.E2E.RAM.ModelPrimArgs.sim,
      CryptoVerification.E2E.RAM.SessPrimArgs.impl, sessPrimImpl,
      e2eWireBij, liftToQ, liftAnsFwd, e2ePrimBij, e2eToP,
      Computational.Proofs.ReductionDsl.OpQuery.WireBij.lift]
    intro u hu
    rw [liftM_pure, support_pure] at hu
    have hu' := Set.mem_singleton_iff.1 hu
    rw [hu']
    have hs := hMP (.inr ⟨.ptEnc, x⟩) _ (by
      change _ ∈ support (pure _)
      rw [support_pure]; exact Set.mem_singleton _)
    exact (shortAnsAt_sum_inl_iff (MPrimG ℓ Pt) W (mprimTightBudget ℓ)
      (fun _ => 0) (.inr ⟨.ptEnc, x⟩) _).2 hs
  · dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get, modelRawTbl, e2eRawTbl,
      Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPE,
      CryptoVerification.E2E.RAM.ModelPrimArgs.sim,
      CryptoVerification.E2E.RAM.SessPrimArgs.impl, sessPrimImpl,
      e2eWireBij, liftToQ, liftAnsFwd, e2ePrimBij, e2eToP,
      Computational.Proofs.ReductionDsl.OpQuery.WireBij.lift]
    intro u hu
    rw [liftM_pure, support_pure] at hu
    have hu' := Set.mem_singleton_iff.1 hu
    rw [hu']
    have hs := hMP (.inr ⟨.ptDec, x⟩) _ (by
      change _ ∈ support (pure _)
      rw [support_pure]; exact Set.mem_singleton _)
    exact (shortAnsAt_sum_inl_iff (MPrimG ℓ Pt) W (mprimTightBudget ℓ)
      (fun _ => 0) (.inr ⟨.ptDec, x⟩) _).2 hs
  · dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get, modelRawTbl, e2eRawTbl,
      Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPE,
      CryptoVerification.E2E.RAM.ModelPrimArgs.sim,
      CryptoVerification.E2E.RAM.SessPrimArgs.impl, sessPrimImpl,
      e2eWireBij, e2eAnsFwd, liftToQ, liftAnsFwd, e2ePrimBij, e2eToP,
      Computational.Proofs.ReductionDsl.OpQuery.WireBij.lift]
    intro u hu
    rw [liftM_pure, support_pure] at hu
    have hu' := Set.mem_singleton_iff.1 hu
    rw [hu', symOutInv_symOut]
    have hs := hMP (.inr ⟨.sym os, symIn ℓ Pt os x⟩) _ (by
      change _ ∈ support (pure _)
      rw [support_pure]; exact Set.mem_singleton _)
    exact (shortAnsAt_sum_inl_iff (MPrimG ℓ Pt) W (mprimTightBudget ℓ)
      (fun _ => 0) (.inr ⟨.sym os, symIn ℓ Pt os x⟩) _).2 hs
  · dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get, modelRawTbl, e2eRawTbl,
      Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPE,
      CryptoVerification.E2E.RAM.ModelPrimArgs.sim,
      CryptoVerification.E2E.RAM.SessPrimArgs.impl, sessPrimImpl,
      e2eWireBij, e2eAnsFwd, liftToQ, liftAnsFwd, e2ePrimBij, e2eToP,
      Computational.Proofs.ReductionDsl.OpQuery.WireBij.lift]
    intro u hu
    rw [liftM_pure, support_pure] at hu
    have hu' := Set.mem_singleton_iff.1 hu
    rw [hu', spqrOutInv_spqrOut]
    have hs := hMP (.inr ⟨.spqr osp, spqrIn ℓ Pt osp x⟩) _ (by
      change _ ∈ support (pure _)
      rw [support_pure]; exact Set.mem_singleton _)
    exact (shortAnsAt_sum_inl_iff (MPrimG ℓ Pt) W (mprimTightBudget ℓ)
      (fun _ => 0) (.inr ⟨.spqr osp, spqrIn ℓ Pt osp x⟩) _).2 hs
  · let x0 : (AtomicPqxdhOp.dom ℓ Pt op).denote := x
    change ∀ u : (unifSpec + (MPrimG ℓ Pt + W)).Range (.inr (.inl (.inl (pqxdhQ ℓ Pt op x0)))),
      u ∈ support (liftM (primImpl MP.P (pqxdhQ ℓ Pt op x0))) →
      ShortAnsAt (MPrimG ℓ Pt + W) (ansBudgetSum (mprimTightBudget ℓ) fun _ => 0)
        (.inl (.inl (pqxdhQ ℓ Pt op x0))) (pqxdhRawEnc ℓ Pt op x0 (pqxdhRawDec ℓ Pt op x0 u))
    intro u hu
    rw [primImpl_eq_pure_primAns, liftM_pure, support_pure] at hu
    have hu' := Set.mem_singleton_iff.1 hu
    rw [hu', pqxdhRawEnc_dec]
    have hs := hMP (.inl (pqxdhQ ℓ Pt op x0)) _ (by
      rw [QueryImpl.add_apply_inl, primImpl_eq_pure_primAns, support_pure]
      exact Set.mem_singleton _)
    exact (shortAnsAt_sum_inl_iff (MPrimG ℓ Pt) W (mprimTightBudget ℓ)
      (fun _ => 0) (.inl (pqxdhQ ℓ Pt op x0)) _).2 hs

/-- **Honest `MP.sim` `MPrimG` answer validity on `prefixLiftIface`** (`9 * ℓ + 2 ^ 23 ≤ capM`,
for any `capS`). -/
theorem prefixLiftAnsPred_sim_mprim {ℓ w capM capS : ℕ}
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimArgs ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) (hw0 : 0 < w) (hcapM : 9 * ℓ + 2 ^ 23 ≤ capM)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (SessG ℓ) MP o).isSome = true)
    (x : ((prefixLiftIface ℓ Pt MP w hw0).dom (.inl (.inl ⟨o, ho⟩))).denote)
    (u : (unifSpec + (MPrimG ℓ Pt + SessG ℓ)).Range
      ((prefixLiftIface ℓ Pt MP w hw0).enc (.inl (.inl ⟨o, ho⟩)) x))
    (hu : u ∈ support (MP.sim (SessG ℓ)
      ((prefixLiftIface ℓ Pt MP w hw0).enc (.inl (.inl ⟨o, ho⟩)) x))) :
    prefixLiftAnsPred ℓ Pt MP w hw0 capM capS (.inl (.inl ⟨o, ho⟩)) x
      ((prefixLiftIface ℓ Pt MP w hw0).dec (.inl (.inl ⟨o, ho⟩)) x u) := by
  have h0 := e2eOp_sim_shortAnsAt hPt MP hP hSpqr (Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0)
    (Inst2.e2eSessionWireBijR ℓ Pt w hw0) o ho x u hu
  exact prefixLiftAnsPred_of_shortAnsAt MP hw0 hcapM (Nat.zero_le capS) (.inl (.inl ⟨o, ho⟩)) x _
    h0 trivial

/-- **Stage-1 `stageOneModelImpl` answer validity on `prefixLiftIface`** (`9 * ℓ + 2 ^ 23 ≤ capM`,
`1 ≤ capS`, e.g. `capM = 9 * ℓ + 2 ^ 23`, `capS = sessionGameAnsBound ℓ qep n`), directly
discharging `Inst2.PrefixSimResidual2`'s Stage-1 `stageOneModelImpl` obligation. -/
theorem prefixLiftAnsPred_stageOneModelImpl {ℓ w capM capS : ℕ}
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimArgs ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) (hw0 : 0 < w)
    (hcapM : 9 * ℓ + 2 ^ 23 ≤ capM) (hcapS : 1 ≤ capS)
    (g : (prefixLiftIface ℓ Pt MP w hw0).Tag)
    (x : ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote)
    (u : (unifSpec + (MPrimG ℓ Pt + SessG ℓ)).Range
      ((prefixLiftIface ℓ Pt MP w hw0).enc g x))
    (hu : u ∈ support (stageOneModelImpl MP ((prefixLiftIface ℓ Pt MP w hw0).enc g x))) :
    prefixLiftAnsPred ℓ Pt MP w hw0 capM capS g x
      ((prefixLiftIface ℓ Pt MP w hw0).dec g x u) := by
  have hPtW : ptWidth Pt ≤ 512 := hPt default
  have hcap8 : 8 * ℓ + 1024 ≤ capM := by omega
  rcases g with (⟨o, ho⟩ | (s | gS)) | _
  · refine prefixLiftAnsPred_sim_mprim hPt MP hP hSpqr hw0 hcapM o ho x u ?_
    change u ∈ support (simulateQ _ (MP.sim (SessG ℓ)
      ((prefixLiftIface ℓ Pt MP w hw0).enc (.inl (.inl ⟨o, ho⟩)) x))) at hu
    rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
    · exact Bool.noConfusion ho
    · dsimp only [prefixLiftIface, e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get,
        modelRawTbl, e2eRawTbl, Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPE,
        CryptoVerification.E2E.RAM.ModelPrimArgs.sim,
        CryptoVerification.E2E.RAM.SessPrimArgs.impl, sessPrimImpl] at hu ⊢
      rw [liftM_pure, simulateQ_pure] at hu; exact hu
    · dsimp only [prefixLiftIface, e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get,
        modelRawTbl, e2eRawTbl, Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPE,
        CryptoVerification.E2E.RAM.ModelPrimArgs.sim,
        CryptoVerification.E2E.RAM.SessPrimArgs.impl, sessPrimImpl] at hu ⊢
      rw [liftM_pure, simulateQ_pure] at hu; exact hu
    · dsimp only [prefixLiftIface, e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get,
        modelRawTbl, e2eRawTbl, Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPE,
        CryptoVerification.E2E.RAM.ModelPrimArgs.sim,
        CryptoVerification.E2E.RAM.SessPrimArgs.impl, sessPrimImpl] at hu ⊢
      rw [liftM_pure, simulateQ_pure] at hu; exact hu
    · dsimp only [prefixLiftIface, e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get,
        modelRawTbl, e2eRawTbl, Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPE,
        CryptoVerification.E2E.RAM.ModelPrimArgs.sim,
        CryptoVerification.E2E.RAM.SessPrimArgs.impl, sessPrimImpl] at hu ⊢
      rw [liftM_pure, simulateQ_pure] at hu; exact hu
    · dsimp only [prefixLiftIface, e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get,
        modelRawTbl, e2eRawTbl, Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPE,
        CryptoVerification.E2E.RAM.ModelPrimArgs.sim,
        CryptoVerification.E2E.RAM.SessPrimArgs.impl, sessPrimImpl] at hu ⊢
      rw [liftM_pure, simulateQ_pure] at hu; exact hu
    · dsimp only [prefixLiftIface, e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get,
        modelRawTbl, e2eRawTbl, Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPE,
        CryptoVerification.E2E.RAM.ModelPrimArgs.sim,
        CryptoVerification.E2E.RAM.SessPrimArgs.impl, sessPrimImpl] at hu ⊢
      rw [liftM_pure, simulateQ_pure] at hu; exact hu
    · dsimp only [prefixLiftIface, e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get,
        modelRawTbl, e2eRawTbl, pqxdhRawEntry,
        Computational.Proofs.ReductionDsl.OpQueryModelSim.modelPP,
        CryptoVerification.E2E.RAM.ModelPrimArgs.sim] at hu ⊢
      rw [primImpl_eq_pure_primAns, liftM_pure, simulateQ_pure] at hu
      rw [primImpl_eq_pure_primAns, liftM_pure]
      exact hu
  · nomatch s
  · have hq : ∀ s : (SessG ℓ).Domain,
        stageOneModelImpl MP (.inr (.inr s)) = pure (bhModelSmDefault s) := fun s => by
      change simulateQ (QueryImpl.ofLift unifSpec ProbComp + fun q => pure (bhModelSmDefault q))
        (liftM (OracleSpec.query (spec := unifSpec + SessG ℓ) (.inr s))) =
        pure (bhModelSmDefault s)
      simp
    have hu_eq : u = modelDflt ℓ Pt (SessG ℓ) bhModelSmDefault
        ((prefixLiftIface ℓ Pt MP w hw0).enc (.inl (.inr (.inr gS))) x) := by
      revert x u
      rcases gS with _ | _ | _ | _ | _
      · intro (x : ((e2eSessionTargetIface ℓ Pt).dom .tr).denote)
          (u : (SessG ℓ).Range (e2eSessionToQ ℓ Pt .tr x)) hu
        change u ∈ support (stageOneModelImpl MP (.inr (.inr (e2eSessionToQ ℓ Pt .tr x)))) at hu
        change u = bhModelSmDefault (e2eSessionToQ ℓ Pt .tr x)
        rw [hq, support_pure] at hu
        exact Set.mem_singleton_iff.1 hu
      · intro (x : ((e2eSessionTargetIface ℓ Pt).dom .ch).denote)
          (u : (SessG ℓ).Range (e2eSessionToQ ℓ Pt .ch x)) hu
        change u ∈ support (stageOneModelImpl MP (.inr (.inr (e2eSessionToQ ℓ Pt .ch x)))) at hu
        change u = bhModelSmDefault (e2eSessionToQ ℓ Pt .ch x)
        rw [hq, support_pure] at hu
        exact Set.mem_singleton_iff.1 hu
      · intro (x : ((e2eSessionTargetIface ℓ Pt).dom .dl).denote)
          (u : (SessG ℓ).Range (e2eSessionToQ ℓ Pt .dl x)) hu
        change u ∈ support (stageOneModelImpl MP (.inr (.inr (e2eSessionToQ ℓ Pt .dl x)))) at hu
        change u = bhModelSmDefault (e2eSessionToQ ℓ Pt .dl x)
        rw [hq, support_pure] at hu
        exact Set.mem_singleton_iff.1 hu
      · intro (x : ((e2eSessionTargetIface ℓ Pt).dom .ij).denote)
          (u : (SessG ℓ).Range (e2eSessionToQ ℓ Pt .ij x)) hu
        change u ∈ support (stageOneModelImpl MP (.inr (.inr (e2eSessionToQ ℓ Pt .ij x)))) at hu
        change u = bhModelSmDefault (e2eSessionToQ ℓ Pt .ij x)
        rw [hq, support_pure] at hu
        exact Set.mem_singleton_iff.1 hu
      · intro (x : ((e2eSessionTargetIface ℓ Pt).dom .cr).denote)
          (u : (SessG ℓ).Range (e2eSessionToQ ℓ Pt .cr x)) hu
        change u ∈ support (stageOneModelImpl MP (.inr (.inr (e2eSessionToQ ℓ Pt .cr x)))) at hu
        change u = bhModelSmDefault (e2eSessionToQ ℓ Pt .cr x)
        rw [hq, support_pure] at hu
        exact Set.mem_singleton_iff.1 hu
    have hd := prefixLiftAnsPred_dflt (capM := capM) (capS := capS) hPtW hcap8 hcapS MP hw0
      (.inl (.inr (.inr gS))) x
    exact @Eq.substr _
      (fun v => prefixLiftAnsPred ℓ Pt MP w hw0 capM capS (.inl (.inr (.inr gS))) x
        ((prefixLiftIface ℓ Pt MP w hw0).dec (.inl (.inr (.inr gS))) x v))
      _ _ hu_eq hd
  · trivial

end HonestAns

end ActiveAndHonest

/-! ## 5. Halt-aware touched query-codec contracts (`QueryCodeOKOnHT`) -/

section QueryTouched

open _root_.MainSecurity (RAMStep ShortAnsAt ansBudgetSum ramStep ramInstrPreCost ramStepWithin
  wordBits)
open _root_.ReductionDsl (recvResultDec e2eSessionTargetIface atomicE2EOps)
open CryptoVerification.E2E.Abstract (mprimAnsBudget)
open _root_.SignalPqxdh (Setup KeyIndQuery KeyIndResponse keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (keyIndAnsBudget)
open Computational.Proofs.ReductionDsl.OpQuerySess (symIn spqrIn)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl e2eIface e2eWireBij)
open Computational.Proofs.WordRAM.RamLib.Instr (goto_pc goto_time queryCfg queryIn ramStep_query)
open Computational.Proofs.WordRAM.RamLib.Run (InR obind runIn mem_support_ramStep_of_ramStepWithin)
open Computational.Proofs.WordRAM.Compile.Interface (Slots)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (AnsBits WordsAt)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen blockAt_cast)
open Computational.Proofs.WordRAM.Compile.Phase (regOut regSt)
open Computational.Proofs.WordRAM.Compile.QueryG (TailPre qEnc envHead envHead_cons framePre_head
  unpackWords_writeWords_take wordsAt_writeWords queryCfg_regs_ne queryCfg_regs_outLen)
open Computational.Proofs.WordRAM.Compile.QueryGN (qSeg3N_exec qSeg3N_safe)
open Computational.Proofs.WordRAM.Compile.Prims (straight_spec)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (det_vac det_of)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navFrom NavIn navFrom_append navIn_append
  navCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerList (cellPtr_succ)
open Computational.Proofs.WordRAM.Compile.LenGuard (runIn_next)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length packBits_length_le)
open Computational.Proofs.WordRAM.Native.LeafSpec (WrPre RdPre rdNatT)
open Computational.Proofs.WordRAM.Native.Code (wrConst_length)
open Computational.Proofs.WordRAM.Native.BitsRdBase (cp_congr wordsFor_mono)
open Computational.Proofs.WordRAM.Native.BitsRd (rdNatOK)
open Computational.Proofs.WordRAM.Native.BitsWr (lenR_ne loopC_parts wrConstOK)
open Computational.Proofs.WordRAM.Native.SerI (wrConstSeq_length wrPre_mono wrPre_goto NSerPre
  NSerI nwSerPre nwSerPost nwSerPre_length nwSerPre_safe nwSerPre_facts nwSerPost_safe SerKeepN)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (nserBranch)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (sessCodLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (regQ_ge13 tyFlat flatSer sessDomSer
  prefixedFlatSer lawful_wireBij_domCodec sessOpFlat)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere supportWhere_subset_support
  mem_supportWhere_bind)
open Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful (lawful_kindWire_domain
  lawful_prefixWire_domain)
open Computational.Proofs.WordRAM.Form1.Composition.WireBij (e2eSessionToQ)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface compKindBij)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (isNonHmacE2EOp e2eActiveTag
  prefixLiftIface prefixWireBij instBitCodecPrefixLiftDom)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (HaltOrExit outCfg runInOrHalt
  runInOrHaltK runInOrHalt_out runInOrHalt_deadline runInOrHalt_step runInOrHalt_eq_ite
  runInOrHalt_sub runInOrHalt_branch mem_runInOrHalt_inl_iff mem_supportWhere_obind
  BlockHaltTouchedWhere BlockExitsHaltTouchedWhere blockExitsHaltTouchedWhere_of_det
  simple_blockExitsHaltTouchedWhere blockExitsHaltTouchedWhere_seq PrimOKCHT PrimOKCHT.of_primOKC
  PrimOKCHT.toPrimOKC QueryCodeOKOnHT)

/-! ### 5.1 `noTblSer_t`, `nserBranch_t`, and query serializer `*_t` lemmas -/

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
      exact ⟨nserPreS_after_nav h13 hc, by simp [hd]⟩)).toBlockTouched

theorem noTblSer_t {S₀ : Sig} [SigCodec S₀] {w : ℕ} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S₀) (ht : t.NoTbl) (π : List Bool),
      NSerST (noTblSer (w := w) h13 t ht π)
  | .base b, _, π => NSerS.ofNSerI_t (nserBase_t h13 b π)
  | .unit, _, π => NSerS.ofNSerI_t (nserUnit_t π)
  | .bool, _, π => NSerS.ofNSerI_t (nserBool_t h13 π)
  | .nat, _, π => NSerS.ofNSerI_t (nserNat_t h13 π)
  | .opt t, ht, π => nsersOpt_t h13 (noTblSer_t h13 t ht (π ++ [false]))
  | .prod t u, ht, π =>
      nsersProd_t h13 (noTblSer_t h13 t ht.1 (π ++ [false])) (noTblSer_t h13 u ht.2 (π ++ [true]))
  | .sum t u, ht, π =>
      nsersSum_t h13 (noTblSer_t h13 t ht.1 (π ++ [true])) (noTblSer_t h13 u ht.2 (π ++ [true]))
  | .list t, ht, π => nsersList_t h13 (noTblSer_t h13 t ht []) π
  | .tbl _, ht, _ => ht.elim

theorem nserBranch_t {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S₀} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerI w enc lenR t (π ++ [true])} {B : NSerI w enc lenR u (π ++ [true])}
    (hA : NSerIT A) (hB : NSerIT B) :
    NSerIT (nserBranch h13 A B) := by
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
    (Pre := fun c => NSerPreS w enc lenR 0 hb H R (.sum t u) v π acc mBits c ∧
      c.data.regs rX = navFrom c.data.mem R π)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + mBits)) hL
    (fun _ _ => by simp [SafeAll, Safe])
    (fun c ⟨hc', hX⟩ => by
      have hxH : navFrom c.data.mem R π + 2 ≤ H := by cases v <;> exact hc'.repr.2.2.1
      have hHC := hc'.hpStkLeC; simp [InstrsTouchedBelow, InstrTouchedBelow, hX]; omega)) (rfl : _ = 1)
  have hLoadPre : ∀ c,
      NSerPreS w enc lenR 0 hb H R (.sum t u) v π acc mBits c →
      c.data.regs rX = navFrom c.data.mem R π →
      NSerPreS w enc lenR 0 hb H R (.sum t u) v π acc mBits (execs [RAMInstr.load rT rX] c) ∧
      (execs [RAMInstr.load rT rX] c).data.regs rT = c.data.mem (navFrom c.data.mem R π) := by
    intro c hc' hX; have hneL : lenR ≠ rT := lenR_ne h13 (by decide)
    exact ⟨⟨⟨hc'.wrPre.wpos, by simp [exec, hc'.wrPre.one], by simp [exec, hc'.wrPre.zero],
      by simp [exec, hc'.wrPre.wr], by simpa [exec] using hc'.wrPre.words,
      by simp [exec, hneL, hc'.wrPre.len], by simpa [exec] using hc'.wrPre.fit⟩,
      by simp [exec, hc'.root], by simpa [exec] using hc'.hpStkLeC,
      by simpa [exec] using hc'.navIn, by simpa [exec] using hc'.repr⟩, by simp [exec, hX]⟩
  have hS : BlockTouched (spec := spec) w M p o ((nserBranch h13 A B).len)
      (NSerPreS w enc lenR 0 hb H R (.sum t u) v π acc mBits)
      (fun c => c.data.regs rC + wordsFor w (acc.length + mBits)) := by
    cases v with
    | inl a =>
        set oT := o + ((navCode π).length + [RAMInstr.load rT rX].length) +
          (B.code (o + ((navCode π).length + [RAMInstr.load rT rX].length) + 1)).length + 2
        obtain ⟨_, h2⟩ := NSerST.detBT (NSerS.ofNSerI_t hA) (spec := spec) M p oT hb H R a acc hT
        have h2' := (DetBT.len_eq h2 (A.code_length oT).symm).mono
          (Pre' := NSerPreS w enc lenR 0 hb H R (.sum t u) (.inl a) π acc (A.bits a).length)
          (fun _ hc' => by obtain ⟨_, _, hxH, _, hr⟩ := hc'.repr
                           exact ⟨hc'.wrPre, hc'.root, hc'.hpStkLeC, navIn_append _ _ _ _ true hc'.navIn (by simp; omega), by rw [navFrom_append]; simpa using hr⟩)
          (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) le_rfl
        have hI := detBT_ite_true (.eq rT rZ)
          (Pre := fun c => NSerPreS w enc lenR 0 hb H R (.sum t u) (.inl a) π acc (A.bits a).length c ∧
            c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
          (B := fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits a).length)) hbr hj h2'
          (fun c _ ⟨hc', hT0⟩ => by have htag : c.data.mem (navFrom c.data.mem R π) = 0 := hc'.repr.2.2.2.1; simp [condHolds, hT0, htag, hc'.wrPre.zero])
          (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _) (fun _ _ _ => le_rfl)
        exact blockTouched_after_navSerS h13 hnav (by
          simpa [nserBranch, mBits] using (DetBT.len_eq (detBT_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX)
            (fun _ _ _ => le_rfl) (fun _ _ _ _ => by simp [exec, mBits]))
            (len' := 1 + (B.len + 2 + A.len)) (by simp [A.code_length, B.code_length])).toBlockExitsTouched)
    | inr b =>
        set oE := o + ((navCode π).length + [RAMInstr.load rT rX].length) + 1
        obtain ⟨_, h2⟩ := NSerST.detBT (NSerS.ofNSerI_t hB) (spec := spec) M p oE hb H R b acc hE
        have h2' := (DetBT.len_eq h2 (B.code_length oE).symm).mono
          (Pre' := NSerPreS w enc lenR 0 hb H R (.sum t u) (.inr b) π acc (B.bits b).length)
          (fun _ hc' => by obtain ⟨_, _, hxH, _, hr⟩ := hc'.repr
                           exact ⟨hc'.wrPre, hc'.root, hc'.hpStkLeC, navIn_append _ _ _ _ true hc'.navIn (by simp; omega), by rw [navFrom_append]; simpa using hr⟩)
          (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) le_rfl
        have hI := detBT_ite_false (.eq rT rZ)
          (Pre := fun c => NSerPreS w enc lenR 0 hb H R (.sum t u) (.inr b) π acc (B.bits b).length c ∧
            c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
          (B := fun c => c.data.regs rC + wordsFor w (acc.length + (B.bits b).length)) hbr hj h2'
          (fun c _ ⟨hc', hT0⟩ => by have htag : c.data.mem (navFrom c.data.mem R π) = 1 := hc'.repr.2.2.2.1; simp [condHolds, hT0, htag, hc'.wrPre.zero])
          (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _) (fun _ _ _ => le_rfl)
        exact blockTouched_after_navSerS h13 hnav (by
          simpa [nserBranch, mBits] using (DetBT.len_eq (detBT_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ => hLoadPre c hc' hX)
            (fun _ _ _ => le_rfl) (fun _ _ _ _ => by simp [exec, mBits]))
            (len' := 1 + (B.len + 2 + A.len)) (by simp [A.code_length, B.code_length])).toBlockExitsTouched)
  exact hS.mono
    (fun _ _ h => ⟨by cases v <;> exact h.wrPre, h.root, by simpa using h.hpLeC, h.navIn, h.repr⟩)
    (fun _ _ _ => by cases v <;> rfl)

theorem pqxdhOpDomSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (o : AtomicPqxdhOp) :
    NSerIT (pqxdhOpDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre o) :=
  prefixedFlatSer_t h13 _ _ _

theorem spqrAddEpochSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) :
    NSerST (spqrAddEpochSer (ℓ := ℓ) (Pt := Pt) w h13 pre) :=
  nsersPrefixed_t h13 _ (noTblSer_t h13 _ _ [])

theorem compIdxFlatArm_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (idx : ℕ) (t : Ty (atomicSig ℓ Pt))
    (ht : tyFlat t = true) {π : List Bool} :
    NSerIT (compIdxFlatArm (ℓ := ℓ) (Pt := Pt) w h13 pre idx t ht (π := π)) :=
  nserPrefixed_t h13 _ (sessFlatSer_t h13 t ht π)

theorem sidChalSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (S : Setup) (w : ℕ)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) (π : List Bool) :
    NSerIT (sidChalSer (ℓ := ℓ) (Pt := Pt) S w h13 pre π) :=
  nserBranch_t h13 (compIdxFlatArm_t w h13 pre 0 _ rfl)
    (nserBranch_t h13 (compIdxFlatArm_t w h13 pre 1 _ rfl)
      (nserBranch_t h13 (compIdxFlatArm_t w h13 pre 2 _ rfl)
        (compIdxFlatArm_t w h13 pre 3 _ rfl)))

theorem keyIndChalSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (S : Setup) (w : ℕ)
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool) :
    NSerIT (keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w h13 pre) :=
  nserBranch_t h13 (compIdxFlatArm_t w h13 pre 0 _ rfl)
    (nserBranch_t h13 (compIdxFlatArm_t w h13 pre 1 _ rfl)
      (nserBranch_t h13 (compIdxFlatArm_t w h13 pre 2 _ rfl)
        (nserBranch_t h13 (compIdxFlatArm_t w h13 pre 3 _ rfl)
          (nserBranch_t h13 (compIdxFlatArm_t w h13 pre 4 _ rfl)
            (nserBranch_t h13 (compIdxFlatArm_t w h13 pre 5 _ rfl)
              (nserBranch_t h13 (compIdxFlatArm_t w h13 pre 6 _ rfl)
                (nserBranch_t h13 (compIdxFlatArm_t w h13 pre 7 _ rfl)
                  (nserBranch_t h13 (sidChalSer_t S w h13 _ _)
                    (nserBranch_t h13 (compIdxFlatArm_t w h13 pre 9 _ rfl)
                      (nserBranch_t h13 (compIdxFlatArm_t w h13 pre 10 _ rfl)
                        (nserBranch_t h13 (sidChalSer_t S w h13 _ _)
                          (nserBranch_t h13 (compIdxFlatArm_t w h13 pre 12 _ rfl)
                            (compIdxFlatArm_t w h13 pre 13 _ rfl)))))))))))))

theorem e2eSessChalSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) {lenR : Fin numRegs}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) (g : E2ESessionTag) :
    NSerIT (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w h13 pre g) :=
  prefixedFlatSer_t h13 _ _ _

theorem e2eOpSer_t {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ)
    (o : (ReductionDsl.atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (hnh : isNonHmacE2EOp o = true) :
    NSerST (e2eOpSer MP J w o ho hnh).2 := by
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact Bool.noConfusion ho
  · exact NSerS.ofNSerI_t (sessDomSer_t w regQ_ge13 [false, true] (.curve .decEncCheck) rfl)
  · exact NSerS.ofNSerI_t (sessDomSer_t w regQ_ge13 [false, true] (.curve .checkRatchetKeyOnCurve) rfl)
  · exact NSerS.ofNSerI_t (sessDomSer_t w regQ_ge13 [false, true] .ptEnc rfl)
  · exact NSerS.ofNSerI_t (sessDomSer_t w regQ_ge13 [false, true] .ptDec rfl)
  · exact NSerS.ofNSerI_t (sessDomSer_t w regQ_ge13 [false, true] (.sym os) rfl)
  · by_cases h : osp = .spqrChainAddEpoch
    · subst h; exact spqrAddEpochSer_t w regQ_ge13 [false, true]
    · have hf : sessOpFlat (.spqr osp) = true := by cases osp <;> first | exact absurd rfl h | rfl
      rw [e2eOpSer_spqr_flat MP J w osp ho hnh hf]
      exact NSerS.ofNSerI_t (sessDomSer_t w regQ_ge13 [false, true] (.spqr osp) hf)
  · exact NSerS.ofNSerI_t (pqxdhOpDomSer_t w regQ_ge13 [false, false] op)

/-! ### 5.2 Deserializer `DesFOKNT` instances (`sLayK`, `keyIndResp`, `optRecvResult`, `optBaseTail`) -/

theorem desFOKNT_drop_fits {S₀ : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w lD hb : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {p : RAMProgram numRegs} {o : ℕ} {Keep : Fin numRegs → Prop} {t : Ty S₀}
    {tD : ℕ → ℕ} {In : List Bool → t.denote → Prop}
    (htD : ∀ m, m ≤ tD m)
    (h : DesFOKNT (spec := spec) w M enc p o lD hb regC regQ regT regX Keep t tD
      (fun bs v => In bs v ∧ Fits w bs.length)) :
    DesFOKNT (spec := spec) w M enc p o lD hb regC regQ regT regX Keep t tD In := by
  refine ⟨desFOKN_drop_fits htD h.1, fun pre bs v hIn => ?_⟩
  by_cases hf : Fits w bs.length
  · exact h.2 pre bs v ⟨hIn, hf⟩
  · intro _ _ _ hc _
    exact absurd (fits_mono hc.2.2.2.2.2.2.2 (le_trans (htD bs.length) (Nat.le_add_left _ _))) hf

theorem sLayK_desFOKNT {ℓ kPt w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = kPt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (hc : BlockAt p o (sLayKDesCode ℓ kPt w Pt hw t (adm_noTbl t ha) o)) :
    DesFOKNT (spec := spec) w M (aEnc ℓ Pt) p o (sLayKDesLen ℓ kPt w Pt hw t (adm_noTbl t ha)) hb
      regC regQ regT regX (· = regFp) t (ndesTD (sLay ℓ Pt t (adm_noTbl t ha)) w)
      (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLay ℓ Pt t (adm_noTbl t ha)) v ∧
        ValFitsW w (aEnc ℓ Pt) t v) := by
  rw [← sLayK_ndesTD_eq ℓ kPt Pt t (adm_noTbl t ha) w]
  exact ndes_desFOKNT' (sLayK ℓ kPt Pt t (adm_noTbl t ha))
    (sLayK_layW ℓ kPt w Pt t (adm_noTbl t ha)) hw M p o hb regC regQ regT regX (· = regFp) _
    nwRegs_regC_regQ regX_ne_regHp keep_regFp
    (fun _ v ⟨hbs, hvf⟩ =>
      ⟨hbs.trans (sLayK_layEnc_eq_sLay t (adm_noTbl t ha) v).symm,
       sLayK_layOK hPt t (adm_noTbl t ha) ha v, hvf⟩) hc

theorem sLayK_desFOKNT_of_fits {ℓ kPt w : ℕ} {Pt : Type} [BitCodec Pt] (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = kPt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true)
    (hno : layNoNatTag (sLay ℓ Pt t (adm_noTbl t ha)) = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (hc : BlockAt p o (sLayKDesCode ℓ kPt w Pt hw t (adm_noTbl t ha) o)) :
    DesFOKNT (spec := spec) w M (aEnc ℓ Pt) p o (sLayKDesLen ℓ kPt w Pt hw t (adm_noTbl t ha)) hb
      regC regQ regT regX (· = regFp) t (ndesTD (sLay ℓ Pt t (adm_noTbl t ha)) w)
      (fun bs v => bs = layEnc (aEnc ℓ Pt) (sLay ℓ Pt t (adm_noTbl t ha)) v ∧
        Fits w bs.length) := by
  rw [← sLayK_ndesTD_eq ℓ kPt Pt t (adm_noTbl t ha) w]
  exact ndes_desFOKNT' (sLayK ℓ kPt Pt t (adm_noTbl t ha))
    (sLayK_layW ℓ kPt w Pt t (adm_noTbl t ha)) hw M p o hb regC regQ regT regX (· = regFp) _
    nwRegs_regC_regQ regX_ne_regHp keep_regFp
    (fun _ v ⟨hbs, hf⟩ =>
      ⟨hbs.trans (sLayK_layEnc_eq_sLay t (adm_noTbl t ha) v).symm,
       sLayK_layOK hPt t (adm_noTbl t ha) ha v,
       valFitsW_of_layNoNatTag (sLay ℓ Pt t (adm_noTbl t ha)) hno v (hbs ▸ hf)⟩) hc

theorem keyIndResp_desFOKNT {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw4 : 4 ≤ w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (hc : BlockAt p o (keyIndRespDesCode ℓ w Pt hw4 o)) :
    DesFOKNT (spec := spec) w M (aEnc ℓ Pt) p o (keyIndRespDesLen ℓ w Pt hw4) hb
      regC regQ regT regX (· = regFp) keyIndRT (ndesTD (keyIndRespLay ℓ Pt) w)
      (fun bs v => bs = BitCodec.encode (keyIndRdec v) ∧ Fits w bs.length) :=
  ndes_desFOKNT' (keyIndRespLay ℓ Pt) (keyIndRespLay_layW ℓ w Pt hw4) (by omega) M p o hb
    regC regQ regT regX (· = regFp) _ nwRegs_regC_regQ regX_ne_regHp keep_regFp
    (fun _ v ⟨hbs, hf⟩ =>
      ⟨hbs.trans (keyIndRespLay_layEnc ℓ Pt v).symm,
       keyIndRespLay_layOK ℓ Pt v,
       keyIndRespLay_valFitsW ℓ w Pt v (by rw [keyIndRespLay_layEnc ℓ Pt v, ← hbs]; exact hf)⟩) hc

private theorem optRecvResult_desFOKNT {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (hw : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptWidth Pt)
    (M : RAMMacros) (p : RAMProgram numRegs) (off hb : ℕ)
    (hblk : BlockAt p off
      (sLayKDesCode ℓ (ptWidth Pt) w Pt hw (.opt recvResultT) (adm_noTbl _ rfl) off)) :
    DesFOKNT (spec := spec) w M (aEnc ℓ Pt) p off
      (sLayKDesLen ℓ (ptWidth Pt) w Pt hw (.opt recvResultT) (adm_noTbl _ rfl))
      hb regC regQ regT regX (· = regFp) (.opt recvResultT)
      (ndesTD (sLay ℓ Pt (.opt recvResultT) (adm_noTbl _ rfl)) w)
      (fun bs y => BitCodec.encode (y.map (recvResultDec (ℓ := ℓ) (Pt := Pt))) = bs ∧
        rrFitsW w (y.map (recvResultDec (ℓ := ℓ) (Pt := Pt)))) := by
  refine desFOKNT_drop_fits (self_le_ndesTD _ w)
    ⟨fun pre bs y ⟨⟨hbs, hrr⟩, hf⟩ =>
      (sLayK_desFOKNT hw hPt (.opt recvResultT) rfl M p off hb hblk).1 pre bs y
        ⟨((optRecvResult_layEnc ℓ Pt y).trans hbs).symm,
          optRecvResult_valFitsW y hrr (hbs.symm ▸ hf)⟩,
     fun pre bs y ⟨⟨hbs, hrr⟩, hf⟩ =>
      (sLayK_desFOKNT hw hPt (.opt recvResultT) rfl M p off hb hblk).2 pre bs y
        ⟨((optRecvResult_layEnc ℓ Pt y).trans hbs).symm,
          optRecvResult_valFitsW y hrr (hbs.symm ▸ hf)⟩⟩

theorem optBaseTail_desFOKNT {S₀ : Sig} {w : ℕ} (hw : 0 < w)
    (enc : (b : S₀.Base) → S₀.den b → List Bool) (b : S₀.Base)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (hc : BlockAt p o (optBaseTailDesCode w o)) :
    DesFOKNT (spec := spec) w M enc p o optBaseTailDesLen hb regC regQ regT regX (· = regFp)
      (.opt (.base b)) (optBaseTailTD w)
      (fun bs v => bs = match v with | none => [false] | some a => true :: enc b a) :=
  ⟨optBaseTail_desFOKN hw enc b M p o hb hc, fun pre bs v hbs =>
    (optBaseTail_detBT (spec := spec) hw enc b M p o hb hc pre bs v hbs).choose_spec.toBlockTouched⟩

theorem wordBase_desFOKNT {S₀ : Sig} {w : ℕ} (hw : 0 < w)
    (enc : (b : S₀.Base) → S₀.den b → List Bool) (b : S₀.Base)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (hc : BlockAt p o (wordBaseDesCode w o)) :
    DesFOKNT (spec := spec) w M enc p o wordBaseDesLen hb regC regQ regT regX (· = regFp)
      (.base b) (wordBaseTD w) (fun bs v => bs = enc b v ∧ Fits w bs.length) := by
  refine ⟨wordBase_desFOKN hw enc b M p o hb hc, fun pre bs v ⟨hbs, hfBs⟩ => ?_⟩
  obtain ⟨_, hg⟩ := wordBase_detBT (spec := spec) hw enc b M p o hb hc pre bs v hbs hfBs
  exact hg.toBlockTouched

theorem wordBase_desFOKNT_cap17 {S₀ : Sig} {w : ℕ} (hw : 0 < w)
    (enc : (b : S₀.Base) → S₀.den b → List Bool) (b : S₀.Base)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : ℕ) (hc : BlockAt p o (wordBaseDesCode w o)) :
    DesFOKNT (spec := spec) w M enc p o wordBaseDesLen hb regC regQ regT regX (· = regFp)
      (.base b) (wordBaseTD w) (fun bs v => bs = enc b v ∧ bs.length ≤ 2 ^ 17) := by
  refine ⟨wordBase_desFOKN_cap17 hw enc b M p o hb hc, fun pre bs v ⟨hbs, h17⟩ => ?_⟩
  by_cases hf : Fits w bs.length
  · exact (wordBase_desFOKNT (spec := spec) hw enc b M p o hb hc).2 pre bs v ⟨hbs, hf⟩
  · have hw18 : w < 18 := by
      by_contra hge
      exact hf (lt_of_le_of_lt h17 (lt_of_lt_of_le (by decide : 2 ^ 17 < 2 ^ 18)
        (Nat.pow_le_pow_right (by decide) (by omega))))
    have htD : bs.length ≤ wordBaseTD w bs.length := by
      unfold wordBaseTD; simp only [hw18, ↓reduceIte]; omega
    intro _ _ _ hc' _
    exact absurd (fits_mono hc'.2.2.2.2.2.2.2 (le_trans htD (Nat.le_add_left _ _))) hf

/-! ### 5.3 Single-tag halt-aware answer guard `AGuardAtHT` and `queryPrimOKN_stk_HT` -/

/-- Single-tag halt-aware answer-guard contract with `ext` fit headroom above `regs out + regs qlen`:
* on accepted answers (`A g x y`) along `supportWhere P`, `runInOrHalt` touches strictly below
  `c.data.regs out + |aEnc I g x y|` (`0` for `zeroLenGuardBlk`/`dynLenGuardBlk`, and within the
  answer buffer for `rrGuardBlk`);
* on rejected answers (`¬ A g x y`) along `supportWhere P`, `runInOrHalt` never exits normally
  (`.inl`) and any internal `.halt` (`r = .inr (out, c_halt)`) touches strictly below
  `c.data.regs out + |aEnc I g x y|`. -/
@[expose] def AGuardAtHT {S₀ : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w ext : ℕ) (M : RAMMacros) (A : AnsPred I)
    (g : I.Tag) (p : RAMProgram numRegs) (o len : ℕ) (qlen out outLen : Fin numRegs)
    (tG : ℕ → ℕ) : Prop :=
  let aEncI := @Computational.Proofs.WordRAM.Compile.QueryG.aEnc S₀ ι₀ T
  AGuardOKAt w M ext A g p o len qlen out outLen tG ∧
  ∀ (x : (I.dom g).denote) (y : (I.cod g).denote), P ⟨g, x⟩ y →
    (A g x y → BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p o len
      (fun c => AnsBits w out outLen c (aEncI I g x y) ∧
        c.data.regs qlen = (qEnc I g x).length ∧
        Fits w (c.data.regs out + c.data.regs qlen + ext))
      (fun c => c.data.regs out + (aEncI I g x y).length)) ∧
    (¬ A g x y → ∀ (Td : ℕ) (c : RAMCfg numRegs) (res : HaltOrExit numRegs),
      c.pc = o → AnsBits w out outLen c (aEncI I g x y) →
      c.data.regs qlen = (qEnc I g x).length →
      Fits w (c.data.regs out + c.data.regs qlen + ext) →
      some res ∈ supportWhere P (runInOrHalt (spec := wireSpec I) w M p o (o + len) Td c) →
      (∀ c', res ≠ .inl c') ∧ TouchedBelow (c.data.regs out + (aEncI I g x y).length) c (outCfg res))

open Classical in
theorem aGuardAtHT_of_controlOrHalt {S₀ : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w ext : ℕ} {M : RAMMacros} {A : AnsPred I} {g : I.Tag}
    {p : RAMProgram numRegs} {o : ℕ} (blk : List (RAMInstr numRegs))
    {qlen out outLen : Fin numRegs} {tG : ℕ → ℕ}
    (hOK : AGuardOKAt w M ext A g p o blk.length qlen out outLen tG)
    (hblk : BlockAt p o blk) (hctrl : blk.all isControlOrHalt = true)
    (hPA : ∀ x y, P ⟨g, x⟩ y → A g x y) :
    AGuardAtHT P w ext M A g p o blk.length qlen out outLen tG := by
  refine ⟨hOK, fun x y hP => ⟨fun hAy => ?_, fun hnA => absurd (hPA x y hP) hnA⟩⟩
  obtain ⟨gG, hGB⟩ := hOK x y (spec := wireSpec I)
  exact blockExitsHaltTouchedWhere_of_det
    (hGB.congr_f (f' := fun c => pure (some (gG c))) (fun _ _ => by simp [hAy]))
    ((controlOrHalt_blockTouched (spec := wireSpec I) blk hblk hctrl).mono
      (fun _ _ _ => trivial) (fun _ _ _ => Nat.zero_le _))
    (fun _ _ hc => hc)

private theorem zeroLenGuardBlk_controlOrHalt (cap o : ℕ) :
    (zeroLenGuardBlk cap o).all isControlOrHalt = true := rfl

private theorem rrExit_controlOrHalt (o : ℕ) :
    (rrExit o).all isControlOrHalt = true := rfl

theorem zeroLenGuardAtHT {S₀ : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w cap ext : ℕ} {M : RAMMacros} {A : AnsPred I} (g : I.Tag)
    (ansLen : (I.dom g).denote → (I.cod g).denote → ℕ)
    (hA : ∀ x y, A g x y ↔ ansLen x y ≤ cap)
    (hsplit : ∀ x y,
      (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)).length =
      (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length + ansLen x y)
    (hext : cap ≤ ext) {p : RAMProgram numRegs} {o : ℕ}
    (hblk : BlockAt p o (zeroLenGuardBlk cap o))
    (hPA : ∀ x y, P ⟨g, x⟩ y → A g x y) :
    AGuardAtHT P w ext M A g p o 6 regQ regC regT (fun _ => 5) :=
  aGuardAtHT_of_controlOrHalt P (zeroLenGuardBlk cap o)
    (zeroLenGuardOKAt g ansLen hA hsplit hext hblk)
    hblk (zeroLenGuardBlk_controlOrHalt cap o) hPA

private theorem zeroLenGuardBlk_runInOrHalt_touched {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w cap o : ℕ} (hw : 0 < w) (M : RAMMacros) (p : RAMProgram numRegs)
    (hblk : BlockAt p o (zeroLenGuardBlk cap o))
    (Td : ℕ) (c : RAMCfg numRegs) (res : HaltOrExit numRegs)
    (hInv : c.pc = o + 5 → c.data.regs rD = 0)
    (hres : some res ∈ support (runInOrHalt (spec := spec) w M p o (o + 6) Td c)) :
    (outCfg res).touched = c.touched := by
  have h0 : p[o]? = some (.bin .sub rD regT regQ) := by
    simpa [zeroLenGuardBlk] using hblk 0 (by simp [zeroLenGuardBlk])
  have h1 : p[o + 1]? = some (.const rX cap) := by
    simpa [zeroLenGuardBlk] using hblk 1 (by simp [zeroLenGuardBlk])
  have h2 : p[o + 2]? = some (.branch (.lt rX rD) (o + 4)) := by
    simpa [zeroLenGuardBlk] using hblk 2 (by simp [zeroLenGuardBlk])
  have h3 : p[o + 3]? = some (.jump (o + 6)) := by
    simpa [zeroLenGuardBlk] using hblk 3 (by simp [zeroLenGuardBlk])
  have h4 : p[o + 4]? = some (.const rD 0) := by
    simpa [zeroLenGuardBlk] using hblk 4 (by simp [zeroLenGuardBlk])
  have h5 : p[o + 5]? = some (.halt rD rD) := by
    simpa [zeroLenGuardBlk] using hblk 5 (by simp [zeroLenGuardBlk])
  induction hn : Td - c.time using Nat.strong_induction_on generalizing c with
  | _ _ ih =>
    rw [runInOrHalt_eq_ite] at hres
    split_ifs at hres with hR hT
    · obtain ⟨s, hs, hk⟩ := (mem_support_bind_iff _ _ _).1 hres
      have hpc6 : c.pc = o ∨ c.pc = o + 1 ∨ c.pc = o + 2 ∨ c.pc = o + 3 ∨
          c.pc = o + 4 ∨ c.pc = o + 5 := by simp only [InR] at hR; omega
      cases s with
      | fault => simp [runInOrHaltK] at hk
      | next c₁ =>
          simp only [runInOrHaltK] at hk
          split_ifs at hk with ht
          · obtain ⟨hst, -⟩ := mem_support_ramStep_of_ramStepWithin w M Td p c c₁ hs
            have hstep : c₁.touched = c.touched ∧ c₁.time = c.time + 1 ∧
                (c₁.pc = o + 5 → c₁.data.regs rD = 0) := by
              rcases hpc6 with hpc | hpc | hpc | hpc | hpc | hpc
              · simp only [ramStep, hpc, h0] at hst
                split_ifs at hst with hf <;> simp at hst
                cases hst; refine ⟨rfl, rfl, fun h5 => ?_⟩; dsimp only at h5; omega
              · simp only [ramStep, hpc, h1] at hst
                split_ifs at hst with hf <;> simp at hst
                cases hst; refine ⟨rfl, rfl, fun h5 => ?_⟩; dsimp only at h5; omega
              · simp only [ramStep, hpc, h2, support_pure, Set.mem_singleton_iff,
                  RAMStep.next.injEq] at hst
                cases hst; refine ⟨rfl, rfl, fun h5 => ?_⟩
                dsimp only at h5; split_ifs at h5 <;> omega
              · simp only [ramStep, hpc, h3, support_pure, Set.mem_singleton_iff,
                  RAMStep.next.injEq] at hst
                cases hst; refine ⟨rfl, rfl, fun h5 => ?_⟩; dsimp only at h5; omega
              · simp only [ramStep, hpc, h4] at hst
                split_ifs at hst with hf <;> simp at hst
                cases hst; exact ⟨rfl, rfl, fun _ => by simp [RAMData.set]⟩
              · simp only [ramStep, hpc, h5] at hst
                split_ifs at hst <;> simp at hst
            exact (ih (Td - c₁.time) (by rw [hstep.2.1]; omega) c₁ hstep.2.2 hk rfl).trans hstep.1
          · simp at hk
      | halt out c₁ =>
          have hst : RAMStep.halt out c₁ ∈ support (ramStep (spec := spec) w M p c) := by
            unfold ramStepWithin at hs
            rcases hp : p[c.pc]? with _ | instr
            · simp [hp] at hs
            · simp only [hp] at hs
              split_ifs at hs with hpre
              · obtain ⟨s0, hs0, hs1⟩ := (mem_support_bind_iff _ _ _).1 hs
                cases s0 with
                | next _ => dsimp only at hs1; split_ifs at hs1 <;> simp at hs1
                | halt _ _ =>
                    dsimp only at hs1; split_ifs at hs1 <;> simp at hs1
                    obtain ⟨rfl, rfl⟩ := hs1; exact hs0
                | fault => simp at hs1
              · simp at hs
          rcases hpc6 with hpc | hpc | hpc | hpc | hpc | hpc
          · simp only [ramStep, hpc, h0] at hst; split_ifs at hst <;> simp at hst
          · simp only [ramStep, hpc, h1] at hst; split_ifs at hst <;> simp at hst
          · simp [ramStep, hpc, h2] at hst
          · simp [ramStep, hpc, h3] at hst
          · simp only [ramStep, hpc, h4] at hst; split_ifs at hst <;> simp at hst
          · have hd0 : c.data.regs rD = 0 := hInv hpc
            have hwf0 : wordsFor w 0 = 0 := by
              simp [wordsFor, show w ≠ 0 by omega, Nat.div_eq_of_lt (show w - 1 < w by omega)]
            simp only [ramStep, hpc, h5, hd0, hwf0, Nat.add_zero, Fits,
              ite_eq_left (Nat.two_pow_pos w), support_pure, Set.mem_singleton_iff,
              RAMStep.halt.injEq] at hst
            obtain ⟨_, rfl⟩ := hst
            simp only [runInOrHaltK, support_pure, Set.mem_singleton_iff,
              Option.some.injEq] at hk
            cases hk; simp [outCfg]
    · simp at hres
    · simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hres
      subst hres; rfl

open Classical in
/-- **`zeroLenGuardBlk cap` satisfies `AGuardAtHT P` for ANY `P` (`0 < w`, NO `hPA` required!):**
on over-cap answers (`¬ A g x y`), `zeroLenGuardBlk` sets `rD := 0` immediately before `.halt rD rD`,
so `wordsFor w 0 = 0` (`Finset.Ico 0 0 = ∅`) and `touched` is unchanged. -/
theorem zeroLenGuardAtHT_any {S₀ : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w cap ext : ℕ} {M : RAMMacros} {A : AnsPred I} (hw : 0 < w) (g : I.Tag)
    (ansLen : (I.dom g).denote → (I.cod g).denote → ℕ)
    (hA : ∀ x y, A g x y ↔ ansLen x y ≤ cap)
    (hsplit : ∀ x y,
      (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)).length =
      (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length + ansLen x y)
    (hext : cap ≤ ext) {p : RAMProgram numRegs} {o : ℕ}
    (hblk : BlockAt p o (zeroLenGuardBlk cap o)) :
    AGuardAtHT P w ext M A g p o 6 regQ regC regT (fun _ => 5) := by
  have hOK := zeroLenGuardOKAt (w := w) (M := M) g ansLen hA hsplit hext hblk
  refine ⟨hOK, fun x y _ => ⟨fun hAy => ?_, fun hnA Td c res hpc hAns hq hFext hres => ?_⟩⟩
  · obtain ⟨gG, hGB⟩ := hOK x y (spec := wireSpec I)
    exact blockExitsHaltTouchedWhere_of_det
      (hGB.congr_f (f' := fun c => pure (some (gG c))) (fun _ _ => by simp [hAy]))
      ((controlOrHalt_blockTouched (spec := wireSpec I) (zeroLenGuardBlk cap o) hblk
        (zeroLenGuardBlk_controlOrHalt cap o)).mono
        (fun _ _ _ => trivial) (fun _ _ _ => Nat.zero_le _))
      (fun _ _ hc => hc)
  · refine ⟨fun c' hEq => ?_, ?_⟩
    · subst hEq
      obtain ⟨gG, hGB⟩ := hOK x y (spec := wireSpec I)
      have hraw := supportWhere_subset_support P _ hres
      have hc' := (mem_runInOrHalt_inl_iff w M p o (o + 6) Td c c').1 hraw
      have hc'' := runIn_some_mono_T w M p o (o + 6) (le_max_left Td (c.time + 5)) c c' hc'
      rw [hGB.run c ⟨hpc, hAns, hq, hFext⟩ _ (le_max_right _ _)] at hc''
      simp [hnA] at hc''
    · exact TouchedBelow.of_eq (zeroLenGuardBlk_runInOrHalt_touched hw M p hblk Td c res
        (by omega) (supportWhere_subset_support P _ hres))

open Classical in
private theorem rrCheckBody_blockTouched {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {Msg : Type} [BitCodec Msg] {w cap o : ℕ} (hw4 : 4 ≤ w)
    (M : RAMMacros) (p : RAMProgram numRegs)
    (eQ : List Bool) (rr : Option (CryptoGames.SM.RecvResult Msg))
    (hbsCap : (BitCodec.encode rr).length ≤ cap)
    (hbChk : BlockAt p (o + 6) (rrCheckBody w (o + 6))) :
    let bs := BitCodec.encode rr
    let eP := eQ ++ bs
    BlockTouched (spec := spec) w M p (o + 6) 145
      (fun c => AnsBits w regC regT c eP ∧ c.data.regs regQ = eQ.length ∧
        Fits w (c.data.regs regC + c.data.regs regQ + (2 * w + cap + 4)))
      (fun c => c.data.regs regC + eP.length) :=
  (rrCheckBody_detBT (spec := spec) hw4 M p eQ rr hbsCap hbChk).choose_spec.toBlockTouched

open Classical in
/-- **`rrGuardBlk w cap` satisfies `AGuardAtHT P` under length-only `P` (`|bs| ≤ cap`)** — NO
`rrFitsW w` assumption on `P` is required! When `|bs| ≤ cap` and `¬ rrFitsW w`, `rrCheckBody`
reads strictly within `[regC, regC + |eP|)` and `rrExit` halts via `.halt rZ rZ` (`rZ = 0`,
`Finset.Ico 0 0 = ∅`). -/
theorem rrGuardAtHT {S₀ : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S₀ T} {Msg : Type}
    [BitCodec Msg]
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w cap : ℕ} {M : RAMMacros} {A : AnsPred I} (hw4 : 4 ≤ w)
    (g : I.Tag) (toRR : (I.dom g).denote → (I.cod g).denote → Option (CryptoGames.SM.RecvResult Msg))
    (hA : ∀ x y, A g x y ↔
      (BitCodec.encode (toRR x y)).length ≤ cap ∧ rrFitsW w (toRR x y))
    (hsplit : ∀ x y,
      BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q) =
      BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote) ++ BitCodec.encode (toRR x y))
    (hsplitAll : ∀ (g' : I.Tag) (x' : (I.dom g').denote) (y' : (I.cod g').denote),
      (BitCodec.encode (⟨g', x'⟩ : Σ g'' : I.Tag, (I.dom g'').denote)).length ≤
      (BitCodec.encode
        (⟨⟨g', x'⟩, y'⟩ : Σ q : (Σ g'' : I.Tag, (I.dom g'').denote), (wireSpec I).Range q)).length)
    {p : RAMProgram numRegs} {o : ℕ} (hblk : BlockAt p o (rrGuardBlk w cap o))
    (hPLen : ∀ x y, P ⟨g, x⟩ y → (BitCodec.encode (toRR x y)).length ≤ cap) :
    AGuardAtHT P w (2 * w + cap + 4) M A g p o rrGuardLen regQ regC regT
      (fun _ => rrGuardTime cap) := by
  have hOK := rrGuardOKAt (M := M) hw4 g toRR hA hsplit hsplitAll hblk
  refine ⟨hOK, fun x y hP => ?_⟩
  have hbsCap : (BitCodec.encode (toRR x y)).length ≤ cap := hPLen x y hP
  let eQ := BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)
  let rr := toRR x y
  let bs := BitCodec.encode rr
  let eP := BitCodec.encode
    (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)
  have heP_eq : eP = eQ ++ bs := hsplit x y
  obtain ⟨hbLen, hbRest⟩ := blockAt_app hblk (zeroLenGuardBlk_length cap o)
  obtain ⟨hbChk, hbEx⟩ := blockAt_app hbRest (rrCheckBody_length w (o + 6))
  let PreG : RAMCfg numRegs → Prop := fun c =>
    AnsBits w regC regT c eP ∧ c.data.regs regQ = eQ.length ∧
      Fits w (c.data.regs regC + c.data.regs regQ + (2 * w + cap + 4))
  obtain ⟨gL, hLB⟩ := zeroLenGuardOKAt (M := M) (ext := 2 * w + cap + 4)
    (A := fun g' x' y' =>
      if h : g' = g then (BitCodec.encode (toRR (h ▸ x') (h ▸ y'))).length ≤ cap else True)
    g (fun x' y' => (BitCodec.encode (toRR x' y')).length)
    (fun _ _ => by simp)
    (fun x' y' => by rw [hsplit x' y', List.length_append])
    (by omega) hbLen x y (spec := wireSpec I)
  simp only [dite_true] at hLB
  have hLDet : DetB (spec := wireSpec I) w M p o 6 PreG gL
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
        c'.data.regs regQ = c.data.regs regQ) 5 :=
    det_of ((hLB.congr_f (fun _ _ => by simp [hbsCap])).mono (fun _ h => h)
      (fun _ _ _ ⟨hpc', _, hpost⟩ => ⟨hpc', hpost⟩) le_rfl)
  have hLTch : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p o 6 PreG (fun _ => 0) :=
    blockExitsHaltTouchedWhere_of_det hLDet
      ((controlOrHalt_blockTouched (spec := wireSpec I) (zeroLenGuardBlk cap o) hbLen
        (zeroLenGuardBlk_controlOrHalt cap o)).mono (fun _ _ _ => trivial) (fun _ _ _ => le_rfl))
      (fun _ _ hc => hc)
  obtain ⟨gChk, hChkB0⟩ := rrCheckBody_det (spec := wireSpec I) (cap := cap) hw4 M p eQ rr hbsCap
    hbChk
  have hChkB := hChkB0.mono' (Pre' := PreG)
    (Q' := fun c c' =>
      c'.data.regs rN = (if decide (rrFitsW w rr) then 1 else 0) ∧
      c'.data.regs rZ = 0 ∧ c'.data.mem = c.data.mem ∧
      c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
      c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
      c'.data.regs regQ = c.data.regs regQ)
    (fun _ ⟨hA', hQ', hF'⟩ => ⟨heP_eq ▸ hA', hQ', hF'⟩)
    (fun _ _ _ h => h) le_rfl
  have hChkTch : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (o + 6) 145 PreG
      (fun c => c.data.regs regC + eP.length) :=
    blockExitsHaltTouchedWhere_of_det hChkB
      ((rrCheckBody_blockTouched (spec := wireSpec I) (cap := cap) hw4 M p eQ rr hbsCap hbChk).mono
        (fun _ _ ⟨hA', hQ', hF'⟩ => ⟨heP_eq ▸ hA', hQ', hF'⟩)
        (fun _ _ _ => by rw [heP_eq]))
      (fun _ _ hc => hc)
  have hPrefSpec := det_seq hLDet hChkB (fun _ _ ⟨hAns, hQ, hF⟩ ⟨_, hM, _, _, hC, hT, hQ'⟩ =>
    ⟨⟨by rw [hT]; exact hAns.1, by rw [hM, hC]; exact hAns.2.1, by rw [hC]; exact hAns.2.2⟩,
      hQ'.trans hQ, by rw [hC, hQ']; exact hF⟩)
  have hPrefTch := blockExitsHaltTouchedWhere_seq hLDet hLTch.toBlockHaltTouchedWhere hChkTch
    (fun _ _ h => h)
    (fun _ _ _ => Nat.zero_le _)
    (fun _ _ _ ⟨hAns, hQ, hF⟩ _ _ ⟨rfl, _, hM, _, _, hC, hT, hQ'⟩ =>
      ⟨⟨⟨by rw [hT]; exact hAns.1, by rw [hM, hC]; exact hAns.2.1, by rw [hC]; exact hAns.2.2⟩,
        hQ'.trans hQ, by rw [hC, hQ']; exact hF⟩, by rw [hC]⟩)
  refine ⟨fun hAy => ?_, fun hnA Td c res hpc hAns hq hFext hres => ?_⟩
  · obtain ⟨gG, hGB⟩ := hOK x y (spec := wireSpec I)
    have hEx0 : p[o + 151]? = some (.branch (.eq rN rZ) (o + 151 + 2)) := by
      simpa [rrExit] using hbEx 0 (by simp [rrExit])
    have hEx1 : p[o + 151 + 1]? = some (.jump (o + 151 + 3)) := by
      simpa [rrExit] using hbEx 1 (by simp [rrExit])
    have hF : rrFitsW w rr := ((hA x y).1 hAy).2
    have hExDet : BlockSpec (spec := wireSpec I) w M p (o + (6 + 145)) 3
        (fun d => d.data.regs rN = (if decide (rrFitsW w rr) then 1 else 0) ∧ d.data.regs rZ = 0)
        (fun d d' => d' = goto (goto d (o + 151 + 1)) (o + 151 + 3)) 2
        (fun d => pure (some (goto (goto d (o + 151 + 1)) (o + 151 + 3)))) := by
      refine ⟨?_, ?_⟩
      · rintro d ⟨hpcd, hN, hZ⟩ Tm hTm
        have hpcd' : d.pc = o + 151 := by omega
        rw [runIn_next (by simp only [InR]; omega) (by omega)
          (RamLib.Instr.ramStep_branch w M p d (.eq rN rZ) (o + 151 + 2) (hpcd' ▸ hEx0)) (by simp)]
        have hcnd : condHolds d (.eq rN rZ) = false := by simp [condHolds, hN, hZ, hF]
        simp only [hcnd, Bool.false_eq_true, ite_false]
        rw [runIn_next (by simp only [InR, goto_pc]; omega) (by simp; omega)
          (RamLib.Instr.ramStep_jump w M p _ (o + 151 + 3) (by simpa [hpcd'] using hEx1)) (by simp)]
        rw [RamLib.Run.runIn_out w M p _ _ _ _ (by simp only [InR, goto_pc]; omega)]
        simp [hpcd']
      · rintro d _ d' hd'
        simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hd'
        subst hd'
        exact ⟨⟨by simp [goto_pc], rfl⟩, by simp [goto]⟩
    have hExTch : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (o + (6 + 145)) 3
        (fun d => d.data.regs rN = (if decide (rrFitsW w rr) then 1 else 0) ∧ d.data.regs rZ = 0)
        (fun _ => 0) :=
      blockExitsHaltTouchedWhere_of_det hExDet
        ((controlOrHalt_blockTouched (spec := wireSpec I) (rrExit (o + 151)) hbEx
          (rrExit_controlOrHalt (o + 151))).mono (fun _ _ _ => trivial) (fun _ _ _ => le_rfl))
        (fun _ _ hc => hc)
    have hAll := blockExitsHaltTouchedWhere_seq hPrefSpec hPrefTch.toBlockHaltTouchedWhere
      hExTch (fun _ _ h => h) (fun _ _ _ => le_rfl)
      (fun _ _ _ _ _ _ ⟨_, _, hN, hZ, _⟩ => ⟨⟨hN, hZ⟩, Nat.zero_le _⟩)
    rw [show rrGuardLen = (6 + 145) + 3 from rfl]
    exact hAll
  · have hNotFit : ¬ rrFitsW w rr := fun hF => hnA ((hA x y).2 ⟨hbsCap, hF⟩)
    have hpre : PreG c := ⟨hAns, hq, hFext⟩
    have hNoInl : ∀ c', res ≠ .inl c' := by
      intro c' hEq
      subst hEq
      obtain ⟨gG, hGB⟩ := hOK x y (spec := wireSpec I)
      have hraw := supportWhere_subset_support P _ hres
      have hc' := (mem_runInOrHalt_inl_iff w M p o (o + rrGuardLen) Td c c').1 hraw
      have hc'' := runIn_some_mono_T w M p o (o + rrGuardLen)
        (le_max_left Td (c.time + rrGuardTime cap)) c c' hc'
      rw [hGB.run c ⟨hpc, hpre⟩ _ (le_max_right _ _)] at hc''
      simp [hnA] at hc''
    refine ⟨hNoInl, ?_⟩
    rw [runInOrHalt_sub (spec := wireSpec I) w M p
      (a := o) (b := o + (6 + 145)) Td ⟨le_rfl, by unfold rrGuardLen; omega⟩ c] at hres
    obtain ⟨r₁, hr₁, hcont⟩ := (mem_supportWhere_obind P).1 hres
    obtain ⟨hex₁, t₁⟩ := hPrefTch Td c r₁ hpc hpre hr₁
    cases r₁ with
    | inr oc =>
        simp only [Form1.RestrictSupport.supportWhere_pure, Set.mem_singleton_iff,
          Option.some.injEq] at hcont
        cases hcont
        exact t₁
    | inl d =>
        dsimp only at hcont t₁
        have hd_in : some d ∈ support (runIn (spec := wireSpec I) w M p o (o + (6 + 145)) Td c) :=
          (mem_runInOrHalt_inl_iff w M p o (o + (6 + 145)) Td c d).1
            (supportWhere_subset_support P _ hr₁)
        have hd_f := runIn_some_mono_T w M p o (o + (6 + 145))
          (le_max_left Td (c.time + (5 + (32 * bs.length + 180)))) c d hd_in
        rw [hPrefSpec.run c ⟨hpc, hpre⟩ _ (le_max_right _ _)] at hd_f
        simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hd_f
        subst hd_f
        obtain ⟨hpcd, ⟨_, hNd, hZd, _⟩, _⟩ := hPrefSpec.facts hpc hpre
        set d := gChk (gL c)
        have hEx0 : p[o + 151]? = some (.branch (.eq rN rZ) (o + 151 + 2)) := by
          simpa [rrExit] using hbEx 0 (by simp [rrExit])
        have hEx2 : p[o + 151 + 2]? = some (.halt rZ rZ) := by
          simpa [rrExit] using hbEx 2 (by simp [rrExit])
        have hpcd' : d.pc = o + 151 := by omega
        have hRd : InR o (o + rrGuardLen) d.pc := by simp only [InR, hpcd', rrGuardLen]; omega
        by_cases hTd : d.time < Td
        · rw [runInOrHalt_branch w M p hRd hTd (hpcd' ▸ hEx0)] at hcont
          have hcnd : condHolds d (.eq rN rZ) = true := by simp [condHolds, hNd, hZd, hNotFit]
          simp only [hcnd, ite_true] at hcont
          set d₁ := goto d (d.pc + 2)
          have hRd₁ : InR o (o + rrGuardLen) d₁.pc := by
            simp only [InR, d₁, goto_pc, hpcd', rrGuardLen]; omega
          by_cases hTd₁ : d₁.time < Td
          · rw [runInOrHalt_step w M p o (o + rrGuardLen) Td d₁ hRd₁ hTd₁] at hcont
            have hcont' := supportWhere_subset_support P _ hcont
            obtain ⟨s₁, hs₁, hk₁⟩ := (mem_support_bind_iff _ _ _).1 hcont'
            unfold ramStepWithin at hs₁
            have hp₁ : p[d₁.pc]? = some (.halt rZ rZ) := by simpa [d₁, hpcd'] using hEx2
            rw [hp₁] at hs₁
            dsimp only at hs₁
            split_ifs at hs₁ with hpre₁
            · obtain ⟨s₀, hs₀, hs₂⟩ := (mem_support_bind_iff _ _ _).1 hs₁
              have hz : d₁.data.regs rZ = 0 := by simp [d₁, goto_data, hZd]
              have hwf0 : wordsFor w 0 = 0 := by
                simp [wordsFor, show w ≠ 0 by omega, Nat.div_eq_of_lt (show w - 1 < w by omega)]
              simp only [ramStep, hp₁, hz, hwf0, Nat.add_zero, Fits,
                ite_eq_left (Nat.two_pow_pos w), support_pure, Set.mem_singleton_iff] at hs₀
              subst hs₀
              dsimp only at hs₂
              rw [ite_eq_left (by omega)] at hs₂
              simp only [support_pure, Set.mem_singleton_iff] at hs₂
              subst hs₂
              simp only [runInOrHaltK, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hk₁
              cases hk₁
              intro a ha
              exact t₁ a (by simpa [outCfg, d₁, goto] using ha)
            · simp only [support_pure, Set.mem_singleton_iff] at hs₁
              subst hs₁
              simp [runInOrHaltK] at hk₁
          · rw [runInOrHalt_deadline w M p o (o + rrGuardLen) Td d₁ hRd₁ hTd₁] at hcont
            simp at hcont
        · rw [runInOrHalt_deadline w M p o (o + rrGuardLen) Td d hRd hTd] at hcont
          simp at hcont

open Classical in
/-- **`PrimOKCHT P` upgrade of `queryPrimOKN_stk`**: requires `NSerST S0`, `AGuardAtHT P`, `DesFOKNT`,
and `hLP : ∀ x y, P ⟨g, x⟩ y → |aEnc I g x y| ≤ L x`. -/
theorem queryPrimOKN_stk_HT {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w stk ext : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {A : AnsPred I} (hw : 0 < w) (g : I.Tag)
    (S0 : NSerS w enc regQ stk (I.dom g) []) (hS0 : NSerST S0)
    {guardC desC : ℕ → List (RAMInstr numRegs)} {lG lD : ℕ}
    (hlG : ∀ o, (guardC o).length = lG) (hlD : ∀ o, (desC o).length = lD)
    {L LAns : (I.dom g).denote → ℕ} {tG tD : ℕ → ℕ}
    {KeepD : Fin numRegs → Prop} (hKD : KeepD regFp)
    (hbits : ∀ x, S0.bits x = BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote))
    (hdec : ∀ x, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)) = some (⟨g, x⟩, []))
    (hG : ∀ (p : RAMProgram numRegs) (o : ℕ), BlockAt p o (guardC o) →
      AGuardAtHT P w ext M A g p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (desC o) →
      DesFOKNT (spec := wireSpec I) w M enc p o lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ x y, A g x y → ∃ bs, In bs y ∧ bs.length ≤ LAns x ∧
      BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote) ++ bs)
    (hL : ∀ x y, A g x y → (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)).length ≤ L x)
    (hLP : ∀ x y, P ⟨g, x⟩ y → (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    let lS := 5 + S0.len + 5
    let tS := fun x => 5 + S0.time x + 5
    PrimOKCHT (O := O) P w M enc A (codeQueryNS stk (nwSerCodeS S0 regX) guardC desC lS lG)
      (lS + lG + lD + 14) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x => stk + 2 * tS x + L x + ext + tG (L x) + tD (LAns x) + 14) := by
  dsimp only
  let lS := 5 + S0.len + 5
  let tS : (I.dom g).denote → ℕ := fun x => 5 + S0.time x + 5
  let aEncI := @Computational.Proofs.WordRAM.Compile.QueryG.aEnc S₀ ι₀ T
  have hlS : ∀ o, (nwSerCodeS S0 regX o).length = lS := nwSerCodeS_length S0 regX
  refine PrimOKCHT.of_primOKC
    (queryPrimOKN_stk hw g S0 hlG hlD hKD hbits hdec
      (fun p o hg => (hG p o hg).1)
      (fun p o hb hd => (hD p o hb hd).1)
      hsplitN hL hmG hmD)
    (fun Δ => ⟨fun ρ => stk + 2 * tS (envHead ρ) + L (envHead ρ) + ext +
      tG (L (envHead ρ)) + tD (LAns (envHead ρ)) + 14, fun _ _ => le_rfl, ?_⟩)
  intro p offs dst room o hroom hblk ρ hb
  cases ρ with
  | cons x ρ' =>
  simp only [envHead_cons]
  have hoG : o + 6 + lS + 1 = o + (6 + lS) + 1 := by omega
  simp only [codeQueryNS] at hblk
  rw [hoG] at hblk
  have hB1 : BlockAt p o (qSeg1S stk (offs.headD 0)) := hblk.left.left.left.left.left.left
  have hBS : BlockAt p (o + 6) (nwSerCodeS S0 regX (o + 6)) := blockAt_cast _
    hblk.left.left.left.left.left.right (by simp [qSeg1S, loadSlot])
  have hBQ : BlockAt p (o + (6 + lS)) [.query regHp regQ regC regT] := blockAt_cast _
    hblk.left.left.left.left.right (by simp [qSeg1S, loadSlot, hlS]; omega)
  have hBG : BlockAt p (o + (6 + lS) + 1) (guardC (o + (6 + lS) + 1)) := blockAt_cast _
    hblk.left.left.left.right (by simp [qSeg1S, loadSlot, hlS]; omega)
  have hB3 : BlockAt p (o + (6 + lS) + 1 + lG) qSeg3N := blockAt_cast _
    hblk.left.left.right (by simp [qSeg1S, loadSlot, hlS, hlG]; omega)
  have hBD : BlockAt p (o + (6 + lS) + 1 + (lG + 4)) (desC (o + (6 + lS) + 1 + lG + 4)) :=
    blockAt_cast _ hblk.left.right (by simp [qSeg1S, qSeg3N, loadSlot, hlS, hlG]; omega)
  rw [show o + (6 + lS) + 1 + lG + 4 = o + (6 + lS) + 1 + (lG + 4) by omega] at hBD
  have hB4 : BlockAt p (o + (6 + lS) + 1 + (lG + 4 + lD)) (storeSlot regX regD dst) :=
    blockAt_cast _ hblk.right (by simp [qSeg1S, qSeg3N, loadSlot, hlS, hlG, hlD]; omega)
  have hIQ : p[o + (6 + lS)]? = some (.query regHp regQ regC regT) := by
    simpa using hBQ 0 (by simp)
  let Y1 := 2 * tS x + L x + ext + tG (L x) + tD (LAns x) + 14
  let Y := stk + Y1
  rw [show stk + 2 * tS x + L x + ext + tG (L x) + tD (LAns x) + 14 = Y by
    dsimp only [Y, Y1]; omega]
  have key : ∀ a : (I.cod g).denote, ∃ bs : List Bool, A g x a → In bs a ∧
      bs.length ≤ LAns x ∧ aEncI I g x a = qEnc I g x ++ bs := fun a =>
    if ha : A g x a then let ⟨bs, h⟩ := hsplitN x a ha; ⟨bs, fun _ => h⟩
    else ⟨[], fun h => absurd h ha⟩
  choose bsf hbsf using key
  let OutS : ℕ → List ℕ → (I.dom g).denote → Prop :=
    fun n ws v => ws = packBits w (S0.bits v) ∧ n = (S0.bits v).length
  have h13Q : 13 ≤ regQ.val := by decide
  have hKeepFp : SerKeepN regQ regFp :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  -- 1. Head `qSeg1S` (`6` instrs) + `nwSerCodeS` (`lS` instrs)
  have hH1d : DetB (spec := wireSpec I) w M p o 6
      (FramePre w enc (Env.cons x ρ') offs hb dst room Y)
      (execs (qSeg1S stk (offs.headD 0)))
      (fun c _ => FramePre w enc (Env.cons x ρ') offs hb dst room Y c) 6 :=
    DetB.len_eq ((det_straight (spec := wireSpec I) (w := w) (M := M) (p := p)
      (qSeg1S stk (offs.headD 0)) o hB1).mono'
      (Pre' := FramePre w enc (Env.cons x ρ') offs hb dst room Y)
      (Q' := fun c _ => FramePre w enc (Env.cons x ρ') offs hb dst room Y c)
      (fun c hc => by
        obtain ⟨-, hk⟩ := framePre_head hc
        obtain ⟨-, -, -, hwin, hbhp, hfit, -⟩ := hc
        exact qSeg1S_safe stk _ c (fits_mono hfit (by omega))
          (fits_mono hfit (by dsimp only [Y]; omega)))
      (fun c _ hc _ => hc) le_rfl) (qSeg1S_length _ _)
  have hB1_tch := simple_blockExitsHaltTouchedWhere (spec := wireSpec I) (P := P) (w := w) (M := M)
    (p := p) (qSeg1S stk (offs.headD 0))
    (Pre := FramePre w enc (.cons x ρ') offs hb dst room Y)
    (B := fun c => c.data.regs regHp + Y) hB1 rfl
    (fun c _ hc => by
      obtain ⟨-, hk⟩ := framePre_head hc
      obtain ⟨-, -, _, hwin, hbhp, _, -⟩ := hc
      dsimp only [List.headD] at hk ⊢
      refine qSeg1S_instrsTouchedBelow stk (offs.headD 0) ?_
      simp [List.headD] at hk hwin hbhp ⊢; omega)
  obtain ⟨gS, hSd⟩ := detBT_param (spec := wireSpec I) (w := w) (M := M) (p := p)
    (o := o + 6) (len := lS) (t := tS x)
    (fun d => ∃ H0, d.data.regs regHp = H0 + stk ∧
      SerFSPre w enc stk hb H0 regX (tS x) (I.dom g) x d)
    (fun d => d.data.regs regHp - stk)
    (fun H0 d => d.data.regs regHp = H0 + stk ∧
      SerFSPre w enc stk hb H0 regX (tS x) (I.dom g) x d)
    (SerFSPost regQ stk (SerKeepN regQ) (tS x) OutS x)
    (fun d => d.data.regs regC + wordsFor w (S0.bits x).length)
    (fun d ⟨H0, h1, h2⟩ => ⟨by omega, by rw [show d.data.regs regHp - stk = H0 by omega]; exact h2⟩)
    (fun H0 => by
      obtain ⟨g1, hg1⟩ := nwSer_serFSOK_of (spec := wireSpec I) hw h13Q S0 M p (o + 6) hb H0 regX
        (Keep := SerKeepN regQ) (tS := tS) (Out := OutS)
        (fun _ h => h) (fun _ => le_rfl) (fun _ => ⟨rfl, rfl⟩) hBS x
      have hT1 := nwSerCodeS_touched (spec := wireSpec I) hw h13Q S0 hS0 M p (o + 6) hb H0 regX
        (tS := tS) (fun _ => le_rfl) hBS x
      exact ⟨g1, (DetBT.of_detB_blockTouched (det_of hg1) hT1).mono
        (fun _ h => h.2) (fun _ _ _ hq _ => hq) (fun _ _ _ => le_rfl) le_rfl⟩)
  have hBS_tch := blockExitsHaltTouchedWhere_of_det (P := P) hSd.toDetB hSd.toBlockTouched
    (fun _ _ h => h)
  have hHead_spec := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq hH1d hSd.toDetB
    (fun c _ _ _ hc => by
      obtain ⟨hR, _⟩ := framePre_head hc.2
      obtain ⟨-, -, -, -, -, hfit, -⟩ := hc.2
      obtain ⟨hX, hC, hHp, _, hM⟩ := qSeg1S_exec stk (offs.headD 0) c
      exact ⟨c.data.regs regHp, hHp, by rw [hX, hM]; exact hR, by rw [hC],
        by rw [hC]; exact fits_mono hfit (by dsimp only [Y, Y1]; omega)⟩)
  have hHead_tch := blockExitsHaltTouchedWhere_seq hH1d hB1_tch.toBlockHaltTouchedWhere hBS_tch
    (fun _ _ h => h) (fun _ _ _ => le_rfl)
    (fun c c₁ _ _ _ _ ⟨e1, hc⟩ => by
      subst c₁
      obtain ⟨hR, _⟩ := framePre_head hc
      obtain ⟨_, _, _, _, _, hfit, _⟩ := hc
      obtain ⟨hX, hC, hHp, _, hM⟩ := qSeg1S_exec stk (offs.headD 0) c
      have hbt := S0.bits_le_time x
      have hwf := wordsFor_le_self hw (S0.bits x).length
      exact ⟨⟨c.data.regs regHp, hHp, by rw [hX, hM]; exact hR, by rw [hC],
        by rw [hC]; exact fits_mono hfit (by dsimp only [Y, Y1]; omega)⟩,
        by rw [hC]; dsimp only [Y, Y1, tS]; omega⟩)
  -- 2. `.query` + `guardC` + `qSeg3N` + `desC` + `storeSlot`
  let oQ := o + (6 + lS)
  let lK := lG + 4 + lD + 3
  let PreQ : RAMCfg numRegs → Prop := fun c =>
    (∃ mem0 ws, OutS (c.data.regs regQ) ws x ∧
      c.data.mem = writeWords mem0 (c.data.regs regHp) ws) ∧
    c.data.regs regQ = (qEnc I g x).length ∧
    c.data.regs regC = c.data.regs regHp + (packBits w (qEnc I g x)).length ∧
    (packBits w (qEnc I g x)).length ≤ tS x ∧
    0 < hb ∧ hb + stk ≤ c.data.regs regHp ∧
    c.data.regs regFp + dst < hb ∧ Fits w (c.data.regs regHp + Y1)
  have hGuard := hG p (oQ + 1) hBG
  have hDes := hD p (oQ + 1 + (lG + 4)) hb hBD
  have hTailGood : ∀ a, P ⟨g, x⟩ a → A g x a →
      BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (oQ + 1) lK
        (fun qc => TailPre w (aEncI I g x a) (qEnc I g x) hb dst (tD (bsf a).length) qc ∧
          Fits w (qc.data.regs regC + (qEnc I g x).length + ext))
        (fun qc => qc.data.regs regC + (aEncI I g x a).length + tD (bsf a).length) := by
    intro a hPa ha
    obtain ⟨hIn, _, hsp⟩ := hbsf a ha
    have hlen : (aEncI I g x a).length = (qEnc I g x).length + (bsf a).length := by
      rw [hsp, List.length_append]
    have hPk := packBits_length_le hw (aEncI I g x a)
    obtain ⟨gG, hGB⟩ := hGuard.1 x a (spec := wireSpec I)
    let PreT : RAMCfg numRegs → Prop := fun qc =>
      TailPre w (aEncI I g x a) (qEnc I g x) hb dst (tD (bsf a).length) qc ∧
        Fits w (qc.data.regs regC + (qEnc I g x).length + ext)
    have hGS := block_mono (hGB.congr_f (f' := fun c => pure (some (gG c)))
        (fun _ _ => by simp [ha]))
      (Pre' := PreT)
      (Post' := fun c c' => (c' = gG c ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
        c'.data.regs regQ = c.data.regs regQ) ∧ PreT c)
      (fun c _ ⟨hc, hFext⟩ => ⟨hc.1, hc.2.1, hc.2.1 ▸ hFext⟩)
      (fun _ _ _ hc _ h => ⟨⟨h.1, h.2.2⟩, hc⟩) le_rfl
    have hGT : BlockHaltTouchedWhere (spec := wireSpec I) P w M p (oQ + 1) lG PreT
        (fun qc => qc.data.regs regC + (aEncI I g x a).length + tD (bsf a).length) :=
      (((hGuard.2 x a hPa).1 ha).mono
        (fun _ _ ⟨hc, hFext⟩ => ⟨hc.1, hc.2.1, hc.2.1 ▸ hFext⟩)
        (fun _ _ _ => Nat.le_add_right _ _)).toBlockHaltTouchedWhere
    have hS3_spec := straight_spec (spec := wireSpec I) w M p qSeg3N (oQ + 1 + lG) hB3
    have hS3_tch := simple_blockExitsHaltTouchedWhere (spec := wireSpec I) (P := P) (w := w)
      (M := M) (p := p) qSeg3N (Pre := fun _ => True) (B := fun _ => 0) hB3 rfl
      (fun _ _ _ => by simp [qSeg3N, InstrsTouchedBelow, InstrTouchedBelow])
    have h12_spec := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq hGS hS3_spec
      (fun _ _ _ _ h => by
        obtain ⟨⟨-, _, _, hhp, hC, hT, _⟩, ⟨⟨hTl, _, _⟩, _, hC0, _, _, _, hFit⟩, _⟩ := h
        exact qSeg3N_safe _ (by omega) (fits_mono hFit (by omega)))
    have h12_tch := blockExitsHaltTouchedWhere_seq hGS hGT hS3_tch
      (fun _ _ h => h) (fun _ _ _ => le_rfl)
      (fun _ _ _ _ _ _ _ => ⟨trivial, Nat.zero_le _⟩)
    obtain ⟨gD, hDB⟩ := hDes.1 (qEnc I g x) (bsf a) a hIn
    have hDT := blockExitsHaltTouchedWhere_of_det (P := P) hDB
      (hDes.2 (qEnc I g x) (bsf a) a hIn) (fun _ _ hc => hc)
    have h123_spec := Computational.Proofs.WordRAM.Compile.Templates.Common.det_seq h12_spec hDB
      (fun c _ _ _ h => by
        obtain ⟨⟨⟨-, hm, _, hhp, hC, hT, hQ⟩, ⟨⟨hTl, hW, _⟩, hQ0, _, hb0, _, _, hFit⟩, _⟩, -⟩ := h
        obtain ⟨hHp3, hC3, hT3, hQ3, -, hM3⟩ := qSeg3N_exec (gG c)
        refine ⟨by rw [hQ3, hQ, hQ0], by rw [hT3, hT, hQ, hQ0, hTl]; omega,
          by rw [hM3, hC3, hm, hC, ← hsp]; exact hW,
          by rw [hC3, hHp3, hC, hT, hTl, ← hsp]; omega, hb0,
          by rw [hHp3, hC, hT]; omega, by rw [hHp3, hC, hT, hTl]; exact hFit⟩)
    have h123_tch := blockExitsHaltTouchedWhere_seq h12_spec h12_tch.toBlockHaltTouchedWhere hDT
      (fun _ _ h => h) (fun _ _ _ => le_rfl)
      (fun c _ _ _ _ _ h => by
        obtain ⟨⟨⟨-, hm, _, hhp, hC, hT, hQ⟩, ⟨⟨hTl, hW, _⟩, hQ0, _, hb0, _, _, hFit⟩, _⟩,
          rfl, -⟩ := h
        obtain ⟨hHp3, hC3, hT3, hQ3, -, hM3⟩ := qSeg3N_exec (gG c)
        exact ⟨⟨by rw [hQ3, hQ, hQ0], by rw [hT3, hT, hQ, hQ0, hTl]; omega,
          by rw [hM3, hC3, hm, hC, ← hsp]; exact hW,
          by rw [hC3, hHp3, hC, hT, hTl, ← hsp]; omega, hb0,
          by rw [hHp3, hC, hT]; omega, by rw [hHp3, hC, hT, hTl]; exact hFit⟩,
          by rw [hHp3, hC, hT, hTl]⟩)
    have hS4_tch := simple_blockExitsHaltTouchedWhere (spec := wireSpec I) (P := P) (w := w)
      (M := M) (p := p) (storeSlot regX regD dst)
      (Pre := fun c₃ => c₃.data.regs regFp + dst < c₃.data.regs regHp)
      (B := fun c₃ => c₃.data.regs regHp) hB4 rfl
      (fun _ _ hlt => by
        simp [storeSlot, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set, RAMBinOp.eval,
          Function.update, regD, regFp, regHp] at hlt ⊢; omega)
    have h1234 := blockExitsHaltTouchedWhere_seq h123_spec h123_tch.toBlockHaltTouchedWhere hS4_tch
      (fun _ _ h => h) (fun _ _ _ => le_rfl)
      (fun c _ _ _ _ _ h => by
        obtain ⟨⟨⟨⟨-, _, hfp, _, hC, hT, _⟩, ⟨⟨hTl, _, _⟩, _, _, _, hbhp, hfd, _⟩, _⟩, -⟩,
          rfl, _, hle, hle', _, _, hK⟩ := h
        obtain ⟨hHp3, -, -, -, hFp3, -⟩ := qSeg3N_exec (gG c)
        have hfp3 : (gD (execs qSeg3N (gG c))).data.regs regFp = c.data.regs regFp := by
          rw [hK _ hKD, hFp3, hfp]
        exact ⟨by rw [hfp3]; rw [hHp3, hC, hT] at hle; omega,
          by rw [hHp3, hC, hT, hTl] at hle'; exact hle'⟩)
    rw [show lK = ((lG + 4) + lD) + 3 from rfl]
    exact h1234
  have hne : ∀ (c : RAMCfg numRegs) (a : (I.cod g).denote) (i : Fin numRegs), i ≠ regT →
      (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a).data.regs i =
        c.data.regs i := fun _ _ _ hi => queryCfg_regs_ne hi
  have hQH : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p oQ (1 + lK) PreQ
      (fun c => c.data.regs regHp + Y1) := by
    intro Td c res hpc hc hres
    obtain ⟨⟨_, ws, ⟨hws, hn⟩, hm⟩, hQ, hC, hle, h0, hbhp, hfd, hF⟩ := hc
    have hR : InR oQ (oQ + (1 + lK)) c.pc := by simp only [InR]; omega
    by_cases hTd : c.time < Td
    · rw [runInOrHalt_step w M p oQ (oQ + (1 + lK)) Td c hR hTd] at hres
      unfold ramStepWithin at hres
      rw [show p[c.pc]? = some (.query regHp regQ regC regT) from hpc ▸ hIQ] at hres
      dsimp only at hres
      split_ifs at hres with hpreT
      · have hfitQ : Fits w (c.data.regs regHp + wordsFor w (c.data.regs regQ)) := by
          rw [hQ, ← packBits_length hw]
          exact fits_mono hF (by dsimp only [Y1]; omega)
        have hinQ : queryIn (spec := wireSpec I) w c regHp regQ = some (⟨g, x⟩, []) := by
          have hwf : wordsFor w (c.data.regs regQ) = ws.length := by
            rw [hQ, ← packBits_length hw, hws, hbits x]
          unfold queryIn
          rw [hm, unpackWords_writeWords_take _ _ _ hwf, hws, hn, hbits x]
          obtain ⟨k, -, he⟩ := DslWordCodecProofs.packBits_spec hw (qEnc I g x)
          rw [he]; simpa using hdec x
        rw [ramStep_query w M c regHp regQ regC regT p (hpc ▸ hIQ),
          ite_eq_left hfitQ, hinQ] at hres
        simp only [bind_assoc] at hres
        obtain ⟨a, haQ, hk⟩ := (mem_supportWhere_bind P).1 hres
        have hPa : P ⟨g, x⟩ a := (mem_supportWhere_query_inr P ⟨g, x⟩ a).1 haQ
        have hLaP : (aEncI I g x a).length ≤ L x := hLP x a hPa
        have hPkA : (packBits w (aEncI I g x a)).length ≤ (aEncI I g x a).length :=
          packBits_length_le hw _
        split_ifs at hk with hok'
        · rw [pure_bind] at hk
          dsimp only at hk
          set qc := queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a
          split_ifs at hk with hqcT
          · rw [pure_bind] at hk
            simp only [runInOrHaltK] at hk
            split_ifs at hk with htt
            · have hpc1 : qc.pc = oQ + 1 := by simp [qc, queryCfg, hpc]
              have tQ : TouchedBelow (c.data.regs regHp + Y1) c qc := by
                refine queryCfg_touchedBelow ?_ ?_
                · rw [hQ, ← packBits_length hw]; dsimp only [Y1]; omega
                · change c.data.regs regC + (packBits w (aEncI I g x a)).length ≤
                    c.data.regs regHp + Y1
                  rw [hC]; dsimp only [Y1]; omega
              have hAns : AnsBits w regC regT qc (aEncI I g x a) :=
                ⟨queryCfg_regs_outLen,
                 by rw [hne c a regC (by decide)]; exact wordsAt_writeWords _ _ _,
                 by rw [hne c a regC (by decide)]; exact hok'.2⟩
              have hql : qc.data.regs regQ = (qEnc I g x).length := by
                rw [hne c a regQ (by decide)]; exact hQ
              have hFext : Fits w (qc.data.regs regC + qc.data.regs regQ + ext) := by
                rw [hne c a regC (by decide), hne c a regQ (by decide), hC, hQ]
                exact fits_mono hF (by
                  have hb_time := S0.bits_le_time x
                  rw [hbits x] at hb_time
                  change (qEnc I g x).length ≤ S0.time x at hb_time
                  dsimp only [Y1, tS] at *; omega)
              by_cases ha : A g x a
              · have hbsL : (bsf a).length ≤ LAns x := (hbsf a ha).2.1
                have hmDa : tD (bsf a).length ≤ tD (LAns x) := hmD hbsL
                have hPK : TailPre w (aEncI I g x a) (qEnc I g x) hb dst (tD (bsf a).length) qc ∧
                    Fits w (qc.data.regs regC + (qEnc I g x).length + ext) := by
                  refine ⟨⟨hAns, hql, ?_, h0, ?_, ?_, ?_⟩, ?_⟩
                  · rw [hne c a regC (by decide), hne c a regHp (by decide)]; exact hC
                  · rw [hne c a regHp (by decide)]; omega
                  · rw [hne c a regFp (by decide)]; exact hfd
                  · rw [hne c a regC (by decide), hC]
                    exact fits_mono hF (by dsimp only [Y1]; omega)
                  · rwa [← hql]
                have hBK : qc.data.regs regC + (aEncI I g x a).length + tD (bsf a).length ≤
                    c.data.regs regHp + Y1 := by
                  rw [hne c a regC (by decide), hC]; dsimp only [Y1]; omega
                rw [runInOrHalt_sub (spec := wireSpec I) w M p
                  (a := oQ + 1) (b := oQ + 1 + lK) Td ⟨by omega, by omega⟩ qc] at hk
                obtain ⟨r₁, hr₁, hcont⟩ := (mem_supportWhere_obind P).1 hk
                obtain ⟨hex₁, tK⟩ := hTailGood a hPa ha Td qc r₁ hpc1 hPK hr₁
                cases r₁ with
                | inr oc =>
                    simp only [Form1.RestrictSupport.supportWhere_pure, Set.mem_singleton_iff,
                      Option.some.injEq] at hcont
                    cases hcont
                    exact ⟨(fun _ h => nomatch h), tQ.trans (tK.mono hBK)⟩
                | inl c₃ =>
                    dsimp only at hcont tK
                    have hpc₃ := hex₁ c₃ rfl
                    rw [runInOrHalt_out w M p oQ (oQ + (1 + lK)) Td c₃
                      (by simp only [InR]; omega)] at hcont
                    simp only [Form1.RestrictSupport.supportWhere_pure, Set.mem_singleton_iff,
                      Option.some.injEq] at hcont
                    cases hcont
                    exact ⟨(by intro _ h; cases h; omega), tQ.trans (tK.mono hBK)⟩
              · rw [runInOrHalt_sub (spec := wireSpec I) w M p
                  (a := oQ + 1) (b := oQ + 1 + lG) Td ⟨by omega, by dsimp only [lK]; omega⟩ qc] at hk
                obtain ⟨r₁, hr₁, hcont⟩ := (mem_supportWhere_obind P).1 hk
                obtain ⟨hNoInl, tG₁⟩ :=
                  (hGuard.2 x a hPa).2 ha Td qc r₁ hpc1 hAns hql hFext hr₁
                cases r₁ with
                | inl c₁ => exact absurd rfl (hNoInl c₁)
                | inr oc =>
                    simp only [Form1.RestrictSupport.supportWhere_pure, Set.mem_singleton_iff,
                      Option.some.injEq] at hcont
                    cases hcont
                    have hBG_le : qc.data.regs regC + (aEncI I g x a).length ≤
                        c.data.regs regHp + Y1 := by
                      rw [hne c a regC (by decide), hC]; dsimp only [Y1]; omega
                    exact ⟨(fun _ h => nomatch h), tQ.trans (tG₁.mono hBG_le)⟩
            · simp at hk
          · simp [runInOrHaltK] at hk
        · rw [pure_bind] at hk; simp [runInOrHaltK] at hk
      · simp [runInOrHaltK] at hres
    · rw [runInOrHalt_deadline w M p oQ (oQ + (1 + lK)) Td c hR hTd] at hres
      simp at hres
  let PreAll : RAMCfg numRegs → Prop := fun c =>
    FramePre w enc (.cons x ρ') offs hb dst room Y c ∧
      compFitsW w enc A (Comp.query g (.var .zero) : Comp O I (_ :: _) _) (.cons x ρ')
  have hAll := blockExitsHaltTouchedWhere_seq
    (PreA := PreAll) (B := fun c => c.data.regs regHp + Y)
    hHead_spec
    (hHead_tch.toBlockHaltTouchedWhere.mono (fun _ _ hc => hc.1) (fun _ _ _ => le_rfl))
    hQH
    (fun _ _ hc => hc.1) (fun _ _ _ => le_rfl)
    (fun c c₂ _ ⟨hFP, _⟩ _ _ ⟨⟨_, _⟩, e2, _, ws, ⟨hws, hn⟩, hwsl, hW1, _, hcur, hhp, _, hKp⟩ => by
      subst e2
      obtain ⟨-, _⟩ := framePre_head hFP
      obtain ⟨-, -, h0, hwin, hbhp, hfit, -⟩ := hFP
      obtain ⟨_, hC1, hHp1, hFp1, _⟩ := qSeg1S_exec stk (offs.headD 0) c
      have hfp : (gS (execs (qSeg1S stk (offs.headD 0)) c)).data.regs regFp = c.data.regs regFp := by
        rw [hKp _ hKeepFp, hFp1]
      have hhp' : (gS (execs (qSeg1S stk (offs.headD 0)) c)).data.regs regHp =
          c.data.regs regHp + stk := by
        rw [hhp, hHp1]
      refine ⟨⟨⟨(gS (execs (qSeg1S stk (offs.headD 0)) c)).data.mem, ws, ⟨hws, hn⟩, ?_⟩,
        by rw [hn, hbits x],
        by rw [hcur, hC1, hhp', hws, hbits x],
        by unfold qEnc; rw [← hbits x, ← hws]; exact hwsl,
        h0, by rw [hhp']; omega, by rw [hfp]; omega,
        by rw [hhp', show c.data.regs regHp + stk + Y1 = c.data.regs regHp + Y by
          dsimp only [Y]; omega]; exact hfit⟩,
        by rw [hhp']; dsimp only [Y]; omega⟩
      rw [hhp', ← hC1]
      exact mem_eq_writeWords_self hW1)
  rw [show lS + lG + lD + 14 = (6 + lS) + (1 + lK) by dsimp only [lK]; omega]
  exact hAll.toBlockHaltTouchedWhere

/-! ### 5.4 Top-level `compKindQueryCode_okOnHT` and `prefixLiftQueryCode_okOnHT` -/

/-- Raw `.query`-buffer `ShortAnsAt` predicate for `compKindIface`: uses `e2eOpRawExt ℓ o |encode q|`
on active `MPrimG` ops (accepting BOTH `mprimAnsBudget ℓ` and `compKindAnsPred`), because
`zeroLenGuardBlk (e2eOpGuardCap ℓ o)` halts zero-touch (`rD = 0`) on answers exceeding
`e2eOpGuardCap ℓ o` within `e2eOpRawExt`. -/
@[expose] def compKindRawShortAns (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w) (cap : ℕ) :
    AnsPred (compKindIface S ℓ Pt MP w hw) :=
  let B := compKindBij S ℓ Pt MP w hw
  fun g x y =>
    match g, x, y with
    | .inl (.inl ⟨o, ho⟩), x, y =>
        isNonHmacE2EOp o = true →
          ShortAnsAt (MPrimG ℓ Pt + keyIndSpec S)
            (fun q => e2eOpRawExt ℓ o (BitCodec.encode q).length)
            (B.toQ (.inl (.inl ⟨o, ho⟩)) x) (B.ansFwd (.inl (.inl ⟨o, ho⟩)) x y)
    | .inl (.inr (.inl s)), _, _ => nomatch s
    | .inl (.inr (.inr .keyInd)), x, y =>
        ShortAnsAt (MPrimG ℓ Pt + keyIndSpec S) (fun _ => cap)
          (B.toQ (.inl (.inr (.inr .keyInd))) x) (B.ansFwd (.inl (.inr (.inr .keyInd))) x y)
    | .inr _, _, _ => True

theorem compKindRawShortAns_of_ansPred {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w)
    (g : (compKindIface S ℓ Pt MP w hw).Tag)
    (x : ((compKindIface S ℓ Pt MP w hw).dom g).denote)
    (y : ((compKindIface S ℓ Pt MP w hw).cod g).denote)
    (h : compKindAnsPred S ℓ Pt MP w hw cap g x y) :
    compKindRawShortAns S ℓ Pt MP w hw cap g x y := by
  rcases g with (⟨o, ho⟩ | (s | ⟨⟩)) | _
  · intro hnh
    exact shortAnsAt_mono (h hnh) (e2eOpGuardCap_le_rawExt ℓ o _)
  · nomatch s
  · exact h
  · trivial

/-- Direct bridge from `ansBudgetSum (mprimAnsBudget ℓ) (keyIndAnsBudget S)` to
`compKindRawShortAns` (`9 * ℓ + 2 ^ 23 ≤ cap`). -/
theorem compKindRawShortAns_of_shortAnsAt {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (hcap : 9 * ℓ + 2 ^ 23 ≤ cap)
    (g : (compKindIface S ℓ Pt MP w hw).Tag)
    (x : ((compKindIface S ℓ Pt MP w hw).dom g).denote)
    (y : ((compKindIface S ℓ Pt MP w hw).cod g).denote)
    (hShort : ShortAnsAt (MPrimG ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (keyIndAnsBudget S))
      ((compKindBij S ℓ Pt MP w hw).toQ g x)
      ((compKindBij S ℓ Pt MP w hw).ansFwd g x y)) :
    compKindRawShortAns S ℓ Pt MP w hw cap g x y := by
  rcases g with (⟨o, ho⟩ | (s | ⟨⟩)) | _
  · intro _
    exact shortAnsAt_mono hShort
      (mprimAnsBudget_le_e2eOpRawExt MP (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw)
        (Inst1.e2eKeyIndWireBijR S ℓ Pt w hw) o ho x)
  · nomatch s
  · dsimp only [compKindRawShortAns]
    refine shortAnsAt_mono hShort ?_
    change keyIndAnsBudget S (keyIndQdec x) ≤ cap
    dsimp only [keyIndAnsBudget]
    omega
  · trivial

/-- Pure raw-buffer `ShortAnsAt` predicate for `prefixLiftIface` (dropping BOTH `rrFitsW w` on
`.dl`/`.ij` AND tightening to `e2eOpGuardCap ℓ o` on `MPrimG` ops): uses `e2eOpRawExt ℓ o |encode q|`
on active `MPrimG` ops because `zeroLenGuardBlk (e2eOpGuardCap ℓ o)` and `rrGuardBlk` halt
zero-touch (`Finset.Ico 0 0 = ∅`) on rejected answers within the raw `.query` buffer. -/
@[expose] def prefixLiftShortAns (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) (_capM capS : ℕ) :
    AnsPred (prefixLiftIface ℓ Pt MP w hw0) :=
  let B := prefixWireBij ℓ Pt MP w hw0
  fun g x y =>
    match g, x, y with
    | .inl (.inl ⟨o, ho⟩), x, y =>
        isNonHmacE2EOp o = true →
          ShortAnsAt (MPrimG ℓ Pt + SessG ℓ)
            (fun q => e2eOpRawExt ℓ o (BitCodec.encode q).length)
            (B.toQ (.inl (.inl ⟨o, ho⟩)) x) (B.ansFwd (.inl (.inl ⟨o, ho⟩)) x y)
    | .inl (.inr (.inl s)), _, _ => nomatch s
    | .inl (.inr (.inr .tr)), x, y =>
        ShortAnsAt (MPrimG ℓ Pt + SessG ℓ) (fun _ => capS)
          (B.toQ (.inl (.inr (.inr .tr))) x) (B.ansFwd (.inl (.inr (.inr .tr))) x y)
    | .inl (.inr (.inr .ch)), x, y =>
        ShortAnsAt (MPrimG ℓ Pt + SessG ℓ) (fun _ => capS)
          (B.toQ (.inl (.inr (.inr .ch))) x) (B.ansFwd (.inl (.inr (.inr .ch))) x y)
    | .inl (.inr (.inr .cr)), x, y =>
        ShortAnsAt (MPrimG ℓ Pt + SessG ℓ) (fun _ => capS)
          (B.toQ (.inl (.inr (.inr .cr))) x) (B.ansFwd (.inl (.inr (.inr .cr))) x y)
    | .inl (.inr (.inr .dl)), x, y =>
        ShortAnsAt (MPrimG ℓ Pt + SessG ℓ) (fun _ => capS)
          (B.toQ (.inl (.inr (.inr .dl))) x) (B.ansFwd (.inl (.inr (.inr .dl))) x y)
    | .inl (.inr (.inr .ij)), x, y =>
        ShortAnsAt (MPrimG ℓ Pt + SessG ℓ) (fun _ => capS)
          (B.toQ (.inl (.inr (.inr .ij))) x) (B.ansFwd (.inl (.inr (.inr .ij))) x y)
    | .inr _, _, _ => True

theorem prefixLiftShortAns_of_ansPred {ℓ w capM capS : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    (g : (prefixLiftIface ℓ Pt MP w hw0).Tag)
    (x : ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote)
    (y : ((prefixLiftIface ℓ Pt MP w hw0).cod g).denote)
    (h : prefixLiftAnsPred ℓ Pt MP w hw0 capM capS g x y) :
    prefixLiftShortAns ℓ Pt MP w hw0 capM capS g x y := by
  rcases g with (⟨o, ho⟩ | (s | gS)) | _
  · intro hnh
    exact shortAnsAt_mono (h hnh) (e2eOpGuardCap_le_rawExt ℓ o _)
  · nomatch s
  · rcases gS with _ | _ | _ | _ | _
    · exact h
    · exact h
    · exact h.1
    · exact h.1
    · exact h
  · trivial

/-- Direct bridge from `ShortAnsAt (MPrimG ℓ Pt + SessG ℓ) (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => bSess))`
to `prefixLiftShortAns` (`9 * ℓ + 2 ^ 23 ≤ capM`, `bSess ≤ capS`, **zero** `rrFitsW` side condition!). -/
theorem prefixLiftShortAns_of_shortAnsAt {ℓ w capM capS bSess : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    (_hcapM : 9 * ℓ + 2 ^ 23 ≤ capM) (hcapS : bSess ≤ capS)
    (g : (prefixLiftIface ℓ Pt MP w hw0).Tag)
    (x : ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote)
    (y : ((prefixLiftIface ℓ Pt MP w hw0).cod g).denote)
    (hShort : ShortAnsAt (MPrimG ℓ Pt + SessG ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => bSess))
      ((prefixWireBij ℓ Pt MP w hw0).toQ g x)
      ((prefixWireBij ℓ Pt MP w hw0).ansFwd g x y)) :
    prefixLiftShortAns ℓ Pt MP w hw0 capM capS g x y := by
  rcases g with (⟨o, ho⟩ | (s | gS)) | _
  · intro _
    exact shortAnsAt_mono hShort
      (mprimAnsBudget_le_e2eOpRawExt MP (Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0)
        (Inst2.e2eSessionWireBijR ℓ Pt w hw0) o ho x)
  · nomatch s
  · rcases gS with _ | _ | _ | _ | _ <;>
      { dsimp only [prefixLiftShortAns]; exact shortAnsAt_mono hShort hcapS }
  · trivial

private theorem e2eOp_primOKCHT {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {O : Ops (atomicSig ℓ Pt)} {M : RAMMacros} {MP : ModelPrimArgs ℓ Pt}
    (J : Iface (atomicSig ℓ Pt) (unifSpec + W)) (BJ : WireBij W J)
    [BitCodec (Σ g : (e2eIface ℓ Pt W MP J).Tag, ((e2eIface ℓ Pt W MP J).dom g).denote)]
    [BitCodec (Σ q : (Σ g : (e2eIface ℓ Pt W MP J).Tag, ((e2eIface ℓ Pt W MP J).dom g).denote),
      (wireSpec (e2eIface ℓ Pt W MP J)).Range q)]
    (P : ∀ q : (wireSpec (e2eIface ℓ Pt W MP J)).Domain,
      (wireSpec (e2eIface ℓ Pt W MP J)).Range q → Prop)
    (A : AnsPred (e2eIface ℓ Pt W MP J))
    (hw : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptWidth Pt)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt W MP o).isSome = true) (hnh : isNonHmacE2EOp o = true)
    (ansEnc : ((e2eIface ℓ Pt W MP J).dom (.inl (.inl ⟨o, ho⟩))).denote →
      ((e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩))).denote → List Bool)
    (hDomEnc : ∀ x,
      BitCodec.encode (⟨.inl (.inl ⟨o, ho⟩), x⟩ : Σ g', ((e2eIface ℓ Pt W MP J).dom g').denote) =
        BitCodec.encode ((e2eWireBij ℓ Pt W MP J BJ).toQ (.inl (.inl ⟨o, ho⟩)) x))
    (hDomDec : ∀ x,
      BitCodec.decode (α := Σ g', ((e2eIface ℓ Pt W MP J).dom g').denote)
        (BitCodec.encode (⟨.inl (.inl ⟨o, ho⟩), x⟩ : Σ g', ((e2eIface ℓ Pt W MP J).dom g').denote)) =
      some (⟨.inl (.inl ⟨o, ho⟩), x⟩, []))
    (hSplit : ∀ x y,
      BitCodec.encode (⟨⟨.inl (.inl ⟨o, ho⟩), x⟩, y⟩ :
        Σ q : (Σ g', ((e2eIface ℓ Pt W MP J).dom g').denote),
          (wireSpec (e2eIface ℓ Pt W MP J)).Range q) =
      BitCodec.encode (⟨.inl (.inl ⟨o, ho⟩), x⟩ : Σ g', ((e2eIface ℓ Pt W MP J).dom g').denote) ++
        ansEnc x y)
    (hLay : ∀ x y,
      layEnc (aEnc ℓ Pt) (sLay ℓ Pt ((e2eIface ℓ Pt W MP J).cod (.inl (.inl ⟨o, ho⟩)))
        (adm_noTbl _ (e2eOpCod_adm MP J o ho))) y = ansEnc x y)
    (hA_iff : ∀ x y, A (.inl (.inl ⟨o, ho⟩)) x y ↔ (ansEnc x y).length ≤ e2eOpGuardCap ℓ o)
    (hP_raw : ∀ x y, P ⟨.inl (.inl ⟨o, ho⟩), x⟩ y →
      (ansEnc x y).length ≤
        e2eOpRawExt ℓ o (BitCodec.encode ((e2eWireBij ℓ Pt W MP J BJ).toQ (.inl (.inl ⟨o, ho⟩)) x)).length) :
    let I := e2eIface ℓ Pt W MP J
    let Bij := e2eWireBij ℓ Pt W MP J BJ
    let g0 : I.Tag := .inl (.inl ⟨o, ho⟩)
    let codT := I.cod g0
    let S0 := e2eOpSer MP J w o ho hnh
    let gCap := e2eOpGuardCap ℓ o
    PrimOKCHT (O := O) P w M (aEnc ℓ Pt) A
      (if isPow8E2EOp o then
        codeQueryNS S0.1 (nwSerCodeS S0.2 regX) (zeroLenGuardBlk gCap)
          (wordBaseDesCode w) (5 + S0.2.len + 5) 6
      else
        codeQueryNS S0.1 (nwSerCodeS S0.2 regX) (zeroLenGuardBlk gCap)
          (sLayKDesCode ℓ (ptWidth Pt) w Pt hw codT (adm_noTbl codT (e2eOpCod_adm MP J o ho)))
          (5 + S0.2.len + 5) 6)
      (if isPow8E2EOp o then
        (5 + S0.2.len + 5) + 6 + wordBaseDesLen + 14
      else
        (5 + S0.2.len + 5) + 6 +
          sLayKDesLen ℓ (ptWidth Pt) w Pt hw codT (adm_noTbl codT (e2eOpCod_adm MP J o ho)) + 14)
      1
      (fun _ => Comp.query g0 (.var .zero))
      (fun x =>
        let qlen := (BitCodec.encode (Bij.toQ g0 x)).length
        let tSx := 5 + S0.2.time x + 5
        let rExt := e2eOpRawExt ℓ o qlen
        if isPow8E2EOp o then
          S0.1 + 2 * tSx + (qlen + rExt) + rExt + 5 + wordBaseTD w gCap + 14
        else
          S0.1 + 2 * tSx + (qlen + rExt) + rExt + 5 +
            ndesTD (sLay ℓ Pt codT (adm_noTbl codT (e2eOpCod_adm MP J o ho))) w gCap + 14) := by
  dsimp only
  let I := e2eIface ℓ Pt W MP J
  let Bij := e2eWireBij ℓ Pt W MP J BJ
  let g0 : I.Tag := .inl (.inl ⟨o, ho⟩)
  let S0 := e2eOpSer MP J w o ho hnh
  let gCap := e2eOpGuardCap ℓ o
  have hS0T : NSerST S0.2 := e2eOpSer_t MP J w o ho hnh
  have hbits : ∀ x, S0.2.bits x =
      BitCodec.encode (⟨g0, x⟩ : Σ g', (I.dom g').denote) := fun x =>
    (e2eOpSer_bits MP J BJ w o ho hnh x).trans (hDomEnc x).symm
  have hSplitLen : ∀ x y,
      (BitCodec.encode (⟨⟨g0, x⟩, y⟩ : Σ q : (Σ g', (I.dom g').denote), (wireSpec I).Range q)).length =
      (BitCodec.encode (⟨g0, x⟩ : Σ g', (I.dom g').denote)).length + (ansEnc x y).length := fun x y => by
    rw [hSplit x y, List.length_append]
  have hL_of_raw : ∀ x y,
      (ansEnc x y).length ≤ e2eOpRawExt ℓ o (BitCodec.encode (Bij.toQ g0 x)).length →
      (BitCodec.encode (⟨⟨g0, x⟩, y⟩ : Σ q : (Σ g', (I.dom g').denote), (wireSpec I).Range q)).length ≤
        (BitCodec.encode (Bij.toQ g0 x)).length +
          e2eOpRawExt ℓ o (BitCodec.encode (Bij.toQ g0 x)).length := fun x y h => by
    rw [hSplitLen x y, hDomEnc x]; dsimp only [Bij, g0] at h ⊢; omega
  have hLA : ∀ x y, A g0 x y →
      (BitCodec.encode (⟨⟨g0, x⟩, y⟩ : Σ q : (Σ g', (I.dom g').denote), (wireSpec I).Range q)).length ≤
        (BitCodec.encode (Bij.toQ g0 x)).length +
          e2eOpRawExt ℓ o (BitCodec.encode (Bij.toQ g0 x)).length := fun x y hA =>
    hL_of_raw x y (le_trans ((hA_iff x y).1 hA) (e2eOpGuardCap_le_rawExt ℓ o _))
  by_cases hpow : isPow8E2EOp o = true
  · obtain rfl := (isPow8E2EOp_eq_iff o).1 hpow
    have hpowT : isPow8E2EOp (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (.inr (.inr (.inr (.inr .pow8)))) = true := rfl
    simp only [hpowT, ↓reduceIte, e2eOpRawExt, e2eOpGuardCap]
    refine queryPrimOKN_stk_HT (O := O) P (ext := 2 ^ 17) (KeepD := (· = regFp)) hw g0 S0.2 hS0T
      (zeroLenGuardBlk_length (2 ^ 17)) (wordBaseDesCode_length w)
      (L := fun x => (BitCodec.encode (Bij.toQ g0 x)).length + 2 ^ 17)
      (LAns := fun _ => 2 ^ 17) (tG := fun _ => 5) (tD := wordBaseTD w)
      rfl hbits hDomDec
      (fun p off hblk => zeroLenGuardAtHT_any P hw g0 (fun x y => (ansEnc x y).length)
        hA_iff hSplitLen le_rfl hblk)
      (fun p off hb hblk => wordBase_desFOKNT_cap17 hw (aEnc ℓ Pt) (.pbytes 32) M p off hb hblk)
      (fun x y hA => by
        have h := (hA_iff x y).1 hA
        exact ⟨ansEnc x y, ⟨(hLay x y).symm.trans (sLay_layEnc _ _ y), h⟩, h, hSplit x y⟩)
      hLA (fun x y hP => hL_of_raw x y (hP_raw x y hP))
      (fun _ _ _ => le_rfl) (wordBaseTD_mono w)
  · have hpowF : isPow8E2EOp o = false := Bool.eq_false_iff.2 hpow
    simp only [hpowF, Bool.false_eq_true, ↓reduceIte]
    let extC := if isDynAnsE2EOp o then 18 * ℓ + 2 ^ 18 else e2eOpRawExt ℓ o 0
    have hCapLe : gCap ≤ extC := by
      have h0 := e2eOpGuardCap_le_rawExt ℓ o 0
      by_cases hdyn : isDynAnsE2EOp o = true
      · simp only [extC, hdyn, ↓reduceIte]; have := e2eOpRawExt_of_dyn (MP := MP) o hdyn 0; dsimp only [gCap]; omega
      · simp only [extC, Bool.eq_false_iff.2 hdyn, Bool.false_eq_true, ↓reduceIte]; exact h0
    have hExtLe : ∀ x, extC ≤ e2eOpRawExt ℓ o (BitCodec.encode (Bij.toQ g0 x)).length := fun x => by
      by_cases hdyn : isDynAnsE2EOp o = true
      · simp only [extC, hdyn, ↓reduceIte]; rw [e2eOpRawExt_of_dyn (MP := MP) o hdyn]; omega
      · have hdynF := Bool.eq_false_iff.2 hdyn
        simp only [extC, hdynF, Bool.false_eq_true, ↓reduceIte]
        rw [e2eOpRawExt_of_not_dyn (MP := MP) o hdynF (BitCodec.encode (Bij.toQ g0 x)).length]
    refine PrimOKCHT.mono_time
      (queryPrimOKN_stk_HT (O := O) P (ext := extC) (KeepD := (· = regFp)) hw g0 S0.2 hS0T
        (zeroLenGuardBlk_length gCap) (sLayKDesCode_length ℓ (ptWidth Pt) w Pt hw _ _)
        (L := fun x => (BitCodec.encode (Bij.toQ g0 x)).length +
          e2eOpRawExt ℓ o (BitCodec.encode (Bij.toQ g0 x)).length)
        (LAns := fun _ => gCap) (tG := fun _ => 5)
        (tD := ndesTD (sLay ℓ Pt _ (adm_noTbl _ (e2eOpCod_adm MP J o ho))) w)
        rfl hbits hDomDec
        (fun p off hblk => zeroLenGuardAtHT_any P hw g0 (fun x y => (ansEnc x y).length)
          hA_iff hSplitLen hCapLe hblk)
        (fun p off hb hblk => desFOKNT_drop_fits (self_le_ndesTD _ w)
          (sLayK_desFOKNT_of_fits hw hPt (I.cod g0)
            (e2eOpCod_adm MP J o ho) (e2eOpCod_noNatTag MP J o ho) M p off hb hblk))
        (fun x y hA => ⟨ansEnc x y, (hLay x y).symm, (hA_iff x y).1 hA, hSplit x y⟩)
        hLA (fun x y hP => hL_of_raw x y (hP_raw x y hP))
        (fun _ _ _ => le_rfl) (ndesTD_mono _ w))
      (fun x => by have := hExtLe x; dsimp only [Bij, g0, gCap, S0] at this ⊢; omega)

/-- **`QueryCodeOKOnHT P` for `compKindQueryCode` under raw-buffer `compKindRawShortAns`** (in
particular satisfied by `ansBudgetSum (mprimAnsBudget ℓ) (keyIndAnsBudget S)`!). -/
theorem compKindQueryCode_okOnHT_raw {S : Setup} {ℓ w cap B : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] {O : Ops (atomicSig ℓ Pt)} {M : RAMMacros}
    {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}
    (P : ∀ q : (wireSpec (compKindIface S ℓ Pt MP w hw)).Domain,
      (wireSpec (compKindIface S ℓ Pt MP w hw)).Range q → Prop)
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptWidth Pt)
    (hw4 : 4 ≤ w)
    (hPA : ∀ g x y, e2eActiveTag g → P ⟨g, x⟩ y → compKindRawShortAns S ℓ Pt MP w hw cap g x y) :
    QueryCodeOKOnHT (O := O) P w M (aEnc ℓ Pt) (compKindAnsPred S ℓ Pt MP w hw cap) B e2eActiveTag
      (compKindQueryCode S ℓ Pt MP w hw hw4 cap) := by
  let Bij := compKindBij S ℓ Pt MP w hw
  have hDomLaw : @LawfulBitCodec (Σ g : (compKindIface S ℓ Pt MP w hw).Tag,
      ((compKindIface S ℓ Pt MP w hw).dom g).denote) (instBitCodecCompKindDom S ℓ Pt MP w hw) :=
    lawful_wireBij_domCodec Bij (lawful_kindWire_domain S ℓ Pt hLaw)
  intro g hg
  refine PrimOKCHT.mono_time ?_
    (fun x => Nat.le_add_left _ (B * (compKindIface S ℓ Pt MP w hw).qCost g))
  rcases g with (⟨o, ho⟩ | (s | ⟨⟩)) | r
  · have hnh : isNonHmacE2EOp o = true := hg
    simp only [compKindQueryCode, hnh, ↓reduceDIte]
    exact e2eOp_primOKCHT (O := O) (M := M) (MP := MP)
      (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw) (Inst1.e2eKeyIndWireBijR S ℓ Pt w hw)
      P (compKindAnsPred S ℓ Pt MP w hw cap) hw hPt o ho hnh
      (fun x y => kindWireAnsEnc S ℓ Pt (Bij.toQ (.inl (.inl ⟨o, ho⟩)) x)
        (Bij.ansFwd (.inl (.inl ⟨o, ho⟩)) x y))
      (fun _ => rfl) (fun x => by simpa using hDomLaw ⟨.inl (.inl ⟨o, ho⟩), x⟩ [])
      (fun x y => compKindBij_sigma_split S ℓ Pt MP w hw (.inl (.inl ⟨o, ho⟩)) x y)
      (fun x y => e2eOpCod_layEnc MP _ (Inst1.e2eKeyIndWireBijR S ℓ Pt w hw) o ho x y)
      (fun x y => by
        dsimp only [compKindAnsPred]; rw [shortAnsAt_kindWire_iff]
        exact ⟨fun h => h hnh, fun h _ => h⟩)
      (fun x y hP => by
        have hS := hPA (.inl (.inl ⟨o, ho⟩)) x y hg hP
        dsimp only [compKindRawShortAns] at hS
        exact (shortAnsAt_kindWire_iff S ℓ Pt _ _ _).1 (hS hnh))
  · nomatch s
  · simp only [compKindQueryCode]
    let S0 := NSerS.ofNSerI (keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [true])
    let g0 : (compKindIface S ℓ Pt MP w hw).Tag := .inl (.inr (.inr .keyInd))
    have hL_fn : ∀ x y, compKindRawShortAns S ℓ Pt MP w hw cap g0 x y →
        (BitCodec.encode (⟨⟨g0, x⟩, y⟩ : Σ q : (Σ g' : (compKindIface S ℓ Pt MP w hw).Tag,
          ((compKindIface S ℓ Pt MP w hw).dom g').denote),
          (wireSpec (compKindIface S ℓ Pt MP w hw)).Range q)).length ≤
        (BitCodec.encode (Bij.toQ g0 x)).length + cap := fun x y hA => by
      dsimp only [compKindRawShortAns, g0] at hA
      have h := (shortAnsAt_kindWire_iff S ℓ Pt _ _ _).1 hA
      rw [compKindBij_sigma_split S ℓ Pt MP w hw g0 x y, List.length_append]
      exact Nat.add_le_add_left h _
    refine queryPrimOKN_stk_HT (O := O) P (ext := cap) (KeepD := (· = regFp)) hw g0 S0
      (NSerS.ofNSerI_t (keyIndChalSer_t S w regQ_ge13 [true]))
      (zeroLenGuardBlk_length cap) (keyIndRespDesCode_length ℓ w Pt hw4)
      (L := fun x => (BitCodec.encode (Bij.toQ g0 x)).length + cap)
      (LAns := fun _ => cap) (tG := fun _ => 5) (tD := ndesTD (keyIndRespLay ℓ Pt) w)
      rfl (fun x => keyIndChalSer_bits (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [true] x)
      (fun x => by simpa using hDomLaw ⟨g0, x⟩ [])
      (fun p off hblk => zeroLenGuardAtHT_any P hw g0
        (fun x y => (kindWireAnsEnc S ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y)).length)
        (fun x y => by dsimp only [compKindAnsPred, g0]; rw [shortAnsAt_kindWire_iff])
        (fun x y => by rw [compKindBij_sigma_split S ℓ Pt MP w hw g0 x y, List.length_append])
        le_rfl hblk)
      (fun p off hb hblk => desFOKNT_drop_fits (self_le_ndesTD _ w)
        (keyIndResp_desFOKNT hw4 M p off hb hblk))
      (fun x y hA => ⟨BitCodec.encode (keyIndRdec y), rfl,
        by dsimp only [compKindAnsPred, g0] at hA; exact (shortAnsAt_kindWire_iff S ℓ Pt _ _ _).1 hA,
        compKindBij_sigma_split S ℓ Pt MP w hw g0 x y⟩)
      hL_fn (fun x y hP => hL_fn x y (hPA g0 x y hg hP))
      (fun _ _ _ => le_rfl) (ndesTD_mono _ w)
  · exact hg.elim

/-- **`QueryCodeOKOnHT P` for `compKindQueryCode`** at any `B` (in particular `B = 35`) and any
`M : RAMMacros` (in particular `RAMMacros.none`). -/
theorem compKindQueryCode_okOnHT {S : Setup} {ℓ w cap B : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] {O : Ops (atomicSig ℓ Pt)} {M : RAMMacros}
    {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}
    (P : ∀ q : (wireSpec (compKindIface S ℓ Pt MP w hw)).Domain,
      (wireSpec (compKindIface S ℓ Pt MP w hw)).Range q → Prop)
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptWidth Pt)
    (hw4 : 4 ≤ w)
    (hPA : ∀ g x y, e2eActiveTag g → P ⟨g, x⟩ y → compKindAnsPred S ℓ Pt MP w hw cap g x y) :
    QueryCodeOKOnHT (O := O) P w M (aEnc ℓ Pt) (compKindAnsPred S ℓ Pt MP w hw cap) B e2eActiveTag
      (compKindQueryCode S ℓ Pt MP w hw hw4 cap) :=
  compKindQueryCode_okOnHT_raw P hLaw hPt hw4
    (fun g x y hg hP => compKindRawShortAns_of_ansPred MP hw g x y (hPA g x y hg hP))

/-- **`QueryCodeOKOnHT P` for `prefixLiftQueryCode`** at any `B` (in particular `B = 35`) and any
`M : RAMMacros` (in particular `RAMMacros.none`).
Here `hPA` only requires `prefixLiftShortAns` (raw-buffer `ShortAnsAt` — no `rrFitsW w`
and no `e2eOpGuardCap` tightening on `P`), so it instantiates directly from
`RAMPhaseHaltsStepAt`'s `supportAnsAt`. -/
theorem prefixLiftQueryCode_okOnHT {ℓ w capM capS B : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] {O : Ops (atomicSig ℓ Pt)} {M : RAMMacros}
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    (P : ∀ q : (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Domain,
      (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Range q → Prop)
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptWidth Pt)
    (hw4 : 4 ≤ w)
    (hPA : ∀ g x y, e2eActiveTag g → P ⟨g, x⟩ y →
      prefixLiftShortAns ℓ Pt MP w hw0 capM capS g x y) :
    QueryCodeOKOnHT (O := O) P w M (aEnc ℓ Pt) (prefixLiftAnsPred ℓ Pt MP w hw0 capM capS) B
      e2eActiveTag (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS) := by
  let Bij := prefixWireBij ℓ Pt MP w hw0
  have hDomLaw : @LawfulBitCodec (Σ g : (prefixLiftIface ℓ Pt MP w hw0).Tag,
      ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote) (instBitCodecPrefixLiftDom ℓ Pt MP w hw0) :=
    lawful_wireBij_domCodec Bij (lawful_prefixWire_domain ℓ Pt hLaw)
  have hsplitLenAll : ∀ (g' : (prefixLiftIface ℓ Pt MP w hw0).Tag)
      (x' : ((prefixLiftIface ℓ Pt MP w hw0).dom g').denote)
      (y' : ((prefixLiftIface ℓ Pt MP w hw0).cod g').denote),
      (BitCodec.encode (⟨g', x'⟩ : Σ g'' : (prefixLiftIface ℓ Pt MP w hw0).Tag,
        ((prefixLiftIface ℓ Pt MP w hw0).dom g'').denote)).length ≤
      (BitCodec.encode (⟨⟨g', x'⟩, y'⟩ : Σ q : (Σ g'' : (prefixLiftIface ℓ Pt MP w hw0).Tag,
        ((prefixLiftIface ℓ Pt MP w hw0).dom g'').denote),
        (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Range q)).length := fun g' x' y' => by
    rw [prefixWireBij_sigma_split, List.length_append]; omega
  intro g hg
  refine PrimOKCHT.mono_time ?_
    (fun x => Nat.le_add_left _ (B * (prefixLiftIface ℓ Pt MP w hw0).qCost g))
  rcases g with (⟨o, ho⟩ | (s | gS)) | r
  · have hnh : isNonHmacE2EOp o = true := hg
    simp only [prefixLiftQueryCode, hnh, ↓reduceDIte]
    exact e2eOp_primOKCHT (O := O) (M := M) (MP := MP)
      (Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0) (Inst2.e2eSessionWireBijR ℓ Pt w hw0)
      P (prefixLiftAnsPred ℓ Pt MP w hw0 capM capS) hw0 hPt o ho hnh
      (fun x y => prefixWireAnsEnc ℓ Pt (Bij.toQ (.inl (.inl ⟨o, ho⟩)) x)
        (Bij.ansFwd (.inl (.inl ⟨o, ho⟩)) x y))
      (fun _ => rfl) (fun x => by simpa using hDomLaw ⟨.inl (.inl ⟨o, ho⟩), x⟩ [])
      (fun x y => prefixWireBij_sigma_split ℓ Pt MP w hw0 (.inl (.inl ⟨o, ho⟩)) x y)
      (fun x y => e2eOpCod_layEnc MP _ (Inst2.e2eSessionWireBijR ℓ Pt w hw0) o ho x y)
      (fun x y => by
        dsimp only [prefixLiftAnsPred]; rw [shortAnsAt_prefixWire_iff]
        exact ⟨fun h => h hnh, fun h _ => h⟩)
      (fun x y hP => by
        have hS := hPA (.inl (.inl ⟨o, ho⟩)) x y hg hP
        dsimp only [prefixLiftShortAns] at hS
        exact (shortAnsAt_prefixWire_iff ℓ Pt _ _ _).1 (hS hnh))
  · nomatch s
  · have hL_sess : ∀ (gS' : E2ESessionTag)
        (x : ((prefixLiftIface ℓ Pt MP w hw0).dom (.inl (.inr (.inr gS')))).denote)
        (y : ((prefixLiftIface ℓ Pt MP w hw0).cod (.inl (.inr (.inr gS')))).denote),
        prefixLiftShortAns ℓ Pt MP w hw0 capM capS (.inl (.inr (.inr gS'))) x y →
        (BitCodec.encode (⟨⟨.inl (.inr (.inr gS')), x⟩, y⟩ :
          Σ q : (Σ g' : (prefixLiftIface ℓ Pt MP w hw0).Tag,
            ((prefixLiftIface ℓ Pt MP w hw0).dom g').denote),
          (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Range q)).length ≤
        (BitCodec.encode (Bij.toQ (.inl (.inr (.inr gS'))) x)).length + capS := fun gS' x y hS => by
      have h : (prefixWireAnsEnc ℓ Pt (Bij.toQ (.inl (.inr (.inr gS'))) x)
          (Bij.ansFwd (.inl (.inr (.inr gS'))) x y)).length ≤ capS := by
        cases gS' <;> { dsimp only [prefixLiftShortAns] at hS; exact (shortAnsAt_prefixWire_iff ℓ Pt _ _ _).1 hS }
      rw [prefixWireBij_sigma_split ℓ Pt MP w hw0 (.inl (.inr (.inr gS'))) x y, List.length_append]
      exact Nat.add_le_add_left h _
    rcases gS with _ | _ | _ | _ | _
    · -- `.tr`
      simp only [prefixLiftQueryCode]
      let g0 : (prefixLiftIface ℓ Pt MP w hw0).Tag := .inl (.inr (.inr .tr))
      refine queryPrimOKN_stk_HT (O := O) P (ext := capS) (KeepD := (· = regFp)) hw0 g0
        (NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .tr))
        (NSerS.ofNSerI_t (e2eSessChalSer_t w regQ_ge13 [true] .tr))
        (zeroLenGuardBlk_length capS)
        (sLayKDesCode_length ℓ (ptWidth Pt) w Pt hw0 (.opt (ReductionDsl.B 32)) (adm_noTbl _ rfl))
        (L := fun x => (BitCodec.encode (Bij.toQ g0 x)).length + capS)
        (LAns := fun _ => capS) (tG := fun _ => 5)
        (tD := ndesTD (sLay ℓ Pt (.opt (ReductionDsl.B 32)) (adm_noTbl _ rfl)) w)
        rfl (fun x => e2eSessChalSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .tr x)
        (fun x => by simpa using hDomLaw ⟨g0, x⟩ [])
        (fun p off hblk => zeroLenGuardAtHT P g0
          (fun x y => (prefixWireAnsEnc ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y)).length)
          (fun x y => by dsimp only [prefixLiftAnsPred, g0]; rw [shortAnsAt_prefixWire_iff])
          (fun x y => by rw [prefixWireBij_sigma_split ℓ Pt MP w hw0 g0 x y, List.length_append])
          le_rfl hblk (fun x y hP => hPA g0 x y hg hP))
        (fun p off hb hblk => desFOKNT_drop_fits (self_le_ndesTD _ w)
          (sLayK_desFOKNT_of_fits hw0 hPt ((prefixLiftIface ℓ Pt MP w hw0).cod g0)
            rfl rfl M p off hb hblk))
        (fun x y hA => ⟨BitCodec.encode (α := Option Bytes) y,
          by rw [sLay_layEnc]; rcases y with _ | _ <;> rfl,
          by dsimp only [prefixLiftAnsPred, g0] at hA; exact (shortAnsAt_prefixWire_iff ℓ Pt _ _ _).1 hA,
          prefixWireBij_sigma_split ℓ Pt MP w hw0 g0 x y⟩)
        (hL_sess .tr) (fun x y hP => hL_sess .tr x y (hPA g0 x y hg hP))
        (fun _ _ _ => le_rfl) (ndesTD_mono _ w)
    · -- `.ch`
      simp only [prefixLiftQueryCode]
      let g0 : (prefixLiftIface ℓ Pt MP w hw0).Tag := .inl (.inr (.inr .ch))
      refine queryPrimOKN_stk_HT (O := O) P (ext := capS) (KeepD := (· = regFp)) hw0 g0
        (NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ch))
        (NSerS.ofNSerI_t (e2eSessChalSer_t w regQ_ge13 [true] .ch))
        (zeroLenGuardBlk_length capS)
        (sLayKDesCode_length ℓ (ptWidth Pt) w Pt hw0 (.opt (ReductionDsl.B 32)) (adm_noTbl _ rfl))
        (L := fun x => (BitCodec.encode (Bij.toQ g0 x)).length + capS)
        (LAns := fun _ => capS) (tG := fun _ => 5)
        (tD := ndesTD (sLay ℓ Pt (.opt (ReductionDsl.B 32)) (adm_noTbl _ rfl)) w)
        rfl (fun x => e2eSessChalSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ch x)
        (fun x => by simpa using hDomLaw ⟨g0, x⟩ [])
        (fun p off hblk => zeroLenGuardAtHT P g0
          (fun x y => (prefixWireAnsEnc ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y)).length)
          (fun x y => by dsimp only [prefixLiftAnsPred, g0]; rw [shortAnsAt_prefixWire_iff])
          (fun x y => by rw [prefixWireBij_sigma_split ℓ Pt MP w hw0 g0 x y, List.length_append])
          le_rfl hblk (fun x y hP => hPA g0 x y hg hP))
        (fun p off hb hblk => desFOKNT_drop_fits (self_le_ndesTD _ w)
          (sLayK_desFOKNT_of_fits hw0 hPt ((prefixLiftIface ℓ Pt MP w hw0).cod g0)
            rfl rfl M p off hb hblk))
        (fun x y hA => ⟨BitCodec.encode (α := Option Bytes) y,
          by rw [sLay_layEnc]; rcases y with _ | _ <;> rfl,
          by dsimp only [prefixLiftAnsPred, g0] at hA; exact (shortAnsAt_prefixWire_iff ℓ Pt _ _ _).1 hA,
          prefixWireBij_sigma_split ℓ Pt MP w hw0 g0 x y⟩)
        (hL_sess .ch) (fun x y hP => hL_sess .ch x y (hPA g0 x y hg hP))
        (fun _ _ _ => le_rfl) (ndesTD_mono _ w)
    · -- `.dl`
      simp only [prefixLiftQueryCode]
      let g0 : (prefixLiftIface ℓ Pt MP w hw0).Tag := .inl (.inr (.inr .dl))
      refine queryPrimOKN_stk_HT (O := O) P (ext := 2 * w + capS + 4) (KeepD := (· = regFp)) hw0 g0
        (NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .dl))
        (NSerS.ofNSerI_t (e2eSessChalSer_t w regQ_ge13 [true] .dl))
        (rrGuardBlk_length w capS)
        (sLayKDesCode_length ℓ (ptWidth Pt) w Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl))
        (L := fun x => (BitCodec.encode (Bij.toQ g0 x)).length + capS)
        (LAns := fun _ => capS) (tG := fun _ => rrGuardTime capS)
        (tD := ndesTD (sLay ℓ Pt (.opt recvResultT) (adm_noTbl _ rfl)) w)
        rfl (fun x => e2eSessChalSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .dl x)
        (fun x => by simpa using hDomLaw ⟨g0, x⟩ [])
        (fun p off hblk => rrGuardAtHT P hw4 g0
          (fun _ y => y.map (recvResultDec (ℓ := ℓ) (Pt := Pt)))
          (fun x y => by dsimp only [prefixLiftAnsPred, g0]; rw [shortAnsAt_prefixWire_iff]; rfl)
          (fun x y => prefixWireBij_sigma_split ℓ Pt MP w hw0 g0 x y)
          hsplitLenAll hblk
          (fun x y hP => by
            have hS := hPA g0 x y hg hP
            dsimp only [prefixLiftShortAns, g0] at hS
            exact (shortAnsAt_prefixWire_iff ℓ Pt _ _ _).1 hS))
        (fun p off hb hblk => optRecvResult_desFOKNT hw0 hPt M p off hb hblk)
        (fun x y hA => ⟨BitCodec.encode (y.map (recvResultDec (ℓ := ℓ) (Pt := Pt))),
          ⟨rfl, hA.2⟩,
          by dsimp only [prefixLiftAnsPred, g0] at hA; exact (shortAnsAt_prefixWire_iff ℓ Pt _ _ _).1 hA.1,
          prefixWireBij_sigma_split ℓ Pt MP w hw0 g0 x y⟩)
        (fun x y hA => hL_sess .dl x y hA.1) (fun x y hP => hL_sess .dl x y (hPA g0 x y hg hP))
        (fun _ _ _ => le_rfl) (ndesTD_mono _ w)
    · -- `.ij`
      simp only [prefixLiftQueryCode]
      let g0 : (prefixLiftIface ℓ Pt MP w hw0).Tag := .inl (.inr (.inr .ij))
      refine queryPrimOKN_stk_HT (O := O) P (ext := 2 * w + capS + 4) (KeepD := (· = regFp)) hw0 g0
        (NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ij))
        (NSerS.ofNSerI_t (e2eSessChalSer_t w regQ_ge13 [true] .ij))
        (rrGuardBlk_length w capS)
        (sLayKDesCode_length ℓ (ptWidth Pt) w Pt hw0 (.opt recvResultT) (adm_noTbl _ rfl))
        (L := fun x => (BitCodec.encode (Bij.toQ g0 x)).length + capS)
        (LAns := fun _ => capS) (tG := fun _ => rrGuardTime capS)
        (tD := ndesTD (sLay ℓ Pt (.opt recvResultT) (adm_noTbl _ rfl)) w)
        rfl (fun x => e2eSessChalSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ij x)
        (fun x => by simpa using hDomLaw ⟨g0, x⟩ [])
        (fun p off hblk => rrGuardAtHT P hw4 g0
          (fun _ y => y.map (recvResultDec (ℓ := ℓ) (Pt := Pt)))
          (fun x y => by dsimp only [prefixLiftAnsPred, g0]; rw [shortAnsAt_prefixWire_iff]; rfl)
          (fun x y => prefixWireBij_sigma_split ℓ Pt MP w hw0 g0 x y)
          hsplitLenAll hblk
          (fun x y hP => by
            have hS := hPA g0 x y hg hP
            dsimp only [prefixLiftShortAns, g0] at hS
            exact (shortAnsAt_prefixWire_iff ℓ Pt _ _ _).1 hS))
        (fun p off hb hblk => optRecvResult_desFOKNT hw0 hPt M p off hb hblk)
        (fun x y hA => ⟨BitCodec.encode (y.map (recvResultDec (ℓ := ℓ) (Pt := Pt))),
          ⟨rfl, hA.2⟩,
          by dsimp only [prefixLiftAnsPred, g0] at hA; exact (shortAnsAt_prefixWire_iff ℓ Pt _ _ _).1 hA.1,
          prefixWireBij_sigma_split ℓ Pt MP w hw0 g0 x y⟩)
        (fun x y hA => hL_sess .ij x y hA.1) (fun x y hP => hL_sess .ij x y (hPA g0 x y hg hP))
        (fun _ _ _ => le_rfl) (ndesTD_mono _ w)
    · -- `.cr`
      simp only [prefixLiftQueryCode]
      let g0 : (prefixLiftIface ℓ Pt MP w hw0).Tag := .inl (.inr (.inr .cr))
      refine queryPrimOKN_stk_HT (O := O) P (ext := capS) (KeepD := (· = regFp)) hw0 g0
        (NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr))
        (NSerS.ofNSerI_t (e2eSessChalSer_t w regQ_ge13 [true] .cr))
        (zeroLenGuardBlk_length capS) (optBaseTailDesCode_length w)
        (L := fun x => (BitCodec.encode (Bij.toQ g0 x)).length + capS)
        (LAns := fun _ => capS) (tG := fun _ => 5) (tD := optBaseTailTD w)
        rfl (fun x => e2eSessChalSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr x)
        (fun x => by simpa using hDomLaw ⟨g0, x⟩ [])
        (fun p off hblk => zeroLenGuardAtHT P g0
          (fun x y => (prefixWireAnsEnc ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y)).length)
          (fun x y => by dsimp only [prefixLiftAnsPred, g0]; rw [shortAnsAt_prefixWire_iff])
          (fun x y => by rw [prefixWireBij_sigma_split ℓ Pt MP w hw0 g0 x y, List.length_append])
          le_rfl hblk (fun x y hP => hPA g0 x y hg hP))
        (fun p off hb hblk => optBaseTail_desFOKNT hw0 (aEnc ℓ Pt) .ghostSt M p off hb hblk)
        (fun x y hA => ⟨match y with | none => [false] | some a => true :: BitCodec.encode a,
          by rcases y with _ | _ <;> rfl,
          by dsimp only [prefixLiftAnsPred, g0] at hA; rcases y with _ | _ <;> exact (shortAnsAt_prefixWire_iff ℓ Pt _ _ _).1 hA,
          by rw [prefixWireBij_sigma_split ℓ Pt MP w hw0 g0 x y]; rcases y with _ | _ <;> rfl⟩)
        (hL_sess .cr) (fun x y hP => hL_sess .cr x y (hPA g0 x y hg hP))
        (fun _ _ _ => le_rfl) (optBaseTailTD_mono w)
  · exact hg.elim

/-- **`QueryCodeOKOn e2eActiveTag`** at any `B` (in particular `B = 35`) and any `M : RAMMacros`
(in particular `RAMMacros.none`) for `compKindQueryCode`. -/
theorem compKindQueryCode_okOn {S : Setup} {ℓ w cap B : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] {O : Ops (atomicSig ℓ Pt)} {M : RAMMacros}
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptWidth Pt)
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (hw4 : 4 ≤ w) :
    QueryCodeOKOn (O := O) w M (aEnc ℓ Pt) (compKindAnsPred S ℓ Pt MP w hw cap) B e2eActiveTag
      (compKindQueryCode S ℓ Pt MP w hw hw4 cap) :=
  fun g hg =>
    (compKindQueryCode_okOnHT_raw (O := O) (M := M) (MP := MP) (hw := hw)
      (fun _ _ => False) hLaw hPt hw4 (fun _ _ _ _ h => h.elim) g hg).toPrimOKC

/-- **`QueryCodeOKOn e2eActiveTag`** at any `B` (in particular `B = 35`) and any `M : RAMMacros`
(in particular `RAMMacros.none`) for `prefixLiftQueryCode` (no `Fits w capM` or `Fits w capS`
needed). -/
theorem prefixLiftQueryCode_okOn {ℓ w capM capS B : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] {O : Ops (atomicSig ℓ Pt)} {M : RAMMacros}
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptWidth Pt)
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w) :
    QueryCodeOKOn (O := O) w M (aEnc ℓ Pt) (prefixLiftAnsPred ℓ Pt MP w hw0 capM capS) B
      e2eActiveTag (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS) :=
  fun g hg =>
    (prefixLiftQueryCode_okOnHT (O := O) (M := M) (MP := MP) (hw0 := hw0)
      (fun _ _ => False) hLaw hPt hw4 (fun _ _ _ _ h => h.elim) g hg).toPrimOKC

open Classical in
/-- Public export of `rrCheckBody_det` for halt-aware `BlockHaltNil` guards (`HaltedPrefixPhaseHalt`). -/
theorem rrCheckBody_det_export {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {Msg : Type} [BitCodec Msg] {w cap o : ℕ} (hw4 : 4 ≤ w)
    (M : RAMMacros) (p : RAMProgram numRegs)
    (eQ : List Bool) (rr : Option (CryptoGames.SM.RecvResult Msg))
    (hbsCap : (BitCodec.encode rr).length ≤ cap)
    (hbChk : BlockAt p (o + 6) (rrCheckBody w (o + 6))) :
    let bs := BitCodec.encode rr
    let eP := eQ ++ bs
    ∃ gChk, DetB (spec := spec) w M p (o + 6) 145
      (fun c => AnsBits w regC regT c eP ∧ c.data.regs regQ = eQ.length ∧
        Fits w (c.data.regs regC + c.data.regs regQ + (2 * w + cap + 4)))
      gChk
      (fun c c' =>
        c'.data.regs rN = (if decide (rrFitsW w rr) then 1 else 0) ∧
        c'.data.regs rZ = 0 ∧
        c'.data.mem = c.data.mem ∧
        c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
        c'.data.regs regQ = c.data.regs regQ)
      (32 * bs.length + 180) :=
  rrCheckBody_det hw4 M p eQ rr hbsCap hbChk

/-- Length export of `rrCheckBody` (`145` instructions) for `HaltedPrefixPhaseHalt`. -/
theorem rrCheckBody_len_export (w o : ℕ) : (rrCheckBody w o).length = 145 :=
  rrCheckBody_length w o

/-- Instruction-level unpack of `BlockAt p off (rrExit off)` (`3` instructions). -/
theorem rrExit_instrs {p : RAMProgram numRegs} {off : ℕ} (hbEx : BlockAt p off (rrExit off)) :
    p[off]? = some (.branch (.eq rN rZ) (off + 2)) ∧
    p[off + 1]? = some (.jump (off + 3)) ∧
    p[off + 2]? = some (.halt rZ rZ) :=
  ⟨by simpa [rrExit] using hbEx 0 (by simp [rrExit]),
   by simpa [rrExit] using hbEx 1 (by simp [rrExit]),
   by simpa [rrExit] using hbEx 2 (by simp [rrExit])⟩

end QueryTouched

end Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
