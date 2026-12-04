/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.MacroWord  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.SerI  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.DesCost  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore

/-!
# Touched-address sidecar for Native bit-stream codecs (`Compile/Touched/Native`)

Untrusted, strictly additive sidecar proving `BlockTouched` / `DetBT` bounds for the entire
`Sig`-generic `WordRAM/Native/*` bit-stream serializer and deserializer stack:

* §1 **Bit-level primitives (`Native/Code`, `Native/BitsWrAux`)**:
  `rdBit_instrsTouchedBelow_rC`, `rdBit_instrsTouchedBelow_rN`, `putBit_blockTouched`, and
  `putBit_detBT` (touching strictly `< rb + (if e then 1 else 0) + wordsFor w (rk + 1)`).
* §2 **Writer leaves & static bit sequences (`Native/BitsWr`, `Native/Computational.Proofs.WordRAM.Native.SerI.wrConstSeq`)**:
  `wrBit_detBT`, `wrConst_detBT`, `wrConst_blockTouched`, `wrConstSeq_detBT`,
  `wrFix_blockTouched`, `wrNat_blockTouched`, and `wrBlob_blockTouched` (all touching strictly
  `< c.data.regs rC + wordsFor w (acc.length + new.length)`).
* §3 **Path-based native serializers (`NSerIT`, `nwSer_serFOKT_of`, `nwSer_serFOKT`)**:
  `nserPrefixed_t`, `nserUnit_t`, `nserBool_t`, `nserNat_t`, `nserBase_t`, `nserProd_t`,
  `nserOpt_t`, `nserSum_t`, and the `MacroWord.SerFOKT` wrapper `nwSer_serFOKT_of`.
* §4 **Reader leaves (`Native/BitsRdAux`, `Native/BitsRdBase`)**:
  `rdFix_blockTouched`, `rdNat_blockTouched` (touching `< rC + (rSB + bs.length) / w + 1`), and
  `rdBase_blockTouched` (touching `< regHp + (1 + wordsFor w bs.length)`).
* §5 **Native deserializers & `DesFOKNT` (`Native/DesI`, `DesComb`, `DesList`, `DesTag`, `Des`,
  `DesFOKN`, `DesCost`)**:
  `NDesIT`, `NTagIT` (all touching strictly `< c.data.regs regHp + alloc v`), mutual `ndes_t` /
  `ntag_t` covering `Computational.Proofs.WordRAM.Native.Des.ndes`, and `nw_desFOKNT` / `ndes_desFOKNT` / `ndes_desFOKNT'`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.Native

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond
  Fits wordsFor packBits writeWords natToBits bitsToNat)
open _root_.ReductionDsl (Sig Ty)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_data condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp BlobAt Repr ValFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (regC)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll safeAll_append
  execs_append execs_cons execs_nil execs_pc)
open Computational.Proofs.WordRAM.Compile.Codec (SerFPre)
open Computational.Proofs.WordRAM.Compile.QueryG (writeWords_below)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFPreN DesFOKN)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_of det_seq det_straight det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB rD
  fits_mono set_regs set_mem navFrom NavIn navFrom_append navIn_append navCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC iteC_parts DetB.len_eq)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (desRestoreR desRestoreR_facts
  desRestoreR_safe desProdP1 desProdP1_facts desProdP1_safe desProdP2 desProdP2_facts
  desProdP2_safe desOptArmP desOptArmP_facts desSumArmP desSumArmP_facts)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Native.Layout (Lay TagLay Frame fixBits fixBits_length encList
  layEnc layEncList tagPay LayOK LayOKList TagOK)
open Computational.Proofs.WordRAM.Native.Code (BitsAt loopC rdBit maxCode rdNatBody rdNat rdFix
  putBit putD cpBit cpN cpFrame cpFrameLen baseFin rdBase wrConst wrNat wrFix blobLen wrBlob
  putBit_length wrConst_length wrNat_length wrFix_length wrBlob_length rdFix_length rdNat_length
  rdNatBody_length cpBit_length cpN_length cpFrame_length rdBase_length loopC_length)
open Computational.Proofs.WordRAM.Native.LeafSpec (RdPre RdPost rdNatT BasePre BasePost WrPre
  WrPost)
open Computational.Proofs.WordRAM.Native.BitsWrAux (PBRegs PBPre PBPost preL tailL putBit_eq
  preL_length preL_regs preL_mem preL_safe tailL_safe bit_fits new_word new_word0 tail_word_lt
  putBit_det wordsFor_succ)
open Computational.Proofs.WordRAM.Native.BitsWr (lenR_ne loopC_parts fits_of_le_w WrInv wrInv_init
  wrBit_det wrConst_det wrConstOK wrLow_det fixBody FixInv fixBody_det wrFixOK encodeNat_length
  wrTB_det natBody NatInv natBody_det wrNatOK wordsFor_lt rdBitN_data BlobInv blob_rd blob_len
  blobBody blobBody_det wrBlobOK)
open Computational.Proofs.WordRAM.Native.BitsRdAux (rdBit_data rdBit_safe natIn_det natIte_det
  encR encR_length encR_even encR_odd encR_end bitsAt_get loopT_const pre_data rdFix_det rdNat_det)
open Computational.Proofs.WordRAM.Native.BitsRdBase (wordsFor_mono fin_fit encList_split
  encList_length tailEnc tailEnc_length drop_cons_step drop_append_step Env CpSt cp_regs cp_congr
  midL rd_mid pb_pre step_det cpN_det cpFrame_det baseFin_data rdBase_det)
open Computational.Proofs.WordRAM.Native.BitsRd (rdNatOK rdFixOK rdBaseOK)
open Computational.Proofs.WordRAM.Native.SerI (wrConstSeq wrConstSeq_length wrConstSeq_ok
  wrPre_mono wrPre_goto wrPre_after_post NSerPre nserPre_after_post nserPre_after_nav NSerI
  nserPrefixed nserUnit nserBool nserNat nserBase nserProd nserOpt nserSum nwSerPre nwSerPost
  nwSerPre_length nwSerCode nwSerPre_safe nwSerPre_facts nwSerPost_safe SerKeepN nwSer_serFOK_of
  nwSer_serFOK)
open Computational.Proofs.WordRAM.Native.DesI (NScratch nscr_ne NDesPre NDesPost NDesI RdAll
  bitsAt_frame rdPre_of rdPre_prefix LeafQ fixBits_one_bool ndesUnit ndesBool ndesNat ndesFix
  ndesBase)
open Computational.Proofs.WordRAM.Native.DesComb (ndesProd tag_read ndesOptCode ndesOptAlloc
  ndesOptTime ndesOpt ndesSumCode ndesSumAlloc ndesSumTime ndesSum)
open Computational.Proofs.WordRAM.Native.DesList (nlPre nlB1 nlB2 nlPre_facts nlPre_safe
  nlB1_facts nlB1_safe nlB2_facts nlB2_safe encPre layEncList_split layEncList_head nhp nlAlloc
  nprev nhp_zero nhp_length nhp_succ nhp_ge nhp_ge_idx nhp_le nprev_bounds tBL loopT_tBL
  layOKList_get flag_read nlInvJ nlInv nlInv_step nlInv_body ndesListCode ndesListTime ndesList)
open Computational.Proofs.WordRAM.Native.DesTag (TagLay.depth idx_le_depth tagPay_one tagPay_inl
  tagPay_inr tagOK_one tagOK_inl tagOK_inr idx_inl idx_inr layEnc_tag layOK_tag NTagI ntagOne
  ntagP ntagP_facts ntagConsCode ntagConsAlloc ntagConsTime ntagCons ndesTagCode ndesTag)
open Computational.Proofs.WordRAM.Native.Des (rdAll LayW TagW ndes ntag)
open Computational.Proofs.WordRAM.Native.DesFOKN (div_split div_le_wordsFor nwP nwP_length NwRegs
  nwP_facts nwP_safe nwCode nw_desFOKN ndes_desFOKN)
open Computational.Proofs.WordRAM.Native.DesCost (wordsFor_le_self ndesTD ndes_cost ndes_desFOKN')
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow isSimple isSimpleAll
  InstrTouchedBelow InstrsTouchedBelow instrsTouchedBelow_append BlockTouched BlockExitsTouched
  simple_blockTouched simple_blockExitsTouched blockTouched_seq blockExitsTouched_seq_of_left)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (DetBT detBT_vac detBT_straight
  detBT_seq detBT_ite_true detBT_ite_false detBT_point detBT_loop detBT_loopK
  navCode_instrsTouchedBelow SerFOKT)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore (BlockPostTouched
  simple_blockPostTouched noMem_blockTouched noMemSimpleAll_instrsTouchedBelow
  isSimpleAll_of_noMemSimpleAll)

private theorem bt_point {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs} {o len : Nat}
    {Pre : RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (h : ∀ c0, c0.pc = o → Pre c0 →
      BlockPostTouched (spec := spec) w M p o len (fun c => c = c0) (fun _ _ => True)
        (fun _ => B c0)) :
    BlockTouched (spec := spec) w M p o len Pre B :=
  fun T c c' ⟨hpc, hc⟩ hc' => (h c hpc hc T c c' hpc rfl hc').2.2

private theorem bpt_noMem {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs} {o : Nat} (is : List (RAMInstr numRegs))
    {Pre : RAMCfg numRegs → Prop} {Post : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o is) (hnm : AutoTouchedMacroCore.isNoMemSimpleAll is = true)
    (hp : ∀ c, c.pc = o → Pre c → Post c (execs is c)) :
    BlockPostTouched (spec := spec) w M p o is.length Pre Post B :=
  simple_blockPostTouched is hb (isSimpleAll_of_noMemSimpleAll hnm)
    (fun c hpc hc _ => ⟨hp c hpc hc, noMemSimpleAll_instrsTouchedBelow (B c) hnm c⟩)

private theorem bpt_of_detBT {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs} {o len t : Nat}
    {Pre : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (h : DetBT (spec := spec) w M p o len Pre g Q t B) :
    BlockPostTouched (spec := spec) w M p o len Pre (fun c c' => c' = g c ∧ Q c c') B :=
  BlockPostTouched.of_blockSpec h.toDetB h.toBlockTouched

private theorem bpt_exists_and {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs} {α : Type} {o len : Nat}
    {P : α → RAMCfg numRegs → Prop} {C : RAMCfg numRegs → Prop}
    {Post : RAMCfg numRegs → RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (h : ∀ a, BlockPostTouched (spec := spec) w M p o len (fun c => P a c ∧ C c) Post B) :
    BlockPostTouched (spec := spec) w M p o len (fun c => (∃ a, P a c) ∧ C c) Post B :=
  fun T c c' hpc ⟨⟨a, ha⟩, hc⟩ hc' => h a T c c' hpc ⟨ha, hc⟩ hc'

/-! ## 1. Bit-level primitives (`rdBit`, `putBit`) -/

section BitPrims

theorem rdBit_instrsTouchedBelow_rC {w B : Nat} {c : RAMCfg numRegs}
    (hw : c.data.regs rWR = w) (hlt : c.data.regs rC + c.data.regs rSB / w < B) :
    InstrsTouchedBelow B (rdBit rC rSB) c := by
  simp +decide [rdBit, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, hw]
  omega

theorem rdBit_instrsTouchedBelow_rN {w B : Nat} {c : RAMCfg numRegs}
    (hw : c.data.regs rWR = w) (hlt : c.data.regs rN + c.data.regs rSB / w < B) :
    InstrsTouchedBelow B (rdBit rN rSB) c := by
  simp +decide [rdBit, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, hw]
  omega

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

/-- **`putBit rb rk e` touches strictly `< c.data.regs rb + (if e then 1 else 0) + wordsFor w (c.data.regs rk + 1)`.** -/
theorem putBit_blockTouched (rb rk : Fin numRegs) (e : Bool) (hr : PBRegs rb rk) (o : Nat)
    (hb : BlockAt p o (putBit rb rk e o)) :
    BlockTouched (spec := spec) w M p o (putBit rb rk e o).length
      (fun c => ∃ acc b, PBPre w rb rk e acc b c)
      (fun c => c.data.regs rb + (if e then 1 else 0) + wordsFor w (c.data.regs rk + 1)) := by
  have hb' : BlockAt p o (preL rb rk e ++ (iteC (.eq rX rZ) (o + (preL rb rk e).length)
      (fun _ => []) (fun _ => [.store rD rZ]) ++ tailL rk)) := by
    rw [← putBit_eq]; exact hb
  obtain ⟨hbr, hj, _, hTb⟩ := iteC_parts hb'.right.left
  have hilen : (iteC (.eq rX rZ) (o + (preL rb rk e).length) (fun _ => [])
      (fun _ => [.store rD rZ])).length = 0 + 2 + 1 := by simp [iteC]
  have htail := hb'.right.right; rw [hilen, Nat.add_assoc] at htail
  have hlen : (preL rb rk e).length + (0 + 2 + 1) + (tailL rk).length = (putBit rb rk e o).length := by
    rw [putBit_eq]; simp only [List.length_append, hilen]; omega
  refine bt_point (fun c0 _ ⟨acc, b, h⟩ => ?_)
  set B₀ := c0.data.regs rb + (if e then 1 else 0) + wordsFor w (c0.data.regs rk + 1)
  set d₀ := c0.data.regs rb + (if e then 1 else 0) + acc.length / w
  have hDlt : d₀ < B₀ := by simp only [d₀, B₀, h.len, wordsFor_succ h.wpos]; omega
  have hA := bpt_noMem (spec := spec) (w := w) (M := M) (p := p) (preL rb rk e) hb'.left
    (by cases e <;> rfl)
    (Pre := fun c => c = c0) (Post := fun _ c' => c'.data.regs rD = d₀) (B := fun _ => B₀)
    (fun c _ ec => by subst c; simp +decide [preL_regs rb rk e hr c0 h.one, h.len, h.wr, d₀])
  have hT := simple_blockPostTouched (spec := spec) (w := w) (M := M) (p := p) [.store rD rZ] hTb
    rfl (Pre := fun c => c.data.regs rD = d₀) (Post := fun _ c' => c'.data.regs rD = d₀)
    (B := fun _ => B₀) (fun _ _ hD _ => ⟨by simp [exec, hD], by simp [InstrsTouchedBelow, InstrTouchedBelow, hD, hDlt]⟩)
  have hI := BlockPostTouched.ite (.eq rX rZ) hbr hj hT
    (BlockPostTouched.nil _ (fun c => c.data.regs rD = d₀) (fun _ => B₀))
    (Pre := fun c => c.data.regs rD = d₀) (Post := fun _ c' => c'.data.regs rD = d₀) (B := fun _ => B₀)
    (fun _ _ hD _ => ⟨hD, le_rfl, fun _ h' => h'⟩)
    (fun _ _ hD _ => ⟨hD, le_rfl, fun _ h' => h'.2⟩)
  have hC := simple_blockPostTouched (spec := spec) (w := w) (M := M) (p := p) (tailL rk) htail
    rfl (Pre := fun c => c.data.regs rD = d₀) (Post := fun _ _ => True) (B := fun _ => B₀)
    (fun _ _ hD _ => ⟨trivial, by
      simp +decide [tailL, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, hD, hDlt]⟩)
  exact ((hA.seqC hI (fun _ _ _ _ hD => hD) (fun _ _ _ _ _ _ hD => hD)).seqC hC
    (fun _ _ _ _ hD => hD) (fun _ _ _ _ _ _ _ => trivial)).len_eq hlen

theorem putBit_detBT (rb rk : Fin numRegs) (e : Bool) (hr : PBRegs rb rk) (o : Nat)
    (hb : BlockAt p o (putBit rb rk e o)) :
    ∃ g, DetBT (spec := spec) w M p o (putBit rb rk e o).length
      (fun c => ∃ acc b, PBPre w rb rk e acc b c) g
      (fun c c' => ∀ acc b, PBPre w rb rk e acc b c → PBPost w rb rk e acc b c c')
      ((if e then 1 else 0) + 11)
      (fun c => c.data.regs rb + (if e then 1 else 0) + wordsFor w (c.data.regs rk + 1)) := by
  obtain ⟨g, hg⟩ := putBit_det (spec := spec) (w := w) (M := M) (p := p) rb rk e hr o hb
  exact ⟨g, DetBT.of_detB_blockTouched hg (putBit_blockTouched rb rk e hr o hb)⟩

end BitPrims

/-! ## 2. Writer leaves & `wrConstSeq` -/

section Writers

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

theorem wrBit_detBT (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (o : Nat)
    (hb : BlockAt p o (putBit rC lenR false o)) :
    ∃ g, DetBT (spec := spec) w M p o (putBit rC lenR false o).length
      (fun c => ∃ m0 r0 acc new k, ∃ b : Bool, WrInv w lenR m0 r0 acc new (k + 1) c ∧
        c.data.regs rT = if b then 1 else 0) g
      (fun c c' => ∀ m0 r0 acc new k b, WrInv w lenR m0 r0 acc new (k + 1) c →
        c.data.regs rT = (if b then 1 else 0) → WrInv w lenR m0 r0 acc (new ++ [b]) k c' ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i) 11
      (fun c => c.data.regs rC + wordsFor w (c.data.regs lenR + 1)) := by
  obtain ⟨g, hg⟩ := wrBit_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 o hb
  have hr : PBRegs rC lenR := ⟨by decide, by decide, by decide, lenR_ne h13 (by decide),
    lenR_ne h13 (by decide), lenR_ne h13 (by decide)⟩
  have hT := (putBit_blockTouched (spec := spec) (w := w) (M := M) (p := p) rC lenR false hr o hb).mono
    (Pre' := fun c => ∃ m0 r0 acc new k, ∃ b : Bool, WrInv w lenR m0 r0 acc new (k + 1) c ∧
      c.data.regs rT = if b then 1 else 0)
    (B' := fun c => c.data.regs rC + wordsFor w (c.data.regs lenR + 1))
    (fun c _ ⟨_, _, acc, new, _, b, h, hT⟩ =>
      ⟨acc ++ new, b, h.pre.wpos, h.pre.one, h.pre.zero, h.pre.wr, hT, h.pre.words, h.pre.len,
        fits_mono h.pre.fit (by simp)⟩)
    (fun c _ _ => by simp)
  exact ⟨g, DetBT.of_detB_blockTouched hg hT⟩

theorem wrConst_detBT (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (b : Bool) (o : Nat)
    (hb : BlockAt p o (wrConst lenR b o)) :
    ∃ g, DetBT (spec := spec) w M p o (wrConst lenR b o).length
      (fun c => ∃ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1) c) g
      (fun c c' => ∀ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1) c →
        WrInv w lenR m0 r0 acc (new ++ [b]) k c' ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i) 12
      (fun c => c.data.regs rC + wordsFor w (c.data.regs lenR + 1)) := by
  obtain ⟨g0, hg0⟩ := wrConst_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 b o hb
  have hb' : BlockAt p o ([RAMInstr.copy rT (if b then rONE else rZ)] ++
      putBit rC lenR false (o + 1)) := hb
  have hA := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.copy rT (if b then rONE else rZ)] o
    (Pre := fun c => ∃ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1) c)
    (B := fun c => c.data.regs rC + wordsFor w (c.data.regs lenR + 1)) hb'.left
    (fun _ _ => by simp [SafeAll, Safe])
    (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 1)
  obtain ⟨_, hB⟩ := wrBit_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 (o + 1)
    hb'.right
  have hneL : lenR ≠ rT := lenR_ne h13 (by decide)
  have hAB := detBT_seq hA hB
    (fun c _ ⟨m0, r0, acc, new, k, h⟩ _ =>
      ⟨m0, r0, acc, new, k, b, h.set h13 rT (Or.inr (Or.inl rfl)) _ rfl,
        by cases b <;> simp [exec, h.pre.one, h.pre.zero]⟩)
    (fun _ _ _ => le_rfl)
    (fun c _ _ _ => by simp [exec, hneL])
  exact ⟨g0, DetBT.of_detB_blockTouched hg0 (DetBT.len_eq hAB rfl).toBlockTouched⟩

theorem wrConst_blockTouched (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (b : Bool)
    (acc : List Bool) (o : Nat) (hb : BlockAt p o (wrConst lenR b o)) :
    BlockTouched (spec := spec) w M p o (wrConst lenR b o).length (WrPre w lenR acc 1)
      (fun c => c.data.regs rC + wordsFor w (acc.length + 1)) := by
  obtain ⟨_, hg⟩ := wrConst_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 b o hb
  exact hg.toBlockTouched.mono
    (fun c _ hc => ⟨_, _, acc, [], 0, wrInv_init hc⟩)
    (fun c _ hc => by rw [hc.len])

theorem wrConstSeq_detBT (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) :
    ∀ (bs acc : List Bool) (o : Nat), BlockAt p o (wrConstSeq lenR bs o) →
      ∃ g, DetBT (spec := spec) w M p o (12 * bs.length) (WrPre w lenR acc bs.length) g
        (WrPost w lenR acc bs) (16 * bs.length)
        (fun c => c.data.regs rC + wordsFor w (acc.length + bs.length))
  | [], acc, o, hc => by
      obtain ⟨g0, hg0⟩ := wrConstSeq_ok (spec := spec) (w := w) (M := M) (p := p) lenR h13 [] acc
        o hc
      have hT := simple_blockTouched (spec := spec) (w := w) (M := M) (p := p) []
        (Pre := WrPre w lenR acc 0) (B := fun c => c.data.regs rC + wordsFor w (acc.length + 0))
        hc rfl (fun _ _ _ => trivial)
      exact ⟨g0, DetBT.of_detB_blockTouched hg0 hT⟩
  | b :: bs, acc, o, hc => by
      obtain ⟨g0, hg0⟩ := wrConstSeq_ok (spec := spec) (w := w) (M := M) (p := p) lenR h13
        (b :: bs) acc o hc
      obtain ⟨hb1, hb2⟩ := blockAt_app hc (wrConst_length lenR b o)
      obtain ⟨g1, h10⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) lenR b acc o h13 hb1
      have h1 := DetBT.len_eq (DetBT.of_detB_blockTouched h10
        (wrConst_blockTouched lenR h13 b acc o hb1)) (wrConst_length lenR b o)
      have h1' := h1.mono (Pre' := WrPre w lenR acc (b :: bs).length)
        (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (b :: bs).length))
        (fun _ hc' => wrPre_mono hc' (by simp))
        (fun _ _ _ hq => hq)
        (fun c _ _ => Nat.add_le_add_left (wordsFor_mono (by simp)) _)
        le_rfl
      obtain ⟨g2, h2⟩ := wrConstSeq_detBT lenR h13 bs (acc ++ [b]) (o + 12) hb2
      have h12 := detBT_seq h1' h2
        (fun _ _ hc' hq1 => by
          have hlen : (b :: bs).length = [b].length + bs.length := by simp; omega
          exact wrPre_after_post h13 (hlen ▸ hc') hq1)
        (fun _ _ _ => le_rfl)
        (fun c _ _ hq1 => by
          have hrC := hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (lenR_ne h13 (by decide)).symm
          rw [hrC]
          exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)
      exact ⟨g0, DetBT.of_detB_blockTouched hg0
        (DetBT.len_eq h12 (by simp only [List.length_cons]; omega)).toBlockTouched⟩

theorem wrLow_detBT (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (q : Nat)
    (hb : BlockAt p q (RAMInstr.bin .and rT rN rONE :: putBit rC lenR false (q + 1))) :
    ∃ g, DetBT (spec := spec) w M p q
      (RAMInstr.bin .and rT rN rONE :: putBit rC lenR false (q + 1)).length
      (fun c => ∃ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1) c) g
      (fun c c' => ∀ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1) c →
        WrInv w lenR m0 r0 acc (new ++ [decide (c.data.regs rN % 2 = 1)]) k c' ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i) 12
      (fun c => c.data.regs rC + wordsFor w (c.data.regs lenR + 1)) := by
  obtain ⟨g0, hg0⟩ := wrLow_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 q hb
  have hb' : BlockAt p q ([RAMInstr.bin .and rT rN rONE] ++ putBit rC lenR false (q + 1)) := hb
  have hA := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.bin .and rT rN rONE] q
    (Pre := fun c => ∃ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1) c)
    (B := fun c => c.data.regs rC + wordsFor w (c.data.regs lenR + 1)) hb'.left
    (fun c ⟨_, _, _, _, _, h⟩ => by
      simp only [SafeAll, Safe, RAMBinOp.eval, h.pre.one, and_true]
      exact fits_mono (Computational.Proofs.WordRAM.Native.BitsWr.fits_one h.pre.wpos) Nat.and_le_right)
    (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 1)
  obtain ⟨_, hB⟩ := wrBit_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 (q + 1)
    hb'.right
  have hneL : lenR ≠ rT := lenR_ne h13 (by decide)
  have hAB := detBT_seq hA hB
    (fun c _ ⟨m0, r0, acc, new, k, h⟩ _ =>
      ⟨m0, r0, acc, new, k, decide (c.data.regs rN % 2 = 1),
        h.set h13 rT (Or.inr (Or.inl rfl)) _ rfl, by
        simp only [execs_cons, execs_nil, exec, RAMBinOp.eval]
        rw [set_regs, Function.update_self, h.pre.one, Computational.Proofs.WordRAM.Native.BitsWr.and_one_bit]⟩)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ _ => by simp [exec, hneL])
  exact ⟨g0, DetBT.of_detB_blockTouched hg0 (DetBT.len_eq hAB rfl).toBlockTouched⟩

theorem wrFix_blockTouched (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (k n : Nat)
    (acc : List Bool) (o : Nat) (hkw : k ≤ w) (hn : n < 2 ^ k)
    (hb : BlockAt p o (wrFix lenR k o)) :
    BlockTouched (spec := spec) w M p o (wrFix lenR k o).length
      (fun c => WrPre w lenR acc k c ∧ c.data.regs rN = n)
      (fun c => c.data.regs rC + wordsFor w (acc.length + k)) := by
  have hb' : BlockAt p o ([RAMInstr.const rI k] ++ loopC (.eq rI rZ) (o + 1) (fixBody lenR)) := hb
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hb'.right
  refine bt_point (fun c0 _ ⟨hpre, hN⟩ => ?_)
  set B₀ := c0.data.regs rC + wordsFor w (acc.length + k) with hB₀
  obtain ⟨_, hLow⟩ := wrLow_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13
    (o + 1 + 1) hbody.left
  let Inv : RAMCfg numRegs → Prop := fun c => ∃ j, FixInv w lenR c0.data.mem c0.data.regs acc k n j c
  have hBody : BlockPostTouched (spec := spec) w M p (o + 1 + 1) (fixBody lenR (o + 1 + 1)).length
      (fun c => Inv c ∧ condHolds c (.eq rI rZ) = false) (fun _ c' => Inv c') (fun _ => B₀) := by
    refine bpt_exists_and (fun j => ?_)
    cases j with
    | zero =>
      exact BlockPostTouched.vacuous (fun _ _ ⟨⟨_, _, _, hI, _, _, hW⟩, hc⟩ => by
        simp [condHolds, hI, hW.pre.zero] at hc)
    | succ j =>
      obtain ⟨_, hB0⟩ := fixBody_det (spec := spec) (w := w) (M := M) (p := p) lenR h13
        c0.data.mem c0.data.regs acc k n (o + 1 + 1) hbody
      have h1 := (bpt_of_detBT hLow).mono
        (Pre' := FixInv w lenR c0.data.mem c0.data.regs acc k n (j + 1)) (Post' := fun _ _ => True)
        (B' := fun _ => B₀)
        (fun _ _ ⟨pre, _, _, _, _, _, hW⟩ => ⟨_, _, acc, pre, j, hW⟩) (fun _ _ _ _ _ _ => trivial)
        (fun c _ ⟨pre, hf, _, _, hjk, _, hW⟩ => by
          have hrC := hW.frame rC (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (lenR_ne h13 (by decide)).symm
          have hpre_len : pre.length + (j + 1) = k := by
            have := congrArg List.length hf; simpa [fixBits_length] using this.symm
          rw [hrC, hW.pre.len, List.length_append]
          exact Nat.add_le_add_left (wordsFor_mono (by omega)) _)
      have h2 := bpt_noMem (spec := spec) (w := w) (M := M) (p := p)
        [RAMInstr.bin .shiftRight rN rN rONE, .bin .sub rI rI rONE] hbody.right (by decide)
        (Pre := fun _ => True) (Post := fun _ _ => True) (B := fun _ => B₀) (fun _ _ _ => trivial)
      have hT := ((h1.seqC h2 (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)).len_eq
        (len' := (fixBody lenR (o + 1 + 1)).length) (by simp [fixBody])).toBlockTouched
      exact (BlockPostTouched.of_detB (hB0 j) hT).mono (fun _ _ h => h.1)
        (fun _ _ _ _ _ h => ⟨j, h⟩) (fun _ _ _ => le_rfl)
  have hL := BlockPostTouched.loop (.eq rI rZ) Inv hbr hj
    (fun _ _ ⟨j, pre, h1, h2, h3, h4, h5, h6⟩ =>
      ⟨j, pre, h1, h2, h3, h4, h5, h6.congr h13 rfl (fun _ _ _ _ _ _ _ => rfl)⟩) hBody
  have hA := bpt_noMem (spec := spec) (w := w) (M := M) (p := p) [RAMInstr.const rI k] hb'.left
    rfl (Pre := fun c => c = c0) (Post := fun _ c' => Inv c') (B := fun _ => B₀)
    (fun c _ ec => by
      subst c
      have e : (execs [RAMInstr.const rI k] c0).data.regs rN = n := by
        simp [exec, show (rN = rI) = False by decide, hN]
      exact ⟨k, [], by rw [e]; simp, by rw [e]; exact hn, by simp [exec], le_rfl, hkw,
        (wrInv_init hpre).set h13 rI (Or.inr (Or.inr (Or.inl rfl))) _ rfl⟩)
  exact (hA.seqC hL (fun _ _ _ _ hI => hI) (fun _ _ _ _ _ _ _ => trivial)).len_eq
    (by simp [wrFix, loopC, fixBody, putBit_length])

theorem wrTB_detBT (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (q : Nat)
    (hb : BlockAt p q (wrConst lenR true q ++
      (RAMInstr.bin .and rT rN rONE :: putBit rC lenR false (q + 13)))) :
    ∃ g, DetBT (spec := spec) w M p q (wrConst lenR true q ++
        (RAMInstr.bin .and rT rN rONE :: putBit rC lenR false (q + 13))).length
      (fun c => ∃ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1 + 1) c) g
      (fun c c' => ∀ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1 + 1) c →
        WrInv w lenR m0 r0 acc (new ++ [true, decide (c.data.regs rN % 2 = 1)]) k c' ∧
        ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i) 24
      (fun c => c.data.regs rC + wordsFor w (c.data.regs lenR + 2)) := by
  obtain ⟨g0, hg0⟩ := wrTB_det (spec := spec) (w := w) (M := M) (p := p) lenR h13 q hb
  obtain ⟨g1, h1⟩ := wrConst_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 true q
    hb.left
  have hbB : BlockAt p (q + 12)
      (RAMInstr.bin .and rT rN rONE :: putBit rC lenR false (q + 12 + 1)) := by
    have := hb.right; rwa [wrConst_length] at this
  obtain ⟨g2, h2⟩ := wrLow_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 (q + 12) hbB
  have h1' := (DetBT.len_eq h1 (wrConst_length lenR true q)).mono
    (Pre' := fun c => ∃ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1 + 1) c)
    (Q' := fun c c' => ∀ m0 r0 acc new k, WrInv w lenR m0 r0 acc new (k + 1) c →
      WrInv w lenR m0 r0 acc (new ++ [true]) k c' ∧
      ∀ i, i ≠ rD → i ≠ rX → i ≠ rT → i ≠ lenR → c'.data.regs i = c.data.regs i)
    (B' := fun c => c.data.regs rC + wordsFor w (c.data.regs lenR + 2))
    (fun _ ⟨m0, r0, acc, new, k, h⟩ => ⟨m0, r0, acc, new, k + 1, h⟩)
    (fun _ _ _ hq => hq)
    (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by omega)) _)
    le_rfl
  have h12 := detBT_seq h1' h2
    (fun _ _ ⟨m0, r0, acc, new, k, h⟩ hq =>
      ⟨m0, r0, acc, new ++ [true], k, (hq m0 r0 acc new (k + 1) h).1⟩)
    (fun _ _ _ => le_rfl)
    (fun c _ ⟨m0, r0, acc, new, k, h⟩ hq => by
      obtain ⟨hW1, hr1⟩ := hq m0 r0 acc new (k + 1) h
      have hrC := hr1 rC (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
      simp only [hrC, hW1.pre.len, h.pre.len, List.length_append, List.length_singleton]
      exact Nat.add_le_add_left (wordsFor_mono (by omega)) _)
  exact ⟨g0, DetBT.of_detB_blockTouched hg0
    (DetBT.len_eq h12 (by simp [wrConst_length, putBit_length])).toBlockTouched⟩

theorem wrNat_blockTouched (lenR : Fin numRegs) (h13 : 13 ≤ lenR.val) (n : Nat)
    (acc : List Bool) (o : Nat) (hn : Fits w n) (hb : BlockAt p o (wrNat lenR o)) :
    BlockTouched (spec := spec) w M p o (wrNat lenR o).length
      (fun c => WrPre w lenR acc (BitCodec.encode n).length c ∧ c.data.regs rN = n)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (BitCodec.encode n).length)) := by
  have hb' : BlockAt p o (loopC (.eq rN rZ) o (natBody lenR) ++
      (wrConst lenR false (o + (natBody lenR (o + 1)).length + 2) ++
        wrConst lenR false (o + (natBody lenR (o + 1)).length + 2 + 12))) := hb
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hb'.left
  have hL0 : (natBody lenR (o + 1)).length = 25 := by
    simp [natBody, wrConst_length, putBit_length]
  have hb1 : BlockAt p (o + 27) (wrConst lenR false (o + 27)) := by
    have := hb'.right.left; simp only [loopC_length, hL0, Nat.add_assoc] at this; exact this
  have hb2 : BlockAt p (o + 39) (wrConst lenR false (o + 39)) := by
    have := hb'.right.right
    simp only [loopC_length, hL0, wrConst_length, Nat.add_assoc] at this; exact this
  have hlen := encodeNat_length n
  refine bt_point (fun c0 _ ⟨hpre, hN⟩ => ?_)
  set B₀ := c0.data.regs rC + wordsFor w (acc.length + (BitCodec.encode n).length) with hB₀
  obtain ⟨_, hTB1⟩ := wrTB_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 (o + 1) hbody.left
  let Inv : RAMCfg numRegs → Prop := fun c => ∃ j, NatInv w lenR c0.data.mem c0.data.regs acc n j c
  have hBody : BlockPostTouched (spec := spec) w M p (o + 1) (natBody lenR (o + 1)).length
      (fun c => Inv c ∧ condHolds c (.eq rN rZ) = false) (fun _ c' => Inv c') (fun _ => B₀) := by
    refine bpt_exists_and (fun j => ?_)
    cases j with
    | zero =>
      exact BlockPostTouched.vacuous (fun c _ ⟨⟨_, _, hl, _, _, hW⟩, hc⟩ => by
        have h0 : c.data.regs rN = 0 := Computational.Proofs.WordRAM.Native.BitsWr.natToBits_eq_nil.mp
          (List.eq_nil_of_length_eq_zero hl)
        simp [condHolds, h0, hW.pre.zero] at hc)
    | succ j =>
      obtain ⟨_, hB0⟩ := natBody_det (spec := spec) (w := w) (M := M) (p := p) lenR h13
        c0.data.mem c0.data.regs acc n (o + 1) hbody
      have h1 := (bpt_of_detBT hTB1).mono
        (Pre' := NatInv w lenR c0.data.mem c0.data.regs acc n (j + 1)) (Post' := fun _ _ => True)
        (B' := fun _ => B₀)
        (fun _ _ ⟨_, _, _, _, _, hW⟩ => ⟨_, _, acc, _, 2 * j + 2, hW.mono (by omega)⟩)
        (fun _ _ _ _ _ _ => trivial)
        (fun c _ ⟨pre, hf, hl, _, _, hW⟩ => by
          have hrC := hW.frame rC (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (lenR_ne h13 (by decide)).symm
          have hpl : pre.length + (j + 1) = (natToBits n).length := by
            have := congrArg List.length hf; rw [List.length_append, hl] at this; omega
          rw [hrC, hW.pre.len, List.length_append, Computational.Proofs.WordRAM.Native.BitsWr.flat_length]
          simp only [hB₀]; exact Nat.add_le_add_left (wordsFor_mono (by omega)) _)
      have h2 := bpt_noMem (spec := spec) (w := w) (M := M) (p := p)
        [RAMInstr.bin .shiftRight rN rN rONE] hbody.right (by decide)
        (Pre := fun _ => True) (Post := fun _ _ => True) (B := fun _ => B₀) (fun _ _ _ => trivial)
      have hT := ((h1.seqC h2 (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)).len_eq
        (len' := (natBody lenR (o + 1)).length) (by simp [natBody]; omega)).toBlockTouched
      exact (BlockPostTouched.of_detB (hB0 j) hT).mono (fun _ _ h => h.1)
        (fun _ _ _ _ _ h => ⟨j, h⟩) (fun _ _ _ => le_rfl)
  have hL := ((BlockPostTouched.loop (.eq rN rZ) Inv hbr hj
    (fun _ _ ⟨j, pre, h1, h2, h3, h4, h5⟩ =>
      ⟨j, pre, h1, h2, h3, h4, h5.congr h13 rfl (fun _ _ _ _ _ _ _ => rfl)⟩) hBody).len_eq
    (by rw [hL0])).mono (Pre' := fun c => c = c0)
    (Post' := fun _ c' => NatInv w lenR c0.data.mem c0.data.regs acc n 0 c')
    (fun c _ ec => by
      subst c
      exact ⟨(natToBits n).length, [], by rw [hN, List.nil_append], by rw [hN], hN.le, hn,
        wrInv_init (hlen ▸ hpre)⟩)
    (fun _ c' _ _ _ ⟨⟨j, hI⟩, hc⟩ => by
      cases j with
      | zero => exact hI
      | succ j =>
        obtain ⟨_, _, hl, _, _, hW⟩ := hI
        have h0 : c'.data.regs rN ≠ 0 := by
          intro h0; rw [h0, Computational.Proofs.WordRAM.Native.BitsWr.natToBits_eq_nil.mpr rfl] at hl
          simp at hl
        simp [condHolds, h0, hW.pre.zero] at hc) (fun _ _ _ => le_rfl)
  obtain ⟨_, hC1⟩ := wrConst_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 false (o + 27) hb1
  obtain ⟨_, hC2⟩ := wrConst_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 false (o + 39) hb2
  have h1' := ((bpt_of_detBT hC1).len_eq (wrConst_length _ _ _)).mono
    (Pre' := NatInv w lenR c0.data.mem c0.data.regs acc n 0)
    (Post' := fun _ c' => WrInv w lenR c0.data.mem c0.data.regs acc
      (((natToBits n).flatMap fun b => [true, b]) ++ [false]) 1 c')
    (B' := fun _ => B₀)
    (fun _ _ ⟨_, _, _, _, _, hW⟩ => ⟨_, _, acc, _, 1, hW.mono (by omega)⟩)
    (fun _ _ _ ⟨pre, hf, hl, _, _, hW⟩ _ ⟨_, hq1⟩ => by
      have e : pre = natToBits n := by rw [hf, List.eq_nil_of_length_eq_zero hl, List.append_nil]
      simpa [e] using (hq1 _ _ acc _ 1 (hW.mono (by omega))).1)
    (fun _ _ ⟨pre, hf, hl, _, _, hW⟩ => by
      have hrC := hW.frame rC (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (lenR_ne h13 (by decide)).symm
      have e : pre = natToBits n := by rw [hf, List.eq_nil_of_length_eq_zero hl, List.append_nil]
      rw [hrC, hW.pre.len, List.length_append, Computational.Proofs.WordRAM.Native.BitsWr.flat_length, e]
      simp only [hB₀]; exact Nat.add_le_add_left (wordsFor_mono (by omega)) _)
  have h2' := ((bpt_of_detBT hC2).len_eq (wrConst_length _ _ _)).mono
    (Pre' := WrInv w lenR c0.data.mem c0.data.regs acc
      (((natToBits n).flatMap fun b => [true, b]) ++ [false]) 1)
    (Post' := fun _ _ => True) (B' := fun _ => B₀)
    (fun _ _ hW => ⟨_, _, acc, _, 0, hW⟩) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ hW => by
      have hrC := hW.frame rC (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (lenR_ne h13 (by decide)).symm
      rw [hrC, hW.pre.len, List.length_append, List.length_append,
        Computational.Proofs.WordRAM.Native.BitsWr.flat_length, List.length_singleton]
      simp only [hB₀]; exact Nat.add_le_add_left (wordsFor_mono (by omega)) _)
  exact ((hL.seqC h1' (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)).seqC h2'
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ => trivial)).len_eq (wrNat_length lenR o).symm

theorem wrBlob_blockTouched (lenR : Fin numRegs) (hb_base hp x : Nat) (bs acc : List Bool)
    (o : Nat) (h13 : 13 ≤ lenR.val) (hbk : BlockAt p o (wrBlob lenR o)) :
    BlockTouched (spec := spec) w M p o (wrBlob lenR o).length
      (fun c => WrPre w lenR acc bs.length c ∧ c.data.regs rN = x ∧
        BlobAt w c.data.mem hb_base hp x bs ∧ hp ≤ c.data.regs rC ∧ Fits w (x + 1 + bs.length))
      (fun c => c.data.regs rC + wordsFor w (acc.length + bs.length)) := by
  have hb' : BlockAt p o ([RAMInstr.bin .add rN rN rONE, .const rSB 0] ++ blobLen ++
      loopC (.eq rSB rD) (o + 4) (blobBody lenR)) := hbk
  have hpre : BlockAt p o [RAMInstr.bin .add rN rN rONE, .const rSB 0, .bin .sub rD rN rONE,
      .load rD rD] := hb'.left
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hb'.right
  refine bt_point (fun c0 _ ⟨hwpre, hN, hBl, hpC, hF⟩ => ?_)
  set B₀ := c0.data.regs rC + wordsFor w (acc.length + bs.length) with hB₀
  have hxlt : x + 1 + wordsFor w bs.length ≤ hp := hBl.2.2.1
  obtain ⟨_, hWr⟩ := wrBit_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13
    (o + 4 + 1 + 8) hbody.left.right
  have hb3 : BlockAt p (o + 4 + 1 + 19) blobLen := by
    simpa [blobLen, rdBit, putBit_length, Nat.add_assoc] using hbody.right
  let Inv : RAMCfg numRegs → Prop := fun c =>
    ∃ j, BlobInv w lenR c0.data.mem c0.data.regs acc bs hb_base hp x j c
  have hBody : BlockPostTouched (spec := spec) w M p (o + 4 + 1) (blobBody lenR (o + 4 + 1)).length
      (fun c => Inv c ∧ condHolds c (.eq rSB rD) = false) (fun _ c' => Inv c') (fun _ => B₀) := by
    refine bpt_exists_and (fun j => ?_)
    cases j with
    | zero =>
      exact BlockPostTouched.vacuous (fun _ _ ⟨⟨_, hSB, _, hD, _⟩, hc⟩ => by
        simp [condHolds, hSB, hD] at hc)
    | succ j =>
      obtain ⟨_, hB0⟩ := blobBody_det (spec := spec) (w := w) (M := M) (p := p) lenR h13
        c0.data.mem c0.data.regs acc bs hb_base hp x (o + 4 + 1) hbody
      have h1 := simple_blockPostTouched (spec := spec) (w := w) (M := M) (p := p)
        (rdBit rN rSB) hbody.left.left rfl
        (Pre := BlobInv w lenR c0.data.mem c0.data.regs acc bs hb_base hp x (j + 1))
        (Post := fun c c' => c' = execs (rdBit rN rSB) c) (B := fun _ => B₀)
        (fun c _ hc _ => by
          obtain ⟨hj', hSB, hN', _, _, _, _, hW⟩ := hc
          have hdiv := wordsFor_lt hW.pre.wpos (show bs.length - (j + 1) < bs.length by omega)
          exact ⟨rfl, rdBit_instrsTouchedBelow_rN hW.pre.wr (by rw [hN', hSB]; simp only [hB₀]; omega)⟩)
      have h2 := ((bpt_of_detBT hWr).len_eq
        (by simp [putBit_length] : (putBit rC lenR false (o + 4 + 1 + 8)).length = 11))
      have h3 := simple_blockPostTouched (spec := spec) (w := w) (M := M) (p := p) blobLen hb3 rfl
        (Pre := fun d => ∃ new k, WrInv w lenR c0.data.mem c0.data.regs acc new k d ∧
          d.data.regs rN = x + 1)
        (Post := fun _ _ => True) (B := fun _ => B₀)
        (fun d _ ⟨_, _, hWd, hNd⟩ _ => ⟨trivial, by
          simp +decide [blobLen, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
            RAMBinOp.eval, hNd, hWd.pre.one]; simp only [hB₀]; omega⟩)
      have h12 := (h1.len_eq (rfl : (rdBit rN rSB).length = 8)).seq h2 (fun _ _ _ => le_rfl)
        (fun c c₁ _ hc _ ec => by
          subst ec
          have hj' := hc.1
          obtain ⟨_, hW, hT, _, _⟩ := blob_rd h13 hc
          have hrC := hW.frame rC (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (lenR_ne h13 (by decide)).symm
          exact ⟨⟨_, _, acc, _, j, _, hW, hT⟩, by
            rw [hrC, hW.pre.len, List.length_append, List.length_take]
            exact Nat.add_le_add_left (wordsFor_mono (by omega)) _⟩)
        (fun _ c₁ c₂ _ _ ec ⟨_, hq2⟩ => ec ▸ hq2)
      have h123 := h12.seqC h3
        (fun c _ _ hc hq2 => by
          have r := blob_rd h13 hc
          have a := hq2 c0.data.mem c0.data.regs acc _ j _ r.2.1 r.2.2.1
          exact ⟨_, _, a.1, (a.2 rN (by decide) (by decide) (by decide)
            (lenR_ne h13 (by decide)).symm).trans r.2.2.2.2⟩)
        (fun _ _ _ _ _ _ _ => trivial)
      exact (BlockPostTouched.of_detB (hB0 j)
        (h123.len_eq (by simp [blobBody, putBit_length, blobLen])).toBlockTouched).mono
        (fun _ _ h => h.1) (fun _ _ _ _ _ h => ⟨j, h⟩) (fun _ _ _ => le_rfl)
  have hL := BlockPostTouched.loop (.eq rSB rD) Inv hbr hj
    (fun _ _ ⟨j, h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
      ⟨j, h1, h2, h3, h4, h5, h6, h7, h8.congr h13 rfl (fun _ _ _ _ _ _ _ => rfl)⟩) hBody
  have hA := simple_blockPostTouched (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.bin .add rN rN rONE, .const rSB 0, .bin .sub rD rN rONE, .load rD rD] hpre rfl
    (Pre := fun c => c = c0) (Post := fun _ c' => Inv c') (B := fun _ => B₀)
    (fun c _ ec _ => by
      subst c
      refine ⟨⟨bs.length, le_rfl, by simp [exec], by simp [exec, RAMBinOp.eval, hN, hwpre.one],
        by simp [exec, RAMBinOp.eval, hN, hwpre.one, hBl.1], hBl, hpC, hF,
        ((wrInv_init hwpre).new_eq (by simp)).congr h13 (by simp [exec])
          (fun i _ _ _ h4 h5 h6 => by simp [exec, h4, h5, h6])⟩, ?_⟩
      simp +decide [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
        hN, hwpre.one]; simp only [hB₀]; omega)
  exact ((hA.len_eq (rfl : _ = 4)).seqC hL (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ => trivial)).len_eq (by simp [wrBlob_length, blobBody, putBit_length, blobLen])

end Writers

/-! ## 3. Path-based native serializers (`NSerIT` and `nwSer_serFOKT`) -/

section SerI

/-- Touched-address sidecar predicate for a path-based native serializer `S0 : NSerI w enc lenR t π`:
every newly touched word lies strictly below `c.data.regs rC + wordsFor w (acc.length + (S0.bits v).length)`. -/
@[expose] def NSerIT {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} (S0 : NSerI w enc lenR t π) : Prop :=
  ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : Nat) (v : t.denote) (acc : List Bool),
    BlockAt p o (S0.code o) →
    BlockTouched (spec := spec) w M p o S0.len
      (NSerPre w enc lenR hb H R t v π acc (S0.bits v).length)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (S0.bits v).length))

theorem NSerIT.detBT {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t : Ty S} {π : List Bool} {S0 : NSerI w enc lenR t π} (hT : NSerIT S0)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb H R : Nat) (v : t.denote) (acc : List Bool) (hc : BlockAt p o (S0.code o)) :
    ∃ g, DetBT (spec := spec) w M p o S0.len
      (NSerPre w enc lenR hb H R t v π acc (S0.bits v).length) g
      (WrPost w lenR acc (S0.bits v)) (S0.time v)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (S0.bits v).length)) := by
  obtain ⟨g, hg⟩ := S0.ok (spec := spec) M p o hb H R v acc hc
  exact ⟨g, DetBT.of_detB_blockTouched hg (hT M p o hb H R v acc hc)⟩

section Combinators

variable {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}

theorem blockTouched_after_navSer {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    (h13 : 13 ≤ lenR.val) {hb H R : Nat} {t : Ty S} {v : t.denote} {π acc : List Bool}
    {m o L : Nat} (hnav : BlockAt p o (navCode π))
    (hrest : BlockExitsTouched (spec := spec) w M p (o + (navCode π).length) L
      (fun c => NSerPre w enc lenR hb H R t v π acc m c ∧
        c.data.regs rX = navFrom c.data.mem R π)
      (fun c => c.data.regs rC + wordsFor w (acc.length + m))) :
    BlockTouched (spec := spec) w M p o ((navCode π).length + L)
      (NSerPre w enc lenR hb H R t v π acc m)
      (fun c => c.data.regs rC + wordsFor w (acc.length + m)) := by
  have hSA := (det_straight (spec := spec) (w := w) (M := M) (p := p) (navCode π) o hnav).mono'
    (Pre' := NSerPre w enc lenR hb H R t v π acc m) (Q' := fun _ _ => True)
    (fun _ hc => MacroWord.Nav.navCode_safe w H hc.fitsH π _ hc.wrPre.one (hc.root ▸ hc.navIn))
    (fun _ _ _ q => q) le_rfl
  have hTA := simple_blockTouched (spec := spec) (w := w) (M := M) (p := p) (navCode π)
    (Pre := NSerPre w enc lenR hb H R t v π acc m)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + m)) hnav
    (MacroWord.navCode_isSimpleAll π)
    (fun _ _ hc => navCode_instrsTouchedBelow π hc.wrPre.one (hc.root ▸ hc.navIn)
      (le_trans hc.hpLeC (Nat.le_add_right _ _)))
  exact (blockExitsTouched_seq_of_left hSA hTA hrest
    (fun _ _ _ => le_rfl)
    (fun c _ _ hc _ ⟨e1, _⟩ => by
      subst e1
      have hd := MacroWord.Nav.navCode_data π c hc.wrPre.one
      exact ⟨nserPre_after_nav h13 hc, by simp [hd]⟩)).toBlockTouched

theorem nserPrefixed_t {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    {A : NSerI w enc lenR t π} (hA : NSerIT A) :
    NSerIT (nserPrefixed h13 pre A) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hb1, hb2⟩ := blockAt_app hc (wrConstSeq_length lenR pre o)
  obtain ⟨_, h1⟩ := wrConstSeq_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 pre acc o
    hb1
  have h1' := h1.mono
    (Pre' := NSerPre w enc lenR hb H R t v π acc (pre ++ A.bits v).length)
    (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (pre ++ A.bits v).length))
    (fun _ hc' => wrPre_mono hc'.wrPre (by simp))
    (fun _ _ _ hq => hq)
    (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp)) _)
    le_rfl
  obtain ⟨_, h2⟩ := hA.detBT (spec := spec) M p (o + 12 * pre.length) hb H R v (acc ++ pre) hb2
  have h12 := detBT_seq h1' h2
    (fun _ _ hc' hq1 => by
      have hlen : (pre ++ A.bits v).length = pre.length + (A.bits v).length := List.length_append
      exact nserPre_after_post h13 (hlen ▸ hc'.wrPre) hc'.root hc'.hpLeC hc'.navIn hc'.repr hq1)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ hq1 => by
      have hrC := hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (lenR_ne h13 (by decide)).symm
      rw [hrC]
      exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)
  exact h12.toBlockTouched

theorem nserUnit_t (π : List Bool) : NSerIT (nserUnit (S := S) (w := w) (enc := enc) (lenR := lenR) π) := by
  intro ι spec _ _ M p o hb H R v acc hc
  exact simple_blockTouched (spec := spec) (w := w) (M := M) (p := p) [] hc rfl
    (fun _ _ _ => trivial)

theorem nserBool_t (h13 : 13 ≤ lenR.val) (π : List Bool) :
    NSerIT (nserBool (S := S) (w := w) (enc := enc) h13 π) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
  obtain ⟨hc1, hc2⟩ := blockAt_app
    (show BlockAt p (o + (navCode π).length)
      ([RAMInstr.copy rT rX] ++ putBit rC lenR false (o + (navCode π).length + 1)) from hrest) rfl
  rw [Nat.add_assoc] at hc2
  have hA := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.copy rT rX] _
    (Pre := fun c => NSerPre w enc lenR hb H R .bool v π acc 1 c ∧
      c.data.regs rX = navFrom c.data.mem R π)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + 1)) hc1
    (fun _ _ => by simp [SafeAll, Safe])
    (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 1)
  obtain ⟨_, hB⟩ := wrBit_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 _ hc2
  have hB' := DetBT.len_eq hB (by simp [putBit_length] : (putBit rC lenR false _).length = 11)
  have hneL : lenR ≠ rT := lenR_ne h13 (by decide)
  have hAB := detBT_seq hA hB'
    (fun c _ ⟨hc', hX⟩ _ => by
      have hrep : navFrom c.data.mem R π = if v then 1 else 0 := hc'.repr
      exact ⟨c.data.mem, c.data.regs, acc, [], 0, v,
        (wrInv_init hc'.wrPre).set h13 rT (Or.inr (Or.inl rfl)) _ rfl,
        by simp [exec, hX, hrep]⟩)
    (fun _ _ _ => le_rfl)
    (fun c _ ⟨hc', _⟩ _ => by simp [exec, hneL, hc'.wrPre.len])
  exact blockTouched_after_navSer h13 hnav (DetBT.len_eq hAB (by decide)).toBlockExitsTouched

theorem nserNat_t (h13 : 13 ≤ lenR.val) (π : List Bool) :
    NSerIT (nserNat (S := S) (w := w) (enc := enc) h13 π) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
  obtain ⟨hc1, hc2⟩ := blockAt_app
    (show BlockAt p (o + (navCode π).length)
      ([RAMInstr.copy rN rX] ++ wrNat lenR (o + (navCode π).length + 1)) from hrest) rfl
  rw [Nat.add_assoc] at hc2
  have hSA := (det_straight (spec := spec) (w := w) (M := M) (p := p) [RAMInstr.copy rN rX] _
    hc1).mono'
    (Pre' := fun c => NSerPre w enc lenR hb H R .nat v π acc (BitCodec.encode (v : Nat)).length c ∧
      c.data.regs rX = navFrom c.data.mem R π)
    (Q' := fun _ _ => True) (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ q => q) le_rfl
  have hTA := simple_blockTouched (spec := spec) (w := w) (M := M) (p := p) [RAMInstr.copy rN rX]
    (Pre := fun c => NSerPre w enc lenR hb H R .nat v π acc (BitCodec.encode (v : Nat)).length c ∧
      c.data.regs rX = navFrom c.data.mem R π)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + (BitCodec.encode (v : Nat)).length))
    hc1 rfl (fun _ _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])
  have hTB2 : BlockExitsTouched (spec := spec) w M p (o + (navCode π).length + 1) 51
      (fun d => Fits w (v : Nat) ∧ WrPre w lenR acc (BitCodec.encode (v : Nat)).length d ∧
        d.data.regs rN = v)
      (fun d => d.data.regs rC + wordsFor w (acc.length + (BitCodec.encode (v : Nat)).length)) := by
    by_cases hfv : Fits w (v : Nat)
    · obtain ⟨_, hgN⟩ := wrNatOK (spec := spec) (w := w) (M := M) (p := p) lenR v acc _ h13 hfv hc2
      have h0 := DetBT.len_eq (DetBT.of_detB_blockTouched hgN
        (wrNat_blockTouched (spec := spec) (w := w) (M := M) (p := p) lenR h13 v acc _ hfv hc2))
        (wrNat_length _ _)
      exact (h0.mono (fun _ h => h.2) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl)
        le_rfl).toBlockExitsTouched
    · exact ((detBT_vac (spec := spec) (w := w) (M := M) (p := p)
        (o + (navCode π).length + 1) 51 0 id (fun _ _ => True)
        (fun d => d.data.regs rC + wordsFor w (acc.length + (BitCodec.encode (v : Nat)).length))).mono
        (Q' := fun _ _ => True)
        (fun _ h => hfv h.1) (fun _ _ h _ => (hfv h.1).elim) (fun _ _ h => (hfv h.1).elim)
        le_rfl).toBlockExitsTouched
  have hneL : lenR ≠ rN := lenR_ne h13 (by decide)
  have hRest := blockExitsTouched_seq_of_left hSA hTA
    (by simpa [List.length_singleton] using hTB2)
    (fun _ _ _ => le_rfl)
    (fun c _ _ ⟨hc', hX⟩ _ ⟨e1, _⟩ => by
      subst e1
      obtain ⟨hval, hfitV⟩ : navFrom c.data.mem R π = v ∧ Fits w (v : Nat) := hc'.repr
      exact ⟨⟨hfitV, ⟨hc'.wrPre.wpos, by simp [exec, hc'.wrPre.one],
        by simp [exec, hc'.wrPre.zero], by simp [exec, hc'.wrPre.wr],
        by simpa [exec] using hc'.wrPre.words, by simp [exec, hneL, hc'.wrPre.len],
        by simpa [exec] using hc'.wrPre.fit⟩, by simp [exec, hX, hval]⟩,
        by simp [exec]⟩)
  exact blockTouched_after_navSer h13 hnav (by simpa [nserNat] using hRest)

theorem nserBase_t (h13 : 13 ≤ lenR.val) (b : S.Base) (π : List Bool) :
    NSerIT (nserBase (S := S) (w := w) (enc := enc) h13 b π) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
  obtain ⟨hc1, hc2⟩ := blockAt_app
    (show BlockAt p (o + (navCode π).length)
      ([RAMInstr.copy rN rX] ++ wrBlob lenR (o + (navCode π).length + 1)) from hrest) rfl
  rw [Nat.add_assoc] at hc2
  have hA := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.copy rN rX] _
    (Pre := fun c => NSerPre w enc lenR hb H R (.base b) v π acc (enc b v).length c ∧
      c.data.regs rX = navFrom c.data.mem R π)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + (enc b v).length)) hc1
    (fun _ _ => by simp [SafeAll, Safe])
    (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 1)
  have hB : ∃ g, DetBT (spec := spec) w M p (o + (navCode π).length + 1) 27
      (fun d => ∃ x, WrPre w lenR acc (enc b v).length d ∧ d.data.regs rN = x ∧
        BlobAt w d.data.mem hb H x (enc b v) ∧ H ≤ d.data.regs rC ∧ Fits w (x + 1 + (enc b v).length))
      g (fun _ _ => True) (24 * (enc b v).length + 16)
      (fun d => d.data.regs rC + wordsFor w (acc.length + (enc b v).length)) := by
    refine detBT_point _ _ _ (fun d0 _ ⟨x, h1, h2, h3, h4, h5⟩ => ?_)
    obtain ⟨g, hg0⟩ := wrBlobOK (spec := spec) (w := w) (M := M) (p := p) lenR hb H x (enc b v)
      acc _ h13 hc2
    have hg := DetBT.len_eq (DetBT.of_detB_blockTouched hg0
      (wrBlob_blockTouched lenR hb H x (enc b v) acc _ h13 hc2)) (wrBlob_length _ _)
    exact ⟨g, hg.mono (fun d ed => ed ▸ ⟨h1, h2, h3, h4, h5⟩) (fun _ _ _ _ _ => trivial)
      (fun d _ ed => by subst ed; exact le_rfl) le_rfl⟩
  obtain ⟨_, hB'⟩ := hB
  have hneL : lenR ≠ rN := lenR_ne h13 (by decide)
  have hAB := detBT_seq hA hB'
    (fun c _ ⟨hc', hX⟩ _ => by
      let x := navFrom c.data.mem R π
      obtain ⟨_, _, hBl⟩ : 0 < x ∧ Fits w (enc b v).length ∧ BlobAt w c.data.mem hb H x (enc b v) :=
        hc'.repr
      have hxH : x + 1 ≤ H := by have := hBl.2.2.1; omega
      have hHC := hc'.hpLeC
      exact ⟨x, ⟨hc'.wrPre.wpos, by simp [exec, hc'.wrPre.one],
        by simp [exec, hc'.wrPre.zero], by simp [exec, hc'.wrPre.wr],
        by simpa [exec] using hc'.wrPre.words, by simp [exec, hneL, hc'.wrPre.len],
        by simpa [exec] using hc'.wrPre.fit⟩, by simp [exec, hX, x],
        by simpa [exec] using hBl, by simpa [exec] using hHC,
        fits_mono hc'.wrPre.fit (by omega)⟩)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ _ => by simp [exec])
  exact blockTouched_after_navSer h13 hnav (DetBT.len_eq hAB (by decide)).toBlockExitsTouched

theorem nserProd_t {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerI w enc lenR t (π ++ [false])} {B : NSerI w enc lenR u (π ++ [true])}
    (hA : NSerIT A) (hB : NSerIT B) :
    NSerIT (nserProd h13 A B) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hb1, hb2⟩ := blockAt_app hc (A.code_length o)
  obtain ⟨_, h1⟩ := hA.detBT (spec := spec) M p o hb H R v.1 acc hb1
  have h1' := h1.mono
    (Pre' := NSerPre w enc lenR hb H R (.prod t u) v π acc (A.bits v.1 ++ B.bits v.2).length)
    (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (A.bits v.1 ++ B.bits v.2).length))
    (fun _ hc' => by
      obtain ⟨_, _, hxH, hr1, _⟩ := hc'.repr
      refine ⟨wrPre_mono hc'.wrPre (by simp), hc'.root, hc'.hpLeC,
        navIn_append _ _ _ _ false hc'.navIn (by simp; omega), ?_⟩
      rw [navFrom_append]; simpa using hr1)
    (fun _ _ _ hq => hq)
    (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by simp)) _)
    le_rfl
  obtain ⟨_, h2⟩ := hB.detBT (spec := spec) M p (o + A.len) hb H R v.2 (acc ++ A.bits v.1) hb2
  have h12 := detBT_seq h1' h2
    (fun _ _ hc' hq1 => by
      obtain ⟨_, _, hxH, _, hr2⟩ := hc'.repr
      have hlen : (A.bits v.1 ++ B.bits v.2).length = (A.bits v.1).length + (B.bits v.2).length :=
        List.length_append
      exact nserPre_after_post h13 (hlen ▸ hc'.wrPre) hc'.root hc'.hpLeC
        (navIn_append _ _ _ _ true hc'.navIn (by simp; omega))
        (by rw [navFrom_append]; simpa using hr2) hq1)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ hq1 => by
      have hrC := hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (lenR_ne h13 (by decide)).symm
      rw [hrC]
      exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _)
  exact h12.toBlockTouched

private theorem nserBitArm_bt {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val) (b : Bool)
    (dir : Bool) {A : NSerI w enc lenR u (π ++ [dir])} (hA : NSerIT A)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    {o : Nat} (hb H R : Nat) (v : t.denote) (a : u.denote) (acc : List Bool)
    (hbArm : BlockAt p o (wrConst lenR b o ++ A.code (o + 12)))
    (hstep : ∀ c, NSerPre w enc lenR hb H R t v π acc (1 + (A.bits a).length) c →
      NavIn c.data.mem H R (π ++ [dir]) ∧
        Repr w enc hb H c.data.mem u a (navFrom c.data.mem R (π ++ [dir]))) :
    BlockPostTouched (spec := spec) w M p o (12 + A.len)
      (NSerPre w enc lenR hb H R t v π acc (1 + (A.bits a).length)) (fun _ _ => True)
      (fun c => c.data.regs rC + wordsFor w (acc.length + (1 + (A.bits a).length))) := by
  obtain ⟨hE1, hE2⟩ := blockAt_app hbArm (wrConst_length lenR b o)
  obtain ⟨_, h10⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) lenR b acc o h13 hE1
  have h1 := (BlockPostTouched.of_detB h10
    (wrConst_blockTouched lenR h13 b acc o hE1)).len_eq (wrConst_length _ _ _)
  obtain ⟨_, h2⟩ := hA.detBT (spec := spec) M p (o + 12) hb H R a (acc ++ [b]) hE2
  exact h1.mono (Pre' := NSerPre w enc lenR hb H R t v π acc (1 + (A.bits a).length))
    (B' := fun c => c.data.regs rC + wordsFor w (acc.length + (1 + (A.bits a).length)))
    (fun _ _ hc' => wrPre_mono hc'.wrPre (by omega)) (fun _ _ _ _ _ h => h)
    (fun _ _ _ => Nat.add_le_add_left (wordsFor_mono (by omega)) _)
    |>.seq (bpt_of_detBT h2) (fun _ _ _ => le_rfl)
      (fun c _ _ hc' _ hq1 => by
        obtain ⟨hni, hr⟩ := hstep c hc'
        have hrC := hq1.2.2 rC (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (lenR_ne h13 (by decide)).symm
        exact ⟨nserPre_after_post h13 (show WrPre w lenR acc ([b].length + (A.bits a).length) c
          from hc'.wrPre) hc'.root hc'.hpLeC hni hr hq1,
          by rw [hrC]; exact Nat.add_le_add_left (wordsFor_mono (by simp; omega)) _⟩)
      (fun _ _ _ _ _ _ _ => trivial)

theorem nserOpt_t {t : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerI w enc lenR t (π ++ [false])} (hA : NSerIT A) :
    NSerIT (nserOpt h13 A) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hnav, hite⟩ := blockAt_app hc rfl
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  have hELen : (wrConst lenR true (o + (navCode π).length + 1) ++
      A.code (o + (navCode π).length + 1 + 12)).length = 12 + A.len := by
    simp [wrConst_length, A.code_length]
  cases v with
  | none =>
      obtain ⟨_, h00⟩ := wrConstOK (spec := spec) (w := w) (M := M) (p := p) lenR false acc _ h13 hT
      have h0' := BlockPostTouched.of_detB h00 (wrConst_blockTouched lenR h13 false acc _ hT)
      have hI := BlockPostTouched.ite (.eq rX rZ) hbr hj h0'
        (BlockPostTouched.vacuous (Pre := fun _ => False) (Post := fun _ _ => False) (B := fun _ => 0)
          (fun _ _ h => h))
        (Pre := fun c => NSerPre w enc lenR hb H R (.opt t) none π acc 1 c ∧
          c.data.regs rX = navFrom c.data.mem R π)
        (Post := fun _ _ => True) (B := fun c => c.data.regs rC + wordsFor w (acc.length + 1))
        (fun _ _ ⟨hc', _⟩ _ => ⟨wrPre_goto _ hc'.wrPre, le_rfl, fun _ _ => trivial⟩)
        (fun c _ ⟨hc', hX⟩ hf => by
          have hrep : navFrom c.data.mem R π = 0 := hc'.repr
          simp [condHolds, hX, hrep, hc'.wrPre.zero] at hf)
      exact blockTouched_after_navSer h13 hnav
        (hI.len_eq (by simp [wrConst_length, A.code_length])).toBlockExitsTouched
  | some a =>
      have hArm := (nserBitArm_bt (spec := spec) (M := M) (t := .opt t) h13 true false hA hb H R (some a) a acc hE (fun c hc' => by
        obtain ⟨_, _, hxH, hr⟩ := hc'.repr
        exact ⟨navIn_append _ _ _ _ false hc'.navIn (by simp; omega), by rw [navFrom_append]; simpa using hr⟩)).len_eq
        hELen.symm
      have hI := BlockPostTouched.ite (.eq rX rZ) hbr hj
        (BlockPostTouched.vacuous (Pre := fun _ => False) (Post := fun _ _ => False) (B := fun _ => 0)
          (fun _ _ h => h)) hArm
        (Pre := fun c => NSerPre w enc lenR hb H R (.opt t) (some a) π acc (1 + (A.bits a).length) c ∧
          c.data.regs rX = navFrom c.data.mem R π)
        (Post := fun _ _ => True)
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + (1 + (A.bits a).length)))
        (fun c _ ⟨hc', hX⟩ ht => by
          have hpos : 0 < navFrom c.data.mem R π := hc'.repr.1
          simp only [condHolds, decide_eq_true_eq, hX, hc'.wrPre.zero] at ht; omega)
        (fun _ _ ⟨hc', _⟩ _ => ⟨hc'.goto_pc _, le_rfl, fun _ _ => trivial⟩)
      exact blockTouched_after_navSer h13 hnav (by
        simpa [nserOpt, Nat.add_comm 1] using
          (hI.len_eq (len' := 12 + A.len + 2 + 12) (by simp [wrConst_length, A.code_length])).toBlockExitsTouched)

theorem nserSum_t {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerI w enc lenR t (π ++ [true])} {B : NSerI w enc lenR u (π ++ [true])}
    (hA : NSerIT A) (hB : NSerIT B) :
    NSerIT (nserSum h13 A B) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hnav, hrest⟩ := blockAt_app hc rfl
  obtain ⟨hL, hite⟩ := blockAt_app
    (show BlockAt p (o + (navCode π).length)
      ([RAMInstr.load rT rX] ++ iteC (.eq rT rZ) (o + (navCode π).length + 1)
        (fun o' => wrConst lenR true o' ++ B.code (o' + 12))
        (fun o' => wrConst lenR false o' ++ A.code (o' + 12))) from hrest) rfl
  rw [Nat.add_assoc] at hite
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  set oE := o + (navCode π).length + 1 + 1
  set oT := o + (navCode π).length + 1 + (wrConst lenR true oE ++ B.code (oE + 12)).length + 2
  have hELen : (wrConst lenR true oE ++ B.code (oE + 12)).length = 12 + B.len := by
    simp [wrConst_length, B.code_length]
  have hTLen : (wrConst lenR false oT ++ A.code (oT + 12)).length = 12 + A.len := by
    simp [wrConst_length, A.code_length]
  set mBits : Nat := match v with | .inl a => 1 + (A.bits a).length | .inr b => 1 + (B.bits b).length
  have hneL : lenR ≠ rT := lenR_ne h13 (by decide)
  have hLoad := (simple_blockPostTouched (spec := spec) (w := w) (M := M) (p := p)
    [RAMInstr.load rT rX] hL rfl
    (Pre := fun c => NSerPre w enc lenR hb H R (.sum t u) v π acc mBits c ∧
      c.data.regs rX = navFrom c.data.mem R π)
    (Post := fun c c' => NSerPre w enc lenR hb H R (.sum t u) v π acc mBits c' ∧
      c'.data.regs rT = c'.data.mem (navFrom c'.data.mem R π) ∧ c'.data.regs rC = c.data.regs rC)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + mBits))
    (fun c _ ⟨hc', hX⟩ _ => by
      have hxH : navFrom c.data.mem R π + 2 ≤ H := by cases v <;> exact hc'.repr.2.2.1
      have hHC := hc'.hpLeC
      refine ⟨⟨⟨⟨hc'.wrPre.wpos, by simp [exec, hc'.wrPre.one], by simp [exec, hc'.wrPre.zero],
        by simp [exec, hc'.wrPre.wr], by simpa [exec] using hc'.wrPre.words,
        by simp [exec, hneL, hc'.wrPre.len], by simpa [exec] using hc'.wrPre.fit⟩,
        by simp [exec, hc'.root], by simpa [exec] using hc'.hpLeC,
        by simpa [exec] using hc'.navIn, by simpa [exec] using hc'.repr⟩, by simp [exec, hX], by simp [exec]⟩,
        by simp [InstrsTouchedBelow, InstrTouchedBelow, hX]; omega⟩)).len_eq (rfl : _ = 1)
  cases v with
  | inl a =>
      have hArm := (nserBitArm_bt (spec := spec) (M := M) (t := .sum t u) h13 false true hA hb H R (.inl a) a acc hT (fun c hc' => by
        obtain ⟨_, _, hxH, _, hr⟩ := hc'.repr
        exact ⟨navIn_append _ _ _ _ true hc'.navIn (by simp; omega), by rw [navFrom_append]; simpa using hr⟩)).len_eq
        hTLen.symm
      have hI := BlockPostTouched.ite (.eq rT rZ) hbr hj hArm
        (BlockPostTouched.vacuous (Pre := fun _ => False) (Post := fun _ _ => False) (B := fun _ => 0)
          (fun _ _ h => h))
        (Pre := fun c => NSerPre w enc lenR hb H R (.sum t u) (.inl a) π acc (1 + (A.bits a).length) c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
        (Post := fun _ _ => True)
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + (1 + (A.bits a).length)))
        (fun _ _ ⟨hc', _⟩ _ => ⟨hc'.goto_pc _, le_rfl, fun _ _ => trivial⟩)
        (fun c _ ⟨hc', hT0⟩ hf => by
          have htag : c.data.mem (navFrom c.data.mem R π) = 0 := hc'.repr.2.2.2.1
          simp [condHolds, hT0, htag, hc'.wrPre.zero] at hf)
      have hLI := hLoad.seq hI (fun _ _ _ => le_rfl)
        (fun _ _ _ _ _ ⟨hp, hT0, hC⟩ => ⟨⟨hp, hT0⟩, by simp [mBits, hC]⟩) (fun _ _ _ _ _ _ _ => trivial)
      exact blockTouched_after_navSer h13 hnav (by
        simpa [nserSum, mBits, Nat.add_comm 1] using
          (hLI.len_eq (len' := 1 + (12 + B.len + 2 + (12 + A.len)))
            (by simp [wrConst_length, A.code_length, B.code_length])).toBlockExitsTouched)
  | inr b =>
      have hArm := (nserBitArm_bt (spec := spec) (M := M) (t := .sum t u) h13 true true hB hb H R (.inr b) b acc hE (fun c hc' => by
        obtain ⟨_, _, hxH, _, hr⟩ := hc'.repr
        exact ⟨navIn_append _ _ _ _ true hc'.navIn (by simp; omega), by rw [navFrom_append]; simpa using hr⟩)).len_eq
        hELen.symm
      have hI := BlockPostTouched.ite (.eq rT rZ) hbr hj
        (BlockPostTouched.vacuous (Pre := fun _ => False) (Post := fun _ _ => False) (B := fun _ => 0)
          (fun _ _ h => h)) hArm
        (Pre := fun c => NSerPre w enc lenR hb H R (.sum t u) (.inr b) π acc (1 + (B.bits b).length) c ∧
          c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
        (Post := fun _ _ => True)
        (B := fun c => c.data.regs rC + wordsFor w (acc.length + (1 + (B.bits b).length)))
        (fun c _ ⟨hc', hT0⟩ ht => by
          have htag : c.data.mem (navFrom c.data.mem R π) = 1 := hc'.repr.2.2.2.1
          simp [condHolds, hT0, htag, hc'.wrPre.zero] at ht)
        (fun _ _ ⟨hc', _⟩ _ => ⟨hc'.goto_pc _, le_rfl, fun _ _ => trivial⟩)
      have hLI := hLoad.seq hI (fun _ _ _ => le_rfl)
        (fun _ _ _ _ _ ⟨hp, hT0, hC⟩ => ⟨⟨hp, hT0⟩, by simp [mBits, hC]⟩) (fun _ _ _ _ _ _ _ => trivial)
      exact blockTouched_after_navSer h13 hnav (by
        simpa [nserSum, mBits, Nat.add_comm 1] using
          (hLI.len_eq (len' := 1 + (12 + B.len + 2 + (12 + A.len)))
            (by simp [wrConst_length, A.code_length, B.code_length])).toBlockExitsTouched)

end Combinators

/-- **`nwSerCode S0` meets `MacroWord.SerFOKT`** whenever `NSerIT S0` holds. -/
theorem nwSer_serFOKT_of {S : Sig} {w : Nat} (hw : 0 < w)
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    {t : Ty S} (S0 : NSerI w enc lenR t []) (hS0 : NSerIT S0)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (src : Fin numRegs)
    {Keep : Fin numRegs → Prop} (hKeep : ∀ i, Keep i → SerKeepN lenR i)
    {tS : t.denote → Nat} (htS : ∀ v, 5 + S0.time v + 5 ≤ tS v)
    {Out : Nat → List Nat → t.denote → Prop}
    (hOut : ∀ v, Out (S0.bits v).length (packBits w (S0.bits v)) v)
    (hc : BlockAt p o (nwSerCode S0 src o)) :
    SerFOKT (spec := spec) w M enc p o (5 + S0.len + 5) hb src regC lenR Keep t tS Out := by
  refine ⟨nwSer_serFOK_of hw h13 S0 M p o hb src hKeep htS hOut hc, fun v => ?_⟩
  obtain ⟨hbP, hrest⟩ := blockAt_app hc (nwSerPre_length w src lenR)
  obtain ⟨hbS, hbE⟩ := blockAt_app hrest (S0.code_length (o + 5))
  rw [show o + 5 + S0.len = o + (5 + S0.len) by omega] at hbE
  refine bt_point (fun c0 _ hpre => ?_)
  set B₀ := c0.data.regs regC + tS v with hB₀
  set d0 := execs (nwSerPre w src lenR) c0
  obtain ⟨m1, rR1, rONE1, rZ1, rWR1, rL1, ro1⟩ := nwSerPre_facts w src lenR h13 c0
  have rHp1 : d0.data.regs regHp = c0.data.regs regHp :=
    ro1 regHp (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
  have rC1 : d0.data.regs rC = c0.data.regs regC :=
    ro1 rC (by decide) (by decide) (by decide) (by decide) (lenR_ne h13 (by decide)).symm
  have hbt := S0.bits_le_time v; have htSv := htS v; have hwf := wordsFor_le_self w (S0.bits v).length
  have hW0 : SpecG.WordsAt d0.data.mem (d0.data.regs rC) (packBits w []) := fun _ hk => by
    have h0 : wordsFor w 0 = 0 := by
      simp [wordsFor, show w ≠ 0 by omega, Nat.div_eq_of_lt (show w - 1 < w by omega)]
    have hk' : _ < wordsFor w ([] : List Bool).length := packBits_length hw [] ▸ hk
    simp [h0] at hk'
  have hMidPre : NSerPre w enc lenR hb (d0.data.regs regHp) (d0.data.regs rR) t v [] []
      (S0.bits v).length d0 :=
    ⟨⟨hw, rONE1, rZ1, rWR1, hW0, rL1, by rw [rC1]; exact fits_mono hpre.2.2 (by simp; omega)⟩,
      rfl, by rw [rHp1, rC1]; exact hpre.2.1, trivial, by rw [rHp1, m1, rR1]; exact hpre.1⟩
  have hD1 := bpt_noMem (spec := spec) (w := w) (M := M) (p := p) (nwSerPre w src lenR) hbP
    (by simp [nwSerPre, AutoTouchedMacroCore.isNoMemSimpleAll, AutoTouchedMacroCore.isNoMemSimple])
    (Pre := fun c => c = c0) (Post := fun _ c' => c' = d0) (B := fun _ => B₀) (fun c _ ec => ec ▸ rfl)
  obtain ⟨_, hM0⟩ := hS0.detBT (spec := spec) M p (o + 5) hb (d0.data.regs regHp) (d0.data.regs rR) v [] hbS
  have hM := (bpt_of_detBT hM0).mono (Pre' := fun c => c = d0) (Post' := fun _ _ => True) (B' := fun _ => B₀)
    (fun c _ ec => ec ▸ hMidPre) (fun _ _ _ _ _ _ => trivial)
    (fun c _ ec => by subst c; rw [rC1, List.length_nil, Nat.zero_add]; simp only [hB₀]; omega)
  have hE := bpt_noMem (spec := spec) (w := w) (M := M) (p := p) (nwSerPost lenR) hbE
    (by simp [nwSerPost, AutoTouchedMacroCore.isNoMemSimpleAll, AutoTouchedMacroCore.isNoMemSimple])
    (Pre := fun _ => True) (Post := fun _ _ => True) (B := fun _ => B₀) (fun _ _ _ => trivial)
  exact ((hD1.seqC hM (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ => trivial)).seqC hE
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)).len_eq (by simp [nwSerPre, nwSerPost])

/-- **`nwSerCode S0` meets `MacroWord.SerFOKT` with exact `packBits` output.** -/
theorem nwSer_serFOKT {S : Sig} {w : Nat} (hw : 0 < w)
    {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    {t : Ty S} (S0 : NSerI w enc lenR t []) (hS0 : NSerIT S0)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (src : Fin numRegs)
    (hc : BlockAt p o (nwSerCode S0 src o)) :
    SerFOKT (spec := spec) w M enc p o (5 + S0.len + 5) hb src regC lenR (SerKeepN lenR) t
      (fun v => 5 + S0.time v + 5)
      (fun n ws v => ws = packBits w (S0.bits v) ∧ n = (S0.bits v).length) :=
  nwSer_serFOKT_of hw h13 S0 hS0 M p o hb src (fun _ h => h) (fun _ => le_rfl)
    (fun _ => ⟨rfl, rfl⟩) hc

end SerI

/-! ## 4. Reader leaves (`rdFix`, `rdNat`, `rdBase`) -/

section Readers

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

/-- **`rdFix k o` touches strictly `< c.data.regs rC + (c.data.regs rSB + (fixBits k n).length) / w + 1`.** -/
theorem rdFix_blockTouched (k n o : Nat) (hk : k ≤ w) (_hn : n < 2 ^ k)
    (hb : BlockAt p o (rdFix k o)) :
    BlockTouched (spec := spec) w M p o (rdFix k o).length (RdPre w (fixBits k n))
      (fun c => c.data.regs rC + (c.data.regs rSB + (fixBits k n).length) / w + 1) := by
  have _ := hk
  let B : List (RAMInstr numRegs) :=
    rdBit rC rSB ++ [.bin .shiftLeft rT rT rI, .bin .add rN rN rT, .bin .add rI rI rONE]
  have hb' : BlockAt p o ([.const rN 0, .const rI 0, .const rD k] ++
      loopC (.eq rI rD) (o + 3) (fun _ => B)) := hb
  obtain ⟨hbr, hj, hbody⟩ := Computational.Proofs.WordRAM.Native.BitsRdAux.loopC_parts hb'.right
  refine bt_point (fun c0 _ h0 => ?_)
  obtain ⟨_, h1, _, hw, _, _⟩ := h0
  set B₀ := c0.data.regs rC + (c0.data.regs rSB + (fixBits k n).length) / w + 1 with hB₀
  simp only [fixBits_length] at hB₀
  let Inv : RAMCfg numRegs → Prop := fun c =>
    c.data.regs rC = c0.data.regs rC ∧ c.data.regs rWR = w ∧ c.data.regs rONE = 1 ∧
    c.data.regs rD = k ∧ c.data.regs rI ≤ k ∧ c.data.regs rSB = c0.data.regs rSB + c.data.regs rI
  have hBody := simple_blockPostTouched (spec := spec) (w := w) (M := M) (p := p) B hbody rfl
    (Pre := fun c => Inv c ∧ condHolds c (.eq rI rD) = false) (Post := fun _ c' => Inv c')
    (B := fun _ => B₀) (fun c _ ⟨⟨hC, hw', h1', hD, hIk, hSB⟩, hne⟩ _ => by
      have hIlt : c.data.regs rI < k := by simp [condHolds, hD] at hne; omega
      obtain ⟨_, _, hSB1, hR1⟩ := rdBit_data c h1' hw'
      have hdiv : c.data.regs rSB / w ≤ (c0.data.regs rSB + k) / w := by
        rw [hSB]; exact Nat.div_le_div_right (by omega)
      refine ⟨by
        simp only [B, execs_append]
        refine ⟨by simp [exec, hR1 rC (by decide) (by decide) (by decide), hC],
          by simp [exec, hR1 rWR (by decide) (by decide) (by decide), hw'],
          by simp [exec, hR1 rONE (by decide) (by decide) (by decide), h1'],
          by simp [exec, hR1 rD (by decide) (by decide) (by decide), hD],
          by simp [exec, RAMBinOp.eval, hR1 rI (by decide) (by decide) (by decide),
            hR1 rONE (by decide) (by decide) (by decide), h1']; omega,
          by simp [exec, RAMBinOp.eval, hSB1, hSB, hR1 rI (by decide) (by decide) (by decide),
            hR1 rONE (by decide) (by decide) (by decide), h1']; omega⟩,
        by rw [instrsTouchedBelow_append]
           exact ⟨rdBit_instrsTouchedBelow_rC hw' (by rw [hC]; simp only [hB₀]; omega),
             by simp [InstrsTouchedBelow, InstrTouchedBelow]⟩⟩)
  have hL := BlockPostTouched.loop (.eq rI rD) Inv hbr hj (fun _ _ h => h) hBody
  have hA := bpt_noMem (spec := spec) (w := w) (M := M) (p := p)
    [.const rN 0, .const rI 0, .const rD k] hb'.left rfl
    (Pre := fun c => c = c0) (Post := fun _ c' => Inv c') (B := fun _ => B₀)
    (fun c _ ec => by subst c; simp [Inv, exec, hw, h1])
  exact (hA.seqC hL (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ => trivial)).len_eq (by simp [B, rdFix])

/-- **`rdNat o` touches strictly `< c.data.regs rC + (c.data.regs rSB + (BitCodec.encode n).length) / w + 1`.** -/
theorem rdNat_blockTouched (n o : Nat) (hb : BlockAt p o (rdNat o)) :
    BlockTouched (spec := spec) w M p o (rdNat o).length (RdPre w (BitCodec.encode n))
      (fun c => c.data.regs rC + (c.data.regs rSB + (BitCodec.encode n).length) / w + 1) := by
  have henc : (BitCodec.encode n : List Bool) = encR (natToBits n) := rfl
  have hb' : BlockAt p o ((maxCode ++ [RAMInstr.const rN 0, RAMInstr.const rI 0] ++ rdBit rC rSB) ++
      (loopC (.eq rT rZ) (o + (maxCode ++ [RAMInstr.const rN 0, RAMInstr.const rI 0] ++ rdBit rC rSB).length)
        rdNatBody ++ rdBit rC rSB)) := hb
  obtain ⟨hbr, hj, hbody⟩ := Computational.Proofs.WordRAM.Native.BitsRdAux.loopC_parts hb'.right.left
  have hF : BlockAt p (o + ((maxCode ++ [RAMInstr.const rN 0, RAMInstr.const rI 0] ++ rdBit rC rSB).length +
      ((rdNatBody (o + (maxCode ++ [RAMInstr.const rN 0, RAMInstr.const rI 0] ++ rdBit rC rSB).length + 1)).length
        + 2))) (rdBit rC rSB) := by
    have := hb'.right.right; simpa [loopC, rdNatBody_length, maxCode, rdBit, Nat.add_assoc] using this
  refine bt_point (fun c0 _ h0 => ?_)
  obtain ⟨hw0, h1, hz, hw, hbits0, hfit0⟩ := h0
  have hbits : BitsAt w c0.data.mem (c0.data.regs rC) (c0.data.regs rSB) (encR (natToBits n)) := henc ▸ hbits0
  have hfit : c0.data.regs rC + c0.data.regs rSB + (2 * (natToBits n).length + 2) < 2 ^ w := by
    have := hfit0; rw [henc, encR_length] at this; exact this
  set B₀ := c0.data.regs rC + (c0.data.regs rSB + (BitCodec.encode n).length) / w + 1 with hB₀
  have hencL : (BitCodec.encode n).length = 2 * (natToBits n).length + 2 := by rw [henc, encR_length]
  obtain ⟨_, hM0, hD0, hN0, hI0, hR0⟩ := pre_data c0 hw0 h1 hw
  have h1' : (execs (maxCode ++ [RAMInstr.const rN 0, .const rI 0]) c0).data.regs rONE = 1 :=
    (hR0 rONE (by decide) (by decide) (by decide)).trans h1
  have hw' : (execs (maxCode ++ [RAMInstr.const rN 0, .const rI 0]) c0).data.regs rWR = w :=
    (hR0 rWR (by decide) (by decide) (by decide)).trans hw
  obtain ⟨hM1, hT1, hSB1, hR1⟩ := rdBit_data _ h1' hw'
  let Inv : RAMCfg numRegs → Prop := fun c =>
    ∃ k, Computational.Proofs.WordRAM.Native.BitsRdAux.NatInv w (natToBits n) c0.data k c
  have hA := simple_blockPostTouched (spec := spec) (w := w) (M := M) (p := p)
    (maxCode ++ [RAMInstr.const rN 0, .const rI 0] ++ rdBit rC rSB) hb'.left (by decide)
    (Pre := fun c => c = c0) (Post := fun _ c' => Inv c') (B := fun _ => B₀) (fun c _ ec _ => by
      subst c
      refine ⟨⟨(natToBits n).length, by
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
          exact List.ne_nil_of_length_pos hm⟩, ?_⟩
      rw [instrsTouchedBelow_append]
      refine ⟨by simp [maxCode, InstrsTouchedBelow, InstrTouchedBelow], ?_⟩
      have hC0 := hR0 rC (by decide) (by decide) (by decide)
      have hSB0 := hR0 rSB (by decide) (by decide) (by decide)
      have hdiv : c0.data.regs rSB / w ≤ (c0.data.regs rSB + (BitCodec.encode n).length) / w :=
        Nat.div_le_div_right (by omega)
      exact rdBit_instrsTouchedBelow_rC hw' (by rw [hC0, hSB0]; simp only [hB₀]; omega))
  let q := o + (maxCode ++ [RAMInstr.const rN 0, .const rI 0] ++ rdBit rC rSB).length + 1
  have hbBody : BlockAt p q (rdBit rC rSB ++ (iteC (.lt rI rWR) (q + 8)
      (fun o' => iteC (.eq rT rZ) o' (fun _ => [.copy rN rD]) (fun _ => []))
      (fun _ => [.bin .shiftLeft rT rT rI, .bin .add rN rN rT]) ++
      (.bin .add rI rI rONE :: rdBit rC rSB))) := hbody
  have hIteNM := noMem_blockTouched (spec := spec) (w := w) (M := M) (p := p)
    (iteC (.lt rI rWR) (q + 8) (fun o' => iteC (.eq rT rZ) o' (fun _ => [.copy rN rD]) (fun _ => []))
      (fun _ => [.bin .shiftLeft rT rT rI, .bin .add rN rN rT]))
    (Pre := fun c => c.data.regs rZ = 0 ∧ c.data.regs rWR = w ∧ (c.data.regs rI < w →
      c.data.regs rT * 2 ^ c.data.regs rI < 2 ^ w ∧ c.data.regs rN + c.data.regs rT * 2 ^ c.data.regs rI < 2 ^ w))
    (B := fun _ => B₀) hbBody.right.left rfl (by simp [iteC, AutoTouchedMacroCore.allNoMem, AutoTouchedMacroCore.isNoMem])
  obtain ⟨_, hI_det⟩ := natIte_det (spec := spec) (w := w) (M := M) (q + 8) hbBody.right.left
  have hI_bpt := BlockPostTouched.of_detB hI_det hIteNM
  have hBody : BlockPostTouched (spec := spec) w M p q (rdNatBody q).length
      (fun c => Inv c ∧ condHolds c (.eq rT rZ) = false) (fun _ c' => Inv c') (fun _ => B₀) := by
    refine bpt_exists_and (fun k => ?_)
    cases k with
    | zero =>
      exact BlockPostTouched.vacuous (fun _ _ ⟨⟨_, _, _, hT, _, _, _, hR⟩, hc⟩ => by
        simp [condHolds, hT, hR rZ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hz] at hc)
    | succ k =>
      obtain ⟨_, hBk0⟩ := Computational.Proofs.WordRAM.Native.BitsRdAux.natBody_det (spec := spec)
        (w := w) (M := M) (p := p) (natToBits n) c0.data q k hbody hw0 hbits hfit h1 hz hw
      have hTBk : BlockTouched (spec := spec) w M p q (rdNatBody q).length
          (Computational.Proofs.WordRAM.Native.BitsRdAux.NatInv w (natToBits n) c0.data (k + 1)) (fun _ => B₀) := by
        refine bt_point (fun d0 _ hc0' => ?_)
        obtain ⟨hj', hI0', hSB0', _, hN0', _, hM0', hR0'⟩ := hc0'
        have h1d : d0.data.regs rONE = 1 :=
          (hR0' rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1
        have hwd : d0.data.regs rWR = w :=
          (hR0' rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hw
        have hzd : d0.data.regs rZ = 0 :=
          (hR0' rZ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hz
        have hCd : d0.data.regs rC = c0.data.regs rC :=
          hR0' rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        obtain ⟨_, hT1d, hSB1d, hR1d⟩ := rdBit_data d0 h1d hwd
        have hbit : (d0.data.mem (d0.data.regs rC + d0.data.regs rSB / w)).testBit
            (d0.data.regs rSB % w) = (natToBits n)[(natToBits n).length - (k + 1)] := by
          rw [hM0', hCd, hSB0', Nat.add_assoc (c0.data.regs rSB)]
          exact bitsAt_get hbits (encR_odd (natToBits n) _ (by omega))
        rw [hbit] at hT1d
        have hRd1 := simple_blockPostTouched (spec := spec) (w := w) (M := M) (p := p)
          (rdBit rC rSB) hbBody.left rfl (Pre := fun c => c = d0)
          (Post := fun _ c' => c' = execs (rdBit rC rSB) d0) (B := fun _ => B₀) (fun c _ ec _ => by
            subst c
            have hdiv : d0.data.regs rSB / w ≤ (c0.data.regs rSB + (BitCodec.encode n).length) / w := by
              rw [hSB0', hencL]; exact Nat.div_le_div_right (by omega)
            exact ⟨rfl, rdBit_instrsTouchedBelow_rC hwd (by rw [hCd]; simp only [hB₀]; omega)⟩)
        have hAI := hRd1.seqC hI_bpt
          (Post := fun _ c2 => c2.data.regs rWR = w ∧
            c2.data.regs rSB = c0.data.regs rSB + 2 * ((natToBits n).length - (k + 1)) + 2 ∧
            c2.data.regs rC = c0.data.regs rC)
          (fun _ c₁ _ _ ec₁ => by
            subst ec₁
            refine ⟨by rw [hR1d rZ (by decide) (by decide) (by decide), hzd],
              by rw [hR1d rWR (by decide) (by decide) (by decide), hwd], fun hlt => ?_⟩
            rw [hR1d rI (by decide) (by decide) (by decide), hI0'] at hlt ⊢
            rw [hR1d rN (by decide) (by decide) (by decide), hN0', hT1d]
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
          (fun _ _ c₂ _ _ ec₁ ⟨_, hq2, _⟩ => by
            subst ec₁
            exact ⟨by rw [hq2 rWR (by decide) (by decide), hR1d rWR (by decide) (by decide) (by decide), hwd],
              by rw [hq2 rSB (by decide) (by decide), hSB1d, hSB0'],
              by rw [hq2 rC (by decide) (by decide), hR1d rC (by decide) (by decide) (by decide), hCd]⟩)
        have hTail := simple_blockPostTouched (spec := spec) (w := w) (M := M) (p := p)
          (.bin .add rI rI rONE :: rdBit rC rSB) hbBody.right.right rfl
          (Pre := fun c2 => c2.data.regs rWR = w ∧
            c2.data.regs rSB = c0.data.regs rSB + 2 * ((natToBits n).length - (k + 1)) + 2 ∧
            c2.data.regs rC = c0.data.regs rC)
          (Post := fun _ _ => True) (B := fun _ => B₀) (fun c2 _ ⟨e2, e4, e5⟩ _ => by
            have hdiv : c2.data.regs rSB / w ≤ (c0.data.regs rSB + (BitCodec.encode n).length) / w := by
              rw [e4, hencL]; exact Nat.div_le_div_right (by omega)
            exact ⟨trivial, ⟨trivial, rdBit_instrsTouchedBelow_rC (w := w) (by simp [exec, e2]) (by
              simp only [exec, set_regs, Function.update_apply, show (rC = rI) = False by decide,
                show (rSB = rI) = False by decide, ite_false, e5, hB₀]; omega)⟩⟩)
        exact (hAI.seqC hTail (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ => trivial)).len_eq rfl
      exact (BlockPostTouched.of_detB hBk0 hTBk).mono (fun _ _ h => h.1)
        (fun _ _ _ _ _ h => ⟨k, h⟩) (fun _ _ _ => le_rfl)
  have hL := BlockPostTouched.loop (.eq rT rZ) Inv hbr hj (fun _ _ h => h) hBody
  have hFin := simple_blockPostTouched (spec := spec) (w := w) (M := M) (p := p)
    (rdBit rC rSB) hF rfl (Pre := fun c => Inv c ∧ condHolds c (.eq rT rZ) = true)
    (Post := fun _ _ => True) (B := fun _ => B₀) (fun d _ ⟨⟨k, hk⟩, hcond⟩ _ => by
      cases k with
      | succ k =>
        obtain ⟨_, _, _, hT, _, _, _, hR⟩ := hk
        simp [condHolds, hT, hR rZ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hz] at hcond
      | zero =>
        obtain ⟨_, _, hSB, _, _, _, _, hR⟩ := hk
        have hwd := (hR rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hw
        have hCd := hR rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        have hdiv : d.data.regs rSB / w ≤ (c0.data.regs rSB + (BitCodec.encode n).length) / w := by
          rw [hSB, hencL]; exact Nat.div_le_div_right (by omega)
        exact ⟨trivial, rdBit_instrsTouchedBelow_rC hwd (by rw [hCd]; simp only [hB₀]; omega)⟩)
  exact ((hA.seqC hL (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)).seqC hFin
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ => trivial)).len_eq
    (by rw [rdNat_length]; simp [maxCode, rdBit, rdNatBody_length])

section RdBase

variable {T : List Bool} {d : RAMData numRegs}

theorem step_detBT (hE : Env w T d) (f : Bool) (n : Nat) (x : Bool) (hx : T[n]? = some x)
    (o o2 : Nat) (ho2 : o2 = o + 8 + (if f then 1 else 0))
    (hb : BlockAt p o (rdBit rC rSB ++ (midL f ++ putD o2))) :
    ∃ g, DetBT (spec := spec) w M p o (rdBit rC rSB ++ (midL f ++ putD o2)).length
      (CpSt w T d n) g
      (fun c c' => CpSt w T d (n + 1) c' ∧
        c'.data.regs rN = if f then (if x then 1 else 0) else c.data.regs rN)
      (8 + (if f then 1 else 0) + 12)
      (fun _ => d.regs regHp + (1 + wordsFor w T.length)) := by
  obtain ⟨g0, hg0⟩ := step_det (spec := spec) (M := M) (p := p) hE f n x hx o o2 ho2 hb
  subst ho2
  obtain ⟨hnT, -⟩ := List.getElem?_eq_some_iff.mp hx
  have hlen : (rdBit rC rSB ++ midL f).length = 8 + (if f then 1 else 0) := by cases f <;> rfl
  have hb2 : BlockAt p o ((rdBit rC rSB ++ midL f) ++ putD (o + 8 + if f then 1 else 0)) := by
    rw [List.append_assoc]; exact hb
  have hPb : BlockAt p (o + 8 + if f then 1 else 0) (putD (o + 8 + if f then 1 else 0)) := by
    have := hb2.right; rwa [hlen, ← Nat.add_assoc] at this
  set B₀ := d.regs regHp + (1 + wordsFor w T.length) with hB₀
  have hA := detBT_straight (spec := spec) (w := w) (M := M) (p := p) (rdBit rC rSB ++ midL f) o
    (Pre := CpSt w T d n) (B := fun _ => B₀) hb2.left
    (fun _ hc => (rd_mid hE f hx hc).1)
    (fun c hc => by
      obtain ⟨_, _, hw, hC, _⟩ := cp_regs hE hc
      have hbelow := hE.below
      have hdiv : (d.regs rSB + n) / w ≤ (d.regs rSB + T.length) / w :=
        Nat.div_le_div_right (by omega)
      rw [instrsTouchedBelow_append]
      refine ⟨rdBit_instrsTouchedBelow_rC hw (by rw [hC, hc.2.2.1]; simp only [hB₀]; omega), ?_⟩
      cases f <;> simp [midL, InstrsTouchedBelow, InstrTouchedBelow])
  obtain ⟨_, hP⟩ := putBit_detBT (spec := spec) (w := w) (M := M) (p := p) regHp rI true
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ _ hPb
  have e : o + 8 + (if f then 1 else 0) = o + (rdBit rC rSB ++ midL f).length := by
    rw [hlen]; omega
  rw [e] at hP
  have hAP := detBT_seq hA hP
    (fun _ _ hc _ => ⟨_, _, pb_pre hE f hx hc⟩)
    (fun _ _ _ => le_rfl)
    (fun c _ hc _ => by
      have hp_pb := pb_pre hE f hx hc
      obtain ⟨-, -, -, -, -, hR⟩ := rd_mid hE f hx hc
      obtain ⟨_, _, _, _, hH⟩ := cp_regs hE hc
      have hlt : (T.take n).length = n := by rw [List.length_take]; omega
      rw [hR regHp (by decide) (by decide) (by decide) (by decide), hH, hp_pb.len, hlt]
      simp only [↓reduceIte, hB₀]
      have hwf : wordsFor w (n + 1) ≤ wordsFor w T.length := wordsFor_mono (by omega)
      omega)
  exact ⟨g0, DetBT.of_detB_blockTouched hg0
    (DetBT.len_eq hAP (by simp [putD, putBit_length]; omega)).toBlockTouched⟩

theorem cpN_detBT (hE : Env w T d) (n k : Nat) (hk : n + k ≤ T.length) (o : Nat)
    (hb : BlockAt p o (cpN o)) :
    ∃ g, DetBT (spec := spec) w M p o (cpN o).length
      (fun c => CpSt w T d n c ∧ c.data.regs rN = k) g
      (fun _ c' => CpSt w T d (n + k) c') (k * 23 + 1)
      (fun _ => d.regs regHp + (1 + wordsFor w T.length)) := by
  obtain ⟨g0, hg0⟩ := cpN_det (spec := spec) (M := M) (p := p) hE n k hk o hb
  have hb' : BlockAt p o (loopC (.eq rN rZ) o
      (fun o' => cpBit o' ++ [RAMInstr.bin RAMBinOp.sub rN rN rONE])) := hb
  obtain ⟨hbr, hj, hbody⟩ := Computational.Proofs.WordRAM.Native.BitsRdAux.loopC_parts hb'
  set B₀ := d.regs regHp + (1 + wordsFor w T.length)
  let Inv : RAMCfg numRegs → Prop := fun c => ∃ j ≤ k, CpSt w T d (n + k - j) c ∧ c.data.regs rN = j
  have hBody : BlockPostTouched (spec := spec) w M p (o + 1)
      (cpBit (o + 1) ++ [RAMInstr.bin RAMBinOp.sub rN rN rONE]).length
      (fun c => Inv c ∧ condHolds c (.eq rN rZ) = false) (fun _ c' => Inv c') (fun _ => B₀) := by
    refine bpt_exists_and (fun j => ?_)
    cases j with
    | zero =>
      exact BlockPostTouched.vacuous (fun _ _ ⟨⟨_, hc, hN⟩, hne⟩ => by
        simp [condHolds, hN, (cp_regs hE hc).2.1] at hne)
    | succ j =>
      by_cases hj1 : j + 1 ≤ k
      swap
      · exact BlockPostTouched.vacuous (fun _ _ ⟨h, _⟩ => hj1 h.1)
      have hm : n + k - (j + 1) < T.length := by omega
      obtain ⟨_, hS⟩ := step_detBT (spec := spec) (M := M) (p := p) hE false (n + k - (j + 1)) _
        (List.getElem?_eq_getElem hm) (o + 1) (o + 1 + 8) (by simp) hbody.left
      have hC := bpt_noMem (spec := spec) (w := w) (M := M) (p := p)
        [RAMInstr.bin RAMBinOp.sub rN rN rONE] hbody.right (by decide)
        (Pre := fun c1 => CpSt w T d (n + k - (j + 1) + 1) c1 ∧ c1.data.regs rN = j + 1)
        (Post := fun _ c' => Inv c') (B := fun _ => B₀) (fun c1 _ ⟨hc1, hN1⟩ => by
          have h1 := (cp_regs hE hc1).1
          refine ⟨j, by omega, ?_, by simp [exec, RAMBinOp.eval, hN1, h1]⟩
          rw [show n + k - j = n + k - (j + 1) + 1 by omega]
          exact cp_congr hc1 (by simp [exec]) (fun i hi => by simp [exec, hi]))
      exact (((bpt_of_detBT hS).mono (Pre' := fun c => (j + 1 ≤ k ∧ CpSt w T d (n + k - (j + 1)) c ∧
        c.data.regs rN = j + 1) ∧ condHolds c (.eq rN rZ) = false)
        (fun _ _ h => h.1.2.1) (fun _ _ _ ⟨⟨_, _, hN⟩, _⟩ _ ⟨_, hc1, hN1⟩ =>
          ⟨hc1, by simpa using hN1.trans hN⟩) (fun _ _ _ => le_rfl)).seqC hC
        (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)).len_eq
        (by simp [cpBit_length, midL, putD, putBit_length])
  have hL := (BlockPostTouched.loop (.eq rN rZ) Inv hbr hj (fun _ _ h => h) hBody).mono
    (Pre' := fun c => CpSt w T d n c ∧ c.data.regs rN = k) (Post' := fun _ _ => True)
    (fun _ _ h => ⟨k, le_rfl, by rw [Nat.add_sub_cancel]; exact h.1, h.2⟩)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ => le_rfl)
  exact ⟨g0, DetBT.of_detB_blockTouched hg0
    (hL.len_eq (by simp [cpN_length, cpBit_length])).toBlockTouched⟩

theorem cpFrame_detBT (hE : Env w T d) : ∀ (fr : Frame) (o n : Nat) (b S : List Bool),
    n ≤ T.length → fr.OK b → T.drop n = b ++ S → BlockAt p o (cpFrame fr o) →
    ∃ g, DetBT (spec := spec) w M p o (cpFrame fr o).length (CpSt w T d n) g
      (fun _ c' => CpSt w T d (n + b.length) c')
      (64 * (b.length + Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size fr))
      (fun _ => d.regs regHp + (1 + wordsFor w T.length))
  | .fixed k, o, n, b, S, _, hok, hT, hb => by
      obtain ⟨g0, hg0⟩ := cpFrame_det (spec := spec) (M := M) (p := p) hE (.fixed k) o n b S
        (by have := congrArg List.length hT; simp at this; omega) hok hT hb
      have hk : b.length = k := hok
      have hlen : n + k ≤ T.length := by have := congrArg List.length hT; simp at this; omega
      have hb' : BlockAt p o ([RAMInstr.const rN k] ++ cpN (o + 1)) := hb
      set B₀ := d.regs regHp + (1 + wordsFor w T.length)
      obtain ⟨_, hN⟩ := cpN_detBT (spec := spec) (M := M) (p := p) hE n k hlen (o + 1) hb'.right
      have hA := bpt_noMem (spec := spec) (w := w) (M := M) (p := p) [RAMInstr.const rN k] hb'.left
        rfl (Pre := CpSt w T d n) (Post := fun _ c' => CpSt w T d n c' ∧ c'.data.regs rN = k)
        (B := fun _ => B₀) (fun _ _ hc => ⟨cp_congr hc (by simp [exec]) (fun i hi => by simp [exec, hi]),
          by simp [exec]⟩)
      exact ⟨g0, DetBT.of_detB_blockTouched hg0
        ((hA.seqC (bpt_of_detBT hN) (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ => trivial)).len_eq
          (by simp [cpFrame]; omega)).toBlockTouched⟩
  | .listFixed k, o, n, b, S, hn, hok, hT, hb => by
      obtain ⟨g0, hg0⟩ := cpFrame_det (spec := spec) (M := M) (p := p) hE (.listFixed k) o n b S hn hok hT hb
      obtain ⟨cs, hcs, rfl⟩ := hok
      have hb' : BlockAt p o ((rdBit rC rSB ++ (midL true ++ putD (o + 9))) ++
          loopC (.eq rN rZ) (o + (rdBit rC rSB ++ (midL true ++ putD (o + 9))).length)
            (fun o' => ([RAMInstr.const rN k] ++ cpN (o' + 1)) ++
              (rdBit rC rSB ++ (midL true ++ putD (o' + 1 + (cpN (o' + 1)).length + 9))))) := hb
      rw [encList_split] at hT; obtain ⟨hx0, hT1⟩ := drop_cons_step hT
      set B₀ := d.regs regHp + (1 + wordsFor w T.length)
      obtain ⟨_, hF⟩ := step_detBT (spec := spec) (M := M) (p := p) hE true n _ hx0 o (o + 9) (by simp) hb'.left
      obtain ⟨hbr, hj, hbody⟩ := Computational.Proofs.WordRAM.Native.BitsRdAux.loopC_parts hb'.right
      let Inv : RAMCfg numRegs → Prop := fun c => ∃ m cs2,
        (∀ u ∈ cs2, u.length = k) ∧ T.drop m = tailEnc cs2 ++ S ∧
        CpSt w T d m c ∧ c.data.regs rN = (if cs2.isEmpty then 0 else 1)
      let q0 := o + (rdBit rC rSB ++ (midL true ++ putD (o + 9))).length + 1
      have hBody : BlockPostTouched (spec := spec) w M p q0
          (([RAMInstr.const rN k] ++ cpN (q0 + 1)) ++
            (rdBit rC rSB ++ (midL true ++ putD (q0 + 1 + (cpN (q0 + 1)).length + 9)))).length
          (fun c => Inv c ∧ condHolds c (.eq rN rZ) = false) (fun _ c' => Inv c') (fun _ => B₀) := by
        refine bpt_exists_and (fun m => bpt_exists_and (fun cs2 => ?_))
        cases cs2 with
        | nil =>
          exact BlockPostTouched.vacuous (fun _ _ ⟨⟨_, _, hc, hN⟩, hne⟩ => by
            simp [condHolds, hN, (cp_regs hE hc).2.1] at hne)
        | cons u t =>
          intro T' c c' hpc ⟨⟨hall, hTm, hc, hN⟩, hne⟩ hrun
          have hu : u.length = k := hall u (by simp)
          have hall' : ∀ v ∈ t, v.length = k := fun v hv => hall v (by simp [hv])
          have hTm' : T.drop m = u ++ (encList id t ++ S) := by rw [hTm]; simp [tailEnc]
          have hTk := drop_append_step hTm'; rw [hu, encList_split] at hTk
          obtain ⟨hx1, hT2⟩ := drop_cons_step hTk
          have hne_enc : 1 ≤ (encList id t).length := by cases t <;> simp [encList]
          have hmk : m + k ≤ T.length := by
            have := congrArg List.length hTm'; simp at this; omega
          have hB : BlockAt p (o + (rdBit rC rSB ++ (midL true ++ putD (o + 9))).length + 1)
              ([RAMInstr.const rN k] ++ (cpN (o + (rdBit rC rSB ++ (midL true ++
                putD (o + 9))).length + 1 + 1) ++ (rdBit rC rSB ++ (midL true ++
                putD (o + (rdBit rC rSB ++ (midL true ++ putD (o + 9))).length + 1 + 1 +
                  (cpN (o + (rdBit rC rSB ++ (midL true ++
                    putD (o + 9))).length + 1 + 1)).length + 9))))) := by
            rw [← List.append_assoc]; exact hbody
          obtain ⟨_, hN'⟩ := cpN_detBT (spec := spec) (M := M) (p := p) hE m k hmk _ hB.right.left
          obtain ⟨_, hS⟩ := step_detBT (spec := spec) (M := M) (p := p) hE true (m + k) _ hx1 _ _
            (by simp) hB.right.right
          have hA := bpt_noMem (spec := spec) (w := w) (M := M) (p := p) [RAMInstr.const rN k] hB.left
            rfl (Pre := CpSt w T d m) (Post := fun _ c' => CpSt w T d m c' ∧ c'.data.regs rN = k)
            (B := fun _ => B₀) (fun _ _ hc0 => ⟨cp_congr hc0 (by simp [exec]) (fun i hi => by simp [exec, hi]),
              by simp [exec]⟩)
          have hNS := (bpt_of_detBT hN').seqC (bpt_of_detBT hS) (Post := fun _ c' => Inv c')
            (fun _ _ _ _ h => h.2)
            (fun _ _ _ _ _ _ ⟨_, hc3, hN3⟩ => ⟨m + k + 1, t, hall', hT2, hc3, by rw [hN3]; cases t <;> simp⟩)
          exact ((hA.seqC hNS (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)).len_eq
            (by simp [midL, cpN_length, putD, putBit_length])) T' c c' hpc hc hrun
      have hL := BlockPostTouched.loop (.eq rN rZ) Inv hbr hj (fun _ _ h => h) hBody
      exact ⟨g0, DetBT.of_detB_blockTouched hg0
        (((bpt_of_detBT hF).seqC hL
          (fun _ _ _ _ ⟨_, hc1, hN1⟩ => ⟨n + 1, cs, hcs, hT1, hc1, by rw [hN1]; cases cs <;> simp⟩)
          (fun _ _ _ _ _ _ _ => trivial)).len_eq
          (by simp [cpFrame, midL, cpN_length, putD, putBit_length])).toBlockTouched⟩
  | .seq f g, o, n, b, S, hn, hok, hT, hb => by
      obtain ⟨g0, hg0⟩ := cpFrame_det (spec := spec) (M := M) (p := p) hE (.seq f g) o n b S hn hok hT hb
      obtain ⟨b1, b2, rfl, h1, h2⟩ := hok
      have hb' : BlockAt p o (cpFrame f o ++ cpFrame g (o + (cpFrame f o).length)) := hb
      obtain ⟨_, hd1⟩ := cpFrame_detBT hE f o n b1 (b2 ++ S) hn h1 (by rw [hT, List.append_assoc]) hb'.left
      obtain ⟨_, hd2⟩ := cpFrame_detBT hE g _ (n + b1.length) b2 S
        (by have := congrArg List.length hT; simp at this; omega) h2
        (drop_append_step (by rw [hT, List.append_assoc])) hb'.right
      exact ⟨g0, DetBT.of_detB_blockTouched hg0
        (((bpt_of_detBT hd1).seqC (bpt_of_detBT hd2) (fun _ _ _ _ h => h.2)
          (fun _ _ _ _ _ _ _ => trivial)).len_eq (by simp [cpFrame])).toBlockTouched⟩

end RdBase

/-- **`rdBase fr o` touches strictly `< c.data.regs regHp + (1 + wordsFor w bs.length)`.** -/
theorem rdBase_blockTouched (fr : Frame) (bs : List Bool) (o : Nat) (hok : fr.OK bs)
    (hb : BlockAt p o (rdBase fr o)) :
    BlockTouched (spec := spec) w M p o (rdBase fr o).length
      (fun c => RdPre w bs c ∧ BasePre w bs c)
      (fun c => c.data.regs regHp + (1 + wordsFor w bs.length)) := by
  have hb' : BlockAt p o ([RAMInstr.const rI 0] ++ (cpFrame fr (o + 1) ++ baseFin)) := hb
  refine bt_point (fun c0 _ ⟨⟨hw0, h1, hz, hw, hbits, hfit⟩, ⟨hbelow, hbfit⟩⟩ => ?_)
  have hE : Env w bs c0.data := ⟨hw0, h1, hz, hw, hbits, hfit, hbelow, hbfit⟩
  set B₀ := c0.data.regs regHp + (1 + wordsFor w bs.length) with hB₀
  obtain ⟨_, hFd⟩ := cpFrame_detBT (spec := spec) (M := M) (p := p) hE fr (o + 1) 0 bs []
    (Nat.zero_le _) hok (by simp) hb'.right.left
  have hA := bpt_noMem (spec := spec) (w := w) (M := M) (p := p) [RAMInstr.const rI 0] hb'.left
    (by decide) (Pre := fun c => c = c0) (Post := fun _ c' => CpSt w bs c0.data 0 c') (B := fun _ => B₀)
    (fun c _ ec => by
      subst c
      exact ⟨Nat.zero_le _, by simp [exec], by simp [exec],
        by simp [exec, Computational.Proofs.WordRAM.Native.BitsRdBase.packBits_nil,
          Computational.Proofs.WordRAM.Native.BitsRdBase.writeWords_nil],
        fun i _ _ e _ _ _ => by simp [exec, e]⟩)
  have hC := simple_blockPostTouched (spec := spec) (w := w) (M := M) (p := p) baseFin hb'.right.right rfl
    (Pre := CpSt w bs c0.data (0 + bs.length)) (Post := fun _ _ => True) (B := fun _ => B₀)
    (fun c _ hq _ => by
      rw [Nat.zero_add] at hq
      obtain ⟨_, -, _, -, hH⟩ := cp_regs hE hq
      exact ⟨trivial, by simp +decide [baseFin, InstrsTouchedBelow, InstrTouchedBelow, hH]; simp only [hB₀]; omega⟩)
  exact (hA.seqC ((bpt_of_detBT hFd).seqC hC (fun _ _ _ _ h => h.2) (fun _ _ _ _ _ _ _ => trivial))
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ => trivial)).len_eq (by simp [rdBase, baseFin]; omega)

end Readers

/-! ## 5. Native deserializers (`NDesIT`, `NTagIT`, `ndes_t`, `DesFOKNT`) -/

section Des

variable {S : Sig}

/-- Touched-address sidecar predicate for a native layout deserializer `D : NDesI w enc L`:
every newly touched word lies strictly below `c.data.regs regHp + D.alloc v` (including the write
to `mem[rR]`, since `c.data.regs rR < c.data.regs regHp` in `NDesPre`). -/
@[expose] def NDesIT {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    {L : Lay t} (D : NDesI w enc L) : Prop :=
  ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o : Nat) (v : t.denote), LayOK enc L v → ValFitsW w enc t v → BlockAt p o (D.code o) →
    BlockTouched (spec := spec) w M p o D.len
      (NDesPre w (layEnc enc L v) (D.alloc v))
      (fun c => c.data.regs regHp + D.alloc v)

/-- Touched-address sidecar predicate for a native tag-chain walker `B : NTagI w enc T`. -/
@[expose] def NTagIT {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    {T : TagLay t} (B : NTagI w enc T) : Prop :=
  ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o : Nat) (v : t.denote), TagOK enc T v → ValFitsW w enc t v → BlockAt p o (B.code o) →
    BlockTouched (spec := spec) w M p o B.len
      (fun c => NDesPre w (tagPay enc T v) (B.alloc v) c ∧ c.data.regs rD = T.idx v ∧
        Fits w (T.idx v))
      (fun c => c.data.regs regHp + B.alloc v)

theorem NDesIT.detBT {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    {L : Lay t} {D : NDesI w enc L} (hD : NDesIT D)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o : Nat) (v : t.denote) (hl : LayOK enc L v) (hv : ValFitsW w enc t v)
    (hc : BlockAt p o (D.code o)) :
    ∃ g, DetBT (spec := spec) w M p o D.len
      (NDesPre w (layEnc enc L v) (D.alloc v)) g
      (NDesPost w enc t v (layEnc enc L v) (D.alloc v)) (D.time v)
      (fun c => c.data.regs regHp + D.alloc v) := by
  obtain ⟨g, hg⟩ := D.ok (spec := spec) M p o v hl hv hc
  exact ⟨g, DetBT.of_detB_blockTouched hg (hD M p o v hl hv hc)⟩

theorem NTagIT.detBT {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    {T : TagLay t} {B : NTagI w enc T} (hB : NTagIT B)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o : Nat) (v : t.denote) (hl : TagOK enc T v) (hv : ValFitsW w enc t v)
    (hc : BlockAt p o (B.code o)) :
    ∃ g, DetBT (spec := spec) w M p o B.len
      (fun c => NDesPre w (tagPay enc T v) (B.alloc v) c ∧ c.data.regs rD = T.idx v ∧
        Fits w (T.idx v)) g
      (NDesPost w enc t v (tagPay enc T v) (B.alloc v)) (B.time v)
      (fun c => c.data.regs regHp + B.alloc v) := by
  obtain ⟨g, hg⟩ := B.ok (spec := spec) M p o v hl hv hc
  exact ⟨g, DetBT.of_detB_blockTouched hg (hB M p o v hl hv hc)⟩

section LeavesAndNodes

variable {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}

theorem leaf_blockTouched {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    {t : Ty S} (v : t.denote) (bs : List Bool) (n tR lr : Nat) (k : Fin numRegs)
    (R : List (RAMInstr numRegs)) (hlr : R.length = lr) (o : Nat)
    {gR : RAMCfg numRegs → RAMCfg numRegs}
    (hR : DetBT (spec := spec) w M p o lr (NDesPre w bs n) gR (LeafQ w enc t v bs n k) tR
      (fun c => c.data.regs regHp + n))
    (hc : BlockAt p o (R ++ [.store rR k])) :
    BlockTouched (spec := spec) w M p o (lr + 1) (NDesPre w bs n)
      (fun c => c.data.regs regHp + n) := by
  obtain ⟨-, hS⟩ := blockAt_app hc hlr
  have hD := detBT_straight (spec := spec) (w := w) (M := M) (p := p) [.store rR k] _
    (Pre := fun d => d.data.regs rR < d.data.regs regHp)
    (B := fun d => d.data.regs regHp) hS
    (fun _ _ => by simp [SafeAll, Safe])
    (fun _ hlt => by simp [InstrsTouchedBelow, InstrTouchedBelow, hlt])
  have hRD := detBT_seq hR hD
    (fun c _ hpre ⟨hHp, _, _, _, hRegs⟩ => by
      rw [hRegs rR (by decide) (by decide), hHp]; have := hpre.Rhp; omega)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ ⟨hHp, _⟩ => by rw [hHp])
  exact hRD.toBlockTouched

theorem ndesUnit_t : NDesIT (ndesUnit (S := S) w enc) := by
  intro ι spec _ _ M p o v _ _ hc
  have h0 := DetBT.len_eq ((detBT_straight (spec := spec) (w := w) (M := M) (p := p) [] o
    (Pre := NDesPre w [] 0) (B := fun c => c.data.regs regHp + 0)
    (blockAt_app hc rfl).1 (fun _ _ => trivial) (fun _ _ => trivial)).mono
    (Q' := LeafQ w enc .unit v [] 0 rZ)
    (fun _ h => h)
    (fun c _ hpre _ => ⟨by simp, by simp, hpre.zero, fun _ _ => rfl, fun _ _ _ => rfl⟩)
    (fun _ _ _ => le_rfl) le_rfl) (rfl : _ = 0)
  simpa [ndesUnit, Computational.Proofs.WordRAM.Native.DesI.layEnc_unit] using leaf_blockTouched v [] 0 0 0 rZ [] rfl o h0 hc

theorem ndesBool_t (hw : 0 < w) : NDesIT (ndesBool (S := S) w enc hw (rdAll w)) := by
  intro ι spec _ _ M p o v _ _ hc
  have hb := (blockAt_app hc (rdFix_length 1 o)).1
  obtain ⟨g, hg0⟩ := rdFixOK (spec := spec) (w := w) (M := M) (p := p) 1 (if v then 1 else 0) o
    hw (by cases v <;> decide) hb
  have hg := DetBT.of_detB_blockTouched hg0
    (rdFix_blockTouched (spec := spec) (w := w) (M := M) (p := p) 1 (if v then 1 else 0) o
      hw (by cases v <;> decide) hb)
  rw [fixBits_one_bool, rdFix_length] at hg
  have hg' := hg.mono (Pre' := NDesPre w [v] 0)
    (Q' := LeafQ w enc .bool v [v] 0 rN)
    (B' := fun c => c.data.regs regHp + 0)
    (fun _ h => rdPre_of h)
    (fun c _ _ hq => Computational.Proofs.WordRAM.Native.DesI.leafQ_of_rd v [v] _ (fun _ _ _ => rfl) c _ hq)
    (fun _ _ hpre => by have := hpre.sR; have := hpre.Rhp; omega) le_rfl
  simpa [ndesBool, Computational.Proofs.WordRAM.Native.DesI.layEnc_bool] using
    leaf_blockTouched v [v] 0 _ 16 rN _ (rdFix_length 1 o) o hg' hc

theorem ndesNat_t : NDesIT (ndesNat (S := S) w enc (rdAll w)) := by
  intro ι spec _ _ M p o v _ hv hc
  have hb := (blockAt_app hc (rdNat_length o)).1
  obtain ⟨g, hg0⟩ := rdNatOK (spec := spec) (w := w) (M := M) (p := p) o v hb
  have hg := DetBT.of_detB_blockTouched hg0
    (rdNat_blockTouched (spec := spec) (w := w) (M := M) (p := p) v o hb)
  have hv' : (v : Nat) < 2 ^ w := hv
  have hmin : min (v : Nat) (2 ^ w - 1) = v := Nat.min_eq_left (Nat.le_sub_one_of_lt hv')
  rw [rdNat_length, hmin] at hg
  have hg' := hg.mono (Pre' := NDesPre w (BitCodec.encode (v : Nat)) 0)
    (Q' := LeafQ w enc .nat v (BitCodec.encode (v : Nat)) 0 rN)
    (B' := fun c => c.data.regs regHp + 0)
    (fun _ h => rdPre_of h)
    (fun c _ _ hq => Computational.Proofs.WordRAM.Native.DesI.leafQ_of_rd v _ _ (fun _ _ _ => ⟨rfl, hv⟩) c _ hq)
    (fun _ _ hpre => by have := hpre.sR; have := hpre.Rhp; omega) le_rfl
  simpa [ndesNat, Computational.Proofs.WordRAM.Native.DesI.layEnc_nat] using
    leaf_blockTouched v _ 0 _ 48 rN _ (rdNat_length o) o hg' hc

theorem ndesFix_t (k : Nat) (hk : k ≤ w) : NDesIT (ndesFix (S := S) w enc k hk (rdAll w)) := by
  intro ι spec _ _ M p o v hl hv hc
  have hb := (blockAt_app hc (rdFix_length k o)).1
  obtain ⟨g, hg0⟩ := rdFixOK (spec := spec) (w := w) (M := M) (p := p) k v o hk
    (Computational.Proofs.WordRAM.Native.DesI.layOK_natFix hl) hb
  have hg := DetBT.of_detB_blockTouched hg0
    (rdFix_blockTouched (spec := spec) (w := w) (M := M) (p := p) k v o hk
      (Computational.Proofs.WordRAM.Native.DesI.layOK_natFix hl) hb)
  rw [rdFix_length] at hg
  have hg' := hg.mono (Pre' := NDesPre w (fixBits k v) 0)
    (Q' := LeafQ w enc .nat v (fixBits k v) 0 rN)
    (B' := fun c => c.data.regs regHp + 0)
    (fun _ h => rdPre_of h)
    (fun c _ _ hq => Computational.Proofs.WordRAM.Native.DesI.leafQ_of_rd v _ _ (fun _ _ _ => ⟨rfl, hv⟩) c _ hq)
    (fun _ _ hpre => by have := hpre.sR; have := hpre.Rhp; omega) le_rfl
  simpa [ndesFix, Computational.Proofs.WordRAM.Native.DesI.layEnc_natFix] using
    leaf_blockTouched v _ 0 _ 16 rN _ (rdFix_length k o) o hg' hc

theorem ndesBase_t (b : S.Base) (fr : Frame) :
    NDesIT (ndesBase (S := S) w enc b fr (rdAll w)) := by
  intro ι spec _ _ M p o v hl hv hc
  have hb := (blockAt_app hc (rdBase_length fr o)).1
  obtain ⟨g, hg0⟩ := rdBaseOK (spec := spec) (w := w) (M := M) (p := p) fr (enc b v) o
    (Computational.Proofs.WordRAM.Native.DesI.layOK_base hl) hb
  have hg := DetBT.of_detB_blockTouched hg0
    (rdBase_blockTouched (spec := spec) (w := w) (M := M) (p := p) fr (enc b v) o
      (Computational.Proofs.WordRAM.Native.DesI.layOK_base hl) hb)
  rw [rdBase_length] at hg
  have hg' := hg.mono (Pre' := NDesPre w (enc b v) (1 + wordsFor w (enc b v).length))
    (Q' := LeafQ w enc (.base b) v (enc b v) (1 + wordsFor w (enc b v).length) rN)
    (B' := fun c => c.data.regs regHp + (1 + wordsFor w (enc b v).length))
    (fun _ h => ⟨rdPre_of h, ⟨lt_trans h.sR h.Rhp, fits_mono h.fitH (by omega)⟩⟩)
    (fun c _ hpre ⟨hN, hHp, hBlob, hMem, hSB, hRegs⟩ => by
      have hpos : 0 < c.data.regs regHp := by have := hpre.Rhp; omega
      refine ⟨by rw [hHp]; omega, hSB, ?_, fun a ha => hMem a (by omega), fun i hi hh => ?_⟩
      · rw [hN]
        exact ⟨hpos, hv, by
          have e : c.data.regs regHp + (1 + wordsFor w (enc b v).length) =
              c.data.regs regHp + 1 + wordsFor w (enc b v).length := by omega
          rw [e]; exact hBlob⟩
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := nscr_ne hi
        exact hRegs i h1 h2 h3 h4 h5 h6 hh)
    (fun _ _ _ => le_rfl) le_rfl
  simpa [ndesBase, Computational.Proofs.WordRAM.Native.DesI.layEnc_base] using
    leaf_blockTouched v (enc b v) (1 + wordsFor w (enc b v).length) _ _ rN _ (rdBase_length fr o) o
      hg' hc

theorem ndesProd_t {t u : Ty S} {L1 : Lay t} {L2 : Lay u} {A : NDesI w enc L1}
    {B : NDesI w enc L2} (hA : NDesIT A) (hB : NDesIT B) :
    NDesIT (ndesProd A B) := by
  intro ι spec _ _ M p o v hl hv hc
  obtain ⟨hl1, hl2⟩ := Computational.Proofs.WordRAM.Native.DesComb.layOK_prod hl
  obtain ⟨hP1, hrest⟩ := blockAt_app hc (by rfl : desProdP1.length = 6)
  obtain ⟨hAc, hrest⟩ := blockAt_app hrest (A.code_length _)
  obtain ⟨hP2, hrest⟩ := blockAt_app hrest (by rfl : desProdP2.length = 1)
  obtain ⟨hBc, hP3⟩ := blockAt_app hrest (B.code_length _)
  obtain ⟨gA, hAd⟩ := hA.detBT (spec := spec) M p (o + 6) v.1 hl1 hv.1 hAc
  obtain ⟨gB, hBd⟩ := hB.detBT (spec := spec) M p (o + 6 + A.len + 1) v.2 hl2 hv.2 hBc
  set bs1 := layEnc enc L1 v.1; set bs2 := layEnc enc L2 v.2
  set n1 := A.alloc v.1; set n2 := B.alloc v.2
  have hP : BlockTouched (spec := spec) w M p o (6 + (A.len + (1 + (B.len + 2))))
      (NDesPre w (bs1 ++ bs2) (3 + n1 + n2)) (fun c => c.data.regs regHp + (3 + n1 + n2)) := by
    refine bt_point (fun c0 hpc hpre => ?_)
    set B₀ := c0.data.regs regHp + (3 + n1 + n2) with hB₀
    obtain ⟨hw, h1, h0, hwr, hbits, hsR, hRhp, hfitS, hfitH⟩ := hpre
    obtain ⟨hb1, hb2⟩ := Computational.Proofs.WordRAM.Native.Bits.bitsAt_append.mp hbits
    simp only [List.length_append] at hsR hfitS hfitH
    have hdiv1 : (c0.data.regs rSB + bs1.length) / w ≤
        (c0.data.regs rSB + (bs1.length + bs2.length)) / w := Nat.div_le_div_right (by omega)
    set c1 := execs desProdP1 c0 with hc1
    obtain ⟨m1, r1R, r1Hp, r1o⟩ := desProdP1_facts c0 h1
    have hD1 := simple_blockPostTouched (spec := spec) (w := w) (M := M) (p := p) desProdP1 hP1 rfl
      (Pre := fun c => c = c0) (Post := fun _ c' => c' = c1) (B := fun _ => B₀) (fun c _ ec _ => by
        subst c
        exact ⟨rfl, by simp +decide [desProdP1, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
          RAMBinOp.eval, h1]; simp only [hB₀]; omega⟩)
    have hpc1 : c1.pc = o + 6 := by rw [hc1, execs_pc, hpc]; rfl
    have r1o' : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp → c1.data.regs i = c0.data.regs i :=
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
    set c2 := gA c1 with hc2
    obtain ⟨hpc2, ⟨⟨hpA, sbA, _, memA, regsA⟩, _⟩, -⟩ := hAd.facts hpc1 hpreA
    rw [r1Hp] at hpA memA; rw [r1R] at memA; rw [r1SB] at sbA
    have hA1 := (bpt_of_detBT hAd).mono (Pre' := fun c => c = c1) (Post' := fun _ c' => c' = c2)
      (B' := fun _ => B₀) (fun c _ ec => ec ▸ hpreA) (fun _ _ _ ec _ ⟨ec2, _⟩ => ec2.trans (by rw [ec]))
      (fun c _ ec => by subst c; rw [r1Hp]; simp only [hB₀]; omega)
    have r2o : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp → c2.data.regs i = c0.data.regs i :=
      fun i hi hR hh => by rw [hc2, regsA i hi hh, r1o' i hi hR hh]
    have r2R : c2.data.regs rR = c0.data.regs regHp := by rw [hc2, regsA rR (by decide) (by decide), r1R]
    have c2ONE : c2.data.regs rONE = 1 := (r2o rONE (by decide) (by decide) (by decide)).trans h1
    set c3 := execs desProdP2 c2 with hc3
    obtain ⟨m3, r3R, r3o⟩ := desProdP2_facts c2; rw [r2R, c2ONE] at r3R
    have hD2 := bpt_noMem (spec := spec) (w := w) (M := M) (p := p) desProdP2 hP2 (by decide)
      (Pre := fun c => c = c2) (Post := fun _ c' => c' = c3) (B := fun _ => B₀) (fun c _ ec => ec ▸ rfl)
    have hpc3 : c3.pc = o + 6 + A.len + 1 := by rw [hc3, execs_pc, hc2, hpc2]; rfl
    have r3o' : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp → c3.data.regs i = c0.data.regs i :=
      fun i hi hR hh => by rw [r3o i hR, r2o i hi hR hh]
    have r3Hp : c3.data.regs regHp = c0.data.regs regHp + 1 + 1 + 1 + n1 := by
      rw [r3o regHp (by decide), hc2, hpA]
    have r3SB : c3.data.regs rSB = c0.data.regs rSB + bs1.length := by rw [r3o rSB (by decide), hc2, sbA]
    have r3C := r3o' rC (by decide) (by decide) (by decide)
    have hm3 : ∀ x, x < c0.data.regs regHp → x ≠ c0.data.regs rR → c3.data.mem x = c0.data.mem x :=
      fun x hx1 hx2 => by rw [m3, hc2, memA x (by omega) (Or.inl (by omega)), hm1 x hx2 (by omega)]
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
    set c4 := gB c3 with hc4
    obtain ⟨_, ⟨⟨_, _, _, _, regsB⟩, _⟩, -⟩ := hBd.facts hpc3 hpreB
    have hB3 := (bpt_of_detBT hBd).mono (Pre' := fun c => c = c3) (Post' := fun _ c' => c' = c4)
      (B' := fun _ => B₀) (fun c _ ec => ec ▸ hpreB) (fun _ _ _ ec _ ⟨ec4, _⟩ => ec4.trans (by rw [ec]))
      (fun c _ ec => by subst c; rw [r3Hp]; simp only [hB₀]; omega)
    have r4R : c4.data.regs rR = c0.data.regs regHp + 1 := by rw [hc4, regsB rR (by decide) (by decide), r3R]
    have c4ONE : c4.data.regs rONE = 1 := by
      rw [hc4, regsB rONE (by decide) (by decide), r3o' rONE (by decide) (by decide) (by decide), h1]
    have hD3 := simple_blockPostTouched (spec := spec) (w := w) (M := M) (p := p) desRestoreR hP3 rfl
      (Pre := fun c => c = c4) (Post := fun _ _ => True) (B := fun _ => B₀) (fun c _ ec _ => by
        subst c
        exact ⟨trivial, by simp +decide [desRestoreR, InstrsTouchedBelow, InstrTouchedBelow, exec,
          set_regs, RAMBinOp.eval, r4R, c4ONE]; simp only [hB₀]; omega⟩)
    exact (hD1.seqC (hA1.seqC (hD2.seqC (hB3.seqC hD3 (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ => trivial))
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ => trivial))
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ => trivial))
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ => trivial)).len_eq rfl
  simpa [ndesProd, Computational.Proofs.WordRAM.Native.DesComb.layEnc_prod] using hP

/-- Generic tagged-arm touched helper (shared by `ndesOpt`, `ndesSum`, and `ntagCons`). -/
theorem arm_coreQ_BT {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    {t : Ty S} (a : t.denote) (bs0 bsA : List Bool)
    (nA lA tA : Nat) (gA : RAMCfg numRegs → RAMCfg numRegs) (P : List (RAMInstr numRegs))
    (lp j o : Nat) (c0 c1 : RAMCfg numRegs) {Q : RAMCfg numRegs → Prop} (hPl : P.length = lp)
    (hPb : BlockAt p o P)
    (hA : DetBT (spec := spec) w M p (o + lp) lA (fun c => NDesPre w bsA nA c ∧ Q c) gA
      (NDesPost w enc t a bsA nA) tA (fun c => c.data.regs regHp + nA))
    (hRb : BlockAt p (o + lp + lA) desRestoreR)
    (hpre0 : NDesPre w (bs0 ++ bsA) (j + 2 + nA) c0)
    (hsafeP : SafeAll w P c1)
    (htchP : InstrsTouchedBelow (c0.data.regs regHp + (j + 2 + nA)) P c1)
    (hP_rR : (execs P c1).data.regs rR = c0.data.regs regHp + j)
    (hP_hp : (execs P c1).data.regs regHp = c0.data.regs regHp + (j + 2))
    (hP_sb : (execs P c1).data.regs rSB = c0.data.regs rSB + bs0.length)
    (hP_regs : ∀ i, ¬ NScratch i → i ≠ rR → i ≠ regHp →
      (execs P c1).data.regs i = c0.data.regs i)
    (hP_mem : ∀ x, x ≠ c0.data.regs rR →
      (x < c0.data.regs regHp ∨ c0.data.regs regHp + (j + 2) ≤ x) →
      (execs P c1).data.mem x = c0.data.mem x)
    (hQ : Q (execs P c1)) :
    ∃ g, DetBT (spec := spec) w M p o (lp + (lA + 2)) (fun c => c = c1) g
      (fun _ _ => True) (lp + (tA + 2))
      (fun _ => c0.data.regs regHp + (j + 2 + nA)) := by
  set B₀ := c0.data.regs regHp + (j + 2 + nA) with hB₀
  obtain ⟨hw, h1, h0, hwr, hbits, hsR, hRhp, hfitS, hfitH⟩ := hpre0
  have hbA : BitsAt w c0.data.mem (c0.data.regs rC) (c0.data.regs rSB + bs0.length) bsA :=
    ((Computational.Proofs.WordRAM.Native.Bits.bitsAt_append (xs := bs0) (ys := bsA)).mp hbits).2
  simp only [List.length_append] at hsR hfitS hfitH
  have hdiv : (c0.data.regs rSB + bs0.length + bsA.length) / w =
      (c0.data.regs rSB + (bs0.length + bsA.length)) / w := by rw [Nat.add_assoc]
  set c2 := execs P c1
  have hDP := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p) P o
    (Pre := fun c => c = c1) (B := fun _ => B₀) hPb
    (fun c ec => ec ▸ hsafeP) (fun c ec => ec ▸ htchP)) hPl
  have r2C := hP_regs rC (by decide) (by decide) (by decide)
  have hpreA : NDesPre w bsA nA c2 :=
    ⟨hw, (hP_regs rONE (by decide) (by decide) (by decide)).trans h1,
      (hP_regs rZ (by decide) (by decide) (by decide)).trans h0,
      (hP_regs rWR (by decide) (by decide) (by decide)).trans hwr,
      by rw [r2C, hP_sb]; exact bitsAt_frame hw (fun x hx => hP_mem x (by omega) (Or.inl (by omega))) hbA,
      by rw [r2C, hP_sb, hP_rR]; omega, by rw [hP_rR, hP_hp]; omega,
      by rw [r2C, hP_sb]; exact fits_mono hfitS (by omega),
      by rw [hP_hp]; exact fits_mono hfitH (by omega)⟩
  refine detBT_point _ _ _ (fun c0' hpc e1 => ?_)
  have hpc2 : c2.pc = o + lp := by simp [c2, execs_pc, ← e1, hpc, hPl]
  have hA2 := hA.mono (Pre' := fun c => c = c2) (B' := fun _ => B₀)
    (fun c ec => ec ▸ ⟨hpreA, hQ⟩) (fun _ _ _ hq => hq)
    (fun c _ ec => by subst c; rw [hP_hp]; simp only [hB₀]; omega) le_rfl
  set c3 := gA c2
  obtain ⟨_, ⟨⟨_, _, _, _, regsA⟩, _⟩, -⟩ := hA.facts hpc2 ⟨hpreA, hQ⟩
  have r3R : c3.data.regs rR = c0.data.regs regHp + j := by
    rw [regsA rR (by decide) (by decide), hP_rR]
  have c3ONE : c3.data.regs rONE = 1 := by
    rw [regsA rONE (by decide) (by decide),
      hP_regs rONE (by decide) (by decide) (by decide), h1]
  have hDR := detBT_straight (spec := spec) (w := w) (M := M) (p := p) desRestoreR (o + lp + lA)
    (Pre := fun c => c = c3) (B := fun _ => B₀) hRb
    (fun c ec => ec ▸ desRestoreR_safe c3 c3ONE (by rw [r3R]; exact fits_mono hfitH (by omega)))
    (fun c ec => by
      subst c
      simp +decide [desRestoreR, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
        RAMBinOp.eval, r3R, c3ONE]
      simp only [hB₀]; omega)
  have h24 := detBT_seq hA2 hDR (fun _ _ ec _ => by rw [ec])
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  have hDP' := hDP.mono (Pre' := fun c => c = c0') (Q' := fun _ _ => True)
    (fun c ec => ec.trans e1) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) le_rfl
  have h14 := detBT_seq hDP' h24 (fun _ _ ec _ => by rw [ec, e1])
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  exact ⟨_, DetBT.len_eq (h14.mono (fun _ e => e) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ => le_rfl) (by simp [desRestoreR, hPl])) (by simp [desRestoreR])⟩

theorem tag_read_BT {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    (b : Bool) (bs : List Bool) (n o : Nat) (c0 : RAMCfg numRegs)
    (hpc : c0.pc = o) (hpre : NDesPre w (b :: bs) n c0) (hRd : BlockAt p o (rdFix 1 o)) :
    ∃ g, DetBT (spec := spec) w M p o 16 (fun c => c = c0) g (fun _ _ => True) (16 * 1 + 8)
        (fun _ => c0.data.regs regHp + n) ∧
      (g c0).pc = o + 16 ∧
      (g c0).data.regs rN = (if b then 1 else 0) ∧
      (g c0).data.regs rSB = c0.data.regs rSB + 1 ∧ (g c0).data.mem = c0.data.mem ∧
      ∀ i, ¬ NScratch i → (g c0).data.regs i = c0.data.regs i := by
  obtain ⟨g, hD0, hpc1, r1N, r1SB, m1, r1o⟩ :=
    tag_read (spec := spec) (M := M) (p := p) (rdAll w) b bs n o c0 hpc hpre hRd
  have hTB := rdFix_blockTouched (spec := spec) (w := w) (M := M) (p := p) 1
    (if b then 1 else 0) o hpre.wpos (by cases b <;> decide) hRd
  rw [fixBits_one_bool, rdFix_length] at hTB
  have hTB' := hTB.mono (Pre' := fun c => c = c0) (B' := fun _ => c0.data.regs regHp + n)
    (fun c _ ec => ec ▸ rdPre_prefix (xs := [b]) (ys := bs) hpre)
    (fun c _ ec => by
      subst c
      have hsR := hpre.sR; have hRhp := hpre.Rhp
      have hdiv : (c0.data.regs rSB + 1) / w ≤ (c0.data.regs rSB + (b :: bs).length) / w :=
        Nat.div_le_div_right (by simp)
      simp only [List.length_singleton]; omega)
  exact ⟨g, DetBT.of_detB_blockTouched hD0 hTB', hpc1, r1N, r1SB, m1, r1o⟩

theorem ndesOpt_t {t : Ty S} {L : Lay t} {A : NDesI w enc L} (hA : NDesIT A) :
    NDesIT (ndesOpt (rdAll w) A) := by
  intro ι spec _ _ M p o v hl hv hc
  obtain ⟨hRd, hI⟩ := blockAt_app hc (rdFix_length 1 o)
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hI
  have hEl : (desOptArmP ++ (A.code (o + 16 + 1 + 5) ++ desRestoreR)).length =
      5 + (A.len + 2) := by simp [desOptArmP, desRestoreR, A.code_length]; omega
  simp only [hEl, List.length_singleton] at hbr hj hT
  have hP : ∃ g, DetBT (spec := spec) w M p o (16 + ((5 + (A.len + 2)) + 2 + 1))
      (NDesPre w (layEnc enc (Lay.opt L) v) (ndesOptAlloc A v)) g (fun _ _ => True)
      (ndesOptTime A v) (fun c => c.data.regs regHp + ndesOptAlloc A v) := by
    cases v with
    | none =>
        rw [Computational.Proofs.WordRAM.Native.DesComb.layEnc_opt_none]
        refine detBT_point _ _ _ (fun c0 hpc hpre => ?_)
        obtain ⟨g, hD0, _, r1N, _, _, r1o⟩ :=
          tag_read_BT (spec := spec) (M := M) (p := p) false [] 0 o c0 hpc hpre hRd
        set c1 := g c0
        have h1Z : c1.data.regs rZ = 0 := (r1o rZ (by decide)).trans hpre.zero
        have r1R : c1.data.regs rR = c0.data.regs rR := r1o rR (by decide)
        have hTN := detBT_straight (spec := spec) (w := w) (M := M) (p := p) [.store rR rZ] _
          (Pre := fun c => c = goto c1 (o + 16 + (5 + (A.len + 2)) + 2))
          (B := fun _ => c0.data.regs regHp + 0) hT
          (fun _ _ => by simp [SafeAll, Safe])
          (fun c ec => by
            subst c; have := hpre.Rhp
            simp [InstrsTouchedBelow, InstrTouchedBelow, goto_data, r1R]; omega)
        have hI2 := detBT_ite_true (.eq rN rZ) (Pre := fun c => c = c1)
          (B := fun _ => c0.data.regs regHp + 0) hbr hj hTN
          (fun c _ ec => by subst c; simp [condHolds, r1N, h1Z])
          (fun _ _ ec => by rw [ec]) (fun _ _ _ => le_rfl)
        have h01 := detBT_seq hD0 hI2 (fun _ _ ec _ => by rw [ec])
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
        exact ⟨_, h01.mono (fun _ e => e) (fun _ _ _ _ _ => trivial)
          (fun _ _ _ => le_rfl) le_rfl⟩
    | some a =>
        rw [Computational.Proofs.WordRAM.Native.DesComb.layEnc_opt_some]
        have hla := Computational.Proofs.WordRAM.Native.DesComb.layOK_opt_some hl
        obtain ⟨hPb, hrest⟩ := blockAt_app hE (by rfl : desOptArmP.length = 5)
        obtain ⟨hAc, hRb⟩ := blockAt_app hrest (A.code_length _)
        obtain ⟨gA, hAd⟩ := hA.detBT (spec := spec) M p (o + 16 + 1 + 5) a hla hv hAc
        refine detBT_point _ _ _ (fun c0 hpc hpre => ?_)
        have hpre0 : NDesPre w ([true] ++ layEnc enc L a) (0 + 2 + A.alloc a) c0 := by
          simpa [ndesOptAlloc, Nat.zero_add] using hpre
        have hRhp := hpre.Rhp
        have hfit := hpre.fitH
        simp only [ndesOptAlloc, List.length_cons] at hfit
        obtain ⟨g, hD0, _, r1N, r1SB, m1, r1o⟩ :=
          tag_read_BT (spec := spec) (M := M) (p := p) true _ (2 + A.alloc a) o c0 hpc hpre hRd
        set c1 := g c0
        have h1Z : c1.data.regs rZ = 0 := (r1o rZ (by decide)).trans hpre.zero
        have h1ONE : c1.data.regs rONE = 1 := (r1o rONE (by decide)).trans hpre.one
        have r1R : c1.data.regs rR = c0.data.regs rR := r1o rR (by decide)
        have r1Hp : c1.data.regs regHp = c0.data.regs regHp := r1o regHp (by decide)
        obtain ⟨mP, rPR, rPHp, rPo⟩ := desOptArmP_facts (goto c1 (o + 16 + 1)) h1ONE
        simp only [goto_data, m1, r1R, r1Hp] at mP rPR rPHp rPo
        have hsafeP : SafeAll w desOptArmP (goto c1 (o + 16 + 1)) := by
          simp +decide [desOptArmP, goto, SafeAll, Safe, exec, set_regs, RAMBinOp.eval,
            h1ONE, r1Hp]
          exact ⟨fits_mono hfit (by omega), fits_mono hfit (by omega)⟩
        have htchP : InstrsTouchedBelow (c0.data.regs regHp + (0 + 2 + A.alloc a))
            desOptArmP (goto c1 (o + 16 + 1)) := by
          simp +decide [desOptArmP, goto, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
            RAMBinOp.eval, h1ONE, r1R, r1Hp]
          omega
        obtain ⟨_, hE2⟩ := arm_coreQ_BT (spec := spec) (M := M) (p := p) (enc := enc)
          (Q := fun _ => True) a [true] _ _ _ _ gA desOptArmP 5 0 (o + 16 + 1) c0
          (goto c1 (o + 16 + 1)) rfl hPb
          (hAd.mono (fun _ h => h.1) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) le_rfl)
          hRb hpre0 hsafeP htchP (by omega) (by omega)
          (by rw [rPo rSB (by decide) (by decide) (by decide)]; exact r1SB)
          (fun i hi hR' hh => by rw [rPo i hR' (nscr_ne hi).2.1 hh]; exact r1o i hi)
          (fun x hx hout => by
            rw [mP, Function.update_of_ne (by rcases hout with h | h <;> omega),
              Function.update_of_ne hx])
          trivial
        have hI2 := detBT_ite_false (.eq rN rZ) (Pre := fun c => c = c1)
          (B := fun _ => c0.data.regs regHp + (2 + A.alloc a)) hbr hj
          (by simpa [Nat.zero_add] using hE2)
          (fun c _ ec => by subst c; simp [condHolds, r1N, h1Z])
          (fun _ _ ec => by rw [ec]) (fun _ _ _ => le_rfl)
        have h01 := detBT_seq hD0 hI2 (fun _ _ ec _ => by rw [ec])
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
        exact ⟨_, h01.mono (fun _ e => e) (fun _ _ _ _ _ => trivial)
          (fun _ _ _ => le_rfl) le_rfl⟩
  obtain ⟨_, hP'⟩ := hP
  exact hP'.toBlockTouched

theorem ndesSum_t {t u : Ty S} {L1 : Lay t} {L2 : Lay u} {A : NDesI w enc L1}
    {B : NDesI w enc L2} (hA : NDesIT A) (hB : NDesIT B) :
    NDesIT (ndesSum (rdAll w) A B) := by
  intro ι spec _ _ M p o v hl hv hc
  obtain ⟨hRd, hI⟩ := blockAt_app hc (rdFix_length 1 o)
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hI
  have hEl : (desSumArmP rONE ++ (B.code (o + 16 + 1 + 7) ++ desRestoreR)).length =
      7 + (B.len + 2) := by simp [desSumArmP, desRestoreR, B.code_length]; omega
  simp only [hEl] at hbr hj hT
  have hTl : (desSumArmP rZ ++ (A.code (o + 16 + (7 + (B.len + 2)) + 2 + 7) ++ desRestoreR)).length =
      7 + (A.len + 2) := by simp [desSumArmP, desRestoreR, A.code_length]; omega
  simp only [hTl] at hj
  have hP : ∃ g, DetBT (spec := spec) w M p o (16 + ((7 + (B.len + 2)) + 2 + (7 + (A.len + 2))))
      (NDesPre w (layEnc enc (Lay.sum L1 L2) v) (ndesSumAlloc A B v)) g (fun _ _ => True)
      (ndesSumTime A B v) (fun c => c.data.regs regHp + ndesSumAlloc A B v) := by
    cases v with
    | inl a =>
        rw [Computational.Proofs.WordRAM.Native.DesComb.layEnc_sum_inl]
        have hla := Computational.Proofs.WordRAM.Native.DesComb.layOK_sum_inl hl
        obtain ⟨hPb, hrest⟩ := blockAt_app hT (by rfl : (desSumArmP rZ).length = 7)
        obtain ⟨hAc, hRb⟩ := blockAt_app hrest (A.code_length _)
        obtain ⟨gA, hAd⟩ := hA.detBT (spec := spec) M p _ a hla hv hAc
        refine detBT_point _ _ _ (fun c0 hpc hpre => ?_)
        have hpre0 : NDesPre w ([false] ++ layEnc enc L1 a) (1 + 2 + A.alloc a) c0 := by
          rw [show 1 + 2 + A.alloc a = 3 + A.alloc a by omega]; exact hpre
        have hRhp := hpre.Rhp
        have hfit := hpre.fitH
        simp only [ndesSumAlloc, List.length_cons] at hfit
        obtain ⟨g, hD0, _, r1N, r1SB, m1, r1o⟩ :=
          tag_read_BT (spec := spec) (M := M) (p := p) false _ (3 + A.alloc a) o c0 hpc hpre hRd
        set c1 := g c0
        have h1Z : c1.data.regs rZ = 0 := (r1o rZ (by decide)).trans hpre.zero
        have h1ONE : c1.data.regs rONE = 1 := (r1o rONE (by decide)).trans hpre.one
        have r1R : c1.data.regs rR = c0.data.regs rR := r1o rR (by decide)
        have r1Hp : c1.data.regs regHp = c0.data.regs regHp := r1o regHp (by decide)
        obtain ⟨mP, rPR, rPHp, rPo⟩ :=
          desSumArmP_facts rZ (Or.inl rfl) (goto c1 (o + 16 + (7 + (B.len + 2)) + 2)) h1ONE
        simp only [goto_data, m1, r1R, r1Hp, h1Z] at mP rPR rPHp rPo
        have hsafeP : SafeAll w (desSumArmP rZ) (goto c1 (o + 16 + (7 + (B.len + 2)) + 2)) := by
          simp +decide [desSumArmP, goto, SafeAll, Safe, exec, set_regs, RAMBinOp.eval,
            h1ONE, r1Hp]
          exact ⟨fits_mono hfit (by omega), fits_mono hfit (by omega), fits_mono hfit (by omega)⟩
        have htchP : InstrsTouchedBelow (c0.data.regs regHp + (1 + 2 + A.alloc a))
            (desSumArmP rZ) (goto c1 (o + 16 + (7 + (B.len + 2)) + 2)) := by
          simp +decide [desSumArmP, goto, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
            RAMBinOp.eval, h1ONE, r1R, r1Hp]
          omega
        obtain ⟨_, hE2⟩ := arm_coreQ_BT (spec := spec) (M := M) (p := p) (enc := enc)
          (Q := fun _ => True) a [false] _ _ _ _ gA (desSumArmP rZ) 7 1
          (o + 16 + (7 + (B.len + 2)) + 2) c0 (goto c1 (o + 16 + (7 + (B.len + 2)) + 2)) rfl hPb
          (hAd.mono (fun _ h => h.1) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) le_rfl)
          hRb hpre0 hsafeP htchP (by omega) (by omega)
          (by rw [rPo rSB (by decide) (by decide) (by decide) (by decide)]; exact r1SB)
          (fun i hi hR' hh => by
            rw [rPo i hR' (nscr_ne hi).2.1 (nscr_ne hi).2.2.2.2.1 hh]; exact r1o i hi)
          (fun x hx hout => by
            rw [mP, Function.update_of_ne (by rcases hout with h | h <;> omega),
              Function.update_of_ne (by rcases hout with h | h <;> omega),
              Function.update_of_ne hx])
          trivial
        have hI2 := detBT_ite_true (.eq rN rZ) (Pre := fun c => c = c1)
          (B := fun _ => c0.data.regs regHp + (3 + A.alloc a)) hbr hj
          (by rw [show 1 + 2 + A.alloc a = 3 + A.alloc a by omega] at hE2; exact hE2)
          (fun c _ ec => by subst c; simp [condHolds, r1N, h1Z])
          (fun _ _ ec => by rw [ec]) (fun _ _ _ => le_rfl)
        have h01 := detBT_seq hD0 hI2 (fun _ _ ec _ => by rw [ec])
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
        exact ⟨_, h01.mono (fun _ e => e) (fun _ _ _ _ _ => trivial)
          (fun _ _ _ => le_rfl) le_rfl⟩
    | inr bv =>
        rw [Computational.Proofs.WordRAM.Native.DesComb.layEnc_sum_inr]
        have hla := Computational.Proofs.WordRAM.Native.DesComb.layOK_sum_inr hl
        obtain ⟨hPb, hrest⟩ := blockAt_app hE (by rfl : (desSumArmP rONE).length = 7)
        obtain ⟨hAc, hRb⟩ := blockAt_app hrest (B.code_length _)
        obtain ⟨gB, hBd⟩ := hB.detBT (spec := spec) M p _ bv hla hv hAc
        refine detBT_point _ _ _ (fun c0 hpc hpre => ?_)
        have hpre0 : NDesPre w ([true] ++ layEnc enc L2 bv) (1 + 2 + B.alloc bv) c0 := by
          rw [show 1 + 2 + B.alloc bv = 3 + B.alloc bv by omega]; exact hpre
        have hRhp := hpre.Rhp
        have hfit := hpre.fitH
        simp only [ndesSumAlloc, List.length_cons] at hfit
        obtain ⟨g, hD0, _, r1N, r1SB, m1, r1o⟩ :=
          tag_read_BT (spec := spec) (M := M) (p := p) true _ (3 + B.alloc bv) o c0 hpc hpre hRd
        set c1 := g c0
        have h1Z : c1.data.regs rZ = 0 := (r1o rZ (by decide)).trans hpre.zero
        have h1ONE : c1.data.regs rONE = 1 := (r1o rONE (by decide)).trans hpre.one
        have r1R : c1.data.regs rR = c0.data.regs rR := r1o rR (by decide)
        have r1Hp : c1.data.regs regHp = c0.data.regs regHp := r1o regHp (by decide)
        obtain ⟨mP, rPR, rPHp, rPo⟩ :=
          desSumArmP_facts rONE (Or.inr rfl) (goto c1 (o + 16 + 1)) h1ONE
        simp only [goto_data, m1, r1R, r1Hp, h1ONE] at mP rPR rPHp rPo
        have hsafeP : SafeAll w (desSumArmP rONE) (goto c1 (o + 16 + 1)) := by
          simp +decide [desSumArmP, goto, SafeAll, Safe, exec, set_regs, RAMBinOp.eval,
            h1ONE, r1Hp]
          exact ⟨fits_mono hfit (by omega), fits_mono hfit (by omega), fits_mono hfit (by omega)⟩
        have htchP : InstrsTouchedBelow (c0.data.regs regHp + (1 + 2 + B.alloc bv))
            (desSumArmP rONE) (goto c1 (o + 16 + 1)) := by
          simp +decide [desSumArmP, goto, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
            RAMBinOp.eval, h1ONE, r1R, r1Hp]
          omega
        obtain ⟨_, hE2⟩ := arm_coreQ_BT (spec := spec) (M := M) (p := p) (enc := enc)
          (Q := fun _ => True) bv [true] _ _ _ _ gB (desSumArmP rONE) 7 1
          (o + 16 + 1) c0 (goto c1 (o + 16 + 1)) rfl hPb
          (hBd.mono (fun _ h => h.1) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) le_rfl)
          hRb hpre0 hsafeP htchP (by omega) (by omega)
          (by rw [rPo rSB (by decide) (by decide) (by decide) (by decide)]; exact r1SB)
          (fun i hi hR' hh => by
            rw [rPo i hR' (nscr_ne hi).2.1 (nscr_ne hi).2.2.2.2.1 hh]; exact r1o i hi)
          (fun x hx hout => by
            rw [mP, Function.update_of_ne (by rcases hout with h | h <;> omega),
              Function.update_of_ne (by rcases hout with h | h <;> omega),
              Function.update_of_ne hx])
          trivial
        have hI2 := detBT_ite_false (.eq rN rZ) (Pre := fun c => c = c1)
          (B := fun _ => c0.data.regs regHp + (3 + B.alloc bv)) hbr hj
          (by rw [show 1 + 2 + B.alloc bv = 3 + B.alloc bv by omega] at hE2; exact hE2)
          (fun c _ ec => by subst c; simp [condHolds, r1N, h1Z])
          (fun _ _ ec => by rw [ec]) (fun _ _ _ => le_rfl)
        have h01 := detBT_seq hD0 hI2 (fun _ _ ec _ => by rw [ec])
          (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
        exact ⟨_, h01.mono (fun _ e => e) (fun _ _ _ _ _ => trivial)
          (fun _ _ _ => le_rfl) le_rfl⟩
  obtain ⟨_, hP'⟩ := hP
  exact hP'.toBlockTouched

theorem ndesList_t {t : Ty S} {L : Lay t} {A : NDesI w enc L} (hA : NDesIT A) :
    NDesIT (ndesList (rdAll w) A) := by
  intro ι spec _ _ M p o l hl hv hc
  have hl' : LayOKList enc L l := by simpa [LayOK] using hl
  obtain ⟨hP, hR1⟩ := blockAt_app hc (by rfl : nlPre.length = 9)
  obtain ⟨hRd0, hR2⟩ := blockAt_app hR1 (rdFix_length 1 (o + 9))
  obtain ⟨hbrB, hR3⟩ := blockAt_app (b₁ := [_]) hR2 rfl
  rw [List.length_singleton] at hR3
  obtain ⟨hB1, hR4⟩ := blockAt_app hR3 (by rfl : nlB1.length = 15)
  obtain ⟨hAc, hR5⟩ := blockAt_app hR4 (A.code_length _)
  obtain ⟨hB2, hR6⟩ := blockAt_app hR5 (by rfl : nlB2.length = 3)
  obtain ⟨hRd, hR7⟩ := blockAt_app hR6 (rdFix_length 1 _)
  obtain ⟨hJB, hE⟩ := blockAt_app (b₁ := [_]) hR7 rfl
  rw [List.length_singleton] at hE
  have hbr := hbrB.singleton; have hj := hJB.singleton
  rw [show o + 9 + 16 + 1 + 15 + A.len + 3 + 16 = o + 9 + 16 + 1 + (15 + (A.len + (3 + 16))) by omega] at hj
  rw [show o + 9 + 16 + 1 + 15 + A.len + 3 + 16 + 1 = o + 9 + 16 + (15 + (A.len + (3 + 16)) + 2) by omega] at hE
  have hP_all : BlockTouched (spec := spec) w M p o (9 + (16 + ((15 + (A.len + (3 + 16)) + 2) + 3)))
      (NDesPre w (layEncList enc L l) (nlAlloc A l)) (fun c => c.data.regs regHp + nlAlloc A l) := by
    refine bt_point (fun c0 hpc hpre => ?_)
    obtain ⟨hw, h1, hz, hwr, hbits, hsR, hDH, hfitS, hfitH⟩ := hpre
    set B₀ := c0.data.regs regHp + nlAlloc A l with hB₀
    let Inv : RAMCfg numRegs → Prop := fun c =>
      ∃ k, nlInv A l (c0.data.regs regHp) (c0.data.regs rR) (c0.data.regs rSB) c0.data.regs c0.data.mem k c
    have hBody : BlockPostTouched (spec := spec) w M p (o + 9 + 16 + 1) (15 + (A.len + (3 + 16)))
        (fun c => Inv c ∧ condHolds c (.eq rN rZ) = false) (fun _ c' => Inv c') (fun _ => B₀) := by
      refine bpt_exists_and (fun k => ?_)
      cases k with
      | zero =>
        exact BlockPostTouched.vacuous (fun _ _ ⟨⟨_, _, hN, _, _, _, hregs, _⟩, hc'⟩ => by
          simp [condHolds, hN, (hregs rZ (by decide) (by decide) (by decide)).trans hz] at hc')
      | succ k =>
        by_cases hk : k + 1 ≤ l.length
        swap
        · exact BlockPostTouched.vacuous (fun _ _ ⟨h, _⟩ => hk h.1)
        obtain ⟨_, hBk0⟩ := nlInv_body (spec := spec) M p (rdAll w) A l (c0.data.regs regHp)
          (c0.data.regs rR) (c0.data.regs rSB) c0.data.regs c0.data.mem (o + 9 + 16 + 1) hl' hv
          hw h1 hz hwr hbits hsR hDH hfitS hfitH hB1 hAc hB2 hRd k
        have hTBk : BlockTouched (spec := spec) w M p (o + 9 + 16 + 1) (15 + (A.len + (3 + 16)))
            (nlInv A l (c0.data.regs regHp) (c0.data.regs rR) (c0.data.regs rSB) c0.data.regs
              c0.data.mem (k + 1)) (fun _ => B₀) := by
          refine bt_point (fun c hpc_b hinv => ?_)
          set j := l.length - (k + 1) with hj_def
          have hj_lt : j < l.length := by omega
          obtain ⟨-, -, rRc, hpc_, sbc, regc, -, mH, -, mP, -, -, -, memc⟩ := hinv.2
          simp only [← hj_def] at hpc_ sbc mP memc
          have cONE : c.data.regs rONE = 1 := (regc rONE (by decide) (by decide) (by decide)).trans h1
          have hsucc := nhp_succ A l (c0.data.regs regHp) j hj_lt
          have hge := nhp_ge A l (c0.data.regs regHp) j
          have hgei := nhp_ge_idx A l (c0.data.regs regHp) j (by omega)
          have hle1 := nhp_le A l (c0.data.regs regHp) (j + 1)
          have hpb := nprev_bounds A l (c0.data.regs regHp) j (by omega)
          have hsplit : layEncList enc L l = encPre enc L (l.take j) ++
              ([true] ++ (layEnc enc L l[j] ++
              ([!(l.drop (j + 1)).isEmpty] ++ (layEncList enc L (l.drop (j + 1))).tail))) := by
            rw [layEncList_split (enc := enc) (L := L) l j, List.drop_eq_getElem_cons hj_lt,
              Computational.Proofs.WordRAM.Native.DesList.layEncList_cons]
            conv_lhs => rw [layEncList_head (enc := enc) (L := L) (l.drop (j + 1))]
            simp only [List.cons_append, List.nil_append]
          have hlen := congrArg List.length hsplit
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen
          have hb := hbits; rw [hsplit] at hb
          obtain ⟨-, hb⟩ := Computational.Proofs.WordRAM.Native.Bits.bitsAt_append.mp hb
          obtain ⟨-, hb⟩ := Computational.Proofs.WordRAM.Native.Bits.bitsAt_append.mp hb
          obtain ⟨hbA, hb⟩ := Computational.Proofs.WordRAM.Native.Bits.bitsAt_append.mp hb
          obtain ⟨hbF, -⟩ := Computational.Proofs.WordRAM.Native.Bits.bitsAt_append.mp hb
          simp only [List.length_singleton] at hbA hbF
          have hP_ne : c.data.mem (c.data.regs rR + 1 + 1 + 1) ≠ c.data.regs rR := by rw [rRc, mP]; omega
          obtain ⟨m1, r1R, r1Hp, r1o⟩ := nlB1_facts c cONE hP_ne
          set c1 := execs nlB1 c with hc1
          have hD1 := simple_blockPostTouched (spec := spec) (w := w) (M := M) (p := p) nlB1 hB1 rfl
            (Pre := fun c' => c' = c) (Post := fun _ c' => c' = c1) (B := fun _ => B₀) (fun c' _ ec _ => by
              subst c'
              exact ⟨rfl, by simp +decide [nlB1, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
                RAMBinOp.eval, Function.update_of_ne, cONE, rRc, mP, hpc_]; simp only [hB₀]; omega⟩)
          rw [rRc, mP, mH, hpc_] at m1; rw [hpc_] at r1R r1Hp
          have hpc1 : c1.pc = o + 9 + 16 + 1 + 15 := by rw [hc1, execs_pc, hpc_b]; rfl
          have r1x : ∀ i, ¬ NScratch i → i ≠ regHp → i ≠ rR → c1.data.regs i = c0.data.regs i :=
            fun i hi hh hR' => by obtain ⟨_, hT, _, _, hN, _⟩ := nscr_ne hi; rw [r1o i hR' hT hN hh, regc i hi hh hR']
          have r1C : c1.data.regs rC = c0.data.regs rC := r1x rC (by decide) (by decide) (by decide)
          have r1SB : c1.data.regs rSB = c0.data.regs rSB + (encPre enc L (l.take j)).length + 1 :=
            (r1o rSB (by decide) (by decide) (by decide) (by decide)).trans sbc
          have m1low : ∀ x, x < c0.data.regs rR → c1.data.mem x = c0.data.mem x := fun x hx => by
            rw [m1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega), memc x (by omega) (Or.inl (by omega))]
          have hdivA : (c0.data.regs rSB + (encPre enc L (l.take j)).length + 1 + (layEnc enc L l[j]).length) / w ≤
              (c0.data.regs rSB + (layEncList enc L l).length) / w := Nat.div_le_div_right (by omega)
          have hpreA : NDesPre w (layEnc enc L l[j]) (A.alloc l[j]) c1 :=
            ⟨hw, (r1x rONE (by decide) (by decide) (by decide)).trans h1,
              (r1x rZ (by decide) (by decide) (by decide)).trans hz,
              (r1x rWR (by decide) (by decide) (by decide)).trans hwr,
              by rw [r1C, r1SB]; exact bitsAt_frame hw (fun x hx => m1low x (by omega)) hbA,
              by rw [r1C, r1SB, r1R]; omega, by rw [r1R, r1Hp]; omega,
              by rw [r1C, r1SB]; exact fits_mono hfitS (by omega),
              by rw [r1Hp]; exact fits_mono hfitH (by omega)⟩
          obtain ⟨gA, hAd⟩ := hA.detBT (spec := spec) M p (o + 9 + 16 + 1 + 15) l[j]
            (layOKList_get hl' j hj_lt) (hv.2 _ (List.getElem_mem hj_lt)) hAc
          set c2 := gA c1 with hc2
          obtain ⟨hpc2, ⟨⟨_, sbA, -, memA, regsA⟩, _⟩, -⟩ := hAd.facts hpc1 hpreA
          rw [r1Hp] at memA; rw [r1R] at memA
          have hA1 := (bpt_of_detBT hAd).mono (Pre' := fun c' => c' = c1) (Post' := fun _ c' => c' = c2)
            (B' := fun _ => B₀) (fun c' _ ec => ec ▸ hpreA) (fun _ _ _ ec _ ⟨ec2, _⟩ => ec2.trans (by rw [ec]))
            (fun c' _ ec => by subst c'; rw [r1Hp]; simp only [hB₀]; omega)
          have r2x : ∀ i, ¬ NScratch i → i ≠ regHp → i ≠ rR → c2.data.regs i = c0.data.regs i :=
            fun i hi hh hR' => by rw [hc2, regsA i hi hh, r1x i hi hh hR']
          have r2R : c2.data.regs rR = nhp A l (c0.data.regs regHp) j := (regsA rR (by decide) (by decide)).trans r1R
          have c2ONE : c2.data.regs rONE = 1 := (r2x rONE (by decide) (by decide) (by decide)).trans h1
          have m2low : ∀ x, x < c0.data.regs rR → c2.data.mem x = c0.data.mem x := fun x hx => by
            rw [hc2, memA x (by omega) (Or.inl (by omega)), m1low x hx]
          obtain ⟨m3, _, r3o⟩ := nlB2_facts c2 c2ONE
          set c3 := execs nlB2 c2 with hc3
          have hD2 := simple_blockPostTouched (spec := spec) (w := w) (M := M) (p := p) nlB2 hB2 rfl
            (Pre := fun c' => c' = c2) (Post := fun _ c' => c' = c3) (B := fun _ => B₀) (fun c' _ ec _ => by
              subst c'
              exact ⟨rfl, by simp +decide [nlB2, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
                RAMBinOp.eval, r2R, c2ONE]; simp only [hB₀]; omega⟩)
          have hpc3 : c3.pc = o + 9 + 16 + 1 + 15 + A.len + 3 := by rw [hc3, execs_pc, hc2, hpc2]; rfl
          have hrd : RdPre w [!(l.drop (j + 1)).isEmpty] c3 := by
            refine ⟨hw, by rw [r3o rONE (by decide) (by decide)]; exact c2ONE,
              by rw [r3o rZ (by decide) (by decide), r2x rZ (by decide) (by decide) (by decide)]; exact hz,
              by rw [r3o rWR (by decide) (by decide), r2x rWR (by decide) (by decide) (by decide)]; exact hwr, ?_, ?_⟩
            · rw [r3o rC (by decide) (by decide), r2x rC (by decide) (by decide) (by decide),
                r3o rSB (by decide) (by decide), hc2, sbA, r1SB, m3]
              refine bitsAt_frame hw (fun x hx => m2low x ?_) hbF
              simp only [List.length_singleton] at hx
              have : (c0.data.regs rSB + (encPre enc L (l.take j)).length + 1 +
                  (layEnc enc L l[j]).length + 1) / w ≤ (c0.data.regs rSB + (layEncList enc L l).length) / w :=
                Nat.div_le_div_right (by omega)
              omega
            · rw [r3o rC (by decide) (by decide), r2x rC (by decide) (by decide) (by decide),
                r3o rSB (by decide) (by decide), hc2, sbA, r1SB]
              exact fits_mono hfitS (by simp only [List.length_singleton]; omega)
          obtain ⟨_, hDF0, _, _, _, _, _⟩ := flag_read (spec := spec) (M := M) (p := p) (rdAll w) _ _ c3 hpc3 hrd hRd
          have hTBF := rdFix_blockTouched (spec := spec) (w := w) (M := M) (p := p) 1
            (if !(l.drop (j + 1)).isEmpty then 1 else 0) _ hw (by cases (l.drop (j + 1)).isEmpty <;> decide) hRd
          rw [fixBits_one_bool, rdFix_length] at hTBF
          have hDF := BlockPostTouched.of_detB hDF0
            (hTBF.mono (Pre' := fun c' => c' = c3) (B' := fun _ => B₀) (fun c' _ ec => ec ▸ hrd)
              (fun c' _ ec => by
                subst c'
                have hC3 : c3.data.regs rC = c0.data.regs rC :=
                  (r3o rC (by decide) (by decide)).trans (r2x rC (by decide) (by decide) (by decide))
                have hSB3 : c3.data.regs rSB = c0.data.regs rSB +
                    (encPre enc L (l.take j)).length + 1 + (layEnc enc L l[j]).length := by
                  rw [r3o rSB (by decide) (by decide), hc2, sbA, r1SB]
                have hdiv3 : (c3.data.regs rSB + 1) / w ≤ (c0.data.regs rSB + (layEncList enc L l).length) / w := by
                  rw [hSB3]; exact Nat.div_le_div_right (by omega)
                rw [hC3, List.length_singleton]; simp only [hB₀]; omega))
          exact (hD1.seqC (hA1.seqC (hD2.seqC hDF (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ => trivial))
            (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ => trivial))
            (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ => trivial)).len_eq rfl
        exact (BlockPostTouched.of_detB hBk0 hTBk).mono (fun _ _ h => h.1)
          (fun _ _ _ _ _ h => ⟨k, h⟩) (fun _ _ _ => le_rfl)
    have hbs1 : 1 ≤ (layEncList enc L l).length := by rw [layEncList_head (enc := enc) (L := L) l]; simp
    obtain ⟨mP, rPR, rPHp, rPo⟩ := nlPre_facts c0 h1 hz
    set cP := execs nlPre c0 with hcP
    have hD0 := simple_blockPostTouched (spec := spec) (w := w) (M := M) (p := p) nlPre hP rfl
      (Pre := fun c => c = c0) (Post := fun _ c' => c' = cP) (B := fun _ => B₀) (fun c _ ec _ => by
        subst c
        exact ⟨rfl, by simp +decide [nlPre, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
          RAMBinOp.eval, h1]; simp only [hB₀, nlAlloc]; omega⟩)
    have hpcP : cP.pc = o + 9 := by rw [hcP, execs_pc, hpc]; rfl
    have mPlow : ∀ x, x < c0.data.regs rR → cP.data.mem x = c0.data.mem x := fun x hx => by
      rw [mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    have rPx : ∀ i, ¬ NScratch i → i ≠ regHp → i ≠ rR → cP.data.regs i = c0.data.regs i :=
      fun i hi hh hR' => by obtain ⟨hX, hT, _, _, hN, _⟩ := nscr_ne hi; exact rPo i hR' hX hT hN hh
    have hb0 := hbits; rw [layEncList_head (enc := enc) (L := L) l] at hb0
    obtain ⟨hbF0, -⟩ := (Computational.Proofs.WordRAM.Native.Bits.bitsAt_append (xs := [!l.isEmpty]) (ys := _)).mp hb0
    have hrd0 : RdPre w [!l.isEmpty] cP := by
      refine ⟨hw, (rPx rONE (by decide) (by decide) (by decide)).trans h1,
        (rPx rZ (by decide) (by decide) (by decide)).trans hz,
        (rPx rWR (by decide) (by decide) (by decide)).trans hwr, ?_, ?_⟩
      · rw [rPx rC (by decide) (by decide) (by decide), rPo rSB (by decide) (by decide) (by decide) (by decide) (by decide)]
        refine bitsAt_frame hw (fun x hx => mPlow x ?_) hbF0
        simp only [List.length_singleton] at hx
        have : (c0.data.regs rSB + 1) / w ≤ (c0.data.regs rSB + (layEncList enc L l).length) / w :=
          Nat.div_le_div_right (by omega)
        omega
      · rw [rPx rC (by decide) (by decide) (by decide), rPo rSB (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact fits_mono hfitS (by simp only [List.length_singleton]; omega)
    obtain ⟨gF0, hDF0_det, _, rFN, rFSB, mF, rFo⟩ :=
      flag_read (spec := spec) (M := M) (p := p) (rdAll w) _ _ cP hpcP hrd0 hRd0
    have hTBF0 := rdFix_blockTouched (spec := spec) (w := w) (M := M) (p := p) 1
      (if !l.isEmpty then 1 else 0) (o + 9) hw (by cases l.isEmpty <;> decide) hRd0
    rw [fixBits_one_bool, rdFix_length] at hTBF0
    set c1 := gF0 cP with hc1
    have hInv0 : Inv c1 := by
      refine ⟨l.length, le_rfl, ?_⟩
      rw [Nat.sub_self]
      refine ⟨Nat.zero_le _, by rw [rFN]; cases l <;> rfl, by rw [rFo rR (by decide), rPR],
        by rw [rFo regHp (by decide), rPHp, nhp_zero],
        by rw [rFSB, rPo rSB (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [encPre],
        fun i hi hh hR' => by rw [rFo i hi, rPx i hi hh hR'],
        by rw [mF, mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
             Function.update_of_ne (by omega), Function.update_self],
        by rw [mF, mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self],
        by rw [mF, mP, Function.update_of_ne (by omega), Function.update_self],
        by rw [mF, mP, Function.update_self]; rfl,
        fun h => absurd h (Nat.lt_irrefl 0), fun _ hi => absurd hi (by omega),
        fun _ _ hi => absurd hi (by omega), fun a ha hout => by
          rw [nhp_zero] at hout
          rw [mF, mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne ha]⟩
    have hDF0 := (BlockPostTouched.of_blockSpec hDF0_det
      (hTBF0.mono (Pre' := fun c => c = cP) (B' := fun _ => B₀) (fun c _ ec => ec ▸ hrd0)
        (fun c _ ec => by
          subst c
          have hCP := rPx rC (by decide) (by decide) (by decide)
          have hSBP := rPo rSB (by decide) (by decide) (by decide) (by decide) (by decide)
          have hdiv0 : (c0.data.regs rSB + 1) / w ≤ (c0.data.regs rSB + (layEncList enc L l).length) / w :=
            Nat.div_le_div_right (by omega)
          rw [hCP, hSBP, List.length_singleton]; simp only [hB₀]; omega))).mono
      (Post' := fun _ c' => Inv c')
      (fun _ _ h => h) (fun _ _ _ ec _ ⟨ec1, _⟩ => by rw [ec1, ec, ← hc1]; exact hInv0) (fun _ _ _ => le_rfl)
    have hL := BlockPostTouched.loop (.eq rN rZ) Inv hbr hj (fun _ _ h => h) hBody
    have hEp := simple_blockPostTouched (spec := spec) (w := w) (M := M) (p := p) nlB2 hE rfl
      (Pre := fun c => Inv c ∧ condHolds c (.eq rN rZ) = true) (Post := fun _ _ => True) (B := fun _ => B₀)
      (fun c _ ⟨⟨k, hk⟩, hcond⟩ _ => by
        cases k with
        | succ k =>
          obtain ⟨hk1, _, hN, _, _, _, hregs, _⟩ := hk
          have hne : l.length - (k + 1) ≠ l.length := by omega
          simp [condHolds, hN, hne, (hregs rZ (by decide) (by decide) (by decide)).trans hz] at hcond
        | zero =>
          obtain ⟨_, _, _, hRr, _, _, hregs, _⟩ := hk
          have cONE := (hregs rONE (by decide) (by decide) (by decide)).trans h1
          exact ⟨trivial, by simp +decide [nlB2, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
            RAMBinOp.eval, hRr, cONE]; simp only [hB₀, nlAlloc]; omega⟩)
    exact (hD0.seqC (hDF0.seqC (hL.seqC hEp (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ => trivial))
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ => trivial))
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ => trivial)).len_eq rfl
  simpa [ndesList, Computational.Proofs.WordRAM.Native.DesList.layEnc_list] using hP_all

theorem ntagOne_t {t : Ty S} {L : Lay t} {A : NDesI w enc L} (hA : NDesIT A) :
    NTagIT (ntagOne A) := by
  intro ι spec _ _ M p o v hl hv hc
  exact (hA (spec := spec) M p o v (tagOK_one hl) hv hc).mono
    (fun _ _ h => tagPay_one L v ▸ h.1) (fun _ _ _ => le_rfl)

theorem ntagCons_t {t u : Ty S} {L : Lay t} {T : TagLay u} {A : NDesI w enc L}
    {B : NTagI w enc T} (hA : NDesIT A) (hB : NTagIT B) :
    NTagIT (ntagCons A B) := by
  intro ι spec _ _ M p o v hl hv hc
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) (show BlockAt p o (ntagConsCode A B o) from hc)
  have hEl : (ntagP ++ (B.code (o + 1 + 8) ++ desRestoreR)).length = 8 + (B.len + 2) := by
    simp [ntagP, desSumArmP, desRestoreR, B.code_length]; omega
  simp only [hEl] at hbr hj hT
  have hTl : (desSumArmP rZ ++ (A.code (o + (8 + (B.len + 2)) + 2 + 7) ++ desRestoreR)).length =
      7 + (A.len + 2) := by simp [desSumArmP, desRestoreR, A.code_length]; omega
  simp only [hTl] at hj
  have hP : ∃ g, DetBT (spec := spec) w M p o ((8 + (B.len + 2)) + 2 + (7 + (A.len + 2)))
      (fun c => NDesPre w (tagPay enc (TagLay.cons L T) v) (ntagConsAlloc A B v) c ∧
        c.data.regs rD = (TagLay.cons L T).idx v ∧ Fits w ((TagLay.cons L T).idx v)) g
      (fun _ _ => True) (ntagConsTime A B v)
      (fun c => c.data.regs regHp + ntagConsAlloc A B v) := by
    cases v with
    | inl a =>
        rw [tagPay_inl, idx_inl]
        have hla := tagOK_inl hl
        obtain ⟨hPb, hrest⟩ := blockAt_app hT (by rfl : (desSumArmP rZ).length = 7)
        obtain ⟨hAc, hRb⟩ := blockAt_app hrest (A.code_length _)
        obtain ⟨gA, hAd⟩ := hA.detBT (spec := spec) M p _ a hla hv hAc
        refine detBT_point _ _ _ (fun c0 _ ⟨hpre, hD0, _⟩ => ?_)
        have hpre0 : NDesPre w ([] ++ layEnc enc L a) (1 + 2 + A.alloc a) c0 := hpre
        have hRhp := hpre.Rhp
        have hfit := hpre.fitH
        simp only [ntagConsAlloc] at hfit
        have h1Z : c0.data.regs rZ = 0 := hpre.zero
        have h1ONE : c0.data.regs rONE = 1 := hpre.one
        obtain ⟨mP, rPR, rPHp, rPo⟩ :=
          desSumArmP_facts rZ (Or.inl rfl) (goto c0 (o + (8 + (B.len + 2)) + 2)) h1ONE
        simp only [goto_data, h1Z] at mP rPR rPHp rPo
        have hsafeP : SafeAll w (desSumArmP rZ) (goto c0 (o + (8 + (B.len + 2)) + 2)) := by
          simp +decide [desSumArmP, goto, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1ONE]
          exact ⟨fits_mono hfit (by omega), fits_mono hfit (by omega), fits_mono hfit (by omega)⟩
        have htchP : InstrsTouchedBelow (c0.data.regs regHp + (1 + 2 + A.alloc a))
            (desSumArmP rZ) (goto c0 (o + (8 + (B.len + 2)) + 2)) := by
          simp +decide [desSumArmP, goto, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
            RAMBinOp.eval, h1ONE]
          omega
        obtain ⟨_, hE2⟩ := arm_coreQ_BT (spec := spec) (M := M) (p := p) (enc := enc)
          (Q := fun _ => True) a [] _ _ _ _ gA (desSumArmP rZ) 7 1
          (o + (8 + (B.len + 2)) + 2) c0 (goto c0 (o + (8 + (B.len + 2)) + 2)) rfl hPb
          (hAd.mono (fun _ h => h.1) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) le_rfl)
          hRb hpre0 hsafeP htchP (by omega) (by omega)
          (by rw [rPo rSB (by decide) (by decide) (by decide) (by decide)]; rfl)
          (fun i hi hR' hh => rPo i hR' (nscr_ne hi).2.1 (nscr_ne hi).2.2.2.2.1 hh)
          (fun x hx hout => by
            rw [mP, Function.update_of_ne (by rcases hout with h | h <;> omega),
              Function.update_of_ne (by rcases hout with h | h <;> omega),
              Function.update_of_ne hx])
          trivial
        exact ⟨_, (detBT_ite_true (.eq rD rZ) (Pre := fun c => c = c0)
          (B := fun _ => c0.data.regs regHp + ntagConsAlloc A B (.inl a)) hbr hj hE2
          (fun c _ ec => by subst c; simp [condHolds, hD0, h1Z])
          (fun _ _ ec => by rw [ec]) (fun _ _ _ => le_rfl)).mono
          (fun _ e => e) (fun _ _ _ _ _ => trivial) (fun _ _ _ => le_rfl) le_rfl⟩
    | inr bv =>
        rw [tagPay_inr, idx_inr]
        have hla := tagOK_inr hl
        obtain ⟨hPb, hrest⟩ := blockAt_app hE (by rfl : ntagP.length = 8)
        obtain ⟨hBc, hRb⟩ := blockAt_app hrest (B.code_length _)
        obtain ⟨gB, hBd⟩ := hB.detBT (spec := spec) M p _ bv hla hv hBc
        refine detBT_point _ _ _ (fun c0 _ ⟨hpre, hD0, hfD⟩ => ?_)
        have hpre0 : NDesPre w ([] ++ tagPay enc T bv) (1 + 2 + B.alloc bv) c0 := hpre
        have hRhp := hpre.Rhp
        have hfit := hpre.fitH
        simp only [ntagConsAlloc] at hfit
        have h1Z : c0.data.regs rZ = 0 := hpre.zero
        have h1ONE : c0.data.regs rONE = 1 := hpre.one
        obtain ⟨mP, rPR, rPHp, rPD, rPo⟩ := ntagP_facts (goto c0 (o + 1)) h1ONE
        simp only [goto_data] at mP rPR rPHp rPD rPo
        have hsafeP : SafeAll w ntagP (goto c0 (o + 1)) := by
          simp +decide [ntagP, desSumArmP, goto, SafeAll, Safe, exec, set_regs, RAMBinOp.eval,
            h1ONE, hD0]
          exact ⟨fits_mono hfD (by omega), fits_mono hfit (by omega), fits_mono hfit (by omega),
            fits_mono hfit (by omega)⟩
        have htchP : InstrsTouchedBelow (c0.data.regs regHp + (1 + 2 + B.alloc bv))
            ntagP (goto c0 (o + 1)) := by
          simp +decide [ntagP, desSumArmP, goto, InstrsTouchedBelow, InstrTouchedBelow, exec,
            set_regs, RAMBinOp.eval, h1ONE]
          omega
        obtain ⟨_, hE2⟩ := arm_coreQ_BT (spec := spec) (M := M) (p := p) (enc := enc)
          (Q := fun c => c.data.regs rD = T.idx bv ∧ Fits w (T.idx bv)) bv [] _ _ _ _ gB
          ntagP 8 1 (o + 1) c0 (goto c0 (o + 1)) rfl hPb hBd hRb hpre0 hsafeP htchP
          (by omega) (by omega)
          (by rw [rPo rSB (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl)
          (fun i hi hR' hh => rPo i hR' (nscr_ne hi).2.1 (nscr_ne hi).2.2.2.2.1 hh
            (nscr_ne hi).2.2.2.1)
          (fun x hx hout => by
            rw [mP, Function.update_of_ne (by rcases hout with h | h <;> omega),
              Function.update_of_ne (by rcases hout with h | h <;> omega),
              Function.update_of_ne hx])
          ⟨by rw [rPD, hD0]; rfl, fits_mono hfD (by omega)⟩
        exact ⟨_, (detBT_ite_false (.eq rD rZ) (Pre := fun c => c = c0)
          (B := fun _ => c0.data.regs regHp + ntagConsAlloc A B (.inr bv)) hbr hj hE2
          (fun c _ ec => by subst c; simp [condHolds, hD0, h1Z])
          (fun _ _ ec => by rw [ec]) (fun _ _ _ => le_rfl)).mono
          (fun _ e => e) (fun _ _ _ _ _ => trivial) (fun _ _ _ => le_rfl) le_rfl⟩
  obtain ⟨_, hP'⟩ := hP
  exact hP'.toBlockTouched

theorem ndesTag_t {t : Ty S} {T : TagLay t} {B : NTagI w enc T} (hB : NTagIT B)
    (hdep : TagLay.depth T < 2 ^ w) :
    NDesIT (ndesTag (rdAll w) B hdep) := by
  intro ι spec _ _ M p o v hl hv hc
  obtain ⟨hRd, hR1⟩ := blockAt_app hc (rdNat_length o)
  obtain ⟨hCp, hBc⟩ := blockAt_app (b₁ := [_]) hR1 rfl
  rw [List.length_singleton] at hBc
  obtain ⟨gB, hBd⟩ := hB.detBT (spec := spec) M p (o + 48 + 1) v (layOK_tag hl) hv hBc
  obtain ⟨gN, hN0⟩ := rdNatOK (spec := spec) (w := w) (M := M) (p := p) o (T.idx v) hRd
  have hidx : T.idx v < 2 ^ w := lt_of_le_of_lt (idx_le_depth T v) hdep
  have hmin : min (T.idx v) (2 ^ w - 1) = T.idx v := Nat.min_eq_left (Nat.le_sub_one_of_lt hidx)
  have hNT := DetBT.of_detB_blockTouched hN0
    (rdNat_blockTouched (spec := spec) (w := w) (M := M) (p := p) (T.idx v) o hRd)
  rw [rdNat_length, hmin] at hNT
  have hN' := hNT.mono
    (Pre' := NDesPre w (BitCodec.encode (T.idx v) ++ tagPay enc T v) (B.alloc v))
    (Q' := fun c c' => NDesPre w (BitCodec.encode (T.idx v) ++ tagPay enc T v) (B.alloc v) c ∧
      RdPost (BitCodec.encode (T.idx v)) (T.idx v) c c')
    (B' := fun c => c.data.regs regHp + B.alloc v)
    (fun _ h => rdPre_prefix h)
    (fun c _ h hq => ⟨h, hq⟩)
    (fun c _ h => by
      have hsR := h.sR; have hRhp := h.Rhp
      have hdiv : (c.data.regs rSB + (BitCodec.encode (T.idx v)).length) / w ≤
          (c.data.regs rSB + (BitCodec.encode (T.idx v) ++ tagPay enc T v).length) / w :=
        Nat.div_le_div_right (by simp)
      omega)
    le_rfl
  have hC := detBT_straight (spec := spec) (w := w) (M := M) (p := p) [.copy rD rN] (o + 48)
    (Pre := fun _ => True) (B := fun _ => 0) hCp
    (fun _ _ => by simp [SafeAll, Safe])
    (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])
  have hNC := detBT_seq hN' hC (fun _ _ _ _ => trivial)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => Nat.zero_le _)
  have hAll := detBT_seq hNC hBd
    (fun c _ _ ⟨⟨hpre, hN, hSB, hM, hRg⟩, _⟩ => by
      obtain ⟨hw0, h1, h0, hwr, hbits, hsR, hRhp, hfitS, hfitH⟩ := hpre
      obtain ⟨_, hbPay⟩ := Computational.Proofs.WordRAM.Native.Bits.bitsAt_append.mp hbits
      simp only [List.length_append] at hsR hfitS hfitH
      have hdiv : (c.data.regs rSB + (BitCodec.encode (T.idx v)).length +
          (tagPay enc T v).length) / w =
          (c.data.regs rSB + ((BitCodec.encode (T.idx v)).length + (tagPay enc T v).length)) / w :=
        by rw [Nat.add_assoc]
      obtain ⟨mC, rCD, rCo⟩ := Computational.Proofs.WordRAM.Native.DesTag.cpD_facts (gN c)
      refine ⟨⟨hw0,
        (rCo rONE (by decide)).trans
          ((hRg rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1),
        (rCo rZ (by decide)).trans
          ((hRg rZ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0),
        (rCo rWR (by decide)).trans
          ((hRg rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hwr),
        ?_, ?_, ?_, ?_, ?_⟩, rCD.trans hN, hidx⟩
      · rw [mC, hM, rCo rC (by decide),
          hRg rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          rCo rSB (by decide), hSB]
        exact hbPay
      · rw [rCo rC (by decide),
          hRg rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          rCo rSB (by decide), hSB, rCo rR (by decide),
          hRg rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        omega
      · rw [rCo rR (by decide),
          hRg rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          rCo regHp (by decide),
          hRg regHp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hRhp
      · rw [rCo rC (by decide),
          hRg rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          rCo rSB (by decide), hSB]
        exact fits_mono hfitS (by omega)
      · rw [rCo regHp (by decide),
          hRg regHp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact fits_mono hfitH (by omega))
    (fun _ _ _ => le_rfl)
    (fun c _ _ ⟨⟨_, _, _, _, hRg⟩, _⟩ => by
      obtain ⟨_, _, rCo⟩ := Computational.Proofs.WordRAM.Native.DesTag.cpD_facts (gN c)
      rw [rCo regHp (by decide),
        hRg regHp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
  simpa [ndesTag, layEnc_tag] using hAll.toBlockTouched

end LeavesAndNodes

/-! ### Full recursion (`Computational.Proofs.WordRAM.Native.Des.ndes` / `Computational.Proofs.WordRAM.Native.Des.ntag`) and `DesFOKNT` -/

section FullDes

variable (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)

mutual

/-- **Every `Computational.Proofs.WordRAM.Native.Des.ndes` layout deserializer satisfies `NDesIT`.** -/
theorem ndes_t (hw : 0 < w) : ∀ {t : Ty S} (L : Lay t) (hL : LayW w L),
    NDesIT (ndes w enc hw L hL)
  | _, .unit, _ => ndesUnit_t
  | _, .bool, _ => ndesBool_t hw
  | _, .nat, _ => ndesNat_t
  | _, .natFix k, h => ndesFix_t k h
  | _, .base b fr, _ => ndesBase_t b fr
  | _, .opt L, h => ndesOpt_t (ndes_t hw L h)
  | _, .sum L M, h => ndesSum_t (ndes_t hw L h.1) (ndes_t hw M h.2)
  | _, .prod L M, h => ndesProd_t (ndes_t hw L h.1) (ndes_t hw M h.2)
  | _, .list L, h => ndesList_t (ndes_t hw L h)
  | _, .tag T, h => ndesTag_t (ntag_t hw T h.2) h.1

/-- **Every `Computational.Proofs.WordRAM.Native.Des.ntag` tag-chain walker satisfies `NTagIT`.** -/
theorem ntag_t (hw : 0 < w) : ∀ {t : Ty S} (T : TagLay t) (hT : TagW w T),
    NTagIT (ntag w enc hw T hT)
  | _, .one L, h => ntagOne_t (ndes_t hw L h)
  | _, .cons L T, h => ntagCons_t (ndes_t hw L h.1) (ntag_t hw T h.2)

end

end FullDes

/-- `QueryGN.DesFOKN` paired with `BlockTouched` (`< c.data.regs regHp + tD bs.length`). -/
@[expose] def DesFOKNT {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len hb : Nat) (inp off inLen dstR : Fin numRegs)
    (Keep : Fin numRegs → Prop) (t : Ty S) (tD : Nat → Nat)
    (In : List Bool → t.denote → Prop) : Prop :=
  DesFOKN (spec := spec) w M enc p o len hb inp off inLen dstR Keep t tD In ∧
  ∀ pre bs v, In bs v →
    BlockTouched (spec := spec) w M p o len
      (DesFPreN w hb inp off inLen (tD bs.length) pre bs)
      (fun c => c.data.regs regHp + tD bs.length)

/-- **`nwCode D` meets `DesFOKNT`** whenever `NDesIT D` holds. -/
theorem nw_desFOKNT {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    {L : Lay t} (D : NDesI w enc L) (hD : NDesIT D) (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (inp off inLen dstR : Fin numRegs) (Keep : Fin numRegs → Prop) (tD : Nat → Nat)
    (In : List Bool → t.denote → Prop) (hr : NwRegs inp off) (hdH : dstR ≠ regHp)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧
      i ≠ rR ∧ i ≠ dstR)
    (hIn : ∀ bs v, In bs v → bs = layEnc enc L v ∧ LayOK enc L v ∧ ValFitsW w enc t v ∧
      D.alloc v + D.time v + bs.length + w + 16 ≤ tD bs.length)
    (hc : BlockAt p o (nwCode D inp off dstR o)) :
    DesFOKNT (spec := spec) w M enc p o (8 + D.len + 1) hb inp off inLen dstR Keep t tD In := by
  refine ⟨nw_desFOKN D hw M p o hb inp off inLen dstR Keep tD In hr hdH hKeep hIn hc,
    fun pre bs v hv => ?_⟩
  obtain ⟨hbs, hl, hvf, hbd⟩ := hIn bs v hv; subst hbs
  obtain ⟨hbP, hrest⟩ := blockAt_app hc (nwP_length w inp off)
  obtain ⟨hbD, hbL⟩ := blockAt_app hrest (D.code_length (o + 8))
  rw [show o + 8 + D.len = o + (8 + D.len) by omega] at hbL
  obtain ⟨_, hDd⟩ := hD.detBT (spec := spec) M p (o + 8) v hl hvf hbD
  have hplen : ∀ xs : List Bool, (packBits w xs).length = wordsFor w xs.length :=
    fun xs => packBits_length hw xs
  refine bt_point (fun c0 _ hpre => ?_)
  set B₀ := c0.data.regs regHp + tD (layEnc enc L v).length with hB₀
  obtain ⟨m1, rWR1, rONE1, rZ1, rC1, rSB1, rR1, rHp1, -⟩ := nwP_facts (w := w) hr c0
  have hD1 := bpt_noMem (spec := spec) (w := w) (M := M) (p := p) (nwP w inp off) hbP
    (by simp [nwP, AutoTouchedMacroCore.isNoMemSimpleAll, AutoTouchedMacroCore.isNoMemSimple])
    (Pre := fun c => c = c0) (Post := fun _ c' => c' = execs (nwP w inp off) c0) (B := fun _ => B₀)
    (fun c _ ec => ec ▸ rfl)
  have h1 := hD1.seq (bpt_of_detBT hDd) (fun _ _ _ => le_rfl)
    (fun c c₁ _ ec _ ec₁ => by
      subst ec; subst ec₁
      obtain ⟨hoff, -, hW, hin, -, -, hfit⟩ := hpre
      rw [hplen, List.length_append] at hin
      have hdiv := div_le_wordsFor (w := w) (pre.length + (layEnc enc L v).length)
      have hsp := div_split hw pre.length (layEnc enc L v).length
      have hmod := Nat.mod_lt pre.length hw
      have h2 := Nat.div_le_div_right (c := w) (Nat.le_add_right pre.length (layEnc enc L v).length)
      rw [hoff] at rC1 rSB1
      exact ⟨⟨hw, rONE1, rZ1, rWR1,
        by rw [m1, rC1, rSB1]
           exact Computational.Proofs.WordRAM.Native.DesFOKN.bitsAt_norm hw
             (Computational.Proofs.WordRAM.Native.Bits.bitsAt_of_packBits_append hw hW),
        by rw [rC1, rSB1, rR1]; omega, by rw [rR1, rHp1]; omega,
        by rw [rC1, rSB1]; exact fits_mono hfit (by omega),
        by rw [rHp1]; exact fits_mono hfit (by omega)⟩, by rw [rHp1]; simp only [hB₀]; omega⟩)
    (fun _ _ c₂ _ _ ec₁ ⟨_, _, _, _, _, regsD⟩ => by subst ec₁; exact (regsD rR (by decide) (by decide)).trans rR1)
  have hL := simple_blockPostTouched (spec := spec) (w := w) (M := M) (p := p) [.load dstR rR] hbL rfl
    (Pre := fun d => d.data.regs rR = c0.data.regs regHp + 1) (Post := fun _ _ => True)
    (B := fun _ => B₀) (fun _ _ hR' _ => ⟨trivial, by simp [InstrsTouchedBelow, InstrTouchedBelow, hR', hB₀]; omega⟩)
  exact (h1.seqC hL (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ => trivial)).len_eq (by simp [nwP])

/-- **The full native deserializer `Computational.Proofs.WordRAM.Native.Des.ndes` meets `DesFOKNT`.** -/
theorem ndes_desFOKNT {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    (L : Lay t) (hL : LayW w L) (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (inp off inLen dstR : Fin numRegs) (Keep : Fin numRegs → Prop) (tD : Nat → Nat)
    (In : List Bool → t.denote → Prop) (hr : NwRegs inp off) (hdH : dstR ≠ regHp)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧
      i ≠ rR ∧ i ≠ dstR)
    (hIn : ∀ bs v, In bs v → bs = layEnc enc L v ∧ LayOK enc L v ∧ ValFitsW w enc t v ∧
      (ndes w enc hw L hL).alloc v + (ndes w enc hw L hL).time v + bs.length + w + 16 ≤
        tD bs.length)
    (hc : BlockAt p o (nwCode (ndes w enc hw L hL) inp off dstR o)) :
    DesFOKNT (spec := spec) w M enc p o (8 + (ndes w enc hw L hL).len + 1) hb inp off inLen dstR
      Keep t tD In :=
  nw_desFOKNT (ndes w enc hw L hL) (ndes_t w enc hw L hL) hw M p o hb inp off inLen dstR Keep tD In
    hr hdH hKeep hIn hc

/-- **The full native deserializer `Computational.Proofs.WordRAM.Native.Des.ndes` meets `DesFOKNT` with monotone budget `ndesTD L w`.** -/
theorem ndes_desFOKNT' {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    (L : Lay t) (hL : LayW w L) (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (inp off inLen dstR : Fin numRegs) (Keep : Fin numRegs → Prop)
    (In : List Bool → t.denote → Prop) (hr : NwRegs inp off) (hdH : dstR ≠ regHp)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧
      i ≠ rR ∧ i ≠ dstR)
    (hIn : ∀ bs v, In bs v → bs = layEnc enc L v ∧ LayOK enc L v ∧ ValFitsW w enc t v)
    (hc : BlockAt p o (nwCode (ndes w enc hw L hL) inp off dstR o)) :
    DesFOKNT (spec := spec) w M enc p o (8 + (ndes w enc hw L hL).len + 1) hb inp off inLen dstR
      Keep t (ndesTD L w) In := by
  refine ndes_desFOKNT L hL hw M p o hb inp off inLen dstR Keep _ In hr hdH hKeep
    (fun bs v hv => ?_) hc
  obtain ⟨rfl, hl, hvf⟩ := hIn bs v hv
  refine ⟨rfl, hl, hvf, ?_⟩
  have := ndes_cost (enc := enc) hw L hL v
  unfold ndesTD
  nlinarith [this]

end Des

end Computational.Proofs.WordRAM.Compile.Touched.Native
