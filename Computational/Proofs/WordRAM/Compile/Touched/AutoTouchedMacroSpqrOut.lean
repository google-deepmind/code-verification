/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroSpqrOutV1 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCfg -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroTac -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitPure -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateSplitOut -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit -- proof-setup: allow-public-import

/-!
# Compositional Touched-Address Proof for `spqrSplitOut` (`AutoTouchedMacroSpqrOut`)

Compact `AutoTouchedMacroCfg` (`cfgCheck_mono`) + `MonoPT` touched-address proof for the full
`spqrSplitOut` emitter (`2,571` instructions), paired with `spqrSplitOut_some_det 0 Unit` via
`MonoPT.toExitsTouched_of_detB_time` under ceiling `OCeil hpDyn t0 c = hpDyn + 20000 + (c.time - t0)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroSpqrOut

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits)
open CryptoVerification.E2E (Bytes)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.RamLib.Run (mem_support_obind runIn_out runIn_sub InR)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll execs_cons execs_nil execs_append
  execs_time)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF
  u1 u2 u3 u4 u5 rdCode wrCode stepCode bodyCode copyLoop copyLoop_length)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord (lebLenCode lebLenBody)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes (SliceRef SliceChain FlatPqState
  FlatSpqrSlots FlatPqState.Valid FlatVn.Valid FlatChain.Valid FlatLink.Valid FlatDir.Valid
  FlatV1.Valid slotsToFlat readLinkAt readDirAt rSpqrOk SpqrParseMPost spqrMDecode)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitPure (spqrMDecode_some)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse (rHpBase spqrV1ListCost)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateSplitOut (
  sRem sCur sPtsFwd sPolFwd sDecFwd sPtsSum sPolSum sDecSum sAuthL sUcL sEncL sDecL sChkL
  sTmp0 sTmp1 sTmp2 sTmp3 sTmp4 sDirPtr sDirCtr sDirNxt sEntHdr sEntTl sEntCnt sEntRem
  sLnkHdr sLnkTl sLnkIdx sSide sSndOpt sRes
  ldScr stScr ldSlotHi ldSlotLo spqrOutNone initSomeCode mask64XACode addMod64Code
  revSlowInner revSlowCode revNodeBody revAndSumLoop rev3Body rev3Loop revAll3Code
  u64FldLenCode bytesFldLenCode add5BytesLenBody add5BytesLenLoop
  calcAuthAndUcLenCode calcEncDecLenCode calcChkBody calcChkLoop calcChkLenCode
  openV1OutCode closeBytesBlobCode emitCByteWriteArm emitCByteReg emitCLit
  emitCVarStep emitCVarBody emitCVarLoop emitCVar emitCU64RegTag emitCSubHdr
  emitCFramedPrep emitCFramedBytes emitCSliceUncond emitUc5BytesBody emitUc5BytesLoop
  emitV1OuterHdr emitV1UcCode repActiveProbe emitCRepBody emitCRepLoop emitCRepSlices
  loadDecKeyByte emitPhaseScBody emitPhaseScLoop emitPhaseRepBody emitPhaseRepLoop
  emitEncDecPhaseBody emitEncDecPhaseLoop emitV1EncDecCode
  v1NonZeroArm v1EmptyArm v1NoneArm buildOptV1Code
  initBitRegsCode allocWordBlobCode allocClampedSliceCode buildOptParamsCode buildOptVnCode
  rd36FastCode packBE32Code packLE32Code bv256Body bv256Loop prevEntryBody prevEntryLoop
  buildOptDirCode linkSideBody linkSideLoop linksOuterBody linksOuterLoop buildOptChCode
  finishOutCode spqrOutSome spqrSplitOut spqrOutBound spqrSplitOutLen spqrSplitOut_some_det)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (spqrStateSplitX)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (BlockExitsTouched TouchedBelow
  InstrTouchedBelow InstrsTouchedBelow isSimpleAll)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore (blockAt_split_wp
  blockAt_of_eq blockAt_iteCode_parts runIn_branch_inv isNoMemSimpleAll isSimpleAll_of_noMemSimpleAll
  noMemSimpleAll_instrsTouchedBelow execs_mem_of_noMemSimpleAll progPreserves execs_preserves)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroMono (MonoPT MonoInv
  MonoPT.len_eq MonoPT.off_eq MonoPT.mono MonoPT.simple MonoPT.seq MonoPT.iteLe
  MonoPT.whileLoopLe MonoPT.toExitsTouched_of_detB_time MonoInv.nil MonoInv.simple MonoInv.seq
  MonoInv.iteCodeLe MonoInv.iteCodeCondLe MonoInv.rawWhileLe MonoInv.rawWhileCondLe
  blockAt_rawWhile_parts)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCfg (shiftInstr shiftCode
  shiftCode_nil shiftCode_cons shiftCode_append shiftCode_length shiftCode_iteCode
  CfgSpec CfgInv cfgCheck cfgCheck_mono)

open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroSpqrOutV1 (
  mul_div_le_self div_add_le blockAt_reassoc mseq isNoJump shiftCode_noJump
  shiftCode_ldScr shiftCode_stScr shiftCode_ldSlotLo shiftCode_allocWordBlob
  shiftCode_buildOptParams OCeil oCeil_goto BaseInv baseInv_goto SlotsOK slotsOK_of_flat v1_hA
  ChainOK chainOK_of_sliceChain chainOK_mono_lo fRdAll fWrAll baseCfgSpec cfgBase_mono noMem_mono
  wrCode_mono allocClamped_mono buildOptV1_mono)

/-! ## §4. Stage 2 (`buildOptVnCode`), Stage 3 (`buildOptChCode`), and Top-Level Theorem -/

section StagesVnCh

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private theorem initBitRegs_mono {hp hpDyn fp t0 o : Nat} {m_in : Nat → Nat}
    (hb : BlockAt p o (initBitRegsCode w)) :
    MonoPT (spec := spec) w M p o 9 (BaseInv hp hpDyn fp t0 m_in)
      (fun c c' => (BaseInv hp hpDyn fp t0 m_in c' ∧ c'.data.regs xW = w) ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c')
      (OCeil hpDyn t0) :=
  MonoPT.simple (initBitRegsCode w) hb rfl fun c _ hB _ =>
    ⟨⟨⟨⟨by have := hB.1; simp only [execs_time]; omega, by det_simp [initBitRegsCode, hB.2.1],
        by det_simp [initBitRegsCode, hB.2.2.1], by det_simp [initBitRegsCode]; exact hB.2.2.2.1,
        fun z hz => by det_simp [initBitRegsCode]; exact hB.2.2.2.2.1 z hz,
        by det_simp [initBitRegsCode]; exact hB.2.2.2.2.2.1,
        by det_simp [initBitRegsCode]; have := hB.2.2.2.2.2.2; omega⟩,
      by det_simp [initBitRegsCode]⟩, by simp only [OCeil, execs_time]; omega⟩,
     noMemSimpleAll_instrsTouchedBelow _ (by unfold initBitRegsCode isNoMemSimpleAll; rfl) c⟩

set_option maxRecDepth 2000 in
/-- Stage 2 (`buildOptVnCode`, `219` instrs): `initBitRegs` + `allocClamped` + ONE `cfgBase_mono`! -/
private theorem buildOptVn_mono {hp hpDyn fp t0 x n o : Nat} {m_in : Nat → Nat}
    (hw : 64 ≤ w) (h256 : hp + 256 ≤ hpDyn) (hSl : SlotsOK m_in hp x n)
    (hA : m_in hp + 9 * n / w + 1 ≤ hp) (hb : BlockAt p o (buildOptVnCode w o)) :
    MonoInv (spec := spec) w M p o 219 (BaseInv hp hpDyn fp t0 m_in) (OCeil hpDyn t0) := by
  let keepW : Fin numRegs → Bool := fun i => decide (i = regFp ∨ i = xW)
  have hCfgW : ∀ {o' l : Nat} (code0 : List (RAMInstr numRegs)),
      BlockAt p o' (shiftCode o' code0) → code0.length = l →
      cfgCheck (baseCfgSpec keepW fWrAll) code0 = true →
      MonoInv (spec := spec) w M p o' l (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ c.data.regs xW = w) (OCeil hpDyn t0) :=
    fun code0 hbi hl hchk =>
    cfgBase_mono keepW fWrAll code0 hbi hl h256 (by decide) hchk (fun _ h => by simp [fWrAll] at h; omega)
      fun _ _ _ hW _ _ hr _ => (hr xW (by decide)).trans hW
  have hb' := blockAt_reassoc hb (b := initBitRegsCode w ++ ((ldSlotLo 1 xA ++ [.const u1 0]) ++
      iteCode (.eq xA u1)
        ((ldSlotLo 2 xS ++ ldSlotLo 3 xE) ++ (allocClampedSliceCode 64 (o + 26) ++
          (stScr sTmp0 u2 ++ ldSlotLo 4 xA ++ allocWordBlobCode 32 ++ stScr sTmp1 u2 ++
           ldSlotLo 5 xA ++ allocWordBlobCode 32 ++ stScr sTmp2 u2 ++ buildOptParamsCode 6 (o + 122) ++
           [.copy u3 regHp, .const u4 1, .bin .add u1 u3 u4, .store u3 u1] ++ ldScr sTmp0 u4 ++
           [.store u1 u4, .const u4 2, .bin .add u1 u3 u4, .const u4 3, .bin .add u4 u3 u4, .store u1 u4] ++
           ldScr sTmp1 u1 ++ [.store u4 u1, .const u1 4, .bin .add u1 u3 u1, .const u4 5, .bin .add u4 u3 u4, .store u1 u4] ++
           ldScr sTmp2 u1 ++ [.store u4 u1, .const u1 6, .bin .add u1 u3 u1, .store u1 u2, .const u4 7, .bin .add regHp u3 u4] ++
           ldScr sRes u2 ++ [.const u4 3, .bin .add u2 u2 u4, .store u2 u3])))
        (ldScr sRes u2 ++ [.const u4 3, .bin .add u2 u2 u4, .const u1 0, .store u2 u1]) (o + 15)))
    (by simp only [buildOptVnCode, List.append_assoc])
  obtain ⟨h1, hr1⟩ := blockAt_split_wp 9 hb' rfl
  obtain ⟨h2, h3⟩ := blockAt_split_wp 6 hr1 rfl
  have s3 : MonoInv (spec := spec) w M p (o + 9 + 6) 204
      (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ c.data.regs xW = w) (OCeil hpDyn t0) :=
    MonoInv.iteCodeLe h3 (le := 195) (lt := 7) (by simp) rfl
      (fun _ pc' ⟨hB, hW⟩ => ⟨baseInv_goto pc' hB, hW⟩) (oCeil_goto hpDyn t0)
      (fun hbE => by
        obtain ⟨e1, er1⟩ := blockAt_split_wp 10 hbE rfl
        obtain ⟨e2, e3⟩ := blockAt_split_wp 61 er1 (by simp)
        have se1 : MonoPT (spec := spec) w M p _ 10 (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ c.data.regs xW = w)
            (fun c c' => (BaseInv hp hpDyn fp t0 m_in c' ∧ c'.data.regs xW = w ∧ c'.data.regs xS ≤ n + 80000 ∧ True) ∧
              OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
          MonoPT.simple _ e1 rfl fun c _ ⟨hB, hW⟩ _ => by
            have hxf := hB.2.2.1; have h2m : c.data.mem (hp + 2) = m_in (hp + 2) := hB.2.2.2.2.1 _ (by omega)
            refine ⟨⟨⟨⟨by have := hB.1; simp only [execs_time]; omega, by det_simp [ldSlotLo, hB.2.1],
                by det_simp [ldSlotLo, hxf], by det_simp [ldSlotLo]; exact hB.2.2.2.1,
                fun z hz => by det_simp [ldSlotLo]; exact hB.2.2.2.2.1 z hz,
                by det_simp [ldSlotLo]; exact hB.2.2.2.2.2.1, by det_simp [ldSlotLo]; have := hB.2.2.2.2.2.2; omega⟩,
              by det_simp [ldSlotLo, hW],
              by det_simp [ldSlotLo, hxf]; rw [show hp + 128 - 64 - 62 = hp + 2 by omega, h2m]; have := hSl.2.1; omega, trivial⟩,
              by simp only [OCeil, execs_time]; omega⟩, ?_⟩
            simp +decide only [ldSlotLo, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
              exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
              true_and, and_true, hxf, OCeil, execs_time, List.length_cons, List.length_nil]
            have := hB.1; omega
        have se2 : MonoPT (spec := spec) w M p _ 61
            (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ c.data.regs xW = w ∧ c.data.regs xS ≤ n + 80000 ∧ True)
            (fun c c' => (BaseInv hp hpDyn fp t0 m_in c' ∧ c'.data.regs xW = w) ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c')
            (OCeil hpDyn t0) :=
          (allocClamped_mono (spec := spec) (w := w) (M := M) (Ex := fun _ => True) hw h256 hSl.1 hA
            (blockAt_of_eq _ e2 (by omega)) (fun _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)).mono
            (fun _ _ h => h) (fun _ _ _ _ _ ⟨⟨hB, hW, _⟩, hle⟩ => ⟨⟨hB, hW⟩, hle⟩) (fun _ _ _ _ _ _ => le_rfl)
        let tailVn0 : List (RAMInstr numRegs) := stScr sTmp0 u2 ++ ldSlotLo 4 xA ++ allocWordBlobCode 32 ++ stScr sTmp1 u2 ++
          ldSlotLo 5 xA ++ allocWordBlobCode 32 ++ stScr sTmp2 u2 ++ buildOptParamsCode 6 35 ++
          [.copy u3 regHp, .const u4 1, .bin .add u1 u3 u4, .store u3 u1] ++ ldScr sTmp0 u4 ++
          [.store u1 u4, .const u4 2, .bin .add u1 u3 u4, .const u4 3, .bin .add u4 u3 u4, .store u1 u4] ++
          ldScr sTmp1 u1 ++ [.store u4 u1, .const u1 4, .bin .add u1 u3 u1, .const u4 5, .bin .add u4 u3 u4, .store u1 u4] ++
          ldScr sTmp2 u1 ++ [.store u4 u1, .const u1 6, .bin .add u1 u3 u1, .store u1 u2, .const u4 7, .bin .add regHp u3 u4] ++
          ldScr sRes u2 ++ [.const u4 3, .bin .add u2 u2 u4, .store u2 u3]
        have se3 : MonoInv (spec := spec) w M p _ 124 (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ c.data.regs xW = w) (OCeil hpDyn t0) :=
          hCfgW (l := 124) tailVn0 (by
            have ht : shiftCode (o + 9 + 6 + 1 + 10 + 61) tailVn0 =
                stScr sTmp0 u2 ++ ldSlotLo 4 xA ++ allocWordBlobCode 32 ++ stScr sTmp1 u2 ++
                ldSlotLo 5 xA ++ allocWordBlobCode 32 ++ stScr sTmp2 u2 ++ buildOptParamsCode 6 (o + 122) ++
                [.copy u3 regHp, .const u4 1, .bin .add u1 u3 u4, .store u3 u1] ++ ldScr sTmp0 u4 ++
                [.store u1 u4, .const u4 2, .bin .add u1 u3 u4, .const u4 3, .bin .add u4 u3 u4, .store u1 u4] ++
                ldScr sTmp1 u1 ++ [.store u4 u1, .const u1 4, .bin .add u1 u3 u1, .const u4 5, .bin .add u4 u3 u4, .store u1 u4] ++
                ldScr sTmp2 u1 ++ [.store u4 u1, .const u1 6, .bin .add u1 u3 u1, .store u1 u2, .const u4 7, .bin .add regHp u3 u4] ++
                ldScr sRes u2 ++ [.const u4 3, .bin .add u2 u2 u4, .store u2 u3] := by
              dsimp only [tailVn0]
              simp only [shiftCode_append, shiftCode_cons, shiftCode_nil, shiftInstr, shiftCode_buildOptParams,
                shiftCode_stScr, shiftCode_ldSlotLo, shiftCode_ldScr,
                shiftCode_allocWordBlob, Nat.add_assoc]
            rw [ht]; exact blockAt_reassoc e3 (by simp only [List.append_assoc])) (by decide) (by decide)
        exact (mseq (mseq se1 se2) se3).len_eq rfl)
      (fun hbT => hCfgW (l := 7) (ldScr sRes u2 ++ [.const u4 3, .bin .add u2 u2 u4, .const u1 0, .store u2 u1])
        (by rw [shiftCode_noJump _ _ (by decide)]; exact hbT) rfl (by decide))
  exact (mseq (initBitRegs_mono h1) ((hCfgW (l := 6) (ldSlotLo 1 xA ++ [.const u1 0])
    (by rw [shiftCode_noJump _ _ (by decide)]; exact h2) rfl (by decide)).seq s3 (by omega))).mono
    (fun _ _ h => h) (fun _ _ _ _ _ ⟨hB, hle⟩ => ⟨hB.1, hle⟩) (fun _ _ _ _ _ _ => le_rfl) |>.len_eq rfl

set_option maxHeartbeats 600000 in
/-- Stage 3a: `prevEntryLoop` (`149` instrs) inside `buildOptDirCode`. -/
private theorem prevEntryLoop_mono {hp hpDyn fp t0 x n maxIdx o : Nat} {m_in : Nat → Nat}
    (hw : 64 ≤ w) (h256 : hp + 256 ≤ hpDyn) (hA : (x + 1) + 9 * n / w + 1 ≤ hp)
    (hb : BlockAt p o (prevEntryLoop o)) :
    MonoInv (spec := spec) w M p o 149
      (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ c.data.regs xW = w ∧ c.data.regs xA = x + 1 ∧
        c.data.regs xB = 255 ∧ c.data.regs xS ≤ 9 * n + 720000 + 36 * (c.time - t0) ∧
        hpDyn + 5 ≤ c.data.mem (hp + 128 + sEntHdr) ∧ c.data.mem (hp + 128 + sEntHdr) < c.data.regs regHp ∧
        hpDyn + 5 ≤ c.data.mem (hp + 128 + sEntTl) ∧ c.data.mem (hp + 128 + sEntTl) < c.data.regs regHp ∧
        hpDyn + 5 ≤ c.data.mem (hp + 128 + sLnkHdr) ∧ c.data.mem (hp + 128 + sLnkHdr) < c.data.regs regHp ∧
        hpDyn + 5 ≤ c.data.mem (hp + 128 + sLnkTl) ∧ c.data.mem (hp + 128 + sLnkTl) < c.data.regs regHp ∧
        c.data.mem (hp + 128 + sLnkIdx) < maxIdx ∧ c.data.mem (hp + 128 + sSide) < 2 ∧
        c.data.mem (hp + 128 + sTmp0) ≤ n ∧ c.data.mem (hp + 128 + sEntCnt) ≤ 2201)
      (OCeil hpDyn t0) := by
  let PInv (c : RAMCfg numRegs) : Prop :=
    BaseInv hp hpDyn fp t0 m_in c ∧ c.data.regs xW = w ∧ c.data.regs xA = x + 1 ∧
    c.data.regs xB = 255 ∧ c.data.regs xS ≤ 9 * n + 720000 + 36 * (c.time - t0) ∧
    hpDyn + 5 ≤ c.data.mem (hp + 128 + sEntHdr) ∧ c.data.mem (hp + 128 + sEntHdr) < c.data.regs regHp ∧
    hpDyn + 5 ≤ c.data.mem (hp + 128 + sEntTl) ∧ c.data.mem (hp + 128 + sEntTl) < c.data.regs regHp ∧
    hpDyn + 5 ≤ c.data.mem (hp + 128 + sLnkHdr) ∧ c.data.mem (hp + 128 + sLnkHdr) < c.data.regs regHp ∧
    hpDyn + 5 ≤ c.data.mem (hp + 128 + sLnkTl) ∧ c.data.mem (hp + 128 + sLnkTl) < c.data.regs regHp ∧
    c.data.mem (hp + 128 + sLnkIdx) < maxIdx ∧ c.data.mem (hp + 128 + sSide) < 2 ∧
    c.data.mem (hp + 128 + sTmp0) ≤ n ∧ c.data.mem (hp + 128 + sEntCnt) ≤ 2201
  have hP_g : ∀ c pc', PInv c → PInv (goto c pc') := fun c pc' ⟨hB, hW, hA', hB2, hS, hr⟩ =>
    ⟨baseInv_goto pc' hB, hW, hA', hB2, by simp only [goto]; omega, hr⟩
  have hdivS : ∀ c : RAMCfg numRegs, c.data.regs xS ≤ 9 * n + 720000 + 36 * (c.time - t0) →
      c.data.regs xS / w ≤ 9 * n / w + 11252 + (c.time - t0) := fun c hxS => by
    have hw0 : 0 < w := by omega
    have h1 : c.data.regs xS / w ≤ (9 * n + (720000 + 36 * (c.time - t0))) / w := Nat.div_le_div_right (by omega)
    have h2 := div_add_le (a := 9 * n) (b := 720000 + 36 * (c.time - t0)) hw0
    have h3 := div_add_le (a := 720000) (b := 36 * (c.time - t0)) hw0
    have h4 : 720000 / w ≤ 720000 / 64 := Nat.div_le_div_left hw (by decide)
    have h5 : 36 * (c.time - t0) / w ≤ c.time - t0 := mul_div_le_self (by decide) hw
    omega
  refine MonoInv.rawWhileLe (Inv := PInv) hb (lb := 147) (by simp) (by omega) hP_g (oCeil_goto hpDyn t0) fun hbB => ?_
  have hbB' := blockAt_reassoc hbB (b := rd36FastCode ++ (packBE32Code ++
      (([.const u5 36, .bin .add xS xS u5, .copy u2 regHp, .const u3 32, .store u2 u3,
         .const u4 1, .bin .add u3 u2 u4, .store u3 u1, .const u4 2, .bin .add regHp regHp u4] ++
        stScr sTmp3 u2 ++ [.const u4 1, .bin .add xD regHp u4, .const xP 0, .store xD xP, .bin .add regHp xB u4]) ++
       (bv256Loop (o + 1 + 53) ++
        ([.const u4 1, .bin .sub u2 xD u4, .store u2 xP, .bin .div u3 xB xW, .bin .add regHp xD u3, .bin .add regHp regHp u4] ++
         ldScr sTmp3 u1 ++ [.copy u3 regHp, .store u3 u1, .const u4 1, .bin .add u1 u3 u4, .store u1 u2,
           .const u4 2, .bin .add u2 u3 u4, .store u2 u3, .const u4 1, .bin .add u1 u2 u4, .const u5 0, .store u1 u5] ++
         ldScr sEntTl u4 ++ [.store u4 u2] ++ stScr sEntTl u1 ++ [.const u4 4, .bin .add regHp u3 u4] ++
         ldScr sEntRem u3 ++ [.const u4 1, .bin .sub u3 u3 u4] ++ stScr sEntRem u3 ++ [.const u4 0])))))
    (by simp only [prevEntryBody, List.append_assoc])
  obtain ⟨h1, hr1⟩ := blockAt_split_wp 16 hbB' rfl
  obtain ⟨h2, hr2⟩ := blockAt_split_wp 19 hr1 rfl
  obtain ⟨h3, hr3⟩ := blockAt_split_wp 18 hr2 rfl
  obtain ⟨h4, h5⟩ := blockAt_split_wp 55 hr3 (by simp)
  have s1 : MonoInv (spec := spec) w M p (o + 1) 16 PInv (OCeil hpDyn t0) :=
    MonoInv.simple rd36FastCode h1 rfl (by decide) fun c _ ⟨hB, hW, hxA, hB2, hxS, hr⟩ _ => by
      have hd := hdivS c hxS
      refine ⟨⟨⟨by have := hB.1; simp only [execs_time]; omega, by det_simp [rd36FastCode, hB.2.1],
          by det_simp [rd36FastCode, hB.2.2.1], by det_simp [rd36FastCode]; exact hB.2.2.2.1,
          fun z hz => by det_simp [rd36FastCode]; exact hB.2.2.2.2.1 z hz,
          by det_simp [rd36FastCode]; exact hB.2.2.2.2.2.1, by det_simp [rd36FastCode]; have := hB.2.2.2.2.2.2; omega⟩,
        by det_simp [rd36FastCode, hW], by det_simp [rd36FastCode, hxA], by det_simp [rd36FastCode, hB2],
        by det_simp [rd36FastCode]; omega, by det_simp [rd36FastCode]; exact hr⟩,
        by simp only [OCeil, execs_time]; omega, ?_⟩
      simp +decide only [rd36FastCode, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
        Function.update_apply, ite_true, ite_false, true_and, and_true, hW, hxA, OCeil, execs_time]
      omega
  have s2 : MonoInv (spec := spec) w M p (o + 1 + 16) 19 PInv (OCeil hpDyn t0) :=
    noMem_mono (fun i => decide (i = regFp ∨ i = regHp ∨ i = xF ∨ i = xW ∨ i = xA ∨ i = xB ∨ i = xS))
      packBE32Code h2 rfl (by decide) (by decide)
      (fun c c' ⟨hB, hW, hxA, hB2, hxS, hr⟩ ht hm hr' =>
        ⟨⟨by have := hB.1; omega, (hr' regFp (by decide)).trans hB.2.1, (hr' xF (by decide)).trans hB.2.2.1,
          by rw [hm]; exact hB.2.2.2.1, fun z hz => by rw [hm]; exact hB.2.2.2.2.1 z hz,
          by rw [hr' regHp (by decide)]; exact hB.2.2.2.2.2.1,
          by rw [hr' regHp (by decide)]; have := hB.2.2.2.2.2.2; omega⟩,
         (hr' xW (by decide)).trans hW, (hr' xA (by decide)).trans hxA, (hr' xB (by decide)).trans hB2,
         by rw [hr' xS (by decide)]; omega, by rw [hm, hr' regHp (by decide)]; exact hr⟩)
      (fun _ _ ht _ _ => by simp only [OCeil]; omega)
  -- `s345`: bind `c0` right before `h3` to track `d0 = c0.data.regs regHp + 3` cleanly across `bv256Loop`!
  have s345 : MonoInv (spec := spec) w M p (o + 1 + 16 + 19) 112 PInv (OCeil hpDyn t0) := by
    intro T c0 c' hpc0 hP0 hc'
    set d0 := c0.data.regs regHp + 3; set t_open := c0.time + 18
    let BvInv (c : RAMCfg numRegs) : Prop :=
      t_open ≤ c.time ∧ c.data.regs regFp = fp ∧ c.data.regs xF = hp + 128 ∧ c.data.regs xW = w ∧
      c.data.regs xA = x + 1 ∧ c.data.regs xB = 255 ∧ c.data.regs xD = d0 ∧
      c.data.regs xS ≤ 9 * n + 720000 + 36 * (c.time - t0) ∧ c.data.regs xP ≤ 32 * (c.time - t_open) ∧
      c.data.mem (hp + 128 + sRes) = hpDyn ∧ (∀ z, z < hp + 128 → c.data.mem z = m_in z) ∧
      hpDyn + 5 ≤ c.data.mem (hp + 128 + sEntHdr) ∧ c.data.mem (hp + 128 + sEntHdr) < d0 - 1 ∧
      hpDyn + 5 ≤ c.data.mem (hp + 128 + sEntTl) ∧ c.data.mem (hp + 128 + sEntTl) < d0 - 1 ∧
      hpDyn + 5 ≤ c.data.mem (hp + 128 + sLnkHdr) ∧ c.data.mem (hp + 128 + sLnkHdr) < d0 - 1 ∧
      hpDyn + 5 ≤ c.data.mem (hp + 128 + sLnkTl) ∧ c.data.mem (hp + 128 + sLnkTl) < d0 - 1 ∧
      c.data.mem (hp + 128 + sLnkIdx) < maxIdx ∧ c.data.mem (hp + 128 + sSide) < 2 ∧
      c.data.mem (hp + 128 + sTmp0) ≤ n ∧ c.data.mem (hp + 128 + sEntCnt) ≤ 2201
    have hd0_lo : hpDyn + 8 ≤ d0 := by have := hP0.1.2.2.2.2.2.1; omega
    have hd0_hi : d0 ≤ hpDyn + 203 + (c0.time - t0) := by have := hP0.1.2.2.2.2.2.2; omega
    have s3 : MonoPT (spec := spec) w M p (o + 1 + 16 + 19) 18 (fun c => c0 = c)
        (fun c c1 => BvInv c1 ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c1) (OCeil hpDyn t0) :=
      MonoPT.simple _ h3 rfl fun c _ hEq _ => by
        rcases hEq with rfl
        obtain ⟨hB, hW, hxA, hB2, hxS, hEH1, hEH2, hET1, hET2, hLH1, hLH2, hLT1, hLT2, hLI, hSd, hT0, hEC⟩ := hP0
        let cs3 := [.const u5 36, .bin .add xS xS u5, .copy u2 regHp, .const u3 32, .store u2 u3,
          .const u4 1, .bin .add u3 u2 u4, .store u3 u1, .const u4 2, .bin .add regHp regHp u4] ++
          stScr sTmp3 u2 ++ [.const u4 1, .bin .add xD regHp u4, .const xP 0, .store xD xP, .bin .add regHp xB u4]
        have hxf := hB.2.2.1; have hge := hB.2.2.2.2.2.1
        have hne : ∀ z, z ≠ c0.data.regs regHp → z ≠ c0.data.regs regHp + 1 → z ≠ hp + 128 + sTmp3 →
            z ≠ c0.data.regs regHp + 3 → (execs cs3 c0).data.mem z = c0.data.mem z := fun z h1 h2 h3 h4 => by
          dsimp only [cs3]; det_simp [stScr, sTmp3, hxf]
          rw [show c0.data.regs regHp + 2 + 1 = c0.data.regs regHp + 3 by omega]
          rw [ite_eq_right h4, ite_eq_right h3, ite_eq_right h2, ite_eq_right h1]
        have hlt_s : ∀ s : Nat, s < 32 → s ≠ sTmp3 → (execs cs3 c0).data.mem (hp + 128 + s) = c0.data.mem (hp + 128 + s) :=
          fun s hs hs' => hne _ (by omega) (by omega) (by omega) (by omega)
        refine ⟨⟨⟨by rw [execs_time]; have : cs3.length = 18 := rfl; change t_open ≤ c0.time + cs3.length; omega,
          by det_simp [stScr, hB.2.1], by det_simp [stScr, hxf], by det_simp [stScr, hW],
          by det_simp [stScr, hxA], by det_simp [stScr, hB2], by det_simp [stScr, d0],
          by det_simp [stScr]; have := hB.1; omega, by det_simp [stScr]; exact Nat.zero_le _,
          (hlt_s sRes (by unfold sRes; omega) (by unfold sRes sTmp3; omega)).trans hB.2.2.2.1,
          fun z hz => (hne z (by omega) (by omega) (by unfold sTmp3; omega) (by omega)).trans (hB.2.2.2.2.1 z hz),
          by rw [hlt_s sEntHdr (by unfold sEntHdr; omega) (by unfold sEntHdr sTmp3; omega)]; exact hEH1,
          by rw [hlt_s sEntHdr (by unfold sEntHdr; omega) (by unfold sEntHdr sTmp3; omega)]; omega,
          by rw [hlt_s sEntTl (by unfold sEntTl; omega) (by unfold sEntTl sTmp3; omega)]; exact hET1,
          by rw [hlt_s sEntTl (by unfold sEntTl; omega) (by unfold sEntTl sTmp3; omega)]; omega,
          by rw [hlt_s sLnkHdr (by unfold sLnkHdr; omega) (by unfold sLnkHdr sTmp3; omega)]; exact hLH1,
          by rw [hlt_s sLnkHdr (by unfold sLnkHdr; omega) (by unfold sLnkHdr sTmp3; omega)]; omega,
          by rw [hlt_s sLnkTl (by unfold sLnkTl; omega) (by unfold sLnkTl sTmp3; omega)]; exact hLT1,
          by rw [hlt_s sLnkTl (by unfold sLnkTl; omega) (by unfold sLnkTl sTmp3; omega)]; omega,
          by rw [hlt_s sLnkIdx (by unfold sLnkIdx; omega) (by unfold sLnkIdx sTmp3; omega)]; exact hLI,
          by rw [hlt_s sSide (by unfold sSide; omega) (by unfold sSide sTmp3; omega)]; exact hSd,
          by rw [hlt_s sTmp0 (by unfold sTmp0; omega) (by unfold sTmp0 sTmp3; omega)]; exact hT0,
          by rw [hlt_s sEntCnt (by unfold sEntCnt; omega) (by unfold sEntCnt sTmp3; omega)]; exact hEC⟩,
          by simp only [OCeil, execs_time]; omega⟩, ?_⟩
        simp +decide only [stScr, sTmp3, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
          exec, set_regs, set_mem, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
          true_and, and_true, hxf, OCeil, execs_time, List.length_cons, List.length_nil]
        have := hB.1; omega
    have s4 : MonoInv (spec := spec) w M p (o + 1 + 16 + 19 + 18) 55 BvInv (OCeil hpDyn t0) :=
      MonoInv.rawWhileLe (Inv := BvInv) (blockAt_of_eq _ h4 (by omega)) (lb := 53) (by simp) (by omega)
        (fun c pc' ⟨ht, h1, h2, h3, h4, h5, h6, h7, h8, hr⟩ =>
          ⟨by simp only [goto]; omega, h1, h2, h3, h4, h5, h6, by simp only [goto]; omega,
           by simp only [goto]; omega, hr⟩) (oCeil_goto hpDyn t0) fun hbV => by
        have hbV' := blockAt_reassoc hbV (b := rd36FastCode ++ (packLE32Code ++ (wrCode ++
            [.const u5 32, .bin .add xP xP u5, .const u5 36, .bin .add xS xS u5])))
          (by simp only [bv256Body, List.append_assoc])
        obtain ⟨v1, vr1⟩ := blockAt_split_wp 16 hbV' rfl
        obtain ⟨v2, vr2⟩ := blockAt_split_wp 19 vr1 rfl
        obtain ⟨v3, v4⟩ := blockAt_split_wp 14 vr2 rfl
        have sv1 : MonoInv (spec := spec) w M p _ 16 BvInv (OCeil hpDyn t0) :=
          MonoInv.simple rd36FastCode v1 rfl (by decide) fun c _ hI _ => by
            have hd := hdivS c hI.2.2.2.2.2.2.2.1
            refine ⟨⟨by have := hI.1; simp only [execs_time]; omega, by det_simp [rd36FastCode, hI.2.1],
                by det_simp [rd36FastCode, hI.2.2.1], by det_simp [rd36FastCode, hI.2.2.2.1],
                by det_simp [rd36FastCode, hI.2.2.2.2.1], by det_simp [rd36FastCode, hI.2.2.2.2.2.1],
                by det_simp [rd36FastCode, hI.2.2.2.2.2.2.1], by det_simp [rd36FastCode]; have := hI.2.2.2.2.2.2.2.1; omega,
                by det_simp [rd36FastCode]; have := hI.2.2.2.2.2.2.2.2.1; omega,
                by det_simp [rd36FastCode]; exact hI.2.2.2.2.2.2.2.2.2⟩,
              by simp only [OCeil, execs_time]; omega, ?_⟩
            simp +decide only [rd36FastCode, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
              Function.update_apply, ite_true, ite_false, true_and, and_true, hI.2.2.2.1, hI.2.2.2.2.1, OCeil, execs_time]
            have := hP0.1.1; have := hI.1; omega
        have sv2 : MonoInv (spec := spec) w M p _ 19 BvInv (OCeil hpDyn t0) :=
          noMem_mono (fun i => decide (i = regFp ∨ i = xF ∨ i = xW ∨ i = xA ∨ i = xB ∨ i = xD ∨ i = xS ∨ i = xP))
            packLE32Code v2 rfl (by decide) (by decide)
            (fun c c' ⟨ht, h1, h2, h3, h4, h5, h6, h7, h8, hr⟩ htm hm hr' =>
              ⟨by omega, (hr' regFp (by decide)).trans h1, (hr' xF (by decide)).trans h2,
               (hr' xW (by decide)).trans h3, (hr' xA (by decide)).trans h4, (hr' xB (by decide)).trans h5,
               (hr' xD (by decide)).trans h6, by rw [hr' xS (by decide)]; omega,
               by rw [hr' xP (by decide)]; omega, by rw [hm]; exact hr⟩)
            (fun _ _ ht _ _ => by simp only [OCeil]; omega)
        have sv3 : MonoInv (spec := spec) w M p _ 14 BvInv (OCeil hpDyn t0) :=
          wrCode_mono v3
            (fun c hI => by
              have hdiv : c.data.regs xP / w ≤ c.time - t_open :=
                Nat.le_trans (Nat.div_le_div_right hI.2.2.2.2.2.2.2.2.1) (mul_div_le_self (by decide) hw)
              rw [hI.2.2.2.2.2.2.1, hI.2.2.2.1]; simp only [OCeil]; have := hP0.1.1; have := hI.1; omega)
            (fun c c' ⟨ht, h1, h2, h3, h4, h5, h6, h7, h8, hres, hm0, hr⟩ htm hm hr' =>
              have hlt : ∀ z, z < d0 → c'.data.mem z = c.data.mem z := fun z hz => hm z (h6.symm ▸ hz)
              ⟨by omega, (hr' regFp (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1,
               (hr' xF (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2,
               (hr' xW (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3,
               (hr' xA (by decide) (by decide) (by decide) (by decide) (by decide)).trans h4,
               (hr' xB (by decide) (by decide) (by decide) (by decide) (by decide)).trans h5,
               (hr' xD (by decide) (by decide) (by decide) (by decide) (by decide)).trans h6,
               by rw [hr' xS (by decide) (by decide) (by decide) (by decide) (by decide)]; omega,
               by rw [hr' xP (by decide) (by decide) (by decide) (by decide) (by decide)]; omega,
               (hlt _ (by unfold sRes; omega)).trans hres, fun z hz => (hlt z (by omega)).trans (hm0 z hz),
               by rw [hlt _ (by unfold sEntHdr; omega)]; exact hr.1,
               by rw [hlt _ (by unfold sEntHdr; omega)]; exact hr.2.1,
               by rw [hlt _ (by unfold sEntTl; omega)]; exact hr.2.2.1,
               by rw [hlt _ (by unfold sEntTl; omega)]; exact hr.2.2.2.1,
               by rw [hlt _ (by unfold sLnkHdr; omega)]; exact hr.2.2.2.2.1,
               by rw [hlt _ (by unfold sLnkHdr; omega)]; exact hr.2.2.2.2.2.1,
               by rw [hlt _ (by unfold sLnkTl; omega)]; exact hr.2.2.2.2.2.2.1,
               by rw [hlt _ (by unfold sLnkTl; omega)]; exact hr.2.2.2.2.2.2.2.1,
               by rw [hlt _ (by unfold sLnkIdx; omega)]; exact hr.2.2.2.2.2.2.2.2.1,
               by rw [hlt _ (by unfold sSide; omega)]; exact hr.2.2.2.2.2.2.2.2.2.1,
               by rw [hlt _ (by unfold sTmp0; omega)]; exact hr.2.2.2.2.2.2.2.2.2.2.1,
               by rw [hlt _ (by unfold sEntCnt; omega)]; exact hr.2.2.2.2.2.2.2.2.2.2.2⟩)
            (fun c => by simp only [OCeil, execs_time]; omega)
        have sv4 : MonoInv (spec := spec) w M p _ 4 BvInv (OCeil hpDyn t0) :=
          MonoInv.simple _ v4 rfl (by decide) fun c _ hI _ =>
            ⟨⟨by have := hI.1; simp only [execs_time]; omega, by det_simp [hI.2.1], by det_simp [hI.2.2.1],
              by det_simp [hI.2.2.2.1], by det_simp [hI.2.2.2.2.1], by det_simp [hI.2.2.2.2.2.1],
              by det_simp [hI.2.2.2.2.2.2.1],
              by det_simp []; have := hI.2.2.2.2.2.2.2.1; have := hI.1; have := hP0.1.1; omega,
              by det_simp []; have := hI.2.2.2.2.2.2.2.2.1; have := hI.1; omega,
              by det_simp []; exact hI.2.2.2.2.2.2.2.2.2⟩,
             by simp only [OCeil, execs_time]; omega, by det_simp []⟩
        exact ((sv1.seq sv2 (by omega)).seq sv3 (by omega)).seq sv4 (by omega)
    have s5 : MonoPT (spec := spec) w M p (o + 1 + 16 + 19 + 18 + 55) 39 BvInv
        (fun c c' => PInv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) := by
      have h5' := blockAt_reassoc h5 (b :=
        [.const u4 1, .bin .sub u2 xD u4, .store u2 xP, .bin .div u3 xB xW, .bin .add regHp xD u3, .bin .add regHp regHp u4] ++
        ((ldScr sTmp3 u1 ++ [.copy u3 regHp, .store u3 u1, .const u4 1, .bin .add u1 u3 u4, .store u1 u2,
           .const u4 2, .bin .add u2 u3 u4, .store u2 u3, .const u4 1, .bin .add u1 u2 u4, .const u5 0, .store u1 u5]) ++
         ((ldScr sEntTl u4 ++ [.store u4 u2] ++ stScr sEntTl u1 ++ [.const u4 4, .bin .add regHp u3 u4]) ++
          (ldScr sEntRem u3 ++ [.const u4 1, .bin .sub u3 u3 u4] ++ stScr sEntRem u3 ++ [.const u4 0]))))
        (by simp only [List.append_assoc])
      obtain ⟨q1, qr1⟩ := blockAt_split_wp 6 h5' rfl
      obtain ⟨q2, qr2⟩ := blockAt_split_wp 15 qr1 rfl
      obtain ⟨q3, q4⟩ := blockAt_split_wp 9 qr2 rfl
      set hpN := d0 + 255 / w + 1
      have hhpN : hpN = d0 + 255 / w + 1 := rfl
      have hdiv255 : 255 / w ≤ 3 := Nat.div_le_div_left hw (by decide)
      have hdiv255_0 : 0 ≤ 255 / w := Nat.zero_le _
      let M1 (c : RAMCfg numRegs) : Prop :=
        BaseInv hp hpDyn fp t0 m_in c ∧ c.data.regs xW = w ∧ c.data.regs xA = x + 1 ∧
        c.data.regs xB = 255 ∧ c.data.regs xS ≤ 9 * n + 720000 + 36 * (c.time - t0) ∧
        c.data.regs regHp = hpN ∧
        hpDyn + 5 ≤ c.data.mem (hp + 128 + sEntHdr) ∧ c.data.mem (hp + 128 + sEntHdr) < hpN ∧
        hpDyn + 5 ≤ c.data.mem (hp + 128 + sEntTl) ∧ c.data.mem (hp + 128 + sEntTl) < hpN ∧
        hpDyn + 5 ≤ c.data.mem (hp + 128 + sLnkHdr) ∧ c.data.mem (hp + 128 + sLnkHdr) < hpN ∧
        hpDyn + 5 ≤ c.data.mem (hp + 128 + sLnkTl) ∧ c.data.mem (hp + 128 + sLnkTl) < hpN ∧
        c.data.mem (hp + 128 + sLnkIdx) < maxIdx ∧ c.data.mem (hp + 128 + sSide) < 2 ∧
        c.data.mem (hp + 128 + sTmp0) ≤ n ∧ c.data.mem (hp + 128 + sEntCnt) ≤ 2201
      let M2 (c : RAMCfg numRegs) : Prop :=
        M1 c ∧ c.data.regs u3 = hpN ∧ c.data.regs u1 = hpN + 3
      have sq1 : MonoPT (spec := spec) w M p _ 6 BvInv
          (fun c c' => M1 c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
        MonoPT.simple _ q1 rfl fun c _ ⟨ht, hfp, hxf, hW, hxA, hB2, hxD, hxS, _, hres, hm0,
            hEH1, hEH2, hET1, hET2, hLH1, hLH2, hLT1, hLT2, hLI, hSd, hT0, hEC⟩ _ => by
          have hne : ∀ z, z < d0 - 1 → (execs [.const u4 1, .bin .sub u2 xD u4, .store u2 xP, .bin .div u3 xB xW,
              .bin .add regHp xD u3, .bin .add regHp regHp u4] c).data.mem z = c.data.mem z := fun z hz => by
            det_simp [hxD]; rw [ite_eq_right (by omega)]
          have hlt_s : ∀ s : Nat, s < 32 → (execs [.const u4 1, .bin .sub u2 xD u4, .store u2 xP, .bin .div u3 xB xW,
              .bin .add regHp xD u3, .bin .add regHp regHp u4] c).data.mem (hp + 128 + s) = c.data.mem (hp + 128 + s) :=
            fun s hs => hne _ (by omega)
          refine ⟨⟨⟨⟨by have := hP0.1.1; simp only [execs_time]; omega, by det_simp [hfp], by det_simp [hxf],
              (hlt_s sRes (by unfold sRes; omega)).trans hres, fun z hz => (hne z (by omega)).trans (hm0 z hz),
              by det_simp [hxD, hB2, hW]; omega, by det_simp [hxD, hB2, hW]; have := hP0.1.1; omega⟩,
            by det_simp [hW], by det_simp [hxA], by det_simp [hB2], by det_simp []; have := hP0.1.1; omega,
            by det_simp [hxD, hB2, hW, hpN],
            by rw [hlt_s sEntHdr (by unfold sEntHdr; omega)]; exact hEH1,
            by rw [hlt_s sEntHdr (by unfold sEntHdr; omega)]; omega,
            by rw [hlt_s sEntTl (by unfold sEntTl; omega)]; exact hET1,
            by rw [hlt_s sEntTl (by unfold sEntTl; omega)]; omega,
            by rw [hlt_s sLnkHdr (by unfold sLnkHdr; omega)]; exact hLH1,
            by rw [hlt_s sLnkHdr (by unfold sLnkHdr; omega)]; omega,
            by rw [hlt_s sLnkTl (by unfold sLnkTl; omega)]; exact hLT1,
            by rw [hlt_s sLnkTl (by unfold sLnkTl; omega)]; omega,
            by rw [hlt_s sLnkIdx (by unfold sLnkIdx; omega)]; exact hLI,
            by rw [hlt_s sSide (by unfold sSide; omega)]; exact hSd,
            by rw [hlt_s sTmp0 (by unfold sTmp0; omega)]; exact hT0,
            by rw [hlt_s sEntCnt (by unfold sEntCnt; omega)]; exact hEC⟩,
            by simp only [OCeil, execs_time]; omega⟩, ?_⟩
          simp +decide only [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
            Function.update_apply, ite_true, ite_false, true_and, and_true, hxD, OCeil, execs_time]
          have := hP0.1.1; omega
      have sq2 : MonoPT (spec := spec) w M p _ 15 M1
          (fun c c' => M2 c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
        MonoPT.simple _ q2 rfl fun c _ ⟨hB, hW, hxA, hB2, hxS, hHp, hEH1, hEH2, hET1, hET2, hLH1, hLH2, hLT1, hLT2, hLI, hSd, hT0, hEC⟩ _ => by
          let cs := ldScr sTmp3 u1 ++ [.copy u3 regHp, .store u3 u1, .const u4 1, .bin .add u1 u3 u4, .store u1 u2,
            .const u4 2, .bin .add u2 u3 u4, .store u2 u3, .const u4 1, .bin .add u1 u2 u4, .const u5 0, .store u1 u5]
          have hxf := hB.2.2.1
          have hne : ∀ z, z < hpN → (execs cs c).data.mem z = c.data.mem z := fun z hz => by
            dsimp only [cs]; det_simp [ldScr, sTmp3, hxf, hHp]
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          have hlt_s : ∀ s : Nat, s < 32 → (execs cs c).data.mem (hp + 128 + s) = c.data.mem (hp + 128 + s) :=
            fun s hs => hne _ (by omega)
          refine ⟨⟨⟨⟨⟨by have := hB.1; simp only [execs_time]; omega, by det_simp [ldScr, hB.2.1],
              by det_simp [ldScr, hxf], (hlt_s sRes (by unfold sRes; omega)).trans hB.2.2.2.1,
              fun z hz => (hne z (by omega)).trans (hB.2.2.2.2.1 z hz),
              by det_simp [ldScr]; exact hB.2.2.2.2.2.1, by det_simp [ldScr]; have := hB.2.2.2.2.2.2; omega⟩,
            by det_simp [ldScr, hW], by det_simp [ldScr, hxA], by det_simp [ldScr, hB2],
            by det_simp [ldScr]; omega, by det_simp [ldScr, hHp],
            by rw [hlt_s sEntHdr (by unfold sEntHdr; omega)]; exact hEH1,
            by rw [hlt_s sEntHdr (by unfold sEntHdr; omega)]; exact hEH2,
            by rw [hlt_s sEntTl (by unfold sEntTl; omega)]; exact hET1,
            by rw [hlt_s sEntTl (by unfold sEntTl; omega)]; exact hET2,
            by rw [hlt_s sLnkHdr (by unfold sLnkHdr; omega)]; exact hLH1,
            by rw [hlt_s sLnkHdr (by unfold sLnkHdr; omega)]; exact hLH2,
            by rw [hlt_s sLnkTl (by unfold sLnkTl; omega)]; exact hLT1,
            by rw [hlt_s sLnkTl (by unfold sLnkTl; omega)]; exact hLT2,
            by rw [hlt_s sLnkIdx (by unfold sLnkIdx; omega)]; exact hLI,
            by rw [hlt_s sSide (by unfold sSide; omega)]; exact hSd,
            by rw [hlt_s sTmp0 (by unfold sTmp0; omega)]; exact hT0,
            by rw [hlt_s sEntCnt (by unfold sEntCnt; omega)]; exact hEC⟩,
            by det_simp [ldScr, hHp], by det_simp [ldScr, hHp]⟩,
            by simp only [OCeil, execs_time]; omega⟩, ?_⟩
          simp +decide only [ldScr, sTmp3, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
            exec, set_regs, set_mem, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
            true_and, and_true, hxf, hHp, OCeil, execs_time, List.length_cons, List.length_nil]
          have := hB.1; have := hB.2.2.2.2.2.2; omega
      have sq3 : MonoPT (spec := spec) w M p _ 9 M2
          (fun c c' => PInv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
        MonoPT.simple _ q3 rfl fun c _ ⟨⟨hB, hW, hxA, hB2, hxS, hHp, hEH1, hEH2, hET1, hET2, hLH1, hLH2, hLT1, hLT2, hLI, hSd, hT0, hEC⟩, hu3, hu1⟩ _ => by
          let cs := ldScr sEntTl u4 ++ [.store u4 u2] ++ stScr sEntTl u1 ++ [.const u4 4, .bin .add regHp u3 u4]
          have hxf := hB.2.2.1
          have hne : ∀ z, z < hp + 128 + 32 → z ≠ hp + 128 + sEntTl → (execs cs c).data.mem z = c.data.mem z := fun z hz h1 => by
            dsimp only [cs]; det_simp [ldScr, stScr, sEntTl, hxf]; unfold sEntTl at hET1; rw [ite_eq_right h1, ite_eq_right (by omega)]
          have hrHp : (execs cs c).data.regs regHp = hpN + 4 := by dsimp only [cs]; det_simp [ldScr, stScr, hu3]
          have hET' : (execs cs c).data.mem (hp + 128 + sEntTl) = hpN + 3 := by dsimp only [cs]; det_simp [ldScr, stScr, sEntTl, hxf, hu1]
          have htm : (execs cs c).time = c.time + 9 := rfl
          refine ⟨⟨⟨⟨by have := hB.1; simp only [execs_time]; omega, by det_simp [ldScr, stScr, hB.2.1],
              by det_simp [ldScr, stScr, hxf], (hne _ (by unfold sRes; omega) (by unfold sRes sEntTl; omega)).trans hB.2.2.2.1,
              fun z hz => (hne z (by omega) (by unfold sEntTl; omega)).trans (hB.2.2.2.2.1 z hz),
              by rw [hrHp]; omega, by rw [hrHp, htm]; have := hB.1; have := hB.2.2.2.2.2.2; omega⟩,
            by det_simp [ldScr, stScr, hW], by det_simp [ldScr, stScr, hxA], by det_simp [ldScr, stScr, hB2],
            by det_simp [ldScr, stScr]; omega,
            by rw [hne _ (by unfold sEntHdr; omega) (by unfold sEntHdr sEntTl; omega)]; exact hEH1,
            by rw [hrHp, hne _ (by unfold sEntHdr; omega) (by unfold sEntHdr sEntTl; omega)]; omega,
            by rw [hET']; omega, by rw [hrHp, hET']; omega,
            by rw [hne _ (by unfold sLnkHdr; omega) (by unfold sLnkHdr sEntTl; omega)]; exact hLH1,
            by rw [hrHp, hne _ (by unfold sLnkHdr; omega) (by unfold sLnkHdr sEntTl; omega)]; omega,
            by rw [hne _ (by unfold sLnkTl; omega) (by unfold sLnkTl sEntTl; omega)]; exact hLT1,
            by rw [hrHp, hne _ (by unfold sLnkTl; omega) (by unfold sLnkTl sEntTl; omega)]; omega,
            by rw [hne _ (by unfold sLnkIdx; omega) (by unfold sLnkIdx sEntTl; omega)]; exact hLI,
            by rw [hne _ (by unfold sSide; omega) (by unfold sSide sEntTl; omega)]; exact hSd,
            by rw [hne _ (by unfold sTmp0; omega) (by unfold sTmp0 sEntTl; omega)]; exact hT0,
            by rw [hne _ (by unfold sEntCnt; omega) (by unfold sEntCnt sEntTl; omega)]; exact hEC⟩,
            by simp only [OCeil, execs_time]; omega⟩, ?_⟩
          simp +decide only [ldScr, stScr, sEntTl, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
            exec, set_regs, set_mem, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
            true_and, and_true, hxf, OCeil, execs_time, List.length_cons, List.length_nil]
          unfold sEntTl at hET1 hET2; have := hB.1; have := hB.2.2.2.2.2.2; omega
      have sq4 : MonoInv (spec := spec) w M p _ 9 PInv (OCeil hpDyn t0) :=
        MonoInv.simple _ q4 rfl (by decide) fun c _ ⟨hB, hW, hxA, hB2, hxS, hEH1, hEH2, hET1, hET2, hLH1, hLH2, hLT1, hLT2, hLI, hSd, hT0, hEC⟩ _ => by
          let cs := ldScr sEntRem u3 ++ [.const u4 1, .bin .sub u3 u3 u4] ++ stScr sEntRem u3 ++ [.const u4 0]
          have hxf := hB.2.2.1
          have hne : ∀ z, z ≠ hp + 128 + sEntRem → (execs cs c).data.mem z = c.data.mem z := fun z h1 => by
            dsimp only [cs]; det_simp [ldScr, stScr, sEntRem, hxf]; rw [ite_eq_right h1]
          have hrHp : (execs cs c).data.regs regHp = c.data.regs regHp := by dsimp only [cs]; det_simp [ldScr, stScr]
          refine ⟨⟨⟨by have := hB.1; simp only [execs_time]; omega, by det_simp [ldScr, stScr, hB.2.1],
              by det_simp [ldScr, stScr, hxf], (hne _ (by unfold sRes sEntRem; omega)).trans hB.2.2.2.1,
              fun z hz => (hne z (by unfold sEntRem; omega)).trans (hB.2.2.2.2.1 z hz),
              by rw [hrHp]; exact hB.2.2.2.2.2.1,
              by rw [hrHp]; have := hB.1; have := hB.2.2.2.2.2.2; simp only [execs_time]; omega⟩,
            by det_simp [ldScr, stScr, hW], by det_simp [ldScr, stScr, hxA], by det_simp [ldScr, stScr, hB2],
            by det_simp [ldScr, stScr]; omega,
            by rw [hne _ (by unfold sEntHdr sEntRem; omega)]; exact hEH1,
            by rw [hrHp, hne _ (by unfold sEntHdr sEntRem; omega)]; exact hEH2,
            by rw [hne _ (by unfold sEntTl sEntRem; omega)]; exact hET1,
            by rw [hrHp, hne _ (by unfold sEntTl sEntRem; omega)]; exact hET2,
            by rw [hne _ (by unfold sLnkHdr sEntRem; omega)]; exact hLH1,
            by rw [hrHp, hne _ (by unfold sLnkHdr sEntRem; omega)]; exact hLH2,
            by rw [hne _ (by unfold sLnkTl sEntRem; omega)]; exact hLT1,
            by rw [hrHp, hne _ (by unfold sLnkTl sEntRem; omega)]; exact hLT2,
            by rw [hne _ (by unfold sLnkIdx sEntRem; omega)]; exact hLI,
            by rw [hne _ (by unfold sSide sEntRem; omega)]; exact hSd,
            by rw [hne _ (by unfold sTmp0 sEntRem; omega)]; exact hT0,
            by rw [hne _ (by unfold sEntCnt sEntRem; omega)]; exact hEC⟩,
            by simp only [OCeil, execs_time]; omega, ?_⟩
          simp +decide only [ldScr, stScr, sEntRem, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
            exec, set_regs, set_mem, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
            true_and, and_true, hxf, OCeil, execs_time, List.length_cons, List.length_nil]
          have := hB.1; omega
      exact (mseq (mseq (mseq sq1 sq2) sq3) sq4).len_eq rfl
    exact ((mseq (mseq s3 s4) s5).len_eq rfl) T c0 c' hpc0 rfl hc'
  exact ((s1.seq s2 (by omega)).seq s345 (by omega)).len_eq (len' := 147) rfl

private def DirEx (hp hpDyn maxIdx : Nat) (c : RAMCfg numRegs) : Prop :=
  c.data.regs xW = w ∧
  hpDyn + 5 ≤ c.data.mem (hp + 128 + sLnkHdr) ∧ c.data.mem (hp + 128 + sLnkHdr) < c.data.regs regHp ∧
  hpDyn + 5 ≤ c.data.mem (hp + 128 + sLnkTl) ∧ c.data.mem (hp + 128 + sLnkTl) < c.data.regs regHp ∧
  c.data.mem (hp + 128 + sLnkIdx) < maxIdx ∧ c.data.mem (hp + 128 + sSide) < 2

private def fWrDir : Int → Bool := fun off =>
  decide (0 ≤ off ∧ off < 31 ∧ off ≠ 25 ∧ off ≠ 26 ∧ off ≠ 27 ∧ off ≠ 28 ∧ off ≠ 29)

set_option maxHeartbeats 600000 in
/-- Stage 3b: `buildOptDirCode` (`431` instrs) under `BaseInv ∧ DirEx ∧ sDirPtr = hp + 20 + 12*i + 6*s`. -/
private theorem buildOptDir_mono {hp hpDyn fp t0 x n maxIdx o : Nat} {m_in : Nat → Nat}
    (hw : 64 ≤ w) (h256 : hp + 256 ≤ hpDyn) (hmax : maxIdx ≤ 4) (hSl : SlotsOK m_in hp x n)
    (hA : m_in hp + 9 * n / w + 1 ≤ hp) (hb : BlockAt p o (buildOptDirCode o)) :
    MonoPT (spec := spec) w M p o 431
      (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ DirEx (w := w) hp hpDyn maxIdx c ∧
        c.data.mem (hp + 128 + sDirPtr) = hp + (20 + 12 * c.data.mem (hp + 128 + sLnkIdx) + 6 * c.data.mem (hp + 128 + sSide)))
      (fun c c' => (BaseInv hp hpDyn fp t0 m_in c' ∧ DirEx (w := w) hp hpDyn maxIdx c') ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c')
      (OCeil hpDyn t0) := by
  let DInv (c : RAMCfg numRegs) : Prop := BaseInv hp hpDyn fp t0 m_in c ∧ DirEx (w := w) hp hpDyn maxIdx c
  let DPtr (c : RAMCfg numRegs) : Prop :=
    DInv c ∧ c.data.mem (hp + 128 + sDirPtr) = hp + (20 + 12 * c.data.mem (hp + 128 + sLnkIdx) + 6 * c.data.mem (hp + 128 + sSide))
  let keepW : Fin numRegs → Bool := fun i => decide (i = regFp ∨ i = xW)
  have hCfgD : ∀ {o' l : Nat} (code0 : List (RAMInstr numRegs)),
      BlockAt p o' (shiftCode o' code0) → code0.length = l →
      cfgCheck (baseCfgSpec keepW fWrDir) code0 = true →
      MonoInv (spec := spec) w M p o' l DInv (OCeil hpDyn t0) := fun code0 hbi hl hchk =>
    cfgBase_mono keepW fWrDir code0 hbi hl h256 (by decide) hchk (fun _ h => by simp [fWrDir] at h; omega)
      fun _ _ _ ⟨hW, h1, h2, h3, h4, h5, h6⟩ _ hhlo hr hm =>
        have hms : ∀ s : Nat, s < 31 → fWrDir (s : Int) = false → _ :=
          fun s hs hf => hm _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨s, hs, hf, rfl⟩))))
        ⟨(hr xW (by decide)).trans hW,
         by rw [hms sLnkHdr (by unfold sLnkHdr; omega) (by unfold sLnkHdr fWrDir; decide)]; exact h1,
         by rw [hms sLnkHdr (by unfold sLnkHdr; omega) (by unfold sLnkHdr fWrDir; decide)]; omega,
         by rw [hms sLnkTl (by unfold sLnkTl; omega) (by unfold sLnkTl fWrDir; decide)]; exact h3,
         by rw [hms sLnkTl (by unfold sLnkTl; omega) (by unfold sLnkTl fWrDir; decide)]; omega,
         by rw [hms sLnkIdx (by unfold sLnkIdx; omega) (by unfold sLnkIdx fWrDir; decide)]; exact h5,
         by rw [hms sSide (by unfold sSide; omega) (by unfold sSide fWrDir; decide)]; exact h6⟩
  let dirArm : List (RAMInstr numRegs) :=
    (ldScr sDirPtr u2 ++ [.const u4 1, .bin .add u2 u2 u4, .load xA u2] ++ allocWordBlobCode 32 ++
      stScr sDirCtr u2 ++ [.const u4 1, .const xB 9, .bin .shiftLeft xB u4 xB, .bin .sub xB xB u4] ++
      ldScr sDirPtr u2 ++ [.const u4 2, .bin .add u3 u2 u4, .load xS u3, .const u4 3, .bin .add u3 u2 u4, .load xE u3]) ++
     (allocClampedSliceCode 64 (o + 36) ++
      ((stScr sDirNxt u2 ++ ldScr sDirPtr u2 ++
        [.const u4 4, .bin .add u3 u2 u4, .load xS u3, .const u4 5, .bin .add u3 u2 u4, .load xE u3] ++
        stScr sTmp0 xS ++ stScr sTmp1 xE ++
        [.const u4 36, .bin .div u1 xE u4, .const u2 36, .const u5 61, .bin .mul u2 u2 u5, .const u5 5, .bin .add u2 u2 u5,
         .bin .sub u3 u1 u2, .bin .sub u3 u1 u3] ++
        stScr sEntCnt u3 ++ stScr sEntRem u3 ++
        [.copy u1 regHp, .const u4 0, .store u1 u4, .const u5 1, .bin .add u2 u1 u5, .store u2 u4, .const u5 2, .bin .add regHp u1 u5] ++
        stScr sEntHdr u1 ++ stScr sEntTl u2 ++ ldSlotLo 0 xA ++
        [.const u4 9, .bin .mul xS xS u4, .const xB 15, .const u5 4, .bin .shiftLeft u2 xB u5, .bin .add xB u2 xB,
         .const u4 1, .const u5 36, .bin .shiftLeft xE u4 u5, .bin .sub xE xE u4] ++
        ldScr sEntRem u3 ++ [.const u4 0]) ++
       (prevEntryLoop (o + 163) ++
        ((ldScr sEntHdr u1 ++ ldScr sEntCnt u2 ++ [.store u1 u2] ++
          [.const u4 1, .const xB 9, .bin .shiftLeft xB u4 xB, .bin .sub xB xB u4] ++
          ldScr sTmp0 u1 ++ ldScr sEntCnt u2 ++ [.const u4 36, .bin .mul u2 u2 u4, .bin .add xS u1 u2] ++
          ldScr sTmp1 u1 ++ [.bin .sub xE u1 u2]) ++
         (allocClampedSliceCode 35 (o + 336) ++
          ([.copy u3 regHp, .const u4 1, .bin .add u1 u3 u4, .store u3 u1] ++ ldScr sDirCtr u4 ++
           [.store u1 u4, .const u4 2, .bin .add u1 u3 u4, .const u4 3, .bin .add u4 u3 u4, .store u1 u4] ++
           ldScr sDirNxt u1 ++ [.store u4 u1, .const u1 4, .bin .add u1 u3 u1, .const u4 5, .bin .add u4 u3 u4, .store u1 u4] ++
           ldScr sEntHdr u1 ++ [.store u4 u1, .const u1 6, .bin .add u1 u3 u1, .store u1 u2,
            .const u4 7, .bin .add regHp u3 u4, .copy u2 u3]))))))
  have hb' := blockAt_reassoc hb (b := (ldScr sDirPtr u2 ++ [.load xA u2, .const u1 0]) ++
      iteCode (.eq xA u1) dirArm [.const u2 0] (o + 5))
    (by simp only [buildOptDirCode, dirArm, List.append_assoc])
  obtain ⟨d1, d2⟩ := blockAt_split_wp 5 hb' rfl
  have sd1 : MonoInv (spec := spec) w M p o 5 DPtr (OCeil hpDyn t0) :=
    MonoInv.simple _ d1 rfl (by decide) fun c _ ⟨⟨hB, hD⟩, hdp⟩ _ => by
      have hxf := hB.2.2.1; have hi := hD.2.2.2.2.2.1; have hs := hD.2.2.2.2.2.2
      refine ⟨⟨⟨⟨by have := hB.1; simp only [execs_time]; omega, by det_simp [ldScr, hB.2.1],
          by det_simp [ldScr, hxf], by det_simp [ldScr]; exact hB.2.2.2.1,
          fun z hz => by det_simp [ldScr]; exact hB.2.2.2.2.1 z hz,
          by det_simp [ldScr]; exact hB.2.2.2.2.2.1, by det_simp [ldScr]; have := hB.2.2.2.2.2.2; omega⟩,
        by det_simp [ldScr]; exact hD⟩, by det_simp [ldScr]; exact hdp⟩, by simp only [OCeil, execs_time]; omega, ?_⟩
      simp +decide only [ldScr, sDirPtr, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
        exec, set_regs, set_mem, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
        true_and, and_true, hxf, OCeil, execs_time, List.length_cons, List.length_nil]
      unfold sDirPtr sLnkIdx sSide at hdp; unfold sLnkIdx at hi; unfold sSide at hs; rw [hdp]; have := hB.1; omega
  obtain ⟨hbr, hbE, hj, hbT⟩ := blockAt_iteCode_parts d2
  have hleE : dirArm.length = 423 := by simp [dirArm]
  have hltE : ([.const u2 0] : List (RAMInstr numRegs)).length = 1 := rfl
  rw [hleE] at hbr hj hbT; rw [hltE] at hj
  have sArm : MonoPT (spec := spec) w M p (o + 5 + 1) 423 DPtr
      (fun c c' => DInv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) := by
    obtain ⟨e1, er1⟩ := blockAt_split_wp 30 hbE rfl
    obtain ⟨e2, er2⟩ := blockAt_split_wp 61 er1 (by simp)
    obtain ⟨e3, er3⟩ := blockAt_split_wp 66 er2 rfl
    obtain ⟨e4, er4⟩ := blockAt_split_wp 149 er3 (by simp)
    obtain ⟨e5, er5⟩ := blockAt_split_wp 24 er4 rfl
    obtain ⟨e6, e7⟩ := blockAt_split_wp 61 er5 (by simp)
    have se1 : MonoPT (spec := spec) w M p _ 30 DPtr
        (fun c c' => (BaseInv hp hpDyn fp t0 m_in c' ∧ c'.data.regs xW = w ∧ c'.data.regs xS ≤ n + 80000 ∧
          (DirEx (w := w) hp hpDyn maxIdx c' ∧ c'.data.mem (hp + 128 + sDirPtr) = hp + (20 + 12 * c'.data.mem (hp + 128 + sLnkIdx) + 6 * c'.data.mem (hp + 128 + sSide)))) ∧
          OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
      MonoPT.simple _ e1 rfl fun c _ ⟨⟨hB, hD⟩, hdp⟩ _ => by
        let cs := ldScr sDirPtr u2 ++ [.const u4 1, .bin .add u2 u2 u4, .load xA u2] ++ allocWordBlobCode 32 ++
          stScr sDirCtr u2 ++ [.const u4 1, .const xB 9, .bin .shiftLeft xB u4 xB, .bin .sub xB xB u4] ++
          ldScr sDirPtr u2 ++ [.const u4 2, .bin .add u3 u2 u4, .load xS u3, .const u4 3, .bin .add u3 u2 u4, .load xE u3]
        have hxf := hB.2.2.1; have hge := hB.2.2.2.2.2.1; have hle' := hB.2.2.2.2.2.2
        have hi := hD.2.2.2.2.2.1; have hs := hD.2.2.2.2.2.2
        have h2m : c.data.mem (hp + (20 + 12 * c.data.mem (hp + 128 + sLnkIdx) + 6 * c.data.mem (hp + 128 + sSide)) + 2) ≤ n := by
          rw [hB.2.2.2.2.1 _ (by omega)]
          have := (hSl.2.2.2.2.2 (c.data.mem (hp + 128 + sLnkIdx)) (c.data.mem (hp + 128 + sSide)) (by omega) hs).1; omega
        have hne : ∀ z, z ≠ c.data.regs regHp → z ≠ c.data.regs regHp + 1 → z ≠ hp + 128 + sDirCtr →
            (execs cs c).data.mem z = c.data.mem z := fun z h1 h2 h3 => by
          dsimp only [cs]; det_simp [ldScr, stScr, allocWordBlobCode, sDirPtr, sDirCtr, hxf]
          rw [ite_eq_right h3, ite_eq_right h2, ite_eq_right h1]
        have hlt_s : ∀ s : Nat, s < 32 → s ≠ sDirCtr → (execs cs c).data.mem (hp + 128 + s) = c.data.mem (hp + 128 + s) :=
          fun s hs' hne' => hne _ (by omega) (by omega) (by omega)
        have hrHp : (execs cs c).data.regs regHp = c.data.regs regHp + 2 := by
          dsimp only [cs]; det_simp [ldScr, stScr, allocWordBlobCode]
        have htm : (execs cs c).time = c.time + 30 := rfl
        refine ⟨⟨⟨⟨by have := hB.1; simp only [execs_time]; omega, by det_simp [ldScr, stScr, allocWordBlobCode, hB.2.1],
            by det_simp [ldScr, stScr, allocWordBlobCode, hxf],
            (hlt_s sRes (by unfold sRes; omega) (by unfold sRes sDirCtr; omega)).trans hB.2.2.2.1,
            fun z hz => (hne z (by omega) (by omega) (by unfold sDirCtr; omega)).trans (hB.2.2.2.2.1 z hz),
            by rw [hrHp]; omega,
            by rw [hrHp, htm]; have := hB.1; omega⟩,
          by det_simp [ldScr, stScr, allocWordBlobCode, hD.1],
          by det_simp [ldScr, stScr, allocWordBlobCode, sDirPtr, sDirCtr, hxf]
             unfold sDirPtr sLnkIdx sSide at hdp; unfold sLnkIdx sSide at h2m; unfold sLnkIdx at hi; unfold sSide at hs
             simp only [show hp + 128 + 18 ≠ hp + 128 + 19 by omega,
               show hp + 128 + 18 ≠ c.data.regs regHp + 1 by omega,
               show hp + 128 + 18 ≠ c.data.regs regHp by omega, ↓reduceIte, hdp]
             rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega,
          ⟨by det_simp [ldScr, stScr, allocWordBlobCode, hD.1],
           by rw [hlt_s sLnkHdr (by unfold sLnkHdr; omega) (by unfold sLnkHdr sDirCtr; omega)]; exact hD.2.1,
           by rw [hrHp, hlt_s sLnkHdr (by unfold sLnkHdr; omega) (by unfold sLnkHdr sDirCtr; omega)]; have := hD.2.2.1; omega,
           by rw [hlt_s sLnkTl (by unfold sLnkTl; omega) (by unfold sLnkTl sDirCtr; omega)]; exact hD.2.2.2.1,
           by rw [hrHp, hlt_s sLnkTl (by unfold sLnkTl; omega) (by unfold sLnkTl sDirCtr; omega)]; have := hD.2.2.2.2.1; omega,
           by rw [hlt_s sLnkIdx (by unfold sLnkIdx; omega) (by unfold sLnkIdx sDirCtr; omega)]; exact hi,
           by rw [hlt_s sSide (by unfold sSide; omega) (by unfold sSide sDirCtr; omega)]; exact hs⟩,
          by rw [hlt_s sDirPtr (by unfold sDirPtr; omega) (by unfold sDirPtr sDirCtr; omega),
                 hlt_s sLnkIdx (by unfold sLnkIdx; omega) (by unfold sLnkIdx sDirCtr; omega),
                 hlt_s sSide (by unfold sSide; omega) (by unfold sSide sDirCtr; omega)]; exact hdp⟩,
          by simp only [OCeil, execs_time]; omega⟩, ?_⟩
        simp +decide only [ldScr, stScr, allocWordBlobCode, sDirPtr, sDirCtr, List.cons_append, List.nil_append,
          InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval,
          Function.update_apply, ite_true, ite_false, true_and, and_true, hxf, OCeil, execs_time,
          List.length_cons, List.length_nil]
        unfold sDirPtr sLnkIdx sSide at hdp; unfold sLnkIdx at hi; unfold sSide at hs; rw [hdp]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        have := hB.1; omega
    have se2 := allocClamped_mono (spec := spec) (w := w) (M := M) (fp := fp) (t0 := t0)
      (Ex := fun c => DirEx (w := w) hp hpDyn maxIdx c ∧
        c.data.mem (hp + 128 + sDirPtr) = hp + (20 + 12 * c.data.mem (hp + 128 + sLnkIdx) + 6 * c.data.mem (hp + 128 + sSide)))
      hw h256 hSl.1 hA (blockAt_of_eq _ e2 (by omega)) (fun _ _ h => h)
      fun c c' hB ⟨hD, hdp⟩ _ hhlo hm hr =>
        have hlt_s : ∀ s : Nat, s < 32 → c'.data.mem (hp + 128 + s) = c.data.mem (hp + 128 + s) :=
          fun s hs => hm _ (by have := hB.2.2.2.2.2.1; omega)
        ⟨⟨(hr xW (Or.inr (Or.inr (Or.inl rfl)))).trans hD.1,
          by rw [hlt_s sLnkHdr (by unfold sLnkHdr; omega)]; exact hD.2.1,
          by rw [hlt_s sLnkHdr (by unfold sLnkHdr; omega)]; have := hD.2.2.1; omega,
          by rw [hlt_s sLnkTl (by unfold sLnkTl; omega)]; exact hD.2.2.2.1,
          by rw [hlt_s sLnkTl (by unfold sLnkTl; omega)]; have := hD.2.2.2.2.1; omega,
          by rw [hlt_s sLnkIdx (by unfold sLnkIdx; omega)]; exact hD.2.2.2.2.2.1,
          by rw [hlt_s sSide (by unfold sSide; omega)]; exact hD.2.2.2.2.2.2⟩,
         by rw [hlt_s sDirPtr (by unfold sDirPtr; omega), hlt_s sLnkIdx (by unfold sLnkIdx; omega),
                hlt_s sSide (by unfold sSide; omega)]; exact hdp⟩
    have se3 : MonoPT (spec := spec) w M p (o + 5 + 1 + 30 + 61) 66
        (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ c.data.regs xW = w ∧ DirEx (w := w) hp hpDyn maxIdx c ∧
          c.data.mem (hp + 128 + sDirPtr) = hp + (20 + 12 * c.data.mem (hp + 128 + sLnkIdx) + 6 * c.data.mem (hp + 128 + sSide)))
        (fun c c' => (BaseInv hp hpDyn fp t0 m_in c' ∧ c'.data.regs xW = w ∧ c'.data.regs xA = x + 1 ∧
          c'.data.regs xB = 255 ∧ c'.data.regs xS ≤ 9 * n + 720000 + 36 * (c'.time - t0) ∧
          hpDyn + 5 ≤ c'.data.mem (hp + 128 + sEntHdr) ∧ c'.data.mem (hp + 128 + sEntHdr) < c'.data.regs regHp ∧
          hpDyn + 5 ≤ c'.data.mem (hp + 128 + sEntTl) ∧ c'.data.mem (hp + 128 + sEntTl) < c'.data.regs regHp ∧
          hpDyn + 5 ≤ c'.data.mem (hp + 128 + sLnkHdr) ∧ c'.data.mem (hp + 128 + sLnkHdr) < c'.data.regs regHp ∧
          hpDyn + 5 ≤ c'.data.mem (hp + 128 + sLnkTl) ∧ c'.data.mem (hp + 128 + sLnkTl) < c'.data.regs regHp ∧
          c'.data.mem (hp + 128 + sLnkIdx) < maxIdx ∧ c'.data.mem (hp + 128 + sSide) < 2 ∧
          c'.data.mem (hp + 128 + sTmp0) ≤ n ∧ c'.data.mem (hp + 128 + sEntCnt) ≤ 2201) ∧
          OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) := by
      let cA : List (RAMInstr numRegs) := stScr sDirNxt u2 ++ ldScr sDirPtr u2 ++
        [.const u4 4, .bin .add u3 u2 u4, .load xS u3, .const u4 5, .bin .add u3 u2 u4, .load xE u3] ++
        stScr sTmp0 xS ++ stScr sTmp1 xE
      let cB : List (RAMInstr numRegs) :=
        [.const u4 36, .bin .div u1 xE u4, .const u2 36, .const u5 61, .bin .mul u2 u2 u5, .const u5 5, .bin .add u2 u2 u5,
         .bin .sub u3 u1 u2, .bin .sub u3 u1 u3] ++ stScr sEntCnt u3 ++ stScr sEntRem u3
      let cC : List (RAMInstr numRegs) :=
        [.copy u1 regHp, .const u4 0, .store u1 u4, .const u5 1, .bin .add u2 u1 u5, .store u2 u4, .const u5 2, .bin .add regHp u1 u5] ++
        stScr sEntHdr u1 ++ stScr sEntTl u2
      let cD : List (RAMInstr numRegs) := ldSlotLo 0 xA ++
        [.const u4 9, .bin .mul xS xS u4, .const xB 15, .const u5 4, .bin .shiftLeft u2 xB u5, .bin .add xB u2 xB,
         .const u4 1, .const u5 36, .bin .shiftLeft xE u4 u5, .bin .sub xE xE u4] ++ ldScr sEntRem u3 ++ [.const u4 0]
      have e3' := blockAt_reassoc e3 (b := cA ++ (cB ++ (cC ++ cD))) (by simp only [cA, cB, cC, cD, List.append_assoc])
      obtain ⟨ea, era⟩ := blockAt_split_wp 18 e3' rfl
      obtain ⟨eb, erb⟩ := blockAt_split_wp 15 era rfl
      obtain ⟨ec, ed⟩ := blockAt_split_wp 14 erb rfl
      have sa : MonoPT (spec := spec) w M p _ 18
          (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ c.data.regs xW = w ∧ DirEx (w := w) hp hpDyn maxIdx c ∧
            c.data.mem (hp + 128 + sDirPtr) = hp + (20 + 12 * c.data.mem (hp + 128 + sLnkIdx) + 6 * c.data.mem (hp + 128 + sSide)))
          (fun c c' => (BaseInv hp hpDyn fp t0 m_in c' ∧ DirEx (w := w) hp hpDyn maxIdx c' ∧
            c'.data.regs xS ≤ n ∧ c'.data.mem (hp + 128 + sTmp0) ≤ n) ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
        MonoPT.simple cA ea rfl fun c _ ⟨hB, hW, hD, hdp⟩ _ => by
          have hxf := hB.2.2.1; have hi := hD.2.2.2.2.2.1; have hs := hD.2.2.2.2.2.2
          have h4m : c.data.mem (hp + (20 + 12 * c.data.mem (hp + 128 + sLnkIdx) + 6 * c.data.mem (hp + 128 + sSide)) + 4) ≤ n := by
            rw [hB.2.2.2.2.1 _ (by omega)]
            have := (hSl.2.2.2.2.2 (c.data.mem (hp + 128 + sLnkIdx)) (c.data.mem (hp + 128 + sSide)) (by omega) hs).2; omega
          have hdp' : c.data.mem (hp + 128 + 18) = hp + (20 + 12 * c.data.mem (hp + 128 + sLnkIdx) + 6 * c.data.mem (hp + 128 + sSide)) := hdp
          have hne18 : hp + 128 + 18 ≠ hp + 128 + 20 := by omega
          have hne : ∀ z, z ≠ hp + 128 + sDirNxt → z ≠ hp + 128 + sTmp0 → z ≠ hp + 128 + sTmp1 →
              (execs cA c).data.mem z = c.data.mem z := fun z h1 h2 h3 => by
            dsimp only [cA]; det_simp [ldScr, stScr, sDirNxt, sDirPtr, sTmp0, sTmp1, hxf]
            rw [ite_eq_right h3, ite_eq_right h2, ite_eq_right h1]
          have hrHp : (execs cA c).data.regs regHp = c.data.regs regHp := by dsimp only [cA]; det_simp [ldScr, stScr]
          refine ⟨⟨⟨⟨by have := hB.1; simp only [execs_time]; omega, by dsimp only [cA]; det_simp [ldScr, stScr, hB.2.1],
              by dsimp only [cA]; det_simp [ldScr, stScr, hxf],
              (hne _ (by unfold sRes sDirNxt; omega) (by unfold sRes sTmp0; omega) (by unfold sRes sTmp1; omega)).trans hB.2.2.2.1,
              fun z hz => (hne z (by unfold sDirNxt; omega) (by unfold sTmp0; omega) (by unfold sTmp1; omega)).trans (hB.2.2.2.2.1 z hz),
              by rw [hrHp]; exact hB.2.2.2.2.2.1, by rw [hrHp]; have := hB.1; have := hB.2.2.2.2.2.2; simp only [execs_time]; omega⟩,
            ⟨by dsimp only [cA]; det_simp [ldScr, stScr, hW],
             by rw [hne _ (by unfold sLnkHdr sDirNxt; omega) (by unfold sLnkHdr sTmp0; omega) (by unfold sLnkHdr sTmp1; omega)]; exact hD.2.1,
             by rw [hrHp, hne _ (by unfold sLnkHdr sDirNxt; omega) (by unfold sLnkHdr sTmp0; omega) (by unfold sLnkHdr sTmp1; omega)]; exact hD.2.2.1,
             by rw [hne _ (by unfold sLnkTl sDirNxt; omega) (by unfold sLnkTl sTmp0; omega) (by unfold sLnkTl sTmp1; omega)]; exact hD.2.2.2.1,
             by rw [hrHp, hne _ (by unfold sLnkTl sDirNxt; omega) (by unfold sLnkTl sTmp0; omega) (by unfold sLnkTl sTmp1; omega)]; exact hD.2.2.2.2.1,
             by rw [hne _ (by unfold sLnkIdx sDirNxt; omega) (by unfold sLnkIdx sTmp0; omega) (by unfold sLnkIdx sTmp1; omega)]; exact hi,
             by rw [hne _ (by unfold sSide sDirNxt; omega) (by unfold sSide sTmp0; omega) (by unfold sSide sTmp1; omega)]; exact hs⟩,
            by dsimp only [cA]; det_simp [ldScr, stScr, sDirNxt, sDirPtr, sTmp0, sTmp1, hxf]
               simp only [hne18, ↓reduceIte, hdp']; rw [ite_eq_right (by omega)]; exact h4m,
            by dsimp only [cA]; det_simp [ldScr, stScr, sDirNxt, sDirPtr, sTmp0, sTmp1, hxf]
               simp only [hne18, ↓reduceIte, hdp']; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact h4m⟩,
            by simp only [OCeil, execs_time]; omega⟩, ?_⟩
          dsimp only [cA]
          simp +decide only [ldScr, stScr, sDirNxt, sDirPtr, sTmp0, sTmp1, List.cons_append, List.nil_append,
            InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval,
            Function.update_apply, ite_true, ite_false, true_and, and_true, hxf, OCeil, execs_time,
            List.length_cons, List.length_nil]
          simp only [hne18, ↓reduceIte, hdp']; have := hB.1; omega
      have sb : MonoPT (spec := spec) w M p _ 15
          (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ DirEx (w := w) hp hpDyn maxIdx c ∧
            c.data.regs xS ≤ n ∧ c.data.mem (hp + 128 + sTmp0) ≤ n)
          (fun c c' => (BaseInv hp hpDyn fp t0 m_in c' ∧ DirEx (w := w) hp hpDyn maxIdx c' ∧
            c'.data.regs xS ≤ n ∧ c'.data.mem (hp + 128 + sTmp0) ≤ n ∧ c'.data.mem (hp + 128 + sEntCnt) ≤ 2201) ∧
            OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
        MonoPT.simple cB eb rfl fun c _ ⟨hB, hD, hxS, hT0⟩ _ => by
          have hxf := hB.2.2.1
          have hne : ∀ z, z ≠ hp + 128 + sEntCnt → z ≠ hp + 128 + sEntRem →
              (execs cB c).data.mem z = c.data.mem z := fun z h1 h2 => by
            dsimp only [cB]; det_simp [stScr, sEntCnt, sEntRem, hxf]; rw [ite_eq_right h2, ite_eq_right h1]
          have hrHp : (execs cB c).data.regs regHp = c.data.regs regHp := by dsimp only [cB]; det_simp [stScr]
          refine ⟨⟨⟨⟨by have := hB.1; simp only [execs_time]; omega, by dsimp only [cB]; det_simp [stScr, hB.2.1],
              by dsimp only [cB]; det_simp [stScr, hxf],
              (hne _ (by unfold sRes sEntCnt; omega) (by unfold sRes sEntRem; omega)).trans hB.2.2.2.1,
              fun z hz => (hne z (by unfold sEntCnt; omega) (by unfold sEntRem; omega)).trans (hB.2.2.2.2.1 z hz),
              by rw [hrHp]; exact hB.2.2.2.2.2.1, by rw [hrHp]; have := hB.1; have := hB.2.2.2.2.2.2; simp only [execs_time]; omega⟩,
            ⟨by dsimp only [cB]; det_simp [stScr, hD.1],
             by rw [hne _ (by unfold sLnkHdr sEntCnt; omega) (by unfold sLnkHdr sEntRem; omega)]; exact hD.2.1,
             by rw [hrHp, hne _ (by unfold sLnkHdr sEntCnt; omega) (by unfold sLnkHdr sEntRem; omega)]; exact hD.2.2.1,
             by rw [hne _ (by unfold sLnkTl sEntCnt; omega) (by unfold sLnkTl sEntRem; omega)]; exact hD.2.2.2.1,
             by rw [hrHp, hne _ (by unfold sLnkTl sEntCnt; omega) (by unfold sLnkTl sEntRem; omega)]; exact hD.2.2.2.2.1,
             by rw [hne _ (by unfold sLnkIdx sEntCnt; omega) (by unfold sLnkIdx sEntRem; omega)]; exact hD.2.2.2.2.2.1,
             by rw [hne _ (by unfold sSide sEntCnt; omega) (by unfold sSide sEntRem; omega)]; exact hD.2.2.2.2.2.2⟩,
            by dsimp only [cB]; det_simp [stScr]; exact hxS,
            by rw [hne _ (by unfold sTmp0 sEntCnt; omega) (by unfold sTmp0 sEntRem; omega)]; exact hT0,
            by dsimp only [cB]; det_simp [stScr, sEntCnt, sEntRem, hxf]; rw [ite_eq_right (by omega)]; omega⟩,
            by simp only [OCeil, execs_time]; omega⟩, ?_⟩
          dsimp only [cB]
          simp +decide only [stScr, sEntCnt, sEntRem, List.cons_append, List.nil_append,
            InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
            Function.update_apply, ite_true, ite_false, true_and, and_true, hxf, OCeil, execs_time,
            List.length_cons, List.length_nil]
          have := hB.1; omega
      have sc : MonoPT (spec := spec) w M p _ 14
          (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ DirEx (w := w) hp hpDyn maxIdx c ∧
            c.data.regs xS ≤ n ∧ c.data.mem (hp + 128 + sTmp0) ≤ n ∧ c.data.mem (hp + 128 + sEntCnt) ≤ 2201)
          (fun c c' => (BaseInv hp hpDyn fp t0 m_in c' ∧ DirEx (w := w) hp hpDyn maxIdx c' ∧
            c'.data.regs xS ≤ n ∧ c'.data.mem (hp + 128 + sTmp0) ≤ n ∧ c'.data.mem (hp + 128 + sEntCnt) ≤ 2201 ∧
            hpDyn + 5 ≤ c'.data.mem (hp + 128 + sEntHdr) ∧ c'.data.mem (hp + 128 + sEntHdr) < c'.data.regs regHp ∧
            hpDyn + 5 ≤ c'.data.mem (hp + 128 + sEntTl) ∧ c'.data.mem (hp + 128 + sEntTl) < c'.data.regs regHp) ∧
            OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
        MonoPT.simple cC ec rfl fun c _ ⟨hB, hD, hxS, hT0, hEC⟩ _ => by
          have hxf := hB.2.2.1; have hge := hB.2.2.2.2.2.1; have hle' := hB.2.2.2.2.2.2
          have hne : ∀ z, z < hp + 128 + 32 → z ≠ hp + 128 + sEntHdr → z ≠ hp + 128 + sEntTl →
              (execs cC c).data.mem z = c.data.mem z := fun z hz h1 h2 => by
            dsimp only [cC]; det_simp [stScr, sEntHdr, sEntTl, hxf]
            rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right (by omega), ite_eq_right (by omega)]
          have hrHp : (execs cC c).data.regs regHp = c.data.regs regHp + 2 := by dsimp only [cC]; det_simp [stScr]
          have hlenC : cC.length = 14 := rfl
          refine ⟨⟨⟨⟨by have := hB.1; simp only [execs_time]; omega, by dsimp only [cC]; det_simp [stScr, hB.2.1],
              by dsimp only [cC]; det_simp [stScr, hxf],
              (hne _ (by unfold sRes; omega) (by unfold sRes sEntHdr; omega) (by unfold sRes sEntTl; omega)).trans hB.2.2.2.1,
              fun z hz => (hne z (by omega) (by unfold sEntHdr; omega) (by unfold sEntTl; omega)).trans (hB.2.2.2.2.1 z hz),
              by rw [hrHp]; omega, by rw [hrHp]; have := hB.1; simp only [execs_time, hlenC]; omega⟩,
            ⟨by dsimp only [cC]; det_simp [stScr, hD.1],
             by rw [hne _ (by unfold sLnkHdr; omega) (by unfold sLnkHdr sEntHdr; omega) (by unfold sLnkHdr sEntTl; omega)]; exact hD.2.1,
             by rw [hrHp, hne _ (by unfold sLnkHdr; omega) (by unfold sLnkHdr sEntHdr; omega) (by unfold sLnkHdr sEntTl; omega)]; have := hD.2.2.1; omega,
             by rw [hne _ (by unfold sLnkTl; omega) (by unfold sLnkTl sEntHdr; omega) (by unfold sLnkTl sEntTl; omega)]; exact hD.2.2.2.1,
             by rw [hrHp, hne _ (by unfold sLnkTl; omega) (by unfold sLnkTl sEntHdr; omega) (by unfold sLnkTl sEntTl; omega)]; have := hD.2.2.2.2.1; omega,
             by rw [hne _ (by unfold sLnkIdx; omega) (by unfold sLnkIdx sEntHdr; omega) (by unfold sLnkIdx sEntTl; omega)]; exact hD.2.2.2.2.2.1,
             by rw [hne _ (by unfold sSide; omega) (by unfold sSide sEntHdr; omega) (by unfold sSide sEntTl; omega)]; exact hD.2.2.2.2.2.2⟩,
            by dsimp only [cC]; det_simp [stScr]; exact hxS,
            by rw [hne _ (by unfold sTmp0; omega) (by unfold sTmp0 sEntHdr; omega) (by unfold sTmp0 sEntTl; omega)]; exact hT0,
            by rw [hne _ (by unfold sEntCnt; omega) (by unfold sEntCnt sEntHdr; omega) (by unfold sEntCnt sEntTl; omega)]; exact hEC,
            by dsimp only [cC]; det_simp [stScr, sEntHdr, sEntTl, hxf]; rw [ite_eq_right (by omega)]; exact hge,
            by rw [hrHp]; dsimp only [cC]; det_simp [stScr, sEntHdr, sEntTl, hxf]; rw [ite_eq_right (by omega)]; omega,
            by dsimp only [cC]; det_simp [stScr, sEntHdr, sEntTl, hxf]; omega,
            by rw [hrHp]; dsimp only [cC]; det_simp [stScr, sEntHdr, sEntTl, hxf]; omega⟩,
            by simp only [OCeil, execs_time]; omega⟩, ?_⟩
          dsimp only [cC]
          simp +decide only [stScr, sEntHdr, sEntTl, List.cons_append, List.nil_append,
            InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
            Function.update_apply, ite_true, ite_false, true_and, and_true, hxf, OCeil, execs_time,
            List.length_cons, List.length_nil]
          have := hB.1; omega
      have sd : MonoPT (spec := spec) w M p _ 19
          (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ DirEx (w := w) hp hpDyn maxIdx c ∧
            c.data.regs xS ≤ n ∧ c.data.mem (hp + 128 + sTmp0) ≤ n ∧ c.data.mem (hp + 128 + sEntCnt) ≤ 2201 ∧
            hpDyn + 5 ≤ c.data.mem (hp + 128 + sEntHdr) ∧ c.data.mem (hp + 128 + sEntHdr) < c.data.regs regHp ∧
            hpDyn + 5 ≤ c.data.mem (hp + 128 + sEntTl) ∧ c.data.mem (hp + 128 + sEntTl) < c.data.regs regHp)
          (fun c c' => (BaseInv hp hpDyn fp t0 m_in c' ∧ c'.data.regs xW = w ∧ c'.data.regs xA = x + 1 ∧
            c'.data.regs xB = 255 ∧ c'.data.regs xS ≤ 9 * n + 720000 + 36 * (c'.time - t0) ∧
            hpDyn + 5 ≤ c'.data.mem (hp + 128 + sEntHdr) ∧ c'.data.mem (hp + 128 + sEntHdr) < c'.data.regs regHp ∧
            hpDyn + 5 ≤ c'.data.mem (hp + 128 + sEntTl) ∧ c'.data.mem (hp + 128 + sEntTl) < c'.data.regs regHp ∧
            hpDyn + 5 ≤ c'.data.mem (hp + 128 + sLnkHdr) ∧ c'.data.mem (hp + 128 + sLnkHdr) < c'.data.regs regHp ∧
            hpDyn + 5 ≤ c'.data.mem (hp + 128 + sLnkTl) ∧ c'.data.mem (hp + 128 + sLnkTl) < c'.data.regs regHp ∧
            c'.data.mem (hp + 128 + sLnkIdx) < maxIdx ∧ c'.data.mem (hp + 128 + sSide) < 2 ∧
            c'.data.mem (hp + 128 + sTmp0) ≤ n ∧ c'.data.mem (hp + 128 + sEntCnt) ≤ 2201) ∧
            OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
        MonoPT.simple cD ed rfl fun c _ ⟨hB, hD, hxS, hT0, hEC, hEH1, hEH2, hET1, hET2⟩ _ => by
          have hxf := hB.2.2.1; have hlo0 : c.data.mem hp = x + 1 := (hB.2.2.2.2.1 hp (by omega)).trans hSl.1
          have hmem : (execs cD c).data.mem = c.data.mem := by dsimp only [cD]; det_simp [ldSlotLo, ldScr]
          have hrHp : (execs cD c).data.regs regHp = c.data.regs regHp := by dsimp only [cD]; det_simp [ldSlotLo, ldScr]
          refine ⟨⟨⟨⟨by have := hB.1; simp only [execs_time]; omega, by dsimp only [cD]; det_simp [ldSlotLo, ldScr, hB.2.1],
              by dsimp only [cD]; det_simp [ldSlotLo, ldScr, hxf], hmem ▸ hB.2.2.2.1,
              fun z hz => (congrFun hmem z).trans (hB.2.2.2.2.1 z hz),
              by rw [hrHp]; exact hB.2.2.2.2.2.1, by rw [hrHp]; have := hB.1; have := hB.2.2.2.2.2.2; simp only [execs_time]; omega⟩,
            by dsimp only [cD]; det_simp [ldSlotLo, ldScr, hD.1],
            by dsimp only [cD]; det_simp [ldSlotLo, ldScr, hxf]; rw [show hp + 128 - 64 - 64 = hp by omega, hlo0],
            by dsimp only [cD]; det_simp [ldSlotLo, ldScr],
            by dsimp only [cD]; det_simp [ldSlotLo, ldScr]; omega,
            hmem ▸ hEH1, by rw [hmem, hrHp]; exact hEH2, hmem ▸ hET1, by rw [hmem, hrHp]; exact hET2,
            hmem ▸ hD.2.1, by rw [hmem, hrHp]; exact hD.2.2.1, hmem ▸ hD.2.2.2.1, by rw [hmem, hrHp]; exact hD.2.2.2.2.1,
            hmem ▸ hD.2.2.2.2.2.1, hmem ▸ hD.2.2.2.2.2.2, hmem ▸ hT0, hmem ▸ hEC⟩,
            by simp only [OCeil, execs_time]; omega⟩, ?_⟩
          dsimp only [cD]
          simp +decide only [ldSlotLo, ldScr, sEntRem, List.cons_append, List.nil_append,
            InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
            Function.update_apply, ite_true, ite_false, true_and, and_true, hxf, OCeil, execs_time,
            List.length_cons, List.length_nil]
          have := hB.1; omega
      exact (mseq (mseq (mseq sa sb) sc) sd).len_eq rfl
    have se4 := prevEntryLoop_mono (spec := spec) (w := w) (M := M) (hp := hp) (hpDyn := hpDyn) (fp := fp)
      (t0 := t0) (x := x) (n := n) (maxIdx := maxIdx) (m_in := m_in) hw h256 (hSl.1 ▸ hA) (blockAt_of_eq _ e4 (by omega))
    have se5 : MonoPT (spec := spec) w M p _ 24
        (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ c.data.regs xW = w ∧ c.data.regs xA = x + 1 ∧
          c.data.regs xB = 255 ∧ c.data.regs xS ≤ 9 * n + 720000 + 36 * (c.time - t0) ∧
          hpDyn + 5 ≤ c.data.mem (hp + 128 + sEntHdr) ∧ c.data.mem (hp + 128 + sEntHdr) < c.data.regs regHp ∧
          hpDyn + 5 ≤ c.data.mem (hp + 128 + sEntTl) ∧ c.data.mem (hp + 128 + sEntTl) < c.data.regs regHp ∧
          hpDyn + 5 ≤ c.data.mem (hp + 128 + sLnkHdr) ∧ c.data.mem (hp + 128 + sLnkHdr) < c.data.regs regHp ∧
          hpDyn + 5 ≤ c.data.mem (hp + 128 + sLnkTl) ∧ c.data.mem (hp + 128 + sLnkTl) < c.data.regs regHp ∧
          c.data.mem (hp + 128 + sLnkIdx) < maxIdx ∧ c.data.mem (hp + 128 + sSide) < 2 ∧
          c.data.mem (hp + 128 + sTmp0) ≤ n ∧ c.data.mem (hp + 128 + sEntCnt) ≤ 2201)
        (fun c c' => (BaseInv hp hpDyn fp t0 m_in c' ∧ c'.data.regs xW = w ∧ c'.data.regs xS ≤ n + 80000 ∧
          DirEx (w := w) hp hpDyn maxIdx c') ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
      MonoPT.simple _ e5 rfl fun c _ ⟨hB, hW, _, _, _, hEH1, hEH2, _, _, hLH1, hLH2, hLT1, hLT2, hLI, hSd, hT0, hEC⟩ _ => by
        let cs := ldScr sEntHdr u1 ++ ldScr sEntCnt u2 ++ [.store u1 u2] ++
          [.const u4 1, .const xB 9, .bin .shiftLeft xB u4 xB, .bin .sub xB xB u4] ++
          ldScr sTmp0 u1 ++ ldScr sEntCnt u2 ++ [.const u4 36, .bin .mul u2 u2 u4, .bin .add xS u1 u2] ++
          ldScr sTmp1 u1 ++ [.bin .sub xE u1 u2]
        have hxf := hB.2.2.1; have hge := hB.2.2.2.2.2.1; have hle' := hB.2.2.2.2.2.2
        have hne : ∀ z, z < hp + 128 + 32 → (execs cs c).data.mem z = c.data.mem z := fun z hz => by
          dsimp only [cs]; det_simp [ldScr, sEntHdr, sEntCnt, sTmp0, sTmp1, hxf]
          unfold sEntHdr at hEH1; rw [ite_eq_right (by omega)]
        refine ⟨⟨⟨⟨by have := hB.1; simp only [execs_time]; omega, by det_simp [ldScr, hB.2.1],
            by det_simp [ldScr, hxf], (hne _ (by unfold sRes; omega)).trans hB.2.2.2.1,
            fun z hz => (hne z (by omega)).trans (hB.2.2.2.2.1 z hz),
            by det_simp [ldScr]; exact hge, by det_simp [ldScr]; have := hB.1; omega⟩,
          by det_simp [ldScr, hW],
          by det_simp [ldScr, sEntHdr, sEntCnt, sTmp0, sTmp1, hxf]
             unfold sEntHdr at hEH1; unfold sTmp0 at hT0; unfold sEntCnt at hEC
             rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega,
          ⟨by det_simp [ldScr, hW], by rw [hne _ (by unfold sLnkHdr; omega)]; exact hLH1,
           by rw [hne _ (by unfold sLnkHdr; omega)]; det_simp [ldScr]; exact hLH2,
           by rw [hne _ (by unfold sLnkTl; omega)]; exact hLT1,
           by rw [hne _ (by unfold sLnkTl; omega)]; det_simp [ldScr]; exact hLT2,
           by rw [hne _ (by unfold sLnkIdx; omega)]; exact hLI,
           by rw [hne _ (by unfold sSide; omega)]; exact hSd⟩⟩, by simp only [OCeil, execs_time]; omega⟩, ?_⟩
        simp +decide only [ldScr, sEntHdr, sEntCnt, sTmp0, sTmp1, List.cons_append, List.nil_append,
          InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval,
          Function.update_apply, ite_true, ite_false, true_and, and_true, hxf, OCeil, execs_time,
          List.length_cons, List.length_nil]
        unfold sEntHdr at hEH1 hEH2; have := hB.1; omega
    have se6 := allocClamped_mono (spec := spec) (w := w) (M := M) (fp := fp) (t0 := t0) (Ex := DirEx (w := w) hp hpDyn maxIdx)
      hw h256 hSl.1 hA (blockAt_of_eq _ e6 (by omega)) (fun _ _ h => h)
      fun c c' hB hD _ hhlo hm hr =>
        have hlt_s : ∀ s : Nat, s < 32 → c'.data.mem (hp + 128 + s) = c.data.mem (hp + 128 + s) :=
          fun s hs => hm _ (by have := hB.2.2.2.2.2.1; omega)
        ⟨(hr xW (Or.inr (Or.inr (Or.inl rfl)))).trans hD.1,
         by rw [hlt_s sLnkHdr (by unfold sLnkHdr; omega)]; exact hD.2.1,
         by rw [hlt_s sLnkHdr (by unfold sLnkHdr; omega)]; have := hD.2.2.1; omega,
         by rw [hlt_s sLnkTl (by unfold sLnkTl; omega)]; exact hD.2.2.2.1,
         by rw [hlt_s sLnkTl (by unfold sLnkTl; omega)]; have := hD.2.2.2.2.1; omega,
         by rw [hlt_s sLnkIdx (by unfold sLnkIdx; omega)]; exact hD.2.2.2.2.2.1,
         by rw [hlt_s sSide (by unfold sSide; omega)]; exact hD.2.2.2.2.2.2⟩
    let dirPack0 : List (RAMInstr numRegs) := [.copy u3 regHp, .const u4 1, .bin .add u1 u3 u4, .store u3 u1] ++ ldScr sDirCtr u4 ++
      [.store u1 u4, .const u4 2, .bin .add u1 u3 u4, .const u4 3, .bin .add u4 u3 u4, .store u1 u4] ++
      ldScr sDirNxt u1 ++ [.store u4 u1, .const u1 4, .bin .add u1 u3 u1, .const u4 5, .bin .add u4 u3 u4, .store u1 u4] ++
      ldScr sEntHdr u1 ++ [.store u4 u1, .const u1 6, .bin .add u1 u3 u1, .store u1 u2,
       .const u4 7, .bin .add regHp u3 u4, .copy u2 u3]
    have se7 : MonoInv (spec := spec) w M p _ 32 DInv (OCeil hpDyn t0) :=
      hCfgD (l := 32) dirPack0 (by rw [shiftCode_noJump _ _ (by decide)]; exact e7) rfl (by decide)
    exact (mseq (mseq (mseq (mseq (mseq (mseq se1 se2)
      (se3.mono (fun _ _ ⟨hB, hW, hD, hdp⟩ => ⟨hB, hW, hD, hdp⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl)))
      se4) se5) se6) (se7.mono (fun _ _ ⟨hB, _, hD⟩ => ⟨hB, hD⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl))).len_eq rfl
  have sd2 : MonoPT (spec := spec) w M p (o + 5) 426 DPtr
      (fun c c' => DInv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
    (MonoPT.iteLe (Pre := DPtr) (Post := fun c c' => DInv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c')
      (B := OCeil hpDyn t0) (.eq xA u1) hbr hj (fun _ pc' ⟨⟨hB, hD⟩, hdp⟩ => ⟨⟨baseInv_goto pc' hB, hD⟩, hdp⟩)
      (fun c c' p1 p2 ⟨⟨hB, hD⟩, hle⟩ => ⟨⟨baseInv_goto p2 hB, hD⟩, le_trans (oCeil_goto hpDyn t0 c p1) (le_trans hle (oCeil_goto hpDyn t0 c' p2))⟩)
      (fun c c' p1 ⟨hP, hle⟩ => ⟨hP, le_trans (oCeil_goto hpDyn t0 c p1) hle⟩) (oCeil_goto hpDyn t0)
      (sArm.mono (fun _ _ h => h.1) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl))
      ((hCfgD (l := 1) [.const u2 0] (by rw [shiftCode_noJump _ _ (by decide)]; exact hbT) rfl (by decide)).mono
        (fun _ _ h => h.1.1) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl))).len_eq rfl
  exact ((mseq sd1 sd2).len_eq (len' := 431) rfl).mono
    (fun _ _ ⟨hB, hD, hdp⟩ => ⟨⟨hB, hD⟩, hdp⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl)

set_option maxHeartbeats 600000 in
set_option maxRecDepth 2000 in
/-- Stage 3 (`buildOptChCode`, `799` instrs): `cfgBase_mono` + `allocClamped_mono` + `buildOptDir_mono`. -/
private theorem buildOptCh_mono {hp hpDyn fp t0 x n o : Nat} {m_in : Nat → Nat}
    (hw : 64 ≤ w) (h256 : hp + 256 ≤ hpDyn) (hSl : SlotsOK m_in hp x n)
    (hA : m_in hp + 9 * n / w + 1 ≤ hp) (hb : BlockAt p o (buildOptChCode w o)) :
    MonoInv (spec := spec) w M p o 799 (BaseInv hp hpDyn fp t0 m_in) (OCeil hpDyn t0) := by
  let keepW : Fin numRegs → Bool := fun i => decide (i = regFp ∨ i = xW)
  have hCfgW : ∀ {o' l : Nat} (code0 : List (RAMInstr numRegs)),
      BlockAt p o' (shiftCode o' code0) → code0.length = l →
      cfgCheck (baseCfgSpec keepW fWrAll) code0 = true →
      MonoInv (spec := spec) w M p o' l (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ c.data.regs xW = w) (OCeil hpDyn t0) :=
    fun code0 hbi hl hchk =>
    cfgBase_mono keepW fWrAll code0 hbi hl h256 (by decide) hchk (fun _ h => by simp [fWrAll] at h; omega)
      fun _ _ _ hW _ _ hr _ => (hr xW (by decide)).trans hW
  have hb' := blockAt_reassoc hb (b := initBitRegsCode w ++ ((ldSlotLo 10 xA ++ [.const u1 0]) ++
      iteCode (.eq xA u1)
        ((ldSlotLo 11 xA ++ allocWordBlobCode 32 ++ stScr sTmp0 u2 ++
          ldSlotLo 12 xA ++ allocWordBlobCode 64 ++ stScr sTmp1 u2) ++
         ((ldSlotLo 13 xS ++ ldSlotLo 14 xE) ++
          (allocClampedSliceCode 64 (o + 58) ++
           ((stScr sTmp2 u2 ++ ldSlotLo 15 xA ++ allocWordBlobCode 64 ++ stScr sTmp4 u2 ++
             buildOptParamsCode 16 (o + 138) ++
             [.copy u3 regHp, .const u4 1, .bin .add u1 u3 u4, .store u3 u1] ++ ldScr sTmp0 u4 ++
             [.store u1 u4, .const u4 2, .bin .add u1 u3 u4, .const u4 3, .bin .add u4 u3 u4, .store u1 u4] ++
             ldScr sTmp1 u1 ++ [.store u4 u1, .const u1 4, .bin .add u1 u3 u1, .const u4 5, .bin .add u4 u3 u4, .store u1 u4,
              .const u1 6, .bin .add u1 u3 u1, .const u4 7, .bin .add u4 u3 u4, .store u1 u4] ++
             ldScr sTmp2 u1 ++ [.store u4 u1, .const u1 8, .bin .add u1 u3 u1, .const u4 9, .bin .add u4 u3 u4, .store u1 u4] ++
             ldScr sTmp4 u1 ++ [.store u4 u1, .const u1 10, .bin .add u1 u3 u1, .store u1 u2, .const u4 11, .bin .add regHp u3 u4] ++
             ldScr sRes u2 ++ [.const u4 4, .bin .add u2 u2 u4, .store u2 u3]) ++
            (([.copy u1 regHp, .const u4 0, .store u1 u4, .const u5 1, .bin .add u2 u1 u5, .store u2 u4,
               .const u5 2, .bin .add regHp u1 u5, .const u5 5, .bin .add u3 u3 u5, .store u3 u1] ++
              stScr sLnkHdr u1 ++ stScr sLnkTl u2 ++ [.const u2 0] ++ stScr sLnkIdx u2 ++ ldSlotLo 19 u4) ++
             (linksOuterLoop (o + 267) ++ (ldScr sLnkHdr u1 ++ ldSlotLo 19 u2 ++ [.store u1 u2])))))))
        (ldScr sRes u2 ++ [.const u4 4, .bin .add u2 u2 u4, .const u1 0, .store u2 u1]) (o + 15)))
    (by simp only [buildOptChCode, List.append_assoc])
  obtain ⟨h1, hr1⟩ := blockAt_split_wp 9 hb' rfl
  obtain ⟨h2, h3⟩ := blockAt_split_wp 6 hr1 rfl
  have s3 : MonoInv (spec := spec) w M p (o + 9 + 6) 784
      (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ c.data.regs xW = w) (OCeil hpDyn t0) :=
    MonoInv.iteCodeLe h3 (le := 775) (lt := 7) (by simp) rfl
      (fun _ pc' ⟨hB, hW⟩ => ⟨baseInv_goto pc' hB, hW⟩) (oCeil_goto hpDyn t0)
      (fun hbE => by
        obtain ⟨c1, cr1⟩ := blockAt_split_wp 32 hbE rfl
        obtain ⟨c2, cr2⟩ := blockAt_split_wp 10 cr1 rfl
        obtain ⟨c3, cr3⟩ := blockAt_split_wp 61 cr2 (by simp)
        obtain ⟨c4, cr4⟩ := blockAt_split_wp 122 cr3 (by simp)
        obtain ⟨c5, cr5⟩ := blockAt_split_wp 26 cr4 rfl
        obtain ⟨c6, c7⟩ := blockAt_split_wp 515 cr5 (by simp)
        have sc1 : MonoInv (spec := spec) w M p _ 32 (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ c.data.regs xW = w) (OCeil hpDyn t0) :=
          hCfgW (l := 32) (ldSlotLo 11 xA ++ allocWordBlobCode 32 ++ stScr sTmp0 u2 ++
            ldSlotLo 12 xA ++ allocWordBlobCode 64 ++ stScr sTmp1 u2) (by rw [shiftCode_noJump _ _ (by decide)]; exact c1) rfl (by decide)
        have sc2 : MonoPT (spec := spec) w M p _ 10 (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ c.data.regs xW = w)
            (fun c c' => (BaseInv hp hpDyn fp t0 m_in c' ∧ c'.data.regs xW = w ∧ c'.data.regs xS ≤ n + 80000 ∧ True) ∧
              OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
          MonoPT.simple _ c2 rfl fun c _ ⟨hB, hW⟩ _ => by
            have hxf := hB.2.2.1; have h13m : c.data.mem (hp + 13) = m_in (hp + 13) := hB.2.2.2.2.1 _ (by omega)
            refine ⟨⟨⟨⟨by have := hB.1; simp only [execs_time]; omega, by det_simp [ldSlotLo, hB.2.1],
                by det_simp [ldSlotLo, hxf], by det_simp [ldSlotLo]; exact hB.2.2.2.1,
                fun z hz => by det_simp [ldSlotLo]; exact hB.2.2.2.2.1 z hz,
                by det_simp [ldSlotLo]; exact hB.2.2.2.2.2.1, by det_simp [ldSlotLo]; have := hB.2.2.2.2.2.2; omega⟩,
              by det_simp [ldSlotLo, hW],
              by det_simp [ldSlotLo, hxf]; rw [show hp + 128 - 64 - 51 = hp + 13 by omega, h13m]; have := hSl.2.2.1; omega, trivial⟩,
              by simp only [OCeil, execs_time]; omega⟩, ?_⟩
            simp +decide only [ldSlotLo, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
              exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
              true_and, and_true, hxf, OCeil, execs_time, List.length_cons, List.length_nil]
            have := hB.1; omega
        have sc3 : MonoPT (spec := spec) w M p _ 61
            (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ c.data.regs xW = w ∧ c.data.regs xS ≤ n + 80000 ∧ True)
            (fun c c' => (BaseInv hp hpDyn fp t0 m_in c' ∧ c'.data.regs xW = w) ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c')
            (OCeil hpDyn t0) :=
          (allocClamped_mono (spec := spec) (w := w) (M := M) (Ex := fun _ => True) hw h256 hSl.1 hA
            (blockAt_of_eq _ c3 (by omega)) (fun _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)).mono
            (fun _ _ h => h) (fun _ _ _ _ _ ⟨⟨hB, hW, _⟩, hle⟩ => ⟨⟨hB, hW⟩, hle⟩) (fun _ _ _ _ _ _ => le_rfl)
        have sc4 : MonoPT (spec := spec) w M p (o + 9 + 6 + 1 + 32 + 10 + 61) 122
            (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ c.data.regs xW = w)
            (fun c c' => (BaseInv hp hpDyn fp t0 m_in c' ∧ c'.data.regs xW = w ∧
              hpDyn + 5 ≤ c'.data.regs u3 ∧ c'.data.regs u3 + 11 ≤ c'.data.regs regHp) ∧
              OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) := by
          have c4' := blockAt_reassoc c4 (b :=
            (stScr sTmp2 u2 ++ ldSlotLo 15 xA ++ allocWordBlobCode 64 ++ stScr sTmp4 u2 ++ buildOptParamsCode 16 (o + 138)) ++
            ([.copy u3 regHp, .const u4 1, .bin .add u1 u3 u4, .store u3 u1] ++ ldScr sTmp0 u4 ++
              [.store u1 u4, .const u4 2, .bin .add u1 u3 u4, .const u4 3, .bin .add u4 u3 u4, .store u1 u4] ++
              ldScr sTmp1 u1 ++ [.store u4 u1, .const u1 4, .bin .add u1 u3 u1, .const u4 5, .bin .add u4 u3 u4, .store u1 u4,
               .const u1 6, .bin .add u1 u3 u1, .const u4 7, .bin .add u4 u3 u4, .store u1 u4] ++
              ldScr sTmp2 u1 ++ [.store u4 u1, .const u1 8, .bin .add u1 u3 u1, .const u4 9, .bin .add u4 u3 u4, .store u1 u4] ++
              ldScr sTmp4 u1 ++ [.store u4 u1, .const u1 10, .bin .add u1 u3 u1, .store u1 u2, .const u4 11, .bin .add regHp u3 u4] ++
              ldScr sRes u2 ++ [.const u4 4, .bin .add u2 u2 u4, .store u2 u3]))
            (by simp only [List.append_assoc])
          obtain ⟨m1, m2⟩ := blockAt_split_wp 71 c4' (by simp)
          let chPre0 : List (RAMInstr numRegs) :=
            stScr sTmp2 u2 ++ ldSlotLo 15 xA ++ allocWordBlobCode 64 ++ stScr sTmp4 u2 ++ buildOptParamsCode 16 19
          have sm1 : MonoInv (spec := spec) w M p (o + 9 + 6 + 1 + 32 + 10 + 61) 71
              (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ c.data.regs xW = w) (OCeil hpDyn t0) :=
            hCfgW (l := 71) chPre0 (by
              have hp' : shiftCode (o + 9 + 6 + 1 + 32 + 10 + 61) chPre0 =
                  stScr sTmp2 u2 ++ ldSlotLo 15 xA ++ allocWordBlobCode 64 ++ stScr sTmp4 u2 ++
                  buildOptParamsCode 16 (o + 138) := by
                dsimp only [chPre0]
                simp only [shiftCode_append, shiftCode_buildOptParams, shiftCode_stScr,
                  shiftCode_ldSlotLo, shiftCode_allocWordBlob, Nat.add_assoc]
              rw [hp']; exact blockAt_reassoc m1 (by simp only [List.append_assoc])) (by decide) (by decide)
          have sm2 : MonoPT (spec := spec) w M p (o + 9 + 6 + 1 + 32 + 10 + 61 + 71) 51
              (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ c.data.regs xW = w)
              (fun c c' => (BaseInv hp hpDyn fp t0 m_in c' ∧ c'.data.regs xW = w ∧
                hpDyn + 5 ≤ c'.data.regs u3 ∧ c'.data.regs u3 + 11 ≤ c'.data.regs regHp) ∧
                OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
            MonoPT.simple _ m2 rfl fun c _ ⟨hB, hW⟩ _ => by
              let cs := [.copy u3 regHp, .const u4 1, .bin .add u1 u3 u4, .store u3 u1] ++ ldScr sTmp0 u4 ++
                [.store u1 u4, .const u4 2, .bin .add u1 u3 u4, .const u4 3, .bin .add u4 u3 u4, .store u1 u4] ++
                ldScr sTmp1 u1 ++ [.store u4 u1, .const u1 4, .bin .add u1 u3 u1, .const u4 5, .bin .add u4 u3 u4, .store u1 u4,
                 .const u1 6, .bin .add u1 u3 u1, .const u4 7, .bin .add u4 u3 u4, .store u1 u4] ++
                ldScr sTmp2 u1 ++ [.store u4 u1, .const u1 8, .bin .add u1 u3 u1, .const u4 9, .bin .add u4 u3 u4, .store u1 u4] ++
                ldScr sTmp4 u1 ++ [.store u4 u1, .const u1 10, .bin .add u1 u3 u1, .store u1 u2, .const u4 11, .bin .add regHp u3 u4] ++
                ldScr sRes u2 ++ [.const u4 4, .bin .add u2 u2 u4, .store u2 u3]
              have hxf := hB.2.2.1; have hge := hB.2.2.2.2.2.1; have hle' := hB.2.2.2.2.2.2; have hres := hB.2.2.2.1
              have hres' : c.data.mem (hp + 128 + 31) = hpDyn := hres
              have h31 : ∀ k : Nat, hp + 128 + 31 ≠ c.data.regs regHp + k := fun k => by omega
              have h31_0 : hp + 128 + 31 ≠ c.data.regs regHp := by omega
              have hne : ∀ z, z < hp + 128 + 32 → (execs cs c).data.mem z = c.data.mem z := fun z hz => by
                have hne_ge : ∀ k : Nat, z ≠ c.data.regs regHp + k := fun k => by omega
                have hne_0 : z ≠ c.data.regs regHp := by omega
                have hne_d : z ≠ hpDyn + 4 := by omega
                dsimp only [cs]; det_simp [ldScr, sTmp0, sTmp1, sTmp2, sTmp4, sRes, hxf]
                simp only [h31, h31_0, hne_ge, hne_0, ↓reduceIte, hres', hne_d]
              refine ⟨⟨⟨⟨by have := hB.1; simp only [execs_time]; omega, by det_simp [ldScr, hB.2.1],
                  by det_simp [ldScr, hxf], (hne _ (by unfold sRes; omega)).trans hres,
                  fun z hz => (hne z (by omega)).trans (hB.2.2.2.2.1 z hz),
                  by det_simp [ldScr]; omega, by det_simp [ldScr]; have := hB.1; omega⟩,
                by det_simp [ldScr, hW], by det_simp [ldScr]; exact hge, by det_simp [ldScr]; exact le_rfl⟩,
                by simp only [OCeil, execs_time]; omega⟩, ?_⟩
              simp +decide only [ldScr, sTmp0, sTmp1, sTmp2, sTmp4, sRes, List.cons_append, List.nil_append,
                InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval,
                Function.update_apply, ite_true, ite_false, true_and, and_true, hxf, OCeil, execs_time,
                List.length_cons, List.length_nil]
              simp only [h31, h31_0, ↓reduceIte, hres']
              have := hB.1; omega
          exact (mseq sm1 sm2).len_eq rfl
        let LnkInv (c : RAMCfg numRegs) : Prop :=
          BaseInv hp hpDyn fp t0 m_in c ∧ c.data.regs xW = w ∧
          hpDyn + 5 ≤ c.data.mem (hp + 128 + sLnkHdr) ∧ c.data.mem (hp + 128 + sLnkHdr) < c.data.regs regHp ∧
          hpDyn + 5 ≤ c.data.mem (hp + 128 + sLnkTl) ∧ c.data.mem (hp + 128 + sLnkTl) < c.data.regs regHp ∧
          c.data.mem (hp + 128 + sLnkIdx) ≤ m_in (hp + 19) ∧
          c.data.regs u2 = c.data.mem (hp + 128 + sLnkIdx) ∧ c.data.regs u4 = m_in (hp + 19)
        have sc5 : MonoPT (spec := spec) w M p _ 26
            (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ c.data.regs xW = w ∧
              hpDyn + 5 ≤ c.data.regs u3 ∧ c.data.regs u3 + 11 ≤ c.data.regs regHp)
            (fun c c' => LnkInv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
          MonoPT.simple _ c5 rfl fun c _ ⟨hB, hW, hu3lo, hu3hi⟩ _ => by
            let cs := [.copy u1 regHp, .const u4 0, .store u1 u4, .const u5 1, .bin .add u2 u1 u5, .store u2 u4,
               .const u5 2, .bin .add regHp u1 u5, .const u5 5, .bin .add u3 u3 u5, .store u3 u1] ++
              stScr sLnkHdr u1 ++ stScr sLnkTl u2 ++ [.const u2 0] ++ stScr sLnkIdx u2 ++ ldSlotLo 19 u4
            have hxf := hB.2.2.1; have hge := hB.2.2.2.2.2.1; have hle' := hB.2.2.2.2.2.2
            have h19 : c.data.mem (hp + 19) = m_in (hp + 19) := hB.2.2.2.2.1 _ (by omega)
            have hne : ∀ z, z < hp + 128 + 32 → z ≠ hp + 128 + sLnkHdr → z ≠ hp + 128 + sLnkTl →
                z ≠ hp + 128 + sLnkIdx → (execs cs c).data.mem z = c.data.mem z := fun z hz h1 h2 h3 => by
              dsimp only [cs]; det_simp [stScr, ldSlotLo, sLnkHdr, sLnkTl, sLnkIdx, hxf]
              rw [ite_eq_right h3, ite_eq_right h2, ite_eq_right h1, ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_right (by omega)]
            refine ⟨⟨⟨⟨by have := hB.1; simp only [execs_time]; omega, by det_simp [stScr, ldSlotLo, hB.2.1],
                by det_simp [stScr, ldSlotLo, hxf],
                (hne _ (by unfold sRes; omega) (by unfold sRes sLnkHdr; omega) (by unfold sRes sLnkTl; omega) (by unfold sRes sLnkIdx; omega)).trans hB.2.2.2.1,
                fun z hz => (hne z (by omega) (by unfold sLnkHdr; omega) (by unfold sLnkTl; omega) (by unfold sLnkIdx; omega)).trans (hB.2.2.2.2.1 z hz),
                by det_simp [stScr, ldSlotLo]; omega, by det_simp [stScr, ldSlotLo]; have := hB.1; omega⟩,
              by det_simp [stScr, ldSlotLo, hW],
              by det_simp [stScr, ldSlotLo, sLnkHdr, sLnkTl, sLnkIdx, hxf]
                 simp only [show hp + 128 + 26 ≠ hp + 128 + 28 by omega, show hp + 128 + 26 ≠ hp + 128 + 27 by omega, ↓reduceIte]; omega,
              by det_simp [stScr, ldSlotLo, sLnkHdr, sLnkTl, sLnkIdx, hxf]
                 simp only [show hp + 128 + 26 ≠ hp + 128 + 28 by omega, show hp + 128 + 26 ≠ hp + 128 + 27 by omega, ↓reduceIte]; omega,
              by det_simp [stScr, ldSlotLo, sLnkHdr, sLnkTl, sLnkIdx, hxf]
                 simp only [show hp + 128 + 27 ≠ hp + 128 + 28 by omega, ↓reduceIte]; omega,
              by det_simp [stScr, ldSlotLo, sLnkHdr, sLnkTl, sLnkIdx, hxf]
                 simp only [show hp + 128 + 27 ≠ hp + 128 + 28 by omega, ↓reduceIte]; omega,
              by det_simp [stScr, ldSlotLo, sLnkHdr, sLnkTl, sLnkIdx, hxf]; exact Nat.zero_le _,
              by det_simp [stScr, ldSlotLo, sLnkHdr, sLnkTl, sLnkIdx, hxf],
              by det_simp [stScr, ldSlotLo, sLnkHdr, sLnkTl, sLnkIdx, hxf]
                 rw [show hp + 128 - 64 - 45 = hp + 19 by omega, ite_eq_right (by omega), ite_eq_right (by omega),
                     ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), h19]⟩,
              by simp only [OCeil, execs_time]; omega⟩, ?_⟩
            simp +decide only [stScr, ldSlotLo, sLnkHdr, sLnkTl, sLnkIdx, List.cons_append, List.nil_append,
              InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval,
              Function.update_apply, ite_true, ite_false, true_and, and_true, hxf, OCeil, execs_time,
              List.length_cons, List.length_nil]
            have := hB.1; omega
        have sc6 : MonoInv (spec := spec) w M p _ 515 LnkInv (OCeil hpDyn t0) :=
          MonoInv.rawWhileCondLe (Inv := LnkInv) (blockAt_of_eq _ c6 (by omega)) (lb := 513) (by simp) (by omega)
            (fun _ pc' ⟨hB, hr⟩ => ⟨baseInv_goto pc' hB, hr⟩) (oCeil_goto hpDyn t0) fun hbOB => by
            have hbOB' := blockAt_reassoc hbOB (b :=
              ([.const u2 0] ++ stScr sSide u2 ++ [.const u4 2]) ++
              (linkSideLoop (o + 267 + 1 + 5) ++
               (ldScr sLnkIdx u2 ++ [.const u4 1, .bin .add u2 u2 u4] ++ stScr sLnkIdx u2 ++ ldSlotLo 19 u4)))
              (by simp only [linksOuterBody, List.append_assoc, Nat.add_assoc])
            obtain ⟨o1, or1⟩ := blockAt_split_wp 5 hbOB' rfl
            obtain ⟨o2, o3⟩ := blockAt_split_wp 495 or1 (by simp)
            let SideInv (c : RAMCfg numRegs) : Prop :=
              BaseInv hp hpDyn fp t0 m_in c ∧ c.data.regs xW = w ∧
              hpDyn + 5 ≤ c.data.mem (hp + 128 + sLnkHdr) ∧ c.data.mem (hp + 128 + sLnkHdr) < c.data.regs regHp ∧
              hpDyn + 5 ≤ c.data.mem (hp + 128 + sLnkTl) ∧ c.data.mem (hp + 128 + sLnkTl) < c.data.regs regHp ∧
              c.data.mem (hp + 128 + sLnkIdx) < m_in (hp + 19) ∧
              c.data.mem (hp + 128 + sSide) ≤ 2 ∧ c.data.regs u2 = c.data.mem (hp + 128 + sSide) ∧ c.data.regs u4 = 2
            have so1 : MonoPT (spec := spec) w M p _ 5 (fun c => LnkInv c ∧ condHolds c (.eq u2 u4) = false)
                (fun c c' => SideInv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
              MonoPT.simple _ o1 rfl fun c _ ⟨⟨hB, hW, hLH1, hLH2, hLT1, hLT2, hLI, hu2, hu4⟩, hcnd⟩ _ => by
                have hlt : c.data.mem (hp + 128 + sLnkIdx) < m_in (hp + 19) := by
                  simp only [condHolds, decide_eq_false_iff_not, hu2, hu4] at hcnd; omega
                let cs := [.const u2 0] ++ stScr sSide u2 ++ [.const u4 2]
                have hxf := hB.2.2.1
                have hne : ∀ z, z ≠ hp + 128 + sSide → (execs cs c).data.mem z = c.data.mem z := fun z hz => by
                  dsimp only [cs]; det_simp [stScr, sSide, hxf]; rw [ite_eq_right hz]
                have hrHp : (execs cs c).data.regs regHp = c.data.regs regHp := by dsimp only [cs]; det_simp [stScr]
                refine ⟨⟨⟨⟨by have := hB.1; simp only [execs_time]; omega, by det_simp [stScr, hB.2.1],
                    by det_simp [stScr, hxf], (hne _ (by unfold sRes sSide; omega)).trans hB.2.2.2.1,
                    fun z hz => (hne z (by unfold sSide; omega)).trans (hB.2.2.2.2.1 z hz),
                    by rw [hrHp]; exact hB.2.2.2.2.2.1, by rw [hrHp]; have := hB.1; have := hB.2.2.2.2.2.2; simp only [execs_time]; omega⟩,
                  by det_simp [stScr, hW],
                  by rw [hne _ (by unfold sLnkHdr sSide; omega)]; exact hLH1,
                  by rw [hrHp, hne _ (by unfold sLnkHdr sSide; omega)]; exact hLH2,
                  by rw [hne _ (by unfold sLnkTl sSide; omega)]; exact hLT1,
                  by rw [hrHp, hne _ (by unfold sLnkTl sSide; omega)]; exact hLT2,
                  by rw [hne _ (by unfold sLnkIdx sSide; omega)]; exact hlt,
                  by det_simp [stScr, sSide, hxf], by det_simp [stScr, sSide, hxf], by det_simp [stScr]⟩,
                  by simp only [OCeil, execs_time]; omega⟩, ?_⟩
                simp +decide only [stScr, sSide, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
                  exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
                  true_and, and_true, hxf, OCeil, execs_time, List.length_cons, List.length_nil]
                have := hB.1; omega
            have so2 : MonoInv (spec := spec) w M p _ 495 SideInv (OCeil hpDyn t0) :=
              MonoInv.rawWhileCondLe (Inv := SideInv) o2 (lb := 493) (by simp) (by omega)
                (fun _ pc' ⟨hB, hr⟩ => ⟨baseInv_goto pc' hB, hr⟩) (oCeil_goto hpDyn t0) fun hbSB => by
                have hbSB' := blockAt_reassoc hbSB (b :=
                  (ldScr sLnkIdx u1 ++ ldScr sSide u2 ++
                    [.const u4 12, .bin .mul u1 u1 u4, .const u4 6, .bin .mul u2 u2 u4,
                     .bin .add u1 u1 u2, .const u4 20, .bin .add u1 u1 u4,
                     .const u4 64, .bin .sub u3 xF u4, .bin .sub u3 u3 u4, .bin .add u3 u3 u1] ++ stScr sDirPtr u3) ++
                  (buildOptDirCode (o + 267 + 1 + 5 + 1 + 20) ++
                   ((ldScr sSide xA ++ [.const u1 0]) ++
                    (iteCode (.eq xA u1)
                      (ldScr sSndOpt u1 ++ [.copy u3 regHp, .store u3 u1, .const u4 1, .bin .add u1 u3 u4, .store u1 u2,
                        .const u4 2, .bin .add u2 u3 u4, .store u2 u3, .const u4 1, .bin .add u1 u2 u4, .const u5 0, .store u1 u5] ++
                       ldScr sLnkTl u4 ++ [.store u4 u2] ++ stScr sLnkTl u1 ++ [.const u4 4, .bin .add regHp u3 u4])
                      (stScr sSndOpt u2) (o + 267 + 1 + 5 + 1 + 455) ++
                     (ldScr sSide u2 ++ [.const u4 1, .bin .add u2 u2 u4] ++ stScr sSide u2 ++ [.const u4 2])))))
                  (by simp only [linkSideBody, List.append_assoc, Nat.add_assoc])
                obtain ⟨l1, lr1⟩ := blockAt_split_wp 20 hbSB' rfl
                obtain ⟨l2, lr2⟩ := blockAt_split_wp 431 lr1 (by simp)
                obtain ⟨l3, lr3⟩ := blockAt_split_wp 4 lr2 rfl
                obtain ⟨l4, l5⟩ := blockAt_split_wp 29 lr3 (by simp)
                have sl1 : MonoPT (spec := spec) w M p _ 20 (fun c => SideInv c ∧ condHolds c (.eq u2 u4) = false)
                    (fun c c' => (BaseInv hp hpDyn fp t0 m_in c' ∧ DirEx (w := w) hp hpDyn (m_in (hp + 19)) c' ∧
                      c'.data.mem (hp + 128 + sDirPtr) = hp + (20 + 12 * c'.data.mem (hp + 128 + sLnkIdx) + 6 * c'.data.mem (hp + 128 + sSide))) ∧
                      OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
                  MonoPT.simple _ l1 rfl fun c _ ⟨⟨hB, hW, hLH1, hLH2, hLT1, hLT2, hLI, _, hu2, hu4⟩, hcnd⟩ _ => by
                    have hlt : c.data.mem (hp + 128 + sSide) < 2 := by simp only [condHolds, decide_eq_false_iff_not, hu2, hu4] at hcnd; omega
                    let cs := ldScr sLnkIdx u1 ++ ldScr sSide u2 ++
                      [.const u4 12, .bin .mul u1 u1 u4, .const u4 6, .bin .mul u2 u2 u4,
                       .bin .add u1 u1 u2, .const u4 20, .bin .add u1 u1 u4,
                       .const u4 64, .bin .sub u3 xF u4, .bin .sub u3 u3 u4, .bin .add u3 u3 u1] ++ stScr sDirPtr u3
                    have hxf := hB.2.2.1
                    have hne : ∀ z, z ≠ hp + 128 + sDirPtr → (execs cs c).data.mem z = c.data.mem z := fun z hz => by
                      dsimp only [cs]; det_simp [ldScr, stScr, sDirPtr, hxf]; rw [ite_eq_right hz]
                    have hrHp : (execs cs c).data.regs regHp = c.data.regs regHp := by dsimp only [cs]; det_simp [ldScr, stScr]
                    refine ⟨⟨⟨⟨by have := hB.1; simp only [execs_time]; omega, by det_simp [ldScr, stScr, hB.2.1],
                        by det_simp [ldScr, stScr, hxf], (hne _ (by unfold sRes sDirPtr; omega)).trans hB.2.2.2.1,
                        fun z hz => (hne z (by unfold sDirPtr; omega)).trans (hB.2.2.2.2.1 z hz),
                        by rw [hrHp]; exact hB.2.2.2.2.2.1, by rw [hrHp]; have := hB.1; have := hB.2.2.2.2.2.2; simp only [execs_time]; omega⟩,
                      ⟨by det_simp [ldScr, stScr, hW], by rw [hne _ (by unfold sLnkHdr sDirPtr; omega)]; exact hLH1,
                       by rw [hrHp, hne _ (by unfold sLnkHdr sDirPtr; omega)]; exact hLH2,
                       by rw [hne _ (by unfold sLnkTl sDirPtr; omega)]; exact hLT1,
                       by rw [hrHp, hne _ (by unfold sLnkTl sDirPtr; omega)]; exact hLT2,
                       by rw [hne _ (by unfold sLnkIdx sDirPtr; omega)]; exact hLI,
                       by rw [hne _ (by unfold sSide sDirPtr; omega)]; exact hlt⟩,
                      by rw [hne (hp + 128 + sLnkIdx) (by unfold sLnkIdx sDirPtr; omega),
                             hne (hp + 128 + sSide) (by unfold sSide sDirPtr; omega)]
                         det_simp [ldScr, stScr, sLnkIdx, sSide, sDirPtr, hxf]; omega⟩,
                      by simp only [OCeil, execs_time]; omega⟩, ?_⟩
                    simp +decide only [ldScr, stScr, sLnkIdx, sSide, sDirPtr, List.cons_append, List.nil_append,
                      InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval,
                      Function.update_apply, ite_true, ite_false, true_and, and_true, hxf, OCeil, execs_time,
                      List.length_cons, List.length_nil]
                    have := hB.1; omega
                have sl2 := buildOptDir_mono (spec := spec) (w := w) (M := M) (fp := fp) (t0 := t0) (maxIdx := m_in (hp + 19))
                  hw h256 hSl.2.2.2.1 hSl hA (blockAt_of_eq _ l2 (by omega))
                have sl3 : MonoInv (spec := spec) w M p _ 4
                    (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ DirEx (w := w) hp hpDyn (m_in (hp + 19)) c) (OCeil hpDyn t0) :=
                  cfgBase_mono keepW fWrDir (ldScr sSide xA ++ [.const u1 0]) (by rw [shiftCode_noJump _ _ (by decide)]; exact l3) rfl
                    h256 (by decide) (by decide) (fun _ h => by simp [fWrDir] at h; omega)
                    fun _ _ _ ⟨hW, h1, h2, h3, h4, h5, h6⟩ _ hhlo hr hm =>
                      have hms : ∀ s : Nat, s < 31 → fWrDir (s : Int) = false → _ :=
                        fun s hs hf => hm _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨s, hs, hf, rfl⟩))))
                      ⟨(hr xW (by decide)).trans hW,
                       by rw [hms sLnkHdr (by unfold sLnkHdr; omega) (by unfold sLnkHdr fWrDir; decide)]; exact h1,
                       by rw [hms sLnkHdr (by unfold sLnkHdr; omega) (by unfold sLnkHdr fWrDir; decide)]; omega,
                       by rw [hms sLnkTl (by unfold sLnkTl; omega) (by unfold sLnkTl fWrDir; decide)]; exact h3,
                       by rw [hms sLnkTl (by unfold sLnkTl; omega) (by unfold sLnkTl fWrDir; decide)]; omega,
                       by rw [hms sLnkIdx (by unfold sLnkIdx; omega) (by unfold sLnkIdx fWrDir; decide)]; exact h5,
                       by rw [hms sSide (by unfold sSide; omega) (by unfold sSide fWrDir; decide)]; exact h6⟩
                have sl4 : MonoInv (spec := spec) w M p _ 29
                    (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ DirEx (w := w) hp hpDyn (m_in (hp + 19)) c) (OCeil hpDyn t0) :=
                  MonoInv.iteCodeLe l4 (le := 24) (lt := 3) rfl rfl
                    (fun _ pc' ⟨hB, hD⟩ => ⟨baseInv_goto pc' hB, hD⟩) (oCeil_goto hpDyn t0)
                    (fun hbE4 => MonoInv.simple _ hbE4 rfl (by decide) fun c _ ⟨hB, hW, hLH1, hLH2, hLT1, hLT2, hLI, hSd⟩ _ => by
                      let cs := ldScr sSndOpt u1 ++ [.copy u3 regHp, .store u3 u1, .const u4 1, .bin .add u1 u3 u4, .store u1 u2,
                        .const u4 2, .bin .add u2 u3 u4, .store u2 u3, .const u4 1, .bin .add u1 u2 u4, .const u5 0, .store u1 u5] ++
                        ldScr sLnkTl u4 ++ [.store u4 u2] ++ stScr sLnkTl u1 ++ [.const u4 4, .bin .add regHp u3 u4]
                      have hxf := hB.2.2.1; have hge := hB.2.2.2.2.2.1; have hle' := hB.2.2.2.2.2.2
                      have h27 : hp + 128 + 27 ≠ c.data.regs regHp + 2 + 1 ∧ hp + 128 + 27 ≠ c.data.regs regHp + 2 ∧
                          hp + 128 + 27 ≠ c.data.regs regHp + 1 ∧ hp + 128 + 27 ≠ c.data.regs regHp :=
                        ⟨by omega, by omega, by omega, by omega⟩
                      have hne : ∀ z, z < hp + 128 + 32 → z ≠ hp + 128 + sLnkTl → (execs cs c).data.mem z = c.data.mem z := fun z hz h1 => by
                        dsimp only [cs]; det_simp [ldScr, stScr, sSndOpt, sLnkTl, hxf]
                        unfold sLnkTl at hLT1
                        simp only [h1, h27.1, h27.2.1, h27.2.2.1, h27.2.2.2,
                          show z ≠ c.data.regs regHp + 2 + 1 by omega, show z ≠ c.data.regs regHp + 2 by omega,
                          show z ≠ c.data.regs regHp + 1 by omega, show z ≠ c.data.regs regHp by omega, ↓reduceIte]
                        rw [ite_eq_right (by omega)]
                      have hLT' : (execs cs c).data.mem (hp + 128 + sLnkTl) = c.data.regs regHp + 3 := by
                        dsimp only [cs]; det_simp [ldScr, stScr, sSndOpt, sLnkTl, hxf]
                      have hrHp : (execs cs c).data.regs regHp = c.data.regs regHp + 4 := by
                        dsimp only [cs]; det_simp [ldScr, stScr]
                      have htm : (execs cs c).time = c.time + 24 := rfl
                      refine ⟨⟨⟨by have := hB.1; simp only [execs_time]; omega, by det_simp [ldScr, stScr, hB.2.1],
                          by det_simp [ldScr, stScr, hxf],
                          (hne _ (by unfold sRes; omega) (by unfold sRes sLnkTl; omega)).trans hB.2.2.2.1,
                          fun z hz => (hne z (by omega) (by unfold sLnkTl; omega)).trans (hB.2.2.2.2.1 z hz),
                          by rw [hrHp]; omega, by rw [hrHp, htm]; have := hB.1; omega⟩,
                        ⟨by det_simp [ldScr, stScr, hW],
                         by rw [hne _ (by unfold sLnkHdr; omega) (by unfold sLnkHdr sLnkTl; omega)]; exact hLH1,
                         by rw [hrHp, hne _ (by unfold sLnkHdr; omega) (by unfold sLnkHdr sLnkTl; omega)]; omega,
                         by rw [hLT']; omega, by rw [hrHp, hLT']; omega,
                         by rw [hne _ (by unfold sLnkIdx; omega) (by unfold sLnkIdx sLnkTl; omega)]; exact hLI,
                         by rw [hne _ (by unfold sSide; omega) (by unfold sSide sLnkTl; omega)]; exact hSd⟩⟩,
                        by simp only [OCeil, execs_time]; omega, ?_⟩
                      simp +decide only [ldScr, stScr, sSndOpt, sLnkTl, List.cons_append, List.nil_append,
                        InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval,
                        Function.update_apply, ite_true, ite_false, true_and, and_true, hxf, OCeil, execs_time,
                        List.length_cons, List.length_nil]
                      simp only [h27.1, h27.2.1, h27.2.2.1, h27.2.2.2, ↓reduceIte]
                      unfold sLnkTl at hLT1 hLT2; have := hB.1; omega)
                    (fun hbT4 => cfgBase_mono keepW fWrDir (stScr sSndOpt u2) (by rw [shiftCode_noJump _ _ (by decide)]; exact hbT4) rfl
                      h256 (by decide) (by decide) (fun _ h => by simp [fWrDir] at h; omega)
                      fun _ _ _ ⟨hW, h1, h2, h3, h4, h5, h6⟩ _ hhlo hr hm =>
                        have hms : ∀ s : Nat, s < 31 → fWrDir (s : Int) = false → _ :=
                          fun s hs hf => hm _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨s, hs, hf, rfl⟩))))
                        ⟨(hr xW (by decide)).trans hW,
                         by rw [hms sLnkHdr (by unfold sLnkHdr; omega) (by unfold sLnkHdr fWrDir; decide)]; exact h1,
                         by rw [hms sLnkHdr (by unfold sLnkHdr; omega) (by unfold sLnkHdr fWrDir; decide)]; omega,
                         by rw [hms sLnkTl (by unfold sLnkTl; omega) (by unfold sLnkTl fWrDir; decide)]; exact h3,
                         by rw [hms sLnkTl (by unfold sLnkTl; omega) (by unfold sLnkTl fWrDir; decide)]; omega,
                         by rw [hms sLnkIdx (by unfold sLnkIdx; omega) (by unfold sLnkIdx fWrDir; decide)]; exact h5,
                         by rw [hms sSide (by unfold sSide; omega) (by unfold sSide fWrDir; decide)]; exact h6⟩)
                have sl5 : MonoPT (spec := spec) w M p _ 9
                    (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ DirEx (w := w) hp hpDyn (m_in (hp + 19)) c)
                    (fun c c' => SideInv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
                  MonoPT.simple _ l5 rfl fun c _ ⟨hB, hW, hLH1, hLH2, hLT1, hLT2, hLI, hSd⟩ _ => by
                    let cs := ldScr sSide u2 ++ [.const u4 1, .bin .add u2 u2 u4] ++ stScr sSide u2 ++ [.const u4 2]
                    have hxf := hB.2.2.1
                    have hne : ∀ z, z ≠ hp + 128 + sSide → (execs cs c).data.mem z = c.data.mem z := fun z hz => by
                      dsimp only [cs]; det_simp [ldScr, stScr, sSide, hxf]; rw [ite_eq_right hz]
                    have hrHp : (execs cs c).data.regs regHp = c.data.regs regHp := by dsimp only [cs]; det_simp [ldScr, stScr]
                    refine ⟨⟨⟨⟨by have := hB.1; simp only [execs_time]; omega, by det_simp [ldScr, stScr, hB.2.1],
                        by det_simp [ldScr, stScr, hxf], (hne _ (by unfold sRes sSide; omega)).trans hB.2.2.2.1,
                        fun z hz => (hne z (by unfold sSide; omega)).trans (hB.2.2.2.2.1 z hz),
                        by rw [hrHp]; exact hB.2.2.2.2.2.1, by rw [hrHp]; have := hB.1; have := hB.2.2.2.2.2.2; simp only [execs_time]; omega⟩,
                      by det_simp [ldScr, stScr, hW],
                      by rw [hne _ (by unfold sLnkHdr sSide; omega)]; exact hLH1,
                      by rw [hrHp, hne _ (by unfold sLnkHdr sSide; omega)]; exact hLH2,
                      by rw [hne _ (by unfold sLnkTl sSide; omega)]; exact hLT1,
                      by rw [hrHp, hne _ (by unfold sLnkTl sSide; omega)]; exact hLT2,
                      by rw [hne _ (by unfold sLnkIdx sSide; omega)]; exact hLI,
                      by det_simp [ldScr, stScr, sSide, hxf]; unfold sSide at hSd; omega,
                      by det_simp [ldScr, stScr, sSide, hxf], by det_simp [ldScr, stScr]⟩,
                      by simp only [OCeil, execs_time]; omega⟩, ?_⟩
                    simp +decide only [ldScr, stScr, sSide, List.cons_append, List.nil_append, InstrsTouchedBelow,
                      InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
                      true_and, and_true, hxf, OCeil, execs_time, List.length_cons, List.length_nil]
                    have := hB.1; omega
                exact (mseq (mseq (mseq (mseq sl1 sl2) sl3) sl4) sl5).len_eq rfl
            have so3 : MonoPT (spec := spec) w M p _ 13 SideInv
                (fun c c' => LnkInv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
              MonoPT.simple _ o3 rfl fun c _ ⟨hB, hW, hLH1, hLH2, hLT1, hLT2, hLI, _, _, _⟩ _ => by
                let cs := ldScr sLnkIdx u2 ++ [.const u4 1, .bin .add u2 u2 u4] ++ stScr sLnkIdx u2 ++ ldSlotLo 19 u4
                have hxf := hB.2.2.1; have h19 : c.data.mem (hp + 19) = m_in (hp + 19) := hB.2.2.2.2.1 _ (by omega)
                have hne : ∀ z, z ≠ hp + 128 + sLnkIdx → (execs cs c).data.mem z = c.data.mem z := fun z hz => by
                  dsimp only [cs]; det_simp [ldScr, stScr, ldSlotLo, sLnkIdx, hxf]; rw [ite_eq_right hz]
                have hrHp : (execs cs c).data.regs regHp = c.data.regs regHp := by dsimp only [cs]; det_simp [ldScr, stScr, ldSlotLo]
                refine ⟨⟨⟨⟨by have := hB.1; simp only [execs_time]; omega, by det_simp [ldScr, stScr, ldSlotLo, hB.2.1],
                    by det_simp [ldScr, stScr, ldSlotLo, hxf], (hne _ (by unfold sRes sLnkIdx; omega)).trans hB.2.2.2.1,
                    fun z hz => (hne z (by unfold sLnkIdx; omega)).trans (hB.2.2.2.2.1 z hz),
                    by rw [hrHp]; exact hB.2.2.2.2.2.1,
                    by rw [hrHp]; have := hB.1; have := hB.2.2.2.2.2.2; simp only [execs_time]; omega⟩,
                  by det_simp [ldScr, stScr, ldSlotLo, hW],
                  by rw [hne _ (by unfold sLnkHdr sLnkIdx; omega)]; exact hLH1,
                  by rw [hrHp, hne _ (by unfold sLnkHdr sLnkIdx; omega)]; exact hLH2,
                  by rw [hne _ (by unfold sLnkTl sLnkIdx; omega)]; exact hLT1,
                  by rw [hrHp, hne _ (by unfold sLnkTl sLnkIdx; omega)]; exact hLT2,
                  by det_simp [ldScr, stScr, ldSlotLo, sLnkIdx, hxf]; unfold sLnkIdx at hLI; omega,
                  by det_simp [ldScr, stScr, ldSlotLo, sLnkIdx, hxf],
                  by det_simp [ldScr, stScr, ldSlotLo, sLnkIdx, hxf]
                     rw [show hp + 128 - 64 - 45 = hp + 19 by omega, ite_eq_right (by omega), h19]⟩,
                  by simp only [OCeil, execs_time]; omega⟩, ?_⟩
                simp +decide only [ldScr, stScr, ldSlotLo, sLnkIdx, List.cons_append, List.nil_append, InstrsTouchedBelow,
                  InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
                  true_and, and_true, hxf, OCeil, execs_time, List.length_cons, List.length_nil]
                have := hB.1; omega
            exact (mseq (mseq so1 so2) so3).len_eq rfl
        have sc7 : MonoPT (spec := spec) w M p _ 9 LnkInv
            (fun c c' => (BaseInv hp hpDyn fp t0 m_in c' ∧ c'.data.regs xW = w) ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
          MonoPT.simple _ c7 rfl fun c _ ⟨hB, hW, hLH1, hLH2, _⟩ _ => by
            let cs := ldScr sLnkHdr u1 ++ ldSlotLo 19 u2 ++ [.store u1 u2]
            have hxf := hB.2.2.1; have hge := hB.2.2.2.2.2.1; have hle' := hB.2.2.2.2.2.2
            have hne : ∀ z, z < hp + 128 + 32 → (execs cs c).data.mem z = c.data.mem z := fun z hz => by
              dsimp only [cs]; det_simp [ldScr, ldSlotLo, sLnkHdr, hxf]; unfold sLnkHdr at hLH1; rw [ite_eq_right (by omega)]
            refine ⟨⟨⟨⟨by have := hB.1; simp only [execs_time]; omega, by det_simp [ldScr, ldSlotLo, hB.2.1],
                by det_simp [ldScr, ldSlotLo, hxf], (hne _ (by unfold sRes; omega)).trans hB.2.2.2.1,
                fun z hz => (hne z (by omega)).trans (hB.2.2.2.2.1 z hz),
                by det_simp [ldScr, ldSlotLo]; exact hge, by det_simp [ldScr, ldSlotLo]; have := hB.1; omega⟩,
              by det_simp [ldScr, ldSlotLo, hW]⟩, by simp only [OCeil, execs_time]; omega⟩, ?_⟩
            simp +decide only [ldScr, ldSlotLo, sLnkHdr, List.cons_append, List.nil_append, InstrsTouchedBelow,
              InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
              true_and, and_true, hxf, OCeil, execs_time, List.length_cons, List.length_nil]
            unfold sLnkHdr at hLH1 hLH2; have := hB.1; omega
        exact (mseq (mseq (mseq (mseq (mseq (mseq sc1 sc2) sc3) sc4) sc5) sc6) sc7).len_eq rfl)
      (fun hbT => hCfgW (l := 7) (ldScr sRes u2 ++ [.const u4 4, .bin .add u2 u2 u4, .const u1 0, .store u2 u1])
        (by rw [shiftCode_noJump _ _ (by decide)]; exact hbT) rfl (by decide))
  exact (mseq (initBitRegs_mono h1) ((hCfgW (l := 6) (ldSlotLo 10 xA ++ [.const u1 0])
    (by rw [shiftCode_noJump _ _ (by decide)]; exact h2) rfl (by decide)).seq s3 (by omega))).mono
    (fun _ _ h => h) (fun _ _ _ _ _ ⟨hB, hle⟩ => ⟨hB.1, hle⟩) (fun _ _ _ _ _ _ => le_rfl) |>.len_eq rfl

/-- Public exported touched-address contract for the full `spqrSplitOut` emitter (`2,571` instrs)
from `SpqrParseMPost`, paired with `spqrSplitOut_some_det 0 Unit` via time-monotone `OCeil`. -/
theorem spqrSplitOut_exitsTouched (bs : Bytes) (hb_base dst oOut fp hp x q0 : Nat) (m0 : Nat → Nat)
    (hw : 64 ≤ w)
    (hb : BlockAt p oOut (spqrSplitOut rHpBase w dst oOut))
    (hd : fp + dst < hb_base) (hbh : hb_base ≤ hp)
    (hBlob : BlobAt w m0 hb_base hp x (BitCodec.encode bs))
    (hfit : Fits w (hp + spqrStateSplitX bs)) :
    BlockExitsTouched (spec := spec) w M p oOut 2571
      (fun c => c.data.regs rHpBase = hp ∧ SpqrParseMPost fp hp x q0 m0 bs c)
      (fun _ => hp + spqrStateSplitX bs) := by
  let B := hp + spqrStateSplitX bs
  obtain ⟨hbP, hbI⟩ := blockAt_split_wp 2 hb rfl
  obtain ⟨hbr0, hbNone, hj0, hbSome⟩ := blockAt_iteCode_parts hbI
  have hle_none : (spqrOutNone dst).length = 4 := rfl
  have hlt_some : (spqrOutSome w dst (oOut + 8)).length = 2563 := by simp
  rw [hle_none] at hbr0 hj0 hbSome; rw [hlt_some] at hj0
  intro T c0 c' hpc0 ⟨hrb0, hMP0⟩ hc'
  obtain ⟨hq0, hfp0, hlo0, hge0, hle0, hm0⟩ := hMP0
  set hpDyn := c0.data.regs regHp; set t0 := c0.time; set m_in := c0.data.mem
  have h256 : hp + 256 ≤ hpDyn := hge0
  cases hdec : spqrMDecode bs with
  | none =>
    rw [hdec] at hm0
    have sP : MonoPT (spec := spec) w M p oOut 2 (fun c => c = c0)
        (fun _ c1 => c1.data.regs regFp = fp ∧ c1.data.regs rSpqrOk = 0 ∧ c1.data.regs u4 = 1)
        (fun _ => B) :=
      MonoPT.simple _ hbP rfl fun c _ hEq _ => by
        subst hEq; exact ⟨⟨by det_simp [hfp0], by det_simp [hm0], by det_simp []⟩, by det_simp []⟩
    have sI : MonoPT (spec := spec) w M p (oOut + 2) 2569
        (fun c => c.data.regs regFp = fp ∧ c.data.regs rSpqrOk = 0 ∧ c.data.regs u4 = 1)
        (fun _ _ => True) (fun _ => B) :=
      (MonoPT.iteLe (Pre := fun c => c.data.regs regFp = fp ∧ c.data.regs rSpqrOk = 0 ∧ c.data.regs u4 = 1)
        (Post := fun _ _ => True) (B := fun _ => B) (.eq rSpqrOk u4) hbr0 hj0
        (fun _ _ h => h) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ => le_rfl)
        (MonoPT.simple _ hbNone rfl fun _ _ ⟨⟨hfp, _, _⟩, _⟩ _ =>
          ⟨trivial, by det_simp [spqrOutNone, hfp]; dsimp only [B, spqrStateSplitX]; omega⟩)
        (MonoPT.vacuous fun _ _ ⟨⟨_, hok, hu4⟩, hcnd⟩ => by simp [condHolds, hok, hu4] at hcnd)).len_eq rfl
    obtain ⟨hpc', _, ht⟩ := ((MonoPT.seq sP sI (by omega) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ => le_rfl)
      (fun _ _ _ _ _ _ _ => trivial)).len_eq (len' := 2571) rfl) T c0 c' hpc0 rfl hc'
    exact ⟨hpc', ht⟩
  | some st =>
    rw [hdec] at hm0
    obtain ⟨hok0, hSl⟩ := hm0
    have hVal := spqrMDecode_some hdec
    have hSO := slotsOK_of_flat hSl hVal.1
    have hA := v1_hA hw hBlob hSO.1
    have ⟨_, a0, a1, a2, hst_eq, hsc0, hsc1, hsc2⟩ := hSl
    have hV1 := hVal.1.2.2; rw [← hst_eq] at hV1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hV0, hV1p, _, _, _, _, hV2, _, hcnt, hsum⟩ := hV1
    have hC0 : ChainOK (hp + 160) hpDyn bs.length m_in (m_in (hp + 97)) :=
      chainOK_mono_lo (chainOK_of_sliceChain hsc0 fun s hs => hV0 s (by simpa [slotsToFlat] using hs)) (by omega)
    have hC1 : ChainOK (hp + 160) hpDyn bs.length m_in (m_in (hp + 98)) :=
      chainOK_mono_lo (chainOK_of_sliceChain hsc1 fun s hs => hV1p s (by simpa [slotsToFlat] using hs)) (by omega)
    have hC2 : ChainOK (hp + 160) hpDyn bs.length m_in (m_in (hp + 102)) :=
      chainOK_mono_lo (chainOK_of_sliceChain hsc2 fun s hs => hV2 s (by simpa [slotsToFlat] using hs)) (by omega)
    have hOut_le : spqrOutBound st ≤ 18 * bs.length + 14000000 := by
      unfold spqrOutBound; rw [← hst_eq]; simp only [slotsToFlat, List.length_reverse, List.map_reverse, List.sum_reverse] at hcnt hsum ⊢; omega
    have hfBs : Fits w (9 * bs.length + 1) := fits_mono hfit (by unfold spqrStateSplitX; omega)
    have hfDst : Fits w (fp + dst) := fits_mono hfit (by omega)
    have hfHp : Fits w (hpDyn + spqrOutBound st) := fits_mono hfit (by unfold spqrStateSplitX; omega)
    obtain ⟨gS, dS⟩ := spqrSplitOut_some_det (spec := spec) (M := M) 0 Unit rHpBase dst oOut
      hb_base fp hp hpDyn x q0 m0 bs st hw hb h256 hd hbh hBlob hVal.1 hfBs hfDst hfHp
    have hlen2571 : spqrSplitOutLen = 2571 := rfl
    rw [hlen2571] at dS
    have hS' : BlockAt p (oOut + 8) (initSomeCode ++ (buildOptV1Code w (oOut + 8 + 16) ++
        (buildOptVnCode w (oOut + 8 + 1539) ++ (buildOptChCode w (oOut + 8 + 1758) ++ finishOutCode dst)))) := by
      simpa only [spqrOutSome, List.append_assoc] using blockAt_of_eq (oOut + 8) hbSome (by omega)
    obtain ⟨hs0, rs0⟩ := blockAt_split_wp 16 hS' rfl; obtain ⟨hs1, rs1⟩ := blockAt_split_wp 1523 rs0 (by simp)
    obtain ⟨hs2, rs2⟩ := blockAt_split_wp 219 rs1 (by simp); obtain ⟨hs3, hs4⟩ := blockAt_split_wp 799 rs2 (by simp)
    have sP : MonoPT (spec := spec) w M p oOut 2 (fun c => c = c0)
        (fun c c1 => (t0 ≤ c1.time ∧ c1.data.regs regFp = fp ∧ c1.data.regs regHp = hpDyn ∧
          c1.data.regs xF = hp ∧ c1.data.regs rSpqrOk = 1 ∧ c1.data.regs u4 = 1 ∧ c1.data.mem = m_in) ∧
          OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c1) (OCeil hpDyn t0) :=
      MonoPT.simple _ hbP rfl fun c _ hEq _ => by
        subst hEq
        exact ⟨⟨⟨by simp only [execs_time]; omega, by det_simp [hfp0], by det_simp [hpDyn],
          by det_simp [hrb0], by det_simp [hok0], by det_simp [], by det_simp [m_in]⟩,
          by simp only [OCeil, execs_time]; omega⟩, by det_simp []⟩
    have t0_pt : MonoPT (spec := spec) w M p (oOut + 8) 16
        (fun c => t0 ≤ c.time ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hpDyn ∧
          c.data.regs xF = hp ∧ c.data.mem = m_in)
        (fun c c1 => (BaseInv hp hpDyn fp t0 m_in c1 ∧ ∀ z, hp + 160 ≤ z → z < hpDyn → c1.data.mem z = m_in z) ∧
          OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c1) (OCeil hpDyn t0) :=
      MonoPT.simple initSomeCode hs0 rfl fun c _ ⟨ht, hfp, hhp, hxf, hm⟩ _ => by
        have hne : ∀ z, z ≠ hp + 128 + sRes → z ≠ hpDyn → z ≠ hpDyn + 2 →
            (execs initSomeCode c).data.mem z = c.data.mem z := fun z h1 h2 h3 => by
          det_simp [initSomeCode, stScr, sRes, hxf, hhp]; rw [ite_eq_right h3, ite_eq_right h2, ite_eq_right h1]
        refine ⟨⟨⟨⟨by simp only [execs_time]; omega, by det_simp [initSomeCode, stScr, hfp],
            by det_simp [initSomeCode, stScr, hxf],
            by det_simp [initSomeCode, stScr, sRes, hxf, hhp]; rw [ite_eq_right (by omega), ite_eq_right (by omega)],
            fun z hz => by rw [hne z (by unfold sRes; omega) (by omega) (by omega), hm],
            by det_simp [initSomeCode, stScr, hhp]; omega, by det_simp [initSomeCode, stScr, hhp]; omega⟩,
          fun z h1 h2 => by rw [hne z (by unfold sRes; omega) (by omega) (by omega), hm]⟩,
          by simp only [OCeil, execs_time]; omega⟩, ?_⟩
        simp +decide only [initSomeCode, stScr, sRes, List.cons_append, List.nil_append,
          InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval,
          Function.update_apply, ite_true, ite_false, true_and, and_true, hxf, hhp, OCeil,
          execs_time]; omega
    have t1_pt := buildOptV1_mono (spec := spec) (w := w) (M := M) (fp := fp) (t0 := t0) hw h256 hSO hA hC0 hC1 hC2 hs1
    have t2_pt := buildOptVn_mono (spec := spec) (w := w) (M := M) (fp := fp) (t0 := t0) hw h256 hSO hA (blockAt_of_eq _ hs2 (by omega))
    have t3_pt := buildOptCh_mono (spec := spec) (w := w) (M := M) (fp := fp) (t0 := t0) hw h256 hSO hA (blockAt_of_eq _ hs3 (by omega))
    have t4_pt : MonoPT (spec := spec) w M p (oOut + 8 + 16 + 1523 + 219 + 799) 6
        (BaseInv hp hpDyn fp t0 m_in) (fun c c' => OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
      MonoPT.simple (finishOutCode dst) hs4 rfl fun c _ hB _ =>
        ⟨by simp only [OCeil, execs_time]; omega,
         by simp +decide only [finishOutCode, ldScr, sRes, List.cons_append, List.nil_append,
              InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
              Function.update_apply, ite_true, ite_false, true_and, and_true, hB.2.1, hB.2.2.1,
              OCeil, execs_time]; omega⟩
    have tSome : MonoPT (spec := spec) w M p (oOut + 8) 2563
        (fun c => t0 ≤ c.time ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hpDyn ∧
          c.data.regs xF = hp ∧ c.data.mem = m_in)
        (fun c c' => OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
      (MonoPT.seq (mseq (mseq (mseq t0_pt t1_pt) t2_pt) t3_pt) t4_pt (by omega)
        (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ h1 h2 => le_trans h1.2 h2)).len_eq rfl
    have sI : MonoPT (spec := spec) w M p (oOut + 2) 2569
        (fun c => t0 ≤ c.time ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hpDyn ∧
          c.data.regs xF = hp ∧ c.data.regs rSpqrOk = 1 ∧ c.data.regs u4 = 1 ∧ c.data.mem = m_in)
        (fun c c' => OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
      (MonoPT.iteLe
        (Pre := fun c => t0 ≤ c.time ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hpDyn ∧
          c.data.regs xF = hp ∧ c.data.regs rSpqrOk = 1 ∧ c.data.regs u4 = 1 ∧ c.data.mem = m_in)
        (Post := fun c c' => OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (B := OCeil hpDyn t0)
        (.eq rSpqrOk u4) hbr0 hj0
        (fun c pc' ⟨ht, hr⟩ => ⟨by simp only [goto]; omega, hr⟩)
        (fun c c' pc1 pc2 hle => le_trans (oCeil_goto hpDyn t0 c pc1) (le_trans hle (oCeil_goto hpDyn t0 c' pc2)))
        (fun c c' pc1 hle => le_trans (oCeil_goto hpDyn t0 c pc1) hle) (oCeil_goto hpDyn t0)
        (MonoPT.vacuous fun _ _ ⟨⟨_, _, _, _, hok, hu4, _⟩, hcnd⟩ => by simp [condHolds, hok, hu4] at hcnd)
        ((tSome.off_eq (by omega)).mono (fun _ _ ⟨⟨h1, h2, h3, h4, _, _, h7⟩, _⟩ => ⟨h1, h2, h3, h4, h7⟩)
          (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl))).len_eq rfl
    have hMono : MonoPT (spec := spec) w M p oOut 2571 (fun c => c = c0)
        (fun c c' => OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
      (MonoPT.seq sP sI (by omega) (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ h1 h2 => le_trans h1.2 h2)).len_eq rfl
    have hEx := MonoPT.toExitsTouched_of_detB_time
      (Pre := fun c => c = c0 ∧ c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hpDyn ∧
        c.data.regs rSpqrOk = 1 ∧ c.data.regs rHpBase = hp ∧
        (∀ a, a < hp → a ≠ fp + dst → c.data.mem a = m0 a) ∧ FlatSpqrSlots c.data.mem hp hpDyn x st)
      (B0 := fun _ => B)
      (dS.mono' (Q' := fun _ _ => True) (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl) hMono
      (fun _ _ h => h.1)
      (fun c c' _ ⟨hEq, _⟩ _ _ htm => by
        subst hEq; simp only [OCeil, B, spqrStateSplitX]; omega)
    exact hEx T c0 c' hpc0 ⟨rfl, hq0, hfp0, rfl, hok0, hrb0, fun a ha _ => hlo0 a ha, hSl⟩ hc'

end StagesVnCh

end Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroSpqrOut
